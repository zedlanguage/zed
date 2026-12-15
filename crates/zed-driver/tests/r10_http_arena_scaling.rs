//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions` + `CountingAllocator`)
//! and negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`) for
//! the Step 8 pure-Zed production web-server stack:
//!
//! 1. HTTP/1.1 pipelined request parsing + deterministic radix routing + response serialization (`O(N)`).
//! 2. HPACK + HTTP/2 multiplexed frame decoding, stream state machine, and response framing (`O(N log N)`).
//! 3. WebSocket (RFC 6455) masked frame decode + unmasked frame encode (`O(N)`).
//! 4. gRPC 5-byte length-prefixed framing + Protobuf wire decode + RPC dispatch (`O(N)`).
//! 5. O(1) zero-allocation WebSocket unmasked-frame early rejection (`ExpectZero`, `<= 1.5x`).
//! 6. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and `SublinearLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{PackageConfig, link_workspace_to_source, load_workspace_from_file};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T> = Result<T, Box<dyn Error>>;

const O1_MAX_RATIO: f64 = 1.5;

struct TempBenchDir(PathBuf);

impl Drop for TempBenchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl TempBenchDir {
    fn new() -> Res<Self> {
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../build")
            .join(format!(
                "http-arena-scale-{}-{}",
                std::process::id(),
                SEQ.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir_all(&dir)?;
        let this = Self(dir);
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/lib");
        for file in [
            "zed.manifest",
            "net/protobuf.zed",
            "net/http_types.zed",
            "net/http1.zed",
            "net/http1_multipart.zed",
            "net/router.zed",
            "net/hpack_huffman.zed",
            "net/hpack.zed",
            "net/http2_helpers.zed",
            "net/http2.zed",
            "net/quic_frame.zed",
            "net/qpack_static.zed",
            "net/http3.zed",
            "net/grpc.zed",
            "net/websocket.zed",
            "net/http_arena_endpoints.zed",
            "net/http_arena.zed",
        ] {
            let dst = this.0.join(file);
            fs::create_dir_all(dst.parent().ok_or("missing parent")?)?;
            fs::copy(root.join(file), dst)?;
        }
        Ok(this)
    }
}

const BENCH_DRIVER: &str = r#"
import net.http_types.{HttpHeader, HttpLimits, HttpRequestView, http_append_bytes, http_str_bytes};
import net.http1.{http1_parse_pipeline, http1_request_body, http1_serialize_response};
import net.router.{Router, router_method_id};
import net.hpack.{hpack_context_new, hpack_encode};
import net.http2.{H2Conn, H2Frame, H2_FLAG_END_HEADERS, H2_FLAG_END_STREAM, H2_HEADERS, h2_conn_new, h2_encode_frame};
import net.grpc.{GrpcRoute, grpc_decode_stream, grpc_dispatch, grpc_encode_frame, grpc_pb_varint_field};
import net.websocket.{WS_BINARY, ws_decode_frame, ws_encode_frame};
import net.http_arena_endpoints.{ArenaDb, arena_db_new, arena_dispatch_core, arena_router};
import net.http_arena.{arena_handle_http2};

struct H1BenchIn { router: Router, db: ArenaDb, lim: HttpLimits, wire: [int] }

struct H2BenchIn { router: Router, db: ArenaDb, conn: H2Conn, wire: [int] }

struct GrpcBenchIn { route: GrpcRoute, wire: [int] }

prepare_h1(n: int) -> H1BenchIn {
  one = http_str_bytes("GET /baseline11?a=10&b=32 HTTP/1.1\r\nHost: arena.zed\r\n\r\n");
  wire = loop i {
    initial .acc: [int] = [];
    while i < n;
    acc' = http_append_bytes(acc, one);
  }.acc;
  H1BenchIn(
    router: arena_router(),
    db: arena_db_new(32),
    lim: HttpLimits(max_pipeline: n + 8),
    wire:,
  )
}

bench_h1(inp: H1BenchIn) -> int = match http1_parse_pipeline(inp.wire, inp.lim) {
  (#badRequest | #payloadTooLarge | #headersTooLarge | #incomplete) -> -1,
  reqs -> loop i {
    initial .tot = 0;
    while i < reqs.len;
    req = reqs[i] else #outOfBounds -> HttpRequestView();
    resp = arena_dispatch_core(
      inp.router,
      inp.db,
      router_method_id(inp.wire, req.method),
      inp.wire.slice(req.path.off, req.path.off + req.path.len),
      inp.wire.slice(req.query.off, req.query.off + req.query.len),
      http1_request_body(inp.wire, req),
      req.keep_alive,
    );
    ser = http1_serialize_response(resp, false) else #badRequest -> [];
    tot' = tot + ser.len;
  }.tot,
};

prepare_h2(n: int) -> H2BenchIn {
  hdrs = [
    HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("GET")),
    HttpHeader(name: http_str_bytes(":path"), value: http_str_bytes("/json")),
  ];
  wire = loop i {
    initial enc = hpack_context_new(4096);
    initial .acc: [int] = [];
    while i < n;
    e = hpack_encode(enc, hdrs, true);
    fr: [int] = h2_encode_frame(
      H2Frame(
        frame_type: H2_HEADERS,
        flags: H2_FLAG_END_STREAM + H2_FLAG_END_HEADERS,
        stream_id: i * 2 + 1,
        payload: e.wire,
      ),
      16384,
    ) else (#h2FrameSizeError | #h2ProtocolError) -> [];
    enc' = e.ctx;
    acc' = http_append_bytes(acc, fr);
  }.acc;
  H2BenchIn(router: arena_router(), db: arena_db_new(32), conn: h2_conn_new(), wire:)
}

bench_h2(inp: H2BenchIn) -> int {
  out = arena_handle_http2(inp.router, inp.db, inp.conn, inp.wire);
  out.handled * 100000 + out.wire.len
}

prepare_ws(n: int) -> [int] {
  payload = for i in 0..<n { bitAnd(i * 31 + 7, 255) };
  ws_encode_frame(true, WS_BINARY, true, [0x37, 0xFA, 0x21, 0x3D], payload) else #wsProtocolError -> []
}

bench_ws(wire: [int]) -> int = match ws_decode_frame(wire, 0, true, 65536) {
  (#incomplete | #wsProtocolError | #payloadTooLarge) -> -1,
  dec -> {
    out = ws_encode_frame(true, dec.frame.opcode, false, [], dec.frame.payload) else #wsProtocolError -> [];
    out.len
  },
};

prepare_grpc(n: int) -> GrpcBenchIn {
  pb: [int] = grpc_pb_varint_field(1, 7)
    else (#protoInvalidTag | #protoInvalidWireType | #protoVarintOverflow) -> [];
  one: [int] = grpc_encode_frame(false, pb, 65536) else #grpcResourceExhausted -> [];
  wire = loop i {
    initial .acc: [int] = [];
    while i < n;
    acc' = http_append_bytes(acc, one);
  }.acc;
  GrpcBenchIn(
    route: GrpcRoute(service: http_str_bytes("ArenaService"), method: http_str_bytes("StreamSum")),
    wire:,
  )
}

bench_grpc(inp: GrpcBenchIn) -> int = match grpc_decode_stream(inp.wire, 65536) {
  (#incomplete | #grpcInternal | #grpcResourceExhausted) -> -1,
  msgs -> {
    out = grpc_dispatch(inp.route, msgs);
    pl: [int] = out.responses[0] else #outOfBounds -> [];
    fr = grpc_encode_frame(false, pl, 65536) else #grpcResourceExhausted -> [];
    fr.len + msgs.len
  },
};

prepare_ws_reject(n: int) -> [int] = for i in 0..<n {
  if i == 0 then 0x81 else if i == 1 then 0x05 else 65
};

bench_ws_reject_o1(wire: [int]) -> int = match ws_decode_frame(wire, 0, true, 65536) {
  #wsProtocolError -> -7,
  (#incomplete | #payloadTooLarge) -> -2,
  _ -> 1,
};

main() -> int = 0;
"#;

fn compile_bench_module() -> Res<(JitModule, Interner)> {
    let dir = TempBenchDir::new()?;
    let entry = dir.0.join("bench_entry.zed");
    fs::write(&entry, BENCH_DRIVER)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(!ws.has_errors(), "{:?}", ws.diagnostics);
    let linked = link_workspace_to_source(&ws);

    let mut interner = Interner::new();
    let staged = compile_unit_interleaved_with_mode(
        FileId(0),
        &linked,
        zed_check::intrinsics::IntrinsicCheckConfig::default(),
        &mut interner,
        StageLimits::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        staged.parsed.errors.is_empty(),
        "{:?}",
        staged.parsed.errors
    );
    assert!(
        staged.resolved.errors.is_empty(),
        "{:?}",
        staged.resolved.errors
    );
    assert!(!staged.typed.has_errors(), "{:?}", staged.typed.diags);
    let elab = staged.elaborated.ok_or("missing elaborated module")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: AtomTable::from_interner(&mut interner),
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, interner))
}

fn measure_linear(
    jit: &JitModule,
    ctx: &mut RtContext,
    prep: SymId,
    entry: SymId,
    base: usize,
    name: &str,
) -> Res<ScalingReport> {
    let small_in = jit.call_by_name_owned(prep, ctx, &[&OwnedWord::int(i64::try_from(base)?)])?;
    let large_in =
        jit.call_by_name_owned(prep, ctx, &[&OwnedWord::int(i64::try_from(8 * base)?)])?;
    let inputs = [small_in, large_in];
    let base_live = ctx.heap.live_objects();

    let rep = check_scaling(
        name,
        base,
        3,
        |n| usize::from(n != base),
        |&idx| {
            let res = jit.call_by_name_owned(entry, ctx, &[&inputs[idx]]);
            assert!(res.is_ok(), "[{name}] JIT bench call failed");
            let val = if let Ok(out) = res {
                let v = out
                    .as_ref(&ctx.heap)
                    .ok()
                    .and_then(|w| w.as_word().as_int());
                assert!(ctx.heap.release(out).is_ok(), "[{name}] release failed");
                v
            } else {
                None
            };
            assert!(
                val.is_some_and(|v| v > 0),
                "[{name}] invalid output {val:?}"
            );
            assert_eq!(
                ctx.heap.live_objects(),
                base_live,
                "[{name}] heap leak during measured call"
            );
            black_box(val)
        },
    )?;

    for w in inputs {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "[{name}] fixture leak");
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r10_http_arena_scaling] {}: work={:.3}x ({} -> {} instr), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "[{name}] work ratio {:.3}x > {PREFERRED_RATIO}x",
        rep.work_ratio
    );
    assert!(
        rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "[{name}] bytes ratio {:?} > {PREFERRED_RATIO}x",
        rep.bytes_ratio
    );
    Ok(rep)
}

fn measure_o1_reject(jit: &JitModule, ctx: &mut RtContext, prep: SymId, entry: SymId) -> Res<()> {
    const BASE: usize = 1024;
    let small_in = jit.call_by_name_owned(prep, ctx, &[&OwnedWord::int(BASE as i64)])?;
    let large_in = jit.call_by_name_owned(prep, ctx, &[&OwnedWord::int((8 * BASE) as i64)])?;
    let inputs = [small_in, large_in];
    let base_live = ctx.heap.live_objects();

    let rep = check_scaling(
        "r10_ws_unmasked_reject_o1_1024_to_8192",
        BASE,
        5,
        |n| usize::from(n != BASE),
        |&idx| {
            let mut acc = 0i64;
            for _ in 0..64 {
                let res = jit.call_by_name_owned(entry, ctx, &[&inputs[idx]]);
                assert!(res.is_ok(), "ws reject call failed");
                if let Ok(out) = res {
                    let v = out
                        .as_ref(&ctx.heap)
                        .ok()
                        .and_then(|w| w.as_word().as_int());
                    assert_eq!(v, Some(-7));
                    assert!(
                        ctx.heap.release(out).is_ok(),
                        "release reject result failed"
                    );
                    acc = acc.wrapping_add(-7);
                }
            }
            assert_eq!(ctx.heap.live_objects(), base_live);
            black_box(acc)
        },
    )?;

    for w in inputs {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r10_http_arena_scaling] {}: work={:.3}x ({} -> {} instr), bytes={} -> {} B",
        rep.name, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_small, rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: O1_MAX_RATIO,
    })?;
    Ok(())
}

fn assert_negative_controls(r_h1: &ScalingReport, r_ws: &ScalingReport) -> Res<()> {
    let quad_err = check_scaling(
        "r10_http_arena_neg_ctrl_quadratic",
        96,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(ratio >= HARD_LIMIT_RATIO);
            eprintln!("[r10_http_arena_scaling] neg_ctrl_quadratic caught: {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    assert!(
        matches!(
            r_h1.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating HTTP/1.1 workload must trigger UnexpectedAllocation under ExpectZero"
    );
    assert!(
        matches!(
            r_ws.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear WebSocket codec must trigger SublinearLimitExceeded under Sublinear(2.0)"
    );
    Ok(())
}

#[test]
fn r10_http_arena_pmu_scaling_and_negative_controls() -> Res<()> {
    let (jit, names) = compile_bench_module()?;
    let sym =
        |n: &str| -> Res<SymId> { names.get(n).ok_or_else(|| format!("missing `{n}`").into()) };
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. HTTP/1.1 pipelined request parsing + radix routing + response serialization (`32 -> 256` reqs)
    let r_h1 = measure_linear(
        &jit,
        &mut ctx,
        sym("prepare_h1")?,
        sym("bench_h1")?,
        32,
        "r10_http1_parse_route_serialize_32_to_256",
    )?;
    // 2. HPACK + HTTP/2 multiplexed frame decoding + response encoding (`32 -> 256` streams)
    let _r_h2 = measure_linear(
        &jit,
        &mut ctx,
        sym("prepare_h2")?,
        sym("bench_h2")?,
        32,
        "r10_http2_hpack_multiplex_32_to_256",
    )?;
    // 3. WebSocket (RFC 6455) masked frame decode + unmasked encode (`1024 -> 8192` bytes)
    let r_ws = measure_linear(
        &jit,
        &mut ctx,
        sym("prepare_ws")?,
        sym("bench_ws")?,
        1024,
        "r10_websocket_masked_codec_1024_to_8192",
    )?;
    // 4. gRPC 5-byte length-prefixed framing + Protobuf decode + dispatch (`64 -> 512` frames)
    let _r_grpc = measure_linear(
        &jit,
        &mut ctx,
        sym("prepare_grpc")?,
        sym("bench_grpc")?,
        64,
        "r10_grpc_framing_proto_dispatch_64_to_512",
    )?;
    // 5. Zero-allocation O(1) WebSocket unmasked-frame rejection (`1024 -> 8192` bytes)
    measure_o1_reject(
        &jit,
        &mut ctx,
        sym("prepare_ws_reject")?,
        sym("bench_ws_reject_o1")?,
    )?;
    // 6. Negative controls proving every scaling check fires cleanly
    assert_negative_controls(&r_h1, &r_ws)
}
