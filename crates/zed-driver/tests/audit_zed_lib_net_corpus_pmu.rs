//! Pre-v0.0.1 Pure-Zed audit for `zed/lib/net/**`, `zed/corpus/**`, and `zed/examples/**`:
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! HTTP/2 leak triage verification, and Core-0 hardware-PMU `1x -> 8x` scaling + fail-closed
//! negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, compile_source_with_mode,
    format_word_surface, link_workspace_to_source, load_workspace_from_file, verify_differential,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct CompiledMod {
    jit: JitModule,
    interner: Interner,
}

impl CompiledMod {
    fn compile(rel_from_repo: &str, extra: &str) -> Result<Self, Box<dyn Error>> {
        let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel_from_repo);
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&p, &pkg)?;
        assert!(!ws.has_errors(), "{rel_from_repo}: {:?}", ws.diagnostics);
        let mut src = link_workspace_to_source(&ws);
        if !extra.is_empty() {
            src.push('\n');
            src.push_str(extra);
        }
        Self::compile_source(rel_from_repo, &src)
    }

    fn compile_source(label: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let mut unit =
            compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            unit.staged.parsed.errors.is_empty()
                && unit.staged.resolved.errors.is_empty()
                && !unit.staged.typed.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?}",
            unit.staged.parsed.errors,
            unit.staged.resolved.errors
        );
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }

    fn surface(
        &self,
        ctx: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<String, Box<dyn Error>> {
        let sym = self.sym(name)?;
        let w = self.jit.call_by_name_owned(sym, ctx, args)?;
        let s = format_word_surface(ctx, w.as_ref(&ctx.heap)?, &self.interner);
        ctx.heap.release(w)?;
        Ok(s)
    }
}

fn alloc_bytes(ctx: &mut RtContext, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(bs.len());
    for &b in bs {
        elems.push(OwnedWord::from_scalar(Word::int(i64::from(b)))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn call_and_release(jit: &JitModule, sym: SymId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit.call_by_name_owned(sym, ctx, args).ok();
    let tag = out.as_ref().map_or(0u64, |w| {
        w.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload())
    });
    if let Some(w) = out {
        let _ = ctx.heap.release(w);
    }
    black_box(tag)
}

fn run_4way_file(tag: &str, rel_from_repo: &str, main_fn: &str, want: &str) -> TestRes {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel_from_repo);
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&p, &pkg)?;
    assert!(!ws.has_errors(), "{rel_from_repo}: {:?}", ws.diagnostics);
    let mut src = link_workspace_to_source(&ws);
    if !main_fn.is_empty() {
        src.push('\n');
        src.push_str(main_fn);
    }
    let rep = verify_differential(tag, &src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, want);
    assert_eq!(rep.jit_pre_pe_canonical, want);
    assert_eq!(rep.jit_post_pe_canonical, want);
    assert_eq!(rep.aot_canonical, want);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: aot_size={} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert!(
        rep.max_check_executions <= 1,
        "{tag}: max_check_executions={}",
        rep.max_check_executions
    );
    Ok(())
}

#[test]
fn audit_4way_net_router_http1_http2_quic_grpc_tls13() -> TestRes {
    run_4way_file(
        "audit_net_router_4way",
        "zed/lib/net/router.zed",
        r#"
local sb(s: Utf8String) -> [int] = for i in 0..<s.byte_len { s.byte_at(i) else #outOfBounds -> 0 };
main() -> int {
  r0 = Router();
  r1 = router_add(r0, 0, "/items/:id", 7);
  ok_m = match router_match(r1, 0, sb("/items/42")) {
    RouteMatch(handler_id:, params:, wildcard:) -> { _ = (params, wildcard); if handler_id == 7 then 1 else 0 },
    _ -> 0,
  };
  ok_trav = match static_confine_path(sb("/../etc/passwd")) { #forbidden -> 1, _ -> 0 };
  ok_m + ok_trav * 2
}
"#,
        "int:3",
    )?;

    run_4way_file(
        "audit_net_http1_4way",
        "zed/lib/net/http1.zed",
        r#"
local sb(s: Utf8String) -> [int] = for i in 0..<s.byte_len { s.byte_at(i) else #outOfBounds -> 0 };
main() -> int {
  ok_ch = match http1_decode_chunked(sb("2\r\nhi\r\n0\r\n\r\n"), 0, 64) {
    H1ChunkedOut(body:, consumed:) -> { _ = consumed; if body.len == 2 then 1 else 0 },
    _ -> 0,
  };
  ok_ch_neg = match http1_decode_chunked(sb("0\r\n\r\n"), -1, 64) { #badRequest -> 1, _ -> 0 };
  ok_bad = match http1_decode_chunked(sb("ZZ\r\n"), 0, 64) { #badRequest -> 1, _ -> 0 };
  ok_ch + ok_ch_neg * 2 + ok_bad * 4
}
"#,
        "int:7",
    )?;

    run_4way_file(
        "audit_net_http2_4way",
        "zed/lib/net/http2.zed",
        r#"
main() -> int {
  f = H2Frame(frame_type: H2_SETTINGS, flags: H2_FLAG_ACK, stream_id: 0, payload: []);
  enc = h2_encode_frame(f, 16384) else _ -> [];
  ok_dec = match h2_decode_frame(enc, 0, 16384) {
    H2DecodeOut(frame:, next_off:) -> if frame.flags == H2_FLAG_ACK && next_off == 9 then 1 else 0,
    _ -> 0,
  };
  bad_ping = [0, 0, 8, H2_PING, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0];
  ok_meta = match h2_decode_frame(bad_ping, 0, 16384) { #h2ProtocolError -> 1, _ -> 0 };
  ok_dec + ok_meta * 2
}
"#,
        "int:3",
    )?;

    run_4way_file(
        "audit_net_quic_4way",
        "zed/lib/net/quic_frame.zed",
        r#"
main() -> int {
  f = QuicFrame(frame_type: QUIC_FRAME_MAX_DATA, max_val: 4096);
  wire = quic_encode_frame(f) else _ -> [];
  match quic_decode_frame(wire, 0) {
    QuicFrameOut(frame:, next_off:) -> if frame.max_val == 4096 && next_off == wire.len then 1 else 0,
    _ -> 0,
  }
}
"#,
        "int:1",
    )?;

    run_4way_file(
        "audit_net_grpc_4way",
        "zed/lib/net/grpc.zed",
        r#"
main() -> int {
  f = grpc_encode_frame(false, [0x08, 0x2A], 1024) else _ -> [];
  msgs = grpc_decode_stream(f, 1024) else _ -> [];
  ok_st = if msgs.len == 1 && GRPC_OK == 0 && GRPC_INTERNAL == 13 then 1 else 0;
  fs = grpc_pb_decode_fields([0x08, 0x2A]) else _ -> [];
  ok_pb = if fs.len == 1 then 1 else 0;
  ok_st + ok_pb * 2
}
"#,
        "int:3",
    )?;

    run_4way_file(
        "audit_net_tls13_4way",
        "zed/lib/net/tls13.zed",
        "",
        "int:11",
    )?;

    Ok(())
}

#[test]
fn audit_4way_examples_and_corpus_parity() -> TestRes {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/examples/corpus_audit_pmu_bench.zed");
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&p, &pkg)?;
    assert!(!ws.has_errors(), "{:?}", ws.diagnostics);
    let src = link_workspace_to_source(&ws);
    let rep = verify_differential("audit_examples_corpus_4way", &src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(rep.max_check_executions <= 1);
    Ok(())
}

#[test]
fn audit_http2_leak_triage_match_zero_live_objects() -> TestRes {
    let extra = r#"
audit_h2_priority_idle_match() -> int {
  c0 = h2_conn_new();
  prio2 = H2Frame(frame_type: H2_PRIORITY, flags: 0, stream_id: 2, payload: [0, 0, 0, 0, 15]);
  c1 = match h2_conn_step(c0, prio2) {
    H2StepOut(conn:, replies:, ready_stream_id:) -> { _ = (replies, ready_stream_id); conn },
    _ -> c0,
  };
  hdr2 = H2Frame(frame_type: H2_HEADERS, flags: 5, stream_id: 2, payload: [0x82]);
  ok_even = match h2_conn_step(c1, hdr2) { #h2ProtocolError -> 1, _ -> 0 };
  rst2 = H2Frame(frame_type: H2_RST_STREAM, flags: 0, stream_id: 2, payload: [0, 0, 0, 0]);
  ok_rst = match h2_conn_step(c1, rst2) { #h2ProtocolError -> 1, _ -> 0 };
  big_set = H2Frame(frame_type: H2_SETTINGS, flags: 0, stream_id: 0, payload: [0, 1, 0x7F, 0xFF, 0xFF, 0xFF]);
  c2 = match h2_conn_step(c0, big_set) {
    H2StepOut(conn:, replies:, ready_stream_id:) -> { _ = (replies, ready_stream_id); conn },
    _ -> c0,
  };
  ok_cap = if c2.hpack_enc.max_size <= c2.max_header_block_bytes then 1 else 0;
  ok_even + ok_rst * 2 + ok_cap * 4
}
"#;
    let lib = CompiledMod::compile("zed/lib/net/http2.zed", extra)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(
        lib.surface(&mut ctx, "audit_h2_priority_idle_match", &[])?,
        "7"
    );
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "match-based h2_conn_step must leave 0 live heap objects"
    );
    Ok(())
}

#[test]
fn audit_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. O(n) MustAllocate: HTTP/1.1 chunked body decode (64 -> 512 chunks)
    let h1 = CompiledMod::compile("zed/lib/net/http1.zed", "")?;
    let sym_ch = h1.sym("http1_decode_chunked")?;
    let zero = OwnedWord::int(0);
    let cap = OwnedWord::int(65_536);
    let mk_chunks = |k: usize| -> Vec<u8> {
        let mut out = Vec::with_capacity(k * 9 + 5);
        for _ in 0..k {
            out.extend_from_slice(b"4\r\nabcd\r\n");
        }
        out.extend_from_slice(b"0\r\n\r\n");
        out
    };
    let c_sm = alloc_bytes(&mut ctx, &mk_chunks(64))?;
    let c_lg = alloc_bytes(&mut ctx, &mk_chunks(512))?;
    let rep_h1 = check_scaling(
        "http1_decode_chunked_linear_64_to_512",
        64,
        3,
        |n| n == 64,
        |&is_sm| {
            let b = if is_sm { &c_sm } else { &c_lg };
            call_and_release(&h1.jit, sym_ch, &mut ctx, &[b, &zero, &cap])
        },
    )?;
    ctx.heap.release(c_sm)?;
    ctx.heap.release(c_lg)?;
    assert!(matches!(rep_h1.metric, WorkMetric::RetiredInstructions));
    rep_h1.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_h1.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_h1.work_ratio <= LINEAR_CAP,
        "http1 chunked work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_h1.work_ratio
    );

    // 2. O(n) ExpectZero: Corpus #05 Kadane kernel (1000 -> 8000)
    let ex = CompiledMod::compile("zed/examples/corpus_audit_pmu_bench.zed", "")?;
    let sym_kadane = ex.sym("corpus_kadane_max")?;
    let n_sm = OwnedWord::int(1000);
    let n_lg = OwnedWord::int(8000);
    let rep_kadane = check_scaling(
        "corpus_kadane_zero_alloc_1000_to_8000",
        1000,
        3,
        |n| n == 1000,
        |&is_sm| {
            let arg = if is_sm { &n_sm } else { &n_lg };
            call_and_release(&ex.jit, sym_kadane, &mut ctx, &[arg])
        },
    )?;
    assert!(matches!(rep_kadane.metric, WorkMetric::RetiredInstructions));
    rep_kadane.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_kadane.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_kadane.work_ratio <= LINEAR_CAP,
        "kadane work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_kadane.work_ratio
    );

    // 3. O(1) ExpectZero: TLS 1.3 record header validation independent of n
    let tls = CompiledMod::compile("zed/lib/net/tls13.zed", "")?;
    let sym_hdr = tls.sym("tls_check_header")?;
    let t_true = OwnedWord::from_scalar(Word::bool(true))?;
    let w37 = OwnedWord::int(37);
    let w23 = OwnedWord::int(23);
    let w3 = OwnedWord::int(3);
    let w0 = OwnedWord::int(0);
    let w32 = OwnedWord::int(32);
    let rep_o1 = check_scaling(
        "tls13_check_header_o1_zero_alloc",
        64,
        3,
        |n| n,
        |&_n| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc ^= call_and_release(
                    &tls.jit,
                    sym_hdr,
                    &mut ctx,
                    &[&t_true, &t_true, &w37, &w23, &w3, &w3, &w0, &w32],
                );
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep_o1.metric, WorkMetric::RetiredInstructions));
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Fail-closed negative control 1: WorkLimitExceeded (deliberate O(n^2))
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work_limit",
        100,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {neg_quad:?}"
    );

    // 5. Fail-closed negative control 2: UnexpectedAllocation under ExpectZero
    let neg_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation for Vec::collect under ExpectZero"
    );

    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
