//! Idiomatic zero-magic audit for `zed/lib/net.zed` and
//! `zed/lib/net/{http1,http1_multipart,http2,hpack,hpack_huffman,http3,qpack_static,quic_frame,router}.zed`:
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! zero live heap objects under `ZED_RT_ASSERT_UNIQUE=1`, and Core-0 hardware-PMU `1x -> 8x` scaling
//! with fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn link_net_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed_idiom_net_{tag}_{}_{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    let net_dst = dir.join("net");
    fs::create_dir_all(&net_dst)?;
    let lib_src = repo_root().join("zed/lib");
    fs::copy(lib_src.join("zed.manifest"), dir.join("zed.manifest"))?;
    fs::copy(lib_src.join("net.zed"), dir.join("net.zed"))?;
    for ent in fs::read_dir(lib_src.join("net"))? {
        let ent = ent?;
        let p = ent.path();
        if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(&p, net_dst.join(ent.file_name()))?;
        }
    }
    let entry = dir.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

struct CompiledMod {
    jit: JitModule,
    fids: Vec<(String, FuncId)>,
}

impl CompiledMod {
    fn compile_file(rel_from_repo: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let p = repo_root().join(rel_from_repo);
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&p, &pkg)?;
        assert!(!ws.has_errors(), "{rel_from_repo}: {:?}", ws.diagnostics);
        Self::compile_source(rel_from_repo, &link_workspace_to_source(&ws), names)
    }

    fn compile_driver(tag: &str, entry_src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let src = link_net_driver(tag, entry_src)?;
        Self::compile_source(tag, &src, names)
    }

    fn compile_source(label: &str, src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?}",
            unit.staged.parsed.errors,
            unit.staged.resolved.errors
        );
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let mut fids = Vec::with_capacity(names.len());
        for &nm in names {
            let sym = unit
                .interner
                .get(nm)
                .ok_or_else(|| format!("missing `{nm}`"))?;
            let fid = res
                .residual_module
                .funcs
                .iter_enumerated()
                .find_map(|(id, f)| (f.name == sym).then_some(id))
                .ok_or_else(|| format!("missing residual func `{nm}`"))?;
            fids.push((nm.to_string(), fid));
        }
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, fids })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        self.fids
            .iter()
            .find_map(|(n, id)| (n == name).then_some(*id))
            .ok_or_else(|| format!("missing `{name}`").into())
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

fn call_and_release(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit
        .call_func_owned(fid, ctx, args)
        .unwrap_or_else(|e| unreachable!("JIT call failed: {e:?}"));
    let tag = out.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload());
    assert!(ctx.heap.release(out).is_ok());
    black_box(tag)
}

fn run_4way_src(tag: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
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
    assert!(rep.max_check_executions <= 1);
    Ok(())
}

fn run_4way_driver(tag: &str, entry_src: &str, want: &str) -> TestRes {
    let src = link_net_driver(tag, entry_src)?;
    run_4way_src(tag, &src, want)
}

#[test]
fn audit_4way_idiom_net_http1_multipart_and_core() -> TestRes {
    let p = repo_root().join("zed/lib/net.zed");
    let ws = load_workspace_from_file(
        &p,
        &PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(!ws.has_errors());
    run_4way_src(
        "idiom_net_core_4way",
        &link_workspace_to_source(&ws),
        "int:11",
    )?;

    run_4way_driver(
        "idiom_http1_4way",
        r#"
import net.http1.{H1ChunkedOut, http1_decode_chunked, http1_serialize_response};
import net.http_types.{HttpResponse};
local sb(s: Utf8String) -> [int] = for i in 0..<s.byte_len { s.byte_at(i) else #outOfBounds -> 0 };
main() -> int {
  ok_ch = match http1_decode_chunked(sb("4\r\nTEST\r\n0\r\n\r\n"), 0, 64) {
    H1ChunkedOut(body:, consumed:) -> if body.len == 4 && consumed == 14 then 1 else 0,
    _ -> 0,
  };
  ok_st = match http1_serialize_response(HttpResponse(status: 200, body: sb("ok")), false) {
    #badRequest -> 0,
    wire -> if wire.len > 20 then 1 else 0,
  };
  ok_bad_st = match http1_serialize_response(HttpResponse(status: 99), false) {
    #badRequest -> 1,
    _ -> 0,
  };
  ok_ch + ok_st * 2 + ok_bad_st * 4
}
"#,
        "int:7",
    )?;

    run_4way_driver(
        "idiom_http1_multipart_4way",
        r#"
import net.http1_multipart.{
  http1_extract_boundary,
  http1_parse_multipart,
  http1_stream_upload_stats,
};
import net.http_types.{ByteSpan};
local sb(s: Utf8String) -> [int] = for i in 0..<s.byte_len { s.byte_at(i) else #outOfBounds -> 0 };
main() -> int {
  ct = sb("multipart/form-data; boundary=abc123");
  bnd = http1_extract_boundary(ct, ByteSpan(off: 0, len: ct.len)) else #badRequest -> [];
  body = sb("--abc123\r\nContent-Disposition: form-data; name=\"f\"\r\n\r\nhello\r\n--abc123--");
  parts = http1_parse_multipart(body, bnd, 8) else _ -> [];
  st = http1_stream_upload_stats(body, parts);
  if bnd.len == 6 && parts.len == 1 && st.total_bytes == 5 && st.part_count == 1 then 1 else 0
}
"#,
        "int:1",
    )
}

#[test]
fn audit_4way_idiom_http2_hpack_http3_quic_router() -> TestRes {
    run_4way_driver(
        "idiom_http2_hpack_4way",
        r#"
import net.hpack.{hpack_decode, hpack_encode};
import net.http2.{
  H2DecodeOut,
  H2_SETTINGS,
  h2_conn_new,
  h2_decode_frame,
  h2_encode_frame,
  h2_settings_frame,
};
import net.http_types.{HttpHeader, http_str_bytes};
main() -> int {
  c0 = h2_conn_new();
  eh = hpack_encode(c0.hpack_enc, [HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("GET"))], true);
  ok_hp = match hpack_decode(c0.hpack_dec, eh.wire, 16) {
    #hpackError -> 0,
    dec -> if dec.headers.len == 1 then 1 else 0,
  };
  sf = h2_settings_frame([(4, 65535)], false);
  w = h2_encode_frame(sf, 16384) else _ -> [];
  ok_f = match h2_decode_frame(w, 0, 16384) {
    H2DecodeOut(frame:, next_off:) -> if frame.frame_type == H2_SETTINGS && next_off == 15 then 1 else 0,
    _ -> 0,
  };
  if ok_hp == 1 && ok_f == 1 then 1 else 0
}
"#,
        "int:1",
    )?;

    run_4way_driver(
        "idiom_http3_qpack_quic_4way",
        r#"
import net.http3.{
  H3QuicMessage,
  H3Settings,
  h3_decode_message_quic,
  h3_decode_settings,
  h3_encode_message_quic,
  h3_encode_settings,
  qpack_table_new,
};
import net.http_types.{HttpHeader, http_str_bytes};
main() -> int {
  sw = h3_encode_settings(H3Settings(qpack_max_table_capacity: 512, max_field_section_size: 4096, qpack_blocked_streams: 2));
  ok_s = match h3_decode_settings(sw) {
    H3Settings(qpack_max_table_capacity:, max_field_section_size:, qpack_blocked_streams:) ->
      if qpack_max_table_capacity == 512 && max_field_section_size == 4096 && qpack_blocked_streams == 2 then 1 else 0,
    _ -> 0,
  };
  ok_bad_s = match h3_decode_settings([0x02, 0x00]) { #h3SettingsError -> 1, _ -> 0 };
  tbl = qpack_table_new(4096);
  hs = [HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("GET"))];
  pkt = h3_encode_message_quic([1, 2, 3, 4], 7, 0, tbl, hs, http_str_bytes("hi"), true) else _ -> [];
  ok_msg = match h3_decode_message_quic(tbl, pkt, 4) {
    H3QuicMessage(stream_id:, headers:, body:) ->
      if stream_id == 0 && headers.len == 1 && body.len == 2 then 1 else 0,
    _ -> 0,
  };
  ok_s + ok_bad_s * 2 + ok_msg * 4
}
"#,
        "int:7",
    )?;

    run_4way_driver(
        "idiom_router_gzip_json_4way",
        r#"
import net.http_types.{ByteSpan};
import net.router.{gzip_compress, gzip_decompress, json_encode_message, router_method_id};
local sb(s: Utf8String) -> [int] = for i in 0..<s.byte_len { s.byte_at(i) else #outOfBounds -> 0 };
main() -> int {
  m_get = router_method_id(sb("GET"), ByteSpan(off: 0, len: 3));
  m_pat = router_method_id(sb("PATCH"), ByteSpan(off: 0, len: 5));
  gz = gzip_compress(sb("hello world"));
  dec = gzip_decompress(gz) else #badRequest -> [];
  js = json_encode_message("hi");
  ok_m = if m_get == 0 && m_pat == 6 then 1 else 0;
  ok_gz = if dec.len == 11 then 1 else 0;
  ok_js = if js.len == 16 then 1 else 0;
  ok_m + ok_gz * 2 + ok_js * 4
}
"#,
        "int:7",
    )
}

#[test]
fn audit_idiom_lib_net_http_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(n) MustAllocate: zed/lib/net.zed net_bench_http_bytes (2048 -> 16384 bytes)
    let net_mod = CompiledMod::compile_file("zed/lib/net.zed", &["net_bench_http_bytes"])?;
    let fid_net = net_mod.fid("net_bench_http_bytes")?;
    let rep_net = check_scaling_fresh(
        "idiom_net_bench_http_bytes_2048_to_16384",
        2048,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let tag = call_and_release(&net_mod.jit, fid_net, &mut ctx, &[&arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert!(matches!(rep_net.metric, WorkMetric::RetiredInstructions));
    rep_net.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_net.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_net.work_ratio <= LINEAR_CAP,
        "net_bench_http_bytes work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_net.work_ratio
    );

    // 2. O(n) MustAllocate: zed/lib/net/router.zed gzip_compress (512 -> 4096 bytes)
    let rt_mod = CompiledMod::compile_driver(
        "idiom_router_gzip_driver",
        r#"
import net.router.{gzip_compress};
bench_gzip_compress(data: [int]) -> [int] = gzip_compress(data);
main() -> int = 0;
"#,
        &["bench_gzip_compress"],
    )?;
    let fid_gz = rt_mod.fid("bench_gzip_compress")?;
    let rep_gz = check_scaling_fresh(
        "idiom_router_gzip_compress_512_to_4096",
        512,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let buf = alloc_bytes(&mut ctx, &vec![b'a'; n])
                .unwrap_or_else(|e| unreachable!("alloc_bytes failed: {e:?}"));
            (ctx, buf)
        },
        |(mut ctx, buf)| {
            let tag = call_and_release(&rt_mod.jit, fid_gz, &mut ctx, &[&buf]);
            assert!(ctx.heap.release(buf).is_ok());
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert!(matches!(rep_gz.metric, WorkMetric::RetiredInstructions));
    rep_gz.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_gz.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_gz.work_ratio <= LINEAR_CAP,
        "gzip_compress work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_gz.work_ratio
    );
    Ok(())
}

#[test]
fn audit_idiom_lib_net_http_o1_and_negative_controls() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 3. O(1) ExpectZero: zed/lib/net/hpack_huffman.zed hpack_decode_int on 1-byte prefix
    let hh_mod = CompiledMod::compile_driver(
        "idiom_hpack_int_o1",
        r#"
import net.hpack_huffman.{HpackIntOut, hpack_decode_int};
bench_hpack_int_o1(buf: [int]) -> int {
  match hpack_decode_int(buf, 0, 7) { HpackIntOut(value:, next_off:) -> value + next_off, _ -> -1 }
}
main() -> int = bench_hpack_int_o1([42]);
"#,
        &["bench_hpack_int_o1"],
    )?;
    let fid_hh = hh_mod.fid("bench_hpack_int_o1")?;
    let b_sm = alloc_bytes(&mut ctx, &[42u8; 64])?;
    let b_lg = alloc_bytes(&mut ctx, &[42u8; 512])?;
    let rep_o1 = check_scaling(
        "idiom_hpack_decode_int_o1_zero_alloc",
        64,
        3,
        |n| n == 64,
        |&is_sm| {
            let arg = if is_sm { &b_sm } else { &b_lg };
            let mut acc = 0u64;
            for _ in 0..256 {
                acc ^= call_and_release(&hh_mod.jit, fid_hh, &mut ctx, &[arg]);
            }
            black_box(acc)
        },
    )?;
    ctx.heap.release(b_sm)?;
    ctx.heap.release(b_lg)?;
    assert!(matches!(rep_o1.metric, WorkMetric::RetiredInstructions));
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Fail-closed negative control 1: WorkLimitExceeded (deliberate O(n^2))
    let neg_quad = check_scaling(
        "idiom_neg_ctrl_quadratic_work_limit",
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
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 5. Fail-closed negative control 2: UnexpectedAllocation under ExpectZero
    let neg_alloc = check_scaling(
        "idiom_neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
