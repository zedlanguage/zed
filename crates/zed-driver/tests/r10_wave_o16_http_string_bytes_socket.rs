//! Wave O16 integration & scaling suite:
//! 1. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `live_objects() == 0`) on record/range/bytes/string HTTP-style workloads
//!    and raw binary `netTcpSendBytes` / `netTcpRecvBytes` over live loopback TCP (including raw
//!    non-UTF-8 RFC 1952 GZIP magic bytes `0x1F 0x8B 0x08 0x00 ... 0xFF`).
//! 2. Fail-closed negative controls (missing `Socket` grant -> `#permissionDenied`, invalid handle ->
//!    `#notFound` / `#invalidLimit`, negative `max_bytes` -> `#invalidLimit`).
//! 3. `zed-benchkit` `1x -> 8x` linear scaling verification on compiled HTTP-style record/range/bytes
//!    parsing under `--profile bench-test -- --test-threads=1`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, WorkExpectation, WorkMetric, black_box,
    check_scaling,
};
use zed_check::intrinsics::IntrinsicCheckConfig;
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, PortCaps, RtContext};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(
    tag: &str,
    src: &str,
    cfg: &OracleConfig,
    mode: SyntaxMode,
    expected: &str,
) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, cfg, mode)?;
    assert_eq!(rep.kernel_canonical, expected, "{tag} kernel");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "{tag} pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, expected, "{tag} post-PE JIT");
    assert_eq!(rep.aot_canonical, expected, "{tag} AOT ELF");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF {} >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(rep.aot_size_bytes)
}

#[test]
fn wave_o16_binary_tcp_socket_gzip_4way_parity_and_negative_controls() -> TestRes {
    let dot_src = r#"
main() -> (int, int, int, int, int) {
  lis = netTcpListen("127.0.0.1:0") else _ -> -1;
  addr = netLocalAddr(lis) else _ -> "";
  cli = netTcpConnect(addr) else _ -> -1;
  srv = netTcpAccept(lis) else _ -> -1;
  raw = Bytes(31, 139, 8, 0, 0, 0, 0, 0, 0, 255);
  sent = netTcpSendBytes(cli, raw) else _ -> -1;
  got = netTcpRecvBytes(srv, 64) else _ -> Bytes();
  b0 = got[0] else _ -> -1;
  b1 = got[1] else _ -> -1;
  b9 = got[9] else _ -> -1;
  _c1 = netClose(cli) else _ -> #ok;
  _c2 = netClose(srv) else _ -> #ok;
  _c3 = netClose(lis) else _ -> #ok;
  (sent, got.len, b0, b1, b9)
}
"#;
    let net_caps = PortCaps::deny_all()
        .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
        .allow_net_connect(NetGrant::loopback_v4(PortRange::any()));
    let cfg = OracleConfig {
        port_caps: net_caps,
        ..OracleConfig::default()
    };
    let expected = "tuple:(int:10,int:10,int:31,int:139,int:255)";
    let elf_sz = assert_4way(
        "o16_tcp_bytes_gzip",
        dot_src,
        &cfg,
        SyntaxMode::DotAssign,
        expected,
    )?;
    eprintln!("o16_tcp_bytes_gzip stripped ELF: {elf_sz} B");

    // Negative controls: denied caps -> #permissionDenied; unknown handle -> #notFound;
    // negative max_bytes -> #invalidLimit.
    let deny_src = r#"
main() -> (bool, bool) {
  raw = Bytes(31, 139);
  d1 = match netTcpSendBytes(1, raw) { #permissionDenied -> true, _ -> false };
  d2 = match netTcpRecvBytes(1, 16) { #permissionDenied -> true, _ -> false };
  (d1, d2)
}
"#;
    let deny_cfg = OracleConfig {
        port_caps: PortCaps::deny_all(),
        ..OracleConfig::default()
    };
    assert_4way(
        "o16_tcp_bytes_deny",
        deny_src,
        &deny_cfg,
        SyntaxMode::DotAssign,
        "tuple:(bool:true,bool:true)",
    )?;

    let err_src = r#"
main() -> (bool, bool, bool) {
  raw = Bytes(1, 2, 3);
  e1 = match netTcpSendBytes(999, raw) { #notFound -> true, _ -> false };
  e2 = match netTcpRecvBytes(999, 16) { #notFound -> true, _ -> false };
  e3 = match netTcpRecvBytes(999, -1) { #invalidLimit -> true, _ -> false };
  (e1, e2, e3)
}
"#;
    assert_4way(
        "o16_tcp_bytes_err",
        err_src,
        &cfg,
        SyntaxMode::DotAssign,
        "tuple:(bool:true,bool:true,bool:true)",
    )?;
    Ok(())
}

#[test]
fn wave_o16_record_range_gamma_http_workload_4way_parity() -> TestRes {
    let src = r#"
struct ReqLine { z_minor: int, a_method: Utf8String, m_target: Utf8String, b_major: int }

parse_step(i: int) -> ReqLine =
  ReqLine(z_minor: i mod 2, a_method: "GET", m_target: "/plaintext", b_major: 1);

main() -> (int, int, Utf8String) {
  rng = 0..<64;
  sum = loop idx {
    initial .acc = 0;
    while idx < rng.len;
    i = rng[idx] else _ -> 0;
    rl = parse_step(i);
    acc' = acc + rl.b_major + rl.z_minor + rl.a_method.len + rl.m_target.len;
  }.acc;
  last = parse_step(7);
  (sum, last.z_minor, last.m_target)
}
"#;
    let cfg = OracleConfig::default();
    // 64 * (1 + 3 + 10) + 32 = 896 + 32 = 928
    assert_4way(
        "o16_record_range_http",
        src,
        &cfg,
        SyntaxMode::DotAssign,
        "tuple:(int:928,int:1,str:\"/plaintext\")",
    )?;
    Ok(())
}

#[test]
fn wave_o16_http_record_range_linear_scaling_1x_to_8x() -> TestRes {
    let src = r#"
struct ReqSpan { z_end: int, a_start: int, m_code: int, b_len: int }

bench_work(n: int) -> int {
  rng = 0..<n;
  loop idx {
    initial .acc = 0;
    while idx < rng.len;
    i = rng[idx] else _ -> 0;
    sp = ReqSpan(z_end: i + 16, a_start: i, m_code: 200, b_len: 16);
    acc' = acc + (sp.z_end - sp.a_start) + sp.m_code + sp.b_len;
  }.acc
}

main() -> int = bench_work(10);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved_with_mode(
        FileId(0),
        src,
        IntrinsicCheckConfig::default(),
        &mut interner,
        StageLimits::default(),
        SyntaxMode::DotAssign,
    )?;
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
    let sym: SymId = interner.intern("bench_work");

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "wave_o16_http_record_range",
        200,
        3,
        |n| n,
        |&n| {
            let out = jit
                .call_by_name_owned(sym, &mut ctx, &[&OwnedWord::int(n as i64)])
                .expect("jit bench_work");
            let v = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|w| w.as_word().as_int())
                .expect("int result");
            assert_eq!(v, (n as i64) * 232);
            ctx.heap.release(out).expect("release");
            black_box(v)
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= HARD_LIMIT_RATIO,
        "work ratio {:.3}x > {HARD_LIMIT_RATIO}x",
        rep.work_ratio
    );
    eprintln!(
        "wave_o16_http_record_range 1x->8x scaling: work={:.2}x ({} -> {} instr), bytes={:?}",
        rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio
    );
    Ok(())
}
