//! Hardware-PMU `1x -> 8x` scaling benchmark for `zed/lib/net/tcp_ip_stack.zed` bijective binary
//! grammar packet encode/decode/step throughput:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-driver --test r7_tcp_ip_stack_grammar_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const PREFERRED: f64 = 9.0;
const HARD_CAP: f64 = 10.5;

#[test]
fn tcp_ip_stack_binary_grammar_scales_linearly_1x_to_8x() -> BenchRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .ok_or("workspace root not found")?;
    let base = fs::read_to_string(root.join("zed/lib/net/tcp_ip_stack.zed"))?;
    let without_main = base
        .split("/// Executes the end-to-end TCP/IP DAYTIME exchange.")
        .next()
        .ok_or("missing main marker")?;
    let bench_src = format!(
        r#"{without_main}
bench_daytime_batch(count: int) -> int {{
  client_ip = ipv4(10, 0, 0, 1);
  server_ip = ipv4(10, 0, 0, 2);
  services = {{ 13 -> daytime_receive }};
  r = loop i {{
    initial .acc = 0;
    while i < count;
    req = encode_tcp_ip_packet(
      client_ip, server_ip, 49152, 13, 1000 + i, 1, bitOr(TCP_ACK, TCP_PSH), 65535, "TIME?\n".bytes(),
    );
    resp = tcp_ip_step(services, req) else (#ignored | #badPacket | #badChecksum) -> Bytes();
    acc' = acc + resp.len;
  }};
  r.acc
}}
main() -> int = bench_daytime_batch(1);
"#
    );

    let unit = compile_source_with_mode(
        "tcp_ip_bench.zed",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let batch_sym = unit
        .interner
        .get("bench_daytime_batch")
        .ok_or("missing bench_daytime_batch")?;

    let mut rt = RtContext::new(4096);
    let arg_small = OwnedWord::int(25);
    let arg_large = OwnedWord::int(200);
    let report = check_scaling(
        "r7_tcp_ip_stack_daytime_batch",
        25,
        5,
        |n| (n, usize::from(n != 25)),
        |&(n, slot)| {
            let arg = if slot == 0 { &arg_small } else { &arg_large };
            let out = jit
                .call_by_name_owned(batch_sym, &mut rt, &[arg])
                .expect("JIT call succeeds");
            let v = out.as_int().expect("int result");
            rt.heap.release(out).expect("release ok");
            assert_eq!(v, (n as i64) * 69);
            assert_eq!(rt.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    eprintln!(
        "[r7_tcp_ip_stack_grammar_scaling] work={:.2}x ({} -> {}) bytes={:?} ({} -> {} B)",
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= PREFERRED,
        "work ratio {:.2}x > {PREFERRED:.2}x",
        report.work_ratio
    );
    let br = report.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(br <= HARD_CAP, "bytes ratio {br:.2}x > {HARD_CAP:.2}x");

    // Negative control: quadratic O(n^2) work must fail the 8x check cleanly.
    let neg = check_scaling(
        "r7_tcp_ip_stack_neg_quadratic",
        30,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for a in 0..n {
                for b in 0..n {
                    s = s.wrapping_add((a ^ b) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "negative control must reject O(n^2) work: {neg:?}"
    );
    Ok(())
}
