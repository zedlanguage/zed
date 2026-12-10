//! Pinned hardware-PMU `1x -> 8x` scaling suite for the `zed/selfhost/zedc/` port
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) CLI argument parsing (`N = 32 -> 256`).
//! 2. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `lsp_json` frame decode + RFC-8259 JSON parse (`N = 32 -> 256`).
//! 3. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `merge_driver` 3-way declaration merge (`N = 8 -> 64`).
//! 4. Constant `O(1)` (`<= 1.5x`, `ExpectZero`) `integer_samples_value` ranked lookup on a size-`N`
//!    finite `IntegerSamples` table (`N = 64 -> 512`).
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` all fail closed.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zedc/helpers.rs"]
mod helpers;

use std::error::Error;
use std::fmt::Write as _;

use helpers::{Oracle, strs_val};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_driver::kernel_to_word;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const LINEAR_GLUE: &str = r#"//! Linear `O(N)` scaling probes for `zedc` CLI parsing, `lsp_json`, and `merge_driver`.
import zedc.lsp_json.{lsp_json_as_arr, lsp_parse_json, read_lsp_frame_at};
import zedc.merge_driver.{merge_three_way_sources};
import zedc.zedc_lib_parse.{parse_cli_args};

/// Parses a `zedc run app.zed -- <n args>` invocation in `O(n)` time.
probe_cli_parse(argv: [Utf8String]) -> int = match parse_cli_args(argv) {
  #ok(cli) -> match cli.command { #run(r) -> r.args.len, _ -> -1 },
  #err(_) -> -1,
};

/// Decodes one LSP frame and parses its `N`-element JSON array in `O(n)` time.
probe_lsp_json(framed: Utf8String) -> int = match read_lsp_frame_at(framed, 0) {
  #ok(pair) -> {
    (body, _) = pair;
    match lsp_parse_json(body) {
      #ok(doc) -> match lsp_json_as_arr(doc, doc.root) { #none -> -1, xs -> xs.len },
      #err(_) -> -1,
    }
  },
  _ -> -1,
};

/// Runs 3-way declaration-level merge over `N` clean declarations in `O(n)` time.
probe_merge(base: Utf8String, ours: Utf8String, theirs: Utf8String) -> int = match merge_three_way_sources(
  base,
  ours,
  theirs,
  #dotAssign,
) {
  #ok(res) -> if res.conflicts == 0 then res.merged_decls else -1,
  #err(_) -> -1,
};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

const CONST_LOOKUP_GLUE: &str = r#"//! `O(1)` zero-allocation ranked sample lookup probe for `zedc.info_and_test.property`.
import zedc.info_and_test.property.{IntegerSamples, integer_samples_value};

/// Setup builder creating a finite `IntegerSamples` table of length `n` (`[1, 2, ..., n]`).
bench_samples(n: int) -> IntegerSamples {
  fin = loop i {
    initial .acc: [int] = [];
    while i < n;
    acc' = acc.push(i + 1);
  }.acc;
  IntegerSamples(finite: fin, first: 0, step: 1, count: n, origin: 0)
}

/// `O(1)` zero-allocation ranked lookup returning the concrete sample value at `rank`.
probe_sample_lookup(samples: IntegerSamples, rank: int) -> int {
  integer_samples_value(samples, rank)
}

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

fn build_cli_argv(n: usize) -> Value {
    let mut items: Vec<String> = Vec::with_capacity(n + 4);
    items.push("zedc".to_owned());
    items.push("run".to_owned());
    items.push("app.zed".to_owned());
    items.push("--".to_owned());
    for i in 0..n {
        items.push(format!("arg_{i}"));
    }
    let refs: Vec<&str> = items.iter().map(String::as_str).collect();
    strs_val(&refs)
}

fn build_framed_json_array(n: usize) -> String {
    let mut body = String::with_capacity(n * 8 + 4);
    body.push('[');
    for i in 0..n {
        if i > 0 {
            body.push(',');
        }
        let _ = write!(body, "{i}");
    }
    body.push(']');
    format!("Content-Length: {}\r\n\r\n{body}", body.len())
}

fn build_merge_inputs(n: usize) -> (String, String, String) {
    let mut base = String::with_capacity(n * 32);
    let mut ours = String::with_capacity(n * 36);
    let mut theirs = String::with_capacity(n * 36);
    for i in 0..n {
        let _ = writeln!(base, "f_{i}(x: int) -> int = x + {i};");
        if i % 2 == 0 {
            let _ = writeln!(ours, "f_{i}(x: int) -> int = x + {};", i + 1);
            let _ = writeln!(theirs, "f_{i}(x: int) -> int = x + {i};");
        } else {
            let _ = writeln!(ours, "f_{i}(x: int) -> int = x + {i};");
            let _ = writeln!(theirs, "f_{i}(x: int) -> int = x + {};", i + 2);
        }
    }
    (base, ours, theirs)
}

fn alloc_val(rt: &mut RtContext, val: &Value) -> Result<OwnedWord, Box<dyn Error>> {
    Ok(kernel_to_word(rt, val)?)
}

fn measure(
    sh: &Oracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = sh.sym(fn_name)?;
    let pick = |n: usize| if n == small_n { args[0] } else { args[1] };
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(label, small_n, reps, pick, |a| {
        let v = sh
            .call_sym_owned(sym, rt, a)
            .ok()
            .and_then(|out| {
                let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                let _ = rt.heap.release(out);
                iv
            })
            .unwrap_or(-1);
        assert!(v > 0, "{fn_name} returned {v}");
        black_box(v)
    })?;
    eprintln!(
        "[r8_selfhost_port_zedc_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio < HARD_CAP,
        "{label} work {:.2}x >= {HARD_CAP}x",
        rep.work_ratio
    );
    Ok(rep)
}

fn check_linear(
    sh: &Oracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> BenchRes {
    let rep = measure(sh, rt, label, fn_name, small_n, args)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED,
        "{label} work {:.2}x > {PREFERRED}x",
        rep.work_ratio
    );
    if let Some(b) = rep.bytes_ratio {
        assert!(b <= PREFERRED, "{label} bytes {b:.2}x > {PREFERRED}x");
    }
    Ok(())
}

fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> BenchRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_zedc_cli_parse_and_lsp_json_linear_must_allocate() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let sh = Oracle::compile_staged(
        "scaling_zedc_cli_json",
        LINEAR_GLUE,
        &["probe_cli_parse", "probe_lsp_json"],
    )?;
    let mut rt = RtContext::default();
    let cli_s = alloc_val(&mut rt, &build_cli_argv(small_n))?;
    let cli_l = alloc_val(&mut rt, &build_cli_argv(small_n * 8))?;
    check_linear(
        &sh,
        &mut rt,
        &format!("zedc_cli_parse_{small_n}_to_{}", small_n * 8),
        "probe_cli_parse",
        small_n,
        [&[&cli_s][..], &[&cli_l][..]],
    )?;

    let j_s = alloc_val(&mut rt, &Value::Str(build_framed_json_array(small_n)))?;
    let j_l = alloc_val(&mut rt, &Value::Str(build_framed_json_array(small_n * 8)))?;
    check_linear(
        &sh,
        &mut rt,
        &format!("zedc_lsp_json_{small_n}_to_{}", small_n * 8),
        "probe_lsp_json",
        small_n,
        [&[&j_s][..], &[&j_l][..]],
    )?;
    release_all(&mut rt, vec![cli_s, cli_l, j_s, j_l])
}

#[test]
fn scaling_zedc_merge_driver_linear_must_allocate() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 4 } else { 8 };
    let sh = Oracle::compile_staged("scaling_zedc_merge", LINEAR_GLUE, &["probe_merge"])?;
    let mut rt = RtContext::default();
    let (bs, os, ts) = build_merge_inputs(small_n);
    let (bl, ol, tl) = build_merge_inputs(small_n * 8);
    let w_bs = alloc_val(&mut rt, &Value::Str(bs))?;
    let w_os = alloc_val(&mut rt, &Value::Str(os))?;
    let w_ts = alloc_val(&mut rt, &Value::Str(ts))?;
    let w_bl = alloc_val(&mut rt, &Value::Str(bl))?;
    let w_ol = alloc_val(&mut rt, &Value::Str(ol))?;
    let w_tl = alloc_val(&mut rt, &Value::Str(tl))?;
    check_linear(
        &sh,
        &mut rt,
        &format!("zedc_merge_driver_{small_n}_to_{}", small_n * 8),
        "probe_merge",
        small_n,
        [&[&w_bs, &w_os, &w_ts][..], &[&w_bl, &w_ol, &w_tl][..]],
    )?;
    release_all(&mut rt, vec![w_bs, w_os, w_ts, w_bl, w_ol, w_tl])
}

#[test]
fn scaling_zedc_sample_lookup_constant_expect_zero() -> BenchRes {
    let small_n = 64;
    let large_n = small_n * 8;
    let sh = Oracle::compile_staged(
        "scaling_zedc_lookup",
        CONST_LOOKUP_GLUE,
        &["bench_samples", "probe_sample_lookup"],
    )?;
    let mut rt = RtContext::default();
    let sp_s = sh.call_owned(&mut rt, "bench_samples", &[&OwnedWord::int(small_n as i64)])?;
    let sp_l = sh.call_owned(&mut rt, "bench_samples", &[&OwnedWord::int(large_n as i64)])?;
    let rk_s = OwnedWord::int((small_n - 1) as i64);
    let rk_l = OwnedWord::int((large_n - 1) as i64);
    let rep = measure(
        &sh,
        &mut rt,
        &format!("zedc_sample_lookup_{small_n}_to_{large_n}"),
        "probe_sample_lookup",
        small_n,
        [&[&sp_s, &rk_s][..], &[&sp_l, &rk_l][..]],
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(&mut rt, vec![sp_s, sp_l])
}

#[test]
fn scaling_zedc_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_zedc_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r8_zedc_neg_alloc",
        32,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..n).map(|i| i as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling(
        "r8_zedc_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| {
            let mut sum = 0_i64;
            for &x in v {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
