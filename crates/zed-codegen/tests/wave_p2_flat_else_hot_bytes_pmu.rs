//! Hardware-PMU `1x -> 8x` scaling benchmarks and quadratic negative control for Wave P2
//! (`FusedElse` guarded prefix, `HOT_HELPER_MAX_NODES = 256`, straight-line chain forwarding,
//! and `ObjTag::BytesBuf` fast paths).
//!
//! Run on Core 0 with:
//! `ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test -p zed-codegen \
//!   --test wave_p2_flat_else_hot_bytes_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::SourceMap;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[wave-p2-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn compile_zed_jit(tag: &str, src: &str) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let mut sources = SourceMap::new();
    let fid = sources.add_file(format!("{tag}.zed"), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(
        p.errors.is_empty() && !r.has_errors() && !t.has_errors(),
        "{tag}: check failed"
    );
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let entry = interner.intern("bench");
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, entry))
}

#[test]
fn pmu_p2_fused_else_codec_chain_1x_to_8x() -> TestRes {
    // Large >2048-node module calling a ~90-node fixed64/byte codec helper in a Theta loop.
    let mut src = String::from(
        r#"
rev_put_fixed64(b0: [int], base: int, v: int) -> [int] {
  b1 = b0.set(base, bitAnd(v, 255)) else #outOfBounds -> b0;
  b2 = b1.set(base + 1, bitAnd(shr(v, 8), 255)) else #outOfBounds -> b1;
  b3 = b2.set(base + 2, bitAnd(shr(v, 16), 255)) else #outOfBounds -> b2;
  b4 = b3.set(base + 3, bitAnd(shr(v, 24), 255)) else #outOfBounds -> b3;
  b5 = b4.set(base + 4, bitAnd(shr(v, 32), 255)) else #outOfBounds -> b4;
  b6 = b5.set(base + 5, bitAnd(shr(v, 40), 255)) else #outOfBounds -> b5;
  b7 = b6.set(base + 6, bitAnd(shr(v, 48), 255)) else #outOfBounds -> b6;
  b7.set(base + 7, bitAnd(shr(v, 56), 255)) else #outOfBounds -> b7
}
"#,
    );
    for i in 0..140 {
        src.push_str(&format!(
            concat!(
                "pad_{i}(x: int) -> int {{ a = x + {i}; b = a + 1; c = b + 2; ",
                "d = c + 3; e = d + 4; f = e + 5; g = f + 6; h = g + 7; h }}\n"
            ),
            i = i,
        ));
    }
    src.push_str(
        r#"
bench(n: int) -> int {
  fin = loop i {
    initial .buf = [0, 0, 0, 0, 0, 0, 0, 0];
    while i < n;
    buf' = rev_put_fixed64(buf, 0, 0x0102030405060708 + i);
  }.buf;
  fin[0] else #outOfBounds -> 0
}
"#,
    );
    let (jit, entry) = compile_zed_jit("pmu_p2_codec_chain", &src)?;
    let ctx = RefCell::new(RtContext::new(64 * 1024));
    let rep = check_scaling(
        "p2_fused_else_codec_chain_1x_to_8x",
        512,
        5,
        |n| OwnedWord::int(n as i64),
        |n_w| {
            let mut c = ctx.borrow_mut();
            let out = jit.call_by_name_owned(entry, &mut c, &[n_w]);
            assert!(out.is_ok(), "JIT call failed: {out:?}");
            let v = out.ok().and_then(|w| w.as_int()).unwrap_or(0);
            black_box(v)
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x > {:.1}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert_eq!(
        ctx.borrow().heap.live_objects(),
        0,
        "codec chain PMU heap leak"
    );
    Ok(())
}

#[test]
fn pmu_p2_bytes_buf_decode_1x_to_8x() -> TestRes {
    let src = r#"
decode_bytes(bs: Bytes, n: int) -> int {
  len = bs.len;
  loop i {
    initial .acc = 0;
    while i < n;
    pos = bitAnd(i, 31);
    b0 = bs[pos] else #outOfBounds -> 0;
    b1 = bs[pos + 1] else #outOfBounds -> 0;
    acc' = acc + b0 + b1 + len;
  }.acc
}

bench(n: int) -> int {
  buf = "0123456789abcdef0123456789ABCDEF0123456789abcdef".bytes();
  decode_bytes(buf, n)
}
"#;
    let (jit, entry) = compile_zed_jit("pmu_p2_bytes_buf", src)?;
    let ctx = RefCell::new(RtContext::new(64 * 1024));
    let rep = check_scaling(
        "p2_bytes_buf_decode_1x_to_8x",
        1024,
        5,
        |n| OwnedWord::int(n as i64),
        |n_w| {
            let mut c = ctx.borrow_mut();
            let out = jit.call_by_name_owned(entry, &mut c, &[n_w]);
            assert!(out.is_ok(), "JIT call failed: {out:?}");
            let v = out.ok().and_then(|w| w.as_int()).unwrap_or(0);
            black_box(v)
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x > {:.1}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert_eq!(
        ctx.borrow().heap.live_objects(),
        0,
        "BytesBuf PMU heap leak"
    );
    Ok(())
}

#[test]
fn pmu_p2_quadratic_negative_control() -> TestRes {
    let res = check_scaling(
        "p2_quadratic_negative_control",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    match res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[wave-p2-pmu] quadratic_negative_control rejected ratio={ratio:.2}x");
            assert!(
                ratio > 32.0,
                "expected quadratic ratio > 32x, got {ratio:.2}x"
            );
            Ok(())
        }
        Ok(rep) => {
            log_report(&rep);
            let err = rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 });
            assert!(
                matches!(err, Err(BenchError::WorkLimitExceeded { .. })),
                "quadratic negative control must trigger WorkLimitExceeded, got: {err:?}"
            );
            Ok(())
        }
        Err(other) => Err(other.into()),
    }
}
