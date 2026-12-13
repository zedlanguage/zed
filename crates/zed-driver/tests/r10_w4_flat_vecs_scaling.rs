//! Hardware-PMU `1x -> 8x` scaling suite for `W4` flat unboxed `i64`/`f64` arrays
//! (`ObjTag::FlatI64 = 20`, `ObjTag::FlatF64 = 21`) and inline Cranelift fast paths:
//! 1. In-place `FlatI64` Levenshtein DP inner loop (`1_024 -> 8_192` cells x 8 rows):
//!    linear `<= 9.0x` work, `BytesExpectation::ExpectZero`, and strict `<= 80`
//!    retired instructions per cell (down from ~1,884).
//! 2. In-place `FlatF64` inner loop update (`1_024 -> 8_192` x 8 passes):
//!    linear `<= 9.0x` work, `BytesExpectation::ExpectZero`, and `<= 80` insns/elem.
//! 3. `FlatI64` & `FlatF64` `push` amortized `2x` growth (`2_048 -> 16_384`):
//!    linear `<= 9.0x` work & heap bytes (`BytesExpectation::MustAllocate`).
//! 4. `O(1)` drop of `FlatI64` (`8_192 -> 65_536` elements): `<= 1.5x` work, `ExpectZero`.
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    sublinear rejection fire cleanly.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitArg, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const DP_SMALL: usize = 1_024;
const DP_LARGE: usize = DP_SMALL * 8;
const DP_ROWS: usize = 8;

const PUSH_SMALL: usize = 2_048;
const PUSH_LARGE: usize = PUSH_SMALL * 8;

const DROP_SMALL: usize = 8_192;

const W4_SCALING_SRC: &str = r#"
build_i64(i: int[0..=100000], n: int[0..=100000], acc: [int[0..=100000]]) -> [int[0..=100000]] =
    if i >= n { acc } else {
        ni = if i < 100000 then i + 1 else 100000;
        build_i64(ni, n, acc.push(i))
    };

build_f64(i: int[0..=100000], n: int[0..=100000], acc: [f64]) -> [f64] =
    if i >= n { acc } else {
        ni = if i < 100000 then i + 1 else 100000;
        build_f64(ni, n, acc.push(f64(i) * 0.25 + 1.0))
    };

dp_row(
    j: int[1..=100001],
    n: int[0..=100000],
    ch_a: int[0..=255],
    bs: [int[0..=255]],
    prev: [int[0..=100000]],
    curr: [int[0..=100000]],
    diag_v: int[0..=100000],
    left_v: int[0..=100000],
) -> [int[0..=100000]] =
    if j > n { curr } else {
        ch_b = bs[j - 1] else #outOfBounds -> 0;
        cost = if ch_a == ch_b then 0 else 1;
        up_raw = prev[j] else #outOfBounds -> 0;
        up = up_raw + 1;
        left = left_v + 1;
        diag = diag_v + cost;
        m1 = if up < left then up else left;
        m2 = if m1 < diag then m1 else diag;
        best = if m2 <= 100000 then m2 else 100000;
        next_curr = curr.set(j, best) else #outOfBounds -> curr;
        dp_row(j + 1, n, ch_a, bs, prev, next_curr, up_raw, best)
    };

dp_rows_inplace(
    rem: int[0..=1000],
    n: int[0..=100000],
    bs: [int[0..=255]],
    prev: [int[0..=100000]],
    curr: [int[0..=100000]],
) -> [int[0..=100000]] =
    if rem <= 0 { curr } else {
        d0 = prev[0] else #outOfBounds -> 0;
        c1 = dp_row(1, n, rem mod 256, bs, prev, curr, d0, rem);
        dp_rows_inplace(rem - 1, n, bs, prev, c1)
    };

f64_sweep(i: int[0..=100000], n: int[0..=100000], xs: [f64]) -> [f64] =
    if i >= n { xs } else {
        v = xs[i] else #outOfBounds -> 0.0;
        xs2 = xs.set(i, v * 0.9999 + 0.0001) else #outOfBounds -> xs;
        ni = if i < 100000 then i + 1 else 100000;
        f64_sweep(ni, n, xs2)
    };

f64_sweeps_inplace(rem: int[0..=1000], n: int[0..=100000], xs: [f64]) -> [f64] =
    if rem <= 0 { xs } else {
        xs1 = f64_sweep(0, n, xs);
        f64_sweeps_inplace(rem - 1, n, xs1)
    };

main() -> int = 0;
"#;

fn compile_scaling_jit() -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "w4_scaling.zed",
        W4_SCALING_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(unit
            .render_diagnostics(zed_driver::DiagFormat::Plain)
            .into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((unit, jit))
}

fn log_report(rep: &ScalingReport) {
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.metric,
    );
}

#[test]
fn w4_flat_vecs_pmu_scaling_per_cell_ceiling_o1_drop_and_negative_controls() -> TestRes {
    let (unit, jit) = compile_scaling_jit()?;
    let sym_build_i64 = unit.interner.get("build_i64").ok_or("missing build_i64")?;
    let sym_build_f64 = unit.interner.get("build_f64").ok_or("missing build_f64")?;
    let sym_dp = unit
        .interner
        .get("dp_rows_inplace")
        .ok_or("missing dp_rows_inplace")?;
    let sym_f64 = unit
        .interner
        .get("f64_sweeps_inplace")
        .ok_or("missing f64_sweeps_inplace")?;

    // 1. In-place FlatI64 Levenshtein DP inner loop (`1_024 -> 8_192`, 8 rows/call):
    //    linear work <= 9.0x, ExpectZero bytes, and strict `<= 80` retired insns/cell!
    let mut dp_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    // Build FlatI64 arrays via JIT `build_i64` (100% `#![forbid(unsafe_code)]`!).
    let raw_empty = dp_ctx.heap.alloc_pvec_owned(&[])?;
    let bs_s = jit.call_by_name_owned(
        sym_build_i64,
        &mut dp_ctx,
        &[
            &OwnedWord::int(0),
            &OwnedWord::int(DP_SMALL as i64),
            &raw_empty,
        ],
    )?;
    let prev_s = jit.call_by_name_owned(
        sym_build_i64,
        &mut dp_ctx,
        &[
            &OwnedWord::int(0),
            &OwnedWord::int((DP_SMALL + 1) as i64),
            &raw_empty,
        ],
    )?;
    let mut curr_s = Some(jit.call_by_name_owned(
        sym_build_i64,
        &mut dp_ctx,
        &[
            &OwnedWord::int(0),
            &OwnedWord::int((DP_SMALL + 1) as i64),
            &raw_empty,
        ],
    )?);
    let bs_l = jit.call_by_name_owned(
        sym_build_i64,
        &mut dp_ctx,
        &[
            &OwnedWord::int(0),
            &OwnedWord::int(DP_LARGE as i64),
            &raw_empty,
        ],
    )?;
    let prev_l = jit.call_by_name_owned(
        sym_build_i64,
        &mut dp_ctx,
        &[
            &OwnedWord::int(0),
            &OwnedWord::int((DP_LARGE + 1) as i64),
            &raw_empty,
        ],
    )?;
    let mut curr_l = Some(jit.call_by_name_owned(
        sym_build_i64,
        &mut dp_ctx,
        &[
            &OwnedWord::int(0),
            &OwnedWord::int((DP_LARGE + 1) as i64),
            &raw_empty,
        ],
    )?);
    // Verify JIT arrays are genuinely `ObjTag::FlatI64`!
    assert_eq!(
        dp_ctx.heap.inspect_obj_tag(prev_s.as_ref(&dp_ctx.heap)?)?,
        ObjTag::FlatI64
    );
    assert_eq!(
        dp_ctx.heap.inspect_obj_tag(prev_l.as_ref(&dp_ctx.heap)?)?,
        ObjTag::FlatI64
    );

    let rem_arg = OwnedWord::int(DP_ROWS as i64);
    let n_s_arg = OwnedWord::int(DP_SMALL as i64);
    let n_l_arg = OwnedWord::int(DP_LARGE as i64);

    let rep_dp = check_scaling(
        "w4_flat_i64_dp_row_loop_1024_to_8192",
        DP_SMALL,
        5,
        |n| n,
        |&n| {
            let is_small = n == DP_SMALL;
            let curr = if is_small {
                curr_s.take().expect("curr_s")
            } else {
                curr_l.take().expect("curr_l")
            };
            let (n_arg, bs_arg, prev_arg) = if is_small {
                (&n_s_arg, &bs_s, &prev_s)
            } else {
                (&n_l_arg, &bs_l, &prev_l)
            };
            let mut call_args = [
                JitArg::Borrow(&rem_arg),
                JitArg::Borrow(n_arg),
                JitArg::Borrow(bs_arg),
                JitArg::Borrow(prev_arg),
                JitArg::Move(curr),
            ];
            let next = jit
                .call_by_name_move(sym_dp, &mut dp_ctx, &mut call_args)
                .expect("dp_rows_inplace failed");
            let tag_bits = next.tag();
            if is_small {
                curr_s = Some(next);
            } else {
                curr_l = Some(next);
            }
            black_box(tag_bits)
        },
    )?;
    log_report(&rep_dp);
    let insns_per_cell_s = rep_dp.work_small as f64 / (DP_SMALL * DP_ROWS) as f64;
    let insns_per_cell_l = rep_dp.work_large as f64 / (DP_LARGE * DP_ROWS) as f64;
    println!(
        "w4_flat_i64_dp_row: small={insns_per_cell_s:.2} insns/cell, large={insns_per_cell_l:.2} insns/cell (target <= 80)"
    );
    rep_dp.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep_dp.work_ratio <= PREFERRED_RATIO);
    rep_dp.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        insns_per_cell_l <= 80.0,
        "DP inner loop exceeded 80 retired instructions/cell ceiling: {insns_per_cell_l:.2}"
    );

    // 2. In-place FlatF64 sweep (`1_024 -> 8_192`, 8 passes/call): linear work, ExpectZero, <= 80 insns/elem!
    let mut f64_s = Some(jit.call_by_name_owned(
        sym_build_f64,
        &mut dp_ctx,
        &[
            &OwnedWord::int(0),
            &OwnedWord::int(DP_SMALL as i64),
            &raw_empty,
        ],
    )?);
    let mut f64_l = Some(jit.call_by_name_owned(
        sym_build_f64,
        &mut dp_ctx,
        &[
            &OwnedWord::int(0),
            &OwnedWord::int(DP_LARGE as i64),
            &raw_empty,
        ],
    )?);
    assert_eq!(
        dp_ctx
            .heap
            .inspect_obj_tag(f64_s.as_ref().expect("f64_s").as_ref(&dp_ctx.heap)?)?,
        ObjTag::FlatF64
    );
    let rep_f64 = check_scaling(
        "w4_flat_f64_sweep_1024_to_8192",
        DP_SMALL,
        5,
        |n| n,
        |&n| {
            let is_small = n == DP_SMALL;
            let xs = if is_small {
                f64_s.take().expect("f64_s")
            } else {
                f64_l.take().expect("f64_l")
            };
            let n_arg = if is_small { &n_s_arg } else { &n_l_arg };
            let mut call_args = [
                JitArg::Borrow(&rem_arg),
                JitArg::Borrow(n_arg),
                JitArg::Move(xs),
            ];
            let next = jit
                .call_by_name_move(sym_f64, &mut dp_ctx, &mut call_args)
                .expect("f64_sweeps_inplace failed");
            let tag_bits = next.tag();
            if is_small {
                f64_s = Some(next);
            } else {
                f64_l = Some(next);
            }
            black_box(tag_bits)
        },
    )?;
    log_report(&rep_f64);
    let f64_insns_l = rep_f64.work_large as f64 / (DP_LARGE * DP_ROWS) as f64;
    println!("w4_flat_f64_sweep: large={f64_insns_l:.2} insns/elem (target <= 80)");
    rep_f64.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep_f64.work_ratio <= PREFERRED_RATIO);
    rep_f64.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        f64_insns_l <= 80.0,
        "FlatF64 sweep exceeded 80 insns/elem: {f64_insns_l:.2}"
    );

    for w in [
        raw_empty,
        bs_s,
        prev_s,
        curr_s.take().expect("curr_s"),
        bs_l,
        prev_l,
        curr_l.take().expect("curr_l"),
        f64_s.take().expect("f64_s"),
        f64_l.take().expect("f64_l"),
    ] {
        dp_ctx.heap.release(w)?;
    }
    assert_eq!(dp_ctx.heap.live_objects(), 0, "dp_ctx leaked heap objects");

    // 3. FlatI64 & FlatF64 push growth (`2_048 -> 16_384`): amortized linear work & bytes <= 9.0x!
    let z0 = OwnedWord::int(0);
    let p_s = OwnedWord::int(PUSH_SMALL as i64);
    let p_l = OwnedWord::int(PUSH_LARGE as i64);
    for (name, sym, want_tag) in [
        (
            "w4_flat_i64_push_2048_to_16384",
            sym_build_i64,
            ObjTag::FlatI64,
        ),
        (
            "w4_flat_f64_push_2048_to_16384",
            sym_build_f64,
            ObjTag::FlatF64,
        ),
    ] {
        let mut p_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let empty = p_ctx.heap.alloc_pvec_owned(&[])?;
        let rep_push = check_scaling(
            name,
            PUSH_SMALL,
            5,
            |n| n,
            |&n| {
                let n_arg = if n == PUSH_SMALL { &p_s } else { &p_l };
                let out = jit
                    .call_by_name_owned(sym, &mut p_ctx, &[&z0, n_arg, &empty])
                    .expect("push build failed");
                let got_tag = p_ctx
                    .heap
                    .inspect_obj_tag(out.as_ref(&p_ctx.heap).expect("ref"))
                    .expect("tag");
                assert_eq!(got_tag, want_tag);
                p_ctx.heap.release(out).expect("release");
                black_box(got_tag)
            },
        )?;
        log_report(&rep_push);
        rep_push.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        assert!(rep_push.work_ratio <= PREFERRED_RATIO);
        rep_push.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(rep_push.bytes_ratio.unwrap_or(99.0) <= PREFERRED_RATIO);
        p_ctx.heap.release(empty)?;
        assert_eq!(p_ctx.heap.live_objects(), 0, "{name} leaked objects");
    }

    // 4. O(1) drop of FlatI64 (`8_192 -> 65_536` elements): <= 1.5x work, ExpectZero bytes!
    let rep_drop = check_scaling_fresh(
        "w4_flat_i64_o1_drop_8192_to_65536",
        DROP_SMALL,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let empty = ctx.heap.alloc_pvec_owned(&[]).expect("empty");
            let n_arg = OwnedWord::int(n as i64);
            let arr = jit
                .call_by_name_owned(sym_build_i64, &mut ctx, &[&z0, &n_arg, &empty])
                .expect("build");
            ctx.heap.release(empty).expect("release empty");
            (ctx, arr)
        },
        |(mut ctx, arr)| {
            ctx.heap.release(arr).expect("drop flat");
            black_box(ctx.heap.live_objects())
        },
    )?;
    log_report(&rep_drop);
    rep_drop.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_drop.assert_bytes(BytesExpectation::ExpectZero)?;

    // 5. Negative controls: WorkLimitExceeded, UnexpectedAllocation, and sublinear rejection!
    assert!(
        rep_dp
            .assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })
            .is_err(),
        "linear DP loop must fail 2.0x sublinear bound"
    );
    let quad = check_scaling(
        "w4_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic negative control, got {quad:?}"
    );
    let alloc_rep = check_scaling(
        "w4_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation on allocating negative control"
    );
    Ok(())
}
