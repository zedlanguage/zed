//! Lean 4 (`--trust=0`) machine-check + Rust parity + Core-0 PMU scaling test
//! for UMP-3 `StackLocal` non-escape & `RegionArena` `O(1)` bulk-drop soundness
//! (`verify/lean/ZedVerify/UmpRegionArenaStack.lean`):
//! 1. `StackLocal` bounded frame lifetime & zero dangling pointers on frame exit,
//! 2. `RegionArena` (`RcHeader::ARENA_ALLOCATED`) unreachability & `O(1)` bulk drop,
//! 3. Fail-closed negative counterexamples (escaping heap store, outer-region return,
//!    loop-carried `ThetaBody` escape) forcing `StaticPlacement::Heap`,
//! 4. Core-0 hardware-PMU `1x -> 8x` linear scaling & fail-closed negative controls.

#![forbid(unsafe_code)]

use std::env;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{build_memory_plan_cert, verify_memory_plan_cert, verify_region_arena_placements};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    StaticPlacement, ZirModule, ZirType, plan_module_rc, plan_region_arenas, plan_static_memory,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."))
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    if let Ok(home) = env::var("HOME") {
        let candidate = PathBuf::from(home).join(".elan/bin/lean");
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn strip_lean_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let bytes = src.as_bytes();
    let (mut i, mut depth) = (0usize, 0usize);
    while i < bytes.len() {
        if depth == 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            depth += 1;
            i += 2;
            continue;
        }
        if depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
            continue;
        }
        if depth == 0 {
            out.push(bytes[i] as char);
        }
        i += 1;
    }
    out
}

#[test]
fn lean_ump_region_arena_stack_proofs_pass_trust_zero_and_zero_bypass() -> TestRes {
    let lean_file = workspace_root().join("verify/lean/ZedVerify/UmpRegionArenaStack.lean");
    let src = fs::read_to_string(&lean_file)?;
    let stripped = strip_lean_comments(&src);

    for tok in stripped.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        assert!(
            !matches!(
                tok,
                "sorry"
                    | "admit"
                    | "axiom"
                    | "unsafe"
                    | "implemented_by"
                    | "extern"
                    | "partial"
                    | "opaque"
                    | "native_decide"
            ),
            "forbidden Lean bypass token `{tok}` found in {}",
            lean_file.display()
        );
    }

    let theorem_count = stripped
        .lines()
        .filter(|l| l.trim_start().starts_with("theorem "))
        .count();
    let axiom_guard_count = stripped
        .lines()
        .filter(|l| l.trim_start().starts_with("#print axioms "))
        .count();
    let guard_msgs_count = stripped
        .lines()
        .filter(|l| l.trim_start().starts_with("#guard_msgs in"))
        .count();
    assert!(
        theorem_count >= 20,
        "expected >= 20 theorems in UmpRegionArenaStack.lean, got {theorem_count}"
    );
    assert_eq!(
        theorem_count, axiom_guard_count,
        "every theorem must have a matching #print axioms guard"
    );
    assert_eq!(
        theorem_count, guard_msgs_count,
        "every #print axioms must be guarded by #guard_msgs in"
    );

    if let Some(lean_bin) = find_lean_binary() {
        let status = Command::new(&lean_bin)
            .arg("--trust=0")
            .arg("-DwarningAsError=true")
            .arg(&lean_file)
            .status()?;
        assert!(
            status.success(),
            "{} --trust=0 -DwarningAsError=true failed on {}",
            lean_bin.display(),
            lean_file.display()
        );
    }
    Ok(())
}

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(1_000_000),
    )))
}

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn parity_stack_local_non_escape_and_escaping_store_forced_heap() -> TestRes {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let fx = it.intern("x");
    let rec_f = EdgeFact::typed(ZirType::Record(vec![(fx, ZirType::Int)]));

    // Positive case: non-escaping ArrayMake consumed locally by ArrayLen -> StackLocal.
    let mut mb_ok = ModuleBuilder::new();
    let (fid, r0, params) = mb_ok.begin_function(
        it.intern("stack_ok"),
        &[ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    mb_ok.set_entry(fid);
    let (_, local_arr) = mb_ok.emit_prim(r0, PrimOp::ArrayMake, &[params[0]], arr_fact(), sp)?;
    let (_, len) = mb_ok.emit_prim(r0, PrimOp::ArrayLen, &[local_arr], int_fact(), sp)?;
    mb_ok.set_region_results(r0, &[len])?;
    let m_ok = mb_ok.finish();
    let rc_ok = plan_module_rc(&m_ok)?;
    let mp_ok = plan_static_memory(&m_ok, &rc_ok)?;
    assert_eq!(
        mp_ok.placement(local_arr),
        StaticPlacement::StackLocal {
            enclosing_region: r0
        }
    );
    let cert_ok = build_memory_plan_cert(&m_ok, &it, &mp_ok)?;
    assert!(verify_memory_plan_cert(&m_ok, &it, &rc_ok, &mp_ok, &cert_ok).is_ok());

    // Negative counterexample 1: escaping heap store (`WriteHoleSlot`) forces Heap placement.
    let mut mb_store = ModuleBuilder::new();
    let (fid_s, rs, ps) = mb_store.begin_function(
        it.intern("stack_escape_store"),
        &[ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    mb_store.set_entry(fid_s);
    let (_, kx) = mb_store.emit_const(
        rs,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp,
    )?;
    let (_, hole) = mb_store.emit_prim(
        rs,
        PrimOp::BoxAllocZeroed,
        &[ps[0], ps[0]],
        rec_f.clone(),
        sp,
    )?;
    let (_, rec) = mb_store.emit_prim(rs, PrimOp::RecordMake, &[kx, ps[0]], rec_f, sp)?;
    let _ = mb_store.emit_prim(
        rs,
        PrimOp::WriteHoleSlot,
        &[hole, ps[0], rec],
        int_fact(),
        sp,
    )?;
    mb_store.set_region_results(rs, &[hole])?;
    let m_store = mb_store.finish();
    let rc_store = plan_module_rc(&m_store)?;
    let mut mp_store = plan_static_memory(&m_store, &rc_store)?;
    assert_eq!(mp_store.placement(rec), StaticPlacement::Heap);
    mp_store.value_placement.insert(
        rec,
        StaticPlacement::StackLocal {
            enclosing_region: rs,
        },
    );
    let forged_cert = build_memory_plan_cert(&m_store, &it, &mp_store)?;
    assert!(
        verify_memory_plan_cert(&m_store, &it, &rc_store, &mp_store, &forged_cert).is_err(),
        "forged StackLocal on WriteHoleSlot-escaping record must fail closed"
    );

    // Negative counterexample 2: outer-region return in `reg.results` forces Heap placement.
    let mut mb_ret = ModuleBuilder::new();
    let (fid_r, rr, pr) = mb_ret.begin_function(
        it.intern("stack_escape_ret"),
        &[ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    mb_ret.set_entry(fid_r);
    let (_, esc_arr) = mb_ret.emit_prim(rr, PrimOp::ArrayMake, &[pr[0]], arr_fact(), sp)?;
    mb_ret.set_region_results(rr, &[esc_arr])?;
    let m_ret = mb_ret.finish();
    let rc_ret = plan_module_rc(&m_ret)?;
    let mut mp_ret = plan_static_memory(&m_ret, &rc_ret)?;
    assert_eq!(mp_ret.placement(esc_arr), StaticPlacement::Heap);
    mp_ret.value_placement.insert(
        esc_arr,
        StaticPlacement::StackLocal {
            enclosing_region: rr,
        },
    );
    let forged_ret_cert = build_memory_plan_cert(&m_ret, &it, &mp_ret)?;
    assert!(
        verify_memory_plan_cert(&m_ret, &it, &rc_ret, &mp_ret, &forged_ret_cert).is_err(),
        "forged StackLocal on returned value must fail closed"
    );
    Ok(())
}

#[test]
fn parity_region_arena_promotion_rc_header_and_escape_rejection() -> TestRes {
    // Parity with Lean Section 3 constants (`RcHeader::ARENA_ALLOCATED` isolation).
    const FAST_RC_CEIL: u64 = 1u64 << 62;
    const RC_REGION_ARENA: u64 = FAST_RC_CEIL | 0xA2E4_A2E4;
    const REGION_ARENA_FLAG: u16 = 0x4000;
    let is_inline_fast_rc = |rc: u64| (1..FAST_RC_CEIL).contains(&rc);
    assert!(!is_inline_fast_rc(RC_REGION_ARENA));
    assert_ne!(REGION_ARENA_FLAG, 0);
    assert!(is_inline_fast_rc(1));

    let mut it = Interner::new();
    let sp = Span::synthetic();

    // Positive case: non-escaping GammaBranch chain promotes to RegionArena & verifies.
    let m_ok = build_ump3_scaling_module(1)?;
    let rc_ok = plan_module_rc(&m_ok)?;
    let mut mp_ok = plan_static_memory(&m_ok, &rc_ok)?;
    let ap_ok = plan_region_arenas(&m_ok, &rc_ok, &mut mp_ok);
    assert!(ap_ok.promoted_values > 0);
    assert!(verify_region_arena_placements(&m_ok, &rc_ok, &mp_ok).is_ok());

    // Negative counterexample: outer-region return forces Heap; forged RegionArena rejected.
    let mut mb_esc = ModuleBuilder::new();
    let (fid, r0, p0) = mb_esc.begin_function(
        it.intern("arena_escape_ret"),
        &[ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    mb_esc.set_entry(fid);
    let (_, esc_arr) = mb_esc.emit_prim(r0, PrimOp::ArrayMake, &[p0[0]], arr_fact(), sp)?;
    mb_esc.set_region_results(r0, &[esc_arr])?;
    let m_esc = mb_esc.finish();
    let rc_esc = plan_module_rc(&m_esc)?;
    let mut mp_esc = plan_static_memory(&m_esc, &rc_esc)?;
    let ap_esc = plan_region_arenas(&m_esc, &rc_esc, &mut mp_esc);
    assert_eq!(ap_esc.promoted_values, 0);
    assert_eq!(mp_esc.placement(esc_arr), StaticPlacement::Heap);
    mp_esc.value_placement.insert(
        esc_arr,
        StaticPlacement::RegionArena {
            enclosing_region: r0,
        },
    );
    assert!(
        verify_region_arena_placements(&m_esc, &rc_esc, &mp_esc).is_err(),
        "forged RegionArena on escaping reg.results value must fail closed"
    );

    // Negative counterexample: ThetaBody loop-carried escape rejected fail-closed.
    let mut mb_th = ModuleBuilder::new();
    let (fid_t, rt, pt) = mb_th.begin_function(
        it.intern("arena_escape_theta"),
        &[ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    mb_th.set_entry(fid_t);
    let (_, kf) = mb_th.emit_const(
        rt,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, init_a) = mb_th.emit_prim(rt, PrimOp::ArrayMake, &[pt[0]], arr_fact(), sp)?;
    let (tb, _) = mb_th.create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_fact())])?;
    let (_, next_a) = mb_th.emit_prim(tb, PrimOp::ArrayMake, &[pt[0]], arr_fact(), sp)?;
    mb_th.set_region_results(tb, &[kf, next_a])?;
    let (_, outs) = mb_th.emit_theta(rt, tb, &[init_a], &[arr_fact()], sp)?;
    let (_, len) = mb_th.emit_prim(rt, PrimOp::ArrayLen, &[outs[0]], int_fact(), sp)?;
    mb_th.set_region_results(rt, &[len])?;
    let m_th = mb_th.finish();
    let rc_th = plan_module_rc(&m_th)?;
    let mut mp_th = plan_static_memory(&m_th, &rc_th)?;
    let _ = plan_region_arenas(&m_th, &rc_th, &mut mp_th);
    mp_th.value_placement.insert(
        next_a,
        StaticPlacement::RegionArena {
            enclosing_region: tb,
        },
    );
    assert!(
        verify_region_arena_placements(&m_th, &rc_th, &mp_th).is_err(),
        "forged RegionArena on ThetaBody-escaping value must fail closed"
    );
    Ok(())
}

fn build_ump3_scaling_module(n_regions: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();
    let (fid, r0, params) = mb.begin_function(
        it.intern("ump3_stack_arena_scale"),
        &[ParamSpec::new(bool_f)],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let mut acc = c1;
    for _ in 0..n_regions {
        let (b0, p0s) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
        let (_, a0) = mb.emit_prim(b0, PrimOp::ArrayMake, &[p0s[0]], arr_fact(), sp)?;
        let (_, a1) = mb.emit_prim(b0, PrimOp::ArrayPush, &[a0, p0s[0]], arr_fact(), sp)?;
        let (_, a2) = mb.emit_prim(b0, PrimOp::ArrayPush, &[a1, p0s[0]], arr_fact(), sp)?;
        let (_, len) = mb.emit_prim(b0, PrimOp::ArrayLen, &[a2], int_fact(), sp)?;
        mb.set_region_results(b0, &[len])?;
        let (b1, p1s) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
        let (_, sl) = mb.emit_prim(b1, PrimOp::ArrayMake, &[p1s[0]], arr_fact(), sp)?;
        let (_, sl_len) = mb.emit_prim(b1, PrimOp::ArrayLen, &[sl], int_fact(), sp)?;
        mb.set_region_results(b1, &[sl_len])?;
        let (_, outs) = mb.emit_gamma(r0, params[0], &[acc], &[b0, b1], &[int_fact()], sp)?;
        acc = outs[0];
    }
    mb.set_region_results(r0, &[acc])?;
    Ok(mb.finish())
}

#[test]
fn pmu_ump3_stack_local_and_arena_verify_linear_scaling() -> TestRes {
    let rep = check_scaling(
        "ump3_stack_arena_verify_8_to_64",
        8,
        RUNS,
        |n| {
            let it = Interner::new();
            let m = build_ump3_scaling_module(n).ok()?;
            let rc = plan_module_rc(&m).ok()?;
            let mut mp = plan_static_memory(&m, &rc).ok()?;
            let _ = plan_region_arenas(&m, &rc, &mut mp);
            let cert = build_memory_plan_cert(&m, &it, &mp).ok()?;
            Some((m, it, rc, mp, cert))
        },
        |slot| {
            let Some((m, it, rc, mp, cert)) = slot.as_ref() else {
                return 0usize;
            };
            let arena_ok =
                verify_region_arena_placements(m, rc, mp).map_or(0, |r| r.verified_arena_values);
            let plan_ok = verify_memory_plan_cert(m, it, rc, mp, cert)
                .map_or(0, |r| r.stack_local_verified + r.region_arena_verified);
            black_box(arena_ok + plan_ok)
        },
    )?;
    eprintln!(
        "[lean_ump3_pmu] {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio.is_finite() && rep.work_ratio < HARD_LIMIT_RATIO,
        "work ratio {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
        rep.work_ratio
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[lean_ump3_pmu] note: {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    Ok(())
}

#[test]
fn pmu_ump3_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "ump3_neg_quadratic",
        64,
        RUNS,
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_neg = check_scaling(
        "ump3_neg_unexpected_alloc",
        128,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u64; n].len()),
    )?;
    assert!(matches!(
        alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let sub_neg = check_scaling(
        "ump3_neg_sublinear_lcg",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut x = (n as u64) | 1;
            for _ in 0..32 {
                x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
            }
            black_box(x)
        },
    )?;
    assert!(
        sub_neg
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err(),
        "constant-work LCG must fail Linear expectation"
    );
    Ok(())
}
