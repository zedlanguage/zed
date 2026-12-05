//! Ring-R3 Round-5 convergence (`R3-R5-CONV` / `R5-U1`) live-JIT and TCB
//! `#1077` regressions for Laws 7, 8, 9, and 14:
//! - Law 14 (`GenUnfoldingPeel`): refuses `SCAN_FAST_OP_MASK != 0` (preventing
//!   silent `[11, 31]` -> `[10, 200]` miscompilation), 1-arg lambdas (preventing
//!   `ArityMismatch` ZIR corruption), `SCAN_FLAG_ALLOW_ATOM_ACC`, failing-atom
//!   step lambdas, and `i64::MAX..=i64::MAX` overflow into `#intOverflow`;
//! - Law 8 (`SingletonFold`): refuses inclusive-with-init closure steps whose
//!   body may return a user failure atom (preventing `#boom` -> `[#boom]`);
//! - Law 7 (`EmptyFold`): refuses over-arity (`len > 4`) `PrefixScan`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{LawConfig, apply_law};
use zed_rt::RtContext;
use zed_span::Span;
use zed_verify::{AlgebraLawId, Grade, LawReplayContext, replay_law_cert};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

const SCAN_FLAG_HAS_INIT: i64 = 16;
const SCAN_FAST_OP_INT_ADD: i64 = 1 << 5;
const SCAN_FLAG_ALLOW_ATOM_ACC: i64 = 1024;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_rng_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}

fn eval_jit(module: &ZirModule, atoms: AtomTable) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("module missing entry")?;
    let out = jit.call_func_owned(entry, &mut ctx, &[])?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok(text)
}

fn emit_bin_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    op: PrimOp,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, res) = b.emit_prim(lr, op, &[lp[0], lp[1]], f_int(), sp())?;
    b.set_region_results(lr, &[res])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Int],
    });
    Ok(b.emit_lambda(rid, lr, 2, 1, &[], fn_ty, sp())?.1)
}

fn emit_unary_id_lambda(b: &mut ModuleBuilder, rid: RegionId) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr, &[lp[0]])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    Ok(b.emit_lambda(rid, lr, 1, 1, &[], fn_ty, sp())?.1)
}

fn emit_atom_step_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    boom: zed_intern::SymId,
) -> Result<ValueId, Box<dyn Error>> {
    let f_boom = EdgeFact::typed(ZirType::Atom(Some(boom)));
    let (lr, _) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, a) = b.emit_const(lr, ConstVal::Atom(boom), f_boom.clone(), sp())?;
    b.set_region_results(lr, &[a])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Atom(Some(boom))],
    });
    Ok(b.emit_lambda(rid, lr, 2, 1, &[], fn_ty, sp())?.1)
}

#[test]
fn r5_u1_law14_fast_op_arity1_allow_atom_acc_failing_step_and_jit_parity() -> TestRes {
    let mut interner = Interner::new();
    let boom = interner.intern("boom");
    let cfg = LawConfig::release();

    // 1. `[REPRO-1A]`: `FAST_OP_INT_ADD` paired with `λ(a,b). a * b` MUST NOT fire Law 14
    //    (would silently miscompile `[11, 31]` into `[10, 200]`).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("l14_fast"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, c20) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c10, c20], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT | SCAN_FAST_OP_INT_ADD)),
            f_int(),
            sp(),
        )?;
        let mul_lam = emit_bin_lambda(&mut b, rid, PrimOp::Mul)?;
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, mul_lam, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        let jit_before = eval_jit(&before, AtomTable::default())?;
        assert_eq!(jit_before, "array:[int:11,int:31]");
        let res = apply_law(&before, &interner, AlgebraLawId::GenUnfoldingPeel, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, 0);
        let jit_after = eval_jit(&res.module, AtomTable::default())?;
        assert_eq!(jit_before, jit_after);
    }

    // 2. `[REPRO-1A-ARITY1]`: `FAST_OP_INT_ADD` paired with 1-arg lambda MUST NOT fire or corrupt ZIR.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("l14_a1"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, c20) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c10, c20], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT | SCAN_FAST_OP_INT_ADD)),
            f_int(),
            sp(),
        )?;
        let id1 = emit_unary_id_lambda(&mut b, rid)?;
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, id1, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        assert_eq!(
            eval_jit(&before, AtomTable::default())?,
            "array:[int:11,int:31]"
        );
        let res = apply_law(&before, &interner, AlgebraLawId::GenUnfoldingPeel, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, 0);
    }

    // 3. `SCAN_FLAG_ALLOW_ATOM_ACC` and failing-atom step lambda MUST NOT fire Law 14.
    for (flags, use_boom_step) in [
        (SCAN_FLAG_HAS_INIT | SCAN_FLAG_ALLOW_ATOM_ACC, false),
        (SCAN_FLAG_HAS_INIT, true),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("l14_atom"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, c20) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c10, c20], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(flags)), f_int(), sp())?;
        let step = if use_boom_step {
            emit_atom_step_lambda(&mut b, rid, boom)?
        } else {
            emit_bin_lambda(&mut b, rid, PrimOp::Add)?
        };
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, step, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        let res = apply_law(&before, &interner, AlgebraLawId::GenUnfoldingPeel, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, 0);
        if use_boom_step {
            let expected = format!("atom:{}", boom.0);
            assert_eq!(eval_jit(&before, AtomTable::default())?, expected);
            assert_eq!(eval_jit(&res.module, AtomTable::default())?, expected);
        }
    }

    // 4. Positive control: valid closure scan fires Law 14, replays `Grade::Proved`, JIT matches!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("l14_ok"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, c20) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c10, c20], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)),
            f_int(),
            sp(),
        )?;
        let add_lam = emit_bin_lambda(&mut b, rid, PrimOp::Add)?;
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, add_lam, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        let res = apply_law(&before, &interner, AlgebraLawId::GenUnfoldingPeel, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, 1);
        let rep = replay_law_cert(
            &before,
            &res.module,
            &res.cert,
            &interner,
            &LawReplayContext::strict(),
        )?;
        assert_eq!(rep, Grade::Proved);
        assert_eq!(
            eval_jit(&before, AtomTable::default())?,
            "array:[int:11,int:31]"
        );
        assert_eq!(
            eval_jit(&res.module, AtomTable::default())?,
            "array:[int:11,int:31]"
        );
    }
    Ok(())
}

#[test]
fn r5_u1_law14_range_i64_max_overflow_refused_and_jit_parity() -> TestRes {
    let mut interner = Interner::new();
    let cfg = LawConfig::release();

    // `[REPRO-1B]`: `RangeMake { inclusive: true }(i64::MAX, i64::MAX)` MUST NOT peel
    // (peeling emits `lo1 = i64::MAX + 1`, turning `[i64::MAX]` into `#intOverflow`).
    for (lo, hi, expect_steps, expect_jit) in [
        (
            Int::from(i64::MAX),
            Int::from(i64::MAX),
            0usize,
            Some(format!("array:[int:{}]", i64::MAX)),
        ),
        (
            Int::from(i64::MAX).add(&Int::one()),
            Int::from(i64::MAX).add(&Int::from(2)),
            0,
            None,
        ),
        (
            Int::from(1),
            Int::from(3),
            1,
            Some("array:[int:1,int:3,int:6]".to_owned()),
        ),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("l14_rng"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, c_lo) = b.emit_const(rid, ConstVal::Int(lo), f_int(), sp())?;
        let (_, c_hi) = b.emit_const(rid, ConstVal::Int(hi), f_int(), sp())?;
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: true },
            &[c_lo, c_hi],
            f_rng_int(),
            sp(),
        )?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)),
            f_int(),
            sp(),
        )?;
        let add_lam = emit_bin_lambda(&mut b, rid, PrimOp::Add)?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[rng, fl, add_lam, z0],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        let res = apply_law(&before, &interner, AlgebraLawId::GenUnfoldingPeel, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, expect_steps);
        if expect_steps == 1 {
            let rep = replay_law_cert(
                &before,
                &res.module,
                &res.cert,
                &interner,
                &LawReplayContext::strict(),
            )?;
            assert_eq!(rep, Grade::Proved);
        }
        if let Some(want) = expect_jit {
            assert_eq!(eval_jit(&before, AtomTable::default())?, want);
            assert_eq!(eval_jit(&res.module, AtomTable::default())?, want);
        }
    }
    Ok(())
}

#[test]
fn r5_u1_law8_inclusive_closure_atom_step_and_law7_arity_gt4_refused() -> TestRes {
    let mut interner = Interner::new();
    let boom = interner.intern("boom");
    let cfg = LawConfig::release();

    // 1. Law 8 inclusive-with-init closure step returning `#boom` MUST NOT fire
    //    (would turn runtime `#boom` into `[#boom]`).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("l8_boom"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, c42) = b.emit_const(rid, ConstVal::Int(Int::from(42)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c42], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)),
            f_int(),
            sp(),
        )?;
        let step = emit_atom_step_lambda(&mut b, rid, boom)?;
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, step, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        let res = apply_law(&before, &interner, AlgebraLawId::SingletonFold, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, 0);
        let expected = format!("atom:{}", boom.0);
        assert_eq!(eval_jit(&before, AtomTable::default())?, expected);
        assert_eq!(eval_jit(&res.module, AtomTable::default())?, expected);
    }

    // 1b. Law 8 inclusive-with-init opaque Function param returning Unknown/Atom MUST NOT fire.
    {
        let bad_fn_ty = ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Union(vec![
                ZirType::Int,
                ZirType::Atom(Some(boom)),
            ])],
        };
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            interner.intern("l8_fn_atom_ret"),
            &[ParamSpec::new(EdgeFact::typed(bad_fn_ty))],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c42) = b.emit_const(rid, ConstVal::Int(Int::from(42)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c42], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)),
            f_int(),
            sp(),
        )?;
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, ps[0], init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let res = apply_law(&b.finish(), &interner, AlgebraLawId::SingletonFold, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, 0);
    }

    // 2. Positive control: non-failing inclusive-with-init closure step (`a * b`) fires & matches JIT.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("l8_ok"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, c42) = b.emit_const(rid, ConstVal::Int(Int::from(42)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c42], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)),
            f_int(),
            sp(),
        )?;
        let step = emit_bin_lambda(&mut b, rid, PrimOp::Mul)?;
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, step, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        let res = apply_law(&before, &interner, AlgebraLawId::SingletonFold, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, 1);
        let rep = replay_law_cert(
            &before,
            &res.module,
            &res.cert,
            &interner,
            &LawReplayContext::strict(),
        )?;
        assert_eq!(rep, Grade::Proved);
        assert_eq!(eval_jit(&before, AtomTable::default())?, "array:[int:84]");
        assert_eq!(
            eval_jit(&res.module, AtomTable::default())?,
            "array:[int:84]"
        );
    }

    // 3. Law 7 (`EmptyFold`) refuses 5-input `PrefixScan` (`len > 4` is `#arityMismatch`).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("l7_arity5"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, empty) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)),
            f_int(),
            sp(),
        )?;
        let step = emit_bin_lambda(&mut b, rid, PrimOp::Add)?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[empty, fl, step, z0, z0],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let res = apply_law(&b.finish(), &interner, AlgebraLawId::EmptyFold, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, 0);
    }
    Ok(())
}

#[test]
fn r5_u1_law14_exclusive_range_seq_make_and_edge_refusals() -> TestRes {
    let mut interner = Interner::new();
    let cfg = LawConfig::release();

    // 1. Exclusive `RangeMake { inclusive: false }(1, 4)` peels cleanly with TCB + JIT parity.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("l14_excl"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, lo) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, hi) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[lo, hi],
            f_rng_int(),
            sp(),
        )?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)),
            f_int(),
            sp(),
        )?;
        let add = emit_bin_lambda(&mut b, rid, PrimOp::Add)?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[rng, fl, add, z0],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        let res = apply_law(&before, &interner, AlgebraLawId::GenUnfoldingPeel, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, 1);
        let rep = replay_law_cert(
            &before,
            &res.module,
            &res.cert,
            &interner,
            &LawReplayContext::strict(),
        )?;
        assert_eq!(rep, Grade::Proved);
        assert_eq!(
            eval_jit(&before, AtomTable::default())?,
            "array:[int:1,int:3,int:6]"
        );
        assert_eq!(
            eval_jit(&res.module, AtomTable::default())?,
            "array:[int:1,int:3,int:6]"
        );
    }

    // 2. Non-peelable producers, empty range, non-const/non-Int range, 1-elem SeqMake, non-Array out.
    for case in 0..6u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            interner.intern("l14_edge"),
            &[ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, cb) = b.emit_const(
            rid,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
        let (coll, out_fact) = match case {
            0 => (
                b.emit_prim(
                    rid,
                    PrimOp::RangeMake { inclusive: false },
                    &[c5, c5],
                    f_rng_int(),
                    sp(),
                )?
                .1,
                f_arr_int(),
            ),
            1 => (
                b.emit_prim(
                    rid,
                    PrimOp::RangeMake { inclusive: false },
                    &[c1, ps[0]],
                    f_rng_int(),
                    sp(),
                )?
                .1,
                f_arr_int(),
            ),
            2 => (
                b.emit_prim(
                    rid,
                    PrimOp::RangeMake { inclusive: false },
                    &[cb, c5],
                    f_rng_int(),
                    sp(),
                )?
                .1,
                f_arr_int(),
            ),
            3 => (
                b.emit_prim(rid, PrimOp::SeqMake, &[c1], f_arr_int(), sp())?
                    .1,
                f_arr_int(),
            ),
            4 => {
                let (_, a1) = b.emit_prim(rid, PrimOp::ArrayMake, &[c1], f_arr_int(), sp())?;
                (
                    b.emit_prim(rid, PrimOp::ArrayConcat, &[a1, a1], f_arr_int(), sp())?
                        .1,
                    f_arr_int(),
                )
            }
            _ => (
                b.emit_prim(rid, PrimOp::SeqMake, &[c1, c5], f_arr_int(), sp())?
                    .1,
                f_int(),
            ),
        };
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)),
            f_int(),
            sp(),
        )?;
        let add = emit_bin_lambda(&mut b, rid, PrimOp::Add)?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[coll, fl, add, z0],
            out_fact,
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let res = apply_law(&b.finish(), &interner, AlgebraLawId::GenUnfoldingPeel, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, 0, "case {case} must not peel");
    }
    Ok(())
}
