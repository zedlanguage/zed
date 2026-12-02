//! 100% safe (zero `unsafe`) real Cranelift JIT before-vs-after execution
//! equivalence tests for ABI-sensitive `R3-03a2` (`laws-28`) algebraic laws,
//! verifying bit-identical outputs AND `ctx.heap.live_objects() == 0` under
//! both `enable_proof_opts: false` and `enable_proof_opts: true`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{LawConfig, apply_law};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::{AlgebraLawId, validate_verify_cert};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
    ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirRemapOp, ZirType,
    plan_module_rc, validate_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn eval_jit_canonical(
    module: &ZirModule,
    atoms: AtomTable,
    enable_proof_opts: bool,
    args: &[OwnedWord],
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("module missing entry")?;
    let arg_refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_func_owned(entry, &mut ctx, &arg_refs)?;
    let formatted = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "RC leak detected after JIT execution"
    );
    Ok(formatted)
}

fn assert_jit_parity(
    before: &ZirModule,
    interner: &Interner,
    atoms: AtomTable,
    law: AlgebraLawId,
    expect_fire: bool,
    arg_sets: &[Vec<OwnedWord>],
) -> Result<String, Box<dyn Error>> {
    validate_module(before)?;
    let res = apply_law(before, interner, law, &LawConfig::release())?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    if expect_fire {
        assert!(!res.cert.steps.is_empty(), "expected {law:?} to fire");
    } else {
        assert!(res.cert.steps.is_empty(), "expected {law:?} to refuse");
    }
    let mut last = String::new();
    for args in arg_sets {
        for proof_opts in [false, true] {
            let b_out = eval_jit_canonical(before, atoms, proof_opts, args)?;
            let a_out = eval_jit_canonical(&res.module, atoms, proof_opts, args)?;
            assert_eq!(
                b_out, a_out,
                "JIT parity mismatch for {law:?} (proof_opts={proof_opts})"
            );
            last = a_out;
        }
    }
    Ok(last)
}

fn emit_pred_gt(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arity: usize,
    arg_idx: usize,
    threshold: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let specs = vec![ParamSpec::new(f_int()); arity];
    let (lr, lp) = b.create_region(RegionKind::Lambda, &specs)?;
    let (_, c) = b.emit_const(lr, ConstVal::Int(Int::from(threshold)), f_int(), sp())?;
    let (_, cmp) = b.emit_prim(lr, PrimOp::Gt, &[lp[arg_idx], c], f_bool(), sp())?;
    b.set_region_results(lr, &[cmp])?;
    let (_, lam) = b.emit_lambda(
        rid,
        lr,
        u32::try_from(arity)?,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int; arity],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    Ok(lam)
}

// ============================================================================
// 1. Law 17 ElseRecovery: [caught_atom, forwarded_int] JIT parity
// ============================================================================

#[test]
fn jit_parity_law17_else_recovery_param_order() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f = interner.intern("main");
    let boom = interner.intern("boom");
    let f_boom = EdgeFact::typed(ZirType::Atom(Some(boom)));

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    let (_, e_atom) = b.emit_const(eb, ConstVal::Atom(boom), f_boom.clone(), sp())?;
    b.set_region_results(eb, &[e_atom])?;
    let (hr, hp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_boom), ParamSpec::new(f_int())],
    )?;
    let (_, is_boom) = b.emit_prim(hr, PrimOp::AtomIs(boom), &[hp[0]], f_bool(), sp())?;
    let (_, c100) = b.emit_const(hr, ConstVal::Int(Int::from(100)), f_int(), sp())?;
    let (_, added) = b.emit_prim(hr, PrimOp::Add, &[hp[1], c100], f_int(), sp())?;
    let (b_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_neg) = b.emit_const(b_f, ConstVal::Int(Int::from(-1)), f_int(), sp())?;
    b.set_region_results(b_f, &[c_neg])?;
    let (b_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b_t, &[added])?;
    let (_, g) = b.emit_gamma(hr, is_boom, &[], &[b_f, b_t], &[f_int()], sp())?;
    b.set_region_results(hr, &[g[0]])?;
    let (_, out) = b.emit_else_handle(
        rid,
        eb,
        &[ElseArm {
            atom: boom,
            handler: hr,
        }],
        None,
        &[ps[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(rid, &[out[0]])?;
    let res = assert_jit_parity(
        &b.finish(),
        &interner,
        atoms,
        AlgebraLawId::ElseRecovery,
        true,
        &[vec![OwnedWord::int(42)]],
    )?;
    assert_eq!(res, "int:142");
    Ok(())
}

// ============================================================================
// 2. Law 16 FailureBubbling: Add(#e1, 5), Add(#e1, #e1), refused Add(#e1, #e2)
// ============================================================================

#[test]
fn jit_parity_law16_failure_bubbling_and_errs_merge() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f = interner.intern("main");
    let e1 = interner.intern("e1");
    let e2 = interner.intern("e2");
    let f_e1 = EdgeFact::typed(ZirType::Atom(Some(e1)));
    let f_e2 = EdgeFact::typed(ZirType::Atom(Some(e2)));

    // Case A: Add(#e1, 5) fires -> #e1.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, a1) = b.emit_const(rid, ConstVal::Atom(e1), f_e1.clone(), sp())?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[a1, c5], EdgeFact::default(), sp())?;
        b.set_region_results(rid, &[sum])?;
        let out = assert_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::FailureBubbling,
            true,
            &[vec![]],
        )?;
        assert_eq!(out, format!("atom:{}", e1.raw()));
    }

    // Case B: Add(#e1, #e1) fires -> #e1.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, a1) = b.emit_const(rid, ConstVal::Atom(e1), f_e1.clone(), sp())?;
        let (_, a2) = b.emit_const(rid, ConstVal::Atom(e1), f_e1.clone(), sp())?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[a1, a2], EdgeFact::default(), sp())?;
        b.set_region_results(rid, &[sum])?;
        assert_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::FailureBubbling,
            true,
            &[vec![]],
        )?;
    }

    // Case C: Add(#e1, #e2) refused -> both return merged #errs.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, a1) = b.emit_const(rid, ConstVal::Atom(e1), f_e1, sp())?;
        let (_, a2) = b.emit_const(rid, ConstVal::Atom(e2), f_e2, sp())?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[a1, a2], EdgeFact::default(), sp())?;
        b.set_region_results(rid, &[sum])?;
        assert_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::FailureBubbling,
            false,
            &[vec![]],
        )?;
    }
    Ok(())
}

// ============================================================================
// 3. Law 21 JoinEquivalence: anti-join, JoinDiff, JoinNWay(6), refused left-outer
// ============================================================================

#[test]
fn jit_parity_law21_join_equivalence() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f = interner.intern("main");

    // Case A: Right anti-join Join3(∅, {1->10}, 16) fires -> {1->10}.
    // Case B: Left outer Join3({1->10}, ∅, 1|4) refused -> preserves (10, #none).
    for (left_empty, flags, expect_fire) in [(true, 16i64, true), (false, 1 | 4, false)] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, non_empty) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v1], f_map_int(), sp())?;
        let (_, empty) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(flags)), f_int(), sp())?;
        let (lhs, rhs) = if left_empty {
            (empty, non_empty)
        } else {
            (non_empty, empty)
        };
        let (_, j) = b.emit_prim(rid, PrimOp::Join3, &[lhs, rhs, fl], f_map_int(), sp())?;
        b.set_region_results(rid, &[j])?;
        assert_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::JoinEquivalence,
            expect_fire,
            &[vec![]],
        )?;
    }

    // Case C: JoinDiff(m, m) -> empty map; Case D: JoinNWay(6, s, s) -> empty SeqMake.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, m) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v1], f_map_int(), sp())?;
        let (_, m0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, jd) = b.emit_prim(rid, PrimOp::JoinDiff, &[m, m, m0], f_map_int(), sp())?;
        b.set_region_results(rid, &[jd])?;
        assert_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::JoinEquivalence,
            true,
            &[vec![]],
        )?;
    }
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[c1, c5],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
            sp(),
        )?;
        let (_, seq) = b.emit_prim(rid, PrimOp::SeqMake, &[tup], f_arr_int(), sp())?;
        let (_, m6) = b.emit_const(rid, ConstVal::Int(Int::from(6)), f_int(), sp())?;
        let (_, jn) = b.emit_prim(rid, PrimOp::JoinNWay, &[m6, seq, seq], f_arr_int(), sp())?;
        b.set_region_results(rid, &[jn])?;
        assert_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::JoinEquivalence,
            true,
            &[vec![]],
        )?;
    }
    Ok(())
}

// ============================================================================
// 4. Law 20 DiscardFamFusion & Law 22 PredicatePushdown JIT parity
// ============================================================================

#[test]
fn jit_parity_laws_20_and_22_discard_and_pushdown() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f = interner.intern("main");

    // Law 4: 2-arg (k, v) DiscardIdentityFusion on MapMake([(1, 100), (20, 2), (30, 300)]).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(100)), f_int(), sp())?;
        let (_, k2) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, v2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, k3) = b.emit_const(rid, ConstVal::Int(Int::from(30)), f_int(), sp())?;
        let (_, v3) = b.emit_const(rid, ConstVal::Int(Int::from(300)), f_int(), sp())?;
        let (_, map) = b.emit_prim(
            rid,
            PrimOp::MapMake,
            &[k1, v1, k2, v2, k3, v3],
            f_map_int(),
            sp(),
        )?;
        let pk = emit_pred_gt(&mut b, rid, 2, 0, 10)?;
        let pv = emit_pred_gt(&mut b, rid, 2, 1, 50)?;
        let (n1, d1) = b.emit_prim(rid, PrimOp::Discard, &[map, pk], f_map_int(), sp())?;
        let (n2, d2) = b.emit_prim(rid, PrimOp::Discard, &[d1, pv], f_map_int(), sp())?;
        b.set_region_results(rid, &[d2])?;
        let mut m = b.finish();
        for nid in [n1, n2] {
            m.remaps.push(NodeRemapInfo {
                node: nid,
                op: ZirRemapOp::Discard { top_down: false },
                cert: None,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        assert_jit_parity(
            &m,
            &interner,
            atoms,
            AlgebraLawId::DiscardIdentityFusion,
            true,
            &[vec![]],
        )?;
    }

    // Law 20: 1-arg value pred vs 2-arg key pred on MapMake([(1, 100), (200, 2)]).
    for (arity, arg_idx) in [(1usize, 0usize), (2, 0)] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(100)), f_int(), sp())?;
        let (_, k2) = b.emit_const(rid, ConstVal::Int(Int::from(200)), f_int(), sp())?;
        let (_, v2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, map) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v1, k2, v2], f_map_int(), sp())?;
        let p = emit_pred_gt(&mut b, rid, arity, arg_idx, 50)?;
        let (dnid, disc) = b.emit_prim(rid, PrimOp::Discard, &[map, p], f_map_int(), sp())?;
        b.set_region_results(rid, &[disc])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dnid,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        assert_jit_parity(
            &m,
            &interner,
            atoms,
            AlgebraLawId::DiscardFamFusion,
            true,
            &[vec![]],
        )?;
    }

    // Law 22: 2-arg key-only pushdown on inner Join3 AND 1-arg pushdown on left_semi Join3.
    for (flags, arity) in [(4i64, 2usize), (4 | (2 << 10), 1)] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, k2) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, v2) = b.emit_const(rid, ConstVal::Int(Int::from(200)), f_int(), sp())?;
        let (_, ml) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v1, k2, v2], f_map_int(), sp())?;
        let (_, mr) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v2, k2, v1], f_map_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(flags)), f_int(), sp())?;
        let (_, j) = b.emit_prim(rid, PrimOp::Join3, &[ml, mr, fl], f_map_int(), sp())?;
        let p = emit_pred_gt(&mut b, rid, arity, 0, 15)?;
        let (dnid, disc) = b.emit_prim(rid, PrimOp::Discard, &[j, p], f_map_int(), sp())?;
        b.set_region_results(rid, &[disc])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dnid,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        assert_jit_parity(
            &m,
            &interner,
            atoms,
            AlgebraLawId::PredicatePushdown,
            true,
            &[vec![]],
        )?;
    }
    Ok(())
}

// ============================================================================
// 5. Law 18 ConditionalCommuting & Law 13 FixFusion JIT parity
// ============================================================================

#[test]
fn jit_parity_laws_18_and_13_gamma_and_theta() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f = interner.intern("main");

    // Law 18: Add(Gamma(b, [10, 20]), 5) for both false and true.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_bool())], true, sp())?;
        b.set_entry(fid);
        let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c10) = b.emit_const(bf, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        b.set_region_results(bf, &[c10])?;
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c20) = b.emit_const(bt, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        b.set_region_results(bt, &[c20])?;
        let (_, g) = b.emit_gamma(rid, ps[0], &[], &[bf, bt], &[f_int()], sp())?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, out) = b.emit_prim(rid, PrimOp::Add, &[g[0], c5], f_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let res = assert_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::ConditionalCommuting,
            true,
            &[vec![OwnedWord::bool(false)], vec![OwnedWord::bool(true)]],
        )?;
        assert_eq!(res, "int:25");
    }

    // Law 13: Two lockstep Theta loops (sum & product) fused into one.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;

        let (tb1, tp1) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, one1) = b.emit_const(tb1, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, lim1) = b.emit_const(tb1, ConstVal::Int(Int::from(6)), f_int(), sp())?;
        let (_, ni1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], one1], f_int(), sp())?;
        let (_, na1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[1], ni1], f_int(), sp())?;
        let (_, cond1) = b.emit_prim(tb1, PrimOp::Lt, &[ni1, lim1], f_bool(), sp())?;
        b.set_region_results(tb1, &[cond1, ni1, na1])?;

        let (tb2, tp2) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, one2) = b.emit_const(tb2, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, lim2) = b.emit_const(tb2, ConstVal::Int(Int::from(6)), f_int(), sp())?;
        let (_, ni2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], one2], f_int(), sp())?;
        let (_, na2) = b.emit_prim(tb2, PrimOp::Mul, &[tp2[1], ni2], f_int(), sp())?;
        let (_, cond2) = b.emit_prim(tb2, PrimOp::Lt, &[ni2, lim2], f_bool(), sp())?;
        b.set_region_results(tb2, &[cond2, ni2, na2])?;

        let (_, o1) = b.emit_theta(rid, tb1, &[c0, c0], &[f_int(), f_int()], sp())?;
        let (_, o2) = b.emit_theta(rid, tb2, &[c0, c1], &[f_int(), f_int()], sp())?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[o1[1], o2[1]],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        let out = assert_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::FixFusion,
            true,
            &[vec![]],
        )?;
        assert_eq!(out, "tuple:(int:21,int:720)");
    }
    Ok(())
}

// ============================================================================
// 6. inline_region_into LoadParam(0) JIT parity (param-bearing & 0-param caller)
// ============================================================================

#[test]
fn jit_parity_inline_load_param_never_aliases_caller_params() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f = interner.intern("main");

    // Case A: main(x = 999) inlines Gamma(true, [42], ...) whose taken branch uses LoadParam(0).
    // Must evaluate to int:42, NEVER int:999!
    for with_caller_param in [true, false] {
        let mut b = ModuleBuilder::new();
        let params = if with_caller_param {
            vec![ParamSpec::new(f_int())]
        } else {
            Vec::new()
        };
        let (fid, rid, _) = b.begin_function(f, &params, true, sp())?;
        b.set_entry(fid);
        let (_, cond) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
        let (_, c42) = b.emit_const(rid, ConstVal::Int(Int::from(42)), f_int(), sp())?;
        let (bf, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        let (_, c0) = b.emit_const(bf, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(bf, &[c0])?;
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        let (_, loaded) = b.emit_load_param(bt, 0, f_int(), sp())?;
        b.set_region_results(bt, &[loaded])?;
        let (_, g) = b.emit_gamma(rid, cond, &[c42], &[bf, bt], &[f_int()], sp())?;
        b.set_region_results(rid, &[g[0]])?;
        let args = if with_caller_param {
            vec![vec![OwnedWord::int(999)]]
        } else {
            vec![vec![]]
        };
        let out = assert_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::ConditionalCommuting,
            true,
            &args,
        )?;
        assert_eq!(out, "int:42");
    }
    Ok(())
}
