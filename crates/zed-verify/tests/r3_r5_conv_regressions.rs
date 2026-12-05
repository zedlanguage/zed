//! Ring-R3 Round-5 convergence (`R3-R5-CONV`) TCB verifier `#1077` regressions:
//! - `R5-U1` Law 14 (`GenUnfoldingPeel`), Law 8 (`SingletonFold`), Law 9
//!   (`FoldDisjointUnion` strict float refusal), and Law 7 (`EmptyFold` arity `<= 4`);
//! - `R5-U2` TCB `find_multi_use_unique_values` rejecting `PrimOp::Add` on `Str`
//!   (`rope_concat`), `Unknown`, `Union([Int, Str])`, and `Const(Atom)` with forged
//!   non-atom `EdgeFact`, while accepting strictly numeric non-atom `Add`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, LawReplayContext, LawReplayError, RewriteStep, StepJustification,
    find_multi_use_unique_values, replay_law_step,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirType, alpha_hash_module,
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
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_str() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_rng_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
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
    let (_, a) = b.emit_const(lr, ConstVal::Atom(boom), f_boom, sp())?;
    b.set_region_results(lr, &[a])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Atom(Some(boom))],
    });
    Ok(b.emit_lambda(rid, lr, 2, 1, &[], fn_ty, sp())?.1)
}

fn assert_forged_step_rejected(
    m: &zed_zir::ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestRes {
    matched.sort_unstable();
    matched.dedup();
    let h = alpha_hash_module(m, interner)?;
    let step = RewriteStep {
        before: h,
        after: h,
        matched,
        justification: StepJustification::Law { law, side: None },
    };
    let res = replay_law_step(m, m, &step, interner, ctx);
    assert!(
        matches!(res, Err(LawReplayError::SideConditionFailed { law: l, .. }) if l == law),
        "forged {law:?} step must fail with SideConditionFailed (got {res:?})"
    );
    Ok(())
}

#[test]
fn r5_u1_verify_law14_rejects_fast_op_arity1_allow_atom_acc_failing_step_and_i64_max() -> TestRes {
    let mut interner = Interner::new();
    let boom = interner.intern("boom");
    let strict = LawReplayContext::strict();

    // 1. Literal-seq cases: fast_op != 0, 1-arg lambda, allow_atom_acc, failing-atom lambda.
    for case in 0..4u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("v_l14"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, c20) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (cn, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c10, c20], f_arr_int(), sp())?;
        let flags = match case {
            0 | 1 => SCAN_FLAG_HAS_INIT | SCAN_FAST_OP_INT_ADD,
            2 => SCAN_FLAG_HAS_INIT | SCAN_FLAG_ALLOW_ATOM_ACC,
            _ => SCAN_FLAG_HAS_INIT,
        };
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(flags)), f_int(), sp())?;
        let step = match case {
            0 | 2 => emit_bin_lambda(&mut b, rid, PrimOp::Mul)?,
            1 => {
                let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
                b.set_region_results(lr, &[lp[0]])?;
                let fn_ty = EdgeFact::typed(ZirType::Function {
                    params: vec![ZirType::Int],
                    results: vec![ZirType::Int],
                });
                b.emit_lambda(rid, lr, 1, 1, &[], fn_ty, sp())?.1
            }
            _ => emit_atom_step_lambda(&mut b, rid, boom)?,
        };
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, step, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        assert_forged_step_rejected(
            &b.finish(),
            AlgebraLawId::GenUnfoldingPeel,
            vec![cn.0, sn.0],
            &interner,
            &strict,
        )?;
    }

    // 2. `RangeMake { inclusive: true }(i64::MAX, i64::MAX)` MUST be rejected by replay!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("v_l14_max"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, c_max) = b.emit_const(rid, ConstVal::Int(Int::from(i64::MAX)), f_int(), sp())?;
        let (rn, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: true },
            &[c_max, c_max],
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
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[rng, fl, add_lam, z0],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        assert_forged_step_rejected(
            &b.finish(),
            AlgebraLawId::GenUnfoldingPeel,
            vec![rn.0, sn.0],
            &interner,
            &strict,
        )?;
    }
    Ok(())
}

#[test]
fn r5_u1_verify_law8_inclusive_atom_step_law9_strict_float_and_law7_arity5_rejected() -> TestRes {
    let mut interner = Interner::new();
    let boom = interner.intern("boom");
    let strict = LawReplayContext::strict();

    // 1. Law 8 inclusive-with-init failing-atom closure step MUST be rejected by replay!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("v_l8"), &[], true, sp())?;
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
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, step, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        assert_forged_step_rejected(
            &b.finish(),
            AlgebraLawId::SingletonFold,
            vec![sn.0],
            &interner,
            &strict,
        )?;
    }

    // 1b. Law 8 inclusive-with-init opaque Function param returning Atom-union MUST be rejected!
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
            interner.intern("v_l8_fn_atom"),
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
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, ps[0], init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        assert_forged_step_rejected(
            &b.finish(),
            AlgebraLawId::SingletonFold,
            vec![sn.0],
            &interner,
            &strict,
        )?;
    }

    // 2. Law 9 canonical Gamma+Theta F64 Add (`-0.0`) split MUST be rejected under strict().
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            interner.intern("v_l9_f64_strict"),
            &[ParamSpec::new(f_arr_f64()), ParamSpec::new(f_arr_f64())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (un, cat) =
            b.emit_prim(rid, PrimOp::ArrayConcat, &[ps[0], ps[1]], f_arr_f64(), sp())?;
        let (_, zf) = b.emit_const(rid, ConstVal::F64(CanonF64::new(-0.0)), f_f64(), sp())?;
        let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[cat], f_int(), sp())?;
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, cond) = b.emit_prim(rid, PrimOp::Lt, &[c0, len_v], f_bool(), sp())?;
        let (be, pe) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f_arr_f64()), ParamSpec::new(f_f64())],
        )?;
        b.set_region_results(be, &[pe[1]])?;
        let (bl, pl) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f_arr_f64()), ParamSpec::new(f_f64())],
        )?;
        let (_, ll) = b.emit_prim(bl, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?;
        let (_, l0) = b.emit_const(bl, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_f64())],
        )?;
        let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[pl[0], tp[0]], f_f64(), sp())?;
        let (_, ac) = b.emit_prim(tb, PrimOp::Add, &[tp[1], el], f_f64(), sp())?;
        let (_, o1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, i1) = b.emit_prim(tb, PrimOp::Add, &[tp[0], o1], f_int(), sp())?;
        let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[i1, ll], f_bool(), sp())?;
        b.set_region_results(tb, &[tc, i1, ac])?;
        let (_, to) = b.emit_theta(bl, tb, &[l0, pl[1]], &[f_int(), f_f64()], sp())?;
        b.set_region_results(bl, &[to[1]])?;
        let (gn, go) = b.emit_gamma(rid, cond, &[cat, zf], &[be, bl], &[f_f64()], sp())?;
        b.set_region_results(rid, &[go[0]])?;
        assert_forged_step_rejected(
            &b.finish(),
            AlgebraLawId::FoldDisjointUnion,
            vec![un.0, gn.0],
            &interner,
            &strict,
        )?;
    }

    // 3. Law 7 with 5-arg `PrefixScan` MUST be rejected by replay!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("v_l7_a5"), &[], true, sp())?;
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
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[empty, fl, step, z0, z0],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        assert_forged_step_rejected(
            &b.finish(),
            AlgebraLawId::EmptyFold,
            vec![sn.0],
            &interner,
            &strict,
        )?;
    }
    Ok(())
}

#[test]
fn r5_u2_tcb_unique_alias_rejects_str_add_and_forged_const_atom_allows_numeric_add() -> TestRes {
    let mut interner = Interner::new();
    let tag = interner.intern("e");

    // 1. `[REPRO-2B-I]`: `s1 = Const(Str("hello")) [Unique]; cat = Add(s1, ""); (cat, s1)`
    //    MUST detect `s1` as conflicting (because `Add` on `Str` calls `rope_concat` and retains!).
    {
        let mut b = ModuleBuilder::new();
        let (fid, r, _) = b.begin_function(interner.intern("str_add_unique"), &[], true, sp())?;
        b.set_entry(fid);
        let f_str_u = EdgeFact {
            alias: AliasClass::Unique,
            ..f_str()
        };
        let (_, s1) = b.emit_const(
            r,
            ConstVal::Str("hello_world_rope".to_owned()),
            f_str_u,
            sp(),
        )?;
        let (_, emp) = b.emit_const(r, ConstVal::Str(String::new()), f_str(), sp())?;
        let (_, cat) = b.emit_prim(r, PrimOp::Add, &[s1, emp], f_str(), sp())?;
        let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[cat, s1], f_unk(), sp())?;
        b.set_region_results(r, &[out])?;
        assert_eq!(find_multi_use_unique_values(&b.finish()), vec![s1]);
    }

    // 2. `Unknown` and `Union([Int, Str])` operands on `Add` MUST also fail closed.
    for rhs_ty in [
        ZirType::Unknown,
        ZirType::Union(vec![ZirType::Int, ZirType::Str]),
    ] {
        let mut b = ModuleBuilder::new();
        let f_int_u = EdgeFact {
            alias: AliasClass::Unique,
            ..f_int()
        };
        let (fid, r, ps) = b.begin_function(
            interner.intern("add_non_num"),
            &[
                ParamSpec::new(f_int_u),
                ParamSpec::new(EdgeFact::typed(rhs_ty)),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, sum) = b.emit_prim(r, PrimOp::Add, &[ps[0], ps[1]], f_unk(), sp())?;
        let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[sum, ps[0]], f_unk(), sp())?;
        b.set_region_results(r, &[out])?;
        assert_eq!(find_multi_use_unique_values(&b.finish()), vec![ps[0]]);
    }

    // 3. Forged `Const(Atom(#e))` carrying `EdgeFact { ty: Int, alias: Unique }` passed to `ArrayLen`
    //    MUST fail closed via `Const(Atom)` origin guard.
    {
        let mut b = ModuleBuilder::new();
        let (fid, r, _) =
            b.begin_function(interner.intern("forged_const_atom"), &[], true, sp())?;
        b.set_entry(fid);
        let forged_u = EdgeFact {
            alias: AliasClass::Unique,
            ..f_int()
        };
        let (_, ca) = b.emit_const(r, ConstVal::Atom(tag), forged_u, sp())?;
        let (_, ln) = b.emit_prim(r, PrimOp::ArrayLen, &[ca], f_int(), sp())?;
        let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[ln, ca], f_unk(), sp())?;
        b.set_region_results(r, &[out])?;
        assert_eq!(find_multi_use_unique_values(&b.finish()), vec![ca]);
    }

    // 4. Positive control: strictly numeric non-atom `Add(x: Unique Int, c1: Int)` stays Borrowed.
    {
        let mut b = ModuleBuilder::new();
        let f_int_u = EdgeFact {
            alias: AliasClass::Unique,
            ..f_int()
        };
        let (fid, r, ps) = b.begin_function(
            interner.intern("num_add_ok"),
            &[ParamSpec::new(f_int_u), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, sum) = b.emit_prim(r, PrimOp::Add, &[ps[0], ps[1]], f_int(), sp())?;
        let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[sum, ps[0]], f_unk(), sp())?;
        b.set_region_results(r, &[out])?;
        assert!(find_multi_use_unique_values(&b.finish()).is_empty());
    }
    Ok(())
}
