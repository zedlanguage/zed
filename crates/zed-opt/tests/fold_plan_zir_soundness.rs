//! Soundness regression tests for ZIR fold extraction covering:
//! - single-use enforcement on `next` (`cond` reading `next`, duplicate results),
//! - `LoadParam` read tracking and explicit `Return` nodes in valid loops,
//! - transitive `ApplyTarget::Direct` and conservative `ApplyTarget::Indirect` purity,
//! - strict concrete pure carrier checks on `other` and `init` (rejecting `Unknown`,
//!   mismatched carriers, unions, and non-`Pure` `init`).

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::{Determinism, FoldPolicy, OptError, extract_fold_plans};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, PrimOp, Purity, RegionKind,
    ZirType,
};

fn f(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

#[test]
fn rejects_next_used_by_cond_or_duplicate_results() -> Result<(), OptError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();

    // 1. Continuation predicate reads `acc_next` (`cont = Lt(acc_next, limit)`):
    //    intermediate prefixes control loop termination, so slot 0 must be rejected.
    let mut b1 = ModuleBuilder::new();
    let (fid1, r1, _) = b1
        .begin_function(interner.intern("cond_reads_next"), &[], true, sp)
        .map_err(OptError::InvalidZir)?;
    b1.set_entry(fid1);
    let (_, z1) = b1
        .emit_const(r1, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (tb1, tbp1) = b1
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(f(ZirType::Int))])
        .map_err(OptError::InvalidZir)?;
    let (_, one1) = b1
        .emit_const(tb1, ConstVal::Int(Int::one()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, lim1) = b1
        .emit_const(tb1, ConstVal::Int(Int::from(100i64)), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, acc_next1) = b1
        .emit_prim(tb1, PrimOp::Add, &[tbp1[0], one1], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, cont1) = b1
        .emit_prim(tb1, PrimOp::Lt, &[acc_next1, lim1], f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    b1.set_region_results(tb1, &[cont1, acc_next1])
        .map_err(OptError::InvalidZir)?;
    let (_, outs1) = b1
        .emit_theta(r1, tb1, &[z1], &[f(ZirType::Int)], sp)
        .map_err(OptError::InvalidZir)?;
    b1.set_region_results(r1, &[outs1[0]])
        .map_err(OptError::InvalidZir)?;
    assert!(extract_fold_plans(&b1.finish(), Determinism::BitIdentical)?.is_empty());

    // 2. Sibling result slot duplicates `acc_next`: `results = [cont, acc_next, acc_next]`.
    let mut b2 = ModuleBuilder::new();
    let (fid2, r2, _) = b2
        .begin_function(interner.intern("dup_next_result"), &[], true, sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_entry(fid2);
    let (_, z2) = b2
        .emit_const(r2, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (tb2, tbp2) = b2
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(f(ZirType::Int)),
            ],
        )
        .map_err(OptError::InvalidZir)?;
    let (_, one2) = b2
        .emit_const(tb2, ConstVal::Int(Int::one()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, acc_next2) = b2
        .emit_prim(tb2, PrimOp::Add, &[tbp2[0], one2], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, cont2) = b2
        .emit_const(tb2, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_region_results(tb2, &[cont2, acc_next2, acc_next2])
        .map_err(OptError::InvalidZir)?;
    let (_, outs2) = b2
        .emit_theta(r2, tb2, &[z2, z2], &[f(ZirType::Int), f(ZirType::Int)], sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_region_results(r2, &[outs2[0]])
        .map_err(OptError::InvalidZir)?;
    assert!(extract_fold_plans(&b2.finish(), Determinism::BitIdentical)?.is_empty());
    Ok(())
}

#[test]
fn tracks_load_param_uses_and_allows_explicit_return() -> Result<(), OptError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();

    // 1. `LoadParam { index: 0 }` reads slot 0's accumulator into `cond`:
    //    `param` has 2 semantic uses, so extraction must reject it.
    let mut b1 = ModuleBuilder::new();
    let (fid1, r1, _) = b1
        .begin_function(interner.intern("load_param_leak"), &[], true, sp)
        .map_err(OptError::InvalidZir)?;
    b1.set_entry(fid1);
    let (_, z1) = b1
        .emit_const(r1, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (tb1, tbp1) = b1
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(f(ZirType::Int))])
        .map_err(OptError::InvalidZir)?;
    let (_, one1) = b1
        .emit_const(tb1, ConstVal::Int(Int::one()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, acc_next1) = b1
        .emit_prim(tb1, PrimOp::Add, &[tbp1[0], one1], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, loaded) = b1
        .emit_load_param(tb1, 0, f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, cont1) = b1
        .emit_prim(tb1, PrimOp::Lt, &[loaded, one1], f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    b1.set_region_results(tb1, &[cont1, acc_next1])
        .map_err(OptError::InvalidZir)?;
    let (_, outs1) = b1
        .emit_theta(r1, tb1, &[z1], &[f(ZirType::Int)], sp)
        .map_err(OptError::InvalidZir)?;
    b1.set_region_results(r1, &[outs1[0]])
        .map_err(OptError::InvalidZir)?;
    assert!(extract_fold_plans(&b1.finish(), Determinism::BitIdentical)?.is_empty());

    // 2. Valid pure fold loop with an explicit `Return` node duplicating `region.results`
    //    must still extract cleanly (`Return` is not double-counted as an extra use).
    let mut b2 = ModuleBuilder::new();
    let (fid2, r2, _) = b2
        .begin_function(interner.intern("explicit_return_valid"), &[], true, sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_entry(fid2);
    let (_, z2) = b2
        .emit_const(r2, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (tb2, tbp2) = b2
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(f(ZirType::Int))])
        .map_err(OptError::InvalidZir)?;
    let (_, one2) = b2
        .emit_const(tb2, ConstVal::Int(Int::one()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, acc_next2) = b2
        .emit_prim(tb2, PrimOp::Add, &[tbp2[0], one2], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, cont2) = b2
        .emit_const(tb2, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_region_results(tb2, &[cont2, acc_next2])
        .map_err(OptError::InvalidZir)?;
    let _ = b2
        .emit_return(tb2, &[cont2, acc_next2], sp)
        .map_err(OptError::InvalidZir)?;
    let (_, outs2) = b2
        .emit_theta(r2, tb2, &[z2], &[f(ZirType::Int)], sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_region_results(r2, &[outs2[0]])
        .map_err(OptError::InvalidZir)?;
    let _ = b2
        .emit_return(r2, &[outs2[0]], sp)
        .map_err(OptError::InvalidZir)?;
    let folds = extract_fold_plans(&b2.finish(), Determinism::BitIdentical)?;
    assert_eq!(folds.len(), 1);
    assert_eq!(folds[0].plan.policy, FoldPolicy::UnorderedAssociative);
    Ok(())
}

#[test]
fn propagates_direct_and_indirect_apply_purity() -> Result<(), OptError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let port_sym = interner.intern("io_apply");
    let st_f = EdgeFact {
        ty: ZirType::State(port_sym),
        purity: Purity::Impure,
        ..EdgeFact::unknown()
    };

    // 1. Transitive Direct Apply chain: Theta -> wrapper -> leaf(PortCall), with a
    //    `Purity::Pure` Int return edge on every Apply, must still be rejected as impure.
    let mut b1 = ModuleBuilder::new();
    let (leaf_fid, leaf_r, leaf_p) = b1
        .begin_function(
            interner.intern("leaf_impure"),
            &[ParamSpec::new(st_f.clone())],
            false,
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    let (_, leaf_one) = b1
        .emit_const(leaf_r, ConstVal::Int(Int::one()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, leaf_st) = b1
        .emit_port_call(
            leaf_r,
            port_sym,
            PortOp::Push,
            &[leaf_p[0], leaf_one],
            std::slice::from_ref(&st_f),
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b1.set_region_results(leaf_r, &[leaf_one, leaf_st[0]])
        .map_err(OptError::InvalidZir)?;

    let (wrap_fid, wrap_r, wrap_p) = b1
        .begin_function(
            interner.intern("wrap_impure"),
            &[ParamSpec::new(st_f.clone())],
            false,
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    let (_, w_out) = b1
        .emit_apply(
            wrap_r,
            ApplyTarget::Direct(leaf_fid),
            &[wrap_p[0]],
            &[f(ZirType::Int), st_f.clone()],
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b1.set_region_results(wrap_r, &[w_out[0], w_out[1]])
        .map_err(OptError::InvalidZir)?;

    let (main_fid, main_r, main_p) = b1
        .begin_function(
            interner.intern("caller_impure"),
            &[ParamSpec::new(st_f.clone())],
            true,
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b1.set_entry(main_fid);
    let (_, z1) = b1
        .emit_const(main_r, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (tb1, tbp1) = b1
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(st_f.clone()),
            ],
        )
        .map_err(OptError::InvalidZir)?;
    let (_, step1) = b1
        .emit_apply(
            tb1,
            ApplyTarget::Direct(wrap_fid),
            &[tbp1[1]],
            &[f(ZirType::Int), st_f.clone()],
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    let (_, next1) = b1
        .emit_prim(tb1, PrimOp::Add, &[tbp1[0], step1[0]], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, c1) = b1
        .emit_const(tb1, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    b1.set_region_results(tb1, &[c1, next1, step1[1]])
        .map_err(OptError::InvalidZir)?;
    let (_, outs1) = b1
        .emit_theta(main_r, tb1, &[z1, main_p[0]], &[f(ZirType::Int), st_f], sp)
        .map_err(OptError::InvalidZir)?;
    b1.set_region_results(main_r, &[outs1[0]])
        .map_err(OptError::InvalidZir)?;
    assert!(extract_fold_plans(&b1.finish(), Determinism::BitIdentical)?.is_empty());

    // 2. Direct Apply to a genuinely pure helper still extracts cleanly.
    let mut b2 = ModuleBuilder::new();
    let (pure_fid, pure_r, _) = b2
        .begin_function(interner.intern("pure_step"), &[], false, sp)
        .map_err(OptError::InvalidZir)?;
    let (_, one_p) = b2
        .emit_const(pure_r, ConstVal::Int(Int::one()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_region_results(pure_r, &[one_p])
        .map_err(OptError::InvalidZir)?;
    let (m2_fid, m2_r, _) = b2
        .begin_function(interner.intern("caller_pure"), &[], true, sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_entry(m2_fid);
    let (_, z2) = b2
        .emit_const(m2_r, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (tb2, tbp2) = b2
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(f(ZirType::Int))])
        .map_err(OptError::InvalidZir)?;
    let (_, step2) = b2
        .emit_apply(
            tb2,
            ApplyTarget::Direct(pure_fid),
            &[],
            &[f(ZirType::Int)],
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    let (_, next2) = b2
        .emit_prim(tb2, PrimOp::Add, &[tbp2[0], step2[0]], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, c2) = b2
        .emit_const(tb2, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_region_results(tb2, &[c2, next2])
        .map_err(OptError::InvalidZir)?;
    let (_, outs2) = b2
        .emit_theta(m2_r, tb2, &[z2], &[f(ZirType::Int)], sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_region_results(m2_r, &[outs2[0]])
        .map_err(OptError::InvalidZir)?;
    assert_eq!(
        extract_fold_plans(&b2.finish(), Determinism::BitIdentical)?.len(),
        1
    );

    // 3. Indirect closure Apply inside ThetaBody is conservatively rejected as impure.
    let mut b3 = ModuleBuilder::new();
    let fn_ty = ZirType::Function {
        params: vec![],
        results: vec![ZirType::Int],
    };
    let (m3_fid, m3_r, m3_p) = b3
        .begin_function(
            interner.intern("caller_indirect"),
            &[ParamSpec::new(f(fn_ty.clone()))],
            true,
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b3.set_entry(m3_fid);
    let (_, z3) = b3
        .emit_const(m3_r, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (tb3, tbp3) = b3
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f(ZirType::Int)), ParamSpec::new(f(fn_ty))],
        )
        .map_err(OptError::InvalidZir)?;
    let (_, step3) = b3
        .emit_apply(
            tb3,
            ApplyTarget::Indirect,
            &[tbp3[1]],
            &[f(ZirType::Int)],
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    let (_, next3) = b3
        .emit_prim(tb3, PrimOp::Add, &[tbp3[0], step3[0]], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, c3) = b3
        .emit_const(tb3, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    b3.set_region_results(tb3, &[c3, next3, tbp3[1]])
        .map_err(OptError::InvalidZir)?;
    let (_, outs3) = b3
        .emit_theta(
            m3_r,
            tb3,
            &[z3, m3_p[0]],
            &[f(ZirType::Int), f(ZirType::Unknown)],
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b3.set_region_results(m3_r, &[outs3[0]])
        .map_err(OptError::InvalidZir)?;
    assert!(extract_fold_plans(&b3.finish(), Determinism::BitIdentical)?.is_empty());
    Ok(())
}

#[test]
fn requires_concrete_pure_carrier_on_other_and_init() -> Result<(), OptError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let ro_int = EdgeFact {
        ty: ZirType::Int,
        purity: Purity::ReadOnly,
        ..EdgeFact::unknown()
    };
    let union_int = ZirType::Union(vec![ZirType::Int, ZirType::F64]);

    // 5 slots in one pure Theta, each violating concrete/pure carrier agreement:
    //  0: `other` has ZirType::Unknown
    //  1: `init` has ZirType::F64 (mismatched vs Int param/other/next)
    //  2: `init` has ZirType::Unknown
    //  3: `init` has ZirType::Union([Int, F64])
    //  4: `init` has Purity::ReadOnly
    let mut b = ModuleBuilder::new();
    let (fid, r, p) = b
        .begin_function(
            interner.intern("bad_other_and_init"),
            &[
                ParamSpec::new(f(ZirType::Unknown)),
                ParamSpec::new(f(ZirType::Unknown)),
                ParamSpec::new(f(union_int)),
                ParamSpec::new(ro_int),
            ],
            true,
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b.set_entry(fid);
    let (_, init_int) = b
        .emit_const(r, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, init_f64) = b
        .emit_const(r, ConstVal::F64(CanonF64::new(0.0)), f(ZirType::F64), sp)
        .map_err(OptError::InvalidZir)?;
    let (tb, tbp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(f(ZirType::Int)),
            ],
        )
        .map_err(OptError::InvalidZir)?;
    let (_, one) = b
        .emit_const(tb, ConstVal::Int(Int::one()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, n0) = b
        .emit_prim(tb, PrimOp::Add, &[tbp[0], p[0]], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, n1) = b
        .emit_prim(tb, PrimOp::Add, &[tbp[1], one], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, n2) = b
        .emit_prim(tb, PrimOp::Add, &[tbp[2], one], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, n3) = b
        .emit_prim(tb, PrimOp::Add, &[tbp[3], one], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, n4) = b
        .emit_prim(tb, PrimOp::Add, &[tbp[4], one], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, c) = b
        .emit_const(tb, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    b.set_region_results(tb, &[c, n0, n1, n2, n3, n4])
        .map_err(OptError::InvalidZir)?;
    let (_, outs) = b
        .emit_theta(
            r,
            tb,
            &[init_int, init_f64, p[1], p[2], p[3]],
            &[
                f(ZirType::Int),
                f(ZirType::Int),
                f(ZirType::Int),
                f(ZirType::Int),
                f(ZirType::Int),
            ],
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b.set_region_results(r, &[outs[0]])
        .map_err(OptError::InvalidZir)?;
    assert!(extract_fold_plans(&b.finish(), Determinism::BitIdentical)?.is_empty());
    Ok(())
}
