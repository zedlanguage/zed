//! Round-2 `#1077` regressions for `R4-R2-T3a` in `zed-zir`:
//! - Fix 1: Value-Hole TRMC OOM guard emission (`TupleMake`, `ArrayMake`, `AtomWrap`)
//!   and fail-closed rejection of forged unguarded TRMC `Theta` loops.
//! - Fix 2: Strict typed `TotalPure` classification in `reuse_loop_trmc_purity`
//!   rejecting untrusted `Unknown` / out-of-bounds `TupleGet` / `AtomPayload` /
//!   untyped container ops, plus full coverage of typed `TotalPure` primitives.
//! - Fix 6: `theta_interp_ops` `Mod` matches `rem_positive` without panicking on `i64::MIN mod -1`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind,
    ReuseLayout, ReuseLoopError, TrmcHoleOp, TrmcLoweredFunc, ZirModule, ZirType,
    detect_trmc_candidates, lower_trmc_module, plan_reuse_loop_with_trmc, verify_reuse_loop_plan,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}

fn build_trmc_ctor_module(ctor_op: PrimOp) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("trmc_ctor"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let n = ps[0];
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, le0) = b.emit_prim(body, PrimOp::Le, &[n, c0], f_bool(), sp())?;
    let (base_r, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, u) = b.emit_const(base_r, ConstVal::Unit, f_unit(), sp())?;
    b.set_region_results(base_r, &[u])?;
    let (step_r, sps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, one) = b.emit_const(step_r, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, dec) = b.emit_prim(step_r, PrimOp::Sub, &[sps[0], one], f_int(), sp())?;
    let (_, rec) = b.emit_apply(step_r, ApplyTarget::Direct(fid), &[dec], &[f_unk()], sp())?;
    let cell_fact = match ctor_op {
        PrimOp::TupleMake => EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Unknown])),
        PrimOp::ArrayMake => EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown))),
        _ => f_unk(),
    };
    let ins: Vec<_> = match ctor_op {
        PrimOp::AtomWrap(_) => vec![rec[0]],
        _ => vec![sps[0], rec[0]],
    };
    let (_, cell) = b.emit_prim(step_r, ctor_op, &ins, cell_fact, sp())?;
    b.set_region_results(step_r, &[cell])?;
    let (_, g) = b.emit_gamma(body, le0, &[n], &[step_r, base_r], &[f_unk()], sp())?;
    b.set_region_results(body, &[g[0]])?;
    b.set_entry(fid);
    Ok(b.finish())
}

#[test]
fn trmc_lowering_emits_oom_guards_for_tuple_array_and_atom_wrap() -> TestRes {
    let mut interner = Interner::new();
    let wrap_sym = interner.intern("Wrap");
    for op in [
        PrimOp::TupleMake,
        PrimOp::ArrayMake,
        PrimOp::AtomWrap(wrap_sym),
    ] {
        let before = build_trmc_ctor_module(op)?;
        assert_eq!(detect_trmc_candidates(&before).len(), 1);
        let (after, trmcs) = lower_trmc_module(&before)?;
        assert_eq!(trmcs.len(), 1);
        assert!(
            after
                .nodes
                .iter_enumerated()
                .any(|(_, n)| n.kind == NodeKind::Prim(PrimOp::IsAnyAtom)),
            "TRMC lowering for {op:?} must emit IsAnyAtom OOM/hole guard"
        );
        let (plan, _) = plan_reuse_loop_with_trmc(&after, trmcs, &interner)?;
        assert_eq!(plan.stats.trmc_lowered_funcs, 1);
    }
    Ok(())
}

#[test]
fn forged_unguarded_trmc_theta_without_is_any_atom_is_rejected() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("forged_trmc"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, init_u) = b.emit_const(body, ConstVal::Unit, f_unk(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_unk())],
    )?;
    let (_, c0) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c2) = b.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, cell) = b.emit_prim(
        tb,
        PrimOp::BoxAllocZeroed,
        &[c0, c2, c1, tp[0]],
        f_unk(),
        sp(),
    )?;
    let (_, _ws) = b.emit_prim(tb, PrimOp::WriteHoleSlot, &[cell, c1, tp[1]], f_unk(), sp())?;
    let (_, cont) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb, &[cont, tp[0], cell])?;
    let (theta_n, tout) = b.emit_theta(body, tb, &[ps[0], init_u], &[f_int(), f_unk()], sp())?;
    b.set_region_results(body, &[tout[1]])?;
    b.set_entry(fid);
    let m = b.finish();
    let forged = vec![TrmcLoweredFunc {
        func: fid,
        theta_node: theta_n,
        constructor_layout: ReuseLayout::Tuple(2),
        hole_field_index: 1,
        zero_init_op: TrmcHoleOp::BoxAllocZeroed,
        write_hole_op: TrmcHoleOp::WriteHoleSlot,
        abort_drop_safe: true,
    }];
    let res = plan_reuse_loop_with_trmc(&m, forged, &interner)
        .and_then(|(plan, rc)| verify_reuse_loop_plan(&m, &rc, &plan, &interner));
    assert!(
        matches!(res, Err(ReuseLoopError::InvalidTrmcPlan { .. })),
        "got {res:?}"
    );
    Ok(())
}

/// Builds a TRMC candidate with an extra post-call node so `detect_trmc_candidates`
/// tests `prim_is_total_pure` directly on the extra node.
fn trmc_accepts_post_call_prim(
    extra_param_fact: EdgeFact,
    build_extra: impl FnOnce(
        &mut ModuleBuilder,
        zed_zir::RegionId,
        zed_zir::ValueId,
    ) -> Result<zed_zir::ValueId, Box<dyn Error>>,
) -> Result<bool, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let specs = [
        ParamSpec::new(f_int()),
        ParamSpec::new(extra_param_fact.clone()),
    ];
    let (fid, body, ps) = b.begin_function(interner.intern("trmc_post"), &specs, true, sp())?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, le0) = b.emit_prim(body, PrimOp::Le, &[ps[0], c0], f_bool(), sp())?;
    let (base_r, _) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, u) = b.emit_const(base_r, ConstVal::Unit, f_unit(), sp())?;
    b.set_region_results(base_r, &[u])?;
    let (step_r, sps) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, one) = b.emit_const(step_r, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, dec) = b.emit_prim(step_r, PrimOp::Sub, &[sps[0], one], f_int(), sp())?;
    let (_, rec) = b.emit_apply(
        step_r,
        ApplyTarget::Direct(fid),
        &[dec, sps[1]],
        &[f_unk()],
        sp(),
    )?;
    let hd = build_extra(&mut b, step_r, sps[1])?;
    let (_, cell) = b.emit_prim(step_r, PrimOp::TupleMake, &[hd, rec[0]], f_unk(), sp())?;
    b.set_region_results(step_r, &[cell])?;
    let (_, g) = b.emit_gamma(body, le0, &ps, &[step_r, base_r], &[f_unk()], sp())?;
    b.set_region_results(body, &[g[0]])?;
    b.set_entry(fid);
    Ok(!detect_trmc_candidates(&b.finish()).is_empty())
}

#[test]
fn trmc_purity_rejects_untrusted_unknown_and_accepts_typed_total_prims() -> TestRes {
    let mut interner = Interner::new();
    let tag_sym = interner.intern("Tag");

    // Untrusted `Unknown` / out-of-bounds `TupleGet(99)` / `AtomPayload` MUST be rejected!
    assert!(!trmc_accepts_post_call_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::Add, &[x, x], f_unk(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::TupleGet(99), &[x], f_unk(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int])),
        |b, r, x| Ok(b.emit_prim(r, PrimOp::TupleGet(1), &[x], f_unk(), sp())?.1),
    )?);
    assert!(!trmc_accepts_post_call_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::AtomPayload, &[x], f_unk(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::ArrayPush, &[x, x], f_unk(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::MapValues, &[x], f_unk(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::Not, &[x], f_bool(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(f_unk(), |b, r, x| {
        let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
        Ok(b.emit_prim(r, PrimOp::Shl, &[x, c1], f_int(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(f_int(), |b, r, x| {
        let (_, neg) = b.emit_const(r, ConstVal::Int(Int::from(-1)), f_int(), sp())?;
        Ok(b.emit_prim(r, PrimOp::Shl, &[x, neg], f_int(), sp())?.1)
    })?);

    // Typed total-pure primitives MUST be accepted across all ZIR scalar & collection types!
    assert!(trmc_accepts_post_call_prim(f_int(), |b, r, x| {
        let (_, c2) = b.emit_const(r, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, s) = b.emit_prim(r, PrimOp::BitAnd, &[x, c2], f_int(), sp())?;
        let (_, n) = b.emit_prim(r, PrimOp::Neg, &[s], f_int(), sp())?;
        let (_, bn) = b.emit_prim(r, PrimOp::BitNot, &[n], f_int(), sp())?;
        let (_, bx) = b.emit_prim(r, PrimOp::BitXor, &[bn, c2], f_int(), sp())?;
        Ok(b.emit_prim(r, PrimOp::Lt, &[bx, x], f_bool(), sp())?.1)
    })?);
    assert!(trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::F64),
        |b, r, x| {
            let (_, c) = b.emit_const(
                r,
                ConstVal::F64(CanonF64::new(1.5)),
                EdgeFact::typed(ZirType::F64),
                sp(),
            )?;
            let (_, s) =
                b.emit_prim(r, PrimOp::Add, &[x, c], EdgeFact::typed(ZirType::F64), sp())?;
            Ok(
                b.emit_prim(r, PrimOp::Abs, &[s], EdgeFact::typed(ZirType::F64), sp())?
                    .1,
            )
        }
    )?);
    assert!(trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::F32),
        |b, r, x| {
            let (_, c) = b.emit_const(
                r,
                ConstVal::F32(CanonF32::new(2.0)),
                EdgeFact::typed(ZirType::F32),
                sp(),
            )?;
            Ok(
                b.emit_prim(r, PrimOp::Sub, &[x, c], EdgeFact::typed(ZirType::F32), sp())?
                    .1,
            )
        }
    )?);
    assert!(trmc_accepts_post_call_prim(f_bool(), |b, r, x| {
        let (_, n) = b.emit_prim(r, PrimOp::Not, &[x], f_bool(), sp())?;
        Ok(b.emit_prim(r, PrimOp::And, &[n, x], f_bool(), sp())?.1)
    })?);
    assert!(trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Str),
        |b, r, x| {
            let (_, l) = b.emit_prim(r, PrimOp::Lt, &[x, x], f_bool(), sp())?;
            let (_, e) = b.emit_prim(r, PrimOp::Eq, &[x, x], f_bool(), sp())?;
            Ok(b.emit_prim(r, PrimOp::TupleMake, &[l, e], f_unk(), sp())?.1)
        }
    )?);
    assert!(trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Atom(Some(tag_sym))),
        |b, r, x| Ok(b.emit_prim(r, PrimOp::AtomTag, &[x], f_int(), sp())?.1),
    )?);
    assert!(trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Bool])),
        |b, r, x| Ok(b.emit_prim(r, PrimOp::TupleGet(0), &[x], f_int(), sp())?.1),
    )?);
    assert!(trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
        |b, r, x| {
            let (_, l) = b.emit_prim(r, PrimOp::ArrayLen, &[x], f_int(), sp())?;
            Ok(b.emit_prim(
                r,
                PrimOp::ArrayPush,
                &[x, l],
                EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
                sp(),
            )?
            .1)
        },
    )?);
    assert!(trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))),
        |b, r, x| {
            let (_, v) = b.emit_prim(
                r,
                PrimOp::MapValues,
                &[x],
                EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
                sp(),
            )?;
            let (_, k) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, h) = b.emit_prim(r, PrimOp::MapContains, &[x, k], f_bool(), sp())?;
            Ok(b.emit_prim(r, PrimOp::TupleMake, &[v, h], f_unk(), sp())?.1)
        },
    )?);
    assert!(trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int))),
        |b, r, x| Ok(b.emit_prim(r, PrimOp::SetLen, &[x], f_int(), sp())?.1),
    )?);
    assert!(trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Atom(Some(tag_sym))),
        |b, r, w| {
            let (_, t) = b.emit_prim(r, PrimOp::AtomTag, &[w], f_int(), sp())?;
            let (_, a) = b.emit_prim(r, PrimOp::AtomIs(tag_sym), &[w], f_bool(), sp())?;
            let (_, i) = b.emit_prim(r, PrimOp::IsAnyAtom, &[w], f_bool(), sp())?;
            let (_, rec0) = b.emit_prim(r, PrimOp::RecordMake, &[], f_unk(), sp())?;
            let (_, map0) = b.emit_prim(r, PrimOp::MapMake, &[], f_unk(), sp())?;
            let (_, map1) = b.emit_prim(r, PrimOp::MapMake, &[t, t, t, t], f_unk(), sp())?;
            let (_, set0) = b.emit_prim(r, PrimOp::SetMake, &[], f_unk(), sp())?;
            let (_, set1) = b.emit_prim(r, PrimOp::SetMake, &[a, i], f_unk(), sp())?;
            Ok(b.emit_prim(
                r,
                PrimOp::TupleMake,
                &[rec0, map0, map1, set0, set1],
                f_unk(),
                sp(),
            )?
            .1)
        },
    )?);
    // `RecordMake` with a pre-call bare `ConstVal::Atom` key MUST be accepted.
    {
        let mut i2 = Interner::new();
        let mut b2 = ModuleBuilder::new();
        let fld = i2.intern("fld");
        let specs = [ParamSpec::new(f_int())];
        let (fid, body, ps) = b2.begin_function(i2.intern("trmc_rec"), &specs, true, sp())?;
        let (_, c0) = b2.emit_const(body, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, le0) = b2.emit_prim(body, PrimOp::Le, &[ps[0], c0], f_bool(), sp())?;
        let (base_r, _) = b2.create_region(RegionKind::GammaBranch, &specs)?;
        let (_, u) = b2.emit_const(base_r, ConstVal::Unit, f_unit(), sp())?;
        b2.set_region_results(base_r, &[u])?;
        let (step_r, sps) = b2.create_region(RegionKind::GammaBranch, &specs)?;
        let (_, k_atom) = b2.emit_const(
            step_r,
            ConstVal::Atom(fld),
            EdgeFact::typed(ZirType::Atom(Some(fld))),
            sp(),
        )?;
        let (_, one) = b2.emit_const(step_r, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, dec) = b2.emit_prim(step_r, PrimOp::Sub, &[sps[0], one], f_int(), sp())?;
        let (_, rec) = b2.emit_apply(step_r, ApplyTarget::Direct(fid), &[dec], &[f_unk()], sp())?;
        let (_, hd) = b2.emit_prim(step_r, PrimOp::RecordMake, &[k_atom, sps[0]], f_unk(), sp())?;
        let (_, cell) = b2.emit_prim(step_r, PrimOp::TupleMake, &[hd, rec[0]], f_unk(), sp())?;
        b2.set_region_results(step_r, &[cell])?;
        let (_, g) = b2.emit_gamma(body, le0, &ps, &[step_r, base_r], &[f_unk()], sp())?;
        b2.set_region_results(body, &[g[0]])?;
        b2.set_entry(fid);
        assert!(!detect_trmc_candidates(&b2.finish()).is_empty());
    }

    // `#1511` Defect 3: untrusted `RecordMake` / `MapMake` / `SetMake` / `MapContains` MUST fail closed.
    let f_fn = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    assert!(!trmc_accepts_post_call_prim(f_int(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::RecordMake, &[x], f_unk(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(f_int(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::RecordMake, &[x, x], f_unk(), sp())?
            .1)
    })?);
    assert!(!trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Atom(Some(tag_sym))),
        |b, r, w| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::RecordMake, &[w, c1], f_unk(), sp())?
                .1)
        }
    )?);
    assert!(!trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Atom(Some(tag_sym))),
        |b, r, w| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::MapMake, &[w, c1], f_unk(), sp())?.1)
        }
    )?);
    assert!(!trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Atom(Some(tag_sym))),
        |b, r, w| Ok(b.emit_prim(r, PrimOp::SetMake, &[w], f_unk(), sp())?.1)
    )?);
    assert!(!trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Atom(Some(tag_sym))),
            Box::new(ZirType::Int)
        )),
        |b, r, m| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(
                b.emit_prim(r, PrimOp::MapContains, &[m, c1], f_bool(), sp())?
                    .1,
            )
        }
    )?);
    assert!(!trmc_accepts_post_call_prim(f_unk(), |b, r, x| {
        let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
        Ok(b.emit_prim(r, PrimOp::MapMake, &[x, c1], f_unk(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(f_fn.clone(), |b, r, x| {
        let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
        Ok(b.emit_prim(r, PrimOp::MapMake, &[x, c1], f_unk(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Str),
        |b, r, s| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(
                b.emit_prim(r, PrimOp::MapMake, &[c1, c1, s, c1], f_unk(), sp())?
                    .1,
            )
        }
    )?);
    assert!(!trmc_accepts_post_call_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::SetMake, &[x], f_unk(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(f_fn, |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::SetMake, &[x], f_unk(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(f_bool(), |b, r, fl| {
        let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
        Ok(b.emit_prim(r, PrimOp::SetMake, &[c1, fl], f_unk(), sp())?.1)
    })?);
    assert!(!trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))),
        |b, r, m| {
            let (_, s) = b.emit_const(
                r,
                ConstVal::Str("k".to_owned()),
                EdgeFact::typed(ZirType::Str),
                sp(),
            )?;
            Ok(
                b.emit_prim(r, PrimOp::MapContains, &[m, s], f_bool(), sp())?
                    .1,
            )
        },
    )?);
    assert!(!trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Unknown),
            Box::new(ZirType::Int)
        )),
        |b, r, m| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(
                b.emit_prim(r, PrimOp::MapContains, &[m, c1], f_bool(), sp())?
                    .1,
            )
        },
    )?);
    assert!(trmc_accepts_post_call_prim(
        EdgeFact::typed(ZirType::Str),
        |b, r, s| { Ok(b.emit_prim(r, PrimOp::SetMake, &[s, s], f_unk(), sp())?.1) }
    )?);
    Ok(())
}
