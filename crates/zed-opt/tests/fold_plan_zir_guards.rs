//! ZIR identity emission, unlifted-carrier union guards, nested purity
//! propagation, and module fold-digest tests for [`crate::fold_plan_zir`].

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{
    Determinism, FoldCarrier, FoldIdentity, MonoidOp, OptError, emit_identity_const,
    extract_fold_plans, module_fold_digest, prim_op_of,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PortOp, PrimOp, Purity, RegionKind,
    ZirType,
};

fn f(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

#[test]
fn prim_op_of_and_emit_identity_const_cover_every_carrier() -> Result<(), OptError> {
    for (op, carrier, expect) in [
        (MonoidOp::Add, FoldCarrier::Int, Some(PrimOp::Add)),
        (MonoidOp::Mul, FoldCarrier::F64, Some(PrimOp::Mul)),
        (MonoidOp::And, FoldCarrier::Bool, Some(PrimOp::And)),
        (MonoidOp::Or, FoldCarrier::Bool, Some(PrimOp::Or)),
        (MonoidOp::BitAnd, FoldCarrier::Int, Some(PrimOp::BitAnd)),
        (MonoidOp::BitOr, FoldCarrier::Int, Some(PrimOp::BitOr)),
        (MonoidOp::BitXor, FoldCarrier::Int, Some(PrimOp::BitXor)),
        (
            MonoidOp::Concat,
            FoldCarrier::Array,
            Some(PrimOp::ArrayConcat),
        ),
        (
            MonoidOp::Concat,
            FoldCarrier::Bytes,
            Some(PrimOp::BytesConcat),
        ),
        (MonoidOp::Concat, FoldCarrier::Str, None),
        (MonoidOp::Min, FoldCarrier::Int, None),
    ] {
        assert_eq!(prim_op_of(op, carrier), expect);
    }

    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, r, _) = b
        .begin_function(interner.intern("ids"), &[], true, sp)
        .map_err(OptError::InvalidZir)?;
    b.set_entry(fid);
    let mut emitted = Vec::new();
    for (id, carrier) in [
        (FoldIdentity::IntZero, FoldCarrier::Int),
        (FoldIdentity::IntOne, FoldCarrier::Int),
        (FoldIdentity::IntMinusOne, FoldCarrier::Int),
        (FoldIdentity::RatZero, FoldCarrier::Rat),
        (FoldIdentity::RatOne, FoldCarrier::Rat),
        (FoldIdentity::BoolTrue, FoldCarrier::Bool),
        (FoldIdentity::BoolFalse, FoldCarrier::Bool),
        (FoldIdentity::FloatNegZero, FoldCarrier::F64),
        (FoldIdentity::FloatNegZero, FoldCarrier::F32),
        (FoldIdentity::FloatOne, FoldCarrier::F64),
        (FoldIdentity::FloatOne, FoldCarrier::F32),
        (FoldIdentity::EmptyStr, FoldCarrier::Str),
        (FoldIdentity::EmptyBytes, FoldCarrier::Bytes),
        (FoldIdentity::EmptyArray, FoldCarrier::Array),
    ] {
        let vid = emit_identity_const(&mut b, r, id, carrier, sp)?.expect("identity emitted");
        emitted.push(vid);
    }
    assert!(
        emit_identity_const(&mut b, r, FoldIdentity::NoIdentity, FoldCarrier::Int, sp)?.is_none()
    );
    assert!(
        emit_identity_const(&mut b, r, FoldIdentity::FloatNegZero, FoldCarrier::Int, sp)?.is_none()
    );
    b.set_region_results(r, &[emitted[0]])
        .map_err(OptError::InvalidZir)?;
    assert!(extract_fold_plans(&b.finish(), Determinism::BitIdentical)?.is_empty());
    Ok(())
}

#[test]
fn rejects_union_mismatched_and_nested_impure_theta_loops() -> Result<(), OptError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();

    // 1. Union/fallible operand in Theta body must be rejected (unlifted-carrier rule).
    let mut b2 = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let fallible_ty = ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]);
    let (fid2, r2, p2) = b2
        .begin_function(
            interner.intern("union_loop"),
            &[ParamSpec::new(f(arr_ty.clone()))],
            true,
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b2.set_entry(fid2);
    let (_, z) = b2
        .emit_const(r2, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (tb, tbp) = b2
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(f(arr_ty.clone())),
            ],
        )
        .map_err(OptError::InvalidZir)?;
    let (_, x) = b2
        .emit_prim(tb, PrimOp::ArrayGet, &[tbp[1], tbp[0]], f(fallible_ty), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, next) = b2
        .emit_prim(tb, PrimOp::Add, &[tbp[0], x], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, c) = b2
        .emit_const(tb, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_region_results(tb, &[c, next, tbp[1]])
        .map_err(OptError::InvalidZir)?;
    let (_, outs) = b2
        .emit_theta(r2, tb, &[z, p2[0]], &[f(ZirType::Int), f(arr_ty)], sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_region_results(r2, &[outs[0]])
        .map_err(OptError::InvalidZir)?;
    assert!(extract_fold_plans(&b2.finish(), Determinism::BitIdentical)?.is_empty());

    // 2. Theta whose nested ElseHandle + Gamma contains a PortCall is rejected as impure.
    let mut b3 = ModuleBuilder::new();
    let port_sym = interner.intern("io");
    let err_sym = interner.intern("err");
    let st_f = EdgeFact {
        ty: ZirType::State(port_sym),
        purity: Purity::Impure,
        ..EdgeFact::unknown()
    };
    let (fid3, r3, p3) = b3
        .begin_function(
            interner.intern("impure_loop"),
            &[ParamSpec::new(st_f.clone())],
            true,
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b3.set_entry(fid3);
    let (_, z3) = b3
        .emit_const(r3, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (tb3, tbp3) = b3
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(st_f.clone()),
            ],
        )
        .map_err(OptError::InvalidZir)?;
    let (_, one3) = b3
        .emit_const(tb3, ConstVal::Int(Int::one()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, next3) = b3
        .emit_prim(tb3, PrimOp::Add, &[tbp3[0], one3], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (eb3, ebp3) = b3
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(st_f.clone())])
        .map_err(OptError::InvalidZir)?;
    b3.set_region_results(eb3, &[ebp3[0]])
        .map_err(OptError::InvalidZir)?;
    let (eh3, ehp3) = b3
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(f(ZirType::Atom(Some(err_sym)))),
                ParamSpec::new(st_f.clone()),
            ],
        )
        .map_err(OptError::InvalidZir)?;
    let (_, eh_st) = b3
        .emit_port_call(
            eh3,
            port_sym,
            PortOp::Push,
            &[ehp3[1], one3],
            std::slice::from_ref(&st_f),
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b3.set_region_results(eh3, &[eh_st[0]])
        .map_err(OptError::InvalidZir)?;
    let (ed3, edp3) = b3
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(f(ZirType::Atom(None))),
                ParamSpec::new(st_f.clone()),
            ],
        )
        .map_err(OptError::InvalidZir)?;
    let (_, ed_st) = b3
        .emit_port_call(
            ed3,
            port_sym,
            PortOp::Push,
            &[edp3[1], one3],
            std::slice::from_ref(&st_f),
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b3.set_region_results(ed3, &[ed_st[0]])
        .map_err(OptError::InvalidZir)?;
    let (_, eh_outs) = b3
        .emit_else_handle(
            tb3,
            eb3,
            &[ElseArm {
                atom: err_sym,
                handler: eh3,
            }],
            Some(ed3),
            &[tbp3[1]],
            std::slice::from_ref(&st_f),
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    let (gb0, gbp0) = b3
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(st_f.clone())])
        .map_err(OptError::InvalidZir)?;
    b3.set_region_results(gb0, &[gbp0[0]])
        .map_err(OptError::InvalidZir)?;
    let (gb1, gbp1) = b3
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(st_f.clone())])
        .map_err(OptError::InvalidZir)?;
    b3.set_region_results(gb1, &[gbp1[0]])
        .map_err(OptError::InvalidZir)?;
    let (_, pred) = b3
        .emit_const(tb3, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, g_outs) = b3
        .emit_gamma(
            tb3,
            pred,
            &[eh_outs[0]],
            &[gb0, gb1],
            std::slice::from_ref(&st_f),
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b3.set_region_results(tb3, &[pred, next3, g_outs[0]])
        .map_err(OptError::InvalidZir)?;
    let (_, outs3) = b3
        .emit_theta(r3, tb3, &[z3, p3[0]], &[f(ZirType::Int), st_f], sp)
        .map_err(OptError::InvalidZir)?;
    b3.set_region_results(r3, &[outs3[0]])
        .map_err(OptError::InvalidZir)?;
    assert!(extract_fold_plans(&b3.finish(), Determinism::BitIdentical)?.is_empty());

    // 3. Nested pure Theta inside pure Theta extracts both; mismatched operand carrier is rejected.
    let mut b4 = ModuleBuilder::new();
    let (fid4, r4, _) = b4
        .begin_function(interner.intern("nested_mismatch"), &[], true, sp)
        .map_err(OptError::InvalidZir)?;
    b4.set_entry(fid4);
    let (_, zi) = b4
        .emit_const(r4, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, zf) = b4
        .emit_const(
            r4,
            ConstVal::F64(zed_num::CanonF64::new(1.0)),
            f(ZirType::F64),
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    let (tb4, tbp4) = b4
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(f(ZirType::F64)),
            ],
        )
        .map_err(OptError::InvalidZir)?;
    let (_, mixed) = b4
        .emit_prim(tb4, PrimOp::Add, &[tbp4[0], tbp4[1]], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, p4) = b4
        .emit_const(tb4, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    b4.set_region_results(tb4, &[p4, mixed, tbp4[1]])
        .map_err(OptError::InvalidZir)?;
    let (_, outs4) = b4
        .emit_theta(r4, tb4, &[zi, zf], &[f(ZirType::Int), f(ZirType::F64)], sp)
        .map_err(OptError::InvalidZir)?;
    b4.set_region_results(r4, &[outs4[0]])
        .map_err(OptError::InvalidZir)?;
    let m4 = b4.finish();
    let f4 = extract_fold_plans(&m4, Determinism::BitIdentical)?;
    assert!(f4.is_empty());
    assert_eq!(module_fold_digest(&f4), module_fold_digest(&[]));
    Ok(())
}

#[test]
fn rejects_hidden_nested_impurity_readonly_operand_and_non_fold_slot_shapes() -> Result<(), OptError>
{
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let f = EdgeFact::typed;

    // 1. Impure PortCall inside an ElseBody whose outer ElseHandle produces a Pure Int
    //    must still propagate impurity upward to the enclosing ThetaBody.
    let mut b1 = ModuleBuilder::new();
    let port_sym = interner.intern("io2");
    let st_f = EdgeFact {
        ty: ZirType::State(port_sym),
        purity: Purity::Impure,
        ..EdgeFact::unknown()
    };
    let (fid1, r1, p1) = b1
        .begin_function(
            interner.intern("hidden_impure"),
            &[ParamSpec::new(st_f.clone())],
            true,
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b1.set_entry(fid1);
    let (_, z1) = b1
        .emit_const(r1, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)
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
    let (eb1, ebp1) = b1
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(st_f.clone())])
        .map_err(OptError::InvalidZir)?;
    let (_, one_eb) = b1
        .emit_const(eb1, ConstVal::Int(Int::one()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, pc_out) = b1
        .emit_port_call(
            eb1,
            port_sym,
            PortOp::Push,
            &[ebp1[0], one_eb],
            std::slice::from_ref(&st_f),
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b1.set_region_results(eb1, &[one_eb, pc_out[0]])
        .map_err(OptError::InvalidZir)?;
    let (_, eh_val) = b1
        .emit_else_handle(
            tb1,
            eb1,
            &[],
            None,
            &[tbp1[1]],
            &[f(ZirType::Int), st_f.clone()],
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    let (_, next1) = b1
        .emit_prim(tb1, PrimOp::Add, &[tbp1[0], eh_val[0]], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, c1) = b1
        .emit_const(tb1, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    b1.set_region_results(tb1, &[c1, next1, eh_val[1]])
        .map_err(OptError::InvalidZir)?;
    let (_, o1) = b1
        .emit_theta(r1, tb1, &[z1, p1[0]], &[f(ZirType::Int), st_f], sp)
        .map_err(OptError::InvalidZir)?;
    b1.set_region_results(r1, &[o1[0]])
        .map_err(OptError::InvalidZir)?;
    assert!(extract_fold_plans(&b1.finish(), Determinism::BitIdentical)?.is_empty());

    // 2. Pure Theta whose 5 slots hit: outer-region next, non-Prim (Tuple) next,
    //    unary Prim (Neg) next, ReadOnly captured operand, and Union next result.
    let mut b2 = ModuleBuilder::new();
    let ro_f = EdgeFact {
        ty: ZirType::Int,
        purity: Purity::ReadOnly,
        ..EdgeFact::unknown()
    };
    let union_int = ZirType::Union(vec![ZirType::Int, ZirType::F64]);
    let (fid2, r2, p2) = b2
        .begin_function(
            interner.intern("bad_slot_shapes"),
            &[ParamSpec::new(ro_f.clone())],
            true,
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b2.set_entry(fid2);
    let (_, outer_val) = b2
        .emit_const(r2, ConstVal::Int(Int::one()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    // Dedicated single-use outer value so slot 0 passes `counts[next] == 1` and hits `node.region != body`.
    let (_, outer_next_only) = b2
        .emit_const(r2, ConstVal::Int(Int::from(2i64)), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (tb2, tbp2) = b2
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(f(ZirType::Int)),
                ParamSpec::new(ro_f),
            ],
        )
        .map_err(OptError::InvalidZir)?;
    let (_, body_one) = b2
        .emit_const(tb2, ConstVal::Int(Int::one()), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    // Dedicated single-use Const inside body so slot 1 passes `counts[next] == 1` and hits `NodeKind::Prim`.
    let (_, body_const_only) = b2
        .emit_const(tb2, ConstVal::Int(Int::from(3i64)), f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    // Use tbp2[0] once inside body so slot 0 passes use_counts==1 and hits node.region != body.
    let _ = b2
        .emit_prim(tb2, PrimOp::Add, &[tbp2[0], body_one], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    // Slot 1: use tbp2[1] once inside body while returning Const `body_const_only` -> hits `NodeKind::Prim` guard.
    let _ = b2
        .emit_prim(tb2, PrimOp::Add, &[tbp2[1], body_one], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    // Slot 2: unary Prim (Neg) using tbp2[2] once -> hits `[a, b]` arity guard.
    let (_, neg_next) = b2
        .emit_prim(tb2, PrimOp::Neg, &[tbp2[2]], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    // Slot 3: ReadOnly captured operand -> hits `other` purity guard.
    let (_, ro_sum) = b2
        .emit_prim(tb2, PrimOp::Add, &[tbp2[3], p2[0]], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    // Slot 4: Union-typed `next` result -> hits `cn = check_val(next)?` guard.
    let (_, union_next) = b2
        .emit_prim(
            tb2,
            PrimOp::Add,
            &[tbp2[4], body_one],
            f(union_int.clone()),
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    // Slot 5: ReadOnly param -> hits `cp = check_val(param)?` guard.
    let (_, ro_param_next) = b2
        .emit_prim(tb2, PrimOp::Add, &[tbp2[5], body_one], f(ZirType::Int), sp)
        .map_err(OptError::InvalidZir)?;
    let (_, c2) = b2
        .emit_const(tb2, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(OptError::InvalidZir)?;
    b2.set_region_results(
        tb2,
        &[
            c2,
            outer_next_only,
            body_const_only,
            neg_next,
            ro_sum,
            union_next,
            ro_param_next,
        ],
    )
    .map_err(OptError::InvalidZir)?;
    let (_, o2) = b2
        .emit_theta(
            r2,
            tb2,
            &[
                outer_val, outer_val, outer_val, outer_val, outer_val, outer_val,
            ],
            &[
                f(ZirType::Int),
                f(ZirType::Int),
                f(ZirType::Int),
                f(ZirType::Int),
                f(union_int),
                f(ZirType::Int),
            ],
            sp,
        )
        .map_err(OptError::InvalidZir)?;
    b2.set_region_results(r2, &[o2[0]])
        .map_err(OptError::InvalidZir)?;
    assert!(extract_fold_plans(&b2.finish(), Determinism::BitIdentical)?.is_empty());
    Ok(())
}
