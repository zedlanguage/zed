//! ZIR `Theta` reduction-loop extraction tests for [`extract_fold_plans`].

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_opt::{
    AccumulatorSide, Determinism, FoldCarrier, FoldIdentity, FoldPolicy, MonoidOp, OptError,
    carrier_of, const_matches_identity, extract_fold_plans, loop_policy, module_fold_digest,
    monoid_op_of,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ZirError,
    ZirModule, ZirType,
};

/// How the loop's initial accumulator is produced.
#[derive(Clone)]
enum Init {
    Const(ConstVal),
    FnParam,
    EmptyArray,
}

#[derive(Clone)]
struct LoopSpec {
    acc_ty: ZirType,
    op: PrimOp,
    acc_right: bool,
    init: Init,
    /// Extra use of the accumulator parameter inside the body (disqualifies the slot).
    reuse_acc: bool,
    /// Combine the accumulator with itself (`acc op acc`).
    self_combine: bool,
}

impl LoopSpec {
    fn new(acc_ty: ZirType, op: PrimOp, init: Init) -> Self {
        Self {
            acc_ty,
            op,
            acc_right: false,
            init,
            reuse_acc: false,
            self_combine: false,
        }
    }
}

fn f(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

/// Builds `fn(arr, p) { theta(i = 0, acc = init, arr) { acc' = acc op arr[i]; i' = i + 1 } }`.
fn build_loop(spec: &LoopSpec, interner: &mut Interner) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let arr_ty = ZirType::Array(Box::new(spec.acc_ty.clone()));
    let mut b = ModuleBuilder::new();
    let (fid, r, params) = b.begin_function(
        interner.intern("reduce"),
        &[
            ParamSpec::new(f(arr_ty.clone())),
            ParamSpec::new(f(spec.acc_ty.clone())),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, i0) = b.emit_const(r, ConstVal::Int(Int::zero()), f(ZirType::Int), sp)?;
    let init = match &spec.init {
        Init::Const(c) => b.emit_const(r, c.clone(), f(spec.acc_ty.clone()), sp)?.1,
        Init::FnParam => params[1],
        Init::EmptyArray => {
            b.emit_prim(r, PrimOp::ArrayMake, &[], f(spec.acc_ty.clone()), sp)?
                .1
        }
    };
    let (body, bp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f(ZirType::Int)),
            ParamSpec::new(f(spec.acc_ty.clone())),
            ParamSpec::new(f(arr_ty.clone())),
        ],
    )?;
    let (i, acc, arr) = (bp[0], bp[1], bp[2]);
    let (_, x) = b.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[arr, i],
        f(spec.acc_ty.clone()),
        sp,
    )?;
    let operands = if spec.self_combine {
        [acc, acc]
    } else if spec.acc_right {
        [x, acc]
    } else {
        [acc, x]
    };
    let (_, acc_next) = b.emit_prim(body, spec.op, &operands, f(spec.acc_ty.clone()), sp)?;
    if spec.reuse_acc {
        let _ = b.emit_prim(body, PrimOp::TupleMake, &[acc], f(ZirType::Unknown), sp)?;
    }
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::one()), f(ZirType::Int), sp)?;
    let (_, i_next) = b.emit_prim(body, PrimOp::Add, &[i, one], f(ZirType::Int), sp)?;
    let (_, len) = b.emit_prim(body, PrimOp::ArrayLen, &[arr], f(ZirType::Int), sp)?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[i_next, len], f(ZirType::Bool), sp)?;
    b.set_region_results(body, &[cont, i_next, acc_next, arr])?;
    let facts = [f(ZirType::Int), f(spec.acc_ty.clone()), f(arr_ty)];
    let (_, outs) = b.emit_theta(r, body, &[i0, init, params[0]], &facts, sp)?;
    b.set_region_results(r, &[outs[1]])?;
    Ok(b.finish())
}

fn extract(spec: &LoopSpec, det: Determinism) -> Result<Vec<zed_opt::ExtractedFold>, OptError> {
    let mut interner = Interner::new();
    let module = build_loop(spec, &mut interner).map_err(OptError::InvalidZir)?;
    extract_fold_plans(&module, det)
}

#[test]
fn f64_sum_loop_keeps_left_to_right_unless_nondeterminism_is_opted_in() -> Result<(), OptError> {
    let spec = LoopSpec::new(
        ZirType::F64,
        PrimOp::Add,
        Init::Const(ConstVal::F64(CanonF64::new(-0.0))),
    );
    let folds = extract(&spec, Determinism::BitIdentical)?;
    assert_eq!(folds.len(), 1);
    let fold = folds[0];
    assert_eq!(fold.slot, 1);
    assert_eq!(fold.plan.spec.op, MonoidOp::Add);
    assert_eq!(fold.plan.spec.carrier, FoldCarrier::F64);
    assert_eq!(fold.plan.policy, FoldPolicy::LeftToRight);
    assert_eq!(fold.plan.side, AccumulatorSide::Left);
    assert!(fold.plan.init_is_identity);
    assert_eq!(fold.digest, fold.plan.digest());

    let nd = extract(&spec, Determinism::Nondeterministic)?;
    assert_eq!(nd[0].plan.policy, FoldPolicy::UnorderedAssociative);
    assert_ne!(nd[0].digest, fold.digest);

    // `+0.0` is not the IEEE additive identity.
    let pos = LoopSpec::new(
        ZirType::F64,
        PrimOp::Add,
        Init::Const(ConstVal::F64(CanonF64::new(0.0))),
    );
    let pos_folds = extract(&pos, Determinism::BitIdentical)?;
    assert!(!pos_folds[0].plan.init_is_identity);
    assert_ne!(pos_folds[0].digest, fold.digest);
    Ok(())
}

#[test]
fn exact_and_sequence_loops_select_reassociating_policies() -> Result<(), OptError> {
    let int_sum = LoopSpec::new(
        ZirType::Int,
        PrimOp::Add,
        Init::Const(ConstVal::Int(Int::zero())),
    );
    let folds = extract(&int_sum, Determinism::BitIdentical)?;
    assert_eq!(
        folds.len(),
        1,
        "loop counter must not be classified (used twice)"
    );
    assert_eq!(folds[0].plan.policy, FoldPolicy::UnorderedAssociative);
    assert!(folds[0].plan.init_is_identity);

    let mut concat = LoopSpec::new(
        ZirType::Array(Box::new(ZirType::Int)),
        PrimOp::ArrayConcat,
        Init::EmptyArray,
    );
    concat.acc_right = true;
    let cf = extract(&concat, Determinism::BitIdentical)?;
    assert_eq!(cf[0].plan.spec.op, MonoidOp::Concat);
    assert_eq!(cf[0].plan.spec.identity, FoldIdentity::EmptyArray);
    assert_eq!(cf[0].plan.policy, FoldPolicy::CanonicalTree);
    assert_eq!(cf[0].plan.side, AccumulatorSide::Right);
    assert!(cf[0].plan.init_is_identity);

    let bytes = LoopSpec::new(
        ZirType::Bytes,
        PrimOp::BytesConcat,
        Init::Const(ConstVal::Bytes(vec![1])),
    );
    let bf = extract(&bytes, Determinism::BitIdentical)?;
    assert_eq!(bf[0].plan.spec.carrier, FoldCarrier::Bytes);
    assert!(!bf[0].plan.init_is_identity);

    let all = LoopSpec::new(
        ZirType::Bool,
        PrimOp::And,
        Init::Const(ConstVal::Bool(true)),
    );
    let af = extract(&all, Determinism::BitIdentical)?;
    assert_eq!(af[0].plan.policy, FoldPolicy::UnorderedAssociative);
    assert!(af[0].plan.init_is_identity);

    // Initial accumulator flowing from a function parameter is never provably the identity.
    let from_param = LoopSpec::new(ZirType::Int, PrimOp::Mul, Init::FnParam);
    let pf = extract(&from_param, Determinism::BitIdentical)?;
    assert!(!pf[0].plan.init_is_identity);
    assert_eq!(pf[0].plan.spec.identity, FoldIdentity::IntOne);
    Ok(())
}

#[test]
fn rejects_non_reductions_and_invalid_modules() -> Result<(), OptError> {
    let base = LoopSpec::new(
        ZirType::Int,
        PrimOp::Add,
        Init::Const(ConstVal::Int(Int::zero())),
    );
    let mut reused = base.clone();
    reused.reuse_acc = true;
    assert!(extract(&reused, Determinism::BitIdentical)?.is_empty());

    let mut doubled = base.clone();
    doubled.self_combine = true;
    assert!(extract(&doubled, Determinism::BitIdentical)?.is_empty());

    let sub = LoopSpec::new(
        ZirType::Int,
        PrimOp::Sub,
        Init::Const(ConstVal::Int(Int::zero())),
    );
    assert!(extract(&sub, Determinism::BitIdentical)?.is_empty());

    let unknown = LoopSpec::new(ZirType::Unknown, PrimOp::Add, Init::FnParam);
    assert!(extract(&unknown, Determinism::BitIdentical)?.is_empty());

    // `And` over `Int` is not a monoid.
    let bad_carrier = LoopSpec::new(ZirType::Int, PrimOp::And, Init::FnParam);
    assert!(extract(&bad_carrier, Determinism::BitIdentical)?.is_empty());

    let mut broken = build_loop(&base, &mut Interner::new()).map_err(OptError::InvalidZir)?;
    broken.node_spans.clear();
    assert!(matches!(
        extract_fold_plans(&broken, Determinism::BitIdentical),
        Err(OptError::InvalidZir(_))
    ));
    assert!(extract_fold_plans(&ZirModule::new(), Determinism::BitIdentical)?.is_empty());
    Ok(())
}

#[test]
fn digests_are_independent_of_node_numbering() -> Result<(), OptError> {
    let spec = LoopSpec::new(
        ZirType::Rat,
        PrimOp::Add,
        Init::Const(ConstVal::Rat(Rat::zero())),
    );
    let mut i1 = Interner::new();
    let m1 = build_loop(&spec, &mut i1).map_err(OptError::InvalidZir)?;
    // Prefix an unrelated function so every handle shifts.
    let mut i2 = Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, r, _) = b
        .begin_function(i2.intern("pad"), &[], false, Span::synthetic())
        .map_err(OptError::InvalidZir)?;
    let (_, v) = b
        .emit_const(r, ConstVal::Unit, f(ZirType::Unit), Span::synthetic())
        .map_err(OptError::InvalidZir)?;
    b.set_region_results(r, &[v])
        .map_err(OptError::InvalidZir)?;
    let pad_nodes = b.module().nodes.len();
    let m2_base = build_loop(&spec, &mut i2).map_err(OptError::InvalidZir)?;
    let f1 = extract_fold_plans(&m1, Determinism::BitIdentical)?;
    let f2 = extract_fold_plans(&m2_base, Determinism::BitIdentical)?;
    assert_eq!(f1[0].digest, f2[0].digest);
    assert!(pad_nodes > 0);
    assert!(matches!(
        m1.nodes.get(f1[0].theta).map(|n| n.kind),
        Some(NodeKind::Theta { .. })
    ));
    Ok(())
}

#[test]
fn helper_mappings_cover_every_identity_and_carrier() {
    use ConstVal as C;
    use FoldIdentity as I;
    let cases: [(C, I, bool); 16] = [
        (C::Int(Int::zero()), I::IntZero, true),
        (C::Int(Int::one()), I::IntOne, true),
        (C::Int(Int::from(-1)), I::IntMinusOne, true),
        (C::Int(Int::one()), I::IntZero, false),
        (C::Rat(Rat::zero()), I::RatZero, true),
        (C::Rat(Rat::one()), I::RatOne, true),
        (C::Bool(true), I::BoolTrue, true),
        (C::Bool(false), I::BoolFalse, true),
        (C::F64(CanonF64::new(-0.0)), I::FloatNegZero, true),
        (C::F32(CanonF32::new(-0.0)), I::FloatNegZero, true),
        (C::F64(CanonF64::new(1.0)), I::FloatOne, true),
        (C::F32(CanonF32::new(1.0)), I::FloatOne, true),
        (C::Str(String::new()), I::EmptyStr, true),
        (C::Bytes(Vec::new()), I::EmptyBytes, true),
        (C::Unit, I::NoIdentity, false),
        (C::Str("x".to_owned()), I::EmptyStr, false),
    ];
    for (val, id, expect) in cases {
        assert_eq!(
            const_matches_identity(&val, id),
            expect,
            "{val:?} vs {id:?}"
        );
    }
    let tys = [
        (ZirType::Int, Some(FoldCarrier::Int)),
        (ZirType::Rat, Some(FoldCarrier::Rat)),
        (ZirType::Bool, Some(FoldCarrier::Bool)),
        (ZirType::F64, Some(FoldCarrier::F64)),
        (ZirType::F32, Some(FoldCarrier::F32)),
        (ZirType::Str, Some(FoldCarrier::Str)),
        (ZirType::Bytes, Some(FoldCarrier::Bytes)),
        (
            ZirType::Array(Box::new(ZirType::Int)),
            Some(FoldCarrier::Array),
        ),
        (ZirType::Unit, None),
    ];
    for (ty, expect) in tys {
        assert_eq!(carrier_of(&ty), expect);
    }
    let ops = [
        (PrimOp::Add, Some(MonoidOp::Add)),
        (PrimOp::Mul, Some(MonoidOp::Mul)),
        (PrimOp::And, Some(MonoidOp::And)),
        (PrimOp::Or, Some(MonoidOp::Or)),
        (PrimOp::BitAnd, Some(MonoidOp::BitAnd)),
        (PrimOp::BitOr, Some(MonoidOp::BitOr)),
        (PrimOp::BitXor, Some(MonoidOp::BitXor)),
        (PrimOp::ArrayConcat, Some(MonoidOp::Concat)),
        (PrimOp::BytesConcat, Some(MonoidOp::Concat)),
        (PrimOp::Div, None),
    ];
    for (op, expect) in ops {
        assert_eq!(monoid_op_of(op), expect);
    }
    let f32_mul = zed_opt::classify_monoid(MonoidOp::Mul, FoldCarrier::F32);
    assert!(
        f32_mul
            .is_ok_and(|s| loop_policy(&s, Determinism::BitIdentical) == FoldPolicy::LeftToRight)
    );
    let concat = zed_opt::classify_monoid(MonoidOp::Concat, FoldCarrier::Str);
    assert!(
        concat.is_ok_and(
            |s| loop_policy(&s, Determinism::Nondeterministic) == FoldPolicy::CanonicalTree
        )
    );
    let spec = LoopSpec::new(
        ZirType::Int,
        PrimOp::Add,
        Init::Const(ConstVal::Int(Int::zero())),
    );
    let f1 = extract(&spec, Determinism::BitIdentical).expect("extract");
    let f2 = extract(&spec, Determinism::BitIdentical).expect("extract");
    assert_eq!(module_fold_digest(&f1), module_fold_digest(&f2));
    assert_ne!(module_fold_digest(&f1), module_fold_digest(&[]));
    assert_eq!(f1[0].clone(), f1[0]);
    assert!(!format!("{:?}", f1[0]).is_empty());
}
