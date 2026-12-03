//! Independent structural law-replay verification for Group D (Laws 19–28):
//! `EmptySingletonFam`, `DiscardFamFusion`, `JoinEquivalence`, `PredicatePushdown`,
//! `PortCommutationBarrier`, `LookupThroughFam`, `LookupThroughGroup`,
//! `OrderPreservingReindex`, `RankPassBijection`, and `OrderReversalDualFold`.

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, Combine, FarkasCert, FarkasStep, Grade, LawReplayContext, LinearIneq,
    LinearProblem, LinearTerm, LinearWitness, PortCommutePolicy, RewriteStep, StepJustification,
    VarDomain, VerifyCert, replay_law_cert, replay_law_step,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform, ModuleBuilder,
    NodeId, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp, Purity, RegionId,
    RegionKind, ValueId, ValueKeyPath, ZirModule, ZirRemapOp, ZirType, alpha_hash_module,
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
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn check_law(
    before: &ZirModule,
    after: &ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    side: Option<LinearWitness>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestResult {
    matched.sort_unstable();
    matched.dedup();
    let bh = alpha_hash_module(before, interner)?;
    let ah = alpha_hash_module(after, interner)?;
    let step = RewriteStep {
        before: bh,
        after: ah,
        matched,
        justification: StepJustification::Law { law, side },
    };
    assert_eq!(
        replay_law_step(before, after, &step, interner, ctx)?,
        Grade::Proved
    );
    let cert = VerifyCert {
        initial: bh,
        final_addr: ah,
        steps: vec![step],
    };
    assert_eq!(
        replay_law_cert(before, after, &cert, interner, ctx)?,
        Grade::Proved
    );
    Ok(())
}

fn single_combine(
    domains: Vec<VarDomain>,
    premises: Vec<LinearIneq>,
    goal: LinearIneq,
) -> LinearWitness {
    LinearWitness {
        problem: LinearProblem {
            domains,
            premises,
            goal: Some(goal),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    r1: 0,
                    w1: Int::one(),
                    r2: 1,
                    w2: Int::one(),
                    divisor: None,
                }),
            ],
        },
    }
}

fn distinct_witness(k1: i64, k2: i64) -> LinearWitness {
    let diff = Int::from(k1 - k2);
    let (c0, c1, pb) = if diff.is_positive() {
        (Int::from(-1), Int::one(), diff.neg())
    } else {
        (Int::one(), Int::from(-1), diff)
    };
    let terms = vec![
        LinearTerm { var: 0, coeff: c0 },
        LinearTerm { var: 1, coeff: c1 },
    ];
    single_combine(
        vec![VarDomain::Int, VarDomain::Int],
        vec![LinearIneq {
            terms: terms.clone(),
            bound: pb,
        }],
        LinearIneq {
            terms,
            bound: Int::from(-1),
        },
    )
}

fn emit_pred(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    rhs: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, r) = b.emit_prim(body, op, &[ps[0], c], f_bool(), sp())?;
    b.set_region_results(body, &[r])?;
    Ok(b.emit_lambda(
        root,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?
    .1)
}

fn emit_key_only_pred(
    b: &mut ModuleBuilder,
    root: RegionId,
    rhs: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, r) = b.emit_prim(body, PrimOp::Gt, &[ps[0], c], f_bool(), sp())?;
    b.set_region_results(body, &[r])?;
    Ok(b.emit_lambda(
        root,
        body,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?
    .1)
}

fn attach_discard(m: &mut ZirModule, node: NodeId) {
    m.remaps.push(NodeRemapInfo {
        node,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
}

#[test]
fn replay_laws_19_20_21_empty_singleton_discard_fam_and_join_equiv() -> TestResult {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");
    let ctx_nf = LawReplayContext::strict().with_not_found_atom(nf);

    // Law 19: ArrayLen(empty), ArrayConcat(empty, x), MapGet(empty, k) -> #notFound, ArrayGet([x], 0) -> x
    let mut b19 = ModuleBuilder::new();
    let (f19, r19, ps19) = b19.begin_function(
        interner.intern("l19"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b19.set_entry(f19);
    let (_, ea) = b19.emit_prim(r19, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (n_len, v_len) = b19.emit_prim(r19, PrimOp::ArrayLen, &[ea], f_int(), sp())?;
    let (n_cat, v_cat) =
        b19.emit_prim(r19, PrimOp::ArrayConcat, &[ea, ps19[0]], f_arr_int(), sp())?;
    let (_, em) = b19.emit_prim(r19, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (n_mg, v_mg) = b19.emit_prim(
        r19,
        PrimOp::MapGet,
        &[em, ps19[1]],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, sa) = b19.emit_prim(r19, PrimOp::ArrayMake, &[ps19[1]], f_arr_int(), sp())?;
    let (_, z) = b19.emit_const(r19, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (n_ag, v_ag) = b19.emit_prim(r19, PrimOp::ArrayGet, &[sa, z], f_int(), sp())?;
    let (_, tup) = b19.emit_prim(
        r19,
        PrimOp::TupleMake,
        &[v_len, v_cat, v_mg, v_ag],
        EdgeFact::default(),
        sp(),
    )?;
    b19.set_region_results(r19, &[tup])?;

    let mut a19 = ModuleBuilder::new();
    let (af19, ar19, aps19) = a19.begin_function(
        interner.intern("l19"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    a19.set_entry(af19);
    let _ = a19.emit_prim(ar19, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, alen) = a19.emit_const(ar19, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let _ = a19.emit_prim(ar19, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (_, anf) = a19.emit_const(
        ar19,
        ConstVal::Atom(nf),
        EdgeFact::typed(ZirType::Atom(Some(nf))),
        sp(),
    )?;
    let _ = a19.emit_prim(ar19, PrimOp::ArrayMake, &[aps19[1]], f_arr_int(), sp())?;
    let _ = a19.emit_const(ar19, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, atup) = a19.emit_prim(
        ar19,
        PrimOp::TupleMake,
        &[alen, aps19[0], anf, aps19[1]],
        EdgeFact::default(),
        sp(),
    )?;
    a19.set_region_results(ar19, &[atup])?;
    check_law(
        &b19.finish(),
        &a19.finish(),
        AlgebraLawId::EmptySingletonFam,
        vec![n_len.0, n_cat.0, n_mg.0, n_ag.0],
        None,
        &interner,
        &ctx_nf,
    )?;

    // Law 20: DiscardFamFusion on MapMake with `v > 2`
    let mut b20 = ModuleBuilder::new();
    let (f20, r20, _) = b20.begin_function(interner.intern("l20"), &[], true, sp())?;
    b20.set_entry(f20);
    let (_, c1) = b20.emit_const(r20, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c5) = b20.emit_const(r20, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (mn20, mv20) = b20.emit_prim(r20, PrimOp::MapMake, &[c1, c1, c5, c5], f_map_int(), sp())?;
    let pred20 = emit_pred(&mut b20, r20, PrimOp::Gt, 2)?;
    let (dn20, dv20) = b20.emit_prim(r20, PrimOp::Discard, &[mv20, pred20], f_map_int(), sp())?;
    b20.set_region_results(r20, &[dv20])?;
    let mut before20 = b20.finish();
    attach_discard(&mut before20, dn20);

    let mut a20 = ModuleBuilder::new();
    let (af20, ar20, _) = a20.begin_function(interner.intern("l20"), &[], true, sp())?;
    a20.set_entry(af20);
    let _ = a20.emit_const(ar20, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, ac5) = a20.emit_const(ar20, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let _ = emit_pred(&mut a20, ar20, PrimOp::Gt, 2)?;
    let (_, am20) = a20.emit_prim(ar20, PrimOp::MapMake, &[ac5, ac5], f_map_int(), sp())?;
    a20.set_region_results(ar20, &[am20])?;
    check_law(
        &before20,
        &a20.finish(),
        AlgebraLawId::DiscardFamFusion,
        vec![mn20.0, dn20.0],
        None,
        &interner,
        &LawReplayContext::strict(),
    )?;

    // Law 21: Join3 empty-left inner -> {}, JoinDiff(A, A) -> {}, JoinNWay mode 6 -> []
    let mut b21 = ModuleBuilder::new();
    let (f21, r21, ps21) = b21.begin_function(
        interner.intern("l21"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b21.set_entry(f21);
    let (_, emp21) = b21.emit_prim(r21, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (_, fl_in) = b21.emit_const(r21, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (j3n, j3v) = b21.emit_prim(
        r21,
        PrimOp::Join3,
        &[emp21, ps21[0], fl_in],
        f_map_int(),
        sp(),
    )?;
    let (_, m0) = b21.emit_const(r21, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (jdn, jdv) = b21.emit_prim(
        r21,
        PrimOp::JoinDiff,
        &[ps21[0], ps21[0], m0],
        f_map_int(),
        sp(),
    )?;
    let (_, m6) = b21.emit_const(r21, ConstVal::Int(Int::from(6)), f_int(), sp())?;
    let (_, eseq) = b21.emit_prim(r21, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (jnn, jnv) = b21.emit_prim(r21, PrimOp::JoinNWay, &[m6, eseq, eseq], f_arr_int(), sp())?;
    let (_, t21) = b21.emit_prim(
        r21,
        PrimOp::TupleMake,
        &[j3v, jdv, jnv],
        EdgeFact::default(),
        sp(),
    )?;
    b21.set_region_results(r21, &[t21])?;

    let mut a21 = ModuleBuilder::new();
    let (af21, ar21, _) = a21.begin_function(
        interner.intern("l21"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    a21.set_entry(af21);
    let _ = a21.emit_prim(ar21, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let _ = a21.emit_const(ar21, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, aj3) = a21.emit_prim(ar21, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let _ = a21.emit_const(ar21, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, ajd) = a21.emit_prim(ar21, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let _ = a21.emit_const(ar21, ConstVal::Int(Int::from(6)), f_int(), sp())?;
    let _ = a21.emit_prim(ar21, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (_, ajn) = a21.emit_prim(ar21, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (_, at21) = a21.emit_prim(
        ar21,
        PrimOp::TupleMake,
        &[aj3, ajd, ajn],
        EdgeFact::default(),
        sp(),
    )?;
    a21.set_region_results(ar21, &[at21])?;
    check_law(
        &b21.finish(),
        &a21.finish(),
        AlgebraLawId::JoinEquivalence,
        vec![j3n.0, jdn.0, jnn.0],
        None,
        &interner,
        &LawReplayContext::strict(),
    )
}

fn build_port_pushes(
    interner: &mut Interner,
    name: &str,
    port: SymId,
    k1: i64,
    k2: i64,
    kp: Option<(SymId, SymId)>,
) -> Result<(ZirModule, NodeId, NodeId), zed_zir::ZirError> {
    let st_f = EdgeFact::typed(ZirType::State(port));
    let st_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_f.clone()
    };
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) =
        b.begin_function(interner.intern(name), &[ParamSpec::new(st_f)], true, sp())?;
    b.set_entry(fid);
    let (_, v1) = b.emit_const(root, ConstVal::Int(Int::from(k1)), f_int(), sp())?;
    let (_, v2) = b.emit_const(root, ConstVal::Int(Int::from(k2)), f_int(), sp())?;
    let (p1, o1) = b.emit_port_call(
        root,
        port,
        PortOp::Push,
        &[ps[0], v1],
        std::slice::from_ref(&st_imp),
        sp(),
    )?;
    let (p2, o2) = b.emit_port_call(root, port, PortOp::Push, &[o1[0], v2], &[st_imp], sp())?;
    b.set_region_results(root, &[o2[0]])?;
    let mut m = b.finish();
    if let Some((f1, f2)) = kp {
        m.keypaths.push(ValueKeyPath::root(
            v1,
            KeyPath::from_steps(vec![KeyStep::Field(f1)]),
            OriginDescriptor::synthetic(),
        ));
        m.keypaths.push(ValueKeyPath::root(
            v2,
            KeyPath::from_steps(vec![KeyStep::Field(f2)]),
            OriginDescriptor::synthetic(),
        ));
    }
    Ok((m, p1, p2))
}

#[test]
fn replay_laws_22_23_predicate_pushdown_and_port_barriers() -> TestResult {
    let mut interner = Interner::new();
    // Law 22: Inner Join3 predicate pushdown with 2-arg key-only predicate
    let mut b22 = ModuleBuilder::new();
    let (f22, r22, ps22) = b22.begin_function(
        interner.intern("l22"),
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b22.set_entry(f22);
    let (_, fl22) = b22.emit_const(r22, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (jn22, jv22) = b22.emit_prim(
        r22,
        PrimOp::Join3,
        &[ps22[0], ps22[1], fl22],
        f_map_int(),
        sp(),
    )?;
    let pred22 = emit_key_only_pred(&mut b22, r22, 0)?;
    let (dn22, dv22) = b22.emit_prim(r22, PrimOp::Discard, &[jv22, pred22], f_map_int(), sp())?;
    b22.set_region_results(r22, &[dv22])?;
    let mut before22 = b22.finish();
    attach_discard(&mut before22, dn22);

    let mut a22 = ModuleBuilder::new();
    let (af22, ar22, aps22) = a22.begin_function(
        interner.intern("l22"),
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    a22.set_entry(af22);
    let (_, afl22) = a22.emit_const(ar22, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let _orig_pred22 = emit_key_only_pred(&mut a22, ar22, 0)?;
    let pl22 = emit_key_only_pred(&mut a22, ar22, 0)?;
    let pr22 = emit_key_only_pred(&mut a22, ar22, 0)?;
    let (dl, dlv) = a22.emit_prim(ar22, PrimOp::Discard, &[aps22[0], pl22], f_map_int(), sp())?;
    let (dr, drv) = a22.emit_prim(ar22, PrimOp::Discard, &[aps22[1], pr22], f_map_int(), sp())?;
    let (_, ajv) = a22.emit_prim(ar22, PrimOp::Join3, &[dlv, drv, afl22], f_map_int(), sp())?;
    a22.set_region_results(ar22, &[ajv])?;
    let mut after22 = a22.finish();
    attach_discard(&mut after22, dl);
    attach_discard(&mut after22, dr);
    check_law(
        &before22,
        &after22,
        AlgebraLawId::PredicatePushdown,
        vec![jn22.0, dn22.0],
        None,
        &interner,
        &LawReplayContext::strict(),
    )?;

    // Law 23: PortCommutationBarrier with DistinctKeys (Farkas witness) AND Keypath
    let kv_port = interner.intern("kv");
    let (before_dk, p1, p2) = build_port_pushes(&mut interner, "l23_dk", kv_port, 9, 2, None)?;
    // Swapped module has Push(2) then Push(9), keeping constants in original order (9, 2)
    let st_f = EdgeFact::typed(ZirType::State(kv_port));
    let st_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_f.clone()
    };
    let mut a_dk = ModuleBuilder::new();
    let (af_dk, ar_dk, aps_dk) = a_dk.begin_function(
        interner.intern("l23_dk"),
        &[ParamSpec::new(st_f)],
        true,
        sp(),
    )?;
    a_dk.set_entry(af_dk);
    let (_, av1) = a_dk.emit_const(ar_dk, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (_, av2) = a_dk.emit_const(ar_dk, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, ao2) = a_dk.emit_port_call(
        ar_dk,
        kv_port,
        PortOp::Push,
        &[aps_dk[0], av2],
        std::slice::from_ref(&st_imp),
        sp(),
    )?;
    let (_, ao1) = a_dk.emit_port_call(
        ar_dk,
        kv_port,
        PortOp::Push,
        &[ao2[0], av1],
        &[st_imp],
        sp(),
    )?;
    a_dk.set_region_results(ar_dk, &[ao1[0]])?;
    let after_dk = a_dk.finish();
    let ctx_dk =
        LawReplayContext::strict().with_port_policy(kv_port, PortCommutePolicy::DistinctKeys);
    check_law(
        &before_dk,
        &after_dk,
        AlgebraLawId::PortCommutationBarrier,
        vec![p1.0, p2.0],
        Some(distinct_witness(9, 2)),
        &interner,
        &ctx_dk,
    )?;

    // Law 23 with Keypath (disjoint static fields)
    let fa = interner.intern("field_a");
    let fb = interner.intern("field_b");
    let (before_kp, kp1, kp2) =
        build_port_pushes(&mut interner, "l23_kp", kv_port, 9, 2, Some((fa, fb)))?;
    let mut after_kp = after_dk.clone();
    if let Some(fdef) = after_kp.funcs.get_mut(zed_zir::FuncId(0)) {
        fdef.name = interner.intern("l23_kp");
    }
    after_kp.keypaths.push(ValueKeyPath::root(
        av1,
        KeyPath::from_steps(vec![KeyStep::Field(fa)]),
        OriginDescriptor::synthetic(),
    ));
    after_kp.keypaths.push(ValueKeyPath::root(
        av2,
        KeyPath::from_steps(vec![KeyStep::Field(fb)]),
        OriginDescriptor::synthetic(),
    ));
    let ctx_kp = LawReplayContext::strict().with_port_policy(kv_port, PortCommutePolicy::Keypath);
    check_law(
        &before_kp,
        &after_kp,
        AlgebraLawId::PortCommutationBarrier,
        vec![kp1.0, kp2.0],
        None,
        &interner,
        &ctx_kp,
    )?;

    // Law 23 with All & Interchangeable policies
    let ctx_all = LawReplayContext::strict().with_port_policy(kv_port, PortCommutePolicy::All);
    check_law(
        &before_dk,
        &after_dk,
        AlgebraLawId::PortCommutationBarrier,
        vec![p1.0, p2.0],
        None,
        &interner,
        &ctx_all,
    )?;
    let ctx_int =
        LawReplayContext::strict().with_port_policy(kv_port, PortCommutePolicy::Interchangeable);
    check_law(
        &before_dk,
        &after_dk,
        AlgebraLawId::PortCommutationBarrier,
        vec![p1.0, p2.0],
        None,
        &interner,
        &ctx_int,
    )
}
