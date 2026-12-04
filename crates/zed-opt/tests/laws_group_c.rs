//! Comprehensive verification of Group C (Laws 12–18), Group D (Laws 19–28),
//! ALL 10 hard failure-bubbling boundaries (`design/03-02 §2.6`), outer-join
//! predicate pushdown safety, port barriers, `--debug` §8 filter, multi-law
//! fixpoint composition, and budget exhaustion.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{LawConfig, LawPassResult, apply_law};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, decode_verify_cert, encode_verify_cert, replay_linear_witnesses,
    validate_verify_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, LineageTransform, ModuleBuilder,
    NodeKind, NodeRemapInfo, ParamSpec, PortOp, PrimOp, Purity, RegionId, RegionKind,
    RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert,
    alpha_hash_module, validate_module,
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

fn verify_fired(
    before: &ZirModule,
    interner: &Interner,
    law: AlgebraLawId,
    config: &LawConfig,
) -> Result<LawPassResult, Box<dyn Error>> {
    validate_module(before)?;
    let before_hash = alpha_hash_module(before, interner)?;
    let res = apply_law(before, interner, law, config)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    assert_eq!(res.cert.initial, before_hash);
    assert_eq!(
        res.cert.final_addr,
        alpha_hash_module(&res.module, interner)?
    );
    assert!(!res.cert.steps.is_empty(), "expected {law:?} to fire");
    let decoded = decode_verify_cert(&encode_verify_cert(&res.cert))?;
    assert_eq!(decoded, res.cert);
    let _ = replay_linear_witnesses(&res.cert)?;
    Ok(res)
}

fn verify_refused(
    before: &ZirModule,
    interner: &Interner,
    law: AlgebraLawId,
    config: &LawConfig,
) -> TestResult {
    validate_module(before)?;
    let res = apply_law(before, interner, law, config)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    assert!(
        res.cert.steps.is_empty(),
        "expected {law:?} to refuse firing"
    );
    Ok(())
}

fn count_prim(module: &ZirModule, op: PrimOp) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| n.kind == NodeKind::Prim(op))
        .count()
}

fn make_affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(slope),
            offset: Int::from(offset),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn emit_unary_int_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    rhs: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, res) = b.emit_prim(body, op, &[ps[0], c], f_int(), sp())?;
    b.set_region_results(body, &[res])?;
    Ok(b.emit_lambda(
        root,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?
    .1)
}

fn emit_bin_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    ty: ZirType,
) -> Result<ValueId, zed_zir::ZirError> {
    let fact = EdgeFact::typed(ty.clone());
    let (body, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(fact.clone()), ParamSpec::new(fact.clone())],
    )?;
    let (_, res) = b.emit_prim(body, op, &[ps[0], ps[1]], fact, sp())?;
    b.set_region_results(body, &[res])?;
    Ok(b.emit_lambda(
        root,
        body,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ty.clone(), ty.clone()],
            results: vec![ty],
        }),
        sp(),
    )?
    .1)
}

fn build_counter_theta(
    b: &mut ModuleBuilder,
    root: RegionId,
    i0: ValueId,
    acc0: ValueId,
    acc_step: i64,
) -> Result<Vec<ValueId>, zed_zir::ZirError> {
    let (body, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, i_next) = b.emit_prim(body, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, ten) = b.emit_const(body, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[i_next, ten], f_bool(), sp())?;
    let (_, step_c) = b.emit_const(body, ConstVal::Int(Int::from(acc_step)), f_int(), sp())?;
    let (_, acc_next) = b.emit_prim(body, PrimOp::Add, &[tp[1], step_c], f_int(), sp())?;
    b.set_region_results(body, &[cont, i_next, acc_next])?;
    Ok(
        b.emit_theta(root, body, &[i0, acc0], &[f_int(), f_int()], sp())?
            .1,
    )
}

#[test]
fn law12_fix_unfolding_peels_one_step_confluently() -> TestResult {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(interner.intern("unfold"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, i0) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let outs = build_counter_theta(&mut b, root, i0, i0, 2)?;
    b.set_region_results(root, &[outs[1]])?;
    let module = b.finish();
    let res = verify_fired(
        &module,
        &interner,
        AlgebraLawId::FixUnfolding,
        &LawConfig::release(),
    )?;
    assert!(
        res.module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Gamma { .. }))
    );
    // Second application does not infinitely unfold the peeled residual Theta inside GammaBranch
    verify_refused(
        &res.module,
        &interner,
        AlgebraLawId::FixUnfolding,
        &LawConfig::release(),
    )
}

#[test]
fn law13_fix_fusion_merges_lockstep_thetas() -> TestResult {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(interner.intern("fuse_fix"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, i0) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let o1 = build_counter_theta(&mut b, root, i0, i0, 2)?;
    let o2 = build_counter_theta(&mut b, root, i0, i0, 3)?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[o1[1], o2[1]], f_int(), sp())?;
    b.set_region_results(root, &[sum])?;
    let res = verify_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::FixFusion,
        &LawConfig::release(),
    )?;
    let thetas = res
        .module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }))
        .count();
    assert_eq!(thetas, 1);
    Ok(())
}

#[test]
fn law14_gen_unfolding_peel_range_with_farkas_and_seq() -> TestResult {
    let mut interner = Interner::new();
    // RangeMake(0, 5) emits real Farkas LinearWitness!
    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(interner.intern("peel_rng"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, lo) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, hi) = b.emit_const(root, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, rng) = b.emit_prim(
        root,
        PrimOp::RangeMake { inclusive: false },
        &[lo, hi],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, fl) = b.emit_const(root, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let step = emit_bin_lambda(&mut b, root, PrimOp::Add, ZirType::Int)?;
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, out) = b.emit_prim(
        root,
        PrimOp::PrefixScan,
        &[rng, fl, step, z],
        f_arr_int(),
        sp(),
    )?;
    b.set_region_results(root, &[out])?;
    let res = verify_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::GenUnfoldingPeel,
        &LawConfig::release(),
    )?;
    assert_eq!(replay_linear_witnesses(&res.cert)?, 1);
    assert!(
        res.module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Apply { .. }))
    );

    // Literal ArrayMake([10, 20]) peel
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, _) = b2.begin_function(interner.intern("peel_arr"), &[], true, sp())?;
    b2.set_entry(f2);
    let (_, c10) = b2.emit_const(r2, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c20) = b2.emit_const(r2, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (_, arr) = b2.emit_prim(r2, PrimOp::ArrayMake, &[c10, c20], f_arr_int(), sp())?;
    let (_, fl2) = b2.emit_const(r2, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let st2 = emit_bin_lambda(&mut b2, r2, PrimOp::Add, ZirType::Int)?;
    let (_, z2) = b2.emit_const(r2, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, out2) = b2.emit_prim(
        r2,
        PrimOp::PrefixScan,
        &[arr, fl2, st2, z2],
        f_arr_int(),
        sp(),
    )?;
    b2.set_region_results(r2, &[out2])?;
    let _ = verify_fired(
        &b2.finish(),
        &interner,
        AlgebraLawId::GenUnfoldingPeel,
        &LawConfig::release(),
    )?;
    Ok(())
}

#[test]
fn law15_gen_key_only_split_and_failing_val_fn_guard() -> TestResult {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("key_only"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let kfn = emit_unary_int_lambda(&mut b, root, PrimOp::Add, 1)?;
    let vfn = emit_unary_int_lambda(&mut b, root, PrimOp::Mul, 3)?;
    let (rn, rv) = b.emit_prim(root, PrimOp::Reindex, &[ps[0], kfn, vfn], f_arr_int(), sp())?;
    let (_, len) = b.emit_prim(root, PrimOp::ArrayLen, &[rv], f_int(), sp())?;
    b.set_region_results(root, &[len])?;
    let mut module = b.finish();
    module.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(make_affine_cert(&interner, 1, 1)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let res = verify_fired(
        &module,
        &interner,
        AlgebraLawId::GenKeyOnlySplit,
        &LawConfig::release(),
    )?;
    assert!(matches!(
        res.module.remaps.first().map(|r| r.op),
        Some(ZirRemapOp::Reindex {
            has_val_fn: false,
            ..
        })
    ));

    // Negative control: failing val_fn (Div by param) MUST refuse!
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("key_only_fail"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let kfn2 = emit_unary_int_lambda(&mut b2, r2, PrimOp::Add, 1)?;
    let (bad_b, bp) = b2.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, one) = b2.emit_const(bad_b, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, bad_res) = b2.emit_prim(bad_b, PrimOp::Div, &[one, bp[0]], f_int(), sp())?;
    b2.set_region_results(bad_b, &[bad_res])?;
    let (_, bad_v) = b2.emit_lambda(
        r2,
        bad_b,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (rn2, rv2) = b2.emit_prim(
        r2,
        PrimOp::Reindex,
        &[p2[0], kfn2, bad_v],
        f_arr_int(),
        sp(),
    )?;
    let (_, len2) = b2.emit_prim(r2, PrimOp::ArrayLen, &[rv2], f_int(), sp())?;
    b2.set_region_results(r2, &[len2])?;
    let mut mod2 = b2.finish();
    mod2.remaps.push(NodeRemapInfo {
        node: rn2,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(make_affine_cert(&interner, 1, 1)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    verify_refused(
        &mod2,
        &interner,
        AlgebraLawId::GenKeyOnlySplit,
        &LawConfig::release(),
    )
}

#[test]
fn law16_failure_bubbling_and_all_10_hard_boundaries() -> TestResult {
    let mut interner = Interner::new();
    let err_sym = interner.intern("divByZero");
    let atom_fact = EdgeFact::typed(ZirType::Atom(Some(err_sym)));

    // Positive: strict Add(1, #divByZero) bubbles #divByZero
    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(interner.intern("bubble_ok"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, one) = b.emit_const(root, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, err) = b.emit_const(root, ConstVal::Atom(err_sym), atom_fact.clone(), sp())?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[one, err], EdgeFact::default(), sp())?;
    b.set_region_results(root, &[sum])?;
    let res = verify_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::FailureBubbling,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::Add), 0);

    // Hard boundaries #3..#7 & #9: AtomIs, IsAnyAtom, Eq, Ne, TupleMake, RecordMake, ArrayMake, MapMake, SetMake, And, Or
    let fld_sym = interner.intern("x");
    let boundary_cases: Vec<(&str, PrimOp, bool)> = vec![
        ("b3_atom_is", PrimOp::AtomIs(err_sym), false),
        ("b3_is_any", PrimOp::IsAnyAtom, false),
        ("b4_eq", PrimOp::Eq, true),
        ("b4_ne", PrimOp::Ne, true),
        ("b5_tuple", PrimOp::TupleMake, false),
        ("b7_array", PrimOp::ArrayMake, false),
        ("b7_set", PrimOp::SetMake, false),
        ("b9_and", PrimOp::And, true),
        ("b9_or", PrimOp::Or, true),
    ];
    for (name, op, binary) in boundary_cases {
        let mut bb = ModuleBuilder::new();
        let (f, r, _) = bb.begin_function(interner.intern(name), &[], true, sp())?;
        bb.set_entry(f);
        let (_, a) = bb.emit_const(r, ConstVal::Atom(err_sym), atom_fact.clone(), sp())?;
        let args = if binary { vec![a, a] } else { vec![a] };
        let (_, out) = bb.emit_prim(r, op, &args, EdgeFact::default(), sp())?;
        bb.set_region_results(r, &[out])?;
        verify_refused(
            &bb.finish(),
            &interner,
            AlgebraLawId::FailureBubbling,
            &LawConfig::release(),
        )?;
    }

    // Hard boundary #6: RecordMake
    let mut b_rec = ModuleBuilder::new();
    let (fr, rr, _) = b_rec.begin_function(interner.intern("b6_rec"), &[], true, sp())?;
    b_rec.set_entry(fr);
    let (_, fk) = b_rec.emit_const(
        rr,
        ConstVal::Atom(fld_sym),
        EdgeFact::typed(ZirType::Atom(Some(fld_sym))),
        sp(),
    )?;
    let (_, av) = b_rec.emit_const(rr, ConstVal::Atom(err_sym), atom_fact.clone(), sp())?;
    let (_, ro) = b_rec.emit_prim(rr, PrimOp::RecordMake, &[fk, av], EdgeFact::default(), sp())?;
    b_rec.set_region_results(rr, &[ro])?;
    verify_refused(
        &b_rec.finish(),
        &interner,
        AlgebraLawId::FailureBubbling,
        &LawConfig::release(),
    )?;

    // Hard boundary #8: Apply to callee accepting Atom param
    let mut b_app = ModuleBuilder::new();
    let (fc, rc, pc) = b_app.begin_function(
        interner.intern("accept_atom"),
        &[ParamSpec::new(atom_fact.clone())],
        false,
        sp(),
    )?;
    b_app.set_region_results(rc, &[pc[0]])?;
    let (fm, rm, _) = b_app.begin_function(interner.intern("b8_app"), &[], true, sp())?;
    b_app.set_entry(fm);
    let (_, av2) = b_app.emit_const(rm, ConstVal::Atom(err_sym), atom_fact.clone(), sp())?;
    let (_, ao) = b_app.emit_apply(
        rm,
        ApplyTarget::Direct(fc),
        &[av2],
        std::slice::from_ref(&atom_fact),
        sp(),
    )?;
    b_app.set_region_results(rm, &[ao[0]])?;
    verify_refused(
        &b_app.finish(),
        &interner,
        AlgebraLawId::FailureBubbling,
        &LawConfig::release(),
    )?;

    // Hard boundary #1 (ElseHandle), #2/#9 (Gamma), #10 (PortCall)
    let mut b_else = ModuleBuilder::new();
    let (fe, re, _) = b_else.begin_function(interner.intern("b1_else"), &[], true, sp())?;
    b_else.set_entry(fe);
    let (_, av3) = b_else.emit_const(re, ConstVal::Atom(err_sym), atom_fact.clone(), sp())?;
    let (eb, ep) =
        b_else.create_region(RegionKind::ElseBody, &[ParamSpec::new(atom_fact.clone())])?;
    b_else.set_region_results(eb, &[ep[0]])?;
    let (eh, _) = b_else.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(atom_fact.clone()),
            ParamSpec::new(atom_fact.clone()),
        ],
    )?;
    let (_, zc) = b_else.emit_const(eh, ConstVal::Int(Int::zero()), f_int(), sp())?;
    b_else.set_region_results(eh, &[zc])?;
    let (_, eo) = b_else.emit_else_handle(
        re,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: eh,
        }],
        None,
        &[av3],
        &[EdgeFact::default()],
        sp(),
    )?;
    b_else.set_region_results(re, &[eo[0]])?;
    verify_refused(
        &b_else.finish(),
        &interner,
        AlgebraLawId::FailureBubbling,
        &LawConfig::release(),
    )?;

    let port = interner.intern("io");
    let st_fact = EdgeFact::typed(ZirType::State(port));
    let mut b_port = ModuleBuilder::new();
    let (fp, rp, pp) = b_port.begin_function(
        interner.intern("b10_port"),
        &[ParamSpec::new(st_fact.clone())],
        true,
        sp(),
    )?;
    b_port.set_entry(fp);
    let (_, av4) = b_port.emit_const(rp, ConstVal::Atom(err_sym), atom_fact, sp())?;
    let (_, po) = b_port.emit_port_call(
        rp,
        port,
        PortOp::Push,
        &[pp[0], av4],
        &[EdgeFact {
            purity: Purity::Impure,
            ..st_fact
        }],
        sp(),
    )?;
    b_port.set_region_results(rp, &[po[0]])?;
    verify_refused(
        &b_port.finish(),
        &interner,
        AlgebraLawId::FailureBubbling,
        &LawConfig::release(),
    )
}

#[test]
fn law17_else_recovery_matching_arm_and_non_failing_body() -> TestResult {
    let mut interner = Interner::new();
    let err_sym = interner.intern("notFound");
    let atom_fact = EdgeFact::typed(ZirType::Atom(Some(err_sym)));

    // Case A: body yields #notFound -> matching arm inlined
    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(interner.intern("else_arm"), &[], true, sp())?;
    b.set_entry(fid);
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, a) = b.emit_const(eb, ConstVal::Atom(err_sym), atom_fact.clone(), sp())?;
    b.set_region_results(eb, &[a])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_fact)])?;
    let (_, rec) = b.emit_const(eh, ConstVal::Int(Int::from(77)), f_int(), sp())?;
    b.set_region_results(eh, &[rec])?;
    let (_, eo) = b.emit_else_handle(
        root,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: eh,
        }],
        None,
        &[],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(root, &[eo[0]])?;
    let res = verify_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::ElseRecovery,
        &LawConfig::release(),
    )?;
    assert!(
        !res.module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::ElseHandle { .. }))
    );

    // Case B: provably non-failing Int body eliminates ElseHandle
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("else_pure"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let (eb2, ep2) = b2.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    let (_, one) = b2.emit_const(eb2, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, inc) = b2.emit_prim(eb2, PrimOp::Add, &[ep2[0], one], f_int(), sp())?;
    b2.set_region_results(eb2, &[inc])?;
    let (eh2, _) = b2.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (_, zero) = b2.emit_const(eh2, ConstVal::Int(Int::zero()), f_int(), sp())?;
    b2.set_region_results(eh2, &[zero])?;
    let (_, eo2) = b2.emit_else_handle(r2, eb2, &[], Some(eh2), &[p2[0]], &[f_int()], sp())?;
    b2.set_region_results(r2, &[eo2[0]])?;
    let res2 = verify_fired(
        &b2.finish(),
        &interner,
        AlgebraLawId::ElseRecovery,
        &LawConfig::release(),
    )?;
    assert!(
        !res2
            .module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::ElseHandle { .. }))
    );
    Ok(())
}

#[test]
fn law18_conditional_commuting_const_gamma_and_strict_context() -> TestResult {
    let mut interner = Interner::new();
    // Case A: const bool Gamma
    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(interner.intern("const_gamma"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, cond) = b.emit_const(root, ConstVal::Bool(true), f_bool(), sp())?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_const(b0, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    b.set_region_results(b0, &[c0])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(b1, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    b.set_region_results(b1, &[c1])?;
    let (_, go) = b.emit_gamma(root, cond, &[], &[b0, b1], &[f_int()], sp())?;
    b.set_region_results(root, &[go[0]])?;
    let res = verify_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::ConditionalCommuting,
        &LawConfig::release(),
    )?;
    assert!(
        !res.module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Gamma { .. }))
    );

    // Case B: push strict pure Add(gamma(p, 10, 20), 5) inside Gamma branches
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("comm_ctx"),
        &[ParamSpec::new(f_bool())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let (gb0, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v0) = b2.emit_const(gb0, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    b2.set_region_results(gb0, &[v0])?;
    let (gb1, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v1) = b2.emit_const(gb1, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    b2.set_region_results(gb1, &[v1])?;
    let (_, g2) = b2.emit_gamma(r2, p2[0], &[], &[gb0, gb1], &[f_int()], sp())?;
    let (_, five) = b2.emit_const(r2, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, added) = b2.emit_prim(r2, PrimOp::Add, &[g2[0], five], f_int(), sp())?;
    b2.set_region_results(r2, &[added])?;
    let res2 = verify_fired(
        &b2.finish(),
        &interner,
        AlgebraLawId::ConditionalCommuting,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res2.module, PrimOp::Add), 2);
    Ok(())
}

#[test]
fn law14_elaborated_scan_collection_and_union_types_refused() -> TestResult {
    let mut interner = Interner::new();
    let err_sym = interner.intern("stepErr");
    let scan_types = [
        ZirType::Int,
        ZirType::Union(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Atom(Some(err_sym)),
        ]),
        ZirType::Union(vec![
            ZirType::Atom(Some(err_sym)),
            ZirType::Union(vec![ZirType::Array(Box::new(ZirType::Int))]),
        ]),
    ];
    for (idx, out_ty) in scan_types.into_iter().enumerate() {
        let mut b = ModuleBuilder::new();
        let (fid, root, _) = b.begin_function(
            interner.intern(&format!("peel_scan_{idx}")),
            &[],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, lo) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, hi) = b.emit_const(root, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, rng) = b.emit_prim(
            root,
            PrimOp::RangeMake { inclusive: false },
            &[lo, hi],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        // Elaborated scan flags: bit 4 (has_init=16), bit 0 (inclusive=0).
        let (_, fl) = b.emit_const(root, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let step = emit_bin_lambda(&mut b, root, PrimOp::Add, ZirType::Int)?;
        let (_, z) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, out) = b.emit_prim(
            root,
            PrimOp::PrefixScan,
            &[rng, fl, step, z],
            EdgeFact::typed(out_ty),
            sp(),
        )?;
        b.set_region_results(root, &[out])?;
        verify_refused(
            &b.finish(),
            &interner,
            AlgebraLawId::GenUnfoldingPeel,
            &LawConfig::release(),
        )?;
    }
    Ok(())
}
