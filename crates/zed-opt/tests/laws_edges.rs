//! Edge-case, nested-region cloning, keypath compaction, Farkas sign/range
//! variants, and refusal/guard verification for `zed-opt::laws`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{LawConfig, apply_law};
use zed_span::{BytePos, FileId, Span};
use zed_verify::{AlgebraLawId, replay_linear_witnesses, validate_verify_cert};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, EmptyLevelPolicy, IntInterval,
    KeyPath, KeyStep, LineageTransform, ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec,
    PrimOp, Purity, RegionId, RegionKind, RemapMoveKind, ValueId, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, validate_module,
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

fn make_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    inv: ZirEdgeInvertibility,
    detail: ZirWitnessDetail,
) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: inv,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn emit_id_lam(b: &mut ModuleBuilder, r: RegionId) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(body, &[ps[0]])?;
    Ok(b.emit_lambda(
        r,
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

fn emit_const_bool_lam(
    b: &mut ModuleBuilder,
    r: RegionId,
    v: bool,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Bool(v), f_bool(), sp())?;
    b.set_region_results(body, &[c])?;
    Ok(b.emit_lambda(
        r,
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

fn emit_bin_lam(
    b: &mut ModuleBuilder,
    r: RegionId,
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
        r,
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

#[test]
fn nested_region_cloning_keypaths_and_multi_hop_subst_compaction() -> TestResult {
    let mut interner = Interner::new();
    let err_sym = interner.intern("e1");
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(err_sym)));

    // 1. ElseRecovery inlines a pure non-failing body containing nested Lambda, Gamma, ElseHandle,
    //    Discard (with remap), Return, and ValueKeyPath with source + DynamicKey!
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("nested_clone"),
        &[
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr_int()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (eb, ep) = b.create_region(
        RegionKind::ElseBody,
        &[
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr_int()),
        ],
    )?;
    let _nested_lam = emit_id_lam(&mut b, eb)?;
    let pred_t = emit_const_bool_lam(&mut b, eb, true)?;
    let (disc_n, _disc_v) =
        b.emit_prim(eb, PrimOp::Discard, &[ep[2], pred_t], f_arr_int(), sp())?;
    // Nested Gamma inside eb
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g0v) = b.emit_const(gb0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(gb0, &[g0v])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g1v) = b.emit_const(gb1, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    b.set_region_results(gb1, &[g1v])?;
    let (_, g_out) = b.emit_gamma(eb, ep[0], &[], &[gb0, gb1], &[f_int()], sp())?;
    // Nested ElseHandle with arms + default_arm inside eb
    let (neb, nep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b.set_region_results(neb, &[nep[0]])?;
    let (neh1, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_int()), ParamSpec::new(atom_f.clone())],
    )?;
    let (_, c0) = b.emit_const(neh1, ConstVal::Int(Int::zero()), f_int(), sp())?;
    b.set_region_results(neh1, &[c0])?;
    let (neh_def, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
        ],
    )?;
    let (_, c9) = b.emit_const(neh_def, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    b.set_region_results(neh_def, &[c9])?;
    let (_, ne_out) = b.emit_else_handle(
        eb,
        neb,
        &[ElseArm {
            atom: err_sym,
            handler: neh1,
        }],
        Some(neh_def),
        &[g_out[0]],
        &[f_int()],
        sp(),
    )?;
    let (_, sum) = b.emit_prim(eb, PrimOp::Add, &[ne_out[0], ep[1]], f_int(), sp())?;
    b.set_region_results(eb, &[sum])?;
    let _ = b.emit_return(eb, &[sum], sp())?;

    let (outer_h, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
        ],
    )?;
    let (_, fb_c) = b.emit_const(outer_h, ConstVal::Int(Int::zero()), f_int(), sp())?;
    b.set_region_results(outer_h, &[fb_c])?;
    let (_, eo) = b.emit_else_handle(
        root,
        eb,
        &[],
        Some(outer_h),
        &[ps[0], ps[1], ps[2]],
        &[f_int()],
        sp(),
    )?;
    let (_, final_v) = b.emit_prim(root, PrimOp::Add, &[eo[0], ps[1]], f_int(), sp())?;
    b.set_region_results(root, &[final_v])?;
    let _ = b.emit_return(root, &[final_v], sp())?;
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: disc_n,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m.keypaths.push(ValueKeyPath {
        value: final_v,
        source: Some(eo[0]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(ps[1]), KeyStep::Rank(0)]),
        origin: OriginDescriptor::synthetic(),
    });
    validate_module(&m)?;
    let res = apply_law(
        &m,
        &interner,
        AlgebraLawId::ElseRecovery,
        &LawConfig::release(),
    )?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    assert!(!res.cert.steps.is_empty());

    // 2. ConditionalCommuting cloning a Gamma branch containing a nested Theta + Lambda + ElseHandle!
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("comm_nested"),
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let (b0, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k5) = b2.emit_const(b0, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    b2.set_region_results(b0, &[k5])?;
    let (b1, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b2.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, fls) = b2.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    b2.set_region_results(tb, &[fls, tp[0]])?;
    let (_, to) = b2.emit_theta(b1, tb, &[p2[1]], &[f_int()], sp())?;
    b2.set_region_results(b1, &[to[0]])?;
    let (_, g2) = b2.emit_gamma(r2, p2[0], &[], &[b0, b1], &[f_int()], sp())?;
    let (_, one) = b2.emit_const(r2, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, add2) = b2.emit_prim(r2, PrimOp::Add, &[g2[0], one], f_int(), sp())?;
    b2.set_region_results(r2, &[add2])?;
    let res2 = apply_law(
        &b2.finish(),
        &interner,
        AlgebraLawId::ConditionalCommuting,
        &LawConfig::release(),
    )?;
    validate_module(&res2.module)?;
    assert!(!res2.cert.steps.is_empty());

    // 3. Multi-hop substitution flattening: 3 chained IdentityReindex nodes in 1 sweep!
    let mut b3 = ModuleBuilder::new();
    let (f3, r3, p3) = b3.begin_function(
        interner.intern("multi_hop"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b3.set_entry(f3);
    let id_l = emit_id_lam(&mut b3, r3)?;
    let (n1, v1) = b3.emit_prim(r3, PrimOp::Reindex, &[p3[0], id_l], f_map_int(), sp())?;
    let (n2, v2) = b3.emit_prim(r3, PrimOp::Reindex, &[v1, id_l], f_map_int(), sp())?;
    let (n3, v3) = b3.emit_prim(r3, PrimOp::Reindex, &[v2, id_l], f_map_int(), sp())?;
    b3.set_region_results(r3, &[v3])?;
    let mut m3 = b3.finish();
    let id_c = make_cert(
        &interner,
        ZirCatalogEntry::Identity,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::Identity,
    );
    for n in [n1, n2, n3] {
        m3.remaps.push(NodeRemapInfo {
            node: n,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(id_c.clone()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let res3 = apply_law(
        &m3,
        &interner,
        AlgebraLawId::IdentityReindex,
        &LawConfig::release(),
    )?;
    validate_module(&res3.module)?;
    assert_eq!(res3.stats.rewrites_applied, 3);
    Ok(())
}

#[test]
fn guards_linear_and_non_affine_cert_composition_edges() -> TestResult {
    let mut interner = Interner::new();
    let err_sym = interner.intern("wrappedErr");

    // 1. AtomWrap bubbling + Indirect Apply atom-param guard (refused) vs non-atom param (bubbled)
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("atom_wrap_and_apply"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Union(vec![
                    ZirType::Int,
                    ZirType::Atom(Some(err_sym)),
                ])],
                results: vec![ZirType::Int],
            })),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, w) = b.emit_prim(
        root,
        PrimOp::AtomWrap(err_sym),
        &[ps[0]],
        EdgeFact::typed(ZirType::Atom(Some(err_sym))),
        sp(),
    )?;
    // Indirect call to param accepting Union(Int, Atom) -> boundary #8 refuses bubbling
    let (_, blocked) = b.emit_apply(root, ApplyTarget::Indirect, &[ps[1], w], &[f_int()], sp())?;
    // Indirect call to concrete Int-only Lambda -> NOT boundary, bubbles!
    let int_lam = emit_id_lam(&mut b, root)?;
    let (_, bubbled) = b.emit_apply(
        root,
        ApplyTarget::Indirect,
        &[int_lam, w],
        &[EdgeFact::default()],
        sp(),
    )?;
    let (_, tup) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[blocked[0], bubbled[0]],
        EdgeFact::default(),
        sp(),
    )?;
    b.set_region_results(root, &[tup])?;
    let res = apply_law(
        &b.finish(),
        &interner,
        AlgebraLawId::FailureBubbling,
        &LawConfig::release(),
    )?;
    validate_module(&res.module)?;
    assert_eq!(res.stats.rewrites_applied, 1);

    // 2. DeadPruning with negative constant divisor (-5) and negative IntInterval [-20, -1] + pure Gamma/Join3/SeqSort
    let neg_iv = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::closed(
            Int::from(-20),
            Int::from(-1),
        ))),
        purity: Purity::Pure,
        ..f_int()
    };
    let mut bd = ModuleBuilder::new();
    let (fd, rd, pd) = bd.begin_function(
        interner.intern("dce_edges"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(neg_iv),
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_map_int()),
            ParamSpec::new(f_arr_int()),
        ],
        true,
        sp(),
    )?;
    bd.set_entry(fd);
    let (_, neg5) = bd.emit_const(rd, ConstVal::Int(Int::from(-5)), f_int(), sp())?;
    let (_, _d1) = bd.emit_prim(rd, PrimOp::Div, &[pd[0], neg5], f_int(), sp())?;
    let (_, _d2) = bd.emit_prim(rd, PrimOp::Div, &[pd[0], pd[1]], f_int(), sp())?;
    let (_, _kept_neg_mod) = bd.emit_prim(rd, PrimOp::Mod, &[pd[0], pd[1]], f_int(), sp())?;
    let (_, fl_inner) = bd.emit_const(rd, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, _dead_j3) = bd.emit_prim(
        rd,
        PrimOp::Join3,
        &[pd[3], pd[3], fl_inner],
        f_map_int(),
        sp(),
    )?;
    let (_, asc) = bd.emit_const(rd, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, _dead_sort) = bd.emit_prim(rd, PrimOp::SeqSort, &[pd[4], asc], f_arr_int(), sp())?;
    let (gb0, _) = bd.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z0) = bd.emit_const(gb0, ConstVal::Int(Int::zero()), f_int(), sp())?;
    bd.set_region_results(gb0, &[z0])?;
    let (gb1, _) = bd.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z1) = bd.emit_const(gb1, ConstVal::Int(Int::one()), f_int(), sp())?;
    bd.set_region_results(gb1, &[z1])?;
    let (_, _dead_g) = bd.emit_gamma(rd, pd[2], &[], &[gb0, gb1], &[f_int()], sp())?;
    bd.set_region_results(rd, &[pd[0]])?;
    let res_d = apply_law(
        &bd.finish(),
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::release(),
    )?;
    validate_module(&res_d.module)?;
    assert_eq!(replay_linear_witnesses(&res_d.cert)?, 2);
    assert!(
        res_d
            .module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, zed_zir::NodeKind::Prim(PrimOp::Mod))),
        "negative-divisor Mod must NOT be dead-pruned"
    );

    // 3. ReindexFusion non-affine composition (Injective + Backlinked -> Backlinked + sub_witnesses) + --debug distinct span refusal
    let sp1 = Span::new(FileId(1), BytePos(0), BytePos(5));
    let sp2 = Span::new(FileId(1), BytePos(10), BytePos(15));
    let mut br = ModuleBuilder::new();
    let (fr, rr, pr) = br.begin_function(
        interner.intern("reidx_non_affine"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp1,
    )?;
    br.set_entry(fr);
    let r1 = emit_id_lam(&mut br, rr)?;
    let r2 = emit_id_lam(&mut br, rr)?;
    let (n1, v1) = br.emit_prim(rr, PrimOp::Reindex, &[pr[0], r1], f_map_int(), sp1)?;
    let (n2, v2) = br.emit_prim(rr, PrimOp::Reindex, &[v1, r2], f_map_int(), sp2)?;
    br.set_region_results(rr, &[v2])?;
    let mut mr = br.finish();
    mr.remaps.push(NodeRemapInfo {
        node: n1,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(make_cert(
            &interner,
            ZirCatalogEntry::ContiguousMod,
            ZirEdgeInvertibility::Injective,
            ZirWitnessDetail::ContiguousMod {
                modulus: Int::from(16),
            },
        )),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    mr.remaps.push(NodeRemapInfo {
        node: n2,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(make_cert(
            &interner,
            ZirCatalogEntry::WideningResidue,
            ZirEdgeInvertibility::Backlinked,
            ZirWitnessDetail::Residue { output_arity: 2 },
        )),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    // Distinct spans refused under --debug, allowed under Release!
    let dbg_res = apply_law(
        &mr,
        &interner,
        AlgebraLawId::ReindexFusion,
        &LawConfig::debug_fast(),
    )?;
    assert!(dbg_res.cert.steps.is_empty());
    let rel_res = apply_law(
        &mr,
        &interner,
        AlgebraLawId::ReindexFusion,
        &LawConfig::release(),
    )?;
    assert!(!rel_res.cert.steps.is_empty());
    Ok(())
}

#[test]
fn additional_refusal_and_guard_coverage() -> TestResult {
    let mut interner = Interner::new();
    // 1. Identity cert on a non-structural lambda (λx. x + 0): Laws 1 & 10 must not trust the cert alone.
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("cert_id_nontrivial"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, z) = b.emit_const(lb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, add0) = b.emit_prim(lb, PrimOp::Add, &[lp[0], z], f_int(), sp())?;
    b.set_region_results(lb, &[add0])?;
    let (_, add0_lam) = b.emit_lambda(
        root,
        lb,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (r1, v1) = b.emit_prim(root, PrimOp::Reindex, &[ps[0], add0_lam], f_arr_int(), sp())?;
    let (r2, v2) = b.emit_prim(
        root,
        PrimOp::Reindex,
        &[v1, add0_lam, add0_lam],
        f_arr_int(),
        sp(),
    )?;
    let (_, fl) = b.emit_const(root, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let step = emit_bin_lam(&mut b, root, PrimOp::Add, ZirType::Int)?;
    let (_, z0) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, scan) = b.emit_prim(root, PrimOp::PrefixScan, &[v2, fl, step, z0], f_int(), sp())?;
    b.set_region_results(root, &[scan])?;
    let mut m = b.finish();
    let id_c = make_cert(
        &interner,
        ZirCatalogEntry::Identity,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::Identity,
    );
    m.remaps.push(NodeRemapInfo {
        node: r1,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_c.clone()),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m.remaps.push(NodeRemapInfo {
        node: r2,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(id_c),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let res1 = apply_law(
        &m,
        &interner,
        AlgebraLawId::IdentityReindex,
        &LawConfig::release(),
    )?;
    assert_eq!(res1.stats.rewrites_applied, 0);
    let res10 = apply_law(
        &res1.module,
        &interner,
        AlgebraLawId::MapReduceFusion,
        &LawConfig::release(),
    )?;
    assert_eq!(res10.stats.rewrites_applied, 0);

    // 2. Float array/union type checks + negative controls for guards (SeqSort key_fn, LoadParam, Theta, non-const Join3, duplicate MapMake key)
    let mut bg = ModuleBuilder::new();
    let union_f64 = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::F64]));
    let arr_f64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let (fg, rg, pg) = bg.begin_function(
        interner.intern("guard_neg_cases"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_map_int()),
            ParamSpec::new(arr_f64.clone()),
            ParamSpec::new(union_f64.clone()),
        ],
        true,
        sp(),
    )?;
    bg.set_entry(fg);
    let (_, lp_v) = bg.emit_load_param(rg, 0, f_int(), sp())?;
    let (_, _dead_lp) = bg.emit_prim(rg, PrimOp::Add, &[lp_v, pg[0]], f_int(), sp())?;
    // Non-const Join3 flags -> not pure-total -> retained by DeadPruning
    let (_, _dyn_j3) =
        bg.emit_prim(rg, PrimOp::Join3, &[pg[2], pg[2], pg[0]], f_map_int(), sp())?;
    // SeqSort with pure key_fn -> pure-total -> pruned by DeadPruning
    let (_, kf_fl) = bg.emit_const(rg, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let id_k = emit_id_lam(&mut bg, rg)?;
    let (_, _dead_ksort) = bg.emit_prim(
        rg,
        PrimOp::SeqSort,
        &[pg[1], kf_fl, id_k],
        f_arr_int(),
        sp(),
    )?;
    // Duplicate-key MapMake lookup -> refused by LookupThroughFam
    let (_, c1) = bg.emit_const(rg, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, dup_m) = bg.emit_prim(rg, PrimOp::MapMake, &[c1, c1, c1, c1], f_map_int(), sp())?;
    let (_, dup_get) = bg.emit_prim(rg, PrimOp::MapGet, &[dup_m, c1], f_int(), sp())?;
    // Float Array / Union Reindex -> refused by FamReindexFusion
    let (_, f_reidx) = bg.emit_prim(rg, PrimOp::Reindex, &[pg[3], id_k], arr_f64, sp())?;
    let (_, u_reidx) = bg.emit_prim(rg, PrimOp::Reindex, &[pg[4], id_k], union_f64, sp())?;
    let (_, out) = bg.emit_prim(
        rg,
        PrimOp::TupleMake,
        &[dup_get, f_reidx, u_reidx],
        EdgeFact::default(),
        sp(),
    )?;
    bg.set_region_results(rg, &[out])?;
    let mut mg = bg.finish();
    let aff_c = make_cert(
        &interner,
        ZirCatalogEntry::StrictMonotone,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::one(),
        },
    );
    for (nid, node) in mg.nodes.iter_enumerated() {
        if node.kind == zed_zir::NodeKind::Prim(PrimOp::Reindex) {
            mg.remaps.push(NodeRemapInfo {
                node: nid,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(aff_c.clone()),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
    }
    validate_module(&mg)?;
    let rdce = apply_law(
        &mg,
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::release(),
    )?;
    assert!(rdce.stats.rewrites_applied >= 2);
    let rlook = apply_law(
        &mg,
        &interner,
        AlgebraLawId::LookupThroughFam,
        &LawConfig::release(),
    )?;
    assert!(rlook.cert.steps.is_empty());
    let rfam = apply_law(
        &mg,
        &interner,
        AlgebraLawId::FamReindexFusion,
        &LawConfig::release(),
    )?;
    assert!(rfam.cert.steps.is_empty());
    Ok(())
}
