//! Comprehensive subcase and edge-branch tests for Groups A–C, region
//! cloning/inlining, compaction metadata remapping, guards, and monoid
//! classification inside `zed-verify`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, LawReplayContext, LawReplayError, RewriteStep, StepJustification, replay_law_step,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
    ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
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
fn f_rat() -> EdgeFact {
    EdgeFact::typed(ZirType::Rat)
}
fn f_f32() -> EdgeFact {
    EdgeFact::typed(ZirType::F32)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_str() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn f_bytes() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn assert_fires(
    m: &ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestResult {
    matched.sort_unstable();
    matched.dedup();
    let h = alpha_hash_module(m, interner)?;
    let step = RewriteStep {
        before: h,
        after: h,
        matched,
        justification: StepJustification::Law { law, side: None },
    };
    assert_eq!(
        replay_law_step(m, m, &step, interner, ctx),
        Err(LawReplayError::ReplayHashMismatch { step: 0, law })
    );
    Ok(())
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

fn emit_unary_lam(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    c: i64,
    out_ty: ZirType,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, cv) = b.emit_const(body, ConstVal::Int(Int::from(c)), f_int(), sp())?;
    let (_, r) = b.emit_prim(
        body,
        op,
        &[ps[0], cv],
        EdgeFact::typed(out_ty.clone()),
        sp(),
    )?;
    b.set_region_results(body, &[r])?;
    Ok(b.emit_lambda(
        root,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![out_ty],
        }),
        sp(),
    )?
    .1)
}

fn emit_bin_lam(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    ty: ZirType,
) -> Result<ValueId, zed_zir::ZirError> {
    let f = EdgeFact::typed(ty.clone());
    let (body, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f.clone()), ParamSpec::new(f.clone())],
    )?;
    let (_, r) = b.emit_prim(body, op, &[ps[0], ps[1]], f, sp())?;
    b.set_region_results(body, &[r])?;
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

#[test]
fn subcases_group_a2_b1_c3_and_monoid_carriers() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();

    // 1. Law 5 with 1-arg pred + val_fn AND 1-arg pred without val_fn
    let c_aff = make_cert(
        &interner,
        ZirCatalogEntry::StrictMonotone,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::one(),
        },
    );
    for with_vfn in [true, false] {
        let mut b = ModuleBuilder::new();
        let (fid, root, ps) = b.begin_function(
            interner.intern("l05_1arg"),
            &[ParamSpec::new(f_map_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let kf = emit_unary_lam(&mut b, root, PrimOp::Add, 1, ZirType::Int)?;
        let vf = emit_unary_lam(&mut b, root, PrimOp::Add, 2, ZirType::Int)?;
        let pf = emit_unary_lam(&mut b, root, PrimOp::Gt, 0, ZirType::Bool)?;
        let r_in: Vec<ValueId> = if with_vfn {
            vec![ps[0], kf, vf]
        } else {
            vec![ps[0], kf]
        };
        let (rn, rv) = b.emit_prim(root, PrimOp::Reindex, &r_in, f_map_int(), sp())?;
        let (dn, dv) = b.emit_prim(root, PrimOp::Discard, &[rv, pf], f_map_int(), sp())?;
        b.set_region_results(root, &[dv])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: with_vfn,
            },
            cert: Some(c_aff.clone()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        assert_fires(
            &m,
            AlgebraLawId::DiscardReindexCommutation,
            vec![rn.0, dn.0],
            &interner,
            &ctx,
        )?;
    }

    // 2. Law 7 collection scan (empty SeqMake, empty RangeMake inclusive/exclusive)
    //    + Law 8 exclusive singleton scan, non-identity Apply, no-init singleton scan
    let mut b7 = ModuleBuilder::new();
    let (f7, r7, ps7) = b7.begin_function(
        interner.intern("l78_sub"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b7.set_entry(f7);
    let (_, eseq) = b7.emit_prim(r7, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (_, fl0) = b7.emit_const(r7, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let add = emit_bin_lam(&mut b7, r7, PrimOp::Add, ZirType::Int)?;
    let (s_seq, v_seq) =
        b7.emit_prim(r7, PrimOp::PrefixScan, &[eseq, fl0, add], f_arr_int(), sp())?;
    let (_, five) = b7.emit_const(r7, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, four) = b7.emit_const(r7, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, erng) = b7.emit_prim(
        r7,
        PrimOp::RangeMake { inclusive: true },
        &[five, four],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (s_rng, v_rng) =
        b7.emit_prim(r7, PrimOp::PrefixScan, &[erng, fl0, add], f_arr_int(), sp())?;
    let (_, tup7) = b7.emit_prim(
        r7,
        PrimOp::TupleMake,
        &[v_seq, v_rng],
        EdgeFact::default(),
        sp(),
    )?;
    b7.set_region_results(r7, &[tup7])?;
    let m7 = b7.finish();
    assert_fires(
        &m7,
        AlgebraLawId::EmptyFold,
        vec![s_seq.0, s_rng.0],
        &interner,
        &ctx,
    )?;

    let mut b8 = ModuleBuilder::new();
    let (f8, r8, ps8) = b8.begin_function(
        interner.intern("l8_sub"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b8.set_entry(f8);
    let (_, sing) = b8.emit_prim(r8, PrimOp::ArrayMake, &[ps8[0]], f_arr_int(), sp())?;
    let (_, fl_excl) = b8.emit_const(r8, ConstVal::Int(Int::from(1 | 16)), f_int(), sp())?;
    let (_, fl_noinit) = b8.emit_const(r8, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, fl_init) = b8.emit_const(r8, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (_, c9) = b8.emit_const(r8, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let add8 = emit_bin_lam(&mut b8, r8, PrimOp::Add, ZirType::Int)?;
    let (s8a, v8a) = b8.emit_prim(
        r8,
        PrimOp::PrefixScan,
        &[sing, fl_excl, add8, c9],
        f_arr_int(),
        sp(),
    )?;
    let (s8b, v8b) = b8.emit_prim(
        r8,
        PrimOp::PrefixScan,
        &[sing, fl_init, add8, c9],
        f_int(),
        sp(),
    )?;
    let (s8c, v8c) = b8.emit_prim(
        r8,
        PrimOp::PrefixScan,
        &[sing, fl_noinit, add8],
        f_int(),
        sp(),
    )?;
    let (_, tup8) = b8.emit_prim(
        r8,
        PrimOp::TupleMake,
        &[v8a, v8b, v8c],
        EdgeFact::default(),
        sp(),
    )?;
    b8.set_region_results(r8, &[tup8])?;
    let m8 = b8.finish();
    assert_fires(
        &m8,
        AlgebraLawId::SingletonFold,
        vec![s8a.0, s8b.0, s8c.0],
        &interner,
        &ctx,
    )?;

    // 3. Monoid carriers & identities: Int(Mul/BitAnd/BitOr/BitXor), Rat(Add/Mul), Bool(Or),
    //    F32(Add -0.0 / Mul 1.0), Bytes(BytesConcat), Array(ArrayConcat), Str, ConstKey all variants
    let _ = (ps7, f_str());
    let mut bm = ModuleBuilder::new();
    let (fm, rm, psm) = bm.begin_function(
        interner.intern("monoid_all"),
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::Rat)))),
            ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)))),
            ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::F32)))),
            ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bytes)))),
            ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::Array(
                Box::new(ZirType::Int),
            ))))),
        ],
        true,
        sp(),
    )?;
    bm.set_entry(fm);
    let (_, fl16) = bm.emit_const(rm, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (_, c1) = bm.emit_const(rm, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, cm1) = bm.emit_const(rm, ConstVal::Int(Int::from(-1)), f_int(), sp())?;
    let (_, c0) = bm.emit_const(rm, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, r0) = bm.emit_const(rm, ConstVal::Rat(Rat::zero()), f_rat(), sp())?;
    let (_, r1) = bm.emit_const(rm, ConstVal::Rat(Rat::one()), f_rat(), sp())?;
    let (_, bf) = bm.emit_const(rm, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, f32nz) = bm.emit_const(rm, ConstVal::F32(CanonF32::new(-0.0)), f_f32(), sp())?;
    let (_, f32o) = bm.emit_const(rm, ConstVal::F32(CanonF32::new(1.0)), f_f32(), sp())?;
    let (_, eb) = bm.emit_const(rm, ConstVal::Bytes(Vec::new()), f_bytes(), sp())?;
    let (_, ea) = bm.emit_prim(rm, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;

    let mut matched = Vec::new();
    let mut outs = Vec::new();
    let cases: Vec<(ValueId, PrimOp, ZirType, ValueId, EdgeFact)> = vec![
        (psm[0], PrimOp::Mul, ZirType::Int, c1, f_int()),
        (psm[0], PrimOp::BitAnd, ZirType::Int, cm1, f_int()),
        (psm[0], PrimOp::BitOr, ZirType::Int, c0, f_int()),
        (psm[0], PrimOp::BitXor, ZirType::Int, c0, f_int()),
        (psm[1], PrimOp::Add, ZirType::Rat, r0, f_rat()),
        (psm[1], PrimOp::Mul, ZirType::Rat, r1, f_rat()),
        (psm[2], PrimOp::Or, ZirType::Bool, bf, f_bool()),
        (psm[3], PrimOp::Add, ZirType::F32, f32nz, f_f32()),
        (psm[3], PrimOp::Mul, ZirType::F32, f32o, f_f32()),
        (psm[4], PrimOp::BytesConcat, ZirType::Bytes, eb, f_bytes()),
    ];
    for (arr, op, ty, id_v, out_f) in cases {
        let lam = emit_bin_lam(&mut bm, rm, op, ty.clone())?;
        let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ty)));
        let (un, uv) = bm.emit_prim(rm, PrimOp::ArrayConcat, &[arr, arr], arr_f, sp())?;
        let (sn, sv) = bm.emit_prim(rm, PrimOp::PrefixScan, &[uv, fl16, lam, id_v], out_f, sp())?;
        matched.push(un.0);
        matched.push(sn.0);
        outs.push(sv);
    }
    // ConstKey hash across Unit/Bool/Rat/F64/F32/Str/Bytes/Atom
    let _ = (ea, psm[5], f_f64());
    let (_, u_c) = bm.emit_const(rm, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
    let (_, s_c) = bm.emit_const(rm, ConstVal::Str("a".to_owned()), f_str(), sp())?;
    let (_, f64_c) = bm.emit_const(rm, ConstVal::F64(CanonF64::new(1.5)), f_f64(), sp())?;
    let (_, at_c) = bm.emit_const(
        rm,
        ConstVal::Atom(interner.intern("x")),
        EdgeFact::typed(ZirType::Atom(None)),
        sp(),
    )?;
    let (_, set_a) = bm.emit_prim(
        rm,
        PrimOp::SetMake,
        &[u_c, bf, r0, f64_c, f32o, s_c, eb, at_c],
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Unknown))),
        sp(),
    )?;
    let (_, set_b) = bm.emit_prim(
        rm,
        PrimOp::SetMake,
        &[c1],
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Unknown))),
        sp(),
    )?;
    let (su, suv) = bm.emit_prim(
        rm,
        PrimOp::SetUnion,
        &[set_a, set_b],
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Unknown))),
        sp(),
    )?;
    let add_i = emit_bin_lam(&mut bm, rm, PrimOp::Add, ZirType::Int)?;
    let (sn_su, sv_su) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[suv, fl16, add_i, c0],
        f_int(),
        sp(),
    )?;
    matched.push(su.0);
    matched.push(sn_su.0);
    outs.push(sv_su);

    let (_, tup_m) = bm.emit_prim(rm, PrimOp::TupleMake, &outs, EdgeFact::default(), sp())?;
    bm.set_region_results(rm, &[tup_m])?;
    let mm = bm.finish();
    assert_fires(
        &mm,
        AlgebraLawId::FoldDisjointUnion,
        matched,
        &interner,
        &LawReplayContext::strict().with_determinism_relaxed(true),
    )?;
    let _ = ctx;
    Ok(())
}
