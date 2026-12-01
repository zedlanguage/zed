//! Regression tests for finalized recursive-SCC per-value digests (`FactAddr`),
//! interning-order-independent remap certificate hashing, and `O(B)` exact-int hashing.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_zir::hash::alpha_hash_cert;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, KeyPath, LineageTransform,
    ModuleBuilder, OriginDescriptor, ParamSpec, PrimOp, RegionId, RegionKind, ReindexEmitSpec,
    RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirError, ZirInjectivityCert, ZirModule, ZirProofGrade, ZirType,
    ZirWitnessDetail, alpha_hash_module, alpha_hash_region, build_zir_lineage, validate_module,
    value_fact_addr,
};

type TestRes = Result<(), Box<dyn Error>>;

struct SelfRecPair {
    module: ZirModule,
    f1_rec_val: ValueId,
    f2_rec_val: ValueId,
    f1_gam_val: ValueId,
    f2_gam_val: ValueId,
    f1_else_br: RegionId,
    f2_else_br: RegionId,
}

fn build_two_self_rec_funcs(
    interner: &mut Interner,
    swap_order: bool,
    rename: bool,
) -> Result<SelfRecPair, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let one_int = std::slice::from_ref(&int_f);
    let n1 = interner.intern(if rename { "alpha_rec1" } else { "f1" });
    let n2 = interner.intern(if rename { "alpha_rec2" } else { "f2" });

    let mut b = ModuleBuilder::new();
    let add_rec = |b: &mut ModuleBuilder,
                   name: zed_intern::SymId,
                   base_const: i64|
     -> Result<(FuncId, ValueId, ValueId, RegionId), ZirError> {
        let (rid, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
        let fid = b.add_function(name, rid, true, sp)?;
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        let (_, cond) = b.emit_prim(rid, PrimOp::Le, &[ps[0], c0], bool_f.clone(), sp)?;
        let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, cb) = b.emit_const(
            br_base,
            ConstVal::Int(Int::from(base_const)),
            int_f.clone(),
            sp,
        )?;
        b.set_region_results(br_base, &[cb])?;

        let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c1) = b.emit_const(br_rec, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, dec) = b.emit_prim(br_rec, PrimOp::Sub, &[ps[0], c1], int_f.clone(), sp)?;
        let (_, rec_out) = b.emit_apply(br_rec, ApplyTarget::Direct(fid), &[dec], one_int, sp)?;
        b.set_region_results(br_rec, &[rec_out[0]])?;

        let (_, gam) = b.emit_gamma(rid, cond, &[], &[br_base, br_rec], one_int, sp)?;
        b.set_region_results(rid, &[gam[0]])?;
        b.attach_keypath(ValueKeyPath::root(
            rec_out[0],
            KeyPath::root(),
            OriginDescriptor::synthetic(),
        ))?;
        Ok((fid, rec_out[0], gam[0], br_rec))
    };

    let ((_, r1, g1, br1), (_, r2, g2, br2)) = if swap_order {
        let second = add_rec(&mut b, n2, 222)?;
        let first = add_rec(&mut b, n1, 111)?;
        (first, second)
    } else {
        let first = add_rec(&mut b, n1, 111)?;
        let second = add_rec(&mut b, n2, 222)?;
        (first, second)
    };
    let module = b.finish();
    validate_module(&module)?;
    Ok(SelfRecPair {
        module,
        f1_rec_val: r1,
        f2_rec_val: r2,
        f1_gam_val: g1,
        f2_gam_val: g2,
        f1_else_br: br1,
        f2_else_br: br2,
    })
}

#[test]
fn recursive_scc_final_pass_distinguishes_value_digests_and_preserves_alpha() -> TestRes {
    let mut i1 = Interner::new();
    let p1 = build_two_self_rec_funcs(&mut i1, false, false)?;

    let mut i2 = Interner::new();
    for k in 0..13 {
        let _ = i2.intern(&format!("shift_{k}"));
    }
    let p2 = build_two_self_rec_funcs(&mut i2, true, true)?;

    // Distinct self-recursive functions f1 (base 111) and f2 (base 222) get distinct FactAddrs.
    let fa_f1_rec_1 = value_fact_addr(&p1.module, p1.f1_rec_val, &i1)?;
    let fa_f2_rec_1 = value_fact_addr(&p1.module, p1.f2_rec_val, &i1)?;
    assert_ne!(fa_f1_rec_1.static_node_addr, fa_f2_rec_1.static_node_addr);

    let lin1 = build_zir_lineage(&p1.module, &i1)?;
    assert_ne!(
        lin1.fact_addr_of(p1.f1_rec_val)
            .ok_or("f1_rec")?
            .static_node_addr,
        lin1.fact_addr_of(p1.f2_rec_val)
            .ok_or("f2_rec")?
            .static_node_addr
    );
    assert_ne!(
        alpha_hash_region(&p1.module, p1.f1_else_br, &i1)?,
        alpha_hash_region(&p1.module, p1.f2_else_br, &i1)?
    );

    // Alpha-equivalent copies (renamed + swapped FuncIds + shifted interner) stay identical.
    assert_eq!(
        alpha_hash_module(&p1.module, &i1)?,
        alpha_hash_module(&p2.module, &i2)?
    );
    assert_eq!(
        fa_f1_rec_1.static_node_addr,
        value_fact_addr(&p2.module, p2.f1_rec_val, &i2)?.static_node_addr
    );
    assert_eq!(
        fa_f2_rec_1.static_node_addr,
        value_fact_addr(&p2.module, p2.f2_rec_val, &i2)?.static_node_addr
    );
    assert_eq!(
        value_fact_addr(&p1.module, p1.f1_gam_val, &i1)?.static_node_addr,
        value_fact_addr(&p2.module, p2.f1_gam_val, &i2)?.static_node_addr
    );
    assert_eq!(
        value_fact_addr(&p1.module, p1.f2_gam_val, &i1)?.static_node_addr,
        value_fact_addr(&p2.module, p2.f2_gam_val, &i2)?.static_node_addr
    );
    assert_eq!(
        alpha_hash_region(&p1.module, p1.f1_else_br, &i1)?,
        alpha_hash_region(&p2.module, p2.f1_else_br, &i2)?
    );
    assert_eq!(
        alpha_hash_region(&p1.module, p1.f2_else_br, &i1)?,
        alpha_hash_region(&p2.module, p2.f2_else_br, &i2)?
    );
    Ok(())
}

fn build_canonical_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    inv: ZirEdgeInvertibility,
    detail: ZirWitnessDetail,
    requires_collision_atom: bool,
    sub_witnesses: Vec<ZirInjectivityCert>,
) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: inv,
        requires_collision_atom,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses,
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn build_remap_with_cert(
    interner: &mut Interner,
    cert: ZirInjectivityCert,
) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let map_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let mut b = ModuleBuilder::new();
    let (fn_rid, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(map_ty.clone()))],
    )?;
    let (lam_rid, lam_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    b.set_region_results(lam_rid, &[lam_p[0]])?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let (_, kf) = b.emit_lambda(fn_rid, lam_rid, 1, 1, &[], EdgeFact::typed(fn_ty), sp)?;
    let may_collide = cert.requires_collision_atom;
    let (_, out) = b.emit_reindex(
        fn_rid,
        ps[0],
        kf,
        None,
        ReindexEmitSpec {
            move_kind: RemapMoveKind::Repack,
            cert,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide,
            keypath: None,
        },
        EdgeFact::typed(map_ty),
        sp,
    )?;
    b.set_region_results(fn_rid, &[out])?;
    let fid = b.add_function(interner.intern("remap_fn"), fn_rid, true, sp)?;
    b.set_entry(fid);
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn remap_hash_is_interning_order_independent_and_uses_canonical_big_ints() -> TestRes {
    let mut i1 = Interner::new();
    let tag1 = i1.intern("ok_tag");
    let field1 = i1.intern("email");

    let mut i2 = Interner::new();
    for k in 0..37 {
        let _ = i2.intern(&format!("unrelated_{k}"));
    }
    let field2 = i2.intern("email");
    let _ = i2.intern("separator_sym");
    let tag2 = i2.intern("ok_tag");
    assert_ne!(tag1.0, tag2.0);
    assert_ne!(field1.0, field2.0);

    let make_composite = |i: &Interner, tag, field| {
        let id_cert = build_canonical_cert(
            i,
            ZirCatalogEntry::Identity,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::Identity,
            false,
            Vec::new(),
        );
        let sub_tag = build_canonical_cert(
            i,
            ZirCatalogEntry::Identity,
            ZirEdgeInvertibility::Injective,
            ZirWitnessDetail::Tagged(tag),
            false,
            vec![id_cert],
        );
        let sub_field = build_canonical_cert(
            i,
            ZirCatalogEntry::VerifiedFacet,
            ZirEdgeInvertibility::FinitelyInvertible,
            ZirWitnessDetail::UniqueField {
                field,
                grade: ZirProofGrade::Axiom,
                transactional: true,
            },
            true,
            Vec::new(),
        );
        build_canonical_cert(
            i,
            ZirCatalogEntry::ComponentProduct,
            ZirEdgeInvertibility::Injective,
            ZirWitnessDetail::ComponentProduct { groups: 2 },
            true,
            vec![sub_tag, sub_field],
        )
    };

    let cert1 = make_composite(&i1, tag1, field1);
    let cert2 = make_composite(&i2, tag2, field2);
    let cert2_digest = cert2.digest;
    assert_eq!(cert1.digest, cert2_digest);
    assert_eq!(alpha_hash_cert(&cert1, &i1), alpha_hash_cert(&cert2, &i2));

    let m1 = build_remap_with_cert(&mut i1, cert1)?;
    let m2 = build_remap_with_cert(&mut i2, cert2)?;
    assert_eq!(alpha_hash_module(&m1, &i1)?, alpha_hash_module(&m2, &i2)?);

    let other_tag = i1.intern("other_tag");
    let cert_diff_tag = make_composite(&i1, other_tag, field1);
    assert_ne!(cert_diff_tag.digest, cert2_digest);
    let m_diff_tag = build_remap_with_cert(&mut i1, cert_diff_tag)?;
    assert_ne!(
        alpha_hash_module(&m1, &i1)?,
        alpha_hash_module(&m_diff_tag, &i1)?
    );

    let other_field = i1.intern("phone");
    assert_ne!(make_composite(&i1, tag1, other_field).digest, cert2_digest);

    // Large arbitrary-precision Ints and Rats hash canonically in O(B) bytes.
    let exp = Int::from(65_536);
    let big_a = Int::from(2).pow_checked(&exp, 131_072)?.add(&Int::from(1));
    let big_b = Int::from(2).pow_checked(&exp, 131_072)?.add(&Int::from(2));
    let affine = |i: &Interner, slope: Int| {
        build_canonical_cert(
            i,
            ZirCatalogEntry::StrictMonotone,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::MonotoneIntAffine {
                slope,
                offset: Int::from(-129),
            },
            false,
            Vec::new(),
        )
    };
    let c_a1 = affine(&i1, big_a.clone());
    let c_a2 = affine(&i2, big_a.clone());
    let c_b = affine(&i1, big_b);
    assert_eq!(c_a1.digest, c_a2.digest);
    assert_ne!(c_a1.digest, c_b.digest);

    let c_rat = build_canonical_cert(
        &i1,
        ZirCatalogEntry::StrictMonotone,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::MonotoneRatAffine {
            slope: Rat::new(big_a, Int::from(3))?,
            offset: Rat::zero(),
        },
        false,
        Vec::new(),
    );
    assert_ne!(c_rat.digest, c_a1.digest);

    let grades = [
        ZirProofGrade::Axiom,
        ZirProofGrade::CheckedExhaustive,
        ZirProofGrade::Proved,
        ZirProofGrade::Bounded,
        ZirProofGrade::Obligated,
        ZirProofGrade::Assumed,
        ZirProofGrade::Unknown,
    ];
    let mut seen = Vec::with_capacity(grades.len());
    for grade in grades {
        let d = alpha_hash_cert(
            &ZirInjectivityCert {
                catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
                entry: ZirCatalogEntry::VerifiedFacet,
                invertibility: ZirEdgeInvertibility::Injective,
                requires_collision_atom: false,
                digest: zed_hash::Digest::ZERO,
                detail: ZirWitnessDetail::VerifiedCall {
                    target_id: 42,
                    grade,
                },
                sub_witnesses: Vec::new(),
            },
            &i1,
        );
        assert!(!seen.contains(&d));
        seen.push(d);
    }
    Ok(())
}
