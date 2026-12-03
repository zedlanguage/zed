#![forbid(unsafe_code)]
//! Strict `O(n log n)` 1x-vs-8x scaling verification (`zed-benchkit`: CPU work
//! AND allocated heap bytes `<= 9.0x`) for ZIR remap validation, α-invariant
//! BLAKE3 hashing (including big-`Int` bit-width scaling `C4-23`), Perceus RC
//! planning/verification, and binary/text codecs (`R3-02a`, `C4-23`).

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_zir::{
    EdgeFact, EmptyLevelPolicy, KeyPath, LineageTransform, ModuleBuilder, OriginDescriptor,
    ParamSpec, RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module, decode_binary,
    decode_text, encode_binary, encode_text, plan_module_rc, validate_module, verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

fn build_chain_module(n: usize) -> (ZirModule, Interner) {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let map_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let Ok((fn_rid, ps)) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(map_ty.clone()))],
    ) else {
        return (ZirModule::new(), interner);
    };
    let mut h = Hasher::new(Domain::Cert);
    h.write_u64(42);
    let digest = h.finish();
    let cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(1),
            offset: Int::from(1),
        },
        sub_witnesses: Vec::new(),
    };
    let span = Span::synthetic();
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };

    let mut cur = ps[0];
    for i in 0..n {
        let Ok((l_rid, l_ps)) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        ) else {
            return (ZirModule::new(), interner);
        };
        let _ = b.set_region_results(l_rid, &[l_ps[0]]);
        let Ok((_, lam)) = b.emit_lambda(
            fn_rid,
            l_rid,
            1,
            1,
            &[],
            EdgeFact::typed(fn_ty.clone()),
            span,
        ) else {
            return (ZirModule::new(), interner);
        };
        let kp = ValueKeyPath::derived(
            ValueId(0),
            cur,
            LineageTransform::Preserve,
            KeyPath::root(),
            OriginDescriptor::with_span(span),
        );
        let step = match i % 3 {
            0 => b.emit_reindex(
                fn_rid,
                cur,
                lam,
                None,
                ReindexEmitSpec {
                    move_kind: RemapMoveKind::Repack,
                    cert: cert.clone(),
                    lineage: LineageTransform::Preserve,
                    empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                    may_collide: false,
                    keypath: Some(kp),
                },
                EdgeFact::typed(map_ty.clone()),
                span,
            ),
            1 => b.emit_group(
                fn_rid,
                cur,
                lam,
                cert.clone(),
                Some(kp),
                EdgeFact::typed(map_ty.clone()),
                span,
            ),
            _ => b.emit_discard(
                fn_rid,
                cur,
                lam,
                false,
                EmptyLevelPolicy::PreserveEmpty,
                Some(kp),
                EdgeFact::typed(map_ty.clone()),
                span,
            ),
        };
        if let Ok((_, next)) = step {
            cur = next;
        }
    }

    let _ = b.set_region_results(fn_rid, &[cur]);
    let fname = interner.intern("chain");
    let _ = b.add_function(fname, fn_rid, true, span);
    (b.finish(), interner)
}

struct BigIntRemapFixture {
    cert: ZirInjectivityCert,
    module: ZirModule,
    interner: Interner,
}

fn make_cert(
    entry: ZirCatalogEntry,
    detail: ZirWitnessDetail,
    sub_witnesses: Vec<ZirInjectivityCert>,
) -> ZirInjectivityCert {
    ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::from_bytes([0u8; 32]),
        detail,
        sub_witnesses,
    }
}

fn build_big_int_remap_fixture(bits: usize) -> BigIntRemapFixture {
    let mut interner = Interner::new();
    let max_bits = u64::try_from(bits.saturating_add(64)).unwrap_or(u64::MAX);
    let exp = Int::from(i64::try_from(bits).unwrap_or(i64::MAX));
    let base = Int::from(2)
        .pow_checked(&exp, max_bits)
        .unwrap_or_else(|_| Int::from(1));
    let slope = base.add(&Int::from(7));
    let offset = Int::zero().sub(&base.add(&Int::from(19)));
    let modulus = base.add(&Int::from(101));
    let stride = base.add(&Int::from(13));
    let divisor = base.add(&Int::from(29));
    let rat_slope = Rat::new(base.add(&Int::from(3)), Int::from(5)).unwrap_or_else(|_| Rat::zero());
    let rat_offset = Rat::new(offset.clone(), Int::from(7)).unwrap_or_else(|_| Rat::zero());

    let subs = vec![
        make_cert(
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneIntAffine {
                slope,
                offset: offset.clone(),
            },
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneRatAffine {
                slope: rat_slope,
                offset: rat_offset,
            },
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::ContiguousMod,
            ZirWitnessDetail::ContiguousMod { modulus },
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::EuclideanPackUnpack,
            ZirWitnessDetail::EuclideanStride {
                stride: stride.clone(),
            },
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::EuclideanPackUnpack,
            ZirWitnessDetail::EuclideanUnpack { divisor },
            Vec::new(),
        ),
        ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::BitSwizzleAffine,
            invertibility: ZirEdgeInvertibility::Injective,
            requires_collision_atom: false,
            digest: Digest::from_bytes([0u8; 32]),
            detail: ZirWitnessDetail::BitSwizzle {
                width_bits: 4,
                basis_masks: vec![1, 2, 4, 8],
                inverse_masks: vec![1, 2, 4, 8],
                outer_affine: Some((stride, offset)),
            },
            sub_witnesses: Vec::new(),
        },
    ];

    let mut cert = make_cert(
        ZirCatalogEntry::ComponentProduct,
        ZirWitnessDetail::ComponentProduct { groups: 6 },
        subs,
    );
    cert.digest = alpha_hash_cert(&cert, &interner);

    let mut b = ModuleBuilder::new();
    let map_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let span = Span::synthetic();
    if let Ok((fn_rid, ps)) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(map_ty.clone()))],
    ) && let Ok((l_rid, l_ps)) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    ) {
        let _ = b.set_region_results(l_rid, &[l_ps[0]]);
        if let Ok((_, lam)) = b.emit_lambda(fn_rid, l_rid, 1, 1, &[], EdgeFact::typed(fn_ty), span)
            && let Ok((_, out)) = b.emit_reindex(
                fn_rid,
                ps[0],
                lam,
                None,
                ReindexEmitSpec {
                    move_kind: RemapMoveKind::Repack,
                    cert: cert.clone(),
                    lineage: LineageTransform::Preserve,
                    empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                    may_collide: false,
                    keypath: None,
                },
                EdgeFact::typed(map_ty),
                span,
            )
        {
            let _ = b.set_region_results(fn_rid, &[out]);
            let fname = interner.intern("big_int_remap");
            let _ = b.add_function(fname, fn_rid, true, span);
        }
    }

    BigIntRemapFixture {
        cert,
        module: b.finish(),
        interner,
    }
}

fn assert_scaling(rep: &ScalingReport) -> TestResult {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn zir_remap_pipeline_scales_linearly_1x_to_8x() -> TestResult {
    let rep_val = check_scaling(
        "zir_remap_validate_hash_and_rc",
        200,
        3,
        build_chain_module,
        |(m, interner)| {
            let v = validate_module(m);
            let d = alpha_hash_module(m, interner);
            let plan = plan_module_rc(m);
            let bal = plan.as_ref().map(|p| verify_rc_balance(m, p));
            assert!(v.is_ok() && d.is_ok() && plan.is_ok());
            assert!(bal.is_ok_and(|r| r.is_ok()));
            black_box((d, plan))
        },
    )?;
    assert_scaling(&rep_val)?;

    let rep_codec = check_scaling(
        "zir_remap_bin_and_text_codecs",
        150,
        3,
        build_chain_module,
        |(m, interner)| {
            let bin = encode_binary(m, interner);
            let dec_bin = match &bin {
                Ok(bytes) => {
                    let mut i_bin = Interner::new();
                    Some(decode_binary(bytes, &mut i_bin))
                }
                Err(_) => None,
            };
            let txt = encode_text(m, interner);
            let dec_txt = match &txt {
                Ok(text) => {
                    let mut i_txt = Interner::new();
                    Some(decode_text(text, &mut i_txt))
                }
                Err(_) => None,
            };
            assert!(bin.is_ok() && txt.is_ok());
            assert!(dec_bin.as_ref().is_some_and(Result::is_ok));
            assert!(dec_txt.as_ref().is_some_and(Result::is_ok));
            black_box((bin, dec_bin, txt, dec_txt))
        },
    )?;
    assert_scaling(&rep_codec)?;
    Ok(())
}

#[test]
fn zir_remap_hash_big_int_bitwidth_scales_linearly_1x_to_8x() -> TestResult {
    let rep_cert = check_scaling(
        "c4_23_remap_hash_big_int_cert_8k_to_64k_bits",
        8_192,
        3,
        build_big_int_remap_fixture,
        |fx| {
            let mut digests = Vec::with_capacity(16);
            for _ in 0..16 {
                digests.push(alpha_hash_cert(&fx.cert, &fx.interner));
            }
            assert!(digests.iter().all(|&d| d == fx.cert.digest));
            black_box(digests)
        },
    )?;
    assert_scaling(&rep_cert)?;

    let rep_mod = check_scaling(
        "c4_23_remap_hash_big_int_module_8k_to_64k_bits",
        8_192,
        3,
        build_big_int_remap_fixture,
        |fx| {
            assert_eq!(fx.module.funcs.len(), 1);
            assert_eq!(fx.module.remaps.len(), 1);
            let mut digests = Vec::with_capacity(16);
            for _ in 0..16 {
                let res = alpha_hash_module(&fx.module, &fx.interner);
                assert!(res.is_ok());
                digests.push(res);
            }
            black_box(digests)
        },
    )?;
    assert_scaling(&rep_mod)?;
    Ok(())
}

#[test]
fn zir_remap_scaling_negative_control_rejects_quadratic_work() -> TestResult {
    let res = check_scaling(
        "c4_23_negative_control_quadratic_limb_work",
        256,
        2,
        |n| vec![0xA5u64; n],
        |limbs| {
            let mut acc = 0u64;
            for i in 0..limbs.len() {
                for j in 0..limbs.len() {
                    acc = acc.wrapping_add(limbs[i].wrapping_mul(limbs[j]));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail WorkLimitExceeded, got {res:?}"
    );
    Ok(())
}
