//! Strict `O(n log n)` 1x-vs-8x scaling verification (`zed-benchkit`: CPU work
//! AND allocated heap bytes `<= 9.0x`) for ZIR remap validation, α-invariant
//! BLAKE3 hashing, Perceus RC planning/verification, and binary/text codecs
//! (`R3-02a`).

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    EdgeFact, EmptyLevelPolicy, KeyPath, LineageTransform, ModuleBuilder, OriginDescriptor,
    ParamSpec, RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirType, ZirWitnessDetail, alpha_hash_module, decode_binary, decode_text,
    encode_binary, encode_text, plan_module_rc, validate_module, verify_rc_balance,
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

fn assert_scaling(rep: &ScalingReport) {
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
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(rep.bytes_ratio.is_some());
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

#[test]
fn zir_remap_pipeline_scales_linearly_1x_to_8x() -> TestResult {
    let rep_val = check_scaling(
        "zir_remap_validate_hash_and_rc",
        200,
        3,
        build_chain_module,
        |(m, interner)| {
            assert!(validate_module(m).is_ok());
            let d = alpha_hash_module(m, interner);
            assert!(d.is_ok());
            let plan = plan_module_rc(m);
            assert!(plan.is_ok());
            if let (Ok(digest), Ok(p)) = (d, plan) {
                assert!(verify_rc_balance(m, &p).is_ok());
                black_box((digest, p.regions.len()));
            }
        },
    )?;
    assert_scaling(&rep_val);

    let rep_codec = check_scaling(
        "zir_remap_bin_and_text_codecs",
        150,
        3,
        build_chain_module,
        |(m, interner)| {
            let bin = encode_binary(m, interner);
            assert!(bin.is_ok());
            if let Ok(bytes) = bin {
                let mut i_bin = Interner::new();
                let dec = decode_binary(&bytes, &mut i_bin);
                assert!(dec.is_ok());
                black_box(bytes.len());
            }
            let txt = encode_text(m, interner);
            assert!(txt.is_ok());
            if let Ok(text) = txt {
                let mut i_txt = Interner::new();
                let dec = decode_text(&text, &mut i_txt);
                assert!(dec.is_ok());
                black_box(text.len());
            }
        },
    )?;
    assert_scaling(&rep_codec);
    Ok(())
}
