#![forbid(unsafe_code)]
//! Deep integration coverage suite (part C) closing the final per-file `llvm-cov`
//! branches across `fuse_check.rs`, `guards*`, `analyze*`, `roles*`, `inliner`,
//! `compact`, `prune`, `replay*`, `audit`, and `audit_hash`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    BuilderKind, FuseCheckContext, FuseCheckError, FusionCert, RewriteStep, StepJustification,
    VerifyCert, verify_fusion_cert, verify_fusion_step, verify_fusion_trace,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform, ModuleBuilder,
    NodeId, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp, RegionId, RegionKind,
    RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail,
    alpha_hash_cert, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_arr(elem: ZirType) -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(elem)))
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
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: inv,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn step_for(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    builder: BuilderKind,
    mut prods: Vec<u32>,
    mut cons: Vec<u32>,
    fused: u32,
) -> Result<RewriteStep, Box<dyn Error>> {
    prods.sort_unstable();
    cons.sort_unstable();
    let mut matched = prods.clone();
    matched.extend_from_slice(&cons);
    matched.sort_unstable();
    Ok(RewriteStep {
        before: alpha_hash_module(before, interner)?,
        after: alpha_hash_module(after, interner)?,
        matched,
        justification: StepJustification::Fusion(FusionCert {
            builder,
            producers: prods,
            consumers: cons,
            fused,
        }),
    })
}

fn emit_map(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    use_idx: bool,
    filter: bool,
    with_return_empty: bool,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    if with_return_empty {
        let _ = b.emit_return(eb, &[init], sp())?;
    }
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let y = if use_idx {
        b.emit_prim(tb, PrimOp::Add, &[x, tp[0]], f_int(), sp())?.1
    } else {
        x
    };
    let next_acc = if filter {
        let (_, pr) = b.emit_prim(tb, PrimOp::Gt, &[y, z], f_bool(), sp())?;
        let (sb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(sb, &[tp[1]])?;
        let (kb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, pu) = b.emit_prim(
            kb,
            PrimOp::ArrayPush,
            &[tp[1], y],
            f_arr(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(kb, &[pu])?;
        b.emit_gamma(tb, pr, &[], &[sb, kb], &[f_arr(ZirType::Int)], sp())?
            .1[0]
    } else {
        b.emit_prim(
            tb,
            PrimOp::ArrayPush,
            &[tp[1], y],
            f_arr(ZirType::Int),
            sp(),
        )?
        .1
    };
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, next_acc])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr(ZirType::Int)], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr(ZirType::Int)], sp())?;
    Ok((gn, gouts[0]))
}

#[test]
fn covers_cert_trace_errors_pure_body_prims_captures_and_relaxed_scan() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let boom = interner.intern("boom");
    let strict = FuseCheckContext::strict();
    let relaxed = FuseCheckContext::relaxed();

    // 1. `verify_fusion_cert` & `verify_fusion_trace` error paths (invalid cert, invalid ZIR, bad RC, bad trace after hash)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        b.set_region_results(rid, &[ps[0]])?;
        let good_m = b.finish();
        let gh = alpha_hash_module(&good_m, &interner)?;

        let mut bad_zir = good_m.clone();
        bad_zir.entry = Some(zed_zir::FuncId(9));

        // Bad RC module (uncaptured lambda ref)
        let mut rb = ModuleBuilder::new();
        let (rfid, rrid, rps) =
            rb.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        rb.set_entry(rfid);
        let (lr, lp) = rb.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, le) = rb.emit_prim(lr, PrimOp::ArrayLen, &[rps[0]], f_int(), sp())?;
        let (_, la) = rb.emit_prim(lr, PrimOp::Add, &[lp[0], le], f_int(), sp())?;
        rb.set_region_results(lr, &[la])?;
        let _ = rb.emit_lambda(
            rrid,
            lr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, rz) = rb.emit_const(rrid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        rb.set_region_results(rrid, &[rz])?;
        let bad_rc = rb.finish();
        let rch = alpha_hash_module(&bad_rc, &interner)?;

        let bad_cert = VerifyCert {
            initial: gh,
            final_addr: Digest::from_bytes([0x11; 32]),
            steps: Vec::new(),
        };
        let empty_good = VerifyCert {
            initial: gh,
            final_addr: gh,
            steps: Vec::new(),
        };
        let empty_rc = VerifyCert {
            initial: rch,
            final_addr: rch,
            steps: Vec::new(),
        };

        assert!(matches!(
            verify_fusion_cert(&good_m, &good_m, &bad_cert, &interner, &strict),
            Err(FuseCheckError::InvalidCert(_))
        ));
        assert!(matches!(
            verify_fusion_cert(&bad_zir, &good_m, &empty_good, &interner, &strict),
            Err(FuseCheckError::InvalidZir(_))
        ));
        assert!(matches!(
            verify_fusion_cert(&good_m, &bad_zir, &empty_good, &interner, &strict),
            Err(FuseCheckError::InvalidZir(_))
        ));
        assert!(matches!(
            verify_fusion_cert(&bad_rc, &bad_rc, &empty_rc, &interner, &strict),
            Err(FuseCheckError::RcImbalance { after: false, .. })
        ));
        assert!(matches!(
            verify_fusion_trace(&good_m, &[], &bad_cert, &interner, &strict),
            Err(FuseCheckError::InvalidCert(_))
        ));
        assert!(matches!(
            verify_fusion_trace(&bad_zir, &[], &empty_good, &interner, &strict),
            Err(FuseCheckError::InvalidZir(_))
        ));
        assert!(matches!(
            verify_fusion_trace(&bad_rc, &[], &empty_rc, &interner, &strict),
            Err(FuseCheckError::RcImbalance { after: false, .. })
        ));

        // 1-step trace with invalid next_state and wrong next_state hash
        let st_dummy = RewriteStep {
            before: gh,
            after: rch,
            matched: vec![0, 1],
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Merger,
                producers: vec![0],
                consumers: vec![1],
                fused: 0,
            }),
        };
        let one_cert = VerifyCert {
            initial: gh,
            final_addr: rch,
            steps: vec![st_dummy],
        };
        assert!(matches!(
            verify_fusion_trace(&good_m, &[&bad_zir], &one_cert, &interner, &strict),
            Err(FuseCheckError::InvalidZir(_))
        ));
        assert!(matches!(
            verify_fusion_trace(&good_m, &[&good_m], &one_cert, &interner, &strict),
            Err(FuseCheckError::NodeOutOfBounds { .. } | FuseCheckError::AfterHashMismatch)
        ));
    }

    // 2. Pure Map body with `Reindex`, `Join3`, `SeqSort` (with key lambda), `Return` in `empty_br`,
    //    lambda with capture passed to `HighReindex`, dead `ValueKeyPath`, and orphaned `Lambda`!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr(ZirType::Int)),
                ParamSpec::new(f_int()),
                ParamSpec::new(f_map_int()),
                ParamSpec::new(f_arr(ZirType::Int)),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let _ = b.emit_return(eb, &[init], sp())?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        // Inner pure Reindex, Join3 (flags=0), and SeqSort (with key lambda)
        let (ikr, ikp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(ikr, &[ikp[0]])?;
        let (_, iklam) = b.emit_lambda(
            tb,
            ikr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (in_rn, in_re) =
            b.emit_prim(tb, PrimOp::Reindex, &[ps[2], iklam], f_map_int(), sp())?;
        let (_, jf) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, j3) = b.emit_prim(tb, PrimOp::Join3, &[in_re, ps[2], jf], f_map_int(), sp())?;
        let (_, jlen) = b.emit_prim(tb, PrimOp::MapLen, &[j3], f_int(), sp())?;
        let (skr, skp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(skr, &[skp[0]])?;
        let (_, sklam) = b.emit_lambda(
            tb,
            skr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, s_dir) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, sorted) = b.emit_prim(
            tb,
            PrimOp::SeqSort,
            &[ps[3], s_dir, sklam],
            f_arr(ZirType::Int),
            sp(),
        )?;
        let (_, sval) = b.emit_prim(
            tb,
            PrimOp::SeqOrderedValues,
            &[sorted],
            f_arr(ZirType::Int),
            sp(),
        )?;
        let (_, slen) = b.emit_prim(tb, PrimOp::ArrayLen, &[sval], f_int(), sp())?;
        let (_, y0) = b.emit_prim(tb, PrimOp::Add, &[x, jlen], f_int(), sp())?;
        let (_, y) = b.emit_prim(tb, PrimOp::Add, &[y0, slen], f_int(), sp())?;
        let (_, pu) = b.emit_prim(
            tb,
            PrimOp::ArrayPush,
            &[tp[1], y],
            f_arr(ZirType::Int),
            sp(),
        )?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, pu])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr(ZirType::Int)], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (p1, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr(ZirType::Int)], sp())?;

        // Capturing lambda (captures `ps[1]`) passed to HighReindex consumer with Map output + Injective cert!
        let (kr, kp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, kadd) = b.emit_prim(kr, PrimOp::Add, &[kp[0], kp[1]], f_int(), sp())?;
        b.set_region_results(kr, &[kadd])?;
        let (_, klam) = b.emit_lambda(
            rid,
            kr,
            1,
            1,
            &[ps[1]],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (rn, r_out) = b.emit_prim(rid, PrimOp::Reindex, &[mid[0], klam], f_map_int(), sp())?;
        let (_, dk) = b.emit_prim(rid, PrimOp::Add, &[ps[1], ps[1]], f_int(), sp())?;
        b.set_region_results(rid, &[r_out, dk])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: in_rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::Identity,
                ZirEdgeInvertibility::Bijective,
                ZirWitnessDetail::Identity,
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::StrictMonotone,
                ZirEdgeInvertibility::Injective,
                ZirWitnessDetail::MonotoneIntAffine {
                    slope: Int::one(),
                    offset: Int::zero(),
                },
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        // Dead ValueKeyPath on consumer output `r_out` (dropped cleanly during compaction!)
        m.keypaths.push(ValueKeyPath::derived(
            r_out,
            ps[0],
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::DynamicKey(ps[1])]),
            OriginDescriptor::synthetic(),
        ));
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Appender,
            vec![p1.0],
            vec![rn.0],
            0,
        )?;
        let res = verify_fusion_step(&m, &m, &st, &interner, &strict);
        assert!(
            matches!(
                res,
                Err(FuseCheckError::InvalidFusedNode { .. } | FuseCheckError::ReplayMismatch { .. })
            ),
            "got {res:?}"
        );
    }

    // 3. `PrefixScan` with `ArrayConcat`, `F64` under `relaxed()`, non-Int flags (`Bool`),
    //    `Reindex` on `Map` source (`src_has_int_keys == false`), `Const(Atom)` + `Union([Int, Atom])`
    {
        // PrefixScan ArrayConcat on Array<Array<Int>> + F64 relaxed
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr(ZirType::F64)),
                ParamSpec::new(f_arr(ZirType::Array(Box::new(ZirType::Int)))),
                ParamSpec::new(f_map_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(kr, &[kp[0]])?;
        let (_, klam) = b.emit_lambda(
            rid,
            kr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (rf, re_f) = b.emit_prim(
            rid,
            PrimOp::Reindex,
            &[ps[0], klam],
            f_arr(ZirType::F64),
            sp(),
        )?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from((1 << 2) | 16)), f_int(), sp())?;
        let (srf, sfp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_f64()), ParamSpec::new(f_f64())],
        )?;
        let (_, sfa) = b.emit_prim(srf, PrimOp::Add, &[sfp[0], sfp[1]], f_f64(), sp())?;
        b.set_region_results(srf, &[sfa])?;
        let (_, sflam) = b.emit_lambda(
            rid,
            srf,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::F64, ZirType::F64],
                results: vec![ZirType::F64],
            }),
            sp(),
        )?;
        let (_, zf) = b.emit_const(rid, ConstVal::F64(CanonF64::new(-0.0)), f_f64(), sp())?;
        let (sn_f, scan_f) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[re_f, fl, sflam, zf],
            f_arr(ZirType::F64),
            sp(),
        )?;
        // ArrayConcat PrefixScan
        let (ra, re_a) = b.emit_prim(
            rid,
            PrimOp::Reindex,
            &[ps[1], klam],
            f_arr(ZirType::Array(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (sra, sap) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(f_arr(ZirType::Int)),
                ParamSpec::new(f_arr(ZirType::Int)),
            ],
        )?;
        let (_, sac) = b.emit_prim(
            sra,
            PrimOp::ArrayConcat,
            &[sap[0], sap[1]],
            f_arr(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(sra, &[sac])?;
        let (_, salam) = b.emit_lambda(
            rid,
            sra,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![
                    ZirType::Array(Box::new(ZirType::Int)),
                    ZirType::Array(Box::new(ZirType::Int)),
                ],
                results: vec![ZirType::Array(Box::new(ZirType::Int))],
            }),
            sp(),
        )?;
        let (_, ea) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
        let (sn_a, scan_a) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[re_a, fl, salam, ea],
            f_arr(ZirType::Array(Box::new(ZirType::Int))),
            sp(),
        )?;
        // Bool-flags PrefixScan (`const_i64_val` non-Int const!) + Map Reindex (`src_has_int_keys == false`)
        let (_, bf) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
        let (sn_b, scan_b) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[ps[0], bf, sflam, zf],
            f_arr(ZirType::F64),
            sp(),
        )?;
        let (rm, re_m) = b.emit_prim(rid, PrimOp::Reindex, &[ps[2], klam], f_map_int(), sp())?;
        let (rm2, re_m2) = b.emit_prim(rid, PrimOp::Reindex, &[re_m, klam], f_map_int(), sp())?;
        b.set_region_results(rid, &[scan_f, scan_a, scan_b, re_m2])?;
        let mut m = b.finish();
        for rn in [rf, ra, rm, rm2] {
            m.remaps.push(NodeRemapInfo {
                node: rn,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(make_cert(
                    &interner,
                    ZirCatalogEntry::Identity,
                    ZirEdgeInvertibility::Bijective,
                    ZirWitnessDetail::Identity,
                )),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        // F64 PrefixScan under relaxed -> accepted by guard (reaches InvalidFusedNode)
        let st_f = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![rf.0],
            vec![sn_f.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st_f, &interner, &relaxed),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
        // ArrayConcat PrefixScan under strict -> accepted by guard (reaches InvalidFusedNode)
        let st_a = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![ra.0],
            vec![sn_a.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st_a, &interner, &strict),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
        // Bool-flags PrefixScan -> UnsoundPrefixScan
        let st_b = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![rf.0],
            vec![sn_b.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st_b, &interner, &strict),
            Err(FuseCheckError::UnsoundPrefixScan { .. })
        ));
        // Map Reindex -> Map Reindex (exercises `src_has_int_keys == false` and Map HighReindex consumer)
        let st_m = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Appender,
            vec![rm.0],
            vec![rm2.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st_m, &interner, &strict),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
        // Atom const & Union type_admits_atom in PrefixScan init -> UnsoundPrefixScan
        let mut b2 = ModuleBuilder::new();
        let (fid2, rid2, ps2) =
            b2.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b2.set_entry(fid2);
        let (p2, mid2) = emit_map(&mut b2, rid2, ps2[0], false, false, false)?;
        let (_, fl2) = b2.emit_const(rid2, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let (sr2, sp2) = b2.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, sa2) = b2.emit_prim(sr2, PrimOp::Add, &[sp2[0], sp2[1]], f_int(), sp())?;
        b2.set_region_results(sr2, &[sa2])?;
        let (_, sl2) = b2.emit_lambda(
            rid2,
            sr2,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, ac) = b2.emit_const(
            rid2,
            ConstVal::Atom(boom),
            EdgeFact::typed(ZirType::Union(vec![
                ZirType::Int,
                ZirType::Atom(Some(boom)),
            ])),
            sp(),
        )?;
        let (sn2, sc2) = b2.emit_prim(
            rid2,
            PrimOp::PrefixScan,
            &[mid2, fl2, sl2, ac],
            f_arr(ZirType::Int),
            sp(),
        )?;
        b2.set_region_results(rid2, &[sc2])?;
        let m2 = b2.finish();
        let st2 = step_for(
            &m2,
            &m2,
            &interner,
            BuilderKind::Merger,
            vec![p2.0],
            vec![sn2.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m2, &m2, &st2, &interner, &strict),
            Err(FuseCheckError::UnsoundPrefixScan { .. })
        ));
    }
    Ok(())
}
