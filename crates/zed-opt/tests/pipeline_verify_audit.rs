#![forbid(unsafe_code)]
//! End-to-end `zed-opt -> zed-verify::verify_combined_cert` pipeline audit
//! (`R3-03b2/mutation-audit`):
//! 1. Real `optimize_laws`, `fuse_module` (ALL 5 `BuilderKind`s: `Appender`,
//!    `Merger`, `DictMerger`, `GroupMerger`, `VecMerger` + horizontal + Entry-10
//!    GF(2) XOR swizzle), and `optimize_module` (combined `Law + Fusion`) all
//!    round-trip through `encode_verify_cert`/`decode_verify_cert` and pass
//!    `verify_combined_cert` with `Grade::Proved`.
//! 2. Adversarial mutations on REAL optimizer-emitted certificates produce
//!    `0` false accepts.
//! 3. Verifies both newly aligned `zed-opt/src/fuse/` TCB guards:
//!    - Horizontal stale `AliasClass::Unique` downgrade on shared containers.
//!    - Outer-defined failure-atom lambda rejection inside `Discard`/`SeqSort`
//!      (direct and nested) within fused loop bodies, plus clean non-failing
//!      outer-lambda positive controls.

use std::error::Error;

use zed_hash::{ContentAddress, Digest, FxHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{
    FuseConfig, LawConfig, PipelineOptConfig, fuse_module, optimize_laws, optimize_module,
};
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    AlgebraLawId, BuilderKind, CombinedAuditReport, CombinedReplayContext, Grade,
    StepJustification, VerifyCert, decode_verify_cert, encode_verify_cert, verify_combined_cert,
};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, LineageTransform,
    ModuleBuilder, NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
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
fn f_arr_unique() -> EdgeFact {
    let mut f = f_arr_int();
    f.alias = AliasClass::Unique;
    f
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_map_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))),
    ))
}

fn flip_digest_bit(d: ContentAddress, bit: usize) -> ContentAddress {
    let mut b = *d.as_bytes();
    b[(bit / 8) % 32] ^= 1u8 << (bit % 8);
    Digest::from_bytes(b)
}

fn make_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    detail: ZirWitnessDetail,
) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn emit_map_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
    let (_, p) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, p])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok(gouts[0])
}

fn emit_sum_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    op: PrimOp,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[z])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, op, &[tp[1], x], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok(gouts[0])
}

fn roundtrip_verify_combined(
    before: &ZirModule,
    after: &ZirModule,
    cert: &VerifyCert,
    interner: &Interner,
) -> Result<CombinedAuditReport, Box<dyn Error>> {
    validate_module(before)?;
    validate_module(after)?;
    let raw = encode_verify_cert(cert);
    let decoded = decode_verify_cert(&raw)?;
    assert_eq!(decoded, *cert);
    let rep = verify_combined_cert(
        before,
        after,
        &decoded,
        interner,
        &CombinedReplayContext::strict(),
    )?;
    assert_eq!(rep.grade, Grade::Proved);
    Ok(rep)
}

fn assert_real_cert_mutations_rejected(
    before: &ZirModule,
    after: &ZirModule,
    cert: &VerifyCert,
    interner: &Interner,
) {
    let ctx = CombinedReplayContext::strict();
    let mut accepted = 0usize;

    // 1. Flip 1 bit in initial and final_addr
    for flip_init in [true, false] {
        let mut c = cert.clone();
        if flip_init {
            c.initial = flip_digest_bit(c.initial, 3);
        } else {
            c.final_addr = flip_digest_bit(c.final_addr, 17);
        }
        if verify_combined_cert(before, after, &c, interner, &ctx).is_ok() {
            accepted += 1;
        }
    }

    // 2. Per-step mutations (wrong law / wrong builder / swapped prod-cons / bad fused / flipped hash / dropped step)
    for (idx, step) in cert.steps.iter().enumerate() {
        let mut c_hash = cert.clone();
        c_hash.steps[idx].after = flip_digest_bit(c_hash.steps[idx].after, 9);
        if verify_combined_cert(before, after, &c_hash, interner, &ctx).is_ok() {
            accepted += 1;
        }
        let mut c_drop = cert.clone();
        c_drop.steps.remove(idx);
        if verify_combined_cert(before, after, &c_drop, interner, &ctx).is_ok() {
            accepted += 1;
        }
        match &step.justification {
            StepJustification::Law { law, .. } | StepJustification::LawMulti { law, .. } => {
                let wrong = if *law == AlgebraLawId::IdentityReindex {
                    AlgebraLawId::DeadPruning
                } else {
                    AlgebraLawId::IdentityReindex
                };
                let mut c = cert.clone();
                c.steps[idx].justification = StepJustification::Law {
                    law: wrong,
                    side: None,
                };
                if verify_combined_cert(before, after, &c, interner, &ctx).is_ok() {
                    accepted += 1;
                }
            }
            StepJustification::Fusion(fc) => {
                let wrong_b = if fc.builder == BuilderKind::Merger {
                    BuilderKind::Appender
                } else {
                    BuilderKind::Merger
                };
                let mut c1 = cert.clone();
                if let StepJustification::Fusion(fmut) = &mut c1.steps[idx].justification {
                    fmut.builder = wrong_b;
                }
                let mut c2 = cert.clone();
                if let StepJustification::Fusion(fmut) = &mut c2.steps[idx].justification {
                    std::mem::swap(&mut fmut.producers, &mut fmut.consumers);
                }
                let mut c3 = cert.clone();
                if let StepJustification::Fusion(fmut) = &mut c3.steps[idx].justification {
                    fmut.fused = fmut.fused.wrapping_add(100);
                }
                for c in [&c1, &c2, &c3] {
                    if verify_combined_cert(before, after, c, interner, &ctx).is_ok() {
                        accepted += 1;
                    }
                }
            }
            StepJustification::DomainFact { .. } => {}
        }
    }

    // 3. Binary codec truncation & trailing byte
    let enc = encode_verify_cert(cert);
    if decode_verify_cert(&enc[..enc.len() - 1]).is_ok() {
        accepted += 1;
    }
    let mut trail = enc;
    trail.push(0xFF);
    if decode_verify_cert(&trail).is_ok() {
        accepted += 1;
    }
    assert_eq!(
        accepted, 0,
        "mutated real optimizer cert was falsely accepted"
    );
}

#[test]
fn end_to_end_real_optimize_laws_fuse_all_5_builders_and_optimize_module() -> TestRes {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");
    let nf = interner.intern("notFound");
    let mut seen_builders = FxHashSet::default();

    // 1. Real optimize_laws (IdentityReindex + DeadPruning)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(lb, &[lp[0]])?;
        let (_, id_lam) = b.emit_lambda(rid, lb, 1, 1, &[], EdgeFact::default(), sp())?;
        let (rn, r_out) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id_lam], f_map_int(), sp())?;
        let (_, c4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let _ = b.emit_prim(rid, PrimOp::Div, &[c4, c2], f_int(), sp())?;
        b.set_region_results(rid, &[r_out])?;
        let mut before = b.finish();
        before.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::Identity,
                ZirWitnessDetail::Identity,
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = optimize_laws(&before, &interner, &LawConfig::release())?;
        assert!(res.cert.steps.len() >= 2);
        let rep = roundtrip_verify_combined(&before, &res.module, &res.cert, &interner)?;
        assert_eq!(rep.law_steps, res.cert.steps.len());
        assert!(rep.fusion_reports.is_empty());
        assert_real_cert_mutations_rejected(&before, &res.module, &res.cert, &interner);
    }

    // 2a. BuilderKind::Appender (vertical Map -> Map)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let m1 = emit_map_loop(&mut b, rid, ps[0], 2)?;
        let m2 = emit_map_loop(&mut b, rid, m1, 3)?;
        b.set_region_results(rid, &[m2])?;
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        let rep = roundtrip_verify_combined(&before, &res.module, &res.cert, &interner)?;
        assert!(
            rep.fusion_reports
                .iter()
                .any(|r| r.builder == BuilderKind::Appender)
        );
        seen_builders.insert(BuilderKind::Appender);
        assert_real_cert_mutations_rejected(&before, &res.module, &res.cert, &interner);
    }

    // 2b. BuilderKind::Merger (vertical Map -> Sum + horizontal Sum & BitXor)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let s1 = emit_sum_loop(&mut b, rid, ps[0], PrimOp::Add)?;
        let s2 = emit_sum_loop(&mut b, rid, ps[0], PrimOp::BitXor)?;
        let (_, tot) = b.emit_prim(rid, PrimOp::Add, &[s1, s2], f_int(), sp())?;
        b.set_region_results(rid, &[tot])?;
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        assert!(res.stats.horizontal_fusions >= 1);
        let rep = roundtrip_verify_combined(&before, &res.module, &res.cert, &interner)?;
        assert!(
            rep.fusion_reports
                .iter()
                .any(|r| r.builder == BuilderKind::Merger)
        );
        seen_builders.insert(BuilderKind::Merger);
        assert_real_cert_mutations_rejected(&before, &res.module, &res.cert, &interner);
    }

    // 2c. BuilderKind::DictMerger (Map -> reduceByKey with #notFound ElseHandle)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let mid = emit_map_loop(&mut b, rid, ps[0], 2)?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init_m) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init_m])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_map_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let (_, c3) = b.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, k) = b.emit_prim(tb, PrimOp::Mod, &[x, c3], f_int(), sp())?;
        let (eh_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, mg) = b.emit_prim(eh_b, PrimOp::MapGet, &[tp[1], k], EdgeFact::default(), sp())?;
        b.set_region_results(eh_b, &[mg])?;
        let (eh_h, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::default())],
        )?;
        let (_, z0) = b.emit_const(eh_h, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(eh_h, &[z0])?;
        let (_, old_v) = b.emit_else_handle(
            tb,
            eh_b,
            &[ElseArm {
                atom: nf,
                handler: eh_h,
            }],
            None,
            &[],
            &[f_int()],
            sp(),
        )?;
        let (_, sv) = b.emit_prim(tb, PrimOp::Add, &[old_v[0], x], f_int(), sp())?;
        let (_, nm) = b.emit_prim(tb, PrimOp::MapSet, &[tp[1], k, sv], f_map_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, nm])?;
        let (_, to) = b.emit_theta(lb, tb, &[z, init_m], &[f_int(), f_map_int()], sp())?;
        b.set_region_results(lb, &[to[1]])?;
        let (_, go) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_map_int()], sp())?;
        b.set_region_results(rid, &[go[0]])?;
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        let rep = roundtrip_verify_combined(&before, &res.module, &res.cert, &interner)?;
        assert!(
            rep.fusion_reports
                .iter()
                .any(|r| r.builder == BuilderKind::DictMerger)
        );
        seen_builders.insert(BuilderKind::DictMerger);
        assert_real_cert_mutations_rejected(&before, &res.module, &res.cert, &interner);
    }

    // 2d. BuilderKind::GroupMerger (Map -> High-ZIR Group)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let mid = emit_map_loop(&mut b, rid, ps[0], 2)?;
        let (klb, klp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, c2) = b.emit_const(klb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, rem) = b.emit_prim(klb, PrimOp::Mod, &[klp[0], c2], f_int(), sp())?;
        b.set_region_results(klb, &[rem])?;
        let (_, kf) = b.emit_lambda(rid, klb, 1, 1, &[], EdgeFact::default(), sp())?;
        let (gn, grp) = b.emit_prim(rid, PrimOp::Group, &[mid, kf], f_map_map(), sp())?;
        b.set_region_results(rid, &[grp])?;
        let mut before = b.finish();
        before.remaps.push(NodeRemapInfo {
            node: gn,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        let rep = roundtrip_verify_combined(&before, &res.module, &res.cert, &interner)?;
        assert!(
            rep.fusion_reports
                .iter()
                .any(|r| r.builder == BuilderKind::GroupMerger)
        );
        seen_builders.insert(BuilderKind::GroupMerger);
        assert_real_cert_mutations_rejected(&before, &res.module, &res.cert, &interner);
    }

    // 2e. BuilderKind::VecMerger (Map -> histogram scatter with unique reuse)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let mid = emit_map_loop(&mut b, rid, ps[0], 1)?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, h0) = b.emit_prim(rid, PrimOp::ArrayMake, &[z, z, z], f_arr_unique(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[h0])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_unique())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let (_, c3) = b.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, bin) = b.emit_prim(tb, PrimOp::Mod, &[x, c3], f_int(), sp())?;
        let (_, cur) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], bin], f_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, nc) = b.emit_prim(tb, PrimOp::Add, &[cur, one], f_int(), sp())?;
        let (_, nh) = b.emit_prim(
            tb,
            PrimOp::ArraySet,
            &[tp[1], bin, nc],
            f_arr_unique(),
            sp(),
        )?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, nh])?;
        let (_, to) = b.emit_theta(lb, tb, &[z, h0], &[f_int(), f_arr_unique()], sp())?;
        b.set_region_results(lb, &[to[1]])?;
        let (_, go) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_unique()], sp())?;
        b.set_region_results(rid, &[go[0]])?;
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        let rep = roundtrip_verify_combined(&before, &res.module, &res.cert, &interner)?;
        assert!(
            rep.fusion_reports
                .iter()
                .any(|r| r.builder == BuilderKind::VecMerger && r.unique_alias_preserved)
        );
        seen_builders.insert(BuilderKind::VecMerger);
        assert_real_cert_mutations_rejected(&before, &res.module, &res.cert, &interner);
    }

    assert_eq!(
        seen_builders.len(),
        5,
        "all 5 BuilderKinds must be verified"
    );

    // 2f. Entry-10 GF(2) XOR bit-swizzle Reindex -> order-insensitive commutative Sum Merger
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (klb, klp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, mask) = b.emit_const(klb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, xk) = b.emit_prim(klb, PrimOp::BitXor, &[klp[0], mask], f_int(), sp())?;
        b.set_region_results(klb, &[xk])?;
        let (_, kf) = b.emit_lambda(rid, klb, 1, 1, &[], EdgeFact::default(), sp())?;
        let (rn, swiz) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], kf], f_arr_int(), sp())?;
        let sum = emit_sum_loop(&mut b, rid, swiz, PrimOp::Add)?;
        b.set_region_results(rid, &[sum])?;
        let mut before = b.finish();
        before.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::BitSwizzleAffine,
                ZirWitnessDetail::BitSwizzle {
                    width_bits: 3,
                    basis_masks: vec![3, 2, 4],
                    inverse_masks: vec![3, 2, 4],
                    outer_affine: None,
                },
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        let rep = roundtrip_verify_combined(&before, &res.module, &res.cert, &interner)?;
        assert!(rep.fusion_reports.iter().any(|r| !r.is_affine_layout));
        assert_real_cert_mutations_rejected(&before, &res.module, &res.cert, &interner);
    }

    // 3. Real zed_opt::optimize_module (combined Law + Fusion pipeline!)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            main_sym,
            &[ParamSpec::new(f_map_int()), ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(lb, &[lp[0]])?;
        let (_, id_lam) = b.emit_lambda(rid, lb, 1, 1, &[], EdgeFact::default(), sp())?;
        let (rn, r_out) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id_lam], f_map_int(), sp())?;
        let mapped = emit_map_loop(&mut b, rid, ps[1], 2)?;
        let sum = emit_sum_loop(&mut b, rid, mapped, PrimOp::Add)?;
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let _ = b.emit_prim(rid, PrimOp::Div, &[c10, c5], f_int(), sp())?;
        b.set_region_results(rid, &[r_out, sum])?;
        let mut before = b.finish();
        before.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::Identity,
                ZirWitnessDetail::Identity,
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });

        let res = optimize_module(&before, &interner, &PipelineOptConfig::release())?;
        assert!(res.law_stats.rewrites_applied >= 2);
        assert!(res.fuse_stats.fusions_applied >= 1);
        let rep = roundtrip_verify_combined(&before, &res.module, &res.cert, &interner)?;
        assert!(rep.law_steps >= 2);
        assert!(!rep.fusion_reports.is_empty());
        assert_real_cert_mutations_rejected(&before, &res.module, &res.cert, &interner);
    }

    Ok(())
}

#[test]
fn tcb_aligned_fuse_guards_horizontal_unique_and_outer_lambda_atoms() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("guard_align");
    let err = interner.intern("err");

    // 1. Horizontal shared-container stale AliasClass::Unique is downgraded to Shared
    //    by zed-opt::fuse_module AND verified Ok(Grade::Proved) by verify_combined_cert!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, shared_init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_unique(), sp())?;
        let emit_shared_app = |mb: &mut ModuleBuilder| -> Result<ValueId, Box<dyn Error>> {
            let (_, len) = mb.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
            let (_, z) = mb.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, has) = mb.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
            let (eb, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
            mb.set_region_results(eb, &[shared_init])?;
            let (lb, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
            let (tb, tp) = mb.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_unique())],
            )?;
            let (_, x) = mb.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
            let (_, pu) = mb.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], x], f_arr_unique(), sp())?;
            let (_, one) = mb.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = mb.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, cont) = mb.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
            mb.set_region_results(tb, &[cont, ni, pu])?;
            let (_, to) =
                mb.emit_theta(lb, tb, &[z, shared_init], &[f_int(), f_arr_unique()], sp())?;
            mb.set_region_results(lb, &[to[1]])?;
            let (_, go) = mb.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_unique()], sp())?;
            Ok(go[0])
        };
        let o1 = emit_shared_app(&mut b)?;
        let o2 = emit_shared_app(&mut b)?;
        b.set_region_results(rid, &[o1, o2])?;
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        assert!(res.stats.horizontal_fusions >= 1);
        let rep = roundtrip_verify_combined(&before, &res.module, &res.cert, &interner)?;
        assert!(rep.fusion_reports.iter().all(|r| !r.unique_alias_preserved));
    }

    // 2. Outer failure-atom & non-lambda predicates inside SeqSort & Discard (direct + nested)
    //    must be REFUSED by zed-opt::fuse_module, while clean non-failing outer lambdas fuse!
    for (use_discard, fail_atom, nested, non_lambda) in [
        (false, true, false, false),
        (true, true, false, false),
        (true, true, true, false),
        (false, true, true, false),
        (true, true, false, true),
        (false, false, false, false),
        (true, false, false, false),
        (true, false, true, false),
        (false, false, true, false),
    ] {
        let mut b = ModuleBuilder::new();
        let specs = if non_lambda {
            vec![ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())]
        } else {
            vec![ParamSpec::new(f_arr_int())]
        };
        let (fid, rid, ps) = b.begin_function(f, &specs, true, sp())?;
        b.set_entry(fid);
        let mut extra_remaps = Vec::new();
        let outer_lam = if non_lambda {
            ps[1]
        } else {
            let leaf_lam = {
                let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
                let out_v = if fail_atom {
                    let fa = EdgeFact::typed(ZirType::Atom(Some(err)));
                    b.emit_const(lb, ConstVal::Atom(err), fa, sp())?.1
                } else if use_discard {
                    let (_, c0) = b.emit_const(lb, ConstVal::Int(Int::zero()), f_int(), sp())?;
                    b.emit_prim(lb, PrimOp::Gt, &[lp[0], c0], f_bool(), sp())?.1
                } else {
                    lp[0]
                };
                b.set_region_results(lb, &[out_v])?;
                b.emit_lambda(rid, lb, 1, 1, &[], EdgeFact::default(), sp())?
                    .1
            };
            if nested {
                let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
                let (_, arr1) = b.emit_prim(lb, PrimOp::ArrayMake, &[lp[0]], f_arr_int(), sp())?;
                let sub2 = if use_discard {
                    let (dn1, d1) =
                        b.emit_prim(lb, PrimOp::Discard, &[arr1, leaf_lam], f_arr_int(), sp())?;
                    let (dn2, d2) =
                        b.emit_prim(lb, PrimOp::Discard, &[d1, leaf_lam], f_arr_int(), sp())?;
                    for dn in [dn1, dn2] {
                        extra_remaps.push(NodeRemapInfo {
                            node: dn,
                            op: ZirRemapOp::Discard { top_down: false },
                            cert: None,
                            lineage: LineageTransform::Preserve,
                            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                            may_collide: false,
                        });
                    }
                    d2
                } else {
                    let (_, sfl) = b.emit_const(lb, ConstVal::Int(Int::zero()), f_int(), sp())?;
                    let (_, s1) = b.emit_prim(
                        lb,
                        PrimOp::SeqSort,
                        &[arr1, sfl, leaf_lam],
                        f_arr_int(),
                        sp(),
                    )?;
                    b.emit_prim(lb, PrimOp::SeqSort, &[s1, sfl, leaf_lam], f_arr_int(), sp())?
                        .1
                };
                let (_, al) = b.emit_prim(lb, PrimOp::ArrayLen, &[sub2], f_int(), sp())?;
                let out_v = if use_discard {
                    let (_, c0) = b.emit_const(lb, ConstVal::Int(Int::zero()), f_int(), sp())?;
                    b.emit_prim(lb, PrimOp::Gt, &[al, c0], f_bool(), sp())?.1
                } else {
                    al
                };
                b.set_region_results(lb, &[out_v])?;
                b.emit_lambda(rid, lb, 1, 1, &[], EdgeFact::default(), sp())?
                    .1
            } else {
                leaf_lam
            }
        };

        // Map producer whose body invokes Discard or SeqSort with `outer_lam`
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, tmp_a) = b.emit_prim(tb, PrimOp::ArrayMake, &[x], f_arr_int(), sp())?;
        let sub_arr = if use_discard {
            let (dn, dv) =
                b.emit_prim(tb, PrimOp::Discard, &[tmp_a, outer_lam], f_arr_int(), sp())?;
            extra_remaps.push(NodeRemapInfo {
                node: dn,
                op: ZirRemapOp::Discard { top_down: false },
                cert: None,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
            dv
        } else {
            let (_, sfl) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
            b.emit_prim(
                tb,
                PrimOp::SeqSort,
                &[tmp_a, sfl, outer_lam],
                f_arr_int(),
                sp(),
            )?
            .1
        };
        let (_, slen) = b.emit_prim(tb, PrimOp::ArrayLen, &[sub_arr], f_int(), sp())?;
        let (_, pu) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], slen], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, pu])?;
        let (_, to) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[to[1]])?;
        let (_, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let sum = emit_sum_loop(&mut b, rid, mid[0], PrimOp::Add)?;
        b.set_region_results(rid, &[sum])?;
        let mut before = b.finish();
        before.remaps.extend(extra_remaps);

        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        if fail_atom {
            assert_eq!(
                res.stats.fusions_applied, 0,
                "outer failure-atom lambda (discard={use_discard}, nested={nested}) must refuse fusion"
            );
        } else {
            assert!(
                res.stats.fusions_applied >= 1,
                "clean outer lambda (discard={use_discard}, nested={nested}) should fuse"
            );
            // Note: nested test captures `leaf_lam` across lambda boundary which Perceus RC forbids
            // only if uncaptured; for non-nested, verify full combined cert round-trip!
            if !nested {
                let _ = roundtrip_verify_combined(&before, &res.module, &res.cert, &interner)?;
            }
        }
    }

    Ok(())
}

#[test]
fn tcb_aligned_apply_and_high_zir_outer_lambda_atom_refusal() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let helper_sym = interner.intern("helper_fn");
    let err = interner.intern("err");

    // 1. Apply(Direct(helper)) and Apply(Indirect(outer_lam)) inside a fused loop body
    //    whose body calls SeqSort with a failure-atom lambda MUST be refused by fuse_module;
    //    when fail_atom == false, clean Apply(Direct/Indirect) fuses & passes verify_combined_cert!
    for (direct, fail_atom) in [(true, true), (false, true), (true, false), (false, false)] {
        let mut b = ModuleBuilder::new();
        let helper_fid = if direct {
            let (hfid, hrid, hps) =
                b.begin_function(helper_sym, &[ParamSpec::new(f_int())], false, sp())?;
            let (klb, klp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
            let k_out = if fail_atom {
                let fa = EdgeFact::typed(ZirType::Atom(Some(err)));
                b.emit_const(klb, ConstVal::Atom(err), fa, sp())?.1
            } else {
                klp[0]
            };
            b.set_region_results(klb, &[k_out])?;
            let (_, kf) = b.emit_lambda(hrid, klb, 1, 1, &[], EdgeFact::default(), sp())?;
            let (_, arr1) = b.emit_prim(hrid, PrimOp::ArrayMake, &[hps[0]], f_arr_int(), sp())?;
            let (_, sfl) = b.emit_const(hrid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, s) = b.emit_prim(hrid, PrimOp::SeqSort, &[arr1, sfl, kf], f_arr_int(), sp())?;
            let (_, sl) = b.emit_prim(hrid, PrimOp::ArrayLen, &[s], f_int(), sp())?;
            b.set_region_results(hrid, &[sl])?;
            Some(hfid)
        } else {
            None
        };

        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let fn_fact = EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        });
        let indirect_lam = if !direct {
            let (hlb, hlp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
            let (klb, klp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
            let k_out = if fail_atom {
                let fa = EdgeFact::typed(ZirType::Atom(Some(err)));
                b.emit_const(klb, ConstVal::Atom(err), fa, sp())?.1
            } else {
                klp[0]
            };
            b.set_region_results(klb, &[k_out])?;
            let (_, kf) = b.emit_lambda(hlb, klb, 1, 1, &[], fn_fact.clone(), sp())?;
            let (_, arr1) = b.emit_prim(hlb, PrimOp::ArrayMake, &[hlp[0]], f_arr_int(), sp())?;
            let (_, sfl) = b.emit_const(hlb, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, s) = b.emit_prim(hlb, PrimOp::SeqSort, &[arr1, sfl, kf], f_arr_int(), sp())?;
            let (_, sl) = b.emit_prim(hlb, PrimOp::ArrayLen, &[s], f_int(), sp())?;
            b.set_region_results(hlb, &[sl])?;
            Some(b.emit_lambda(rid, hlb, 1, 1, &[], fn_fact, sp())?.1)
        } else {
            None
        };

        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let mapped_x = if let Some(hfid) = helper_fid {
            b.emit_apply(tb, ApplyTarget::Direct(hfid), &[x], &[f_int()], sp())?
                .1[0]
        } else {
            let callee = indirect_lam.ok_or("missing indirect lam")?;
            b.emit_apply(tb, ApplyTarget::Indirect, &[callee, x], &[f_int()], sp())?
                .1[0]
        };
        let (_, pu) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], mapped_x], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, pu])?;
        let (_, to) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[to[1]])?;
        let (_, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let sum = emit_sum_loop(&mut b, rid, mid[0], PrimOp::Add)?;
        b.set_region_results(rid, &[sum])?;
        let before = b.finish();

        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        if fail_atom {
            assert_eq!(
                res.stats.fusions_applied, 0,
                "Apply(direct={direct}) with failure-atom SeqSort lambda must refuse fusion"
            );
        } else {
            assert!(res.stats.fusions_applied >= 1);
            let _ = roundtrip_verify_combined(&before, &res.module, &res.cert, &interner)?;
        }
    }

    // 2. High-ZIR Discard producer whose predicate lambda invokes SeqSort with an outer
    //    failure-atom lambda MUST be refused by analyze_high::lambda_pure_non_failing,
    //    while a clean non-failing outer key lambda fuses and verifies!
    for fail_atom in [true, false] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let fn_fact = EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        });
        let (plb, plp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (klb, klp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let k_out = if fail_atom {
            let fa = EdgeFact::typed(ZirType::Atom(Some(err)));
            b.emit_const(klb, ConstVal::Atom(err), fa, sp())?.1
        } else {
            klp[0]
        };
        b.set_region_results(klb, &[k_out])?;
        let (_, kf) = b.emit_lambda(plb, klb, 1, 1, &[], fn_fact.clone(), sp())?;
        let (_, arr1) = b.emit_prim(plb, PrimOp::ArrayMake, &[plp[0]], f_arr_int(), sp())?;
        let (_, sfl) = b.emit_const(plb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, s) = b.emit_prim(plb, PrimOp::SeqSort, &[arr1, sfl, kf], f_arr_int(), sp())?;
        let (_, sl) = b.emit_prim(plb, PrimOp::ArrayLen, &[s], f_int(), sp())?;
        let (_, c0) = b.emit_const(plb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(plb, PrimOp::Gt, &[sl, c0], f_bool(), sp())?;
        b.set_region_results(plb, &[gt])?;
        let (_, pred) = b.emit_lambda(rid, plb, 1, 1, &[], fn_fact, sp())?;

        let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], pred], f_arr_int(), sp())?;
        let sum = emit_sum_loop(&mut b, rid, disc, PrimOp::Add)?;
        b.set_region_results(rid, &[sum])?;
        let mut before = b.finish();
        before.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        if fail_atom {
            assert_eq!(
                res.stats.fusions_applied, 0,
                "High-ZIR Discard predicate using outer failure-atom SeqSort lambda must refuse fusion"
            );
        } else {
            assert!(res.stats.fusions_applied >= 1);
            let _ = roundtrip_verify_combined(&before, &res.module, &res.cert, &interner)?;
        }
    }

    Ok(())
}
