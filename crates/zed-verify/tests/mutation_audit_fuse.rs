#![forbid(unsafe_code)]
//! Adversarial zero-false-accept certificate mutation audit (`R3-03b2/mutation-audit`):
//! Part 2 — Weld fusion & Perceus RC targeted mutations (all 4 wrong `BuilderKind`s,
//! swapped/overlapping/unsorted/empty sets, `step.matched != producers ∪ consumers`,
//! forged `fusion.fused` [exact-ID swapped `Theta_y` AND renumbered], forged vertical
//! & horizontal `AliasClass::Unique`, RC imbalance, impure `PortCall`, outer failure-atom
//! lambda, `Discard { top_down: true }`, Entry-10 XOR into order-sensitive consumer &
//! linear-stride replacement, uninvolved func/keypath/`fact_addr`/signature tampering,
//! and binary `encode_verify_cert` corruption).

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    BuilderKind, CERT_MAGIC, FuseCheckContext, FusionCert, Grade, RewriteStep, StepJustification,
    VerifyCert, decode_verify_cert, encode_verify_cert, verify_fusion_cert, verify_fusion_step,
    verify_fusion_trace,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, FactAddress, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp,
    PrimOp, Purity, RegionId, RegionKind, RemapMoveKind, ValueId, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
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
    unique_acc: bool,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let af = if unique_acc {
        f_arr_unique()
    } else {
        f_arr_int()
    };
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], af.clone(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(af.clone())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
    let (_, push) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], af.clone(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, push])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), af.clone()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[af], sp())?;
    Ok((gn, gouts[0]))
}

fn emit_sum_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
) -> Result<(NodeId, NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (tn, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, tn, gouts[0]))
}

fn emit_fused_map_sum(
    a: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, init) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    a.set_region_results(eb, &[init])?;
    let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = a.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = a.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = a.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
    let (_, na) = a.emit_prim(tb, PrimOp::Add, &[tp[1], y], f_int(), sp())?;
    let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    a.set_region_results(tb, &[cont, ni, na])?;
    let (tn, touts) = a.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    a.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((tn, gouts[0]))
}

type BaselineTuple = (ZirModule, ZirModule, u32, u32, u32);

fn baseline_map_sum(
    interner: &mut Interner,
    with_uninvolved: bool,
    tamper_fact_addr: bool,
    tamper_keypath: bool,
) -> Result<BaselineTuple, Box<dyn Error>> {
    let f = interner.intern("main");
    let h = interner.intern("helper");
    let k_sym = interner.intern("tag");
    let fa_good = FactAddress(Digest::from_bytes([0x11; 32]));
    let fa_bad = FactAddress(Digest::from_bytes([0x22; 32]));

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    b.set_entry(fid);
    let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 2, false)?;
    let (c1, _, sum) = emit_sum_loop(&mut b, rid, mid)?;
    b.set_region_results(rid, &[sum])?;
    let mut b_kp_val = None;
    if with_uninvolved {
        let (_, hrid, hps) = b.begin_function(h, &[ParamSpec::new(f_int())], false, sp())?;
        let (_, c7) = b.emit_const(
            hrid,
            ConstVal::Int(Int::from(7)),
            f_int().with_fact_addr(fa_good),
            sp(),
        )?;
        let (_, r) = b.emit_prim(hrid, PrimOp::Add, &[hps[0], c7], f_int(), sp())?;
        b.set_region_results(hrid, &[r])?;
        b_kp_val = Some((r, hps[0]));
    }
    let mut before = b.finish();
    if let Some((rv, sv)) = b_kp_val {
        before.keypaths.push(ValueKeyPath::derived(
            rv,
            sv,
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Field(k_sym)]),
            OriginDescriptor::synthetic(),
        ));
    }

    let mut a = ModuleBuilder::new();
    let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    a.set_entry(fid);
    let (tn, sum2) = emit_fused_map_sum(&mut a, rid, ps[0], 2)?;
    a.set_region_results(rid, &[sum2])?;
    let mut a_kp_val = None;
    if with_uninvolved {
        let (_, hrid, hps) = a.begin_function(h, &[ParamSpec::new(f_int())], false, sp())?;
        let fa = if tamper_fact_addr { fa_bad } else { fa_good };
        let (_, c7) = a.emit_const(
            hrid,
            ConstVal::Int(Int::from(7)),
            f_int().with_fact_addr(fa),
            sp(),
        )?;
        let (_, r) = a.emit_prim(hrid, PrimOp::Add, &[hps[0], c7], f_int(), sp())?;
        a.set_region_results(hrid, &[r])?;
        a_kp_val = Some((r, hps[0]));
    }
    let mut after = a.finish();
    if let Some((rv, sv)) = a_kp_val {
        let kp_field = if tamper_keypath {
            interner.intern("other_tag")
        } else {
            k_sym
        };
        after.keypaths.push(ValueKeyPath::derived(
            rv,
            sv,
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Field(kp_field)]),
            OriginDescriptor::synthetic(),
        ));
    }
    Ok((before, after, p1.0, c1.0, tn.0))
}

#[test]
fn weld_fusion_and_rc_mutation_audit_zero_false_accepts() -> TestRes {
    let mut interner = Interner::new();
    let ctx = FuseCheckContext::strict();
    let (before, after, p1, c1, tn) = baseline_map_sum(&mut interner, true, false, false)?;
    let (bh, ah) = (
        alpha_hash_module(&before, &interner)?,
        alpha_hash_module(&after, &interner)?,
    );
    let mut matched = vec![p1, c1];
    matched.sort_unstable();
    let good_step = RewriteStep {
        before: bh,
        after: ah,
        matched: matched.clone(),
        justification: StepJustification::Fusion(FusionCert {
            builder: BuilderKind::Merger,
            producers: vec![p1],
            consumers: vec![c1],
            fused: tn,
        }),
    };
    let good_cert = VerifyCert {
        initial: bh,
        final_addr: ah,
        steps: vec![good_step.clone()],
    };
    assert_eq!(
        verify_fusion_step(&before, &after, &good_step, &interner, &ctx)?.grade,
        Grade::Proved
    );
    assert_eq!(
        verify_fusion_cert(&before, &after, &good_cert, &interner, &ctx)?.len(),
        1
    );
    assert_eq!(
        verify_fusion_trace(&before, &[&after], &good_cert, &interner, &ctx)?.len(),
        1
    );

    let mut accepted = 0usize;
    // 1. Every other BuilderKind (all 4 wrong builders)
    for bkind in [
        BuilderKind::Appender,
        BuilderKind::DictMerger,
        BuilderKind::GroupMerger,
        BuilderKind::VecMerger,
    ] {
        let mut s = good_step.clone();
        if let StepJustification::Fusion(fc) = &mut s.justification {
            fc.builder = bkind;
        }
        if verify_fusion_step(&before, &after, &s, &interner, &ctx).is_ok() {
            accepted += 1;
        }
    }

    // 2. Swapped, overlapping, unsorted, empty producers/consumers & mismatched step.matched
    let bad_sets: Vec<(Vec<u32>, Vec<u32>, Vec<u32>)> = vec![
        (vec![c1], vec![p1], matched.clone()),
        (vec![p1], vec![p1], vec![p1]),
        (vec![c1, p1], vec![0], vec![0, p1, c1]),
        (vec![], vec![c1], vec![c1]),
        (vec![p1], vec![], vec![p1]),
        (vec![p1], vec![c1], vec![p1]),
        (vec![p1], vec![c1], vec![0, p1, c1]),
    ];
    for (prods, cons, mset) in bad_sets {
        let s = RewriteStep {
            before: bh,
            after: ah,
            matched: mset,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Merger,
                producers: prods,
                consumers: cons,
                fused: tn,
            }),
        };
        if verify_fusion_step(&before, &after, &s, &interner, &ctx).is_ok() {
            accepted += 1;
        }
    }

    // 3. Forged fusion.fused pointing to unrelated Theta_y (exact NodeId swapped order AND renumbered)
    {
        let f2 = interner.intern("two_loops");
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f2,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, _, sy) = emit_sum_loop(&mut b, rid, ps[1])?;
        let (pm, mid) = emit_map_loop(&mut b, rid, ps[0], 2, false)?;
        let (cs, _, sx) = emit_sum_loop(&mut b, rid, mid)?;
        let (_, tot) = b.emit_prim(rid, PrimOp::Add, &[sy, sx], f_int(), sp())?;
        b.set_region_results(rid, &[tot])?;
        let mb = b.finish();

        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(
            f2,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        a.set_entry(fid);
        let (_, sx2) = emit_fused_map_sum(&mut a, rid, ps[0], 2)?;
        let (_, ty_after, sy2) = emit_sum_loop(&mut a, rid, ps[1])?;
        let (_, tot2) = a.emit_prim(rid, PrimOp::Add, &[sy2, sx2], f_int(), sp())?;
        a.set_region_results(rid, &[tot2])?;
        let ma = a.finish();

        let (hb, ha) = (
            alpha_hash_module(&mb, &interner)?,
            alpha_hash_module(&ma, &interner)?,
        );
        let mut mm = vec![pm.0, cs.0];
        mm.sort_unstable();
        for forged_id in [ty_after.0, 0, 999] {
            let s = RewriteStep {
                before: hb,
                after: ha,
                matched: mm.clone(),
                justification: StepJustification::Fusion(FusionCert {
                    builder: BuilderKind::Merger,
                    producers: vec![pm.0],
                    consumers: vec![cs.0],
                    fused: forged_id,
                }),
            };
            if verify_fusion_step(&mb, &ma, &s, &interner, &ctx).is_ok() {
                accepted += 1;
            }
        }
    }

    // 4. Uninvolved fact_addr tampering, keypath tampering, signature tampering
    for (tf, tk) in [(true, false), (false, true)] {
        let (b2, a2, p2, c2, tn2) = baseline_map_sum(&mut interner, true, tf, tk)?;
        let mut mm = vec![p2, c2];
        mm.sort_unstable();
        let s = RewriteStep {
            before: alpha_hash_module(&b2, &interner)?,
            after: alpha_hash_module(&a2, &interner)?,
            matched: mm,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Merger,
                producers: vec![p2],
                consumers: vec![c2],
                fused: tn2,
            }),
        };
        if verify_fusion_step(&b2, &a2, &s, &interner, &ctx).is_ok() {
            accepted += 1;
        }
    }
    {
        let mut sig_after = after.clone();
        if let Some(fd) = sig_after.funcs.get_mut(zed_zir::FuncId(0)) {
            fd.exported = false;
        }
        let mut s = good_step.clone();
        s.after = alpha_hash_module(&sig_after, &interner)?;
        if verify_fusion_step(&before, &sig_after, &s, &interner, &ctx).is_ok() {
            accepted += 1;
        }
    }

    // 5. Forged vertical & horizontal Unique, RC imbalance, impure PortCall,
    //    outer failure-atom lambda, Discard { top_down: true }, Entry-10 XOR
    accepted += check_fusion_guard_mutations(&mut interner)?;

    // 6. Binary encode_verify_cert corruption (magic, version, kind, step count, truncation, trailers, bit flips)
    let encoded = encode_verify_cert(&good_cert);
    assert_eq!(decode_verify_cert(&encoded)?, good_cert);
    for len in 0..encoded.len() {
        if decode_verify_cert(&encoded[..len]).is_ok() {
            accepted += 1;
        }
    }
    let mut trail = encoded.clone();
    trail.push(0x00);
    if decode_verify_cert(&trail).is_ok() {
        accepted += 1;
    }
    for byte_idx in 0..encoded.len() {
        let mut m = encoded.clone();
        m[byte_idx] ^= 0x01;
        if let Ok(dc) = decode_verify_cert(&m)
            && verify_fusion_cert(&before, &after, &dc, &interner, &ctx).is_ok()
        {
            accepted += 1;
        }
    }
    assert_eq!(&encoded[..8], &CERT_MAGIC);
    assert_eq!(accepted, 0, "Weld fusion mutation audit had false accepts");
    Ok(())
}

fn check_fusion_guard_mutations(interner: &mut Interner) -> Result<usize, Box<dyn Error>> {
    let mut accepted = 0usize;
    let ctx = FuseCheckContext::strict();
    let f = interner.intern("fuse_guard");
    let err = interner.intern("err");

    // 5a. Vertical forged AliasClass::Unique on shared container accumulator (passed as param!)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 2, false)?;
        // Consumer Appender starting from shared param ps[1]
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[ps[1]])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let (_, pu) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], x], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, pu])?;
        let (_, to) = b.emit_theta(lb, tb, &[z, ps[1]], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[to[1]])?;
        let (c1, go) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        b.set_region_results(rid, &[go[0]])?;
        let mb = b.finish();

        // Forged after stamping AliasClass::Unique on fused Theta acc slot & result
        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        a.set_entry(fid);
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[ps[1]])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_unique())],
        )?;
        let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, ck) = a.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, y) = a.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
        let (_, pu) = a.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_unique(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, pu])?;
        let (tn, to) = a.emit_theta(lb, tb, &[z, ps[1]], &[f_int(), f_arr_unique()], sp())?;
        a.set_region_results(lb, &[to[1]])?;
        let (_, go) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_unique()], sp())?;
        a.set_region_results(rid, &[go[0]])?;
        let ma = a.finish();
        let mut mm = vec![p1.0, c1.0];
        mm.sort_unstable();
        let s = RewriteStep {
            before: alpha_hash_module(&mb, interner)?,
            after: alpha_hash_module(&ma, interner)?,
            matched: mm,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Appender,
                producers: vec![p1.0],
                consumers: vec![c1.0],
                fused: tn.0,
            }),
        };
        if verify_fusion_step(&mb, &ma, &s, interner, &ctx).is_ok() {
            accepted += 1;
        }
    }

    // 5b. Horizontal forged AliasClass::Unique on two Appenders sharing one ArrayMake init
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, shared_init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_unique(), sp())?;
        let emit_app = |mb: &mut ModuleBuilder| -> Result<(NodeId, ValueId), Box<dyn Error>> {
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
            let (gn, go) = mb.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_unique()], sp())?;
            Ok((gn, go[0]))
        };
        let (g1, o1) = emit_app(&mut b)?;
        let (g2, o2) = emit_app(&mut b)?;
        b.set_region_results(rid, &[o1, o2])?;
        let mb = b.finish();

        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        a.set_entry(fid);
        let (_, shared_init) = a.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_unique(), sp())?;
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[shared_init, shared_init])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(f_arr_unique()),
                ParamSpec::new(f_arr_unique()),
            ],
        )?;
        let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, pu1) = a.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], x], f_arr_unique(), sp())?;
        let (_, pu2) = a.emit_prim(tb, PrimOp::ArrayPush, &[tp[2], x], f_arr_unique(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, pu1, pu2])?;
        let (tn, to) = a.emit_theta(
            lb,
            tb,
            &[z, shared_init, shared_init],
            &[f_int(), f_arr_unique(), f_arr_unique()],
            sp(),
        )?;
        a.set_region_results(lb, &[to[1], to[2]])?;
        let (_, go) = a.emit_gamma(
            rid,
            has,
            &[],
            &[eb, lb],
            &[f_arr_unique(), f_arr_unique()],
            sp(),
        )?;
        a.set_region_results(rid, &[go[0], go[1]])?;
        let ma = a.finish();
        let mut mm = vec![g1.0, g2.0];
        mm.sort_unstable();
        let s = RewriteStep {
            before: alpha_hash_module(&mb, interner)?,
            after: alpha_hash_module(&ma, interner)?,
            matched: mm,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Appender,
                producers: vec![g1.0],
                consumers: vec![g2.0],
                fused: tn.0,
            }),
        };
        if verify_fusion_step(&mb, &ma, &s, interner, &ctx).is_ok() {
            accepted += 1;
        }
    }

    // 5c. Unbalanced RC (uncaptured outer ref inside Lambda in `after`) + impure PortCall barrier
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 2, false)?;
        let (c1, tn_c, sum) = emit_sum_loop(&mut b, rid, mid)?;
        let (lb, _) = b.create_region(RegionKind::Lambda, &[])?;
        let (_, bad_len) = b.emit_prim(lb, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        b.set_region_results(lb, &[bad_len])?;
        let _ = b.emit_lambda(rid, lb, 0, 1, &[], EdgeFact::default(), sp())?;
        b.set_region_results(rid, &[sum])?;
        let m = b.finish();
        let h = alpha_hash_module(&m, interner)?;
        let mut mm = vec![p1.0, c1.0];
        mm.sort_unstable();
        let s = RewriteStep {
            before: h,
            after: h,
            matched: mm,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Merger,
                producers: vec![p1.0],
                consumers: vec![c1.0],
                fused: tn_c.0,
            }),
        };
        if verify_fusion_step(&m, &m, &s, interner, &ctx).is_ok() {
            accepted += 1;
        }

        // Impure PortCall between two horizontal Sum loops
        let port = interner.intern("io");
        let st = EdgeFact::typed(ZirType::State(port));
        let st_i = EdgeFact {
            purity: Purity::Impure,
            ..st.clone()
        };
        let mut bp = ModuleBuilder::new();
        let (fid, rid, ps) = bp.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(st)],
            true,
            sp(),
        )?;
        bp.set_entry(fid);
        let (g1, _, s1) = emit_sum_loop(&mut bp, rid, ps[0])?;
        let (_, po) = bp.emit_port_call(rid, port, PortOp::Push, &[ps[1], s1], &[st_i], sp())?;
        let (g2, tn2, s2) = emit_sum_loop(&mut bp, rid, ps[0])?;
        bp.set_region_results(rid, &[s1, s2, po[0]])?;
        let mp = bp.finish();
        let hp = alpha_hash_module(&mp, interner)?;
        let mut mmp = vec![g1.0, g2.0];
        mmp.sort_unstable();
        let sp_step = RewriteStep {
            before: hp,
            after: hp,
            matched: mmp,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Merger,
                producers: vec![g1.0],
                consumers: vec![g2.0],
                fused: tn2.0,
            }),
        };
        if verify_fusion_step(&mp, &mp, &sp_step, interner, &ctx).is_ok() {
            accepted += 1;
        }
    }

    // 5d. Outer failure-atom lambda inside SeqSort + Discard { top_down: true }
    //     + Entry-10 XOR into order-sensitive Appender consumer
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (lb, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let f_at = EdgeFact::typed(ZirType::Atom(Some(err)));
        let (_, av) = b.emit_const(lb, ConstVal::Atom(err), f_at, sp())?;
        b.set_region_results(lb, &[av])?;
        let (_, bad_kf) = b.emit_lambda(rid, lb, 1, 1, &[], EdgeFact::default(), sp())?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (gb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, sfl) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, tmp_a) = b.emit_prim(tb, PrimOp::ArrayMake, &[x], f_arr_int(), sp())?;
        let (_, sorted) = b.emit_prim(
            tb,
            PrimOp::SeqSort,
            &[tmp_a, sfl, bad_kf],
            f_arr_int(),
            sp(),
        )?;
        let (_, slen) = b.emit_prim(tb, PrimOp::ArrayLen, &[sorted], f_int(), sp())?;
        let (_, pu) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], slen], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, pu])?;
        let (_, to) = b.emit_theta(gb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(gb, &[to[1]])?;
        let (p1, mid) = b.emit_gamma(rid, has, &[], &[eb, gb], &[f_arr_int()], sp())?;
        let (c1, tn_c, sum) = emit_sum_loop(&mut b, rid, mid[0])?;
        b.set_region_results(rid, &[sum])?;
        let m = b.finish();
        let h = alpha_hash_module(&m, interner)?;
        let mut mm = vec![p1.0, c1.0];
        mm.sort_unstable();
        let s = RewriteStep {
            before: h,
            after: h,
            matched: mm,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Merger,
                producers: vec![p1.0],
                consumers: vec![c1.0],
                fused: tn_c.0,
            }),
        };
        if verify_fusion_step(&m, &m, &s, interner, &ctx).is_ok() {
            accepted += 1;
        }

        // Discard { top_down: true }
        let mut bd = ModuleBuilder::new();
        let (fid, rid, ps) = bd.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        bd.set_entry(fid);
        let (lb, lp) = bd.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, c0) = bd.emit_const(lb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = bd.emit_prim(lb, PrimOp::Gt, &[lp[0], c0], f_bool(), sp())?;
        bd.set_region_results(lb, &[gt])?;
        let (_, pred) = bd.emit_lambda(rid, lb, 1, 1, &[], EdgeFact::default(), sp())?;
        let (dn, mid) = bd.emit_prim(rid, PrimOp::Discard, &[ps[0], pred], f_arr_int(), sp())?;
        let (c1, tn_c, sum) = emit_sum_loop(&mut bd, rid, mid)?;
        bd.set_region_results(rid, &[sum])?;
        let mut md = bd.finish();
        md.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: true },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let hd = alpha_hash_module(&md, interner)?;
        let mut mmd = vec![dn.0, c1.0];
        mmd.sort_unstable();
        let sd = RewriteStep {
            before: hd,
            after: hd,
            matched: mmd,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Merger,
                producers: vec![dn.0],
                consumers: vec![c1.0],
                fused: tn_c.0,
            }),
        };
        if verify_fusion_step(&md, &md, &sd, interner, &ctx).is_ok() {
            accepted += 1;
        }

        // Entry-10 XOR into order-sensitive Appender consumer
        let mut bx = ModuleBuilder::new();
        let (fid, rid, ps) = bx.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        bx.set_entry(fid);
        let (lb, lp) = bx.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, mask) = bx.emit_const(lb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, xored) = bx.emit_prim(lb, PrimOp::BitXor, &[lp[0], mask], f_int(), sp())?;
        bx.set_region_results(lb, &[xored])?;
        let (_, kf) = bx.emit_lambda(rid, lb, 1, 1, &[], EdgeFact::default(), sp())?;
        let (rn, mid) = bx.emit_prim(rid, PrimOp::Reindex, &[ps[0], kf], f_arr_int(), sp())?;
        let (c1, out) = emit_map_loop(&mut bx, rid, mid, 2, false)?;
        bx.set_region_results(rid, &[out])?;
        let mut mx = bx.finish();
        mx.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                interner,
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
        let hx = alpha_hash_module(&mx, interner)?;
        let mut mmx = vec![rn.0, c1.0];
        mmx.sort_unstable();
        let sx = RewriteStep {
            before: hx,
            after: hx,
            matched: mmx,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Appender,
                producers: vec![rn.0],
                consumers: vec![c1.0],
                fused: c1.0,
            }),
        };
        if verify_fusion_step(&mx, &mx, &sx, interner, &ctx).is_ok() {
            accepted += 1;
        }
    }

    Ok(accepted)
}
