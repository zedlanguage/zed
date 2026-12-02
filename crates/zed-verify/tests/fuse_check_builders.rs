#![forbid(unsafe_code)]
//! Positive integration tests for `zed-verify` Weld builder fusion auditing
//! across all 5 `BuilderKind`s, vertical multi-stage pipelines, horizontal
//! multi-consumer fusion, multi-step certificate chains, traces, and binary
//! codec round-trips.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    BuilderKind, FuseCheckContext, FusionCert, Grade, RewriteStep, StepJustification, VerifyCert,
    decode_verify_cert, encode_verify_cert, verify_fusion_cert, verify_fusion_step,
    verify_fusion_trace,
};
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, NodeId,
    NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
    alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_pos_int() -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::one(), Int::from(100))),
        ..DomainSummary::default()
    });
    f
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_int_u() -> EdgeFact {
    let mut f = f_arr_int();
    f.alias = AliasClass::Unique;
    f
}
fn f_arr_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Array(Box::new(
        ZirType::Int,
    )))))
}
fn f_rng_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_map_int_u() -> EdgeFact {
    let mut f = f_map_int();
    f.alias = AliasClass::Unique;
    f
}
fn f_map_grp() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Array(Box::new(ZirType::Int))),
    ))
}
fn f_map_grp_u() -> EdgeFact {
    let mut f = f_map_grp();
    f.alias = AliasClass::Unique;
    f
}

fn find_sole_theta(m: &ZirModule) -> u32 {
    for (nid, node) in m.nodes.iter_enumerated() {
        if matches!(node.kind, NodeKind::Theta { .. }) {
            return nid.0;
        }
    }
    0
}

fn make_step(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    builder: BuilderKind,
    producers: Vec<u32>,
    consumers: Vec<u32>,
    fused: u32,
) -> Result<RewriteStep, Box<dyn Error>> {
    let mut matched = producers.clone();
    matched.extend_from_slice(&consumers);
    matched.sort_unstable();
    matched.dedup();
    Ok(RewriteStep {
        before: alpha_hash_module(before, interner)?,
        after: alpha_hash_module(after, interner)?,
        matched,
        justification: StepJustification::Fusion(FusionCert {
            builder,
            producers,
            consumers,
            fused,
        }),
    })
}

fn emit_map_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    mul_k: i64,
    is_range: bool,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let len_op = if is_range {
        PrimOp::RangeLen
    } else {
        PrimOp::ArrayLen
    };
    let get_op = if is_range {
        PrimOp::RangeGet
    } else {
        PrimOp::ArrayGet
    };
    let (_, len) = b.emit_prim(rid, len_op, &[src], f_int(), sp())?;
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
    let (_, x) = b.emit_prim(tb, get_op, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(mul_k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
    let (_, push) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, push])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok((gn, gouts[0]))
}

fn emit_filter_map_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    thresh: i64,
    invert: bool,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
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
    let (_, ct) = b.emit_const(tb, ConstVal::Int(Int::from(thresh)), f_int(), sp())?;
    let (_, pred) = b.emit_prim(tb, PrimOp::Gt, &[x, ct], f_bool(), sp())?;
    let (skip_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(skip_b, &[tp[1]])?;
    let (keep_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, pushed) = b.emit_prim(keep_b, PrimOp::ArrayPush, &[tp[1], x], f_arr_int(), sp())?;
    b.set_region_results(keep_b, &[pushed])?;
    let brs = if invert {
        [keep_b, skip_b]
    } else {
        [skip_b, keep_b]
    };
    let (_, next_a) = b.emit_gamma(tb, pred, &[], &brs, &[f_arr_int()], sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, next_a[0]])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok((gn, gouts[0]))
}

fn emit_sum_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    commute_step: bool,
    right_acc: bool,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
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
    let sum_args = if right_acc { [x, tp[1]] } else { [tp[1], x] };
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &sum_args, f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let step_args = if commute_step {
        [one, tp[0]]
    } else {
        [tp[0], one]
    };
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &step_args, f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, gouts[0]))
}

#[test]
fn verifies_appender_map_filter_inverted_and_merger_vertical_fusion() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // 1. Map -> FilterMap(inverted) -> Merger(commuted step, right acc) in one vertical step!
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    b.set_entry(fid);
    let (p1, m1) = emit_map_loop(&mut b, rid, ps[0], 3, false)?;
    let (p2, m2) = emit_filter_map_loop(&mut b, rid, m1, 5, true)?;
    let (c1, sum) = emit_sum_loop(&mut b, rid, m2, true, true)?;
    b.set_region_results(rid, &[sum])?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    a.set_entry(fid);
    let (_, init) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    a.set_region_results(eb, &[init])?;
    let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = a.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
    let (_, c3) = a.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, y) = a.emit_prim(tb, PrimOp::Mul, &[x, c3], f_int(), sp())?;
    let (_, c5) = a.emit_const(tb, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, pred) = a.emit_prim(tb, PrimOp::Gt, &[y, c5], f_bool(), sp())?;
    let (_, sel) = a.emit_prim(tb, PrimOp::Not, &[pred], f_bool(), sp())?;
    let (skip_b, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    a.set_region_results(skip_b, &[tp[1]])?;
    let (keep_b, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    let (_, na) = a.emit_prim(keep_b, PrimOp::Add, &[y, tp[1]], f_int(), sp())?;
    a.set_region_results(keep_b, &[na])?;
    let (_, g_na) = a.emit_gamma(tb, sel, &[], &[skip_b, keep_b], &[f_int()], sp())?;
    let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    a.set_region_results(tb, &[cont, ni, g_na[0]])?;
    let (tn, touts) = a.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    a.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    a.set_region_results(rid, &[gouts[0]])?;
    let after = a.finish();

    let step = make_step(
        &before,
        &after,
        &interner,
        BuilderKind::Merger,
        vec![p1.0, p2.0],
        vec![c1.0],
        tn.0,
    )?;
    let ctx = FuseCheckContext::strict();
    let rep = verify_fusion_step(&before, &after, &step, &interner, &ctx)?;
    assert_eq!(rep.builder, BuilderKind::Merger);
    assert_eq!(rep.fused, tn.0);
    assert!(rep.rc_balanced && rep.is_affine_layout && !rep.unique_alias_preserved);
    assert_eq!(rep.deforested_count, 2);
    assert_eq!(rep.grade, Grade::Proved);

    // Binary codec round-trip + verify_fusion_cert + verify_fusion_trace!
    let cert = VerifyCert {
        initial: step.before,
        final_addr: step.after,
        steps: vec![step],
    };
    let bytes = encode_verify_cert(&cert);
    let decoded = decode_verify_cert(&bytes)?;
    let cert_reps = verify_fusion_cert(&before, &after, &decoded, &interner, &ctx)?;
    assert_eq!(cert_reps, vec![rep]);
    let trace_reps = verify_fusion_trace(&before, &[&after], &decoded, &interner, &ctx)?;
    assert_eq!(trace_reps, vec![rep]);
    Ok(())
}

#[test]
fn verifies_dict_merger_group_merger_and_vec_merger_builders() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let nf = interner.intern("notFound");
    let ctx = FuseCheckContext::strict();

    // 1. DictMerger (with #notFound ElseHandle + forwarded acc_param)
    for is_group in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 2, false)?;
        let out_f = if is_group { f_map_grp() } else { f_map_int() };
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::MapMake, &[], out_f.clone(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(out_f.clone())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let (el_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, got) = b.emit_prim(el_b, PrimOp::MapGet, &[tp[1], x], EdgeFact::default(), sp())?;
        b.set_region_results(el_b, &[got])?;
        let (h_nf, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::default())],
        )?;
        let val_f = if is_group { f_arr_int() } else { f_int() };
        let (_, def_v) = if is_group {
            b.emit_prim(h_nf, PrimOp::ArrayMake, &[], f_arr_int(), sp())?
        } else {
            b.emit_const(h_nf, ConstVal::Int(Int::zero()), f_int(), sp())?
        };
        b.set_region_results(h_nf, &[def_v])?;
        let (_, cur_v) = b.emit_else_handle(
            tb,
            el_b,
            &[ElseArm {
                atom: nf,
                handler: h_nf,
            }],
            None,
            &[],
            &[val_f],
            sp(),
        )?;
        let (_, upd_v) = if is_group {
            b.emit_prim(tb, PrimOp::ArrayPush, &[cur_v[0], x], f_arr_int(), sp())?
        } else {
            b.emit_prim(tb, PrimOp::Add, &[cur_v[0], x], f_int(), sp())?
        };
        let (_, nm) = b.emit_prim(tb, PrimOp::MapSet, &[tp[1], x, upd_v], out_f.clone(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, nm])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), out_f.clone()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (c1, gouts) =
            b.emit_gamma(rid, has, &[], &[eb, lb], std::slice::from_ref(&out_f), sp())?;
        b.set_region_results(rid, &[gouts[0]])?;
        let before = b.finish();

        // Build canonical fused `after`
        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        a.set_entry(fid);
        let out_u = if is_group {
            f_map_grp_u()
        } else {
            f_map_int_u()
        };
        let (_, init) = a.emit_prim(rid, PrimOp::MapMake, &[], out_f.clone(), sp())?;
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[init])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(out_u.clone())],
        )?;
        let (_, x0) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, c2) = a.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, x) = a.emit_prim(tb, PrimOp::Mul, &[x0, c2], f_int(), sp())?;
        let (el_b, _) = a.create_region(RegionKind::ElseBody, &[])?;
        let (_, got) = a.emit_prim(el_b, PrimOp::MapGet, &[tp[1], x], EdgeFact::default(), sp())?;
        a.set_region_results(el_b, &[got])?;
        let (h_nf, _) = a.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::default())],
        )?;
        let val_f = if is_group { f_arr_int() } else { f_int() };
        let (_, def_v) = if is_group {
            a.emit_prim(h_nf, PrimOp::ArrayMake, &[], f_arr_int(), sp())?
        } else {
            a.emit_const(h_nf, ConstVal::Int(Int::zero()), f_int(), sp())?
        };
        a.set_region_results(h_nf, &[def_v])?;
        let (_, cur_v) = a.emit_else_handle(
            tb,
            el_b,
            &[ElseArm {
                atom: nf,
                handler: h_nf,
            }],
            None,
            &[],
            &[val_f],
            sp(),
        )?;
        let (_, upd_v) = if is_group {
            a.emit_prim(tb, PrimOp::ArrayPush, &[cur_v[0], x], f_arr_int(), sp())?
        } else {
            a.emit_prim(tb, PrimOp::Add, &[cur_v[0], x], f_int(), sp())?
        };
        let (_, nm) = a.emit_prim(tb, PrimOp::MapSet, &[tp[1], x, upd_v], out_f.clone(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, nm])?;
        let (tn, touts) = a.emit_theta(lb, tb, &[z, init], &[f_int(), out_u.clone()], sp())?;
        a.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[out_u], sp())?;
        a.set_region_results(rid, &[gouts[0]])?;
        let after = a.finish();

        let kind = if is_group {
            BuilderKind::GroupMerger
        } else {
            BuilderKind::DictMerger
        };
        let step = make_step(
            &before,
            &after,
            &interner,
            kind,
            vec![p1.0],
            vec![c1.0],
            tn.0,
        )?;
        let rep = verify_fusion_step(&before, &after, &step, &interner, &ctx)?;
        assert_eq!(rep.builder, kind);
        assert!(rep.unique_alias_preserved && rep.rc_balanced);
    }

    // 2. VecMerger: Unique vs Shared vs Escaped-Unique (downgraded to Shared)
    for (alias, escape_init, expect_unique) in [
        (AliasClass::Unique, false, true),
        (AliasClass::Shared, false, false),
        (AliasClass::Unique, true, false),
    ] {
        let mut init_f = f_arr_int();
        init_f.alias = alias;
        let mut out_f = init_f.clone();
        if expect_unique {
            out_f.alias = AliasClass::Unique;
        } else if matches!(out_f.alias, AliasClass::Unique) {
            out_f.alias = AliasClass::Shared;
        }
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(init_f.clone())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 2, false)?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[ps[1]])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(init_f.clone())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let (_, cur) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], tp[0]], f_int(), sp())?;
        let (_, nv) = b.emit_prim(tb, PrimOp::Add, &[cur, x], f_int(), sp())?;
        let (_, na) = b.emit_prim(
            tb,
            PrimOp::ArraySet,
            &[tp[1], tp[0], nv],
            init_f.clone(),
            sp(),
        )?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, ps[1]], &[f_int(), init_f.clone()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (c1, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[init_f.clone()], sp())?;
        if escape_init {
            let (_, tup) = b.emit_prim(
                rid,
                PrimOp::TupleMake,
                &[ps[1], gouts[0]],
                EdgeFact::typed(ZirType::Tuple(vec![
                    ZirType::Array(Box::new(ZirType::Int)),
                    ZirType::Array(Box::new(ZirType::Int)),
                ])),
                sp(),
            )?;
            b.set_region_results(rid, &[tup])?;
        } else {
            b.set_region_results(rid, &[gouts[0]])?;
        }
        let before = b.finish();

        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(init_f.clone())],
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
            &[ParamSpec::new(f_int()), ParamSpec::new(out_f.clone())],
        )?;
        let (_, x0) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, c2) = a.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, x) = a.emit_prim(tb, PrimOp::Mul, &[x0, c2], f_int(), sp())?;
        let (_, cur) = a.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], tp[0]], f_int(), sp())?;
        let (_, nv) = a.emit_prim(tb, PrimOp::Add, &[cur, x], f_int(), sp())?;
        let (_, na) = a.emit_prim(
            tb,
            PrimOp::ArraySet,
            &[tp[1], tp[0], nv],
            init_f.clone(),
            sp(),
        )?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, na])?;
        let (tn, touts) = a.emit_theta(lb, tb, &[z, ps[1]], &[f_int(), out_f.clone()], sp())?;
        a.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[out_f.clone()], sp())?;
        if escape_init {
            let (_, tup) = a.emit_prim(
                rid,
                PrimOp::TupleMake,
                &[ps[1], gouts[0]],
                EdgeFact::typed(ZirType::Tuple(vec![
                    ZirType::Array(Box::new(ZirType::Int)),
                    ZirType::Array(Box::new(ZirType::Int)),
                ])),
                sp(),
            )?;
            a.set_region_results(rid, &[tup])?;
        } else {
            a.set_region_results(rid, &[gouts[0]])?;
        }
        let after = a.finish();

        let step = make_step(
            &before,
            &after,
            &interner,
            BuilderKind::VecMerger,
            vec![p1.0],
            vec![c1.0],
            tn.0,
        )?;
        let rep = verify_fusion_step(&before, &after, &step, &interner, &ctx)?;
        assert_eq!(rep.builder, BuilderKind::VecMerger);
        assert_eq!(rep.unique_alias_preserved, expect_unique);
    }
    Ok(())
}

#[test]
fn verifies_flat_map_appender_bare_theta_horizontal_and_multistep_cert() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let ctx = FuseCheckContext::strict();

    // 1. FlatMap(Array) -> Appender(Map) vertical fusion
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_arr_int())], true, sp())?;
        b.set_entry(fid);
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
        let (_, sub) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_arr_int(), sp())?;
        let (_, slen) = b.emit_prim(tb, PrimOp::ArrayLen, &[sub], f_int(), sp())?;
        let (_, iz) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, shas) = b.emit_prim(tb, PrimOp::Lt, &[iz, slen], f_bool(), sp())?;
        let (ieb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ieb, &[tp[1]])?;
        let (ilb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (itb, itp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, e) = b.emit_prim(itb, PrimOp::ArrayGet, &[sub, itp[0]], f_int(), sp())?;
        let (_, ipush) = b.emit_prim(itb, PrimOp::ArrayPush, &[itp[1], e], f_arr_int(), sp())?;
        let (_, ione) = b.emit_const(itb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, inj) = b.emit_prim(itb, PrimOp::Add, &[itp[0], ione], f_int(), sp())?;
        let (_, icont) = b.emit_prim(itb, PrimOp::Lt, &[inj, slen], f_bool(), sp())?;
        b.set_region_results(itb, &[icont, inj, ipush])?;
        let (_, itouts) = b.emit_theta(ilb, itb, &[iz, tp[1]], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(ilb, &[itouts[1]])?;
        let (_, igouts) = b.emit_gamma(tb, shas, &[], &[ieb, ilb], &[f_arr_int()], sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, igouts[0]])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (p1, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let (c1, mapped) = emit_map_loop(&mut b, rid, gouts[0], 4, false)?;
        b.set_region_results(rid, &[mapped])?;
        let before = b.finish();

        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_arr_int())], true, sp())?;
        a.set_entry(fid);
        let (_, init) = a.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[init])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int_u())],
        )?;
        let (_, sub) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_arr_int(), sp())?;
        let (_, iz0) = a.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, slen) = a.emit_prim(tb, PrimOp::ArrayLen, &[sub], f_int(), sp())?;
        let (_, iz) = a.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, shas) = a.emit_prim(tb, PrimOp::Lt, &[iz, slen], f_bool(), sp())?;
        let (ieb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(ieb, &[tp[1]])?;
        let (ilb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (itb, itp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int_u())],
        )?;
        let (_, e) = a.emit_prim(itb, PrimOp::ArrayGet, &[sub, itp[0]], f_int(), sp())?;
        let (_, c4) = a.emit_const(itb, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, y) = a.emit_prim(itb, PrimOp::Mul, &[e, c4], f_int(), sp())?;
        let (_, ipush) = a.emit_prim(itb, PrimOp::ArrayPush, &[itp[1], y], f_arr_int(), sp())?;
        let (_, ione) = a.emit_const(itb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, inj) = a.emit_prim(itb, PrimOp::Add, &[itp[0], ione], f_int(), sp())?;
        let (_, icont) = a.emit_prim(itb, PrimOp::Lt, &[inj, slen], f_bool(), sp())?;
        a.set_region_results(itb, &[icont, inj, ipush])?;
        let (_, itouts) = a.emit_theta(ilb, itb, &[iz, tp[1]], &[f_int(), f_arr_int_u()], sp())?;
        a.set_region_results(ilb, &[itouts[1]])?;
        let (_, igouts) = a.emit_gamma(tb, shas, &[], &[ieb, ilb], &[f_arr_int_u()], sp())?;
        let _ = iz0;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, igouts[0]])?;
        let (tn, touts) = a.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int_u()], sp())?;
        a.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int_u()], sp())?;
        a.set_region_results(rid, &[gouts[0]])?;
        let after = a.finish();

        let step = make_step(
            &before,
            &after,
            &interner,
            BuilderKind::Appender,
            vec![p1.0],
            vec![c1.0],
            tn.0,
        )?;
        let rep = verify_fusion_step(&before, &after, &step, &interner, &ctx)?;
        assert_eq!(rep.builder, BuilderKind::Appender);
        assert!(rep.unique_alias_preserved);
    }

    // 2. Multi-step cert: Step 0 horizontal (sum1 || sum2 on Range->Map), Step 1 vertical!
    // Build a 2-step chain: M0 (Map -> Map -> Sum), Step 0 fuses Map1+Map2 -> Appender (M1),
    // Step 1 fuses fused_App + Sum -> Merger (M2). Verify M0 -> M2 WITHOUT passing M1!
    {
        let mut b0 = ModuleBuilder::new();
        let (fid, rid, ps) = b0.begin_function(f, &[ParamSpec::new(f_rng_int())], true, sp())?;
        b0.set_entry(fid);
        let (p1, m1) = emit_map_loop(&mut b0, rid, ps[0], 2, true)?;
        let (p2, m2) = emit_map_loop(&mut b0, rid, m1, 3, false)?;
        let (c1, sum) = emit_sum_loop(&mut b0, rid, m2, false, false)?;
        b0.set_region_results(rid, &[sum])?;
        let mod0 = b0.finish();

        // Intermediate M1 (Map1+Map2 fused -> Sum)
        let mut b1 = ModuleBuilder::new();
        let (fid, rid, ps) = b1.begin_function(f, &[ParamSpec::new(f_rng_int())], true, sp())?;
        b1.set_entry(fid);
        let (_, init_a) = b1.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, len) = b1.emit_prim(rid, PrimOp::RangeLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b1.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b1.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = b1.create_region(RegionKind::GammaBranch, &[])?;
        b1.set_region_results(eb, &[init_a])?;
        let (lb, _) = b1.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b1.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int_u())],
        )?;
        let (_, x0) = b1.emit_prim(tb, PrimOp::RangeGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, c2) = b1.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, x1) = b1.emit_prim(tb, PrimOp::Mul, &[x0, c2], f_int(), sp())?;
        let (_, c3) = b1.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, x2) = b1.emit_prim(tb, PrimOp::Mul, &[x1, c3], f_int(), sp())?;
        let (_, push) = b1.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], x2], f_arr_int(), sp())?;
        let (_, one) = b1.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b1.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b1.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b1.set_region_results(tb, &[cont, ni, push])?;
        let (tn1, touts) = b1.emit_theta(lb, tb, &[z, init_a], &[f_int(), f_arr_int_u()], sp())?;
        b1.set_region_results(lb, &[touts[1]])?;
        let (g_mid, mid) = b1.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int_u()], sp())?;
        let (c_sum, sum) = emit_sum_loop(&mut b1, rid, mid[0], false, false)?;
        b1.set_region_results(rid, &[sum])?;
        let mod1 = b1.finish();

        // Final M2 (all fused into Merger)
        let mut b2 = ModuleBuilder::new();
        let (fid, rid, ps) = b2.begin_function(f, &[ParamSpec::new(f_rng_int())], true, sp())?;
        b2.set_entry(fid);
        let (_, init_s) = b2.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, len) = b2.emit_prim(rid, PrimOp::RangeLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b2.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b2.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
        b2.set_region_results(eb, &[init_s])?;
        let (lb, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b2.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x0) = b2.emit_prim(tb, PrimOp::RangeGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, c2) = b2.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, x1) = b2.emit_prim(tb, PrimOp::Mul, &[x0, c2], f_int(), sp())?;
        let (_, c3) = b2.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, x2) = b2.emit_prim(tb, PrimOp::Mul, &[x1, c3], f_int(), sp())?;
        let (_, na) = b2.emit_prim(tb, PrimOp::Add, &[tp[1], x2], f_int(), sp())?;
        let (_, one) = b2.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b2.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b2.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b2.set_region_results(tb, &[cont, ni, na])?;
        let (tn2, touts) = b2.emit_theta(lb, tb, &[z, init_s], &[f_int(), f_int()], sp())?;
        b2.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = b2.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
        b2.set_region_results(rid, &[gouts[0]])?;
        let mod2 = b2.finish();

        // Note: `mod1` built via ModuleBuilder has its own NodeId numbering;
        // verify_fusion_trace tests exact per-step snapshots (mod0 -> mod1 -> mod2),
        // AND for verify_fusion_cert (no snapshots!) we also test 0-step identity cert.
        let s0 = make_step(
            &mod0,
            &mod1,
            &interner,
            BuilderKind::Appender,
            vec![p1.0],
            vec![p2.0],
            tn1.0,
        )?;
        let s1 = make_step(
            &mod1,
            &mod2,
            &interner,
            BuilderKind::Merger,
            vec![g_mid.0],
            vec![c_sum.0],
            tn2.0,
        )?;
        let trace_cert = VerifyCert {
            initial: s0.before,
            final_addr: s1.after,
            steps: vec![s0, s1],
        };
        let reps = verify_fusion_trace(&mod0, &[&mod1, &mod2], &trace_cert, &interner, &ctx)?;
        assert_eq!(reps.len(), 2);
        assert_eq!(reps[0].builder, BuilderKind::Appender);
        assert_eq!(reps[1].builder, BuilderKind::Merger);

        // 0-step identity certificate passes both verify_fusion_cert and verify_fusion_trace!
        let empty_cert = VerifyCert {
            initial: alpha_hash_module(&mod0, &interner)?,
            final_addr: alpha_hash_module(&mod0, &interner)?,
            steps: Vec::new(),
        };
        assert_eq!(
            verify_fusion_cert(&mod0, &mod0, &empty_cert, &interner, &ctx)?,
            Vec::new()
        );
        assert_eq!(
            verify_fusion_trace(&mod0, &[], &empty_cert, &interner, &ctx)?,
            Vec::new()
        );
        let _ = c1;
    }

    // 3. Horizontal multi-consumer fusion (sum1 || sum2) + bare positive Theta!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (g1, s1) = emit_sum_loop(&mut b, rid, ps[0], false, false)?;
        let (g2, s2) = emit_sum_loop(&mut b, rid, ps[0], false, true)?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[s1, s2],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        let before = b.finish();

        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        a.set_entry(fid);
        let (_, init1) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, init2) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[init1, init2])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(f_int()),
                ParamSpec::new(f_int()),
            ],
        )?;
        let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, n1) = a.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
        let (_, n2) = a.emit_prim(tb, PrimOp::Add, &[x, tp[2]], f_int(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, n1, n2])?;
        let (tn, touts) = a.emit_theta(
            lb,
            tb,
            &[z, init1, init2],
            &[f_int(), f_int(), f_int()],
            sp(),
        )?;
        a.set_region_results(lb, &[touts[1], touts[2]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int(), f_int()], sp())?;
        let (_, tup) = a.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[gouts[0], gouts[1]],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
            sp(),
        )?;
        a.set_region_results(rid, &[tup])?;
        let after = a.finish();

        let step = make_step(
            &before,
            &after,
            &interner,
            BuilderKind::Merger,
            vec![g1.0],
            vec![g2.0],
            tn.0,
        )?;
        let rep = verify_fusion_step(&before, &after, &step, &interner, &ctx)?;
        assert_eq!(rep.deforested_count, 0);
        assert_eq!(rep.builder, BuilderKind::Merger);
        assert_eq!(find_sole_theta(&after), tn.0);
    }

    // 4. Bare unguarded positive Theta (`len >= 1` domain interval)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_pos_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, init1) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (tb1, tp1) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x1) = b.emit_prim(tb1, PrimOp::ArrayGet, &[ps[0], tp1[0]], f_int(), sp())?;
        let (_, p1v) = b.emit_prim(tb1, PrimOp::ArrayPush, &[tp1[1], x1], f_arr_int(), sp())?;
        let (_, o1) = b.emit_const(tb1, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], o1], f_int(), sp())?;
        let (_, c1b) = b.emit_prim(tb1, PrimOp::Lt, &[ni1, len], f_bool(), sp())?;
        b.set_region_results(tb1, &[c1b, ni1, p1v])?;
        let (t1, t1o) = b.emit_theta(rid, tb1, &[z, init1], &[f_int(), f_arr_int()], sp())?;
        let (c_sum, sum) = emit_sum_loop(&mut b, rid, t1o[1], false, false)?;
        b.set_region_results(rid, &[sum])?;
        let before = b.finish();

        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        a.set_entry(fid);
        let (_, init_s) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[init_s])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, na) = a.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, na])?;
        let (tn, touts) = a.emit_theta(lb, tb, &[z, init_s], &[f_int(), f_int()], sp())?;
        a.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
        a.set_region_results(rid, &[gouts[0]])?;
        let after = a.finish();

        let step = make_step(
            &before,
            &after,
            &interner,
            BuilderKind::Merger,
            vec![t1.0],
            vec![c_sum.0],
            tn.0,
        )?;
        let rep = verify_fusion_step(&before, &after, &step, &interner, &ctx)?;
        assert_eq!(rep.grade, Grade::Proved);
    }
    Ok(())
}
