//! Rust-to-Zed differential parity for `zed/selfhost/zir/` runtime-IR subsystems: theta loop plans,
//! frame-window plans, reuse-loop/TRMC plans, stream plans (Wave-2A scope/port/index fixes),
//! must-consume port validation, interval sets, niches, CPU tier masks, keypath fact indices, legacy
//! ZirGraph lifting, and a second independent 4-way stripped AOT ELF (< 1 MB) check.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/glues.rs"]
mod glues;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/helpers.rs"]
mod helpers;

use corpus::{Oracle, bytes_val, chain_module, hex};
use glues::{
    FRAMES_FMT_DEFS, FRAMES_INTERP_DEFS, FRAMES_INTERP_IMPORTS, FRAMES_LOWER_DEFS,
    FRAMES_LOWER_IMPORTS, FRAMES_REF_DEFS, FRAMES_REF_IMPORTS, REUSE_LOOP_CODEC_DEFS,
    REUSE_LOOP_CODEC_IMPORTS, REUSE_LOOP_PLAN_DEFS, REUSE_LOOP_PLAN_IMPORTS,
};
use helpers::{TestRes, assert_4way_and_elf};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::Span;
use zed_zir::intrinsics::cpu_feat;
use zed_zir::intrinsics_tiers::{CpuTierSpec, TargetArch, required_feature_mask};
use zed_zir::layout::{LayoutDim, LayoutMode, ZirLayout, eval_layout_offset};
use zed_zir::validate::{MustConsumeSpec, validate_must_consume};
use zed_zir::{
    CanonicalNicheContext, ConstVal, EdgeFact, FrameAccessKind, FrameEvalInput, FrameEvalVal,
    FrameWindowPlan, IntrinsicId, ModuleBuilder, OrderTag, ParamSpec, PrimOp, RegionKind,
    StreamEffect, StreamMapOp, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
    TestIntervalSetSpec, ThetaEvalInput, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind,
    ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ThetaStepLocalSpec, ThetaStopKind,
    ThetaStopSpec, ThetaVal, ValueHoleNode, ValueHoleOp, ValueHoleProgram, WaveScopeDepth,
    ZirEdgeInvertibility, ZirGraph, ZirInterval, ZirModule, ZirNode, ZirOp, ZirRegion, ZirType,
    classify_canonical_niche, compute_stream_plan_digest, decode_binary, decode_stream_plan,
    encode_binary, encode_frame_window_plan, encode_reuse_loop_plan, encode_stream_plan,
    encode_theta_plan, eval_frame_plan_ref, eval_lowered_frame_zir, eval_lowered_theta_zir,
    eval_theta_plan_ref, eval_trmc_reference, eval_trmc_value_hole, lower_frame_window_to_zir,
    lower_theta_plan_to_zir, plan_reuse_loop, validate_stream_plan, value_fact_addr,
    verify_reuse_loop_plan, zir_intervals_union,
};

fn glue(imports: &str, defs: &str) -> String {
    format!(
        "//! Runtime-IR differential probes for the `zir` port.\n{imports}\n{defs}\n\
         /// Entry point required by the workspace loader.\nmain() -> int {{\n  1\n}}\n"
    )
}

const THETA_IMPORTS: &str = r#"
import hash.error.{hash_byte_to_hex};
import intern.interner.{interner_new};
import num.error.{int_dec_str};
import zir.builder.{builder_finish, builder_new};
import zir.theta_codec.{decode_theta_plan, encode_theta_plan};
import zir.theta_eval.{eval_theta_plan_ref};
import zir.theta_eval_types.{ThetaEvalInput, ThetaEvalResult, ThetaVal};
import zir.theta_interp.{eval_lowered_theta_zir};
import zir.theta_lower_plan.{lower_theta_plan_to_zir};
"#;

const THETA_DEFS: &str = r#"
bhex(bs: [int]) -> Utf8String = loop i {
  initial .out = "";
  while i < bs.len;
  out' = out ++ hash_byte_to_hex(bs[i] else #outOfBounds -> 0);
}.out;

tval_s(v: ThetaVal) -> Utf8String = match v {
  #unit -> "u",
  #int(x) -> "i" ++ int_dec_str(x),
  #bool(b) -> if b then "t" else "f",
  #intArray(xs) -> "arr" ++ int_dec_str(xs.len),
  #skippedByBreak -> "skip",
  #frameOutOfBounds -> "oob",
  #atom(c) -> "a" ++ int_dec_str(c),
};

tres_s(r: ThetaEvalResult) -> Utf8String = {
  gs = loop i {
    initial .out = "";
    while i < r.final_gen_vars.len;
    out' = out ++ tval_s(r.final_gen_vars[i] else #outOfBounds -> #int(0)) ++ ",";
  }.out;
  int_dec_str(r.steps_executed) ++ ":" ++ gs
};

/// Decodes a `ThetaLoopPlan` and compares codec round-trip and reference evaluation.
probe_theta_ref(wire: [int]) -> Utf8String = match decode_theta_plan(wire, interner_new()) {
  #err(_) -> "dec_err",
  (it, plan) -> {
    rt = bhex(encode_theta_plan(plan, it));
    inp = ThetaEvalInput(
      init_gen_vars: [#int(10), #int(1)],
      bound: 5,
      while_limit: #some(4),
      until_limit: #none,
      break_triggers: [],
      guard_atom: #none,
      max_steps: 64,
    );
    ev = match eval_theta_plan_ref(plan, inp) { #err(_) -> "ev_err", #ok(r) -> tres_s(r) };
    rt ++ "|" ++ ev
  },
};
"#;

const THETA_LOWER_DEFS: &str = r#"
/// Decodes a `ThetaLoopPlan`, lowers to ZIR, and compares lowered digest and VM execution.
probe_theta_lower(wire: [int]) -> Utf8String = match decode_theta_plan(wire, interner_new()) {
  #err(_) -> "dec_err",
  (it, plan) -> {
    inp = ThetaEvalInput(
      init_gen_vars: [#int(10), #int(1)],
      bound: 5,
      while_limit: #some(4),
      until_limit: #none,
      break_triggers: [],
      guard_atom: #none,
      max_steps: 64,
    );
    match lower_theta_plan_to_zir(builder_finish(builder_new()), plan, it) {
      #err(_) -> "lo_err",
      (m, _, bundle) -> {
        vm = match eval_lowered_theta_zir(m, bundle, inp) { #err(_) -> "vm_err", r -> tres_s(r) };
        bundle.digest.to_hex ++ "|" ++ vm
      },
    }
  },
};
"#;

fn make_theta_fixture() -> (ThetaLoopPlan, Interner, ThetaEvalInput) {
    let mut it = Interner::new();
    let plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![
            ThetaGenVarSpec {
                slot: 0,
                ty: ZirType::Int,
                local: false,
                carry_forward: false,
                max_lookback: 1,
                retention: ThetaRetentionSpec::FixedRing(2),
                may_carry_skipped_sentinel: false,
                debug_name: Some(it.intern("a")),
            },
            ThetaGenVarSpec {
                slot: 1,
                ty: ZirType::Int,
                local: false,
                carry_forward: true,
                max_lookback: 0,
                retention: ThetaRetentionSpec::FixedRing(2),
                may_carry_skipped_sentinel: false,
                debug_name: Some(it.intern("b")),
            },
        ],
        vec![ThetaStepLocalSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            checkpoint_level: None,
            skippable: false,
            skipped_sentinel_atom: None,
            key_only: false,
            debug_name: Some(it.intern("s0")),
        }],
        vec![ThetaStopSpec {
            kind: ThetaStopKind::WhileBefore,
            is_presburger: false,
            can_bubble_atom: false,
            reads_primed: false,
        }],
        Vec::new(),
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 0,
            has_upper_bound: true,
        },
        Some(2),
        ThetaKeyOnlySplit::default(),
        false,
        None,
        Span::synthetic(),
        &it,
    );
    let inp = ThetaEvalInput {
        init_gen_vars: vec![ThetaVal::Int(10), ThetaVal::Int(1)],
        bound: 5,
        while_limit: Some(4),
        until_limit: None,
        break_triggers: Vec::new(),
        guard_atom: None,
        max_steps: 64,
    };
    (plan, it, inp)
}

fn fmt_theta_res(r: &zed_zir::ThetaEvalResult) -> String {
    let gs: String = r
        .final_gen_vars
        .iter()
        .map(|v| match v {
            ThetaVal::Unit => "u,".to_owned(),
            ThetaVal::Int(x) => format!("i{x},"),
            ThetaVal::Bool(b) => if *b { "t," } else { "f," }.to_owned(),
            ThetaVal::Atom(c) => format!("a{c},"),
            ThetaVal::IntArray(xs) => format!("arr{},", xs.len()),
            ThetaVal::SkippedByBreak => "skip,".to_owned(),
            ThetaVal::OutOfBounds => "oob,".to_owned(),
        })
        .collect();
    format!("{}:{gs}", r.steps_executed)
}

#[test]
fn differential_theta_codec_and_ref_eval() -> TestRes {
    let o = Oracle::compile("theta_ref", &glue(THETA_IMPORTS, THETA_DEFS))?;
    let (plan, it, inp) = make_theta_fixture();
    let wire = encode_theta_plan(&plan, &it);
    let ev = fmt_theta_res(&eval_theta_plan_ref(&plan, &inp)?);
    let want = format!("{}|{ev}", hex(&wire));
    assert_eq!(
        o.call("probe_theta_ref", &[bytes_val(&wire)])?,
        Value::Str(want)
    );
    Ok(())
}

#[test]
fn differential_theta_lower_and_interp() -> TestRes {
    let head_end = THETA_DEFS
        .find("probe_theta_ref(")
        .ok_or("missing probe_theta_ref")?;
    let defs = format!("{}\n{THETA_LOWER_DEFS}", &THETA_DEFS[..head_end]);
    let o = Oracle::compile("theta_lower", &glue(THETA_IMPORTS, &defs))?;
    let (plan, mut it, inp) = make_theta_fixture();
    let wire = encode_theta_plan(&plan, &it);
    let mut m = ZirModule::new();
    let bundle = lower_theta_plan_to_zir(&mut m, &plan, &mut it)?;
    let vm = fmt_theta_res(&eval_lowered_theta_zir(&m, &bundle, &inp)?);
    let want = format!("{}|{vm}", bundle.digest.to_hex());
    assert_eq!(
        o.call("probe_theta_lower", &[bytes_val(&wire)])?,
        Value::Str(want)
    );
    Ok(())
}

fn make_frames_fixture()
-> Result<(FrameWindowPlan, Interner, FrameEvalInput), Box<dyn std::error::Error>> {
    let mut it = Interner::new();
    let theta = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![
            ThetaGenVarSpec {
                slot: 0,
                ty: ZirType::Int,
                local: false,
                carry_forward: false,
                max_lookback: 0,
                retention: ThetaRetentionSpec::FixedRing(4),
                may_carry_skipped_sentinel: false,
                debug_name: Some(it.intern("v0")),
            },
            ThetaGenVarSpec {
                slot: 1,
                ty: ZirType::Int,
                local: false,
                carry_forward: false,
                max_lookback: 1,
                retention: ThetaRetentionSpec::FixedRing(4),
                may_carry_skipped_sentinel: false,
                debug_name: Some(it.intern("v1")),
            },
        ],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::ExactConst(4),
        Some(4),
        ThetaKeyOnlySplit::default(),
        false,
        None,
        Span::synthetic(),
        &it,
    );
    let plan = FrameWindowPlan::from_theta_plan(
        &theta,
        &[
            (
                1,
                FrameAccessKind::RelativeLookback { dist: 1 },
                1,
                Span::synthetic(),
            ),
            (
                1,
                FrameAccessKind::AbsoluteIndex { gen_index: 0 },
                0,
                Span::synthetic(),
            ),
        ],
        &it,
    )?;
    let inp = FrameEvalInput {
        n_steps: 4,
        init_seed: 1,
        break_at: None,
        sentinels: vec![vec![], vec![100]],
        slice_k: 2,
    };
    Ok((plan, it, inp))
}

fn fmt_frame_res(r: &zed_zir::FrameEvalResult) -> String {
    let ls: String = r.latest.iter().map(|x| format!("{x},")).collect();
    let ac: String = r
        .access_results
        .iter()
        .map(|v| match v {
            FrameEvalVal::Int(x) => format!("i{x},"),
            FrameEvalVal::Slice(xs) => format!("s{},", xs.len()),
            FrameEvalVal::OutOfBounds => "oob,".to_owned(),
        })
        .collect();
    format!("{}:{}:{ls}:{ac}", r.total_committed, r.frames_len)
}

#[test]
fn differential_frames_codec_and_ref_eval() -> TestRes {
    let o = Oracle::compile(
        "frames_ref",
        &glue(
            FRAMES_REF_IMPORTS,
            &format!("{FRAMES_FMT_DEFS}{FRAMES_REF_DEFS}"),
        ),
    )?;
    let (plan, it, inp) = make_frames_fixture()?;
    let wire = encode_frame_window_plan(&plan, &it);
    let ev = fmt_frame_res(&eval_frame_plan_ref(&plan, &inp)?);
    let want = format!("{}|1|{ev}", hex(&wire));
    assert_eq!(
        o.call("probe_frames_ref", &[bytes_val(&wire)])?,
        Value::Str(want)
    );
    Ok(())
}

#[test]
fn differential_frames_lower() -> TestRes {
    let o = Oracle::compile(
        "frames_lower",
        &glue(FRAMES_LOWER_IMPORTS, FRAMES_LOWER_DEFS),
    )?;
    let (plan, mut it, _) = make_frames_fixture()?;
    let wire = encode_frame_window_plan(&plan, &it);
    let (m, bundle) = lower_frame_window_to_zir(&plan, &mut it)?;
    assert!(bundle.verify_digest(&m, &it));
    let want = format!(
        "1|{}|{}|{}",
        bundle.digest.to_hex(),
        m.funcs.len(),
        m.nodes.len()
    );
    assert_eq!(
        o.call("probe_frames_lower", &[bytes_val(&wire)])?,
        Value::Str(want)
    );
    Ok(())
}

#[test]
fn differential_frames_interp() -> TestRes {
    let o = Oracle::compile(
        "frames_interp",
        &glue(
            FRAMES_INTERP_IMPORTS,
            &format!("{FRAMES_FMT_DEFS}{FRAMES_INTERP_DEFS}"),
        ),
    )?;
    let (plan, mut it, inp) = make_frames_fixture()?;
    let p_wire = encode_frame_window_plan(&plan, &it);
    let (m, bundle) = lower_frame_window_to_zir(&plan, &mut it)?;
    let m_wire = encode_binary(&m, &it)?;
    let want = fmt_frame_res(&eval_lowered_frame_zir(&m, &bundle, &plan, &inp)?);
    let afns = Value::Tuple(
        bundle
            .access_fns
            .iter()
            .map(|f| Value::Int(Int::from(i64::from(f.0))))
            .collect(),
    );
    let args = [
        bytes_val(&p_wire),
        bytes_val(&m_wire),
        Value::Int(Int::from(i64::from(bundle.step_fn.0))),
        afns,
        Value::Int(Int::from(i64::from(bundle.snapshot_fn.0))),
    ];
    assert_eq!(o.call("probe_frames_interp", &args)?, Value::Str(want));
    Ok(())
}

const TRMC_EVAL_IMPORTS: &str = r#"
import num.error.{int_dec_str};
import zir.reuse_loop_eval.{eval_trmc_reference, eval_trmc_value_hole};
import zir.reuse_loop_eval_types.{ValueHoleNode, ValueHoleProgram};
"#;

const TRMC_EVAL_DEFS: &str = r#"
/// Runs TRMC reference vs value-hole in-place reuse evaluator parity.
probe_trmc_eval() -> Utf8String = {
  prog = ValueHoleProgram(op: #mapAffine(2, 1), input_unique: true, frame_callable_step: true);
  r_ref = eval_trmc_reference([1, 2, 3, 4], prog);
  cells = [
    ValueHoleNode(head: 1, tail: #some(1), rc: 1),
    ValueHoleNode(head: 2, tail: #some(2), rc: 1),
    ValueHoleNode(head: 3, tail: #some(3), rc: 1),
    ValueHoleNode(head: 4, tail: #none, rc: 1),
  ];
  (_, r_ip) = eval_trmc_value_hole(cells, #some(0), prog);
  match (r_ref.outcome, r_ip.outcome) {
    (#ok(a), #ok(b)) -> int_dec_str(a.len)
      ++ ":"
      ++ int_dec_str(b.len)
      ++ ":"
      ++ int_dec_str(r_ip.stats.in_place_reuses)
      ++ ":"
      ++ int_dec_str(r_ip.stats.heap_cell_allocs),
    _ -> "terr",
  }
};
"#;

fn make_tloop_module() -> Result<(ZirModule, Interner), Box<dyn std::error::Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_tup = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        it.intern("tloop"),
        &[ParamSpec::new(f_int.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int.clone(), sp)?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int.clone(), sp)?;
    let (_, init_t) = b.emit_prim(rid, PrimOp::TupleMake, &[c0, c1], f_tup.clone(), sp)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_tup.clone()), ParamSpec::new(f_int.clone())],
    )?;
    let (_, a) = b.emit_prim(tb, PrimOp::TupleGet(0), &[tp[0]], f_int.clone(), sp)?;
    let (_, d) = b.emit_prim(tb, PrimOp::TupleGet(1), &[tp[0]], f_int.clone(), sp)?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int.clone(), sp)?;
    let (_, a2) = b.emit_prim(tb, PrimOp::Add, &[a, one], f_int.clone(), sp)?;
    let (_, nt) = b.emit_prim(tb, PrimOp::TupleMake, &[a2, d], f_tup.clone(), sp)?;
    let (_, rem) = b.emit_prim(tb, PrimOp::Sub, &[tp[1], one], f_int.clone(), sp)?;
    let (_, z) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int.clone(), sp)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Gt, &[rem, z], f_bool, sp)?;
    b.set_region_results(tb, &[cont, nt, rem])?;
    let (_, outs) = b.emit_theta(rid, tb, &[init_t, ps[0]], &[f_tup, f_int], sp)?;
    b.set_region_results(rid, &[outs[0]])?;
    Ok((b.finish(), it))
}

#[test]
fn differential_reuse_loop_plan_and_verify() -> TestRes {
    let o = Oracle::compile(
        "reuse_loop_plan",
        &glue(REUSE_LOOP_PLAN_IMPORTS, REUSE_LOOP_PLAN_DEFS),
    )?;
    let (m, it) = make_tloop_module()?;
    let (plan, rc_plan) = plan_reuse_loop(&m, &it)?;
    verify_reuse_loop_plan(&m, &rc_plan, &plan, &it)?;
    let want = format!("ok|{}", plan.digest.to_hex());
    assert_eq!(o.call_str("probe_reuse_loop_plan", &[])?, want);
    Ok(())
}

#[test]
fn differential_reuse_loop_codec() -> TestRes {
    let o = Oracle::compile(
        "reuse_loop_codec",
        &glue(REUSE_LOOP_CODEC_IMPORTS, REUSE_LOOP_CODEC_DEFS),
    )?;
    let (m, it) = make_tloop_module()?;
    let (plan, _) = plan_reuse_loop(&m, &it)?;
    let enc = encode_reuse_loop_plan(&plan);
    let want = format!("{}|{}", plan.digest.to_hex(), hex(&enc));
    assert_eq!(
        o.call("probe_reuse_loop_codec", &[bytes_val(&enc)])?,
        Value::Str(want)
    );
    Ok(())
}

#[test]
fn differential_reuse_loop_trmc_value_hole() -> TestRes {
    let o = Oracle::compile("trmc_eval", &glue(TRMC_EVAL_IMPORTS, TRMC_EVAL_DEFS))?;
    let prog = ValueHoleProgram {
        op: ValueHoleOp::MapAffine { scale: 2, bias: 1 },
        input_unique: true,
        frame_callable_step: true,
    };
    let r_ref = eval_trmc_reference(&[1, 2, 3, 4], prog);
    let mut cells = vec![
        ValueHoleNode {
            head: 1,
            tail: Some(1),
            rc: 1,
        },
        ValueHoleNode {
            head: 2,
            tail: Some(2),
            rc: 1,
        },
        ValueHoleNode {
            head: 3,
            tail: Some(3),
            rc: 1,
        },
        ValueHoleNode {
            head: 4,
            tail: None,
            rc: 1,
        },
    ];
    let r_ip = eval_trmc_value_hole(&mut cells, Some(0), prog);
    let want = format!(
        "{}:{}:{}:{}",
        r_ref.outcome.map_or(0, |v| v.len()),
        r_ip.outcome.map_or(0, |v| v.len()),
        r_ip.stats.in_place_reuses,
        r_ip.stats.heap_cell_allocs,
    );
    assert_eq!(o.call_str("probe_trmc_eval", &[])?, want);
    Ok(())
}

const MISC_IMPORTS: &str = r#"
import intern.interner.{interner_intern, interner_new};
import num.error.{int_dec_str};
import zir.codec_bin.{decode_binary};
import zir.error_show.{codec_error_show};
import zir.interval_set.{test_interval_set_classify_strategy, test_interval_set_encode, test_interval_set_new};
import zir.interval_set_ops.{ZirInterval, zir_intervals_union};
import zir.intrinsics_tiers.{cpu_tier_baseline};
import zir.intrinsics_tiers_mask.{cpu_tier_supports_intrinsic, required_feature_mask};
import zir.keypath_fact_index.{build_value_fact_index, value_fact_addr};
import zir.niche.{classify_canonical_niche, niche_context_default};
import zir.niche_flatten.{flatten_union_arms};
import zir.rc_plan.{ZirGraph, ZirNode, ZirRegion};
import zir.rc_plan_lower.{zir_graph_to_module};
import zir.stream_ir_codec.{decode_stream_plan};
import zir.stream_ir_hash.{compute_stream_plan_digest};
import zir.stream_ir_validate.{validate_stream_plan};
import zir.validate_ports.consume.{validate_must_consume};
import zir.validate_ports.consume_types.{MustConsumeSpec};
"#;

const MISC_DEFS: &str = r#"
/// Exercises Wave-2A stream validation & ddg_codec index reporting, mustConsume, intervals, niches,
/// CPU tiers, keypath fact index, and legacy ZirGraph lifting.
probe_misc(
  s_ok: [int],
  s_deep: [int],
  s_port: [int],
  bad_bin: [int],
  port_mod_bin: [int],
  chain_bin: [int],
) -> Utf8String = {
  r_ok = match decode_stream_plan(s_ok) {
    #err(_) -> "d",
    #ok(p) -> match validate_stream_plan(p) { #ok -> compute_stream_plan_digest(p).to_hex, #err(_) -> "v" },
  };
  r_deep = match decode_stream_plan(s_deep) {
    #err(e) -> codec_error_show(e),
    #ok(_) -> "ok",
  };
  r_port = match decode_stream_plan(s_port) {
    #err(e) -> codec_error_show(e),
    #ok(_) -> "ok",
  };
  r_bin = match decode_binary(bad_bin, interner_new()) { #err(e) -> codec_error_show(e), _ -> "ok" };
  r_cons = match decode_binary(port_mod_bin, interner_new()) {
    #err(_) -> "d",
    (it, m) -> {
      (it1, tag) = interner_intern(it, "StoreTxn");
      (_, com) = interner_intern(it1, "commit");
      sp = MustConsumeSpec(resource_tag: tag, consumers: [com], else_msg: "commit", on_abort: #none);
      match validate_must_consume(m, [sp]) { #ok -> "0", #err(vs) -> int_dec_str(vs.len) }
    },
  };
  u = zir_intervals_union([ZirInterval(lo: 0, hi: 5)], [ZirInterval(lo: 6, hi: 10)]);
  sp_iv = test_interval_set_new(u, false);
  iv_s = int_dec_str(u.len)
    ++ ":"
    ++ int_dec_str(test_interval_set_encode(sp_iv).len)
    ++ ":"
    ++ match test_interval_set_classify_strategy(sp_iv) { #bitmask64(_, _, _) -> "b64", _ -> "o" };
  (_, a_sym) = interner_intern(interner_new(), "none");
  np = classify_canonical_niche(#union([#array(#int), #atomSym(a_sym)]), #none, niche_context_default());
  fl = match flatten_union_arms([#int, #atomSym(a_sym)]) { #inline(_, _, k) -> int_dec_str(k), _ -> "sp" };
  t_base = cpu_tier_baseline(#x86_64);
  tier_s = int_dec_str(required_feature_mask(#x86_64, #bitClz))
    ++ ":"
    ++ if cpu_tier_supports_intrinsic(t_base, #bitClz) then "1" else "0";
  kp_s = match decode_binary(chain_bin, interner_new()) {
    #err(_) -> "d",
    (it, m) -> match build_value_fact_index(m, it) {
      #err(_) -> "i",
      _ -> match value_fact_addr(m, 0, it) { #err(_) -> "v", fa -> fa.static_node_addr.to_hex },
    },
  };
  g = ZirGraph(regions: [ZirRegion(nodes: [ZirNode(op: #constI64(7), inputs: [])], result: #some(0))]);
  gl_s = match zir_graph_to_module(g, interner_new()) { #err(_) -> "e", (_, m) -> int_dec_str(m.nodes.len) };
  r_ok
    ++ "|"
    ++ r_deep
    ++ "|"
    ++ r_port
    ++ "|"
    ++ r_bin
    ++ "|"
    ++ r_cons
    ++ "|"
    ++ iv_s
    ++ "|"
    ++ int_dec_str(np.register_bytes)
    ++ ":"
    ++ fl
    ++ "|"
    ++ tier_s
    ++ "|"
    ++ kp_s
    ++ "|"
    ++ gl_s
};
"#;

#[test]
fn differential_stream_ports_niche_intervals_and_helpers() -> TestRes {
    let o = Oracle::compile("misc", &glue(MISC_IMPORTS, MISC_DEFS))?;
    let src_stage = StreamStage {
        id: StreamStageId(0),
        region_id: 0,
        scope: WaveScopeDepth(0),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind: StreamStageKind::Source {
            source_id: 0,
            initially_distinct: true,
        },
    };
    let s_ok = StreamPlan {
        stages: vec![src_stage.clone()],
        outputs: vec![StreamStageId(0)],
    };
    let mut deep_st = src_stage.clone();
    deep_st.scope = WaveScopeDepth(65);
    let s_deep = StreamPlan {
        stages: vec![deep_st],
        outputs: vec![StreamStageId(0)],
    };
    let mut bad_p_st = src_stage.clone();
    bad_p_st.id = StreamStageId(1);
    bad_p_st.kind = StreamStageKind::Map {
        input: StreamStageId(0),
        op: StreamMapOp::ExternalPort { port_id: 1 },
        invertibility: ZirEdgeInvertibility::Backlinked,
        witness: None,
    };
    bad_p_st.effect = StreamEffect::Impure { port_id: 2 };
    let s_port = StreamPlan {
        stages: vec![src_stage, bad_p_st],
        outputs: vec![StreamStageId(1)],
    };
    let mut bm = ZirModule::new();
    bm.stream_plans.push(s_ok.clone());
    let mut inv_sp = s_ok.clone();
    inv_sp.outputs[0] = StreamStageId(9);
    bm.stream_plans.push(inv_sp);
    let mut bi = Interner::new();
    let bad_bin = encode_binary(&bm, &bi)?;
    let r_bin = decode_binary(&bad_bin, &mut bi)
        .err()
        .ok_or("expected err")?
        .to_string();

    // Must-consume unconsumed StoreTxn module.
    let mut pi = Interner::new();
    let tag = pi.intern("StoreTxn");
    let com = pi.intern("commit");
    let mut pb = ModuleBuilder::new();
    let sp = Span::synthetic();
    let txn_f = EdgeFact::typed(ZirType::State(tag));
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, r_com, _) = pb.begin_function(com, &[ParamSpec::new(txn_f.clone())], false, sp)?;
    let (_, c1) = pb.emit_const(r_com, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    pb.set_region_results(r_com, &[c1])?;
    let (f_main, r_main, _) =
        pb.begin_function(pi.intern("leak"), &[ParamSpec::new(txn_f)], true, sp)?;
    let (_, c0) = pb.emit_const(r_main, ConstVal::Int(Int::zero()), int_f, sp)?;
    pb.set_region_results(r_main, &[c0])?;
    pb.set_entry(f_main);
    let pm = pb.finish();
    let port_bin = encode_binary(&pm, &pi)?;
    let spec = MustConsumeSpec {
        resource_tag: tag,
        consumers: vec![com],
        else_msg: "commit".to_owned(),
        on_abort: None,
    };
    let r_cons = validate_must_consume(&pm, &[spec])
        .err()
        .map_or(0, |v| v.len());
    assert!(r_cons > 0);

    let (cm, ci) = chain_module(2)?;
    let c_bin = encode_binary(&cm, &ci)?;
    let u = zir_intervals_union(
        &[ZirInterval { lo: 0, hi: 5 }],
        &[ZirInterval { lo: 6, hi: 10 }],
    );
    let sp_iv = TestIntervalSetSpec::new(u.clone(), false);
    let mut ni = Interner::new();
    let a_sym = ni.intern("none");
    let np = classify_canonical_niche(
        &ZirType::Union(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Atom(Some(a_sym)),
        ]),
        None,
        CanonicalNicheContext::default(),
    );
    let t_base = CpuTierSpec::baseline(TargetArch::X86_64);
    let req_m = required_feature_mask(TargetArch::X86_64, IntrinsicId::BitClz);
    let sup = if t_base.supports_intrinsic(IntrinsicId::BitClz) {
        "1"
    } else {
        "0"
    };
    let kp_hex = value_fact_addr(&cm, zed_zir::ValueId(0), &ci)?
        .static_node_addr
        .to_hex();
    let g = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![ZirNode {
                op: ZirOp::ConstI64(7),
                inputs: vec![],
            }],
            result: Some(zed_zir::NodeId(0)),
        }],
    };
    let gm = g.to_module(&mut Interner::new())?;
    assert!(validate_stream_plan(&s_ok).is_ok());
    let deep_bytes = encode_stream_plan(&s_deep);
    let port_bytes = encode_stream_plan(&s_port);
    let d_str = decode_stream_plan(&deep_bytes)
        .err()
        .ok_or("deep")?
        .to_string();
    let p_str = decode_stream_plan(&port_bytes)
        .err()
        .ok_or("port")?
        .to_string();
    assert!(
        d_str.contains("wave scope depth exceeds 64"),
        "unexpected deep err: {d_str}"
    );
    assert!(
        p_str.contains("ExternalPort map requires a matching impure port ID"),
        "unexpected port err: {p_str}"
    );
    let want = format!(
        "{}|{d_str}|{p_str}|{r_bin}|{r_cons}|{}:{}:b64|{}:1|{req_m}:{sup}|{kp_hex}|{}",
        compute_stream_plan_digest(&s_ok).to_hex(),
        u.len(),
        sp_iv.encode().len(),
        np.register_bytes,
        gm.nodes.len(),
    );
    let args = [
        bytes_val(&encode_stream_plan(&s_ok)),
        bytes_val(&deep_bytes),
        bytes_val(&port_bytes),
        bytes_val(&bad_bin),
        bytes_val(&port_bin),
        bytes_val(&c_bin),
    ];
    assert_eq!(o.call("probe_misc", &args)?, Value::Str(want));
    Ok(())
}

#[test]
fn four_way_layout_and_interval_stripped_aot_elf_under_1mb() -> TestRes {
    let m = ZirLayout::new(LayoutMode::tuple(vec![
        LayoutMode::leaf(LayoutDim::from_usize(4), LayoutDim::from_usize(1)),
        LayoutMode::leaf(LayoutDim::from_usize(4), LayoutDim::from_usize(4)),
    ]));
    let off = eval_layout_offset(&m, &[Int::from(3), Int::from(2)], &Default::default())?;
    let u = zir_intervals_union(
        &[ZirInterval { lo: 0, hi: 5 }],
        &[ZirInterval { lo: 6, hi: 10 }],
    );
    let want = format!("{}", off.to_i64().unwrap_or(0) + (u.len() as i64));
    let entry = r#"//! Second 4-way AOT parity entry covering layout offset + interval-set union.
import zir.interval_set_ops.{ZirInterval, zir_intervals_union};
import zir.layout.core.{zir_layout_new};
import zir.layout.dim.{layout_dim_from_usize};
import zir.layout.eval.{eval_layout_offset};
import zir.layout.mode.{layout_mode_leaf, layout_mode_tuple};

/// Computes `layout_offset([3, 2]) + union_len([0..=5], [6..=10])`.
main() -> int = {
  d = (n: int) -> layout_dim_from_usize(n);
  m = zir_layout_new(layout_mode_tuple([layout_mode_leaf(d(4), d(1)), layout_mode_leaf(d(4), d(4))]));
  off = match eval_layout_offset(m, [3, 2], Map()) { #err(_) -> -100, x -> x };
  u = zir_intervals_union([ZirInterval(lo: 0, hi: 5)], [ZirInterval(lo: 6, hi: 10)]);
  off + u.len
};
"#;
    assert_4way_and_elf("r8_selfhost_port_zir_4way_layout", entry, &want)
}

#[test]
fn regression_intrinsics_x86_v4_sha_decoupling_arm_sve2_and_dit_doit() -> TestRes {
    assert_eq!(cpu_feat::X86_V4 & cpu_feat::SHA, 0);
    let x86_v4 = CpuTierSpec::from_name("v4", TargetArch::X86_64)?;
    let x86_crypto = CpuTierSpec::from_name("crypto", TargetArch::X86_64)?;
    assert!(!x86_v4.supports_intrinsic(IntrinsicId::CryptoSha256Compress));
    assert!(x86_v4.supports_intrinsic(IntrinsicId::CryptoAesEncRound));
    assert!(x86_crypto.supports_intrinsic(IntrinsicId::CryptoSha256Compress));

    let arm_sve2 = CpuTierSpec::from_name("sve2", TargetArch::Aarch64)?;
    let host_sve2 = CpuTierSpec::from_host_mask(TargetArch::Aarch64, cpu_feat::ARM_SVE2);
    let host_dit =
        CpuTierSpec::from_host_mask(TargetArch::Aarch64, cpu_feat::NEON | cpu_feat::DIT_DOIT);
    assert_eq!(arm_sve2.req_mask, cpu_feat::AARCH64_SVE2);
    assert_eq!(arm_sve2.vector_width_bits, 256);
    assert_eq!(host_sve2.vector_width_bits, 256);
    assert!(!host_sve2.ct_dit_active);
    assert_eq!(host_dit.vector_width_bits, 128);
    assert!(host_dit.ct_dit_active);

    let want = format!(
        "({}, {}, {}, {}, {}, {}, {}, {})",
        cpu_feat::X86_V4,
        cpu_feat::ARM_SVE2,
        cpu_feat::AARCH64_SVE2,
        cpu_feat::DIT_DOIT,
        arm_sve2.vector_width_bits,
        host_sve2.vector_width_bits,
        host_dit.vector_width_bits,
        true
    );
    let driver = r#"//! Differential check for `X86_V4` SHA decoupling, `ARM_SVE2`/`sve2`, and `DIT_DOIT`.
import zir.intrinsics.{
  cpu_feat_aarch64_sve2,
  cpu_feat_arm_sve2,
  cpu_feat_dit_doit,
  cpu_feat_neon,
  cpu_feat_sha,
  cpu_feat_x86_v4,
};
import zir.intrinsics_tiers.{cpu_tier_from_host_mask, cpu_tier_from_name};
import zir.intrinsics_tiers_mask.{cpu_tier_supports_intrinsic};

main() -> (int, int, int, int, int, int, int, bool) {
  v4_mask = cpu_feat_x86_v4();
  sve2_bit = cpu_feat_arm_sve2();
  a64_sve2 = cpu_feat_aarch64_sve2();
  dit = cpu_feat_dit_doit();
  v4_ok = match cpu_tier_from_name("v4", #x86_64) {
    #err(_) -> false,
    t -> t.req_mask == v4_mask
      && bitAnd(t.req_mask, cpu_feat_sha()) == 0
      && !cpu_tier_supports_intrinsic(t, #cryptoSha256Compress)
      && cpu_tier_supports_intrinsic(t, #cryptoAesEncRound),
  };
  cr_ok = match cpu_tier_from_name("crypto", #x86_64) {
    #err(_) -> false,
    t -> cpu_tier_supports_intrinsic(t, #cryptoSha256Compress),
  };
  (sve2_w, sve2_ok) = match cpu_tier_from_name("sve2", #aarch64) {
    #err(_) -> (-1, false),
    t -> (t.vector_width_bits, t.req_mask == a64_sve2),
  };
  h_sve2 = cpu_tier_from_host_mask(#aarch64, sve2_bit);
  h_dit = cpu_tier_from_host_mask(#aarch64, bitOr(cpu_feat_neon(), dit));
  ok = v4_ok && cr_ok && sve2_ok && !h_sve2.ct_dit_active && h_dit.ct_dit_active;
  (v4_mask, sve2_bit, a64_sve2, dit, sve2_w, h_sve2.vector_width_bits, h_dit.vector_width_bits, ok)
}
"#;
    let got = helpers::run_staged_jit("zir_intrinsics_v4_sve2_dit", driver)?;
    assert_eq!(got, want);
    Ok(())
}
