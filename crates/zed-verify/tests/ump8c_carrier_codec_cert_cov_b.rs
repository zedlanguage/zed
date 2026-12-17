//! Additional adversarial branch coverage for `carrier_codec_cert_index.rs`
//! and `carrier_codec_cert_check.rs` to sustain `>= 95.00%` unrounded R/F/L.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    CarrierCodecCertError, CarrierCodecFuseClaims, CarrierCodecStageClaim, CarrierKind, Grade,
    StageRateKind, build_carrier_codec_cert, verify_carrier_codec_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, NodeKind, ParBoolOp, ParamSpec,
    PrimOp, RegionKind, ValueId, ZirFfiPrim, ZirForeignImport, ZirModule, ZirType,
};

type Res = Result<(), Box<dyn Error>>;

fn i_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn b_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn a_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn st(
    id: u32,
    func: FuncId,
    carrier: CarrierKind,
    rate: StageRateKind,
    nodes: Vec<NodeId>,
    io: (Option<ValueId>, Option<ValueId>, Option<u32>),
    wn: NodeId,
) -> CarrierCodecStageClaim {
    CarrierCodecStageClaim {
        stage_id: id,
        func,
        carrier,
        rate,
        stage_nodes: nodes,
        input_carrier: io.0,
        output_carrier: io.1,
        downstream_stage: io.2,
        error_order_tags: vec![],
        post_witness_nodes: vec![wn],
    }
}

fn mk(stages: Vec<CarrierCodecStageClaim>, elided: Vec<ValueId>) -> CarrierCodecFuseClaims {
    CarrierCodecFuseClaims {
        stages,
        elided_intermediates: elided,
        error_order_proof_tags: vec![],
        cryptosafe_excluded: true,
        fuel_invariant: true,
    }
}

#[test]
fn cov_b_index_wrong_func_state_edge_direct_foreign_and_parbool() -> Res {
    let mut it = Interner::new();
    let (f, helper, sp) = (it.intern("main"), it.intern("pure_h"), Span::synthetic());
    let mut pre = ModuleBuilder::new();
    let (hfid, hr0, _) = pre.begin_function(helper, &[], false, sp)?;
    let (hn, hc) = pre.emit_const(hr0, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    pre.set_region_results(hr0, &[hc])?;
    let (fid, r0, _) = pre.begin_function(f, &[], true, sp)?;
    pre.set_entry(fid);
    let (call_n, call_o) = pre.emit_apply(r0, ApplyTarget::Direct(hfid), &[], &[i_f()], sp)?;
    pre.set_region_results(r0, &[call_o[0]])?;
    let pre_m = pre.finish();

    // 1. Pure direct call succeeds; wrong-func pre node fails; wrong-func post witness fails
    let ok_s = st(
        0,
        fid,
        CarrierKind::Stream,
        StageRateKind::TerminalSink,
        vec![call_n],
        (None, None, None),
        call_n,
    );
    let ok_c = build_carrier_codec_cert(&pre_m, &pre_m, &it, mk(vec![ok_s], vec![]))?;
    assert_eq!(
        verify_carrier_codec_cert(&pre_m, &pre_m, &it, &ok_c)?.grade,
        Grade::Proved
    );

    let wf_s = st(
        0,
        fid,
        CarrierKind::Stream,
        StageRateKind::TerminalSink,
        vec![hn],
        (None, None, None),
        call_n,
    );
    let wf_c = build_carrier_codec_cert(&pre_m, &pre_m, &it, mk(vec![wf_s], vec![]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&pre_m, &pre_m, &it, &wf_c),
        Err(CarrierCodecCertError::InvalidNode { .. })
    ));

    let wp_s = st(
        0,
        fid,
        CarrierKind::Stream,
        StageRateKind::TerminalSink,
        vec![call_n],
        (None, None, None),
        hn,
    );
    let wp_c = build_carrier_codec_cert(&pre_m, &pre_m, &it, mk(vec![wp_s], vec![]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&pre_m, &pre_m, &it, &wp_c),
        Err(CarrierCodecCertError::InvalidPostWitness { .. })
    ));

    // 2. Direct call to @foreign import fails closed
    let mut for_m: ZirModule = pre_m.clone();
    for_m.foreign_imports.push(ZirForeignImport {
        func: hfid,
        library: "c".into(),
        symbol: "puts".into(),
        isolated: false,
        commutes_all: false,
        params: vec![],
        param_consumes: vec![],
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    });
    let f_s = st(
        0,
        fid,
        CarrierKind::Stream,
        StageRateKind::TerminalSink,
        vec![call_n],
        (None, None, None),
        call_n,
    );
    let f_c = build_carrier_codec_cert(&for_m, &for_m, &it, mk(vec![f_s], vec![]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&for_m, &for_m, &it, &f_c),
        Err(CarrierCodecCertError::ImpureStageNode { .. })
    ));

    // 3. Non-PortCall node carrying State(port) edge fails closed
    let port = it.intern("net");
    let sf = EdgeFact::typed(ZirType::State(port));
    let mut sb = ModuleBuilder::new();
    let (sfid, sr0, _) = sb.begin_function(f, &[ParamSpec::new(sf.clone())], true, sp)?;
    sb.set_entry(sfid);
    let (lp, lpv) = sb.emit_load_param(sr0, 0, sf, sp)?;
    sb.set_region_results(sr0, &[lpv])?;
    let sm = sb.finish();
    let ss = st(
        0,
        sfid,
        CarrierKind::Stream,
        StageRateKind::TerminalSink,
        vec![lp],
        (None, None, None),
        lp,
    );
    let sc = build_carrier_codec_cert(&sm, &sm, &it, mk(vec![ss], vec![]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&sm, &sm, &it, &sc),
        Err(CarrierCodecCertError::ImpureStageNode { .. })
    ));

    // 4. ParBool { full_scan: true } fails closed with CryptosafeViolation
    // Build via direct module mutation of region_pool for full_scan ParBool
    let mut pb2 = ModuleBuilder::new();
    let (pf2, pr2, _) = pb2.begin_function(f, &[], true, sp)?;
    pb2.set_entry(pf2);
    let (r1, _) = pb2.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, v1) = pb2.emit_const(r1, ConstVal::Bool(true), b_f(), sp)?;
    pb2.set_region_results(r1, &[v1])?;
    let (r2, _) = pb2.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, v2) = pb2.emit_const(r2, ConstVal::Bool(true), b_f(), sp)?;
    pb2.set_region_results(r2, &[v2])?;
    let (_, cond) = pb2.emit_const(pr2, ConstVal::Bool(true), b_f(), sp)?;
    let (gn, go) = pb2.emit_gamma(pr2, cond, &[], &[r1, r2], &[b_f()], sp)?;
    pb2.set_region_results(pr2, &[go[0]])?;
    let mut pm = pb2.finish();
    if let Some(n) = pm.nodes.get_mut(gn)
        && let NodeKind::Gamma { branches } = n.kind
    {
        n.kind = NodeKind::ParBool {
            op: ParBoolOp::And,
            full_scan: true,
            branches,
        };
        n.inputs = zed_zir::IdSpan { start: 0, len: 0 };
    }
    let ps = st(
        0,
        pf2,
        CarrierKind::Stream,
        StageRateKind::TerminalSink,
        vec![gn],
        (None, None, None),
        gn,
    );
    let pc = build_carrier_codec_cert(&pm, &pm, &it, mk(vec![ps], vec![]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&pm, &pm, &it, &pc),
        Err(CarrierCodecCertError::CryptosafeViolation { .. })
    ));
    Ok(())
}

#[test]
fn cov_b_check_escape_and_elided_container_branches() -> Res {
    let mut it = Interner::new();
    let (f, helper, sp) = (it.intern("esc"), it.intern("take_arr"), Span::synthetic());
    let mut pre = ModuleBuilder::new();
    let (hfid, hr0, hp) = pre.begin_function(helper, &[ParamSpec::new(a_f())], false, sp)?;
    let (_, hl) = pre.emit_prim(hr0, PrimOp::ArrayLen, &[hp[0]], i_f(), sp)?;
    pre.set_region_results(hr0, &[hl])?;
    let (fid, r0, _) = pre.begin_function(f, &[], true, sp)?;
    pre.set_entry(fid);
    let (_, c1) = pre.emit_const(r0, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    let (n1, v1) = pre.emit_prim(r0, PrimOp::ArrayMake, &[c1], a_f(), sp)?;
    let (n2, v2) = pre.emit_prim(r0, PrimOp::ArrayLen, &[v1], i_f(), sp)?;
    let (n_dead, v_dead) = pre.emit_prim(r0, PrimOp::ArrayMake, &[c1], a_f(), sp)?;
    let (n_call, co) = pre.emit_apply(r0, ApplyTarget::Direct(hfid), &[v1], &[i_f()], sp)?;
    let (_, sum) = pre.emit_prim(r0, PrimOp::Add, &[v2, co[0]], i_f(), sp)?;
    pre.set_region_results(r0, &[sum])?;
    let pre_m = pre.finish();

    // 1. Unclaimed producer (c1 not in stage_nodes)
    let s0 = st(
        0,
        fid,
        CarrierKind::Array,
        StageRateKind::TerminalSink,
        vec![n2],
        (None, None, None),
        n2,
    );
    let c = build_carrier_codec_cert(&pre_m, &pre_m, &it, mk(vec![s0], vec![c1]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&pre_m, &pre_m, &it, &c),
        Err(CarrierCodecCertError::InvalidIntermediate { .. })
    ));

    // 2. Zero consumers (v_dead)
    let s0 = st(
        0,
        fid,
        CarrierKind::Array,
        StageRateKind::OneToOne,
        vec![n_dead],
        (None, Some(v_dead), Some(1)),
        n2,
    );
    let s1 = st(
        1,
        fid,
        CarrierKind::Array,
        StageRateKind::TerminalSink,
        vec![n2],
        (Some(v_dead), None, None),
        n2,
    );
    let c = build_carrier_codec_cert(&pre_m, &pre_m, &it, mk(vec![s0, s1], vec![v_dead]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&pre_m, &pre_m, &it, &c),
        Err(CarrierCodecCertError::InvalidIntermediate { .. })
    ));

    // 3. Consumed outside claimed stages (n_call omitted)
    let s0 = st(
        0,
        fid,
        CarrierKind::Array,
        StageRateKind::OneToOne,
        vec![n1],
        (None, Some(v1), Some(1)),
        n2,
    );
    let s1 = st(
        1,
        fid,
        CarrierKind::Array,
        StageRateKind::TerminalSink,
        vec![n2],
        (Some(v1), None, None),
        n2,
    );
    let c = build_carrier_codec_cert(&pre_m, &pre_m, &it, mk(vec![s0, s1], vec![v1]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&pre_m, &pre_m, &it, &c),
        Err(CarrierCodecCertError::EscapingIntermediate { .. })
    ));

    // 4. Consumed by own producing stage
    let s0 = st(
        0,
        fid,
        CarrierKind::Array,
        StageRateKind::OneToOne,
        vec![n1, n2, n_call],
        (None, Some(v1), None),
        n2,
    );
    let c = build_carrier_codec_cert(&pre_m, &pre_m, &it, mk(vec![s0], vec![v1]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&pre_m, &pre_m, &it, &c),
        Err(CarrierCodecCertError::EscapingIntermediate { .. })
    ));

    // 5. Consumed by Direct Apply in downstream stage -> EscapingIntermediate
    let s0 = st(
        0,
        fid,
        CarrierKind::Array,
        StageRateKind::OneToOne,
        vec![n1],
        (None, Some(v1), Some(1)),
        n2,
    );
    let s1 = st(
        1,
        fid,
        CarrierKind::Array,
        StageRateKind::TerminalSink,
        vec![n2, n_call],
        (Some(v1), None, None),
        n2,
    );
    let c = build_carrier_codec_cert(&pre_m, &pre_m, &it, mk(vec![s0, s1], vec![v1]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&pre_m, &pre_m, &it, &c),
        Err(CarrierCodecCertError::EscapingIntermediate { .. })
    ));

    // 6. Chained elided container (ArrayMake -> TupleMake -> TupleGet) succeeds when post elides both
    let mut tb = ModuleBuilder::new();
    let (tfid, tr0, _) = tb.begin_function(f, &[], true, sp)?;
    tb.set_entry(tfid);
    let (_, tc1) = tb.emit_const(tr0, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    let (tn1, tv1) = tb.emit_prim(tr0, PrimOp::ArrayMake, &[tc1], a_f(), sp)?;
    let tf = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Array(Box::new(ZirType::Int))]));
    let (tn2, tv2) = tb.emit_prim(tr0, PrimOp::TupleMake, &[tv1], tf, sp)?;
    let (tn3, tv3) = tb.emit_prim(tr0, PrimOp::TupleGet(0), &[tv2], a_f(), sp)?;
    let (tn4, tv4) = tb.emit_prim(tr0, PrimOp::ArrayLen, &[tv3], i_f(), sp)?;
    tb.set_region_results(tr0, &[tv4])?;
    let tm = tb.finish();
    let mut tp = ModuleBuilder::new();
    let (tpf, tpr, _) = tp.begin_function(f, &[], true, sp)?;
    tp.set_entry(tpf);
    let (twn, twv) = tp.emit_const(tpr, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    tp.set_region_results(tpr, &[twv])?;
    let tpm = tp.finish();
    let ts0 = st(
        0,
        tfid,
        CarrierKind::Array,
        StageRateKind::OneToOne,
        vec![tn1],
        (None, Some(tv1), Some(1)),
        twn,
    );
    let ts1 = st(
        1,
        tfid,
        CarrierKind::Stream,
        StageRateKind::OneToOne,
        vec![tn2],
        (Some(tv1), Some(tv2), Some(2)),
        twn,
    );
    let ts2 = st(
        2,
        tfid,
        CarrierKind::Array,
        StageRateKind::TerminalSink,
        vec![tn3, tn4],
        (Some(tv2), None, None),
        twn,
    );
    let tc = build_carrier_codec_cert(&tm, &tpm, &it, mk(vec![ts0, ts1, ts2], vec![tv1, tv2]))?;
    assert_eq!(
        verify_carrier_codec_cert(&tm, &tpm, &it, &tc)?.grade,
        Grade::Proved
    );
    Ok(())
}
