//! Comprehensive end-to-end integration & corner-case suite for:
//! - `R4-01a/gen-zir`: live population & validation of `ZirModule.{theta,frame,patch,splice}_plans`,
//! - `R4-01b/frame-ring`: `FrameRing` / `FrameBank` C-ABI & `frames[-k]` lowering,
//! - `R4-01b/patch-splice`: `O(|Delta| log n)` `PrimOp::CollPatch` lowering for `patch` & `splice`,
//! - `R4-01b/par-seq-upd` & `R5-03/ddg-rt-wave`: `d`-D hyperplane & 2D/1D wavefront JIT/AOT + C-ABI,
//! - `R5-03/ddg-trace-cert`: real Tier-2 disjoint-write & Tier-3 lag/hyperplane/wave-delay
//!   witness emission & verification (with fail-closed negative controls).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    BodyBinOp, BodyInst, COMPILER_SYMBOL_DENYLIST, LoopBodyKind, LoopBodyProgram, OptLevel,
    compile_wavefront_hyperplane_jit, emit_wavefront_hyperplane_object, exec_frame_plan_via_cabi,
    exec_wavefront_hyperplane_jit, find_disallowed_symbols, inspect_elf_summary,
    retention_to_abi_tag_cap,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source_with_mode,
    emit_module_ddg_ranks, run_jit, verify_compiled_trace_order, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::proof_catalog::analyze_ddg_proof_unlocks_bound;
use zed_opt::vectorize::{SimdElemKind, SimdTargetSpec, plan_module_loop_vectorization};
use zed_rt::{
    HeartbeatConfig, HeartbeatScheduler, HyperplaneSchedule, RtContext, Word,
    edit_distance_wavefront, plan_wavefront_hyperplane,
};
use zed_span::Span;
use zed_syntax::SyntaxMode;
use zed_verify::{Grade, TraceOrderError, verify_trace_order_cert};
use zed_zir::{
    ConstVal, EdgeFact, FrameWindowPlan, ModuleBuilder, NodeKind, OrderTag, ParamSpec, PrimOp,
    RegionKind, StreamEffect, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
    ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec,
    ThetaStepCountSpec, WaveScopeDepth, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_four_way(tag: &str, src: &str, mode: SyntaxMode, want: &str) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.kernel_canonical, want, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, want,
        "[{tag}] Pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, want,
        "[{tag}] Post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, want, "[{tag}] AOT ELF mismatch");
    assert!(rep.max_check_executions <= 1, "[{tag}] duplicate check");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped ELF {} >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn t01_theta_frame_plans_and_tier3_trace_certs_both_modes() -> TestRes {
    let legacy_src = r#"
fib_ring(n: int) -> int = {
    local w = loop t {
        initial x = 1;
        initial w::frames[-2].x = 0;
        while t < n;
        x' = x + (w::frames[t - 2].x else #outOfBounds -> 0);
    };
    w.x
};

bounded_hist(n: int) -> int = {
    local sim = loop t {
        initial s = 0;
        while t < n;
        s' = s + t + 1;
    };
    local recent = sim::frames with bound(3);
    local last = recent[n - 1] else #notFound -> ({ s: -1 });
    last.s
};

parent_chain(par: Vec(int), start: int) -> int = {
    local r = loop {
        initial cur = start;
        local nxt = par[cur] else #outOfBounds -> cur;
        cur' = nxt;
        until cur' == cur;
    };
    r.cur
};

grid_2d_sum(rows: int, cols: int) -> int = {
    local outer = loop r {
        initial total = 0;
        while r < rows;
        local inner = loop c {
            initial row_sum = 0;
            while c < cols;
            row_sum' = row_sum + r + c;
        };
        total' = total + inner.row_sum;
    };
    outer.total
};

main() -> (int, int, int, int) = (
    fib_ring(7),
    bounded_hist(5),
    parent_chain([0, 0, 1, 2, 1], 3),
    grid_2d_sum(3, 4)
);
"#;

    let dot_src = r#"
fib_ring(n: int) -> int {
    w = loop t {
        initial .x = 1;
        initial w::frames[-2].x = 0;
        while t < n;
        x' = x + (w::frames[t - 2].x else #outOfBounds -> 0);
    };
    w.x
}

bounded_hist(n: int) -> int {
    sim = loop t {
        initial .s = 0;
        while t < n;
        s' = s + t + 1;
    };
    recent = sim::frames with bound(3);
    last = recent[n - 1] else #notFound -> ({ s: -1 });
    last.s
}

parent_chain(par: Vec(int), start: int) -> int {
    r = loop {
        initial .cur = start;
        nxt = par[cur] else #outOfBounds -> cur;
        cur' = nxt;
        until cur' == cur;
    };
    r.cur
}

grid_2d_sum(rows: int, cols: int) -> int {
    outer = loop r {
        initial .total = 0;
        while r < rows;
        inner = loop c {
            initial .row_sum = 0;
            while c < cols;
            row_sum' = row_sum + r + c;
        };
        total' = total + inner.row_sum;
    };
    outer.total
}

main() -> (int, int, int, int) = (
    fib_ring(7),
    bounded_hist(5),
    parent_chain([0, 0, 1, 2, 1], 3),
    grid_2d_sum(3, 4)
);
"#;
    let want = "tuple:(int:21,int:15,int:0,int:30)";
    for (tag, src, mode) in [
        ("r4_wire_gen_legacy", legacy_src, SyntaxMode::Legacy),
        ("r4_wire_gen_dot", dot_src, SyntaxMode::DotAssign),
    ] {
        let cu = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
        assert!(!cu.has_errors(), "[{tag}] {:?}", cu.diagnostics);
        let elab_m = &cu.elaborated().ok_or("missing elab")?.module;
        let res_m = &cu.residual().ok_or("missing residual")?.residual_module;
        validate_module(elab_m)?;
        validate_module(res_m)?;
        assert!(elab_m.theta_plans.len() >= 4, "[{tag}] theta_plans");
        assert!(elab_m.frame_plans.len() >= 4, "[{tag}] frame_plans");
        assert!(res_m.theta_plans.len() >= 4, "[{tag}] residual theta_plans");
        assert!(res_m.frame_plans.len() >= 4, "[{tag}] residual frame_plans");

        let pre_cert = cu.pre_spec_trace_order_cert.as_ref().ok_or("no pre cert")?;
        assert!(
            pre_cert.gen_lag_witnesses.len() >= 2,
            "[{tag}] expected >= 2 GenLagWitnesses (FixedRing + BoundedHistory)"
        );
        assert!(
            pre_cert
                .hyperplane_witnesses
                .iter()
                .any(|h| h.normal == [1, 1]),
            "[{tag}] expected 2D hyperplane witness [1, 1] for nested 2D loop"
        );
        assert!(
            pre_cert
                .hyperplane_witnesses
                .iter()
                .any(|h| h.normal == [1]),
            "[{tag}] expected 1D hyperplane witness [1]"
        );

        let pre_rep = verify_compiled_trace_order(&cu, false)?;
        let res_rep = verify_compiled_trace_order(&cu, true)?;
        assert_eq!(
            (pre_rep.grade, res_rep.grade),
            (Grade::Proved, Grade::Proved)
        );
        assert!(pre_rep.tier3_count >= 5);
        assert_four_way(tag, src, mode, want)?;
    }
    Ok(())
}

#[test]
fn t02_patch_and_splice_o_delta_log_n_and_plans_both_modes() -> TestRes {
    let legacy_src = r#"
demo_splice_and_patch(xs: Vec(int)) -> (Vec(int), Vec(int), Vec(int), int) = {
    local s1 = xs.splice({ 1 -> [#set(5), #insert(7)] }) else #outOfBounds -> [];
    local s2 = xs.splice({ 0 -> #insert(99), 3 -> #insert(100), 1 -> #delete }) else #outOfBounds -> [];
    local oob_s = match xs.splice({ 3 -> #set(9) }) { #outOfBounds -> -1, ys -> ys[0] else #outOfBounds -> 0 };
    local p1 = xs.patch({ 0 -> #set(40), 2 -> #update((v: int) -> v * 10) }) else #outOfBounds -> [];
    local oob_p = match xs.patch({ 9 -> #set(1) }) { #outOfBounds -> -2, ys -> ys[0] else #outOfBounds -> 0 };
    local orig0 = xs[0] else #outOfBounds -> -99;
    local oob_sum = oob_s + oob_p + orig0;
    (s1, s2, p1, oob_sum)
};

demo_map_and_fn_patch() -> (int, int, int, int) = {
    local base = { 1 -> 10, 2 -> 20, 3 -> 30 };
    local m1 = base.patch({
        1 -> #set(11),
        2 -> #delete,
        3 -> #update((v: int) -> v + 5),
        4 -> #insert(40)
    });
    local a = m1[1] else #notFound -> -1;
    local b = m1[2] else #notFound -> -2;
    local c = m1[3] else #notFound -> -3;
    local d = m1[4] else #notFound -> -4;
    local f = (x: int) -> x * 2;
    local f2 = f.patch({ 5 -> #set(77) });
    (a + c + d, b, f2(5), f2(3))
};

main() -> ((Vec(int), Vec(int), Vec(int), int), (int, int, int, int)) = (
    demo_splice_and_patch([1, 2, 3]),
    demo_map_and_fn_patch()
);
"#;

    let dot_src = r#"
demo_splice_and_patch(xs: Vec(int)) -> (Vec(int), Vec(int), Vec(int), int) {
    s1 = xs.splice({ 1 -> [#set(5), #insert(7)] }) else #outOfBounds -> [];
    s2 = xs.splice({ 0 -> #insert(99), 3 -> #insert(100), 1 -> #delete }) else #outOfBounds -> [];
    oob_s = match xs.splice({ 3 -> #set(9) }) { #outOfBounds -> -1, ys -> ys[0] else #outOfBounds -> 0 };
    p1 = xs.patch({ 0 -> #set(40), 2 -> #update((v: int) -> v * 10) }) else #outOfBounds -> [];
    oob_p = match xs.patch({ 9 -> #set(1) }) { #outOfBounds -> -2, ys -> ys[0] else #outOfBounds -> 0 };
    orig0 = xs[0] else #outOfBounds -> -99;
    oob_sum = oob_s + oob_p + orig0;
    (s1, s2, p1, oob_sum)
}

demo_map_and_fn_patch() -> (int, int, int, int) {
    base = { 1 -> 10, 2 -> 20, 3 -> 30 };
    m1 = base.patch({
        1 -> #set(11),
        2 -> #delete,
        3 -> #update((v: int) -> v + 5),
        4 -> #insert(40)
    });
    a = m1[1] else #notFound -> -1;
    b = m1[2] else #notFound -> -2;
    c = m1[3] else #notFound -> -3;
    d = m1[4] else #notFound -> -4;
    f = (x: int) -> x * 2;
    f2 = f.patch({ 5 -> #set(77) });
    (a + c + d, b, f2(5), f2(3))
}

main() -> ((Vec(int), Vec(int), Vec(int), int), (int, int, int, int)) = (
    demo_splice_and_patch([1, 2, 3]),
    demo_map_and_fn_patch()
);
"#;

    let want = "tuple:(tuple:(array:[int:1,int:7,int:5,int:3],array:[int:99,int:1,int:3,int:100],array:[int:40,int:2,int:30],int:-2),tuple:(int:86,int:-2,int:77,int:6))";
    for (tag, src, mode) in [
        ("r4_wire_patch_legacy", legacy_src, SyntaxMode::Legacy),
        ("r4_wire_patch_dot", dot_src, SyntaxMode::DotAssign),
    ] {
        let cu = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
        assert!(!cu.has_errors(), "[{tag}] {:?}", cu.diagnostics);
        let elab_m = &cu.elaborated().ok_or("missing elab")?.module;
        let res_m = &cu.residual().ok_or("missing residual")?.residual_module;
        validate_module(elab_m)?;
        validate_module(res_m)?;
        assert!(elab_m.patch_plans.len() >= 4, "[{tag}] patch_plans");
        assert!(elab_m.splice_plans.len() >= 3, "[{tag}] splice_plans");
        assert!(
            !res_m.patch_plans.is_empty(),
            "[{tag}] residual patch_plans"
        );
        assert!(
            !res_m.splice_plans.is_empty(),
            "[{tag}] residual splice_plans"
        );

        let coll_patch_count = elab_m
            .nodes
            .iter_enumerated()
            .filter(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::CollPatch)))
            .count();
        let array_push_count = elab_m
            .nodes
            .iter_enumerated()
            .filter(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::ArrayPush)))
            .count();
        assert!(
            coll_patch_count >= 6,
            "[{tag}] expected >= 6 CollPatch nodes"
        );
        assert_eq!(
            array_push_count, 0,
            "[{tag}] naive ArrayPush loops must be gone"
        );

        let pre_rep = verify_compiled_trace_order(&cu, false)?;
        assert!(matches!(pre_rep.grade, Grade::Checked | Grade::Proved));
        assert_four_way(tag, src, mode, want)?;
    }
    Ok(())
}

#[test]
fn t03_frame_ring_cabi_wrapper_corner_cases_and_zero_leaks() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    for (ret, expect_tag_cap) in [
        (ThetaRetentionSpec::InPlaceZero, (0u8, 0u32)),
        (ThetaRetentionSpec::FixedRing(3), (1u8, 3u32)),
        (ThetaRetentionSpec::BoundedHistory(4), (2u8, 4u32)),
        (ThetaRetentionSpec::FullHistory, (3u8, 0u32)),
    ] {
        assert_eq!(retention_to_abi_tag_cap(ret), expect_tag_cap);
    }

    let theta = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 2,
            retention: ThetaRetentionSpec::FixedRing(2),
            may_carry_skipped_sentinel: false,
            debug_name: Some(interner.intern("v")),
        }],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::ExactConst(5),
        None,
        ThetaKeyOnlySplit::default(),
        true,
        None,
        sp,
        &interner,
    );
    let fplan = FrameWindowPlan::from_theta_plan(&theta, &[], &interner)?;
    let mut rt = RtContext::default();
    let s1 = [Word::int(-20)];
    let s2 = [Word::int(-10)];
    let f0 = [Word::int(100)];
    let f1 = [Word::int(200)];
    let f2 = [Word::int(300)];
    let hit = exec_frame_plan_via_cabi(&mut rt, &fplan, &[&s1, &s2], &[&f0, &f1, &f2], 2, 0, 0)?;
    assert_eq!(hit, Word::int(200));
    let sent_via_lag =
        exec_frame_plan_via_cabi(&mut rt, &fplan, &[&s1, &s2], &[&f0, &f1, &f2], 5, 0, 777)?;
    assert_eq!(sent_via_lag, Word::int(-20));
    let oob = exec_frame_plan_via_cabi(&mut rt, &fplan, &[&s1, &s2], &[&f0, &f1, &f2], 6, 0, 777)?;
    assert_eq!(oob, Word::atom(777));
    let sent_hit = exec_frame_plan_via_cabi(&mut rt, &fplan, &[&s1, &s2], &[], 2, 0, 0)?;
    assert_eq!(sent_hit, Word::int(-20));
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

fn make_loop_body(
    kind: LoopBodyKind,
    param_count: u32,
    insts: Vec<BodyInst>,
    result_slot: u32,
) -> LoopBodyProgram {
    let module_alpha_digest = zed_hash::Digest::ZERO;
    let digest = zed_codegen::compute_loop_body_digest(
        kind,
        param_count,
        &insts,
        result_slot,
        false,
        module_alpha_digest,
    );
    LoopBodyProgram {
        kind,
        param_count,
        insts,
        result_slot,
        has_guard_fail: false,
        module_alpha_digest,
        digest,
    }
}

#[test]
fn t04_wavefront_hyperplane_jit_aot_and_multi_worker_parity() -> TestRes {
    let deps_cyk: [&[i32]; 2] = [&[-1, 0], &[0, 1]];
    let sched_cyk = plan_wavefront_hyperplane(&[-1, 1], &deps_cyk)?;
    let body = make_loop_body(
        LoopBodyKind::Wavefront2D,
        3,
        vec![
            BodyInst::Param(0),
            BodyInst::ConstInt(10),
            BodyInst::Bin(BodyBinOp::Mul, 0, 1),
            BodyInst::Param(1),
            BodyInst::Bin(BodyBinOp::Add, 2, 3),
            BodyInst::Param(2),
            BodyInst::Bin(BodyBinOp::Add, 4, 5),
        ],
        6,
    );
    let kernel = compile_wavefront_hyperplane_jit(sched_cyk.clone(), &body, OptLevel::Speed)?;
    let aot_obj = emit_wavefront_hyperplane_object(&sched_cyk, &body, OptLevel::Speed)?;
    assert!(aot_obj.len() >= 4 && &aot_obj[..4] == b"\x7fELF");
    assert!((aot_obj.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let summary = inspect_elf_summary(&aot_obj)?;
    assert!(summary.text_bytes > 0);
    assert!(find_disallowed_symbols(&aot_obj, COMPILER_SYMBOL_DENYLIST)?.is_empty());

    let dims = [16usize, 16usize];
    let mut seq_grid = vec![0i64; 256];
    exec_wavefront_hyperplane_jit(&kernel, &dims, &deps_cyk, &mut seq_grid, 1)
        .map_err(|code| format!("seq hyperplane failed: {code}"))?;
    for r in 0..16usize {
        for c in 0..16usize {
            let flat = r * 16 + c;
            assert_eq!(seq_grid[flat], (r as i64) * 10 + (c as i64) + (flat as i64));
        }
    }
    for workers in [2usize, 4, 8] {
        let mut par_grid = vec![0i64; 256];
        exec_wavefront_hyperplane_jit(&kernel, &dims, &deps_cyk, &mut par_grid, workers)
            .map_err(|code| format!("par({workers}) hyperplane failed: {code}"))?;
        assert_eq!(par_grid, seq_grid, "worker count {workers} diverged");
    }

    assert!(plan_wavefront_hyperplane(&[1, 1], &[&[0, 0]]).is_err());
    assert!(plan_wavefront_hyperplane(&[1, 0], &[&[1, 0], &[-1, 0]]).is_err());
    let bad_rc = exec_wavefront_hyperplane_jit(&kernel, &dims, &[&[1, 0]], &mut seq_grid, 1);
    assert_eq!(bad_rc, Err(-2));

    let deps_3d: [&[i32]; 3] = [&[1, 0, 0], &[0, 1, 0], &[0, 0, 1]];
    let sched_3d = HyperplaneSchedule::plan(&[1, 1, 1], &deps_3d)?;
    let body_3d = make_loop_body(
        LoopBodyKind::Wavefront2D,
        3,
        vec![
            BodyInst::Param(0),
            BodyInst::Param(1),
            BodyInst::Bin(BodyBinOp::Add, 0, 1),
            BodyInst::Param(2),
            BodyInst::Bin(BodyBinOp::Add, 2, 3),
        ],
        4,
    );
    let k3 = compile_wavefront_hyperplane_jit(sched_3d, &body_3d, OptLevel::Speed)?;
    let mut g3_seq = vec![0i64; 6 * 6 * 6];
    let mut g3_par = vec![0i64; 6 * 6 * 6];
    exec_wavefront_hyperplane_jit(&k3, &[6, 6, 6], &deps_3d, &mut g3_seq, 1)
        .map_err(|c| format!("3D seq failed: {c}"))?;
    exec_wavefront_hyperplane_jit(&k3, &[6, 6, 6], &deps_3d, &mut g3_par, 4)
        .map_err(|c| format!("3D par failed: {c}"))?;
    assert_eq!(g3_seq, g3_par);

    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1))?;
    assert_eq!(
        edit_distance_wavefront(b"intention", b"execution", Some(&sched))?,
        5
    );
    sched.shutdown();
    Ok(())
}

#[test]
fn t05_ddg_trace_cert_disjoint_stream_delay_and_fail_closed_negatives() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let map_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("disjoint_and_stream"),
        &[ParamSpec::new(map_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (_, k_one) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, v_sum) = b.emit_prim(body, PrimOp::Add, &[ps[1], k_one], int_f.clone(), sp)?;
    let (tbody, tps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(map_f.clone())])?;
    let (_, k0) = b.emit_const(tbody, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, k1) = b.emit_const(tbody, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, m1) = b.emit_prim(
        tbody,
        PrimOp::MapSet,
        &[tps[0], k0, v_sum],
        map_f.clone(),
        sp,
    )?;
    let (_, m2) = b.emit_prim(tbody, PrimOp::MapSet, &[m1, k1, ps[1]], map_f.clone(), sp)?;
    let (_, tcond) = b.emit_const(tbody, ConstVal::Bool(false), bool_f, sp)?;
    b.set_region_results(tbody, &[tcond, m2])?;
    let (_, tout) = b.emit_theta(body, tbody, &[ps[0]], &[map_f], sp)?;
    b.set_region_results(body, &[tout[0]])?;
    let stream_plan = StreamPlan {
        stages: vec![
            StreamStage {
                id: StreamStageId(0),
                region_id: body.0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            },
            StreamStage {
                id: StreamStageId(1),
                region_id: body.0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Delay {
                    input: StreamStageId(0),
                    depth: 1,
                },
            },
        ],
        outputs: vec![StreamStageId(1)],
    };
    b.attach_stream_plan(stream_plan);
    let mut module = b.finish();
    let cert = emit_module_ddg_ranks(&mut module, &interner)?;
    assert_eq!(cert.disjoint_witnesses.len(), 1);
    assert_eq!(cert.disjoint_witnesses[0].partition_keys, vec![0, 1]);
    assert_eq!(cert.wave_delay_witnesses.len(), 1);
    let rep = verify_trace_order_cert(&module, &cert, &interner)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert_eq!(rep.verified_stream_plans, 1);
    assert!(rep.tier2_count >= 1 && rep.tier3_count >= 1);
    let ddg_unlocks = analyze_ddg_proof_unlocks_bound(&module, &cert, &interner)?;
    assert!(ddg_unlocks.alias_free_vectorize_eligible);

    let mut bad_cert = cert.clone();
    bad_cert.disjoint_witnesses.clear();
    assert!(matches!(
        verify_trace_order_cert(&module, &bad_cert, &interner),
        Err(TraceOrderError::DigestMismatch)
    ));

    let cyclic_src = r#"
main() -> int = {
    local w = loop t {
        initial x = 0;
        while t < 4;
        x' = (w::frames[t + 1].x else #outOfBounds -> 0) + 1;
    };
    w.x
};
"#;
    let cu_bad = compile_source_with_mode(
        "r4_cyclic_neg",
        cyclic_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(cu_bad.has_errors(), "forward self-read MUST fail closed");

    let missing_bound_src = r#"
main() -> int = {
    local w = loop t {
        initial x = 1;
        while t < 4;
        x' = x + (w::frames[t - 2].x else #outOfBounds -> 0);
    };
    w.x
};
"#;
    let cu_miss = compile_source_with_mode(
        "r4_missing_bound_neg",
        missing_bound_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(
        cu_miss.has_errors(),
        "uncovered frames[-2] MUST fail closed"
    );

    let pure_splice = r#"
main() -> Vec(int) = [10, 20, 30].splice({ 1 -> #insert(15), 2 -> #delete });
"#;
    let cu_ps = compile_source_with_mode(
        "r4_pure_splice_proved",
        pure_splice,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(!cu_ps.has_errors());
    assert_eq!(
        verify_compiled_trace_order(&cu_ps, false)?.grade,
        Grade::Proved
    );
    let jit_out = run_jit(&cu_ps, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, "array:[int:10,int:15,int:20]");
    assert_eq!(jit_out.live_objects, 0);
    Ok(())
}

#[test]
fn t06_folded_non_theta_disjoint_writes_never_fail_ddg_unlock_certification() -> TestRes {
    // Regression: when a Theta loop is folded/inlined into a FuncBody (or when
    // keyed writes appear directly in a FuncBody without a live Theta node),
    // `emit_module_ddg_ranks` MUST NOT emit a non-Theta `DisjointWriteWitness`
    // that would later fail `analyze_ddg_proof_unlocks_bound` / vectorization.
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let map_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("folded_writes"),
        &[ParamSpec::new(map_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, k0) = b.emit_const(body, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, k1) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, m1) = b.emit_prim(body, PrimOp::MapSet, &[ps[0], k0, ps[1]], map_f.clone(), sp)?;
    let (_, m2) = b.emit_prim(body, PrimOp::MapSet, &[m1, k1, ps[1]], map_f, sp)?;
    b.set_region_results(body, &[m2])?;
    let mut module = b.finish();
    let cert = emit_module_ddg_ranks(&mut module, &interner)?;
    assert!(
        cert.disjoint_witnesses.is_empty(),
        "non-Theta FuncBody writes must not emit Theta-only DisjointWriteWitness"
    );
    assert_eq!(
        verify_trace_order_cert(&module, &cert, &interner)?.grade,
        Grade::Proved
    );
    let _unlocks = analyze_ddg_proof_unlocks_bound(&module, &cert, &interner)?;
    let _vec_plan = plan_module_loop_vectorization(
        &module,
        Some(&cert),
        SimdTargetSpec::avx2(),
        SimdElemKind::I64,
        false,
    )?;

    // End-to-end Release middle-end compile with multiple constant-keyed map updates in FuncBody.
    let src = r#"
main() -> int = {
    local m0 = { 0 -> 10, 1 -> 20 };
    local m1 = m0.set(0, 100);
    local m2 = m1.set(1, 200);
    (m2[0] else #notFound -> 0) + (m2[1] else #notFound -> 0)
};
"#;
    let cu = compile_source_with_mode(
        "folded_funcbody_keyed_writes",
        src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(!cu.has_errors(), "unexpected errors: {:?}", cu.diagnostics);
    let out = run_jit(&cu, &RunConfig::default(), None)?;
    assert_eq!(out.canonical, "int:300");
    assert_eq!(out.live_objects, 0);
    Ok(())
}
