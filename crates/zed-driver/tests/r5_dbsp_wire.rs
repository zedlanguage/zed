//! End-to-end compiled `.zed` integration tests for `R5-02a` DBSP (`ZSet`,
//! `Z^-1` delay, `Stream(T)`, `.window(...)`, `stream_fuse` + `stream_fuse_check`)
//! and `R5-03` scoped wave/fix C-ABI (`Delta(C) > 0`, `TraceOrderCert`, 4-way
//! `< 1 MB` stripped ELF differential parity, `live_objects() == 0`, both
//! `SyntaxMode::Legacy` and `SyntaxMode::DotAssign`, and fail-closed controls).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::middle_end::stream_fuse_pass::{
    run_stream_fuse_pass, verify_stream_fuse_cert_strict,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    SyntaxMode, compile_source, compile_source_with_mode, run_jit, verify_compiled_trace_order,
    verify_differential_with_mode,
};
use zed_opt::{PipelineOptConfig, StreamFuseConfig, optimize_module, optimize_stream_plan};
use zed_verify::{CombinedReplayContext, Grade, verify_combined_cert};
use zed_zir::{
    AliasClass, OrderTag, StreamEffect, StreamMapOp, StreamPlan, StreamStage, StreamStageId,
    StreamStageKind, WaveScopeDepth, ZirEdgeInvertibility, ZirModule, alpha_hash_module,
    validate_stream_plan,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_both_modes_4way(
    tag: &str,
    legacy_src: &str,
    dot_src: &str,
    expected_canonical: &str,
) -> TestRes {
    let cfg = OracleConfig::default();
    for (mode, suffix, src) in [
        (SyntaxMode::Legacy, "legacy", legacy_src),
        (SyntaxMode::DotAssign, "dot", dot_src),
    ] {
        let rep = verify_differential_with_mode(&format!("{tag}_{suffix}"), src, &cfg, mode)?;
        assert_eq!(
            rep.kernel_canonical, rep.jit_pre_pe_canonical,
            "{tag}_{suffix}"
        );
        assert_eq!(
            rep.kernel_canonical, rep.jit_post_pe_canonical,
            "{tag}_{suffix}"
        );
        assert_eq!(rep.kernel_canonical, rep.aot_canonical, "{tag}_{suffix}");
        assert_eq!(rep.aot_canonical, expected_canonical, "{tag}_{suffix}");
        assert!(
            rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "{tag}_{suffix}: stripped ELF {} >= 1 MB",
            rep.aot_size_bytes
        );
    }
    Ok(())
}

#[test]
fn zset_signed_deltas_weight_cancellation_and_algebra_4way_parity() -> TestRes {
    let legacy = r#"
main() -> (int, int, ZSet(int, int), ZSet(int, int), [(int, (int, int), int)]) = {
    local a: ZSet(int, int) = zset([(1, 10, 3), (2, 20, 2), (1, 10, -3), (3, -5, -1)]);
    local zero = a.zset_add(a.zset_negate());
    local added = a.zset_insert((4, 40, 2)).zset_filter(1, 0).zset_map(1, 5);
    local dist = added.zset_distinct();
    local rhs = zset([(2, 100, 2), (4, 200, 1)]);
    local joined = dist.zset_join(rhs);
    (zero.zset_count(), a.zset_count(), zero, dist, joined)
};
"#;
    let dot = r#"
main() -> (int, int, ZSet(int, int), ZSet(int, int), [(int, (int, int), int)]) {
    a: ZSet(int, int) = zset([(1, 10, 3), (2, 20, 2), (1, 10, -3), (3, -5, -1)]);
    zero = a.zset_add(a.zset_negate());
    added = a.zset_insert((4, 40, 2)).zset_filter(1, 0).zset_map(1, 5);
    dist = added.zset_distinct();
    rhs = zset([(2, 100, 2), (4, 200, 1)]);
    joined = dist.zset_join(rhs);
    (zero.zset_count(), a.zset_count(), zero, dist, joined)
}
"#;
    let want = "tuple:(int:0,int:1,array:[],array:[tuple:(int:2,int:25,int:1),tuple:(int:4,int:45,int:1)],array:[tuple:(int:2,tuple:(int:25,int:100),int:2),tuple:(int:4,tuple:(int:45,int:200),int:1)])";
    assert_both_modes_4way("r5_dbsp_zset_cancel", legacy, dot, want)
}

#[test]
fn dbsp_delay_integrate_differentiate_inverse_identities_4way_parity() -> TestRes {
    let legacy = r#"
main() -> (bool, bool, Stream(ZSet(int, int))) = {
    local s: Stream(ZSet(int, int)) = [
        zset([(1, 10, 1)]),
        zset([(2, 20, 2)]),
        zset([(1, 10, -1), (3, 30, 1)]),
    ];
    local d_of_i = s.integrate().differentiate();
    local i_of_d = s.differentiate().integrate();
    local delayed = s.delay(1);
    (d_of_i == s, i_of_d == s, delayed)
};
"#;
    let dot = r#"
main() -> (bool, bool, Stream(ZSet(int, int))) {
    s: Stream(ZSet(int, int)) = [
        zset([(1, 10, 1)]),
        zset([(2, 20, 2)]),
        zset([(1, 10, -1), (3, 30, 1)]),
    ];
    d_of_i = s.integrate().differentiate();
    i_of_d = s.differentiate().integrate();
    delayed = s.delay(1);
    (d_of_i == s, i_of_d == s, delayed)
}
"#;
    let want = "tuple:(bool:true,bool:true,array:[array:[],array:[tuple:(int:1,int:10,int:1)],array:[tuple:(int:2,int:20,int:2)]])";
    assert_both_modes_4way("r5_dbsp_di_identity", legacy, dot, want)
}

#[test]
fn bounded_tumbling_and_sliding_windows_4way_parity() -> TestRes {
    let legacy = r#"
main() -> ([(int, int, ZSet(int, int))], [(int, int, ZSet(int, int))]) = {
    local evs: Stream((int, int, int, int)) = [
        (2, 1, 10, 1),
        (8, 1, 10, 2),
        (11, 2, 20, 1),
        (9, 1, 10, -1),
    ];
    local tumbled = evs.window(10, 2);
    local slide_evs = [(2, 1, 10, 1), (7, 2, 20, 1)];
    local slid = slide_evs.sliding_window(10, 5);
    (tumbled, slid)
};
"#;
    let dot = r#"
main() -> ([(int, int, ZSet(int, int))], [(int, int, ZSet(int, int))]) {
    evs: Stream((int, int, int, int)) = [
        (2, 1, 10, 1),
        (8, 1, 10, 2),
        (11, 2, 20, 1),
        (9, 1, 10, -1),
    ];
    tumbled = evs.window(10, 2);
    slide_evs = [(2, 1, 10, 1), (7, 2, 20, 1)];
    slid = slide_evs.sliding_window(10, 5);
    (tumbled, slid)
}
"#;
    let want = "tuple:(array:[tuple:(int:0,int:10,array:[tuple:(int:1,int:10,int:2)]),tuple:(int:10,int:20,array:[tuple:(int:2,int:20,int:1)])],array:[tuple:(int:-5,int:5,array:[tuple:(int:1,int:10,int:1)]),tuple:(int:0,int:10,array:[tuple:(int:1,int:10,int:1),tuple:(int:2,int:20,int:1)]),tuple:(int:5,int:15,array:[tuple:(int:2,int:20,int:1)])])";
    assert_both_modes_4way("r5_dbsp_windows", legacy, dot, want)
}

#[test]
fn incremental_stream_join_and_distinct_4way_parity() -> TestRes {
    let legacy = r#"
main() -> (Stream([(int, (int, int), int)]), Stream(ZSet(int, int))) = {
    local wa: Stream(ZSet(int, int)) = [
        zset([(1, 10, 1)]),
        zset([(2, 20, 1)]),
        zset([(1, 10, -1)]),
    ];
    local wb: Stream(ZSet(int, int)) = [
        zset([(1, 100, 1)]),
        zset([(1, 200, 1)]),
        zset([(2, 300, 1)]),
    ];
    local dj = wa.stream_join(wb);
    local dd = [zset([(1, 10, 2)]), zset([(1, 10, -1)]), zset([(1, 10, -1)])].stream_distinct();
    (dj, dd)
};
"#;
    let dot = r#"
main() -> (Stream([(int, (int, int), int)]), Stream(ZSet(int, int))) {
    wa: Stream(ZSet(int, int)) = [
        zset([(1, 10, 1)]),
        zset([(2, 20, 1)]),
        zset([(1, 10, -1)]),
    ];
    wb: Stream(ZSet(int, int)) = [
        zset([(1, 100, 1)]),
        zset([(1, 200, 1)]),
        zset([(2, 300, 1)]),
    ];
    dj = wa.stream_join(wb);
    dd = [zset([(1, 10, 2)]), zset([(1, 10, -1)]), zset([(1, 10, -1)])].stream_distinct();
    (dj, dd)
}
"#;
    let want = "tuple:(array:[array:[tuple:(int:1,tuple:(int:10,int:100),int:1)],array:[tuple:(int:1,tuple:(int:10,int:200),int:1)],array:[tuple:(int:1,tuple:(int:10,int:100),int:-1),tuple:(int:1,tuple:(int:10,int:200),int:-1),tuple:(int:2,tuple:(int:20,int:300),int:1)]],array:[array:[tuple:(int:1,int:10,int:1)],array:[],array:[tuple:(int:1,int:10,int:-1)]])";
    assert_both_modes_4way("r5_dbsp_stream_join", legacy, dot, want)
}

#[test]
fn scoped_nested_fix_wave_scopes_and_cycle_validation_4way_parity() -> TestRes {
    let legacy = r#"
main() -> (Stream(ZSet(int, int)), bool, [int], bool, bool, bool) = {
    local edges = zset([(1, 2, 1), (2, 3, 1), (3, 1, 1), (1, 4, 1)]);
    local seeds = [zset([(1, 0, 1)]), zset([(1, 0, -1)])];
    local fix_out = nested_fix(edges, seeds, 16) else #boundary -> [];
    local hit_fuel = match nested_fix(edges, [zset([(1, 0, 1)])], 1) {
        #boundary -> true,
        _ -> false,
    };
    local entered = [0].wave_advance(0, 5) else #invalid -> [];
    local stepped = entered.wave_advance(2, 1) else #invalid -> [];
    local left_ok = stepped.wave_advance(1, 0) else #invalid -> [];
    local root_leave_err = match [0].wave_advance(1, 0) {
        #invalid -> true,
        _ -> false,
    };
    local ok_graph = wave_validate_graph(
        [0, 1, 1, 0],
        [(0, 1, 2, 0, 0), (1, 2, 1, 1, 1), (2, 3, 3, 0, 0), (3, 0, 1, 0, 1)],
    ) else #invalid -> false;
    local bad_zero_cycle = match wave_validate_graph(
        [0, 1, 1, 0],
        [(0, 1, 2, 0, 0), (1, 2, 1, 1, 1), (2, 3, 3, 0, 0), (3, 0, 0, 0, 0)],
    ) {
        #invalid -> true,
        _ -> false,
    };
    (fix_out, hit_fuel, left_ok, root_leave_err, ok_graph, bad_zero_cycle)
};
"#;
    let dot = r#"
main() -> (Stream(ZSet(int, int)), bool, [int], bool, bool, bool) {
    edges = zset([(1, 2, 1), (2, 3, 1), (3, 1, 1), (1, 4, 1)]);
    seeds = [zset([(1, 0, 1)]), zset([(1, 0, -1)])];
    fix_out = nested_fix(edges, seeds, 16) else #boundary -> [];
    hit_fuel = match nested_fix(edges, [zset([(1, 0, 1)])], 1) {
        #boundary -> true,
        _ -> false,
    };
    entered = [0].wave_advance(0, 5) else #invalid -> [];
    stepped = entered.wave_advance(2, 1) else #invalid -> [];
    left_ok = stepped.wave_advance(1, 0) else #invalid -> [];
    root_leave_err = match [0].wave_advance(1, 0) {
        #invalid -> true,
        _ -> false,
    };
    ok_graph = wave_validate_graph(
        [0, 1, 1, 0],
        [(0, 1, 2, 0, 0), (1, 2, 1, 1, 1), (2, 3, 3, 0, 0), (3, 0, 1, 0, 1)],
    ) else #invalid -> false;
    bad_zero_cycle = match wave_validate_graph(
        [0, 1, 1, 0],
        [(0, 1, 2, 0, 0), (1, 2, 1, 1, 1), (2, 3, 3, 0, 0), (3, 0, 0, 0, 0)],
    ) {
        #invalid -> true,
        _ -> false,
    };
    (fix_out, hit_fuel, left_ok, root_leave_err, ok_graph, bad_zero_cycle)
}
"#;
    let want = "tuple:(array:[array:[tuple:(int:1,int:0,int:1),tuple:(int:2,int:0,int:1),tuple:(int:3,int:0,int:1),tuple:(int:4,int:0,int:1)],array:[tuple:(int:1,int:0,int:-1),tuple:(int:2,int:0,int:-1),tuple:(int:3,int:0,int:-1),tuple:(int:4,int:0,int:-1)]],bool:true,array:[int:0],bool:true,bool:true,bool:true)";
    assert_both_modes_4way("r5_dbsp_nested_fix_wave", legacy, dot, want)
}

#[test]
fn compiled_stream_plans_middle_end_stream_fuse_and_trace_order_cert() -> TestRes {
    let src = r#"
main() -> (int, [(int, (int, int), int)], [(int, (int, int), int)]) = {
    local raw = zset([(1, 10, 2), (2, 20, 1), (3, -5, 1)]);
    local d0 = raw.zset_distinct();
    local f1 = d0.zset_filter(1, 0);
    local m1 = f1.zset_map(1, 5);
    local d1 = m1.zset_distinct();
    local cnt = d1.zset_count();
    local right = zset([(1, 100, 1), (2, 200, 1)]);
    local j1 = zset([(1, 5, 1)]).zset_join(right);
    local j2 = zset([(2, 7, 1)]).zset_join(right);
    (cnt, j1, j2)
};
"#;
    let unit_off = compile_source(
        "stream_fuse_off.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    assert!(
        !unit_off.has_errors(),
        "{}",
        unit_off.render_diagnostics(DiagFormat::Plain)
    );
    let pre_plans = &unit_off
        .elaborated()
        .ok_or("missing elab")?
        .module
        .stream_plans;
    assert!(
        !pre_plans.is_empty(),
        "expected non-empty ZirModule.stream_plans"
    );
    let before_stages = pre_plans[0].stages.len();

    let unit_rel = compile_source("stream_fuse_rel.zed", src, CompileConfig::default())?;
    assert!(
        !unit_rel.has_errors(),
        "{}",
        unit_rel.render_diagnostics(DiagFormat::Plain)
    );
    let me = unit_rel.middle_end.ok_or("missing middle_end report")?;
    assert!(me.applied, "middle end skipped: {me}");
    assert!(
        me.stream_plans_fused >= 1,
        "expected stream_plans_fused >= 1: {me}"
    );
    assert_eq!(me.stream_fuse_certs_verified, me.stream_plans_fused);
    assert!(
        me.stream_stages_eliminated >= 2,
        "expected Arrangement CSE + Distinct elision + PushPullFuse stage elimination: {me}"
    );

    let res_plans = &unit_rel
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .stream_plans;
    assert!(!res_plans.is_empty());
    assert!(res_plans[0].stages.len() < before_stages);

    // Independent TraceOrderCert verification on BOTH PreSpecZir and fused ResidualZir.
    let pre_cert_rep = verify_compiled_trace_order(&unit_rel, false)?;
    let res_cert_rep = verify_compiled_trace_order(&unit_rel, true)?;
    assert_eq!(pre_cert_rep.grade, Grade::Proved);
    assert_eq!(res_cert_rep.grade, Grade::Proved);
    assert!(pre_cert_rep.verified_stream_plans >= 1);
    assert!(res_cert_rep.verified_stream_plans >= 1);

    let run = run_jit(&unit_rel, &RunConfig::default(), None)?;
    assert_eq!(run.live_objects, 0);
    assert_eq!(
        run.canonical,
        "tuple:(int:2,array:[tuple:(int:1,tuple:(int:5,int:100),int:1)],array:[tuple:(int:2,tuple:(int:7,int:200),int:1)])"
    );

    // Also verify DotAssign compilation populates stream_plans + passes stream_fuse + TraceOrderCert.
    let dot_src = r#"
main() -> int {
    raw = zset([(1, 10, 2), (2, 20, 1)]);
    d0 = raw.zset_distinct();
    d0.zset_filter(1, 0).zset_map(1, 5).zset_distinct().zset_count()
}
"#;
    let unit_dot = compile_source_with_mode(
        "stream_fuse_dot.zed",
        dot_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit_dot.has_errors(),
        "{}",
        unit_dot.render_diagnostics(DiagFormat::Plain)
    );
    let me_dot = unit_dot.middle_end.ok_or("missing dot middle_end report")?;
    assert!(
        me_dot.applied && me_dot.stream_plans_fused >= 1 && me_dot.stream_fuse_certs_verified >= 1
    );
    let cert_dot = verify_compiled_trace_order(&unit_dot, true)?;
    assert_eq!(cert_dot.grade, Grade::Proved);
    assert!(cert_dot.verified_stream_plans >= 1);
    let run_dot = run_jit(&unit_dot, &RunConfig::default(), None)?;
    assert_eq!(run_dot.live_objects, 0);
    assert_eq!(run_dot.canonical, "int:2");

    // Negative control: tamper with the real compiler-emitted StreamFuseCert in 3 ways.
    let opt = optimize_stream_plan(&pre_plans[0], &StreamFuseConfig::all())?;
    verify_stream_fuse_cert_strict(&pre_plans[0], &opt.optimized, &opt.cert)?;

    let mut bad_digest = opt.cert.clone();
    bad_digest.cert_digest.0[0] ^= 0xFF;
    assert!(verify_stream_fuse_cert_strict(&pre_plans[0], &opt.optimized, &bad_digest).is_err());

    let mut bad_after = opt.cert.clone();
    bad_after.after_digest.0[1] ^= 0x01;
    assert!(verify_stream_fuse_cert_strict(&pre_plans[0], &opt.optimized, &bad_after).is_err());

    let mut truncated_steps = opt.cert.clone();
    truncated_steps.steps.clear();
    assert!(
        verify_stream_fuse_cert_strict(&pre_plans[0], &opt.optimized, &truncated_steps).is_err()
    );
    Ok(())
}

#[test]
fn negative_controls_invalid_window_zero_delay_cycle_and_dynamic_rejection() -> TestRes {
    // 1. Static compile-time rejection of invalid window sizes, zero delay, bad modulo, and zero fix fuel.
    for bad_src in [
        "main() -> Any = [(0, 1, 2, 1)].window(0, 0);",
        "main() -> Any = [(0, 1, 2, 1)].window(-5, 0);",
        "main() -> Any = [(0, 1, 2, 1)].window(10, -1);",
        "main() -> Any = [(0, 1, 2, 1)].sliding_window(0, 5);",
        "main() -> Any = [(0, 1, 2, 1)].sliding_window(10, 0);",
        "main() -> Any = [zset([(1, 1, 1)])].delay(0);",
        "main() -> Any = nested_fix(zset([(1, 2, 1)]), [zset([(1, 0, 1)])], 0);",
        "main() -> Any = zset([(1, 2, 1)]).zset_filter(5, 0);",
        "main() -> Any = zset([(1, 2, 1)]).zset_map(5, 0);",
        "main() -> Any = window([(0, 1, 2, 1)]);",
    ] {
        let unit = compile_source("neg_static.zed", bad_src, CompileConfig::default())?;
        assert!(
            unit.has_errors(),
            "expected static compile-time rejection for `{bad_src}`"
        );
    }

    // 2. Dynamic runtime invalid window width & delay depth fail closed with `#invalid` across 4 tiers.
    let dyn_legacy = r#"
check_bad(w: int) -> (bool, bool) = {
    local bad_win = match [(0, 1, 10, 1)].window(w, 0) {
        #invalid -> true,
        _ -> false,
    };
    local bad_del = match [zset([(1, 1, 1)])].delay(w) {
        #invalid -> true,
        _ -> false,
    };
    (bad_win, bad_del)
};
main() -> (bool, bool) = check_bad(0);
"#;
    let dyn_dot = r#"
check_bad(w: int) -> (bool, bool) {
    bad_win = match [(0, 1, 10, 1)].window(w, 0) {
        #invalid -> true,
        _ -> false,
    };
    bad_del = match [zset([(1, 1, 1)])].delay(w) {
        #invalid -> true,
        _ -> false,
    };
    (bad_win, bad_del)
}
main() -> (bool, bool) { check_bad(0) }
"#;
    assert_both_modes_4way(
        "r5_dbsp_dyn_invalid",
        dyn_legacy,
        dyn_dot,
        "tuple:(bool:true,bool:true)",
    )?;

    // 3. Zero-delay cycle `Delta(C) == 0` (including inner-only feedback erased by LeaveScope)
    //    rejected fail-closed by ZIR validator AND middle-end stream_fuse_pass!
    let mk_s = |id, sc, kind| StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: WaveScopeDepth(sc),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    };
    let zero_delay_cycle = StreamPlan {
        stages: vec![
            mk_s(
                0,
                0,
                StreamStageKind::Map {
                    input: StreamStageId(3),
                    op: StreamMapOp::Identity,
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            mk_s(
                1,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(0),
                    inner_scope: 1,
                },
            ),
            mk_s(
                2,
                1,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(1),
                    step_inc: 1,
                },
            ),
            mk_s(
                3,
                0,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(2),
                },
            ),
        ],
        outputs: vec![StreamStageId(3)],
    };
    assert!(validate_stream_plan(&zero_delay_cycle).is_err());
    let mut bad_mod = ZirModule::new();
    bad_mod.stream_plans.push(zero_delay_cycle);
    assert!(run_stream_fuse_pass(&mut bad_mod).is_err());
    Ok(())
}

#[test]
fn all_filter_map_predicates_free_calls_and_default_lateness_window_4way_parity() -> TestRes {
    let legacy = r#"
main() -> (int, int, int, [(int, int, ZSet(int, int))]) = {
    local z = zset([(1, 10, 1), (2, 20, 2), (3, 15, -1)]);
    local f0 = zset_filter(z, 0, 0);
    local f2 = f0.zset_filter(2, 25);
    local f3 = f2.zset_filter(3, 1);
    local f4 = f3.zset_filter(4, 3);
    local f5 = f4.zset_filter(5, 5);
    local f6 = f5.zset_filter(6, 0);
    local m0 = zset_map(f6, 0, 0);
    local m2a = m0.zset_map(2, 1);
    local m2b = m2a.zset_map(2, 2);
    local m3 = m2b.zset_map(3, 1);
    local m4 = m3.zset_map(4, 2);
    local m5 = m4.zset_map(5, 3);
    local m0z = z.zset_map(2, 0);
    local w_def = [(2, 1, 10), (12, 2, 20)].window(10);
    (zset_count(m5), zset_count(m0z), zset_count(zset_add(z, zset_negate(z))), w_def)
};
"#;
    let dot = r#"
main() -> (int, int, int, [(int, int, ZSet(int, int))]) {
    z = zset([(1, 10, 1), (2, 20, 2), (3, 15, -1)]);
    f0 = zset_filter(z, 0, 0);
    f2 = f0.zset_filter(2, 25);
    f3 = f2.zset_filter(3, 1);
    f4 = f3.zset_filter(4, 3);
    f5 = f4.zset_filter(5, 5);
    f6 = f5.zset_filter(6, 0);
    m0 = zset_map(f6, 0, 0);
    m2a = m0.zset_map(2, 1);
    m2b = m2a.zset_map(2, 2);
    m3 = m2b.zset_map(3, 1);
    m4 = m3.zset_map(4, 2);
    m5 = m4.zset_map(5, 3);
    m0z = z.zset_map(2, 0);
    w_def = [(2, 1, 10), (12, 2, 20)].window(10);
    (zset_count(m5), zset_count(m0z), zset_count(zset_add(z, zset_negate(z))), w_def)
}
"#;
    // f6 retains (1,10,+1) and (2,20,+2) -> total weight 3; m0z preserves total weight 1+2-1 = 2.
    let want = "tuple:(int:3,int:2,int:0,array:[tuple:(int:0,int:10,array:[tuple:(int:1,int:10,int:1)]),tuple:(int:10,int:20,array:[tuple:(int:2,int:20,int:1)])])";
    assert_both_modes_4way("r5_dbsp_all_preds_maps", legacy, dot, want)
}

#[test]
fn array_union_receivers_wave_advance_and_stream_plans_cert_tamper_regressions() -> TestRes {
    // 1. Chained `else #invalid -> []`, `else #boundary -> []`, and conditional array-union
    //    receivers across `wave_advance`, `delay`, and `zset_count` in both syntax modes.
    let legacy = r#"
run_chain(pick: bool) -> ([int], Stream(ZSet(int, int)), int) = {
    local base = if pick { [0] } else { [] };
    local entered = base.wave_advance(0, 3) else #invalid -> [];
    local stepped = entered.wave_advance(2, 2) else #invalid -> [];
    local left_ok = stepped.wave_advance(1, 0) else #invalid -> [];
    local edges = zset([(1, 2, 1)]);
    local reach = nested_fix(edges, [zset([(1, 0, 1)])], 8) else #boundary -> [];
    local delayed_reach = reach.delay(1);
    local z_union = if pick { zset([(1, 10, 2)]) } else { [] };
    (left_ok, delayed_reach, z_union.zset_count())
};
main() -> ([int], Stream(ZSet(int, int)), int) = run_chain(true);
"#;
    let dot = r#"
run_chain(pick: bool) -> ([int], Stream(ZSet(int, int)), int) {
    base = if pick { [0] } else { [] };
    entered = base.wave_advance(0, 3) else #invalid -> [];
    stepped = entered.wave_advance(2, 2) else #invalid -> [];
    left_ok = stepped.wave_advance(1, 0) else #invalid -> [];
    edges = zset([(1, 2, 1)]);
    reach = nested_fix(edges, [zset([(1, 0, 1)])], 8) else #boundary -> [];
    delayed_reach = reach.delay(1);
    z_union = if pick { zset([(1, 10, 2)]) } else { [] };
    (left_ok, delayed_reach, z_union.zset_count())
}
main() -> ([int], Stream(ZSet(int, int)), int) { run_chain(true) }
"#;
    assert_both_modes_4way(
        "r5_dbsp_union_recv_regress",
        legacy,
        dot,
        "tuple:(array:[int:0],array:[array:[]],int:2)",
    )?;

    // 2. Negative controls: non-array and mixed array|int union receivers MUST still fail closed.
    for bad_src in [
        "main() -> Any = 42.wave_advance(0, 1);",
        "bad_mix(c: bool) -> Any = (if c { [0] } else { 1 }).wave_advance(0, 1); main() -> Any = bad_mix(true);",
    ] {
        let unit = compile_source("neg_union_recv.zed", bad_src, CompileConfig::default())?;
        assert!(
            unit.has_errors(),
            "expected E_NOT_CALLABLE rejection for `{bad_src}`"
        );
        assert!(
            unit.render_diagnostics(DiagFormat::Plain)
                .contains("E_NOT_CALLABLE"),
            "expected E_NOT_CALLABLE for `{bad_src}`"
        );
    }

    // 3. Real `zed-opt` -> `zed-verify::verify_combined_cert` with attached `stream_plans`:
    //    honest optimization replays to `Grade::Proved`, while tampering `after.stream_plans`
    //    MUST fail closed even with recomputed endpoint hashes.
    let src = r#"
main() -> int = {
    local _dead = 1 + 2;
    local raw = zset([(1, 10, 2), (2, 20, 1)]);
    raw.zset_distinct().zset_filter(1, 0).zset_map(1, 5).zset_distinct().zset_count()
};
"#;
    let unit_off = compile_source(
        "cert_stream_plans.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    assert!(!unit_off.has_errors());
    let mut before = unit_off
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    before.ddg_ranks.clear();
    for fact in &mut before.edge_facts {
        if fact.alias == AliasClass::Unique {
            fact.alias = AliasClass::Unknown;
        }
    }
    assert!(!before.stream_plans.is_empty());

    let opt = optimize_module(&before, &unit_off.interner, &PipelineOptConfig::release())?;
    assert!(
        !opt.cert.steps.is_empty(),
        "expected at least one certified law step on DBSP residual module"
    );
    let audit = verify_combined_cert(
        &before,
        &opt.module,
        &opt.cert,
        &unit_off.interner,
        &CombinedReplayContext::strict(),
    )?;
    assert_eq!(audit.grade, Grade::Proved);

    let mut tampered = opt.module;
    tampered.stream_plans.clear();
    let tampered_h = alpha_hash_module(&tampered, &unit_off.interner)?;
    let mut forged_cert = opt.cert;
    forged_cert.final_addr = tampered_h;
    if let Some(last) = forged_cert.steps.last_mut() {
        last.after = tampered_h;
    }
    assert!(
        verify_combined_cert(
            &before,
            &tampered,
            &forged_cert,
            &unit_off.interner,
            &CombinedReplayContext::strict(),
        )
        .is_err(),
        "tampering with after.stream_plans must fail closed in verify_combined_cert"
    );
    Ok(())
}
