//! End-to-end production pipeline integration tests for:
//! 1. `R9-01c/reactive-engine` & `R9-01c/retained-ports` (`ChangeStratum`, 4-axis
//!    `ReactivityProfile`, trap-safe RVSDG hoisting, Rule-6 cross-port `RetainedPort`
//!    knapsack + DOM/GPU/SQL commutation law, `--remarks=opt` & `--remarks=reactive`);
//! 2. `R9-01a/lsp-core` & `R9-00b/reactive-live-patch` (incremental `CompileDag`
//!    workspace `LspWorkspaceSession`, Patchable `UnitImage`, Prelinked-Host Fast Dev
//!    Link with `0` LLD calls, hover/goto/semantic-tokens/inlay-facts/pure watch probes,
//!    and single-function `LivePatchEngine` + W^X `LiveCodeTable` hot-patching);
//! 3. `R9-01b/live-debug` (`--debug-nan-origin` first-stage provenance pinpointing +
//!    zero-overhead disabled bypass + time-travel `Replay`/`Continue` atomic resume).
//!
//! Exercises BOTH `SyntaxMode::Legacy` and `SyntaxMode::DotAssign`, full 4-way
//! differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols, `live_objects() == 0`), and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::live_debug::{
    FloatClass, LiveDebugConfig, LiveDebugError, LiveDebugSession, NanOriginConfig,
    ReplayContinueMode, inspect_nan_origin_source, inspect_nan_origin_unit, nan_origin_fast_bypass,
};
use zed_driver::live_eval::LivePatchCap as ExecPatchCap;
use zed_driver::live_patch::LivePatchCap;
use zed_driver::lsp_session::{
    EditCutoffKind, HOST_RT_MANIFEST, InlayFactKind, LspSessionConfig, LspSessionError,
    LspWorkspaceSession, PrelinkedHostImage, RelocKind, RelocTarget, UnitImageError, UnitReloc,
    WatchProbeStatus,
};
use zed_driver::middle_end::reactive_pass::{
    change_to_port_stratum, port_profile_for_reactivity, reactive_stats_to_diag_docs,
    render_reactive_explain_table, run_reactive_middle_end_pass,
};
use zed_driver::{
    CompileConfig, ContinueTier, DiagFormat, MiddleEndLevel, OptLevel, OracleConfig, RemarkFilter,
    RunConfig, SyntaxMode, WaveBatch, WaveScriptStep, collect_unit_opt_remarks, compile_source,
    compile_source_with_mode, render_unit_opt_remarks, run_jit, verify_differential_with_mode,
};
use zed_hash::Digest;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::retained_port::{
    DomDynamicAttrs, DomHotCursor, DomPortAdapter, DomStaticNode, DomTemplate, GpuHotParticles,
    GpuPortAdapter, GpuShaderMesh, GpuUniforms, PortId, PortRetentionAction, PortRetentionProfile,
    PortRetentionRejectReason, PortSafety, PortSiteCandidate, PortStratum, RetainedHandlePool,
    RetainedPortError, SiteId, SqlFilterParams, SqlHotCursor, SqlPortAdapter, SqlQueryAst,
    WaveDispatchKind, plan_port_retention,
};
use zed_rt::{CANON_NAN_BITS, MockPortHost, PortCaps, ReplayWaveStamp};
use zed_span::Span;
use zed_stage::reactive::{ChangeStratum, ReactivityProfile, WaveRootSpec};
use zed_zir::NodeId;

type TestRes = Result<(), Box<dyn Error>>;

const HOIST_LOOP_LEGACY: &str = r#"
sum_inv(n: int, k: int) -> int = loop {
    initial i = 0;
    initial acc = 0;
    while i < n;
    local step = k * k + 7;
    acc' = acc + step;
    i' = i + 1;
}.acc;
main() -> int = sum_inv(6, 5);
"#;

const HOIST_LOOP_DOT_ASSIGN: &str = r#"
sum_inv(n: int, k: int) -> int = loop {
    initial i = 0;
    initial .acc = 0;
    while i < n;
    step = k * k + 7;
    acc' = acc + step;
    i' = i + 1;
}.acc;
main() -> int = sum_inv(6, 5);
"#;

// ============================================================================
// 1. R9-01c Reactive Engine, Trap-Safe Hoister, RetainedPort & --remarks=opt
// ============================================================================

#[test]
fn reactive_pipeline_hoist_profiles_remarks_and_four_way_parity() -> TestRes {
    for (tag, src, mode) in [
        (
            "r9_react_hoist_legacy",
            HOIST_LOOP_LEGACY,
            SyntaxMode::Legacy,
        ),
        (
            "r9_react_hoist_dot",
            HOIST_LOOP_DOT_ASSIGN,
            SyntaxMode::DotAssign,
        ),
    ] {
        // Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF < 1 MB`).
        let oracle = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
        assert_eq!(oracle.kernel_canonical, "int:192");
        assert_eq!(oracle.aot_canonical, "int:192");

        // Compile in Release mode and inspect wired middle-end reactive report + remarks.
        let unit = compile_source_with_mode(
            &format!("{tag}.zed"),
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            mode,
        )?;
        assert!(
            !unit.has_errors(),
            "{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let me = unit.middle_end.ok_or("missing middle_end report")?;
        assert!(me.applied);
        assert!(
            me.reactive.hoisted_nodes >= 1,
            "expected loop-invariant hoisting in `{tag}`: {me}"
        );
        assert!(me.to_string().contains("reactive_hoisted="), "{me}");

        // `--remarks=opt` and `--remarks=reactive` surface R_OPT_REACTIVE_HOIST; `none` emits 0.
        assert!(
            collect_unit_opt_remarks(&unit, OptLevel::Speed, true, RemarkFilter::None)?.is_empty()
        );
        let opt_txt = render_unit_opt_remarks(
            &unit,
            DiagFormat::Plain,
            OptLevel::Speed,
            true,
            RemarkFilter::Opt,
        )?;
        assert!(opt_txt.contains("R_OPT_REACTIVE_HOIST"), "{opt_txt}");
        let react_txt = render_unit_opt_remarks(
            &unit,
            DiagFormat::Plain,
            OptLevel::Speed,
            true,
            RemarkFilter::Reactive,
        )?;
        assert!(react_txt.contains("R_OPT_REACTIVE_HOIST"), "{react_txt}");

        // Verify live JIT execution leaves 0 leaked objects.
        let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(jit_out.canonical, "int:192");
        assert_eq!(jit_out.live_objects, 0);
    }
    Ok(())
}

fn make_port_cand(
    site_id: u32,
    port_id: u32,
    verified: bool,
    safety: PortSafety,
    cost_imm: u64,
    res_cost: u64,
) -> PortSiteCandidate {
    PortSiteCandidate {
        site_id: SiteId(site_id),
        port_id: PortId(port_id),
        adapter_verified: verified,
        static_stratum: PortStratum::InitOnce,
        dynamic_stratum: PortStratum::WaveReactive(0),
        hot_stratum: PortStratum::HotTransient,
        safety,
        expected_waves: 64,
        change_prob_ppm: 200_000,
        cost_immediate: cost_imm,
        cost_retain: 150,
        cost_patch: 20,
        cost_invoke: 10,
        resource_cost: res_cost,
    }
}

#[test]
fn reactive_profiles_retained_ports_commutation_and_negative_controls() -> TestRes {
    assert_eq!(
        change_to_port_stratum(ChangeStratum::Static),
        PortStratum::Static
    );
    assert_eq!(
        change_to_port_stratum(ChangeStratum::InitOnce),
        PortStratum::InitOnce
    );
    assert_eq!(
        change_to_port_stratum(ChangeStratum::LoopInvariant(2)),
        PortStratum::LoopInvariant(2)
    );
    assert_eq!(
        change_to_port_stratum(ChangeStratum::WaveReactive(1)),
        PortStratum::WaveReactive(1)
    );
    assert_eq!(
        change_to_port_stratum(ChangeStratum::HotTransient),
        PortStratum::HotTransient
    );
    for prof in [
        ReactivityProfile::tiny(),
        ReactivityProfile::balanced(),
        ReactivityProfile::throughput(),
        ReactivityProfile::playground(),
        ReactivityProfile::balanced().with_budgets(50_000, 8_192, 4_096, 2),
    ] {
        assert!(port_profile_for_reactivity(prof).port_resource_budget >= 1_024);
    }

    let unit = compile_source(
        "port_sites.zed",
        HOIST_LOOP_DOT_ASSIGN,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let mut mod_clean = unit
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    mod_clean.ddg_ranks.clear();

    let candidates = vec![
        make_port_cand(1, 10, true, PortSafety::Clean, 600, 128),
        make_port_cand(2, 10, true, PortSafety::SecretOrCryptosafe, 900, 64),
        make_port_cand(3, 10, false, PortSafety::Clean, 500, 64),
        make_port_cand(4, 10, true, PortSafety::Clean, 400, 128),
    ];
    let tight_port_profile = PortRetentionProfile::custom(160, 1, 1);
    let out = run_reactive_middle_end_pass(
        &mod_clean,
        &unit.interner,
        Some(&WaveRootSpec::default()),
        ReactivityProfile::balanced(),
        tight_port_profile,
        &candidates,
    )?;
    assert_eq!(out.stats.retained_ports_admitted, 1);
    assert_eq!(
        out.port_plan.decisions[0].action,
        PortRetentionAction::RetainPortInitOnce
    );
    assert_eq!(
        out.port_plan.decisions[1].reject_reason,
        Some(PortRetentionRejectReason::SecretOrCryptosafeRefused)
    );
    assert_eq!(
        out.port_plan.decisions[2].reject_reason,
        Some(PortRetentionRejectReason::UnverifiedAdapter)
    );
    assert_eq!(
        out.port_plan.decisions[3].reject_reason,
        Some(PortRetentionRejectReason::BudgetCapacitySpill)
    );
    let table = render_reactive_explain_table(&out);
    assert!(table.contains("reactive-plan profile=#balanced"), "{table}");
    assert!(table.contains("RetainPortInitOnce"), "{table}");
    let docs = reactive_stats_to_diag_docs(Span::synthetic(), out.stats, "balanced");
    assert!(docs.iter().any(|d| d.code == "R_OPT_RETAINED_PORT"));

    // Negative control: secret node inside WaveRootSpec cannot be hoisted or LUT-emitted.
    let mut sec_spec = WaveRootSpec::default();
    for i in 0..mod_clean.nodes.len() {
        sec_spec.secret_nodes.insert(NodeId(i as u32));
    }
    let sec_out = run_reactive_middle_end_pass(
        &mod_clean,
        &unit.interner,
        Some(&sec_spec),
        ReactivityProfile::throughput(),
        PortRetentionProfile::throughput(),
        &[],
    )?;
    assert_eq!(sec_out.stats.hoisted_nodes, 0);
    assert_eq!(sec_out.stats.static_luts, 0);
    assert_eq!(sec_out.stats.memo_checkpoints, 0);

    // Cross-port DOM, GPU, and SQL adapters satisfy Retained Port Commutation Law with 0 leaks.
    verify_dom_gpu_sql_commutation()?;
    Ok(())
}

fn verify_dom_gpu_sql_commutation() -> TestRes {
    // DOM adapter: retained + early cutoff == immediate, secret rejected, 0 leaked handles.
    let mut dom_pool = RetainedHandlePool::new(
        DomPortAdapter::new(PortId(1)),
        PortRetentionProfile::balanced(),
    );
    let tpl = DomTemplate {
        template_id: 7,
        static_nodes: vec![
            DomStaticNode {
                tag_id: 1,
                base_width: 100,
                base_height: 40,
                style_hash: 0xAA,
            },
            DomStaticNode {
                tag_id: 2,
                base_width: 80,
                base_height: 20,
                style_hash: 0xBB,
            },
        ],
    };
    assert_eq!(
        dom_pool.retain_init_once(&tpl, PortSafety::SecretOrCryptosafe),
        Err(RetainedPortError::SecretRetentionForbidden)
    );
    let dyn_a = DomDynamicAttrs {
        theme_scale: 2,
        scroll_offset: 12,
        visible_flags: 0b11,
    };
    let hot1 = DomHotCursor {
        cursor_x: 15,
        cursor_y: 25,
        hover_slot: 0,
    };
    let hot2 = DomHotCursor {
        cursor_x: 42,
        cursor_y: 8,
        hover_slot: 1,
    };
    let w1 = dom_pool.dispatch_wave(
        &tpl,
        &dyn_a,
        &hot1,
        PortSafety::Clean,
        PortRetentionAction::RetainPortInitOnce,
    )?;
    assert_eq!(w1.kind, WaveDispatchKind::RetainedMiss);
    assert_eq!(
        w1.output,
        dom_pool.submit_immediate_oracle(&tpl, &dyn_a, &hot1)?
    );
    let w2 = dom_pool.dispatch_wave(
        &tpl,
        &dyn_a,
        &hot2,
        PortSafety::Clean,
        PortRetentionAction::RetainPortInitOnce,
    )?;
    assert_eq!(w2.kind, WaveDispatchKind::RetainedHitEarlyCutoff);
    assert_eq!(
        w2.output,
        dom_pool.submit_immediate_oracle(&tpl, &dyn_a, &hot2)?
    );
    let _ = dom_pool.release_all()?;
    assert_eq!(dom_pool.live_handles(), 0);

    // GPU adapter commutation law + 0 leaked handles.
    let mut gpu_pool = RetainedHandlePool::new(
        GpuPortAdapter::new(PortId(2)),
        PortRetentionProfile::balanced(),
    );
    let mesh = GpuShaderMesh {
        shader_id: 3,
        vertices: vec![[1, 2, 3], [4, 5, 6]],
    };
    let unif = GpuUniforms {
        scale_xyz: [2, 3, 4],
        translate_xyz: [10, 20, 30],
        material_id: 9,
    };
    let parts = GpuHotParticles {
        particle_seed: 17,
        particle_count: 32,
        frame_tick: 1,
    };
    let gw = gpu_pool.dispatch_wave(
        &mesh,
        &unif,
        &parts,
        PortSafety::Clean,
        PortRetentionAction::RetainPortInitOnce,
    )?;
    assert_eq!(
        gw.output,
        gpu_pool.submit_immediate_oracle(&mesh, &unif, &parts)?
    );
    let _ = gpu_pool.release_all()?;
    assert_eq!(gpu_pool.live_handles(), 0);

    // SQL adapter commutation law + 0 leaked handles.
    let mut sql_pool = RetainedHandlePool::new(
        SqlPortAdapter::new(PortId(3)),
        PortRetentionProfile::balanced(),
    );
    let ast = SqlQueryAst {
        table_id: 5,
        column_weights: vec![10, 20, 30, 40],
        base_offset: 3,
    };
    let flt = SqlFilterParams {
        min_key: 15,
        max_key: 35,
        multiplier: 2,
    };
    let cur = SqlHotCursor {
        limit: 2,
        offset: 0,
        page_token: 7,
    };
    let sw = sql_pool.dispatch_wave(
        &ast,
        &flt,
        &cur,
        PortSafety::Clean,
        PortRetentionAction::RetainPortInitOnce,
    )?;
    assert_eq!(
        sw.output,
        sql_pool.submit_immediate_oracle(&ast, &flt, &cur)?
    );
    let _ = sql_pool.release_all()?;
    assert_eq!(sql_pool.live_handles(), 0);

    let u_cands: Vec<PortSiteCandidate> = (0..3)
        .map(|i| make_port_cand(100 + i, 99, true, PortSafety::Untrusted, 500, 32))
        .collect();
    let u_plan = plan_port_retention(&u_cands, PortRetentionProfile::custom(4096, 1, 1));
    assert_eq!(u_plan.retained_site_count, 1);
    assert_eq!(
        u_plan
            .decisions
            .iter()
            .filter(
                |d| d.reject_reason == Some(PortRetentionRejectReason::UntrustedHandleCapExceeded)
            )
            .count(),
        2
    );
    Ok(())
}

// ============================================================================
// 2. R9-01a LSP Workspace Session + Fast Dev Link + LivePatchEngine W^X Swap
// ============================================================================

#[test]
fn lsp_session_incremental_edit_features_watch_probes_and_wx_live_patch() -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let cfg = LspSessionConfig {
            syntax_mode: mode,
            ..LspSessionConfig::default()
        };
        let mut sess = LspWorkspaceSession::new(cfg);

        // Open 3 units: `lib.zed` -> `app.zed` (dependent) plus unrelated `other.zed`.
        let lib_v1 =
            "/// Computes scale.\nscale(x: int) -> int = x * 2;\nmain() -> int = scale(5);\n";
        let app_src = if mode == SyntaxMode::Legacy {
            "safe_div(a: int, b: int) -> int | #divByZero = a div b;\n\
             calc(x: int) -> int = {\n  local y = x + 3;\n  y * 2\n};\n\
             main() -> int = calc(7);\n\
             //> calc(7)\n\
             //> stdout <- \"impure\"\n"
        } else {
            "safe_div(a: int, b: int) -> int | #divByZero = a div b;\n\
             calc(x: int) -> int = {\n  y = x + 3;\n  y * 2\n};\n\
             main() -> int = calc(7);\n\
             //> calc(7)\n\
             //> stdout <- \"impure\"\n"
        };
        let other_src = "unrelated(n: int) -> int = n + 1;\nmain() -> int = unrelated(1);\n";

        let r0 = sess.open_unit("file:///lib.zed", lib_v1, &[])?;
        assert_eq!(r0.cutoff, EditCutoffKind::InitialOpen);
        assert_eq!(r0.lld_invocations, 0);
        let _ = sess.open_unit("file:///app.zed", app_src, &["file:///lib.zed"])?;
        let _ = sess.open_unit("file:///other.zed", other_src, &[])?;
        assert_eq!(sess.open_unit_count(), 3);

        // Identical source edit -> SourceIdentical cutoff (`0` units recompiled, `0` LLD).
        let same = sess.apply_unit_edit("file:///lib.zed", lib_v1)?;
        assert_eq!(same.cutoff, EditCutoffKind::SourceIdentical);
        assert_eq!(same.units_recompiled, 0);
        assert_eq!(same.lld_invocations, 0);

        // Body-only edit to `lib.zed` -> InterfaceEarlyCutoff (`1` unit recompiled, `0` downstream, `0` LLD).
        let lib_v2 =
            "/// Computes scale.\nscale(x: int) -> int = x * 3;\nmain() -> int = scale(5);\n";
        let body_rep = sess.apply_unit_edit("file:///lib.zed", lib_v2)?;
        assert_eq!(body_rep.cutoff, EditCutoffKind::InterfaceEarlyCutoff);
        assert_eq!(body_rep.units_recompiled, 1);
        assert!(body_rep.downstream_recompiled.is_empty());
        assert_eq!(body_rep.lld_invocations, 0);

        // Interface edit to `lib.zed` -> DirtyConePropagated touches ONLY `app.zed`, NOT `other.zed`.
        let lib_v3 = "/// Computes scale.\nscale(x: int, k: int) -> int = x * k;\nmain() -> int = scale(5, 3);\n";
        let iface_rep = sess.apply_unit_edit("file:///lib.zed", lib_v3)?;
        assert_eq!(iface_rep.cutoff, EditCutoffKind::DirtyConePropagated);
        assert_eq!(iface_rep.units_recompiled, 2);
        assert_eq!(
            iface_rep.downstream_recompiled,
            vec!["file:///app.zed".to_owned()]
        );
        assert_eq!(iface_rep.lld_invocations, 0);

        // Hover, go-to-definition, semantic tokens, inlay facts (`Type`, `FailProp`, `WatchProbe`).
        let hov = sess
            .hover("file:///app.zed", 5, 17)
            .ok_or("missing hover on calc call")?;
        assert_eq!(hov.name, "calc");
        assert!(hov.markdown.contains("calc"), "{}", hov.markdown);
        let loc = sess
            .goto_definition("file:///app.zed", 5, 17)
            .ok_or("missing goto def")?;
        assert_eq!(loc.line, 1);
        assert!(!sess.semantic_tokens("file:///app.zed").is_empty());

        // Watch probes: pure `//> calc(7)` succeeds (`20`), impure `stdout <- ...` fails closed!
        let probes1 = sess.watch_probes("file:///app.zed");
        assert_eq!(probes1.len(), 2);
        assert!(!probes1[0].cache_hit);
        assert!(
            matches!(&probes1[0].status, WatchProbeStatus::Ok { surface, .. } if surface == "20")
        );
        assert!(
            matches!(
                &probes1[1].status,
                WatchProbeStatus::RejectedImpure { .. } | WatchProbeStatus::EvalError { .. }
            ),
            "impure watch probe must fail closed: {:?}",
            probes1[1].status
        );
        let probes2 = sess.watch_probes("file:///app.zed");
        assert!(probes2[0].cache_hit);

        let inlays = sess.inlay_facts("file:///app.zed");
        assert!(inlays.iter().any(|h| h.kind == InlayFactKind::Type));
        assert!(
            inlays
                .iter()
                .any(|h| h.kind == InlayFactKind::FailProp && h.label.contains("#divByZero"))
        );
        assert!(inlays.iter().any(|h| h.kind == InlayFactKind::WatchProbe));

        // Fast dev link succeeds with 0 LLD and 0 compiler symbols.
        let fl = sess.fast_dev_link_unit("file:///app.zed")?;
        assert_eq!(fl.lld_invocations, 0);
        assert_eq!(fl.compiler_syms, 0);
        assert!(fl.linked_atoms >= 3);
    }

    // Real single-function W^X LivePatchEngine hot-swap & native invocation (zero LLD, zero leaks).
    let mut sess = LspWorkspaceSession::new(LspSessionConfig::default());
    let src_v1 = "compute(x: int) -> int = x * 2;\nmain() -> int = compute(10);\n";
    let _ = sess.open_unit("file:///live.zed", src_v1, &[])?;

    // Negative control: live_patch_function without LivePatchCap fails closed.
    assert!(matches!(
        sess.live_patch_function("file:///live.zed", "compute"),
        Err(LspSessionError::CapabilityDenied { .. })
    ));

    // Grant caps -> hot-patch v1 -> invoke natively -> edit body -> hot-patch v2 -> invoke natively!
    sess.enable_live_patch(
        LivePatchCap::new(PortCaps::deny_all(), true),
        ExecPatchCap::new(1, "r9-test"),
    );
    let p1 = sess.live_patch_function("file:///live.zed", "compute")?;
    assert_eq!(p1.exec_version, 1);
    assert_eq!(p1.lld_invocations, 0);
    assert_eq!(p1.retired_code_pages, 0);
    assert_eq!(
        sess.invoke_live_function("compute", &[Value::Int(Int::from(10))])?,
        Value::Int(Int::from(20))
    );

    let src_v2 = "compute(x: int) -> int = x * 3 + 5;\nmain() -> int = compute(10);\n";
    let ed = sess.apply_unit_edit("file:///live.zed", src_v2)?;
    assert_eq!(ed.cutoff, EditCutoffKind::InterfaceEarlyCutoff);
    assert_eq!(ed.lld_invocations, 0);
    let p2 = sess.live_patch_function("file:///live.zed", "compute")?;
    assert_eq!(p2.exec_version, 2);
    assert_eq!(p2.reclaimed_code_pages, 1);
    assert_eq!(p2.retired_code_pages, 0);
    assert_eq!(p2.lld_invocations, 0);
    assert_eq!(
        sess.invoke_live_function("compute", &[Value::Int(Int::from(10))])?,
        Value::Int(Int::from(35))
    );

    let st = sess.live_status();
    assert!(st.live_patch_enabled);
    assert_eq!(st.total_lld_invocations, 0);
    assert_eq!(st.exec_stats.retired_code_pages, 0);

    // Negative controls: unknown function, unknown URI, and UnitImage relocation / overflow checks.
    assert!(matches!(
        sess.invoke_live_function("nope", &[]),
        Err(LspSessionError::UnknownLiveFunction { .. })
    ));
    assert!(matches!(
        sess.fast_dev_link_unit("file:///absent.zed"),
        Err(LspSessionError::UnknownUri { .. })
    ));
    assert!(sess.close_unit("file:///live.zed"));
    assert!(!sess.close_unit("file:///live.zed"));
    verify_unit_image_negative_controls()?;
    Ok(())
}

fn verify_unit_image_negative_controls() -> TestRes {
    assert_eq!(HOST_RT_MANIFEST.len(), 20);
    let host = PrelinkedHostImage::default();
    assert!(host.rt_sym_addr(0).is_some());
    assert!(host.rt_sym_addr(99).is_none());

    let leaky_host = PrelinkedHostImage {
        compiler_sym_count: 1,
        ..host
    };
    assert_eq!(
        leaky_host.validate(),
        Err(UnitImageError::CompilerSymbolLeak { count: 1 })
    );
    let tiny_host = PrelinkedHostImage {
        code_region_size: 16,
        ..host
    };
    assert_eq!(tiny_host.validate(), Err(UnitImageError::InvalidHostImage));

    let unit = compile_source(
        "uimg.zed",
        "f(x: int) -> int = x + 1;\nmain() -> int = f(2);\n",
        CompileConfig::default(),
    )?;
    let res = unit.residual().ok_or("missing residual")?;
    let mut img = zed_driver::PatchableUnitImage::from_zir(
        "file:///uimg.zed",
        &res.residual_module,
        &unit.interner,
        unit.sources.get(unit.file_id),
    );
    let fl = img.fast_dev_link(host)?;
    assert_eq!(fl.lld_invocations, 0);
    assert_eq!(fl.compiler_syms, 0);

    // Unknown atom, slot overflow, OOB reloc, invalid target, and ARM alignment overflow fail closed.
    assert!(matches!(
        img.hot_patch_atom(host, "missing", 32, Digest::ZERO, None),
        Err(UnitImageError::UnknownAtom { .. })
    ));
    assert!(matches!(
        img.hot_patch_atom(host, "main", 1_000_000, Digest::ZERO, None),
        Err(UnitImageError::SlotOverflow { .. })
    ));
    assert!(matches!(
        img.hot_patch_atom(
            host,
            "main",
            32,
            Digest::ZERO,
            Some(vec![UnitReloc {
                offset: 30,
                kind: RelocKind::X86Abs64,
                target: RelocTarget::HostRtSym(0),
                addend: 0,
            }])
        ),
        Err(UnitImageError::RelocOutOfBounds { .. })
    ));
    assert!(matches!(
        img.hot_patch_atom(
            host,
            "main",
            32,
            Digest::ZERO,
            Some(vec![UnitReloc {
                offset: 4,
                kind: RelocKind::X86Pc32,
                target: RelocTarget::HostRtSym(999),
                addend: 0,
            }])
        ),
        Err(UnitImageError::InvalidRelocTarget { .. })
    ));
    assert!(matches!(
        img.hot_patch_atom(
            host,
            "main",
            32,
            Digest::ZERO,
            Some(vec![UnitReloc {
                offset: 4,
                kind: RelocKind::ArmCall26,
                target: RelocTarget::HostRtSym(0),
                addend: 1,
            }])
        ),
        Err(UnitImageError::RelocRangeOverflow { .. })
    ));
    Ok(())
}

// ============================================================================
// 3. R9-01b --debug-nan-origin Provenance & Replay/Continue Checkpoint Resume
// ============================================================================

#[test]
fn live_debug_nan_origin_pinpoints_first_stage_and_preserves_release_invariance() -> TestRes {
    let nan_div_legacy = "\
div_stage(x: f64) -> f64 = {\n\
    local z = x - x;\n\
    local bad = z / z;\n\
    bad + 10.0\n\
};\n\
main() -> f64 = div_stage(4.0);\n";

    let nan_inf_dot = "\
inf_sub(x: f64) -> f64 = {\n\
    inf_val = x / 0.0;\n\
    bad = inf_val - inf_val;\n\
    bad * 2.0\n\
};\n\
main() -> f64 = inf_sub(1.0);\n";

    // 1. Disabled mode returns immediately (`0` stages, fast bypass true).
    assert!(nan_origin_fast_bypass(NanOriginConfig::disabled(), 10_000));
    let off = inspect_nan_origin_source(
        "off.zed",
        nan_div_legacy,
        NanOriginConfig::disabled(),
        SyntaxMode::Legacy,
    )?;
    assert!(!off.enabled);
    assert_eq!(off.stages_evaluated, 0);
    assert!(off.first_nan.is_none());
    assert!(off.render_plain("off.zed").is_empty());

    // 2. Legacy `0.0 / 0.0` followed by `+ 10.0` pinpoints `div` (NOT downstream `add`)!
    let rep_div = inspect_nan_origin_source(
        "nan_div.zed",
        nan_div_legacy,
        NanOriginConfig::enabled(),
        SyntaxMode::Legacy,
    )?;
    assert!(rep_div.enabled);
    assert_eq!(rep_div.final_class, Some(FloatClass::Nan));
    assert_eq!(rep_div.final_bits, Some(CANON_NAN_BITS));
    let nan = rep_div.first_nan.as_ref().ok_or("expected first_nan")?;
    assert_eq!(nan.func_name, "div_stage");
    assert_eq!(nan.op_label, "div");
    assert_eq!(nan.in_a_class, FloatClass::Zero);
    assert_eq!(nan.in_b_class, FloatClass::Zero);
    assert_eq!(nan.out_class, FloatClass::Nan);
    assert_eq!(nan.out_bits, CANON_NAN_BITS);
    assert!(nan.line >= 1);
    assert!(rep_div.render_plain("nan_div.zed").contains("op=div"));
    assert!(rep_div.render_json().contains(r#""nan_detected":true"#));

    // 3. DotAssign `1.0 / 0.0` -> `Inf` anomaly, then `inf - inf` -> `first_nan` `op=sub`!
    let rep_inf = inspect_nan_origin_source(
        "nan_inf.zed",
        nan_inf_dot,
        NanOriginConfig::enabled(),
        SyntaxMode::DotAssign,
    )?;
    let anom = rep_inf
        .first_anomaly
        .as_ref()
        .ok_or("expected Inf first_anomaly")?;
    assert_eq!(anom.op_label, "div");
    assert_eq!(anom.out_class, FloatClass::Inf);
    let nan2 = rep_inf.first_nan.as_ref().ok_or("expected sub first_nan")?;
    assert_eq!(nan2.op_label, "sub");
    assert_eq!(nan2.in_a_class, FloatClass::Inf);
    assert_eq!(nan2.in_b_class, FloatClass::Inf);

    // 4. Clean finite program reports 0 NaNs + exact 4-way release bit-invariance (`P13(2)`).
    let clean_src = "main() -> f64 = (10.0 + 5.0) / 3.0;\n";
    let oracle = verify_differential_with_mode(
        "r9_nan_clean_parity",
        clean_src,
        &OracleConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(oracle.kernel_canonical, oracle.aot_canonical);
    let clean_unit = compile_source("clean.zed", clean_src, CompileConfig::default())?;
    let rep_clean = inspect_nan_origin_unit(&clean_unit, NanOriginConfig::enabled())?;
    assert!(rep_clean.first_nan.is_none());
    assert_eq!(rep_clean.final_class, Some(FloatClass::Normal));
    assert!(
        rep_clean
            .render_plain("clean.zed")
            .contains("nan-origins=0")
    );

    // 5. Step-budget negative control fails closed cleanly.
    let tight = NanOriginConfig {
        enabled: true,
        track_anomalies: true,
        max_steps: 1,
    };
    assert!(matches!(
        inspect_nan_origin_unit(&clean_unit, tight),
        Err(LiveDebugError::TraceBudgetExceeded { max_steps: 1 })
    ));
    Ok(())
}

#[test]
fn live_debug_replay_continue_checkpoints_and_atomic_migration_rejection() -> TestRes {
    let caps = PortCaps::stdio();
    let mut session = LiveDebugSession::new(LiveDebugConfig {
        nan_origin: NanOriginConfig::enabled(),
        syntax_mode: SyntaxMode::Legacy,
        port_caps: caps.clone(),
    });
    let waves = vec![
        WaveBatch {
            stamp: ReplayWaveStamp {
                wave_epoch: 1,
                arrival_seq: 0,
            },
            input_digest: 11,
            steps: vec![WaveScriptStep::Stdout(b"tick1\n".to_vec())],
        },
        WaveBatch {
            stamp: ReplayWaveStamp {
                wave_epoch: 2,
                arrival_seq: 0,
            },
            input_digest: 22,
            steps: vec![WaveScriptStep::Stdout(b"tick2\n".to_vec())],
        },
        WaveBatch {
            stamp: ReplayWaveStamp {
                wave_epoch: 3,
                arrival_seq: 0,
            },
            input_digest: 33,
            steps: vec![WaveScriptStep::Stdout(b"tick3\n".to_vec())],
        },
    ];

    let v1 = "step(x: int) -> int = x + 10;\nmain() -> int = step(5);\n";
    let tl = session.record_run("sim.zed", v1, 100, &waves, MockPortHost::new(caps.clone()))?;
    assert_eq!(tl.run_canonical, "int:15");
    assert_eq!(tl.checkpoints.len(), 3);
    assert_eq!(tl.seek_checkpoint_o1(1).map(|c| c.wave_epoch), Some(2));
    assert_eq!(
        tl.find_checkpoint_by_epoch(3).map(|c| c.wave_index),
        Some(2)
    );

    // 1. Strict `Replay` mode on edited program suppresses all 3 prior outputs and succeeds.
    let v2 = "step(x: int) -> int = x + 20;\nmain() -> int = step(5);\n";
    let rep_replay = session.apply_live_edit_and_resume(
        "sim.zed",
        v2,
        ReplayContinueMode::Replay,
        &waves,
        None,
    )?;
    assert_eq!(rep_replay.mode_tag, "replay");
    assert_eq!(rep_replay.waves_replayed, 3);
    assert_eq!(rep_replay.live_waves_continued, 0);
    assert_eq!(rep_replay.prior_outputs_suppressed, 3);
    assert_eq!(rep_replay.edited_run_canonical, "int:25");
    assert_eq!(rep_replay.edited_live_objects, 0);
    assert!(
        rep_replay
            .render_json()
            .contains(r#""schema":"zed.debug.replay_continue.v1""#)
    );

    // 2. `Continue` mode (`RecomputeDownstream`) replays waves 1..2 and continues wave 3 live!
    let v3 = "step(x: int) -> int = x * 4;\nmain() -> int = step(5);\n";
    let rep_cont = session.apply_live_edit_and_resume(
        "sim.zed",
        v3,
        ReplayContinueMode::Continue {
            checkpoint_wave: 3,
            new_schema_hash: 100,
            migration_ok: None,
        },
        &waves,
        Some(MockPortHost::new(caps.clone())),
    )?;
    assert_eq!(rep_cont.mode_tag, "continue");
    assert_eq!(
        rep_cont.continue_tier,
        Some(ContinueTier::RecomputeDownstream)
    );
    assert_eq!(rep_cont.waves_replayed, 2);
    assert_eq!(rep_cont.live_waves_continued, 1);
    assert_eq!(rep_cont.edited_run_canonical, "int:20");
    assert_eq!(rep_cont.edited_live_objects, 0);

    // 3. Negative control: schema drift without `--migrate` or with failing `--migrate` fails
    //    closed ATOMICALLY, preserving active timeline (`int:20`, `schema_hash == 100`) intact!
    let v4 = "step(x: int) -> int = x * 10;\nmain() -> int = step(5);\n";
    for bad_mig in [None, Some(false)] {
        let err = session.apply_live_edit_and_resume(
            "sim.zed",
            v4,
            ReplayContinueMode::Continue {
                checkpoint_wave: 2,
                new_schema_hash: 200,
                migration_ok: bad_mig,
            },
            &waves,
            Some(MockPortHost::new(caps.clone())),
        );
        assert!(matches!(err, Err(LiveDebugError::MigrationRejected { .. })));
        let intact = session.timeline().ok_or("timeline lost")?;
        assert_eq!(intact.run_canonical, "int:20");
        assert_eq!(intact.schema_hash, 100);
    }

    // 4. Negative control: non-deterministic/tampered wave stdout fails closed without mutating state.
    let mut bad_waves = waves.clone();
    bad_waves[0].steps = vec![WaveScriptStep::Stdout(b"TAMPERED\n".to_vec())];
    assert!(matches!(
        session.apply_live_edit_and_resume(
            "sim.zed",
            v4,
            ReplayContinueMode::Replay,
            &bad_waves,
            None
        ),
        Err(LiveDebugError::NonDeterministicReplay { .. })
    ));
    assert_eq!(session.timeline().ok_or("missing")?.run_canonical, "int:20");

    // 5. Valid atomic `--migrate` (`Some(true)`) commits cleanly to schema 200!
    let rep_mig = session.apply_live_edit_and_resume(
        "sim.zed",
        v4,
        ReplayContinueMode::Continue {
            checkpoint_wave: 2,
            new_schema_hash: 200,
            migration_ok: Some(true),
        },
        &waves,
        Some(MockPortHost::new(caps)),
    )?;
    assert_eq!(rep_mig.continue_tier, Some(ContinueTier::RequiresMigration));
    assert_eq!(rep_mig.edited_run_canonical, "int:50");
    assert_eq!(session.timeline().ok_or("missing")?.schema_hash, 200);
    Ok(())
}
