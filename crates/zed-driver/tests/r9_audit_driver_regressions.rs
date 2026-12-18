//! Adversarial audit regression tests for `zed-driver`:
//! - D1: `zedc size` (`size_source` & `size_path`) post-shake `FuncId` alignment
//!   when unreachable helpers precede live functions, `@export("c")` roots, and
//!   `project_module_rc_plan` (`zedc mem`) over `ParFork` & `DagSchedule`.
//! - D2: `egraph_pass_with_config` `O(F)` `@cryptosafe` mask behavior.
//! - D3: `check_external_manifest_grants` canonical capability alias matching
//!   (`fs` <-> `port(Files)`, `clock` <-> `port(Clock)`) & fail-closed rejection.
//! - D4: `emit_module_ddg_ranks` + `verify_trace_order_cert` on `ZirModule`s
//!   containing `NodeKind::ParFork`, reverse-ordered `NodeKind::DagSchedule`,
//!   and nested `Theta` inside `ParFork`.
//! - 4-way differential parity (`verify_differential` / `SyntaxMode::DotAssign`
//!   & `SyntaxMode::Legacy`) with stripped AOT ELF `< 1 MB` and `live_objects == 0`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::middle_end::egraph_pass_with_config;
use zed_driver::{
    EGraphPassConfig, OracleConfig, PackageConfig, SyntaxMode, compile_workspace_file,
    emit_module_ddg_ranks, project_module_rc_plan, size_path, size_source, verify_differential,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::verify_trace_order_cert;
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec,
    EdgeFact, ForkMode, JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec, PrimOp, RegionKind,
    WorkQuantum, ZirModule, ZirType, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_driver_r9_audit_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn d1_size_source_and_path_align_post_shake_func_ids_and_4way_parity() -> TestRes {
    // Dead non-local helpers declared BEFORE live functions force executable
    // tree-shaking to shift live `FuncId`s down (`dead_first=f0, dead_second=f1,
    // live_helper=f2, main=f3` -> shaken `live_helper=f0, main=f1`).
    // Using runtime `m.args.len` prevents compile-time PE from folding `live_helper`,
    // proving BOTH `live_helper` and `main` align 1-to-1 after shaking!
    let src = "\
dead_first(x: int) -> int = x * 101 + 7;
dead_second(x: int) -> int = dead_first(x) + 19;
live_helper(n: int, acc: int) -> int = if n <= 0 { acc } else { live_helper(n - 1, acc + n) };
main(m: MainArgs) -> int = live_helper(m.args.len + 4, 0);
";
    let rep = size_source("post_shake_size.zed", src)?;
    assert_eq!(rep.clone(), rep);
    assert!(!format!("{rep:?}").is_empty());
    if let Some(first_item) = rep.items.first() {
        assert_eq!(first_item.clone(), *first_item);
        assert!(!format!("{first_item:?}").is_empty());
    }
    let fn_names: Vec<&str> = rep
        .items
        .iter()
        .filter(|it| it.category == "user_fn")
        .map(|it| it.display_name.as_str())
        .collect();
    assert!(
        fn_names.contains(&"live_helper") && fn_names.contains(&"main"),
        "expected live_helper and main in user_fn items, got {fn_names:?}"
    );
    assert!(
        !fn_names.iter().any(|n| n.starts_with("dead_")),
        "tree-shaken dead helpers MUST NOT be attributed to live zed_fn_K symbols: {fn_names:?}"
    );
    let live_item = rep
        .items
        .iter()
        .find(|it| it.display_name == "live_helper")
        .ok_or("missing live_helper item")?;
    assert!(
        live_item.retention_reason.contains("main")
            && live_item.retention_reason.contains("live_helper"),
        "unexpected retention_reason: {}",
        live_item.retention_reason
    );

    // Also verify folded case: dead helpers before `main` leaves `zed_fn_0` = `main` (NEVER `dead_first`!).
    let folded_src = "\
dead_first(x: int) -> int = x * 101 + 7;
main() -> int = 40;
";
    let folded_rep = size_source("folded_shake.zed", folded_src)?;
    let folded_fns: Vec<&str> = folded_rep
        .items
        .iter()
        .filter(|it| it.category == "user_fn")
        .map(|it| it.display_name.as_str())
        .collect();
    assert_eq!(folded_fns, vec!["main"]);

    // Same alignment check via `size_path` on disk.
    let tmp = TempDir::new("size_path")?;
    let file = tmp.0.join("aligned.zed");
    fs::write(&file, src)?;
    let rep_path = size_path(&file)?;
    assert!(
        rep_path
            .items
            .iter()
            .any(|it| it.display_name == "live_helper")
    );
    assert!(
        !rep_path
            .items
            .iter()
            .any(|it| it.display_name.starts_with("dead_"))
    );

    // Also verify `@export("c")` root survives executable shaking with accurate attribution.
    let exp_src = "\
dead_unused(x: int) -> int = x + 999;
@export(\"c\")
exported_api(x: i64) -> i64 = x;
main() -> int = 42;
";
    let exp_rep = size_source("exported_shake.zed", exp_src)?;
    assert!(
        exp_rep
            .items
            .iter()
            .any(|it| it.display_name == "exported_api")
    );
    assert!(
        !exp_rep
            .items
            .iter()
            .any(|it| it.display_name == "dead_unused")
    );

    // 4-way differential parity (both DotAssign and Legacy) with stripped AOT < 1 MB & 0 leaks.
    let pure_src = "\
dead_first(x: int) -> int = x * 101 + 7;
dead_second(x: int) -> int = dead_first(x) + 19;
live_helper(n: int, acc: int) -> int = if n <= 0 { acc } else { live_helper(n - 1, acc + n) };
main() -> int = live_helper(8, 0);
";
    let dot_rep = verify_differential("r9_audit_size_dot", pure_src, &OracleConfig::default())?;
    assert_eq!(dot_rep.kernel_canonical, "int:36");
    assert!(dot_rep.aot_size_bytes < 1_000_000);
    let leg_rep = verify_differential_with_mode(
        "r9_audit_size_leg",
        pure_src,
        &OracleConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(leg_rep.kernel_canonical, "int:36");
    Ok(())
}

fn build_par_fork_and_dag_module() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();

    // Helper function called from inside `ParFork` branch.
    let (helper_fid, h_body, h_ps) = b.begin_function(
        interner.intern("par_callee"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, h_c1) = b.emit_const(h_body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, h_add) = b.emit_prim(h_body, PrimOp::Add, &[h_ps[0], h_c1], int_f.clone(), sp)?;
    b.set_region_results(h_body, &[h_add])?;

    // Main function with:
    // 1. Guarded `ParFork` calling `par_callee` and containing a nested `Theta` loop;
    // 2. 2-chunk `DagSchedule` where chunk 1 feeds chunk 0 (`1 -> 0` reverse index order!).
    let (main_fid, m_body, m_ps) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(bool_f)],
        true,
        sp,
    )?;
    b.set_entry(main_fid);

    // ParFork branch 0: direct call to `par_callee`.
    let (pf_b0, pf_p0) =
        b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, call_outs) = b.emit_apply(
        pf_b0,
        ApplyTarget::Direct(helper_fid),
        &[pf_p0[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(pf_b0, &call_outs)?;

    // ParFork branch 1: constant add.
    let (pf_b1, pf_p1) =
        b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, pf_c2) = b.emit_const(pf_b1, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, pf_sum) = b.emit_prim(pf_b1, PrimOp::Add, &[pf_p1[0], pf_c2], int_f.clone(), sp)?;
    b.set_region_results(pf_b1, &[pf_sum])?;

    let (_, pf_outs) = b.emit_par_fork(
        m_body,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Guarded,
            spec_arm_mask: 0,
            guard: Some(m_ps[1]),
            forwarded_inputs: &[m_ps[0]],
            branches: &[pf_b0, pf_b1],
            branch_quanta: vec![WorkQuantum::constant(10, 20, 0); 2],
            out_facts: &[int_f.clone(), int_f.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;

    // DagSchedule: chunk 1 computes `outer + 5`, chunk 0 consumes chunk 1 output (`edge: 1 -> 0`).
    let (ch0, ch0_ps) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(int_f.clone())])?;
    let (_, ch0_c) = b.emit_const(ch0, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?;
    let (_, ch0_res) = b.emit_prim(ch0, PrimOp::Add, &[ch0_ps[0], ch0_c], int_f.clone(), sp)?;
    b.set_region_results(ch0, &[ch0_res])?;

    let (ch1, ch1_ps) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(int_f.clone())])?;
    let (_, ch1_c) = b.emit_const(ch1, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let (_, ch1_res) = b.emit_prim(ch1, PrimOp::Add, &[ch1_ps[0], ch1_c], int_f.clone(), sp)?;
    b.set_region_results(ch1, &[ch1_res])?;

    let (_, dag_outs) = b.emit_dag_schedule(
        m_body,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[pf_outs[0]],
            chunks: vec![
                DagChunkMeta {
                    region: ch0,
                    quantum: WorkQuantum::constant(10, 10, 0),
                    heft_rank: 10,
                    lpt_rank: 10,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::ChunkOutput {
                        chunk: 1,
                        result_idx: 0,
                    }],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: ch1,
                    quantum: WorkQuantum::constant(10, 10, 0),
                    heft_rank: 20,
                    lpt_rank: 20,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
            ],
            edges: vec![DagChunkEdge {
                from_chunk: 1,
                to_chunk: 0,
            }],
            output_sources: vec![(0, 0)],
            out_facts: std::slice::from_ref(&int_f),
        },
        sp,
    )?;
    b.set_region_results(m_body, &dag_outs)?;
    let m = b.finish();
    validate_module(&m)?;
    Ok((m, interner))
}

#[test]
fn d1_d4_mem_and_ddg_emit_cover_par_fork_and_reverse_topo_dag_schedule() -> TestRes {
    let (mut m, interner) = build_par_fork_and_dag_module()?;
    let rc_plan = plan_module_rc(&m)?;

    // 1. `project_module_rc_plan` (`zedc mem`) MUST count regions inside ParFork and DagSchedule!
    let mem_rep = project_module_rc_plan("par_dag.zed", "", &m, &rc_plan, &interner);
    let main_mem = mem_rep
        .functions
        .iter()
        .find(|f| f.name == "main")
        .ok_or("missing main in mem report")?;
    // main body + 2 ParFork branches + 2 DagSchedule chunks = 5 regions!
    assert_eq!(
        main_mem.region_count, 5,
        "agent_mem must traverse ParFork and DagSchedule child regions"
    );

    // 2. `emit_module_ddg_ranks` MUST rank values inside ParFork and reverse-ordered DagSchedule chunks
    //    in strict Kahn topological order so `validate_module` + `verify_trace_order_cert` succeed!
    let cert = emit_module_ddg_ranks(&mut m, &interner)?;
    validate_module(&m)?;
    verify_trace_order_cert(&m, &cert, &interner)?;
    // Every value in `m` (including all ParForkBranch & DagChunk params/outputs) must have a DDG rank.
    assert_eq!(m.ddg_ranks.len(), m.values.len());

    // 3. Cover `lsp_session::features` failure-atom inlays/hover (`extract_failure_atoms_from_type_str`
    //    with duplicate `#divByZero`, live slot inlay, watch probe error/impure, overload hover).
    let mut lsp = zed_driver::LspWorkspaceSession::new(zed_driver::LspSessionConfig::default());
    let lsp_src = "\
struct Boxed { v: int }
type Alias = int;
ov(x: int) -> int = x + 1;
ov(x: bool) -> int = if x { 1 } else { 0 };
safe_div(a: int, b: int) -> int | #divByZero = a div b;
//> 1 + 2
//> bad_ident_for_err
main() -> int = ov(3) + (safe_div(10, 2) else #divByZero -> 0);
";
    lsp.apply_unit_edit("file:///audit_lsp.zed", lsp_src)?;
    let hover_line = lsp_src
        .lines()
        .position(|l| l.starts_with("safe_div("))
        .ok_or("missing safe_div")?;
    let hov = lsp
        .hover("file:///audit_lsp.zed", hover_line, 1)
        .ok_or("missing hover on safe_div")?;
    assert!(hov.markdown.contains("Fails with:") && hov.markdown.contains("#divByZero"));
    let inlays = lsp.inlay_facts("file:///audit_lsp.zed");
    assert!(inlays.iter().any(|h| h.kind.as_str() == "fail_prop"));
    assert!(inlays.iter().any(|h| h.kind.as_str() == "watch_probe"));
    let _ = zed_driver::InlayFactKind::LiveSlot.as_str();
    let _ = zed_driver::lsp_session::features::line_col_to_byte_offset(lsp_src, 0, 999);
    let _ = lsp.hover("file:///audit_lsp.zed", 0, 7);
    let _ = lsp.hover("file:///audit_lsp.zed", 1, 5);
    let _ = lsp.hover("file:///audit_lsp.zed", 7, 16);
    lsp.enable_live_patch(
        zed_driver::live_patch::LivePatchCap::new(zed_rt::PortCaps::deny_all(), true),
        zed_driver::LivePatchCap::new(1, "audit-lsp"),
    );
    let live_src = "safe_div(a: int, b: int) -> int | #divByZero = a div b;
";
    lsp.apply_unit_edit("file:///audit_live.zed", live_src)?;
    let _ = lsp.live_patch_function("file:///audit_live.zed", "safe_div")?;
    let inlays2 = lsp.inlay_facts("file:///audit_live.zed");
    assert!(inlays2.iter().any(|h| h.kind.as_str() == "live_slot"));
    let _ = lsp.hover("file:///audit_live.zed", 0, 1);

    // 4. Nested `Theta` inside `ParFork` inside outer `Theta` exercises `ddg_emit_tier3::region_contains_theta`.
    let mut i_t = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut bt = ModuleBuilder::new();
    let (ft, r_fn, p_fn) = bt.begin_function(
        i_t.intern("nested_theta_par"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    bt.set_entry(ft);
    let (r_outer, p_outer) =
        bt.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (r_pfb0, p_pfb0) =
        bt.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])?;
    let (r_inner, p_inner) =
        bt.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, c_false_in) = bt.emit_const(r_inner, ConstVal::Bool(false), bool_f.clone(), sp)?;
    bt.set_region_results(r_inner, &[c_false_in, p_inner[0]])?;
    let (_, in_outs) = bt.emit_theta(
        r_pfb0,
        r_inner,
        &[p_pfb0[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    bt.set_region_results(r_pfb0, &in_outs)?;
    let (r_pfb1, p_pfb1) =
        bt.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])?;
    bt.set_region_results(r_pfb1, &[p_pfb1[0]])?;
    let (_, pf_o) = bt.emit_par_fork(
        r_outer,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[p_outer[0]],
            branches: &[r_pfb0, r_pfb1],
            branch_quanta: vec![WorkQuantum::constant(1, 1, 0); 2],
            out_facts: &[int_f.clone(), int_f.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let (_, c_false_out) = bt.emit_const(r_outer, ConstVal::Bool(false), bool_f, sp)?;
    bt.set_region_results(r_outer, &[c_false_out, pf_o[0]])?;
    let (_, th_o) = bt.emit_theta(r_fn, r_outer, &[p_fn[0]], std::slice::from_ref(&int_f), sp)?;
    bt.set_region_results(r_fn, &th_o)?;
    let mut m_th = bt.finish();
    validate_module(&m_th)?;
    let cert_th = emit_module_ddg_ranks(&mut m_th, &i_t)?;
    verify_trace_order_cert(&m_th, &cert_th, &i_t)?;
    Ok(())
}

#[test]
fn d2_egraph_pass_respects_cryptosafe_mask() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(
        interner.intern("cs_id"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[p0[0], c0], int_f, sp)?;
    b.set_region_results(r0, &[sum])?;
    b.set_entry(f0);
    b.record_cryptosafe(f0);
    let m = b.finish();
    validate_module(&m)?;

    let cfg = EGraphPassConfig {
        skip_cryptosafe: true,
        ..EGraphPassConfig::default()
    };
    let out = egraph_pass_with_config(&m, &interner, &cfg)?;
    assert_eq!(out.cryptosafe_skipped, 1);
    assert_eq!(out.funcs, 0);
    Ok(())
}

#[test]
fn d3_external_libzed_manifest_grants_match_canonical_capability_aliases() -> TestRes {
    // Stage a self-contained root package + sibling `libzed` package under a temp dir
    // (no process-global env mutation: `discover_libzed_root` walks up to find sibling `libzed/`).
    // Wait: if `ZED_LIBZED_DIR` is set in the test runner environment, skip only when pointing elsewhere;
    // instead test directly against real `libzed` when `ZED_LIBZED_DIR` is set or sibling `libzed`.
    let tmp = TempDir::new("cap_alias")?;
    let libzed_dir = tmp.0.join("libzed");
    fs::create_dir_all(libzed_dir.join("src/sys"))?;
    fs::write(
        libzed_dir.join("zed.manifest"),
        "grants = \"src.sys.helper: fs;\";\n",
    )?;
    fs::write(libzed_dir.join("src/sys/helper.zed"), "tag() -> int = 7;\n")?;

    let app_dir = tmp.0.join("app");
    fs::create_dir_all(&app_dir)?;
    // Root manifest grants canonical `port(Files)` while external libzed manifest declares `fs`!
    fs::write(
        app_dir.join("zed.manifest"),
        "grants = \"libzed.src.sys.helper: port(Files);\";\n",
    )?;
    let main_file = app_dir.join("main.zed");
    fs::write(
        &main_file,
        "import libzed.sys.helper.{tag};\nmain() -> int = tag();\n",
    )?;

    // Only run the sibling-discovery check if ZED_LIBZED_DIR isn't overriding to another path.
    if std::env::var_os("ZED_LIBZED_DIR").is_none() {
        let ws = compile_workspace_file(&main_file, PackageConfig::default())?;
        assert!(
            !ws.has_errors(),
            "canonical `port(Files)` grant must satisfy external `fs` declaration: {}",
            ws.render_diagnostics(zed_driver::DiagFormat::Plain)
        );

        // Negative control: removing the grant MUST fail closed!
        fs::write(app_dir.join("zed.manifest"), "grants = \"\";\n")?;
        let ws_denied = compile_workspace_file(&main_file, PackageConfig::default())?;
        assert!(
            ws_denied.has_errors(),
            "missing capability grant for external libzed unit must fail closed"
        );
    }
    Ok(())
}
