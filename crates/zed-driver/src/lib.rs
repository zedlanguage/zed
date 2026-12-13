//! End-to-end interleaved compilation pipeline driver for Zed (`R1-09`).
//!
//! Connects all strictly acyclic compiler layers without hidden global state:
//! `SourceMap -> zed-syntax -> zed-resolve -> zed-stage (Check <-> PE DAG) ->
//! ResidualZir + ModuleRcPlan -> zed-codegen (Cranelift JIT / DWARF5 AOT ELF)`
//! alongside the permanent differential oracle (`JIT == AOT == zed-kernel`).

#![forbid(unsafe_code)]

mod ad_lower;
mod agent_ast_walk;
pub mod agent_dev;
pub mod agent_edit;
mod agent_edit_member;
mod agent_edit_ops;
mod agent_edit_param;
mod agent_edit_sel;
mod agent_edit_sib;
mod agent_edit_verify;
mod agent_edit_ws;
pub mod agent_elf;
pub mod agent_explain;
pub mod agent_handles;
pub mod agent_json;
pub mod agent_mem;
pub mod agent_query;
mod agent_query_ast_hash;
pub mod agent_query_holes;
mod agent_query_render;
pub mod agent_query_sem;
mod agent_query_ws;
pub mod agent_size;
mod agent_size_chains;
pub mod agent_targets;
pub mod agent_view;
mod codec_eval;
mod dbsp_eval;
pub mod ddg_emit;
mod ddg_emit_rec;
mod ddg_emit_tier3;
pub mod diag_bridge;
pub mod dirty_cone;
pub mod doc_site;
pub mod format_tree;
pub mod gardel;
pub mod incremental_session;
mod incremental_session_graph;
mod incremental_session_symbol;
pub mod interleave_rt;
pub mod intrinsics_driver;
mod kernel_port_bridge;
pub mod live_debug;
pub mod live_eval;
pub mod live_patch;
pub mod llvm_oracle;
pub mod lsp_session;
pub mod manifest_caps;
pub mod middle_end;
pub mod oracle;
pub mod oracle_cli;
pub mod oracle_opt;
mod oracle_port;
pub mod pin_ops;
pub mod pin_ops_diamond;
mod pin_ops_diamond_model;
pub mod pin_workflow;
pub mod pipeline;
mod pipeline_aot;
pub mod port_replay;
pub mod prelude;
mod prelude_scan;
pub mod proof_discharge;
pub mod pure_zed_be;
mod r7_wire_eval;
pub mod remarks;
mod replay_host;
pub mod rpc_split;
pub mod rpc_split_wire;
pub mod rt_compile_jit;
pub mod skills;
pub mod test_runner;
pub mod unit_link;
mod unit_link_map;
mod unit_link_shims;
mod unit_link_ufcs;
pub mod value_codec;
mod value_codec_typed;
pub mod watch_probe;
mod watch_probe_purity;
mod workspace_atomic;
pub mod workspace_diags;
pub mod workspace_ext;
mod workspace_fs;
pub mod workspace_loader;

use thiserror::Error;
use zed_codegen::CodegenError;
use zed_diag::Diagnostic;
use zed_hash::ContentAddress;
use zed_intern::Interner;
use zed_kernel::KernelError;
use zed_opt::{OptError, fold_constants};
use zed_rt::PortError;
use zed_span::FileId;
use zed_stage::StageError;
use zed_syntax::{SyntaxError, lex};
use zed_verify::{Grade, VerifyError, verify_hash_chain};
use zed_zir::ZirGraph;

pub use agent_dev::{
    DevDeclSummary, DevSnapshot, DevSymbol, dev_snapshot_file, dev_snapshot_source,
    render_dev_snapshot,
};
pub use agent_edit::{
    EditOp, EditOptions, EditOutput, edit_file, edit_source, parse_param_spec, render_edit,
};
pub use agent_elf::{ElfInspect, ElfSymEntry, inspect_elf64, is_elf_magic};
pub use agent_explain::{
    FixPlanReport, explain_rule, fix_plan_source, fix_plan_workspace, parse_max_safety,
    render_rule_catalog,
};
pub use agent_handles::{
    DeclEntry, MIN_HANDLE_HEX_LEN, assign_shortest_unique_handles, extract_decl_entries,
    module_interface_fingerprint, resolve_handle,
};
pub use agent_json::{JsonWriter, hash_source, hash_source_hex};
pub use agent_mem::{
    AliasCounts, FuncMemSummary, MemReport, RcOpCounts, ReprCounts, mem_report_file,
    mem_report_source, project_module_rc_plan, render_mem_report,
};
pub use agent_query::{QueryHit, QueryMode, QueryOutput, query_file, query_source, render_query};
pub use agent_query_holes::{
    HoleQueryCandidate, HoleQueryEntry, HoleQueryRepair, TypedHolesOutput, query_typed_holes,
    query_typed_holes_file, render_typed_holes, render_typed_holes_json, render_typed_holes_plain,
};
pub use agent_query_sem::{
    DeclAlphaHash, DuplicateGroup, compute_unit_alpha_hashes, find_alpha_duplicate_groups,
    find_zir_duplicate_groups,
};
pub use agent_size::{
    SizeItem, SizeReport, render_size_report, size_elf_bytes, size_path, size_source,
};
pub use agent_targets::{
    BACKEND_SPECS, BackendSpec, SEVEN_TARGETS, TargetPortMatrix, TargetSpec, ToolchainReadiness,
    detect_toolchain_readiness, find_backend_spec, find_target_spec, render_target_blocker,
    render_targets_report, validate_target_request, validate_target_with_toolchain,
};
pub use agent_view::{
    DEFAULT_AROUND_RADIUS, ViewLine, ViewMode, ViewOptions, ViewOutput, render_view, view_source,
};
pub use ddg_emit::{
    emit_module_ddg_ranks, emit_module_ddg_ranks_with_effects, verify_compiled_trace_order,
};
pub use diag_bridge::{
    DiagFormat, collect_unit_diagnostics, cycle_witnesses_to_docs, render_diagnostics,
    resolve_errors_to_docs, syntax_errors_to_docs,
};
pub use dirty_cone::{
    ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeError, DirtyConeGraph,
    DirtyConeReplayLog, DirtyConeStats, DirtyConeWaveRecord, NodeMode, ReplayVerifyReport,
    WaveReport, check_all_ranks_consistent, check_edge_version_rank,
};
pub use doc_site::{
    CodeFenceSpec, DocBuildReport, DocDirective, DocEntry, DocField, DocImport, DocIssue,
    DocIssueKind, DocItem, DocItemKind, DocLaw, DocModule, DocSections, DocSiteConfig,
    DocTestReport, DocTrustBoundary, DocWorkspace, LinkContext, LinkIndex, MdBlock, MdInline,
    ParsedDoc, ResolvedLink, SymbolEntry, TableAlign, build_doc_site,
    build_doc_site_from_workspace, collect_runnable_zed_fences, extract_doc_module_source,
    extract_doc_workspace, format_doc_issue, format_zed_fence_code, highlight_zed_code,
    inlines_plain_text, parse_commonmark, parse_inlines, parse_zed_doc, render_latex_to_mathml,
    render_module_markdown, render_trust_boundary_html, render_trust_boundary_markdown,
    validate_workspace_links_and_sections, verify_doc_fence_four_way_parity, verify_doc_workspace,
};
pub use format_tree::{
    FormatFileOutcome, FormatFileStatus, FormatTreeReport, discover_zed_files, format_path,
    format_path_with, format_source_verified, format_source_verified_with_mode,
};
pub use gardel::*;
pub use incremental_session::{
    CutoffGranularity, IncrementalSessionConfig, IncrementalUnitInput, IncrementalWaveSummary,
    IncrementalWorkspaceSession, UnitCheckSnapshot, verify_certified_zir_cone,
};
pub use interleave_rt::{
    DOM_DRIVER_PARALLEL_WS_V1, HeartbeatConeRunner, InterleavedDirtyBridge, ParallelCompiledUnit,
    ParallelWorkspaceReport, compile_units_interleaved_parallel,
};
pub use intrinsics_driver::{
    MultiTierCompileOutput, MultiTierOracleReport, TierParityEntry, build_aot_with_cpu_tiers,
    build_aot_with_cpu_tiers_and_config, compile_source_with_cpu_tiers,
    compile_source_with_cpu_tiers_with_mode, inspect_file_with_cpu_tiers,
    inspect_source_with_cpu_tiers, parse_cpu_tiers_flag, verify_multi_tier_differential,
};
pub use live_debug::{
    DebugCheckpoint, FloatClass, LiveDebugConfig, LiveDebugError, LiveDebugSession,
    LiveDebugTimeline, NanOriginConfig, NanOriginReport, NanStageOrigin, ReplayContinueMode,
    ReplayContinueReport, inspect_nan_origin_source, inspect_nan_origin_unit,
    nan_origin_fast_bypass,
};
pub use live_eval::{
    EpochPin, EvalCap, ExecutionTier, FnSlotId, LiveCodeTable, LiveEvalError, LiveFnHandle,
    LivePatchCap, LiveSlotSnapshot, LiveTableConfig, LiveTableStats, ReactivityProfile,
    VerifiedZirArtifact, WxCodePage, WxPageId, compile_source_to_native,
    compile_source_to_native_named, compile_source_to_zir, compile_source_to_zir_named,
    compile_zir_to_native, interpret_source, interpret_source_named, interpret_zir,
    run_native_handle, run_native_handle_i64_zero_alloc, verify_external_zir, verify_zir_binary,
};
pub use llvm_oracle::{
    LlvmOracleConfig, LlvmOracleError, LlvmOracleReport, SelfProofBundle, audit_self_proof_bundle,
    build_module_farkas_witness, build_self_proof_bundle, compile_and_run_mlir_module,
    compile_and_run_mlir_module_with_config, mlir_surface_to_canonical, verify_farkas_witness,
    verify_llvm_differential_and_self_proof, verify_tier_parity,
};
pub use lsp_session::{
    CompletionItemKind, EditCutoffKind, FastDevLinkResult, InlayFact, InlayFactKind,
    LiveFunctionPatchReport, LspCompletionItem, LspEditReport, LspHoverInfo, LspLiveStatus,
    LspLocation, LspSessionConfig, LspSessionError, LspWorkspaceSession, PatchableUnitImage,
    PrelinkedHostImage, SEMANTIC_TOKEN_TYPES, SemanticTokenEntry, UnitPatchResult,
    WatchProbeResult, WatchProbeStatus,
};
pub use manifest_caps::{
    RuntimePolicy, build_mock_port_host, default_cli_caps, derive_manifest_runtime_policy,
    derive_workspace_runtime_policy,
};
pub use middle_end::reactive_pass::{
    ReactivePassOutput, ReactivePassStats, render_reactive_explain_table,
    run_reactive_middle_end_pass,
};
pub use middle_end::reuse_fuse_pass::{ReuseFuseOutcome, ReuseFuseStats};
pub use middle_end::{
    CryptosafeFastPlan, EGraphCertEntry, EGraphPassConfig, EGraphPassOutput, MiddleEndLevel,
    MiddleEndOutput, MiddleEndReport, ProofUnlockSummary, StrategySchedule,
};
pub use oracle::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, OracleReport, PortReplayReport, R3OptOracleConfig,
    R3OptOracleReport, inspect_compiled_function, run_r3_opt_differential_oracle,
    verify_differential, verify_native_parity, verify_port_replay_parity,
};
pub use oracle_cli::{
    CliOracleReport, CliRunOutput, alloc_jit_main_args, build_kernel_main_args, entry_arity,
    run_jit_with_cli_args, verify_cli_differential_with_mode,
};
pub use oracle_port::verify_port_replay_with_host;
pub use pin_ops::{
    DepPurity, DiamondDepSpec, DiamondPinError, DiamondPinIndex, DiamondPinResolution,
    HASH_QUALIFIER_LEN, HashScopedPinKey, PinReport, ResolvedDiamondPin,
    collect_package_byte_entries, compute_package_bytes_digest, emit_canonical_diamond_pins,
    parse_and_validate_diamond_pins, resolve_diamond_pins, splice_inline_hash_pins,
};
pub use pin_workflow::pin_workspace;
pub use pipeline::{
    BuildConfig, BuildOutput, CompileConfig, CompiledUnit, FormatOutput, ReplayOutput, RunConfig,
    RunOutput, build_aot, compile_source_with_mode_and_taint, emit_aot_object, format_source,
    format_source_with_mode, link_aot_object, replay_jit, replay_zir, run_jit, run_jit_recorded,
    run_zir_jit, run_zir_recorded,
};
pub use zed_codegen::mlir::{
    MlirCompileConfig, MlirLlvmToolPlan, MlirPgoMode, compile_mlir_with_config, mlir_llvm_tool_plan,
};

/// Compiles `source` under an explicit [`SyntaxMode`] (`Legacy` or `DotAssign`).
pub fn compile_source_with_mode(
    file_name: &str,
    source: &str,
    config: CompileConfig,
    mode: SyntaxMode,
) -> Result<CompiledUnit, DriverError> {
    compile_source_with_mode_and_taint(file_name, source, config, mode, None)
}
/// Compiles `source` through the interleaved `Check <-> PE` DAG (`DotAssign`).
pub fn compile_source(
    file_name: &str,
    source: &str,
    config: CompileConfig,
) -> Result<CompiledUnit, DriverError> {
    compile_source_with_mode(file_name, source, config, zed_syntax::SyntaxMode::DotAssign)
}
/// Runs the full 4-way differential oracle under an explicit [`zed_syntax::SyntaxMode`].
pub fn verify_differential_with_mode(
    tag: &str,
    source: &str,
    config: &OracleConfig,
    mode: zed_syntax::SyntaxMode,
) -> Result<OracleReport, DriverError> {
    oracle::verify_unit(tag, source, config, true, mode)
}
pub use port_replay::{
    ContinueTier, MockParityReport, ReplayBoundaryMode, WaveBatch, WaveOutcome, WaveReplayReport,
    WaveScriptStep, classify_continue_tier, record_waves, replay_waves,
    verify_mock_four_way_parity, verify_mock_port_zir_parity,
};
pub use prelude::{
    PRELUDE_MANGLE_PREFIX, PreparedPreludeSource, compile_source_with_prelude_interface,
    embedded_prelude_exports, embedded_prelude_hash, might_reference_embedded_prelude,
    might_reference_prelude_interface, prepare_source_with_custom_interface,
    prepare_source_with_interface, prepare_source_with_mode, prepare_source_with_prelude,
};
pub use proof_discharge::{
    DischargedCert, DischargedObligation, ProofDischargeReport, discharge_residual_obligations,
    extract_contradiction_problem, verify_linear_certificate, verify_omega_certificate,
};
pub use pure_zed_be::{
    PureZedArch, PureZedBeError, PureZedBuildOutput, PureZedCLibOutput, PureZedCompilerInfo,
    PureZedCompilerOrigin, PureZedConfig, PureZedObjectFormat, PureZedObjectOutput,
    PureZedRunOutput, build_pure_zed_c_library, build_pure_zed_native_aot,
    discover_or_build_pure_zed_compiler, emit_pure_zed_arm64_object, emit_pure_zed_object,
    run_pure_zed_native_binary,
};
pub use remarks::{
    RemarkFilter, collect_unit_opt_remarks, inspect_compiled_file, inspect_compiled_source,
    remarks_from_opt_stats, render_inspect_report, render_unit_opt_remarks,
    render_workspace_diagnostics_with_remarks,
};
pub use rt_compile_jit::{RtJitCompileOutcome, RtJitEngine, RtJitError, RtJitTelemetry};
pub use skills::{
    ACTIVE_RING, DocFence, DocFenceMode, EMBEDDED_SKILLS, SkillSlice, SkillTopic,
    extract_doc_fences, find_skill_topic, get_skill_topic, render_skill_slice, render_skills_list,
};
pub use test_runner::{
    TestCaseOutcome, TestSuiteReport, run_tests_file, run_tests_file_with_mode, run_tests_source,
    run_tests_source_with_mode,
};
pub use unit_link::{
    CompiledWorkspace, build_workspace_aot, compile_workspace_file, link_workspace_to_source,
    run_workspace_jit,
};
pub use value_codec::{
    format_word_canonical, format_word_surface, kernel_to_word, values_bit_identical,
    word_to_kernel,
};
pub use watch_probe::{
    PromotedTestRow, WatchProbeBatchReport, WatchProbeCache, WatchProbeError, WatchProbeOutcome,
    WatchProbeSite, evaluate_watch_probes, extract_watch_probes, promote_probe_to_test_row,
};
pub use workspace_diags::{
    grant_violation_to_doc, import_cycle_to_doc, manifest_error_to_doc, missing_manifest_doc,
    missing_unit_file_doc, pin_mismatch_to_doc, pin_parse_error_to_doc,
};
pub use workspace_ext::{LIBZED_PKG_NAME, discover_libzed_root};
pub use workspace_fs::atomic_write_file;
pub use workspace_loader::{
    LoadedUnit, LoadedWorkspace, PackageConfig, discover_package_root, load_workspace_from_file,
    resolve_unit_file, unit_path_from_file,
};
pub use zed_codegen::{AotOutputMode, EmitKind, FuncCodegenInfo, InspectConfig, OptLevel};
pub use zed_diag::{
    DiagnosticFixPlan, E_TARGET_BLOCKED, RepairSafety, RuleExplain, TargetBlocker,
    TargetBlockerStage,
};
pub use zed_resolve::{
    Capability, GrantPolicy, PackageManifest, PinEntry, PinFile, PinKind, PreludeDeclInterface,
    PreludeDeclKind, PreludeInterface, PreludeInterfaceError, PreludeUnitInterface,
    build_embedded_prelude_interface,
};
pub use zed_rt::{
    DEFAULT_STACK_LIMIT, ExitReclaimError, ExitReclaimPolicy, ExitReclaimReport, MainLimits,
    MockPortHost, OwnedWord, PortCaps, ReleaseError, ReplayLog, StdPortHost, WordRef,
};
pub use zed_syntax::SyntaxMode;

/// Execution backend selected for `zedc run`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RunBackend {
    /// Compile and run natively via Cranelift JIT.
    Jit,
    /// Run in the trusted reference kernel interpreter.
    Interpreter,
}

/// Pipeline error aggregated cleanly from lower library layers.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DriverError {
    /// Lexical or syntax failure.
    #[error("syntax error: {0}")]
    Syntax(#[from] SyntaxError),
    /// Interleaved staging or elaboration error.
    #[error("staging error: {0}")]
    Stage(#[from] StageError),
    /// Optimization pass failure.
    #[error("optimization error: {0}")]
    Opt(#[from] OptError),
    /// Independent certificate verification failure.
    #[error("certificate verification failed: {0}")]
    Verify(#[from] VerifyError),
    /// Native code generation or linking error.
    #[error("codegen error: {0}")]
    Codegen(#[from] CodegenError),
    /// Reference kernel evaluation failure.
    #[error("kernel error: {0}")]
    Kernel(#[from] KernelError),
    /// Runtime port or replay log verification failure.
    #[error("port/replay error: {0}")]
    Port(#[from] PortError),
    /// Runtime heap or value conversion error.
    #[error("runtime error: {0}")]
    Runtime(String),
    /// Filesystem or subprocess I/O failure.
    #[error("I/O error: {0}")]
    Io(String),
    /// Compilation stopped due to one or more frontend/type/staging diagnostics.
    #[error("compilation failed with {error_count} error(s):\n{rendered}")]
    CompileFailed {
        /// Number of error diagnostics emitted.
        error_count: usize,
        /// Rendered diagnostic text.
        rendered: String,
    },
    /// Compiled unit lacked a runnable entry function (`main`).
    #[error("compiled module has no entry function")]
    MissingEntry,
    /// Native execution left unreleased RC heap objects.
    #[error("runtime RC heap leak detected ({live_objects} live object(s))")]
    HeapLeak {
        /// Number of leaked heap objects.
        live_objects: u64,
    },
    /// Differential oracle detected divergence between execution tiers.
    #[error("differential oracle mismatch at {stage}: expected `{expected}`, got `{actual}`")]
    OracleMismatch {
        /// Comparison stage identifier.
        stage: &'static str,
        /// Expected canonical value or invariant.
        expected: String,
        /// Observed value.
        actual: String,
    },
}

pub(crate) fn rt_err(err: impl std::fmt::Display) -> DriverError {
    DriverError::Runtime(err.to_string())
}
pub(crate) fn io_err(err: impl std::fmt::Display) -> DriverError {
    DriverError::Io(err.to_string())
}
pub(crate) fn check_zero_leaks(rt: &zed_rt::RtContext) -> Result<u64, DriverError> {
    let live_objects = rt.heap.live_objects();
    if live_objects != 0 {
        return Err(DriverError::HeapLeak { live_objects });
    }
    Ok(0)
}
/// Summary produced by checking a source unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckSummary {
    /// Number of tokens scanned (excluding EOF).
    pub token_count: usize,
    /// Diagnostics emitted during checking.
    pub diagnostics: Vec<Diagnostic>,
}
/// Summary produced by optimizing, verifying, and JIT-executing a ZIR graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunSummary {
    /// Content address of the verified ZIR graph.
    pub address: ContentAddress,
    /// Verification grade returned by `zed-verify`.
    pub grade: Grade,
    /// Integer result returned by execution.
    pub result: i64,
}
/// Lexes and checks `source` through the interleaved `Check <-> PE` pipeline.
pub fn check_source(source: &str) -> Result<CheckSummary, DriverError> {
    let mut interner = Interner::new();
    let tokens = lex(FileId(0), source, &mut interner)?;
    let unit = compile_source("<memory>", source, CompileConfig::default())?;
    Ok(CheckSummary {
        token_count: tokens.len().saturating_sub(1),
        diagnostics: unit.diagnostics.as_slice().to_vec(),
    })
}
/// Optimizes, verifies, and JIT-executes `graph` natively via Cranelift.
pub fn optimize_verify_and_run_i64(
    graph: &ZirGraph,
    opt: OptLevel,
) -> Result<RunSummary, DriverError> {
    let (optimized, cert) = fold_constants(graph)?;
    let chain: Vec<(ContentAddress, ContentAddress)> =
        cert.steps.iter().map(|s| (s.before, s.after)).collect();
    let grade = verify_hash_chain(graph, &optimized, &chain)?;
    let result = zed_codegen::eval_i64_jit(&optimized, opt)?;
    Ok(RunSummary {
        address: optimized.content_address(),
        grade,
        result,
    })
}

#[cfg(test)]
#[path = "coverage_unit_tests.rs"]
mod cov_tests;
#[cfg(test)]
#[path = "coverage_ext_tests.rs"]
mod cov_tests_ext;
#[cfg(test)]
#[path = "coverage_final_tests.rs"]
mod cov_tests_final;
#[cfg(test)]
#[path = "coverage_final2_tests.rs"]
mod cov_tests_final2;
#[cfg(test)]
#[path = "coverage_final3_tests.rs"]
mod cov_tests_final3;
#[cfg(test)]
#[path = "lib_smoke_tests.rs"]
mod tests;
