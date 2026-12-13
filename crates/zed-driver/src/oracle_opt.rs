//! Permanent R3-optimized differential verification oracle lane.
//!
//! Runs `zed-opt::optimize_module` (28-law algebraic rewriting + Weld loop
//! fusion) over residual ZIR, strictly replays the resulting combined
//! `VerifyCert` / `FusionCert` in `zed-verify`, re-plans and verifies Perceus
//! RC balance, compiles and executes BOTH optimized Cranelift JIT AND a
//! stripped standalone AOT ELF (`< 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`), and asserts bit-for-bit parity against the original
//! unoptimized `zed-kernel` oracle and unoptimized JIT.

use zed_codegen::{
    AotConfig, AotOutputMode, CodegenError, JitConfig, JitModule, LinkConfig, emit_module_object,
    link_executable,
};
use zed_opt::{PipelineOptConfig, optimize_module};
use zed_rt::RtContext;
use zed_verify::{CombinedReplayContext, Grade, verify_combined_cert};
use zed_zir::{ZirModule, apply_alias_facts, plan_module_rc, verify_rc_balance};

use crate::agent_elf::verify_standalone_aot_hygiene;
use crate::oracle::{
    OracleConfig, TempDirGuard, assert_parity, eval_kernel_value, exec_aot_stdout,
    extract_main_return_type, format_kernel_canonical_typed,
};
use crate::pipeline::{CompileConfig, CompiledUnit, RunConfig, compile_source, run_jit};
use crate::value_codec::{format_owned_canonical, values_bit_identical, word_to_kernel};
use crate::{DriverError, check_zero_leaks, rt_err};

/// Configuration for [`run_r3_opt_differential_oracle`].
#[derive(Clone, Debug)]
pub struct R3OptOracleConfig {
    /// Base JIT/AOT execution and AOT hygiene configuration.
    pub oracle: OracleConfig,
    /// `zed-opt` combined 28-law + Weld fusion optimization configuration.
    pub opt_config: PipelineOptConfig,
    /// Minimum number of verified optimization steps required (`0` allows no-op).
    pub min_steps_applied: usize,
    /// Uses `CombinedReplayContext::strict()` when `true` (default), or `.relaxed()`.
    pub strict_replay: bool,
}

impl Default for R3OptOracleConfig {
    fn default() -> Self {
        Self {
            oracle: OracleConfig::default(),
            opt_config: PipelineOptConfig::default(),
            min_steps_applied: 0,
            strict_replay: true,
        }
    }
}

/// Verified parity report returned by [`run_r3_opt_differential_oracle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct R3OptOracleReport {
    /// Canonical value produced by original unoptimized `zed-kernel`.
    pub kernel_canonical: String,
    /// Canonical value produced by unoptimized post-PE Cranelift JIT.
    pub pre_opt_jit_canonical: String,
    /// Canonical value produced by optimized Cranelift JIT.
    pub post_opt_jit_canonical: String,
    /// Canonical value printed by the executed optimized standalone AOT ELF.
    pub post_opt_aot_canonical: String,
    /// Linked optimized AOT executable byte size on disk (`< 1 MB` when stripped).
    pub post_opt_aot_size_bytes: u64,
    /// Total verified rewrite + fusion certificate steps applied by `zed-opt`.
    pub steps_applied: usize,
    /// Independently replayed algebraic 28-law steps.
    pub law_steps: usize,
    /// Independently audited Weld fusion steps.
    pub fusion_steps: usize,
    /// Evidence grade returned by `zed-verify` (`Grade::Proved`).
    pub verify_grade: Grade,
    /// Maximum per-node checker execution count (`<= 1`).
    pub max_check_executions: u32,
}

/// Runs the full R3-optimized differential verification oracle over `source`:
///
/// 1. Compiles `source` and evaluates original unoptimized `zed-kernel` and JIT.
/// 2. Optimizes residual ZIR via `zed_opt::optimize_module` and checks
///    `steps_applied >= config.min_steps_applied`.
/// 3. Strictly replays the emitted combined certificate in `zed-verify`
///    (`verify_combined_cert`), requiring `Grade::Proved`.
/// 4. Re-plans Perceus RC, applies alias facts, and verifies RC balance.
/// 5. Executes BOTH optimized Cranelift JIT (`live_objects() == 0`) AND a
///    linked stripped standalone AOT ELF (`< 1 MB`, `0` compiler symbols,
///    `live_objects() == 0`) and asserts bit-identical parity with unoptimized
///    `zed-kernel` and unoptimized JIT.
pub fn run_r3_opt_differential_oracle(
    tag: &str,
    source: &str,
    config: &R3OptOracleConfig,
) -> Result<R3OptOracleReport, DriverError> {
    let off = CompileConfig {
        middle_end: crate::MiddleEndLevel::Off,
        ..CompileConfig::default()
    };
    let mut unit = compile_source(&format!("{tag}.zed"), source, off)?;
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(crate::DiagFormat::Plain),
        });
    }
    let max_check = unit.metrics().max_check_executions;
    let kernel_val = eval_kernel_value(&mut unit)?;
    let main_ret = extract_main_return_type(&unit);
    let pre_opt_cfg = RunConfig {
        stack_limit: config.oracle.stack_limit,
        port_caps: config.oracle.port_caps.clone(),
        main_limits: config.oracle.main_limits,
        opt_level: config.oracle.opt_level,
        enable_proof_opts: config.oracle.enable_proof_opts,
        use_residual: true,
        target: config.oracle.target,
    };
    format_kernel_canonical_typed(
        &kernel_val,
        main_ret,
        &unit.staged.typed.arena,
        config.oracle.stack_limit,
    )
    .and_then(|(kernel_canonical, exact_wire_tags)| {
        run_jit(&unit, &pre_opt_cfg, None).and_then(|pre_opt_jit| {
            let mut before_zir = unit
                .residual()
                .ok_or(DriverError::MissingEntry)?
                .residual_module
                .clone();
            // Match `middle_end::run_middle_end_and_ddg`: R3 28-law + Weld fusion
            // and `zed-verify` combined certificate replay run on pre-DDG residual ZIR
            // before post-optimization `ddg_emit` attaches `ddg_ranks`.
            before_zir.ddg_ranks.clear();
            run_r3_opt_on_zir(
                tag,
                &unit,
                &before_zir,
                &kernel_val,
                kernel_canonical,
                exact_wire_tags,
                pre_opt_jit.canonical,
                max_check,
                config,
            )
        })
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal R3-opt pipeline stage after front-end compilation"
)]
pub(crate) fn run_r3_opt_on_zir(
    tag: &str,
    unit: &CompiledUnit,
    before_zir: &ZirModule,
    kernel_val: &zed_kernel::Value,
    kernel_canonical: String,
    exact_wire_tags: bool,
    pre_opt_jit_canonical: String,
    max_check: u32,
    config: &R3OptOracleConfig,
) -> Result<R3OptOracleReport, DriverError> {
    let opt_res = optimize_module(before_zir, &unit.interner, &config.opt_config)?;
    let steps_applied = opt_res.cert.steps.len();
    if steps_applied < config.min_steps_applied {
        return Err(DriverError::OracleMismatch {
            stage: "r3-opt min_steps_applied",
            expected: format!(">= {}", config.min_steps_applied),
            actual: format!("{steps_applied}"),
        });
    }
    check_r3_opt_audit(
        before_zir,
        &opt_res.module,
        &opt_res.cert,
        &unit.interner,
        config.strict_replay,
    )
    .and_then(|audit| {
        let mut opt_zir = opt_res.module;
        plan_and_verify_opt_rc(&mut opt_zir).and_then(|opt_rc| {
            let (post_opt_jit_canonical, post_opt_kernel) =
                exec_opt_jit(unit, &opt_zir, &opt_rc, &config.oracle)?;
            exec_opt_aot(tag, unit, &opt_zir, &opt_rc, &config.oracle).and_then(
                |(post_opt_aot_canonical, post_opt_aot_size_bytes)| {
                    verify_r3_opt_outcomes(
                        max_check,
                        kernel_val,
                        &post_opt_kernel,
                        &pre_opt_jit_canonical,
                        &post_opt_jit_canonical,
                        &post_opt_aot_canonical,
                        &kernel_canonical,
                        exact_wire_tags,
                    )?;
                    Ok(R3OptOracleReport {
                        kernel_canonical,
                        pre_opt_jit_canonical,
                        post_opt_jit_canonical,
                        post_opt_aot_canonical,
                        post_opt_aot_size_bytes,
                        steps_applied,
                        law_steps: audit.law_steps,
                        fusion_steps: audit.fusion_reports.len(),
                        verify_grade: audit.grade,
                        max_check_executions: max_check,
                    })
                },
            )
        })
    })
}

pub(crate) fn plan_and_verify_opt_rc(
    opt_zir: &mut ZirModule,
) -> Result<zed_zir::ModuleRcPlan, DriverError> {
    let opt_rc = plan_module_rc(opt_zir).map_err(CodegenError::InvalidRcPlan)?;
    apply_alias_facts(opt_zir, &opt_rc);
    verify_rc_balance(opt_zir, &opt_rc)
        .map_err(CodegenError::InvalidRcPlan)
        .map(|()| opt_rc)
        .map_err(DriverError::from)
}

pub(crate) fn check_r3_opt_audit(
    before_zir: &ZirModule,
    after_zir: &ZirModule,
    cert: &zed_verify::VerifyCert,
    interner: &zed_intern::Interner,
    strict_replay: bool,
) -> Result<zed_verify::CombinedAuditReport, DriverError> {
    let replay_ctx = if strict_replay {
        CombinedReplayContext::strict()
    } else {
        CombinedReplayContext::relaxed()
    };
    let audit = verify_combined_cert(before_zir, after_zir, cert, interner, &replay_ctx)
        .map_err(|err| DriverError::Runtime(format!("combined cert replay failed: {err}")))?;
    ensure_proved_grade(audit.grade).map(|()| audit)
}

pub(crate) fn ensure_proved_grade(grade: Grade) -> Result<(), DriverError> {
    if grade != Grade::Proved {
        return Err(DriverError::OracleMismatch {
            stage: "r3-opt verify grade",
            expected: format!("{:?}", Grade::Proved),
            actual: format!("{grade:?}"),
        });
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal parity validation across all four execution lanes"
)]
pub(crate) fn verify_r3_opt_outcomes(
    max_check: u32,
    kernel_val: &zed_kernel::Value,
    post_opt_kernel: &zed_kernel::Value,
    pre_opt_jit: &str,
    post_opt_jit: &str,
    post_opt_aot: &str,
    kernel_canonical: &str,
    exact_wire_tags: bool,
) -> Result<(), DriverError> {
    if max_check > 1 {
        return Err(DriverError::OracleMismatch {
            stage: "r3-opt zero-duplication",
            expected: "max_check_executions <= 1".to_owned(),
            actual: format!("max_check_executions == {max_check}"),
        });
    }
    assert_parity("r3-opt pre-opt vs post-opt JIT", pre_opt_jit, post_opt_jit)?;
    assert_parity("r3-opt post-opt AOT vs JIT", post_opt_jit, post_opt_aot)?;
    if !values_bit_identical(kernel_val, post_opt_kernel) {
        return Err(DriverError::OracleMismatch {
            stage: "r3-opt JIT vs unoptimized kernel",
            expected: format!("{kernel_val:?}"),
            actual: format!("{post_opt_kernel:?}"),
        });
    }
    if exact_wire_tags {
        assert_parity(
            "r3-opt unoptimized kernel vs post-opt JIT canonical",
            kernel_canonical,
            post_opt_jit,
        )?;
    }
    Ok(())
}

pub(crate) fn exec_opt_jit(
    unit: &CompiledUnit,
    opt_zir: &ZirModule,
    opt_rc: &zed_zir::ModuleRcPlan,
    config: &OracleConfig,
) -> Result<(String, zed_kernel::Value), DriverError> {
    let entry = opt_zir.entry.ok_or(DriverError::MissingEntry)?;
    let jit = JitModule::compile(
        opt_zir,
        opt_rc,
        JitConfig {
            opt_level: config.opt_level,
            enable_proof_opts: config.enable_proof_opts,
            atoms: unit.atoms,
        },
    )?;
    let mut rt = RtContext::new(config.stack_limit);
    let owned = jit.call_func_owned(entry, &mut rt, &[])?;
    decode_opt_jit_word(&mut rt, owned)
}

pub(crate) fn decode_opt_jit_word(
    rt: &mut RtContext,
    owned: zed_rt::OwnedWord,
) -> Result<(String, zed_kernel::Value), DriverError> {
    let canonical = format_owned_canonical(rt, &owned);
    let kval = owned
        .as_ref(&rt.heap)
        .map_err(rt_err)
        .and_then(|raw| word_to_kernel(rt, raw))?;
    rt.heap
        .release(owned)
        .map_err(rt_err)
        .and_then(|()| check_zero_leaks(rt).map(|_| (canonical, kval)))
}

pub(crate) fn exec_opt_aot(
    tag: &str,
    unit: &CompiledUnit,
    opt_zir: &ZirModule,
    opt_rc: &zed_zir::ModuleRcPlan,
    config: &OracleConfig,
) -> Result<(String, u64), DriverError> {
    let obj = emit_module_object(
        opt_zir,
        opt_rc,
        None,
        Some(&unit.interner),
        &AotConfig {
            opt_level: config.opt_level,
            enable_proof_opts: config.enable_proof_opts,
            atoms: unit.atoms,
            stack_limit: config.stack_limit,
            port_caps: config.port_caps.clone(),
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    TempDirGuard::new(&format!("r3opt_{tag}")).and_then(|tmp| {
        let exe_path = tmp.dir.join(&tmp.safe_tag);
        let mut link_cfg = LinkConfig::new(&exe_path);
        link_cfg.strip = config.strip_aot;
        link_executable(&obj, &link_cfg)
            .map_err(DriverError::from)
            .and_then(|linked| {
                verify_standalone_aot_hygiene(&obj.bytes, &linked.path, config.strip_aot)
                    .and_then(|()| exec_aot_stdout(&linked.path))
                    .map(|stdout| (stdout, linked.size_bytes))
            })
    })
}
