//! Real MLIR/LLVM native differential oracle and machine-checked `--replay-only`
//! self-proof bundle verifier (`R9-02c/self-proofs`, `design/04-06 §4.3`, `design/05-04 §3`).
//!
//! Compiles real `.zed` programs across every execution tier:
//! `zed-kernel == Cranelift JIT (Pre-PE) == Cranelift JIT (Post-PE) == stripped Cranelift AOT ELF (< 1 MB) == MLIR/LLVM native ELF`
//! and independently replays the module's `TraceOrderCert`, `ProofKernel` LCF theorem,
//! 3-opcode Farkas/Gomory–Chvátal linear witness, `zed.proof` artifact (`--replay-only`),
//! `zed.pins` proof pin, and ZIR α-invariant BLAKE3 binding fail-closed.

#![forbid(unsafe_code)]

mod bundle;
mod surface;

use std::fs;
use std::process::Command;

use thiserror::Error;
use zed_codegen::mlir::{
    MlirCompileConfig, MlirLowerError, compile_mlir_with_config, lower_mlir,
    with_temporary_artifact,
};
use zed_codegen::{AtomTable, COMPILER_SYMBOL_DENYLIST};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_syntax::SyntaxMode;
use zed_verify::{Grade, proof_artifact_digest};
use zed_zir::ZirModule;

use crate::oracle::extract_main_return_type;
use crate::{
    CompileConfig, DiagFormat, DriverError, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};

pub use bundle::{
    SelfProofBundle, audit_self_proof_bundle, build_module_farkas_witness, build_self_proof_bundle,
    verify_farkas_witness,
};
pub use surface::mlir_surface_to_canonical;

/// Fail-closed error enum for the real MLIR/LLVM differential oracle and self-proof verifier.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LlvmOracleError {
    /// Upstream frontend, staging, Cranelift, or kernel pipeline error.
    #[error(transparent)]
    Driver(Box<DriverError>),
    /// MLIR/LLVM backend lowering, optimization, translation, or linking failed.
    #[error("MLIR/LLVM backend error: {0}")]
    MlirBackend(String),
    /// Executed MLIR/LLVM native binary exited non-zero or emitted unparseable output.
    #[error("invalid MLIR/LLVM output `{raw}`: {detail}")]
    MlirOutputParse {
        /// Raw stdout captured from the MLIR/LLVM native executable.
        raw: String,
        /// Parse or formatting diagnostic detail.
        detail: String,
    },
    /// Bit-exact canonical output diverged between two execution tiers.
    #[error("differential divergence at {tier}: expected `{expected}`, got `{actual}`")]
    BackendDivergence {
        /// Tier comparison label.
        tier: &'static str,
        /// Reference canonical output.
        expected: String,
        /// Divergent canonical output.
        actual: String,
    },
    /// Emitted stripped native executable exceeded the standalone size ceiling.
    #[error("{backend} ELF size {size_bytes} B exceeds limit {limit_bytes} B")]
    ElfSizeExceeded {
        /// Backend name.
        backend: &'static str,
        /// Measured binary byte length on disk.
        size_bytes: u64,
        /// Enforced maximum byte length.
        limit_bytes: u64,
    },
    /// Disallowed compiler or Cranelift symbol leaked into a stripped ELF executable.
    #[error("disallowed compiler symbol `{symbol}` leaked into {backend} ELF")]
    CompilerSymbolLeaked {
        /// Backend name.
        backend: &'static str,
        /// Offending ELF symbol name.
        symbol: String,
    },
    /// Module α-invariant BLAKE3 digest disagreed with certificate binding.
    #[error("ZIR alpha-hash mismatch: expected {expected}, actual {actual}")]
    AlphaHashMismatch {
        /// Expected digest carried in the certificate or bundle.
        expected: Digest,
        /// Independently recomputed `alpha_hash_module` digest.
        actual: Digest,
    },
    /// Independent `zed-verify` `TraceOrderCert` verification failed.
    #[error("TraceOrderCert verification failed: {0}")]
    TraceOrderRejected(String),
    /// Cold-cache `--replay-only` `zed.proof` verification failed.
    #[error("proof artifact --replay-only verification failed: {0}")]
    ProofReplayRejected(String),
    /// Independent 3-opcode Farkas/Gomory–Chvátal replay failed.
    #[error("Farkas linear witness replay failed: {0}")]
    FarkasRejected(String),
    /// Filesystem or child-process I/O failure.
    #[error("oracle I/O error: {0}")]
    Io(String),
}

impl From<DriverError> for LlvmOracleError {
    fn from(err: DriverError) -> Self {
        Self::Driver(Box::new(err))
    }
}

impl From<MlirLowerError> for LlvmOracleError {
    fn from(err: MlirLowerError) -> Self {
        Self::MlirBackend(err.to_string())
    }
}

/// Configuration for [`verify_llvm_differential_and_self_proof`].
#[derive(Clone, Debug)]
pub struct LlvmOracleConfig {
    /// Cranelift + kernel 4-way differential oracle configuration.
    pub oracle: OracleConfig,
    /// Surface syntax mode (`SyntaxMode::Legacy` or `SyntaxMode::DotAssign`).
    pub syntax_mode: SyntaxMode,
    /// Enables dynamic NaN provenance instrumentation in MLIR lowering.
    pub debug_nan_origin: bool,
    /// Requires every replayed subject in `zed.proof` to reach `>= Grade::Checked` (forbids `Assumed`).
    pub require_proof_grade: bool,
    /// Enforces `< 1 MB` stripped ELF size and zero compiler symbols on MLIR/LLVM executables.
    pub verify_elf_hygiene: bool,
}

impl Default for LlvmOracleConfig {
    fn default() -> Self {
        Self {
            oracle: OracleConfig::default(),
            syntax_mode: SyntaxMode::DotAssign,
            debug_nan_origin: false,
            require_proof_grade: true,
            verify_elf_hygiene: true,
        }
    }
}

/// Complete audit report returned by [`verify_llvm_differential_and_self_proof`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LlvmOracleReport {
    /// Program tag audited by the oracle.
    pub tag: String,
    /// Surface syntax mode compiled.
    pub syntax_mode: SyntaxMode,
    /// Canonical output from `zed-kernel`.
    pub kernel_canonical: String,
    /// Canonical output from Cranelift Pre-PE JIT.
    pub jit_pre_pe_canonical: String,
    /// Canonical output from Cranelift Post-PE JIT.
    pub jit_post_pe_canonical: String,
    /// Canonical output from stripped Cranelift AOT ELF.
    pub cranelift_aot_canonical: String,
    /// Raw surface stdout emitted by the real MLIR/LLVM native executable.
    pub mlir_llvm_surface: String,
    /// Type-directed canonical output converted from the MLIR/LLVM native executable.
    pub mlir_llvm_canonical: String,
    /// Stripped Cranelift AOT ELF byte size (`< 1 MB`).
    pub cranelift_aot_size_bytes: u64,
    /// Stripped MLIR/LLVM native ELF byte size.
    pub mlir_llvm_size_bytes: u64,
    /// Emitted MLIR textual IR byte count.
    pub mlir_text_bytes: usize,
    /// Maximum per-node checker execution count (`<= 1`).
    pub max_check_executions: u32,
    /// Verified `ResidualZir` α-invariant BLAKE3 digest.
    pub module_alpha_hash: Digest,
    /// Verified canonical BLAKE3 digest of `bundle.proof_artifact`.
    pub proof_artifact_digest: Digest,
    /// Independent `TraceOrderCert` verification grade.
    pub trace_order_grade: Grade,
    /// Minimum `--replay-only` verification grade across all bundled witnesses.
    pub replay_grade: Grade,
    /// Number of independently verified witness subjects in `bundle.proof_artifact`.
    pub verified_subjects: usize,
    /// Machine-checked self-proof bundle suitable for offline `--replay-only` auditing.
    pub bundle: SelfProofBundle,
}

/// Checks bit-exact equality between two execution-tier canonical strings, failing closed.
pub fn verify_tier_parity(
    tier: &'static str,
    expected: &str,
    actual: &str,
) -> Result<(), LlvmOracleError> {
    if expected != actual {
        return Err(LlvmOracleError::BackendDivergence {
            tier,
            expected: expected.to_owned(),
            actual: actual.to_owned(),
        });
    }
    Ok(())
}

fn io_err<E: std::fmt::Display>(err: E) -> LlvmOracleError {
    LlvmOracleError::Io(err.to_string())
}

pub(crate) fn audit_and_exec_elf(
    exe_path: &std::path::Path,
    verify_elf_hygiene: bool,
) -> Result<(String, u64), LlvmOracleError> {
    let elf_bytes = fs::read(exe_path).map_err(io_err)?;
    let size_bytes = elf_bytes.len() as u64;
    if verify_elf_hygiene {
        audit_elf_hygiene("mlir-llvm", &elf_bytes, size_bytes)?;
    }
    let out = Command::new(exe_path).output().map_err(io_err)?;
    if !out.status.success() {
        return Err(LlvmOracleError::MlirOutputParse {
            raw: String::from_utf8_lossy(&out.stdout).into_owned(),
            detail: format!(
                "MLIR/LLVM executable exited {:?}: {}",
                out.status.code(),
                String::from_utf8_lossy(&out.stderr)
            ),
        });
    }
    let raw = String::from_utf8(out.stdout).map_err(io_err)?;
    let stdout = strip_single_trailing_newline(&raw).to_owned();
    Ok((stdout, size_bytes))
}

/// Compiles `module` through the real MLIR/LLVM native toolchain (`mlir-opt`, `mlir-translate`,
/// `llvm-as`, `clang++`, `llvm-link`, `opt`, `llc`, `lld`), audits optional ELF hygiene, and
/// executes the native binary, returning `(trimmed_stdout, elf_size_bytes)`.
pub fn compile_and_run_mlir_module(
    module: &ZirModule,
    interner: &Interner,
    atoms: AtomTable,
    debug_nan_origin: bool,
    verify_elf_hygiene: bool,
) -> Result<(String, u64), LlvmOracleError> {
    compile_and_run_mlir_module_with_config(
        module,
        interner,
        atoms,
        &MlirCompileConfig {
            debug_nan_origin,
            ..MlirCompileConfig::default()
        },
        verify_elf_hygiene,
    )
}

/// Compiles `module` through the MLIR/LLVM native toolchain using explicit [`MlirCompileConfig`]
/// (`-O3 -mcpu=native` and/or PGO), audits optional ELF hygiene (`< 1 MB`), and executes the binary.
pub fn compile_and_run_mlir_module_with_config(
    module: &ZirModule,
    interner: &Interner,
    atoms: AtomTable,
    cfg: &MlirCompileConfig,
    verify_elf_hygiene: bool,
) -> Result<(String, u64), LlvmOracleError> {
    with_temporary_artifact(|exe_path| -> Result<(String, u64), LlvmOracleError> {
        compile_mlir_with_config(module, interner, atoms, cfg, exe_path)?;
        audit_and_exec_elf(exe_path, verify_elf_hygiene)
    })
}

fn check_aot_size(backend: &'static str, size_bytes: u64) -> Result<(), LlvmOracleError> {
    if size_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(LlvmOracleError::ElfSizeExceeded {
            backend,
            size_bytes,
            limit_bytes: MAX_STANDALONE_AOT_BYTES,
        });
    }
    Ok(())
}

fn audit_elf_hygiene(
    backend: &'static str,
    elf_bytes: &[u8],
    size_bytes: u64,
) -> Result<(), LlvmOracleError> {
    check_aot_size(backend, size_bytes)?;
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        check_symbol_hygiene(backend, sym)?;
    }
    Ok(())
}

pub(crate) fn check_symbol_hygiene(
    backend: &'static str,
    sym: &str,
) -> Result<(), LlvmOracleError> {
    let lower = sym.to_ascii_lowercase();
    if COMPILER_SYMBOL_DENYLIST
        .iter()
        .any(|bad| lower.contains(bad))
    {
        return Err(LlvmOracleError::CompilerSymbolLeaked {
            backend,
            symbol: sym.to_owned(),
        });
    }
    Ok(())
}

fn run_mlir_tier(
    unit: &crate::CompiledUnit,
    config: &LlvmOracleConfig,
) -> Result<(String, String, u64, usize), LlvmOracleError> {
    let res = unit.residual().ok_or(DriverError::MissingEntry)?;
    let mlir_text = lower_mlir(&res.residual_module, config.debug_nan_origin)?;
    let (mlir_surface, mlir_size) = compile_and_run_mlir_module(
        &res.residual_module,
        &unit.interner,
        unit.atoms,
        config.debug_nan_origin,
        config.verify_elf_hygiene,
    )?;
    let ret_ty = extract_main_return_type(unit);
    let mlir_canonical = mlir_surface_to_canonical(
        &mlir_surface,
        ret_ty,
        &unit.staged.typed.arena,
        &unit.interner,
    )?;
    Ok((mlir_surface, mlir_canonical, mlir_size, mlir_text.len()))
}

/// Runs the complete 5-tier differential oracle (`zed-kernel`, Pre-PE Cranelift JIT,
/// Post-PE Cranelift JIT, stripped Cranelift AOT ELF `< 1 MB`, AND real MLIR/LLVM native
/// executable) plus cold-cache `--replay-only` self-proof bundle verification.
pub fn verify_llvm_differential_and_self_proof(
    tag: &str,
    source: &str,
    config: &LlvmOracleConfig,
) -> Result<LlvmOracleReport, LlvmOracleError> {
    let compile_cfg = CompileConfig::at(config.oracle.middle_end);
    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        source,
        compile_cfg,
        config.syntax_mode,
    )?;
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(DiagFormat::Plain),
        }
        .into());
    }
    let rep = verify_differential_with_mode(tag, source, &config.oracle, config.syntax_mode)?;
    check_aot_size("cranelift-aot", rep.aot_size_bytes)?;
    let (mlir_surface, mlir_canonical, mlir_size, mlir_text_bytes) = run_mlir_tier(&unit, config)?;
    verify_tier_parity(
        "mlir-llvm vs zed-kernel",
        &rep.kernel_canonical,
        &mlir_canonical,
    )?;
    verify_tier_parity(
        "mlir-llvm vs cranelift-aot",
        &rep.aot_canonical,
        &mlir_canonical,
    )?;
    let bundle = build_self_proof_bundle(&unit, tag)?;
    let (trace_order_grade, replay_grade, verified_subjects) =
        audit_self_proof_bundle(&unit, &bundle, config.require_proof_grade)?;
    let proof_digest = proof_artifact_digest(&bundle.proof_artifact);

    Ok(LlvmOracleReport {
        tag: tag.to_owned(),
        syntax_mode: config.syntax_mode,
        kernel_canonical: rep.kernel_canonical,
        jit_pre_pe_canonical: rep.jit_pre_pe_canonical,
        jit_post_pe_canonical: rep.jit_post_pe_canonical,
        cranelift_aot_canonical: rep.aot_canonical,
        mlir_llvm_surface: mlir_surface,
        mlir_llvm_canonical: mlir_canonical,
        cranelift_aot_size_bytes: rep.aot_size_bytes,
        mlir_llvm_size_bytes: mlir_size,
        mlir_text_bytes,
        max_check_executions: rep.max_check_executions,
        module_alpha_hash: bundle.module_alpha_hash,
        proof_artifact_digest: proof_digest,
        trace_order_grade,
        replay_grade,
        verified_subjects,
        bundle,
    })
}

pub(crate) fn strip_single_trailing_newline(raw: &str) -> &str {
    raw.strip_suffix("\r\n")
        .or_else(|| raw.strip_suffix('\n'))
        .unwrap_or(raw)
}

#[cfg(test)]
mod cov_tests;
