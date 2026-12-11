//! Permanent differential verification oracle (`R1-09` `oracle`):
//! `Cranelift JIT (Pre-PE) == Cranelift JIT (Post-PE) == AOT ELF == zed-kernel`,
//! zero duplicated checks, zero RC leaks, and `< 1 MB` standalone AOT binaries.

mod errs_norm;
pub(crate) mod fuel_bridge;
pub(crate) mod tree_shake_bridge;
mod wire_norm;

pub use self::errs_norm::{normalize_any_canon, normalize_errs_set_canonical};

use std::fs;
use std::io::ErrorKind;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{AotOutputMode, FuncCodegenInfo, InspectConfig, OptLevel};
use zed_rt::{DEFAULT_STACK_LIMIT, MainLimits, PortCaps, RtContext};
use zed_syntax::SyntaxMode;
use zed_types::{TypeArena, TypeId, TypeNode};

pub use crate::oracle_opt::{R3OptOracleConfig, R3OptOracleReport, run_r3_opt_differential_oracle};
pub use crate::oracle_port::{PortReplayReport, verify_port_replay_parity};
use crate::pipeline::{
    BuildConfig, CompileConfig, CompiledUnit, RunConfig, compile_source_with_mode, emit_aot_object,
    link_aot_object, run_jit, run_jit_opt_kernel,
};
use crate::value_codec::{format_owned_canonical, values_bit_identical};
use crate::value_codec_typed::kernel_to_word_typed;
use crate::{DriverError, MiddleEndLevel, check_zero_leaks, io_err, rt_err};

/// Maximum permitted byte size for stripped standalone AOT executables (`1 MB`).
pub const MAX_STANDALONE_AOT_BYTES: u64 = 1_000_000;

static ORACLE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub(crate) struct TempDirGuard {
    pub(crate) dir: PathBuf,
    pub(crate) safe_tag: String,
}

impl TempDirGuard {
    pub(crate) fn new(tag: &str) -> Result<Self, DriverError> {
        Self::in_base(tag, &std::env::temp_dir(), 1024)
    }

    pub(crate) fn in_base(
        tag: &str,
        base: &std::path::Path,
        max_attempts: usize,
    ) -> Result<Self, DriverError> {
        if tag.contains('\0') {
            return Err(DriverError::Io("invalid NUL byte in oracle tag".to_owned()));
        }
        let (safe_tag, pid) = (sanitize_tag(tag), std::process::id());
        for _ in 0..max_attempts {
            let seq = ORACLE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = base.join(format!("zed-oracle-{safe_tag}-{pid}-{seq}"));
            match fs::create_dir(&dir) {
                Ok(()) => return Ok(Self { dir, safe_tag }),
                Err(err) if err.kind() == ErrorKind::AlreadyExists => continue,
                Err(err) => return Err(io_err(err)),
            }
        }
        Err(DriverError::Io(format!(
            "could not allocate unique temp dir for `{safe_tag}`"
        )))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn sanitize_tag(tag: &str) -> String {
    let ok = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '-');
    let s: String = tag
        .chars()
        .map(|c| if ok(c) { c } else { '_' })
        .take(64)
        .collect();
    if s.is_empty() { "unit".to_owned() } else { s }
}

/// Configuration for [`verify_differential`] and [`verify_native_parity`].
#[derive(Clone, Debug)]
pub struct OracleConfig {
    /// Maximum runtime recursion depth passed to JIT and AOT runs.
    pub stack_limit: u32,
    /// Cranelift backend optimization level (`Fast` or `Speed`).
    pub opt_level: OptLevel,
    /// Enables proof-driven lowering optimizations.
    pub enable_proof_opts: bool,
    /// Strips the linked AOT executable (`--strip-all`) and enforces `< 1 MB`.
    pub strip_aot: bool,
    /// Port capabilities granted to JIT and AOT runs.
    pub port_caps: PortCaps,
    /// Deterministic resource limits (`MainLimits`) enforced across kernel, JIT, and AOT.
    pub main_limits: MainLimits,
    /// Middle-end optimization level the oracle compiles at (`Release` by default).
    pub middle_end: MiddleEndLevel,
}

impl Default for OracleConfig {
    fn default() -> Self {
        Self {
            stack_limit: DEFAULT_STACK_LIMIT,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            strip_aot: true,
            port_caps: PortCaps::default(),
            main_limits: MainLimits::unbounded(),
            middle_end: MiddleEndLevel::Release,
        }
    }
}

/// Verified parity report returned by [`verify_differential`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OracleReport {
    /// Canonical value produced by `zed-kernel` (identical to JIT & AOT).
    pub kernel_canonical: String,
    /// Canonical value produced by Cranelift JIT on `PreSpecZir`.
    pub jit_pre_pe_canonical: String,
    /// Canonical value produced by Cranelift JIT on `ResidualZir`.
    pub jit_post_pe_canonical: String,
    /// Canonical value printed by the standalone AOT ELF binary.
    pub aot_canonical: String,
    /// Linked AOT executable byte size on disk.
    pub aot_size_bytes: u64,
    /// Maximum per-node checker execution count (`<= 1`).
    pub max_check_executions: u32,
    /// Number of values folded into `ResidualZir` during interleaved staging.
    pub folded_values: usize,
    /// Number of dead branches pruned before checking.
    pub pruned_branches: usize,
}

/// Runs the full 4-way differential oracle over `source`:
/// `zed-kernel == JIT (Pre-PE) == JIT (Post-PE) == standalone AOT ELF`.
pub fn verify_differential(
    tag: &str,
    source: &str,
    config: &OracleConfig,
) -> Result<OracleReport, DriverError> {
    verify_unit(tag, source, config, true, SyntaxMode::DotAssign)
}

/// Runs the 3-way native parity oracle (`JIT Pre-PE == JIT Post-PE == AOT ELF`)
/// across both `enable_proof_opts = false` and `enable_proof_opts = true`.
pub fn verify_native_parity(
    tag: &str,
    source: &str,
    config: &OracleConfig,
) -> Result<OracleReport, DriverError> {
    verify_unit(tag, source, config, false, SyntaxMode::DotAssign)
}

/// Compiles `source` and inspects a single named top-level function's lowered
/// Cranelift IR (`clif`) and optional native machine instructions (`vcode`).
pub fn inspect_compiled_function(
    source: &str,
    fn_name: &str,
    config: &InspectConfig,
) -> Result<FuncCodegenInfo, DriverError> {
    crate::remarks::inspect_single_function(source, fn_name, config)
}

pub(crate) fn verify_unit(
    tag: &str,
    source: &str,
    config: &OracleConfig,
    check_kernel: bool,
    mode: SyntaxMode,
) -> Result<OracleReport, DriverError> {
    let cfg = CompileConfig::at(config.middle_end);
    let mut unit = compile_source_with_mode(&format!("{tag}.zed"), source, cfg, mode)?;
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(crate::DiagFormat::Plain),
        });
    }
    let max_check = unit.metrics().max_check_executions;
    let kernel_val = check_kernel
        .then(|| {
            fuel_bridge::eval_kernel_main_with_policy(
                &mut unit,
                &config.port_caps,
                config.main_limits,
            )
        })
        .transpose()?;
    let native = run_native_tiers(tag, &unit, config, check_kernel)?;
    verify_oracle_invariants(
        max_check,
        kernel_val.as_ref(),
        native.post_kernel.as_ref(),
        &native.pre_pe,
        &native.post_pe,
        &native.aot,
    )?;
    if !check_kernel {
        let alt_cfg = OracleConfig {
            enable_proof_opts: !config.enable_proof_opts,
            ..config.clone()
        };
        let alt = run_native_tiers(&format!("{tag}_alt_po"), &unit, &alt_cfg, false)?;
        verify_oracle_invariants(max_check, None, None, &alt.pre_pe, &alt.post_pe, &alt.aot)?;
        assert_parity("proof-opts off vs on", &native.post_pe, &alt.post_pe)?;
    }
    let kernel_canonical = match &kernel_val {
        Some(k) => {
            let main_ret = extract_main_return_type(&unit);
            let (raw_k, exact) = format_kernel_canonical_typed(
                k,
                main_ret,
                &unit.staged.typed.arena,
                config.stack_limit,
            )?;
            verify_kernel_wire_parity_typed(
                unit.atoms.errs,
                &raw_k,
                &native.post_pe,
                exact,
                main_ret,
                &unit.staged.typed.arena,
            )?
        }
        None => native.post_pe.clone(),
    };
    let (folded_values, pruned_branches) = unit
        .residual()
        .map_or((0, 0), |r| (r.folded_values, r.pruned_branches));
    Ok(OracleReport {
        kernel_canonical,
        jit_pre_pe_canonical: native.pre_pe,
        jit_post_pe_canonical: native.post_pe,
        aot_canonical: native.aot,
        aot_size_bytes: native.aot_size_bytes,
        max_check_executions: max_check,
        folded_values,
        pruned_branches,
    })
}

/// Verifies kernel vs JIT canonical wire parity with per-path type exactness:
/// only sub-values at ambiguous positions (`Any` or mixed `Array|Tuple`/`Set|Map`)
/// normalize container tags, while exact sibling subtrees must match verbatim.
pub fn verify_kernel_wire_parity_typed(
    errs_id: u32,
    kernel_canonical: &str,
    post_pe: &str,
    exact_wire_tags: bool,
    ret_ty: Option<TypeId>,
    arena: &TypeArena,
) -> Result<String, DriverError> {
    if exact_wire_tags || kernel_canonical == post_pe {
        assert_parity("kernel vs JIT canonical", kernel_canonical, post_pe)?;
        return Ok(kernel_canonical.to_owned());
    }
    let norm_k = wire_norm::normalize_canonical_typed(kernel_canonical, ret_ty, arena, errs_id);
    let norm_p = wire_norm::normalize_canonical_typed(post_pe, ret_ty, arena, errs_id);
    assert_parity("kernel vs JIT canonical", &norm_k, &norm_p)?;
    Ok(post_pe.to_owned())
}

#[cfg(test)]
pub(crate) fn verify_kernel_wire_parity(
    errs_id: u32,
    kernel_canonical: &str,
    post_pe: &str,
    exact_wire_tags: bool,
) -> Result<String, DriverError> {
    if exact_wire_tags || kernel_canonical == post_pe {
        assert_parity("kernel vs JIT canonical", kernel_canonical, post_pe)?;
        return Ok(kernel_canonical.to_owned());
    }
    let kernel_errs = errs_norm::normalize_errs_set_canonical(kernel_canonical, errs_id);
    if kernel_errs == post_pe {
        return Ok(kernel_errs);
    }
    assert_parity(
        "kernel vs JIT canonical",
        &normalize_any_canon(&kernel_errs),
        &normalize_any_canon(post_pe),
    )?;
    Ok(post_pe.to_owned())
}

struct NativeTierResults {
    pre_pe: String,
    post_pe: String,
    post_kernel: Option<zed_kernel::Value>,
    aot: String,
    aot_size_bytes: u64,
}

pub(crate) fn eval_kernel_value(unit: &mut CompiledUnit) -> Result<zed_kernel::Value, DriverError> {
    fuel_bridge::eval_kernel_main_with_policy(unit, &PortCaps::default(), MainLimits::unbounded())
}

pub(crate) fn extract_main_return_type(unit: &CompiledUnit) -> Option<TypeId> {
    let main_sym = unit.interner.get("main")?;
    for (def_id, info) in unit.staged.resolved.defs.iter_enumerated() {
        if info.is_top && info.name == main_sym {
            let fn_ty = unit.staged.typed.def_type(def_id)?;
            if let Some(TypeNode::Fn { ret, .. }) = unit.staged.typed.arena.get(fn_ty) {
                return Some(*ret);
            }
        }
    }
    None
}

pub(crate) fn format_kernel_canonical_typed(
    k_val: &zed_kernel::Value,
    ret_ty: Option<TypeId>,
    type_arena: &TypeArena,
    stack_limit: u32,
) -> Result<(String, bool), DriverError> {
    let mut k_rt = RtContext::new(stack_limit);
    let (k_word, exact) = kernel_to_word_typed(&mut k_rt, k_val, ret_ty, type_arena)?;
    let k_canon = format_owned_canonical(&k_rt, &k_word);
    k_rt.heap.release(k_word).map_err(rt_err)?;
    let _ = check_zero_leaks(&k_rt)?;
    Ok((k_canon, exact))
}

fn run_native_tiers(
    tag: &str,
    unit: &CompiledUnit,
    config: &OracleConfig,
    decode_kernel: bool,
) -> Result<NativeTierResults, DriverError> {
    let pre_cfg = RunConfig {
        stack_limit: config.stack_limit,
        port_caps: config.port_caps.clone(),
        main_limits: config.main_limits,
        opt_level: config.opt_level,
        enable_proof_opts: config.enable_proof_opts,
        use_residual: false,
    };
    let post_cfg = RunConfig {
        use_residual: true,
        ..pre_cfg.clone()
    };
    let pre_out = run_jit(unit, &pre_cfg, None)?;
    let (post_out, post_kernel) = run_jit_opt_kernel(unit, &post_cfg, None, decode_kernel)?;
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.dir.join(&tmp.safe_tag);
    let build_cfg = BuildConfig {
        strip: config.strip_aot,
        opt_level: config.opt_level,
        enable_proof_opts: config.enable_proof_opts,
        stack_limit: config.stack_limit,
        port_caps: config.port_caps.clone(),
        main_limits: config.main_limits,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(unit, &build_cfg)?;
    let build = link_aot_object(&obj, &build_cfg)?;
    let aot = exec_aot_stdout(&build.binary.path)?;
    Ok(NativeTierResults {
        pre_pe: pre_out.canonical,
        post_pe: post_out.canonical,
        post_kernel,
        aot,
        aot_size_bytes: build.binary.size_bytes,
    })
}

pub(crate) fn exec_aot_stdout(path: &std::path::Path) -> Result<String, DriverError> {
    decode_utf8_trimmed(exec_aot_raw(path)?.stdout)
}

pub(crate) fn decode_utf8_trimmed(bytes: Vec<u8>) -> Result<String, DriverError> {
    Ok(String::from_utf8(bytes)
        .map_err(io_err)?
        .trim_end_matches('\n')
        .to_owned())
}

pub(crate) fn exec_aot_raw(path: &std::path::Path) -> Result<std::process::Output, DriverError> {
    let run = Command::new(path).output().map_err(io_err)?;
    if run.status.code() != Some(0) {
        return Err(DriverError::Runtime(format!(
            "AOT executable exited {:?}; stderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        )));
    }
    Ok(run)
}

pub(crate) fn verify_oracle_invariants(
    max_check: u32,
    kernel: Option<&zed_kernel::Value>,
    jit_kernel: Option<&zed_kernel::Value>,
    pre_pe: &str,
    post_pe: &str,
    aot: &str,
) -> Result<(), DriverError> {
    if max_check > 1 {
        return Err(DriverError::OracleMismatch {
            stage: "zero-duplication",
            expected: "max_check_executions <= 1".to_owned(),
            actual: format!("max_check_executions == {max_check}"),
        });
    }
    assert_parity("pre-PE vs post-PE JIT", pre_pe, post_pe)?;
    assert_parity("AOT vs JIT", post_pe, aot)?;
    match (kernel, jit_kernel) {
        (Some(k_val), Some(j_val)) if !values_bit_identical(k_val, j_val) => {
            Err(DriverError::OracleMismatch {
                stage: "JIT vs kernel",
                expected: format!("{k_val:?}"),
                actual: format!("{j_val:?}"),
            })
        }
        (Some(_), Some(_)) | (None, None) => Ok(()),
        (k_opt, j_opt) => Err(DriverError::OracleMismatch {
            stage: "JIT vs kernel presence",
            expected: format!("{k_opt:?}"),
            actual: format!("{j_opt:?}"),
        }),
    }
}

pub(crate) fn assert_parity(
    stage: &'static str,
    expected: &str,
    actual: &str,
) -> Result<(), DriverError> {
    if expected != actual {
        return Err(DriverError::OracleMismatch {
            stage,
            expected: expected.to_owned(),
            actual: actual.to_owned(),
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    #[test]
    fn oracle_helpers_diagnose_mismatch_and_bad_binary() {
        let v1 = zed_kernel::Value::Int(1.into());
        let v2 = zed_kernel::Value::Int(2.into());
        assert!(verify_oracle_invariants(1, Some(&v1), Some(&v1), "1", "1", "1").is_ok());
        assert!(verify_oracle_invariants(1, None, None, "1", "1", "1").is_ok());
        assert!(verify_oracle_invariants(2, None, None, "1", "1", "1").is_err());
        assert!(verify_oracle_invariants(1, None, None, "1", "2", "1").is_err());
        assert!(verify_oracle_invariants(1, None, None, "1", "1", "2").is_err());
        assert!(verify_oracle_invariants(1, Some(&v1), Some(&v2), "1", "1", "1").is_err());
        assert!(verify_oracle_invariants(1, Some(&v1), None, "1", "1", "1").is_err());
        assert_eq!(
            normalize_any_canon("set:{int:1,int:2}"),
            "map:{int:1=>int:1,int:2=>int:2}"
        );
        let got_set = verify_kernel_wire_parity(
            9,
            "atom:9(map:{atom:1=>atom:1})",
            "atom:9(set:{atom:1})",
            false,
        );
        assert_eq!(got_set.ok().as_deref(), Some("atom:9(set:{atom:1})"));
        let got_arr = verify_kernel_wire_parity(9, "tuple:(int:1)", "array:[int:1]", false);
        assert_eq!(got_arr.ok().as_deref(), Some("array:[int:1]"));
        assert!(verify_kernel_wire_parity(9, "tuple:(int:1)", "array:[int:1]", true).is_err());
        assert_eq!(decode_utf8_trimmed(b"ok\n".to_vec()), Ok("ok".to_owned()));
        assert!(decode_utf8_trimmed(vec![0xFF]).is_err());
        assert!(exec_aot_stdout(Path::new("/nonexistent/zed_bin")).is_err());
        assert!(exec_aot_raw(Path::new("/bin/false")).is_err());
        assert!(TempDirGuard::new("elf_check").is_ok_and(|tmp| {
            let pid = std::process::id();
            let seq = ORACLE_TMP_SEQ.load(Ordering::Relaxed);
            assert!(fs::create_dir(tmp.dir.join(format!("zed-oracle-c-{pid}-{seq}"))).is_ok());
            assert!(TempDirGuard::in_base("c", &tmp.dir, 2).is_ok());
            assert!(TempDirGuard::in_base("c", &tmp.dir, 0).is_err());
            let bogus = tmp.dir.join("bogus.bin");
            assert!(fs::write(&bogus, b"x").is_ok());
            assert!(TempDirGuard::in_base("ro", &bogus, 1).is_err());
            true
        }));
        assert!(TempDirGuard::new("bad\0tag").is_err());
    }
}
