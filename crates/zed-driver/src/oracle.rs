//! Permanent differential verification oracle (`R1-09` `oracle`).
//!
//! Proves bit-for-bit semantic parity across all execution tiers:
//! `Cranelift JIT (Pre-PE) == Cranelift JIT (Post-PE) == AOT ELF Binary == zed-kernel`,
//! while asserting zero duplicated checks (`max_check_executions <= 1`),
//! zero RC heap leaks (`live_objects == 0`), stripped standalone AOT binaries
//! `< 1 MB`, and zero compiler/kernel symbols in AOT artifacts.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel,
    check_standalone_elf, emit_module_object, link_executable,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, MemoryPortHost, PortCaps, ReplayLog, RtContext};
use zed_zir::{ModuleRcPlan, ZirModule};

use crate::pipeline::{
    BuildConfig, CompileConfig, RunConfig, compile_source, emit_aot_object, link_aot_object,
    replay_zir, run_jit, run_jit_opt_kernel, run_zir_recorded,
};
use crate::value_codec::{format_word_canonical, kernel_to_word, values_bit_identical};
use crate::{DriverError, check_zero_leaks, io_err, rt_err};

/// Maximum permitted byte size for stripped standalone AOT executables (`1 MB`).
pub const MAX_STANDALONE_AOT_BYTES: u64 = 1_000_000;

static ORACLE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, DriverError> {
        let seq = ORACLE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-oracle-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir).map_err(io_err)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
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
}

impl Default for OracleConfig {
    fn default() -> Self {
        Self {
            stack_limit: DEFAULT_STACK_LIMIT,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            strip_aot: true,
            port_caps: PortCaps::default(),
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
///
/// Also enforces zero duplicated checks (`max_check_executions <= 1`),
/// zero RC heap leaks, zero compiler/kernel symbols in the AOT `.o`,
/// and `< 1 MB` stripped standalone AOT binary size.
pub fn verify_differential(
    tag: &str,
    source: &str,
    config: &OracleConfig,
) -> Result<OracleReport, DriverError> {
    verify_unit(tag, source, config, true)
}

/// Runs the 3-way native parity oracle (`JIT Pre-PE == JIT Post-PE == AOT ELF`)
/// for runtime-limit scenarios such as tight `#stackOverflow` depths where
/// native call-stack accounting is tested directly.
pub fn verify_native_parity(
    tag: &str,
    source: &str,
    config: &OracleConfig,
) -> Result<OracleReport, DriverError> {
    verify_unit(tag, source, config, false)
}

fn verify_unit(
    tag: &str,
    source: &str,
    config: &OracleConfig,
    check_kernel: bool,
) -> Result<OracleReport, DriverError> {
    let mut unit = compile_source(&format!("{tag}.zed"), source, CompileConfig::default())?;
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(crate::DiagFormat::Plain),
        });
    }
    let max_check = unit.metrics().max_check_executions;
    let kernel_val = if check_kernel {
        Some(eval_kernel_value(&mut unit)?)
    } else {
        None
    };
    let native = run_native_tiers(tag, &unit, config, check_kernel)?;
    verify_oracle_invariants(
        max_check,
        kernel_val.as_ref(),
        native.post_kernel.as_ref(),
        &native.pre_pe,
        &native.post_pe,
        &native.aot,
    )?;

    let (folded_values, pruned_branches) = unit
        .residual()
        .map_or((0, 0), |r| (r.folded_values, r.pruned_branches));
    let kernel_canonical = match &kernel_val {
        Some(k) => format_kernel_canonical(k, config.stack_limit)?,
        None => native.post_pe.clone(),
    };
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

struct NativeTierResults {
    pre_pe: String,
    post_pe: String,
    post_kernel: Option<zed_kernel::Value>,
    aot: String,
    aot_size_bytes: u64,
}

fn eval_kernel_value(
    unit: &mut crate::pipeline::CompiledUnit,
) -> Result<zed_kernel::Value, DriverError> {
    let main_sym = unit.interner.get("main").ok_or(DriverError::MissingEntry)?;
    let elab = unit
        .staged
        .elaborated
        .as_ref()
        .ok_or(DriverError::MissingEntry)?;
    let k_val = elab.kernel.eval_call(main_sym, &[], &mut unit.interner)?;
    Ok(k_val)
}

fn format_kernel_canonical(
    k_val: &zed_kernel::Value,
    stack_limit: u32,
) -> Result<String, DriverError> {
    let mut k_rt = RtContext::new(stack_limit);
    let k_word = kernel_to_word(&mut k_rt, k_val)?;
    let k_canon = format_word_canonical(&k_rt, k_word);
    k_rt.heap.dec_rc(k_word).map_err(rt_err)?;
    let _ = check_zero_leaks(&k_rt)?;
    Ok(k_canon)
}

fn run_native_tiers(
    tag: &str,
    unit: &crate::pipeline::CompiledUnit,
    config: &OracleConfig,
    decode_kernel: bool,
) -> Result<NativeTierResults, DriverError> {
    let pre_cfg = RunConfig {
        stack_limit: config.stack_limit,
        port_caps: config.port_caps.clone(),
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
    let exe_path = tmp.0.join(tag);
    let build_cfg = BuildConfig {
        strip: config.strip_aot,
        opt_level: config.opt_level,
        enable_proof_opts: config.enable_proof_opts,
        stack_limit: config.stack_limit,
        port_caps: config.port_caps.clone(),
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(unit, &build_cfg)?;
    let build = link_aot_object(&obj, &build_cfg)?;
    verify_aot_artifacts(&obj.bytes, &build.binary.path, config.strip_aot)?;
    let aot = exec_aot_stdout(&build.binary.path)?;
    Ok(NativeTierResults {
        pre_pe: pre_out.canonical,
        post_pe: post_out.canonical,
        post_kernel,
        aot,
        aot_size_bytes: build.binary.size_bytes,
    })
}

fn verify_aot_artifacts(
    obj_bytes: &[u8],
    linked_path: &std::path::Path,
    strip_aot: bool,
) -> Result<(), DriverError> {
    check_standalone_elf(obj_bytes, COMPILER_SYMBOL_DENYLIST, None)?;
    let linked_bytes = fs::read(linked_path).map_err(io_err)?;
    let max_bytes = strip_aot.then_some(MAX_STANDALONE_AOT_BYTES);
    check_standalone_elf(&linked_bytes, COMPILER_SYMBOL_DENYLIST, max_bytes)?;
    Ok(())
}

fn exec_aot_stdout(path: &std::path::Path) -> Result<String, DriverError> {
    let raw = exec_aot_raw(path)?;
    decode_utf8_trimmed(raw.stdout)
}

fn decode_utf8_trimmed(bytes: Vec<u8>) -> Result<String, DriverError> {
    let s = String::from_utf8(bytes).map_err(io_err)?;
    Ok(s.trim_end_matches('\n').to_owned())
}

fn exec_aot_raw(path: &std::path::Path) -> Result<std::process::Output, DriverError> {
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

fn verify_oracle_invariants(
    max_check: u32,
    kernel: Option<&zed_kernel::Value>,
    jit_kernel: Option<&zed_kernel::Value>,
    pre_pe: &str,
    post_pe: &str,
    aot: &str,
) -> Result<(), DriverError> {
    assert_zero_dup_checks(max_check)?;
    assert_parity("pre-PE vs post-PE JIT", pre_pe, post_pe)?;
    assert_parity("AOT vs JIT", post_pe, aot)?;
    if let (Some(k_val), Some(j_val)) = (kernel, jit_kernel)
        && !values_bit_identical(k_val, j_val)
    {
        return Err(DriverError::OracleMismatch {
            stage: "JIT vs kernel",
            expected: format!("{k_val:?}"),
            actual: format!("{j_val:?}"),
        });
    }
    Ok(())
}

fn assert_zero_dup_checks(max_check: u32) -> Result<(), DriverError> {
    if max_check > 1 {
        return Err(DriverError::OracleMismatch {
            stage: "zero-duplication",
            expected: "max_check_executions <= 1".to_owned(),
            actual: format!("max_check_executions == {max_check}"),
        });
    }
    Ok(())
}

fn assert_parity(stage: &'static str, expected: &str, actual: &str) -> Result<(), DriverError> {
    if expected != actual {
        return Err(DriverError::OracleMismatch {
            stage,
            expected: expected.to_owned(),
            actual: actual.to_owned(),
        });
    }
    Ok(())
}

fn verify_port_replay_outputs(
    rec_canon: &str,
    replay_canon: &str,
    expected_out: &[u8],
    actual_out: &[u8],
    expected_err: &[u8],
    actual_err: &[u8],
) -> Result<(), DriverError> {
    assert_parity("recorded vs replayed result", rec_canon, replay_canon)?;
    assert_bytes_parity("port-stdout", expected_out, actual_out)?;
    assert_bytes_parity("port-stderr", expected_err, actual_err)
}

fn assert_bytes_parity(
    stage: &'static str,
    expected: &[u8],
    actual: &[u8],
) -> Result<(), DriverError> {
    if expected != actual {
        return Err(DriverError::OracleMismatch {
            stage,
            expected: String::from_utf8_lossy(expected).into_owned(),
            actual: String::from_utf8_lossy(actual).into_owned(),
        });
    }
    Ok(())
}

/// Verified parity report for port execution, `ZEDRLOG2` replay (decodes legacy
/// `ZEDRLOG1`), and AOT output.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortReplayReport {
    /// Recorded `ZEDRLOG2` binary byte length (decodes legacy `ZEDRLOG1`).
    pub encoded_log_bytes: usize,
    /// Number of recorded and verified port events.
    pub events_verified: usize,
    /// Verified `stdout` produced identically across JIT, Replay, and AOT.
    pub stdout: Vec<u8>,
    /// Verified `stderr` produced identically across JIT, Replay, and AOT.
    pub stderr: Vec<u8>,
    /// Linked AOT executable byte size.
    pub aot_size_bytes: u64,
}

/// Proves port-execution parity across `JIT + RecordingHost -> ZEDRLOG2 ->
/// JIT + ReplayHost == standalone AOT ELF` on a verified [`ZirModule`].
pub fn verify_port_replay_parity(
    tag: &str,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    caps: PortCaps,
) -> Result<PortReplayReport, DriverError> {
    let run_cfg = RunConfig {
        port_caps: caps.clone(),
        opt_level: OptLevel::Speed,
        ..RunConfig::default()
    };
    let host = MemoryPortHost::new(caps.clone()).with_clock(1_000, 42_000, 500);
    let (rec_out, log) = run_zir_recorded(module, rc_plan, atoms, interner, &run_cfg, host)?;

    let encoded = log.encode();
    let decoded = ReplayLog::decode(&encoded)?;
    let replay_out = replay_zir(module, rc_plan, atoms, interner, decoded, &run_cfg)?;

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.0.join(tag);
    let obj = emit_module_object(
        module,
        rc_plan,
        None,
        Some(interner),
        &AotConfig {
            atoms,
            port_caps: caps,
            output_mode: AotOutputMode::Silent,
            ..AotConfig::default()
        },
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
    let aot = exec_aot_raw(&linked.path)?;
    verify_port_replay_outputs(
        &rec_out.canonical,
        &replay_out.run.canonical,
        &replay_out.stdout,
        &aot.stdout,
        &replay_out.stderr,
        &aot.stderr,
    )?;

    Ok(PortReplayReport {
        encoded_log_bytes: encoded.len(),
        events_verified: replay_out.events_verified,
        stdout: replay_out.stdout,
        stderr: replay_out.stderr,
        aot_size_bytes: linked.size_bytes,
    })
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    #[test]
    fn oracle_helpers_diagnose_mismatch_and_bad_binary() {
        let v1 = zed_kernel::Value::Int(zed_num::Int::from(1));
        let v2 = zed_kernel::Value::Int(zed_num::Int::from(2));
        assert!(verify_oracle_invariants(1, Some(&v1), Some(&v1), "1", "1", "1").is_ok());
        assert!(verify_oracle_invariants(1, None, None, "1", "1", "1").is_ok());
        assert!(verify_oracle_invariants(2, None, None, "1", "1", "1").is_err());
        assert!(verify_oracle_invariants(1, None, None, "1", "2", "1").is_err());
        assert!(verify_oracle_invariants(1, None, None, "1", "1", "2").is_err());
        assert!(verify_oracle_invariants(1, Some(&v1), Some(&v2), "1", "1", "1").is_err());

        assert!(verify_port_replay_outputs("1", "1", b"a", b"a", b"b", b"b").is_ok());
        assert!(verify_port_replay_outputs("1", "2", b"a", b"a", b"b", b"b").is_err());
        assert!(verify_port_replay_outputs("1", "1", b"a", b"x", b"b", b"b").is_err());
        assert!(verify_port_replay_outputs("1", "1", b"a", b"a", b"b", b"y").is_err());

        assert_eq!(decode_utf8_trimmed(b"ok\n".to_vec()).unwrap(), "ok");
        assert!(decode_utf8_trimmed(vec![0xFF]).is_err());
        assert!(exec_aot_stdout(Path::new("/nonexistent/zed_bin")).is_err());
        assert!(exec_aot_raw(Path::new("/bin/false")).is_err());

        let mut ok_u =
            compile_source("a.zed", "main() -> int = 1;\n", CompileConfig::default()).unwrap();
        let kv = eval_kernel_value(&mut ok_u).unwrap();
        assert_eq!(format_kernel_canonical(&kv, 64).unwrap(), "int:1");
        let mut cls_u = compile_source(
            "c.zed",
            "main() -> (int -> int) = (x: int) -> x;\n",
            CompileConfig::default(),
        )
        .unwrap();
        let cls_v = eval_kernel_value(&mut cls_u).unwrap();
        assert!(format_kernel_canonical(&cls_v, 64).is_err());
        let mut no_main = compile_source("nm.zed", "x = 1;\n", CompileConfig::default()).unwrap();
        assert!(eval_kernel_value(&mut no_main).is_err());
        let mut arity_u = compile_source(
            "ar.zed",
            "main(x: int) -> int = x;\n",
            CompileConfig::default(),
        )
        .unwrap();
        assert!(eval_kernel_value(&mut arity_u).is_err());
        let mut err_u =
            compile_source("e.zed", "main() -> bool = 1;\n", CompileConfig::default()).unwrap();
        assert!(eval_kernel_value(&mut err_u).is_err());

        let obj = emit_aot_object(&ok_u, &BuildConfig::new("/tmp/unused_aot")).unwrap();
        let tmp = TempDirGuard::new("elf_check").unwrap();
        let bogus = tmp.0.join("bogus.bin");
        fs::write(&bogus, b"not-an-elf").unwrap();
        assert!(verify_aot_artifacts(b"not-an-elf", &bogus, true).is_err());
        assert!(verify_aot_artifacts(&obj.bytes, &tmp.0.join("missing"), true).is_err());
        assert!(verify_aot_artifacts(&obj.bytes, &bogus, true).is_err());
        assert!(TempDirGuard::new("bad\0tag").is_err());
    }
}
