//! Permanent differential verification oracle (`R1-09` `oracle`):
//! `Cranelift JIT (Pre-PE) == Cranelift JIT (Post-PE) == AOT ELF == zed-kernel`,
//! zero duplicated checks, zero RC leaks, and `< 1 MB` standalone AOT binaries.

mod errs_norm;

use std::fs;
use std::io::ErrorKind;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{AotOutputMode, FuncCodegenInfo, InspectConfig, OptLevel};
use zed_rt::{DEFAULT_STACK_LIMIT, PortCaps, RtContext};
use zed_types::{TypeArena, TypeId, TypeNode};

#[cfg(test)]
use crate::agent_elf::verify_standalone_aot_hygiene;
pub use crate::oracle_opt::{R3OptOracleConfig, R3OptOracleReport, run_r3_opt_differential_oracle};
#[cfg(test)]
use crate::oracle_port::verify_port_replay_outputs;
pub use crate::oracle_port::{PortReplayReport, verify_port_replay_parity};
use crate::pipeline::{
    BuildConfig, CompileConfig, CompiledUnit, RunConfig, compile_source, emit_aot_object,
    link_aot_object, run_jit, run_jit_opt_kernel,
};
use crate::value_codec::{format_owned_canonical, values_bit_identical};
use crate::value_codec_typed::kernel_to_word_typed;
use crate::{DriverError, check_zero_leaks, io_err, rt_err};

/// Maximum permitted byte size for stripped standalone AOT executables (`1 MB`).
pub const MAX_STANDALONE_AOT_BYTES: u64 = 1_000_000;

static ORACLE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub(crate) struct TempDirGuard {
    pub(crate) dir: PathBuf,
    pub(crate) safe_tag: String,
}

impl TempDirGuard {
    pub(crate) fn new(tag: &str) -> Result<Self, DriverError> {
        if tag.contains('\0') {
            return Err(DriverError::Io("invalid NUL byte in oracle tag".to_owned()));
        }
        let (safe_tag, pid) = (sanitize_tag(tag), std::process::id());
        for _ in 0..1024 {
            let seq = ORACLE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!("zed-oracle-{safe_tag}-{pid}-{seq}"));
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
pub fn verify_differential(
    tag: &str,
    source: &str,
    config: &OracleConfig,
) -> Result<OracleReport, DriverError> {
    verify_unit(tag, source, config, true)
}

/// Runs the 3-way native parity oracle (`JIT Pre-PE == JIT Post-PE == AOT ELF`)
/// for runtime-limit scenarios such as tight `#stackOverflow` depths.
pub fn verify_native_parity(
    tag: &str,
    source: &str,
    config: &OracleConfig,
) -> Result<OracleReport, DriverError> {
    verify_unit(tag, source, config, false)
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
    let kernel_val = check_kernel
        .then(|| eval_kernel_value(&mut unit))
        .transpose()?;
    let native = run_native_tiers(tag, &unit, config, check_kernel)?;
    let (kernel_canonical, exact_wire_tags) = match &kernel_val {
        Some(k) => {
            let main_ret = extract_main_return_type(&unit);
            format_kernel_canonical_typed(
                k,
                main_ret,
                &unit.staged.typed.arena,
                config.stack_limit,
            )?
        }
        None => (native.post_pe.clone(), false),
    };
    verify_oracle_invariants(
        max_check,
        kernel_val.as_ref(),
        native.post_kernel.as_ref(),
        &native.pre_pe,
        &native.post_pe,
        &native.aot,
    )?;
    let errs_id = unit.interner.get("errs").map(|s| s.0);
    let mut kernel_cmp = errs_id.map_or_else(
        || kernel_canonical.clone(),
        |eid| errs_norm::normalize_errs_set_canonical(&kernel_canonical, eid),
    );
    let errs_norm = kernel_cmp != kernel_canonical
        && !native.post_pe.contains("arr:[")
        && !kernel_cmp.contains("map:{");
    if check_kernel {
        if exact_wire_tags || errs_norm {
            assert_parity("kernel vs JIT canonical", &kernel_cmp, &native.post_pe)?;
        } else {
            assert_parity(
                "kernel vs JIT canonical",
                &normalize_any_canon(&kernel_cmp),
                &normalize_any_canon(&native.post_pe),
            )?;
            kernel_cmp = native.post_pe.clone();
        }
    }
    let (folded_values, pruned_branches) = unit
        .residual()
        .map_or((0, 0), |r| (r.folded_values, r.pruned_branches));
    Ok(OracleReport {
        kernel_canonical: if !exact_wire_tags || errs_norm {
            kernel_cmp
        } else {
            kernel_canonical
        },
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

pub(crate) fn eval_kernel_value(unit: &mut CompiledUnit) -> Result<zed_kernel::Value, DriverError> {
    let main_sym = unit.interner.get("main").ok_or(DriverError::MissingEntry)?;
    let elab = unit
        .staged
        .elaborated
        .as_ref()
        .ok_or(DriverError::MissingEntry)?;
    Ok(elab.kernel.eval_call(main_sym, &[], &mut unit.interner)?)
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

#[derive(Clone, Copy)]
enum AnyFrame {
    Plain,
    Arr,
    Set(usize),
}

fn normalize_any_canon(s: &str) -> String {
    let bytes = s.as_bytes();
    let (mut out, mut stack) = (String::with_capacity(s.len() + 16), Vec::new());
    let (mut i, mut in_str, mut esc) = (0usize, false, false);
    while i < bytes.len() {
        let (b, mut step) = (bytes[i], 1usize);
        if in_str {
            out.push(b as char);
            in_str = esc || b != b'"';
            esc = !esc && b == b'\\';
        } else if b == b'"' {
            out.push('"');
            in_str = true;
        } else if bytes[i..].starts_with(b"array:[") {
            out.push_str("tuple:(");
            stack.push(AnyFrame::Arr);
            step = 7;
        } else if bytes[i..].starts_with(b"set:{}") {
            out.push_str("map:{}");
            step = 6;
        } else if bytes[i..].starts_with(b"set:{") {
            out.push_str("map:{");
            stack.push(AnyFrame::Set(out.len()));
            step = 5;
        } else if matches!(b, b'(' | b'[' | b'{') {
            out.push(b as char);
            stack.push(AnyFrame::Plain);
        } else if b == b',' && matches!(stack.last(), Some(AnyFrame::Set(_))) {
            if let Some(AnyFrame::Set(st)) = stack.last_mut() {
                let item = out[*st..].to_owned();
                out.push_str("=>");
                out.push_str(&item);
                out.push(',');
                *st = out.len();
            }
        } else if matches!(b, b')' | b']' | b'}') {
            match stack.pop() {
                Some(AnyFrame::Arr) => out.push(')'),
                Some(AnyFrame::Set(st)) => {
                    let item = out[st..].to_owned();
                    out.push_str("=>");
                    out.push_str(&item);
                    out.push('}');
                }
                _ => out.push(b as char),
            }
        } else {
            out.push(b as char);
        }
        i += step;
    }
    out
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
        assert!(verify_port_replay_outputs("1", "1", b"a", b"a", b"b", b"b").is_ok());
        assert!(verify_port_replay_outputs("1", "2", b"a", b"a", b"b", b"b").is_err());
        assert!(verify_port_replay_outputs("1", "1", b"a", b"x", b"b", b"b").is_err());
        assert!(verify_port_replay_outputs("1", "1", b"a", b"a", b"b", b"y").is_err());
        assert_eq!(decode_utf8_trimmed(b"ok\n".to_vec()).unwrap(), "ok");
        assert!(decode_utf8_trimmed(vec![0xFF]).is_err());
        assert!(exec_aot_stdout(Path::new("/nonexistent/zed_bin")).is_err());
        assert!(exec_aot_raw(Path::new("/bin/false")).is_err());
        let cfg = CompileConfig::default();
        let mut ok_u = compile_source("a.zed", "main() -> int = 1;\n", cfg).unwrap();
        assert!(eval_kernel_value(&mut ok_u).is_ok());
        for s in [
            "x = 1;\n",
            "main(x: int) -> int = x;\n",
            "main() -> bool = 1;\n",
        ] {
            assert!(eval_kernel_value(&mut compile_source("e.zed", s, cfg).unwrap()).is_err());
        }
        let obj = emit_aot_object(&ok_u, &BuildConfig::new("/tmp/unused_aot")).unwrap();
        let tmp = TempDirGuard::new("elf_check").unwrap();
        let bogus = tmp.dir.join("bogus.bin");
        fs::write(&bogus, b"not-an-elf").unwrap();
        assert!(verify_standalone_aot_hygiene(b"not-an-elf", &bogus, true).is_err());
        assert!(verify_standalone_aot_hygiene(&obj.bytes, &tmp.dir.join("missing"), true).is_err());
        assert!(verify_standalone_aot_hygiene(&obj.bytes, &bogus, true).is_err());
        assert!(TempDirGuard::new("bad\0tag").is_err());
    }
}
