//! CLI `MainArgs` execution and 4-way stdio differential oracle
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == standalone AOT ELF`)
//! for `main(m: MainArgs)` programs (`R9-05/aot-cli-stdio`, `design/03-06 §6.4`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
#[cfg(unix)]
use std::os::unix::process::CommandExt as _;
use std::process::Command;

use zed_codegen::{AotOutputMode, JitConfig};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{MainLimits, OwnedWord, PortCaps, RtContext, RtPortHost, StdPortHost};
use zed_syntax::SyntaxMode;

use crate::kernel_port_bridge::KernelRtPortBridge;
use crate::replay_host::CapturingPortHost;

use crate::oracle::fuel_bridge::{compile_jit_for_unit, emit_aot_for_unit};
use crate::oracle::{MAX_STANDALONE_AOT_BYTES, OracleConfig, TempDirGuard, assert_parity};
use crate::pipeline::{
    BuildConfig, CompileConfig, CompiledUnit, RunConfig, RunOutput, compile_source_with_mode,
    link_aot_object,
};
use crate::value_codec::{format_word_canonical, format_word_surface};
use crate::{DriverError, check_zero_leaks, io_err, rt_err};

/// Execution output from running a compiled unit with CLI arguments (`main(m: MainArgs)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CliRunOutput {
    /// Standard JIT execution result (`canonical`, `surface`, `opt_stats`, `live_objects == 0`).
    pub run: RunOutput,
    /// Process-equivalent exit status (`0` on `Unit`, `n` on `Int(n)`, `1` on failure atom).
    pub exit_code: i32,
    /// `true` when `main` accepted 1 `MainArgs` parameter.
    pub cli_entry: bool,
    /// `true` when CLI return printing should be suppressed (`Unit`, `Int`, or failure atom).
    pub suppress_return_print: bool,
}

/// Verified 4-way CLI/stdio parity report (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CliOracleReport {
    /// Raw UTF-8 `stdout` written by `zed-kernel`.
    pub kernel_stdout: Vec<u8>,
    /// Raw UTF-8 `stdout` written by Pre-PE Cranelift JIT.
    pub jit_pre_pe_stdout: Vec<u8>,
    /// Raw UTF-8 `stdout` written by Post-PE Cranelift JIT.
    pub jit_post_pe_stdout: Vec<u8>,
    /// Raw UTF-8 `stdout` written by the spawned standalone AOT ELF executable.
    pub aot_stdout: Vec<u8>,
    /// Raw UTF-8 `stderr` written by `zed-kernel`.
    pub kernel_stderr: Vec<u8>,
    /// Raw UTF-8 `stderr` written by Pre-PE Cranelift JIT.
    pub jit_pre_pe_stderr: Vec<u8>,
    /// Raw UTF-8 `stderr` written by Post-PE Cranelift JIT.
    pub jit_post_pe_stderr: Vec<u8>,
    /// Raw UTF-8 `stderr` written by the spawned standalone AOT ELF executable.
    pub aot_stderr: Vec<u8>,
    /// Agreed process exit code across all 4 tiers.
    pub exit_code: i32,
    /// Linked stripped AOT executable byte size on disk (`< 1 MB`).
    pub aot_size_bytes: u64,
    /// Maximum per-node checker execution count (`<= 1`).
    pub max_check_executions: u32,
}

fn entry_meta(module: &zed_zir::ZirModule) -> Option<(zed_intern::SymId, usize)> {
    let fid = module.entry?;
    let fdef = module.funcs.get(fid)?;
    let reg = module.regions.get(fdef.body)?;
    Some((fdef.name, reg.params.len()))
}

/// Returns the parameter count of `unit`'s `entry` function (`0` for `main()`,
/// `1` for `main(m: MainArgs)`), or `None` when no compiled entry exists.
#[must_use]
pub fn entry_arity(unit: &CompiledUnit, use_residual: bool) -> Option<usize> {
    let (module, _) = select_unit_zir(unit, use_residual).ok()?;
    entry_meta(module).map(|(_, arity)| arity)
}

fn select_unit_zir(
    unit: &CompiledUnit,
    use_residual: bool,
) -> Result<(&zed_zir::ZirModule, &zed_zir::ModuleRcPlan), DriverError> {
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(crate::DiagFormat::Plain),
        });
    }
    if use_residual {
        let res = unit.residual().ok_or(DriverError::MissingEntry)?;
        Ok((&res.residual_module, &res.residual_rc_plan))
    } else {
        let elab = unit.elaborated().ok_or(DriverError::MissingEntry)?;
        Ok((&elab.module, &elab.rc_plan))
    }
}

/// Constructs a `zed-kernel` [`Value::Record`] matching prelude `MainArgs`
/// populated with `cli_args` (`args[0]` = argv0, `args[1..]` = user args).
#[must_use]
pub fn build_kernel_main_args(interner: &mut Interner, cli_args: &[&str]) -> Value {
    let args_vec: Vec<Value> = cli_args.iter().map(|&s| Value::Str(s.to_owned())).collect();
    let mut fields = BTreeMap::new();
    fields.insert(interner.intern("args"), Value::Tuple(args_vec));
    fields.insert(interner.intern("env"), Value::Family(BTreeMap::new()));
    fields.insert(interner.intern("stderr"), Value::Tuple(Vec::new()));
    fields.insert(interner.intern("stdin"), Value::Tuple(Vec::new()));
    fields.insert(interner.intern("stdout"), Value::Tuple(Vec::new()));
    Value::Record(fields)
}

/// Safely allocates a live `MainArgs` structural record [`OwnedWord`] on `rt.heap`
/// populated with `cli_args` (`#![forbid(unsafe_code)]`, zero leaks on error).
pub fn alloc_jit_main_args(
    rt: &mut RtContext,
    interner: &Interner,
    cli_args: &[&str],
) -> Result<OwnedWord, DriverError> {
    let mut str_words = Vec::with_capacity(cli_args.len());
    for &arg in cli_args {
        match rt.heap.alloc_rope_str_owned(arg) {
            Ok(w) => str_words.push(w),
            Err(err) => {
                release_owned_vec(rt, str_words);
                return Err(rt_err(err));
            }
        }
    }
    let str_refs: Vec<&OwnedWord> = str_words.iter().collect();
    let args_arr = rt.heap.alloc_pvec_owned(&str_refs);
    release_owned_vec(rt, str_words);
    let args_arr = args_arr.map_err(rt_err)?;

    let mut owned_fields: Vec<(u32, OwnedWord)> = Vec::with_capacity(5);
    if let Some(s) = interner.get("args") {
        owned_fields.push((s.0, args_arr));
    } else {
        let _ = rt.heap.release(args_arr);
    }
    if let Some(s) = interner.get("env") {
        match rt.heap.alloc_pmap_owned(&[]) {
            Ok(w) => owned_fields.push((s.0, w)),
            Err(err) => {
                release_field_vec(rt, owned_fields);
                return Err(rt_err(err));
            }
        }
    }
    for name in ["stderr", "stdin", "stdout"] {
        if let Some(s) = interner.get(name) {
            match rt.heap.alloc_pvec_owned(&[]) {
                Ok(w) => owned_fields.push((s.0, w)),
                Err(err) => {
                    release_field_vec(rt, owned_fields);
                    return Err(rt_err(err));
                }
            }
        }
    }
    owned_fields.sort_by_key(|&(id, _)| id);
    let refs: Vec<(u32, &OwnedWord)> = owned_fields.iter().map(|(id, w)| (*id, w)).collect();
    let rec = rt.heap.alloc_record_owned(&refs);
    release_field_vec(rt, owned_fields);
    rec.map_err(rt_err)
}

fn release_owned_vec(rt: &mut RtContext, words: Vec<OwnedWord>) {
    for w in words {
        let _ = rt.heap.release(w);
    }
}

fn release_field_vec(rt: &mut RtContext, fields: Vec<(u32, OwnedWord)>) {
    for (_, w) in fields {
        let _ = rt.heap.release(w);
    }
}

/// Compiles and executes `unit` via Cranelift JIT, passing `MainArgs` constructed
/// from `cli_args` when `main` takes 1 parameter (or 0-arg `main()` otherwise).
pub fn run_jit_with_cli_args(
    unit: &CompiledUnit,
    config: &RunConfig,
    cli_args: &[&str],
    host: Option<Box<dyn RtPortHost>>,
) -> Result<CliRunOutput, DriverError> {
    let (module, rc_plan) = select_unit_zir(unit, config.use_residual)?;
    let (entry_name, arity) = entry_meta(module).ok_or(DriverError::MissingEntry)?;
    let jit = compile_jit_for_unit(
        Some(unit),
        module,
        rc_plan,
        JitConfig {
            opt_level: config.opt_level,
            enable_proof_opts: config.enable_proof_opts,
            atoms: unit.atoms,
        },
        (config.use_residual, &config.target),
    )?;
    let eff_limits = MainLimits {
        max_stack_depth: Some(
            config
                .main_limits
                .max_stack_depth
                .unwrap_or(config.stack_limit),
        ),
        ..config.main_limits
    };
    let mut rt = RtContext::with_main_limits(eff_limits);
    rt.set_ports(host.unwrap_or_else(|| Box::new(StdPortHost::new(config.port_caps.clone()))));
    let cli_entry = arity == 1;
    let word = if cli_entry {
        let main_args = alloc_jit_main_args(&mut rt, &unit.interner, cli_args)?;
        let res = jit.call_by_name_owned(entry_name, &mut rt, &[&main_args]);
        let _ = rt.heap.release(main_args);
        res?
    } else {
        jit.call_entry_owned(&mut rt)?
    };
    let wref = word.as_ref(&rt.heap).map_err(rt_err)?;
    let canonical = format_word_canonical(&rt, wref);
    let surface = format_word_surface(&rt, wref, &unit.interner);
    let (exit_code, suppress_return_print) = classify_cli_exit(&rt, wref, cli_entry);
    let _ = rt.heap.release(word);
    let live_objects = check_zero_leaks(&rt)?;
    Ok(CliRunOutput {
        run: RunOutput {
            canonical,
            surface,
            opt_stats: jit.opt_stats(),
            live_objects,
        },
        exit_code,
        cli_entry,
        suppress_return_print,
    })
}

fn classify_cli_exit(rt: &RtContext, wref: zed_rt::WordRef<'_>, cli_entry: bool) -> (i32, bool) {
    if !cli_entry {
        return (0, false);
    }
    if wref.is_unit() {
        (0, true)
    } else if let Some(n) = wref.as_int() {
        (n as i32, true)
    } else if zed_codegen::rt_owned::user_atom_id_of_ref(rt, wref).is_some() {
        (1, true)
    } else {
        (0, false)
    }
}

fn eval_kernel_cli(
    unit: &mut CompiledUnit,
    cli_args: &[&str],
    config: &OracleConfig,
) -> Result<(Vec<u8>, Vec<u8>, i32), DriverError> {
    let main_sym = unit.interner.get("main").ok_or(DriverError::MissingEntry)?;
    let main_args = build_kernel_main_args(&mut unit.interner, cli_args);
    let caps = stdio_caps(&config.port_caps);
    let mut ports =
        KernelRtPortBridge::new(caps, config.main_limits, unit.atoms, &mut unit.interner);
    let elab = unit
        .staged
        .elaborated
        .as_ref()
        .ok_or(DriverError::MissingEntry)?;
    let val =
        elab.kernel
            .eval_call_with_ports(main_sym, &[main_args], &mut ports, &mut unit.interner)?;
    let stdout_sym = unit.interner.intern("stdout");
    let stderr_sym = unit.interner.intern("stderr");
    let k_stdout = ports.collect_output_bytes(stdout_sym);
    let k_stderr = ports.collect_output_bytes(stderr_sym);
    let code = match val {
        Value::Unit => 0,
        Value::Int(ref n) => n.to_i64().unwrap_or(0) as i32,
        Value::Atom { .. } => 1,
        _ => 0,
    };
    Ok((k_stdout, k_stderr, code))
}

fn run_jit_captured(
    unit: &CompiledUnit,
    cli_args: &[&str],
    config: &OracleConfig,
    use_residual: bool,
) -> Result<(Vec<u8>, Vec<u8>, i32), DriverError> {
    let caps = stdio_caps(&config.port_caps);
    let (host, rx) = CapturingPortHost::new(caps.clone());
    let run_cfg = RunConfig {
        stack_limit: config.stack_limit,
        port_caps: caps,
        main_limits: config.main_limits,
        opt_level: config.opt_level,
        enable_proof_opts: config.enable_proof_opts,
        use_residual,
        target: config.target,
    };
    let out = run_jit_with_cli_args(unit, &run_cfg, cli_args, Some(Box::new(host)))?;
    let (stdout, stderr) = rx.recv().unwrap_or_default();
    Ok((stdout, stderr, out.exit_code))
}

fn stdio_caps(base: &PortCaps) -> PortCaps {
    PortCaps {
        stdout: true,
        stderr: true,
        ..base.clone()
    }
}

/// Runs the 4-way CLI/stdio differential oracle (`zed-kernel == Pre-PE JIT ==
/// Post-PE JIT == standalone stripped `< 1 MB` AOT ELF`) for `main(m: MainArgs)`.
pub fn verify_cli_differential_with_mode(
    tag: &str,
    source: &str,
    cli_args: &[&str],
    config: &OracleConfig,
    mode: SyntaxMode,
) -> Result<CliOracleReport, DriverError> {
    let mut unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        source,
        CompileConfig::at(config.middle_end),
        mode,
    )?;
    verify_unit_cli_differential(tag, &mut unit, cli_args, config)
}

/// Runs the 4-way CLI/stdio differential oracle (`zed-kernel == Pre-PE JIT ==
/// Post-PE JIT == standalone stripped `< 1 MB` AOT ELF`) over a pre-compiled
/// [`CompiledUnit`] for `main(m: MainArgs)`.
pub fn verify_unit_cli_differential(
    tag: &str,
    unit: &mut CompiledUnit,
    cli_args: &[&str],
    config: &OracleConfig,
) -> Result<CliOracleReport, DriverError> {
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(crate::DiagFormat::Plain),
        });
    }
    let max_check = unit.metrics().max_check_executions;
    let (k_out, k_err, k_code) = eval_kernel_cli(unit, cli_args, config)?;
    let (pre_out, pre_err, pre_code) = run_jit_captured(unit, cli_args, config, false)?;
    let (post_out, post_err, post_code) = run_jit_captured(unit, cli_args, config, true)?;

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.dir.join(format!("{}_cli_aot", tmp.safe_tag));
    let caps = stdio_caps(&config.port_caps);
    let mut bcfg = BuildConfig::new(exe_path.clone());
    bcfg.strip = config.strip_aot;
    bcfg.emit_dwarf = !config.strip_aot;
    bcfg.opt_level = config.opt_level;
    bcfg.enable_proof_opts = config.enable_proof_opts;
    bcfg.stack_limit = config.stack_limit;
    bcfg.port_caps = caps;
    bcfg.main_limits = config.main_limits;
    bcfg.output_mode = AotOutputMode::PrintResult;
    bcfg.target = config.target;
    let (res_mod, res_rc) = select_unit_zir(unit, true)?;
    let obj = emit_aot_for_unit(unit, res_mod, res_rc, &bcfg)?;
    let linked = link_aot_object(&obj, &bcfg)?;
    check_aot_budget(
        config.strip_aot,
        linked.binary.size_bytes,
        MAX_STANDALONE_AOT_BYTES,
    )?;
    let mut cmd = Command::new(&exe_path);
    #[cfg(unix)]
    if let Some(&arg0) = cli_args.first() {
        cmd.arg0(arg0);
    }
    if cli_args.len() > 1 {
        cmd.args(&cli_args[1..]);
    }
    let aot_exec = cmd.output().map_err(io_err)?;
    let Some(aot_code) = aot_exec.status.code() else {
        return Err(DriverError::Runtime(format!(
            "AOT executable terminated by signal (status: {})",
            aot_exec.status
        )));
    };
    assert_cli_four_way_parity(
        (&k_out, &pre_out, &post_out, &aot_exec.stdout),
        (&k_err, &pre_err, &post_err, &aot_exec.stderr),
        (k_code, pre_code, post_code, aot_code),
    )?;

    Ok(CliOracleReport {
        kernel_stdout: k_out,
        jit_pre_pe_stdout: pre_out,
        jit_post_pe_stdout: post_out,
        aot_stdout: aot_exec.stdout,
        kernel_stderr: k_err,
        jit_pre_pe_stderr: pre_err,
        jit_post_pe_stderr: post_err,
        aot_stderr: aot_exec.stderr,
        exit_code: aot_code & 0xff,
        aot_size_bytes: linked.binary.size_bytes,
        max_check_executions: max_check,
    })
}

fn assert_bytes_parity(stage: &str, left: &[u8], right: &[u8]) -> Result<(), DriverError> {
    if left != right {
        return Err(DriverError::Runtime(format!(
            "CLI differential parity mismatch ({stage}): {left:?} != {right:?}"
        )));
    }
    Ok(())
}

fn assert_cli_four_way_parity(
    outs: (&[u8], &[u8], &[u8], &[u8]),
    errs: (&[u8], &[u8], &[u8], &[u8]),
    codes: (i32, i32, i32, i32),
) -> Result<(), DriverError> {
    let n = |c: i32| (c & 0xff).to_string();
    assert_bytes_parity("kernel vs Pre-PE JIT stdout", outs.0, outs.1)?;
    assert_bytes_parity("Pre-PE vs Post-PE JIT stdout", outs.1, outs.2)?;
    assert_bytes_parity("Post-PE JIT vs AOT stdout", outs.2, outs.3)?;
    assert_bytes_parity("kernel vs Pre-PE JIT stderr", errs.0, errs.1)?;
    assert_bytes_parity("Pre-PE vs Post-PE JIT stderr", errs.1, errs.2)?;
    assert_bytes_parity("Post-PE JIT vs AOT stderr", errs.2, errs.3)?;
    assert_parity("kernel vs Pre-PE JIT exit_code", &n(codes.0), &n(codes.1))?;
    assert_parity("Pre-PE vs Post-PE JIT exit_code", &n(codes.1), &n(codes.2))?;
    assert_parity("Post-PE JIT vs AOT exit_code", &n(codes.2), &n(codes.3))?;
    Ok(())
}

fn check_aot_budget(strip_aot: bool, size_bytes: u64, max_bytes: u64) -> Result<(), DriverError> {
    if strip_aot && size_bytes >= max_bytes {
        return Err(DriverError::Runtime(format!(
            "stripped AOT executable exceeded {max_bytes} bytes ({size_bytes})"
        )));
    }
    Ok(())
}

#[cfg(test)]
#[path = "oracle_cli_tests.rs"]
mod tests;

#[cfg(test)]
#[test]
fn assert_cli_four_way_parity_reports_all_mismatches() {
    let (z, a, b) = (b"".as_slice(), b"a".as_slice(), b"b".as_slice());
    assert!(assert_cli_four_way_parity((a, b, b, b), (z, z, z, z), (0, 0, 0, 0)).is_err());
    assert!(assert_cli_four_way_parity((a, a, b, b), (z, z, z, z), (0, 0, 0, 0)).is_err());
    assert!(assert_cli_four_way_parity((z, z, z, z), (a, z, z, z), (0, 0, 0, 0)).is_err());
    assert!(assert_cli_four_way_parity((z, z, z, z), (z, a, z, z), (0, 0, 0, 0)).is_err());
    assert!(assert_cli_four_way_parity((z, z, z, z), (z, z, z, a), (0, 0, 0, 0)).is_err());
    assert!(assert_cli_four_way_parity((z, z, z, z), (z, z, z, z), (1, 0, 0, 0)).is_err());
    assert!(assert_cli_four_way_parity((z, z, z, z), (z, z, z, z), (0, 1, 0, 0)).is_err());
    assert!(assert_cli_four_way_parity((z, z, z, z), (z, z, z, z), (0, 0, 0, 1)).is_err());
}
