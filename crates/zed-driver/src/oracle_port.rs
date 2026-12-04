//! Port-replay differential parity verification (`JIT + RecordingHost ->
//! ZEDRLOG2/ZEDRLOG3 -> JIT + ReplayHost == standalone AOT ELF`, verifying both
//! exact port `stdout`/`stderr` and exact AOT canonical return value).

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, LinkConfig, OptLevel, emit_module_object, link_executable,
};
use zed_intern::Interner;
use zed_rt::{MemoryPortHost, PortCaps, ReplayLog, RtPortHost};
use zed_zir::{ModuleRcPlan, ZirModule};

use crate::DriverError;
use crate::agent_elf::verify_standalone_aot_hygiene;
use crate::oracle::{TempDirGuard, assert_parity, decode_utf8_trimmed, exec_aot_raw};
use crate::pipeline::{RunConfig, replay_zir, run_zir_recorded};

/// Verified parity report for port execution, `ZEDRLOG2`/`ZEDRLOG3` replay
/// (decoding legacy `ZEDRLOG1` as well), and AOT output.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortReplayReport {
    /// Recorded binary replay log byte length.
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

/// Proves port-execution parity across `JIT + RecordingHost -> ZEDRLOG2/ZEDRLOG3 ->
/// JIT + ReplayHost == standalone AOT ELF` on a verified [`ZirModule`].
pub fn verify_port_replay_parity(
    tag: &str,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    caps: PortCaps,
) -> Result<PortReplayReport, DriverError> {
    let host = MemoryPortHost::new(caps.clone()).with_clock(1_000, 42_000, 500);
    verify_port_replay_with_host(tag, module, rc_plan, atoms, interner, caps, host)
}

/// Proves port-execution parity using a caller-supplied [`RtPortHost`] (such as
/// [`zed_rt::MockPortHost`]) recorded into `ZEDRLOG2`/`ZEDRLOG3` and verified
/// against both offline `ReplayHost` and a standalone AOT ELF executable.
pub fn verify_port_replay_with_host<H: RtPortHost + 'static>(
    tag: &str,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    caps: PortCaps,
    host: H,
) -> Result<PortReplayReport, DriverError> {
    let run_cfg = RunConfig {
        port_caps: caps.clone(),
        opt_level: OptLevel::Speed,
        ..RunConfig::default()
    };
    let (rec_out, log) = run_zir_recorded(module, rc_plan, atoms, interner, &run_cfg, host)?;

    let encoded = log.encode();
    let replay_out = replay_encoded_log(&encoded, module, rc_plan, atoms, interner, &run_cfg)?;

    let tmp = TempDirGuard::new(tag)?;
    let spec = PortAotSpec {
        module,
        rc_plan,
        atoms,
        interner,
        caps: caps.clone(),
    };
    let (aot, aot_size_bytes) =
        run_port_aot(&tmp, &spec, &tmp.safe_tag, AotOutputMode::Silent, true)?;
    verify_port_replay_outputs(
        &rec_out.canonical,
        &replay_out.run.canonical,
        &replay_out.stdout,
        &aot.stdout,
        &replay_out.stderr,
        &aot.stderr,
    )?;
    let print_name = format!("{}_print", tmp.safe_tag);
    let (aot_print, _) = run_port_aot(&tmp, &spec, &print_name, AotOutputMode::PrintResult, false)?;
    verify_print_mode_outputs(
        &aot_print.stdout,
        &aot_print.stderr,
        &replay_out.stdout,
        &replay_out.stderr,
        &rec_out.canonical,
        !caps.clock,
    )?;

    Ok(PortReplayReport {
        encoded_log_bytes: encoded.len(),
        events_verified: replay_out.events_verified,
        stdout: replay_out.stdout,
        stderr: replay_out.stderr,
        aot_size_bytes,
    })
}

pub(crate) fn replay_encoded_log(
    encoded: &[u8],
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    run_cfg: &RunConfig,
) -> Result<crate::pipeline::ReplayOutput, DriverError> {
    let decoded = ReplayLog::decode(encoded)?;
    replay_zir(module, rc_plan, atoms, interner, decoded, run_cfg)
}

pub(crate) fn verify_print_mode_outputs(
    actual_stdout: &[u8],
    actual_stderr: &[u8],
    expected_stdout: &[u8],
    expected_stderr: &[u8],
    expected_canon: &str,
    require_exact_return: bool,
) -> Result<(), DriverError> {
    assert_bytes_parity("port-stderr (print mode)", expected_stderr, actual_stderr)?;
    verify_print_stdout_tail(
        actual_stdout,
        expected_stdout,
        expected_canon,
        require_exact_return,
    )
}

pub(crate) struct PortAotSpec<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) rc_plan: &'a ModuleRcPlan,
    pub(crate) atoms: AtomTable,
    pub(crate) interner: &'a Interner,
    pub(crate) caps: PortCaps,
}

pub(crate) fn run_port_aot(
    tmp: &TempDirGuard,
    spec: &PortAotSpec<'_>,
    exe_name: &str,
    output_mode: AotOutputMode,
    check_hygiene: bool,
) -> Result<(std::process::Output, u64), DriverError> {
    let exe = tmp.dir.join(exe_name);
    let obj = emit_module_object(
        spec.module,
        spec.rc_plan,
        None,
        Some(spec.interner),
        &AotConfig {
            atoms: spec.atoms,
            port_caps: spec.caps.clone(),
            output_mode,
            ..AotConfig::default()
        },
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe))?;
    if check_hygiene {
        verify_standalone_aot_hygiene(&obj.bytes, &linked.path, true)?;
    }
    let out = exec_aot_raw(&linked.path)?;
    Ok((out, linked.size_bytes))
}

pub(crate) fn verify_print_stdout_tail(
    actual_stdout: &[u8],
    expected_stdout: &[u8],
    expected_canon: &str,
    require_exact_return: bool,
) -> Result<(), DriverError> {
    let Some(ret_tail) = actual_stdout.strip_prefix(expected_stdout) else {
        return Err(DriverError::OracleMismatch {
            stage: "AOT print-mode stdout prefix",
            expected: String::from_utf8_lossy(expected_stdout).into_owned(),
            actual: String::from_utf8_lossy(actual_stdout).into_owned(),
        });
    };
    let aot_ret = decode_utf8_trimmed(ret_tail.to_vec())?;
    if require_exact_return {
        assert_parity("AOT vs recorded return value", expected_canon, &aot_ret)
    } else {
        let exp_tag = expected_canon.split(':').next().unwrap_or("");
        let act_tag = aot_ret.split(':').next().unwrap_or("");
        assert_parity("AOT vs recorded return carrier", exp_tag, act_tag)
    }
}

pub(crate) fn verify_port_replay_outputs(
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
