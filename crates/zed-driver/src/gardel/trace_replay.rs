//! Canonical content-addressed JSONL trace recording (`zedc trace <FILE>`) and
//! deterministic `MockPortHost` replay verification (`zedc replay --check <TRACE> <FILE>`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_hash::{Domain, Hasher};
use zed_rt::replay::{ReplayMerkleChain, digest_hex};
use zed_rt::{MockPortHost, ReplayEvent, ReplayLog, RtPortHost};

use super::trace_replay_codec::describe_replay_event;
pub use super::trace_replay_codec::{decode_and_verify_trace_jsonl, encode_trace_jsonl};
use crate::DriverError;
use crate::agent_json::{JsonWriter, hash_source_hex};
use crate::oracle_cli::run_jit_with_cli_args;
use crate::pipeline::{CompiledUnit, RunConfig};
use crate::replay_host::DroppingRecorder;

/// One structured port-interaction event recorded in a canonical trace log.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceEventRecord {
    /// Zero-based sequential event index.
    pub seq: usize,
    /// Canonical capability port group (`Stdio`, `Clock`, `Random`, `Fs`, `Net`, ...).
    pub port: &'static str,
    /// Operation tag (`stdout.write`, `clock.now`, `fs.read`, ...).
    pub op: &'static str,
    /// Canonical deterministic operation summary.
    pub detail: String,
    /// 64-hex BLAKE3 chained step digest from `ReplayMerkleChain`.
    pub step_hash: String,
}

/// Complete canonical content-addressed execution trace artifact (`zedc.trace.v1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalTrace {
    /// Source unit BLAKE3 digest.
    pub source_hash: String,
    /// Optional monotonic clock anchor in nanoseconds.
    pub initial_monotonic_ns: Option<u64>,
    /// Surface-formatted return value of `main`.
    pub return_surface: String,
    /// Canonical typed return value string (`int:42`, ...).
    pub return_canonical: String,
    /// Captured `stdout` bytes.
    pub stdout: Vec<u8>,
    /// Captured `stderr` bytes.
    pub stderr: Vec<u8>,
    /// Live heap object count after execution (must be `0`).
    pub live_objects: u64,
    /// 64-hex `ZEDRLOG3` Merkle root digest over all port events.
    pub merkle_root: String,
    /// 64-hex sequential chain tip digest.
    pub chain_tip: String,
    /// Ordered port-interaction event records.
    pub events: Vec<TraceEventRecord>,
    /// Encoded binary `ZEDRLOG3` replay log bytes.
    pub replay_log_v3: Vec<u8>,
    /// Tamper-evident BLAKE3 commitment over the full canonical trace.
    pub trace_digest: String,
}

/// One structured divergence found by `zedc replay --check`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceDivergence {
    /// Divergence category (`return_value`, `stdout`, `stderr`, `live_objects`, `event_count`, `port_call`, `merkle_root`).
    pub kind: &'static str,
    /// Optional 0-based port event index where divergence occurred.
    pub seq: Option<usize>,
    /// Expected recorded value or digest.
    pub expected: String,
    /// Actual observed value or digest during replay.
    pub actual: String,
}

/// Structured replay verification report returned by [`replay_check_trace`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceCheckReport {
    /// `true` iff replay matched bit-for-bit with `live_objects == 0` and zero divergences.
    pub matched: bool,
    /// Number of recorded port events verified.
    pub events_verified: usize,
    /// Live heap object count observed during replay (required to be `0`).
    pub live_objects: u64,
    /// Recorded Merkle root digest.
    pub expected_merkle_root: String,
    /// Recomputed Merkle root digest from the replayed execution.
    pub actual_merkle_root: String,
    /// Recorded canonical return value.
    pub expected_return: String,
    /// Actual canonical return value from replay.
    pub actual_return: String,
    /// Ordered list of structured divergences (empty when `matched == true`).
    pub divergences: Vec<TraceDivergence>,
}

/// Executes `unit` on `host`, capturing a canonical content-addressed [`CanonicalTrace`]
/// (supporting both `main()` and `main(m: MainArgs)` entrypoints).
pub fn record_trace_unit<H: RtPortHost + 'static>(
    unit: &CompiledUnit,
    source_text: &str,
    config: &RunConfig,
    host: H,
) -> Result<CanonicalTrace, DriverError> {
    let (recorder, rx) = DroppingRecorder::new(host);
    let out = run_jit_with_cli_args(unit, config, &["zed"], Some(Box::new(recorder)))?;
    let Ok(log) = rx.recv() else {
        return Err(DriverError::Runtime(
            "failed to collect recorded trace".to_owned(),
        ));
    };
    build_canonical_trace(
        source_text,
        &out.run.surface,
        &out.run.canonical,
        out.run.live_objects,
        &log,
    )
}

/// Assembles a [`CanonicalTrace`] from execution outputs and a [`ReplayLog`].
pub fn build_canonical_trace(
    source_text: &str,
    return_surface: &str,
    return_canonical: &str,
    live_objects: u64,
    log: &ReplayLog,
) -> Result<CanonicalTrace, DriverError> {
    let chain = ReplayMerkleChain::build(log, None);
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let raw_events = log.events();
    let mut events = Vec::with_capacity(raw_events.len());
    for (seq, ev) in raw_events.iter().enumerate() {
        match ev {
            ReplayEvent::StdoutWrite { bytes } => stdout.extend_from_slice(bytes),
            ReplayEvent::StderrWrite { bytes } => stderr.extend_from_slice(bytes),
            _ => {}
        }
        let (port, op, detail) = describe_replay_event(ev);
        let step_hash = chain
            .entries
            .get(seq)
            .map_or_else(String::new, |e| digest_hex(&e.step_hash));
        events.push(TraceEventRecord {
            seq,
            port,
            op,
            detail,
            step_hash,
        });
    }
    let replay_log_v3 = log.encode_v3();
    let mut trace = CanonicalTrace {
        source_hash: hash_source_hex(source_text),
        initial_monotonic_ns: log.initial_monotonic_ns(),
        return_surface: return_surface.to_owned(),
        return_canonical: return_canonical.to_owned(),
        stdout,
        stderr,
        live_objects,
        merkle_root: digest_hex(&chain.merkle_root),
        chain_tip: digest_hex(&chain.chain_tip),
        events,
        replay_log_v3,
        trace_digest: String::new(),
    };
    trace.trace_digest = compute_trace_digest(&trace);
    Ok(trace)
}

/// Computes the canonical BLAKE3 commitment over all fields of `trace`.
#[must_use]
pub fn compute_trace_digest(trace: &CanonicalTrace) -> String {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zedc.trace.v1");
    h.write_str(&trace.source_hash);
    h.write_option(trace.initial_monotonic_ns.as_ref(), |h, &ns| {
        h.write_u64(ns)
    });
    h.write_str(&trace.return_surface);
    h.write_str(&trace.return_canonical);
    h.write_bytes(&trace.stdout);
    h.write_bytes(&trace.stderr);
    h.write_u64(trace.live_objects);
    h.write_str(&trace.merkle_root);
    h.write_str(&trace.chain_tip);
    h.write_bytes(&trace.replay_log_v3);
    h.write_u64(trace.events.len() as u64);
    for ev in &trace.events {
        h.write_u64(ev.seq as u64);
        h.write_str(ev.port);
        h.write_str(ev.op);
        h.write_str(&ev.detail);
        h.write_str(&ev.step_hash);
    }
    h.finish().to_hex()
}

fn push_div(
    divs: &mut Vec<TraceDivergence>,
    kind: &'static str,
    seq: Option<usize>,
    expected: String,
    actual: String,
) {
    divs.push(TraceDivergence {
        kind,
        seq,
        expected,
        actual,
    });
}

/// Replays `unit` against recorded port responses via [`MockPortHost`], checking
/// bit-identical return value, stdout/stderr, port call sequence, Merkle root,
/// and `live_objects == 0`.
pub fn replay_check_trace(
    unit: &CompiledUnit,
    source_text: &str,
    trace_jsonl: &str,
    config: &RunConfig,
) -> Result<TraceCheckReport, DriverError> {
    let (recorded, rec_log) = decode_and_verify_trace_jsonl(trace_jsonl)?;
    let mock = MockPortHost::from_replay_log(config.port_caps.clone(), &rec_log);
    let actual = record_trace_unit(unit, source_text, config, mock)?;
    let mut divs = Vec::new();
    if actual.live_objects != 0 {
        push_div(
            &mut divs,
            "live_objects",
            None,
            "0".to_owned(),
            actual.live_objects.to_string(),
        );
    }
    if actual.return_canonical != recorded.return_canonical {
        push_div(
            &mut divs,
            "return_value",
            None,
            recorded.return_canonical.clone(),
            actual.return_canonical.clone(),
        );
    }
    if actual.stdout != recorded.stdout {
        push_div(
            &mut divs,
            "stdout",
            None,
            String::from_utf8_lossy(&recorded.stdout).into_owned(),
            String::from_utf8_lossy(&actual.stdout).into_owned(),
        );
    }
    if actual.stderr != recorded.stderr {
        push_div(
            &mut divs,
            "stderr",
            None,
            String::from_utf8_lossy(&recorded.stderr).into_owned(),
            String::from_utf8_lossy(&actual.stderr).into_owned(),
        );
    }
    let common = compare_trace_events(&recorded.events, &actual.events, &mut divs);
    if actual.merkle_root != recorded.merkle_root {
        push_div(
            &mut divs,
            "merkle_root",
            None,
            recorded.merkle_root.clone(),
            actual.merkle_root.clone(),
        );
    }
    Ok(TraceCheckReport {
        matched: divs.is_empty(),
        events_verified: common,
        live_objects: actual.live_objects,
        expected_merkle_root: recorded.merkle_root,
        actual_merkle_root: actual.merkle_root,
        expected_return: recorded.return_canonical,
        actual_return: actual.return_canonical,
        divergences: divs,
    })
}

fn compare_trace_events(
    recorded: &[TraceEventRecord],
    actual: &[TraceEventRecord],
    divs: &mut Vec<TraceDivergence>,
) -> usize {
    let common = recorded.len().min(actual.len());
    for i in 0..common {
        let (re, ae) = (&recorded[i], &actual[i]);
        if (re.port, re.op, &re.detail) != (ae.port, ae.op, &ae.detail) {
            push_div(
                divs,
                "port_call",
                Some(i),
                format!("{}:{}({})", re.port, re.op, re.detail),
                format!("{}:{}({})", ae.port, ae.op, ae.detail),
            );
        }
    }
    if recorded.len() != actual.len() {
        push_div(
            divs,
            "event_count",
            Some(common),
            recorded.len().to_string(),
            actual.len().to_string(),
        );
    }
    common
}

/// Renders a [`TraceCheckReport`] in deterministic RFC 8259 JSON (`zedc.replay_check.v1`).
#[must_use]
pub fn render_trace_check_json(rep: &TraceCheckReport) -> String {
    let mut w = JsonWriter::with_capacity(384 + rep.divergences.len() * 128);
    w.begin_obj();
    w.field_str("schema", "zedc.replay_check.v1");
    w.field_bool("matched", rep.matched);
    w.field_usize("events_verified", rep.events_verified);
    w.field_u64("live_objects", rep.live_objects);
    w.field_str("expected_merkle_root", &rep.expected_merkle_root);
    w.field_str("actual_merkle_root", &rep.actual_merkle_root);
    w.field_str("expected_return", &rep.expected_return);
    w.field_str("actual_return", &rep.actual_return);
    w.begin_field_arr("divergences");
    for d in &rep.divergences {
        w.begin_obj();
        w.field_str("kind", d.kind);
        if let Some(s) = d.seq {
            w.field_usize("seq", s);
        }
        w.field_str("expected", &d.expected);
        w.field_str("actual", &d.actual);
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

/// Renders a [`TraceCheckReport`] in concise plain text.
#[must_use]
pub fn render_trace_check_plain(rep: &TraceCheckReport) -> String {
    let status = if rep.matched { "MATCHED" } else { "DIVERGED" };
    let mut out = format!(
        "replay check: {status} ({} events verified, live_objects={}, merkle={})",
        rep.events_verified, rep.live_objects, rep.actual_merkle_root
    );
    for d in &rep.divergences {
        let at = d.seq.map_or_else(String::new, |s| format!(" @event#{s}"));
        let _ = write!(
            out,
            "\n  DIVERGENCE [{}{at}]: expected `{}`, actual `{}`",
            d.kind, d.expected, d.actual
        );
    }
    out
}
