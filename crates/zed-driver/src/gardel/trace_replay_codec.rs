//! Canonical JSONL trace codec, fail-closed Merkle verification, event
//! description, and zero-dependency flat JSON object parsing for `trace_replay`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt::Write as _;

use zed_rt::replay::{ReplayMerkleChain, digest_hex, verify_replay_merkle_chain};
use zed_rt::{ReplayEvent, ReplayLog};

use super::trace_replay::{CanonicalTrace, TraceEventRecord, compute_trace_digest};
use crate::DriverError;
use crate::agent_json::JsonWriter;

/// Encodes `trace` into canonical line-delimited JSONL (`header`, `N` `event` lines, `footer`).
#[must_use]
pub fn encode_trace_jsonl(trace: &CanonicalTrace) -> String {
    let mut out = String::with_capacity(512 + trace.events.len() * 160);
    let mut hdr = JsonWriter::with_capacity(512);
    hdr.begin_obj();
    hdr.field_str("kind", "header");
    hdr.field_str("schema", "zedc.trace.v1");
    hdr.field_str("source_hash", &trace.source_hash);
    if let Some(ns) = trace.initial_monotonic_ns {
        hdr.field_u64("initial_monotonic_ns", ns);
    }
    hdr.field_usize("event_count", trace.events.len());
    hdr.field_str("return_surface", &trace.return_surface);
    hdr.field_str("return_canonical", &trace.return_canonical);
    hdr.field_str("stdout_hex", &bytes_to_hex(&trace.stdout));
    hdr.field_str("stderr_hex", &bytes_to_hex(&trace.stderr));
    hdr.field_u64("live_objects", trace.live_objects);
    hdr.field_str("merkle_root", &trace.merkle_root);
    hdr.field_str("chain_tip", &trace.chain_tip);
    hdr.field_str("replay_log_v3_hex", &bytes_to_hex(&trace.replay_log_v3));
    hdr.end_obj();
    out.push_str(&hdr.finish());
    out.push('\n');

    for ev in &trace.events {
        let mut ew = JsonWriter::with_capacity(192);
        ew.begin_obj();
        ew.field_str("kind", "event");
        ew.field_usize("seq", ev.seq);
        ew.field_str("port", ev.port);
        ew.field_str("op", ev.op);
        ew.field_str("detail", &ev.detail);
        ew.field_str("step_hash", &ev.step_hash);
        ew.end_obj();
        out.push_str(&ew.finish());
        out.push('\n');
    }

    let mut ftr = JsonWriter::with_capacity(224);
    ftr.begin_obj();
    ftr.field_str("kind", "footer");
    ftr.field_usize("event_count", trace.events.len());
    ftr.field_str("merkle_root", &trace.merkle_root);
    ftr.field_str("trace_digest", &trace.trace_digest);
    ftr.end_obj();
    out.push_str(&ftr.finish());
    out.push('\n');
    out
}

/// Decodes and cryptographically verifies a canonical JSONL trace string fail-closed.
pub fn decode_and_verify_trace_jsonl(
    jsonl: &str,
) -> Result<(CanonicalTrace, ReplayLog), DriverError> {
    let lines: Vec<&str> = jsonl.lines().filter(|l| !l.trim().is_empty()).collect();
    if lines.len() < 2 {
        return Err(DriverError::Runtime(
            "truncated JSONL trace: missing header/footer".to_owned(),
        ));
    }
    let hdr = parse_flat_json_obj(lines[0], "header")?;
    let ftr = parse_flat_json_obj(lines[lines.len() - 1], "footer")?;
    if hdr.get("kind").map(String::as_str) != Some("header")
        || hdr.get("schema").map(String::as_str) != Some("zedc.trace.v1")
        || ftr.get("kind").map(String::as_str) != Some("footer")
    {
        return Err(DriverError::Runtime(
            "invalid JSONL trace header, schema, or footer".to_owned(),
        ));
    }
    let replay_bytes = hex_to_bytes(hdr.get("replay_log_v3_hex").map_or("", String::as_str))
        .ok_or_else(|| {
            DriverError::Runtime("corrupt replay_log_v3_hex in trace header".to_owned())
        })?;
    let log = ReplayLog::decode(&replay_bytes)
        .map_err(|e| DriverError::Runtime(format!("corrupt ZEDRLOG3 payload in trace: {e}")))?;
    let chain = ReplayMerkleChain::build(&log, None);
    if let Err(e) = verify_replay_merkle_chain(&log, &chain, None) {
        return Err(DriverError::Runtime(format!(
            "Merkle verification failed: {e}"
        )));
    }
    let computed_root = digest_hex(&chain.merkle_root);
    let hdr_root = hdr.get("merkle_root").map_or("", String::as_str);
    let ftr_root = ftr.get("merkle_root").map_or("", String::as_str);
    if hdr_root != computed_root || ftr_root != computed_root {
        return Err(DriverError::Runtime(format!(
            "trace Merkle root tampered: header={hdr_root}, footer={ftr_root}, computed={computed_root}"
        )));
    }
    let (initial_monotonic_ns, live_objects) = verify_trace_counts_and_meta(
        &hdr,
        &ftr,
        lines.len().saturating_sub(2),
        log.events().len(),
    )?;
    let events = verify_event_lines(&lines[1..lines.len() - 1], &log, &chain)?;
    let stdout = hex_to_bytes(hdr.get("stdout_hex").map_or("", String::as_str))
        .ok_or_else(|| DriverError::Runtime("corrupt stdout_hex".to_owned()))?;
    let stderr = hex_to_bytes(hdr.get("stderr_hex").map_or("", String::as_str))
        .ok_or_else(|| DriverError::Runtime("corrupt stderr_hex".to_owned()))?;
    let chain_tip =
        verify_header_matches_log(&hdr, &log, &chain, &stdout, &stderr, initial_monotonic_ns)?;
    let trace = CanonicalTrace {
        source_hash: hdr.get("source_hash").cloned().unwrap_or_default(),
        initial_monotonic_ns,
        return_surface: hdr.get("return_surface").cloned().unwrap_or_default(),
        return_canonical: hdr.get("return_canonical").cloned().unwrap_or_default(),
        stdout,
        stderr,
        live_objects,
        merkle_root: computed_root,
        chain_tip,
        events,
        replay_log_v3: replay_bytes,
        trace_digest: ftr.get("trace_digest").cloned().unwrap_or_default(),
    };
    let recomputed = compute_trace_digest(&trace);
    if trace.trace_digest != recomputed {
        return Err(DriverError::Runtime(format!(
            "trace footer digest mismatch (tampered trace): expected {recomputed}, found {}",
            trace.trace_digest
        )));
    }
    Ok((trace, log))
}

fn verify_header_matches_log(
    hdr: &BTreeMap<String, String>,
    log: &ReplayLog,
    chain: &ReplayMerkleChain,
    stdout: &[u8],
    stderr: &[u8],
    initial_monotonic_ns: Option<u64>,
) -> Result<String, DriverError> {
    let computed_tip = digest_hex(&chain.chain_tip);
    let hdr_tip = hdr.get("chain_tip").map_or("", String::as_str);
    if hdr_tip != computed_tip {
        return Err(DriverError::Runtime(format!(
            "trace chain_tip tampered: header={hdr_tip}, computed={computed_tip}"
        )));
    }
    if initial_monotonic_ns != log.initial_monotonic_ns() {
        return Err(DriverError::Runtime(format!(
            "trace initial_monotonic_ns tampered: header={initial_monotonic_ns:?}, log={:?}",
            log.initial_monotonic_ns()
        )));
    }
    let (mut exp_out, mut exp_err) = (Vec::new(), Vec::new());
    for ev in log.events() {
        match ev {
            ReplayEvent::StdoutWrite { bytes } => exp_out.extend_from_slice(bytes),
            ReplayEvent::StderrWrite { bytes } => exp_err.extend_from_slice(bytes),
            _ => {}
        }
    }
    if stdout != exp_out.as_slice() || stderr != exp_err.as_slice() {
        return Err(DriverError::Runtime(
            "trace stdout/stderr bytes disagree with ZEDRLOG3 payload".to_owned(),
        ));
    }
    Ok(computed_tip)
}

fn verify_trace_counts_and_meta(
    hdr: &BTreeMap<String, String>,
    ftr: &BTreeMap<String, String>,
    declared: usize,
    log_events: usize,
) -> Result<(Option<u64>, u64), DriverError> {
    if declared != log_events {
        return Err(DriverError::Runtime(format!(
            "trace event line count ({declared}) disagrees with ZEDRLOG3 ({log_events})"
        )));
    }
    let hdr_ec = hdr
        .get("event_count")
        .and_then(|s| s.parse::<usize>().ok())
        .ok_or_else(|| DriverError::Runtime("corrupt header event_count".to_owned()))?;
    let ftr_ec = ftr
        .get("event_count")
        .and_then(|s| s.parse::<usize>().ok())
        .ok_or_else(|| DriverError::Runtime("corrupt footer event_count".to_owned()))?;
    if hdr_ec != declared || ftr_ec != declared {
        return Err(DriverError::Runtime(format!(
            "trace event_count mismatch: header={hdr_ec}, footer={ftr_ec}, actual={declared}"
        )));
    }
    let initial_monotonic_ns = match hdr.get("initial_monotonic_ns") {
        None => None,
        Some(raw) => Some(
            raw.parse::<u64>()
                .map_err(|_| DriverError::Runtime("corrupt initial_monotonic_ns".to_owned()))?,
        ),
    };
    let live_objects = hdr
        .get("live_objects")
        .and_then(|s| s.parse::<u64>().ok())
        .ok_or_else(|| DriverError::Runtime("corrupt live_objects".to_owned()))?;
    Ok((initial_monotonic_ns, live_objects))
}

fn verify_event_lines(
    lines: &[&str],
    log: &ReplayLog,
    chain: &ReplayMerkleChain,
) -> Result<Vec<TraceEventRecord>, DriverError> {
    let mut events = Vec::with_capacity(lines.len());
    for (idx, line) in lines.iter().enumerate() {
        let ev = parse_flat_json_obj(line, "event")?;
        if ev.get("kind").map(String::as_str) != Some("event") {
            return Err(DriverError::Runtime(format!(
                "trace event #{idx} has invalid kind"
            )));
        }
        if ev.get("seq").and_then(|s| s.parse::<usize>().ok()) != Some(idx) {
            return Err(DriverError::Runtime(format!(
                "trace event #{idx} seq mismatch"
            )));
        }
        let step_hash = ev.get("step_hash").cloned().unwrap_or_default();
        let want = chain
            .entries
            .get(idx)
            .map_or_else(String::new, |e| digest_hex(&e.step_hash));
        if step_hash != want {
            return Err(DriverError::Runtime(format!(
                "trace event #{idx} step_hash tampered: expected {want}, found {step_hash}"
            )));
        }
        let (port, op, expected_detail) = describe_replay_event(&log.events()[idx]);
        if ev.get("port").map(String::as_str) != Some(port)
            || ev.get("op").map(String::as_str) != Some(op)
        {
            return Err(DriverError::Runtime(format!(
                "trace event #{idx} port/op mismatch"
            )));
        }
        let detail = ev.get("detail").cloned().unwrap_or_default();
        if detail != expected_detail {
            return Err(DriverError::Runtime(format!(
                "trace event #{idx} detail tampered: expected {expected_detail}, found {detail}"
            )));
        }
        events.push(TraceEventRecord {
            seq: idx,
            port,
            op,
            detail,
            step_hash,
        });
    }
    Ok(events)
}

pub(super) fn describe_replay_event(ev: &ReplayEvent) -> (&'static str, &'static str, String) {
    match ev {
        ReplayEvent::StdinRead { line } => {
            ("Stdio", "stdin.read", line.clone().unwrap_or_default())
        }
        ReplayEvent::StdoutWrite { bytes } => ("Stdio", "stdout.write", bytes_to_hex(bytes)),
        ReplayEvent::StderrWrite { bytes } => ("Stdio", "stderr.write", bytes_to_hex(bytes)),
        ReplayEvent::ClockNow(r) => (
            "Clock",
            "clock.now",
            format!("wall={},mono={}", r.wall_ns, r.monotonic_ns),
        ),
        ReplayEvent::FileRead { path, content } => (
            "Fs",
            "fs.read",
            format!("{path}:{}B", content.as_ref().map_or(0, Vec::len)),
        ),
        ReplayEvent::FileWrite { path, bytes } => {
            ("Fs", "fs.write", format!("{path}:{}", bytes_to_hex(bytes)))
        }
        ReplayEvent::FsDir(d) => ("Fs", "fs.dir", format!("{:?}:{}", d.op, d.path)),
        ReplayEvent::Net(n) => (
            "Net",
            "net.io",
            format!("{:?}:{}:{}B", n.op, n.addr, n.payload.len()),
        ),
        ReplayEvent::Proc(p) => (
            "Proc",
            "proc.run",
            format!("{}:{:?}", p.executable, p.status),
        ),
        ReplayEvent::Log(l) => ("Log", "log.write", l.rendered.clone()),
        ReplayEvent::Random(r) => (
            "Random",
            "random.draw",
            format!("idx={}:{}", r.draw_index, bytes_to_hex(&r.bytes)),
        ),
        ReplayEvent::Store(s) => ("Store", "store.op", format!("{:?}:{}", s.op, s.key)),
        ReplayEvent::Policy(p) => (
            "Policy",
            "policy.check",
            format!("{:?}:{}", p.kind, p.target),
        ),
        ReplayEvent::WaveBoundary {
            stamp,
            input_digest,
        } => (
            "Wave",
            "wave.boundary",
            format!(
                "e{}:s{}:{input_digest:016x}",
                stamp.wave_epoch, stamp.arrival_seq
            ),
        ),
        other => describe_error_event(other),
    }
}

fn describe_error_event(ev: &ReplayEvent) -> (&'static str, &'static str, String) {
    match ev {
        ReplayEvent::PortError {
            op, target, kind, ..
        } => ("Error", "port.error", format!("{op}:{target}:{kind}")),
        ReplayEvent::BudgetExceeded {
            op,
            target,
            bytes,
            limit,
        } => (
            "Error",
            "budget.exceeded",
            format!("{op}:{target}:{bytes}/{limit}"),
        ),
        ReplayEvent::WriteError {
            op, target, kind, ..
        } => ("Error", "write.error", format!("{op}:{target}:{kind}")),
        ReplayEvent::PermissionError {
            op,
            capability,
            target,
        } => (
            "Error",
            "permission.denied",
            format!("{op}:{capability}:{target}"),
        ),
        _ => ("Error", "port.other", String::new()),
    }
}

fn parse_flat_json_obj(line: &str, kind: &str) -> Result<BTreeMap<String, String>, DriverError> {
    let bytes = line.trim().as_bytes();
    if bytes.len() < 2 || bytes[0] != b'{' || bytes[bytes.len() - 1] != b'}' {
        return Err(DriverError::Runtime(format!("invalid JSONL {kind} object")));
    }
    let mut map = BTreeMap::new();
    let mut i = 1usize;
    let end = bytes.len() - 1;
    while i < end {
        while i < end && matches!(bytes[i], b' ' | b'\t' | b',') {
            i += 1;
        }
        if i >= end {
            break;
        }
        let key = parse_json_str(bytes, &mut i, kind)?;
        while i < end && matches!(bytes[i], b' ' | b'\t') {
            i += 1;
        }
        if i >= end || bytes[i] != b':' {
            return Err(DriverError::Runtime(format!(
                "expected `:` in JSONL {kind}"
            )));
        }
        i += 1;
        while i < end && matches!(bytes[i], b' ' | b'\t') {
            i += 1;
        }
        let val = if i < end && bytes[i] == b'"' {
            parse_json_str(bytes, &mut i, kind)?
        } else {
            let start = i;
            while i < end && bytes[i] != b',' && bytes[i] != b'}' {
                i += 1;
            }
            std::str::from_utf8(&bytes[start..i])
                .unwrap_or("")
                .trim()
                .to_owned()
        };
        map.insert(key, val);
    }
    Ok(map)
}

fn parse_json_str(bytes: &[u8], i: &mut usize, kind: &str) -> Result<String, DriverError> {
    if *i >= bytes.len() || bytes[*i] != b'"' {
        return Err(DriverError::Runtime(format!(
            "expected string in JSONL {kind}"
        )));
    }
    *i += 1;
    let mut out = Vec::new();
    while *i < bytes.len() {
        let b = bytes[*i];
        *i += 1;
        match b {
            b'"' => {
                return Ok(String::from_utf8_lossy(&out).into_owned());
            }
            b'\\' => {
                if *i >= bytes.len() {
                    return Err(DriverError::Runtime(format!(
                        "unterminated escape in JSONL {kind}"
                    )));
                }
                let esc = bytes[*i];
                *i += 1;
                match esc {
                    b'"' => out.push(b'"'),
                    b'\\' => out.push(b'\\'),
                    b'/' => out.push(b'/'),
                    b'b' => out.push(0x08),
                    b'f' => out.push(0x0c),
                    b'n' => out.push(b'\n'),
                    b'r' => out.push(b'\r'),
                    b't' => out.push(b'\t'),
                    b'u' => {
                        let hex = bytes
                            .get(*i..*i + 4)
                            .and_then(|h| std::str::from_utf8(h).ok());
                        let Some(cp) = hex.and_then(|h| u32::from_str_radix(h, 16).ok()) else {
                            return Err(DriverError::Runtime(format!(
                                "invalid \\u escape in {kind}"
                            )));
                        };
                        *i += 4;
                        let ch = char::from_u32(cp).ok_or_else(|| {
                            DriverError::Runtime(format!("invalid unicode scalar in {kind}"))
                        })?;
                        let mut buf = [0u8; 4];
                        out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                    }
                    _ => {
                        return Err(DriverError::Runtime(format!(
                            "unknown escape in JSONL {kind}"
                        )));
                    }
                }
            }
            other => out.push(other),
        }
    }
    Err(DriverError::Runtime(format!(
        "unterminated string in JSONL {kind}"
    )))
}

pub(super) fn bytes_to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn hex_to_bytes(hex: &str) -> Option<Vec<u8>> {
    if !hex.len().is_multiple_of(2) {
        return None;
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    for pair in hex.as_bytes().as_chunks::<2>().0 {
        out.push((hex_nibble(pair[0])? << 4) | hex_nibble(pair[1])?);
    }
    Some(out)
}

const fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}
