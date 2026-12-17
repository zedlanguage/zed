//! Source-bound certificate generation and cold-cache replay.

#![forbid(unsafe_code)]

use std::{fs, path::Path};

use super::bundle::Subjects;
use crate::commands::write_bytes;
use anyhow::{Context, Result, bail, ensure};
use serde::Deserialize;
use zed_driver::{
    CompiledUnit, DiagFormat, JsonWriter, PackageConfig, compile_workspace_file, hash_source_hex,
};
use zed_verify::{decode_proof_artifact_text, encode_proof_artifact_text, verify_trace_order_cert};

const PROOF_SCHEMA: &str = "zed.proof.v2";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ProofFile {
    schema: String,
    source_blake3: String,
    zir_blake3: String,
    bundle: String,
}

struct ProofSummary {
    source_blake3: String,
    zir_blake3: String,
    trace_order_verified: bool,
    trace_sites: usize,
    func_count: usize,
}

fn compile(file: &Path, dot_assign: bool) -> Result<(CompiledUnit, String)> {
    let mode = crate::syntax_mode_flag(dot_assign);
    let ws = compile_workspace_file(
        file,
        PackageConfig {
            syntax_mode: mode,
            ..PackageConfig::default()
        },
    )?;
    if ws.has_errors() {
        bail!("{}", ws.render_diagnostics(DiagFormat::Plain));
    }
    let unit = ws.compiled.context("missing compiled proof subject")?;
    let source = match ws.workspace {
        Some(workspace) => hash_source_hex(&workspace.units[workspace.entry_unit.index()].source),
        None => hash_source_hex(
            ws.linked_source
                .as_deref()
                .context("missing proof source")?,
        ),
    };
    Ok((unit, source))
}

fn summary(unit: &CompiledUnit, source_blake3: String) -> Result<ProofSummary> {
    let res = unit.residual().context("missing residual ZIR")?;
    let zir_blake3 = zed_zir::alpha_hash_module(&res.residual_module, &unit.interner)?.to_hex();
    let cert = unit
        .trace_order_cert
        .as_ref()
        .context("missing trace-order certificate")?;
    let rep = verify_trace_order_cert(&res.residual_module, cert, &unit.interner)?;
    let trace_sites =
        rep.tier1_count + rep.tier2_count + rep.tier3_count + rep.verified_stream_plans;
    let trace_order_verified = matches!(
        rep.grade,
        zed_verify::Grade::Checked | zed_verify::Grade::Proved
    );
    Ok(ProofSummary {
        source_blake3,
        zir_blake3,
        trace_order_verified,
        trace_sites,
        func_count: res.residual_module.funcs.len(),
    })
}

fn write_proof_summary_fields(w: &mut JsonWriter, s: &ProofSummary) {
    w.field_str("source_blake3", &s.source_blake3);
    w.field_str("zir_blake3", &s.zir_blake3);
    w.field_bool("trace_order_verified", s.trace_order_verified);
    w.field_u64("trace_sites", s.trace_sites as u64);
    w.field_u64("functions", s.func_count as u64);
}

fn render_proof_json(file: &Path, s: &ProofSummary, mode: &str) -> String {
    let mut w = JsonWriter::with_capacity(256);
    w.begin_obj();
    w.field_str("schema", PROOF_SCHEMA);
    w.field_str("action", mode);
    w.field_str("file", &file.display().to_string());
    write_proof_summary_fields(&mut w, s);
    w.end_obj();
    w.finish()
}

fn compile_and_summary(file: &Path, dot_assign: bool) -> Result<(CompiledUnit, ProofSummary)> {
    let (unit, source) = compile(file, dot_assign)?;
    let summary = summary(&unit, source)?;
    Ok((unit, summary))
}

pub(super) fn update_proof_artifact(
    file: &Path,
    proof_path: &Path,
    dot_assign: bool,
    json: bool,
) -> Result<String> {
    let (unit, summary) = compile_and_summary(file, dot_assign)?;
    let subjects = Subjects::collect(&unit)?;
    let bundle = subjects.issue(&unit)?;
    subjects.replay(&unit, &bundle)?;
    let mut w = JsonWriter::with_capacity(512);
    w.begin_obj();
    w.field_str("schema", PROOF_SCHEMA);
    w.field_str("source_blake3", &summary.source_blake3);
    w.field_str("zir_blake3", &summary.zir_blake3);
    w.field_str("bundle", &encode_proof_artifact_text(&bundle));
    w.end_obj();
    write_bytes(proof_path, w.finish().as_bytes())?;
    if json {
        return Ok(render_proof_json(file, &summary, "update"));
    }
    Ok(format!(
        "updated {} (zir={}, trace_order={}, sites={})",
        proof_path.display(),
        &summary.zir_blake3[..16],
        summary.trace_order_verified,
        summary.trace_sites
    ))
}

/// Verifies `proof_path` against `file` in cold-cache replay-only mode.
pub(crate) fn verify_proof_artifact(
    file: &Path,
    proof_path: &Path,
    dot_assign: bool,
    json: bool,
) -> Result<String> {
    let Ok(recorded) = fs::read_to_string(proof_path) else {
        bail!("missing proof artifact `{}`", proof_path.display());
    };
    let (unit, summary) = compile_and_summary(file, dot_assign)?;
    let artifact: ProofFile = serde_json::from_str(&recorded).context("invalid proof artifact")?;
    ensure!(artifact.schema == PROOF_SCHEMA, "unsupported proof schema");
    ensure!(
        artifact.source_blake3 == summary.source_blake3,
        "proof source digest mismatch"
    );
    ensure!(
        artifact.zir_blake3 == summary.zir_blake3,
        "proof ZIR digest mismatch"
    );
    Subjects::collect(&unit)?.replay(&unit, &decode_proof_artifact_text(&artifact.bundle)?)?;
    if json {
        return Ok(render_proof_json(file, &summary, "check"));
    }
    Ok(format!(
        "proof check OK: {} (zir={}, trace_sites={})",
        file.display(),
        &summary.zir_blake3[..16],
        summary.trace_sites
    ))
}

pub(super) fn inspect_proof_artifact(
    file: &Path,
    proof_path: &Path,
    dot_assign: bool,
    json: bool,
) -> Result<String> {
    let (_unit, summary) = compile_and_summary(file, dot_assign)?;
    let on_disk = proof_path.is_file();
    if json {
        let mut w = JsonWriter::with_capacity(256);
        w.begin_obj();
        w.field_str("schema", PROOF_SCHEMA);
        w.field_str("file", &file.display().to_string());
        w.field_bool("proof_file_present", on_disk);
        write_proof_summary_fields(&mut w, &summary);
        w.end_obj();
        return Ok(w.finish());
    }
    Ok(format!(
        "proof inspect: {}\n  proof_file: {} (present={on_disk})\n  zir_blake3: {}\n  trace_order: verified={} sites={} functions={}",
        file.display(),
        proof_path.display(),
        summary.zir_blake3,
        summary.trace_order_verified,
        summary.trace_sites,
        summary.func_count
    ))
}

#[cfg(test)]
#[path = "../../tests/support/artifact_replay.rs"]
mod tests;
