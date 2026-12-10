//! `EGraphCert` emission, canonical sidecar persistence, and cold-cache
//! `--replay-only` independent `zed-verify` verification for `zedc proof`
//! (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use zed_driver::{
    CompiledUnit, DiagFormat, MiddleEndLevel, PackageConfig, SyntaxMode, compile_workspace_file,
};
use zed_hash::Hasher;
use zed_verify::Grade;
use zed_verify::egraph_verify::{
    EGraphVerifyReport, VerifyPolicy, decode_egraph_cert, encode_egraph_cert, verify_egraph_cert,
};

use super::artifact;
use crate::commands::write_bytes;

/// Canonical schema version for the sibling `EGraphCert` proof artifact.
const EGRAPH_PROOF_SCHEMA: &str = "zed.egraph_cert.v1";

const EGRAPH_BUNDLE_HASH_DOMAIN: &str = "zedc.egraph_proof_bundle.v1";

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct EGraphProofFile {
    schema: String,
    source_blake3: String,
    zir_blake3: String,
    bundle_digest: String,
    entries: Vec<EGraphCertRecord>,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct EGraphCertRecord {
    func_name: String,
    is_cryptosafe: bool,
    rule_merges: usize,
    total_merges: usize,
    newton_sccs: usize,
    root_tree_cost: u64,
    root_dag_cost: u64,
    canonical_digest: String,
    cert_digest: String,
    cert_hex: String,
}

#[derive(Deserialize)]
struct ProofHeaderDigests {
    source_blake3: String,
    zir_blake3: String,
}

/// Computes the deterministic sibling `EGraphCert` sidecar path for `proof_path`
/// (e.g. `zed.proof` -> `zed.proof.egraph`).
#[must_use]
pub(crate) fn egraph_sidecar_path(proof_path: &Path) -> PathBuf {
    let mut os = proof_path.as_os_str().to_os_string();
    os.push(".egraph");
    PathBuf::from(os)
}

/// Emits `zed.proof` and the verified sibling `EGraphCert` sidecar for `file`.
pub(crate) fn update_proof_with_egraph(
    file: &Path,
    proof_path: &Path,
    dot_assign: bool,
    json: bool,
) -> Result<String> {
    let base = artifact::update_proof_artifact(file, proof_path, dot_assign, json)?;
    let (source_blake3, zir_blake3) = read_proof_digests(proof_path)?;
    let unit = compile_release_for_egraph(file, dot_assign)?;
    let entries = build_egraph_records(&unit)?;
    let count = entries.len();
    let bundle_digest =
        compute_bundle_digest(EGRAPH_PROOF_SCHEMA, &source_blake3, &zir_blake3, &entries);
    let sidecar = EGraphProofFile {
        schema: EGRAPH_PROOF_SCHEMA.to_owned(),
        source_blake3,
        zir_blake3,
        bundle_digest,
        entries,
    };
    let sidecar_path = egraph_sidecar_path(proof_path);
    write_bytes(&sidecar_path, &serde_json::to_vec(&sidecar)?)?;
    if json {
        return Ok(splice_json_fields(
            &base,
            &format!(",\"egraph_certs\":{count}"),
        ));
    }
    Ok(format!("{base} [egraph_certs={count}]"))
}

/// Cold-cache verifies `zed.proof` and independently replays every `EGraphCert`
/// record in the sibling sidecar through `zed_verify::egraph_verify` without
/// running e-graph search.
pub(crate) fn verify_proof_with_egraph(
    file: &Path,
    proof_path: &Path,
    dot_assign: bool,
    json: bool,
    replay_only: bool,
) -> Result<String> {
    let base = artifact::verify_proof_artifact(file, proof_path, dot_assign, json)?;
    let (source_blake3, zir_blake3) = read_proof_digests(proof_path)?;
    let count = verify_egraph_sidecar(proof_path, &source_blake3, &zir_blake3)?;
    if json {
        return Ok(splice_json_fields(
            &base,
            &format!(",\"egraph_certs\":{count},\"replay_only\":{replay_only}"),
        ));
    }
    Ok(format!(
        "{base} [egraph_certs={count}, replay_only={replay_only}]"
    ))
}

/// Compatibility entrypoint used by `zedc test --replay-only`.
pub(crate) fn verify_proof_artifact_compat(
    file: &Path,
    proof_path: &Path,
    dot_assign: bool,
    json: bool,
) -> Result<String> {
    verify_proof_with_egraph(file, proof_path, dot_assign, json, true)
}

/// Inspects `zed.proof` together with sibling `EGraphCert` metadata.
pub(crate) fn inspect_proof_with_egraph(
    file: &Path,
    proof_path: &Path,
    dot_assign: bool,
    json: bool,
) -> Result<String> {
    let base = artifact::inspect_proof_artifact(file, proof_path, dot_assign, json)?;
    let sidecar_path = egraph_sidecar_path(proof_path);
    let present = sidecar_path.is_file();
    let count = if present {
        fs::read_to_string(&sidecar_path)
            .ok()
            .and_then(|txt| serde_json::from_str::<EGraphProofFile>(&txt).ok())
            .map_or(0, |f| f.entries.len())
    } else {
        0
    };
    if json {
        return Ok(splice_json_fields(
            &base,
            &format!(",\"egraph_proof_present\":{present},\"egraph_certs\":{count}"),
        ));
    }
    Ok(format!(
        "{base}\n  egraph_proof: {} (present={present}, certs={count})",
        sidecar_path.display()
    ))
}

fn compile_release_for_egraph(file: &Path, dot_assign: bool) -> Result<CompiledUnit> {
    let mode = if dot_assign {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let ws = compile_workspace_file(
        file,
        PackageConfig {
            syntax_mode: mode,
            middle_end: MiddleEndLevel::Release,
            ..PackageConfig::default()
        },
    )?;
    if ws.has_errors() {
        bail!("{}", ws.render_diagnostics(DiagFormat::Plain));
    }
    ws.compiled.context("missing compiled unit for EGraphCert")
}

fn read_proof_digests(proof_path: &Path) -> Result<(String, String)> {
    let text = fs::read_to_string(proof_path)
        .with_context(|| format!("failed to read `{}`", proof_path.display()))?;
    let hdr: ProofHeaderDigests =
        serde_json::from_str(&text).context("invalid proof header JSON")?;
    Ok((hdr.source_blake3, hdr.zir_blake3))
}

fn build_egraph_records(unit: &CompiledUnit) -> Result<Vec<EGraphCertRecord>> {
    let mut records = Vec::with_capacity(unit.egraph_certs.len());
    for entry in &unit.egraph_certs {
        let encoded = encode_egraph_cert(&entry.cert);
        let rec = EGraphCertRecord {
            func_name: entry.func_name.clone(),
            is_cryptosafe: entry.is_cryptosafe,
            rule_merges: entry.rule_merges,
            total_merges: entry.total_merges,
            newton_sccs: entry.newton_sccs,
            root_tree_cost: entry.root_tree_cost,
            root_dag_cost: entry.root_dag_cost,
            canonical_digest: entry.canonical_digest.to_hex(),
            cert_digest: entry.cert.cert_digest.to_hex(),
            cert_hex: encode_hex(&encoded),
        };
        let _ = replay_single_record(&rec)?;
        records.push(rec);
    }
    records.sort_by(|a, b| {
        a.func_name
            .cmp(&b.func_name)
            .then_with(|| a.cert_digest.cmp(&b.cert_digest))
    });
    Ok(records)
}

fn verify_egraph_sidecar(
    proof_path: &Path,
    expected_source: &str,
    expected_zir: &str,
) -> Result<usize> {
    let sidecar_path = egraph_sidecar_path(proof_path);
    let Ok(text) = fs::read_to_string(&sidecar_path) else {
        bail!(
            "missing e-graph proof artifact `{}`",
            sidecar_path.display()
        );
    };
    let sidecar: EGraphProofFile =
        serde_json::from_str(&text).context("invalid e-graph proof artifact")?;
    ensure!(
        sidecar.schema == EGRAPH_PROOF_SCHEMA,
        "unsupported e-graph proof schema"
    );
    ensure!(
        sidecar.source_blake3 == expected_source,
        "e-graph proof source digest mismatch"
    );
    ensure!(
        sidecar.zir_blake3 == expected_zir,
        "e-graph proof ZIR digest mismatch"
    );
    let recomputed = compute_bundle_digest(
        &sidecar.schema,
        &sidecar.source_blake3,
        &sidecar.zir_blake3,
        &sidecar.entries,
    );
    ensure!(
        sidecar.bundle_digest == recomputed,
        "e-graph proof bundle digest mismatch"
    );
    for rec in &sidecar.entries {
        let _ = replay_single_record(rec)?;
    }
    Ok(sidecar.entries.len())
}

fn replay_single_record(rec: &EGraphCertRecord) -> Result<EGraphVerifyReport> {
    let raw = decode_hex(&rec.cert_hex).context("invalid EGraphCert hex payload")?;
    let cert = decode_egraph_cert(&raw).context("failed to decode EGraphCert bytes")?;
    ensure!(cert.verify_digest(), "EGraphCert internal digest mismatch");
    ensure!(
        cert.cert_digest.to_hex() == rec.cert_digest,
        "EGraphCert record digest mismatch"
    );
    let mut policy = VerifyPolicy::strict_default();
    if rec.is_cryptosafe {
        policy = policy.with_secret_vars(cert.secret_vars.clone());
    }
    let report =
        verify_egraph_cert(&cert, &policy).context("independent EGraphCert replay rejected")?;
    ensure!(
        report.grade == Grade::Proved,
        "EGraphCert did not verify to Grade::Proved"
    );
    if rec.is_cryptosafe && !cert.secret_vars.is_empty() {
        ensure!(
            report.root_is_secret,
            "cryptosafe EGraphCert dropped secret taint on root"
        );
    }
    Ok(report)
}

fn compute_bundle_digest(
    schema: &str,
    source_blake3: &str,
    zir_blake3: &str,
    entries: &[EGraphCertRecord],
) -> String {
    let mut h = Hasher::with_domain(EGRAPH_BUNDLE_HASH_DOMAIN);
    h.write_str(schema);
    h.write_str(source_blake3);
    h.write_str(zir_blake3);
    h.write_u64(entries.len() as u64);
    for e in entries {
        h.write_str(&e.func_name);
        h.write_bool(e.is_cryptosafe);
        h.write_u64(e.rule_merges as u64);
        h.write_u64(e.total_merges as u64);
        h.write_u64(e.newton_sccs as u64);
        h.write_u64(e.root_tree_cost);
        h.write_u64(e.root_dag_cost);
        h.write_str(&e.canonical_digest);
        h.write_str(&e.cert_digest);
        h.write_str(&e.cert_hex);
    }
    h.finish().to_hex()
}

fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn decode_hex(raw: &str) -> Result<Vec<u8>> {
    let bs = raw.as_bytes();
    ensure!(bs.len().is_multiple_of(2), "odd-length hex payload");
    let mut out = Vec::with_capacity(bs.len() / 2);
    for pair in bs.as_chunks::<2>().0 {
        let hi = hex_nibble(pair[0])?;
        let lo = hex_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        _ => bail!("invalid lowercase hex character"),
    }
}

fn splice_json_fields(base_json: &str, extra_fields: &str) -> String {
    match base_json.strip_suffix('}') {
        Some(prefix) => format!("{prefix}{extra_fields}}}"),
        None => base_json.to_owned(),
    }
}

#[cfg(test)]
#[path = "egraph_cert_tests.rs"]
mod tests;
