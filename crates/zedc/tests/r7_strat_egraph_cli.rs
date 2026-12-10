//! End-to-end `zedc` CLI verification for `R7-00` (`strategy` + `proof_catalog`
//! remarks) and `R7-02a` (`zedc proof update` / `zedc proof check --replay-only`
//! / `zedc proof inspect` `EGraphCert` emission, cold-cache replay, and
//! fail-closed tamper controls in both `Legacy` and `--dot-assign` modes).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use zed_hash::Hasher;
use zed_verify::egraph_verify::{
    CertJustification, CertStep, decode_egraph_cert, encode_egraph_cert,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zedc_r7_strat_egraph_{tag}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_zedc(args: &[&str], file: &Path) -> Result<Output, Box<dyn Error>> {
    Ok(Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args(args)
        .arg(file)
        .output()?)
}

fn decode_hex(raw: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let bs = raw.as_bytes();
    if !bs.len().is_multiple_of(2) {
        return Err("odd-length hex payload".into());
    }
    let mut out = Vec::with_capacity(bs.len() / 2);
    for pair in bs.as_chunks::<2>().0 {
        let nibble = |b: u8| -> Result<u8, Box<dyn Error>> {
            match b {
                b'0'..=b'9' => Ok(b - b'0'),
                b'a'..=b'f' => Ok(b - b'a' + 10),
                _ => Err("invalid hex nibble".into()),
            }
        };
        out.push((nibble(pair[0])? << 4) | nibble(pair[1])?);
    }
    Ok(out)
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

fn recompute_sidecar_bundle_digest(doc: &Value) -> Result<String, Box<dyn Error>> {
    let mut h = Hasher::with_domain("zedc.egraph_proof_bundle.v1");
    h.write_str(doc["schema"].as_str().ok_or("schema")?);
    h.write_str(doc["source_blake3"].as_str().ok_or("source_blake3")?);
    h.write_str(doc["zir_blake3"].as_str().ok_or("zir_blake3")?);
    let entries = doc["entries"].as_array().ok_or("entries")?;
    h.write_u64(entries.len() as u64);
    for e in entries {
        h.write_str(e["func_name"].as_str().ok_or("func_name")?);
        h.write_bool(e["is_cryptosafe"].as_bool().ok_or("is_cryptosafe")?);
        h.write_u64(e["rule_merges"].as_u64().ok_or("rule_merges")?);
        h.write_u64(e["total_merges"].as_u64().ok_or("total_merges")?);
        h.write_u64(e["newton_sccs"].as_u64().ok_or("newton_sccs")?);
        h.write_u64(e["root_tree_cost"].as_u64().ok_or("root_tree_cost")?);
        h.write_u64(e["root_dag_cost"].as_u64().ok_or("root_dag_cost")?);
        h.write_str(e["canonical_digest"].as_str().ok_or("canonical_digest")?);
        h.write_str(e["cert_digest"].as_str().ok_or("cert_digest")?);
        h.write_str(e["cert_hex"].as_str().ok_or("cert_hex")?);
    }
    Ok(h.finish().to_hex())
}

#[test]
fn zedc_proof_egraph_cert_lifecycle_and_tamper_rejection_both_modes() -> TestRes {
    for dot_assign in [false, true] {
        let tag = if dot_assign { "dot" } else { "legacy" };
        let dir = TempDir::new(tag)?;
        let file = dir.0.join("alg.zed");
        let kw = if dot_assign { "" } else { "local " };
        let src = format!(
            "f(a: int, b: int) -> int = {{\n\
             {kw}t = (-(-a)) + bitXor(b, b);\n\
             t + bitAnd(b, b)\n\
             }};\n\
             main() -> int = f(20, 22);\n"
        );
        fs::write(&file, &src)?;

        let mode_flag: &[&str] = if dot_assign { &["--dot-assign"] } else { &[] };

        // 1. zedc run --remarks=opt surfaces strategy digest, proof unlocks, and e-graph counts.
        let run_args = [&["run", "--opt", "release", "--remarks=opt"][..], mode_flag].concat();
        let run_out = run_zedc(&run_args, &file)?;
        assert!(run_out.status.success(), "{run_out:?}");
        assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "42");
        let stderr = String::from_utf8_lossy(&run_out.stderr);
        assert!(
            stderr.contains("middle-end: level=Release applied=true"),
            "{stderr}"
        );
        assert!(stderr.contains("strategy="), "{stderr}");
        assert!(stderr.contains("proof_unlocks="), "{stderr}");
        assert!(stderr.contains("egraph_funcs="), "{stderr}");
        assert!(stderr.contains("egraph_merges="), "{stderr}");

        // 2. zedc proof update writes zed.proof + zed.proof.egraph with real verified certs.
        let upd_args = [&["proof", "update"][..], mode_flag].concat();
        let upd_out = run_zedc(&upd_args, &file)?;
        assert!(upd_out.status.success(), "{upd_out:?}");
        let sidecar = dir.0.join("zed.proof.egraph");
        assert!(sidecar.is_file(), "missing zed.proof.egraph");

        // 3. zedc proof check --replay-only and zedc test --replay-only succeed cleanly.
        let chk_args = [&["proof", "check", "--replay-only"][..], mode_flag].concat();
        let chk_out = run_zedc(&chk_args, &file)?;
        assert!(chk_out.status.success(), "{chk_out:?}");
        let chk_stdout = String::from_utf8_lossy(&chk_out.stdout);
        assert!(chk_stdout.contains("replay_only=true"), "{chk_stdout}");

        let insp_args = [&["proof", "inspect", "--json"][..], mode_flag].concat();
        let insp_out = run_zedc(&insp_args, &file)?;
        assert!(insp_out.status.success(), "{insp_out:?}");
        let insp_val: Value = serde_json::from_slice(&insp_out.stdout)?;
        assert_eq!(insp_val["egraph_proof_present"], Value::Bool(true));
        assert!(insp_val["egraph_certs"].as_u64().unwrap_or(0) >= 1);

        let orig_sidecar = fs::read_to_string(&sidecar)?;
        let doc: Value = serde_json::from_str(&orig_sidecar)?;
        let entries = doc["entries"].as_array().ok_or("entries")?;
        let f_idx = entries
            .iter()
            .position(|e| e["func_name"] == "f")
            .ok_or("missing f entry")?;
        assert!(
            entries[f_idx]["rule_merges"].as_u64().unwrap_or(0) >= 1,
            "expected rule_merges >= 1 for f"
        );

        // 4. Negative control A: flip a byte inside encoded EGraphCert -> fails closed!
        let mut bad_byte = doc.clone();
        let mut raw = decode_hex(
            bad_byte["entries"][f_idx]["cert_hex"]
                .as_str()
                .ok_or("hex")?,
        )?;
        raw[0] ^= 0x01;
        bad_byte["entries"][f_idx]["cert_hex"] = Value::String(encode_hex(&raw));
        bad_byte["bundle_digest"] = Value::String(recompute_sidecar_bundle_digest(&bad_byte)?);
        fs::write(&sidecar, serde_json::to_vec(&bad_byte)?)?;
        let res_byte = run_zedc(&chk_args, &file)?;
        assert!(
            !res_byte.status.success(),
            "tampered cert byte must fail --replay-only"
        );

        // 5. Negative control B: tamper union-explanation step AND restamp cert_digest &
        //    bundle_digest -> independent zed-verify replay STILL fails closed!
        let mut bad_step = doc.clone();
        let raw2 = decode_hex(
            bad_step["entries"][f_idx]["cert_hex"]
                .as_str()
                .ok_or("hex")?,
        )?;
        let mut cert = decode_egraph_cert(&raw2)?;
        assert_ne!(cert.initial_root, cert.final_root);
        cert.steps.clear();
        cert.steps.push(CertStep {
            lhs: cert.initial_root,
            rhs: cert.final_root,
            justification: CertJustification::Reflexivity,
        });
        cert.restamp_digest();
        bad_step["entries"][f_idx]["cert_digest"] = Value::String(cert.cert_digest.to_hex());
        bad_step["entries"][f_idx]["cert_hex"] =
            Value::String(encode_hex(&encode_egraph_cert(&cert)));
        bad_step["bundle_digest"] = Value::String(recompute_sidecar_bundle_digest(&bad_step)?);
        fs::write(&sidecar, serde_json::to_vec(&bad_step)?)?;
        let res_step = run_zedc(&chk_args, &file)?;
        assert!(
            !res_step.status.success(),
            "tampered union-explanation step must fail --replay-only"
        );

        // 6. Negative control C: missing sidecar fails closed.
        fs::remove_file(&sidecar)?;
        let res_missing = run_zedc(&chk_args, &file)?;
        assert!(
            !res_missing.status.success(),
            "missing zed.proof.egraph must fail --replay-only"
        );
    }
    Ok(())
}
