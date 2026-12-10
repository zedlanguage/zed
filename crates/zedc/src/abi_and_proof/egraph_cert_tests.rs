use super::*;
use std::sync::atomic::{AtomicU64, Ordering};
use zed_verify::egraph_verify::{CertJustification, CertStep};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "zedc_egraph_cert_{tag}_{}_{id}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn egraph_cert_update_replay_inspect_and_tamper_controls() {
    let dir = temp_dir("lifecycle");
    let src = dir.join("alg.zed");
    let proof = dir.join("zed.proof");
    fs::write(
        &src,
        "f(x: int, y: int) -> int = (-(-x)) + bitXor(y, y);\nmain() -> int = f(42, 9);\n",
    )
    .expect("write src");

    let insp_before = inspect_proof_with_egraph(&src, &proof, false, false).expect("inspect");
    assert!(insp_before.contains("present=false"));

    let upd = update_proof_with_egraph(&src, &proof, false, false).expect("update");
    assert!(upd.contains("egraph_certs="), "{upd}");
    let sidecar_path = egraph_sidecar_path(&proof);
    assert!(sidecar_path.is_file());

    let chk = verify_proof_with_egraph(&src, &proof, false, false, true).expect("verify");
    assert!(chk.contains("egraph_certs=") && chk.contains("replay_only=true"));
    let chk_json = verify_proof_with_egraph(&src, &proof, false, true, true).expect("verify json");
    assert!(chk_json.contains("\"egraph_certs\":") && chk_json.contains("\"replay_only\":true"));
    let insp_json = inspect_proof_with_egraph(&src, &proof, false, true).expect("inspect json");
    assert!(insp_json.contains("\"egraph_proof_present\":true"));

    let orig_sidecar = fs::read_to_string(&sidecar_path).expect("read sidecar");

    // 1. Tamper a single certificate byte in cert_hex -> fails closed.
    let mut doc: EGraphProofFile = serde_json::from_str(&orig_sidecar).expect("parse sidecar");
    let target_idx = doc
        .entries
        .iter()
        .position(|e| e.func_name == "f")
        .expect("entry for f");
    assert!(doc.entries[target_idx].rule_merges > 0);
    let mut raw = decode_hex(&doc.entries[target_idx].cert_hex).expect("decode hex");
    raw[0] ^= 0xff;
    doc.entries[target_idx].cert_hex = encode_hex(&raw);
    doc.bundle_digest = compute_bundle_digest(
        &doc.schema,
        &doc.source_blake3,
        &doc.zir_blake3,
        &doc.entries,
    );
    fs::write(&sidecar_path, serde_json::to_vec(&doc).expect("ser")).expect("write");
    assert!(verify_proof_with_egraph(&src, &proof, false, false, true).is_err());

    // 2. Tamper record digest (different from valid cert.cert_digest) -> fails closed!
    let mut doc_dig: EGraphProofFile = serde_json::from_str(&orig_sidecar).expect("parse");
    doc_dig.entries[target_idx].cert_digest = "00".repeat(32);
    doc_dig.bundle_digest = compute_bundle_digest(
        &doc_dig.schema,
        &doc_dig.source_blake3,
        &doc_dig.zir_blake3,
        &doc_dig.entries,
    );
    fs::write(&sidecar_path, serde_json::to_vec(&doc_dig).expect("ser")).expect("write");
    assert!(verify_proof_with_egraph(&src, &proof, false, false, true).is_err());

    // 3. Invalid cert_hex inside record (triggers replay_single_record decode_hex err).
    let mut doc_hex: EGraphProofFile = serde_json::from_str(&orig_sidecar).expect("parse");
    doc_hex.entries[target_idx].cert_hex = "0z".to_owned();
    doc_hex.bundle_digest = compute_bundle_digest(
        &doc_hex.schema,
        &doc_hex.source_blake3,
        &doc_hex.zir_blake3,
        &doc_hex.entries,
    );
    fs::write(&sidecar_path, serde_json::to_vec(&doc_hex).expect("ser")).expect("write");
    assert!(verify_proof_with_egraph(&src, &proof, false, false, true).is_err());

    // 4. Tamper a union-explanation step AND restamp cert_digest & bundle_digest -> STILL fails closed!
    let mut doc2: EGraphProofFile = serde_json::from_str(&orig_sidecar).expect("parse");
    let raw2 = decode_hex(&doc2.entries[target_idx].cert_hex).expect("decode");
    let mut cert2 = decode_egraph_cert(&raw2).expect("decode cert");
    assert_ne!(cert2.initial_root, cert2.final_root);
    cert2.steps.clear();
    cert2.steps.push(CertStep {
        lhs: cert2.initial_root,
        rhs: cert2.final_root,
        justification: CertJustification::Reflexivity,
    });
    cert2.restamp_digest();
    doc2.entries[target_idx].cert_digest = cert2.cert_digest.to_hex();
    doc2.entries[target_idx].cert_hex = encode_hex(&encode_egraph_cert(&cert2));
    doc2.bundle_digest = compute_bundle_digest(
        &doc2.schema,
        &doc2.source_blake3,
        &doc2.zir_blake3,
        &doc2.entries,
    );
    fs::write(&sidecar_path, serde_json::to_vec(&doc2).expect("ser")).expect("write");
    assert!(verify_proof_with_egraph(&src, &proof, false, false, true).is_err());

    // 5. Tamper internal cert digest without restamping -> fails cert.verify_digest().
    let mut doc_idig: EGraphProofFile = serde_json::from_str(&orig_sidecar).expect("parse");
    let raw3 = decode_hex(&doc_idig.entries[target_idx].cert_hex).expect("decode");
    let mut cert3 = decode_egraph_cert(&raw3).expect("decode cert");
    cert3.cert_digest = zed_hash::Digest::from_bytes([0x5a; zed_hash::Digest::LEN]);
    doc_idig.entries[target_idx].cert_digest = cert3.cert_digest.to_hex();
    doc_idig.entries[target_idx].cert_hex = encode_hex(&encode_egraph_cert(&cert3));
    doc_idig.bundle_digest = compute_bundle_digest(
        &doc_idig.schema,
        &doc_idig.source_blake3,
        &doc_idig.zir_blake3,
        &doc_idig.entries,
    );
    fs::write(&sidecar_path, serde_json::to_vec(&doc_idig).expect("ser")).expect("write");
    assert!(verify_proof_with_egraph(&src, &proof, false, false, true).is_err());

    // 6. Cryptosafe secret_vars path: valid secret root vs dropped secret taint error.
    let mut cert_sec = decode_egraph_cert(&raw2).expect("decode cert");
    cert_sec.secret_vars.push(999);
    cert_sec.restamp_digest();
    let mut rec_sec = doc.entries[target_idx].clone();
    rec_sec.is_cryptosafe = true;
    rec_sec.cert_digest = cert_sec.cert_digest.to_hex();
    rec_sec.cert_hex = encode_hex(&encode_egraph_cert(&cert_sec));
    // Root does not reference var 999 -> dropped secret taint check rejects cleanly!
    assert!(replay_single_record(&rec_sec).is_err());

    // 7. Invalid JSON sidecar, schema/source/zir/bundle mismatches, missing sidecar.
    fs::write(&sidecar_path, b"{not json").expect("write");
    assert!(verify_proof_with_egraph(&src, &proof, false, false, true).is_err());

    let mutations: [fn(&mut EGraphProofFile); 4] = [
        |f| f.schema = "bad".to_owned(),
        |f| f.source_blake3 = "00".to_owned(),
        |f| f.zir_blake3 = "00".to_owned(),
        |f| f.bundle_digest = "00".to_owned(),
    ];
    for mutate in mutations {
        let mut d: EGraphProofFile = serde_json::from_str(&orig_sidecar).expect("parse");
        mutate(&mut d);
        fs::write(&sidecar_path, serde_json::to_vec(&d).expect("ser")).expect("write");
        assert!(verify_proof_with_egraph(&src, &proof, false, false, true).is_err());
    }
    fs::remove_file(&sidecar_path).expect("remove");
    assert!(verify_proof_with_egraph(&src, &proof, false, false, true).is_err());

    // 8. Missing/corrupt proof header & invalid source error branches.
    assert!(read_proof_digests(&dir.join("missing.proof")).is_err());
    let bad_proof = dir.join("bad.proof");
    fs::write(&bad_proof, b"{bad json").expect("write");
    assert!(read_proof_digests(&bad_proof).is_err());

    let bad_src = dir.join("bad.zed");
    fs::write(&bad_src, "f(x: int) -> int = unknown_sym;\n").expect("write");
    assert!(compile_release_for_egraph(&bad_src, false).is_err());
    assert!(update_proof_with_egraph(&bad_src, &proof, false, false).is_err());
    assert!(update_proof_with_egraph(&dir.join("missing.zed"), &proof, false, false).is_err());

    // 8b. Multi-function deterministic sort coverage (`a.func_name == b.func_name` / multi-entry).
    let multi_src = dir.join("multi.zed");
    let multi_proof = dir.join("multi.proof");
    fs::write(
        &multi_src,
        "g(x: int) -> int = (-(-x)) + 0;\nf(y: int) -> int = bitXor(y, y) + y;\nmain() -> int = f(3) + g(4);\n",
    )
    .expect("write multi");
    assert!(update_proof_with_egraph(&multi_src, &multi_proof, false, false).is_ok());
    assert!(verify_proof_with_egraph(&multi_src, &multi_proof, false, false, true).is_ok());

    // 9. Hex error edge cases (odd len, bad hi nibble, bad lo nibble, uppercase).
    assert!(decode_hex("abc").is_err());
    assert!(decode_hex("zz").is_err());
    assert!(decode_hex("0z").is_err());
    assert!(decode_hex("AA").is_err());
    assert_eq!(splice_json_fields("plain", ",\"a\":1"), "plain");

    // 10. Cryptosafe `@cryptosafe` end-to-end compile + replay proof!
    let crypto_src = dir.join("crypto.zed");
    let crypto_proof = dir.join("crypto.proof");
    fs::write(
        &crypto_src,
        "@cryptosafe\nmask(s: int) -> int = bitXor(s, 0) + 0;\nmain() -> int = mask(7);\n",
    )
    .expect("write crypto");
    let c_upd = update_proof_with_egraph(&crypto_src, &crypto_proof, false, false).expect("upd");
    assert!(c_upd.contains("egraph_certs="));
    let c_chk =
        verify_proof_with_egraph(&crypto_src, &crypto_proof, false, false, true).expect("chk");
    assert!(c_chk.contains("replay_only=true"));

    let _ = fs::remove_dir_all(&dir);
}
