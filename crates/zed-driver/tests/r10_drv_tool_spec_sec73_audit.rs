//! Independent verification & regression suite for the 7 HIGH audit findings:
//! `DRV-5`, `DRV-7` (+`OPT-4`), `TOOL-02`, `TOOL-03`, `SPEC-03`, `SPEC-04`, and `CHK-S-08`.

#![forbid(unsafe_code)]
#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use zed_check::effects::{
    E_CRYPTOSAFE_SECRET_ALLOC, E_CRYPTOSAFE_SECRET_DIV, E_CRYPTOSAFE_SECRET_FLOAT,
    E_CRYPTOSAFE_SECRET_FOREIGN, E_CRYPTOSAFE_SECRET_LOOP, E_CRYPTOSAFE_SECRET_PORT,
};
use zed_driver::manifest_caps::derive_manifest_runtime_policy;
use zed_driver::middle_end::pass_cert::{
    MiddleEndPassKind, certify_and_verify_middle_end_pass, compute_pass_cert_digest,
    module_structural_hash, verify_middle_end_pass_cert,
};
use zed_driver::oracle::{OracleConfig, verify_native_parity};
use zed_driver::pure_zed_be::fixpoint::{
    attest_stage2_stage3_bytes, attest_stage2_stage3_files, verify_fixpoint_sidecar,
    write_fixpoint_attestation_sidecar,
};
use zed_driver::pure_zed_be::{
    CrossBuildConfig, CrossLinkerSession, PureZedBeError, build_cross_target_with_session,
};
use zed_driver::{CompileConfig, DiagFormat, ReleaseTargetTriple, compile_source};
use zed_resolve::{Capability, GrantEntry, PackageManifest};

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("zed_{tag}_{}_{nanos}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn compile_dot(src: &str) -> zed_driver::CompiledUnit {
    compile_source("audit.zed", src, CompileConfig::default()).unwrap()
}

fn diag_codes(unit: &zed_driver::CompiledUnit) -> Vec<String> {
    unit.diagnostics
        .as_slice()
        .iter()
        .map(|d| d.code.as_str().to_owned())
        .collect()
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn drv5_process_grant_denies_cat_and_allows_echo_lockstep() {
    let dir = make_temp_dir("drv5_caps");
    let mut manifest = PackageManifest::default();
    manifest.grants.push(GrantEntry {
        target: vec!["main".to_owned()],
        capabilities: std::collections::BTreeSet::from([Capability::Port("Process".to_owned())]),
        span: zed_span::Span::synthetic(),
    });
    let policy = derive_manifest_runtime_policy(&manifest, &[vec!["main".to_owned()]], &dir);
    assert!(policy.from_manifest);
    assert!(
        policy.port_caps.check_proc_spawn("/bin/cat", &[]).is_err(),
        "`/bin/cat` must NOT be allowlisted by `Process` grant alone (DRV-5)"
    );
    assert!(
        policy
            .port_caps
            .check_proc_spawn("/usr/bin/cat", &[])
            .is_err(),
        "`/usr/bin/cat` must NOT be allowlisted by `Process` grant alone (DRV-5)"
    );
    assert!(policy.port_caps.check_proc_spawn("/bin/echo", &[]).is_ok());
    assert!(policy.port_caps.check_proc_spawn("/bin/true", &[]).is_ok());
    let _ = fs::remove_dir_all(&dir);

    // Verify selfhost lockstep mirror also excludes `/bin/cat` and `/usr/bin/cat`.
    let zed_caps =
        fs::read_to_string(repo_root().join("zed/selfhost/driver/manifest_caps.zed")).unwrap();
    assert!(!zed_caps.contains("\"/bin/cat\""));
    assert!(!zed_caps.contains("\"/usr/bin/cat\""));
}

#[test]
fn drv7_middle_end_pass_cert_verifies_and_rejects_tampering() {
    let unit = compile_dot(
        "fib(n: int[0..=20]) -> int = if n <= 1 then n else fib(n - 1) + fib(n - 2);\n\
         main() -> int = fib(8);\n",
    );
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let module = &unit.elaborated().unwrap().module;

    for kind in [
        MiddleEndPassKind::AdOpt,
        MiddleEndPassKind::RecDp,
        MiddleEndPassKind::WaveO8,
        MiddleEndPassKind::LoopNest,
    ] {
        assert!(!kind.as_str().is_empty());
        assert!(kind.tag() >= 1);
        let cert = certify_and_verify_middle_end_pass(kind, module, module, 0).unwrap();
        assert!(cert.entry_preserved);
        assert_eq!(cert.before_hash, cert.after_hash);
        assert_eq!(cert.digest, compute_pass_cert_digest(&cert));
        verify_middle_end_pass_cert(&cert, module, module).unwrap();

        // Negative control 1: tampered digest rejected.
        let mut bad_digest = cert.clone();
        bad_digest.digest = module_structural_hash(module);
        if bad_digest.digest == cert.digest {
            bad_digest.after_funcs = bad_digest.after_funcs.wrapping_add(1);
        }
        assert!(verify_middle_end_pass_cert(&bad_digest, module, module).is_err());

        // Negative control 2: entry_preserved = false rejected.
        let mut bad_entry = cert.clone();
        bad_entry.entry_preserved = false;
        bad_entry.digest = compute_pass_cert_digest(&bad_entry);
        assert!(verify_middle_end_pass_cert(&bad_entry, module, module).is_err());

        // Negative control 3: mismatched after_funcs rejected.
        let mut bad_funcs = cert.clone();
        bad_funcs.after_funcs = cert.after_funcs.wrapping_add(1);
        bad_funcs.digest = compute_pass_cert_digest(&bad_funcs);
        assert!(verify_middle_end_pass_cert(&bad_funcs, module, module).is_err());

        // Negative control 4: before_hash and after_hash mismatches against a different module.
        let other = compile_dot(
            "main() -> int = 99;
",
        );
        let other_mod = &other.elaborated().unwrap().module;
        let mut bad_before = cert.clone();
        bad_before.before_hash = module_structural_hash(other_mod);
        bad_before.digest = compute_pass_cert_digest(&bad_before);
        assert!(verify_middle_end_pass_cert(&bad_before, module, module).is_err());

        let mut bad_after = cert.clone();
        bad_after.after_hash = module_structural_hash(other_mod);
        bad_after.digest = compute_pass_cert_digest(&bad_after);
        assert!(verify_middle_end_pass_cert(&bad_after, module, module).is_err());
    }
    let rich = compile_dot(
        "main() -> int { f = (x: int) -> x + 1; b = (true &&& false); if b then f(1) else f(2) }
",
    );
    let _ = module_structural_hash(&rich.elaborated().unwrap().module);

    // Verify selfhost lockstep mirror exists.
    let mirror =
        fs::read_to_string(repo_root().join("zed/selfhost/driver/middle_end_pass_cert.zed"))
            .unwrap();
    assert!(mirror.contains("Mirrors: crates/zed-driver/src/middle_end/pass_cert.rs"));
}

#[test]
fn tool02_stage2_stage3_fixpoint_attestation_and_sidecar() {
    let payload = b"\x7fELF\x02\x01\x01\x00deterministic-stage2-binary";
    let att = attest_stage2_stage3_bytes(payload, payload).unwrap();
    assert!(att.fixpoint_matched);
    assert_eq!(att.stage2_blake3, att.stage3_blake3);
    assert_eq!(att.stage2_bytes, payload.len());
    assert_eq!(att.stage3_bytes, payload.len());

    // Negative control 1: empty artifact rejected.
    assert!(attest_stage2_stage3_bytes(b"", payload).is_err());
    assert!(attest_stage2_stage3_bytes(payload, b"").is_err());

    // Negative control 2: 1-byte divergence rejected fail-closed.
    let mut tampered = payload.to_vec();
    let last = tampered.len() - 1;
    tampered[last] ^= 0x01;
    let err = attest_stage2_stage3_bytes(payload, &tampered).unwrap_err();
    assert!(matches!(err, PureZedBeError::ElfAuditFailed(_)));

    // File + sidecar round-trip and tamper detection.
    let dir = make_temp_dir("tool02_fixpoint");
    let s2 = dir.join("stage2");
    let s3 = dir.join("stage3");
    fs::write(&s2, payload).unwrap();
    fs::write(&s3, payload).unwrap();

    let file_att = attest_stage2_stage3_files(&s2, &s3).unwrap();
    assert_eq!(file_att, att);
    let sidecar = write_fixpoint_attestation_sidecar(&s2, &file_att).unwrap();
    assert!(sidecar.is_file());
    let verified = verify_fixpoint_sidecar(&s2).unwrap();
    assert_eq!(verified, file_att);

    // Mutate binary after sidecar -> fail closed.
    fs::write(&s2, &tampered).unwrap();
    assert!(verify_fixpoint_sidecar(&s2).is_err());

    // Malformed sidecar -> fail closed.
    fs::write(&s2, payload).unwrap();
    fs::write(&sidecar, "garbage\n").unwrap();
    assert!(verify_fixpoint_sidecar(&s2).is_err());

    // Missing `fixpoint=verified` -> fail closed.
    fs::write(
        &sidecar,
        format!(
            "stage2_blake3={}\nstage3_blake3={}\n",
            att.stage2_blake3, att.stage3_blake3
        ),
    )
    .unwrap();
    assert!(verify_fixpoint_sidecar(&s2).is_err());
    let missing = dir.join("does_not_exist");
    assert!(attest_stage2_stage3_files(&missing, &s3).is_err());
    assert!(attest_stage2_stage3_files(&s2, &missing).is_err());
    assert!(verify_fixpoint_sidecar(&missing).is_err());
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn tool03_cross_target_rejects_dynamic_inputs_and_allows_closed_build_env() {
    let dir = make_temp_dir("tool03_cross");
    let session = CrossLinkerSession::load().unwrap();
    let cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::Aarch64Macos);

    // 1. Dynamic `m.args` must fail closed on non-WASM cross targets.
    let dyn_args = dir.join("dyn_args.zed");
    fs::write(&dyn_args, "main(m: MainArgs) -> int {\n  m.args.len\n}\n").unwrap();
    let err_args =
        build_cross_target_with_session(&session, &dyn_args, &dir.join("out_args"), &cfg)
            .unwrap_err();
    assert!(
        matches!(err_args, PureZedBeError::UnsupportedTargetFormat(_)),
        "expected UnsupportedTargetFormat for dynamic `m.args`, got: {err_args:?}"
    );

    // 2. Dynamic `@foreign` must fail closed on non-WASM cross targets.
    let dyn_foreign = dir.join("dyn_foreign.zed");
    fs::write(
        &dyn_foreign,
        "@foreign(\"c\", \"my_ext\")\nmy_ext: (x: i64) -> i64;\nmain() -> int = 0;\n",
    )
    .unwrap();
    let err_foreign =
        build_cross_target_with_session(&session, &dyn_foreign, &dir.join("out_foreign"), &cfg)
            .unwrap_err();
    assert!(
        matches!(err_foreign, PureZedBeError::UnsupportedTargetFormat(_)),
        "expected UnsupportedTargetFormat for `@foreign`, got: {err_foreign:?}"
    );

    // 3. Closed input-free program succeeds cleanly.
    let closed = dir.join("closed.zed");
    fs::write(&closed, "main() -> int = 42;\n").unwrap();
    let out =
        build_cross_target_with_session(&session, &closed, &dir.join("out_closed"), &cfg).unwrap();
    assert!(out.size_bytes > 0);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn spec03_int_f64_truncates_and_not_finite_4way_parity() {
    let src = "\
check_trunc() -> int = int(9.9) else #notFinite -> -999;
check_neg() -> int = int(-9.9) else #notFinite -> -999;
check_nan() -> int = int(0.0 / 0.0) else #notFinite -> 777;
main() -> int = check_trunc() * 10000 + check_neg() * 100 + check_nan();
";
    let res = verify_native_parity("spec03.zed", src, &OracleConfig::default()).unwrap();
    // 9 * 10000 + (-9) * 100 + 777 = 89877
    assert_eq!(res.kernel_canonical, "int:89877");
    assert_eq!(res.jit_pre_pe_canonical, "int:89877");
    assert_eq!(res.jit_post_pe_canonical, "int:89877");
    assert_eq!(res.aot_canonical, "int:89877");
    assert!(res.aot_size_bytes < 1_048_576);
}

#[test]
fn spec04_duplicate_map_literal_keys_rejected_and_distinct_4way() {
    let dup_cases = [
        (
            "str",
            "main() -> int { m = { \"a\" -> 1, \"a\" -> 2 }; 0 }\n",
        ),
        ("int", "main() -> int { m = { 1 -> 10, 1 -> 20 }; 0 }\n"),
        (
            "hex_dec",
            "main() -> int { m = { 0x10 -> 1, 16 -> 2 }; 0 }\n",
        ),
        ("neg_int", "main() -> int { m = { -5 -> 1, -5 -> 2 }; 0 }\n"),
        (
            "bool",
            "main() -> int { m = { true -> 1, true -> 2 }; 0 }\n",
        ),
        ("atom", "main() -> int { m = { #k -> 1, #k -> 2 }; 0 }\n"),
    ];
    for (label, src) in dup_cases {
        let unit = compile_dot(src);
        let codes = diag_codes(&unit);
        assert!(
            codes.iter().any(|c| c == "E_DUP_MAP_KEY"),
            "case `{label}` must emit E_DUP_MAP_KEY, got: {codes:?}"
        );
    }

    // Positive control: distinct literal keys pass 4-way parity.
    let ok_src = "\
main() -> int {
  m = { \"a\" -> 10, \"b\" -> 20, \"c\" -> 12 };
  a = m[\"a\"] else #notFound -> 0;
  b = m[\"b\"] else #notFound -> 0;
  c = m[\"c\"] else #notFound -> 0;
  a + b + c
}
";
    let res = verify_native_parity("spec04_ok.zed", ok_src, &OracleConfig::default()).unwrap();
    assert_eq!(res.kernel_canonical, "int:42");
    assert_eq!(res.aot_canonical, "int:42");
}

#[test]
fn chk_s08_cryptosafe_sec73_rejects_all_vectors_and_allows_safe_ops() {
    let cases = [
        (
            "non_const_div",
            "@cryptosafe\nf(s: int[0..=255] with taint(#secret), d: int[1..=255]) -> int[0..=255] = s div d;\n",
            E_CRYPTOSAFE_SECRET_DIV,
        ),
        (
            "non_const_mod",
            "@cryptosafe\nf(s: int[0..=255] with taint(#secret), d: int[1..=255]) -> int[0..=255] = s mod d;\n",
            E_CRYPTOSAFE_SECRET_DIV,
        ),
        (
            "float_div",
            "@cryptosafe\nf(s: f64 with taint(#secret)) -> f64 = s / 2.0;\n",
            E_CRYPTOSAFE_SECRET_DIV,
        ),
        (
            "secret_pow",
            "@cryptosafe\nf(s: int[0..=7] with taint(#secret)) -> int[0..=255] = 2 ^ s;\n",
            E_CRYPTOSAFE_SECRET_DIV,
        ),
        (
            "secret_float_arith",
            "@cryptosafe\nf(s: f64 with taint(#secret)) -> f64 = s + 1.0;\n",
            E_CRYPTOSAFE_SECRET_FLOAT,
        ),
        (
            "secret_float_conv",
            "@cryptosafe\nf(s: int[0..=255] with taint(#secret)) -> f64 = f64(s);\n",
            E_CRYPTOSAFE_SECRET_FLOAT,
        ),
        (
            "secret_foreign",
            "@foreign(\"c\", \"ext_fn\")\next_fn: (x: int[0..=255]) -> int[0..=255];\n\
             @cryptosafe\nf(s: int[0..=255] with taint(#secret)) -> int[0..=255] = ext_fn(s);\n",
            E_CRYPTOSAFE_SECRET_FOREIGN,
        ),
        (
            "secret_port_push",
            "@cryptosafe\nf(m: MainArgs, s: int[0..=255] with taint(#secret)) -> int {\n  m.stdout <- str(s);\n  0\n}\n",
            E_CRYPTOSAFE_SECRET_PORT,
        ),
        (
            "secret_for_bound",
            "@cryptosafe\nf(s: int[0..=16] with taint(#secret)) -> [int] = for i in 0..<s { i };\n",
            E_CRYPTOSAFE_SECRET_LOOP,
        ),
        (
            "secret_for_where",
            "@cryptosafe\nf(s: int[0..=16] with taint(#secret)) -> [int] = for i in 0..<8 where i == s { i };\n",
            E_CRYPTOSAFE_SECRET_LOOP,
        ),
        (
            "secret_port_method",
            "@cryptosafe\nf(m: MainArgs, s: int[0..=255] with taint(#secret)) -> int { _ = m.write(s); 0 }\n",
            E_CRYPTOSAFE_SECRET_PORT,
        ),
        (
            "secret_alloc_method",
            "@cryptosafe\nf(xs: [int], s: int[0..=7] with taint(#secret)) -> [int] = xs.patch(s, 0);\n",
            E_CRYPTOSAFE_SECRET_ALLOC,
        ),
        (
            "secret_set_key",
            "@cryptosafe\nf(s: int[0..=255] with taint(#secret)) -> {int[0..=255]} = { s };\n",
            E_CRYPTOSAFE_SECRET_ALLOC,
        ),
        (
            "secret_map_key",
            "@cryptosafe\nf(s: int[0..=255] with taint(#secret)) -> {int[0..=255] -> int[0..=1]} = { s -> 1 };\n",
            E_CRYPTOSAFE_SECRET_ALLOC,
        ),
    ];

    for (label, src, expected_code) in cases {
        let unit = compile_dot(src);
        let codes = diag_codes(&unit);
        assert!(
            codes.iter().any(|c| c == expected_code),
            "case `{label}` expected `{expected_code}`, got: {codes:?}"
        );
    }

    // Positive controls: constant-divisor `div`/`mod` (§7.4(2)) allowed!
    let ok_const_div = compile_dot(
        "@foreign(\"c\", \"cs_ext\")\n@cryptosafe\ncs_ext: (x: i64) -> i64;\n@cryptosafe\nf(s: int[0..=255] with taint(#secret)) -> int = (s div 7) + (s div -3) + (s mod 16);\n",
    );
    let ok_codes = diag_codes(&ok_const_div);
    assert!(
        !ok_codes.iter().any(|c| c == E_CRYPTOSAFE_SECRET_DIV),
        "constant-divisor div/mod must remain legal per §7.4(2), got: {ok_codes:?}"
    );
}
