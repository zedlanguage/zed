//! Verification suite for the pure-Zed self-host port of `crates/zed-driver/src/` Shard 2
//! (`live_patch.rs .. workspace_loader.rs`, 63 mirrored files under `zed/selfhost/driver/`).
//!
//! Covers:
//! 1. Per-file hygiene, `CanonFmt(DotAssign)` idempotence and AST preservation.
//! 2. Exact 63/63 `Mirrors:` coverage and 100% transitive reachability from `shard2.zed` & `tests_s2/`.
//! 3. Grouped zero-diagnostic DotAssign typechecks across every Shard 2 module.
//! 4. Live Rust-vs-Zed differential parity against `zed_driver::*` (`live_patch`, `oracle/errs_norm` &
//!    `wire_norm`, `rpc_split`, `unit_link`, `value_codec`).
//! 5. Live `.zed` source-mutation negative control proving differential tests catch real regressions.
//! 6. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` debug bytes, `0` RPATH, `0` compiler symbols, `live_objects() == 0`).

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_driver_s2/helpers.rs"]
mod helpers;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::Path;

use helpers::{
    DriverOracle, SHARD2_RUST_FILES, TestRes, assert_4way_and_elf, bytes_val, check_file_hygiene,
    driver_dir, driver_module, run_mutated_jit, run_staged_jit, shard2_zed_files,
    typecheck_modules,
};
use zed_driver::SyntaxMode;
use zed_driver::live_patch::{
    ChangeCheckpoint, CodeTier, FnPatchSpec, FnSlotId, LiveCodeTable, LivePatchCap,
    compute_body_alpha_hash, compute_code_page_digest, compute_sig_hash,
};
use zed_driver::oracle::{normalize_any_canon, normalize_errs_set_canonical};
use zed_driver::rpc_split::{
    RpcFrameKind, RpcWireFrame, RpcWireSchemaDigest, decode_wire_frame_bounded, encode_wire_frame,
};
use zed_driver::value_codec::values_bit_identical;
use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_rt::PortCaps;
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

const TC_GROUPS: usize = 6;

fn check_canon_fmt(rel: &str, src: &str) -> TestRes {
    let mode = SyntaxMode::DotAssign;
    let mut int1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
    assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
    let canon = format_source_canonical_with_mode(FileId(0), src, mode)?;
    let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
    assert_eq!(
        canon.formatted, again.formatted,
        "{rel}: CanonFmt not idempotent"
    );
    let mut int2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &canon.formatted, &mut int2, mode);
    assert!(p2.errors.is_empty(), "{rel}: formatted: {:?}", p2.errors);
    check_modules_structurally_equal_with_mode(
        &p1.arena,
        &int1,
        &p1.top_decls,
        &p2.arena,
        &int2,
        &p2.top_decls,
        mode,
    )
    .map_err(|m| format!("{rel}: AST drift after CanonFmt: {m:?}"))?;
    assert!(!canon.changed, "{rel}: CanonFmt drift");
    Ok(())
}

fn extract_driver_imports(src: &str, out: &mut BTreeSet<String>) {
    for line in src.lines() {
        let trimmed = line.trim().trim_start_matches('"');
        let Some(rest) = trimmed.strip_prefix("import ") else {
            continue;
        };
        let Some(after) = rest.strip_prefix("driver.") else {
            continue;
        };
        let end = after
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
            .unwrap_or(after.len());
        let raw = after[..end].trim_end_matches('.');
        if !raw.is_empty() {
            out.insert(format!("driver.{raw}"));
        }
    }
}

#[test]
fn every_shard2_file_meets_hygiene_and_canon_fmt() -> TestRes {
    let base = driver_dir();
    let files = shard2_zed_files()?;
    assert!(
        files.len() >= SHARD2_RUST_FILES.len(),
        "expected >= {} Shard 2 .zed files, found {}",
        SHARD2_RUST_FILES.len(),
        files.len()
    );
    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        check_file_hygiene(&rel, &src);
        check_canon_fmt(&rel, &src)?;
    }
    Ok(())
}

#[test]
fn exact_63_shard2_rust_files_are_mirrored_and_reachable() -> TestRes {
    let expected: BTreeSet<String> = SHARD2_RUST_FILES.iter().map(|s| (*s).to_owned()).collect();
    let src_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    for rel in &expected {
        assert!(src_root.join(rel).is_file(), "missing Rust source: {rel}");
    }
    let files = shard2_zed_files()?;
    let mut mirrored = BTreeSet::new();
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();
    for path in &files {
        let m = driver_module(path)?;
        let src = fs::read_to_string(path)?;
        let mut imps = BTreeSet::new();
        extract_driver_imports(&src, &mut imps);
        edges.insert(m.clone(), imps);
        all_mods.insert(m);
        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rel) = tok.strip_prefix("crates/zed-driver/src/") {
                    mirrored.insert(rel.trim_end_matches('.').to_owned());
                }
            }
        }
    }
    let missing: Vec<_> = expected.difference(&mirrored).collect();
    assert!(missing.is_empty(), "missing Mirrors: {missing:?}");
    let extra: Vec<_> = mirrored.difference(&expected).collect();
    assert!(extra.is_empty(), "unexpected Mirrors: {extra:?}");

    let mirrored_mods: BTreeSet<String> = expected
        .iter()
        .map(|r| format!("driver.{}", r.trim_end_matches(".rs").replace('/', ".")))
        .collect();
    for roots in [
        vec!["driver.shard2".to_owned()],
        all_mods
            .iter()
            .filter(|m| m.starts_with("driver.tests_s2."))
            .cloned()
            .collect(),
    ] {
        let mut visited = BTreeSet::new();
        let mut queue = VecDeque::new();
        for r in roots {
            if visited.insert(r.clone()) {
                queue.push_back(r);
            }
        }
        while let Some(cur) = queue.pop_front() {
            if let Some(nxts) = edges.get(&cur) {
                for n in nxts {
                    if all_mods.contains(n) && visited.insert(n.clone()) {
                        queue.push_back(n.clone());
                    }
                }
            }
        }
        let unreached: Vec<_> = mirrored_mods.difference(&visited).collect();
        assert!(
            unreached.is_empty(),
            "unreached Shard 2 modules: {unreached:?}"
        );
    }
    Ok(())
}

fn typecheck_group(group: usize) -> TestRes {
    let files = shard2_zed_files()?;
    let per = files.len().div_ceil(TC_GROUPS);
    let lo = (group * per).min(files.len());
    let hi = ((group + 1) * per).min(files.len());
    typecheck_modules(&format!("s2_tc{group}"), &files[lo..hi])
}

macro_rules! tc_tests {
    ($($name:ident => $g:expr;)*) => { $(#[test] fn $name() -> TestRes { typecheck_group($g) })* };
}

tc_tests! {
    typecheck_shard2_group_0 => 0;
    typecheck_shard2_group_1 => 1;
    typecheck_shard2_group_2 => 2;
    typecheck_shard2_group_3 => 3;
    typecheck_shard2_group_4 => 4;
    typecheck_shard2_group_5 => 5;
}

#[test]
fn differential_live_patch_digests_diff_and_recovery() -> TestRes {
    let glue = r#"//! Differential glue for `driver.live_patch.*`.
import driver.tests_s2.probe_live_patch.{
  probe_lp_alpha_hash,
  probe_lp_diff_checkpoints,
  probe_lp_full_reach,
  probe_lp_page_digest,
  probe_lp_recovery_tiers,
  probe_lp_sig_hash,
};

/// Entry point.
main() -> int = probe_lp_full_reach();
"#;
    let oracle = DriverOracle::compile(
        "diff_lp",
        glue,
        &[
            "probe_lp_sig_hash",
            "probe_lp_alpha_hash",
            "probe_lp_page_digest",
            "probe_lp_diff_checkpoints",
            "probe_lp_recovery_tiers",
            "probe_lp_full_reach",
        ],
        false,
    )?;

    // 1. Exact BLAKE3 digest parity vs Rust `zed_driver::live_patch::*`.
    for (sig, r, w, out_cap) in [
        ("f:(int)->int", false, false, false),
        ("log:(Utf8String)->Unit", false, true, true),
    ] {
        let caps = PortCaps {
            stdout: out_cap,
            ..PortCaps::deny_all()
        };
        let want = compute_sig_hash(sig, r, w, &caps).to_hex();
        let got = oracle.call_str(
            "probe_lp_sig_hash",
            &[
                Value::Str(sig.to_owned()),
                Value::Bool(r),
                Value::Bool(w),
                Value::Bool(out_cap),
            ],
        )?;
        assert_eq!(got, want, "compute_sig_hash drift for {sig}");
    }

    let ir = [1u8, 2, 3, 250, 0, 42];
    let want_alpha = compute_body_alpha_hash(&ir);
    assert_eq!(
        oracle.call_str("probe_lp_alpha_hash", &[bytes_val(&ir)])?,
        want_alpha.to_hex()
    );
    let want_page = compute_code_page_digest(FnSlotId(7), 3, want_alpha).to_hex();
    assert_eq!(
        oracle.call_str(
            "probe_lp_page_digest",
            &[
                Value::Int(Int::from(7)),
                Value::Int(Int::from(3)),
                bytes_val(&ir)
            ]
        )?,
        want_page
    );

    // 2. Reactive 3-checkpoint diff parity against Rust `LiveCodeTable::apply_reactive_specs`.
    let caps = PortCaps::deny_all();
    let cap = LivePatchCap::new(caps.clone(), true);
    let s1 = compute_sig_hash("f:(int)->int", false, false, &caps);
    let s2 = compute_sig_hash("f:(int)->bool", false, false, &caps);
    let sc = compute_sig_hash("g:(int)->int", false, false, &caps);
    let a1 = compute_body_alpha_hash(&[1]);
    let a2 = compute_body_alpha_hash(&[2]);
    let ac1 = compute_body_alpha_hash(&[10]);
    let ac2 = compute_body_alpha_hash(&[20]);
    let mut tbl = LiveCodeTable::new();
    let f_spec = FnPatchSpec {
        name: "f".to_owned(),
        sig_hash: s1,
        alpha_hash: a1,
        verified_zir_digest: a1,
        tier: CodeTier::NativeCodePage,
        required_caps: caps.clone(),
        reads_external: false,
        writes_external: false,
        code_bytes: 64,
        callees: vec![],
    };
    let f_slot = tbl.live_add_fn(&cap, f_spec.clone())?;
    let g_slot = tbl.live_add_fn(
        &cap,
        FnPatchSpec {
            name: "g".to_owned(),
            sig_hash: sc,
            alpha_hash: ac1,
            verified_zir_digest: ac1,
            tier: CodeTier::NativeCodePage,
            required_caps: caps,
            reads_external: false,
            writes_external: false,
            code_bytes: 64,
            callees: vec![f_slot],
        },
    )?;
    let cp_code = |cp: ChangeCheckpoint| match cp {
        ChangeCheckpoint::AlphaCutoff => 0i64,
        ChangeCheckpoint::BodyOnlyCutoff => 1,
        ChangeCheckpoint::InterfaceDirtyCone => 2,
    };
    let p1 = tbl.apply_reactive_specs(&cap, &[(f_slot, f_spec.clone())], &|_, _| None)?;
    let mut f_body = f_spec;
    f_body.alpha_hash = a2;
    f_body.verified_zir_digest = a2;
    let p2 = tbl.apply_reactive_specs(&cap, &[(f_slot, f_body.clone())], &|_, _| None)?;
    let mut f_sig = f_body;
    f_sig.sig_hash = s2;
    let p3 = tbl.apply_reactive_specs(&cap, &[(f_slot, f_sig)], &|s, _| {
        (s == g_slot).then_some(ac2)
    })?;
    let want_diff = vec![
        cp_code(p1.checkpoint),
        cp_code(p2.checkpoint),
        cp_code(p3.checkpoint),
        p2.changed_slots.len() as i64,
        p3.changed_slots.len() as i64,
    ];
    assert_eq!(
        oracle.call_ints("probe_lp_diff_checkpoints", &[])?,
        want_diff
    );

    // 3. All 4 recovery tiers (0..=4) + zero leaks.
    assert_eq!(
        oracle.call_ints("probe_lp_recovery_tiers", &[])?,
        vec![0, 1, 2, 3, 4, 0]
    );
    Ok(())
}

#[test]
fn differential_oracle_wire_norm_and_value_codec() -> TestRes {
    let glue = r#"//! Differential glue for `oracle/*` and `value_codec*`.
import driver.tests_s2.probe_oracle.{
  probe_any_norm,
  probe_errs_norm,
  probe_oracle_full_reach,
  probe_value_codec_parity,
  probe_wire_norm_tuple_set_any,
};

/// Entry point.
main() -> int = probe_oracle_full_reach();
"#;
    let oracle = DriverOracle::compile(
        "diff_orc",
        glue,
        &[
            "probe_errs_norm",
            "probe_any_norm",
            "probe_wire_norm_tuple_set_any",
            "probe_value_codec_parity",
            "probe_oracle_full_reach",
        ],
        false,
    )?;

    let errs_cases = [
        "atom:9(map:{atom:1=>atom:1,atom:2(\"a\\\"}\")=>atom:2(\"a\\\"}\")})",
        "atom:9(map:{atom:9(map:{atom:3=>atom:3})=>atom:9(map:{atom:3=>atom:3})})",
        "atom:9(map:{atom:1=>int:99})",
        "str:\"atom:9(map:{atom:1=>atom:1})\"",
        "atom:9(map:{atom:1(str:\"café日本語\")=>atom:1(str:\"café日本語\")})",
    ];
    for c in errs_cases {
        let want = normalize_errs_set_canonical(c, 9);
        let got = oracle.call_str(
            "probe_errs_norm",
            &[Value::Str(c.to_owned()), Value::Int(Int::from(9))],
        )?;
        assert_eq!(got, want, "normalize_errs_set_canonical drift on `{c}`");
    }

    for c in [
        "set:{int:1,int:2}",
        "array:[int:1,set:{}]",
        "tuple:(str:\"set:{x}\",set:{int:3})",
    ] {
        let want = normalize_any_canon(c);
        let got = oracle.call_str("probe_any_norm", &[Value::Str(c.to_owned())])?;
        assert_eq!(got, want, "normalize_any_canon drift on `{c}`");
    }

    // Per-path typed normalization preserves exact `set:{int:1}` sibling while normalizing `Any` sibling.
    let typed_in = "tuple:(set:{int:1},array:[int:2])";
    let typed_got = oracle.call_str(
        "probe_wire_norm_tuple_set_any",
        &[Value::Str(typed_in.to_owned()), Value::Int(Int::from(9))],
    )?;
    assert_eq!(typed_got, "tuple:(set:{int:1},tuple:(int:2))");

    // Bit-exact `values_bit_identical` (-0.0 != +0.0, NaN == NaN).
    let neg0 = Value::F64(CanonF64::new(-0.0));
    let pos0 = Value::F64(CanonF64::new(0.0));
    let nan1 = Value::F64(CanonF64::new(f64::NAN));
    let nan2 = Value::F64(CanonF64::new(f64::NAN));
    let want_vc = vec![
        i64::from(values_bit_identical(&neg0, &pos0)),
        i64::from(values_bit_identical(&nan1, &nan2)),
        1,
        1,
        1,
    ];
    assert_eq!(oracle.call_ints("probe_value_codec_parity", &[])?, want_vc);
    Ok(())
}

#[test]
fn differential_rpc_split_frame_and_unit_link() -> TestRes {
    let glue = r#"//! Differential glue for `rpc_split.*` and `unit_link*`.
import driver.tests_s2.probe_rpc_split.{
  probe_rpc_codegen_escape,
  probe_rpc_decode_frame,
  probe_rpc_encode_frame,
  probe_rpc_full_reach,
  probe_rpc_sanitize,
};
import driver.tests_s2.probe_unit_link.{
  probe_ul_demangle,
  probe_ul_frontier_diamond,
  probe_ul_fs_edits,
  probe_ul_full_reach,
  probe_ul_shims_and_interp,
};

/// Entry point.
main() -> int = probe_rpc_full_reach() * probe_ul_full_reach();
"#;
    let oracle = DriverOracle::compile(
        "diff_rpc_ul",
        glue,
        &[
            "probe_rpc_encode_frame",
            "probe_rpc_decode_frame",
            "probe_rpc_codegen_escape",
            "probe_rpc_sanitize",
            "probe_ul_demangle",
            "probe_ul_fs_edits",
            "probe_ul_shims_and_interp",
            "probe_ul_frontier_diamond",
            "probe_rpc_full_reach",
            "probe_ul_full_reach",
        ],
        false,
    )?;

    // Exact byte-for-byte wire frame parity vs Rust `zed_driver::rpc_split::encode_wire_frame`.
    let seed = "diff-rpc-seed";
    let digest = RpcWireSchemaDigest(*Hasher::hash_str(Domain::Cert, seed).as_bytes());
    let payload = b"get apple";
    let rust_frame = RpcWireFrame {
        kind: RpcFrameKind::Request,
        nonce: 42,
        schema_digest: digest,
        route_id: "api.answer".to_owned(),
        payload: payload.to_vec(),
    };
    let rust_wire = encode_wire_frame(&rust_frame)?;
    let zed_wire = oracle.call_ints(
        "probe_rpc_encode_frame",
        &[
            Value::Int(Int::from(42)),
            Value::Str("api.answer".to_owned()),
            bytes_val(payload),
            Value::Str(seed.to_owned()),
        ],
    )?;
    let rust_wire_i64: Vec<i64> = rust_wire.iter().map(|&b| i64::from(b)).collect();
    assert_eq!(zed_wire, rust_wire_i64, "RPC wire frame byte mismatch");

    let decoded_ok = decode_wire_frame_bounded(&rust_wire, 64)?;
    assert_eq!(
        oracle.call_ints(
            "probe_rpc_decode_frame",
            &[bytes_val(&rust_wire), Value::Int(Int::from(64))]
        )?,
        vec![1, decoded_ok.nonce as i64, decoded_ok.payload.len() as i64]
    );
    // Reject oversized frame fail-closed.
    assert!(decode_wire_frame_bounded(&rust_wire, 2).is_err());
    assert_eq!(
        oracle.call_ints(
            "probe_rpc_decode_frame",
            &[bytes_val(&rust_wire), Value::Int(Int::from(2))]
        )?,
        vec![0, 0, 0]
    );
    // Reject tampered checksum fail-closed.
    let mut tampered = rust_wire;
    if let Some(last) = tampered.last_mut() {
        *last ^= 0x01;
    }
    assert!(decode_wire_frame_bounded(&tampered, 64).is_err());
    assert_eq!(
        oracle.call_ints(
            "probe_rpc_decode_frame",
            &[bytes_val(&tampered), Value::Int(Int::from(64))]
        )?,
        vec![0, 0, 0]
    );

    assert_eq!(
        oracle.call_str(
            "probe_rpc_codegen_escape",
            &[
                Value::Str("a\"b\\$c\nd".to_owned()),
                Value::Str("9api.Answer".to_owned()),
            ]
        )?,
        "a\\\"b\\\\\\$c d|r9api_answer"
    );
    assert_eq!(
        oracle.call_str(
            "probe_ul_demangle",
            &[Value::Str(
                "type error in `__zed_u12_pub_foo` and `__zed_ov3_bar`".to_owned()
            )]
        )?,
        "type error in `foo` and `bar`"
    );
    assert_eq!(
        oracle.call_str("probe_ul_fs_edits", &[])?,
        "aLONGef|ok|libzed.src.core.a|libzed.src.math.b"
    );
    assert_eq!(
        oracle.call_str("probe_ul_shims_and_interp", &[])?,
        "ok|ok|\"hi\\n\\$\\\"\\\\\""
    );
    assert_eq!(
        oracle.call_ints("probe_ul_frontier_diamond", &[])?,
        vec![3, 2, 2, 0, 1, 1, 2]
    );
    assert_eq!(
        oracle.call_int(
            "probe_rpc_sanitize",
            &[
                Value::Str("api.answer".to_owned()),
                Value::Str("apple".to_owned()),
                Value::Int(Int::from(3)),
            ]
        )?,
        1
    );
    assert_eq!(
        oracle.call_int(
            "probe_rpc_sanitize",
            &[
                Value::Str("api.answer".to_owned()),
                Value::Str("apple".to_owned()),
                Value::Int(Int::from(-1)),
            ]
        )?,
        0
    );
    Ok(())
}

#[test]
fn mutation_negative_control_detects_live_zed_regression() -> TestRes {
    let entry = r#"//! Mutation negative control entry for `driver.rpc_split.frame`.
import driver.tests_s2.probe_rpc_split.{probe_rpc_encode_frame};

/// Returns the wire framing protocol version byte (`wire[4]`).
main() -> int {
  bs = probe_rpc_encode_frame(1, "api.answer", [97], "mut-seed");
  bs[4] else #outOfBounds -> -1
}
"#;
    let baseline = run_staged_jit("mut_s2_base", entry)?;
    assert_eq!(baseline, "2");
    let mutated = run_mutated_jit(
        "mut_s2_flipped",
        entry,
        "rpc_split/frame.zed",
        "rpc_wire_version() -> int = 2;",
        "rpc_wire_version() -> int = 9;",
    )?;
    assert_eq!(mutated, "9");
    assert_ne!(baseline, mutated, "mutation must alter observed JIT result");
    Ok(())
}

#[test]
fn four_way_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    // 1. Full-shard staged JIT reachability verification across all 63 mirrored Shard 2 modules.
    let full_entry = r#"//! Full-shard JIT reachability entry across all 7 Shard 2 subsystem probes.
import driver.shard2.{driver_shard2_smoke};
import driver.tests_s2.probe_live_patch.{probe_lp_full_reach};
import driver.tests_s2.probe_oracle.{probe_oracle_full_reach};
import driver.tests_s2.probe_rpc_split.{probe_rpc_full_reach};
import driver.tests_s2.probe_unit_link.{probe_ul_full_reach};
import driver.tests_s2.probe_workflow.{probe_wf_pins_and_replay, probe_wf_tooling_and_discharge};

/// Entry point returning all 7 subsystem reachability probe flags (expected `[1, 1, 1, 1, 1, 1, 1]`).
main() -> [int] = [
  driver_shard2_smoke(),
  probe_lp_full_reach(),
  probe_oracle_full_reach(),
  probe_rpc_full_reach(),
  probe_ul_full_reach(),
  probe_wf_pins_and_replay(),
  probe_wf_tooling_and_discharge(),
];
"#;
    let oracle = DriverOracle::compile("driver_s2_full_jit", full_entry, &["main"], false)?;
    let full_flags = oracle.call_ints("main", &[])?;
    assert_eq!(
        full_flags,
        vec![1, 1, 1, 1, 1, 1, 1],
        "full-shard JIT reachability probes failed: {full_flags:?}"
    );

    // 2. Focused 4-way differential + `< 1 MB` stripped standalone AOT ELF audit across core
    //    Shard 2 subsystems (`live_patch`, `oracle`, `rpc_split`, `unit_link`, `unit_link_map`).
    let aot_entry = r#"//! 4-way differential + `< 1 MB` stripped AOT ELF probe for core Shard 2 subsystems.
import driver.live_patch.digest.{compute_body_alpha_hash, compute_sig_hash};
import driver.oracle.errs_norm.{normalize_any_canon, normalize_errs_set_canonical};
import driver.rpc_split.frame.{RpcWireFrame, decode_wire_frame_bounded, encode_wire_frame};
import driver.rpc_split.types.{RpcWireSchemaDigest};
import driver.s2_core.types.{port_caps_deny_all};
import driver.unit_link.frontier.{compute_import_frontiers};
import driver.unit_link_map.{demangle_linker_text};
import hash.hasher.{hasher_hash_str};

/// Entry point summing 7 core Shard 2 subsystem checks (expected `7`).
main() -> int {
  h1 = compute_sig_hash("f:(int)->int", false, false, port_caps_deny_all()).to_hex.byte_len == 64;
  h2 = compute_body_alpha_hash([1, 2, 3]).to_hex.byte_len == 64;
  o1 = normalize_errs_set_canonical("atom:9(map:{atom:1=>atom:1})", 9) == "atom:9(set:{atom:1})";
  o2 = normalize_any_canon("set:{int:1}") == "map:{int:1=>int:1}";
  dig = RpcWireSchemaDigest(digest: hasher_hash_str(#cert, "aot-seed"));
  fr = RpcWireFrame(kind: #rfRequest, nonce: 7, schema_digest: dig, route_id: "api.ok", payload: [65, 66]);
  r1 = match encode_wire_frame(fr) {
    #err(_) -> false,
    #ok(wire) -> match decode_wire_frame_bounded(wire, 64) {
      #err(_) -> false,
      #ok(dec) -> dec.nonce == 7 && dec.payload.len == 2,
    },
  };
  u1 = compute_import_frontiers(2, [0, 1], [[], [0]], 2).batches.len == 2;
  u2 = demangle_linker_text("__zed_u1_pub_foo") == "foo";
  (if h1 then 1 else 0)
    + (if h2 then 1 else 0)
    + (if o1 then 1 else 0)
    + (if o2 then 1 else 0)
    + (if r1 then 1 else 0)
    + (if u1 then 1 else 0)
    + (if u2 then 1 else 0)
}
"#;
    assert_4way_and_elf("driver_s2_aot", aot_entry, "7")
}
