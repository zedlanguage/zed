//! Untrusted PGO binary/text codec round-trip, adversarial fail-closed rejection,
//! and 4-way differential semantic invariance parity (`< 1 MB` stripped AOT ELF).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::oracle::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_opt::pgo_profile::{
    BranchHint, InlineDecision, MAX_PGO_BYTES, MAX_PGO_EDGES_PER_FN, MAX_PGO_FUNCTIONS, PGO_MAGIC,
    PgoLoadError, UntrustedPgoProfile, build_pgo_advisory_plan, encode_pgo_binary, encode_pgo_text,
    fnv1a_64, load_untrusted_pgo_or_empty, parse_untrusted_pgo_binary, parse_untrusted_pgo_text,
};

type TestRes = Result<(), Box<dyn Error>>;

const SRC_PGO_INVARIANCE_4WAY: &str = r#"
score_branch(x: int) -> int = if x > 10 { x * 3 + 7 } else { x * 2 + 1 };

accum(n: int) -> int = loop i {
  initial acc: int = 0;
  while i < n;
  acc' = acc + score_branch(i);
  acc'
};

main() -> int = accum(24);
"#;

#[test]
fn pgo_codec_heuristics_adversarial_rejection_and_4way_parity() -> TestRes {
    let mut prof = UntrustedPgoProfile::empty();
    prof.record_entry(1, 1000);
    prof.record_edge(1, 10, 11, 900);
    prof.record_edge(1, 10, 12, 100);
    prof.record_edge(1, 20, 21, 100);
    prof.record_edge(1, 20, 22, 900);
    prof.record_edge(1, 30, 31, 500);
    prof.record_edge(1, 30, 32, 500);
    prof.record_call(1, 50, 800);
    prof.record_entry(2, 50);

    let bin = encode_pgo_binary(&prof);
    assert_eq!(parse_untrusted_pgo_binary(&bin)?, prof);
    let txt = encode_pgo_text(&prof);
    assert_eq!(
        parse_untrusted_pgo_text(&format!("{txt}\n# comment line\n"))?,
        prof
    );

    assert_eq!(
        prof.branch_probability(1, 10, 11, 12),
        BranchHint::LikelyTrue(900)
    );
    assert_eq!(
        prof.branch_probability(1, 20, 21, 22),
        BranchHint::LikelyFalse(100)
    );
    assert_eq!(prof.branch_probability(1, 30, 31, 32), BranchHint::Neutral);
    assert_eq!(prof.branch_probability(1, 99, 1, 2), BranchHint::Neutral);
    assert_eq!(
        prof.branch_probability(999, 10, 11, 12),
        BranchHint::Neutral
    );

    assert_eq!(
        prof.inline_priority(1, 50, 16, 32, 500),
        InlineDecision::BoostInline
    );
    assert_eq!(
        prof.inline_priority(1, 50, 64, 32, 500),
        InlineDecision::ColdDefer
    );
    assert_eq!(
        prof.inline_priority(1, 99, 8, 32, 500),
        InlineDecision::ColdDefer
    );
    assert_eq!(
        prof.inline_priority(2, 99, 8, 32, 500),
        InlineDecision::DefaultPolicy
    );
    assert_eq!(
        prof.inline_priority(999, 50, 8, 32, 500),
        InlineDecision::DefaultPolicy
    );

    assert_eq!(prof.layout_hot_order(1, &[12, 11, 22]), vec![11, 22, 12]);
    assert_eq!(prof.layout_hot_order(999, &[3, 1, 2]), vec![3, 1, 2]);

    let plan = build_pgo_advisory_plan(
        &prof,
        &[(1, 10, 11, 12), (1, 20, 21, 22)],
        &[(1, 50, 16), (1, 99, 8)],
        32,
        500,
    );
    assert_eq!(plan.hot_fn_order, vec![1, 2]);
    assert_eq!(plan.branch_hints[&(1, 10)], BranchHint::LikelyTrue(900));
    assert_eq!(plan.inline_decisions[&(1, 50)], InlineDecision::BoostInline);

    let huge = vec![0u8; MAX_PGO_BYTES + 1];
    let e_huge = parse_untrusted_pgo_binary(&huge).unwrap_err();
    assert!(matches!(e_huge, PgoLoadError::InputTooLarge(..)));
    assert!(!e_huge.to_string().is_empty());
    assert!(matches!(
        parse_untrusted_pgo_text(&"a".repeat(MAX_PGO_BYTES + 1)),
        Err(PgoLoadError::InputTooLarge(..))
    ));

    let e_magic = parse_untrusted_pgo_binary(b"NOPE").unwrap_err();
    assert_eq!(e_magic, PgoLoadError::InvalidMagic);
    assert!(!e_magic.to_string().is_empty());
    assert_eq!(
        parse_untrusted_pgo_text("").unwrap_err(),
        PgoLoadError::InvalidMagic
    );
    assert_eq!(
        parse_untrusted_pgo_text("BAD HEADER\n").unwrap_err(),
        PgoLoadError::InvalidMagic
    );

    let mut bad_ver = bin.clone();
    bad_ver[4..6].copy_from_slice(&99u16.to_le_bytes());
    let e_ver = parse_untrusted_pgo_binary(&bad_ver).unwrap_err();
    assert_eq!(e_ver, PgoLoadError::UnsupportedVersion(99));
    assert!(e_ver.to_string().contains("99"));

    let mut bad_ck = bin.clone();
    if let Some(last) = bad_ck.last_mut() {
        *last ^= 0x55;
    }
    let e_ck = parse_untrusted_pgo_binary(&bad_ck).unwrap_err();
    assert!(matches!(e_ck, PgoLoadError::ChecksumMismatch(..)));
    assert!(!e_ck.to_string().is_empty());

    let mut trail_payload = bin[16..].to_vec();
    trail_payload.push(0xAA);
    let mut trail_bin = Vec::new();
    trail_bin.extend_from_slice(PGO_MAGIC);
    trail_bin.extend_from_slice(&1u16.to_le_bytes());
    trail_bin.extend_from_slice(&0u16.to_le_bytes());
    trail_bin.extend_from_slice(&fnv1a_64(&trail_payload).to_le_bytes());
    trail_bin.extend_from_slice(&trail_payload);
    let e_trail = parse_untrusted_pgo_binary(&trail_bin).unwrap_err();
    assert_eq!(e_trail, PgoLoadError::TruncatedOrTrailing);
    assert!(!e_trail.to_string().is_empty());

    for (payload, expected_kind) in [
        (
            ((MAX_PGO_FUNCTIONS as u32) + 1).to_le_bytes().to_vec(),
            "functions",
        ),
        (
            [
                1u32.to_le_bytes().as_slice(),
                0u32.to_le_bytes().as_slice(),
                1u64.to_le_bytes().as_slice(),
                ((MAX_PGO_EDGES_PER_FN as u32) + 1).to_le_bytes().as_slice(),
            ]
            .concat(),
            "edges",
        ),
        (
            [
                1u32.to_le_bytes().as_slice(),
                0u32.to_le_bytes().as_slice(),
                1u64.to_le_bytes().as_slice(),
                0u32.to_le_bytes().as_slice(),
                ((MAX_PGO_EDGES_PER_FN as u32) + 1).to_le_bytes().as_slice(),
            ]
            .concat(),
            "calls",
        ),
    ] {
        let mut msg = Vec::new();
        msg.extend_from_slice(PGO_MAGIC);
        msg.extend_from_slice(&1u16.to_le_bytes());
        msg.extend_from_slice(&0u16.to_le_bytes());
        msg.extend_from_slice(&fnv1a_64(&payload).to_le_bytes());
        msg.extend_from_slice(&payload);
        let err = parse_untrusted_pgo_binary(&msg).unwrap_err();
        assert!(matches!(err, PgoLoadError::CountLimitExceeded(kind, _) if kind == expected_kind));
        assert!(err.to_string().contains(expected_kind));
    }

    for bad_txt in [
        "ZPGO v1\nfn bad 1\n",
        "ZPGO v1\nfn 1 bad\n",
        "ZPGO v1\nunknown 1 2\n",
    ] {
        let err = parse_untrusted_pgo_text(bad_txt).unwrap_err();
        assert!(matches!(err, PgoLoadError::MalformedTextLine(..)));
        assert!(!err.to_string().is_empty());
    }

    let ok_out = load_untrusted_pgo_or_empty(&bin);
    assert!(!ok_out.rejected && ok_out.error.is_none() && ok_out.profile == prof);
    let rej_out = load_untrusted_pgo_or_empty(&bad_ck);
    assert!(
        rej_out.rejected
            && rej_out.error.is_some()
            && rej_out.profile == UntrustedPgoProfile::empty()
    );

    let mut adv_prof = UntrustedPgoProfile::empty();
    adv_prof.record_entry(0, u64::MAX);
    adv_prof.record_edge(0, 1, 2, 0);
    adv_prof.record_edge(0, 1, 3, u64::MAX);
    let adv_plan = build_pgo_advisory_plan(&adv_prof, &[(0, 1, 2, 3)], &[(0, 1, 4)], 32, 1);
    assert_eq!(adv_plan.branch_hints[&(0, 1)], BranchHint::LikelyFalse(0));

    let rep_clean = verify_differential(
        "feat6_pgo_clean",
        SRC_PGO_INVARIANCE_4WAY,
        &OracleConfig::default(),
    )?;
    let rep_adv = verify_differential(
        "feat6_pgo_adv",
        SRC_PGO_INVARIANCE_4WAY,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_clean.kernel_canonical, rep_clean.jit_pre_pe_canonical);
    assert_eq!(
        rep_clean.jit_pre_pe_canonical,
        rep_clean.jit_post_pe_canonical
    );
    assert_eq!(rep_clean.jit_post_pe_canonical, rep_clean.aot_canonical);
    assert_eq!(rep_clean.aot_canonical, rep_adv.aot_canonical);
    assert!(rep_clean.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    eprintln!(
        "feat6_4way_parity: canonical={} aot_bytes={}",
        rep_clean.aot_canonical, rep_clean.aot_size_bytes
    );

    Ok(())
}
