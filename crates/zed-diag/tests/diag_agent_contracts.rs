//! Contract tests for `RepairSafety`, `active_constraints`, `TargetBlocker`,
//! `DiagnosticFixPlan`, and the offline `diag_catalog` (`R3-02h/diag-cli-agent`).

use std::error::Error;

use zed_diag::{
    DiagDoc, DiagnosticFixPlan, E_TARGET_BLOCKED, RepairOption, RepairSafety, TargetBlocker,
    TargetBlockerStage, all_rules, lookup_rule, render_all_rules_json, render_json, render_plain,
};
use zed_span::{BytePos, FileId, SourceMap, Span};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn repair_safety_ordering_parsing_and_rendering_contract() -> TestRes {
    assert_eq!(RepairSafety::ALL.len(), 7);
    for pair in RepairSafety::ALL.windows(2) {
        assert!(pair[0] < pair[1], "safety tiers must be strictly ordered");
    }
    for tier in RepairSafety::ALL {
        let kebab = tier.as_str();
        assert_eq!(RepairSafety::parse(kebab), Some(tier));
        assert_eq!(RepairSafety::parse(&kebab.replace('-', "_")), Some(tier));
        assert_eq!(tier.to_string(), kebab);
        assert!(!tier.description().is_empty());
    }
    assert_eq!(
        RepairSafety::parse("FormatOnly"),
        Some(RepairSafety::FormatOnly)
    );
    assert_eq!(
        RepairSafety::parse("BehaviorPreserving"),
        Some(RepairSafety::BehaviorPreserving)
    );
    assert_eq!(
        RepairSafety::parse("LocalControlOrFallback"),
        Some(RepairSafety::LocalControlOrFallback)
    );
    assert_eq!(
        RepairSafety::parse("ApiChanging"),
        Some(RepairSafety::ApiChanging)
    );
    assert_eq!(
        RepairSafety::parse("CapabilityOrTargetChanging"),
        Some(RepairSafety::CapabilityOrTargetChanging)
    );
    assert_eq!(
        RepairSafety::parse("PrecisionOrOrderRelaxing"),
        Some(RepairSafety::PrecisionOrOrderRelaxing)
    );
    assert_eq!(
        RepairSafety::parse("ProofWaiver"),
        Some(RepairSafety::ProofWaiver)
    );
    assert_eq!(RepairSafety::parse("unknown-tier"), None);
    Ok(())
}

#[test]
fn active_constraints_and_target_blocker_render_plain_and_json() -> TestRes {
    let mut sources = SourceMap::new();
    let f0 = sources.add_file_raw("app.zed", "f(x: int) -> int = 10 / x;\n")?;
    let sp = Span::new(f0, BytePos(19), BytePos(25));

    let doc = DiagDoc::error("E_UNHANDLED_FAILURE", sp, "unhandled `#divByZero`")
        .with_active_constraint("x: int")
        .with_active_constraints(["0 in domain(x)"])
        .with_repair(
            RepairOption::single(sp, "(10 / x) else #divByZero -> 0", "handle `#divByZero`")
                .with_safety(RepairSafety::LocalControlOrFallback),
        );

    let plain = render_plain(&doc, &sources);
    assert!(plain.contains("constraints: x: int; 0 in domain(x)"));
    assert!(plain.contains("[local-control-or-fallback]"));

    let json = render_json(&doc, &sources);
    assert!(json.contains(r#""active_constraints":["x: int","0 in domain(x)"]"#));
    assert!(json.contains(r#""safety":"local-control-or-fallback""#));
    assert!(!json.contains("target_blocker"));

    // Empty `active_constraints` is omitted from JSON.
    let plain_doc = DiagDoc::error("E_TYPE_MISMATCH", sp, "mismatch");
    let plain_json = render_json(&plain_doc, &sources);
    assert!(!plain_json.contains("active_constraints"));

    // TargetBlocker across all 6 stages.
    assert_eq!(TargetBlockerStage::ALL.len(), 6);
    for stage in TargetBlockerStage::ALL {
        let s = stage.as_str();
        assert_eq!(TargetBlockerStage::parse(s), Some(stage));
        assert_eq!(TargetBlockerStage::parse(&s.replace('-', "_")), Some(stage));
        assert_eq!(stage.to_string(), s);
    }
    assert_eq!(
        TargetBlockerStage::parse("BackendSelection"),
        Some(TargetBlockerStage::BackendSelection)
    );
    assert_eq!(
        TargetBlockerStage::parse("TargetSelection"),
        Some(TargetBlockerStage::TargetSelection)
    );
    assert_eq!(
        TargetBlockerStage::parse("Lower"),
        Some(TargetBlockerStage::Lower)
    );
    assert_eq!(
        TargetBlockerStage::parse("Buildability"),
        Some(TargetBlockerStage::Buildability)
    );
    assert_eq!(
        TargetBlockerStage::parse("Toolchain"),
        Some(TargetBlockerStage::Toolchain)
    );
    assert_eq!(
        TargetBlockerStage::parse("Emit"),
        Some(TargetBlockerStage::Emit)
    );
    assert_eq!(TargetBlockerStage::parse("bogus"), None);

    let tb_bare = TargetBlocker::new(
        "#gpu",
        "cranelift",
        TargetBlockerStage::Buildability,
        "stdio",
    );
    assert!(tb_bare.render_json().contains(r#""required_mode":null"#));
    assert!(render_plain(&tb_bare.to_diag(sp), &sources).contains("stage=buildability"));

    let tb = tb_bare.with_required_mode("--target cpu");
    let tb_doc = tb.to_diag(sp);
    assert_eq!(tb_doc.code, E_TARGET_BLOCKED);
    assert_eq!(tb_doc.target_blocker.as_ref(), Some(&tb));
    let tb_plain = render_plain(&tb_doc, &sources);
    assert!(tb_plain.contains("target-blocker: target=#gpu backend=cranelift stage=buildability feature=stdio required=--target cpu"));
    let tb_json = render_json(&tb_doc, &sources);
    assert!(tb_json.contains(r##""target_blocker":{"target":"#gpu","backend":"cranelift","stage":"buildability","unsupported_feature":"stdio","required_mode":"--target cpu"}"##));
    Ok(())
}

#[test]
fn diagnostic_fix_plan_filters_by_max_safety_and_renders_plain_and_json() -> TestRes {
    let mut sources = SourceMap::new();
    let f0 = sources.add_file_raw("plan.zed", "f(x: int) -> int = 10 / x;\n")?;
    let sp = Span::new(f0, BytePos(19), BytePos(25));
    let syn_sp = Span::new(FileId(99), BytePos(0), BytePos(1));

    let d1 = DiagDoc::error("E_UNHANDLED_FAILURE", sp, "unhandled `#divByZero`")
        .with_repair(
            RepairOption::single(sp, "(10 / x) else #divByZero -> 0", "handle locally")
                .with_safety(RepairSafety::LocalControlOrFallback),
        )
        .with_repair(
            RepairOption::single(sp, "int | #divByZero", "widen return signature")
                .with_safety(RepairSafety::ApiChanging),
        );
    let d2 = DiagDoc::error("E_LEX_FORBIDDEN_BOM", syn_sp, "bom").with_repair(
        RepairOption::single(syn_sp, "", "strip BOM").with_safety(RepairSafety::FormatOnly),
    );
    let d3 = DiagDoc::error("E_TYPE_REFUSAL", sp, "refused");
    let diags = [d1, d2, d3];

    let fmt_plan = DiagnosticFixPlan::from_diagnostics(&diags, RepairSafety::FormatOnly);
    assert!(!fmt_plan.is_empty());
    assert_eq!(fmt_plan.entries.len(), 1);
    assert_eq!(fmt_plan.skipped_repairs, 2);
    assert_eq!(fmt_plan.diagnostics_without_repairs, 1);
    assert_eq!(fmt_plan.entries[0].code, "E_LEX_FORBIDDEN_BOM");
    assert!(fmt_plan.render_plain(&sources).contains("replace: ``"));

    let local_plan =
        DiagnosticFixPlan::from_diagnostics(&diags, RepairSafety::LocalControlOrFallback);
    assert_eq!(local_plan.entries.len(), 2);
    assert_eq!(local_plan.skipped_repairs, 1);
    let plain = local_plan.render_plain(&sources);
    assert!(
        plain.contains("fix-plan (max-safety: local-control-or-fallback): 2 eligible, 1 skipped")
    );
    assert!(plain.contains("at plan.zed:1:20:"));
    let json = local_plan.render_json(&sources);
    assert!(json.contains(r#""max_safety":"local-control-or-fallback""#));
    assert!(json.contains(r#""skipped_repairs":1"#));
    assert!(json.contains(r#""diagnostics_without_repairs":1"#));

    let empty_plan = DiagnosticFixPlan::from_diagnostics(&[], RepairSafety::FormatOnly);
    assert!(empty_plan.is_empty());
    Ok(())
}

#[test]
fn offline_diag_catalog_is_sorted_complete_and_renders_plain_and_json() -> TestRes {
    let rules = all_rules();
    assert!(rules.len() >= 79);
    assert_eq!(
        lookup_rule("E_LEX_INVALID_STRING_INDENT").map(|r| r.spec_ref),
        Some("design/02-lexical-and-syntax/01-lexical-structure.md §6.2")
    );
    for pair in rules.windows(2) {
        assert!(
            pair[0].code < pair[1].code,
            "catalog must be strictly sorted: {} >= {}",
            pair[0].code,
            pair[1].code
        );
    }
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(std::path::Path::parent)
        .ok_or("cannot locate workspace root")?;
    let mut doc_cache = std::collections::BTreeMap::<String, String>::new();
    for r in rules {
        assert!(!r.code.is_empty());
        assert!(!r.title.is_empty());
        assert!(!r.summary.is_empty());
        assert!(r.spec_ref.starts_with("design/"));
        let (rel_path, section) = r
            .spec_ref
            .split_once(" §")
            .ok_or_else(|| format!("spec_ref missing ` §` section: {}", r.spec_ref))?;
        let text = if let Some(cached) = doc_cache.get(rel_path) {
            cached
        } else {
            let full = repo_root.join(rel_path);
            assert!(
                full.is_file(),
                "spec_ref path does not exist for {}: {}",
                r.code,
                full.display()
            );
            let contents = std::fs::read_to_string(&full)?;
            doc_cache.insert(rel_path.to_owned(), contents);
            doc_cache.get(rel_path).ok_or("cache insert failed")?
        };
        let has_heading = text.lines().any(|line| {
            let trimmed = line.trim_start_matches('#');
            let hashes = line.len() - trimmed.len();
            hashes >= 2
                && trimmed.starts_with(' ')
                && (trimmed[1..].starts_with(&format!("{section}. "))
                    || trimmed[1..].starts_with(&format!("{section} ")))
        });
        assert!(
            has_heading,
            "spec_ref section `§{section}` not found in {rel_path} for {}",
            r.code
        );
        assert!(!r.bad_example.is_empty());
        assert!(!r.good_example.is_empty());
        assert_eq!(lookup_rule(r.code), Some(r));
        assert_eq!(lookup_rule(&r.code.to_ascii_lowercase()), Some(r));
    }
    assert!(lookup_rule("E_DOES_NOT_EXIST").is_none());
    for block_code in [
        "E_EMPTY_BLOCK_VALUE",
        "E_DEAD_EFFECTLESS_BLOCK",
        "E_MULTIPLE_BARE_EXPRESSIONS",
        "E_UNMASKED_BLOCK_BINDING",
        "E_BRANCH_SHAPE_MISMATCH",
        "E_BRANCH_BINDING_MISMATCH",
    ] {
        let entry = lookup_rule(block_code).ok_or("missing four-form block catalog rule")?;
        assert_eq!(entry.code, block_code);
        assert!(entry.render_plain().contains(block_code));
        assert!(entry.render_json().contains(block_code));
    }

    let sample = lookup_rule("E_UNHANDLED_FAILURE").ok_or("missing E_UNHANDLED_FAILURE")?;
    let plain = sample.render_plain();
    assert!(plain.contains("E_UNHANDLED_FAILURE [error]"));
    assert!(plain.contains("typical-repair-safety: local-control-or-fallback"));
    let json = sample.render_json();
    assert!(json.contains(r#""code":"E_UNHANDLED_FAILURE""#));
    assert!(json.contains(r#""typical_safety":"local-control-or-fallback""#));

    let all_json = render_all_rules_json();
    assert!(all_json.starts_with('[') && all_json.ends_with(']'));
    assert!(all_json.contains(r#""code":"E_TARGET_BLOCKED""#));
    assert!(all_json.contains(r#""code":"W_UNREACHABLE_HANDLER""#));
    for code in [
        "E_RES_UNUSED_BINDING",
        "E_SYN_BLOCK_IN_HEAD",
        "E_SYN_DISPLAY_IN_BODY",
        "E_SYN_MIXED_DISPLAY",
    ] {
        assert!(lookup_rule(code).is_some(), "missing rule {code}");
    }
    Ok(())
}
