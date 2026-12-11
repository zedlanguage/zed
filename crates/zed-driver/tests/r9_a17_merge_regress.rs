//! Regression tests for `A17` WP-C (`P0-3` in `zed/tooling/tooling_tests/merge_driver.zed`):
//! Verifies all 5 three-way merge scenarios (a)–(e) so comment/text edits are never
//! silently dropped or overwritten by semantic edits, rival text edits, or deletions.
//!
//! Verified under 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

const MERGE_REGRESS_DRIVER: &str = r#"
local first_conflict_kind(mr: MergeResult) -> int = {
    dflt = MergeConflictHunk(
        decl_id: -1, kind: -1, base_sig: 0, ours_sig: 0, theirs_sig: 0,
        base_alpha: 0, ours_alpha: 0, theirs_alpha: 0,
    );
    (mr.conflicts[0] else #outOfBounds -> dflt).kind
};

local first_merged_text(mr: MergeResult) -> int = {
    dflt = MergeItem(
        decl_id: -1, order_rank: 0, sig_hash: 0, alpha_zir_hash: 0,
        canon_text_hash: -1, body_id: 0,
    );
    (mr.merged_items[0] else #outOfBounds -> dflt).canon_text_hash
};

main() -> (bool, bool, bool, bool, bool) = {
    base_it = MergeItem(
        decl_id: 1, order_rank: 0, sig_hash: 11, alpha_zir_hash: 21,
        canon_text_hash: 31, body_id: 1,
    );
    b = [base_it];
    empty: [MergeItem] = [];

    // (a) Ours text 32 (doc comment) vs theirs alpha 22 & text 33 (body edit) -> mod-mod conflict.
    ma = md_merge_units(
        b,
        [base_it with { canon_text_hash = 32 }],
        [base_it with { alpha_zir_hash = 22, canon_text_hash = 33 }],
    );
    ok_a = !ma.ok && ma.exit_code == 1 && ma.conflicts.len == 1
        && first_conflict_kind(ma) == 1 && ma.merged_items.len == 0 && ma.noise_resolved == 0;

    // (b) Ours text 32 vs theirs text 33 -> mod-mod conflict (never silently pick smaller hash).
    mb = md_merge_units(
        b,
        [base_it with { canon_text_hash = 32 }],
        [base_it with { canon_text_hash = 33 }],
    );
    ok_b = !mb.ok && mb.exit_code == 1 && mb.conflicts.len == 1
        && first_conflict_kind(mb) == 1;

    // (c) Ours deleted vs theirs text 32 -> del-mod conflict (kind 2).
    mc = md_merge_units(b, empty, [base_it with { canon_text_hash = 32 }]);
    ok_c = !mc.ok && mc.exit_code == 1 && mc.conflicts.len == 1
        && first_conflict_kind(mc) == 2;

    // (d) Control: ours text 32 vs theirs unchanged -> clean merge keeping text 32.
    md = md_merge_units(b, [base_it with { canon_text_hash = 32 }], b);
    ok_d = md.ok && md.exit_code == 0 && first_merged_text(md) == 32
        && md.noise_resolved == 1 && md.unchanged_count == 1;

    // (e) Control: ours text 32 vs theirs text 32 -> convergent edit.
    me = md_merge_units(
        b,
        [base_it with { canon_text_hash = 32 }],
        [base_it with { canon_text_hash = 32 }],
    );
    ok_e = me.ok && me.exit_code == 0 && me.convergent_edits == 1;
    (ok_a, ok_b, ok_c, ok_d, ok_e)
};
"#;

#[test]
fn merge_driver_preserves_text_and_comment_edits() -> TestRes {
    let md_src = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../zed/tooling/tooling_tests/merge_driver.zed"),
    )?;
    let full = format!("{md_src}\n\n{MERGE_REGRESS_DRIVER}\n");
    let unit = compile_source_with_mode(
        "r9_a17_merge_regress.zed",
        &full,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_differential_with_mode(
        "r9_a17_merge_regress",
        &full,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(
        rep.aot_canonical,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true)"
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}
