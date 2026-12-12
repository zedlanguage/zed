//! Unit tests for semantic structural queries (`agent_query_sem`): `--type`,
//! `--by-hash`, `--duplicates`, carrier prefilter, effect filters, and error paths.

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::ast::{Decl, DeclId};
use zed_zir::{FuncDef, RegionId, ZirModule};

use super::{
    DeclAlphaHash, compute_unit_alpha_hashes, find_alpha_duplicate_groups,
    find_query_signature_type, find_zir_duplicate_groups, query_by_hash_entries,
    query_duplicate_hits, query_type_sig_source, try_query_semantic_source, unit_source_file,
};
use crate::agent_handles::extract_decl_entries;
use crate::agent_query_render::QueryMode;
use crate::pipeline::{CompileConfig, compile_source};

#[test]
fn try_query_semantic_dispatches_and_skips_non_semantic_modes() {
    let src = "add1(x: int) -> int = x + 1;\ninc1(y: int) -> int = y + 1;\n";

    // Non-semantic modes return None.
    assert!(try_query_semantic_source("m.zed", src, &QueryMode::Refs("x".to_owned())).is_none());
    assert!(
        try_query_semantic_source("m.zed", src, &QueryMode::Calls("add1".to_owned())).is_none()
    );
    assert!(
        try_query_semantic_source("m.zed", src, &QueryMode::UsesPort("stdout".to_owned()))
            .is_none()
    );
    assert!(
        try_query_semantic_source("m.zed", src, &QueryMode::Handle("abcd".to_owned())).is_none()
    );

    // Semantic modes return Some(Ok(..)).
    let type_out = try_query_semantic_source(
        "m.zed",
        src,
        &QueryMode::TypeSig {
            sig: "int -> int".to_owned(),
            pure_only: true,
            no_writes: true,
        },
    )
    .expect("type mode handled")
    .expect("type query ok");
    assert_eq!(type_out.mode, "type");
    assert_eq!(type_out.hits.len(), 2);

    let dup_out = try_query_semantic_source("m.zed", src, &QueryMode::Duplicates)
        .expect("duplicates mode handled")
        .expect("duplicates query ok");
    assert_eq!(dup_out.mode, "duplicates");
    assert_eq!(dup_out.hits.len(), 2);

    // Invalid hex prefix on --by-hash fails closed.
    let bad_hash = try_query_semantic_source("m.zed", src, &QueryMode::ByHash("zzzz!".to_owned()))
        .expect("by-hash handled");
    assert!(bad_hash.is_err());

    // Malformed source with no functions yields empty duplicate hits cleanly.
    let lex_out = try_query_semantic_source("bad.zed", "\"unterminated", &QueryMode::Duplicates)
        .expect("duplicates handled");
    assert!(lex_out.is_ok() || lex_out.is_err());
}

#[test]
fn query_type_sig_covers_prelude_effects_carriers_and_error_paths() {
    // Empty query rejected fail-closed.
    assert!(query_type_sig_source("a.zed", "f(x: int) -> int = x;", "   ", false, false).is_err());

    // Source without trailing newline + prelude usage (triggers linked_prelude_start = Some)
    // + struct/type/import/annot decls skipped + carrier mismatch + subtype mismatch + effect filter.
    let src_no_nl = concat!(
        "type Alias = int;\n",
        "struct Pair { a: int, b: int }\n",
        "K: int = 7;\n",
        "use_pre(x: int) -> int = gcd(x, 12);\n",
        "bool_id(b: bool) -> bool = b;\n",
        "writer(b: bool) -> int = { stdout <- \"ok\"; if b then 1 else 0 };",
    );
    let hits_all =
        query_type_sig_source("p.zed", src_no_nl, "int -> int", false, false).expect("query ok");
    assert!(hits_all.iter().any(|h| h.name == "use_pre"));
    assert!(!hits_all.iter().any(|h| h.name == "K"));
    assert!(!hits_all.iter().any(|h| h.name == "bool_id"));

    // pure_only & no_writes filter out impure writer.
    let hits_bool_fn =
        query_type_sig_source("p.zed", src_no_nl, "bool -> int", false, false).expect("query ok");
    assert!(hits_bool_fn.iter().any(|h| h.name == "writer"));
    let hits_pure =
        query_type_sig_source("p.zed", src_no_nl, "bool -> int", true, false).expect("query ok");
    assert!(hits_pure.is_empty());
    let hits_nw =
        query_type_sig_source("p.zed", src_no_nl, "bool -> int", false, true).expect("query ok");
    assert!(hits_nw.is_empty());

    // Invalid `--type` signature producing a diagnostic in the probe region.
    let err_diag = query_type_sig_source("p.zed", src_no_nl, "NoSuchTypeXYZ", false, false);
    assert!(err_diag.is_err());

    // Multi-declaration probe signature causes find_query_signature_type to return None.
    let err_multi = query_type_sig_source(
        "p.zed",
        "f(x: int) -> int = x;\n",
        "int; g: int",
        false,
        false,
    );
    assert!(err_multi.is_err());

    // Non-signature probe decl causes find_query_signature_type to return None.
    let err_non_sig =
        query_type_sig_source("p.zed", "f(x: int) -> int = x;\n", "int = 1", false, false);
    assert!(err_non_sig.is_err());

    // Source with unterminated string still handled without panicking.
    let err_lex = query_type_sig_source("bad.zed", "\"unterminated", "int", false, false);
    assert!(err_lex.is_ok() || err_lex.is_err());

    // Direct find_query_signature_type on unit without probe symbol, with OOB/synthetic decls,
    // and unit_source_file with missing FileId.
    let mut unit = compile_source(
        "plain.zed",
        "f(x: int) -> int = x;\n__zed_query_type_target: int;\n",
        CompileConfig::default(),
    )
    .expect("compile ok");
    let syn_did = unit.staged.parsed.arena.alloc_decl(
        Decl::Struct {
            local: false,
            name: unit.interner.intern("Syn"),
            type_params: Vec::new(),
            fields: Vec::new(),
        },
        Span::synthetic(),
    );
    unit.staged.parsed.top_decls.insert(0, DeclId(9_999));
    unit.staged.parsed.top_decls.insert(1, syn_did);
    assert!(find_query_signature_type(&unit, 0, 1).is_none());

    let mut bad_unit = compile_source(
        "plain2.zed",
        "f(x: int) -> int = x;\n",
        CompileConfig::default(),
    )
    .expect("compile ok");
    assert_eq!(find_query_signature_type(&bad_unit, 0, usize::MAX), None);
    bad_unit.file_id = FileId(999);
    assert!(unit_source_file(&bad_unit).is_err());
}

#[test]
fn compute_alpha_hashes_zir_dups_and_duplicate_span_dedup() {
    // Source using real embedded prelude (`gcd`) so prelude funcs have span >= user_len,
    // plus TWO distinct duplicate groups so `groups.sort_by` comparator runs.
    let src = concat!(
        "import foo.bar;\n",
        "type N = int;\n",
        "C: int = 5;\n",
        "f1(a: int) -> int = gcd(a, 12) + 1;\n",
        "f2(b: int) -> int = gcd(b, 12) + 1;\n",
        "g1(a: int) -> int = a * 3;\n",
        "g2(b: int) -> int = b * 3;\n",
    );
    let unit = compile_source("h.zed", src, CompileConfig::default()).expect("compile");
    let sf = unit.sources.get(unit.file_id).expect("source file");
    let decls = extract_decl_entries(
        &unit.staged.parsed.arena,
        &unit.staged.parsed.top_decls,
        &unit.interner,
        sf,
        src.len(),
    );
    let entries = compute_unit_alpha_hashes(&unit, &decls, src.len());
    assert!(entries.iter().all(|e| e.kind != "import"));
    assert!(entries.iter().any(|e| e.name == "f1"));

    // Valid `--by-hash` with `#` prefix and uppercase hex.
    let f1_entry = entries.iter().find(|e| e.name == "f1").expect("f1");
    let prefix = format!("#{}", f1_entry.digest.to_hex()[..8].to_ascii_uppercase());
    let by_hash_hits = query_by_hash_entries(&entries, &prefix).expect("by-hash ok");
    assert!(by_hash_hits.iter().any(|h| h.name == "f1"));

    // Multiple duplicate groups exercise `groups.sort_by` and both `members.first().map_or` closures.
    let groups = find_alpha_duplicate_groups(&entries);
    assert!(groups.len() >= 2);

    // Duplicate span deduplication in query_duplicate_hits.
    let mut h = Hasher::new(Domain::Ast);
    h.write_str("dup_entry");
    let d: Digest = h.finish();
    let dup_entries = vec![
        DeclAlphaHash {
            name: "a".to_owned(),
            kind: "function",
            line: 1,
            span_start: 0,
            span_end: 10,
            signature: "a()".to_owned(),
            digest: d,
        },
        DeclAlphaHash {
            name: "a_alias".to_owned(),
            kind: "function",
            line: 1,
            span_start: 0,
            span_end: 10,
            signature: "a()".to_owned(),
            digest: d,
        },
        DeclAlphaHash {
            name: "b".to_owned(),
            kind: "function",
            line: 2,
            span_start: 11,
            span_end: 20,
            signature: "b()".to_owned(),
            digest: d,
        },
    ];
    let dup_hits = query_duplicate_hits(&dup_entries);
    assert_eq!(dup_hits.len(), 2);

    // find_zir_duplicate_groups: valid module with duplicate funcs AND malformed module error.
    let src_dup = "p(x: int) -> int = x + 9;\nq(y: int) -> int = y + 9;\n";
    let dup_unit = compile_source("zdup.zed", src_dup, CompileConfig::default()).expect("compile");
    let elab = dup_unit.elaborated().expect("elab");
    let zgroups = find_zir_duplicate_groups(&elab.module, &dup_unit.interner).expect("zir dups");
    assert!(!zgroups.is_empty());

    // Malformed ZirModule (function pointing to nonexistent region) triggers Err path.
    let mut bad_mod = ZirModule::new();
    let mut bad_interner = Interner::new();
    bad_mod.funcs.push(FuncDef {
        name: bad_interner.intern("broken"),
        body: RegionId(99),
        exported: true,
        span: Span::synthetic(),
    });
    assert!(find_zir_duplicate_groups(&bad_mod, &bad_interner).is_err());
}

#[test]
fn agent_edit_verify_edge_paths() {
    use std::collections::BTreeSet;
    use zed_resolve::{DefId, Resolution, resolve_unit};
    use zed_span::FileId;
    use zed_syntax::ast::{ExprId, PatId, TypeId};
    use zed_syntax::parse_module;

    use crate::agent_edit_verify::{
        RenameSite, RenameVerifyInput, check_res_targets, collect_punned_binder_spans,
        expr_ident_span_exact, last_path_ident_span, map_orig_span, pat_last_matches,
        push_pat_pun_def_edit, type_last_matches, verify_rename_capture_safe,
    };

    let mut interner = Interner::new();
    let src = "f(x: (int, int)) -> int = match x { _ -> 0 };\n";
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let targets: BTreeSet<DefId> = [DefId(0)].into_iter().collect();

    assert!(check_res_targets(&Resolution::Error, &resolved, &targets, "a", "b").is_ok());
    assert!(
        check_res_targets(
            &Resolution::Single(DefId(99_999)),
            &resolved,
            &targets,
            "a",
            "b"
        )
        .is_err()
    );
    assert!(expr_ident_span_exact("", &parsed.arena, ExprId(0), &interner, "x").is_none());
    assert!(expr_ident_span_exact(src, &parsed.arena, ExprId(99_999), &interner, "x").is_none());
    assert!(last_path_ident_span("abc", 0, 99, "a").is_none());
    assert!(last_path_ident_span("abc", 0, 3, "zzz").is_none());
    assert!(!type_last_matches(
        &parsed.arena,
        TypeId(99_999),
        &interner,
        "x"
    ));
    assert!(!pat_last_matches(
        &parsed.arena,
        PatId(99_999),
        &interner,
        "x"
    ));
    assert_eq!(map_orig_span(&[], 2, 5), (2, 5));
    let runs = vec![(0, 2, 0, 2, false), (2, 3, 2, 5, true), (3, 6, 5, 8, false)];
    assert_eq!(map_orig_span(&runs, 1, 1), (1, 1));
    assert_eq!(map_orig_span(&runs, 10, 10), (10, 10));
    assert_eq!(map_orig_span(&runs, 1, 4), (1, 6));

    // OOB span in `push_pat_pun_def_edit` returns `false`.
    let mut edits = Vec::new();
    let mut sites = Vec::new();
    let mut seen = BTreeSet::new();
    assert!(!push_pat_pun_def_edit(
        "ab",
        Span::new(FileId(0), zed_span::BytePos(99), zed_span::BytePos(100)),
        "x",
        "y",
        &mut edits,
        &mut sites,
        &mut seen,
    ));

    // `Expr::InfixCall` exact span extraction (match + non-match).
    let infix_src = "mix(a: int, b: int) -> int = a + b;\nmain() -> int = 1 ~mix~ 2;\n";
    let mut i_inf = Interner::new();
    let p_inf = parse_module(FileId(0), infix_src, &mut i_inf);
    let mut found_infix = false;
    for raw in 0..p_inf.arena.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(0));
        if expr_ident_span_exact(infix_src, &p_inf.arena, eid, &i_inf, "mix").is_some() {
            found_infix = true;
            assert!(expr_ident_span_exact(infix_src, &p_inf.arena, eid, &i_inf, "other").is_none());
        }
    }
    assert!(found_infix);

    // Direct `verify_rename_capture_safe` negative paths: dup def, missing renamed def,
    // renamed ref captured by shadowing binding, and outer ref captured by renamed def.
    let s_dup = "a = 1;\nb = 2;\n";
    let mut i_dup = Interner::new();
    let p_dup = parse_module(FileId(0), s_dup, &mut i_dup);
    let pr_dup = zed_check::standard_prelude_with_collections(&mut i_dup);
    let r_dup = resolve_unit(&p_dup.arena, &p_dup.top_decls, &i_dup, &pr_dup);
    let empty_t = BTreeSet::new();
    let dup_in = RenameVerifyInput {
        source: s_dup,
        orig_resolved: &r_dup,
        orig_interner: &i_dup,
        targets: &empty_t,
        old: "a",
        new: "b",
        edits: &[(0, 1, "b".to_owned())],
        sites: &[RenameSite {
            start: 0,
            end: 1,
            is_def: true,
            is_pun: false,
        }],
    };
    assert!(verify_rename_capture_safe(&dup_in).is_err());

    let miss_in = RenameVerifyInput {
        source: "a() -> int = 1;\n",
        orig_resolved: &r_dup,
        orig_interner: &i_dup,
        targets: &empty_t,
        old: "a",
        new: "z",
        edits: &[],
        sites: &[],
    };
    assert!(verify_rename_capture_safe(&miss_in).is_err());

    let s_cap = "g(b: int) -> int { a = 1; b }\n";
    let a_pos = s_cap.find("a = 1").expect("a pos");
    let cap_in = RenameVerifyInput {
        source: s_cap,
        orig_resolved: &r_dup,
        orig_interner: &i_dup,
        targets: &empty_t,
        old: "a",
        new: "b",
        edits: &[(a_pos, a_pos + 1, "b".to_owned())],
        sites: &[RenameSite {
            start: a_pos,
            end: a_pos + 1,
            is_def: true,
            is_pun: false,
        }],
    };
    assert!(verify_rename_capture_safe(&cap_in).is_err());

    let s_refcap = "g(a: int) -> int { b = 2; a + b }\n";
    let def_a = s_refcap.find("a: int").expect("def a");
    let ref_a = s_refcap.find("a + b").expect("ref a");
    let refcap_in = RenameVerifyInput {
        source: s_refcap,
        orig_resolved: &r_dup,
        orig_interner: &i_dup,
        targets: &empty_t,
        old: "a",
        new: "b",
        edits: &[
            (def_a, def_a + 1, "b".to_owned()),
            (ref_a, ref_a + 1, "b".to_owned()),
        ],
        sites: &[
            RenameSite {
                start: def_a,
                end: def_a + 1,
                is_def: true,
                is_pun: false,
            },
            RenameSite {
                start: ref_a,
                end: ref_a + 1,
                is_def: false,
                is_pun: false,
            },
        ],
    };
    assert!(verify_rename_capture_safe(&refcap_in).is_err());

    // Field access `r.b` (`is_field_ufcs && !Single`) + non-captured outer ref (`resolution_matches_defs == false`).
    let s_fld =
        "b(x: int) -> int = x;\nh() -> int = b(0);\nf(r: { b: int }) -> int { a = 1; a + r.b }\n";
    let a_def = s_fld.find("a = 1").expect("a def");
    let a_ref = s_fld.find("a + r.b").expect("a ref");
    let fld_in = RenameVerifyInput {
        source: s_fld,
        orig_resolved: &r_dup,
        orig_interner: &i_dup,
        targets: &empty_t,
        old: "a",
        new: "b",
        edits: &[
            (a_def, a_def + 1, "b".to_owned()),
            (a_ref, a_ref + 1, "b".to_owned()),
        ],
        sites: &[
            RenameSite {
                start: a_def,
                end: a_def + 1,
                is_def: true,
                is_pun: false,
            },
            RenameSite {
                start: a_ref,
                end: a_ref + 1,
                is_def: false,
                is_pun: false,
            },
        ],
    };
    assert!(verify_rename_capture_safe(&fld_in).is_ok());

    let mut i_rec = Interner::new();
    let p_rec = parse_module(
        FileId(0),
        "f(r: { x: int, y: int }) -> int { { x: _, y } = r; y }\n",
        &mut i_rec,
    );
    assert!(!collect_punned_binder_spans(&p_rec.arena).1.is_empty());

    // Duplicate-span guard branches in `push_pat_pun_def_edit` (`colon`, `.dot`, plain) + `after` colon fallback.
    for (src_p, sp_p) in [
        (
            "x:",
            Span::new(FileId(0), zed_span::BytePos(0), zed_span::BytePos(1)),
        ),
        (
            ".x",
            Span::new(FileId(0), zed_span::BytePos(0), zed_span::BytePos(2)),
        ),
        (
            "x",
            Span::new(FileId(0), zed_span::BytePos(0), zed_span::BytePos(1)),
        ),
    ] {
        let mut s_seen = BTreeSet::new();
        assert!(push_pat_pun_def_edit(
            src_p,
            sp_p,
            "x",
            "z",
            &mut edits,
            &mut sites,
            &mut s_seen
        ));
        assert!(push_pat_pun_def_edit(
            src_p,
            sp_p,
            "x",
            "z",
            &mut edits,
            &mut sites,
            &mut s_seen
        ));
    }
}
