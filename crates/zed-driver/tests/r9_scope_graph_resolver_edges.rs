//! Edge-case coverage tests for `R9-02c/scope-graph-resolver`:
//! per-symbol queries, incremental session symbol edits, `MemberResTable`,
//! type-directed completion corner cases, and punned struct field renaming.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_driver::{
    CompletionItemKind, CutoffGranularity, EditOp, EditOptions, IncrementalSessionConfig,
    IncrementalUnitInput, IncrementalWorkspaceSession, LspSessionConfig, LspWorkspaceSession,
    edit_source, hash_source_hex,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{
    Namespace, PreludeConfig, UnitExportFingerprints, extract_unit_symbol_queries, resolve_unit,
};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn per_symbol_cfg() -> IncrementalSessionConfig {
    IncrementalSessionConfig {
        cutoff: CutoffGranularity::PerSymbolQuery,
        ..IncrementalSessionConfig::default()
    }
}

#[test]
fn t06_corner_cases_queries_member_res_completion_and_punned_field_rename() -> TestRes {
    // 1. `export_hash_symbol` + `export_hash_queries` corner cases.
    let empty_fp = UnitExportFingerprints::default();
    assert!(empty_fp.is_empty());
    assert_eq!(
        empty_fp.with_dependency_salt(zed_hash::Digest::ZERO),
        empty_fp
    );
    assert!(empty_fp.fingerprint("u", Namespace::Unit).is_absent());

    let mut interner = Interner::new();
    let pa = parse_module_with_mode(
        FileId(0),
        "a() -> int = 1;\nz() -> int = 2;\n",
        &mut interner,
        SyntaxMode::DotAssign,
    );
    let pb = parse_module_with_mode(
        FileId(1),
        "z() -> int = 2;\n",
        &mut interner,
        SyntaxMode::DotAssign,
    );
    let fpa = UnitExportFingerprints::from_ast(&pa.arena, &pa.top_decls, &interner);
    let fpb = UnitExportFingerprints::from_ast(&pb.arena, &pb.top_decls, &interner);
    let removed = fpa.diff_changed(&fpb);
    assert!(removed.contains(&("a".to_owned(), Namespace::Value)));

    let p_q = parse_module_with_mode(
        FileId(2),
        "import pkg.mod1;\nimport pkg.mod2.{item};\nmod1.out <- 1;\nf(v: MyTy) -> int {\n  mod1.sink <- v;\n  1 ~op~ 2\n}\n",
        &mut interner,
        SyntaxMode::DotAssign,
    );
    let prel = PreludeConfig::standard(&mut interner);
    let r_q = resolve_unit(&p_q.arena, &p_q.top_decls, &interner, &prel);
    let qs = extract_unit_symbol_queries(
        &p_q.arena,
        &p_q.top_decls,
        &r_q,
        &interner,
        &FastHashMap::default(),
        &["wild_u".to_owned()],
        |_| Some(&fpa),
    );
    assert!(qs.len() >= 5);
    assert!(qs.entries().iter().any(|e| e.key.symbol_name == "op"));
    assert!(qs.entries().iter().any(|e| e.key.symbol_name == "out"));
    assert!(qs.entries().iter().any(|e| e.key.symbol_name == "sink"));
    assert!(
        qs.entries()
            .iter()
            .any(|e| e.key.symbol_name == "MyTy" && e.key.namespace == Namespace::Type)
    );

    // 2. `incremental_session_symbol`: `type` + `value` exports, downstream direct edit, comment cutoff.
    let (mut ps_sess, _) = IncrementalWorkspaceSession::from_units(
        vec![
            IncrementalUnitInput {
                name: "base".to_owned(),
                source: "type MyInt = int;\nCONST_V = 7;\nfoo(x: MyInt) -> int = x + CONST_V;\n"
                    .to_owned(),
                deps: vec![],
            },
            IncrementalUnitInput {
                name: "client".to_owned(),
                source:
                    "import base.{foo, MyInt, CONST_V};\nmain(x: MyInt) -> int = foo(x) + CONST_V;\n"
                        .to_owned(),
                deps: vec!["base".to_owned()],
            },
        ],
        per_symbol_cfg(),
    )?;
    let w_client = ps_sess.apply_edits(&[(
        "client",
        "import base.{foo, MyInt, CONST_V};\nmain(x: MyInt) -> int = foo(x) + CONST_V + 1;\n",
    )])?;
    assert_eq!(w_client.evaluated_units, vec!["client"]);
    let w_cmt = ps_sess.apply_edits(&[(
        "base",
        "// comment\ntype MyInt = int;\nCONST_V = 7;\nfoo(x: MyInt) -> int = x + CONST_V;\n",
    )])?;
    assert_eq!(w_cmt.evaluated_units, vec!["base"]);
    assert_eq!(w_cmt.cutoff_units, vec!["base"]);
    let _ = ps_sess.close()?;

    // 3. `MemberResTable` direct API + nested struct fields + explicit top/block bindings + free UFCS span.
    let tbl = zed_check::MemberResTable::new();
    assert!(tbl.is_empty());
    assert_eq!(tbl.len(), 0);
    assert!(tbl.get(zed_syntax::ast::ExprId(0)).is_none());

    let nested_src = r#"struct Pt { x: int, y: int }
struct Seg { start: Pt, end: Pt }
TOP_P: Pt = Pt(x: 1, y: 2);
double_pt(p: Pt) -> int = p.x * 2;
use_seg(s: Seg) -> int {
  local_p: Pt = s.start;
  anon = { x: 1, y: 2 };
  anon2 = anon with { x = 3 };
  local_p.x + s.start.x + TOP_P.x + local_p.double_pt() + anon2.x + (-5).abs()
}
"#;
    let mut ci = Interner::new();
    let (_, _, typed_n) =
        check_module_source_with_config(FileId(0), nested_src, &mut ci, CheckConfig::DOT_ASSIGN);
    assert!(!typed_n.has_errors());
    assert!(typed_n.member_resolutions.len() >= 5);
    let mut lsp_n = LspWorkspaceSession::new(LspSessionConfig::default());
    let _ = lsp_n.open_unit("file:///nested.zed", nested_src, &[])?;
    let l8 = nested_src.lines().nth(8).ok_or("line 8")?;
    let dp_col = l8.find("double_pt").ok_or("double_pt")?;
    let h_ufcs = lsp_n
        .hover("file:///nested.zed", 8, dp_col)
        .ok_or("hover ufcs")?;
    assert_eq!(h_ufcs.kind, "function");
    // Chained dot completion on `s.start.x` hits nested `best_recv` tie-break closure!
    let nested_x_col = l8.find("s.start.x").ok_or("s.start.x")? + 8;
    assert!(
        lsp_n
            .complete("file:///nested.zed", 8, nested_x_col)
            .iter()
            .any(|i| i.label == "x")
    );

    // Identical-shape structs + unannotated structural record param + top/fn type holes via `check_module_source_with_config`
    let ambig_rec_src = "struct A { x: int, y: int }\nstruct B { x: int, y: int }\nTOP_H: ? = 1;\nf_hole(a: { x: int, y: int }) -> ? = a.x + TOP_H;\n";
    let mut ai = Interner::new();
    let (_, _, typed_a) =
        check_module_source_with_config(FileId(0), ambig_rec_src, &mut ai, CheckConfig::DOT_ASSIGN);
    assert_eq!(typed_a.typed_holes.len(), 2);

    // Explicit multi-prelude unit conflict exercises `blocked_vals`/`blocked_types` in `prelude_load.rs`.
    let mut pi = Interner::new();
    let mut pgraph = zed_resolve::UnitGraph::new();
    let p1 = pgraph.add_unit(vec![pi.intern("p1")]);
    let p2 = pgraph.add_unit(vec![pi.intern("p2")]);
    let app_u = pgraph.add_unit(vec![pi.intern("app")]);
    let p1_ast = parse_module_with_mode(
        FileId(0),
        "struct SharedSt { v: int }\nSharedSt.get() -> int = this.v;\ntype SharedTy = int;\nSHARED_CONST = 1;\nshared_fn() -> int = 1;\n",
        &mut pi,
        SyntaxMode::DotAssign,
    );
    let p2_ast = parse_module_with_mode(
        FileId(1),
        "import p1;\ntype SharedTy = int;\nSHARED_CONST = 2;\nshared_fn() -> int = p1.shared_fn() + 1;\n",
        &mut pi,
        SyntaxMode::DotAssign,
    );
    let app_ast = parse_module_with_mode(
        FileId(2),
        "main() -> int = 0;\n",
        &mut pi,
        SyntaxMode::DotAssign,
    );
    let pcfg = PreludeConfig::standard(&mut pi);
    let _ws_p = zed_resolve::resolve_workspace_with_prelude(
        &mut pgraph,
        &[
            zed_resolve::WorkspaceUnitInput {
                unit: p1,
                arena: &p1_ast.arena,
                top_decls: &p1_ast.top_decls,
            },
            zed_resolve::WorkspaceUnitInput {
                unit: p2,
                arena: &p2_ast.arena,
                top_decls: &p2_ast.top_decls,
            },
            zed_resolve::WorkspaceUnitInput {
                unit: app_u,
                arena: &app_ast.arena,
                top_decls: &app_ast.top_decls,
            },
        ],
        &pi,
        &pcfg,
        &[p1, p1, p2, zed_resolve::UnitId(999)],
    );

    // 4. `CompletionItemKind` exhaustive tags + type-hole, explicit type pos, incomplete `p.`/`this.`,
    //    union atom peeling (`Pt | #err`), recursive `Mu`, `0..` non-dot range, annotated imports.
    for kind in [
        CompletionItemKind::Field,
        CompletionItemKind::Method,
        CompletionItemKind::Function,
        CompletionItemKind::Variable,
        CompletionItemKind::Parameter,
        CompletionItemKind::Struct,
        CompletionItemKind::TypeAlias,
        CompletionItemKind::Unit,
    ] {
        assert!(kind.lsp_code() > 0);
        assert!(!kind.as_str().is_empty());
    }

    let mut clsp = LspWorkspaceSession::new(LspSessionConfig::default());
    let _ = clsp.open_unit(
        "file:///extlib.zed",
        "struct ERec { k: int }\ntype EAlias = int;\nE_VAL = 1;\nERec.em() -> int = this.k;\n",
        &[],
    )?;
    let rich_src = r#"@deprecated("old")
import extlib as el;
@deprecated("old")
import extlib.{ERec, EAlias, E_VAL};

struct Pt { x: int, y: int }
struct Node { val: int, next: Node | #none }
Pt.m() -> int {
  this.
}
f_type_hole(a: int) -> ? = a;
f_type_ann(p: Pt) -> int = p.x;
f_incomplete(p: Pt, u: Pt | #err, nd: Node, n: int, err: #e1 | #e2) -> int {
  _ = (u, nd, n, err);
  p.
}
f_union(u: Pt | #err, nd: Node, n: int, err: #e1 | #e2) -> int {
  _ = (u.x, nd.val, n.abs(), err, this., missing_id., ().);
  r = 0..10;
  _ = r;
  el.E_VAL
}
"#;
    let _ = clsp.open_unit("file:///rich.zed", rich_src, &["file:///extlib.zed"])?;
    let this_c = clsp.complete("file:///rich.zed", 8, 7);
    assert!(this_c.iter().any(|i| i.label == "x"), "{this_c:?}");
    let th_c = clsp.complete("file:///rich.zed", 10, 23);
    assert!(
        th_c.iter()
            .any(|i| i.label == "Pt" && i.kind == CompletionItemKind::Struct),
        "{th_c:?}"
    );
    let ta_c = clsp.complete("file:///rich.zed", 11, 15);
    assert!(ta_c.iter().any(|i| i.label == "Pt"), "{ta_c:?}");
    let inc_c = clsp.complete("file:///rich.zed", 14, 4);
    assert!(
        inc_c
            .iter()
            .any(|i| i.label == "x" && i.kind == CompletionItemKind::Field),
        "{inc_c:?}"
    );
    let l17 = rich_src.lines().nth(17).ok_or("l17")?;
    let u_col = l17.find("u.x").ok_or("u.x")? + 2;
    assert!(
        clsp.complete("file:///rich.zed", 17, u_col)
            .iter()
            .any(|i| i.label == "x")
    );
    let nd_col = l17.find("nd.val").ok_or("nd.val")? + 3;
    assert!(
        clsp.complete("file:///rich.zed", 17, nd_col)
            .iter()
            .any(|i| i.label == "val")
    );
    // Non-record primitive `n.`, pure-atom `err.`, outside-method `this.`, unknown `missing_id.`, empty `().`!
    let n_col = l17.find("n.abs").ok_or("n.abs")? + 2;
    let _ = clsp.complete("file:///rich.zed", 17, n_col);
    let this_out_col = l17.find("this.").ok_or("this.")? + 5;
    assert!(
        clsp.complete("file:///rich.zed", 17, this_out_col)
            .is_empty()
    );
    let miss_col = l17.find("missing_id.").ok_or("missing_id.")? + 11;
    assert!(clsp.complete("file:///rich.zed", 17, miss_col).is_empty());
    let empty_col = l17.find("().").ok_or("().")? + 3;
    assert!(clsp.complete("file:///rich.zed", 17, empty_col).is_empty());
    let rng_col = rich_src
        .lines()
        .nth(18)
        .ok_or("l18")?
        .find("..")
        .ok_or("..")?
        + 2;
    let _ = clsp.complete("file:///rich.zed", 18, rng_col);
    let ext_col = rich_src
        .lines()
        .nth(20)
        .ok_or("l20")?
        .find("el.")
        .ok_or("el.")?
        + 3;
    let ext_c = clsp.complete("file:///rich.zed", 20, ext_col);
    assert!(ext_c.iter().any(|i| i.label == "ERec"), "{ext_c:?}");
    let lex_c = clsp.complete("file:///rich.zed", 20, 4);
    assert!(
        lex_c
            .iter()
            .any(|i| i.label == "el" && i.kind == CompletionItemKind::Unit),
        "{lex_c:?}"
    );
    // Non-matching prefix on dot completion (`p.nomatch`)
    let _ = clsp.open_unit(
        "file:///pfx.zed",
        "struct Pt { x: int, y: int }\nf(p: Pt) -> int = p.zzz;\n",
        &[],
    )?;
    assert!(clsp.complete("file:///pfx.zed", 1, 23).is_empty());

    // Pure-atom union dot receiver (`err.`) has no struct/record fields
    let _ = clsp.open_unit(
        "file:///atomdot.zed",
        "f(err: #e1 | #e2) -> int { _ = err; err. }\n",
        &[],
    )?;
    assert!(
        !clsp
            .complete("file:///atomdot.zed", 0, 40)
            .iter()
            .any(|i| i.kind == CompletionItemKind::Field)
    );

    // 5. Punned struct constructor `Point(x:, y:)` AND punned pattern `Point(x:, y:)` + unrelated struct + anon `with`!
    let pun_src = r#"struct Point { x: int, y: int }
struct Other { x: int, z: int }
use_pun(x: int, y: int, o: Other) -> int {
  p = Point(x:, y:);
  anon = { x: 1 };
  a2 = anon with { x = 2 };
  m_o = match o { Other(x: ox, z: _) -> ox };
  match p {
    Point(x:, y:) -> x + y + a2.x + m_o
  }
}
"#;
    let pun_renamed = edit_source(
        "pun.zed",
        pun_src,
        &EditOptions {
            expect_hash: hash_source_hex(pun_src),
            op: EditOp::Rename {
                old: "Point.x".to_owned(),
                new: "px".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert_eq!(pun_renamed.error_count, 0);
    assert!(
        pun_renamed
            .formatted
            .contains("struct Point { px: int, y: int }")
    );
    assert!(pun_renamed.formatted.contains("Point(px: x, y:)"));
    Ok(())
}

/// Applies one edit to unit `edited` and returns whether unit `down` was re-evaluated.
fn reevaluates(units: &[(&str, &str, &[&str])], edited: &str, src: &str, down: &str) -> bool {
    let inputs = units
        .iter()
        .map(|&(name, source, deps)| IncrementalUnitInput {
            name: name.to_owned(),
            source: source.to_owned(),
            deps: deps.iter().map(|d| (*d).to_owned()).collect(),
        });
    let Ok((mut sess, _)) =
        IncrementalWorkspaceSession::from_units(inputs.collect(), per_symbol_cfg())
    else {
        return false;
    };
    let wave = sess.apply_edits(&[(edited, src)]);
    wave.is_ok_and(|w| w.evaluated_units.iter().any(|u| u == down))
}

#[test]
fn t07_same_unit_references_and_overload_merge_block_cutoff() {
    // A queried export depends on a public type alias, struct, or constant of its
    // own unit: editing that sibling must re-evaluate the downstream unit.
    let d_foo: (&str, &str, &[&str]) =
        ("d", "import u.{foo};\nf(n: int) -> int = foo(n);\n", &["u"]);
    let alias = [
        (
            "u",
            "type T = int;\nfoo(x: T) -> T = x;\nbar() -> int = 1;\n",
            &[][..],
        ),
        d_foo,
    ];
    assert!(reevaluates(
        &alias,
        "u",
        "type T = f64;\nfoo(x: T) -> T = x;\nbar() -> int = 1;\n",
        "d"
    ));
    // Control: an edit to a sibling that `foo` does not reach still cuts off.
    assert!(!reevaluates(
        &alias,
        "u",
        "type T = int;\nfoo(x: T) -> T = x;\nbar() -> int = 2;\n",
        "d"
    ));

    let konst = [
        ("u", "K: int = 3;\nfoo(x: int) -> int = x + K;\n", &[][..]),
        d_foo,
    ];
    assert!(reevaluates(
        &konst,
        "u",
        "K: int = 4;\nfoo(x: int) -> int = x + K;\n",
        "d"
    ));

    let d_mk: (&str, &str, &[&str]) = ("d", "import u.{mk};\nf() -> int = mk().a;\n", &["u"]);
    let field = [
        ("u", "struct S { a: int }\nmk() -> S = S(a: 1);\n", &[][..]),
        d_mk,
    ];
    assert!(reevaluates(
        &field,
        "u",
        "struct S { a: f64 }\nmk() -> S = S(a: 1);\n",
        "d"
    ));

    // Transitive: `foo` reaches `T` only through the public callee `mid`.
    let chain_u = "type T = int;\nmid(x: T) -> T = x;\nfoo(x: int) -> int = mid(x);\n";
    let chain = [("u", chain_u, &[][..]), d_foo];
    let chain_edit = "type T = f64;\nmid(x: T) -> T = x;\nfoo(x: int) -> int = mid(x);\n";
    assert!(reevaluates(&chain, "u", chain_edit, "d"));

    // Transitive through a local helper to a public struct and its method.
    let local_bridge_u = "struct S { a: int }\nS.get() -> int = this.a;\nlocal h() -> S = S(a: 1);\nfoo(x: int) -> int = x + h().get();\n";
    let local_bridge = [("u", local_bridge_u, &[][..]), d_foo];
    let local_bridge_edit = "struct S { a: int }\nS.get() -> int = this.a + 10;\nlocal h() -> S = S(a: 1);\nfoo(x: int) -> int = x + h().get();\n";
    assert!(reevaluates(&local_bridge, "u", local_bridge_edit, "d"));

    // A struct returned by an export carries its methods: editing a method of
    // that struct must re-evaluate a caller that reaches it through `mk`.
    let d_get: (&str, &str, &[&str]) = ("d", "import u.{mk};\nf() -> int = mk().get();\n", &["u"]);
    let method_u = "struct S { a: int }\nS.get() -> int = this.a;\nmk() -> S = S(a: 1);\n";
    let method = [("u", method_u, &[][..]), d_get];
    let method_edit = "struct S { a: int }\nS.get() -> f64 = 1.5;\nmk() -> S = S(a: 1);\n";
    assert!(reevaluates(&method, "u", method_edit, "d"));

    // A top-level function merges with a wildcard unit's overloads of the same
    // name, so a new wildcard overload must re-evaluate the caller.
    let app_fn = "lh(x: int) -> int = x;\nmain() -> f64 = lh(1.5);\n";
    let merge = [
        ("w", "other() -> int = 1;\n", &[][..]),
        ("app", app_fn, &["w"][..]),
    ];
    assert!(reevaluates(
        &merge,
        "w",
        "other() -> int = 1;\nlh(x: f64) -> f64 = x;\n",
        "app"
    ));
    // Control: a type declared in the unit beats the wildcard tier, so no merge.
    let app_ty = "struct P { a: int }\nmain() -> int = P(a: 1).a;\n";
    let own_ty = [
        ("w", "other() -> int = 1;\n", &[][..]),
        ("app", app_ty, &["w"][..]),
    ];
    assert!(!reevaluates(
        &own_ty,
        "w",
        "other() -> int = 1;\nstruct P { a: f64 }\n",
        "app"
    ));
}
