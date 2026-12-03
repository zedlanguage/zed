//! Integration tests for Invariant 18 unused block/`local` bindings,
//! `Copy` `OverloadSetId`-interned `Resolution::Ufcs`, and `Expr::Display`
//! traversal across resolution, export hashing, grants, and import extraction.

use zed_intern::StringInterner;
use zed_resolve::{
    GrantPolicy, PreludeConfig, Resolution, ResolveError, UnitGraph, WorkspaceUnitInput,
    check_package_grants, compute_unit_export_address, extract_all_imports_from_ast, resolve_unit,
    resolve_workspace,
};
use zed_span::FileId;
use zed_syntax::ast::ExprId;
use zed_syntax::parse_module;

fn resolve_src(
    src: &str,
) -> (
    StringInterner,
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
) {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    (interner, parsed, resolved)
}

fn unused_names(interner: &StringInterner, errs: &[ResolveError]) -> Vec<String> {
    errs.iter()
        .filter_map(|e| match e {
            ResolveError::UnusedBinding { name, .. } => interner.resolve(*name).map(str::to_owned),
            _ => None,
        })
        .collect()
}

#[test]
fn unused_block_bindings_and_exemptions_follow_invariant_18() {
    let (interner, _, res) = resolve_src(
        r#"
f(unused_param: int) -> int {
    dead = 1;
    a, b = (2, 3);
    _ = 4;
    _exempt = 5;
    a
}
"#,
    );
    assert_eq!(unused_names(&interner, &res.errors), vec!["dead", "b"]);
}

#[test]
fn nested_shadowing_reports_unread_outer_binding_while_inner_is_read() {
    let (interner, _, res) = resolve_src(
        r#"
f(flag: bool) -> int {
    x = 1;
    res = if flag {
        x = 2;
        x + 1
    } else {
        0
    };
    res
}
"#,
    );
    assert_eq!(unused_names(&interner, &res.errors), vec!["x"]);
}

#[test]
fn nested_local_decls_require_external_read_and_self_recursion_does_not_count() {
    let (interner, _, res) = resolve_src(
        r#"
f(n: int) -> int {
    local unused_helper(k: int) -> int = k + 1;
    local self_rec(k: int) -> int = if k <= 0 { 0 } else { self_rec(k - 1) };
    local _ignored(k: int) -> int = k;
    local used_rec(k: int) -> int = if k <= 0 { 1 } else { used_rec(k - 1) };
    local type UsedAlias = int;
    local type UnusedAlias = int;
    local struct UnusedBox { v: int }
    local struct UsedBox { v: int }
    val: UsedAlias = UsedBox(v: used_rec(n)).v;
    val
}
"#,
    );
    let mut got = unused_names(&interner, &res.errors);
    got.sort();
    assert_eq!(
        got,
        vec!["UnusedAlias", "UnusedBox", "self_rec", "unused_helper"]
    );
}

#[test]
fn top_level_items_struct_fields_and_for_binders_are_exempt_and_all_read_paths_mark_used() {
    let (_, _, res) = resolve_src(
        r#"
top_unused = 42;
local helper_top(x: int) -> int = x + 1;
struct Point { x: int = 0, y: int = 1 }
Point.norm() -> int = this.x + this.y;
take(x: int) -> int = x;

exercise(xs: [int], port_p: int) -> int {
    x = 10;
    y = 20;
    r = { x:, z: y };
    pun_call = take(x:);
    cap = 3;
    cl = (k: int) -> k + cap;
    p = Point(x: 1, y: 2);
    m = p.norm();
    disp = { x -> y };
    set_disp = { r.z, pun_call, cl(1), m };
    empty = {};
    comp = for item in xs { item + 1 };
    local_port = port_p;
    local_port <- 1;
    _ = (disp, set_disp, empty, comp);
    helper_top(0)
}
"#,
    );
    assert!(res.errors.is_empty(), "unexpected errors: {:?}", res.errors);
}

#[test]
fn ufcs_resolution_is_copy_interned_by_overload_set_id_and_shared_across_calls() {
    // Compile-time check that `Resolution` is `Copy`.
    const _: fn(Resolution) -> (Resolution, Resolution) = |r| (r, r);

    let (interner, parsed, res) = resolve_src(
        r#"
struct A { v: int }
struct B { v: int }
A.render() -> int = this.v;
B.render() -> int = this.v + 1;

use_both(a: A, b: B) -> int {
    x = a.render();
    y = b.render();
    z = a.render();
    x + y + z
}
"#,
    );
    assert!(res.errors.is_empty(), "errors: {:?}", res.errors);

    let show_sym = interner.get("render").expect("interned `render`");
    let mut sets = Vec::new();
    for i in 0..parsed.arena.expr_count() {
        let eid = ExprId(i as u32);
        if let Some(Resolution::Ufcs {
            method_name,
            candidates,
        }) = res.expr_resolution(eid).copied()
            && method_name == show_sym
        {
            assert_eq!(res.expr_ufcs_set(eid), Some(candidates));
            assert_eq!(res.overload_candidates(candidates).len(), 2);
            sets.push(candidates);
        }
    }
    assert_eq!(sets.len(), 3, "expected 3 `.show()` UFCS call sites");
    assert!(
        sets.windows(2).all(|w| w[0] == w[1]),
        "all `.show()` calls must share one interned OverloadSetId: {sets:?}"
    );
}

#[test]
fn workspace_ufcs_candidates_and_isolated_per_unit_unused_tracking() {
    let mut interner = StringInterner::new();
    let lib_src = r#"
struct Boxed { v: int }
Boxed.bump() -> int = this.v + lib_fn();
local lib_fn() -> int {
    used = 1;
    used
}
"#;
    let app_src = r#"
import lib;
app(b: lib.Boxed) -> int {
    unused_in_app = 99;
    b.bump()
}
"#;
    let lib_parsed = parse_module(FileId(0), lib_src, &mut interner);
    let app_parsed = parse_module(FileId(1), app_src, &mut interner);
    assert!(lib_parsed.errors.is_empty());
    assert!(app_parsed.errors.is_empty());

    let prelude = PreludeConfig::standard(&mut interner);
    let mut graph = UnitGraph::new();
    let lib_id = graph.add_unit(vec![interner.intern("lib")]);
    let app_id = graph.add_unit(vec![interner.intern("app")]);

    let ws = resolve_workspace(
        &mut graph,
        &[
            WorkspaceUnitInput {
                unit: lib_id,
                arena: &lib_parsed.arena,
                top_decls: &lib_parsed.top_decls,
            },
            WorkspaceUnitInput {
                unit: app_id,
                arena: &app_parsed.arena,
                top_decls: &app_parsed.top_decls,
            },
        ],
        &interner,
        &prelude,
    );

    assert_eq!(unused_names(&interner, &ws.errors), vec!["unused_in_app"]);

    let app_res = ws.units.get(app_id).expect("app resolution");
    let bump_sym = interner.get("bump").expect("bump sym");
    let mut found_ufcs = false;
    for i in 0..app_parsed.arena.expr_count() {
        let eid = ExprId(i as u32);
        if let Some(Resolution::Ufcs {
            method_name,
            candidates,
        }) = app_res.expr_resolution(eid).copied()
            && method_name == bump_sym
        {
            assert_eq!(ws.overload_candidates(candidates).len(), 1);
            found_ufcs = true;
        }
    }
    assert!(
        found_ufcs,
        "expected workspace UFCS resolution for `b.bump()`"
    );
}

#[test]
fn display_expressions_participate_in_export_hash_grants_and_import_walks() {
    let mut interner = StringInterner::new();
    let s1 = parse_module(
        FileId(0),
        "local h = 7;\nlocal le() -> Map(int, int) = {};\nlocal ls() -> Set(int) = { h, 2 };\nlocal lm() -> Map(int, int) = { 1 -> h };\na() -> Map(int, int) = le();\nb() -> Set(int) = ls();\nc() -> Map(int, int) = lm();\n",
        &mut interner,
    );
    let s2 = parse_module(
        FileId(1),
        "local h = 7;\nlocal le() -> Map(int, int) = {};\nlocal ls() -> Set(int) = { h, 3 };\nlocal lm() -> Map(int, int) = { 1 -> h };\na() -> Map(int, int) = le();\nb() -> Set(int) = ls();\nc() -> Map(int, int) = lm();\n",
        &mut interner,
    );
    let s3 = parse_module(
        FileId(2),
        "local h = 8;\nlocal le() -> Map(int, int) = {};\nlocal ls() -> Set(int) = { h, 2 };\nlocal lm() -> Map(int, int) = { 1 -> h };\na() -> Map(int, int) = le();\nb() -> Set(int) = ls();\nc() -> Map(int, int) = lm();\n",
        &mut interner,
    );
    assert!(s1.errors.is_empty() && s2.errors.is_empty() && s3.errors.is_empty());

    let h1 = compute_unit_export_address(&s1.arena, &s1.top_decls, &interner);
    let h1_repeat = compute_unit_export_address(&s1.arena, &s1.top_decls, &interner);
    let h2 = compute_unit_export_address(&s2.arena, &s2.top_decls, &interner);
    let h3 = compute_unit_export_address(&s3.arena, &s3.top_decls, &interner);
    assert_eq!(h1, h1_repeat);
    assert_ne!(h1, h2);
    assert_ne!(h1, h3);

    // Nested import inside a display entry is discovered by `extract_all_imports_from_ast`.
    let nested = parse_module(
        FileId(3),
        "m() -> Map(int, int) = { 1 -> ({ import dep; dep.v }) };\ns() -> Set(int) = { ({ import dep2; dep2.x }) };\n",
        &mut interner,
    );
    assert!(nested.errors.is_empty(), "{:?}", nested.errors);
    let imps = extract_all_imports_from_ast(&nested.arena, &nested.top_decls);
    assert_eq!(imps.len(), 2);

    // Grant scan traverses display literals cleanly.
    let grant_mod = parse_module(
        FileId(4),
        "f() -> Map(int, int) = { 1 -> now() };\ng() -> Set(int) = { now() };\n",
        &mut interner,
    );
    assert!(grant_mod.errors.is_empty(), "{:?}", grant_mod.errors);
    let prelude = PreludeConfig::standard(&mut interner);
    let mut graph = UnitGraph::new();
    let uid = graph.add_unit(vec![interner.intern("u")]);
    let ws = resolve_workspace(
        &mut graph,
        &[WorkspaceUnitInput {
            unit: uid,
            arena: &grant_mod.arena,
            top_decls: &grant_mod.top_decls,
        }],
        &interner,
        &prelude,
    );
    let path = vec!["u".to_owned()];
    let violations = check_package_grants(
        uid,
        None,
        GrantPolicy::AllNonPrelude,
        &graph,
        &ws,
        &[zed_resolve::UnitGrantInput {
            unit: uid,
            path: &path,
            arena: &grant_mod.arena,
            top_decls: &grant_mod.top_decls,
            package_id: 1,
            own_manifest: None,
            is_dependency: true,
            is_prelude: false,
        }],
        &interner,
    );
    assert!(
        !violations.is_empty(),
        "expected ungranted `clock` capability violation inside display"
    );
}

#[test]
fn self_referential_unused_nested_local_struct_and_type_alias_are_reported() {
    let (interner, _, res) = resolve_src(
        r#"
f() -> int {
    local struct UnusedNode { next: UnusedNode | #none }
    local struct UnusedSelfImport { import UnusedSelfImport, v: int }
    local type UnusedSelf = UnusedSelf | int;
    local struct UsedNode { next: UsedNode | #none }
    local type UsedSelf = UsedSelf | int;
    x: UsedSelf = 1;
    n: UsedNode = UsedNode(next: #none);
    _ = (x, n);
    0
}
"#,
    );
    let mut got = unused_names(&interner, &res.errors);
    got.sort();
    assert_eq!(got, vec!["UnusedNode", "UnusedSelf", "UnusedSelfImport"]);
}

#[test]
fn s3_07_unit_level_local_decls_diagnose_unused_binding_while_exports_and_wildcards_are_exempt() {
    let (interner, _, res) = resolve_src(
        r#"
struct PubS { x: int }
type PubT = int;
pub_k = 1;
pub_f() -> int = 2;

local _ = 10;
local _ignored = 20;

local unused_val = 1;
local unused_fn() -> int = 1;
local unused_rec(n: int) -> int = unused_rec(n - 1);
local PubS.unused_m() -> int = this.x;
local type UnusedT = int;
local type UnusedSelfT = UnusedSelfT | int;
local struct UnusedS { x: int }
local struct UnusedSelfS { next: UnusedSelfS | #none }

local used_val = 3;
local used_fn() -> int = used_val;
local type UsedT = int;
local struct UsedS { x: UsedT }
local UsedS.used_m() -> int = this.x;
entry(u: UsedS) -> int = used_fn() + u.used_m();
"#,
    );
    let mut got = unused_names(&interner, &res.errors);
    got.sort();
    assert_eq!(
        got,
        vec![
            "UnusedS",
            "UnusedSelfS",
            "UnusedSelfT",
            "UnusedT",
            "unused_fn",
            "unused_m",
            "unused_rec",
            "unused_val",
        ],
        "unexpected resolution errors: {:?}",
        res.errors
    );
    assert_eq!(res.errors.len(), 8, "all errors must be UnusedBinding");

    // Clean unit with read locals, wildcards, and unread exported top-level decls -> 0 errors.
    let (_, _, clean) = resolve_src(
        r#"
struct ExportedS { x: int }
type ExportedT = int;
exported_k = 1;
exported_f() -> int = 2;
local _ = 99;
local _unused_prefixed = 100;
local helper_k = 7;
local helper_fn() -> int = helper_k;
local type LocalT = int;
local struct LocalS { v: LocalT }
use_all(s: LocalS) -> int = s.v + helper_fn();
"#,
    );
    assert!(
        clean.errors.is_empty(),
        "expected 0 errors: {:?}",
        clean.errors
    );
}
