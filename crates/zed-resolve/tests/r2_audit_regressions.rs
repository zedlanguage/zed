//! Regression tests for Slice 03 audit findings in `zed-resolve`:
//! - `S3-04`: mutually recursive `local` SCC peer edits always update `@hash`
//! - `S3-05`: `local` UFCS helpers & `local type`/`local struct` aliases update `@hash`
//! - `S3-06`: capability enforcement on UFCS (`s.print()`) & infix (`a ~print~ b`) + shadowing
//! - `S3-12`: capability scanning and call edges inside `Decl::Struct` field defaults
//! - `S3-13`: multi-target `local a, b = ...` / `local _, b = ...` & public multi-target binds
//! - `S3-27`/`S3-28`: `O(1)` `AlphaScope` undo-trail shadowing & cyclic/multi-package grant DP

use std::collections::BTreeSet;

use zed_intern::StringInterner;
use zed_resolve::{
    Capability, GrantPolicy, PackageManifest, PreludeConfig, UnitGrantInput, UnitGraph, UnitId,
    WorkspaceUnitInput, check_package_grants, compute_export_summaries,
    compute_unit_export_address, parse_manifest, resolve_workspace, scan_unit_direct_capabilities,
};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

fn hash_src(src: &str) -> zed_hash::Digest {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors for `{src}`: {:?}",
        parsed.errors
    );
    compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner)
}

fn ws_unit<'a>(unit: UnitId, parsed: &'a ParseOutput) -> WorkspaceUnitInput<'a> {
    WorkspaceUnitInput {
        unit,
        arena: &parsed.arena,
        top_decls: &parsed.top_decls,
    }
}

fn make_grant<'a>(
    unit: UnitId,
    path: &'a [String],
    parsed: &'a ParseOutput,
    package_id: u32,
    own_manifest: Option<&'a PackageManifest>,
    is_dependency: bool,
) -> UnitGrantInput<'a> {
    UnitGrantInput {
        unit,
        path,
        arena: &parsed.arena,
        top_decls: &parsed.top_decls,
        package_id,
        own_manifest,
        is_dependency,
        is_prelude: false,
    }
}

#[test]
fn s3_04_mutually_recursive_local_scc_peer_edit_always_updates_hash() {
    // Exact S3-04 reproducer across 10 different peer constants (covers both
    // preserved and flipped pass-1 digest sort orders): ALL 10 digests must differ!
    let mut seen = BTreeSet::new();
    for k in 2..12 {
        let src = format!(
            "local x(n: int) -> int = if n == 0 {{ 0 }} else {{ z(n - 1) }};\n\
             local z(n: int) -> int = x(n) + {k};\n\
             e() -> int = x(5);\n"
        );
        let d = hash_src(&src);
        assert!(seen.insert(d), "stale @hash collision for z constant k={k}");
    }

    // Renaming AND reordering `x`/`z` still preserves the exact same `@hash`!
    let orig = "local x(n: int) -> int = if n == 0 { 0 } else { z(n - 1) };\n\
                local z(n: int) -> int = x(n) + 2;\n\
                e() -> int = x(5);\n";
    let renamed = "local q(m: int) -> int = p(m) + 2;\n\
                   local p(k: int) -> int = if k == 0 { 0 } else { q(k - 1) };\n\
                   e() -> int = p(5);\n";
    assert_eq!(hash_src(orig), hash_src(renamed));

    // Distinguishing which SCC peer is called (`x(5)` vs `z(5)`).
    let calls_z = "local x(n: int) -> int = if n == 0 { 0 } else { z(n - 1) };\n\
                   local z(n: int) -> int = x(n) + 2;\n\
                   e() -> int = z(5);\n";
    assert_ne!(hash_src(orig), hash_src(calls_z));
}

#[test]
fn s3_05_local_ufcs_helpers_and_local_type_aliases_update_hash() {
    // 1. `local` helper invoked via UFCS (`v.helper()`): editing body updates `@hash`,
    //    dot-selector rename (`x.helper()` vs `x.bump()`) stays distinct to prevent
    //    external/prelude method collisions (`C3-03`), while direct local calls stay
    //    alpha-invariant (`helper(x)` == `bump(x)`).
    let ufcs_v1 = "local helper(v: int) -> int = v + 1;\napi(x: int) -> int = x.helper();\n";
    let ufcs_v2 = "local helper(v: int) -> int = v + 2;\napi(x: int) -> int = x.helper();\n";
    let ufcs_ren = "local bump(q: int) -> int = q + 1;\napi(x: int) -> int = x.bump();\n";
    let dir_v1 = "local helper(v: int) -> int = v + 1;\napi(x: int) -> int = helper(x);\n";
    let dir_ren = "local bump(q: int) -> int = q + 1;\napi(x: int) -> int = bump(x);\n";
    assert_ne!(hash_src(ufcs_v1), hash_src(ufcs_v2));
    assert_ne!(hash_src(ufcs_v1), hash_src(ufcs_ren));
    assert_eq!(hash_src(dir_v1), hash_src(dir_ren));

    // 2. `local type` alias + multi-hop `local type` chain + parameterized `local type`:
    let ty_v1 = "local type Inner = int;\nlocal type Id = [Inner];\napi(x: Id) -> Id = x;\n";
    let ty_v2 = "local type Inner = str;\nlocal type Id = [Inner];\napi(x: Id) -> Id = x;\n";
    let ty_ren = "local type Base = int;\nlocal type Key = [Base];\napi(x: Key) -> Key = x;\n";
    assert_ne!(hash_src(ty_v1), hash_src(ty_v2));
    assert_eq!(hash_src(ty_v1), hash_src(ty_ren));

    let app_v1 = "local type Wrap(T) = [T];\napi(x: Wrap(int)) -> int = 0;\n";
    let app_v2 = "local type Wrap(T) = (T, T);\napi(x: Wrap(int)) -> int = 0;\n";
    let app_ren = "local type Boxed(T) = [T];\napi(x: Boxed(int)) -> int = 0;\n";
    assert_ne!(hash_src(app_v1), hash_src(app_v2));
    assert_eq!(hash_src(app_v1), hash_src(app_ren));

    // 3. `local struct` referenced in `Pat::Ctor`, `StructField::Import`, `Expr::Is`, and `Method`:
    let st_v1 = "local struct LBase { a: int }\n\
                 struct Pub { import LBase, b: int }\n\
                 local LBase.tag() -> int = 1;\n\
                 api(v: LBase) -> int = if v is LBase { match v { LBase(a: n) -> n + v.tag() } } else { 0 };\n";
    let st_v2 = "local struct LBase { a: str }\n\
                 struct Pub { import LBase, b: int }\n\
                 local LBase.tag() -> int = 1;\n\
                 api(v: LBase) -> int = if v is LBase { match v { LBase(a: n) -> n + v.tag() } } else { 0 };\n";
    assert_ne!(hash_src(st_v1), hash_src(st_v2));

    // 4. Exercise every Type/Pat/Stmt/Decl reference walk in `export_hash_refs.rs` on `local` items.
    let refs_v1 = r#"
local type LLeaf = int;
local type LBox(T) = [T];
local struct LS { a: LLeaf }
local struct LSub { import LS, import m.Ext, import LBox(LLeaf), f: { k: LLeaf } }
local type LComplex = (LLeaf, LBox(LLeaf)) | (LLeaf & !LLeaf) | (LLeaf \ LLeaf) | #ok(LLeaf) | #atom | _ | m.T | m.Box(int) | LLeaf[0..=10] | LLeaf[0..] | ((x: LLeaf) -> LLeaf);
local typed_v: LComplex = 1;
local sig_fn: (x: LLeaf) -> LLeaf;
local rich_local(p: LSub) -> LLeaf {
    x: LLeaf = p.a; f = (u) -> u; u = x; if x == 0 { f(u:) }; r = (0.. else 0); b = x is LLeaf;
    e = (match p {
        LSub(f: { k: (a, _) }) -> a, LS(a:) -> a, m.C(a: w) -> w, (0..=5) -> 1, (0..) -> 2,
        (y is LLeaf) -> y, #ok(z) -> z, [h, ..t] -> h, _ -> typed_v,
    }) else #err(e2) -> e2;
    return if b { e + r } else { 0 };
}
api(p: LSub) -> LLeaf = rich_local(p);
"#;
    let refs_v2 = refs_v1.replace("local type LLeaf = int;", "local type LLeaf = f64;");
    assert_ne!(hash_src(refs_v1), hash_src(&refs_v2));
}

#[test]
fn s3_13_and_s3_27_multi_target_binds_and_alpha_scope_undo_trail() {
    // 1. `local a, b = (1, 2);` registers BOTH `a` and `b` with distinct slot digests.
    let pair_v1 = "local a, b = (1, 2);\ne() -> int = b;\n";
    let pair_v2 = "local a, b = (1, 99);\ne() -> int = b;\n";
    let pair_a = "local a, b = (1, 2);\ne() -> int = a;\n";
    let pair_ren = "local x, y = (1, 2);\ne() -> int = y;\n";
    assert_ne!(hash_src(pair_v1), hash_src(pair_v2));
    assert_ne!(hash_src(pair_v1), hash_src(pair_a));
    assert_eq!(hash_src(pair_v1), hash_src(pair_ren));

    // 2. `local _, b = (1, 2);` registers `b` properly and tracks transitive local refs!
    let wild_v1 = "local k = 5;\nlocal _, b = (1, k);\ne() -> int = b;\n";
    let wild_v2 = "local k = 6;\nlocal _, b = (1, k);\ne() -> int = b;\n";
    let wild_ren = "local m = 5;\nlocal _, y = (1, m);\ne() -> int = y;\n";
    assert_ne!(hash_src(wild_v1), hash_src(wild_v2));
    assert_eq!(hash_src(wild_v1), hash_src(wild_ren));

    // 3. Public multi-target `_, pub_b = (1, 2);` and `p1, p2 = (1, 2);` export all named targets.
    let mut interner = StringInterner::new();
    let parsed = parse_module(
        FileId(0),
        "_, pub_b = (1, 2);\np1, p2 = (3, 4);\n",
        &mut interner,
    );
    assert!(parsed.errors.is_empty());
    let summaries = compute_export_summaries(&parsed.arena, &parsed.top_decls, &interner);
    let names: Vec<&str> = summaries.iter().map(|s| s.name.as_str()).collect();
    assert_eq!(names, vec!["p1", "p2", "pub_b"]);
    assert_ne!(summaries[0].digest, summaries[1].digest);

    // 4. `S3-27` undo-trail `AlphaScope`: outer `x` shadowed inside block, restored after block exit!
    let sh_a = "f(x: int) -> int { y = { x = 10; x + 1 }; return x + y; }\n";
    let sh_b = "f(x: int) -> int { q = { inner = 10; inner + 1 }; return x + q; }\n";
    let sh_diff = "f(x: int) -> int { y = { x = 10; y2 = x + 1; y2 }; return y + y; }\n";
    assert_eq!(hash_src(sh_a), hash_src(sh_b));
    assert_ne!(hash_src(sh_a), hash_src(sh_diff));
}

#[test]
fn s3_06_and_s3_12_detect_ufcs_infix_and_struct_default_capabilities_with_shadowing() {
    let mut interner = StringInterner::new();
    let dep_src = r#"
local clock_helper() -> int = now();
struct Config {
    ts: int = now(),
    ts2: int = clock_helper(),
}
ufcs_print(s: str) -> int = s.print();
infix_print(a: str, b: str) -> int = a ~print~ b;
make_cfg() -> Config = Config();
struct PureBox { v: int }
PureBox.now() -> int = this.v;
shadowed_ok(b: PureBox) -> int {
    print = (x: int, y: int) -> x + y;
    return b.now() + (1 ~print~ 2);
}
"#;
    let helper_src = "print(x: int) -> int = x + 1;\n";
    let main_src = r#"
import dep;
import helper;
main() -> int = dep.ufcs_print("hi") + dep.infix_print("a", "b") + helper.print(1) + dep.shadowed_ok(dep.PureBox(v: 1));
"#;
    let dep_p = parse_module(FileId(0), dep_src, &mut interner);
    let helper_p = parse_module(FileId(1), helper_src, &mut interner);
    let main_p = parse_module(FileId(2), main_src, &mut interner);
    let main_cfg_p = parse_module(
        FileId(3),
        "import dep;\nmain() -> int = { _ = dep.make_cfg(); 0 };\n",
        &mut interner,
    );
    let main_shadow_p = parse_module(
        FileId(4),
        "import dep;\nimport helper;\nmain() -> int = helper.print(1) + dep.shadowed_ok(dep.PureBox(v: 1));\n",
        &mut interner,
    );
    assert!(
        dep_p.errors.is_empty()
            && helper_p.errors.is_empty()
            && main_p.errors.is_empty()
            && main_cfg_p.errors.is_empty()
            && main_shadow_p.errors.is_empty()
    );

    // Direct AST scan catches UFCS `print`, infix `print`, and struct default `now()`!
    let scanned = scan_unit_direct_capabilities(&dep_p.arena, &dep_p.top_decls, &interner);
    assert!(
        scanned.iter().any(
            |(n, u)| n == "ufcs_print" && u.capability == Capability::Named("stdio".to_owned())
        )
    );
    assert!(
        scanned
            .iter()
            .any(|(n, u)| n == "infix_print"
                && u.capability == Capability::Named("stdio".to_owned()))
    );
    assert!(
        scanned
            .iter()
            .any(|(n, u)| n == "Config" && u.capability == Capability::Named("clock".to_owned()))
    );

    // Workspace check 1: UFCS + infix `print` require `dep: stdio;`!
    let prelude = PreludeConfig::standard(&mut interner);
    let mut g1 = UnitGraph::new();
    let ud1 = g1.add_unit(vec![interner.intern("dep")]);
    let uh1 = g1.add_unit(vec![interner.intern("helper")]);
    let um1 = g1.add_unit(vec![interner.intern("main")]);
    let ws1 = resolve_workspace(
        &mut g1,
        &[
            ws_unit(ud1, &dep_p),
            ws_unit(uh1, &helper_p),
            ws_unit(um1, &main_p),
        ],
        &interner,
        &prelude,
    );
    let pd = vec!["dep".to_owned()];
    let ph = vec!["helper".to_owned()];
    let pm = vec!["main".to_owned()];
    let in1 = [
        make_grant(ud1, &pd, &dep_p, 1, None, true),
        make_grant(uh1, &ph, &helper_p, 2, None, true),
        make_grant(um1, &pm, &main_p, 0, None, false),
    ];
    let v1 = check_package_grants(
        um1,
        None,
        GrantPolicy::AllNonPrelude,
        &g1,
        &ws1,
        &in1,
        &interner,
    );
    let viol_decls: BTreeSet<&str> = v1.iter().map(|v| v.decl_name.as_str()).collect();
    assert!(
        viol_decls.contains("ufcs_print"),
        "missed UFCS print: {v1:?}"
    );
    assert!(
        viol_decls.contains("infix_print"),
        "missed infix print: {v1:?}"
    );
    assert!(
        !viol_decls.contains("shadowed_ok"),
        "false positive on shadowed: {v1:?}"
    );
    assert!(
        !viol_decls.contains("print"),
        "false positive on helper.print: {v1:?}"
    );

    // Workspace check 2: Shadowed `b.now()`, shadowed `1 ~print~ 2`, and `helper.print(1)` -> 0 violations!
    let mut g2 = UnitGraph::new();
    let ud2 = g2.add_unit(vec![interner.intern("dep")]);
    let uh2 = g2.add_unit(vec![interner.intern("helper")]);
    let um2 = g2.add_unit(vec![interner.intern("main")]);
    let ws2 = resolve_workspace(
        &mut g2,
        &[
            ws_unit(ud2, &dep_p),
            ws_unit(uh2, &helper_p),
            ws_unit(um2, &main_shadow_p),
        ],
        &interner,
        &prelude,
    );
    let in2 = [
        make_grant(ud2, &pd, &dep_p, 1, None, true),
        make_grant(uh2, &ph, &helper_p, 2, None, true),
        make_grant(um2, &pm, &main_shadow_p, 0, None, false),
    ];
    let v2 = check_package_grants(
        um2,
        None,
        GrantPolicy::AllNonPrelude,
        &g2,
        &ws2,
        &in2,
        &interner,
    );
    assert!(v2.is_empty(), "expected 0 violations when shadowed: {v2:?}");

    // Workspace check 3: Struct field default `now()` and call edge `Config -> clock_helper -> now()`!
    let mut g3 = UnitGraph::new();
    let ud3 = g3.add_unit(vec![interner.intern("dep")]);
    let um3 = g3.add_unit(vec![interner.intern("main")]);
    let ws3 = resolve_workspace(
        &mut g3,
        &[ws_unit(ud3, &dep_p), ws_unit(um3, &main_cfg_p)],
        &interner,
        &prelude,
    );
    let in3 = [
        make_grant(ud3, &pd, &dep_p, 1, None, true),
        make_grant(um3, &pm, &main_cfg_p, 0, None, false),
    ];
    let v3 = check_package_grants(
        um3,
        None,
        GrantPolicy::AllNonPrelude,
        &g3,
        &ws3,
        &in3,
        &interner,
    );
    assert!(
        v3.iter()
            .any(|v| v.decl_name == "Config"
                && v.capability == Capability::Named("clock".to_owned())),
        "missed Config default now(): {v3:?}"
    );
    assert!(
        v3.iter().any(|v| v.decl_name == "clock_helper"
            && v.capability == Capability::Named("clock".to_owned())),
        "missed Config -> clock_helper call edge: {v3:?}"
    );
}

#[test]
fn s3_28_forward_dp_handles_cyclic_calls_and_multi_unit_packages() {
    // Mutually recursive decls + unit-level `@capability("fs")` inside one dep package
    // reached through 4 packages: `p_a` grants, `p_z`/`p_q` deny, and 2-unit package
    // `{pm_z, pm_a}` (same `package_id = 2`) denies -> covers intra-SCC BFS, 2-slot
    // eviction, same-package path replacement (`"pm_a" < "pm_z"`), and unit-level DP!
    let mut interner = StringInterner::new();
    let leaf_p = parse_module(
        FileId(0),
        "@capability(\"fs\");\n\
         ping(n: int) -> int = if n == 0 { 0 } else { pong(n - 1) };\n\
         pong(n: int) -> int = if n == 0 { now() } else { ping(n - 1) };\n",
        &mut interner,
    );
    let pa_p = parse_module(
        FileId(1),
        "import leaf;\ngo() -> int = leaf.ping(2);\n",
        &mut interner,
    );
    let pma_p = parse_module(
        FileId(2),
        "import leaf;\ngo() -> int = leaf.ping(2);\n",
        &mut interner,
    );
    let pmz_p = parse_module(
        FileId(3),
        "import leaf;\nimport p_b_a;\ngo() -> int = leaf.ping(2) + p_b_a.go();\n",
        &mut interner,
    );
    let pq_p = parse_module(
        FileId(4),
        "import leaf;\ngo() -> int = leaf.ping(2);\n",
        &mut interner,
    );
    let pz_p = parse_module(
        FileId(5),
        "import leaf;\ngo() -> int = leaf.ping(2);\n",
        &mut interner,
    );
    let main_p = parse_module(
        FileId(6),
        "import p_a;\nimport p_z;\nimport p_q;\nimport p_b_z;\n\
         main() -> int = p_a.go() + p_z.go() + p_q.go() + p_b_z.go();\n",
        &mut interner,
    );
    assert!(
        leaf_p.errors.is_empty()
            && pa_p.errors.is_empty()
            && pma_p.errors.is_empty()
            && pmz_p.errors.is_empty()
            && pq_p.errors.is_empty()
            && pz_p.errors.is_empty()
            && main_p.errors.is_empty()
    );

    let mut g = UnitGraph::new();
    let ul = g.add_unit(vec![interner.intern("leaf")]);
    let ua = g.add_unit(vec![interner.intern("p_a")]);
    let uma = g.add_unit(vec![interner.intern("p_b_a")]);
    let umz = g.add_unit(vec![interner.intern("p_b_z")]);
    let uq = g.add_unit(vec![interner.intern("p_q")]);
    let uz = g.add_unit(vec![interner.intern("p_z")]);
    let umain = g.add_unit(vec![interner.intern("main")]);
    let prelude = PreludeConfig::standard(&mut interner);
    let ws = resolve_workspace(
        &mut g,
        &[
            ws_unit(ul, &leaf_p),
            ws_unit(ua, &pa_p),
            ws_unit(uma, &pma_p),
            ws_unit(umz, &pmz_p),
            ws_unit(uq, &pq_p),
            ws_unit(uz, &pz_p),
            ws_unit(umain, &main_p),
        ],
        &interner,
        &prelude,
    );
    let allow_leaf = parse_manifest(FileId(10), "grants = \"leaf: clock, fs;\";\n").unwrap();
    let deny_all = parse_manifest(FileId(11), "version = \"0.1.0\";\n").unwrap();
    let (pl, pa, pma, pmz, pq, pz, pmain) = (
        vec!["leaf".to_owned()],
        vec!["p_a".to_owned()],
        vec!["p_b_a".to_owned()],
        vec!["p_b_z".to_owned()],
        vec!["p_q".to_owned()],
        vec!["p_z".to_owned()],
        vec!["main".to_owned()],
    );
    let inputs = [
        make_grant(ul, &pl, &leaf_p, 5, Some(&deny_all), true),
        make_grant(ua, &pa, &pa_p, 1, Some(&allow_leaf), true),
        make_grant(uma, &pma, &pma_p, 2, Some(&deny_all), true),
        make_grant(umz, &pmz, &pmz_p, 2, Some(&deny_all), true),
        make_grant(uq, &pq, &pq_p, 4, Some(&deny_all), true),
        make_grant(uz, &pz, &pz_p, 3, Some(&deny_all), true),
        make_grant(umain, &pmain, &main_p, 0, None, false),
    ];
    let viols = check_package_grants(
        umain,
        Some(&allow_leaf),
        GrantPolicy::AllNonPrelude,
        &g,
        &ws,
        &inputs,
        &interner,
    );
    assert_eq!(viols.len(), 2, "expected clock + fs violations: {viols:?}");
    let clock_v = viols
        .iter()
        .find(|v| v.capability == Capability::Named("clock".to_owned()))
        .expect("clock violation");
    assert_eq!(clock_v.denying_package.as_deref(), Some("p_b_a"));
    let expected_chain = ["main", "p_b_z.go", "p_b_a.go", "leaf.ping", "leaf.pong"];
    assert_eq!(clock_v.call_chain, expected_chain);
    let fs_v = viols
        .iter()
        .find(|v| v.capability == Capability::Named("fs".to_owned()))
        .expect("fs violation");
    assert_eq!(fs_v.denying_package.as_deref(), Some("p_b_a"));
}
