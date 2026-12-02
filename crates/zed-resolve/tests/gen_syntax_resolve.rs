//! Downstream resolution, import-extraction, grant-scanning, and export-hash
//! regression tests covering generation `loop`, `initial`, `while`/`until`/`break`,
//! `IndexedDef`, keyed pushes, `*.` mutating calls, and `with facet(...)`.

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_intern::Interner;
use zed_resolve::{
    PreludeConfig, ResolveError, compute_export_summaries, compute_unit_export_address,
    extract_all_imports_from_ast, resolve_unit, scan_unit_direct_capabilities,
};
use zed_span::FileId;
use zed_syntax::parser::parse_module;

fn export_digest(src: &str, name: &str) -> Digest {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let summaries = compute_export_summaries(&parsed.arena, &parsed.top_decls, &interner);
    summaries
        .into_iter()
        .find(|s| s.name == name)
        .map(|s| s.digest)
        .unwrap_or_else(|| panic_missing(name))
}

fn unit_digest(src: &str) -> Digest {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner)
}

fn panic_missing(name: &str) -> Digest {
    assert!(!name.is_empty(), "missing export `{name}`");
    Digest::ZERO
}

#[test]
fn resolves_self_referential_indexed_defs_and_generation_syntax_cleanly() {
    let src = r#"
cdf[i in 0..<10] = cdf[i - 1] + i with cdf[-1] = 0;
local lut[j in 0..<4] = lut[j - 1] + j with lut[0] = 0;

run(n: int, p0: int) -> int {
  w = loop t {
    initial pos = p0;
    initial vel: int = 1 with carryForward;
    initial w::frames[-2].pos = -1;
    initial a[0] = 0;
    while t < n;
    local tmp = pos + vel + lut[1];
    pos' = pos + tmp;
    vel' = vel + 1;
    a[t] <- tmp;
    pos*.bump(1);
    if tmp < 0 { break; };
    local step_arr[k in 0..<n] = step_arr[k - 1] + k with step_arr[-1] = 0;
    prefix[k in 0..<n] = prefix[k - 1] + k with prefix[-1] = 0;
    until pos' > 10;
  };
  win = w::frames with bound(4);
  for k in 0..<n where k > 0 {
    while k < 5;
    if k == 3 { break; };
    until k == 4;
    k
  };
  win
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );

    let imports = extract_all_imports_from_ast(&parsed.arena, &parsed.top_decls);
    assert!(imports.is_empty());

    let caps = scan_unit_direct_capabilities(&parsed.arena, &parsed.top_decls, &interner);
    assert!(caps.is_empty());

    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    assert!(!resolved.defs.is_empty());

    // Self-referential top-level (`cdf`, `lut`) and local (`step_arr`, `prefix`)
    // IndexedDefs must NEVER trigger `UnresolvedName` for themselves.
    let unresolved_names: Vec<&str> = resolved
        .errors
        .iter()
        .filter_map(|err| match err {
            ResolveError::UnresolvedName { name, .. } => interner.resolve(*name),
            _ => None,
        })
        .collect();
    for self_name in ["cdf", "lut", "step_arr", "prefix", "t", "i", "j", "k"] {
        assert!(
            !unresolved_names.contains(&self_name),
            "unexpected UnresolvedName for `{self_name}`: {unresolved_names:?}"
        );
    }

    // Export summaries must include exported `cdf` and `run`, and omit `local lut`.
    let summaries = compute_export_summaries(&parsed.arena, &parsed.top_decls, &interner);
    assert!(
        summaries
            .iter()
            .any(|s| s.name == "cdf" && s.kind == "value"),
        "expected exported `cdf` summary: {summaries:?}"
    );
    assert!(
        summaries
            .iter()
            .any(|s| s.name == "run" && s.kind == "func"),
        "expected exported `run` summary: {summaries:?}"
    );
    assert!(
        !summaries.iter().any(|s| s.name == "lut"),
        "`local lut` must not appear in export summaries: {summaries:?}"
    );
}

#[test]
fn export_hash_is_sensitive_to_gen_nodes_and_alpha_invariant() {
    // 1. `Expr::Loop`: differing bodies/initials/stops produce distinct digests;
    //    alpha-renaming step var & initial var produces identical digests.
    let loop_a = "f() { loop t { initial x = 0; x' = x + t; until x' > 10; } }\n";
    let loop_alpha = "f() { loop s { initial y = 0; y' = y + s; until y' > 10; } }\n";
    let loop_diff = "f() { loop { initial y = 999; y' = y * 42; until false; } }\n";
    assert_eq!(export_digest(loop_a, "f"), export_digest(loop_alpha, "f"));
    assert_ne!(export_digest(loop_a, "f"), export_digest(loop_diff, "f"));

    // 2. `Expr::MutMethodCall`: differs from other mut calls AND non-mut method calls.
    let mut_a = "f(x: int) { x*.a(1) }\n";
    let mut_b = "f(x: int) { x*.b(999) }\n";
    let non_mut = "f(x: int) { x.a(1) }\n";
    assert_ne!(export_digest(mut_a, "f"), export_digest(mut_b, "f"));
    assert_ne!(export_digest(mut_a, "f"), export_digest(non_mut, "f"));

    // 3. `Expr::WithFacet`: sensitive to facet name and args.
    let facet_a = "f(w: int) { w::frames with bound(4) }\n";
    let facet_b = "f(w: int) { w::frames with bound(999) }\n";
    let facet_c = "f(w: int) { w::frames with window(4) }\n";
    assert_ne!(export_digest(facet_a, "f"), export_digest(facet_b, "f"));
    assert_ne!(export_digest(facet_a, "f"), export_digest(facet_c, "f"));

    // 4. `Stmt::Initial` targets (`Typed`, `Names`, `FrameBoundary`, `Indexed`) & `carryForward`.
    let init_typed_1 = "f() { loop { initial x: int = 0; x' = x + 1; until x' > 1; } }\n";
    let init_typed_2 = "f() { loop { initial x: float = 0; x' = x + 1; until x' > 1; } }\n";
    let init_cf =
        "f() { loop { initial x: int = 0 with carryForward; x' = x + 1; until x' > 1; } }\n";
    assert_ne!(
        export_digest(init_typed_1, "f"),
        export_digest(init_typed_2, "f")
    );
    assert_ne!(
        export_digest(init_typed_1, "f"),
        export_digest(init_cf, "f")
    );

    let init_fb_1 = "f(w: int) { loop { initial w::frames[-2].pos = 0; x' = 1; until x' > 1; } }\n";
    let init_fb_2 = "f(w: int) { loop { initial w::frames[-3].vel = 0; x' = 1; until x' > 1; } }\n";
    assert_ne!(export_digest(init_fb_1, "f"), export_digest(init_fb_2, "f"));

    let init_idx_1 = "f() { loop { initial a[0] = 0; a[0] <- 1; until true; } }\n";
    let init_idx_2 = "f() { loop { initial a[1] = 0; a[0] <- 1; until true; } }\n";
    let push_key_2 = "f() { loop { initial a[0] = 0; a[1] <- 1; until true; } }\n";
    assert_ne!(
        export_digest(init_idx_1, "f"),
        export_digest(init_idx_2, "f")
    );
    assert_ne!(
        export_digest(init_idx_1, "f"),
        export_digest(push_key_2, "f")
    );

    // 5. Top-level & local `IndexedDef`: sensitive to keys/body/boundaries/`local`,
    //    and alpha-invariant for local self-referential renames.
    let top_idx_1 = "cdf[i in 0..<10] = cdf[i - 1] + i with cdf[-1] = 0;\n";
    let top_idx_2 = "cdf[i in 0..<10] = cdf[i - 1] + i with cdf[-1] = 99;\n";
    assert_ne!(
        export_digest(top_idx_1, "cdf"),
        export_digest(top_idx_2, "cdf")
    );

    let loc_idx_a =
        "f(n: int) { prefix[k in 0..<n] = prefix[k - 1] + k with prefix[-1] = 0; prefix }\n";
    let loc_idx_alpha = "f(n: int) { acc[j in 0..<n] = acc[j - 1] + j with acc[-1] = 0; acc }\n";
    let loc_idx_local =
        "f(n: int) { local prefix[k in 0..<n] = prefix[k - 1] + k with prefix[-1] = 0; prefix }\n";
    let loc_idx_bound =
        "f(n: int) { prefix[k in 0..<n] = prefix[k - 1] + k with prefix[-2] = 0; prefix }\n";
    assert_eq!(
        export_digest(loc_idx_a, "f"),
        export_digest(loc_idx_alpha, "f")
    );
    assert_ne!(
        export_digest(loc_idx_a, "f"),
        export_digest(loc_idx_local, "f")
    );
    assert_ne!(
        export_digest(loc_idx_a, "f"),
        export_digest(loc_idx_bound, "f")
    );
}

#[test]
fn export_hash_tracks_local_helper_dependencies_through_gen_constructs() {
    let cases = [
        // Local helper called inside `Expr::Loop` body
        (
            "local h() = 1;\nf() { loop { initial x = h(); x' = x + 1; until x' > 2; } }\n",
            "local h() = 2;\nf() { loop { initial x = h(); x' = x + 1; until x' > 2; } }\n",
        ),
        // Local helper called via `Expr::MutMethodCall` (UFCS method name)
        (
            "local bump(x: int) = x + 1;\nf(p: int) { p*.bump() }\n",
            "local bump(x: int) = x + 2;\nf(p: int) { p*.bump() }\n",
        ),
        // Local helper called inside `Expr::WithFacet` arg
        (
            "local cap() = 4;\nf(w: int) { w::frames with bound(cap()) }\n",
            "local cap() = 8;\nf(w: int) { w::frames with bound(cap()) }\n",
        ),
        // Local `IndexedDef` helper referenced by exported function
        (
            "local lut[i in 0..<4] = i + 1 with lut[0] = 0;\nf() { lut[2] }\n",
            "local lut[i in 0..<4] = i + 9 with lut[0] = 0;\nf() { lut[2] }\n",
        ),
        // Local helper called ONLY inside an `IndexedDef` boundary clause
        (
            "local seed() = 0;\ncdf[i in 0..<4] = i with cdf[-1] = seed();\n",
            "local seed() = 7;\ncdf[i in 0..<4] = i with cdf[-1] = seed();\n",
        ),
        // Local helper called ONLY inside `Stmt::Push` target key
        (
            "local idx() = 0;\nf(a: int) { loop { a[idx()] <- 1; until true; } }\n",
            "local idx() = 1;\nf(a: int) { loop { a[idx()] <- 1; until true; } }\n",
        ),
        // Local helper called ONLY inside `InitTarget::FrameBoundary` key
        (
            "local off() = -1;\nf(w: int) { loop { initial w::frames[off()].x = 0; x' = 1; until true; } }\n",
            "local off() = -2;\nf(w: int) { loop { initial w::frames[off()].x = 0; x' = 1; until true; } }\n",
        ),
        // Local helper called inside `Decl::Push` target key (annotated push decl)
        (
            "local k() = 0;\nf(a: int) { @note a[k()] <- 1; 0 }\n",
            "local k() = 1;\nf(a: int) { @note a[k()] <- 1; 0 }\n",
        ),
        // Two-hop `local -> local` helper dependency through every gen AST form
        // (exercises `collect_decl_referenced_syms` on `loop`, `for`, `initial`
        // Typed/Names/FrameBoundary/Indexed, `IndexedDef`, `Push`, `*.`, `with facet`)
        (
            r#"
local leaf() = 1;
local bump(x: int, d: int) = x + d;
local helper(w: int, a: int) {
  u = loop t {
    initial x: int = leaf();
    initial y = leaf();
    initial w::frames[leaf()].pos = 0;
    initial a[leaf()] = 0;
    a[leaf()] <- leaf();
    @note a[leaf()] <- leaf();
    x*.bump(leaf());
    local sub[i in 0..<leaf()] = sub[i - 1] + i with sub[leaf()] = leaf();
    arr[j in 0..<leaf()] = j with arr[leaf()] = leaf();
    while t < leaf();
    until t > leaf();
  };
  _ = for k in 0..<leaf() where k > 0 { k };
  u::frames with bound(leaf())
}
f(w: int, a: int) { helper(w, a) }
"#,
            r#"
local leaf() = 2;
local bump(x: int, d: int) = x + d;
local helper(w: int, a: int) {
  u = loop t {
    initial x: int = leaf();
    initial y = leaf();
    initial w::frames[leaf()].pos = 0;
    initial a[leaf()] = 0;
    a[leaf()] <- leaf();
    @note a[leaf()] <- leaf();
    x*.bump(leaf());
    local sub[i in 0..<leaf()] = sub[i - 1] + i with sub[leaf()] = leaf();
    arr[j in 0..<leaf()] = j with arr[leaf()] = leaf();
    while t < leaf();
    until t > leaf();
  };
  _ = for k in 0..<leaf() where k > 0 { k };
  u::frames with bound(leaf())
}
f(w: int, a: int) { helper(w, a) }
"#,
        ),
    ];
    for (idx, (src_a, src_b)) in cases.iter().enumerate() {
        assert_ne!(
            unit_digest(src_a),
            unit_digest(src_b),
            "case {idx}: modifying local helper must invalidate unit export address"
        );
    }
}
