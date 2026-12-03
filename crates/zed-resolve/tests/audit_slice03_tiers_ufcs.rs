//! Regression tests for `A3-16` (normative 4-tier resolution & deferred
//! selective-import ambiguity), `C3-10` (callable struct fields & param-shadowed
//! UFCS), and `C3-18` (cached `OverloadSetId` UFCS lookup & `expr_ufcs_set`).

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::StringInterner;
use zed_resolve::{
    ByteEntryKind, DefKind, LexicalEnv, PackageByteEntry, PinFile, PinKind, PreludeConfig,
    ResolveError, ScopeKind, UnitGraph, UnitId, Visibility, WorkspaceUnitInput,
    compute_unit_export_address, hash_package_byte_entries, resolve_unit, resolve_workspace,
};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Expr, ExprId};
use zed_syntax::parse_module;

#[test]
fn a3_16_four_tier_resolution_and_deferred_selective_import_ambiguity() {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);
    let a_src = "k = 1;\ntype T = int;\novl(x: int) -> int = x;\n";
    let b_src = "k = 2;\ntype T = bool;\novl(x: f64) -> f64 = x;\n";

    // 1. Unused conflicting selective imports emit 0 errors; duplicate identical import is idempotent.
    let unused_src = "import a.{k, T};\nimport a.{k, T};\nimport b.{k, T};\nmain() -> int = 0;\n";
    // 2. Conflicting selective imports shadowed by Tier-2 unit decls emit 0 errors.
    let shadowed_src =
        "import a.{k, T};\nimport b.{k, T};\nk = 42;\ntype T = f64;\nmain(x: T) -> int = k;\n";
    // 3. Used conflicting selective value, type, and method receiver emit AmbiguousName at use site.
    let used_amb_src =
        "import a.{k, T};\nimport b.{k, T};\nT.tag() -> int = 1;\nmain(x: T) -> int = k;\n";
    // 4. Cross-tier function overload merging (Tier 3 a.ovl + Tier 3 b.ovl + Tier 2 ovl).
    let merge_src =
        "import a.{ovl};\nimport b.{ovl};\novl(x: bool) -> bool = x;\nmain() -> int = ovl(1);\n";

    for (label, src, expect_amb) in [
        ("unused", unused_src, 0usize),
        ("shadowed", shadowed_src, 0usize),
        ("used_amb", used_amb_src, 3usize),
        ("merge", merge_src, 0usize),
    ] {
        let pa = parse_module(FileId(0), a_src, &mut interner);
        let pb = parse_module(FileId(1), b_src, &mut interner);
        let pm = parse_module(FileId(2), src, &mut interner);
        let mut graph = UnitGraph::new();
        let ua = graph.add_unit(vec![interner.intern("a")]);
        let ub = graph.add_unit(vec![interner.intern("b")]);
        let um = graph.add_unit(vec![interner.intern("m")]);
        let ws = resolve_workspace(
            &mut graph,
            &[
                WorkspaceUnitInput {
                    unit: ua,
                    arena: &pa.arena,
                    top_decls: &pa.top_decls,
                },
                WorkspaceUnitInput {
                    unit: ub,
                    arena: &pb.arena,
                    top_decls: &pb.top_decls,
                },
                WorkspaceUnitInput {
                    unit: um,
                    arena: &pm.arena,
                    top_decls: &pm.top_decls,
                },
            ],
            &interner,
            &prelude,
        );
        let amb_count = ws
            .errors
            .iter()
            .filter(|e| matches!(e, ResolveError::AmbiguousName { candidates, .. } if candidates.len() == 2))
            .count();
        assert_eq!(
            amb_count, expect_amb,
            "case {label}: errors={:?}",
            ws.errors
        );
        if expect_amb == 0 {
            assert!(
                ws.errors.is_empty(),
                "case {label} unexpected errors: {:?}",
                ws.errors
            );
        }
    }
}

#[test]
fn c3_10_and_c3_18_callable_fields_param_shadowed_ufcs_and_cached_ufcs_set() {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);
    let src = "\
struct Handler { on_click: (int) -> int }
fire(h: Handler) -> int = h.on_click(42);
struct Point { x: int }
scale(p: Point, k: int) -> int = p.x * k;
run(p: Point, scale: int) -> int = p.scale(scale);
";
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty());
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "callable struct field + param-shadowed UFCS must resolve cleanly: {:?}",
        resolved.errors
    );
    let scale_fn = resolved.decl_def(parsed.top_decls[3]);
    assert!(scale_fn.is_some());
    let scale_sym = interner.intern("scale");
    let mut saw_scale_ufcs_set = false;
    for raw in 0..parsed.arena.expr_count() as u32 {
        let eid = ExprId(raw);
        if let Some(Expr::MethodCall { method, .. }) = parsed.arena.expr(eid)
            && *method == scale_sym
            && let Some(set_id) = resolved.expr_ufcs_set(eid)
            && let Some(set) = resolved.overload_set(set_id)
            && let Some(fn_def) = scale_fn
        {
            assert!(set.candidates.contains(&fn_def));
            saw_scale_ufcs_set = true;
        }
    }
    assert!(saw_scale_ufcs_set);

    // Direct LexicalEnv::lookup_ufcs_set cache hit + invalidation on define/register/exit.
    let mut env = LexicalEnv::with_prelude(&prelude);
    let show = interner.intern("my_custom_ufcs");
    let sp = Span::new(FileId(0), BytePos(0), BytePos(4));
    assert!(env.lookup_ufcs_set(show).is_none());
    assert!(env.lookup_ufcs_set(show).is_none());
    let _s1 = env.enter_scope(ScopeKind::Unit, UnitId(0), sp);
    let d1 = env.define_value(show, DefKind::Func, Visibility::Public, sp, true, true);
    assert!(d1.is_ok());
    let id1 = env.lookup_ufcs_set(show);
    assert!(id1.is_some());
    assert_eq!(id1, env.lookup_ufcs_set(show));
    let _s2 = env.enter_scope(ScopeKind::Unit, UnitId(0), sp);
    let d2 = env.define_value(show, DefKind::Func, Visibility::Public, sp, true, true);
    assert!(d2.is_ok());
    let id2 = env.lookup_ufcs_set(show);
    assert!(id2.is_some());
    assert_ne!(id1, id2);
    if let (Ok(def1), Ok(def2)) = (d1, d2) {
        assert_eq!(env.lookup_ufcs(show), vec![def1, def2]);
    }
    let _s3 = env.enter_scope(ScopeKind::Block, UnitId(0), sp);
    let d3 = env.define_value(show, DefKind::Func, Visibility::Local, sp, false, true);
    assert!(d3.is_ok());
    if let Ok(def3) = d3 {
        assert_eq!(env.lookup_ufcs(show), vec![def3]);
    }
    env.exit_scope();
    assert_eq!(env.lookup_ufcs_set(show), id2);
    env.exit_scope();
    assert_eq!(env.lookup_ufcs_set(show), id1);
}

#[test]
fn covers_symmetric_overloaded_scc_ambiguous_struct_ctor_env_and_pins() {
    // 1. Symmetric 2-node SCC with overloaded local peers exercises rooted overload sorting.
    let scc_a = "\
local p(x: int) -> int = if x == 0 { 1 } else { q(x - 1) };
local p(x: f64) -> int = 2;
local q(x: int) -> int = if x == 0 { 1 } else { p(x - 1) };
local q(x: f64) -> int = 2;
api(k: int) -> int = p(k);
";
    let scc_b = "\
local v(x: f64) -> int = 2;
local v(x: int) -> int = if x == 0 { 1 } else { u(x - 1) };
local u(x: f64) -> int = 2;
local u(x: int) -> int = if x == 0 { 1 } else { v(x - 1) };
api(k: int) -> int = u(k);
";
    let hash_one = |src: &str| {
        let mut i = StringInterner::new();
        let p = parse_module(FileId(0), src, &mut i);
        assert!(p.errors.is_empty(), "{:?}", p.errors);
        compute_unit_export_address(&p.arena, &p.top_decls, &i)
    };
    assert_eq!(hash_one(scc_a), hash_one(scc_b));
    let q_loc_v1 = "\
import pkg.a;
local m(x: int) -> int = 1;
local f(x: int) -> int = a.m(x) + a.m + a?.m;
api(x: int) -> int = f(x);
";
    let q_loc_v2 = q_loc_v1.replace("local m(x: int) -> int = 1;", "local m(x: int) -> int = 9;");
    assert_eq!(hash_one(q_loc_v1), hash_one(&q_loc_v2));

    // 2. Ambiguous selective struct in value/ctor position + duplicate local bind + duplicate type param.
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);
    let pa = parse_module(FileId(0), "struct S { x: int }\n", &mut interner);
    let pb = parse_module(FileId(1), "struct S { x: int }\n", &mut interner);
    let pm = parse_module(
        FileId(2),
        "import a.{S};\nimport b.{S};\nstruct Bad(T, T) { v: T }\nf() -> int { x = 1; x = 2; return S(x: x).x; }\n",
        &mut interner,
    );
    let mut g = UnitGraph::new();
    let ua = g.add_unit(vec![interner.intern("a")]);
    let ub = g.add_unit(vec![interner.intern("b")]);
    let um = g.add_unit(vec![interner.intern("m")]);
    let ws = resolve_workspace(
        &mut g,
        &[
            WorkspaceUnitInput {
                unit: ua,
                arena: &pa.arena,
                top_decls: &pa.top_decls,
            },
            WorkspaceUnitInput {
                unit: ub,
                arena: &pb.arena,
                top_decls: &pb.top_decls,
            },
            WorkspaceUnitInput {
                unit: um,
                arena: &pm.arena,
                top_decls: &pm.top_decls,
            },
        ],
        &interner,
        &prelude,
    );
    assert!(ws.errors.iter().any(|e| matches!(
        e,
        ResolveError::AmbiguousName { candidates, .. } if candidates.len() == 2
    )));
    assert!(
        ws.errors
            .iter()
            .filter(|e| matches!(e, ResolveError::DuplicateDef { .. }))
            .count()
            >= 2
    );

    // 3. Direct LexicalEnv edges: lookup_type, bind_existing_value vs unit alias, cold lookup_ufcs,
    //    and SpellingIndex::nearest_in_scope across >64 visible symbols.
    let mut env = LexicalEnv::with_prelude(&prelude);
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let _u = env.enter_scope(ScopeKind::Unit, UnitId(0), sp);
    let u_alias = interner.intern("mod_a");
    assert!(!env.is_unit_bound_in_current_scope(u_alias));
    assert!(env.define_unit_alias(u_alias, UnitId(1), sp).is_ok());
    assert!(env.is_unit_bound_in_current_scope(u_alias));
    assert!(matches!(
        env.bind_existing_value(u_alias, zed_resolve::DefId(0), sp, false),
        Err(ResolveError::AmbiguousName { .. })
    ));
    let ty_sym = interner.intern("MyTy");
    assert!(env.lookup_type(ty_sym).is_none());
    let ty_def = env.define_type(ty_sym, DefKind::Type, Visibility::Public, sp, true);
    assert!(ty_def.is_ok());
    assert_eq!(env.lookup_type(ty_sym), ty_def.ok());
    let cold_fn = interner.intern("cold_ufcs_fn");
    assert!(
        env.define_value(cold_fn, DefKind::Func, Visibility::Public, sp, true, true)
            .is_ok()
    );
    assert_eq!(env.lookup_ufcs(cold_fn).len(), 1);
    for idx in 0..80 {
        let s = interner.intern(&format!("visible_fn_{idx:03}"));
        let _ = env.define_value(s, DefKind::Func, Visibility::Public, sp, true, true);
    }
    let typo = interner.intern("visible_fn_04x");
    let hints = env.suggest_value_typos(&interner, typo, 3);
    assert!(!hints.is_empty());

    // 4. PinFile upsert (new key), upsert_many on non-empty PinFile, malformed 2-token line,
    //    and PackageByteEntry duplicate-path tie-breakers (kind & content).
    let d1 = Hasher::hash_str(Domain::Module, "one");
    let d2 = Hasher::hash_str(Domain::Module, "two");
    let mut pf = PinFile::new();
    pf.upsert(PinKind::Unit, "alpha".to_owned(), d1);
    pf.upsert_many([(PinKind::Unit, "alpha".to_owned(), d2)]);
    assert_eq!(pf.entries.len(), 1);
    assert_eq!(pf.entries[0].digest, d2);
    assert!(PinFile::parse(FileId(0), "unit deadbeef\n").is_err());

    let dup_a = [
        PackageByteEntry {
            rel_path: "same".to_owned(),
            kind: ByteEntryKind::Symlink,
            content: b"b".to_vec(),
        },
        PackageByteEntry {
            rel_path: "same".to_owned(),
            kind: ByteEntryKind::File,
            content: b"z".to_vec(),
        },
        PackageByteEntry {
            rel_path: "same".to_owned(),
            kind: ByteEntryKind::File,
            content: b"a".to_vec(),
        },
    ];
    let dup_b = [dup_a[2].clone(), dup_a[0].clone(), dup_a[1].clone()];
    assert_ne!(hash_package_byte_entries(&dup_a), Digest::ZERO);
    assert_eq!(
        hash_package_byte_entries(&dup_a),
        hash_package_byte_entries(&dup_b)
    );
}
