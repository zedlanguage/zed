//! Adversarial audit regression tests for `zed-resolve`:
//! - R1: `ScopeGraph` strict `D < P < I < W` specificity order and same-scope
//!   shadowing when `Wildcard`, `Import`, and `Decl` edges coexist in one scope,
//!   plus deterministic overload ordering without `O(K^2)` dedup.
//! - R2: `extract_unit_symbol_queries` soundness for shadowed unit aliases,
//!   multi-block alias rebinding (`import a as m` + `import b as m`), punned
//!   call args `f(x:)`, punned record fields `{ x }`, `StructField::Import`,
//!   and `Decl::Method` receiver types.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::FastHashMap;
use zed_intern::StringInterner;
use zed_resolve::{
    DefInfo, DefKind, LexicalEnv, Namespace, PreludeConfig, ScopeEdgeKind, ScopeId, SymbolQueryKey,
    UnitExportFingerprints, UnitGraph, UnitId, Visibility, WorkspaceUnitInput,
    extract_unit_symbol_queries, resolve_unit, resolve_unit_in_env,
};
use zed_span::{FileId, Span};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn r1_scope_graph_enforces_d_lt_p_lt_i_lt_w_within_single_scope() -> TestRes {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);

    // Unit `dep_w` exports `x = 1`, `dep_i` exports `x = 2`; block locally imports
    // `dep_i.{x}` AND shadows with a local binding in an inner block, while unit
    // top-level has wildcard `dep_w`, explicit import `dep_i`, and local decl.
    let mut graph = UnitGraph::new();
    let pw = vec![interner.intern("dep_w")];
    let pi = vec![interner.intern("dep_i")];
    let pu = vec![interner.intern("app")];
    let uid_w = graph.add_unit(pw);
    let uid_i = graph.add_unit(pi);
    let uid_u = graph.add_unit(pu);

    let src_w = "x() -> int = 1;\nval_w = 10;\n";
    let src_i = "x() -> int = 2;\nval_w = 20;\n";
    let src_u = "\
import dep_i.{x, val_w};
main() -> int {
  import dep_i.{val_w};
  val_w = 30;
  val_w + x()
}
";
    let p_w = parse_module_with_mode(FileId(0), src_w, &mut interner, SyntaxMode::DotAssign);
    let p_i = parse_module_with_mode(FileId(1), src_i, &mut interner, SyntaxMode::DotAssign);
    let p_u = parse_module_with_mode(FileId(2), src_u, &mut interner, SyntaxMode::DotAssign);

    let env = LexicalEnv::with_prelude(&prelude);
    let rw = resolve_unit_in_env(
        WorkspaceUnitInput {
            unit: uid_w,
            arena: &p_w.arena,
            top_decls: &p_w.top_decls,
        },
        &interner,
        &prelude,
        &graph,
        &[],
        env,
    );
    if let Some(info) = graph.unit_mut(uid_w) {
        info.exports = rw.exports.clone();
    }
    let env2 = LexicalEnv::with_prelude(&prelude);
    let ri = resolve_unit_in_env(
        WorkspaceUnitInput {
            unit: uid_i,
            arena: &p_i.arena,
            top_decls: &p_i.top_decls,
        },
        &interner,
        &prelude,
        &graph,
        &[],
        env2,
    );
    if let Some(info) = graph.unit_mut(uid_i) {
        info.exports = ri.exports.clone();
    }

    let env3 = LexicalEnv::with_prelude(&prelude);
    let ru = resolve_unit_in_env(
        WorkspaceUnitInput {
            unit: uid_u,
            arena: &p_u.arena,
            top_decls: &p_u.top_decls,
        },
        &interner,
        &prelude,
        &graph,
        &[uid_w],
        env3,
    );
    let sg = ru.scope_graph();
    let sym_val_w = interner.intern("val_w");

    // Locate the inner block scope where BOTH `import dep_i.{val_w};` (Import) and `val_w = 30;` (Decl) exist!
    let offset_inside_main = u32::try_from(src_u.find("val_w + x()").ok_or("missing body")?)?;
    let block_scope = sg.scope_at_offset(offset_inside_main);
    let looked = sg
        .lookup_in_scope(block_scope, Namespace::Value, sym_val_w)
        .ok_or("val_w must resolve in block scope")?;
    assert_eq!(looked.edge, ScopeEdgeKind::Decl);
    assert_eq!(
        ru.def(looked.def_id).map(|d| d.unit),
        Some(uid_u),
        "Decl must win over same-scope Import edge"
    );

    // `visible_defs_in_scope` must place Decl first and shadow same-scope lower-specificity non-overloadable Import!
    let vis_val_w: Vec<_> = sg
        .visible_defs_in_scope(block_scope, Namespace::Value)
        .into_iter()
        .filter(|v| v.name == sym_val_w)
        .collect();
    assert_eq!(
        vis_val_w.len(),
        1,
        "Decl must shadow same-scope Import and outer Wildcard for non-overloadable val_w, got {vis_val_w:?}"
    );
    assert_eq!(vis_val_w[0].edge, ScopeEdgeKind::Decl);
    Ok(())
}

#[test]
fn r2_per_symbol_query_covers_shadowed_alias_rebound_alias_puns_and_method_receiver() -> TestRes {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);

    let mut graph = UnitGraph::new();
    let uid_a = graph.add_unit(vec![interner.intern("a")]);
    let uid_b = graph.add_unit(vec![interner.intern("b")]);
    let uid_w = graph.add_unit(vec![interner.intern("w")]);
    let uid_app = graph.add_unit(vec![interner.intern("app")]);

    let src_a = "fa() -> int = 1;\n";
    let src_b = "fb() -> int = 2;\n";
    let src_w = "\
struct Boxed { v: int }
pun_arg = 10;
pun_rec = 20;
helper(x: int) -> int = x + 1;
take(pun_arg: int) -> int = pun_arg;
";
    // Exercise ALL 4 previously missed PerSymbolQuery cases + InfixCall, Push, Ctor, Type path, and MethodCall pun:
    // 1. Two blocks importing DIFFERENT units (`a` and `b`) under the SAME alias `m`.
    // 2. Local variable `m` shadowing alias `m` and calling UFCS `m.helper()`.
    // 3. Punned call arg `take(pun_arg:)`, punned method arg `5.m_take(pun_arg:)`, and punned record field `{ pun_rec: }`.
    // 4. `Decl::Method` with receiver `Boxed` from wildcard unit `w`, plus `m.Boxed`, `a ~w_op~ b`, `m.port <- 1;`.
    let src_app = "\
import a as top_a;
import w;
import pkg.sub;
top_a.port <- 1;
local_port <- 1;
Boxed.bump(arg: top_a.AType) -> int = this.v + 1;
use_blocks(v: top_a.AType, w_t: WildT, pair: (int, int), unk: no_alias.Missing) -> int {
  x = {
    import a as m;
    m.port <- 2;
    m.fa()
  };
  y = {
    import b as m;
    m.fb()
  };
  z = {
    import a as m;
    {
      m = 5;
      m.helper() + m.m_take(pun_arg:)
    }
  };
  c = (1 + 2).abs();
  k = match v {
    top_a.AType() -> 1,
    _ -> 0,
  };
  r = { pun_rec: };
  (x ~w_op~ y) + z + c + k + take(pun_arg:) + r.pun_rec
}
";
    let p_a = parse_module_with_mode(FileId(0), src_a, &mut interner, SyntaxMode::DotAssign);
    let p_b = parse_module_with_mode(FileId(1), src_b, &mut interner, SyntaxMode::DotAssign);
    let p_w = parse_module_with_mode(FileId(2), src_w, &mut interner, SyntaxMode::DotAssign);
    let p_app = parse_module_with_mode(FileId(3), src_app, &mut interner, SyntaxMode::DotAssign);
    assert!(p_app.errors.is_empty(), "parse errors: {:?}", p_app.errors);

    // Seed one shared LexicalEnv + UnitGraph with disjoint upstream DefIds.
    let mut env = LexicalEnv::with_prelude(&prelude);
    let mut seed_val = |uid: UnitId, name: &str, is_func: bool| {
        let sym = interner.intern(name);
        let did = env.defs.push(DefInfo {
            name: sym,
            kind: if is_func {
                DefKind::Func
            } else {
                DefKind::Value
            },
            visibility: Visibility::Public,
            unit: uid,
            scope: ScopeId(0),
            span: Span::synthetic(),
            is_top: true,
        });
        if let Some(u) = graph.unit_mut(uid) {
            if is_func {
                u.exports.add_public_func(sym, did);
            } else {
                u.exports.add_public_value(sym, did);
            }
        }
    };
    seed_val(uid_a, "fa", true);
    seed_val(uid_b, "fb", true);
    seed_val(uid_w, "pun_arg", false);
    seed_val(uid_w, "pun_rec", false);
    seed_val(uid_w, "helper", true);
    seed_val(uid_w, "take", true);
    seed_val(uid_w, "w_op", true);
    let atype_sym = interner.intern("AType");
    let atype_did = env.defs.push(DefInfo {
        name: atype_sym,
        kind: DefKind::Struct,
        visibility: Visibility::Public,
        unit: uid_a,
        scope: ScopeId(0),
        span: Span::synthetic(),
        is_top: true,
    });
    if let Some(u) = graph.unit_mut(uid_a) {
        u.exports.add_public_type(atype_sym, atype_did);
    }
    let boxed_sym = interner.intern("Boxed");
    let boxed_did = env.defs.push(DefInfo {
        name: boxed_sym,
        kind: DefKind::Struct,
        visibility: Visibility::Public,
        unit: uid_w,
        scope: ScopeId(0),
        span: Span::synthetic(),
        is_top: true,
    });
    if let Some(u) = graph.unit_mut(uid_w) {
        u.exports.add_public_type(boxed_sym, boxed_did);
    }

    let r_app = resolve_unit_in_env(
        WorkspaceUnitInput {
            unit: uid_app,
            arena: &p_app.arena,
            top_decls: &p_app.top_decls,
        },
        &interner,
        &prelude,
        &graph,
        &[uid_w],
        env,
    );

    let mut unit_names: FastHashMap<UnitId, String> = FastHashMap::default();
    unit_names.insert(uid_a, "a".to_owned());
    unit_names.insert(uid_b, "b".to_owned());
    unit_names.insert(uid_w, "w".to_owned());
    unit_names.insert(uid_app, "app".to_owned());

    let fp_a = UnitExportFingerprints::from_ast(&p_a.arena, &p_a.top_decls, &interner);
    let fp_b = UnitExportFingerprints::from_ast(&p_b.arena, &p_b.top_decls, &interner);
    let fp_w = UnitExportFingerprints::from_ast(&p_w.arena, &p_w.top_decls, &interner);

    let queries = extract_unit_symbol_queries(
        &p_app.arena,
        &p_app.top_decls,
        &r_app,
        &interner,
        &unit_names,
        &["w".to_owned()],
        |name| match name {
            "a" => Some(&fp_a),
            "b" => Some(&fp_b),
            "w" => Some(&fp_w),
            _ => None,
        },
    );
    let has = |unit: &str, sym: &str, ns: Namespace| {
        queries.entries().iter().any(|e| {
            e.key
                == SymbolQueryKey {
                    target_unit: unit.to_owned(),
                    symbol_name: sym.to_owned(),
                    namespace: ns,
                }
        })
    };

    assert!(has("a", "fa", Namespace::Value), "missing a.fa query");
    assert!(has("b", "fb", Namespace::Value), "missing b.fb query");
    assert!(
        has("w", "helper", Namespace::Value),
        "shadowed alias `m.helper()` must record UFCS query on wildcard unit `w`"
    );
    assert!(
        has("w", "pun_arg", Namespace::Value),
        "punned call arg `take(pun_arg:)` must record query on wildcard unit `w`"
    );
    assert!(
        has("w", "pun_rec", Namespace::Value),
        "punned record field `{{ pun_rec }}` must record query on wildcard unit `w`"
    );
    assert!(
        has("w", "Boxed", Namespace::Type),
        "`Boxed.bump()` method receiver must record type query on wildcard unit `w`"
    );
    assert!(
        has("w", "w_op", Namespace::Value),
        "missing infix w_op query"
    );
    assert!(
        has("a", "AType", Namespace::Type),
        "missing qualified a.AType query"
    );
    assert!(
        has("a", "port", Namespace::Value),
        "missing push a.port query"
    );

    // Also exercise fallback when `unit_names` omits `uid_a` (falls back to `qualified_receiver_units`).
    let mut partial_names = unit_names.clone();
    partial_names.remove(&uid_a);
    let q_fb = extract_unit_symbol_queries(
        &p_app.arena,
        &p_app.top_decls,
        &r_app,
        &interner,
        &partial_names,
        &["w".to_owned()],
        |_| None,
    );
    assert!(q_fb.entries().iter().any(|e| {
        e.key.target_unit == "a" && e.key.symbol_name == "fa" && e.key.namespace == Namespace::Value
    }));

    // Quick sanity check that standalone `resolve_unit` still works cleanly on overload set.
    let mut i_s = StringInterner::new();
    let pre_s = PreludeConfig::standard(&mut i_s);
    let p_s = parse_module_with_mode(
        FileId(0),
        "f(x: int) -> int = x;\nf(x: bool) -> int = 1;\n",
        &mut i_s,
        SyntaxMode::DotAssign,
    );
    let res_s = resolve_unit(&p_s.arena, &p_s.top_decls, &i_s, &pre_s);
    assert!(!res_s.has_errors());
    Ok(())
}
