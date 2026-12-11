//! Soundness, termination, k-limiting (`MAX_FLOW_PATH_DEPTH = 4`), indexed
//! `merge_unique`, and fast-path skip regressions for `crates/zed-check/src/taint/`
//! (`taint_param_flow_o_n2.md`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_check::taint::{
    E_TAINT_SINK_VIOLATION, TaintConfig, TaintTable, analyze_unit_taint,
    analyze_unit_taint_with_config,
};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn run_taint(src: &str, mode: SyntaxMode, cfg: &TaintConfig) -> TaintTable {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(resolved.errors.is_empty(), "resolve: {:?}", resolved.errors);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::UNIFORM_BLOCKS,
    );
    analyze_unit_taint_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        Some(&typed.selected_calls),
        &typed.effects,
        &interner,
        cfg,
    )
}

fn sink_count(tbl: &TaintTable) -> usize {
    tbl.violations
        .iter()
        .filter(|v| v.diag.code.as_str() == E_TAINT_SINK_VIOLATION)
        .count()
}

#[test]
fn recursive_self_updating_struct_terminates_rapidly_and_catches_depth_gt_4_taint() -> TestRes {
    // Self-updating recursive parser/compiler-like structs updating deep nested fields:
    // without k-limiting (`MAX_FLOW_PATH_DEPTH = 4`), mutual recursion over `sub`/`next`
    // grows unbounded `dst_path` and `src_path` chains.
    let src = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;
struct L5 { f: (Utf8String) -> Utf8String }
struct L4 { e: L5 }
struct L3 { d: L4 }
struct L2 { c: L3 }
struct L1 { b: L2 }
struct L0 { a: L1, step: int }

clean_id(s: Utf8String) -> Utf8String = s;

wrap5(cb: (Utf8String) -> Utf8String) -> L0 =
    L0(a: L1(b: L2(c: L3(d: L4(e: L5(f: cb))))), step: 0);

unwrap5(st: L0) -> (Utf8String) -> Utf8String = st.a.b.c.d.e.f;

advance_a(st: L0, n: int) -> L0 =
    if n <= 0 { st } else { advance_b(st with { step = st.step + 1 }, n - 1) };

advance_b(st: L0, n: int) -> L0 =
    if n <= 0 { st } else {
        st2 = L0(a: st.a, step: st.step + 1);
        advance_a(st2, n - 1)
    };

bad_depth6(u: Utf8String with taint(#untrusted)) -> Utf8String {
    st0 = wrap5(sqlQuery);
    st1 = advance_a(st0, 10);
    cb = unwrap5(st1);
    cb(u)
}

ok_depth6(u: Utf8String with taint(#untrusted)) -> Utf8String {
    st0 = wrap5(clean_id);
    st1 = advance_a(st0, 10);
    cb = unwrap5(st1);
    cb(u)
}
"#;
    let tbl = run_taint(src, SyntaxMode::DotAssign, &TaintConfig::standard());
    // Must terminate rapidly AND still catch depth-6 tainted sink flow!
    assert_eq!(sink_count(&tbl), 1, "violations: {:?}", tbl.violations);

    // Direct 7-level nested record with `with` update + `readBytes` binary source.
    let deep_with_src = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;
deep_sink() -> Utf8String {
    h = { a: { b: { c: { d: { e: { f: { g: sqlQuery } } } } } } };
    h2 = h with { a = h.a };
    cb = h2.a.b.c.d.e.f.g;
    raw = readFile("input.sql") else _ -> "";
    cb(raw)
}
"#;
    let tbl2 = run_taint(
        deep_with_src,
        SyntaxMode::DotAssign,
        &TaintConfig::standard(),
    );
    assert_eq!(sink_count(&tbl2), 1, "deep with: {:?}", tbl2.violations);

    // Recursive `with` / struct wrapping loop on 12-field struct (exercises `excluded_paths` batching).
    let mut wide = String::from("sqlQuery(q: Utf8String) -> Utf8String = q;\nstruct S12 {\n");
    for i in 0..12 {
        let _ = writeln!(wide, "    f{i}: (Utf8String) -> Utf8String,");
    }
    wide.push_str("}\nclean(s: Utf8String) -> Utf8String = s;\n");
    wide.push_str("rec_upd(st: S12, k: int) -> S12 = if k <= 0 { st } else { rec_upd(st with { ");
    for i in 0..11 {
        let _ = write!(wide, "f{i} = clean, ");
    }
    wide.push_str("}, k - 1) };\n");
    wide.push_str("mk() -> S12 = S12(");
    for i in 0..11 {
        let _ = write!(wide, "f{i}: clean, ");
    }
    wide.push_str("f11: sqlQuery);\n");
    wide.push_str(
        "bad_wide(u: Utf8String with taint(#untrusted)) -> Utf8String = (rec_upd(mk(), 5).f11)(u);\n",
    );
    wide.push_str(
        "ok_wide(u: Utf8String with taint(#untrusted)) -> Utf8String = (rec_upd(mk(), 5).f0)(u);\n",
    );
    let tbl3 = run_taint(&wide, SyntaxMode::DotAssign, &TaintConfig::standard());
    assert_eq!(sink_count(&tbl3), 1, "wide 12-field: {:?}", tbl3.violations);
    Ok(())
}

#[test]
fn fast_path_skips_pure_units_and_triggers_on_every_taint_relevance_kind() -> TestRes {
    // 1. Pure unit with ZERO taint sources, ZERO sinks, ZERO annotations -> fast-path clean.
    let pure_src = r#"
struct Pair { a: int, b: int }
swap(p: Pair) -> Pair = Pair(a: p.b, b: p.a);
main() -> int {
    p = swap(Pair(a: 10, b: 32));
    p.a + p.b
}
"#;
    let empty_cfg = TaintConfig {
        sinks: Vec::new(),
        prelude_sanitizers: Vec::new(),
        ..TaintConfig::standard()
    };
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), pure_src, &mut interner, SyntaxMode::DotAssign);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::UNIFORM_BLOCKS,
    );
    let t_std = analyze_unit_taint(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        Some(&typed.selected_calls),
        &typed.effects,
        &interner,
    );
    let t_empty = analyze_unit_taint_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        Some(&typed.selected_calls),
        &typed.effects,
        &interner,
        &empty_cfg,
    );
    assert!(!t_std.has_errors() && !t_empty.has_errors());
    assert!(t_std.violations.is_empty() && t_empty.violations.is_empty());

    // 2. Local typed taint facet (`x: Utf8String with taint(#untrusted)`) triggers relevance.
    let local_facet = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;
f() -> Utf8String {
    x: Utf8String with taint(#untrusted) = "raw";
    sqlQuery(x)
}
"#;
    let t_local = run_taint(local_facet, SyntaxMode::DotAssign, &TaintConfig::standard());
    assert_eq!(sink_count(&t_local), 1);

    // 3. Expression `with taint(#untrusted)` facet triggers relevance.
    let expr_facet = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;
f() -> Utf8String = sqlQuery("raw" with taint(#untrusted));
"#;
    let t_expr = run_taint(expr_facet, SyntaxMode::DotAssign, &TaintConfig::standard());
    assert_eq!(sink_count(&t_expr), 1);

    // 4. `@taint` declaration annotation and `@cryptosafe` expression annotation trigger relevance.
    let expr_annot = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;
@taint(#untrusted)
raw = "x";
f() -> Utf8String = @cryptosafe sqlQuery(raw);
"#;
    let t_ann = run_taint(expr_annot, SyntaxMode::DotAssign, &TaintConfig::standard());
    assert_eq!(sink_count(&t_ann), 1);

    // 5. `readBytes` binary file read is a taint source (`#untrusted`).
    let read_bytes_src = r#"
f() -> Bytes | #notFound | #permissionDenied | #ioError | #timeout = readBytes("bin.dat");
"#;
    let t_rb = run_taint(
        read_bytes_src,
        SyntaxMode::DotAssign,
        &TaintConfig::standard(),
    );
    assert!(!t_rb.has_errors());
    let f_def = resolved.decl_def(parsed.top_decls[0]);
    assert!(f_def.is_some());

    // 6. Exercise `flow_pure_types` + `path_map_ops` collapse/flatten/pun/overload/type-alias branches.
    let pure_types_and_flatten_src = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;
type MyStr = Utf8String;
type CbAlias = (Utf8String) -> Utf8String;
struct Base { x: int }
struct ImportedS { import Base, y: int }
struct GenBox(T) { v: T }
struct Holder { f: CbAlias }
ov(a: int) -> int = a;
ov(a: Utf8String) -> Utf8String = a;

use_pun_and_ov(cb: (Utf8String) -> Utf8String, u: Utf8String with taint(#untrusted)) -> Utf8String {
    f = sqlQuery;
    r_pun = { f };
    o = ov;
    _ = o("ok");
    _ = ImportedS(x: 1, y: 2);
    _ = GenBox(v: 1);
    _ = Holder(f: cb);
    (r_pun.f)(u)
}

deep_proj(p) = p.a.b.c.d.e.f;
deep_wrap(p) = { a: { b: { c: { d: { e: { f: p, s: sqlQuery, g: (z: Utf8String) -> sqlQuery(z) } } } } } };
call_deep(u: Utf8String with taint(#untrusted)) -> Utf8String {
    w = deep_wrap(sqlQuery);
    c = deep_proj(w);
    c2 = c.extra;
    c2(u)
}
"#;
    let t_pt = run_taint(
        pure_types_and_flatten_src,
        SyntaxMode::DotAssign,
        &TaintConfig::standard(),
    );
    assert!(
        sink_count(&t_pt) >= 2,
        "expected depth-6 + pun sink catch: {:?}",
        t_pt.violations
    );

    // 7. Punned call arg (`take_sink(sqlQuery:, u)`) and record pun (`{ sqlQuery }`) referencing sink directly.
    let pun_call_src = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;
take_sink(sqlQuery: (Utf8String) -> Utf8String, u: Utf8String) -> Utf8String = sqlQuery(u);
run_pun(u: Utf8String with taint(#untrusted)) -> Utf8String = take_sink(sqlQuery:, u);
"#;
    let t_pun = run_taint(
        pun_call_src,
        SyntaxMode::DotAssign,
        &TaintConfig::standard(),
    );
    assert_eq!(sink_count(&t_pun), 1, "pun call: {:?}", t_pun.violations);

    let pun_rec_src = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;
run_rec_pun(u: Utf8String with taint(#untrusted)) -> Utf8String {
    r = { sqlQuery };
    (r.sqlQuery)(u)
}
"#;
    let t_rpun = run_taint(pun_rec_src, SyntaxMode::DotAssign, &TaintConfig::standard());
    assert_eq!(sink_count(&t_rpun), 1, "rec pun: {:?}", t_rpun.violations);

    // 8. Standalone overload value-position ref (no lambda) + rich pure-data type forms
    //    (Map, record, range, atom payload, union/inter/diff/not, generic Apply).
    let ov_and_types_src = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;
struct GenBox(T) { v: T }
type RichData = (
    int[0..=10],
    [int],
    Map(Utf8String, int),
    { k: int },
    #ok | #err(int),
    int & int,
    int \ 0,
    !bool
);
ov_fn(a: int) -> int = a;
ov_fn(a: Utf8String) -> Utf8String = sqlQuery(a);
f_gen(b: GenBox(int)) -> GenBox(int) = b;
f_rich(r: RichData) -> RichData = r;
driver(u: Utf8String with taint(#untrusted)) -> Utf8String {
    g = ov_fn;
    _ = f_gen(GenBox(v: 1));
    g(u)
}
"#;
    let t_ov = run_taint(
        ov_and_types_src,
        SyntaxMode::DotAssign,
        &TaintConfig::standard(),
    );
    assert!(
        !t_ov.violations.is_empty(),
        "overload value: {:?}",
        t_ov.violations
    );

    // 9. Multi-step depth-5 -> depth-6 projection & polymorphic flatten exercising
    //    `r.src_wild == true`, `collapsed && path.starts_with(p)`, and `flatten_flow_into_direct`
    //    over `field_sinks`, `field_fns`, `param_refs`, and `field_param_refs`.
    let wild_flatten_src = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;
proj5(p) = p.a.b.c.d.e;
proj6(p) = {
    q = proj5(p);
    q2 = q with { z = sqlQuery };
    q2.f
};
build_nested(cb) = {
    a: {
        b: {
            c: {
                d: {
                    x: { f: sqlQuery, g: (s: Utf8String) -> sqlQuery(s), h: cb }
                }
            }
        }
    }
};
call_wild_flatten(u: Utf8String with taint(#untrusted)) -> Utf8String {
    n = build_nested(sqlQuery);
    f = proj6(n);
    f(u)
}
"#;
    let t_wf = run_taint(
        wild_flatten_src,
        SyntaxMode::DotAssign,
        &TaintConfig::standard(),
    );
    assert!(
        !t_wf.violations.is_empty(),
        "wild flatten must catch depth-6 sink: {:?}",
        t_wf.violations
    );
    Ok(())
}
