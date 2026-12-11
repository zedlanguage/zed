//! Soundness regression tests for `P0-2`, `P0-3`, `P0-4`, `P0-5`, `P0-6`, `P0-7`,
//! `P1-6`, `P1-9`, and `NEW-P1-1` in `zed-check::taint`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_check::effects::FactSummary;
use zed_check::taint::{
    E_TAINT_INVALID_FACET, E_TAINT_PARAM_VIOLATION, E_TAINT_SINK_VIOLATION, TaintConfig,
    TaintLattice, TaintSet, TaintSummary, TaintTable, TaintViolationKind,
    analyze_unit_taint_with_config, check_typed_unit_taint, compute_taint_summary_digest,
};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{DefId, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{BindTarget, Decl};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

struct Bundle {
    parsed: zed_syntax::ParseOutput,
    resolved: zed_resolve::ResolvedUnit,
    typed: zed_check::TypedUnit,
    interner: Interner,
}

fn check_src(src: &str) -> Bundle {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::Legacy);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::UNIFORM_BLOCKS,
    );
    Bundle {
        parsed,
        resolved,
        typed,
        interner,
    }
}

fn run_taint(b: &Bundle, cfg: &TaintConfig) -> TaintTable {
    analyze_unit_taint_with_config(
        &b.parsed.arena,
        &b.parsed.top_decls,
        &b.resolved,
        Some(&b.typed.selected_calls),
        &b.typed.effects,
        &b.interner,
        cfg,
    )
}

fn def_by_name(b: &Bundle, target: &str) -> Result<DefId, Box<dyn Error>> {
    for &raw in &b.parsed.top_decls {
        let mut did = raw;
        while let Some(Decl::Annotated { decl, .. }) = b.parsed.arena.decl(did) {
            did = *decl;
        }
        match b.parsed.arena.decl(did) {
            Some(
                Decl::Function { name, .. }
                | Decl::Method { name, .. }
                | Decl::IndexedDef { name, .. },
            ) if b.interner.resolve(*name) == Some(target) => {
                if let Some(d) = b.resolved.decl_def(did) {
                    return Ok(d);
                }
            }
            Some(Decl::Bind { targets, .. }) => {
                for (i, t) in targets.iter().enumerate() {
                    if matches!(t, BindTarget::Name(s) if b.interner.resolve(*s) == Some(target))
                        && let Some(&d) = b.resolved.decl_all_defs(did).get(i)
                    {
                        return Ok(d);
                    }
                }
            }
            _ => {}
        }
    }
    Err(format!("missing def {target}").into())
}

fn count_code(table: &TaintTable, code: &str) -> usize {
    table
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code.as_str() == code)
        .count()
}

#[test]
fn p0_2_and_p1_9_hof_operand_carry_and_corpus20_map_sanitization() -> TestRes {
    let cases = [
        (
            "sortBy",
            "g(xs: [Utf8String] with taint(#untrusted)) -> Utf8String = sqlQuery(xs.sortBy(x -> 0)[0]);\n",
        ),
        (
            "sort",
            "g(xs: [Utf8String] with taint(#untrusted)) -> Utf8String = sqlQuery(xs.sort((a, b) -> 0)[0]);\n",
        ),
        (
            "find",
            "g(xs: [Utf8String] with taint(#untrusted)) -> Utf8String = sqlQuery(xs.find(x -> true));\n",
        ),
        (
            "reduce",
            "g(xs: [Utf8String] with taint(#untrusted)) -> Utf8String = sqlQuery(xs.reduce((a, b) -> \"ok\"));\n",
        ),
        (
            "fold",
            "h() -> Utf8String = sqlQuery([].fold(readLine(), (acc, x) -> \"ok\"));\n",
        ),
        (
            "foldl",
            "h() -> Utf8String = sqlQuery([].foldl(readLine(), (acc, x) -> \"ok\"));\n",
        ),
        (
            "foldr",
            "h() -> Utf8String = sqlQuery([].foldr(readLine(), (x, acc) -> \"ok\"));\n",
        ),
        (
            "scan",
            "h() -> Utf8String = sqlQuery([].scan(readLine(), (acc, x) -> \"ok\")[0]);\n",
        ),
    ];
    for (label, src) in cases {
        let b = check_src(src);
        let t = check_typed_unit_taint(
            &b.parsed.arena,
            &b.parsed.top_decls,
            &b.resolved,
            &b.typed,
            &b.interner,
        );
        assert_eq!(
            count_code(&t, E_TAINT_SINK_VIOLATION),
            1,
            "{label} must carry receiver/init taint into sink"
        );
    }

    // Sanitizer callback on `where`/`find`/`sortBy`/`fold`/`rekey` vs `map` (Corpus #20!).
    let san_src = "\
@sanitizer
clean_san(x: Utf8String) -> Utf8String with taint(#clean) = x;
@sanitizer
clean_san2(a: Utf8String, b: Utf8String) -> Utf8String with taint(#clean) = a;
ok_map_lambda(xs: [Utf8String] with taint(#untrusted)) -> [Utf8String] with taint(#clean) =
    xs.map(l -> \"<li>${sanitize(l)}</li>\");
ok_map_san(xs: [Utf8String] with taint(#untrusted)) -> [Utf8String] with taint(#clean) =
    xs.map(clean_san);
bad_where_san(xs: [Utf8String] with taint(#untrusted)) -> Utf8String =
    sqlQuery(xs.where(clean_san)[0]);
bad_find_san(xs: [Utf8String] with taint(#untrusted)) -> Utf8String =
    sqlQuery(xs.find(clean_san));
bad_fold_san() -> Utf8String =
    sqlQuery([].fold(readLine(), clean_san2));
ok_rekey_val_san(xs: [Utf8String] with taint(#untrusted)) -> [Utf8String] with taint(#clean) =
    xs.rekey(val: clean_san);
bad_rekey_key_san(xs: [Utf8String] with taint(#untrusted)) -> Utf8String =
    sqlQuery(xs.rekey(key: clean_san)[0]);
";
    let b = check_src(san_src);
    let t = run_taint(&b, &TaintConfig::standard());
    assert!(t.def_is_clean(def_by_name(&b, "ok_map_lambda")?));
    assert!(t.def_is_clean(def_by_name(&b, "ok_map_san")?));
    assert!(t.def_is_clean(def_by_name(&b, "ok_rekey_val_san")?));
    assert_eq!(count_code(&t, E_TAINT_SINK_VIOLATION), 4);
    Ok(())
}

#[test]
fn p0_3_and_p0_4_indexed_def_and_multi_target_bind_taint() -> TestRes {
    let cases = [
        (
            "top_indexed",
            "q[i in 0..<1] = readLine();\nh() -> Utf8String = sqlQuery(q[0]);\n",
        ),
        (
            "top_indexed_boundary",
            "q[0] = readLine();\nq[i in 1..<2] = \"ok\";\nh() -> Utf8String = sqlQuery(q[0]);\n",
        ),
        (
            "local_indexed",
            "h() -> Utf8String {\n  local q[i in 0..<1] = readLine();\n  sqlQuery(q[0])\n}\n",
        ),
        (
            "local_annot_indexed",
            "h() -> Utf8String {\n  @doc(\"x\") local q[i in 0..<1] = readLine();\n  sqlQuery(q[0])\n}\n",
        ),
        (
            "top_multi_bind",
            "a, b = (\"x\", readLine());\nh() -> Utf8String = sqlQuery(b);\n",
        ),
        (
            "local_annot_multi_bind",
            "h() -> Utf8String {\n  @doc(\"x\") local a, b = (\"x\", readLine());\n  sqlQuery(b)\n}\n",
        ),
    ];
    for (label, src) in cases {
        let b = check_src(src);
        let t = run_taint(&b, &TaintConfig::standard());
        assert_eq!(
            count_code(&t, E_TAINT_SINK_VIOLATION),
            1,
            "{label} must propagate taint to sink"
        );
    }

    // Multi-target top bind publishes summaries for both `a` and `b`.
    let b = check_src("a, b = (\"x\", readLine());\n");
    let t = run_taint(&b, &TaintConfig::standard());
    assert!(!t.def_is_clean(def_by_name(&b, "a")?));
    assert!(!t.def_is_clean(def_by_name(&b, "b")?));
    Ok(())
}

#[test]
fn p0_5_wide_param_return_and_hof_param_fn_call_saturate_bit_63() -> TestRes {
    let mut params = String::new();
    let mut args = String::new();
    for i in 0..65 {
        let _ = write!(params, "p{i}: Utf8String, ");
        if i == 64 {
            let _ = write!(args, "u, ");
        } else {
            let _ = write!(args, "\"ok\", ");
        }
    }
    let src = format!(
        "wide_ret({params}) -> Utf8String = p64;\n\
         caller(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(wide_ret({args}));\n"
    );
    let b = check_src(&src);
    let t = run_taint(&b, &TaintConfig::standard());
    let sum = t.def_summary(def_by_name(&b, "wide_ret")?);
    assert!(sum.param_flows_to_return(64));
    assert_eq!(count_code(&t, E_TAINT_SINK_VIOLATION), 1);

    // Wide HOF where fn param is slot 64 (saturating bit 63) and data param is slot 63!
    let mut hparams = String::new();
    let mut hargs = String::new();
    for i in 0..64 {
        let _ = write!(hparams, "p{i}: Utf8String, ");
        if i == 63 {
            let _ = write!(hargs, "u, ");
        } else {
            let _ = write!(hargs, "\"ok\", ");
        }
    }
    let hsrc = format!(
        "wide_hof({hparams}cb: Utf8String -> Utf8String) -> Utf8String = cb(p63);\n\
         use_hof(u: Utf8String with taint(#untrusted)) -> Utf8String = wide_hof({hargs}sqlQuery);\n"
    );
    let hb = check_src(&hsrc);
    let ht = run_taint(&hb, &TaintConfig::standard());
    assert!(
        count_code(&ht, E_TAINT_SINK_VIOLATION) >= 1,
        "wide HOF ParamFnCall on slots >= 63 must fail closed"
    );
    Ok(())
}

#[test]
fn p0_6_lattice_overflow_fails_closed_with_top_and_invalid_facet() -> TestRes {
    let mut lat = TaintLattice::standard();
    let mut i = 0usize;
    while lat.register_label(&format!("fill{i}")).is_ok() {
        i += 1;
    }
    // `from_fact_summary` on a full lattice must fail closed to TOP and mark overflowed.
    let mut int = Interner::new();
    let mut fs = FactSummary::empty();
    fs.taints.push(int.intern("overflow_fact"));
    let mut lat_clone = lat.clone();
    let lifted = TaintSummary::from_fact_summary(&fs, &mut lat_clone, &int);
    assert!(lat_clone.overflowed());
    assert_eq!(lifted.value_taint, TaintSet::TOP);
    let d1 = compute_taint_summary_digest(&lifted, &lat_clone);
    assert_eq!(d1, lifted.digest);

    // End-to-end analysis with overflowed `@secret` / `with taint(#extra)` must emit
    // `E_TAINT_INVALID_FACET` AND block clean sinks.
    let cfg = TaintConfig::standard().with_lattice(lat);
    let src = "\
@secret
sec() -> Utf8String = \"x\";
use_sec() -> Utf8String = sqlQuery(sec());
use_extra(p: Utf8String with taint(#extra_overflow)) -> Utf8String = sqlQuery(p);
";
    let b = check_src(src);
    let t = run_taint(&b, &cfg);
    assert!(t.lattice.overflowed());
    assert_eq!(count_code(&t, E_TAINT_INVALID_FACET), 1);
    assert!(
        t.violations
            .iter()
            .any(|v| v.kind == TaintViolationKind::InvalidFacet)
    );
    assert!(
        count_code(&t, E_TAINT_SINK_VIOLATION) >= 2,
        "overflowed TOP taint must fail closed at clean sinks"
    );
    Ok(())
}

#[test]
fn p0_7_multi_owner_and_five_deep_saturated_closure_captures() -> TestRes {
    // 1. Two-owner lambda sink capture: BOTH outer owner `a` and middle owner `b` are tracked.
    let two_sink = "\
f(a: Utf8String, b: Utf8String) -> Utf8String {
    local g = (x: Utf8String) -> {
        local h = () -> sqlQuery(a ++ x);
        h()
    };
    g(b)
}
call_a(u: Utf8String with taint(#untrusted)) -> Utf8String = f(u, \"ok\");
call_b(u: Utf8String with taint(#untrusted)) -> Utf8String = f(\"ok\", u);
";
    let b1 = check_src(two_sink);
    let t1 = run_taint(&b1, &TaintConfig::standard());
    assert_eq!(
        count_code(&t1, E_TAINT_PARAM_VIOLATION),
        2,
        "both outer and middle captured params must report param sink violations"
    );

    // 2. Two-owner return-value capture across nested named functions (no lambdas!).
    let named_nested = "\
outer(a: Utf8String, b: Utf8String) -> Utf8String {
    mid(x: Utf8String) -> Utf8String {
        inner() -> Utf8String = a ++ x;
        inner()
    }
    mid(b)
}
use_a(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(outer(u, \"ok\"));
use_b(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(outer(\"ok\", u));
";
    let b2 = check_src(named_nested);
    let t2 = run_taint(&b2, &TaintConfig::standard());
    assert_eq!(
        count_code(&t2, E_TAINT_SINK_VIOLATION),
        2,
        "nested named functions capturing two outer owners must propagate both param masks"
    );
    Ok(())
}

#[test]
fn p0_7_five_deep_saturated_closure_captures() -> TestRes {
    // 3. 5-level nested closure capture saturating the 4-slot OuterCaptures table!
    let five_deep = "\
f1(p1: Utf8String, p2: Utf8String, p3: Utf8String, p4: Utf8String, p5: Utf8String) -> Utf8String {
    local g2 = (a2: Utf8String) -> {
        local g3 = (a3: Utf8String) -> {
            local g4 = (a4: Utf8String) -> {
                local g5 = (a5: Utf8String) -> {
                    local leaf = () -> sqlQuery(p1 ++ a2 ++ a3 ++ a4 ++ a5);
                    leaf()
                };
                g5(p5)
            };
            g4(p4)
        };
        g3(p3)
    };
    g2(p2)
}
hit5(u: Utf8String with taint(#untrusted)) -> Utf8String =
    f1(\"ok\", \"ok\", \"ok\", \"ok\", u);
";
    let b3 = check_src(five_deep);
    let t3 = run_taint(&b3, &TaintConfig::standard());
    assert!(
        count_code(&t3, E_TAINT_PARAM_VIOLATION) >= 1,
        "5-owner capture saturation must fail closed across all ancestor params"
    );

    // 4. 5-level return-flow capture saturation (`apply_captured_outer` + `is_ancestor_of`).
    let five_ret = "\
r1(p1: Utf8String, p2: Utf8String, p3: Utf8String, p4: Utf8String, p5: Utf8String) -> Utf8String {
    local g2 = (a2: Utf8String) -> {
        local g3 = (a3: Utf8String) -> {
            local g4 = (a4: Utf8String) -> {
                local g5 = (a5: Utf8String) -> {
                    local leaf = () -> p1 ++ a2 ++ a3 ++ a4 ++ a5;
                    leaf()
                };
                g5(p5)
            };
            g4(p4)
        };
        g3(p3)
    };
    g2(p2)
}
hit5_ret(u: Utf8String with taint(#untrusted)) -> Utf8String =
    sqlQuery(r1(\"ok\", \"ok\", \"ok\", \"ok\", u));
";
    let b4 = check_src(five_ret);
    let t4 = run_taint(&b4, &TaintConfig::standard());
    assert_eq!(
        count_code(&t4, E_TAINT_SINK_VIOLATION),
        1,
        "5-owner return capture saturation must propagate to enclosing caller"
    );
    Ok(())
}

#[test]
fn p1_6_primed_locals_and_repeated_global_readers_preserve_taint() -> TestRes {
    let src = "\
g_src = readLine();
r1() -> Utf8String = sqlQuery(g_src ++ g_src);
r2() -> Utf8String = sqlQuery(g_src);
primed_loop(u: Utf8String with taint(#untrusted)) -> Utf8String {
    local r = loop {
        initial acc: Utf8String = \"clean\";
        initial k: int = 0;
        while k < 2;
        acc' = u;
        k' = k + 1;
    };
    sqlQuery(r.acc)
}
";
    let b = check_src(src);
    let t = run_taint(&b, &TaintConfig::standard());
    assert_eq!(count_code(&t, E_TAINT_SINK_VIOLATION), 3);

    // Top-level Decl::Expr, top-level Decl::Push, wildcard bind, port+taint local bind,
    // primed Stmt::Push, and multi-name Stmt::Initial.
    let top_src = "\
_ = readLine();
sqlQuery(readLine());
out::log <- readLine();
multi_init(u: Utf8String with taint(#untrusted)) -> Utf8String {
    local tagged_port: Utf8String with taint(#secret) = (\"a\" with inStream());
    local r = loop {
        initial a, b = (\"clean\", \"clean\");
        initial k: int = 0;
        while k < 2;
        a' <- u;
        b' = u;
        k' = k + 1;
    };
    sqlQuery(r.a ++ r.b ++ tagged_port)
}
";
    let b2 = check_src(top_src);
    let t2 = run_taint(&b2, &TaintConfig::standard());
    assert_eq!(count_code(&t2, E_TAINT_SINK_VIOLATION), 2);
    Ok(())
}
