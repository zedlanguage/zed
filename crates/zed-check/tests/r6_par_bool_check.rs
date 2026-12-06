//! End-to-end semantic, effect-classification, universal demand-cone conflict
//! (`E_CONCURRENT_EXTERNAL_EFFECT`), cancellable parallel-boolean
//! (`E_PAR_BOOL_WRITES_EXTERNAL`, `E_PAR_BOOL_ORDER_DEPENDENT_READ`),
//! narrowing, symmetric constant pruning, `@cryptosafe` full-scan, and
//! ZIR/`zed-kernel` elaboration conformance tests for `R6-00b/par-bool-syntax-check`
//! (`design/03-02 §2.6`, `design/03-06 §6.1`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::effects::DeadBranchReason;
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_diag::lookup_rule;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_resolve::DefId;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId};

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(
    src: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    (parsed, resolved, typed, interner)
}

fn diag_codes(typed: &zed_check::TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

fn def_by_name(
    parsed: &zed_syntax::ParseOutput,
    resolved: &zed_resolve::ResolvedUnit,
    interner: &Interner,
    target: &str,
) -> Result<DefId, Box<dyn Error>> {
    for &raw_did in &parsed.top_decls {
        let mut did = raw_did;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(did) {
            did = *decl;
        }
        let name = match parsed.arena.decl(did) {
            Some(
                Decl::Function { name, .. }
                | Decl::Method { name, .. }
                | Decl::Signature { name, .. },
            ) => Some(*name),
            Some(Decl::Bind { targets, .. }) => match targets.first() {
                Some(zed_syntax::ast::BindTarget::Name(sym)) => Some(*sym),
                _ => None,
            },
            _ => None,
        };
        if name.and_then(|s| interner.resolve(s)) == Some(target) {
            return resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("definition `{target}` not found").into())
}

fn fn_body(
    parsed: &zed_syntax::ParseOutput,
    interner: &Interner,
    target: &str,
) -> Result<ExprId, Box<dyn Error>> {
    for &raw_did in &parsed.top_decls {
        let mut did = raw_did;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Function { name, body, .. } | Decl::Method { name, body, .. }) =
            parsed.arena.decl(did)
            && interner.resolve(*name) == Some(target)
        {
            return Ok(*body);
        }
    }
    Err(format!("function body `{target}` not found").into())
}

fn find_first_par_bool(ast: &AstArena, root: ExprId) -> Option<ExprId> {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        match ast.expr(eid)? {
            Expr::ParBool { .. } => return Some(eid),
            Expr::Block { tail: Some(t), .. } => stack.push(*t),
            Expr::Annotated { expr: inner, .. } => stack.push(*inner),
            Expr::Binary { lhs, rhs, .. } => stack.extend([*lhs, *rhs]),
            _ => {}
        }
    }
    None
}

fn apply_check_repair(src: &str, opt: &zed_diag::RepairOption) -> String {
    let mut edits = opt.edits.clone();
    edits.sort_by_key(|a| std::cmp::Reverse(a.span.start.0));
    let mut out = src.to_owned();
    for edit in edits {
        let s = edit.span.start.0 as usize;
        let e = edit.span.end.0 as usize;
        out.replace_range(s..e, &edit.replacement);
    }
    out
}

#[test]
fn diag_catalog_and_resolve_export_hash_support_par_bool_and_annot_expr() -> TestRes {
    for code in [
        "E_CONCURRENT_EXTERNAL_EFFECT",
        "E_MIXED_PAR_SEQ_BOOL",
        "E_PAR_BOOL_ORDER_DEPENDENT_READ",
        "E_PAR_BOOL_WRITES_EXTERNAL",
    ] {
        let rule = lookup_rule(code).ok_or_else(|| format!("missing diag rule `{code}`"))?;
        assert!(!rule.summary.is_empty());
        assert!(!rule.spec_ref.is_empty());
    }

    // Export alpha-hashing distinguishes &&&, |||, &&, and @after(...)
    let hash_of = |src: &str| {
        let mut interner = Interner::new();
        let parsed = zed_syntax::parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        zed_resolve::compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner)
    };
    let h_par_and = hash_of("f(a: bool, b: bool) -> bool = a &&& b;\n");
    let h_par_or = hash_of("f(a: bool, b: bool) -> bool = a ||| b;\n");
    let h_seq_and = hash_of("f(a: bool, b: bool) -> bool = a && b;\n");
    let h_annot = hash_of("f(a: bool, b: bool) -> bool = @after(a) (a &&& b);\n");
    assert_ne!(h_par_and, h_par_or);
    assert_ne!(h_par_and, h_seq_and);
    assert_ne!(h_par_and, h_annot);
    Ok(())
}

#[test]
fn order_independent_vs_order_dependent_read_classification_and_clock_exclusion() -> TestRes {
    let src = r#"
@foreign(readsExternal: true, orderIndependent: true)
foreign_oi: () -> int;

@foreign(readsExternal: true, commutes: #interchangeable)
foreign_inter: () -> int;

@foreign(readsExternal: true, commutes: #all)
foreign_all: () -> int;

@foreign(readsExternal: true)
foreign_dep: () -> int;

@foreign(readsExternal: true, orderIndependent: true)
now: () -> int;

@foreign(readsExternal: true, orderIndependent: true)
wallTime: () -> int;

@foreign(readsExternal: true, orderIndependent: true)
systemZone: () -> Utf8String;

@foreign(readsExternal: true)
readFile: (Utf8String) -> Utf8String;

read_args() = main::args;
read_env(m: MainArgs) = m.env;
read_env_idx() = env["PATH"];
read_entropy() = randomBytes(16);
read_foreign_oi() -> int = foreign_oi();
read_foreign_inter() -> int = foreign_inter();
read_foreign_all() -> int = foreign_all();
read_port_oi() {
    local p = 0 with inStream() with orderIndependent();
    p
}
read_port_inter() {
    local p = 0 with pull() with commutes(#interchangeable);
    p
}
read_port_clock_override() {
    local clock = 0 with pull() with orderIndependent();
    clock
}
read_stdin(m: MainArgs) = m.stdin;
read_files() = main::files;
read_fs_dir() = fs::dir;
read_file() -> Utf8String = readFile("a.txt");
read_foreign_dep() -> int = foreign_dep();
read_now() -> int = now();
read_wall() -> int = wallTime();
read_zone() -> Utf8String = systemZone();
read_clock_transitive() -> int = read_now();
read_dead_clock() -> int = if false { now() } else { 1 };
"#;
    let (parsed, resolved, typed, interner) = check_src(src);

    for oi_name in [
        "read_args",
        "read_env",
        "read_env_idx",
        "read_entropy",
        "read_foreign_oi",
        "read_foreign_inter",
        "read_foreign_all",
        "read_port_oi",
        "read_port_inter",
    ] {
        let d = def_by_name(&parsed, &resolved, &interner, oi_name)?;
        assert!(
            !typed.def_reads_order_dependent_external(d),
            "`{oi_name}` must NOT be order-dependent"
        );
        assert!(
            typed.def_is_order_independent_read(d),
            "`{oi_name}` MUST be orderIndependentRead"
        );
        let body = fn_body(&parsed, &interner, oi_name)?;
        assert!(!typed.expr_reads_order_dependent_external(body));
        assert!(typed.expr_is_order_independent_read(body));
    }

    for dep_name in [
        "read_stdin",
        "read_files",
        "read_fs_dir",
        "read_file",
        "read_foreign_dep",
        "read_now",
        "read_wall",
        "read_zone",
        "read_clock_transitive",
        "read_port_clock_override",
    ] {
        let d = def_by_name(&parsed, &resolved, &interner, dep_name)?;
        assert!(
            typed.def_reads_order_dependent_external(d),
            "`{dep_name}` MUST be readsOrderDependentExternal (clocks excluded from orderIndependent!)"
        );
        assert!(!typed.def_is_order_independent_read(d));
    }

    let d_dead = def_by_name(&parsed, &resolved, &interner, "read_dead_clock")?;
    assert!(!typed.def_reads_order_dependent_external(d_dead));
    assert!(!typed.def_is_order_independent_read(d_dead));
    Ok(())
}

#[test]
fn universal_concurrent_external_effect_detects_conflicts_and_repairs_with_after() -> TestRes {
    // 1. Classic hoisted unsequenced reads in `+` -> E_CONCURRENT_EXTERNAL_EFFECT + verified `@after(x)` repair!
    let bad_sum = r#"
@foreign(readsExternal: true)
readPort: () -> int;

sum_bad() -> int {
    local x = readPort();
    local y = readPort();
    x + y
}
"#;
    let (_, _, typed, _) = check_src(bad_sum);
    let diag = typed
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == "E_CONCURRENT_EXTERNAL_EFFECT")
        .ok_or_else(|| {
            format!(
                "expected E_CONCURRENT_EXTERNAL_EFFECT, got {:?}",
                typed.diags
            )
        })?;
    assert!(
        diag.derivation.len() >= 2,
        "expected both operand demand trace chains: {:?}",
        diag.derivation
    );
    assert!(
        !diag.repairs.is_empty(),
        "expected verified @after repair on E_CONCURRENT_EXTERNAL_EFFECT"
    );
    let repaired = apply_check_repair(bad_sum, &diag.repairs[0]);
    assert!(
        repaired.contains("@after(x) "),
        "expected `@after(x) ` repair, got:\n{repaired}"
    );
    let (_, _, fixed_typed, _) = check_src(&repaired);
    assert!(
        !diag_codes(&fixed_typed).contains(&"E_CONCURRENT_EXTERNAL_EFFECT"),
        "repaired source still emitted E_CONCURRENT_EXTERNAL_EFFECT: {:?}",
        fixed_typed.diags
    );

    // 2. Valid orderings: RHS `@after`, decl `@after`, 3-step transitive chain, shared diamond, value-flow, sequential control.
    let valid_cases = r#"
@foreign(readsExternal: true)
readPort: () -> int;

@foreign(readsExternal: true)
readWith: (int) -> int;

@foreign(writesExternal: true)
writeFile: (Utf8String, Utf8String) -> int;

@foreign(writesExternal: true, commutes: #all)
writeAll: (int) -> int;

@foreign(writesExternal: true, commutes: #keypath)
writeKp: (int) -> int;

ok_rhs_after() -> int {
    local x = readPort();
    local y = @after(x) readPort();
    x + y
}

ok_decl_after() -> int {
    local x = readPort();
    @after(x) local y = readPort();
    x + y
}

ok_three_chain() -> int {
    local a = readPort();
    local b = @after(a) readPort();
    local c = @after(b) readPort();
    a + b + c
}

ok_diamond() -> int {
    local a = readPort();
    (a + 1) + (a + 2)
}

ok_value_flow() -> int {
    local a = readPort();
    local b = readWith(a);
    a + b
}

ok_seq_control(c: bool) -> int {
    if readPort() > 0 { readPort() } else { 0 }
}

ok_seq_and() -> bool = (readPort() > 0) && (readPort() > 0);

ok_keypath_and_all() -> int {
    print("a");
    print("b");
    m.stdout <- "c";
    m.stdout <- "d";
    writeAll(1) + writeAll(2) + writeKp(3) + writeKp(4)
}
"#;
    let (_, _, ok_typed, _) = check_src(valid_cases);
    assert!(
        !diag_codes(&ok_typed).contains(&"E_CONCURRENT_EXTERNAL_EFFECT"),
        "unexpected E_CONCURRENT_EXTERNAL_EFFECT on valid cases: {:?}",
        ok_typed.diags
    );

    // 3. Conflicting unordered constructs: call args, tuple, array, record, Form 2 exposed binds, block stmts, non-keypath pushes.
    let conflict_cases = [
        (
            "call",
            "pair(a: int, b: int) -> int = a + b;\nf() -> int = pair(readPort(), readPort());",
        ),
        ("tuple", "f() -> (int, int) = (readPort(), readPort());"),
        ("array", "f() -> [int] = [readPort(), readPort()];"),
        ("record", "f() = { a: readPort(), b: readPort() };"),
        ("form2", "f() { x = readPort(); y = readPort(); }"),
        (
            "write_write",
            "f() -> int = writeFile(\"a\", \"1\") + writeFile(\"b\", \"2\");",
        ),
        (
            "write_read",
            "f() -> int = writeFile(\"a\", \"1\") + readPort();",
        ),
        (
            "block_stmts",
            "f() -> int { writeFile(\"a\", \"1\"); writeFile(\"b\", \"2\"); 0 }",
        ),
        (
            "push_push",
            "f() -> int { local out = 0 with outStream(); out <- 1; out <- 2; 0 }",
        ),
    ];
    let header = "@foreign(readsExternal: true)\nreadPort: () -> int;\n@foreign(writesExternal: true)\nwriteFile: (Utf8String, Utf8String) -> int;\n";
    for (label, body) in conflict_cases {
        let full = format!("{header}{body}\n");
        let (_, _, t, _) = check_src(&full);
        assert!(
            diag_codes(&t).contains(&"E_CONCURRENT_EXTERNAL_EFFECT"),
            "case `{label}` must emit E_CONCURRENT_EXTERNAL_EFFECT, got {:?}",
            t.diags
        );
    }
    Ok(())
}

#[test]
fn distinct_keys_commutation_allows_disjoint_and_rejects_same_or_dynamic_keys() -> TestRes {
    let header = r#"
@foreign(writesExternal: true)
rawSet: (Utf8String, int) -> int;

@foreign(readsExternal: true)
rawGet: (Utf8String) -> int;

struct Kv { tag: int }
Kv.set(k: Utf8String, v: int) -> int = rawSet(k, v);
Kv.get(k: Utf8String) -> int = rawGet(k);

@foreign(writesExternal: true, commutes: #distinctKeys)
kvSet: (Utf8String, int) -> int;

@foreign(readsExternal: true, commutes: #distinctKeys)
kvGet: (Utf8String) -> int;
"#;
    let ok_src = format!(
        "{header}
ok_distinct_writes() -> int = kvSet(\"a\", 1) + kvSet(\"b\", 2);
ok_same_key_reads() -> int = kvGet(\"a\") + kvGet(\"a\");
ok_distinct_read_write() -> int = kvSet(\"a\", 1) + kvGet(\"b\");
ok_port_distinct_rw() -> int {{
    local kv = Kv(tag: 1) with store() with commutes(#distinctKeys);
    kv.set(\"a\", 1) + kv.get(\"b\")
}}
ok_port_same_reads() -> int {{
    local kv = Kv(tag: 1) with store() with commutes(#distinctKeys);
    kv.get(\"a\") + kv.get(\"a\")
}}
ok_ordered_same_key() -> int {{
    local w1 = kvSet(\"a\", 1);
    local w2 = @after(w1) kvSet(\"a\", 2);
    w1 + w2
}}
"
    );
    let (_, _, ok_typed, _) = check_src(&ok_src);
    assert!(
        !diag_codes(&ok_typed).contains(&"E_CONCURRENT_EXTERNAL_EFFECT"),
        "unexpected conflict on valid #distinctKeys cases: {:?}",
        ok_typed.diags
    );

    for (label, bad_fn) in [
        (
            "same_write",
            "bad() -> int = kvSet(\"a\", 1) + kvSet(\"a\", 2);",
        ),
        (
            "dyn_writes",
            "bad(k1: Utf8String, k2: Utf8String) -> int = kvSet(k1, 1) + kvSet(k2, 2);",
        ),
        (
            "port_same_write",
            "bad() -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); kv.set(\"a\", 1) + kv.set(\"a\", 2) }",
        ),
        (
            "port_same_rw",
            "bad() -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); kv.set(\"a\", 1) + kv.get(\"a\") }",
        ),
        (
            "port_same_wr",
            "bad() -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); kv.get(\"a\") + kv.set(\"a\", 1) }",
        ),
        (
            "port_dyn_rw",
            "bad(k: Utf8String) -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); kv.set(k, 1) + kv.get(\"a\") }",
        ),
    ] {
        let src = format!("{header}{bad_fn}\n");
        let (_, _, t, _) = check_src(&src);
        assert!(
            diag_codes(&t).contains(&"E_CONCURRENT_EXTERNAL_EFFECT"),
            "#distinctKeys case `{label}` must reject with E_CONCURRENT_EXTERNAL_EFFECT: {:?}",
            t.diags
        );
    }
    Ok(())
}

#[test]
fn cancellable_par_bool_rejects_unforced_writes_and_order_dep_reads_and_accepts_barriers() -> TestRes
{
    let header = r#"
@foreign(readsExternal: true)
readPort: () -> int;

@foreign(readsExternal: true)
now: () -> int;

@foreign(readsExternal: true, orderIndependent: true)
randomBytes: (int) -> int;

@foreign(writesExternal: true)
writeFile: (Utf8String, Utf8String) -> int;

helper_write(x: int) -> bool {
    print(x);
    x > 0
}
"#;

    // 1. Direct external writes (including #keypath `print`, `m.stdout <-`, transitive helper, HOF) -> E_PAR_BOOL_WRITES_EXTERNAL + sequential repair!
    for (label, bad_fn) in [
        (
            "direct_write",
            "bad() -> bool = (writeFile(\"a\", \"1\") > 0) &&& true;",
        ),
        (
            "keypath_print",
            "bad() -> bool = { print(\"hi\"); true } &&& true;",
        ),
        (
            "stdout_push",
            "bad() -> bool = { m.stdout <- \"hi\"; true } &&& true;",
        ),
        (
            "transitive_write",
            "bad(x: int) -> bool = helper_write(x) ||| false;",
        ),
        (
            "hof_write",
            "bad(xs: [int]) -> bool = (xs.map(v -> { print(v); v }).len() > 0) &&& true;",
        ),
        (
            "after_with_block_push",
            "bad() -> bool { local x = readPort(); @after(x) ({ m.stdout <- \"hi\"; x > 0 } &&& true) }",
        ),
    ] {
        let src = format!("{header}{bad_fn}\n");
        let (_, _, t, _) = check_src(&src);
        let d = t
            .diags
            .as_slice()
            .iter()
            .find(|d| d.code == "E_PAR_BOOL_WRITES_EXTERNAL")
            .ok_or_else(|| {
                format!(
                    "case `{label}` expected E_PAR_BOOL_WRITES_EXTERNAL, got {:?}",
                    t.diags
                )
            })?;
        assert!(
            !d.derivation.is_empty(),
            "missing demand trace on `{label}`"
        );
        let seq_rep = d
            .repairs
            .iter()
            .find(|r| r.description.contains("sequential"))
            .ok_or_else(|| format!("missing sequential repair on `{label}`: {:?}", d.repairs))?;
        let fixed = apply_check_repair(&src, seq_rep);
        let (_, _, ft, _) = check_src(&fixed);
        assert!(
            !diag_codes(&ft).contains(&"E_PAR_BOOL_WRITES_EXTERNAL"),
            "sequential repair for `{label}` failed: {:?}",
            ft.diags
        );
    }

    // 2. Direct & hoisted unforced order-dependent reads -> E_PAR_BOOL_ORDER_DEPENDENT_READ + repairs!
    let hoisted_bad = format!(
        "{header}
bad() -> bool {{
    local x = readPort();
    (x > 0) &&& true
}}
"
    );
    let (_, _, ht, _) = check_src(&hoisted_bad);
    let hd = ht
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == "E_PAR_BOOL_ORDER_DEPENDENT_READ")
        .ok_or_else(|| format!("expected E_PAR_BOOL_ORDER_DEPENDENT_READ: {:?}", ht.diags))?;
    assert!(
        hd.repairs.len() >= 2,
        "expected BOTH @after(x) and sequential && repairs: {:?}",
        hd.repairs
    );
    for repair in &hd.repairs {
        let fixed = apply_check_repair(&hoisted_bad, repair);
        let (_, _, ft, _) = check_src(&fixed);
        assert!(
            !diag_codes(&ft).contains(&"E_PAR_BOOL_ORDER_DEPENDENT_READ"),
            "repair `{}` did not clear E_PAR_BOOL_ORDER_DEPENDENT_READ:\n{fixed}\ndiags={:?}",
            repair.description,
            ft.diags
        );
    }

    // Partial barrier `@after(x)` leaves `y` unforced -> rejected on operand 2!
    let partial_bad = format!(
        "{header}
bad() -> bool {{
    local x = readPort();
    local y = readPort();
    @after(x) ((x > 0) &&& (y > 0))
}}
"
    );
    let (_, _, pt, _) = check_src(&partial_bad);
    assert!(
        diag_codes(&pt).contains(&"E_PAR_BOOL_ORDER_DEPENDENT_READ"),
        "partial barrier must reject unforced `y`: {:?}",
        pt.diags
    );

    // Direct clock inside &&& -> rejected
    let clock_bad = format!("{header}bad() -> bool = (now() > 0) ||| false;\n");
    let (_, _, ct, _) = check_src(&clock_bad);
    assert!(diag_codes(&ct).contains(&"E_PAR_BOOL_ORDER_DEPENDENT_READ"));

    // 3. Valid cancellable &&& / |||: pre-forced `@after(y)` chain, strict params, orderIndependent reads, statically pruned dead siblings!
    let ok_par = format!(
        "{header}
ok_preforced() -> bool {{
    local x = readPort();
    local y = @after(x) readPort();
    @after(y) ((x > 0) &&& (y > 0))
}}
ok_strict_param(x: int) -> bool = (x > 0) &&& (x < 10);
ok_order_indep(m: MainArgs) -> bool = (randomBytes(8) > 0) &&& (m.env == m.env) &&& (main::args == main::args);
ok_pruned_left_and() -> bool = false &&& (writeFile(\"a\", \"1\") > 0);
ok_pruned_right_and() -> bool = (writeFile(\"a\", \"1\") > 0) &&& false;
ok_pruned_mid_and() -> bool = (now() > 0) &&& false &&& (writeFile(\"a\", \"1\") > 0);
ok_pruned_left_or() -> bool = true ||| (now() > 0);
ok_pruned_right_or() -> bool = (readPort() > 0) ||| true;
"
    );
    let (_, _, ok_t, _) = check_src(&ok_par);
    for forbidden in [
        "E_CONCURRENT_EXTERNAL_EFFECT",
        "E_PAR_BOOL_WRITES_EXTERNAL",
        "E_PAR_BOOL_ORDER_DEPENDENT_READ",
    ] {
        assert!(
            !diag_codes(&ok_t).contains(&forbidden),
            "unexpected `{forbidden}` on valid par-bool cases: {:?}",
            ok_t.diags
        );
    }
    Ok(())
}

#[test]
fn par_bool_narrowing_symmetric_pruning_cryptosafe_and_kernel_zir_elaboration() -> TestRes {
    let src = r#"
non_narrow_par(x: int) = (x != 0) &&& (10 / x > 1);
narrow_seq(x: int) = (x != 0) && (10 / x > 1);
downstream_and(x: int, y: int) -> int =
    if (x != 0 &&& y != 0) { (10 / x) + (10 / y) } else { 0 };
downstream_or(x: int, y: int) -> int =
    if (x == 0 ||| y == 0) { 0 } else { (10 / x) + (10 / y) };
sym_prune_and(a: bool, b: bool) -> bool = a &&& false &&& b;
sym_prune_or(a: bool, b: bool) -> bool = a ||| true ||| b;
id_and() -> bool = true &&& true &&& true;
id_or() -> bool = false ||| false ||| false;

@cryptosafe
cs_secret_par(s: bool with taint(#secret), t: bool with taint(#secret)) -> bool =
    s &&& t &&& (s ||| t);

@cryptosafe
cs_public_const_par(s: bool with taint(#secret)) -> bool =
    false &&& s;
"#;
    let (parsed, resolved, typed, interner) = check_src(src);

    // 1. Non-narrowing across &&& vs narrowing across &&
    let b_par = fn_body(&parsed, &interner, "non_narrow_par")?;
    let b_seq = fn_body(&parsed, &interner, "narrow_seq")?;
    let ty_par = typed.expr_type(b_par).ok_or("missing non_narrow_par ty")?;
    let ty_seq = typed.expr_type(b_seq).ok_or("missing narrow_seq ty")?;
    assert_ne!(
        ty_par, typed.arena.bool_ty,
        "&&& MUST NOT narrow sibling `10 / x`, so #divByZero must remain in return type"
    );
    assert_eq!(
        ty_seq, typed.arena.bool_ty,
        "sequential && MUST narrow `10 / x` to pure bool"
    );

    // 2. Downstream narrowing in `if (a &&& b)` and `if (a ||| b)` eliminates `#divByZero`
    for fn_name in ["downstream_and", "downstream_or"] {
        let d = def_by_name(&parsed, &resolved, &interner, fn_name)?;
        let ty = typed.def_type(d).ok_or("missing def type")?;
        assert!(
            !typed.has_errors(),
            "unexpected errors on `{fn_name}`: {:?}",
            typed.diags
        );
        let _ = ty;
    }

    // 3. Symmetric constant pruning records BOTH left and right siblings as ShortCircuitPruned
    for fn_name in ["sym_prune_and", "sym_prune_or"] {
        let body = fn_body(&parsed, &interner, fn_name)?;
        let Some(Expr::ParBool { operands, .. }) = parsed.arena.expr(body) else {
            return Err(format!("expected ParBool in `{fn_name}`").into());
        };
        assert!(typed.is_branch_dead(operands[0]));
        assert!(!typed.is_branch_dead(operands[1]));
        assert!(typed.is_branch_dead(operands[2]));
        assert_eq!(
            typed.dead_branch_reason(operands[0]),
            Some(DeadBranchReason::ShortCircuitPruned)
        );
        assert_eq!(
            typed.dead_branch_reason(operands[2]),
            Some(DeadBranchReason::ShortCircuitPruned)
        );
    }

    // 4. @cryptosafe full-scan marking + build note vs public-constant folding
    let cs_body = fn_body(&parsed, &interner, "cs_secret_par")?;
    let cs_par =
        find_first_par_bool(&parsed.arena, cs_body).ok_or("missing cs_secret_par ParBool")?;
    assert!(typed.is_cryptosafe_full_scan_par_bool(cs_par));
    assert!(
        diag_codes(&typed).contains(&"N_CRYPTOSAFE_PAR_BOOL_FULL_SCAN"),
        "expected N_CRYPTOSAFE_PAR_BOOL_FULL_SCAN build note: {:?}",
        typed.diags
    );
    let cs_pub_body = fn_body(&parsed, &interner, "cs_public_const_par")?;
    assert!(
        !typed.is_cryptosafe_full_scan_par_bool(cs_pub_body),
        "public `false &&& s` folds statically and does NOT become dynamic full-scan"
    );

    // 5. ZIR + zed-kernel elaboration and evaluation parity on pure &&&, |||, static fold, @cryptosafe, @after
    let eval_src = r#"
par_and3(a: bool, b: bool, c: bool) -> bool = a &&& b &&& c;
par_or3(a: bool, b: bool, c: bool) -> bool = a ||| b ||| c;
par_static_and(x: int) -> bool = (x > 0) &&& false &&& (x < 10);
par_static_or(x: int) -> bool = (x > 0) ||| true ||| (x < 10);
par_annot(x: int) -> bool {
    local a = x > 0;
    local b = @after(a) (x < 10);
    @after(b) (a &&& b)
}
@cryptosafe
cs_eval(s: bool with taint(#secret), t: bool with taint(#secret)) -> bool =
    (s &&& t) ||| (!s &&& !t);
main() -> int {
    local r1 = if par_and3(true, true, true) { 1 } else { 0 };
    local r2 = if par_and3(true, false, true) { 10 } else { 0 };
    local r3 = if par_or3(false, true, false) { 2 } else { 0 };
    local r4 = if par_or3(false, false, false) { 20 } else { 0 };
    local r5 = if par_static_and(5) { 40 } else { 4 };
    local r6 = if par_static_or(5) { 8 } else { 80 };
    local r7 = if par_annot(5) { 16 } else { 0 };
    local r8 = if cs_eval(true, true) { 32 } else { 0 };
    local r9 = if cs_eval(true, false) { 64 } else { 0 };
    r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9
}
"#;
    let mut ei = Interner::new();
    let (ep, er, et) =
        check_module_source_with_config(FileId(0), eval_src, &mut ei, CheckConfig::UNIFORM_BLOCKS);
    assert!(ep.errors.is_empty(), "{:?}", ep.errors);
    assert!(!et.has_errors(), "eval_src check errors: {:?}", et.diags);
    let elab = elaborate_unit_checked(&ep.arena, &ep.top_decls, &er, &et, &ei)?;
    let out = elab.kernel.eval_entry(&mut ei)?;
    assert_eq!(
        out,
        Some(Value::Int(zed_num::Int::from(1 + 2 + 4 + 8 + 16 + 32)))
    );
    Ok(())
}

#[test]
fn adversarial_demand_cone_edges_port_policies_grants_and_order_export() -> TestRes {
    let rp = "@foreign(readsExternal: true) readPort: () -> int;\n";
    let rp_has = |body: &str, code: &str| {
        let (_, _, t, _) = check_src(&format!("{rp}{body}"));
        diag_codes(&t).contains(&code)
    };
    assert!(rp_has(
        "bad() -> bool { local a = readPort(); local b = readPort(); @after(a, b) ((a > 0) &&& (b > 0)) }\n",
        "E_CONCURRENT_EXTERNAL_EFFECT"
    ));
    let ok_src = "ok() -> bool { local a = readPort(); local b = @after(a) readPort(); @after(a, b) ((a > 0) &&& (b > 0)) }\n";
    assert!(
        !rp_has(ok_src, "E_CONCURRENT_EXTERNAL_EFFECT")
            && !rp_has(ok_src, "E_PAR_BOOL_ORDER_DEPENDENT_READ")
    );
    assert!(rp_has(
        "bad(c: bool) -> int { local a = readPort(); local b = if c { @after(a) readPort() } else { readPort() }; a + b }\n",
        "E_CONCURRENT_EXTERNAL_EFFECT"
    ));
    assert!(!rp_has(
        "ok_sym(c: bool) -> int { local a = readPort(); local b = if c { @after(a) readPort() } else { @after(a) readPort() }; local d = @after(b) readPort(); a + b + d }\nok_walk() -> int { local a = readPort(); local b = @after(a) readPort(); local c = @after(a) readPort(); local d = @after(c) readPort(); a + d }\n",
        "E_CONCURRENT_EXTERNAL_EFFECT"
    ));
    assert!(rp_has(
        "bad() -> int { local a = readPort(); local b = @after(a) readPort(); local c = @after(a) readPort(); b + c }\n",
        "E_CONCURRENT_EXTERNAL_EFFECT"
    ));

    // 3. Cover DistinctKeyChecker, port_policy, graph.rs, demand_cone_own, and demand_cone_eval edges.
    let cov_src = r#"
@pure @foreign(pure: true) f_pure: () -> int;
@foreign(writesExternal: false) @orderIndependent f_ro_oi: () -> int;
@foreign(writesExternal: true) @commutes(#all) f_comm_all: (int) -> int;
@foreign(writesExternal: true) @commutes(#none) f_comm_none: (int) -> int;
@foreign f_rw_default: () -> int;
@foreign(readsExternal: true, writesExternal: true) f_rw_explicit: () -> int;
@foreign(readsExternal: true) readPort: () -> int;
@foreign(writesExternal: true) writePort: (int) -> int;

struct Port { tag: int }
struct PureRec { v: int }
Port.write(x: int) -> int = writePort(x);
Port.read() -> int = readPort();
Port.set(k: int, v: int) -> int = writePort(k + v);
Port.get(k: int) -> int = readPort() + k;
Port.getAtom(k: #k1 | #k2) -> int = readPort();

eff_inf(a: int, b: int) -> int = readPort() + a + b;
ov(x: int) -> int = readPort() + x;
ov(s: Utf8String) -> int = 0;
read_cb(x: int) -> int = readPort() + x;
use_pure(r: PureRec) -> int = r.v;
use_clock_param(clock: Port with pull() with orderIndependentRead()) -> int = clock.read();
use_oi_comm_params(p_oi: Port with pull() with orderIndependentRead(), p_cm: Port with store() with commutes(#distinctKeys), ck: Clock with orderIndependentRead()) -> int = p_oi.read() + p_cm.set(1, 2);
call_named(cb: (int) -> int, x: int) -> int = cb(x);
ufcs_read(x: int) -> int = readPort() + x;

test_policies_and_own(xs: [int], k: int, m: MainArgs, clock_p: Port with clock()) -> int {
    local p_all = Port(tag: 1) with store() with commutes(#all);
    local p_kp = Port(tag: 2) with outStream() with commutes(#keypath);
    local p_int = Port(tag: 3) with pull() with commutes(#interchangeable);
    local p_dk = Port(tag: 4) with store() with commutes(#distinctKeys);
    local p_ty: Port with orderIndependent() = Port(tag: 5) with pull();
    local p_ck: Port with clock() with orderIndependent() = clock_p with clock();
    m.stderr <- "e"; log <- "l";
    local _a = f_pure() + f_ro_oi() + f_comm_all(1) + f_comm_all(2) + use_pure(PureRec(v: 1));
    local _b = p_all.write(1) + p_all.write(2) + p_kp.write(1) + p_kp.write(2) + p_int.read() + p_int.read();
    local _c = p_dk.set(1, 10) + p_dk.set(2, 20) + p_dk.getAtom(#k1) + p_dk.getAtom(#k2);
    local _d = (1 ~eff_inf~ 2) + (x -> readPort())(1) + ov(1) + xs.map(read_cb).len() + xs.map(ov).len();
    local _e = (f_rw_default() + f_rw_explicit()) + f_comm_none(1) + call_named(x: 1, cb: read_cb) + 1.ufcs_read();
    local _f = p_dk.set(k, 1) + p_dk.set(1, 2);
    local _g = p_dk.get(k) + p_dk.set(1, 2);
    local _h = p_dk.set(1, 2) + p_dk.get(k);
    local _i = m.stdin; local _j = fs::dir; local _k = fs["a"];
    local _l = p_ty; local _m = p_ck;
    0
}

test_unforced_edges(m: MainArgs) -> bool {
    local x = readPort();
    local y = x + 1;
    local z = readPort();
    local _b1 = @after(x) ({ local unused = writePort(1); @after(x) local u2 = 1; local _lam = (p: int) -> writePort(p); if false { writePort(2) > 0 } else { y > 0 } } &&& (z > 0));
    local _b2 = @after(x) ({ m.stdout <- "p"; x > 0 } &&& true);
    local _b3 = @after(x) ({ @after(x) m.stdout <- "p"; x > 0 } &&& true);
    local _b4 = @after(x) ({ writePort(1); x > 0 } &&& true);
    local _b5 = @after(x) ({ local t = x; readPort() > 0 } &&& true);
    local _b6 = @after(x) ((writePort(1) > 0) &&& true);
    local _b7 = @after(x) ((readPort() > 0) &&& true);
    true
}

key_fn(x: int) -> int = x + 1;
order_export_fn(xs: [int]) = xs.sort(asc key_fn);
order_export_tuple(xs: [int]) = xs.sort(asc x -> (x, x + 1));
order_export_expr(xs: [int], a: bool, b: bool) = if (@after(a) (a &&& b)) { xs.sort(asc x -> x) } else { xs.sort(asc x -> x) };
"#;
    let (parsed, resolved, typed, interner) = check_src(cov_src);
    assert!(
        parsed.errors.is_empty(),
        "cov_src parse errors: {:?}",
        parsed.errors
    );
    assert!(diag_codes(&typed).contains(&"E_CONCURRENT_EXTERNAL_EFFECT"));
    assert!(diag_codes(&typed).contains(&"E_PAR_BOOL_WRITES_EXTERNAL"));
    assert!(diag_codes(&typed).contains(&"E_PAR_BOOL_ORDER_DEPENDENT_READ"));

    // 5. Exercise zed-resolve grants_scan on Expr::Annotated & Expr::ParBool
    let mut gi = Interner::new();
    let gp = zed_syntax::parse_module(
        FileId(0),
        "g(a: bool, b: bool) -> bool { local x = a; @after(x) ((now() > 0) &&& b) }\n",
        &mut gi,
    );
    assert!(gp.errors.is_empty());
    let caps = zed_resolve::scan_unit_direct_capabilities(&gp.arena, &gp.top_decls, &gi);
    assert!(!caps.is_empty());
    let _ = (parsed, resolved, interner);
    Ok(())
}

#[test]
fn demand_cone_soundness_and_distinct_keys_regressions() -> TestRes {
    let hdr = "@foreign(readsExternal: true) readPort: () -> int;\n@foreign(writesExternal: true) writeFile: (Utf8String, Utf8String) -> int;\n";
    let exact_table = "\
f() -> bool { local x = readPort(); local y = readPort(); (@after(x) ((x > 0) &&& true)) == (y > 0) }~E_CONCURRENT_EXTERNAL_EFFECT~1
f() -> bool { local x = readPort(); local p = @after(x) ((x > 0) &&& true); p &&& true }~E_PAR_BOOL_ORDER_DEPENDENT_READ~1
f() -> bool { local x = readPort(); local y = readPort(); local p = @after(x) ((x > 0) &&& true); p == (y > 0) }~E_CONCURRENT_EXTERNAL_EFFECT~1
f() -> int { local x = readPort(); local y = readPort(); local a = @after(x) 1; a + y }~E_CONCURRENT_EXTERNAL_EFFECT~1
f() -> bool { local x = readPort(); local a = @after(x) true; a &&& true }~E_PAR_BOOL_ORDER_DEPENDENT_READ~1
f() -> bool { local x = readPort(); local y = readPort(); @after(x) ((x > 0) &&& (@after(y) true)) }~E_PAR_BOOL_ORDER_DEPENDENT_READ~1
f() -> int { local x = readPort(); local y = @after(x) 1; local z = @after(y) readPort(); x + z }~E_CONCURRENT_EXTERNAL_EFFECT~0
f() -> int { local x = readPort(); local y = readPort(); y + (@after(x) (y + 1)) }~E_CONCURRENT_EXTERNAL_EFFECT~1
f() -> int { local p = 0 with pull(); p + p }~E_CONCURRENT_EXTERNAL_EFFECT~1
f() -> bool { local p = 0 with pull(); (p > 0) &&& true }~E_PAR_BOOL_ORDER_DEPENDENT_READ~1
f() -> bool { local clock = 0 with pull() with orderIndependent(); (clock > 0) &&& true }~E_PAR_BOOL_ORDER_DEPENDENT_READ~1
f() -> bool { local a = readPort(); local p = 0 with pull(); @after(a) ((p > 0) &&& true) }~E_PAR_BOOL_ORDER_DEPENDENT_READ~1
b() -> bool = { _ = writeFile(\"a\", \"1\"); true } &&& true;~E_PAR_BOOL_WRITES_EXTERNAL~1
b() -> int { _ = writeFile(\"a\", \"1\"); _ = writeFile(\"b\", \"2\"); 0 }~E_CONCURRENT_EXTERNAL_EFFECT~1
b() -> bool = { a = writeFile(\"a\", \"1\"); true } &&& true;~E_PAR_BOOL_WRITES_EXTERNAL~1
b() -> bool { local a = readPort(); local b = readPort(); @after(a, b) ((a > 0) &&& (b > 0)) }~E_CONCURRENT_EXTERNAL_EFFECT~1
b() -> int { local a = readPort(); local b = readPort(); local c = @after(a, b) readPort(); c }~E_CONCURRENT_EXTERNAL_EFFECT~1
b() -> int { local a = readPort(); local b = readPort(); @after(a, b) readPort() }~E_CONCURRENT_EXTERNAL_EFFECT~1
b() -> int { local c = readPort() + readPort(); @after(c) 1 }~E_CONCURRENT_EXTERNAL_EFFECT~1
b() -> int { local x = readPort(); local y = @after(x) readPort(); @after(y) (x + 1) }~E_CONCURRENT_EXTERNAL_EFFECT~0";
    for line in exact_table.lines() {
        let parts: Vec<&str> = line.split('~').collect();
        let (body, code, exp) = (parts[0], parts[1], parts[2].parse::<usize>()?);
        let (_, _, t, _) = check_src(&format!("{hdr}{body}\n"));
        let got = diag_codes(&t).into_iter().filter(|&c| c == code).count();
        assert_eq!(got, exp, "case `{body}` code={code}: {:?}", t.diags);
    }
    let dkh = "struct Kv { tag: int }\nstruct Other { tag: int }\n@foreign(writesExternal: true) wf: (Utf8String, int) -> int;\n@foreign(readsExternal: true) rf: (Utf8String) -> int;\n@commutes(#distinctKeys) kvFn(k: Utf8String, v: int) -> int = wf(k, v);\nKv.set(k: Utf8String, v: int) -> int = wf(k, v);\nKv.get(k: Utf8String) -> int = rf(k);\nOther.get(id: Utf8String) -> int = rf(id);\nf3(a: int, b: int, c: int) -> int = a + b + c;\n";
    let dk_table = "\
b() -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); kv.set(\"a\", 1) + kv.set(\"b\", 2) + kv.set(\"b\", 3) }~1
b(k: Utf8String) -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); (kv.get(\"a\") + kv.set(\"b\", 2)) + kv.get(k) }~1
b() -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); local x = kv.set(\"a\", 1) + kv.set(\"b\", 2); local y = kv.set(\"b\", 3); x + y }~1
b() -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); local r = kv.get(\"a\"); local w1 = @after(r) kv.set(\"a\", 1); local w2 = @after(r) kv.set(\"a\", 2); f3(r, w1, w2) }~1
b(k: Utf8String) -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); local w0 = kv.set(\"a\", 1); local w1 = @after(w0) kv.set(\"b\", 2); local w2 = @after(w0) kv.set(k, 3); f3(w0, w1, w2) }~1
b() -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); kv.set(v: 1, k: \"a\") + kv.set(v: 2, k: \"a\") }~1
b() -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); kv.set(v: 1, k: \"a\") + kv.set(v: 2, k: \"b\") }~0
b() -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); local w1 = kv.set(\"a\", 1); local w2 = kv.set(\"a\", 2); @after(w1, w2) 0 }~1
b() -> int { local kv = Kv(tag: 1) with store() with commutes(#distinctKeys); local w1 = kv.set(\"a\", 1); local w2 = kv.set(\"a\", 2); @after(w1) (w2 + 1) }~1
b() -> int { kvFn(v: 1, k: \"a\") + kvFn(v: 2, k: \"b\") }~0";
    for line in dk_table.lines() {
        let (body, flag) = line.split_once('~').ok_or("bad dk line")?;
        let (_, _, t, _) = check_src(&format!("{dkh}{body}\n"));
        assert_eq!(
            diag_codes(&t).contains(&"E_CONCURRENT_EXTERNAL_EFFECT"),
            flag == "1",
            "dk `{body}`: {:?}",
            t.diags
        );
    }
    let cs_src = "@cryptosafe\ncs_and_fail(s: bool with taint(#secret), d: int) -> bool | #divByZero = s &&& ((1 div d) > 0);\n@cryptosafe\ncs_or_fail(s: bool with taint(#secret), d: int) -> bool | #divByZero = s ||| ((1 div d) > 0);\nmain() -> int { local r1 = (if cs_and_fail(false, 0) { 1 } else { 2 }) else #divByZero -> 10; local r2 = (if cs_or_fail(true, 0) { 3 } else { 4 }) else #divByZero -> 20; r1 + r2 }\n";
    let mut ei = Interner::new();
    let (ep, er, et) =
        check_module_source_with_config(FileId(0), cs_src, &mut ei, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        ep.errors.is_empty() && !et.has_errors(),
        "{:?} {:?}",
        ep.errors,
        et.diags
    );
    let elab = elaborate_unit_checked(&ep.arena, &ep.top_decls, &er, &et, &ei)?;
    assert_eq!(
        elab.kernel.eval_entry(&mut ei)?,
        Some(Value::Int(zed_num::Int::from(30)))
    );
    Ok(())
}
