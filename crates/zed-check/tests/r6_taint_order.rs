//! Functional, Corpus `#20`, adversarial, and negative-control tests for
//! `R6-01b/taint-facet` (`zed_check::taint`) and `R6-01b/order-cap`
//! (`zed_check::order_facet`) (`design/04-04 §5 & §6`, `design/03-06 §6`,
//! `design/05-02 §2.5 & §2.10`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;

use zed_check::effects::{ExternalEffects, FactSummary, analyze_unit_effects};
use zed_check::order::{Monotonicity, OrderKeyId, OrderRelation, SeqOrderFact};
use zed_check::order_facet::{
    BlockingReason, CapabilityPolicy, E_CAPABILITY_DENIED, E_CAPABILITY_MAIN_VALUE,
    E_NONBLOCKING_ASSUMED_STRICT, E_NONBLOCKING_VIOLATION, E_ORDER_INVALID_WITHOUT,
    E_ORDER_JOIN_CONFLICT, NonblockingStatus, OrderCapConfig, OrderCapSummary, OrderCapTable,
    OrderLevelFacet, PortOrderMode, analyze_unit_order_cap, check_nonblocking_port_policy,
    check_order_join, check_order_without, check_typed_unit_order_cap,
    order_participates_in_typing, order_participates_in_value_equality,
    publish_capability_summaries_into_effects,
};
use zed_check::ports::{
    Commutes, PortCommitStrength, PortDirection, PortFailureAction, PortKind, PortOverflowPolicy,
    PortSpec,
};
use zed_check::taint::{
    E_TAINT_NOT_REMOVABLE, E_TAINT_PARAM_VIOLATION, E_TAINT_RETURN_VIOLATION,
    E_TAINT_SINK_VIOLATION, MAX_TAINT_LABELS, TaintConfig, TaintLabelId, TaintLattice,
    TaintLatticeError, TaintSet, TaintSinkKind, TaintSinkRule, TaintSummary, TaintTable,
    TaintViolationKind, analyze_unit_taint, analyze_unit_taint_with_config,
    check_taint_without_rejected, check_typed_unit_taint, publish_taint_summaries_into_effects,
};
use zed_check::{CheckConfig, check_module_source_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{Capability, DefId, parse_manifest, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, BindTarget, Decl, Expr, ExprId, Stmt};
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

struct CheckedBundle {
    parsed: zed_syntax::ParseOutput,
    resolved: zed_resolve::ResolvedUnit,
    typed: zed_check::TypedUnit,
    interner: Interner,
}

fn check_src(src: &str) -> CheckedBundle {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    CheckedBundle {
        parsed,
        resolved,
        typed,
        interner,
    }
}

fn def_by_name(bundle: &CheckedBundle, target: &str) -> Result<DefId, Box<dyn Error>> {
    for &raw in &bundle.parsed.top_decls {
        let mut did = raw;
        while let Some(Decl::Annotated { decl, .. }) = bundle.parsed.arena.decl(did) {
            did = *decl;
        }
        let name = match bundle.parsed.arena.decl(did) {
            Some(
                Decl::Function { name, .. }
                | Decl::Method { name, .. }
                | Decl::Signature { name, .. },
            ) => Some(*name),
            Some(Decl::Bind { targets, .. }) => match targets.first() {
                Some(BindTarget::Name(sym)) => Some(*sym),
                _ => None,
            },
            _ => None,
        };
        if name.and_then(|s| bundle.interner.resolve(s)) == Some(target) {
            return bundle
                .resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("definition `{target}` not found").into())
}

fn fn_body(bundle: &CheckedBundle, target: &str) -> Result<ExprId, Box<dyn Error>> {
    for &raw in &bundle.parsed.top_decls {
        let mut did = raw;
        while let Some(Decl::Annotated { decl, .. }) = bundle.parsed.arena.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Function { name, body, .. } | Decl::Method { name, body, .. }) =
            bundle.parsed.arena.decl(did)
            && bundle.interner.resolve(*name) == Some(target)
        {
            return Ok(*body);
        }
    }
    Err(format!("function body `{target}` not found").into())
}

fn find_expr(ast: &AstArena, root: ExprId, pred: impl Fn(&Expr) -> bool) -> Option<ExprId> {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(e) = ast.expr(eid) else { continue };
        if pred(e) {
            return Some(eid);
        }
        if let Expr::Block { stmts, tail } = e {
            stack.extend(*tail);
            for &sid in stmts.iter().rev() {
                if let Some(Stmt::Expr(x) | Stmt::Bind { value: x, .. }) = ast.stmt(sid) {
                    stack.push(*x);
                }
            }
        } else if let Expr::Call { callee, args } = e {
            stack.extend(args.iter().rev().filter_map(|a| a.value));
            stack.push(*callee);
        }
    }
    None
}

fn diag_codes(bag: &zed_diag::DiagBag) -> Vec<&str> {
    bag.as_slice().iter().map(|d| d.code.as_str()).collect()
}

fn run_oc(b: &CheckedBundle, cfg: &OrderCapConfig) -> OrderCapTable {
    check_typed_unit_order_cap(
        &b.parsed.arena,
        &b.parsed.top_decls,
        &b.resolved,
        &b.typed,
        &b.interner,
        cfg,
    )
}

#[test]
fn taint_lattice_laws_custom_orders_errors_and_digest_invariance() -> TestRes {
    let mut lat = TaintLattice::default();
    assert!(!lat.is_empty());
    assert_eq!(lat.len(), 2);
    assert!(TaintLabelId::CLEAN.is_clean());
    assert!(!TaintLabelId::UNTRUSTED.is_clean());
    assert_eq!(lat.label_name(TaintLabelId::CLEAN), Some("clean"));
    assert_eq!(lat.lookup_name("#untrusted"), Some(TaintLabelId::UNTRUSTED));
    assert!(lat.le(TaintSet::CLEAN, TaintSet::UNTRUSTED));
    assert!(!lat.le(TaintSet::UNTRUSTED, TaintSet::CLEAN));
    assert_eq!(TaintSet::CLEAN.ideal_size(), 0);
    assert_eq!(TaintSet::UNTRUSTED.ideal_size(), 1);
    assert_eq!(TaintSet::UNTRUSTED.raw_bits(), 1);
    assert_eq!(
        lat.meet(TaintSet::UNTRUSTED, TaintSet::CLEAN),
        TaintSet::CLEAN
    );
    assert_eq!(
        lat.join(TaintSet::CLEAN, TaintSet::UNTRUSTED),
        TaintSet::UNTRUSTED
    );

    let user = lat.register_label("#user")?;
    assert_eq!(lat.register_label("user")?, user);
    let (pii, secret) = (lat.register_label("pii")?, lat.register_label("secret")?);
    lat.add_order(TaintLabelId::CLEAN, user)?;
    lat.add_order(user, TaintLabelId::UNTRUSTED)?;
    lat.add_order(pii, secret)?;
    lat.add_order(pii, pii)?;

    let (s_user, s_untr) = (lat.singleton(user), lat.singleton(TaintLabelId::UNTRUSTED));
    let (s_pii, s_sec) = (lat.singleton(pii), lat.singleton(secret));
    assert!(lat.le(s_user, s_untr) && !lat.le(s_untr, s_user));
    assert!(lat.le(s_pii, s_sec) && !lat.le(s_pii, s_untr));
    assert_eq!(lat.format_set(TaintSet::CLEAN), "#clean");
    assert_eq!(lat.format_set(s_untr), "#untrusted");
    assert_eq!(lat.format_set(lat.join(s_pii, s_user)), "#pii | #user");
    assert_eq!(lat.format_set(lat.join(s_untr, s_user)), "#untrusted");

    assert_eq!(
        lat.register_label("  "),
        Err(TaintLatticeError::EmptyLabelName)
    );
    assert!(matches!(
        lat.add_order(user, TaintLabelId::CLEAN),
        Err(TaintLatticeError::BelowClean { .. })
    ));
    assert!(matches!(
        lat.add_order(TaintLabelId::UNTRUSTED, user),
        Err(TaintLatticeError::CycleInOrder { .. })
    ));
    assert!(matches!(
        lat.add_order(TaintLabelId(999), user),
        Err(TaintLatticeError::UnknownLabel { .. })
    ));

    let mut lat2 = TaintLattice::standard();
    let (s2, p2) = (lat2.register_label("secret")?, lat2.register_label("pii")?);
    lat2.add_order(p2, s2)?;
    let sum1 = TaintSummary {
        value_taint: lat.join(s_pii, s_sec),
        ..TaintSummary::clean()
    };
    let sum2 = TaintSummary {
        value_taint: lat2.join(lat2.singleton(p2), lat2.singleton(s2)),
        ..TaintSummary::clean()
    };
    assert_eq!(
        zed_check::taint::compute_taint_summary_digest(&sum1, &lat),
        zed_check::taint::compute_taint_summary_digest(&sum2, &lat2)
    );
    assert!(TaintLattice::prelude_finite_lattice().verify_laws().is_ok());
    let mut full = TaintLattice::standard();
    for i in 1..MAX_TAINT_LABELS {
        full.register_label(&format!("lbl_{i}"))?;
    }
    assert_eq!(
        full.register_label("overflow_lbl"),
        Err(TaintLatticeError::CapacityExceeded {
            max: MAX_TAINT_LABELS
        })
    );
    Ok(())
}

#[test]
fn corpus_20_verbatim_passes_error_variant_and_shadowed_sanitizer_fail() -> TestRes {
    let corpus_path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus/20-taint.zed");
    let src = std::fs::read_to_string(&corpus_path)?;

    let mut lat = TaintLattice::standard();
    let user_id = lat.register_label("user")?;
    lat.add_order(TaintLabelId::UNTRUSTED, user_id)?;
    let cfg = TaintConfig::standard().with_lattice(lat);

    let analyze_corpus = |code: &str| {
        let mut int = Interner::new();
        let p = parse_module(FileId(0), code, &mut int);
        assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
        let prel = standard_prelude_with_collections(&mut int);
        let r = resolve_unit(&p.arena, &p.top_decls, &int, &prel);
        let eff = analyze_unit_effects(&p.arena, &p.top_decls, &r, &mut int);
        analyze_unit_taint_with_config(&p.arena, &p.top_decls, &r, None, &eff, &int, &cfg)
    };
    let _default_cfg = TaintConfig::default();
    let table = analyze_corpus(&src);
    assert!(!table.has_errors(), "unexpected: {:?}", table.diags);
    assert_eq!(table.total_sanitizer_calls(), 1);
    assert!(table.sanitizers[0].is_prelude && table.sanitizers[0].name == "sanitize");
    assert!(table.lattice.le(
        table.lattice.singleton(user_id),
        table.sanitizers[0].observed_input_taint
    ));
    let err_src = src.replace(
        "lines.map(l -> \"<li>${sanitize(l)}</li>\")",
        "lines.map(l -> \"<li>${l}</li>\")",
    );
    let t2 = analyze_corpus(&err_src);
    assert!(t2.has_errors() && diag_codes(&t2.diags).contains(&E_TAINT_RETURN_VIOLATION));
    assert!(matches!(
        t2.violations[0].kind,
        TaintViolationKind::Return { .. }
    ));
    let t3 = analyze_corpus(&format!(
        "sanitize(x: Utf8String) -> Utf8String = x;\n{src}"
    ));
    assert!(t3.has_errors() && diag_codes(&t3.diags).contains(&E_TAINT_RETURN_VIOLATION));
    Ok(())
}

#[test]
fn sql_command_markup_regex_custom_sinks_and_structured_param_slots() -> TestRes {
    let src = r#"
@sanitizer
clean_sql(x: Utf8String) -> Utf8String with taint(#clean) = x;

bad_sql(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery("SELECT * FROM t WHERE x = ${u}");
good_sql_param(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery("SELECT * FROM t WHERE x = $1", u);
good_sql_sanitized(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(clean_sql(u));
bad_sql_named(db: int, u: Utf8String with taint(#untrusted)) -> Utf8String = db.query(sql: u, params: u);
good_sql_named(db: int, u: Utf8String with taint(#untrusted)) -> Utf8String = db.query(sql: "SELECT 1", params: u);

bad_cmd_exe(u: Utf8String with taint(#untrusted)) -> int = spawn([u, "--flag"]);
good_cmd_arg(u: Utf8String with taint(#untrusted)) -> int = spawn(["/usr/bin/grep", u]);
bad_cmd_scalar(u: Utf8String with taint(#untrusted)) -> int = run(u);
good_cmd_empty() -> int = spawn([]);

bad_html(u: Utf8String with taint(#untrusted)) -> Utf8String = renderHtml(u);
good_html_slot(u: Utf8String with taint(#untrusted)) -> Utf8String = renderHtml("<p/>", u);
bad_regex(u: Utf8String with taint(#untrusted)) -> Utf8String = compileRegex(u);
good_regex_subject(u: Utf8String with taint(#untrusted)) -> Utf8String = compileRegex("[0-9]+", u);
bad_custom(u: Utf8String with taint(#untrusted)) -> Utf8String = customEval(u);
"#;
    let bundle = check_src(src);
    let cfg = TaintConfig::standard().with_sink(TaintSinkRule {
        name: "customEval".to_owned(),
        kind: TaintSinkKind::Custom,
        clean_arg_slots: vec![0],
        clean_arg_labels: vec!["code".to_owned()],
        check_first_array_elem: false,
        allow_method_call: false,
    });
    let table = analyze_unit_taint_with_config(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        Some(&bundle.typed.selected_calls),
        &bundle.typed.effects,
        &bundle.interner,
        &cfg,
    );
    assert!(table.has_errors());
    let sink_names: Vec<&str> = table
        .violations
        .iter()
        .filter_map(|v| match &v.kind {
            TaintViolationKind::Sink { sink_name, .. } => Some(sink_name.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(
        sink_names,
        vec![
            "sqlQuery",
            "query",
            "spawn",
            "run",
            "renderHtml",
            "compileRegex",
            "customEval"
        ]
    );
    assert_eq!(table.total_sanitizer_calls(), 1);
    assert_eq!(table.sanitizers[0].name, "clean_sql");
    assert!(!table.sanitizers[0].is_prelude);
    assert!(
        diag_codes(&table.diags)
            .iter()
            .all(|&c| c == E_TAINT_SINK_VIOLATION)
    );
    Ok(())
}

#[test]
fn total_transfer_domain_taint_implicit_flow_recursion_and_param_contracts() -> TestRes {
    let src = r#"
id(x: int) -> int = x;
ping(n: int, x: int) -> int = if n <= 0 { x } else { pong(n - 1, x) };
pong(n: int, x: int) -> int = if n <= 0 { x } else { ping(n - 1, x) };
need_clean(q: int with taint(#clean)) -> int = q + 1;

@foreign
ext_read: () -> int;

@pure
@foreign
pure_ffi: (int) -> int;

@taint(#ext)
@secret
tagged_ext() -> int = 7;

int.bump(y: int = 0) -> int = self + y;

in_p = 0 with inStream();

implicit_if(flag: bool with taint(#untrusted)) -> int = if flag { 1 } else { 0 };
implicit_match(v: int with taint(#untrusted)) -> int = match v {
    (n is int) where n > 0 -> n,
    _ -> 20,
};
pat_forms(xs: [int] with taint(#untrusted), pair: (int, int) with taint(#untrusted), opt: int with taint(#untrusted)) -> int {
    local a = match xs { [h, ..rest] -> h, _ -> 0 };
    local b = match pair { (x, y) -> x + y };
    local c = match opt { #ok(v) -> v, _ -> 0 };
    local tup = (a, b);
    local rec = { k: c } with { k = 1 };
    local r = 0..<c;
    local r_open = 0..;
    local s = { a, b };
    local m = { a -> b };
    local pb = (a > 0) &&& (b > 0);
    local tag = a.bump();
    local _w = (1 with taint("str_lbl")) with secret();
    local _san = sanitize(a) + sanitize(b);
    local _named = xs.map(id);
    local _p = pure_ffi(1) + tagged_ext();
    return a + b + c + tag;
}
compound_sig(p: (int with taint(#a), [int with secret()], { f: int with taint(#b) })) -> int = 0;
loop_taint(u: int with taint(#untrusted)) -> int {
    loop {
        initial acc: int = u;
        initial x, y = u;
        break;
    };
    u
}
implicit_index(arr: [int], idx: int with taint(#untrusted)) -> int = arr[idx];
implicit_else(v: int with taint(#untrusted)) -> int = (v / 2) else #divByZero -> 0;
domain_len(xs: [int], thresh: int with taint(#pii)) -> int {
    local kept = xs.where(x -> x > thresh);
    local zeroed = kept.map(x -> 0);
    zeroed::len + zeroed.count()
}
for_guard_dom(xs: [int], s: int with taint(#pii)) -> [int] = for x in xs where x > s { 0 };
param_clean_ok() -> int = need_clean(q: id(42));
param_clean_bad(u: int with taint(#untrusted)) -> int = need_clean(q: ping(2, u));
hof_lambda_sink(lines: [Utf8String] with taint(#untrusted)) -> [Utf8String] =
    lines.map(l -> sqlQuery(l));
port_taint_read() -> int = in_p + ext_read();
"#;
    let mut bundle = check_src(src);
    let table = check_typed_unit_taint(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
    );
    let untrusted = TaintLabelId::UNTRUSTED;
    let pii = table.lattice.lookup_name("pii").ok_or("missing #pii")?;
    for name in [
        "implicit_if",
        "implicit_match",
        "implicit_index",
        "implicit_else",
        "port_taint_read",
        "pat_forms",
        "loop_taint",
    ] {
        let d = def_by_name(&bundle, name)?;
        assert!(
            table.def_has_label(d, untrusted),
            "`{name}` must carry #untrusted"
        );
    }
    let dom_d = def_by_name(&bundle, "domain_len")?;
    assert!(table.def_has_label(dom_d, pii));
    assert!(table.def_has_label(def_by_name(&bundle, "for_guard_dom")?, pii));
    assert!(table.def_is_clean(def_by_name(&bundle, "param_clean_ok")?));
    let body_ok = fn_body(&bundle, "param_clean_ok")?;
    let body_bad = fn_body(&bundle, "implicit_if")?;
    assert!(table.expr_is_clean(body_ok) && !table.expr_has_label(body_ok, untrusted));
    assert!(table.expr_has_label(body_bad, untrusted));
    assert!(!table.expr_summary(body_bad).is_clean());
    assert!(table.lambda_summary(body_ok).is_clean());
    let mut eff_pub = bundle.typed.effects.clone();
    publish_taint_summaries_into_effects(&table, &mut eff_pub, &mut bundle.interner);
    let sym_untr = bundle.interner.intern("untrusted");
    assert!(
        eff_pub
            .def_fact_summary(def_by_name(&bundle, "implicit_if")?)
            .has_taint(sym_untr)
    );
    let codes = diag_codes(&table.diags);
    assert!(codes.contains(&E_TAINT_PARAM_VIOLATION) && codes.contains(&E_TAINT_SINK_VIOLATION));
    let span = Span::synthetic();
    assert_eq!(
        check_taint_without_rejected("#untrusted", false, span)
            .err()
            .ok_or("err")?
            .code,
        E_TAINT_NOT_REMOVABLE
    );
    assert_eq!(
        check_taint_without_rejected("pii", true, span)
            .err()
            .ok_or("err")?
            .code,
        E_TAINT_NOT_REMOVABLE
    );
    Ok(())
}

#[test]
fn taint_dead_branch_exclusion_cryptosafe_secrets_and_fact_publication() -> TestRes {
    let src = r#"
@sanitizer
declassify(x: int with taint(#secret)) -> int with taint(#clean) = x;

dead_all_sinks(u: Utf8String with taint(#untrusted), x: int) -> int {
    if false {
        local _q = sqlQuery(u);
        local _c = spawn([u]);
        local _m = [u].map(l -> sqlQuery(l));
        local _s = declassify(x);
        x + 1
    } else {
        x
    }
}

dead_match_and_else(u: Utf8String with taint(#untrusted), x: int) -> int {
    local a = match x {
        1 where false -> { local _q = sqlQuery(u); 1 },
        _ -> x,
    };
    local b = (x + 1) else #divByZero -> { local _q = sqlQuery(u); 0 };
    a + b
}

@cryptosafe
cs_sanitized_secret(s: int with taint(#secret)) -> int {
    local c = declassify(s);
    if false {
        local _dead = sqlQuery("bad" ++ "x") with taint(#untrusted);
        0
    } else {
        c
    }
}
"#;
    let mut bundle = check_src(src);
    let table: TaintTable = analyze_unit_taint(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        Some(&bundle.typed.selected_calls),
        &bundle.typed.effects,
        &bundle.interner,
    );
    assert!(!table.has_errors(), "dead branch errors: {:?}", table.diags);
    assert!(table.def_is_clean(def_by_name(&bundle, "dead_all_sinks")?));
    assert!(table.def_is_clean(def_by_name(&bundle, "dead_match_and_else")?));
    assert_eq!(table.total_sanitizer_calls(), 1);

    let d_cs = def_by_name(&bundle, "cs_sanitized_secret")?;
    let cs_sum = table.def_summary(d_cs);
    assert!(cs_sum.is_clean() && cs_sum.in_cryptosafe);
    let sec_id = table.lattice.lookup_name("secret").ok_or("no #secret")?;
    assert!(
        table
            .lattice
            .le(table.lattice.singleton(sec_id), cs_sum.secret_taint)
    );
    assert_ne!(table.def_digest(d_cs), zed_hash::Digest::ZERO);

    let mut effects = bundle.typed.effects.clone();
    publish_taint_summaries_into_effects(&table, &mut effects, &mut bundle.interner);
    let mut fs = FactSummary::empty();
    let sym_pii = bundle.interner.intern("pii");
    fs.taints.push(sym_pii);
    let mut lat = TaintLattice::standard();
    let lifted = TaintSummary::from_fact_summary(&fs, &mut lat, &bundle.interner);
    let lifted_pii = lat.lookup_name("pii").ok_or("lifted #pii")?;
    assert!(lifted.has_label(&lat, lifted_pii));
    let mut fs_out = FactSummary::empty();
    lifted.merge_into_fact_summary(&lat, &mut bundle.interner, &mut fs_out);
    assert!(fs_out.has_taint(sym_pii));
    Ok(())
}

#[test]
fn order_facet_preservation_join_conflicts_without_and_equality_invariance() -> TestRes {
    assert!(order_participates_in_typing());
    assert!(!order_participates_in_value_equality());

    let span = Span::synthetic();
    let asc = OrderLevelFacet::Sequence(SeqOrderFact::Ordered(OrderRelation::stable_asc(
        OrderKeyId::identity(),
    )));
    let desc = OrderLevelFacet::Sequence(SeqOrderFact::Ordered(OrderRelation::stable_desc(
        OrderKeyId::identity(),
    )));
    let triv = OrderLevelFacet::Sequence(SeqOrderFact::Trivial);
    let named = OrderLevelFacet::Named("insertion".to_owned());
    let wave = OrderLevelFacet::PortMode(PortOrderMode::Wave);

    let unord = OrderLevelFacet::Unordered;
    for (a, b, exp) in [
        (&asc, &asc, &asc),
        (&triv, &desc, &desc),
        (&named, &named, &named),
        (&wave, &wave, &wave),
        (&unord, &unord, &unord),
    ] {
        assert_eq!(check_order_join(a, b, span).ok().as_ref(), Some(exp));
    }
    for (a, b) in [(&asc, &desc), (&asc, &unord)] {
        assert_eq!(
            check_order_join(a, b, span).err().ok_or("c")?.code,
            E_ORDER_JOIN_CONFLICT
        );
    }
    assert_eq!(
        check_order_without(&asc, &asc, false, span).ok(),
        Some(unord.clone())
    );
    for (cur, req, on_ty) in [
        (&asc, &desc, false),
        (&asc, &asc, true),
        (&unord, &asc, false),
    ] {
        assert_eq!(
            check_order_without(cur, req, on_ty, span)
                .err()
                .ok_or("w")?
                .code,
            E_ORDER_INVALID_WITHOUT
        );
    }

    assert_eq!(
        OrderLevelFacet::PortMode(PortOrderMode::Keypath).canonical_label(),
        "#keypath"
    );
    assert_eq!(
        OrderLevelFacet::PortMode(PortOrderMode::Arrival).canonical_label(),
        "#arrival"
    );
    assert_eq!(triv.canonical_label(), "#trivial");
    assert_eq!(
        asc.preserve_reverse().canonical_label(),
        desc.canonical_label()
    );
    assert_eq!(named.preserve_reverse(), unord);
    assert_eq!(wave.preserve_reverse(), wave);
    assert_eq!(asc.preserve_subsequence(), asc);
    assert_eq!(wave.preserve_subsequence(), wave);
    assert_eq!(named.preserve_map(Monotonicity::StrictIncreasing), named);
    assert_eq!(named.preserve_map(Monotonicity::StrictDecreasing), unord);
    assert_eq!(wave.preserve_map(Monotonicity::NonMonotone), wave);
    assert_eq!(asc.join_branch(&desc), unord);
    assert_eq!(asc.join_branch(&asc), asc);
    assert_eq!(triv.join_branch(&asc), asc);
    assert_eq!(named.join_branch(&named), named);
    assert_eq!(wave.join_branch(&wave), wave);

    // End-to-end AST checking: preservation, dead-branch exclusion, == invariance, join conflict.
    let src = r#"
Seq.keep_m() -> [int] with order(#asc) = self;
keep_order(xs: [int] with order(#asc)) -> [int] = xs.where(x -> x > 0).take(5);
flip_order(xs: [int] with order(#asc)) -> [int] = xs.reverse();
dead_order_branch(xs: [int] with order(#asc)) -> [int] =
    if false { xs with order(#desc) } else { xs };
eq_ignores_order(a: [int] with order(#asc), b: [int] with order(#desc)) -> bool = a == b;
join_same(a: [int] with order(#asc), b: [int] with order(#asc)) -> [int] = a.join(b);
join_conflict(a: [int] with order(#asc), b: [int] with order(#desc)) -> [int] = join(a, b);
dead_join_conflict(a: [int] with order(#asc), b: [int] with order(#desc)) -> [int] =
    if false { join(a, b) } else { a };
order_forms(xs: [int] with order(#strictAsc), ys: [int] with order(#strictDesc), k: int) -> [int] {
    local p1 = xs with order(#keypath);
    local p2 = xs with order(#wave);
    local p3 = xs with order(#arrival);
    local p4 = xs with order(#unordered);
    local p5 = xs with order("lex");
    local s1 = xs.sort();
    local s2 = ys.map(x -> x + 1);
    local r1 = 0..<10;
    local one = [1];
    local um = xs.keep_m();
    local mj = match k { 1 -> xs, _ -> xs };
    (mj else #err -> xs)
}
"#;
    let bundle = check_src(src);
    let table: OrderCapTable = analyze_unit_order_cap(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        Some(&bundle.typed),
        &bundle.typed.effects,
        &bundle.interner,
    );
    let t_untyped = analyze_unit_order_cap(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        None,
        &bundle.typed.effects,
        &bundle.interner,
    );
    assert!(table.has_errors() && t_untyped.has_errors());
    for (fname, expected) in [
        ("keep_order", &asc),
        ("flip_order", &desc),
        ("dead_order_branch", &asc),
        ("join_same", &asc),
        ("dead_join_conflict", &asc),
    ] {
        let d = def_by_name(&bundle, fname)?;
        assert_eq!(
            table.def_order_facet(d).canonical_label(),
            expected.canonical_label()
        );
    }
    assert_eq!(diag_codes(&table.diags), vec![E_ORDER_JOIN_CONFLICT]);
    let eq_body = fn_body(&bundle, "eq_ignores_order")?;
    assert!(table.expr_order_facet(eq_body).is_unordered());
    assert!(table.expr_summary(eq_body).is_nonblocking());
    Ok(())
}

#[test]
fn nonblocking_transitive_release_dead_branch_strict_and_port_policy() -> TestRes {
    let src = r#"
@foreign raw_ffi: (int) -> int;
@foreign @nonblocking fast_ffi: (int) -> int;
@foreign @stateless stateless_ffi: (int) -> int;
blocking_cleanup(x: int) -> int { print(x); x }
blocking_helper(x: int) -> int = readFile("data.txt") + x;
nb_port = 0 with outStream() with nonblocking() with overflow(#full);
@nonblocking nb_pure(x: int) -> int = x + 1;
@stateless st_pure(x: int) -> int = nb_pure(x);
@nonblocking nb_dead_branch(x: int) -> int = if false { blocking_helper(x) } else { x + 2 };
@nonblocking nb_nonblocking_port(x: int) { nb_port <- x; }
@nonblocking nb_calls_assumed(x: int) -> int = fast_ffi(x) + stateless_ffi(x);
@nonblocking nb_calls_blocking_transitive(x: int) -> int = blocking_helper(x);
@nonblocking nb_calls_unannotated_ffi(x: int) -> int = raw_ffi(x);
@nonblocking nb_blocking_release(x: int) -> int = x with release(blocking_cleanup);
"#;
    let bundle = check_src(src);

    // 1. Default mode: assumed FFI `@nonblocking` is allowed; blocking violations fail.
    let t_default = run_oc(&bundle, &OrderCapConfig::default());
    for ok_fn in [
        "nb_pure",
        "st_pure",
        "nb_dead_branch",
        "nb_nonblocking_port",
    ] {
        let d = def_by_name(&bundle, ok_fn)?;
        assert!(
            !t_default.def_is_blocking(d),
            "`{ok_fn}` must be nonblocking"
        );
        assert_eq!(
            t_default.def_nonblocking_status(d),
            &NonblockingStatus::Nonblocking
        );
    }
    let d_assumed = def_by_name(&bundle, "nb_calls_assumed")?;
    assert!(
        t_default.def_nonblocking_status(d_assumed).is_assumed()
            && !t_default.def_is_blocking(d_assumed)
    );

    let violated_fns: Vec<&str> = t_default
        .nonblocking_violations
        .iter()
        .map(|v| v.fn_name.as_str())
        .collect();
    for bad in [
        "nb_calls_blocking_transitive",
        "nb_calls_unannotated_ffi",
        "nb_blocking_release",
    ] {
        assert!(violated_fns.contains(&bad));
    }
    assert!(
        !violated_fns.contains(&"nb_calls_assumed") && !violated_fns.contains(&"nb_dead_branch")
    );
    assert!(t_default.nonblocking_violations.iter().any(|v| {
        v.fn_name == "nb_calls_blocking_transitive"
            && v.call_chain == vec!["nb_calls_blocking_transitive", "blocking_helper"]
    }));
    assert!(
        diag_codes(&t_default.diags)
            .iter()
            .all(|&c| c == E_NONBLOCKING_VIOLATION)
    );

    // 2. Strict mode: `nb_calls_assumed` now fails with `E_NONBLOCKING_ASSUMED_STRICT`!
    let strict_cfg = OrderCapConfig {
        capability_policy: CapabilityPolicy::collect_only(),
        strict_nonblocking: true,
    };
    let t_strict = run_oc(&bundle, &strict_cfg);
    assert!(diag_codes(&t_strict.diags).contains(&E_NONBLOCKING_ASSUMED_STRICT));

    // 3. Direct port descriptor nonblocking policy check (`crate::ports`).
    let mut int = Interner::new();
    let sym = int.intern("q");
    let bad_port = PortSpec {
        name: sym,
        direction: PortDirection::OutStream,
        kind: PortKind::Output,
        commit_strength: PortCommitStrength::Raw,
        commutes: Commutes::Keypath,
        overflow: Some(PortOverflowPolicy::Block),
        bound: Some(8),
        has_coalesce: false,
        has_timeout: false,
        nonblocking: true,
        failure_action: PortFailureAction::Bubble,
        is_log: false,
        span: Span::synthetic(),
    };
    assert!(!check_nonblocking_port_policy(&bad_port, true, &int).is_empty());
    let mut good_port = bad_port;
    good_port.overflow = Some(PortOverflowPolicy::Full);
    assert!(check_nonblocking_port_policy(&good_port, true, &int).is_empty());

    let sp = Span::synthetic();
    let s_nb = NonblockingStatus::Nonblocking;
    let s_as = NonblockingStatus::AssumedNonblocking {
        foreign_name: "f".into(),
        span: sp,
    };
    let s_bl = NonblockingStatus::Blocking {
        reason: BlockingReason::BlockingCallee("h".into()),
        span: sp,
    };
    let s_rl = NonblockingStatus::Blocking {
        reason: BlockingReason::BlockingReleaseHandler("r".into()),
        span: sp,
    };
    assert_eq!(s_nb.join(&s_nb), s_nb);
    assert_eq!(s_nb.join(&s_as), s_as);
    assert_eq!(s_as.join(&s_nb), s_as);
    assert_eq!(s_as.join(&s_bl), s_bl);
    assert_eq!(s_bl.join(&s_as), s_bl);
    assert!(
        BlockingReason::BlockingCallee("h".into())
            .describe()
            .contains('h')
    );
    assert!(
        BlockingReason::BlockingReleaseHandler("r".into())
            .describe()
            .contains('r')
    );
    let mut tmp = OrderCapSummary::empty();
    assert!(tmp.is_nonblocking());
    for st in [s_bl, s_rl] {
        tmp.nonblocking = st;
        assert_ne!(
            zed_check::order_facet::compute_order_cap_digest(&tmp),
            zed_hash::Digest::ZERO
        );
    }
    Ok(())
}

#[test]
fn capability_flow_manifest_grants_structural_params_dead_branches_and_main_rules() -> TestRes {
    let manifest_src = r#"
grants = "vendor.net: port(Clock), port(Files);";
"#;
    let manifest =
        parse_manifest(FileId(1), manifest_src).map_err(|e| format!("manifest parse: {e:?}"))?;
    let unit_path = vec!["vendor".to_owned(), "net".to_owned()];
    let policy = CapabilityPolicy::from_manifest(&manifest, &unit_path);
    assert!(policy.allows(&Capability::Port("Clock".to_owned())));
    assert!(!policy.allows(&Capability::Port("Socket".to_owned())));

    let src = r#"
@foreign("sqlite") sqlite_open: (int) -> int;
@store("pg") @grants("port(Random)") store_rand() -> int = randomBytes(8) + getEnv("K");
extra_caps() -> int {
    local _a = fs::dir;
    local _b = 1 with store("pg") with capability("port(Random)");
    fs::files <- "x";
    0
}
read_clock() -> int = now();
read_files() -> int = main::files;
open_sock() -> int = connect("127.0.0.1:80");
spawn_proc() -> int = spawn(["/bin/true"]);
use_sqlite() -> int = sqlite_open(1);
structural_stdio(m: MainArgs) { local x = m.stdin; m.stdout <- x; }
dead_caps(x: int) -> int {
    if false {
        local _s = open_sock(); local _p = spawn_proc(); local _db = use_sqlite(); local _m = main(); x
    } else {
        read_clock() + read_files()
    }
}
live_denied_caller() -> int = open_sock();
bad_main_call() -> int = main();
bad_main_val() -> int { local g = main; 0 }
legal_main_args() -> int = main::args;
"#;
    let mut bundle = check_src(src);
    let cfg = OrderCapConfig {
        capability_policy: policy,
        strict_nonblocking: false,
    };
    let table = run_oc(&bundle, &cfg);

    let cap_clock = Capability::Port("Clock".to_owned());
    let cap_files = Capability::Port("Files".to_owned());
    let cap_sock = Capability::Port("Socket".to_owned());
    let cap_proc = Capability::Port("Process".to_owned());
    let cap_sqlite = Capability::Foreign("sqlite".to_owned());
    let cap_main_args = Capability::Port("MainArgs".to_owned());

    let d_struct = def_by_name(&bundle, "structural_stdio")?;
    let s_cap = table.def_capability_summary(d_struct);
    assert!(s_cap.is_empty() && !s_cap.passed_port_params.is_empty());

    let d_dead = def_by_name(&bundle, "dead_caps")?;
    assert!(
        table.def_has_capability(d_dead, &cap_clock)
            && table.def_has_capability(d_dead, &cap_files)
    );
    for excluded in [&cap_sock, &cap_proc, &cap_sqlite] {
        assert!(!table.def_has_capability(d_dead, excluded));
    }
    assert_eq!(table.def_summary(d_dead).effects, ExternalEffects::READS);
    assert_ne!(table.def_digest(d_dead), zed_hash::Digest::ZERO);

    let denied: Vec<(&str, &Capability)> = table
        .capability_violations
        .iter()
        .map(|v| (v.decl_name.as_str(), &v.capability))
        .collect();
    for pair in [
        ("live_denied_caller", &cap_sock),
        ("spawn_proc", &cap_proc),
        ("use_sqlite", &cap_sqlite),
    ] {
        assert!(denied.contains(&pair));
    }
    assert!(
        !denied
            .iter()
            .any(|(n, _)| *n == "dead_caps" || *n == "structural_stdio")
    );
    let sock_v = table
        .capability_violations
        .iter()
        .find(|v| v.decl_name == "live_denied_caller")
        .ok_or("no sock_v")?;
    assert_eq!(sock_v.call_chain, vec!["live_denied_caller", "open_sock"]);
    assert!(sock_v.suggested_grant_line.contains("port(Socket)"));

    assert!(table.def_has_capability(def_by_name(&bundle, "legal_main_args")?, &cap_main_args));
    assert_eq!(
        diag_codes(&table.diags)
            .into_iter()
            .filter(|&c| c == E_CAPABILITY_MAIN_VALUE)
            .count(),
        2
    );
    assert!(diag_codes(&table.diags).contains(&E_CAPABILITY_DENIED));

    let mut effects = bundle.typed.effects.clone();
    publish_capability_summaries_into_effects(&table, &mut effects, &mut bundle.interner);
    let sym_clock = bundle.interner.intern("port(Clock)");
    assert!(
        effects
            .def_fact_summary(d_dead)
            .has_capability_grant(sym_clock)
    );

    let allow_only = CapabilityPolicy::allow_only("app.mod", [cap_clock.clone()]);
    assert!(allow_only.allows(&cap_clock) && !allow_only.allows(&cap_sock));
    assert!(allow_only.suggest_grant_line(&cap_sock).contains("app.mod"));
    assert!(
        CapabilityPolicy::collect_only()
            .suggest_grant_line(&cap_sock)
            .contains("app:")
    );
    assert!(table.def_has_capability(
        def_by_name(&bundle, "store_rand")?,
        &Capability::Store("pg".into())
    ));
    assert!(table.def_has_capability(def_by_name(&bundle, "extra_caps")?, &cap_files));

    let body = fn_body(&bundle, "live_denied_caller")?;
    let call_eid = find_expr(&bundle.parsed.arena, body, |e| {
        matches!(e, Expr::Call { .. })
    })
    .ok_or("call")?;
    assert!(table.expr_capability_summary(call_eid).is_empty());
    assert!(table.lambda_summary(call_eid).order.is_unordered());
    Ok(())
}
