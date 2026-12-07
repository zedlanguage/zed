//! Breadth tests for `R6-01b/taint-facet` (`zed_check::taint`) and
//! `R6-01b/order-cap` (`zed_check::order_facet`) covering the remaining surface
//! forms and two soundness fixes:
//! - interprocedural clean-sink demands on parameters (`fwd(y) = sqlQuery(y)`
//!   called with `#untrusted` data, including overloads, methods, named HOF
//!   callbacks, nested declarations, recursive capturing closures, and `>= 64`
//!   parameter slots);
//! - `..rest` list-pattern binders mirroring resolver binder spans in both the
//!   taint and order analyses;
//! - nested/annotated block declarations, top-level pushes and indexed
//!   definitions, parameter defaults, typed local binds, alias-of-alias chains,
//!   label-overflow fallbacks, non-strict secret configuration, and canonical
//!   order labels.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_check::order::{OrderKeyId, OrderRelation, SeqOrderFact};
use zed_check::order_facet::{
    CapabilityPolicy, E_ORDER_JOIN_CONFLICT, OrderCapConfig, OrderLevelFacet, PortOrderMode,
    check_order_without, check_typed_unit_order_cap,
};
use zed_check::taint::{
    E_TAINT_INVALID_FACET, E_TAINT_PARAM_VIOLATION, TaintConfig, TaintLabelId, TaintLattice,
    TaintTable, TaintViolationKind, analyze_unit_taint_with_config, check_typed_unit_taint,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_resolve::{Capability, DefId};
use zed_span::{FileId, Span};
use zed_syntax::ast::{BindTarget, Decl};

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
            Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => Some(*name),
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

/// Returns the name of the top-level declaration whose source line precedes `offset`.
fn enclosing_decl(src: &str, offset: u32) -> String {
    let end = usize::try_from(offset).unwrap_or(usize::MAX).min(src.len());
    let mut name = String::new();
    for line in src[..end].lines() {
        let starts_decl = line
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        if starts_decl {
            let raw: String = line
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                .collect();
            name = raw.rsplit('.').next().unwrap_or_default().to_owned();
        }
    }
    name
}

/// Collects `(kind, enclosing-or-callee name)` pairs for every violation.
fn violation_pairs(table: &TaintTable, src: &str) -> Vec<(&'static str, String)> {
    let mut out = Vec::new();
    for v in &table.violations {
        match &v.kind {
            TaintViolationKind::Param { callee_name, .. } => {
                out.push(("param", callee_name.clone()));
            }
            TaintViolationKind::Sink { .. } => {
                out.push(("sink", enclosing_decl(src, v.span.start.0)));
            }
            TaintViolationKind::Return { fn_name } => out.push(("return", fn_name.clone())),
            TaintViolationKind::NonRemovableWithout => out.push(("without", String::new())),
            TaintViolationKind::InvalidFacet => out.push(("invalid_facet", String::new())),
        }
    }
    out
}

fn run_taint(bundle: &CheckedBundle, cfg: &TaintConfig, typed_calls: bool) -> TaintTable {
    analyze_unit_taint_with_config(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        typed_calls.then_some(&bundle.typed.selected_calls),
        &bundle.typed.effects,
        &bundle.interner,
        cfg,
    )
}

const TAINT_FORMS_SRC: &str = r#"
nested_decl(u: Utf8String with taint(#untrusted)) -> Utf8String {
    inner(y: Utf8String) -> Utf8String = sqlQuery(y);
    @doc("local") local v = u;
    @doc("plain") w = v;
    inner(w)
}
nested_no_tail(u: Utf8String with taint(#untrusted)) {
    @doc("plain") w = u;
}
def_param(x: int = 3) -> int = x;
lam_default() -> int {
    local f = (y: int = 2) -> y + 1;
    f(4)
}
typed_local() -> Utf8String {
    local t: Utf8String with taint(#untrusted) = "seed";
    sqlQuery(t)
}
@sanitizer
declassify(x: int with taint(#secret)) -> int with taint(#clean) = x;
cs_expr(s: int with taint(#secret)) -> int {
    @cryptosafe declassify(s)
}
@cryptosafe
cs_prelude(s: Utf8String with taint(#secret)) -> Utf8String = sanitize(s);
@cryptosafe
cs_hof(xs: [Utf8String] with taint(#secret)) -> [Utf8String] = xs.map(sanitize);
@cryptosafe
cs_user(s: int with taint(#secret)) -> int = declassify(s);
ov(x: int) -> int = x;
ov(x: Utf8String) -> Utf8String = sqlQuery(x);
call_ov(u: Utf8String with taint(#untrusted)) -> Utf8String = ov(u);
Utf8String.leak() -> Utf8String = sqlQuery(this);
call_leak(u: Utf8String with taint(#untrusted)) -> Utf8String = u.leak();
for_no_guard(xs: [int] with taint(#untrusted)) -> [int] = for x in xs { x + 1 };
pat_fields(r: { a: int, b: int } with taint(#untrusted)) -> int = match r {
    { a: p, b: } -> p + b,
};
atom_fields(v: int with taint(#untrusted)) -> int = match v {
    #ok(n, extra: e, more:) -> n + e + more,
    _ -> 0,
};
list_forms(xs: [Utf8String] with taint(#untrusted)) -> Utf8String = match xs {
    [h, t] -> h ++ t,
    [h, ..rest] -> sqlQuery(rest[0]),
    _ -> "",
};
@taint(#ext)
@taint(#ext2, 1)
@taint()
@secret
@secret
multi_ann() -> int = 7;
multi_facets(p: int with taint(#a) with taint(#b) with taint(1) with secret() with secret()) -> int = p;
other_facets(p: [int] with order(#asc), q: int \ #bad, m: Map(Utf8String, int with taint(#c))) -> int = q;
expr_facets(p: int) -> int = (p with taint(1)) with order(#asc);
facet_reads() -> Utf8String = sqlQuery(main::stdin);
nested_caps(u: Utf8String with taint(#untrusted), w: Utf8String) -> Utf8String {
    local g = () -> {
        local h = () -> u ++ w;
        h()
    };
    sqlQuery(g())
}
else_live(v: int, w: int, u: Utf8String with taint(#untrusted)) -> Utf8String {
    local r = (v / w) else #divByZero -> 0;
    local a, b = (u, r);
    a
}
fs::files[readFile("key")] <- sqlQuery(readFile("value"));
sq[i in 0..<4] = i * i;
fwd_sink(y: Utf8String) -> Utf8String = sqlQuery(y);
call_fwd(u: Utf8String with taint(#untrusted)) -> Utf8String = fwd_sink(u);
fwd2(a: int, y: Utf8String) -> Utf8String = sqlQuery(y);
call_fwd2(u: Utf8String with taint(#untrusted)) -> Utf8String = fwd2(1, u);
call_fwd2_clean() -> Utf8String = fwd2(1, "ok");
transitive(z: Utf8String) -> Utf8String = fwd_sink(z);
call_transitive(u: Utf8String with taint(#untrusted)) -> Utf8String = transitive(u);
hof_named(xs: [Utf8String] with taint(#untrusted)) -> [Utf8String] = xs.map(fwd_sink);
rec_cap(n: int, y: Utf8String) -> Utf8String =
    if n <= 0 { local g = () -> sqlQuery(y); g() } else { rec_cap(n - 1, y) };
call_rec_cap(u: Utf8String with taint(#untrusted)) -> Utf8String = rec_cap(3, u);
rec_lam(n: int, y: Utf8String) -> Utf8String {
    local g = () -> if n <= 0 { sqlQuery(y) } else { rec_lam(n - 1, y) };
    g()
}
call_rec_lam(u: Utf8String with taint(#untrusted)) -> Utf8String = rec_lam(3, u);
cap2(y: Utf8String) -> Utf8String {
    local g = () -> {
        local x = y;
        local h = () -> sqlQuery(x);
        h()
    };
    g()
}
call_cap2(u: Utf8String with taint(#untrusted)) -> Utf8String = cap2(u);
@sanitizer
clean_rec(n: int, s: Utf8String) -> Utf8String with taint(#clean) =
    if n <= 0 { s } else { clean_rec(n - 1, s) };
hof_cap(y: Utf8String) -> [Utf8String] {
    local g = (a: Utf8String) -> a ++ y;
    local h = () -> ["k"].map(g);
    h()
}
@cryptosafe
cs_infix(s: Utf8String with taint(#secret)) -> Utf8String = s ~sanitize~ "x";
is_bind(v: Utf8String with taint(#untrusted)) -> Utf8String = match v {
    (n is Utf8String) -> sqlQuery(n),
    _ -> "",
};
"#;

#[test]
fn taint_param_sink_demands_rest_binders_block_decls_and_surface_forms() -> TestRes {
    let bundle = check_src(TAINT_FORMS_SRC);
    let table = check_typed_unit_taint(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
    );
    let pairs = violation_pairs(&table, TAINT_FORMS_SRC);
    for (kind, name) in [
        ("param", "inner"),
        ("param", "ov"),
        ("param", "leak"),
        ("param", "fwd_sink"),
        ("param", "fwd2"),
        ("param", "transitive"),
        ("param", "rec_cap"),
        ("param", "rec_lam"),
        ("param", "cap2"),
        ("sink", "is_bind"),
        ("sink", "typed_local"),
        ("sink", "list_forms"),
        ("sink", "facet_reads"),
        ("sink", "nested_caps"),
        ("sink", "fs"),
    ] {
        assert!(
            pairs.contains(&(kind, name.to_owned())),
            "missing {kind} violation for `{name}`: {pairs:?}"
        );
    }
    // Named HOF callbacks with demanding parameters report at the callback argument.
    let hof_hits = pairs
        .iter()
        .filter(|(k, n)| *k == "param" && n == "fwd_sink")
        .count();
    assert_eq!(hof_hits, 2, "{pairs:?}");
    // Clean callers and non-demanding slots never report.
    for clean in ["call_fwd2_clean", "def_param", "lam_default", "else_live"] {
        assert!(!pairs.iter().any(|(_, n)| n == clean), "{clean}: {pairs:?}");
    }
    for name in ["fwd_sink", "fwd2", "transitive", "rec_cap", "rec_lam"] {
        let sum = table.def_summary(def_by_name(&bundle, name)?);
        assert_ne!(sum.param_sink_mask, 0, "`{name}` must demand clean args");
    }
    assert_eq!(
        table
            .def_summary(def_by_name(&bundle, "fwd2")?)
            .param_sink_mask,
        0b10
    );
    assert_eq!(
        table
            .def_summary(def_by_name(&bundle, "def_param")?)
            .param_sink_mask,
        0
    );
    assert!(
        table
            .violations
            .iter()
            .filter(|v| matches!(v.kind, TaintViolationKind::Param { .. }))
            .all(|v| v.diag.code.as_str() == E_TAINT_PARAM_VIOLATION)
    );
    assert!(table.def_has_label(def_by_name(&bundle, "multi_ann")?, TaintLabelId(2)));
    assert!(table.def_has_label(def_by_name(&bundle, "else_live")?, TaintLabelId::UNTRUSTED));
    assert!(!table.def_is_clean(def_by_name(&bundle, "for_no_guard")?));

    // Without typed call selection, overloads and methods fall back to candidate sets.
    let untyped = run_taint(&bundle, &TaintConfig::standard(), false);
    let upairs = violation_pairs(&untyped, TAINT_FORMS_SRC);
    for name in ["ov", "leak"] {
        assert!(
            upairs.contains(&("param", name.to_owned())),
            "{name}: {upairs:?}"
        );
    }

    // Non-strict cryptosafe configuration drops secret tracking across sanitizers.
    let lax = TaintConfig {
        strict_cryptosafe_secrets: false,
        ..TaintConfig::standard()
    };
    let lax_table = run_taint(&bundle, &lax, true);
    let strict_table = run_taint(&bundle, &TaintConfig::standard(), true);
    for name in ["cs_prelude", "cs_user", "cs_infix"] {
        let d = def_by_name(&bundle, name)?;
        assert!(lax_table.def_summary(d).secret_taint.is_clean(), "{name}");
        assert!(
            !strict_table.def_summary(d).secret_taint.is_clean(),
            "{name}"
        );
    }
    Ok(())
}

#[test]
fn taint_wide_params_and_full_lattice_fail_closed() -> TestRes {
    // 65 parameters: slot 64 saturates bit 63 so wide callables fail closed without dropping taint.
    let mut params = String::new();
    let mut args = String::new();
    for i in 0..65 {
        let _ = write!(params, "p{i}: Utf8String, ");
        if i == 0 || i == 64 {
            let _ = write!(args, "u, ");
        } else {
            let _ = write!(args, "\"clean\", ");
        }
    }
    let src = format!(
        "wide({params}) -> Utf8String = sqlQuery(p0) ++ sqlQuery(p64);\n\
         call_wide(u: Utf8String with taint(#untrusted)) -> Utf8String = wide({args});\n"
    );
    let bundle = check_src(&src);
    let table = check_typed_unit_taint(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
    );
    assert_eq!(
        table
            .def_summary(def_by_name(&bundle, "wide")?)
            .param_sink_mask,
        1 | (1u64 << 63)
    );
    let pairs = violation_pairs(&table, &src);
    assert_eq!(
        pairs,
        vec![("param", "wide".to_owned()), ("param", "wide".to_owned())]
    );

    // A saturated lattice fails closed to TOP taint and emits `E_TAINT_INVALID_FACET`.
    let mut lat = TaintLattice::standard();
    let mut i = 0usize;
    while lat.register_label(&format!("fill{i}")).is_ok() {
        i += 1;
    }
    let cfg = TaintConfig::standard().with_lattice(lat);
    let src2 = "@secret\nsec_ann() -> int = 1;\n\
                sec_ty(p: int with secret() with taint(#fresh)) -> int = p;\n\
                sec_expr() -> int = (1 with secret()) with taint(#fresh2);\n";
    let b2 = check_src(src2);
    let t2 = run_taint(&b2, &cfg, true);
    for name in ["sec_ann", "sec_ty", "sec_expr"] {
        assert!(
            !t2.def_is_clean(def_by_name(&b2, name)?),
            "{name} must fail closed to TOP taint on saturated lattice"
        );
    }
    assert!(
        t2.diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_TAINT_INVALID_FACET),
        "saturated lattice must emit E_TAINT_INVALID_FACET: {:?}",
        t2.diags.as_slice()
    );
    Ok(())
}

const ORDER_CAP_FORMS_SRC: &str = r#"
blocking_sock(x: int) -> int {
    local _s = connect("evil:80");
    x
}
@nonblocking
alias_chain(x: int) -> int {
    local f = blocking_sock;
    local g = f;
    g(x)
}
@nonblocking
builtin_chain() -> int {
    local c = connect;
    local d = c;
    local _s = d("evil:80");
    1
}
ovb(x: int) -> int = blocking_sock(x);
ovb(x: Utf8String) -> int = 0;
@nonblocking
call_ovb(x: int) -> int = ovb(x);
blk2(a: int, b: int) -> int = blocking_sock(a) + b;
@nonblocking
infix_blk(a: int, b: int) -> int = a ~blk2~ b;
@nonblocking
block_decls(x: int = 1) -> int {
    inner(y: int = 2) -> int = y;
    @doc("a") local p = 0 with outStream() with nonblocking() with overflow(#full);
    @doc("b") q = inner(x);
    @doc("c") p <- q;
    p' <- q;
    local lam = (z: int = 3) -> z;
    lam(q)
}
typed_order(xs: [int] with order(#asc), desc_ys: [int] with order(#desc), k: int) -> [int] {
    local s: [int] with order(#asc) = xs;
    local m = match k { n where n > 0 -> s, _ -> s };
    local e = (m else #err -> s);
    join(e, desc_ys)
}
rest_order(xs: [int] with order(#asc), desc_ys: [int] with order(#desc)) -> [int] =
    match xs {
        [h, ..rest] -> join(rest, desc_ys),
        _ -> xs,
    };
rest_only(xs: [int] with order(#asc), desc_ys: [int] with order(#desc)) -> [int] =
    match xs {
        [..rest] -> join(rest, desc_ys),
    };
is_order(xs: [int] with order(#asc), desc_ys: [int] with order(#desc)) -> [int] =
    match xs {
        (ys is [int]) -> join(ys, desc_ys),
    };
pun_join(xs: [int] with order(#asc), desc_ys: [int] with order(#desc)) -> [int] =
    join(xs:, desc_ys:);
pun_join_same(xs: [int] with order(#asc), ys: [int] with order(#asc)) -> [int] = join(xs:, ys:);
empty_join() -> [int] = join();
top_sorted2 = [3, 1, 2].sort();
pun_top(desc_ys: [int] with order(#desc)) -> [int] = join(top_sorted2:, desc_ys:);
pun_unresolved(desc_ys: [int] with order(#desc)) -> [int] = join(nowhere:, desc_ys:);
unk_method(xs: [int] with order(#asc)) -> [int] = xs.mysteryOp();
@grants("not a capability!!", #alsoBad)
@store(#pg)
@foreign
caps_misc() -> int {
    local _f = fs.files;
    local _r = { files = 1 }.files;
    local _i = main::stdin;
    local _w = 1 with capability("bad cap!!") with store(#atom_backend);
    fs <- "x";
    0
}
connect("top:80");
sq[i in 0..<4] = i * i;
"#;

#[test]
fn order_cap_aliases_overloads_block_decls_rest_binders_and_capability_forms() -> TestRes {
    let bundle = check_src(ORDER_CAP_FORMS_SRC);
    let cfg = OrderCapConfig {
        capability_policy: CapabilityPolicy::allow_only("app.cov", []),
        strict_nonblocking: true,
    };
    let table = check_typed_unit_order_cap(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
        &cfg,
    );
    let nb: Vec<&str> = table
        .nonblocking_violations
        .iter()
        .map(|v| v.fn_name.as_str())
        .collect();
    let mut sorted_nb = nb.clone();
    sorted_nb.sort_unstable();
    assert_eq!(
        sorted_nb,
        vec!["alias_chain", "builtin_chain", "call_ovb", "infix_blk"]
    );
    let caps: Vec<(&str, &Capability)> = table
        .capability_violations
        .iter()
        .map(|v| (v.decl_name.as_str(), &v.capability))
        .collect();
    let sock = Capability::Port("Socket".to_owned());
    let files = Capability::Port("Files".to_owned());
    for expected in [
        ("caps_misc", &Capability::Named("alsoBad".to_owned())),
        ("caps_misc", &Capability::Foreign("c".to_owned())),
        ("caps_misc", &Capability::Store("pg".to_owned())),
        ("caps_misc", &Capability::Store("atom_backend".to_owned())),
        ("caps_misc", &files),
        ("alias_chain", &sock),
        ("builtin_chain", &sock),
        ("call_ovb", &sock),
        ("infix_blk", &sock),
        ("<top>", &sock),
    ] {
        assert!(caps.contains(&expected), "missing {expected:?}: {caps:?}");
    }
    assert!(
        !caps
            .iter()
            .any(|(n, _)| *n == "block_decls" || *n == "typed_order")
    );
    let joins = table
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code.as_str() == E_ORDER_JOIN_CONFLICT)
        .count();
    assert_eq!(
        joins, 6,
        "typed_order, rest_order, rest_only, is_order, pun_join, and pun_top must conflict"
    );
    let asc = OrderLevelFacet::Sequence(SeqOrderFact::Ordered(OrderRelation::stable_asc(
        OrderKeyId::identity(),
    )));
    let same = table.def_summary(def_by_name(&bundle, "pun_join_same")?);
    assert_eq!(same.order, asc);
    for name in ["unk_method", "empty_join"] {
        let sum = table.def_summary(def_by_name(&bundle, name)?);
        assert!(sum.order.is_unordered(), "{name}");
    }
    Ok(())
}

#[test]
fn canonical_order_labels_and_without_argument_forms() -> TestRes {
    let strict = OrderLevelFacet::Sequence(SeqOrderFact::Ordered(OrderRelation::strict_asc(
        OrderKeyId::identity(),
    )));
    assert!(strict.canonical_label().starts_with("#strict_"));
    assert_eq!(
        OrderLevelFacet::PortMode(PortOrderMode::Wave).canonical_label(),
        "#wave"
    );
    assert_eq!(
        OrderLevelFacet::Named("lex".to_owned()).canonical_label(),
        "#lex"
    );
    assert!(check_order_without(&strict, &strict, false, Span::synthetic()).is_ok());
    let src = r#"
empty_ord(xs: [int] with order()) -> [int] = xs;
num_ord(xs: [int] with order(1)) -> [int] = xs with order(2);
"#;
    let bundle = check_src(src);
    let table = check_typed_unit_order_cap(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
        &OrderCapConfig::default(),
    );
    for name in ["empty_ord", "num_ord"] {
        assert!(
            table
                .def_summary(def_by_name(&bundle, name)?)
                .order
                .is_unordered(),
            "{name}"
        );
    }
    Ok(())
}
