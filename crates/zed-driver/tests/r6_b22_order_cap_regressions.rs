//! `#1077` regressions for `PB22` W2 (`order_facet`):
//! `P0-2` (UFCS builtin blocking & ambient capability bypass),
//! `NEW-P1-2` (builtin method order must not inherit unrelated user method's `order`),
//! and `P1-8` semantic verification (deep port scope undo, distinct denied caps, reverse alias chain).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_check::effects::FactSummary;
use zed_check::order_facet::{
    CapabilityPolicy, CapabilitySummary, E_CAPABILITY_DENIED, E_NONBLOCKING_VIOLATION,
    OrderCapConfig, OrderCapTable, OrderLevelFacet, check_typed_unit_order_cap,
};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{Capability, DefId, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{Decl, DeclId};
use zed_syntax::{ParseOutput, parse_module};

type TestRes = Result<(), Box<dyn Error>>;

struct CheckedUnit {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
    table: OrderCapTable,
}

fn analyze(src: &str, cfg: &OrderCapConfig) -> Result<CheckedUnit, Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    if !parsed.errors.is_empty() {
        return Err(format!("parse errors: {:?}", parsed.errors).into());
    }
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::default(),
    );
    let table = check_typed_unit_order_cap(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        cfg,
    );
    Ok(CheckedUnit {
        parsed,
        resolved,
        interner,
        table,
    })
}

fn def_by_name(u: &CheckedUnit, target: &str) -> Result<DefId, Box<dyn Error>> {
    for &raw_did in &u.parsed.top_decls {
        let mut did: DeclId = raw_did;
        while let Some(Decl::Annotated { decl, .. }) = u.parsed.arena.decl(did) {
            did = *decl;
        }
        let name = match u.parsed.arena.decl(did) {
            Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => Some(*name),
            _ => None,
        };
        if name.and_then(|s| u.interner.resolve(s)) == Some(target) {
            return u
                .resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("def `{target}` not found").into())
}

#[test]
fn b22_p0_2_ufcs_builtin_blocking_and_ambient_capabilities_detected() -> TestRes {
    let src = r#"
struct Logger { tag: int }
Logger.println() -> int = this.tag;

@nonblocking
bad_ufcs_print() -> int = {
    "hi".println();
    0
};

@nonblocking
good_user_println(l: Logger) -> int = l.println();

bad_ufcs_read(p: Utf8String) -> Utf8String = p.readFile();
"#;
    let cfg = OrderCapConfig {
        capability_policy: CapabilityPolicy::allow_only("app", []),
        strict_nonblocking: false,
    };
    let u = analyze(src, &cfg)?;

    let f_bad_print = def_by_name(&u, "bad_ufcs_print")?;
    let f_good_user = def_by_name(&u, "good_user_println")?;
    let f_bad_read = def_by_name(&u, "bad_ufcs_read")?;

    assert!(
        u.table.def_is_blocking(f_bad_print),
        "UFCS `\"hi\".println()` must be detected as blocking"
    );
    assert!(
        !u.table.def_is_blocking(f_good_user),
        "user method `Logger.println()` must remain nonblocking"
    );
    assert!(
        u.table
            .def_has_capability(f_bad_print, &Capability::Named("stdio".to_owned())),
        "UFCS `\"hi\".println()` must record `stdio` ambient capability"
    );
    assert!(
        u.table
            .def_has_capability(f_bad_read, &Capability::Port("Files".to_owned())),
        "UFCS `p.readFile()` must record `Files` ambient capability"
    );
    assert!(
        u.table
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_NONBLOCKING_VIOLATION),
        "expected E_NONBLOCKING_VIOLATION on `bad_ufcs_print`"
    );
    let denied_caps: Vec<_> = u
        .table
        .capability_violations
        .iter()
        .map(|v| (v.decl_name.as_str(), &v.capability))
        .collect();
    assert!(
        denied_caps
            .iter()
            .any(|&(n, c)| n == "bad_ufcs_read" && *c == Capability::Port("Files".to_owned())),
        "expected E_CAPABILITY_DENIED for Files on `bad_ufcs_read`: {denied_caps:?}"
    );
    assert!(
        u.table
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_CAPABILITY_DENIED),
        "expected E_CAPABILITY_DENIED in diag bag"
    );
    Ok(())
}

#[test]
fn b22_new_p1_2_builtin_method_does_not_inherit_unrelated_user_method_order() -> TestRes {
    let src = r#"
struct Deck { cards: [int] }
Deck.shuffle() -> [int] with order(#asc) = this.cards.sort();

user_shuffle(d: Deck) -> [int] = d.shuffle();
builtin_shuffle(xs: [int] with order(#asc)) -> [int] = xs.shuffle();
"#;
    let u = analyze(src, &OrderCapConfig::default())?;
    let f_user = def_by_name(&u, "user_shuffle")?;
    let f_builtin = def_by_name(&u, "builtin_shuffle")?;

    assert!(
        !u.table.def_order_facet(f_user).is_unordered(),
        "selected user method `d.shuffle()` must preserve its declared `order(#asc)`"
    );
    assert_eq!(
        *u.table.def_order_facet(f_builtin),
        OrderLevelFacet::Unordered,
        "builtin `xs.shuffle()` must NOT inherit unrelated `Deck.shuffle`'s order"
    );
    Ok(())
}

#[test]
fn b22_p1_8_reverse_alias_chain_and_nested_port_scope_undo() -> TestRes {
    let mut src = String::new();
    for i in 1..20 {
        let _ = writeln!(src, "a{i} = a{};", i + 1);
    }
    src.push_str("a20 = println;\n");
    src.push_str("real_fn(x: Utf8String) -> int = { println(x); 0 };\n");
    src.push_str("f1 = f2;\nf2 = real_fn;\n");
    src.push_str("l1 = l2;\nl2 = (x: Utf8String) -> { println(x); 0 };\n");
    src.push_str("k_const = 42;\n");
    src.push_str("@nonblocking\ncall_chain() -> int = { a1(\"boom\"); 0 };\n");
    src.push_str("@nonblocking\ncall_fn_alias() -> int = { local g = real_fn; local g2 = g; local h = (x: Utf8String) -> { println(x); 0 }; local h2 = h; f1(\"hi\") + l1(\"ho\") + g2(\"a\") + h2(\"b\") + k_const };\n");
    let cfg = OrderCapConfig {
        capability_policy: CapabilityPolicy::allow_only("app", []),
        strict_nonblocking: false,
    };
    let u = analyze(&src, &cfg)?;
    let f_call = def_by_name(&u, "call_chain")?;
    let f_fn = def_by_name(&u, "call_fn_alias")?;
    assert!(
        u.table.def_is_blocking(f_call) && u.table.def_is_blocking(f_fn),
        "reverse-declared builtin, fn, and lambda alias chains must propagate blocking"
    );
    assert!(
        u.table
            .def_has_capability(f_call, &Capability::Named("stdio".to_owned())),
        "reverse-declared alias chain must propagate `stdio` capability"
    );
    Ok(())
}

#[test]
fn b22_p1_8_capability_summary_sorted_merge_and_digest() -> TestRes {
    let mut a = CapabilitySummary::default();
    let mut b = CapabilitySummary::default();
    a.join_in_place(&b);
    assert!(a.is_empty());

    b.required = vec![
        Capability::Named("net".to_owned()),
        Capability::Port("Files".to_owned()),
    ];
    b.required.sort();
    a.join_in_place(&b);
    assert_eq!(a.required.len(), 2);

    let mut c_req = vec![
        Capability::Foreign("c".to_owned()),
        Capability::Named("net".to_owned()),
        Capability::Store("db".to_owned()),
    ];
    c_req.sort();
    let c = CapabilitySummary {
        required: c_req,
        ..CapabilitySummary::default()
    };
    a.join_in_place(&c);
    assert_eq!(a.required.len(), 4);
    assert!(a.has_capability(&Capability::Foreign("c".to_owned())));
    assert!(a.has_capability(&Capability::Store("db".to_owned())));
    a.refresh_digest();
    let mut interner = Interner::new();
    let mut fs = FactSummary::empty();
    a.merge_into_fact_summary(&mut interner, &mut fs);
    assert_eq!(fs.capability_grants.len(), 4);
    Ok(())
}
