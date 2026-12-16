//! Coverage closure tests for `zed-check` Slice B2 (`descent`, `erased`,
//! `order_facet`, and `witness`) closing all 18 files below 95.00% unrounded.

#![forbid(unsafe_code)]

use zed_check::effects::EffectTable;
use zed_check::erased::{
    ErasedInterfacePredicate, ErasedInterfaceSpec, ErasedProviderSpec, build_erased_layout_plan,
    check_erased_interface_conformance, check_unit_erased, filter_runtime_fields,
};
use zed_check::order_facet::{
    CapabilityPolicy, OrderCapConfig, OrderCapTable, analyze_unit_order_cap_with_config,
};
use zed_check::witness::{
    InjectivityCertificate, WitnessContext, check_key_map_expr,
    hash_witness_certificate_with_interner,
};
use zed_check::{CheckConfig, TypedUnit, check_unit_with_config};
use zed_domains::{
    CatalogEntry, EdgeInvertibility, FacetProofGrade, INJECTIVITY_CATALOG_VERSION,
    InjectivityWitness, IntDomain, WitnessDetail,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{Capability, PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeNode};

fn check_src(src: &str) -> TypedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::default(),
    )
}

fn check_order_facet_src(src: &str, policy: CapabilityPolicy) -> OrderCapTable {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let cfg = OrderCapConfig {
        capability_policy: policy,
        ..OrderCapConfig::default()
    };
    let effects = EffectTable::default();
    analyze_unit_order_cap_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        None,
        &effects,
        &interner,
        &cfg,
    )
}

#[test]
fn descent_catalog_fuel_scc_mismatch_and_invalid_fuel() {
    let src = r#"
@fuel(10)
f(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { g(n - 1) };

@fuel(20)
g(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { f(n - 1) };

@fuel(5)
p(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { q(n - 1) };

q(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { p(n - 1) };

@fuel(8)
closure_loop(n: int) -> int | #fuelExhausted = {
    h = fn(k: int) -> int {
        loop {
            initial i = k;
            until i <= 0;
            i' = i - 1;
        }
    };
    h(n)
};

@fuel(8)
local_rec(n: int) -> int | #fuelExhausted = {
    rec(k: int) -> int = if k <= 0 { 0 } else { rec(k - 1) };
    rec(n)
};
"#;
    let out = check_src(src);
    assert!(
        out.diags
            .as_slice()
            .iter()
            .any(|d| d.headline.contains("@fuel")),
        "expected @fuel SCC/invalid diagnostics, got: {:?}",
        out.diags.as_slice()
    );
}

#[test]
fn descent_facts_call_local_puns_and_overloads() {
    let src = r#"
take_rec(r: { g: fn(int) -> int }) -> int = 1;
take_cb(g: fn(int) -> int) -> int = g(1);

@total
outer(x: int) -> int = {
    g(a: int) -> int = a + 1;
    h(b: int) -> int = {
        r = { g };
        take_rec(r) + take_cb(g:)
    };
    h(x)
};
"#;
    let _out = check_src(src);
}

#[test]
fn descent_loops_bound_locals_and_variant_edges() {
    let src = r#"
@total
loop_positive_ratio_and_or(n: int) -> int = {
    @measure(2 * (n - i))
    loop {
        initial i = 0;
        until !(i < n || i < n);
        i' = i + 1;
    }
};

@total
loop_carry_forward_and_if_blocks(n: int, flag: bool) -> int = {
    loop {
        initial i = n with carryForward;
        initial acc = 0 with carryForward;
        until i <= 0;
        if flag {
            tmp = i - 1;
            i' = tmp;
            acc' = acc + 1;
        } else {
            i' = i - 1;
        }
    }
};

@total
loop_match_update_and_const_div(n: int, tag: #a | #b) -> int = {
    loop {
        initial i = n;
        initial c = 0;
        until ({ i }) <= 0;
        c' = 10 div 2;
        i' = match tag {
            #a => i - 1,
            #b => i - 2,
        };
    }
};

@total
loop_sync_path_conflict(n: int, flag: bool) -> int = {
    loop {
        initial i = n;
        initial j = n;
        until i + j <= 0;
        i' = if flag { i - 1 } else { i };
        j' = if flag { j } else { j - 1 };
    }
};

@total
loop_bound_local_forms(xs: [int], n: int) -> int = {
    loop t {
        initial i = n;
        until i <= 0;
        local_bind = i;
        arr[k] = k + 1;
        mapped = for x in xs { x + 1 };
        remapped = xs remap (k, v) => v + 1;
        fb = (xs[0]) else { err => 0 };
        i' = i - 1;
    }
};
"#;
    let _out = check_src(src);
}

#[test]
fn descent_scopes_top_level_and_annotated_non_fn() {
    let src = r#"
@total
top_val = loop {
    initial i = 10;
    until i <= 0;
    i' = i - 1;
};

@measure(10 - i)
top_measured = loop {
    initial i = 0;
    until i >= 10;
    i' = i + 1;
};

@total
top_indexed[k] = k + 1;

@total
fn_with_annotated_local(n: int) -> int = {
    @total
    local_val = loop {
        initial i = n;
        until i <= 0;
        i' = i - 1;
    };
    local_val
};

@total
loop {
    initial i = 5;
    until i <= 0;
    i' = i - 1;
};
"#;
    let _out = check_src(src);
}

#[test]
fn erased_layout_struct_coerce_and_arguments() {
    let mut interner = Interner::new();
    let parsed = parse_module(
        FileId(0),
        r#"
struct Secret {
    pub_val: int,
    @erased proof_tag: int,
    cb: fn(int) -> int,
}

take_erased(x: int, @erased p: int) -> int = x;
take_rec(a: int, r: { pub_val: int }) -> int = a + r.pub_val;
struct Boxed {
    a: int,
    r: { pub_val: int },
}

@erased(missing_field)
struct BadAttr {
    x: int,
}

impure_fn(x: int) -> int = {
    emit x;
    x
};

pure_fn(x: int) -> int = x + 1;

use_all(s: Secret, f: fn(int) -> int) -> int = {
    r1 = (fn(r: { pub_val: int }) -> r.pub_val)(s);
    r2 = take_rec(a: 1, s);
    r3 = Boxed(a: 1, s);
    r4 = take_erased(1, s.proof_tag);
    r5 = take_erased(1, pure_fn(1));
    r1 + r2 + r4 + r5
};

use_pun(impure_fn: fn(int) -> int, f: fn(int) -> int) -> int = {
    a = take_erased(1, impure_fn:);
    b = take_erased(1, f:);
    a + b
};
"#,
        &mut interner,
    );
    let res = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    assert!(!res.refusals.is_empty());

    let s_name = interner.intern("Secret");
    let f_pub = interner.intern("pub_val");
    let f_erased = interner.intern("proof_tag");
    let plan = build_erased_layout_plan(
        s_name,
        &[(f_pub, false, true, 8), (f_erased, true, true, 8)],
        &interner,
    );
    let filtered = filter_runtime_fields(&plan, &[(f_pub, 10u32), (f_erased, 20u32)]);
    assert_eq!(filtered, vec![(f_pub, 10u32)]);

    let inv_sym = interner.intern("inv");
    let iface = ErasedInterfaceSpec {
        name: interner.intern("Iface"),
        runtime_members: vec![],
        erased_predicates: vec![ErasedInterfacePredicate {
            name: inv_sym,
            param_names: vec![interner.intern("x")],
            signature_digest: Digest::from_bytes([1u8; 32]),
            span: Span::synthetic(),
        }],
        law_obligations: vec![],
    };
    let prov = ErasedProviderSpec {
        name: interner.intern("Prov"),
        impl_digest: Digest::from_bytes([0u8; 32]),
        runtime_members: vec![],
        erased_predicate_impls: vec![
            (inv_sym, true, Span::synthetic()),
            (inv_sym, false, Span::synthetic()),
        ],
        proved_laws: vec![],
        span: Span::synthetic(),
    };
    let conf = check_erased_interface_conformance(&iface, &prov, &interner);
    assert!(conf.is_err());
}

#[test]
fn order_facet_capability_allow_only_and_pmu_forbidden_scopes() {
    let src = r#"
read_pmu() -> int = pmu_open();

@pure
pure_calls_pmu() -> int = read_pmu();

@cryptosafe
crypto_calls_pmu() -> int = read_pmu();

fs_reader() -> int = {
    d = fs::dir;
    b = fs::bytes;
    push fs::out = 1;
    0
};
"#;
    let policy = CapabilityPolicy::allow_only("app.zed", [Capability::Port("Files".to_owned())]);
    let res = check_order_facet_src(src, policy);
    assert!(
        res.capability_violations
            .iter()
            .any(|v| v.diag.headline.contains("port(Pmu)")),
        "expected port(Pmu) violation in @pure/@cryptosafe, got: {:?}",
        res.capability_violations
    );
}

#[test]
fn witness_body_verify_cert_domain_and_extract() {
    let src = r#"
@injective
empty_fn() -> int = 1;

@bijective
non_bij(x: int) -> int = 2 * x;

@injective
colliding(x: int) -> int = 0;

@injective
typed_variants(
    a: (int, int),
    b: #ok,
    c: rat,
    d: bool,
    e: Utf8String,
    f: Never,
    g,
) -> (int, int) = a;
"#;
    let _res = check_order_facet_src(src, CapabilityPolicy::collect_only());

    let mut interner = Interner::new();
    let tag_sym = interner.intern("tagA");
    let field_sym = interner.intern("idField");
    let big = Int::from(1_000_000_000_000_000_000i64).mul(&Int::from(1_000_000_000_000_000_000i64));
    let sub_tagged = InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::Identity,
        invertibility: EdgeInvertibility::Injective,
        requires_collision_atom: false,
        sub_witnesses: vec![],
        detail: WitnessDetail::Tagged { tag_id: tag_sym.0 },
    };
    let sub_unique = InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::VerifiedFacet,
        invertibility: EdgeInvertibility::Injective,
        requires_collision_atom: false,
        sub_witnesses: vec![],
        detail: WitnessDetail::UniqueField {
            field_id: field_sym.0,
            grade: FacetProofGrade::Proved,
            transactional: false,
        },
    };
    let sub_affine = InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::StrictMonotone,
        invertibility: EdgeInvertibility::Bijective,
        requires_collision_atom: false,
        sub_witnesses: vec![],
        detail: WitnessDetail::MonotoneIntAffine {
            slope: big,
            offset: Int::from(1i64),
        },
    };
    let root_w = InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::ComponentProduct,
        invertibility: EdgeInvertibility::Injective,
        requires_collision_atom: false,
        sub_witnesses: vec![sub_tagged, sub_unique, sub_affine],
        detail: WitnessDetail::ComponentProduct { groups: 3 },
    };
    let cert = InjectivityCertificate::from_witness_with_interner(root_w.clone(), &interner);
    assert!(cert.verify_digest());
    assert!(cert.verify_digest_with_interner(&interner));
    let h = hash_witness_certificate_with_interner(&root_w, &interner);
    assert_eq!(h, cert.digest);

    let parsed = parse_module(
        FileId(0),
        r#"
f(p: (int, int), x: int) = {
    k = x + 1;
    s = "k_\(x)";
    r = 1.5r;
    p
};
g(i: int) = (i ^ (i >> 2), i);
"#,
        &mut interner,
    );
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut arena = TypeArena::new();
    let t_int = arena.intern(TypeNode::Int(IntDomain::top()));
    let t_bool = arena.intern(TypeNode::Bool);
    let tup1 = arena.intern(TypeNode::Tuple(vec![t_int, t_int].into()));
    let tup2 = arena.intern(TypeNode::Tuple(vec![t_int, t_bool].into()));
    let union_tups = arena.intern(TypeNode::Union(vec![tup1, tup2].into()));
    let p_sym = interner.intern("p");
    let ctx = WitnessContext {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        arena: &arena,
        key_params: vec![(p_sym, None, union_tups)],
        value_param: None,
        injective_fns: Default::default(),
        unique_fields: Default::default(),
    };
    let mut eids = Vec::new();
    for decl_id in &parsed.top_decls {
        if let Some(zed_syntax::ast::Decl::Function { body, .. }) = parsed.arena.decl(*decl_id) {
            eids.push(*body);
            if let Some(zed_syntax::ast::Expr::Block { stmts, tail }) = parsed.arena.expr(*body) {
                for &sid in stmts {
                    if let Some(zed_syntax::ast::Stmt::Bind { value, .. }) = parsed.arena.stmt(sid)
                    {
                        eids.push(*value);
                    }
                }
                if let Some(t) = tail {
                    eids.push(*t);
                }
            }
        }
    }
    for &eid in &eids {
        let _ = check_key_map_expr(&ctx, eid, Span::synthetic(), None);
    }
}
