//! Unit & adversarial tests for `@erased` ghost fields, `@erased` abstract
//! interface predicates, strict specification-only read discipline, purity,
//! and zero-byte runtime layout erasure (`R6-03/proof-replay`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::erased::{
    E_ERASED_IMPURE_EXPR, E_ERASED_INTERFACE_VIOLATION, E_ERASED_INVALID_ANNOT,
    E_ERASED_RUNTIME_READ, ErasedInterfacePredicate, ErasedInterfaceSpec, ErasedProviderSpec,
    ErasedRefusal, SpecContext, build_erased_layout_plan, check_erased_interface_conformance,
    check_unit_erased, filter_runtime_fields,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn hash_tag(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Type);
    h.write_str("r6.erased.test");
    h.write_str(tag);
    h.finish()
}

#[test]
fn erased_struct_fields_spec_reads_layout_invariance_and_zero_bytes() -> TestRes {
    let src_erased = r#"
@erased(absorbed, ghost_count)
@invariant(this.ghost_count >= 0)
struct Hasher {
    local absorbed: [[int]] = [],
    ghost_count: int = 0,
    state: int = 0,
    flag: bool = false,
    tag16: u16 = 0,
    tag32: f32 = 0.0,
    extra: (int, int) = (0, 0),
}

@erased
struct GhostModel {
    trace: [int] = [],
    steps: int = 0,
}

@erased
ghost_sum(h: Hasher) -> int = h.ghost_count + 1;

@erased
ghost_const: int = 42;

@ensure(h.ghost_count >= 0 && ghost_sum(h) > 0 && ghost_const == 42)
@invariant(h.ghost_count >= 0)
@law(h.ghost_count == h.ghost_count)
@proof(h.ghost_count >= 0)
absorb(h: Hasher, x: int) -> Hasher =
    h with { state = h.state + x, ghost_count = h.ghost_count + 1 };

Hasher.read_state() -> int = this.state;

@law
hasher_law(h: Hasher) -> bool = h.ghost_count >= 0;

@proof
hasher_proof(h: Hasher) -> bool = h.ghost_count >= 0;

construct_hasher(x: int) -> Hasher =
    Hasher(state: x, ghost_count: x + 1);
"#;

    let src_plain = r#"
struct Hasher {
    state: int = 0,
    flag: bool = false,
    tag16: u16 = 0,
    tag32: f32 = 0.0,
    extra: (int, int) = (0, 0),
}
"#;

    let mut interner = Interner::new();
    let parsed_erased = parse_module(FileId(0), src_erased, &mut interner);
    assert!(
        parsed_erased.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed_erased.errors
    );
    let rep_erased = check_unit_erased(&parsed_erased.arena, &parsed_erased.top_decls, &interner);
    assert!(
        rep_erased.is_ok(),
        "unexpected @erased refusals: {:?}",
        rep_erased.refusals
    );
    assert!(rep_erased.diagnostics().is_empty());
    assert!(rep_erased.spec_reads_verified >= 8);
    assert_eq!(rep_erased.erased_fields.len(), 4);
    assert_eq!(rep_erased.erased_decls.len(), 2);

    let hasher_sym = interner.intern("Hasher");
    let absorbed_sym = interner.intern("absorbed");
    let ghost_count_sym = interner.intern("ghost_count");
    let state_sym = interner.intern("state");
    let ghost_model_sym = interner.intern("GhostModel");

    assert!(rep_erased.is_field_erased(hasher_sym, absorbed_sym));
    assert!(rep_erased.is_field_erased(hasher_sym, ghost_count_sym));
    assert!(!rep_erased.is_field_erased(hasher_sym, state_sym));

    let plan_erased = rep_erased
        .layout_for(hasher_sym)
        .ok_or("missing Hasher layout plan")?;
    assert_eq!(plan_erased.erased_runtime_bytes, 0);
    assert_eq!(
        plan_erased.erased_fields,
        vec![absorbed_sym, ghost_count_sym]
    );
    assert_eq!(plan_erased.runtime_fields.len(), 5);
    assert_eq!(plan_erased.total_runtime_bytes, 8 + 1 + 2 + 4 + 16);
    for f in &plan_erased.fields {
        if f.is_erased {
            assert_eq!(f.runtime_bytes, 0);
            assert_eq!(f.runtime_offset, None);
        } else {
            assert!(f.runtime_bytes > 0);
            assert!(f.runtime_offset.is_some());
        }
    }

    // Bare `@erased struct GhostModel` erases to 0 total runtime bytes!
    let ghost_plan = rep_erased
        .layout_for(ghost_model_sym)
        .ok_or("missing GhostModel layout plan")?;
    assert_eq!(ghost_plan.total_runtime_bytes, 0);
    assert_eq!(ghost_plan.erased_runtime_bytes, 0);
    assert!(ghost_plan.runtime_fields.is_empty());

    // `@erased local absorbed: [[int]]` metadata preserved
    let absorbed_spec = rep_erased
        .erased_fields
        .iter()
        .find(|f| f.field_name == absorbed_sym)
        .ok_or("missing absorbed ErasedFieldSpec")?;
    assert!(absorbed_spec.is_local);
    assert_eq!(absorbed_spec.ty_name, "[[int]]");

    // Layout digest invariance: adding `@erased` fields leaves `runtime_layout_digest` IDENTICAL!
    let parsed_plain = parse_module(FileId(1), src_plain, &mut interner);
    let rep_plain = check_unit_erased(&parsed_plain.arena, &parsed_plain.top_decls, &interner);
    let plan_plain = rep_plain
        .layout_for(hasher_sym)
        .ok_or("missing plain Hasher layout plan")?;
    assert_eq!(
        plan_erased.total_runtime_bytes,
        plan_plain.total_runtime_bytes
    );
    assert_eq!(
        plan_erased.runtime_layout_digest,
        plan_plain.runtime_layout_digest
    );

    // `filter_runtime_fields` strips all `@erased` fields prior to ResidualZir / @cost / @noalloc.
    let raw_fields = vec![
        (absorbed_sym, "ghost_vec"),
        (ghost_count_sym, "ghost_cnt"),
        (state_sym, "rt_state"),
    ];
    let filtered = filter_runtime_fields(plan_erased, &raw_fields);
    assert_eq!(filtered, vec![(state_sym, "rt_state")]);

    // Direct SpecContext predicates
    assert!(!SpecContext::Runtime.allows_erased_read());
    assert!(!SpecContext::Runtime.requires_pure_expr());
    for sc in [
        SpecContext::Law,
        SpecContext::Ensure,
        SpecContext::Invariant,
        SpecContext::Proof,
        SpecContext::ErasedExpr,
    ] {
        assert!(sc.allows_erased_read());
        assert!(sc.requires_pure_expr());
    }
    Ok(())
}

#[test]
fn runtime_reads_of_erased_fields_and_decls_fail_closed_with_repairs() -> TestRes {
    let src = r#"
@erased(absorbed)
struct Hasher {
    local absorbed: int = 0,
    state: int = 0,
}

@erased
ghost_helper(x: int) -> int = x + 1;

@erased
ghost_flag: bool = true;

bad_field_read(h: Hasher) -> int = h.absorbed;

bad_safe_field(h: Hasher) -> int = h?.absorbed;

Hasher.bad_method_read() -> int = this.absorbed;

bad_call_erased(x: int) -> int = ghost_helper(x);

bad_bind_read() -> bool = ghost_flag;

bad_pattern_destructure(h: Hasher) -> int = match h {
    Hasher(absorbed: a, state: s) -> a + s,
};

bad_record_pattern(h: Hasher) -> int = match h {
    { absorbed: a } -> a,
};

bad_local_chained(x: int) -> int = {
    h = Hasher(state: x);
    h2 = h with { state = x + 1 };
    h2.absorbed
};
"#;

    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let rep = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    assert!(!rep.is_ok());
    assert!(
        rep.refusals.len() >= 8,
        "expected >= 8 runtime-read refusals, got {:?}",
        rep.refusals
    );
    for refusal in &rep.refusals {
        assert_eq!(refusal.code(), E_ERASED_RUNTIME_READ);
        let diag = refusal.to_diag();
        assert_eq!(diag.code.0, E_ERASED_RUNTIME_READ);
        assert!(
            !diag.repairs.is_empty(),
            "E_ERASED_RUNTIME_READ must provide a verified closed repair option"
        );
    }
    Ok(())
}

#[test]
fn erased_purity_and_annotation_validation_refuse_violations() -> TestRes {
    let src = r#"
@erased()
struct EmptyParens { x: int = 0 }

@erased(123)
struct BadArg { x: int = 0 }

@erased(nonexistent)
struct UnknownField { x: int = 0 }

@erased(ghost)
struct ImpureDefault {
    ghost: int = print(1),
    val: int = 0,
}

@erased
impure_fn(x: int) -> int = {
    out <- x;
    xs*.push(x);
    x.print();
    print(x)
};
"#;

    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let rep = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    assert!(!rep.is_ok());

    let invalid_annots = rep
        .refusals
        .iter()
        .filter(|r| r.code() == E_ERASED_INVALID_ANNOT)
        .count();
    let impure_exprs = rep
        .refusals
        .iter()
        .filter(|r| r.code() == E_ERASED_IMPURE_EXPR)
        .count();
    assert_eq!(
        invalid_annots, 3,
        "expected 3 invalid annot errors: {:?}",
        rep.refusals
    );
    assert!(
        impure_exprs >= 5,
        "expected >= 5 impure errors: {:?}",
        rep.refusals
    );
    for d in rep.diagnostics() {
        assert!(d.code.0 == E_ERASED_INVALID_ANNOT || d.code.0 == E_ERASED_IMPURE_EXPR);
    }
    Ok(())
}

#[test]
fn erased_walker_covers_compound_ast_forms_iteratively() -> TestRes {
    let src = r#"
struct Base { k: u8 = 0 }

@erased(g)
struct BoxA {
    import Base,
    g: int = 0,
    v: int = 0,
    other: Custom = 0,
    rec_f: { a: int } = { a: 0 },
}

@erased(g)
struct BoxB { g: int = 0, v: int = 0 }

@erased(g_only)
struct BoxC { g_only: (int, int) = (0, 0), v: int = 0 }

@erased
ghost_item: int = 1;

top_expr_val = 1;

mk_box(x: int) -> BoxA = BoxA(v: x);

exercise_forms(a: BoxA, b_in: BoxB, c: BoxC, xs: [int], pair: (int, int), bx: Box(int)) -> int = {
    b: BoxB = BoxB(v: 1);
    local pt: (int, int) = (1, 2);
    t = (a.v, b.v);
    arr = [1, 2, 3];
    empty_m = {};
    s = { 1, 2 };
    m = { 1 -> 2 };
    g_only = 5;
    r = { g_only:, v: a.v };
    msg = "v=${a.v}";
    f = (x: int = 1) -> x + 1;
    f2 = (x: int) -> x;
    _dyn = ((x: int) -> x)(1);
    p = (a.v > 0) &&& (b.v > 0);
    cond_v = if p { a.v } else { b.v };
    if p { a.v };
    out <- a.v;
    xs*.push(a.v);
    rng = for i in 0..<3 where i >= 0 { i + 1 };
    rng2 = for i in 0.. { i };
    lp = loop {
        initial acc = 0;
        while acc < 1;
        until acc >= 1;
        break;
    };
    seq[i in 0..<2] = i with seq[-1] = 0;
    type LocalAlias = int;
    @ensure(c.g_only == (0, 0))
    nested_fn(z: int) -> int = z + 1;
    _ann = @ensure(a.g >= 0 && b_in.g >= 0 && ghost_item == 1) (a.v + b_in.v);
    _note = @note(1) (a.v);
    @erased local _er = a.g;
    _el = a.v else #err(msg: m_val) -> 0 else #other(e_val) -> 1 else _ -> 2;
    _idx = arr[0];
    _is = a.v is int;
    _un = -a.v;
    _fc = a::cost;
    _wf = (a with bound(10)).v;
    _call_recv = mk_box(1).v;
    _lit_recv = (1 + 2).v;
    _inf = a.v ~add~ b.v;
    _match_v = match (a.v, arr) {
        ((1 | 2), [h, ..rest]) where h >= 0 -> h,
        _ -> cond_v,
    };
    return nested_fn(f(f2(_dyn))) + pt[0] + pair[0] + t[0] + r.v + msg.len() + empty_m.len() + s.len() + m.len() + rng.len() + rng2.len() + lp + seq[0] + _ann + _note + _el + _idx + _un + _wf + _call_recv + _lit_recv + _inf + _match_v;
};

1 + 2;
"#;

    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors in exercise_forms: {:?}",
        parsed.errors
    );
    let rep = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    assert!(rep.is_ok(), "unexpected refusals: {:?}", rep.refusals);
    assert!(rep.spec_reads_verified >= 4);

    // Direct `build_erased_layout_plan` check for ambiguous shared field name `g`
    let g_sym = interner.intern("g");
    let v_sym = interner.intern("v");
    let box_a = interner.intern("BoxA");
    let plan = build_erased_layout_plan(
        box_a,
        &[(g_sym, true, true, 16), (v_sym, false, false, 8)],
        &interner,
    );
    assert_eq!(plan.total_runtime_bytes, 8);
    assert_eq!(plan.erased_runtime_bytes, 0);
    Ok(())
}

#[test]
fn erased_abstract_interface_predicates_and_provider_conformance() -> TestRes {
    let mut interner = Interner::new();
    let map_sym = interner.intern("Map");
    let get_sym = interner.intern("get");
    let insert_sym = interner.intern("insert");
    let contains_sym = interner.intern("contains");
    let model_size_sym = interner.intern("model_size");
    let k_sym = interner.intern("k");
    let law_ins = hash_tag("law::insert_contains");
    let law_del = hash_tag("law::delete_absent");

    let iface = ErasedInterfaceSpec {
        name: map_sym,
        runtime_members: vec![get_sym, insert_sym],
        erased_predicates: vec![
            ErasedInterfacePredicate {
                name: contains_sym,
                param_names: vec![k_sym],
                signature_digest: hash_tag("pred::contains(K)->bool"),
                span: Span::synthetic(),
            },
            ErasedInterfacePredicate {
                name: model_size_sym,
                param_names: Vec::new(),
                signature_digest: hash_tag("pred::model_size()->int"),
                span: Span::synthetic(),
            },
        ],
        law_obligations: vec![
            ("insert_contains".to_owned(), law_ins),
            ("delete_absent".to_owned(), law_del),
        ],
    };

    // Two distinct verified providers (`LinearMap` vs `PamMap`):
    let linear_map = ErasedProviderSpec {
        name: interner.intern("LinearMap"),
        impl_digest: hash_tag("impl::LinearMap"),
        runtime_members: vec![get_sym, insert_sym],
        erased_predicate_impls: vec![
            (contains_sym, true, Span::synthetic()),
            (model_size_sym, true, Span::synthetic()),
        ],
        proved_laws: vec![law_ins, law_del],
        span: Span::synthetic(),
    };
    let pam_map = ErasedProviderSpec {
        name: interner.intern("PamMap"),
        impl_digest: hash_tag("impl::PamMap"),
        runtime_members: vec![get_sym, insert_sym],
        erased_predicate_impls: vec![
            (contains_sym, true, Span::synthetic()),
            (model_size_sym, true, Span::synthetic()),
        ],
        proved_laws: vec![law_ins, law_del],
        span: Span::synthetic(),
    };
    assert_ne!(linear_map.impl_digest, pam_map.impl_digest);
    check_erased_interface_conformance(&iface, &linear_map, &interner)
        .map_err(|e| format!("LinearMap failed: {e:?}"))?;
    check_erased_interface_conformance(&iface, &pam_map, &interner)
        .map_err(|e| format!("PamMap failed: {e:?}"))?;

    // Interface digest is canonical and independent of member order or provider impls
    let mut reordered = iface.clone();
    reordered.runtime_members.reverse();
    reordered.erased_predicates.reverse();
    reordered.law_obligations.reverse();
    assert_eq!(
        iface.interface_digest(&interner),
        reordered.interface_digest(&interner)
    );

    // Negative: missing runtime member, missing erased pred, impure erased pred, missing law
    let broken_provider = ErasedProviderSpec {
        name: interner.intern("BrokenMap"),
        impl_digest: hash_tag("impl::BrokenMap"),
        runtime_members: vec![get_sym],
        erased_predicate_impls: vec![(contains_sym, false, Span::synthetic())],
        proved_laws: vec![law_ins],
        span: Span::synthetic(),
    };
    let errs = match check_erased_interface_conformance(&iface, &broken_provider, &interner) {
        Ok(()) => return Err("broken provider unexpectedly conformed".into()),
        Err(e) => e,
    };
    assert_eq!(errs.len(), 4);
    assert!(
        errs.iter()
            .any(|e| matches!(e, ErasedRefusal::ImpureExpr { .. }))
    );
    assert_eq!(
        errs.iter()
            .filter(|e| e.code() == E_ERASED_INTERFACE_VIOLATION)
            .count(),
        3
    );
    for e in &errs {
        let diag = e.to_diag();
        assert_eq!(diag.code.0, e.code());
    }
    // Duplicate predicate entry with earlier impure cannot be masked by later pure entry!
    let dup_impure = ErasedProviderSpec {
        name: interner.intern("DupImpureMap"),
        impl_digest: hash_tag("impl::DupImpureMap"),
        runtime_members: vec![get_sym, insert_sym],
        erased_predicate_impls: vec![
            (contains_sym, false, Span::synthetic()),
            (contains_sym, true, Span::synthetic()),
            (model_size_sym, true, Span::synthetic()),
        ],
        proved_laws: vec![law_ins, law_del],
        span: Span::synthetic(),
    };
    let dup_errs = match check_erased_interface_conformance(&iface, &dup_impure, &interner) {
        Ok(()) => return Err("duplicate impure provider unexpectedly conformed".into()),
        Err(e) => e,
    };
    assert!(
        dup_errs
            .iter()
            .any(|e| e.code() == E_ERASED_INTERFACE_VIOLATION)
    );
    assert!(dup_errs.iter().any(|e| e.code() == E_ERASED_IMPURE_EXPR));
    Ok(())
}

#[test]
fn erased_round2_soundness_regressions_p0_2_and_p0_3() -> TestRes {
    // 1. P0-2: `@ensure`/`@invariant` on exprs/nested-decls & non-spec struct annots MUST NOT
    //    promote runtime bodies to spec context!
    let src_p0_2 = r#"
@erased(ghost)
@cost(this.ghost)
struct S {
    ghost: int = 0,
    val: int = 0,
}

steal1(s: S) -> int = @ensure(true) s.ghost;
steal2(s: S) -> int = @invariant(true) s.ghost;
steal3(s: S) -> int = {
    @ensure(true)
    local x = s.ghost;
    x
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src_p0_2, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let rep = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    assert_eq!(
        rep.refusals
            .iter()
            .filter(|r| r.code() == E_ERASED_RUNTIME_READ)
            .count(),
        4,
        "expected 4 P0-2 runtime-read refusals, got {:?}",
        rep.refusals
    );

    // 2. P0-3A + P0-3B + P0-3C + P0-3D: lexical block/lambda scoping, record-literal target,
    //    shared `@erased` fields across two structs, call/block/if receivers, punned args & infix!
    let src_p0_3_bad = r#"
@erased(g)
struct S { g: int = 0, v: int = 0 }

struct Plain { g: int = 0, v: int = 0 }

@erased(shared_g)
struct A { shared_g: int = 0, v: int = 0 }

@erased(shared_g)
struct B { shared_g: int = 0, v: int = 0 }

@erased
erased_item: int = 7;

@erased
erased_op(a: int, b: int) -> int = a + b;

make_s() -> S = S(v: 1);
S.clone_s() -> S = this;
Plain.clone_s() -> Plain = this;
take_v(erased_item: int) -> int = erased_item;

// P0-3A: inner block shadows `x` as Plain, outer `x.g` MUST still fail!
bad_block_restore(x: S) -> int = {
    local _u = { local x: Plain = Plain(g: 0, v: 0); x.g };
    x.g
};

// P0-3A: lambda & nested function shadow `x` as Plain, outer `x.g` MUST still fail!
bad_lambda_restore(x: S) -> int = {
    local _f = (x: Plain) -> x.g;
    x.g
};
bad_nested_fn_restore(x: S) -> int = {
    inner(x: Plain) -> int = x.g;
    x.g
};

// P0-3B: typed, untyped record literals & untyped `with` MUST NOT promote `s.g` to ErasedExpr!
bad_record_typed(s: S) -> int = { local p: Plain = { g: s.g, v: 0 }; p.g };
bad_record_untyped(s: S) -> int = { local p = { g: s.g, v: 0 }; p.g };
bad_untyped_with(s: S) -> int = ({ g: 0, v: 0 } with { g = s.g }).v;

// P0-3C: shared `@erased` field across A & B on unknown/block/if/fn-return/method receivers!
bad_shared_arr(xs: [A]) -> int = xs[0].shared_g;
bad_call_ret() -> int = make_s().g;
bad_method_ret(s: S) -> int = s.clone_s().g;
bad_block_recv(s: S) -> int = ({ s }).g;
bad_if_recv(flag: bool, s1: S, s2: S) -> int = (if flag { s1 } else { s2 }).g;

// P0-3D: punned call arg, punned method arg, erased infix op, and impure infix op inside @erased!
bad_pun_call() -> int = take_v(erased_item:);
bad_pun_method(s: S) -> int = s.take_v(erased_item:);
bad_infix() -> int = 1 ~erased_op~ 2;

@erased
bad_impure_infix(a: int, b: int) -> int = a ~print~ b;
"#;
    let parsed_bad = parse_module(FileId(1), src_p0_3_bad, &mut interner);
    assert!(
        parsed_bad.errors.is_empty(),
        "parse errors: {:?}",
        parsed_bad.errors
    );
    let rep_bad = check_unit_erased(&parsed_bad.arena, &parsed_bad.top_decls, &interner);
    let rt_reads = rep_bad
        .refusals
        .iter()
        .filter(|r| r.code() == E_ERASED_RUNTIME_READ)
        .count();
    let impures = rep_bad
        .refusals
        .iter()
        .filter(|r| r.code() == E_ERASED_IMPURE_EXPR)
        .count();
    assert_eq!(
        rt_reads, 14,
        "expected exactly 14 P0-3 runtime-read refusals, got {:?}",
        rep_bad.refusals
    );
    assert_eq!(
        impures, 1,
        "expected 1 P0-3D impure infix refusal, got {:?}",
        rep_bad.refusals
    );

    // Positive duals: zero false positives on legitimate shadowing, Plain receivers, and typed S records!
    let src_p0_3_ok = r#"
@erased(g)
struct S { g: int = 0, v: int = 0 }

struct Plain { g: int = 0, v: int = 0 }

make_plain() -> Plain = Plain(g: 1, v: 2);
S.clone_s() -> S = this;
Plain.clone_s() -> Plain = this;

ok_outer_plain_restored(x: Plain) -> int = {
    local _u = { local x: S = S(v: 0); x.v };
    x.g
};

ok_lambda_shadow_plain(x: S) -> int = ((x: Plain) -> x.g)(Plain(g: 1, v: 2));
ok_rebind_non_struct(x: S) -> int = {
    local x: int = 1;
    local _t = (x, 2);
    make_plain().g
};
ok_plain_method_disambig(p: Plain) -> int = p.clone_s().g;
ok_typed_s_record_erased_init(s: S) -> S = {
    local s2: S = { g: s.g, v: 1 };
    s2
};
ok_fn_ret_record_erased_init(s: S) -> S = { g: s.g, v: 1 };
ok_if_mixed_branches(flag: bool, s: S, p: Plain) -> int = (if flag { s } else { p }).v;
"#;
    let parsed_ok = parse_module(FileId(2), src_p0_3_ok, &mut interner);
    assert!(
        parsed_ok.errors.is_empty(),
        "parse errors: {:?}",
        parsed_ok.errors
    );
    let rep_ok = check_unit_erased(&parsed_ok.arena, &parsed_ok.top_decls, &interner);
    assert!(
        rep_ok.is_ok(),
        "unexpected false positives on valid P0-3 duals: {:?}",
        rep_ok.refusals
    );
    Ok(())
}
