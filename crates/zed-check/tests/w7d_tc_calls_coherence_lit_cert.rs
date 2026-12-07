//! Wave 7d Track C (`tc-calls`) regression tests for `A4-12`/`C4-17` (overload
//! coherence across optional arities + stale `overload_set_tys` cache), `A4-18`
//! (infix precedence `RepairSafety`), `C4-11` (half-open float range & const
//! range bounds), and `A4-10`/`C4-13(1)`/`C4-23` (interner-independent
//! certificate digests + `O(B)` big-int hashing).

use std::error::Error;

use zed_check::diag::{
    E_INFIX_PRECEDENCE, E_INVALID_RANGE, E_OVERLOAD_OVERLAP, E_RETURN_TYPE_MISMATCH,
};
use zed_check::{
    InjectivityCertificate, check_module_source, elaborate_module_source, hash_witness_certificate,
};
use zed_diag::{DiagnosticFixPlan, RepairSafety};
use zed_domains::{
    CatalogEntry, EdgeInvertibility, INJECTIVITY_CATALOG_VERSION, InjectivityWitness, WitnessDetail,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::FileId;
use zed_syntax::ast::Decl;
use zed_types::format_type;
use zed_zir::alpha_hash_module;

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(src: &str) -> (Interner, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (interner, typed)
}

fn diag_codes(typed: &zed_check::TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

#[test]
fn a4_12_positional_overload_coherence_checks_every_shared_arity() -> TestRes {
    // No call site — declaration-site coherence MUST catch the arity-2 overlap
    // even though arity 1 (`lo_k = 1`) is strictly ordered (`int[0..=10] <: int`).
    let bad_src = r#"
f(x: int[0..=10], y: int = 0) -> int = x + y;
f(x: int, y: int[0..=10] = 0) -> int = x - y;
"#;
    let (_, typed) = check_src(bad_src);
    assert!(
        diag_codes(&typed).contains(&E_OVERLOAD_OVERLAP),
        "expected E_OVERLOAD_OVERLAP at arity 2 without call site, got {:?}",
        diag_codes(&typed)
    );

    // Adding a covering specialization at arity 2 resolves the incoherence.
    let covered_src = r#"
f(x: int[0..=10], y: int = 0) -> int = x + y;
f(x: int, y: int[0..=10] = 0) -> int = x - y;
f(x: int[0..=10], y: int[0..=10]) -> int = x * y;
"#;
    let (_, t_cov) = check_src(covered_src);
    assert!(
        !diag_codes(&t_cov).contains(&E_OVERLOAD_OVERLAP),
        "covering arity-2 specialization must clear E_OVERLOAD_OVERLAP, got {:?}",
        t_cov.diags.as_slice()
    );

    // Disjoint prefix at arity 1 remains coherent at all arities.
    let disj_src = r#"
g(x: int[0..=10], y: int = 0) -> int = x + y;
g(x: int[20..=30], y: int[0..=10] = 0) -> int = x - y;
"#;
    let (_, t_disj) = check_src(disj_src);
    assert!(
        !t_disj.has_errors(),
        "unexpected: {:?}",
        t_disj.diags.as_slice()
    );
    Ok(())
}

#[test]
fn c4_17_forward_ref_to_unannotated_overload_does_not_cache_any() -> TestRes {
    // Forward reference to an unannotated overload set must see inferred return types
    // and never poison `overload_set_tys` with `any`.
    let src = r#"
early_use() -> Utf8String = {
    local g = helper;
    g(1)
};
helper(x: int) = "hi";
helper(x: bool) = true;
late_use() -> Utf8String = {
    local g = helper;
    g(2)
};
"#;
    let (_, typed) = check_src(src);
    assert!(
        !typed.has_errors(),
        "forward and subsequent uses of unannotated overload must infer Utf8String, got {:?}",
        typed.diags.as_slice()
    );

    // Forward reference expecting `int` when unannotated overload returns `Utf8String` MUST fail.
    let bad_src = r#"
bad_early() -> int = {
    local g = helper;
    g(1)
};
helper(x: int) = "hi";
helper(x: bool) = true;
bad_late() -> int = {
    local g = helper;
    g(2)
};
"#;
    let (_, t_bad) = check_src(bad_src);
    let ret_errs = t_bad
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_RETURN_TYPE_MISMATCH)
        .count();
    assert_eq!(
        ret_errs,
        2,
        "both bad_early and bad_late must report E_RETURN_TYPE_MISMATCH, got {:?}",
        t_bad.diags.as_slice()
    );

    // Cyclic forward ref to an unannotated overload must NOT permanently cache `any` for later callers.
    let cyclic_src = r#"
cyc(n: int) -> int = {
    local g = ov;
    if n <= 0 { 0 } else {
        _ = g(true);
        0
    }
};
ov(x: int) = { _ = cyc(0); "text" };
ov(x: bool) = true;
after_cyc() -> Utf8String = {
    local g = ov;
    g(1)
};
"#;
    let (_, t_cyc) = check_src(cyclic_src);
    assert!(
        !t_cyc.has_errors(),
        "after_cyc must not observe stale `any` cache from cyclic forward ref, got {:?}",
        t_cyc.diags.as_slice()
    );
    Ok(())
}

#[test]
fn a4_18_competing_infix_parenthesizations_are_not_format_only() -> TestRes {
    // 1. Mixed-op ambiguous infix: `(2 + 3) ~times~ 4` (20) vs `2 + (3 ~times~ 4)` (14).
    let mixed = "times(x: int, y: int) -> int = x * y;\nf() -> int = 2 + 3 ~times~ 4;\n";
    let (_, t_mixed) = check_src(mixed);
    let diag = t_mixed
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_INFIX_PRECEDENCE)
        .ok_or("expected E_INFIX_PRECEDENCE")?;
    assert_eq!(diag.repairs.len(), 2, "expected both competing groupings");
    assert!(
        diag.repairs
            .iter()
            .all(|r| r.safety != RepairSafety::FormatOnly
                && r.safety != RepairSafety::BehaviorPreserving),
        "competing infix groupings must not be FormatOnly or BehaviorPreserving: {:?}",
        diag.repairs
    );
    let fmt_plan =
        DiagnosticFixPlan::from_diagnostics(t_mixed.diags.as_slice(), RepairSafety::FormatOnly);
    assert!(
        fmt_plan.is_empty(),
        "FormatOnly fix plan must exclude competing infix groupings"
    );

    // 2. Unambiguous grouping-preserving edit (`a ~times~ -b` -> `a ~times~ (-b)`): FormatOnly!
    let unam = "times(x: int, y: int) -> int = x * y;\nf(a: int, b: int) -> int = a ~times~ -b;\n";
    let (_, t_unam) = check_src(unam);
    let u_diag = t_unam
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_INFIX_PRECEDENCE)
        .ok_or("expected E_INFIX_PRECEDENCE on RHS non-literal negation")?;
    assert_eq!(u_diag.repairs.len(), 1);
    assert_eq!(u_diag.repairs[0].safety, RepairSafety::FormatOnly);
    Ok(())
}

#[test]
fn c4_11_half_open_float_range_and_const_or_invalid_bounds() -> TestRes {
    // 1. Half-open float range `f64[0.0..<1.0]` MUST reject `1.0` and accept `< 1.0`.
    let (_, t_f64_bad) = check_src("@checked\nbad() -> f64[0.0..<1.0] = 1.0;\n");
    assert!(
        diag_codes(&t_f64_bad).contains(&E_RETURN_TYPE_MISMATCH),
        "f64[0.0..<1.0] must reject 1.0, got {:?}",
        diag_codes(&t_f64_bad)
    );
    let (_, t_f64_ok) = check_src("@checked\nok() -> f64[0.0..<1.0] = 0.9999999999999999;\n");
    assert!(
        !t_f64_ok.has_errors(),
        "f64[0.0..<1.0] must accept 1.0.next_down(), got {:?}",
        t_f64_ok.diags.as_slice()
    );

    // Also verify f32, f16, bf16 half-open ranges exclude their upper bound.
    let (_, t_f32_bad) = check_src("@checked\nbad32() -> f32[0.0..<1.0] = 1.0f32;\n");
    assert!(diag_codes(&t_f32_bad).contains(&E_RETURN_TYPE_MISMATCH));
    let (_, t_f16_bad) = check_src("@checked\nbad16() -> f16[0.0..<1.0] = 1.0f16;\n");
    assert!(diag_codes(&t_f16_bad).contains(&E_RETURN_TYPE_MISMATCH));
    let (_, t_bf16_bad) = check_src("@checked\nbadbf() -> bf16[0.0..<1.0] = 1.0bf16;\n");
    assert!(diag_codes(&t_bf16_bad).contains(&E_RETURN_TYPE_MISMATCH));

    // 2. Const defs in range bounds evaluate accurately (never silently widen).
    let (_, t_const_bad) = check_src("MAX = 10;\n@checked\nwidened() -> int[0..=MAX] = 999999;\n");
    assert!(
        diag_codes(&t_const_bad).contains(&E_RETURN_TYPE_MISMATCH),
        "int[0..=MAX] with MAX=10 must reject 999999, got {:?}",
        diag_codes(&t_const_bad)
    );
    let (_, t_const_ok) =
        check_src("MIN = -2;\nMAX = 10;\n@checked\nok() -> int[MIN..=(MAX - 1)] = 9;\n");
    assert!(
        !t_const_ok.has_errors(),
        "const bounds with arithmetic must pass, got {:?}",
        t_const_ok.diags.as_slice()
    );
    let (_, t_const_f) = check_src("HI = 1.0;\n@checked\nbad_f() -> f64[0.0..<HI] = 1.0;\n");
    assert!(
        diag_codes(&t_const_f).contains(&E_RETURN_TYPE_MISMATCH),
        "f64[0.0..<HI] with HI=1.0 must reject 1.0, got {:?}",
        diag_codes(&t_const_f)
    );

    // 3. Non-constant range bounds MUST emit E_INVALID_RANGE (never silently widen).
    let (_, t_dyn_int) = check_src("f(n: int) -> int[0..=n] = 5;\n");
    assert!(
        diag_codes(&t_dyn_int).contains(&E_INVALID_RANGE),
        "non-constant int range bound must emit E_INVALID_RANGE, got {:?}",
        diag_codes(&t_dyn_int)
    );
    let (_, t_dyn_lo) = check_src("f(n: int) -> int[n..=10] = 5;\n");
    assert!(diag_codes(&t_dyn_lo).contains(&E_INVALID_RANGE));
    let (_, t_dyn_flt) = check_src("f(x: f64) -> f64[0.0..=x] = 0.5;\n");
    assert!(
        diag_codes(&t_dyn_flt).contains(&E_INVALID_RANGE),
        "non-constant float range bound must emit E_INVALID_RANGE, got {:?}",
        diag_codes(&t_dyn_flt)
    );
    Ok(())
}

fn check_and_elab_remap_digest(
    src: &str,
    pre_intern: &[&str],
) -> Result<(zed_hash::Digest, zed_hash::Digest), Box<dyn Error>> {
    let mut interner = Interner::new();
    for s in pre_intern {
        let _ = interner.intern(s);
    }
    let (parsed, resolved, typed, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    if !resolved.errors.is_empty() || typed.has_errors() {
        return Err(format!(
            "unexpected errors: resolve={:?} typed={:?}",
            resolved.errors,
            typed.diags.as_slice()
        )
        .into());
    }
    let mut cert_digest = None;
    for &decl_id in &parsed.top_decls {
        if let Some(Decl::Function { name, body, .. }) = parsed.arena.decl(decl_id)
            && interner.resolve(*name) == Some("target")
        {
            let plan = typed
                .remap_plan(*body)
                .ok_or("missing remap plan on target body")?;
            let cert = plan.cert.as_ref().ok_or("missing cert on target body")?;
            assert!(cert.verify_digest(), "certificate self-verification failed");
            assert!(
                cert.verify_digest_with_interner(&interner),
                "certificate interner verification failed"
            );
            cert_digest = Some(cert.digest);
        }
    }
    let cd = cert_digest.ok_or("target function not found")?;
    let mod_hash = alpha_hash_module(&elab.module, &interner)?;
    Ok((cd, mod_hash))
}

#[test]
fn a4_10_c4_13_c4_23_cert_digests_are_interner_independent_and_limb_hashed() -> TestRes {
    // 1. Tagged rekey: shifting interner order must NOT change cert.digest or alpha_hash_module.
    let tagged_ok = "target(m: Map(int, int)) -> Map(#ok(int), int) = m.rekey(k -> #ok(k));\n";
    let (c1, m1) = check_and_elab_remap_digest(tagged_ok, &[])?;
    let (c2, m2) = check_and_elab_remap_digest(tagged_ok, &["pre_a", "pre_b", "pre_c", "zzz"])?;
    assert_eq!(
        c1, c2,
        "Tagged cert.digest must not depend on interning order"
    );
    assert_eq!(
        m1, m2,
        "ZIR alpha_hash_module must not depend on interning order"
    );

    // Different tag spelling MUST produce a different digest.
    let tagged_alt = "target(m: Map(int, int)) -> Map(#alt(int), int) = m.rekey(k -> #alt(k));\n";
    let (c_alt, m_alt) = check_and_elab_remap_digest(tagged_alt, &[])?;
    assert_ne!(
        c1, c_alt,
        "distinct tags must produce distinct cert digests"
    );
    assert_ne!(
        m1, m_alt,
        "distinct tags must produce distinct module hashes"
    );

    // 2. Nested ComponentProduct of Tagged witnesses (exercises sub-witness digest lowering too).
    let nested_tag = "target(m: Map((int, int), int)) -> Map((#a(int), #b(int)), int) = m.rekey(k -> (#a(k[0]), #b(k[1])));\n";
    let (cn1, mn1) = check_and_elab_remap_digest(nested_tag, &["b", "a"])?;
    let (cn2, mn2) = check_and_elab_remap_digest(nested_tag, &["x1", "x2", "a", "b"])?;
    assert_eq!(cn1, cn2);
    assert_eq!(mn1, mn2);

    // 3. `@unique(..., #transactional)` struct field remap: interner-independent and field-name sensitive.
    let uniq_a = "@unique(email, #transactional)\nstruct User { email: Utf8String, age: int }\ntarget(u: Set(User)) -> Map(Utf8String, User) | #collision = u.rekey(x -> x.email);\n";
    let (cu1, mu1) = check_and_elab_remap_digest(uniq_a, &[])?;
    let (cu2, mu2) = check_and_elab_remap_digest(uniq_a, &["pad1", "pad2", "pad3"])?;
    assert_eq!(
        cu1, cu2,
        "UniqueField cert.digest must be interner-independent"
    );
    assert_eq!(
        mu1, mu2,
        "UniqueField ZIR hash must be interner-independent"
    );

    let uniq_b = "@unique(handle, #transactional)\nstruct User { handle: Utf8String, age: int }\ntarget(u: Set(User)) -> Map(Utf8String, User) | #collision = u.rekey(x -> x.handle);\n";
    let (cu_b, _) = check_and_elab_remap_digest(uniq_b, &[])?;
    assert_ne!(
        cu1, cu_b,
        "distinct unique field names must produce distinct cert digests"
    );

    // 4. `@injective` VerifiedCall (both lambda and named-fn forms): independent of DefId/SymId order.
    let vc_base = "@injective\nenc(x: int) -> int = x + 1;\ntarget(m: Map(int, int)) -> Map(int, int) = m.rekey(k -> enc(k));\n";
    let vc_shifted = "unrelated(z: int) -> int = z;\n@injective\nenc(x: int) -> int = x + 1;\ntarget(m: Map(int, int)) -> Map(int, int) = m.rekey(k -> enc(k));\n";
    let (cv1, _) = check_and_elab_remap_digest(vc_base, &[])?;
    let (cv2, _) = check_and_elab_remap_digest(vc_shifted, &["p1", "p2", "p3"])?;
    assert_eq!(
        cv1, cv2,
        "VerifiedCall cert.digest must not depend on DefId or SymId allocation order"
    );

    let vc_named_1 = "@injective\nenc(x: int) -> int = x + 1;\ntarget(m: Map(int, int)) -> Map(int, int) = m.rekey(enc);\n";
    let vc_named_2 = "pad(z: int) -> int = z;\n@injective\nenc(x: int) -> int = x + 1;\ntarget(m: Map(int, int)) -> Map(int, int) = m.rekey(enc);\n";
    let (cvn1, _) = check_and_elab_remap_digest(vc_named_1, &[])?;
    let (cvn2, _) = check_and_elab_remap_digest(vc_named_2, &["q1", "q2"])?;
    assert_eq!(cvn1, cvn2);
    assert_eq!(
        cv1, cvn1,
        "enc(k) and named enc should yield identical cert digests"
    );

    let vc_pair_1 = "@injective\nenc(x: int) -> int = x + 1;\ntarget(m: Map((int, int), int)) -> Map((int, int), int) = m.rekey(k -> (enc(k[0]), enc(k[1])));\n";
    let vc_pair_2 = "pad(z: int) -> int = z;\n@injective\nenc(x: int) -> int = x + 1;\ntarget(m: Map((int, int), int)) -> Map((int, int), int) = m.rekey(k -> (enc(k[0]), enc(k[1])));\n";
    let (cvp1, mvp1) = check_and_elab_remap_digest(vc_pair_1, &[])?;
    let (cvp2, mvp2) = check_and_elab_remap_digest(vc_pair_1, &["r1", "r2"])?;
    let (cvp3, _) = check_and_elab_remap_digest(vc_pair_2, &["r1", "r2"])?;
    assert_eq!(cvp1, cvp2);
    assert_eq!(cvp1, cvp3);
    assert_eq!(mvp1, mvp2);

    // 4b. Direct `from_witness_with_interner` & `hash_witness_certificate_with_interner`.
    let mut ia = Interner::new();
    let sym_a = ia.intern("alpha");
    let mut ib = Interner::new();
    let _ = ib.intern("pad_x");
    let sym_b = ib.intern("alpha");
    assert_ne!(sym_a.0, sym_b.0);
    let mk_tag_w = |tid: u32| InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::Identity,
        invertibility: EdgeInvertibility::Bijective,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::Tagged { tag_id: tid },
    };
    let wa = mk_tag_w(sym_a.0);
    let wb = mk_tag_w(sym_b.0);
    let ca =
        zed_check::witness::InjectivityCertificate::from_witness_with_interner(wa.clone(), &ia);
    let cb =
        zed_check::witness::InjectivityCertificate::from_witness_with_interner(wb.clone(), &ib);
    assert_eq!(ca.digest, cb.digest);
    assert_eq!(
        zed_check::witness::hash_witness_certificate_with_interner(&wa, &ia),
        zed_check::witness::hash_witness_certificate_with_interner(&wb, &ib)
    );
    assert!(ca.verify_digest() && ca.verify_digest_with_interner(&ia));

    // 5. Big-integer limb hashing (`C4-23`): exact sign & magnitude distinction for huge Ints.
    let big_pos = Int::from(1u64 << 62).mul(&Int::from(1u64 << 62));
    let big_neg = big_pos.neg();
    let big_plus1 = big_pos.add(&Int::one());
    let mk_affine = |slope: Int, offset: Int| InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::StrictMonotone,
        invertibility: EdgeInvertibility::Bijective,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::MonotoneIntAffine { slope, offset },
    };
    let d_zero = hash_witness_certificate(&mk_affine(Int::from(-3), Int::zero()));
    let d_small = hash_witness_certificate(&mk_affine(Int::from(3), Int::zero()));
    assert_ne!(d_zero, d_small);
    let h_pos = hash_witness_certificate(&mk_affine(Int::one(), big_pos.clone()));
    let h_neg = hash_witness_certificate(&mk_affine(Int::one(), big_neg));
    let h_p1 = hash_witness_certificate(&mk_affine(Int::one(), big_plus1));
    let h_zero = hash_witness_certificate(&mk_affine(Int::one(), Int::zero()));
    let h_pos_2 = hash_witness_certificate(&mk_affine(Int::one(), big_pos));
    assert_eq!(h_pos, h_pos_2);
    assert_ne!(h_pos, h_neg);
    assert_ne!(h_pos, h_p1);
    assert_ne!(h_pos, h_zero);

    let cert_big = InjectivityCertificate::from_witness(mk_affine(Int::from(2), Int::from(-7)));
    assert!(cert_big.verify_digest());

    let _ = format_type;
    Ok(())
}

#[test]
fn round2_top_decl_order_traces_block_local_decls() -> TestRes {
    let src = r#"
a() = {
    helper() = b();
    helper()
};
b() = 42;
use_a() -> int = a() + 1;
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty() && !resolved.has_errors() && !typed.has_errors(),
        "forward reference via block-local fn must infer int, got {:?}",
        typed.diags.as_slice()
    );
    let a_sym = interner.intern("a");
    let a_body = parsed
        .top_decls
        .iter()
        .find_map(|&did| match parsed.arena.decl(did) {
            Some(zed_syntax::ast::Decl::Function { name, body, .. }) if *name == a_sym => {
                Some(*body)
            }
            _ => None,
        })
        .ok_or("missing `a`")?;
    let a_ty = typed.expr_type(a_body).ok_or("missing `a` body type")?;
    assert_eq!(format_type(&typed.arena, &interner, a_ty), "42");
    Ok(())
}

#[test]
fn float_range_endpoints_round_each_operation_to_declared_format() {
    for (kind, large) in [
        ("f32", 16_777_216_u32),
        ("f16", 2_048_u32),
        ("bf16", 256_u32),
    ] {
        for (offset, sub_rhs) in [
            (
                format!("({large}.0{kind} + 1.0{kind})"),
                format!("{large}.0{kind}"),
            ),
            (
                format!("(({large}.0{kind} * 1.0{kind} + 1.0{kind}) / 1.0{kind})"),
                format!("{large}.0{kind}"),
            ),
            (format!("{}.0{kind}", large + 1), format!("{large}.0{kind}")),
            (format!("({large}.0 + 1.0)"), format!("{large}.0")),
            (format!("{}.0", large + 1), format!("{large}.0")),
        ] {
            let bound = format!("({offset} - {sub_rhs})");
            let mk = |v| format!("@checked\nf() -> {kind}[0.0..={bound}] = {v}.0{kind};\n");
            let bad_src = mk(1);
            let (_, bad) = check_src(&bad_src);
            assert_eq!(diag_codes(&bad), [E_RETURN_TYPE_MISMATCH], "{bound}");
            let rhs = format!("1.0{kind}");
            let start = bad_src.rfind(&rhs).unwrap();
            let span = bad.diags.as_slice()[0].primary_span().unwrap();
            assert_eq!(span.file, FileId(0));
            assert_eq!(
                span.start.0 as usize..span.end.0 as usize,
                start..start + rhs.len()
            );
            let (_, good) = check_src(&mk(0));
            assert!(!good.has_errors(), "{bound}: {:?}", good.diags.as_slice());
        }
    }
}

#[test]
fn string_interp_without_prelude_funcs_and_check_ast_walkers() {
    let mut interner = Interner::new();
    let mut no_fn_prelude = zed_resolve::PreludeConfig::empty();
    for &ty_name in zed_resolve::STANDARD_PRELUDE_TYPES {
        no_fn_prelude.add_type(interner.intern(ty_name));
    }
    let src = "\
ok_str(s: Utf8String) -> Utf8String = \"hi ${s}\";
ok_bub(s: Utf8String | #err) -> Utf8String | #err = \"hi ${s}\";
ok_pure() -> Utf8String | #err = \"hi ${#err}\";
bad_int(n: int) -> Utf8String = \"hi ${n}\";
";
    let parsed = zed_syntax::parser::parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let resolved =
        zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &no_fn_prelude);
    let typed = zed_check::check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    assert_eq!(diag_codes(&typed), [zed_check::diag::E_TYPE_MISMATCH]);

    // No-prelude single-def `local Utf8String` captured in a lambda plus nested local bind/fn
    // and a no-prelude lambda whose interpolation has no `Utf8String` resolution in scope.
    let cap_src = "\
main(flag: bool) -> Utf8String = {
    local Utf8String(b: bool) -> Utf8String = if b { \"T\" } else { \"F\" };
    local mk = (v: bool) -> {
        local keep = v;
        local id(x: bool) -> bool = x;
        \"flag=${id(keep)}\"
    };
    mk(flag)
};
plain(s: Utf8String) -> Utf8String = {
    local wrap = (t: Utf8String) -> \"p=${t}\";
    wrap(s)
};
";
    let cap_parsed = zed_syntax::parser::parse_module(FileId(2), cap_src, &mut interner);
    assert!(cap_parsed.errors.is_empty(), "{:?}", cap_parsed.errors);
    let cap_res = zed_resolve::resolve_unit(
        &cap_parsed.arena,
        &cap_parsed.top_decls,
        &interner,
        &no_fn_prelude,
    );
    let cap_ty = zed_check::check_unit(
        &cap_parsed.arena,
        &cap_parsed.top_decls,
        &cap_res,
        &mut interner,
        Some(cap_src),
    );
    assert!(!cap_ty.has_errors(), "{:?}", cap_ty.diags.as_slice());
    let cap_elab = zed_check::elaborate_unit_checked(
        &cap_parsed.arena,
        &cap_parsed.top_decls,
        &cap_res,
        &cap_ty,
        &interner,
    );
    assert!(cap_elab.is_ok(), "{cap_elab:?}");

    // Exercise `Expr::StringInterp` inside `order`, `infer_decl/order`, `scan`, and `witness`.
    let walker_src = r#"
fwd_a() = "x=${fwd_b()}";
fwd_b() = "ok";
main(xs: [Utf8String]) -> ([Utf8String], [Utf8String]) = {
    local sorted = xs.sortBy(s -> "k=${s}");
    local scanned = xs.scan("", (acc, s) -> "${acc}${s}");
    _ = xs.rekey(k -> ("r=${fwd_b()}", k));
    (sorted, scanned)
};
"#;
    let (_, _, ty_w) = check_module_source(FileId(1), walker_src, &mut interner);
    assert!(!ty_w.has_errors(), "{:?}", ty_w.diags.as_slice());

    // Fallible local `Utf8String` closure indirect call in ZIR MUST carry `Utf8String | #neg`
    // (not plain `ZirType::Str`).
    let fallible_src = "\
f(n: int) -> Utf8String = {
    local Utf8String = (v: int) -> if v < 0 { #neg } else { \"ok\" };
    (\"v=${n}\") else #neg -> \"bad\"
};
";
    let mut i_fall = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(3), fallible_src, &mut i_fall)
        .expect("fallible local closure interp elaborates");
    let mut saw_indirect_with_atom = false;
    for (nid, node) in elab.module.nodes.iter_enumerated() {
        if matches!(
            node.kind,
            zed_zir::NodeKind::Apply {
                target: zed_zir::ApplyTarget::Indirect,
                ..
            }
        ) {
            let out_vid = elab.module.node_outputs(nid).expect("indirect outs")[0];
            let fact = &elab.module.edge_facts[out_vid.0 as usize];
            assert_ne!(
                fact.ty,
                zed_zir::ZirType::Str,
                "fallible local Utf8String indirect call must not carry plain ZirType::Str"
            );
            assert!(
                matches!(fact.ty, zed_zir::ZirType::Union(_)),
                "expected Union fact carrying `#neg`, got {:?}",
                fact.ty
            );
            saw_indirect_with_atom = true;
        }
    }
    assert!(saw_indirect_with_atom, "expected Indirect Apply in ZIR");
}
