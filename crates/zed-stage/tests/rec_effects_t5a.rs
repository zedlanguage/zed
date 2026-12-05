#![forbid(unsafe_code)]
//! Regression tests for program-bound termination certificates, `FuelBounded`
//! non-escalation & prerequisites, `@preallocated` allocation/frame accounting,
//! loop halving detection, and strict SCC identity/exhaust-atom binding.

use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::FileId;
use zed_stage::rec_effects::publish_external_scc_cert_checked;
use zed_stage::{
    CompileDag, PublishedEndingVerdict, RecEffectsTable, compile_and_publish_rec_effects,
};
use zed_verify::{
    Grade, LoopWitnessKind, NumericEdgeWitness, TerminationCert, TerminationMemberSpec,
    TerminationProofWitness, TerminationSccCert, TerminationVerifyError,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn find_def(resolved: &ResolvedUnit, interner: &Interner, name: &str) -> Result<DefId, String> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("missing sym `{name}`"))?;
    resolved
        .defs
        .iter_enumerated()
        .find_map(|(id, info)| (info.name == sym).then_some(id))
        .ok_or_else(|| format!("missing def `{name}`"))
}

#[test]
fn fuel_bounded_callee_never_escalates_caller_to_proved_and_prereqs_enforced() -> TestRes {
    let src = r#"
type Loop = (Loop) -> int;

@total @fuel(64) collatz(n: int) -> int | #fuelExhausted =
    if n <= 1 { 0 } else if n mod 2 == 0 { collatz(n div 2) } else { collatz(3 * n + 1) };

@total caller_of_fueled(n: int) -> int | #fuelExhausted = collatz(n);

@total @fuel(64) fueled_neg_rec(f: Loop) -> int = f(f);

bad_div(n: int) -> int = bad_div(n + 1);
@total @fuel(16) fueled_calls_inf(n: int) -> int = bad_div(n);
"#;
    let mut interner = Interner::new();
    let staged = compile_and_publish_rec_effects(FileId(10), src, &mut interner);
    assert!(
        staged.parsed.errors.is_empty(),
        "{:?}",
        staged.parsed.errors
    );

    // 1. Clean @fuel(64) collatz verifies as Grade::Checked FuelBounded (NOT AlwaysEnds).
    let d_collatz = find_def(&staged.resolved, &interner, "collatz")?;
    let e_collatz = staged.effects.get(d_collatz).ok_or("collatz effect")?;
    assert!(matches!(
        e_collatz.ending,
        PublishedEndingVerdict::FuelBounded { fuel: 64, .. }
    ));
    assert_eq!(
        e_collatz.verified_report.as_ref().map(|r| r.grade),
        Some(Grade::Checked)
    );
    assert!(!staged.effects.is_verified_always_ends(d_collatz));

    // 2. Caller of FuelBounded callee MUST NOT escalate to AlwaysEnds (Grade::Proved)!
    let d_caller = find_def(&staged.resolved, &interner, "caller_of_fueled")?;
    assert!(
        !staged.effects.is_verified_always_ends(d_caller),
        "caller of @fuel(n) callee must NOT receive AlwaysEnds / Grade::Proved"
    );
    assert!(matches!(
        staged.effects.get(d_caller).map(|e| &e.ending),
        Some(PublishedEndingVerdict::Unproved {
            verify_error: Some(TerminationVerifyError::UnprovedExternalCallee { .. }),
            ..
        })
    ));

    // 3. @fuel(n) with uninstrumented negative-mu call fails closed!
    let d_neg = find_def(&staged.resolved, &interner, "fueled_neg_rec")?;
    assert!(matches!(
        staged.effects.get(d_neg).map(|e| &e.ending),
        Some(PublishedEndingVerdict::Unproved {
            verify_error: Some(
                TerminationVerifyError::NegativeMuCallNotTotal { .. }
                    | TerminationVerifyError::IndirectCallNotTotal { .. }
            ),
            ..
        })
    ));

    // 4. @fuel(n) calling unproved diverging external callee fails closed upstream in zed-check!
    let d_inf = find_def(&staged.resolved, &interner, "fueled_calls_inf")?;
    assert!(matches!(
        staged.effects.get(d_inf).map(|e| &e.ending),
        Some(PublishedEndingVerdict::Unproved {
            reason: Some(zed_check::CycleWitnessReason::UnprovedCallee { .. }),
            verify_error: None,
        })
    ));
    Ok(())
}

#[test]
fn preallocated_rejects_tuple_lambda_string_range_and_allocating_methods() -> TestRes {
    let src = r#"
@total @preallocated bad_tuple(x: int) -> (int, int) = (x, x);
@total @preallocated bad_lambda(x: int) = (y: int) -> x + y;
@total @preallocated bad_string(x: int) -> Utf8String = "hello";
@total @preallocated bad_range(n: int[0..]) = 0..<n;
@total @preallocated bad_push(xs: [int], v: int) = xs.push(v);
@total @preallocated bad_slice(xs: [int]) = xs.slice(0, 1);
@total @preallocated bad_set(m: Map(int, int), k: int, v: int) = m.set(k, v);
@total @preallocated bad_insert(s: Set(int), v: int) = s.insert(v);

type Pair = #pair(int, int) | #empty;
@total @preallocated ok_unit(x: int) -> () = ();
@total @preallocated ok_match_locals(p: Pair) -> int = match p {
    #empty -> 0,
    #pair(a, b) -> a + b,
};
"#;
    let mut interner = Interner::new();
    let staged = compile_and_publish_rec_effects(FileId(11), src, &mut interner);
    assert!(
        staged.parsed.errors.is_empty(),
        "{:?}",
        staged.parsed.errors
    );

    for name in [
        "bad_tuple",
        "bad_lambda",
        "bad_string",
        "bad_range",
        "bad_push",
        "bad_slice",
        "bad_set",
        "bad_insert",
    ] {
        let d = find_def(&staged.resolved, &interner, name)?;
        assert_eq!(
            staged.effects.verified_static_bytes(d),
            None,
            "{name} allocates on heap and must NOT receive StaticBytes"
        );
        let eff = staged.effects.get(d).ok_or("missing effect")?;
        assert!(
            matches!(
                eff.ending,
                PublishedEndingVerdict::Unproved {
                    verify_error: Some(TerminationVerifyError::PreallocatedHeapAlloc { .. }),
                    ..
                }
            ),
            "{name} expected PreallocatedHeapAlloc rejection, got {:?}",
            eff.ending
        );
    }

    // Empty unit `()` is scalar (not heap-allocated), so ok_unit passes @preallocated!
    let d_unit = find_def(&staged.resolved, &interner, "ok_unit")?;
    assert_eq!(staged.effects.verified_static_bytes(d_unit), Some(32));

    // Match pattern locals `#pair(a, b)` are accounted for: 1 param + 2 pat locals + 1 ret = 64 B!
    let d_match = find_def(&staged.resolved, &interner, "ok_match_locals")?;
    assert_eq!(staged.effects.verified_static_bytes(d_match), Some(64));
    Ok(())
}

#[test]
fn linear_loop_with_unrelated_division_uses_linear_decrease_not_halving() -> TestRes {
    let src = r#"
@total linear_with_div(n: int[0..]) {
    loop {
        initial k = n;
        while k > 0;
        half_n = n div 2;
        k' = k - 1;
    }
}
"#;
    let mut interner = Interner::new();
    let staged = compile_and_publish_rec_effects(FileId(12), src, &mut interner);
    assert!(
        staged.parsed.errors.is_empty(),
        "{:?}",
        staged.parsed.errors
    );
    assert!(!staged.typed.has_errors());

    let d = find_def(&staged.resolved, &interner, "linear_with_div")?;
    assert!(staged.effects.is_verified_always_ends(d));
    let eff = staged.effects.get(d).ok_or("missing effect")?;
    let scc = staged.effects.scc(eff.scc_id).ok_or("missing scc")?;
    let cert = scc.cert.as_ref().ok_or("missing cert")?;
    let TerminationProofWitness::BoundedLoop { loops } = &cert.scc.proof else {
        return Err("expected BoundedLoop witness".into());
    };
    assert_eq!(loops.len(), 1);
    let LoopWitnessKind::NumericVariant { witness, .. } = &loops[0] else {
        return Err("expected NumericVariant witness".into());
    };
    assert!(
        matches!(**witness, NumericEdgeWitness::LinearDecrease { .. }),
        "unrelated `n div 2` in loop body must NOT trigger ConstantHalving, got {witness:?}"
    );
    Ok(())
}

#[test]
fn checked_external_scc_binding_rejects_swapped_members_edges_and_exhaust_atom() -> TestRes {
    let src = r#"
@total @preallocated alpha(x: int) -> int = x + 1;
@total @preallocated beta(x: int) -> int = x + 2;
@fuel(16) fueled(x: int) -> int = x;
"#;
    let mut interner = Interner::new();
    let staged = compile_and_publish_rec_effects(FileId(13), src, &mut interner);
    assert!(staged.parsed.errors.is_empty());
    assert!(!staged.typed.has_errors());

    let d_alpha = find_def(&staged.resolved, &interner, "alpha")?;
    let d_beta = find_def(&staged.resolved, &interner, "beta")?;
    let d_fuel = find_def(&staged.resolved, &interner, "fueled")?;
    let v_alpha = staged.typed.termination_verdict(d_alpha).ok_or("v_alpha")?;
    let v_beta = staged.typed.termination_verdict(d_beta).ok_or("v_beta")?;
    let v_fuel = staged.typed.termination_verdict(d_fuel).ok_or("v_fuel")?;

    let m_beta = TerminationMemberSpec {
        name: "beta".to_owned(),
        param_count: 1,
        own_frame_bytes: 32,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: Vec::new(),
    };
    let cert_for_beta = TerminationCert::new(TerminationSccCert {
        scc_id: 0,
        members: vec![m_beta],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    });

    // 1. Valid cert for `beta` injected into `alpha` MUST fail closed on member name mismatch!
    {
        let mut table = RecEffectsTable::default();
        let mut dag = CompileDag::new();
        publish_external_scc_cert_checked(
            &mut table,
            &mut dag,
            0,
            vec![d_alpha],
            &[v_alpha],
            cert_for_beta.clone(),
            &interner,
        );
        assert!(!table.is_verified_always_ends(d_alpha));
        assert!(matches!(
            table.scc(0).and_then(|s| s.verify_error.as_ref()),
            Some(TerminationVerifyError::SccBindingMismatch { .. })
        ));
    }

    // 2. Swapped verdict DefId (`[d_alpha]` with `[v_beta]`) fails closed!
    {
        let mut table = RecEffectsTable::default();
        let mut dag = CompileDag::new();
        publish_external_scc_cert_checked(
            &mut table,
            &mut dag,
            0,
            vec![d_alpha],
            &[v_beta],
            cert_for_beta,
            &interner,
        );
        assert!(matches!(
            table.scc(0).and_then(|s| s.verify_error.as_ref()),
            Some(TerminationVerifyError::SccBindingMismatch { .. })
        ));
    }

    // 3. Mismatched `exhaust_atom` ("otherAtom" != "fuelExhausted") fails closed!
    let wrong_atom_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 0,
        members: vec![TerminationMemberSpec {
            name: "fueled".to_owned(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::FuelBounded {
            fuel: 16,
            exhaust_atom: "otherAtom".to_owned(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    {
        let mut table = RecEffectsTable::default();
        let mut dag = CompileDag::new();
        publish_external_scc_cert_checked(
            &mut table,
            &mut dag,
            0,
            vec![d_fuel],
            &[v_fuel],
            wrong_atom_cert,
            &interner,
        );
        assert!(matches!(
            table.scc(0).and_then(|s| s.verify_error.as_ref()),
            Some(TerminationVerifyError::SccBindingMismatch { .. })
        ));
    }
    Ok(())
}

#[test]
fn weighted_measures_diverse_guards_loops_methods_and_match_patterns() -> TestRes {
    let src = r#"
struct Box2 { a: int, b: int }
struct Ctr { n: int[0..] }

@total @measure(m + n) m_weighted(m: int[0..], n: int[0..]) -> int =
    if m > 0 { 1 + m_weighted(m - 1, n) } else if n > 0 { 1 + m_weighted(m, n - 1) } else { 0 };

@total @measure(10 - i + j) m_mixed_sign(i: int[0..=10], j: int[0..]) -> int =
    if i < 10 { 1 + m_mixed_sign(i + 1, j) } else if j > 0 { 1 + m_mixed_sign(i, j - 1) } else { 0 };

@total guard_not(n: int) -> int =
    if !(n <= 0) { 1 + guard_not(n - 1) } else { 0 };

@total guard_and(a: int[0..], b: int[0..]) -> int =
    if a > 0 && b > 0 { 1 + guard_and(a - 1, b - 1) } else { 0 };

@total guard_lt_ne_rev(n: int, flag: bool) -> int =
    if flag { 0 } else if n < 1 { 0 } else if 0 == n { 0 } else if n != 0 { 1 + guard_lt_ne_rev(n - 1, false) } else { 0 };

@total guard_rev_eq(n: int[0..]) -> int =
    if 0 == n { 0 } else { 1 + guard_rev_eq(n - 1) };

@total guard_eq_cancel(a: int[0..], b: int[0..], xs: Set(int)) -> int {
    if a < 0 { return 0; };
    if a == a {
        if a == b || 2 * a == 0 || a in xs { 0 } else if a > 0 { 1 + guard_eq_cancel(a - 1, (b + 1) div 2, xs) } else { 0 }
    } else {
        0
    }
}

@total Ctr.drain(k: int[0..]) -> int =
    if k <= 0 { this.n } else { this.drain(k - 1) };

@total loop_ge2_halve(n: int[0..]) {
    loop {
        initial k: int = n;
        while k >= 2;
        k' = k div 2;
    }
}

@total loop_extra_whiles(n: int[0..], ok: bool) {
    loop {
        initial k = n;
        initial aux = 0;
        initial aux2 = 0;
        while ok;
        while k != 0;
        while 0 != k;
        while k > n;
        while k >= 1;
        aux' = n div 2;
        aux2' = n - 1;
        k' = k - 1;
    }
}

@total loop_rev_lt(n: int[0..]) {
    loop {
        initial k = n;
        while 0 < k;
        k' = k - 1;
    }
}

@total loop_rev_le(n: int[0..]) {
    loop {
        initial k = n;
        while 1 <= k;
        k' = k - 1;
    }
}

@total loop_neg_bound(n: int) {
    loop {
        initial k = n;
        while k > -5;
        k' = k - 1;
    }
}

type Tag = #a(int) | #b(int);
type NamedTag = #ok({ k: int, v: int });

@total @preallocated match_all_pats(
    bx: Box2,
    rec: { x: int, y: int },
    pair: (int, int),
    xs: [int],
    tg: Tag,
    nt: NamedTag,
    v: int | bool
) -> int {
    local r1 = match bx { Box2(a:, b: b2) -> a + b2 };
    local r2 = match rec { { x:, y: y2 } -> x + y2 };
    local r3 = match pair { (p1, p2) -> p1 + p2 };
    local r4 = match xs { [only] -> only, [h, ..rest] -> h, _ -> 0 };
    local r5 = match tg { (#a(z) | #b(z)) -> z };
    local r6 = match v { (iv is int) -> iv, _ -> 0 };
    local r7 = match nt { #ok(k:, v: v2) -> k + v2 };
    r1 + r2 + r3 + r4 + r5 + r6 + r7
}
"#;
    let mut interner = Interner::new();
    let staged = compile_and_publish_rec_effects(FileId(13), src, &mut interner);
    assert!(
        staged.parsed.errors.is_empty(),
        "{:?}",
        staged.parsed.errors
    );
    assert!(
        !staged.typed.has_errors(),
        "unexpected diags: {:?}",
        staged
            .typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    for name in [
        "m_weighted",
        "m_mixed_sign",
        "guard_not",
        "guard_and",
        "guard_lt_ne_rev",
        "guard_eq_cancel",
        "drain",
        "loop_ge2_halve",
        "loop_rev_lt",
        "loop_rev_le",
        "loop_neg_bound",
        "match_all_pats",
    ] {
        let d = find_def(&staged.resolved, &interner, name)?;
        assert!(
            staged.effects.is_verified_always_ends(d),
            "{name} expected verified AlwaysEnds, got {:?}",
            staged.effects.get(d)
        );
    }
    let d_mp = find_def(&staged.resolved, &interner, "match_all_pats")?;
    let bytes = staged
        .effects
        .verified_static_bytes(d_mp)
        .ok_or("match_all_pats static_bytes")?;
    assert!(
        bytes >= 128,
        "expected pattern binders accounted in frame bytes, got {bytes}"
    );
    Ok(())
}
