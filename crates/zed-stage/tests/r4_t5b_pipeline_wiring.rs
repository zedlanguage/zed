#![forbid(unsafe_code)]
//! `#1077` regression tests for end-to-end `compile_unit_interleaved` and
//! `zed_check::check_unit` wiring of `@total`, `@preallocated`, `@fuel(n)`,
//! `@measure`, top-level `IndexedDef`, and fail-closed `zed-verify`
//! `RecEffectsTable` publication (`R4-R1-T5b`).

use std::error::Error;

use zed_check::{
    E_GEN_FORWARD_READ, E_PREALLOCATED_UNBOUNDED, E_TOTAL_UNPROVED_TERMINATION, check_unit,
    standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{DefId, ResolvedUnit, resolve_unit};
use zed_span::{FileId, Span};
use zed_stage::rec_effects::reverify_rec_effects_against_zir;
use zed_stage::{PublishedEndingVerdict, StageLimits, compile_unit_interleaved};
use zed_syntax::parse_module;
use zed_verify::termination::build_guarded_linear_decrease_witness;
use zed_verify::{
    AffineMeasure, CombinatorSiteWitness, FarkasCert, FarkasStep, FixHeightWitness, Grade,
    LinearIneq, LinearObligationWitness, LinearProblem, LoopWitnessKind, MeasureCallWitness,
    TermCallEdge, TermSizeEdge, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, TerminationVerifyError, VarDomain, verify_termination_cert_against_zir,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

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

fn has_code(typed: &zed_check::TypedUnit, code: &str) -> bool {
    typed.diags.as_slice().iter().any(|d| d.code == code)
}

fn count_code(typed: &zed_check::TypedUnit, code: &str) -> usize {
    typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == code)
        .count()
}

fn check_source_via_check_unit(source: &str) -> zed_check::TypedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(1), source, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(source),
    )
}

#[test]
fn compile_unit_interleaved_and_check_unit_reject_diverging_total() -> TestRes {
    let src = "@total inf(x: int) -> int = inf(x);\nmain() -> int = 0;\n";

    let typed = check_source_via_check_unit(src);
    assert!(typed.has_errors() && has_code(&typed, E_TOTAL_UNPROVED_TERMINATION));

    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(2), src, &mut interner, StageLimits::default())?;
    assert!(staged.typed.has_errors());
    assert_eq!(count_code(&staged.typed, E_TOTAL_UNPROVED_TERMINATION), 1);
    assert!(staged.elaborated.is_none());
    assert!(staged.residual.is_none());
    let d_inf = find_def(&staged.resolved, &interner, "inf")?;
    assert!(!staged.rec_effects.is_verified_always_ends(d_inf));
    Ok(())
}

#[test]
fn compile_unit_interleaved_and_check_unit_reject_allocating_preallocated() -> TestRes {
    let cases = [
        (
            "bad_tuple",
            "@total @preallocated bad_tuple(x: int) -> (int, int) = (x, x);\n",
        ),
        (
            "bad_lambda",
            "@total @preallocated bad_lambda(x: int) = (y: int) -> x + y;\n",
        ),
        (
            "bad_string",
            "@total @preallocated bad_string(x: int) -> Utf8String = \"hi\";\n",
        ),
        (
            "bad_push",
            "@total @preallocated bad_push(xs: [int], v: int) = xs.push(v);\n",
        ),
        (
            "bad_rec_alloc",
            "@total @preallocated bad_rec_alloc(n: int[0..]) -> [int] = if n == 0 { [] } else { bad_rec_alloc(n - 1).push(n) };\n",
        ),
        (
            "bad_for",
            "@total @preallocated bad_for(n: int[0..]) = for i in 0..<n { i * 2 };\n",
        ),
        (
            "bad_cb",
            "@fuel(16) @preallocated bad_cb(f: (int) -> int, x: int) -> int = f(x);\n",
        ),
    ];
    for (name, src) in cases {
        let mut interner = Interner::new();
        let staged =
            compile_unit_interleaved(FileId(3), src, &mut interner, StageLimits::default())?;
        assert!(
            staged.typed.has_errors() && has_code(&staged.typed, E_PREALLOCATED_UNBOUNDED),
            "{name}: {:?}",
            staged.typed.diags
        );
        assert!(staged.elaborated.is_none());
        let d = find_def(&staged.resolved, &interner, name)?;
        assert_eq!(staged.rec_effects.verified_static_bytes(d), None);
    }

    // Recursive heap-allocating @preallocated is also rejected directly in check_unit.
    let rec_typed = check_source_via_check_unit(cases[4].1);
    assert!(has_code(&rec_typed, E_PREALLOCATED_UNBOUNDED));
    Ok(())
}

#[test]
fn compile_unit_interleaved_enforces_independent_verify_rejection_on_fuel_escalation() -> TestRes {
    let src = r#"
@total @fuel(64) collatz(n: int) -> int | #fuelExhausted =
    if n <= 1 { 0 } else if n mod 2 == 0 { collatz(n div 2) } else { collatz(3 * n + 1) };

@total caller_of_fueled(n: int) -> int | #fuelExhausted = collatz(n);

@preallocated prealloc_caller_of_fueled(n: int) -> int | #fuelExhausted = collatz(n);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(4), src, &mut interner, StageLimits::default())?;
    assert!(staged.typed.has_errors());
    assert_eq!(count_code(&staged.typed, E_TOTAL_UNPROVED_TERMINATION), 1);
    assert!(has_code(&staged.typed, E_PREALLOCATED_UNBOUNDED));
    assert!(staged.elaborated.is_none());
    let d_collatz = find_def(&staged.resolved, &interner, "collatz")?;
    let d_caller = find_def(&staged.resolved, &interner, "caller_of_fueled")?;
    let d_prealloc = find_def(&staged.resolved, &interner, "prealloc_caller_of_fueled")?;
    assert!(matches!(
        staged.rec_effects.get(d_collatz).map(|e| &e.ending),
        Some(PublishedEndingVerdict::FuelBounded { fuel: 64, .. })
    ));
    assert!(!staged.rec_effects.is_verified_always_ends(d_caller));
    assert_eq!(staged.rec_effects.verified_static_bytes(d_prealloc), None);
    Ok(())
}

#[test]
fn compile_unit_interleaved_fails_closed_when_total_lacks_verifiable_cert() -> TestRes {
    let src = r#"
@total @measure(n) log_m(n: int) -> int =
    if n <= 1 { 0 } else { 1 + log_m(n div 2) };

main() -> int = log_m(8);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(8), src, &mut interner, StageLimits::default())?;
    assert!(staged.typed.has_errors() && has_code(&staged.typed, E_TOTAL_UNPROVED_TERMINATION));
    assert!(staged.elaborated.is_none() && staged.residual.is_none());
    let d_log_m = find_def(&staged.resolved, &interner, "log_m")?;
    assert!(!staged.rec_effects.is_verified_always_ends(d_log_m));
    assert!(matches!(
        staged.rec_effects.get(d_log_m).map(|e| &e.ending),
        Some(PublishedEndingVerdict::Unproved {
            verify_error: None,
            ..
        })
    ));
    Ok(())
}

#[test]
fn compile_unit_interleaved_publishes_verified_rec_effects_and_keeps_valid_code_passing() -> TestRes
{
    let src = r#"
@total @preallocated countdown_ok(n: int[0..=1000]) -> int[0..=1000] =
    if n == 0 { 0 } else { countdown_ok(n - 1) };

@total @preallocated bounded_square(x: int[0..=100]) -> int[0..=10000] = x * x;

@total @measure(hi - lo) span_len(lo: int, hi: int) -> int =
    if lo >= hi { 0 } else { 1 + span_len(lo + 1, hi) };

unannotated_rec(n: int) -> int = if n <= 0 { 0 } else { unannotated_rec(n - 1) };

main() -> int = countdown_ok(5) + bounded_square(9) + span_len(1, 4) + unannotated_rec(3);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(5), src, &mut interner, StageLimits::default())?;
    assert!(
        staged.parsed.errors.is_empty(),
        "{:?}",
        staged.parsed.errors
    );
    assert!(
        staged.resolved.errors.is_empty(),
        "{:?}",
        staged.resolved.errors
    );
    assert!(
        !staged.typed.has_errors(),
        "valid @total/@preallocated/unannotated functions must pass: {:?}",
        staged.typed.diags
    );
    assert!(staged.elaborated.is_some());
    assert!(staged.residual.is_some());
    assert!(staged.metrics.max_check_executions <= 1);

    for name in ["countdown_ok", "bounded_square"] {
        let d = find_def(&staged.resolved, &interner, name)?;
        let e = staged.rec_effects.get(d).ok_or("missing effect")?;
        assert!(staged.rec_effects.is_verified_always_ends(d));
        assert!(e.cert_digest.is_some());
        assert_eq!(
            e.verified_report.as_ref().map(|r| r.grade),
            Some(Grade::Proved)
        );
        assert!(staged.rec_effects.verified_static_bytes(d).is_some());
    }

    let d_span = find_def(&staged.resolved, &interner, "span_len")?;
    assert!(staged.rec_effects.is_verified_always_ends(d_span));
    assert!(
        staged
            .rec_effects
            .get(d_span)
            .and_then(|e| e.cert_digest)
            .is_some()
    );
    Ok(())
}

#[test]
fn compile_unit_interleaved_rejects_unbounded_exact_int_preallocated_and_mutated_zir_body()
-> TestRes {
    // 1. `prealloc.zed`-style unconstrained `int * int` and unbounded `tail_sum` MUST be rejected.
    for (name, src) in [
        (
            "square",
            "@total @preallocated square(x: int) -> int = x * x;\nmain() -> int = square(4);\n",
        ),
        (
            "tail_sum",
            "@total @preallocated tail_sum(n: int[0..], acc: int) -> int =\n    if n == 0 { acc } else { tail_sum(n - 1, acc + n) };\n",
        ),
    ] {
        let mut interner = Interner::new();
        let staged =
            compile_unit_interleaved(FileId(9), src, &mut interner, StageLimits::default())?;
        assert!(
            staged.typed.has_errors() && has_code(&staged.typed, E_PREALLOCATED_UNBOUNDED),
            "{name}: {:?}",
            staged.typed.diags
        );
        assert!(staged.elaborated.is_none());
        let d = find_def(&staged.resolved, &interner, name)?;
        assert_eq!(staged.rec_effects.verified_static_bytes(d), None);
    }

    // 2. Mutated ZIR body preserving EXACT SAME SCC names & call adjacency MUST fail closed!
    let ok_src = "@total @preallocated countdown_mut(n: int[0..=100]) -> int[0..=100] =\n    if n == 0 { 0 } else { countdown_mut(n - 1) };\n";
    let mut interner = Interner::new();
    let mut staged =
        compile_unit_interleaved(FileId(10), ok_src, &mut interner, StageLimits::default())?;
    assert!(!staged.typed.has_errors());
    let d_fn = find_def(&staged.resolved, &interner, "countdown_mut")?;
    assert!(staged.rec_effects.is_verified_always_ends(d_fn));
    assert!(staged.rec_effects.verified_static_bytes(d_fn).is_some());

    let mut elab = staged.elaborated.take().ok_or("expected elaborated ZIR")?;
    let mut flipped = 0usize;
    for raw in 0..elab.module.nodes.len() {
        if let Some(node) = elab.module.nodes.get_mut(zed_zir::NodeId(raw as u32))
            && node.kind == zed_zir::NodeKind::Prim(PrimOp::Sub)
        {
            node.kind = zed_zir::NodeKind::Prim(PrimOp::Add);
            flipped += 1;
        }
    }
    assert!(flipped > 0);
    let downgraded = reverify_rec_effects_against_zir(
        &mut staged.rec_effects,
        &elab.module,
        &elab.func_ids,
        &mut staged.typed,
        &interner,
    );
    assert_eq!(downgraded, 1);
    assert!(!staged.rec_effects.is_verified_always_ends(d_fn));
    assert_eq!(staged.rec_effects.verified_static_bytes(d_fn), None);
    assert!(matches!(
        staged.rec_effects.get(d_fn).map(|e| &e.ending),
        Some(PublishedEndingVerdict::Unproved {
            verify_error: Some(TerminationVerifyError::ZirBindingMismatch { .. }),
            ..
        })
    ));
    assert!(has_code(&staged.typed, E_TOTAL_UNPROVED_TERMINATION));
    assert!(has_code(&staged.typed, E_PREALLOCATED_UNBOUNDED));

    // 3. Invalid ZIR module (broken body region) also downgrades fail-closed cleanly!
    let mut int_bad = Interner::new();
    let mut staged_bad =
        compile_unit_interleaved(FileId(11), ok_src, &mut int_bad, StageLimits::default())?;
    let mut elab_bad = staged_bad.elaborated.take().ok_or("elaborated ZIR")?;
    for raw in 0..elab_bad.module.funcs.len() {
        if let Some(f) = elab_bad.module.funcs.get_mut(zed_zir::FuncId(raw as u32)) {
            f.body = zed_zir::RegionId(99_999);
        }
    }
    let down_bad = reverify_rec_effects_against_zir(
        &mut staged_bad.rec_effects,
        &elab_bad.module,
        &elab_bad.func_ids,
        &mut staged_bad.typed,
        &int_bad,
    );
    assert!(down_bad >= 1 && staged_bad.typed.has_errors());
    Ok(())
}

#[test]
fn compile_unit_interleaved_verifies_loops_fix_and_euler_fold_against_zir() -> TestRes {
    let src = r#"
type Chain(A) = #nil | #cons(A, Chain(A));
@total gen_countdown(n: int[0..]) -> int = { s = loop { initial .k = n; while k > 0; k' = k - 1; }; s.k };
@total gen_two_var(n: int[0..]) -> int = { s = loop { initial a = n; initial .b = 0; while a >= 1; a' = a - 1; b' = b + 1; }; s.b };
@total gen_le(n: int[0..]) -> int = { s = loop { initial .k = n; while 1 <= k; k' = k - 1; }; s.k };
@total gen_halve(n: int[0..]) -> int = { s = loop { initial .k = n; while k > 0; k' = k div 2; }; s.k };
@total gen_halve_ge(n: int[0..]) -> int = { s = loop { initial .k = n; while k >= 1; k' = k div 2; }; s.k };
@total fix_lattice(extra: Set(int)) -> Set(int) = { s = loop { initial .acc = Set(); acc' = acc.union(extra); until acc' == acc; }; s.acc };
@total sum_chain(xs: Chain(int)) -> int { xs.fold((n: #nil | #cons(int, int)) -> match n { #nil -> 0, #cons(v, acc) -> v + acc }) }
@total @measure(10 - i) up_eq(i: int[0..=10]) -> int = if i >= 10 { 0 } else { up_eq(i + 1) };
@total half_bounded(n: int[0..=100]) -> int = if n <= 1 { 0 } else { half_bounded(n div 2) };
@fuel(8) fuel_loop(n: int) -> int | #fuelExhausted = { s = loop { initial .k = n; while k > 0; k' = k + 1; }; s.k };
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(12), src, &mut interner, StageLimits::default())?;
    assert!(
        !staged.typed.has_errors(),
        "real loop/fix/euler-fold/@total unit must pass ZIR-bound verification: {:?}",
        staged.typed.diags
    );
    assert!(staged.elaborated.is_some());
    for name in [
        "gen_countdown",
        "gen_two_var",
        "gen_le",
        "gen_halve",
        "gen_halve_ge",
        "fix_lattice",
        "sum_chain",
        "up_eq",
        "half_bounded",
    ] {
        let d = find_def(&staged.resolved, &interner, name)?;
        assert!(
            staged.rec_effects.is_verified_always_ends(d),
            "expected `{name}` verified AlwaysEnds against ZIR"
        );
    }
    let fuel_d = find_def(&staged.resolved, &interner, "fuel_loop")?;
    assert!(!staged.rec_effects.is_verified_always_ends(fuel_d));

    // Exercise explicit FuncId mismatch paths on ZirTerminationContext::verify_cert_for_funcs.
    let elab = staged.elaborated.as_ref().ok_or("elaborated")?;
    let ctx = zed_verify::ZirTerminationContext::new(&elab.module, &interner)?;
    let scc0 = staged.rec_effects.sccs.first().ok_or("scc0")?;
    let cert0 = zed_verify::decode_termination_cert(scc0.encoded_cert.as_deref().ok_or("cert0")?)?;
    let empty_c = zed_verify::VerifiedCalleeContext::new();
    let empty_u = zed_hash::FastHashSet::default();
    assert!(
        ctx.verify_cert_for_funcs(&cert0, &[], &empty_c, &empty_u)
            .is_err()
    );
    assert!(
        ctx.verify_cert_for_funcs(&cert0, &[zed_zir::FuncId(99_999)], &empty_c, &empty_u)
            .is_err()
    );
    let mut wrong_cert = cert0.scc.clone();
    wrong_cert.members[0].name = "other_name".to_owned();
    let f0 = *elab.func_ids.get(scc0.members[0]).ok_or("fid0")?;
    assert!(
        ctx.verify_cert_for_funcs(
            &zed_verify::TerminationCert::new(wrong_cert),
            &[f0],
            &empty_c,
            &empty_u
        )
        .is_err()
    );
    let mut dup_scc = cert0.scc.clone();
    let mut m_dup = dup_scc.members[0].clone();
    m_dup.name = "second_member".to_owned();
    dup_scc.members.push(m_dup);
    assert!(
        ctx.verify_cert_for_funcs(
            &zed_verify::TerminationCert::new(dup_scc),
            &[f0, f0],
            &empty_c,
            &empty_u
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn total_loops_carrying_a_container_are_verified_through_array_make_state() -> TestRes {
    // A loop whose state holds a container packs a fresh `ArrayMake` each step; the
    // termination checker must read the next-step counter through it.
    let ok = "@total gen_vec(n: int[0..]) -> int = { s = loop { initial .k = n; \
              initial .xs: [int] = []; while k > 0; k' = k - 1; xs' = xs.push(k); }; s.xs.len };\n";
    let stage = |src: &str| {
        let mut interner = Interner::new();
        compile_unit_interleaved(FileId(13), src, &mut interner, StageLimits::default())
    };
    let staged_ok = stage(ok)?;
    assert!(!staged_ok.typed.has_errors(), "{:?}", staged_ok.typed.diags);
    for step in ["k' = k + 1;", "k' = k;"] {
        let staged = stage(&ok.replace("k' = k - 1;", step))?;
        assert!(
            has_code(&staged.typed, E_TOTAL_UNPROVED_TERMINATION),
            "{step}"
        );
    }
    Ok(())
}

#[test]
fn compile_unit_interleaved_checks_top_level_indexed_defs() -> TestRes {
    let ok_src = "fib[i in 0..<4] = fib[i - 1] + fib[i - 2] with fib[-1] = 1, fib[-2] = 0;\n";
    let mut int_ok = Interner::new();
    let ok_staged =
        compile_unit_interleaved(FileId(6), ok_src, &mut int_ok, StageLimits::default())?;
    assert!(
        !ok_staged.typed.has_errors(),
        "valid top-level IndexedDef must pass: {:?}",
        ok_staged.typed.diags
    );

    let bad_src = "bad[i in 0..<4] = bad[i + 1] with bad[-1] = 0;\n";
    let mut int_bad = Interner::new();
    let bad_staged =
        compile_unit_interleaved(FileId(7), bad_src, &mut int_bad, StageLimits::default())?;
    assert!(
        has_code(&bad_staged.typed, E_GEN_FORWARD_READ),
        "{:?}",
        bad_staged.typed.diags
    );
    Ok(())
}

fn int_iv(lo: Option<i64>, hi: Option<i64>) -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval {
            lo: lo.map(Int::from),
            hi: hi.map(Int::from),
        })),
        ..EdgeFact::default()
    }
}

fn member_spec(name: &str, param_count: u32) -> TerminationMemberSpec {
    TerminationMemberSpec {
        name: name.to_owned(),
        param_count,
        own_frame_bytes: 16,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: Vec::new(),
    }
}

fn simple_cert(
    name: &str,
    params: u32,
    edges: Vec<TermCallEdge>,
    proof: TerminationProofWitness,
    prealloc: bool,
) -> TerminationCert {
    TerminationCert::new(TerminationSccCert {
        scc_id: 90,
        members: vec![member_spec(name, params)],
        call_edges: edges,
        proof,
        claim_preallocated: prealloc,
        claimed_static_bytes: prealloc.then_some(16),
    })
}

fn check_arith_case(
    interner: &mut Interner,
    nm: &str,
    in_f: EdgeFact,
    op: PrimOp,
    rhs_c: Option<i64>,
    out_f: EdgeFact,
    expect_ok: bool,
) -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (_, bd, ps) = b.begin_function(interner.intern(nm), &[ParamSpec::new(in_f)], true, sp)?;
    let res = if let Some(rc) = rhs_c {
        let (_, rv) = b.emit_const(bd, ConstVal::Int(Int::from(rc)), int_f, sp)?;
        b.emit_prim(bd, op, &[ps[0], rv], out_f, sp)?.1
    } else if matches!(op, PrimOp::Add) {
        b.emit_prim(bd, op, &[ps[0], ps[0]], out_f, sp)?.1
    } else {
        b.emit_prim(bd, op, &[ps[0]], out_f, sp)?.1
    };
    b.set_region_results(bd, &[res])?;
    let cert = simple_cert(nm, 1, Vec::new(), TerminationProofWitness::Acyclic, true);
    assert_eq!(
        verify_termination_cert_against_zir(&cert, &b.finish(), interner).is_ok(),
        expect_ok,
        "arith case {nm}"
    );
    Ok(())
}

fn farkas_w(
    vars: usize,
    premises: Vec<LinearIneq>,
    goal: LinearIneq,
    idx: u32,
) -> LinearObligationWitness {
    LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int; vars],
            premises,
            goal: Some(goal),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(idx),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    }
}

#[test]
fn zir_verifier_covers_affine_arith_bounds_theta_and_euler_negatives() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let unk_f = EdgeFact::unknown();
    let mut interner = Interner::new();
    let ps_i = [ParamSpec::new(int_f.clone())];
    let rf_i = std::slice::from_ref(&int_f);
    let bi_f = [bool_f.clone(), int_f.clone()];

    // 1. Affine diamond DAG add_mult (same key + zero cancel) & Div by affine const (1 + 1).
    let mut b_aff = ModuleBuilder::new();
    let c010 = int_iv(Some(0), Some(10));
    let (_, ab, ap) = b_aff.begin_function(
        interner.intern("aff_dag"),
        &[ParamSpec::new(c010.clone())],
        true,
        sp,
    )?;
    let (_, c1) = b_aff.emit_const(ab, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, xp1) = b_aff.emit_prim(ab, PrimOp::Add, &[ap[0], c1], int_f.clone(), sp)?;
    let (_, dbl) = b_aff.emit_prim(ab, PrimOp::Add, &[xp1, xp1], int_f.clone(), sp)?;
    let (_, zero) = b_aff.emit_prim(ab, PrimOp::Sub, &[xp1, xp1], int_f.clone(), sp)?;
    let (_, two) = b_aff.emit_prim(ab, PrimOp::Add, &[c1, c1], int_f.clone(), sp)?;
    let (_, half) = b_aff.emit_prim(ab, PrimOp::Div, &[ap[0], two], int_f.clone(), sp)?;
    let (_, z2) = b_aff.emit_prim(ab, PrimOp::Add, &[dbl, zero], int_f.clone(), sp)?;
    let (_, out) = b_aff.emit_prim(ab, PrimOp::Add, &[z2, half], int_f.clone(), sp)?;
    b_aff.set_region_results(ab, &[out])?;
    let c_aff = simple_cert(
        "aff_dag",
        1,
        Vec::new(),
        TerminationProofWitness::Acyclic,
        true,
    );
    assert!(verify_termination_cert_against_zir(&c_aff, &b_aff.finish(), &interner).is_ok());

    // 2. Exact i64 arith overflow & positive Abs / negative Pow / open-interval / unknown-out F64.
    let i_min0 = int_iv(Some(i64::MIN), Some(0));
    let i_max = int_iv(Some(i64::MAX), Some(i64::MAX));
    let i_1k = int_iv(Some(1000), Some(1000));
    let cases = [
        (
            "neg_ovf",
            i_min0.clone(),
            PrimOp::Neg,
            None,
            int_f.clone(),
            false,
        ),
        (
            "abs_pos",
            int_iv(Some(1), Some(5)),
            PrimOp::Abs,
            None,
            int_f.clone(),
            true,
        ),
        ("abs_ovf", i_min0, PrimOp::Abs, None, int_f.clone(), false),
        ("add_ovf", i_max, PrimOp::Add, Some(1), int_f.clone(), false),
        ("pow_ovf", i_1k, PrimOp::Pow, Some(20), int_f.clone(), false),
        (
            "pow_neg",
            int_iv(Some(-2), Some(2)),
            PrimOp::Pow,
            Some(3),
            int_f.clone(),
            true,
        ),
        (
            "pow_neg_exp",
            int_iv(Some(2), Some(2)),
            PrimOp::Pow,
            Some(-1),
            int_f.clone(),
            false,
        ),
        (
            "open_add",
            int_iv(Some(0), None),
            PrimOp::Add,
            Some(1),
            int_f.clone(),
            false,
        ),
        ("unk_f64", f64_f, PrimOp::Add, None, unk_f.clone(), true),
    ];
    for (nm, in_f, op, rhs_c, out_f, ok) in cases {
        check_arith_case(&mut interner, nm, in_f, op, rhs_c, out_f, ok)?;
    }

    // 3. Forged return_lo & forged param_hi / negative-coeff affine / unknown arg rejected by GFP.
    let lo0 = int_iv(Some(0), None);
    for (nm, mode) in [
        ("gfp_ret_neg", 0u8),
        ("gfp_neg_coeff", 1),
        ("gfp_unk_arg", 2),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, bd, ps) = b.begin_function(
            interner.intern(nm),
            &[ParamSpec::new(c010.clone())],
            true,
            sp,
        )?;
        let (_, z0) = b.emit_const(bd, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, cond) = b.emit_prim(bd, PrimOp::Le, &[ps[0], z0], bool_f.clone(), sp)?;
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, cneg) = b.emit_const(bt, ConstVal::Int(Int::from(-1)), lo0.clone(), sp)?;
        let rv_t = if mode == 0 {
            cneg
        } else {
            b.emit_prim(bt, PrimOp::Mul, &[ps[0], cneg], lo0.clone(), sp)?
                .1
        };
        b.set_region_results(bt, &[rv_t])?;
        let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c1) = b.emit_const(bf, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, arg) = match mode {
            0 => b.emit_prim(bf, PrimOp::Add, &[ps[0], c1], c010.clone(), sp)?,
            1 => b.emit_prim(bf, PrimOp::Sub, &[c1, ps[0]], c010.clone(), sp)?,
            _ => b.emit_prim(bf, PrimOp::Mul, &[ps[0], ps[0]], c010.clone(), sp)?,
        };
        let (_, call_outs) = b.emit_apply(
            bf,
            ApplyTarget::Direct(fid),
            &[arg],
            std::slice::from_ref(&lo0),
            sp,
        )?;
        b.set_region_results(bf, &[call_outs[0]])?;
        let (_, g_outs) = b.emit_gamma(bd, cond, &[], &[bf, bt], std::slice::from_ref(&lo0), sp)?;
        b.set_region_results(bd, &[g_outs[0]])?;
        let edge = TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: zed_verify::TermSizeRel::Strict,
                origin: zed_verify::TermEdgeOrigin::NumericDiff,
            }],
            is_tail_call: false,
            numeric_witnesses: vec![zed_verify::SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: build_guarded_linear_decrease_witness(
                    &Int::zero(),
                    &Int::one(),
                    &Int::one(),
                ),
            }],
        };
        let proof = TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        };
        let cert = simple_cert(nm, 1, vec![edge], proof, false);
        assert!(verify_termination_cert_against_zir(&cert, &b.finish(), &interner).is_err());
    }

    // 3b. Valid upper-bound `i != 10` tightening (`i in [0..=10], i != 10 => i <= 9`) in GFP.
    let mut b_ub = ModuleBuilder::new();
    let (ub_fid, ub_b, ub_p) = b_ub.begin_function(
        interner.intern("up_neq_ub"),
        &[ParamSpec::new(c010)],
        true,
        sp,
    )?;
    let (_, c10) = b_ub.emit_const(ub_b, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, eq10) = b_ub.emit_prim(ub_b, PrimOp::Eq, &[ub_p[0], c10], bool_f.clone(), sp)?;
    let (bt_u, _) = b_ub.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z_u) = b_ub.emit_const(bt_u, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b_ub.set_region_results(bt_u, &[z_u])?;
    let (bf_u, _) = b_ub.create_region(RegionKind::GammaBranch, &[])?;
    let (_, one_u) = b_ub.emit_const(bf_u, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, inc_u) = b_ub.emit_prim(bf_u, PrimOp::Add, &[ub_p[0], one_u], int_f.clone(), sp)?;
    let (_, ao_u) = b_ub.emit_apply(bf_u, ApplyTarget::Direct(ub_fid), &[inc_u], rf_i, sp)?;
    b_ub.set_region_results(bf_u, &[ao_u[0]])?;
    let (_, go_u) = b_ub.emit_gamma(ub_b, eq10, &[], &[bf_u, bt_u], rf_i, sp)?;
    b_ub.set_region_results(ub_b, &[go_u[0]])?;
    let ub_edge = TermCallEdge {
        caller: 0,
        callee: 0,
        edges: Vec::new(),
        is_tail_call: true,
        numeric_witnesses: Vec::new(),
    };
    let ub_floor = farkas_w(
        1,
        vec![LinearIneq::from_pairs(&[(0, 1)], 9)],
        LinearIneq::from_pairs(&[(0, 1)], 10),
        0,
    );
    let ub_dec = farkas_w(
        2,
        vec![
            LinearIneq::from_pairs(&[(0, -1), (1, 1)], 1),
            LinearIneq::from_pairs(&[(0, 1), (1, -1)], -1),
        ],
        LinearIneq::from_pairs(&[(0, 1), (1, -1)], -1),
        1,
    );
    let ub_proof = TerminationProofWitness::ExplicitMeasure {
        member_measures: vec![AffineMeasure {
            terms: vec![(0, Int::from(-1))],
            constant: Int::from(10),
        }],
        call_witnesses: vec![MeasureCallWitness {
            call_edge_idx: 0,
            floor: ub_floor,
            decrease: ub_dec,
        }],
    };
    let ub_cert = simple_cert("up_neq_ub", 1, vec![ub_edge], ub_proof, false);
    assert!(verify_termination_cert_against_zir(&ub_cert, &b_ub.finish(), &interner).is_ok());

    // 3c. Multi-member GFP: param passthrough `y`, IntraCall without ret_lo, unbounded arg eval.
    let mut b_gfp2 = ModuleBuilder::new();
    let g2_ps = [
        ParamSpec::new(int_iv(Some(0), Some(10))),
        ParamSpec::new(int_f.clone()),
    ];
    let (g2_f, fb2, fp2) = b_gfp2.begin_function(interner.intern("gfp_f"), &g2_ps, true, sp)?;
    let (g2_g, gb2, gp2) = b_gfp2.begin_function(interner.intern("gfp_g"), &g2_ps, true, sp)?;
    let (_, one2) = b_gfp2.emit_const(fb2, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, zp1) = b_gfp2.emit_prim(fb2, PrimOp::Add, &[fp2[1], one2], int_f.clone(), sp)?;
    let (_, cf2) = b_gfp2.emit_apply(
        fb2,
        ApplyTarget::Direct(g2_g),
        &[zp1, fp2[0]],
        std::slice::from_ref(&lo0),
        sp,
    )?;
    b_gfp2.set_region_results(fb2, &[cf2[0]])?;
    let (_, cg2) =
        b_gfp2.emit_apply(gb2, ApplyTarget::Direct(g2_f), &[gp2[0], gp2[1]], rf_i, sp)?;
    b_gfp2.set_region_results(gb2, &[cg2[0]])?;
    let g2_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 91,
        members: vec![member_spec("gfp_f", 2), member_spec("gfp_g", 2)],
        call_edges: vec![
            TermCallEdge {
                caller: 0,
                callee: 1,
                edges: Vec::new(),
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            },
            TermCallEdge {
                caller: 1,
                callee: 0,
                edges: Vec::new(),
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            },
        ],
        proof: TerminationProofWitness::FuelBounded {
            fuel: 4,
            exhaust_atom: "fuelExhausted".to_owned(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert!(verify_termination_cert_against_zir(&g2_cert, &b_gfp2.finish(), &interner).is_ok());

    // 4. Theta edge cases: Const(false) exit + misc non-FixEq/Div/Array preds, PrimOp::And,
    //    PrimOp::Ne FixEq + chained SetUnion + Gamma arr_writes, and 9-deep Gamma path_overflow.
    let mut b_empty = ModuleBuilder::new();
    let (_, eb, ep) = b_empty.begin_function(
        interner.intern("theta_zero_exit"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(unk_f.clone())],
        true,
        sp,
    )?;
    let (tb0, tp0) = b_empty.create_region(RegionKind::ThetaBody, &ps_i)?;
    let (_, c0e) = b_empty.emit_const(tb0, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, c2e) = b_empty.emit_const(tb0, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let _ = b_empty.emit_prim(tb0, PrimOp::Eq, &[tp0[0], c2e], bool_f.clone(), sp)?;
    let (_, d2e) = b_empty.emit_prim(tb0, PrimOp::Div, &[tp0[0], c2e], int_f.clone(), sp)?;
    let _ = b_empty.emit_prim(tb0, PrimOp::Lt, &[d2e, c2e], bool_f.clone(), sp)?;
    let _ = b_empty.emit_prim(tb0, PrimOp::Ge, &[d2e, c0e], bool_f.clone(), sp)?;
    let _ = b_empty.emit_prim(tb0, PrimOp::ArrayGet, &[ep[1], c0e], unk_f.clone(), sp)?;
    let _ = b_empty.emit_prim(tb0, PrimOp::ArrayGet, &[tp0[0], tp0[0]], unk_f.clone(), sp)?;
    let _ = b_empty.emit_prim(
        tb0,
        PrimOp::ArraySet,
        &[ep[1], c0e, tp0[0]],
        unk_f.clone(),
        sp,
    )?;
    let (_, cf) = b_empty.emit_const(tb0, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b_empty.set_region_results(tb0, &[cf, tp0[0]])?;
    let (_, to0) = b_empty.emit_theta(eb, tb0, &[ep[0]], rf_i, sp)?;
    b_empty.set_region_results(eb, &[to0[0]])?;
    let w_dec = LoopWitnessKind::NumericVariant {
        initialized: true,
        not_shadowed: true,
        floor_bound: Int::zero(),
        witness: Box::new(build_guarded_linear_decrease_witness(
            &Int::zero(),
            &Int::one(),
            &Int::one(),
        )),
    };
    let c_empty = simple_cert(
        "theta_zero_exit",
        2,
        Vec::new(),
        TerminationProofWitness::BoundedLoop { loops: vec![w_dec] },
        false,
    );
    assert!(verify_termination_cert_against_zir(&c_empty, &b_empty.finish(), &interner).is_ok());

    let mut b_and = ModuleBuilder::new();
    let (_, ab2, ap2) =
        b_and.begin_function(interner.intern("theta_and_outer"), &ps_i, true, sp)?;
    let (_, z0) = b_and.emit_const(ab2, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (tb1, tp1) = b_and.create_region(RegionKind::ThetaBody, &ps_i)?;
    let (_, c1) = b_and.emit_const(tb1, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, lt_n) = b_and.emit_prim(tb1, PrimOp::Lt, &[tp1[0], ap2[0]], bool_f.clone(), sp)?;
    let (_, ge_0) = b_and.emit_prim(tb1, PrimOp::Ge, &[tp1[0], z0], bool_f.clone(), sp)?;
    let (_, both) = b_and.emit_prim(tb1, PrimOp::And, &[lt_n, ge_0], bool_f.clone(), sp)?;
    let (_, nxt) = b_and.emit_prim(tb1, PrimOp::Add, &[tp1[0], c1], int_f.clone(), sp)?;
    b_and.set_region_results(tb1, &[both, nxt])?;
    let (_, to1) = b_and.emit_theta(ab2, tb1, &[z0], rf_i, sp)?;
    b_and.set_region_results(ab2, &[to1[0]])?;
    let fin_for = TerminationProofWitness::BoundedLoop {
        loops: vec![LoopWitnessKind::FiniteFor {
            domain_is_finite: true,
        }],
    };
    let c_and = simple_cert("theta_and_outer", 1, Vec::new(), fin_for.clone(), false);
    assert!(verify_termination_cert_against_zir(&c_and, &b_and.finish(), &interner).is_ok());

    let mut b_fix = ModuleBuilder::new();
    let fp_specs = [
        ParamSpec::new(unk_f.clone()),
        ParamSpec::new(bool_f.clone()),
    ];
    let (_, fb, fp) = b_fix.begin_function(interner.intern("theta_fix_ne"), &fp_specs, true, sp)?;
    let (_, arr0) = b_fix.emit_prim(fb, PrimOp::ArrayMake, &[fp[0]], unk_f.clone(), sp)?;
    let (tb2, tp2) =
        b_fix.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk_f.clone())])?;
    let (_, i0) = b_fix.emit_const(tb2, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, cur) = b_fix.emit_prim(tb2, PrimOp::ArrayGet, &[tp2[0], i0], unk_f.clone(), sp)?;
    let (_, u1) = b_fix.emit_prim(tb2, PrimOp::SetUnion, &[cur, fp[0]], unk_f.clone(), sp)?;
    let (_, u2) = b_fix.emit_prim(tb2, PrimOp::SetUnion, &[u1, fp[0]], unk_f.clone(), sp)?;
    let (_, arr1) = b_fix.emit_prim(tb2, PrimOp::ArraySet, &[tp2[0], i0, u2], unk_f.clone(), sp)?;
    let (_, neq) = b_fix.emit_prim(tb2, PrimOp::Ne, &[cur, u2], bool_f.clone(), sp)?;
    let g_specs = [
        ParamSpec::new(bool_f.clone()),
        ParamSpec::new(unk_f.clone()),
    ];
    let (g0, gp0) = b_fix.create_region(RegionKind::GammaBranch, &g_specs)?;
    b_fix.set_region_results(g0, &[gp0[0], gp0[1]])?;
    let (g1, gp1) = b_fix.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (_, cf2) = b_fix.emit_const(g1, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b_fix.set_region_results(g1, &[cf2, gp1[1]])?;
    let (_, go) = b_fix.emit_gamma(
        tb2,
        fp[1],
        &[neq, arr1],
        &[g0, g1],
        &[bool_f.clone(), unk_f.clone()],
        sp,
    )?;
    b_fix.set_region_results(tb2, &[go[0], go[1]])?;
    let (_, to2) = b_fix.emit_theta(fb, tb2, &[arr0], &[unk_f], sp)?;
    b_fix.set_region_results(fb, &[to2[0]])?;
    let fix_p = TerminationProofWitness::BoundedLoop {
        loops: vec![LoopWitnessKind::FiniteFix {
            height: FixHeightWitness::InvariantJoin {
                invariant_operands: 1,
            },
        }],
    };
    let c_fix = simple_cert("theta_fix_ne", 2, Vec::new(), fix_p, false);
    assert!(verify_termination_cert_against_zir(&c_fix, &b_fix.finish(), &interner).is_ok());

    let mut b_ovf = ModuleBuilder::new();
    let (_, ob, op) = b_ovf.begin_function(
        interner.intern("theta_ovf"),
        &[ParamSpec::new(bool_f.clone())],
        true,
        sp,
    )?;
    let (_, z_ovf) = b_ovf.emit_const(ob, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (tb3, tp3) = b_ovf.create_region(RegionKind::ThetaBody, &ps_i)?;
    let mut regs = vec![(tb3, tp3[0])];
    for _ in 0..9 {
        let mut next_regs = Vec::with_capacity(regs.len() * 2);
        for (r, v) in regs {
            let (b0, p0) = b_ovf.create_region(RegionKind::GammaBranch, &ps_i)?;
            let (b1, p1) = b_ovf.create_region(RegionKind::GammaBranch, &ps_i)?;
            let (_, go) = b_ovf.emit_gamma(r, op[0], &[v], &[b0, b1], &bi_f, sp)?;
            b_ovf.set_region_results(r, &[go[0], go[1]])?;
            next_regs.push((b0, p0[0]));
            next_regs.push((b1, p1[0]));
        }
        regs = next_regs;
    }
    for (r, v) in regs {
        let (_, cf) = b_ovf.emit_const(r, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b_ovf.set_region_results(r, &[cf, v])?;
    }
    let (_, to3) = b_ovf.emit_theta(ob, tb3, &[z_ovf], rf_i, sp)?;
    b_ovf.set_region_results(ob, &[to3[0]])?;
    let c_ovf = simple_cert("theta_ovf", 1, Vec::new(), fin_for, false);
    assert!(verify_termination_cert_against_zir(&c_ovf, &b_ovf.finish(), &interner).is_err());

    // 5. Negative Euler-driver checks: exported fold, 1-param fold, and self-recursive fold rejected.
    for (exported, arity, self_rec) in [(true, 2usize, false), (false, 1, false), (false, 2, true)]
    {
        let mut be = ModuleBuilder::new();
        let params: Vec<ParamSpec> = (0..arity).map(|_| ParamSpec::new(int_f.clone())).collect();
        let (dfid, db, dp) = be.begin_function(interner.intern("fold"), &params, exported, sp)?;
        if self_rec {
            let (_, ao) = be.emit_apply(db, ApplyTarget::Direct(dfid), &dp, rf_i, sp)?;
            be.set_region_results(db, &[ao[0]])?;
        } else {
            be.set_region_results(db, &[dp[0]])?;
        }
        let (ufid, ub, up) = be.begin_function(interner.intern("caller"), &ps_i, true, sp)?;
        let args: Vec<_> = (0..arity).map(|_| up[0]).collect();
        let (_, ao) = be.emit_apply(ub, ApplyTarget::Direct(dfid), &args, rf_i, sp)?;
        be.set_region_results(ub, &[ao[0]])?;
        let m = be.finish();
        let ctx = zed_verify::ZirTerminationContext::new(&m, &interner)?;
        let proof = TerminationProofWitness::FiniteCombinator {
            sites: vec![CombinatorSiteWitness {
                is_finite_receiver: true,
                body_is_total: true,
            }],
        };
        let cert = simple_cert("caller", 1, Vec::new(), proof, false);
        let empty_c = zed_verify::VerifiedCalleeContext::new();
        let known: zed_hash::FastHashSet<_> = [ufid].into_iter().collect();
        assert!(
            ctx.verify_cert_for_funcs(&cert, &[ufid], &empty_c, &known)
                .is_err()
        );
    }
    Ok(())
}
