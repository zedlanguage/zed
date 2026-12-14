//! Unit tests for `decides_wire` and `decides_wire::register` covering post-`mix`
//! quiescence enforcement, monoid/comm-monoid/poly-eq `@decides` strategies,
//! Layer-3 `#chain` `ProofKernel` replay, and `#reflect` error paths.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::theories::{
    ChainDerivation, ChainLinkKind, ChainRelation, ChainStep, TheoryEvidenceGrade, TheoryExpr,
    TheoryLaw, TheoryLawKind, VerifiedChain,
};
use zed_check::theories_wire::WiredChainEntry;
use zed_intern::Interner;
use zed_span::{FileId, Span};

use crate::{StageLimits, compile_unit_interleaved};

use super::register::is_left_identity_law;
use super::{
    E_DECIDES_KERNEL_CHAIN, E_DECIDES_REFLECT_FAILED, E_DECIDES_STAGE_REJECTED, run_unit_decides,
};

type TestRes = Result<(), Box<dyn Error>>;

fn has_code(unit: &crate::StagedUnit, code: &str) -> bool {
    unit.typed.diags.as_slice().iter().any(|d| d.code == code)
}

#[test]
fn decides_wire_monoid_comm_monoid_poly_and_reflect_paths() -> TestRes {
    // 1. Full valid Semigroup/Monoid/CommMonoid + flipped-side left_id + MonoidFlatten + CommMonoidSort
    //    + PolyEq (with empty theory) + explicit theory: in #reflect + #chain with theory: and #hyp.
    let src = r#"
@theory
interface Semi(T) {
    op: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = op(op(a, b), c) == op(a, op(b, c)),
}

@theory
interface FlipMon(T) {
    import Semi(T),
    zero: T,
    law lid(a: T) = a == op(zero, a),
    law rid(a: T) = op(a, zero) == a,
}

@theory
interface CMon(T) {
    import FlipMon(T),
    law comm(a: T, b: T) = op(a, b) == op(b, a),
}

@decides(theory: "Semi", strategy: #monoid_flatten)
norm_semi(x: int) -> bool = x == x;

@decides(theory: "FlipMon", strategy: #monoid_flatten, op: "op", identity: "zero")
norm_mon(x: int) -> bool = x == x;

@decides(theory: "CMon", strategy: #comm_monoid_sort)
norm_cmon(x: int) -> bool = x == x;

@decides(strategy: #poly_eq)
norm_poly_free(x: int) -> bool = x == x;

law refl_poly(a: int) = a + 0 == a proof {
    #reflect("norm_poly_free", theory: "CMon")
}

op(a: int, b: int) -> int = a + b;

law chain_with_theory(a: int, b: int) = op(a, b) == op(b, a) proof {
    #chain(
        theory: "CMon",
        claims: [op(a, b), op(b, a)],
        steps: [#use("comm", a, b)]
    )
}

law chain_hyp(a: int) = a == a proof {
    #chain(
        hyps: [a == a],
        claims: [a, a],
        steps: [#hyp]
    )
}

main() -> int = 1;
"#;
    let mut syms = Interner::new();
    let mut unit = compile_unit_interleaved(FileId(0), src, &mut syms, StageLimits::default())?;
    let dec = unit
        .staging
        .decides
        .as_deref()
        .ok_or_else(|| format!("missing DecidesWireSummary; diags={:?}", unit.typed.diags))?;
    assert_eq!(dec.registered_normalizers.len(), 4);
    assert!(!dec.sealed_chains.is_empty());

    // 2. Non-quiescent unit (residual == None) with decides_decls emits E_DECIDES_STAGE_REJECTED.
    unit.residual = None;
    unit.typed.diags = zed_diag::DiagBag::new();
    run_unit_decides(&mut unit, &mut syms, StageLimits::default());
    assert!(has_code(&unit, E_DECIDES_STAGE_REJECTED));

    // 3. Non-quiescent unit with empty decides_decls & reflect_goals returns quietly.
    if let Some(th) = unit.typed.theories.as_deref_mut() {
        th.decides_decls.clear();
        th.reflect_goals.clear();
    }
    unit.typed.diags = zed_diag::DiagBag::new();
    run_unit_decides(&mut unit, &mut syms, StageLimits::default());
    assert!(!has_code(&unit, E_DECIDES_STAGE_REJECTED));

    // 4. Unit with no theories takes O(1) early return.
    unit.typed.theories = None;
    run_unit_decides(&mut unit, &mut syms, StageLimits::default());
    assert!(unit.typed.diags.is_empty());
    Ok(())
}

#[test]
fn decides_wire_register_and_chain_error_paths_fail_closed() -> TestRes {
    // Rejects: unregistered theory, monoid without theory, missing binary op,
    // missing assoc law, missing comm law, unknown #reflect target.
    let src = r#"
@theory
interface NoBinOp(T) {
    unit_c: T,
    law triv(a: T) = a == a,
}

@theory
interface NoAssoc(T) {
    f: (T, T) -> T,
    law comm_only(a: T, b: T) = f(a, b) == f(b, a),
}

@theory
interface NoComm(T) {
    g: (T, T) -> T,
    law assoc_only(a: T, b: T, c: T) = g(g(a, b), c) == g(a, g(b, c)),
}

@decides(theory: "GhostTheory", strategy: #poly_eq)
bad_ghost(x: int) -> bool = x == x;

@decides(strategy: #monoid_flatten)
bad_no_theory(x: int) -> bool = x == x;

@decides(theory: "NoBinOp", strategy: #monoid_flatten)
bad_no_binop(x: int) -> bool = x == x;

@decides(theory: "NoAssoc", strategy: #monoid_flatten)
bad_no_assoc(x: int) -> bool = x == x;

@decides(theory: "NoComm", strategy: #comm_monoid_sort)
bad_no_comm(x: int) -> bool = x == x;

@decides(strategy: #poly_eq)
dup_norm(x: int) -> bool = x == x;

@decides(strategy: #poly_eq)
dup_norm(x: int, y: int) -> bool = x == y;

nonexistent_norm(x: int) -> int = x;

law bad_reflect(x: int) = x == x proof {
    #reflect("nonexistent_norm")
}

main() -> int = 0;
"#;
    let mut syms = Interner::new();
    let mut unit = compile_unit_interleaved(FileId(1), src, &mut syms, StageLimits::default())?;
    assert!(
        has_code(&unit, E_DECIDES_STAGE_REJECTED),
        "expected E_DECIDES_STAGE_REJECTED; diags={:?}",
        unit.typed.diags
    );
    assert!(
        has_code(&unit, E_DECIDES_REFLECT_FAILED),
        "expected E_DECIDES_REFLECT_FAILED; diags={:?}",
        unit.typed.diags
    );

    // Inject two synthetic chains into `unit.typed.theories`:
    // (a) ReflectHint pointing to unregistered normalizer -> E_DECIDES_KERNEL_CHAIN
    // (b) Invalid ProofKernel step (mismatched claims under Reflexivity) -> E_DECIDES_KERNEL_CHAIN
    let ghost = syms.intern("ghost_norm");
    let a = syms.intern("a");
    let b = syms.intern("b");
    if let Some(th) = unit.typed.theories.as_deref_mut() {
        let mk_ver = |lhs: TheoryExpr, rhs: TheoryExpr| VerifiedChain {
            summary_relation: ChainRelation::Eq,
            start: lhs,
            end: rhs,
            grade: TheoryEvidenceGrade::Proved,
            cited_laws: Vec::new(),
            pending_reflect_steps: Vec::new(),
            chain_digest: zed_hash::Digest::ZERO,
        };
        let extra_law = TheoryLaw {
            name: syms.intern("extra_refl"),
            binders: vec![a],
            premises: Vec::new(),
            conclusion: TheoryExpr::eq(TheoryExpr::var(a), TheoryExpr::var(a)),
            kind: TheoryLawKind::Custom,
            span: Span::synthetic(),
        };
        th.chains.push(WiredChainEntry {
            owner_name: "missing_reflect_chain".to_owned(),
            theory_id: None,
            extra_laws: vec![(extra_law, TheoryEvidenceGrade::Proved)],
            verified: mk_ver(TheoryExpr::var(a), TheoryExpr::var(a)),
            derivation: ChainDerivation {
                theory: None,
                hypotheses: Vec::new(),
                claims: vec![TheoryExpr::var(a), TheoryExpr::var(a)],
                steps: vec![ChainStep {
                    relation: ChainRelation::Eq,
                    justification: ChainLinkKind::ReflectHint {
                        normalizer: ghost,
                        formula_digest: zed_hash::Digest::ZERO,
                    },
                    span: Span::synthetic(),
                }],
                span: Span::synthetic(),
            },
        });
        th.chains.push(WiredChainEntry {
            owner_name: "bad_kernel_replay_chain".to_owned(),
            theory_id: None,
            extra_laws: Vec::new(),
            verified: mk_ver(TheoryExpr::var(a), TheoryExpr::var(b)),
            derivation: ChainDerivation {
                theory: None,
                hypotheses: Vec::new(),
                claims: vec![TheoryExpr::var(a), TheoryExpr::var(b)],
                steps: vec![ChainStep {
                    relation: ChainRelation::Eq,
                    justification: ChainLinkKind::Reflexivity,
                    span: Span::synthetic(),
                }],
                span: Span::synthetic(),
            },
        });
    }
    unit.typed.diags = zed_diag::DiagBag::new();
    run_unit_decides(&mut unit, &mut syms, StageLimits::default());
    let chain_errs = unit
        .typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_DECIDES_KERNEL_CHAIN)
        .count();
    assert!(
        chain_errs >= 2,
        "expected >= 2 kernel chain errors, got {chain_errs}"
    );

    // Exercise `is_left_identity_law` non-Binary conclusion early return.
    let non_bin = TheoryLaw {
        name: a,
        binders: vec![a],
        premises: Vec::new(),
        conclusion: TheoryExpr::var(a),
        kind: TheoryLawKind::Custom,
        span: Span::synthetic(),
    };
    assert!(!is_left_identity_law(&non_bin, b));
    Ok(())
}

#[test]
fn decides_wire_empty_summary_and_implicit_theory_reflect() -> TestRes {
    let empty_src = r#"
@theory
interface EmptyT(T) {
    op: (T, T) -> T,
    law idem(a: T) = op(a, a) == a,
}
main() -> int = 1;
"#;
    let mut syms = Interner::new();
    let unit = compile_unit_interleaved(FileId(0), empty_src, &mut syms, StageLimits::default())?;
    assert!(unit.staging.decides.is_none());

    let reflect_src = r#"
@theory
interface Semi2(T) {
    op: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = op(op(a, b), c) == op(a, op(b, c)),
}
@decides(theory: "Semi2", strategy: #monoid_flatten)
norm_s2(x: int) -> bool = x == x;
op(a: int, b: int) -> int = a + b;
law refl_implicit(a: int, b: int, c: int) = op(op(a, b), c) == op(a, op(b, c)) proof {
    #reflect("norm_s2")
}
main() -> int = 1;
"#;
    let mut syms2 = Interner::new();
    let mut unit2 =
        compile_unit_interleaved(FileId(0), reflect_src, &mut syms2, StageLimits::default())?;
    let dec = unit2
        .staging
        .decides
        .as_deref()
        .ok_or_else(|| format!("missing decides summary: {:?}", unit2.typed.diags))?;
    assert!(!dec.reflection_verdicts.is_empty());
    if let Some(th) = unit2.typed.theories.as_deref_mut()
        && let Some(&(tname, tid, tdig)) = th.theories.first()
    {
        th.models.push(zed_check::theories_wire::WiredModelEntry {
            model_name: syms2.intern("M"),
            theory_name: tname,
            theory_id: tid,
            impl_digest: zed_hash::Digest::ZERO,
            span: zed_span::Span::synthetic(),
            report: zed_check::theories::ConformanceReport {
                theory: tid,
                caller_boundary: zed_check::theories::CallerProofBoundary {
                    theory_interface_digest: tdig,
                },
                model_cache_key_digest: zed_hash::Digest::ZERO,
                verified_ops: 0,
                verified_erased_preds: 0,
                verified_laws: 0,
                min_law_grade: zed_check::theories::TheoryEvidenceGrade::Proved,
                cache_hit: false,
            },
        });
    }
    run_unit_decides(&mut unit2, &mut syms2, StageLimits::default());
    Ok(())
}
