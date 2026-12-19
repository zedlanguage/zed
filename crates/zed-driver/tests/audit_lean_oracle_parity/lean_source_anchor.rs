//! Live source-anchor verification of `verify/lean/ZedVerify.lean` against
//! `verify/lean/baseline.lock` plus verbatim presence checks for all three
//! computable certificate replayers and their pinned `#guard` vectors.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

const REQUIRED_REPLAYER_DEFS: &[&str] = &[
    "def verifyCert (",
    "def combineRows (",
    "def tighten (",
    "def negateGoal (",
    "def isContradiction (",
    "def verifyBilinearCert (",
    "def validTensorList (",
    "def validFactorList (",
    "def contractAt (",
    "def verifyTraceOrderCert (",
    "def verifyRankEdges (",
    "def verifyVersionedRead (",
    "def verifyDisjointKeys (",
    "def verifyGroundedDisjointWrite (",
    "def verifyHyperplane (",
    "def verifyRecScc (",
    "def verifyScopedStream (",
];

const REQUIRED_GUARD_VECTORS: &[&str] = &[
    // Farkas / Gomory-Chvatal v1..v12
    "def v1cert",
    "def v2cert",
    "def v3cert",
    "def v4cert",
    "def v5cert",
    "def v6cert",
    "def v7cert",
    "def v8cert",
    "def v9cert",
    "def v10cert",
    "def v11cert",
    "def v12cert",
    // Bilinear tensor contraction b1..b6
    "def b1Strassen",
    "def b2ScaledPoly",
    "def b3CorruptTarget",
    "def b4ZeroScale",
    "def b5UnsortedFactors",
    "def b6MissingTargetTerm",
    // Unified Algebraic DDG TraceOrder t1..t13d
    "def t1Cert",
    "def t2BadRank",
    "def t3FutureRead",
    "def t4DupDisjoint",
    "def t5ZeroDot",
    "def t13dResolvedNonRecLambda",
];

/// Verifies `verify/lean/baseline.lock` with zero bypasses and checks that
/// `verify/lean/ZedVerify.lean` contains every computable replayer definition
/// and `#guard` conformance vector exercised by the differential oracle.
pub fn verify_live_lean_source_anchor(repo_root: &Path) -> Result<(usize, usize), Box<dyn Error>> {
    let baseline =
        crate::lean_gate::check_lean_baseline_files(repo_root).map_err(std::io::Error::other)?;
    assert!(
        baseline.theorem_count >= 150,
        "expected >= 150 theorems in ZedVerify.lean, got {}",
        baseline.theorem_count
    );
    assert!(
        baseline.axiom_guard_count >= 150 && baseline.axiom_guard_count <= baseline.theorem_count,
        "expected >= 150 `#print axioms` guards (<= theorem_count {}), got {}",
        baseline.theorem_count,
        baseline.axiom_guard_count
    );

    let lean_path = repo_root.join("verify/lean/ZedVerify.lean");
    let src = fs::read_to_string(&lean_path)?;

    for needle in REQUIRED_REPLAYER_DEFS {
        assert!(
            src.contains(needle),
            "ZedVerify.lean missing computable replayer anchor `{needle}`"
        );
    }
    for needle in REQUIRED_GUARD_VECTORS {
        assert!(
            src.contains(needle),
            "ZedVerify.lean missing pinned #guard vector anchor `{needle}`"
        );
    }

    Ok((
        baseline.theorem_count,
        REQUIRED_REPLAYER_DEFS.len() + REQUIRED_GUARD_VECTORS.len(),
    ))
}
