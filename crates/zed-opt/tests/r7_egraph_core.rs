//! Unit and adversarial verification suite for `zed_opt::egraph`
//! (`R7-02a/egraph-core`).
//!
//! Covers:
//! - Hashconsing deduplication across all [`ENode`] variants and arena queries;
//! - Multi-level cascading deferred congruence closure (`rebuild`) and parent dedup;
//! - Canonical sorted AC multisets, acyclic flattening, DAG diamonds, and cyclic stability;
//! - Insertion-order-invariant and merge-order-invariant framed BLAKE3 digests
//!   (`"zed.opt.egraph.v1"`) on acyclic and cyclic e-graphs;
//! - Proof-forest merge edge recording and iterative path explanations;
//! - Normative `@cryptosafe` monotone secret-bit propagation and atomic refusal;
//! - Anti-OOM limits and out-of-bounds handle refusals;
//! - Strictly iterative `25,000`-deep chain stress test with zero stack overflow.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_opt::egraph::{
    ConstLattice, EAcOp, EBinOp, EClassId, EGRAPH_HASH_DOMAIN, EGraph, EGraphError, EGraphLimits,
    ENode, ENodeId, EUnaryOp, MergeReason, ProofEdgeId, ProofStep, RewriteSafety,
    SecretViolationKind, compute_canonical_digests,
};

type TestRes = Result<(), Box<dyn Error>>;

const SAFE_RULE: MergeReason = MergeReason::Explicit {
    rule_id: 1,
    safety: RewriteSafety::SecretSafe,
};
const PUBLIC_RULE: MergeReason = MergeReason::Explicit {
    rule_id: 2,
    safety: RewriteSafety::PublicOnly,
};
const WIPE_RULE: MergeReason = MergeReason::Explicit {
    rule_id: 3,
    safety: RewriteSafety::EliminatesWipe,
};

fn verify_proof_chain(eg: &EGraph, start: ENodeId, end: ENodeId, steps: &[ProofStep]) -> TestRes {
    let mut cur = start;
    for step in steps {
        let Some(edge) = eg.proof_edge(step.edge_id) else {
            return Err(format!("missing proof edge {}", step.edge_id).into());
        };
        if step.forward {
            assert_eq!(edge.lhs, cur);
            cur = edge.rhs;
        } else {
            assert_eq!(edge.rhs, cur);
            cur = edge.lhs;
        }
    }
    assert_eq!(cur, end);
    Ok(())
}

fn node_arity(eg: &mut EGraph, cid: EClassId) -> Result<usize, EGraphError> {
    let rep = eg.class_rep_node(cid)?;
    Ok(eg.node(rep)?.arity())
}

fn node_tag(eg: &mut EGraph, cid: EClassId) -> Result<u8, EGraphError> {
    let rep = eg.class_rep_node(cid)?;
    Ok(eg.node(rep)?.tag())
}

fn node_is_wipe(eg: &mut EGraph, cid: EClassId) -> Result<bool, EGraphError> {
    let rep = eg.class_rep_node(cid)?;
    Ok(eg.node(rep)?.is_wipe())
}

#[test]
fn hashcons_all_node_variants_and_queries() -> TestRes {
    let mut eg = EGraph::default();
    assert_eq!(eg.limits(), EGraphLimits::default());
    assert!(eg.is_clean());
    assert_eq!(eg.num_nodes(), 0);
    assert_eq!(eg.num_classes(), 0);
    assert_eq!(eg.total_classes(), 0);

    let big_int = Int::from(i64::MAX)
        .add(&Int::from(i64::MAX))
        .add(&Int::from(7));
    let c_small = eg.add(ENode::ConstInt(Int::from(42)))?;
    let c_big = eg.add(ENode::ConstInt(big_int.clone()))?;
    let c_rat = eg.add(ENode::ConstRat(Rat::new(Int::from(3), Int::from(5))?))?;
    let c_f64 = eg.add(ENode::ConstF64(CanonF64::new(2.5)))?;
    let c_f32 = eg.add(ENode::ConstF32(CanonF32::new(-1.25)))?;
    let c_bool = eg.add(ENode::ConstBool(true))?;
    let v0 = eg.add(ENode::Var(0))?;
    let v1 = eg.add(ENode::Var(1))?;

    // Hashconsing deduplicates identical constants and variables.
    assert_eq!(eg.add(ENode::ConstInt(Int::from(42)))?, c_small);
    assert_eq!(eg.add(ENode::ConstInt(big_int))?, c_big);
    assert_eq!(eg.lookup(&ENode::Var(0))?, Some(v0));
    assert_eq!(eg.lookup(&ENode::Var(99))?, None);

    // Exercise every unary, binary, AC, CtSelect, and Op variant.
    let unary_ops = [
        EUnaryOp::Neg,
        EUnaryOp::Not,
        EUnaryOp::BitNot,
        EUnaryOp::Abs,
        EUnaryOp::Exp,
        EUnaryOp::Log,
        EUnaryOp::Sin,
        EUnaryOp::Cos,
        EUnaryOp::Wipe,
    ];
    let mut wipe_class = c_small;
    for op in unary_ops {
        let cid = eg.add(ENode::Unary(op, v0))?;
        assert_eq!(eg.add(ENode::Unary(op, v0))?, cid);
        if op == EUnaryOp::Wipe {
            wipe_class = cid;
        }
    }
    assert!(eg.class_has_wipe(wipe_class)?);
    assert!(!eg.class_has_wipe(v0)?);

    let bin_ops = [
        EBinOp::Sub,
        EBinOp::Div,
        EBinOp::Mod,
        EBinOp::Pow,
        EBinOp::Shl,
        EBinOp::Shr,
        EBinOp::Eq,
        EBinOp::Ne,
        EBinOp::Lt,
        EBinOp::Le,
        EBinOp::Gt,
        EBinOp::Ge,
    ];
    for op in bin_ops {
        let cid = eg.add(ENode::Binary(op, v0, v1))?;
        assert_eq!(eg.add(ENode::Binary(op, v0, v1))?, cid);
    }
    // Repeated binary and CtSelect operands exercise parent dedup in register_parents.
    let self_sub = eg.add(ENode::Binary(EBinOp::Sub, v0, v0))?;
    let sel_distinct = eg.add(ENode::CtSelect {
        cond: c_bool,
        then_val: v0,
        else_val: v1,
    })?;
    let sel_same = eg.add(ENode::CtSelect {
        cond: v0,
        then_val: v0,
        else_val: v0,
    })?;
    let sel_two = eg.add(ENode::CtSelect {
        cond: c_bool,
        then_val: v0,
        else_val: v0,
    })?;
    assert_ne!(sel_distinct, sel_same);
    assert_ne!(sel_distinct, sel_two);

    let ac_ops = [
        EAcOp::Add,
        EAcOp::Mul,
        EAcOp::BitAnd,
        EAcOp::BitOr,
        EAcOp::BitXor,
        EAcOp::Min,
        EAcOp::Max,
        EAcOp::And,
        EAcOp::Or,
        EAcOp::SetUnion,
        EAcOp::SetInter,
    ];
    for op in ac_ops {
        let cid = eg.add(ENode::AcMulti(op, vec![v1, v0, v1]))?;
        assert_eq!(eg.add(ENode::AcMulti(op, vec![v0, v1, v1]))?, cid);
    }

    let op0 = eg.add(ENode::Op {
        tag: 10,
        args: vec![],
    })?;
    let op1 = eg.add(ENode::Op {
        tag: 11,
        args: vec![v0],
    })?;
    let op3 = eg.add(ENode::Op {
        tag: 12,
        args: vec![v1, v0, v1],
    })?;
    assert_eq!(node_arity(&mut eg, op0)?, 0);
    assert_eq!(node_arity(&mut eg, op1)?, 1);
    assert_eq!(node_arity(&mut eg, op3)?, 3);
    assert_eq!(node_arity(&mut eg, self_sub)?, 2);
    assert_eq!(node_arity(&mut eg, sel_distinct)?, 3);
    assert_eq!(node_arity(&mut eg, wipe_class)?, 1);
    assert!(node_is_wipe(&mut eg, wipe_class)?);
    assert_eq!(node_tag(&mut eg, c_small)?, 1);
    assert_eq!(node_tag(&mut eg, c_rat)?, 2);
    assert_eq!(node_tag(&mut eg, c_f64)?, 3);
    assert_eq!(node_tag(&mut eg, c_f32)?, 4);
    assert_eq!(node_tag(&mut eg, c_bool)?, 5);
    assert_eq!(node_tag(&mut eg, v0)?, 6);
    assert_eq!(node_tag(&mut eg, wipe_class)?, 7);
    assert_eq!(node_tag(&mut eg, self_sub)?, 8);
    assert_eq!(node_tag(&mut eg, sel_distinct)?, 10);
    assert_eq!(node_tag(&mut eg, op3)?, 11);

    // Check Id trait, Display, class_const, class_nodes, raw_node, node_class.
    let rep_rat = eg.class_rep_node(c_rat)?;
    assert_eq!(EClassId::from_u32(c_rat.to_u32()), c_rat);
    assert_eq!(ENodeId::from_u32(rep_rat.to_u32()), rep_rat);
    assert_eq!(ProofEdgeId::from_u32(7).to_u32(), 7);
    assert_eq!(format!("{c_rat}"), format!("e{}", c_rat.0));
    assert_eq!(format!("{rep_rat}"), format!("n{}", rep_rat.0));
    assert_eq!(format!("{}", ProofEdgeId(7)), "p7");
    assert_eq!(eg.class_const(c_small)?, ConstLattice::Int(Int::from(42)));
    assert_eq!(
        eg.class_const(c_rat)?,
        ConstLattice::Rat(Rat::new(Int::from(3), Int::from(5))?)
    );
    assert_eq!(
        eg.class_const(c_f64)?,
        ConstLattice::F64(CanonF64::new(2.5))
    );
    assert_eq!(
        eg.class_const(c_f32)?,
        ConstLattice::F32(CanonF32::new(-1.25))
    );
    assert_eq!(eg.class_const(c_bool)?, ConstLattice::Bool(true));
    assert_eq!(eg.class_const(v0)?, ConstLattice::Unknown);
    assert_eq!(eg.class_nodes(c_rat)?, &[rep_rat]);
    assert_eq!(eg.raw_node(rep_rat)?, &eg.node(rep_rat)?);
    assert_eq!(eg.node_class(rep_rat)?, c_rat);
    assert_eq!(eg.find(c_rat)?, c_rat);
    assert_eq!(eg.find_immutable(c_rat)?, c_rat);
    assert!(eg.equiv(c_rat, c_rat)?);
    assert!(!eg.equiv(c_rat, c_small)?);
    Ok(())
}

#[test]
fn cascading_congruence_closure_and_parent_dedup() -> TestRes {
    let mut eg = EGraph::new();
    let a = eg.add(ENode::Var(0))?;
    let b = eg.add(ENode::Var(1))?;
    let c = eg.add(ENode::Var(2))?;

    let f1 = eg.add(ENode::Unary(EUnaryOp::Neg, a))?;
    let g1 = eg.add(ENode::Unary(EUnaryOp::Neg, b))?;
    let f2 = eg.add(ENode::Binary(EBinOp::Sub, f1, a))?;
    let g2 = eg.add(ENode::Binary(EBinOp::Sub, g1, b))?;
    let f3 = eg.add(ENode::CtSelect {
        cond: c,
        then_val: f2,
        else_val: a,
    })?;
    let g3 = eg.add(ENode::CtSelect {
        cond: c,
        then_val: g2,
        else_val: b,
    })?;
    let f4 = eg.add(ENode::Op {
        tag: 77,
        args: vec![f3, f2],
    })?;
    let g4 = eg.add(ENode::Op {
        tag: 77,
        args: vec![g3, g2],
    })?;

    // Self-union is a no-op.
    assert_eq!(eg.union(a, a, SAFE_RULE)?, (a, false));

    let (_leader, merged) = eg.union(a, b, SAFE_RULE)?;
    assert!(merged);
    assert!(!eg.is_clean());

    let stats = eg.rebuild()?;
    assert!(eg.is_clean());
    assert!(stats.waves >= 4);
    assert_eq!(stats.congruence_merges, 4);
    assert!(eg.equiv(f1, g1)?);
    assert!(eg.equiv(f2, g2)?);
    assert!(eg.equiv(f3, g3)?);
    assert!(eg.equiv(f4, g4)?);

    // Pre-merged parent classes whose children later merge exercise parent-table
    // deduplication when `prev_class == p_class`.
    let x = eg.add(ENode::Var(10))?;
    let y = eg.add(ENode::Var(11))?;
    let z = eg.add(ENode::Var(12))?;
    let px = eg.add(ENode::Binary(EBinOp::Sub, x, z))?;
    let py = eg.add(ENode::Binary(EBinOp::Sub, y, z))?;
    let _ = eg.union(px, py, SAFE_RULE)?;
    let _ = eg.union(x, y, SAFE_RULE)?;
    let stats2 = eg.rebuild()?;
    assert!(stats2.repair_steps > 0);
    assert!(eg.equiv(px, py)?);
    assert_eq!(
        eg.lookup(&ENode::Binary(EBinOp::Sub, x, z))?,
        Some(eg.find(px)?)
    );
    Ok(())
}

#[test]
fn ac_multiset_sorting_flattening_congruence_and_cyclic_stability() -> TestRes {
    let mut eg = EGraph::new();
    let a = eg.add(ENode::Var(0))?;
    let b = eg.add(ENode::Var(1))?;
    let c = eg.add(ENode::Var(2))?;
    let d = eg.add(ENode::Var(3))?;

    // Sorted AC multiset equivalence across permutations.
    let sum_cab = eg.add(ENode::AcMulti(EAcOp::Add, vec![c, a, b]))?;
    let sum_abc = eg.add(ENode::AcMulti(EAcOp::Add, vec![a, b, c]))?;
    assert_eq!(sum_cab, sum_abc);

    // Flattened nested AC trees canonicalize to the same flat multiset.
    let ab = eg.add_ac_flattened(EAcOp::Add, &[a, b])?;
    let bc = eg.add_ac_flattened(EAcOp::Add, &[b, c])?;
    let left_nested = eg.add_ac_flattened(EAcOp::Add, &[ab, c])?;
    let right_nested = eg.add_ac_flattened(EAcOp::Add, &[a, bc])?;
    assert_eq!(left_nested, sum_abc);
    assert_eq!(right_nested, sum_abc);

    // Shared DAG diamond flattens both occurrences (`(a + b) + (a + b) == a + a + b + b`).
    let diamond = eg.add_ac_flattened(EAcOp::Add, &[ab, ab])?;
    let expected_diamond = eg.add(ENode::AcMulti(EAcOp::Add, vec![a, a, b, b]))?;
    assert_eq!(diamond, expected_diamond);

    // 1-arg and 0-arg flattening edge cases.
    assert_eq!(eg.add_ac_flattened(EAcOp::Add, &[a])?, a);
    let empty_ac = eg.add_ac_flattened(EAcOp::Add, &[])?;
    assert_eq!(node_arity(&mut eg, empty_ac)?, 0);

    // AC congruence after child union re-sorts operands cleanly.
    let ac1 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![a, c, d]))?;
    let ac2 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![b, c, d]))?;
    assert!(!eg.equiv(ac1, ac2)?);
    let _ = eg.union(a, b, MergeReason::AcCanonicalize)?;
    let stats = eg.rebuild()?;
    assert!(stats.congruence_merges >= 1);
    assert!(eg.equiv(ac1, ac2)?);

    // Cyclic AC e-class (`d == Add(d, c)`) stays finite and never loops in flattening.
    let dc = eg.add(ENode::AcMulti(EAcOp::Add, vec![d, c]))?;
    let _ = eg.union(d, dc, SAFE_RULE)?;
    let _ = eg.rebuild()?;
    let with_cycle = eg.add_ac_flattened(EAcOp::Add, &[d, c])?;
    assert!(eg.equiv(with_cycle, d)?);
    Ok(())
}

#[test]
fn canonical_blake3_digests_invariant_across_insertion_and_merge_orders() -> TestRes {
    assert_eq!(EGRAPH_HASH_DOMAIN, "zed.opt.egraph.v1");

    // Empty graph digest is deterministic and distinct from any non-empty graph.
    let empty_a = EGraph::new();
    let empty_b = EGraph::new();
    assert_eq!(empty_a.canonical_digest(), empty_b.canonical_digest());
    assert_eq!(empty_a.canonical_digests().live_class_count(), 0);

    // Graph 1: insert x, y, z, constants, AC node, binary node, then merge x == y and x == z.
    let mut g1 = EGraph::new();
    let x1 = g1.add(ENode::Var(0))?;
    let y1 = g1.add(ENode::Var(1))?;
    let z1 = g1.add(ENode::Var(2))?;
    let k1 = g1.add(ENode::ConstInt(Int::from(7)))?;
    let big1 = g1.add(ENode::ConstInt(Int::from(i64::MAX).add(&Int::from(99))))?;
    let r1 = g1.add(ENode::ConstRat(Rat::new(Int::from(1), Int::from(3))?))?;
    let f64_1 = g1.add(ENode::ConstF64(CanonF64::new(1.5)))?;
    let f32_1 = g1.add(ENode::ConstF32(CanonF32::new(0.5)))?;
    let b1 = g1.add(ENode::ConstBool(false))?;
    let ac1 = g1.add(ENode::AcMulti(EAcOp::Add, vec![x1, k1, big1]))?;
    let sub1 = g1.add(ENode::Binary(EBinOp::Sub, ac1, r1))?;
    let cyc1 = g1.add(ENode::AcMulti(EAcOp::Mul, vec![z1, k1]))?;
    let _ = g1.union(x1, y1, SAFE_RULE)?;
    let _ = g1.union(y1, z1, SAFE_RULE)?;
    let _ = g1.union(z1, cyc1, SAFE_RULE)?;
    let _ = g1.rebuild()?;

    // Graph 2: completely reversed insertion order AND opposite merge order!
    let mut g2 = EGraph::new();
    let b2 = g2.add(ENode::ConstBool(false))?;
    let f32_2 = g2.add(ENode::ConstF32(CanonF32::new(0.5)))?;
    let f64_2 = g2.add(ENode::ConstF64(CanonF64::new(1.5)))?;
    let r2 = g2.add(ENode::ConstRat(Rat::new(Int::from(1), Int::from(3))?))?;
    let big2 = g2.add(ENode::ConstInt(Int::from(i64::MAX).add(&Int::from(99))))?;
    let k2 = g2.add(ENode::ConstInt(Int::from(7)))?;
    let z2 = g2.add(ENode::Var(2))?;
    let y2 = g2.add(ENode::Var(1))?;
    let x2 = g2.add(ENode::Var(0))?;
    let cyc2 = g2.add(ENode::AcMulti(EAcOp::Mul, vec![k2, z2]))?;
    let ac2 = g2.add(ENode::AcMulti(EAcOp::Add, vec![big2, k2, y2]))?;
    let sub2 = g2.add(ENode::Binary(EBinOp::Sub, ac2, r2))?;
    let _ = g2.union(z2, cyc2, SAFE_RULE)?;
    let _ = g2.union(z2, x2, SAFE_RULE)?;
    let _ = g2.union(y2, z2, SAFE_RULE)?;
    let _ = g2.rebuild()?;

    let d1 = compute_canonical_digests(&g1);
    let d2 = g2.canonical_digests();
    assert_eq!(d1.live_class_count(), d2.live_class_count());
    assert_eq!(d1.graph_digest(), d2.graph_digest());
    assert_eq!(d1.class_digest(&g1, x1)?, d2.class_digest(&g2, z2)?);
    assert_eq!(d1.class_digest(&g1, sub1)?, d2.class_digest(&g2, sub2)?);
    assert_eq!(d1.class_digest(&g1, f64_1)?, d2.class_digest(&g2, f64_2)?);
    assert_eq!(d1.class_digest(&g1, f32_1)?, d2.class_digest(&g2, f32_2)?);
    assert_eq!(d1.class_digest(&g1, b1)?, d2.class_digest(&g2, b2)?);
    assert_ne!(empty_a.canonical_digest(), d1.graph_digest());

    // Non-commutative operand order changes canonical digest.
    let mut nc_a = EGraph::new();
    let a0 = nc_a.add(ENode::Var(0))?;
    let a1 = nc_a.add(ENode::Var(1))?;
    let _ = nc_a.add(ENode::Binary(EBinOp::Sub, a0, a1))?;

    let mut nc_b = EGraph::new();
    let b0 = nc_b.add(ENode::Var(0))?;
    let b1 = nc_b.add(ENode::Var(1))?;
    let _ = nc_b.add(ENode::Binary(EBinOp::Sub, b1, b0))?;
    assert_ne!(nc_a.canonical_digest(), nc_b.canonical_digest());

    // Secret-bit difference changes canonical digest.
    let before_secret = nc_a.canonical_digest();
    nc_a.mark_secret(a0)?;
    assert_ne!(before_secret, nc_a.canonical_digest());

    // Merging conflicting constants produces ConstLattice::Conflict and changes digest.
    let mut cg = EGraph::new();
    let one = cg.add(ENode::ConstInt(Int::from(1)))?;
    let two = cg.add(ENode::ConstInt(Int::from(2)))?;
    let d_before = cg.canonical_digest();
    let _ = cg.union(one, two, SAFE_RULE)?;
    assert_eq!(cg.class_const(one)?, ConstLattice::Conflict);
    assert_ne!(d_before, cg.canonical_digest());
    Ok(())
}

#[test]
fn proof_forest_records_explicit_and_congruence_explanations() -> TestRes {
    let mut eg = EGraph::new();
    let a = eg.add(ENode::Var(0))?;
    let b = eg.add(ENode::Var(1))?;
    let c = eg.add(ENode::Var(2))?;
    let d = eg.add(ENode::Var(3))?;
    let fa = eg.add(ENode::Unary(EUnaryOp::Neg, a))?;
    let fd = eg.add(ENode::Unary(EUnaryOp::Neg, d))?;
    let ffa = eg.add(ENode::Unary(EUnaryOp::Abs, fa))?;
    let ffd = eg.add(ENode::Unary(EUnaryOp::Abs, fd))?;

    let na = eg.class_rep_node(a)?;
    let nd = eg.class_rep_node(d)?;
    let n_ffa = eg.class_rep_node(ffa)?;
    let n_ffd = eg.class_rep_node(ffd)?;

    assert_eq!(eg.explain_nodes(na, na)?, Some(vec![]));
    assert_eq!(eg.explain_nodes(na, nd)?, None);
    assert_eq!(eg.explain_classes(a, d)?, None);
    assert!(eg.proof_edge(ProofEdgeId(99)).is_none());

    let _ = eg.union(a, b, SAFE_RULE)?;
    let _ = eg.union(b, c, SAFE_RULE)?;
    let _ = eg.union(c, d, SAFE_RULE)?;
    let _ = eg.rebuild()?;

    assert!(eg.proof_edges().len() >= 5);
    let forward = eg
        .explain_nodes(na, nd)?
        .ok_or("expected proof path a -> d")?;
    assert_eq!(forward.len(), 3);
    verify_proof_chain(&eg, na, nd, &forward)?;

    let reverse = eg
        .explain_classes(d, a)?
        .ok_or("expected proof path d -> a")?;
    assert_eq!(reverse.len(), 3);
    verify_proof_chain(&eg, nd, na, &reverse)?;

    let cong_path = eg
        .explain_nodes(n_ffa, n_ffd)?
        .ok_or("expected congruence path f(f(a)) -> f(f(d))")?;
    assert_eq!(cong_path.len(), 1);
    let cong_edge = eg
        .proof_edge(cong_path[0].edge_id)
        .ok_or("expected congruence proof edge")?;
    assert_eq!(cong_edge.reason, MergeReason::Congruence);
    // Original raw_nodes preserve insertion-time child handles for downstream cert replay.
    assert_eq!(eg.raw_node(n_ffa)?, &ENode::Unary(EUnaryOp::Abs, fa));
    assert_eq!(eg.raw_node(n_ffd)?, &ENode::Unary(EUnaryOp::Abs, fd));
    verify_proof_chain(&eg, n_ffa, n_ffd, &cong_path)?;
    Ok(())
}

#[test]
fn cryptosafe_monotone_secret_propagation_and_atomic_refusal() -> TestRes {
    let mut eg = EGraph::new();
    let pub_x = eg.add(ENode::Var(0))?;
    let pub_y = eg.add(ENode::Var(1))?;
    let pub_parent = eg.add(ENode::Unary(EUnaryOp::Neg, pub_x))?;
    let pub_grand = eg.add(ENode::Binary(EBinOp::Sub, pub_parent, pub_y))?;

    // Public-only fold succeeds on public classes.
    let zero = eg.add(ENode::ConstInt(Int::from(0)))?;
    let zero_copy = eg.add(ENode::ConstInt(Int::from(0)))?;
    assert_eq!(zero, zero_copy);
    let _ = eg.union(
        pub_y,
        zero,
        MergeReason::ConstantFold {
            safety: RewriteSafety::PublicOnly,
        },
    )?;
    assert_eq!(eg.class_const(pub_y)?, ConstLattice::Int(Int::from(0)));
    let _ = eg.rebuild()?;

    // Secret creation and automatic child -> parent inheritance on `add`.
    let sec = eg.add_secret(ENode::Var(2))?;
    let sec_child = eg.add(ENode::Unary(EUnaryOp::Abs, sec))?;
    assert!(eg.is_secret(sec)?);
    assert!(eg.is_secret_immutable(sec_child)?);

    // `add_secret` on an already-interned public node marks it AND its parents secret.
    assert!(!eg.is_secret(pub_x)?);
    assert!(!eg.is_secret(pub_grand)?);
    let hit = eg.add_secret(ENode::Var(0))?;
    assert_eq!(hit, pub_x);
    assert!(eg.is_secret(pub_x)?);
    assert!(eg.is_secret(pub_parent)?);
    assert!(eg.is_secret(pub_grand)?);
    // Re-marking already-secret class is idempotent.
    eg.mark_secret(pub_x)?;

    // Test BOTH secret-merge orientations (winner secret vs loser secret) for upward propagation.
    let p_a = eg.add(ENode::Var(10))?;
    let p_a_parent = eg.add(ENode::Unary(EUnaryOp::Neg, p_a))?;
    let s_b = eg.add_secret(ENode::Var(11))?;
    let _ = eg.union(p_a, s_b, SAFE_RULE)?;
    assert!(eg.is_secret(p_a)?);
    assert!(eg.is_secret(p_a_parent)?);

    let s_c = eg.add_secret(ENode::Var(12))?;
    let p_d = eg.add(ENode::Var(13))?;
    let p_d_parent = eg.add(ENode::Unary(EUnaryOp::Neg, p_d))?;
    let _ = eg.union(s_c, p_d, SAFE_RULE)?;
    assert!(eg.is_secret(p_d)?);
    assert!(eg.is_secret(p_d_parent)?);

    // Atomic fail-closed refusal on PublicOnly rewrite involving any secret class.
    let other_pub = eg.add(ENode::Var(20))?;
    let _ = eg.rebuild()?;
    let classes_before = eg.num_classes();
    let edges_before = eg.proof_edges().len();
    let digest_before = eg.canonical_digest();

    let err = eg.union(sec, other_pub, PUBLIC_RULE);
    assert_eq!(
        err,
        Err(EGraphError::SecretInvariantViolation {
            lhs: eg.find(sec)?,
            rhs: eg.find(other_pub)?,
            reason: SecretViolationKind::UnsafeRewriteOnSecret,
        })
    );
    // Even self-union with PublicOnly on a secret class fails closed.
    assert!(matches!(
        eg.union(sec, sec, PUBLIC_RULE),
        Err(EGraphError::SecretInvariantViolation {
            reason: SecretViolationKind::UnsafeRewriteOnSecret,
            ..
        })
    ));
    // Verify atomicity: zero state mutation occurred.
    assert_eq!(eg.num_classes(), classes_before);
    assert_eq!(eg.proof_edges().len(), edges_before);
    assert!(eg.is_clean());
    assert_eq!(eg.canonical_digest(), digest_before);

    // EliminatesWipe fails closed on both secret classes and public Wipe classes.
    let wipe_pub = eg.add(ENode::Unary(EUnaryOp::Wipe, other_pub))?;
    assert!(matches!(
        eg.union(wipe_pub, other_pub, WIPE_RULE),
        Err(EGraphError::SecretInvariantViolation {
            reason: SecretViolationKind::WipeElisionOnSecret,
            ..
        })
    ));
    assert!(matches!(
        eg.union(sec, other_pub, WIPE_RULE),
        Err(EGraphError::SecretInvariantViolation {
            reason: SecretViolationKind::WipeElisionOnSecret,
            ..
        })
    ));
    // Public non-wipe merge under EliminatesWipe is permitted when neither side has Wipe or secret.
    let other_pub2 = eg.add(ENode::Var(21))?;
    assert!(eg.union(other_pub, other_pub2, WIPE_RULE)?.1);
    Ok(())
}

#[test]
fn anti_oom_limits_and_invalid_handle_refusals() -> TestRes {
    // Limit validation rejects zero in every field.
    for (bad, field) in [
        (
            EGraphLimits {
                max_nodes: 0,
                ..EGraphLimits::default()
            },
            "max_nodes",
        ),
        (
            EGraphLimits {
                max_classes: 0,
                ..EGraphLimits::default()
            },
            "max_classes",
        ),
        (
            EGraphLimits {
                max_rebuild_steps: 0,
                ..EGraphLimits::default()
            },
            "max_rebuild_steps",
        ),
        (
            EGraphLimits {
                max_ac_arity: 0,
                ..EGraphLimits::default()
            },
            "max_ac_arity",
        ),
    ] {
        let err = EGraph::with_limits(bad);
        assert_eq!(err.err(), Some(EGraphError::InvalidLimits { field }));
    }

    // Node limit: hashcons hit still succeeds, new node fails cleanly.
    let mut node_cap = EGraph::with_limits(EGraphLimits {
        max_nodes: 2,
        max_classes: 10,
        max_rebuild_steps: 10,
        max_ac_arity: 4,
    })?;
    let n0 = node_cap.add(ENode::Var(0))?;
    let n1 = node_cap.add(ENode::Var(1))?;
    assert_eq!(node_cap.add(ENode::Var(0))?, n0);
    let node_err = node_cap.add(ENode::Var(2));
    assert_eq!(node_err, Err(EGraphError::NodeLimitExceeded { limit: 2 }));
    assert!(node_err.err().is_some_and(|e| !e.to_string().is_empty()));

    // Class limit when max_classes < max_nodes.
    let mut class_cap = EGraph::with_limits(EGraphLimits {
        max_nodes: 10,
        max_classes: 1,
        max_rebuild_steps: 10,
        max_ac_arity: 4,
    })?;
    let _ = class_cap.add(ENode::Var(0))?;
    assert_eq!(
        class_cap.add(ENode::Var(1)),
        Err(EGraphError::ClassLimitExceeded { limit: 1 })
    );

    // AC arity limit: direct add AND projected flattening overflow.
    let mut ac_cap = EGraph::with_limits(EGraphLimits {
        max_nodes: 64,
        max_classes: 64,
        max_rebuild_steps: 64,
        max_ac_arity: 3,
    })?;
    let x = ac_cap.add(ENode::Var(0))?;
    let y = ac_cap.add(ENode::Var(1))?;
    assert_eq!(
        ac_cap.add(ENode::AcMulti(EAcOp::Add, vec![x, x, y, y])),
        Err(EGraphError::AcArityLimitExceeded { arity: 4, limit: 3 })
    );
    let pair = ac_cap.add(ENode::AcMulti(EAcOp::Add, vec![x, y]))?;
    assert_eq!(
        ac_cap.add_ac_flattened(EAcOp::Add, &[pair, pair]),
        Err(EGraphError::AcArityLimitExceeded { arity: 4, limit: 3 })
    );
    assert_eq!(
        ac_cap.add_ac_flattened(EAcOp::Add, &[x, x, y, y]),
        Err(EGraphError::AcArityLimitExceeded { arity: 4, limit: 3 })
    );

    // Rebuild step limit: both wave-class cap AND per-parent cap.
    let mut wave_cap = EGraph::with_limits(EGraphLimits {
        max_nodes: 64,
        max_classes: 64,
        max_rebuild_steps: 1,
        max_ac_arity: 8,
    })?;
    let a = wave_cap.add(ENode::Var(0))?;
    let b = wave_cap.add(ENode::Var(1))?;
    let c = wave_cap.add(ENode::Var(2))?;
    let d = wave_cap.add(ENode::Var(3))?;
    let _ = wave_cap.union(a, b, SAFE_RULE)?;
    let _ = wave_cap.union(c, d, SAFE_RULE)?;
    assert_eq!(
        wave_cap.rebuild(),
        Err(EGraphError::RebuildLimitExceeded { limit: 1 })
    );
    assert!(!wave_cap.is_clean());

    let mut parent_cap = EGraph::with_limits(EGraphLimits {
        max_nodes: 64,
        max_classes: 64,
        max_rebuild_steps: 2,
        max_ac_arity: 8,
    })?;
    let p0 = parent_cap.add(ENode::Var(0))?;
    let p1 = parent_cap.add(ENode::Var(1))?;
    let _ = parent_cap.add(ENode::Unary(EUnaryOp::Neg, p0))?;
    let _ = parent_cap.add(ENode::Unary(EUnaryOp::Abs, p0))?;
    let _ = parent_cap.union(p0, p1, SAFE_RULE)?;
    assert_eq!(
        parent_cap.rebuild(),
        Err(EGraphError::RebuildLimitExceeded { limit: 2 })
    );

    // Out-of-bounds handle refusals on every public entry point.
    let bad_c = EClassId(999);
    let bad_n = ENodeId(999);
    let assert_bad_c = |res: Result<(), EGraphError>| {
        assert!(matches!(res, Err(EGraphError::InvalidClassId { id, .. }) if id == bad_c));
    };
    let assert_bad_n = |res: Result<(), EGraphError>| {
        assert!(matches!(res, Err(EGraphError::InvalidNodeId { id, .. }) if id == bad_n));
    };
    assert_bad_c(node_cap.find(bad_c).map(|_| ()));
    assert_bad_c(node_cap.find_immutable(bad_c).map(|_| ()));
    assert_bad_c(node_cap.equiv(n0, bad_c).map(|_| ()));
    assert_bad_c(
        node_cap
            .lookup(&ENode::Unary(EUnaryOp::Neg, bad_c))
            .map(|_| ()),
    );
    assert_bad_c(node_cap.add(ENode::Unary(EUnaryOp::Neg, bad_c)).map(|_| ()));
    assert_bad_c(node_cap.add_ac_flattened(EAcOp::Add, &[bad_c]).map(|_| ()));
    assert_bad_c(node_cap.mark_secret(bad_c));
    assert_bad_c(node_cap.is_secret(bad_c).map(|_| ()));
    assert_bad_c(node_cap.is_secret_immutable(bad_c).map(|_| ()));
    assert_bad_c(node_cap.class_has_wipe(bad_c).map(|_| ()));
    assert_bad_c(node_cap.class_const(bad_c).map(|_| ()));
    assert_bad_c(node_cap.class_nodes(bad_c).map(|_| ()));
    assert_bad_c(node_cap.class_rep_node(bad_c).map(|_| ()));
    assert_bad_c(node_cap.union(n0, bad_c, SAFE_RULE).map(|_| ()));
    assert_bad_c(node_cap.explain_classes(n0, bad_c).map(|_| ()));
    assert_bad_c(
        node_cap
            .canonical_digests()
            .class_digest(&node_cap, bad_c)
            .map(|_| ()),
    );
    assert_bad_n(node_cap.node(bad_n).map(|_| ()));
    assert_bad_n(node_cap.raw_node(bad_n).map(|_| ()));
    assert_bad_n(node_cap.node_class(bad_n).map(|_| ()));
    assert_bad_n(node_cap.explain_nodes(ENodeId(0), bad_n).map(|_| ()));

    // Verify ConstLattice join identity/conflict laws and unused error Display coverage.
    assert_eq!(
        ConstLattice::Unknown.join(&ConstLattice::Bool(true)),
        ConstLattice::Bool(true)
    );
    assert_eq!(
        ConstLattice::Bool(true).join(&ConstLattice::Unknown),
        ConstLattice::Bool(true)
    );
    assert_eq!(
        ConstLattice::Bool(true).join(&ConstLattice::Bool(true)),
        ConstLattice::Bool(true)
    );
    assert_eq!(
        ConstLattice::Bool(true).join(&ConstLattice::Bool(false)),
        ConstLattice::Conflict
    );
    let _ = n1;
    Ok(())
}

#[test]
fn deep_25k_chain_strictly_iterative_without_stack_overflow() -> TestRes {
    const DEPTH: usize = 25_000;
    let limits = EGraphLimits {
        max_nodes: DEPTH * 2 + 16,
        max_classes: DEPTH * 2 + 16,
        max_rebuild_steps: DEPTH * 8 + 16,
        max_ac_arity: 64,
    };
    let mut eg = EGraph::with_capacity(DEPTH * 2 + 4, limits)?;
    let base_a = eg.add(ENode::Var(0))?;
    let base_b = eg.add(ENode::Var(1))?;

    let mut cur_a = base_a;
    let mut cur_b = base_b;
    for _ in 0..DEPTH {
        cur_a = eg.add(ENode::Unary(EUnaryOp::Neg, cur_a))?;
        cur_b = eg.add(ENode::Unary(EUnaryOp::Neg, cur_b))?;
    }

    let _ = eg.union(base_a, base_b, SAFE_RULE)?;
    let stats = eg.rebuild()?;
    assert!(eg.is_clean());
    assert_eq!(stats.congruence_merges, DEPTH);
    assert!(eg.equiv(cur_a, cur_b)?);

    // Iterative proof explanation at top of 25k-deep cascade.
    let path = eg
        .explain_classes(cur_a, cur_b)?
        .ok_or("expected congruence path at depth 25,000")?;
    assert_eq!(path.len(), 1);

    // Iterative upward secret propagation through all 25,000 levels.
    eg.mark_secret(base_a)?;
    assert!(eg.is_secret(cur_a)?);
    assert!(eg.is_secret(cur_b)?);

    // Iterative canonical BLAKE3 digest across all 25,001 live classes.
    let digests = eg.canonical_digests();
    assert_eq!(digests.live_class_count(), DEPTH + 1);
    assert_eq!(
        digests.class_digest(&eg, cur_a)?,
        digests.class_digest(&eg, cur_b)?
    );
    Ok(())
}

#[test]
fn regressions_p0_1_to_p0_4_rebuild_secret_ac_hashcons_and_scc_digests() -> TestRes {
    // P0-1: RebuildLimitExceeded preserves pending_merges AND secret propagation across resume.
    let mut eg1 = EGraph::with_limits(EGraphLimits {
        max_nodes: 64,
        max_classes: 64,
        max_rebuild_steps: 4,
        max_ac_arity: 16,
    })?;
    let a0 = eg1.add(ENode::Var(0))?;
    let a1 = eg1.add(ENode::Var(1))?;
    let b0 = eg1.add(ENode::Var(2))?;
    let b1 = eg1.add(ENode::Var(3))?;
    let pa0 = eg1.add(ENode::Unary(EUnaryOp::Neg, a0))?;
    let pa1 = eg1.add(ENode::Unary(EUnaryOp::Neg, a1))?;
    let pb0 = eg1.add(ENode::Unary(EUnaryOp::Neg, b0))?;
    let pb1 = eg1.add(ENode::Unary(EUnaryOp::Neg, b1))?;
    let _ = eg1.union(a0, a1, SAFE_RULE)?;
    let _ = eg1.union(b0, b1, SAFE_RULE)?;
    assert_eq!(
        eg1.rebuild(),
        Err(EGraphError::RebuildLimitExceeded { limit: 4 })
    );
    assert!(!eg1.is_clean());
    // Even mid-interruption, mark_secret reaches BOTH colliding parent classes.
    eg1.mark_secret(a0)?;
    assert!(eg1.is_secret(pa0)?);
    assert!(eg1.is_secret(pa1)?);
    // Resuming rebuild drains preserved pending_merges without losing (pa0, pa1).
    let mut clean = false;
    for _ in 0..4 {
        if eg1.rebuild().is_ok() {
            clean = true;
            break;
        }
    }
    assert!(clean && eg1.is_clean());
    assert!(eg1.equiv(pa0, pa1)?);
    assert!(eg1.equiv(pb0, pb1)?);

    // P0-2: add_ac_flattened preserves @cryptosafe secret bit without over-tainting public inputs.
    let mut eg2 = EGraph::new();
    let x = eg2.add(ENode::Var(0))?;
    let y = eg2.add(ENode::Var(1))?;
    let z = eg2.add(ENode::Var(2))?;
    let sec_xy = eg2.add_secret(ENode::AcMulti(EAcOp::Add, vec![x, y]))?;
    let flat_sec = eg2.add_ac_flattened(EAcOp::Add, &[sec_xy, z])?;
    assert!(eg2.is_secret(flat_sec)?);
    assert!(!eg2.is_secret(x)? && !eg2.is_secret(y)? && !eg2.is_secret(z)?);
    let sec_x = eg2.add_secret(ENode::AcMulti(EAcOp::Add, vec![x]))?;
    let flat_one = eg2.add_ac_flattened(EAcOp::Add, &[sec_x])?;
    assert_eq!(flat_one, sec_x);
    assert!(eg2.is_secret(flat_one)? && !eg2.is_secret(x)?);
    // When a child itself is secret, flattening still proceeds and keeps secret=true.
    let sx = eg2.add_secret(ENode::Var(3))?;
    let sxy = eg2.add_ac_flattened(EAcOp::Add, &[sx, y])?;
    let sxyz = eg2.add_ac_flattened(EAcOp::Add, &[sxy, z])?;
    assert!(eg2.is_secret(sxyz)?);
    assert_eq!(sxyz, eg2.add(ENode::AcMulti(EAcOp::Add, vec![sx, y, z]))?);

    // P0-3: Zero zombie hashcons entries and canonical node(id) after parent dedup + later merge.
    let mut eg3 = EGraph::new();
    let a = eg3.add(ENode::Var(0))?;
    let b = eg3.add(ENode::Var(1))?;
    let c = eg3.add(ENode::Var(2))?;
    let d = eg3.add(ENode::Var(3))?;
    let c_n0 = eg3.add(ENode::Unary(EUnaryOp::Neg, a))?;
    let _c_ex = eg3.add(ENode::Unary(EUnaryOp::Abs, a))?;
    let c_n1 = eg3.add(ENode::Unary(EUnaryOp::Neg, b))?;
    let c_n2 = eg3.add(ENode::Unary(EUnaryOp::Neg, c))?;
    let n1 = eg3.class_rep_node(c_n1)?;
    let _ = eg3.union(c_n0, c_n1, SAFE_RULE)?;
    let _ = eg3.union(b, d, SAFE_RULE)?;
    let _ = eg3.union(a, b, SAFE_RULE)?;
    let _ = eg3.rebuild()?;
    let _ = eg3.union(b, c, SAFE_RULE)?;
    let _ = eg3.rebuild()?;
    assert!(eg3.is_clean());
    assert!(eg3.equiv(c_n0, c_n2)?);
    let root_c = eg3.find(c)?;
    // Canonical node read on dropped duplicate n1 reflects current root leader.
    assert_eq!(eg3.node(n1)?, ENode::Unary(EUnaryOp::Neg, root_c));
    // Exact hashcons size: 4 Var leaves + Neg(root_c) + Abs(root_c) = 6 (zero zombie Neg(b)).
    assert_eq!(eg3.hashcons_len(), 6);

    // P0-4a: CanonicalDigests::class_digest fails closed on grown or mismatched e-graphs.
    let snap = eg3.canonical_digests();
    let grown = eg3.add(ENode::Var(99))?;
    assert!(matches!(
        snap.class_digest(&eg3, grown),
        Err(EGraphError::InvalidClassId { .. })
    ));
    let mut other = EGraph::new();
    let o0 = other.add(ENode::Var(0))?;
    let o1 = other.add(ENode::Var(1))?;
    let _ = other.union(o0, o1, SAFE_RULE)?;
    let other_snap = other.canonical_digests();
    let mut fresh = EGraph::new();
    let f0 = fresh.add(ENode::Var(0))?;
    let f1 = fresh.add(ENode::Var(1))?;
    let loser = if other.find(o0)? == o0 { f1 } else { f0 };
    assert!(matches!(
        other_snap.class_digest(&fresh, loser),
        Err(EGraphError::InvalidClassId { .. })
    ));

    // P0-4b: Acyclic ancestors at depth >= 3 above cyclic SCCs never collide,
    // and multi-node mutual cycles stay insertion-order invariant.
    let build_above_cycle = |k: i64| -> Result<(EGraph, EClassId), EGraphError> {
        let mut g = EGraph::new();
        let x0 = g.add(ENode::Var(0))?;
        let ck = g.add(ENode::ConstInt(Int::from(k)))?;
        let cyc = g.add(ENode::AcMulti(EAcOp::Add, vec![x0, ck]))?;
        let _ = g.union(x0, cyc, SAFE_RULE)?;
        let _ = g.rebuild()?;
        let p1 = g.add(ENode::Unary(EUnaryOp::Neg, x0))?;
        let p2 = g.add(ENode::Unary(EUnaryOp::Neg, p1))?;
        let p3 = g.add(ENode::Unary(EUnaryOp::Neg, p2))?;
        let p4 = g.add(ENode::Unary(EUnaryOp::Neg, p3))?;
        Ok((g, p4))
    };
    let (ga, pa) = build_above_cycle(0)?;
    let (gb, pb) = build_above_cycle(1)?;
    let da = ga.canonical_digests();
    let db = gb.canonical_digests();
    assert_ne!(da.class_digest(&ga, pa)?, db.class_digest(&gb, pb)?);
    assert_ne!(da.graph_digest(), db.graph_digest());

    // Multi-node mutual cycle (x == Neg(y), y == Abs(x)) insertion-order invariance.
    let mut mc1 = EGraph::new();
    let mx1 = mc1.add(ENode::Var(0))?;
    let my1 = mc1.add(ENode::Var(1))?;
    let mny1 = mc1.add(ENode::Unary(EUnaryOp::Neg, my1))?;
    let max1 = mc1.add(ENode::Unary(EUnaryOp::Abs, mx1))?;
    let _ = mc1.union(mx1, mny1, SAFE_RULE)?;
    let _ = mc1.union(my1, max1, SAFE_RULE)?;
    let _ = mc1.rebuild()?;

    let mut mc2 = EGraph::new();
    let my2 = mc2.add(ENode::Var(1))?;
    let mx2 = mc2.add(ENode::Var(0))?;
    let max2 = mc2.add(ENode::Unary(EUnaryOp::Abs, mx2))?;
    let mny2 = mc2.add(ENode::Unary(EUnaryOp::Neg, my2))?;
    let _ = mc2.union(my2, max2, SAFE_RULE)?;
    let _ = mc2.union(mx2, mny2, SAFE_RULE)?;
    let _ = mc2.rebuild()?;
    assert_eq!(mc1.canonical_digest(), mc2.canonical_digest());
    Ok(())
}
