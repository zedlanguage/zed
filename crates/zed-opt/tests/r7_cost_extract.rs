//! Unit, differential, and adversarial verification suite for cost-guided
//! acyclic/DAG-sharing e-graph extraction and Newtonian semiring fixpoint
//! acceleration (`R7-02a/cost-extract`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::error::Error;

use zed_ds::Id;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_opt::egraph::{
    BackoffScheduler, CostModel, DefaultCostModel, EAcOp, EBinOp, EClassId, EGraph, ENode,
    EUnaryOp, ExtractConfig, ExtractError, ExtractedDag, ExtractedId, ExtractedNode, MergeReason,
    ProofLawFlag, ProofLawSet, SchedulerConfig, extract_acyclic, extract_dag_aware,
    standard_algebraic_rules, verify_extracted_dag_acyclic,
};
use zed_opt::newton_fix::{
    BitsetSemiring, BoolSemiring, IdempotentSemiring, MinMaxBottleneck, NewtonConfig, NewtonError,
    PolyExpr, PolySystem, PolyTerm, PolyVar, SelectiveSuperiorSemiring, TropicalI64, TropicalU64,
    TropicalWeighted, kleene_star_matrix, solve_kleene_naive, solve_newton,
    solve_selective_superior,
};

type TestRes = Result<(), Box<dyn Error>>;

/// Custom cost model assigning explicit per-tag weights to `ENode::Op` for
/// deterministic DAG-sharing and mutual-swap cycle tests.
struct TagWeightCostModel {
    op_weights: [(u32, u64); 6],
}

impl CostModel for TagWeightCostModel {
    fn op_cost(&self, node: &ENode) -> u64 {
        match node {
            ENode::Op { tag, .. } => {
                for &(t, w) in &self.op_weights {
                    if t == *tag {
                        return w;
                    }
                }
                DefaultCostModel::default().op_cost(node)
            }
            other => DefaultCostModel::default().op_cost(other),
        }
    }
}

#[test]
fn knuth_dijkstra_extraction_cycles_tiebreaks_and_all_node_variants() -> TestRes {
    // Handle Id + Display + config validation + DirtyEGraph + InvalidRootClass.
    assert_eq!(ExtractedId::from_u32(7).to_u32(), 7);
    assert_eq!(format!("{}", ExtractedId(7)), "x7");
    assert_eq!(
        ExtractConfig {
            max_nodes: 0,
            dag_refine_passes: 2,
        }
        .validate(),
        Err(ExtractError::InvalidConfig { field: "max_nodes" })
    );

    let model = DefaultCostModel::default();
    let cfg = ExtractConfig::default();

    let mut dirty = EGraph::new();
    let d0 = dirty.add(ENode::Var(0))?;
    let d1 = dirty.add(ENode::Var(1))?;
    let _ = dirty.union(d0, d1, MergeReason::Congruence)?;
    assert_eq!(
        extract_acyclic(&dirty, d0, &model, cfg),
        Err(ExtractError::DirtyEGraph)
    );
    assert_eq!(
        extract_dag_aware(&dirty, d0, &model, cfg),
        Err(ExtractError::DirtyEGraph)
    );
    dirty.rebuild()?;
    assert!(matches!(
        extract_acyclic(&dirty, EClassId(99), &model, cfg),
        Err(ExtractError::InvalidRootClass { id, .. }) if id == EClassId(99)
    ));

    // Saturated cyclic e-graph: a == a + 0 == neg(neg(a)) == a * 1 -> extracts cheap `Var(0)`.
    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0))?;
    let zero = eg.add(ENode::ConstInt(Int::zero()))?;
    let one = eg.add(ENode::ConstInt(Int::one()))?;
    let nx = eg.add(ENode::Unary(EUnaryOp::Neg, x))?;
    let nnx = eg.add(ENode::Unary(EUnaryOp::Neg, nx))?;
    let add0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![nnx, zero]))?;
    let mul1 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![add0, one]))?;
    let _ = BackoffScheduler::default().saturate(&mut eg, &standard_algebraic_rules())?;
    let dag = extract_acyclic(&eg, mul1, &model, cfg)?;
    assert!(dag.is_postorder());
    assert_eq!(verify_extracted_dag_acyclic(&dag), Ok(()));
    assert_eq!(dag.nodes, vec![ExtractedNode::Var(0)]);
    assert_eq!(dag.root, ExtractedId(0));
    assert_eq!(dag.total_tree_cost, model.var_cost);
    assert_eq!(dag.total_dag_cost, model.var_cost);

    // NodeLimitExceeded refusal.
    let mut lim_eg = EGraph::new();
    let lx = lim_eg.add(ENode::Var(0))?;
    let lneg = lim_eg.add(ENode::Unary(EUnaryOp::Neg, lx))?;
    assert_eq!(
        extract_acyclic(
            &lim_eg,
            lneg,
            &model,
            ExtractConfig {
                max_nodes: 1,
                dag_refine_passes: 1,
            },
        ),
        Err(ExtractError::NodeLimitExceeded { limit: 1 })
    );
    assert_eq!(
        extract_dag_aware(
            &lim_eg,
            lneg,
            &model,
            ExtractConfig {
                max_nodes: 1,
                dag_refine_passes: 1,
            },
        ),
        Err(ExtractError::NodeLimitExceeded { limit: 1 })
    );

    // Truly ungrounded cyclic classes (self-loop & mutual 2-cycle) -> NoAcyclicRepresentative.
    // Build a class whose only admissible rep is cyclic via `Wipe` self-loop merged with Var.
    let mut cyc = EGraph::new();
    let cv = cyc.add(ENode::Var(0))?;
    let cw = cyc.add(ENode::Unary(EUnaryOp::Wipe, cv))?;
    let _ = cyc.union(cv, cw, MergeReason::Congruence)?;
    cyc.rebuild()?;
    assert!(matches!(
        extract_acyclic(&cyc, cv, &model, cfg),
        Err(ExtractError::NoAcyclicRepresentative { .. })
    ));
    assert!(matches!(
        extract_dag_aware(&cyc, cv, &model, cfg),
        Err(ExtractError::NoAcyclicRepresentative { .. })
    ));

    // All ENode / ExtractedNode variants extracted cleanly in strict post-order.
    let mut all_eg = EGraph::new();
    let v0 = all_eg.add(ENode::Var(0))?;
    let ci = all_eg.add(ENode::ConstInt(Int::from(7)))?;
    let cr = all_eg.add(ENode::ConstRat(Rat::new(Int::from(3), Int::from(4))?))?;
    let cf64 = all_eg.add(ENode::ConstF64(CanonF64::new(1.5)))?;
    let cf32 = all_eg.add(ENode::ConstF32(CanonF32::new(0.25)))?;
    let cb = all_eg.add(ENode::ConstBool(true))?;
    let un = all_eg.add(ENode::Unary(EUnaryOp::Neg, ci))?;
    let bin = all_eg.add(ENode::Binary(EBinOp::Sub, un, v0))?;
    let ac = all_eg.add(ENode::AcMulti(EAcOp::Add, vec![bin, v0]))?;
    let sel = all_eg.add(ENode::CtSelect {
        cond: cb,
        then_val: ac,
        else_val: bin,
    })?;
    let root = all_eg.add(ENode::Op {
        tag: 42,
        args: vec![sel, cr, cf64, cf32],
    })?;
    let all_dag = extract_acyclic(&all_eg, root, &model, cfg)?;
    assert!(all_dag.is_postorder() && verify_extracted_dag_acyclic(&all_dag).is_ok());
    assert!(all_dag.total_dag_cost < all_dag.total_tree_cost);

    // Deterministic tie-breaking across all ENode variants independent of insertion order.
    let build_tie = |rev: bool| -> Result<ExtractedDag, Box<dyn Error>> {
        let mut g = EGraph::new();
        let a = g.add(ENode::ConstInt(Int::from(1)))?;
        let b = g.add(ENode::ConstInt(Int::from(2)))?;
        let c_rat = g.add(ENode::ConstRat(Rat::new(Int::from(1), Int::from(2))?))?;
        let c_rat2 = g.add(ENode::ConstRat(Rat::new(Int::from(3), Int::from(4))?))?;
        let c_f32a = g.add(ENode::ConstF32(CanonF32::new(1.0)))?;
        let c_f32b = g.add(ENode::ConstF32(CanonF32::new(2.0)))?;
        let c_f64a = g.add(ENode::ConstF64(CanonF64::new(1.0)))?;
        let c_f64b = g.add(ENode::ConstF64(CanonF64::new(2.0)))?;
        let c_b0 = g.add(ENode::ConstBool(false))?;
        let c_b1 = g.add(ENode::ConstBool(true))?;
        let v0 = g.add(ENode::Var(0))?;
        let v1 = g.add(ENode::Var(1))?;
        let n_sub = g.add(ENode::Binary(EBinOp::Sub, a, b))?;
        let n_div = g.add(ENode::Binary(EBinOp::Div, a, b))?;
        let n_neg_a = g.add(ENode::Unary(EUnaryOp::Neg, a))?;
        let n_abs_b = g.add(ENode::Unary(EUnaryOp::Abs, b))?;
        let n_ac1 = g.add(ENode::AcMulti(EAcOp::Add, vec![a, b]))?;
        let n_ac2 = g.add(ENode::AcMulti(EAcOp::Mul, vec![a, b]))?;
        let n_sel1 = g.add(ENode::CtSelect {
            cond: c_b0,
            then_val: a,
            else_val: b,
        })?;
        let n_sel2 = g.add(ENode::CtSelect {
            cond: c_b1,
            then_val: b,
            else_val: a,
        })?;
        let n_op1 = g.add(ENode::Op {
            tag: 1,
            args: vec![c_rat, c_b0],
        })?;
        let n_op2 = g.add(ENode::Op {
            tag: 2,
            args: vec![c_rat, c_b0],
        })?;
        let pairs = [
            (a, b),
            (c_rat, c_rat2),
            (c_f32a, c_f32b),
            (c_f64a, c_f64b),
            (c_b0, c_b1),
            (v0, v1),
            (n_sub, n_div),
            (n_neg_a, n_abs_b),
            (n_ac1, n_ac2),
            (n_sel1, n_sel2),
            (n_op1, n_op2),
            (n_sub, n_op1),
        ];
        if rev {
            for &(u, v) in pairs.iter().rev() {
                let _ = g.union(v, u, MergeReason::Congruence)?;
            }
        } else {
            for &(u, v) in &pairs {
                let _ = g.union(u, v, MergeReason::Congruence)?;
            }
        }
        g.rebuild()?;
        Ok(extract_acyclic(&g, n_sub, &model, cfg)?)
    };
    assert_eq!(build_tie(false)?, build_tie(true)?);

    // verify_extracted_dag_acyclic rejects empty, out-of-bounds, self-loop, and mutual cycle.
    let empty_dag = ExtractedDag {
        nodes: vec![],
        source_classes: vec![],
        root: ExtractedId(0),
        total_tree_cost: 0,
        total_dag_cost: 0,
        root_is_secret: false,
        contains_wipe: false,
    };
    assert!(!empty_dag.is_postorder() && verify_extracted_dag_acyclic(&empty_dag).is_err());

    let oob_dag = ExtractedDag {
        nodes: vec![ExtractedNode::Unary(EUnaryOp::Neg, ExtractedId(5))],
        source_classes: vec![EClassId(0)],
        root: ExtractedId(0),
        total_tree_cost: 2,
        total_dag_cost: 2,
        root_is_secret: false,
        contains_wipe: false,
    };
    assert!(!oob_dag.is_postorder() && verify_extracted_dag_acyclic(&oob_dag).is_err());

    let mutual_cyc = ExtractedDag {
        nodes: vec![
            ExtractedNode::Unary(EUnaryOp::Neg, ExtractedId(1)),
            ExtractedNode::Unary(EUnaryOp::Abs, ExtractedId(0)),
        ],
        source_classes: vec![EClassId(0), EClassId(1)],
        root: ExtractedId(0),
        total_tree_cost: 4,
        total_dag_cost: 4,
        root_is_secret: false,
        contains_wipe: false,
    };
    assert!(matches!(
        verify_extracted_dag_acyclic(&mutual_cyc),
        Err(ExtractError::CyclicExtractedDag { .. })
    ));
    Ok(())
}

#[test]
fn dag_aware_extraction_shares_subexpressions_and_prevents_cycles() -> TestRes {
    // 1. Classic DAG-sharing improvement:
    //    S is expensive (cost 12) and forced by Y = Op(3, [S]).
    //    X has two reps:
    //      - rep_tree = Op(2, [ConstInt(1)]) -> op=9 + leaf=1 = tree cost 10 (wins Knuth-Dijkstra!)
    //      - rep_shared = Op(1, [S])         -> op=2 + S=12   = tree cost 14, DAG marginal cost 2!
    //    root = Binary(Sub, X, Y).
    //    Knuth-Dijkstra DAG cost = S(12) + Y(3) + 1(1) + X_tree(9) + Sub(3) = 28.
    //    DAG-aware refines X -> Op(1, [S]) -> DAG cost = S(12) + Y(3) + X_shared(2) + Sub(3) = 20!
    let custom = TagWeightCostModel {
        op_weights: [(1, 2), (2, 9), (3, 3), (4, 11), (10, 1), (11, 1)],
    };
    let mut eg = EGraph::new();
    let v0 = eg.add(ENode::Var(0))?;
    let c1 = eg.add(ENode::ConstInt(Int::one()))?;
    let shared_s = eg.add(ENode::Op {
        tag: 4,
        args: vec![v0],
    })?; // cost 11 + 1 = 12
    let x_tree = eg.add(ENode::Op {
        tag: 2,
        args: vec![c1],
    })?; // cost 9 + 1 = 10
    let x_shared = eg.add(ENode::Op {
        tag: 1,
        args: vec![shared_s],
    })?; // tree cost 2 + 12 = 14, marginal DAG cost 2
    let _ = eg.union(x_tree, x_shared, MergeReason::Congruence)?;
    eg.rebuild()?;
    let y = eg.add(ENode::Op {
        tag: 3,
        args: vec![shared_s],
    })?;
    let root = eg.add(ENode::Binary(EBinOp::Sub, x_tree, y))?;

    let cfg = ExtractConfig::default();
    let acyclic = extract_acyclic(&eg, root, &custom, cfg)?;
    let dag_zero = extract_dag_aware(
        &eg,
        root,
        &custom,
        ExtractConfig {
            dag_refine_passes: 0,
            ..cfg
        },
    )?;
    assert_eq!(acyclic, dag_zero);

    let dag_opt = extract_dag_aware(&eg, root, &custom, cfg)?;
    assert!(dag_opt.is_postorder() && verify_extracted_dag_acyclic(&dag_opt).is_ok());
    assert_eq!(acyclic.total_dag_cost, 28);
    assert_eq!(dag_opt.total_dag_cost, 20);
    assert!(dag_opt.total_dag_cost < acyclic.total_dag_cost);
    assert!(dag_opt.total_dag_cost <= dag_opt.total_tree_cost);

    // 2. Mutual-swap cycle-trap adversarial test:
    //    Siblings A and B each have a locally cheaper alternative referencing the other:
    //      A = { Op(2, [c1]) (cost 10), Op(10, [B]) (op 1) }
    //      B = { Op(2, [c2]) (cost 10), Op(11, [A]) (op 1) }
    //    root = Sub(A, B).
    //    DAG-aware may swap AT MOST ONE (e.g. A -> Op(10, [B])), NEVER both (no 2-cycle!).
    let mut trap = EGraph::new();
    let tc1 = trap.add(ENode::ConstInt(Int::from(1)))?;
    let tc2 = trap.add(ENode::ConstInt(Int::from(2)))?;
    let a_base = trap.add(ENode::Op {
        tag: 2,
        args: vec![tc1],
    })?;
    let b_base = trap.add(ENode::Op {
        tag: 2,
        args: vec![tc2],
    })?;
    let a_from_b = trap.add(ENode::Op {
        tag: 10,
        args: vec![b_base],
    })?;
    let b_from_a = trap.add(ENode::Op {
        tag: 11,
        args: vec![a_base],
    })?;
    let _ = trap.union(a_base, a_from_b, MergeReason::Congruence)?;
    let _ = trap.union(b_base, b_from_a, MergeReason::Congruence)?;
    trap.rebuild()?;
    let t_root = trap.add(ENode::Binary(EBinOp::Sub, a_base, b_base))?;

    let t_acyc = extract_acyclic(&trap, t_root, &custom, cfg)?;
    let t_dag = extract_dag_aware(&trap, t_root, &custom, cfg)?;
    assert!(t_dag.is_postorder() && verify_extracted_dag_acyclic(&t_dag).is_ok());
    assert!(t_dag.total_dag_cost < t_acyc.total_dag_cost);
    assert_eq!(t_dag.total_dag_cost, 14); // c2(1) + B(9) + A=Op(10,[B])(1) + Sub(3) = 14

    // 3. Shared-child alternative & 2-hop cycle guard (A -> C -> B -> A):
    let mut sh = EGraph::new();
    let sv0 = sh.add(ENode::Var(0))?;
    let sc1 = sh.add(ENode::ConstInt(Int::from(1)))?;
    let s_big = sh.add(ENode::Op {
        tag: 4,
        args: vec![sv0],
    })?;
    let sx_cur = sh.add(ENode::Op {
        tag: 2,
        args: vec![sc1, sv0],
    })?;
    let sx_alt = sh.add(ENode::Op {
        tag: 1,
        args: vec![s_big, sv0],
    })?;
    let _ = sh.union(sx_cur, sx_alt, MergeReason::Congruence)?;
    sh.rebuild()?;
    let sy = sh.add(ENode::Op {
        tag: 3,
        args: vec![s_big],
    })?;
    let sroot = sh.add(ENode::Binary(EBinOp::Sub, sx_cur, sy))?;
    let s_acyc = extract_acyclic(&sh, sroot, &custom, cfg)?;
    let s_dag = extract_dag_aware(&sh, sroot, &custom, cfg)?;
    assert!(s_dag.is_postorder() && s_dag.total_dag_cost < s_acyc.total_dag_cost);

    let mut hop = EGraph::new();
    let (h1, h2) = (
        hop.add(ENode::ConstInt(Int::from(1)))?,
        hop.add(ENode::ConstInt(Int::from(2)))?,
    );
    let ha = hop.add(ENode::Op {
        tag: 2,
        args: vec![h1],
    })?;
    let hb = hop.add(ENode::Op {
        tag: 2,
        args: vec![h2],
    })?;
    let hc = hop.add(ENode::Unary(EUnaryOp::Neg, hb))?;
    let ha_alt = hop.add(ENode::Op {
        tag: 10,
        args: vec![hc],
    })?;
    let hb_alt = hop.add(ENode::Op {
        tag: 11,
        args: vec![ha],
    })?;
    let _ = hop.union(ha, ha_alt, MergeReason::Congruence)?;
    let _ = hop.union(hb, hb_alt, MergeReason::Congruence)?;
    hop.rebuild()?;
    let hroot = hop.add(ENode::Binary(EBinOp::Sub, ha, hc))?;
    let h_dag = extract_dag_aware(&hop, hroot, &custom, cfg)?;
    assert!(h_dag.is_postorder() && verify_extracted_dag_acyclic(&h_dag).is_ok());

    // 4. Deep chain (> MAX_CYCLE_CHECK_STEPS = 256) exercises bounded cycle-guard cutoff cleanly.
    let mut deep = EGraph::new();
    let mut chain = deep.add(ENode::Var(0))?;
    for _ in 0..270 {
        chain = deep.add(ENode::Unary(EUnaryOp::Neg, chain))?;
    }
    let d_c1 = deep.add(ENode::ConstInt(Int::from(1)))?;
    let d_cur = deep.add(ENode::Op {
        tag: 2,
        args: vec![d_c1],
    })?;
    let d_alt = deep.add(ENode::Op {
        tag: 10,
        args: vec![chain],
    })?;
    let _ = deep.union(d_cur, d_alt, MergeReason::Congruence)?;
    deep.rebuild()?;
    let d_root = deep.add(ENode::Binary(EBinOp::Sub, d_cur, chain))?;
    let d_dag = extract_dag_aware(&deep, d_root, &custom, cfg)?;
    assert!(d_dag.is_postorder() && verify_extracted_dag_acyclic(&d_dag).is_ok());
    Ok(())
}

#[test]
fn cryptosafe_wipe_preservation_and_float_carrier_boundaries_in_extraction() -> TestRes {
    let model = DefaultCostModel::default();
    let cfg = ExtractConfig::default();

    // 1. Secret Wipe(sec_x) + 0 saturated -> extracts Wipe(sec_x) with root_is_secret & contains_wipe.
    let mut eg = EGraph::new();
    let sec_x = eg.add_secret(ENode::Var(0))?;
    let pub_x = eg.add(ENode::Var(1))?;
    let zero = eg.add(ENode::ConstInt(Int::zero()))?;
    let wipe_sec = eg.add(ENode::Unary(EUnaryOp::Wipe, sec_x))?;
    let wipe_add0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![wipe_sec, zero]))?;
    let _ = BackoffScheduler::default().saturate(&mut eg, &standard_algebraic_rules())?;
    let w_dag = extract_dag_aware(&eg, wipe_add0, &model, cfg)?;
    assert!(w_dag.root_is_secret && w_dag.contains_wipe && w_dag.is_postorder());
    assert_eq!(w_dag.nodes.len(), 2);

    // 2. Adversarial direct Wipe bypass: Wipe(pub_x) merged with Var(1) -> MUST extract Wipe(pub_x).
    let mut adv_dir = EGraph::new();
    let px = adv_dir.add(ENode::Var(1))?;
    let px2 = adv_dir.add(ENode::Var(2))?;
    let wp = adv_dir.add(ENode::Unary(EUnaryOp::Wipe, px2))?;
    let _ = adv_dir.union(px, wp, MergeReason::Congruence)?;
    adv_dir.rebuild()?;
    let d1 = extract_acyclic(&adv_dir, px, &model, cfg)?;
    let d2 = extract_dag_aware(&adv_dir, px, &model, cfg)?;
    assert!(d1.contains_wipe && d2.contains_wipe && d1 == d2);

    // 3. Adversarial nested Wipe bypass: Neg(Wipe(pub_x)) merged with ConstInt(5) -> MUST keep Wipe.
    let mut adv_nest = EGraph::new();
    let nx = adv_nest.add(ENode::Var(0))?;
    let nw = adv_nest.add(ENode::Unary(EUnaryOp::Wipe, nx))?;
    let neg_nw = adv_nest.add(ENode::Unary(EUnaryOp::Neg, nw))?;
    let c5 = adv_nest.add(ENode::ConstInt(Int::from(5)))?;
    let _ = adv_nest.union(neg_nw, c5, MergeReason::Congruence)?;
    adv_nest.rebuild()?;
    let dn = extract_dag_aware(&adv_nest, neg_nw, &model, cfg)?;
    assert!(dn.contains_wipe && dn.is_postorder());
    assert!(!dn.nodes.contains(&ExtractedNode::ConstInt(Int::from(5))));

    // 4. Float carrier boundaries (direct & compound float classes vs float comparisons):
    let mut flt_eg = EGraph::new();
    let f0 = flt_eg.add(ENode::ConstF64(CanonF64::new(0.0)))?;
    let i0 = flt_eg.add(ENode::ConstInt(Int::zero()))?;
    let _ = flt_eg.union(f0, i0, MergeReason::Congruence)?;
    flt_eg.rebuild()?;
    let fd = extract_acyclic(&flt_eg, f0, &model, cfg)?;
    assert_eq!(fd.nodes, vec![ExtractedNode::ConstF64(CanonF64::new(0.0))]);

    // P0-2 regression: compound float Sub(2.5, 2.5) merged with ConstInt(0)/ConstRat(0)/ConstBool(false)
    // MUST reject non-float literals and preserve the float expression, while float comparison
    // Lt(1.0, 2.0) merged with ConstBool(true) MUST still extract ConstBool(true).
    let mut cmp_flt = EGraph::new();
    let fa = cmp_flt.add(ENode::ConstF64(CanonF64::new(1.0)))?;
    let fb = cmp_flt.add(ENode::ConstF64(CanonF64::new(2.5)))?;
    let fsub = cmp_flt.add(ENode::Binary(EBinOp::Sub, fb, fb))?;
    let fneg = cmp_flt.add(ENode::Unary(EUnaryOp::Neg, fb))?;
    let fadd = cmp_flt.add(ENode::AcMulti(EAcOp::Add, vec![fa, fb]))?;
    let bt = cmp_flt.add(ENode::ConstBool(true))?;
    let bf = cmp_flt.add(ENode::ConstBool(false))?;
    let fsel = cmp_flt.add(ENode::CtSelect {
        cond: bt,
        then_val: fa,
        else_val: fb,
    })?;
    let ci0 = cmp_flt.add(ENode::ConstInt(Int::zero()))?;
    let cr0 = cmp_flt.add(ENode::ConstRat(Rat::new(Int::zero(), Int::one())?))?;
    let _ = cmp_flt.union(fsub, ci0, MergeReason::Congruence)?;
    let _ = cmp_flt.union(fsub, cr0, MergeReason::Congruence)?;
    let _ = cmp_flt.union(fsub, bf, MergeReason::Congruence)?;
    let _ = cmp_flt.union(fneg, bf, MergeReason::Congruence)?;
    let _ = cmp_flt.union(fadd, bf, MergeReason::Congruence)?;
    let _ = cmp_flt.union(fsel, bf, MergeReason::Congruence)?;
    let flt_lt = cmp_flt.add(ENode::Binary(EBinOp::Lt, fa, fb))?;
    let _ = cmp_flt.union(flt_lt, bt, MergeReason::Congruence)?;
    cmp_flt.rebuild()?;

    for fcls in [fsub, fneg, fadd, fsel] {
        let d_a = extract_acyclic(&cmp_flt, fcls, &model, cfg)?;
        let d_d = extract_dag_aware(&cmp_flt, fcls, &model, cfg)?;
        assert_eq!(d_a, d_d);
        assert!(!matches!(
            d_a.nodes[d_a.root.0 as usize],
            ExtractedNode::ConstInt(_) | ExtractedNode::ConstRat(_) | ExtractedNode::ConstBool(_)
        ));
    }
    let cmp_dag = extract_acyclic(&cmp_flt, flt_lt, &model, cfg)?;
    assert_eq!(cmp_dag.nodes, vec![ExtractedNode::ConstBool(true)]);

    // 5. Explicit ApproxOrReals saturation extracts ConstF64(0.0) for 2.5 - 2.5.
    let mut ap_eg = EGraph::new();
    let fx = ap_eg.add(ENode::ConstF64(CanonF64::new(2.5)))?;
    let fsub = ap_eg.add(ENode::Binary(EBinOp::Sub, fx, fx))?;
    let _ = BackoffScheduler::new(SchedulerConfig {
        active_flags: ProofLawSet::EXACT_DEFAULT.with(ProofLawFlag::ApproxOrReals),
        ..SchedulerConfig::default()
    })?
    .saturate(&mut ap_eg, &standard_algebraic_rules())?;
    let ap_dag = extract_acyclic(&ap_eg, fsub, &model, cfg)?;
    assert_eq!(
        ap_dag.nodes,
        vec![ExtractedNode::ConstF64(CanonF64::new(0.0))]
    );
    let _ = pub_x;
    Ok(())
}

fn check_semiring_laws<S: IdempotentSemiring>(samples: &[S]) {
    let (z, o) = (S::zero(), S::one());
    assert!(z.is_zero() && z.leq(&o));
    for a in samples {
        assert_eq!(a.add(a), *a);
        assert_eq!(a.add(&z), *a);
        assert_eq!(a.mul(&o), *a);
        assert_eq!(a.mul(&z), z);
        assert!(z.leq(a) && a.leq(a));
        let st = a.star();
        assert_eq!(o.add(&a.mul(&st)), st);
        for b in samples {
            assert_eq!(a.add(b), b.add(a));
            assert_eq!(a.mul(b), b.mul(a));
            for c in samples {
                assert_eq!(a.mul(&b.add(c)), a.mul(b).add(&a.mul(c)));
            }
        }
    }
}

#[test]
fn semiring_axioms_and_newton_vs_kleene_vs_knuth_differential_parity() -> TestRes {
    // Handle Id + Display + config/var/empty/kleene_star edge checks.
    assert_eq!(PolyVar::from_u32(3).to_u32(), 3);
    assert_eq!(format!("{}", PolyVar(3)), "x3");
    assert_eq!(
        NewtonConfig {
            max_rounds: 0,
            max_scc_dim: 4,
        }
        .validate(),
        Err(NewtonError::InvalidConfig {
            field: "max_rounds"
        })
    );
    assert_eq!(
        NewtonConfig {
            max_rounds: 4,
            max_scc_dim: 0,
        }
        .validate(),
        Err(NewtonError::InvalidConfig {
            field: "max_scc_dim"
        })
    );
    assert_eq!(
        solve_kleene_naive(&PolySystem::<BoolSemiring>::new(), 0),
        Err(NewtonError::InvalidConfig {
            field: "max_rounds"
        })
    );
    let (empty_v, empty_rep) =
        solve_newton(&PolySystem::<TropicalU64>::new(), NewtonConfig::default())?;
    assert!(empty_v.is_empty() && empty_rep.converged && empty_rep.scc_count == 0);
    let mut empty_mat: Vec<TropicalU64> = Vec::new();
    kleene_star_matrix(&mut empty_mat, 0)?;
    let mut bad_mat = vec![TropicalU64::Inf; 3];
    assert_eq!(
        kleene_star_matrix(&mut bad_mat, 2),
        Err(NewtonError::MatrixDimMismatch { dim: 2, len: 3 })
    );
    assert_eq!(
        kleene_star_matrix(&mut empty_mat, usize::MAX),
        Err(NewtonError::MatrixDimMismatch {
            dim: usize::MAX,
            len: 0,
        })
    );

    let mut bad_sys = PolySystem::<BoolSemiring>::with_vars(1);
    assert!(
        bad_sys
            .push_term(PolyVar(5), PolyTerm::constant(BoolSemiring(true)))
            .is_err()
    );
    bad_sys.push_term(
        PolyVar(0),
        PolyTerm::new(BoolSemiring(true), vec![PolyVar(4)]),
    )?;
    let exp_bad = NewtonError::InvalidVar {
        var: PolyVar(4),
        num_vars: 1,
    };
    assert_eq!(bad_sys.validate().err(), Some(exp_bad.clone()));
    assert_eq!(
        solve_newton(&bad_sys, NewtonConfig::default()).err(),
        Some(exp_bad.clone())
    );
    assert_eq!(
        solve_newton(
            &PolySystem::<BoolSemiring>::new(),
            NewtonConfig {
                max_rounds: 0,
                max_scc_dim: 4,
            },
        )
        .err(),
        Some(NewtonError::InvalidConfig {
            field: "max_rounds"
        })
    );
    assert_eq!(
        solve_selective_superior(&bad_sys).err(),
        Some(exp_bad.clone())
    );
    assert_eq!(solve_kleene_naive(&bad_sys, 10).err(), Some(exp_bad));

    // Check algebraic laws across all 6 built-in semirings.
    check_semiring_laws(&[BoolSemiring(false), BoolSemiring(true)]);
    check_semiring_laws(&[
        TropicalU64::Inf,
        TropicalU64::Finite(0),
        TropicalU64::Finite(3),
        TropicalU64::Finite(7),
    ]);
    check_semiring_laws(&[
        TropicalI64::Inf,
        TropicalI64::NegInf,
        TropicalI64::Finite(-2),
        TropicalI64::Finite(0),
        TropicalI64::Finite(5),
    ]);
    check_semiring_laws(&[
        MinMaxBottleneck(0),
        MinMaxBottleneck(5),
        MinMaxBottleneck(20),
        MinMaxBottleneck(u64::MAX),
    ]);
    check_semiring_laws(&[
        TropicalWeighted::Inf,
        TropicalWeighted::Finite(0, 0),
        TropicalWeighted::Finite(2, 5),
        TropicalWeighted::Finite(2, 1),
        TropicalWeighted::Finite(4, 0),
    ]);
    check_semiring_laws(&[
        BitsetSemiring(0),
        BitsetSemiring(0b0101),
        BitsetSemiring(0b1100),
        BitsetSemiring(u64::MAX),
    ]);
    assert_eq!(
        TropicalU64::Inf.cmp_better(&TropicalU64::Inf),
        Ordering::Equal
    );
    assert_eq!(
        TropicalU64::Inf.cmp_better(&TropicalU64::Finite(1)),
        Ordering::Greater
    );
    assert_eq!(
        TropicalWeighted::Inf.cmp_better(&TropicalWeighted::Inf),
        Ordering::Equal
    );
    assert_eq!(
        TropicalWeighted::Inf.cmp_better(&TropicalWeighted::Finite(1, 0)),
        Ordering::Greater
    );
    assert_eq!(
        TropicalWeighted::Finite(1, 0).cmp_better(&TropicalWeighted::Inf),
        Ordering::Less
    );
    assert_eq!(
        MinMaxBottleneck(10).cmp_better(&MinMaxBottleneck(5)),
        Ordering::Less
    );

    let cfg = NewtonConfig::default();

    // 1. BoolSemiring cyclic + quadratic reachability: 3-way parity.
    let mut bsys = PolySystem::new();
    let (b0, b1, b2, b3) = (
        bsys.add_equation(PolyExpr::new().with_term(PolyTerm::constant(BoolSemiring(true)))),
        bsys.add_equation(PolyExpr::new()),
        bsys.add_equation(PolyExpr::new()),
        bsys.add_equation(PolyExpr::new()),
    );
    bsys.push_term(b1, PolyTerm::new(BoolSemiring(true), vec![b0]))?;
    bsys.push_term(b1, PolyTerm::new(BoolSemiring(true), vec![b2]))?;
    bsys.push_term(b2, PolyTerm::new(BoolSemiring(true), vec![b0, b1]))?;
    bsys.push_term(b3, PolyTerm::new(BoolSemiring(true), vec![b3]))?; // unreachable self-loop
    let (bn, bn_rep) = solve_newton(&bsys, cfg)?;
    let (bk, _) = solve_kleene_naive(&bsys, 64)?;
    let bd = solve_selective_superior(&bsys)?;
    assert!(bn_rep.converged && bn == bk && bn == bd);
    assert_eq!(
        bn,
        vec![
            BoolSemiring(true),
            BoolSemiring(true),
            BoolSemiring(true),
            BoolSemiring(false)
        ]
    );

    // 2. MinMaxBottleneck cyclic network + quadratic bottleneck join: 3-way parity.
    let mut msys = PolySystem::with_vars(4);
    msys.push_term(PolyVar(0), PolyTerm::constant(MinMaxBottleneck(100)))?;
    msys.push_term(
        PolyVar(0),
        PolyTerm::new(MinMaxBottleneck(80), vec![PolyVar(2)]),
    )?;
    msys.push_term(
        PolyVar(1),
        PolyTerm::new(MinMaxBottleneck(60), vec![PolyVar(0)]),
    )?;
    msys.push_term(
        PolyVar(1),
        PolyTerm::new(MinMaxBottleneck(90), vec![PolyVar(2)]),
    )?;
    msys.push_term(
        PolyVar(2),
        PolyTerm::new(MinMaxBottleneck(70), vec![PolyVar(0)]),
    )?;
    msys.push_term(
        PolyVar(3),
        PolyTerm::new(MinMaxBottleneck(95), vec![PolyVar(1), PolyVar(2)]),
    )?;
    let (mn, m_rep) = solve_newton(&msys, cfg)?;
    let (mk, _) = solve_kleene_naive(&msys, 64)?;
    let md = solve_selective_superior(&msys)?;
    assert!(m_rep.converged && mn == mk && mn == md);
    assert_eq!(
        mn,
        vec![
            MinMaxBottleneck(100),
            MinMaxBottleneck(70),
            MinMaxBottleneck(70),
            MinMaxBottleneck(70)
        ]
    );

    // 3. TropicalWeighted multi-objective lexicographic tie-break: 3-way parity.
    let mut wsys = PolySystem::with_vars(3);
    wsys.push_term(
        PolyVar(0),
        PolyTerm::constant(TropicalWeighted::Finite(2, 10)),
    )?;
    wsys.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalWeighted::Finite(1, 1), vec![PolyVar(1)]),
    )?;
    wsys.push_term(
        PolyVar(1),
        PolyTerm::constant(TropicalWeighted::Finite(1, 2)),
    )?;
    wsys.push_term(
        PolyVar(2),
        PolyTerm::new(TropicalWeighted::Finite(0, 1), vec![PolyVar(0), PolyVar(1)]),
    )?;
    let (wn, w_rep) = solve_newton(&wsys, cfg)?;
    let (wk, _) = solve_kleene_naive(&wsys, 64)?;
    let wd = solve_selective_superior(&wsys)?;
    assert!(w_rep.converged && wn == wk && wn == wd);
    assert_eq!(wn[0], TropicalWeighted::Finite(2, 3));
    assert_eq!(wn[2], TropicalWeighted::Finite(3, 6));

    // 4. Non-selective BitsetSemiring across cyclic SCC: Newton == Kleene.
    let mut ssys = PolySystem::with_vars(3);
    ssys.push_term(PolyVar(0), PolyTerm::constant(BitsetSemiring(0b0011)))?;
    ssys.push_term(
        PolyVar(0),
        PolyTerm::new(BitsetSemiring(0b1111), vec![PolyVar(1)]),
    )?;
    ssys.push_term(PolyVar(1), PolyTerm::constant(BitsetSemiring(0b0110)))?;
    ssys.push_term(
        PolyVar(1),
        PolyTerm::new(BitsetSemiring(0b1010), vec![PolyVar(0)]),
    )?;
    ssys.push_term(
        PolyVar(2),
        PolyTerm::new(BitsetSemiring(0b1111), vec![PolyVar(0), PolyVar(1)]),
    )?;
    let (sn, s_rep) = solve_newton(&ssys, cfg)?;
    let (sk, _) = solve_kleene_naive(&ssys, 64)?;
    assert!(s_rep.converged && sn == sk);
    assert_eq!(sn[0], BitsetSemiring(0b0111));
    assert_eq!(sn[1], BitsetSemiring(0b0110));
    assert_eq!(sn[2], BitsetSemiring(0b0110));

    // 5. TropicalI64 with negative weights & quadratic negative cycle -> NegInf in <= c + 1 rounds.
    let mut isys = PolySystem::with_vars(3);
    isys.push_term(PolyVar(0), PolyTerm::constant(TropicalI64::Finite(1)))?;
    isys.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalI64::Finite(0), vec![PolyVar(1)]),
    )?;
    isys.push_term(
        PolyVar(1),
        PolyTerm::new(TropicalI64::Finite(-2), vec![PolyVar(0), PolyVar(0)]),
    )?;
    isys.push_term(
        PolyVar(2),
        PolyTerm::new(TropicalI64::Finite(5), vec![PolyVar(1)]),
    )?;
    let (iv, i_rep) = solve_newton(&isys, cfg)?;
    assert!(i_rep.converged && i_rep.rounds <= 3);
    assert_eq!(
        iv,
        vec![
            TropicalI64::NegInf,
            TropicalI64::NegInf,
            TropicalI64::NegInf
        ]
    );
    Ok(())
}

#[test]
fn newton_strict_acceleration_over_kleene_and_scc_dim_bound() -> TestRes {
    // 12-variable single cyclic SCC with linear cycle + quadratic shortcut coupling:
    //   X_11 = 1 ⊕ (1 ⊗ X_0)
    //   X_i  = (1 ⊗ X_{i+1}) ⊕ (2 ⊗ X_{11} ⊗ X_{11})  for i < 11
    let c = 12usize;
    let mut sys = PolySystem::with_vars(c);
    sys.push_term(
        PolyVar((c - 1) as u32),
        PolyTerm::constant(TropicalU64::Finite(1)),
    )?;
    sys.push_term(
        PolyVar((c - 1) as u32),
        PolyTerm::new(TropicalU64::Finite(1), vec![PolyVar(0)]),
    )?;
    // Include an explicit zero-coeff term and an unsorted direct PolyTerm to test robustness.
    sys.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalU64::Inf, vec![PolyVar(1)]),
    )?;
    for i in 0..(c - 1) {
        let vi = PolyVar(i as u32);
        let vn = PolyVar((i + 1) as u32);
        sys.push_term(vi, PolyTerm::new(TropicalU64::Finite(1), vec![vn]))?;
        if i == 0 {
            // Unsorted direct struct construction (repeated var + non-adjacent order).
            sys.push_term(
                vi,
                PolyTerm {
                    coeff: TropicalU64::Finite(50),
                    vars: vec![PolyVar((c - 1) as u32), vn, PolyVar((c - 1) as u32)],
                },
            )?;
        }
    }

    let (vn, n_rep) = solve_newton(&sys, NewtonConfig::default())?;
    let (vk, k_rep) = solve_kleene_naive(&sys, 64)?;
    let vd = solve_selective_superior(&sys)?;

    assert_eq!(vn, vk);
    assert_eq!(vn, vd);
    assert!(n_rep.converged && k_rep.converged);
    assert_eq!(n_rep.scc_count, 1);
    assert_eq!(n_rep.max_scc_dim, c);
    assert!(n_rep.rounds <= c + 1);
    assert!(
        n_rep.rounds < k_rep.rounds,
        "expected Newton ({}) to strictly beat naive Kleene ({})",
        n_rep.rounds,
        k_rep.rounds
    );
    assert_eq!(vn[0], TropicalU64::Finite(c as u64));
    assert_eq!(vn[c - 1], TropicalU64::Finite(1));

    // Non-converged report when max_rounds = 1 on a 2-step quadratic SCC.
    let mut qsys = PolySystem::with_vars(2);
    qsys.push_term(PolyVar(0), PolyTerm::constant(TropicalU64::Finite(1)))?;
    qsys.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalU64::Finite(0), vec![PolyVar(1)]),
    )?;
    qsys.push_term(
        PolyVar(1),
        PolyTerm::new(TropicalU64::Finite(0), vec![PolyVar(0), PolyVar(0)]),
    )?;
    let (_, q_short) = solve_newton(
        &qsys,
        NewtonConfig {
            max_rounds: 1,
            max_scc_dim: 8,
        },
    )?;
    assert!(!q_short.converged && q_short.rounds == 1);
    let (_, k_short) = solve_kleene_naive(&qsys, 1)?;
    assert!(!k_short.converged && k_short.rounds == 1);

    // Kerr Ω(c^3) max_scc_dim cap refuses c = 12 when max_scc_dim = 8.
    let cap8 = NewtonConfig {
        max_rounds: 32,
        max_scc_dim: 8,
    };
    assert_eq!(
        solve_newton(&sys, cap8),
        Err(NewtonError::SccDimExceeded { dim: 12, limit: 8 })
    );

    // P1-1 regression: dead zero-coefficient back-edge does NOT create a spurious SCC cycle.
    let mut dead_edge = PolySystem::with_vars(10);
    dead_edge.push_term(PolyVar(0), PolyTerm::constant(TropicalU64::Finite(1)))?;
    for i in 1..10u32 {
        dead_edge.push_term(
            PolyVar(i),
            PolyTerm::new(TropicalU64::Finite(1), vec![PolyVar(i - 1)]),
        )?;
    }
    dead_edge.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalU64::Inf, vec![PolyVar(9)]),
    )?;
    let cap1 = NewtonConfig {
        max_rounds: 8,
        max_scc_dim: 1,
    };
    let (de_vals, de_rep) = solve_newton(&dead_edge, cap1)?;
    assert!(de_rep.converged && de_rep.scc_count == 10 && de_rep.max_scc_dim == 1);
    assert_eq!(de_vals[9], TropicalU64::Finite(10));

    // IndexedMinHeap multi-seed + equal-cost tie + decrease-key differential parity.
    let mut hsys = PolySystem::with_vars(8);
    for (i, w) in [20u64, 15, 15, 30, 10, 25, 5, 40].into_iter().enumerate() {
        hsys.push_term(
            PolyVar(i as u32),
            PolyTerm::constant(TropicalU64::Finite(w)),
        )?;
    }
    for (dst, w, src) in [(7u32, 2u64, 6u32), (3, 3, 6), (0, 1, 7)] {
        hsys.push_term(
            PolyVar(dst),
            PolyTerm::new(TropicalU64::Finite(w), vec![PolyVar(src)]),
        )?;
    }
    let (hn, _) = solve_newton(&hsys, NewtonConfig::default())?;
    let hd = solve_selective_superior(&hsys)?;
    assert_eq!(hn, hd);
    assert_eq!(
        (hd[7], hd[0]),
        (TropicalU64::Finite(7), TropicalU64::Finite(8))
    );
    Ok(())
}
