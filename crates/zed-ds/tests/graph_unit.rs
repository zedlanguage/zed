//! Comprehensive unit tests for `DiGraph`, `topo_sort`, `tarjan_scc`,
//! `bourdoncle_wto`, and Cooper-Harvey-Kennedy `Dominators`.

use std::collections::BTreeSet;

use zed_ds::{
    DiGraph, DiGraphBuilder, Dominators, DsError, NodeId, WtoElem, bourdoncle_wto,
    bourdoncle_wto_all, tarjan_scc, topo_sort,
};

/// Verifies Bourdoncle's two defining WTO invariants on any graph and entry:
/// 1. Every vertex in the WTO appears exactly once.
/// 2. Every edge `(u, v)` between vertices in the WTO either goes strictly forward
///    (`pos[u] < pos[v]`) OR `v` is an ancestor component head enclosing `u`.
fn assert_valid_wto(g: &DiGraph, wto: &[WtoElem]) {
    let mut flat = Vec::new();
    for e in wto {
        e.flatten_into(&mut flat);
    }
    let n = g.node_count();
    let mut pos = vec![usize::MAX; n];
    for (idx, &v) in flat.iter().enumerate() {
        assert_eq!(pos[v.index()], usize::MAX, "duplicate vertex {v} in WTO");
        pos[v.index()] = idx;
    }

    // Collect ancestor component heads enclosing each vertex.
    let mut ancestors: Vec<Vec<NodeId>> = vec![Vec::new(); n];
    fn walk(elems: &[WtoElem], heads: &mut Vec<NodeId>, out: &mut [Vec<NodeId>]) {
        for elem in elems {
            match elem {
                WtoElem::Vertex(v) => {
                    out[v.index()] = heads.clone();
                }
                WtoElem::Component { head, body } => {
                    heads.push(*head);
                    out[head.index()] = heads.clone();
                    walk(body, heads, out);
                    heads.pop();
                }
            }
        }
    }
    let mut heads = Vec::new();
    walk(wto, &mut heads, &mut ancestors);

    for &u in &flat {
        for &v in g.successors(u) {
            assert_ne!(pos[v.index()], usize::MAX, "reachable {v} missing from WTO");
            if pos[u.index()] >= pos[v.index()] {
                assert!(
                    ancestors[u.index()].contains(&v),
                    "feedback edge {u} -> {v} does not target an ancestor component head (ancestors={:?})",
                    ancestors[u.index()]
                );
            }
        }
    }
}

#[test]
fn digraph_csr_reverse_and_topo_sort_dag_and_cycle_witness() {
    let mut b = DiGraphBuilder::new().with_edge_capacity(8);
    let n0 = b.add_node().unwrap();
    let n1 = b.add_node().unwrap();
    let n2 = b.add_node().unwrap();
    let n3 = b.add_node().unwrap();
    b.try_add_edge(n0, n2).unwrap();
    b.try_add_edge(n0, n1).unwrap();
    b.try_add_edge(n1, n3).unwrap();
    b.try_add_edge(n2, n3).unwrap();
    assert!(matches!(
        b.try_add_edge(NodeId(9), n0),
        Err(DsError::NodeOutOfBounds { .. })
    ));
    assert!(matches!(
        b.try_add_edge(n0, NodeId(9)),
        Err(DsError::NodeOutOfBounds { .. })
    ));

    let g = b.build();
    assert_eq!(g.node_count(), 4);
    assert_eq!(g.edge_count(), 4);
    assert_eq!(g.out_degree(n0), 2);
    assert_eq!(g.successors(NodeId(99)), &[]);

    // Auto-growing add_edge on Default builder + out-of-bounds edges ignored by from_edges.
    let mut auto_b = DiGraphBuilder::default();
    auto_b.add_edge(NodeId(0), NodeId(2));
    let auto_g = auto_b.build();
    assert_eq!(auto_g.node_count(), 3);
    assert_eq!(auto_g.successors(NodeId(0)), &[NodeId(2)]);
    let filtered = DiGraph::from_edges(2, &[(NodeId(0), NodeId(1)), (NodeId(0), NodeId(99))]);
    assert_eq!(filtered.edge_count(), 1);
    assert_eq!(DiGraph::default().node_count(), 0);
    assert_eq!(DiGraph::default(), DiGraph::from_edges(0, &[]));
    let checked = DiGraph::try_from_edges(2, &[(NodeId(0), NodeId(1))]).unwrap();
    assert_eq!(checked, filtered);
    assert!(matches!(
        DiGraph::try_from_edges(2, &[(NodeId(9), NodeId(1))]),
        Err(DsError::NodeOutOfBounds {
            node: NodeId(9),
            node_count: 2
        })
    ));
    assert!(matches!(
        DiGraph::try_from_edges(2, &[(NodeId(0), NodeId(99))]),
        Err(DsError::NodeOutOfBounds {
            node: NodeId(99),
            node_count: 2
        })
    ));

    // Min-heap tie-breaking produces strictly ascending deterministic order `[0, 1, 2, 3]`.
    assert_eq!(topo_sort(&g), Ok(vec![n0, n1, n2, n3]));

    let rev = g.reverse();
    assert_eq!(rev.successors(n3), &[n1, n2]);
    assert_eq!(rev.successors(n0), &[]);

    // Cyclic graph returns an actual directed elementary cycle `[v0, ..., vk, v0]`.
    let mut cb = DiGraphBuilder::with_nodes(4);
    cb.add_edge(n0, n1);
    cb.add_edge(n1, n2);
    cb.add_edge(n2, n3);
    cb.add_edge(n3, n1);
    let cg = cb.build();
    let cyc = topo_sort(&cg).unwrap_err();
    assert!(cyc.len() >= 2);
    assert_eq!(cyc.first(), cyc.last());
    for pair in cyc.windows(2) {
        assert!(cg.successors(pair[0]).contains(&pair[1]));
    }
}

#[test]
fn tarjan_scc_handles_complex_components_self_loops_and_deep_50k_chain() {
    // 0 -> 1 -> 2 -> 0 (SCC A), 2 -> 3 -> 4 -> 3 (SCC B), 4 -> 5 (singleton), 5 -> 5 (self-loop).
    let mut b = DiGraphBuilder::with_nodes(6);
    for (u, v) in [
        (0, 1),
        (1, 2),
        (2, 0),
        (2, 3),
        (3, 4),
        (4, 3),
        (4, 5),
        (5, 5),
    ] {
        b.add_edge(NodeId(u), NodeId(v));
    }
    let g = b.build();
    let scc = tarjan_scc(&g);
    assert_eq!(scc.components.len(), 3);
    assert!(!scc.is_dag(&g));
    assert_eq!(scc.component_id(NodeId(0)), scc.component_id(NodeId(2)));
    assert_eq!(scc.component_id(NodeId(3)), scc.component_id(NodeId(4)));
    assert_ne!(scc.component_id(NodeId(0)), scc.component_id(NodeId(3)));
    assert_eq!(scc.component_id(NodeId(99)), None);
    // Reverse topological order: sink {5} < {3,4} < {0,1,2}.
    assert!(scc.component_id(NodeId(5)).unwrap() < scc.component_id(NodeId(3)).unwrap());
    assert!(scc.component_id(NodeId(3)).unwrap() < scc.component_id(NodeId(0)).unwrap());

    // Pure DAG + self-loop singleton check.
    let dag = DiGraph::from_edges(3, &[(NodeId(0), NodeId(1)), (NodeId(1), NodeId(2))]);
    assert!(tarjan_scc(&dag).is_dag(&dag));
    let self_loop = DiGraph::from_edges(1, &[(NodeId(0), NodeId(0))]);
    assert!(!tarjan_scc(&self_loop).is_dag(&self_loop));

    // Iterative stress test: 50,000-node chain with a closing back-edge (zero stack overflow!).
    let n = 50_000u32;
    let mut deep = DiGraphBuilder::with_nodes(n as usize).with_edge_capacity(n as usize);
    for i in 0..n - 1 {
        deep.add_edge(NodeId(i), NodeId(i + 1));
    }
    deep.add_edge(NodeId(n - 1), NodeId(0));
    let deep_g = deep.build();
    let deep_scc = tarjan_scc(&deep_g);
    assert_eq!(deep_scc.components.len(), 1);
    assert_eq!(deep_scc.components[0].len(), n as usize);
}

#[test]
fn bourdoncle_wto_nested_loops_irreducible_cfg_and_50k_chain() {
    // 1. Nested loops: 0 -> 1 -> 2 -> 3 -> 2 (inner), 3 -> 1 (outer), 1 -> 4 (exit).
    let nested = DiGraph::from_edges(
        5,
        &[
            (NodeId(0), NodeId(1)),
            (NodeId(1), NodeId(2)),
            (NodeId(2), NodeId(3)),
            (NodeId(3), NodeId(2)),
            (NodeId(3), NodeId(1)),
            (NodeId(1), NodeId(4)),
        ],
    );
    let wto = bourdoncle_wto(&nested, NodeId(0)).unwrap();
    assert_valid_wto(&nested, &wto);
    assert_eq!(wto[0], WtoElem::Vertex(NodeId(0)));
    assert!(wto[1].is_component());
    assert_eq!(wto[1].head(), NodeId(1));
    assert!(!wto[0].is_component());
    assert_eq!(wto[0].head(), NodeId(0));
    assert!(matches!(
        bourdoncle_wto(&nested, NodeId(99)),
        Err(DsError::NodeOutOfBounds { .. })
    ));

    // 2. Classic irreducible graph: 0 -> {1, 2}, 1 -> 2, 2 -> 1, 2 -> 3, plus self-loop 3 -> 3.
    let irred = DiGraph::from_edges(
        4,
        &[
            (NodeId(0), NodeId(1)),
            (NodeId(0), NodeId(2)),
            (NodeId(1), NodeId(2)),
            (NodeId(2), NodeId(1)),
            (NodeId(2), NodeId(3)),
            (NodeId(3), NodeId(3)),
        ],
    );
    let irred_wto = bourdoncle_wto(&irred, NodeId(0)).unwrap();
    assert_valid_wto(&irred, &irred_wto);

    // 3. Disconnected graph via `bourdoncle_wto_all`.
    let disc = DiGraph::from_edges(
        4,
        &[
            (NodeId(0), NodeId(1)),
            (NodeId(2), NodeId(3)),
            (NodeId(3), NodeId(2)),
        ],
    );
    let all_wto = bourdoncle_wto_all(&disc);
    assert_valid_wto(&disc, &all_wto);

    // 4. Deep 50,000-node acyclic chain (zero stack overflow!).
    let n = 50_000u32;
    let mut b = DiGraphBuilder::with_nodes(n as usize).with_edge_capacity(n as usize);
    for i in 0..n - 1 {
        b.add_edge(NodeId(i), NodeId(i + 1));
    }
    let chain = b.build();
    let chain_wto = bourdoncle_wto(&chain, NodeId(0)).unwrap();
    assert_eq!(chain_wto.len(), n as usize);
    assert_eq!(chain_wto[0], WtoElem::Vertex(NodeId(0)));
    assert_eq!(chain_wto[n as usize - 1], WtoElem::Vertex(NodeId(n - 1)));
}

#[test]
fn dominators_and_frontiers_diamond_loops_unreachable_and_50k_chain() {
    // Classic Cooper-Harvey-Kennedy Figure 2 CFG + unreachable node 6:
    // 0 -> {1, 2}, 1 -> 3, 2 -> {3, 4}, 3 -> {5, 1}, 4 -> 5.
    let cfg = DiGraph::from_edges(
        7,
        &[
            (NodeId(0), NodeId(1)),
            (NodeId(0), NodeId(2)),
            (NodeId(1), NodeId(3)),
            (NodeId(2), NodeId(3)),
            (NodeId(2), NodeId(4)),
            (NodeId(3), NodeId(5)),
            (NodeId(3), NodeId(1)),
            (NodeId(4), NodeId(5)),
            (NodeId(6), NodeId(3)), // unreachable predecessor of 3
        ],
    );
    let dom = Dominators::compute(&cfg, NodeId(0)).unwrap();
    assert_eq!(dom.entry(), NodeId(0));
    assert!(dom.is_reachable(NodeId(0)));
    assert!(!dom.is_reachable(NodeId(6)));
    assert_eq!(dom.idom(NodeId(0)), None);
    assert_eq!(dom.idom(NodeId(1)), Some(NodeId(0)));
    assert_eq!(dom.idom(NodeId(2)), Some(NodeId(0)));
    assert_eq!(dom.idom(NodeId(3)), Some(NodeId(0)));
    assert_eq!(dom.idom(NodeId(4)), Some(NodeId(2)));
    assert_eq!(dom.idom(NodeId(5)), Some(NodeId(0)));
    assert_eq!(dom.idom(NodeId(6)), None);

    assert!(dom.dominates(NodeId(0), NodeId(5)));
    assert!(dom.strictly_dominates(NodeId(2), NodeId(4)));
    assert!(!dom.strictly_dominates(NodeId(2), NodeId(2)));
    assert!(dom.dominates(NodeId(2), NodeId(2)));
    assert!(!dom.dominates(NodeId(1), NodeId(3)));
    assert!(!dom.dominates(NodeId(6), NodeId(3)));
    assert!(!dom.dominates(NodeId(0), NodeId(6)));
    assert_eq!(dom.dom_children(NodeId(2)), &[NodeId(4)]);
    assert_eq!(dom.dom_children(NodeId(99)), &[]);

    let tree = dom.dom_tree();
    assert_eq!(tree.node_count(), 7);
    assert_eq!(tree.successors(NodeId(2)), &[NodeId(4)]);
    let children_0: BTreeSet<NodeId> = tree.successors(NodeId(0)).iter().copied().collect();
    assert_eq!(
        children_0,
        BTreeSet::from([NodeId(1), NodeId(2), NodeId(3), NodeId(5)])
    );

    // Verify dominance frontiers: DF(1) = {3}, DF(2) = {3, 5}, DF(3) = {1, 5}, DF(4) = {5}.
    let df = dom.dom_frontiers(&cfg);
    assert_eq!(df[0], vec![]);
    assert_eq!(df[1], vec![NodeId(3)]);
    assert_eq!(df[2], vec![NodeId(3), NodeId(5)]);
    assert_eq!(df[3], vec![NodeId(1), NodeId(5)]);
    assert_eq!(df[4], vec![NodeId(5)]);
    assert_eq!(df[5], vec![]);
    assert_eq!(df[6], vec![]);

    assert!(matches!(
        Dominators::compute(&cfg, NodeId(99)),
        Err(DsError::NodeOutOfBounds { .. })
    ));

    // A1-10: querying `dom_frontiers` with a smaller or equal-sized unrelated graph
    // never panics and returns empty frontiers.
    let g_four = DiGraph::from_edges(
        4,
        &[
            (NodeId(0), NodeId(3)),
            (NodeId(3), NodeId(1)),
            (NodeId(1), NodeId(2)),
        ],
    );
    let dom_four = Dominators::compute(&g_four, NodeId(0)).unwrap();
    let g_two = DiGraph::from_edges(2, &[(NodeId(0), NodeId(1)), (NodeId(1), NodeId(0))]);
    assert_eq!(dom_four.dom_frontiers(&g_two), vec![vec![], vec![]]);
    let g_four_other = DiGraph::from_edges(4, &[(NodeId(0), NodeId(1)), (NodeId(1), NodeId(0))]);
    assert_eq!(dom_four.dom_frontiers(&g_four_other), vec![vec![]; 4]);

    // Entry with two loop back-edges: DF[entry] contains entry itself.
    let entry_loop = DiGraph::from_edges(
        3,
        &[
            (NodeId(0), NodeId(1)),
            (NodeId(0), NodeId(2)),
            (NodeId(1), NodeId(0)),
            (NodeId(2), NodeId(0)),
        ],
    );
    let el_dom = Dominators::compute(&entry_loop, NodeId(0)).unwrap();
    let el_df = el_dom.dom_frontiers(&entry_loop);
    assert_eq!(el_df[0], vec![NodeId(0)]);
    assert_eq!(el_df[1], vec![NodeId(0)]);
    assert_eq!(el_df[2], vec![NodeId(0)]);

    // Single-back-edge entry loop (0 -> 1 -> 0) + unreachable pred (2 -> 0).
    let single_entry_loop = DiGraph::from_edges(
        3,
        &[
            (NodeId(0), NodeId(1)),
            (NodeId(1), NodeId(0)),
            (NodeId(2), NodeId(0)),
        ],
    );
    let sel_dom = Dominators::compute(&single_entry_loop, NodeId(0)).unwrap();
    let sel_df = sel_dom.dom_frontiers(&single_entry_loop);
    assert_eq!(sel_df[0], vec![NodeId(0)]);
    assert_eq!(sel_df[1], vec![NodeId(0)]);
    assert_eq!(sel_df[2], vec![]);

    // Entry self-loop (0 -> 0): virtual START + self-edge makes entry its own frontier.
    let entry_self_loop = DiGraph::from_edges(1, &[(NodeId(0), NodeId(0))]);
    let esl_dom = Dominators::compute(&entry_self_loop, NodeId(0)).unwrap();
    let esl_df = esl_dom.dom_frontiers(&entry_self_loop);
    assert_eq!(esl_df[0], vec![NodeId(0)]);

    // Cross-check all test CFGs against the textbook dominance-frontier definition.
    for (graph, d) in [
        (&cfg, &dom),
        (&entry_loop, &el_dom),
        (&single_entry_loop, &sel_dom),
        (&entry_self_loop, &esl_dom),
    ] {
        let actual = d.dom_frontiers(graph);
        let preds = graph.reverse();
        for x in graph.nodes() {
            let mut expected = Vec::new();
            for y in graph.nodes() {
                let has_dom_pred = preds
                    .successors(y)
                    .iter()
                    .any(|&p| d.is_reachable(p) && d.dominates(x, p));
                if has_dom_pred && !d.strictly_dominates(x, y) {
                    expected.push(y);
                }
            }
            assert_eq!(actual[x.index()], expected);
        }
    }

    // 50,000-node chain: iterative RPO + CHK + Euler tour O(1) dominance (zero stack overflow!).
    let n = 50_000u32;
    let mut cb = DiGraphBuilder::with_nodes(n as usize).with_edge_capacity(n as usize);
    for i in 0..n - 1 {
        cb.add_edge(NodeId(i), NodeId(i + 1));
    }
    let deep = cb.build();
    let deep_dom = Dominators::compute(&deep, NodeId(0)).unwrap();
    assert!(deep_dom.dominates(NodeId(0), NodeId(n - 1)));
    assert!(deep_dom.dominates(NodeId(100), NodeId(49_000)));
    assert!(!deep_dom.dominates(NodeId(49_000), NodeId(100)));
}
