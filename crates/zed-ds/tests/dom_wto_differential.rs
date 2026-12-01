//! Differential parity tests for Lengauer-Tarjan [`Dominators`] and
//! almost-linear loop-nesting-forest [`bourdoncle_wto`] / [`bourdoncle_wto_all`].

use zed_ds::{
    BitSet, DiGraph, DiGraphBuilder, Dominators, NodeId, WtoElem, bourdoncle_wto,
    bourdoncle_wto_all,
};

struct SplitMix(u64);

impl SplitMix {
    fn next_usize(&mut self, bound: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) as usize) % bound
    }
}

/// Brute-force textbook dataflow oracle computing exact dominator bitsets `Dom[v]`.
fn naive_dom_sets(g: &DiGraph, entry: NodeId) -> (Vec<bool>, Vec<BitSet>) {
    let n = g.node_count();
    let mut reachable = vec![false; n];
    let mut work = vec![entry];
    reachable[entry.index()] = true;
    while let Some(u) = work.pop() {
        for &v in g.successors(u) {
            if !reachable[v.index()] {
                reachable[v.index()] = true;
                work.push(v);
            }
        }
    }

    let mut all_reach = BitSet::with_capacity(n);
    for (i, &r) in reachable.iter().enumerate() {
        if r {
            all_reach.insert(i);
        }
    }

    let preds = g.reverse();
    let mut doms: Vec<BitSet> = (0..n)
        .map(|i| {
            if i == entry.index() {
                let mut s = BitSet::with_capacity(n);
                s.insert(i);
                s
            } else if reachable[i] {
                all_reach.clone()
            } else {
                BitSet::with_capacity(n)
            }
        })
        .collect();

    let mut changed = true;
    while changed {
        changed = false;
        for u in 0..n {
            if !reachable[u] || u == entry.index() {
                continue;
            }
            let mut inter = all_reach.clone();
            for &p in preds.successors(NodeId(u as u32)) {
                if reachable[p.index()] {
                    inter.intersect_with(&doms[p.index()]);
                }
            }
            inter.insert(u);
            if inter != doms[u] {
                doms[u] = inter;
                changed = true;
            }
        }
    }

    (reachable, doms)
}

/// Checks Bourdoncle's defining WTO invariants AND strong connectivity of every `Component`.
fn verify_wto_invariants(g: &DiGraph, wto: &[WtoElem], expected_nodes: &[bool]) {
    let n = g.node_count();
    let mut flat = Vec::new();
    for e in wto {
        e.flatten_into(&mut flat);
    }
    let mut pos = vec![usize::MAX; n];
    for (idx, &v) in flat.iter().enumerate() {
        assert_eq!(pos[v.index()], usize::MAX, "duplicate vertex {v}");
        pos[v.index()] = idx;
    }
    for (i, &exp) in expected_nodes.iter().enumerate() {
        assert_eq!(
            pos[i] != usize::MAX,
            exp,
            "membership mismatch for node {i}"
        );
    }

    // Iterative walk collecting enclosing component heads and verifying SCC property.
    let mut ancestors: Vec<Vec<NodeId>> = vec![Vec::new(); n];
    let mut comp_nodes: Vec<(NodeId, Vec<NodeId>)> = Vec::new();
    enum Task<'a> {
        Enter(&'a WtoElem),
        ExitHead,
    }
    let mut heads: Vec<NodeId> = Vec::new();
    let mut stack: Vec<Task<'_>> = wto.iter().rev().map(Task::Enter).collect();
    while let Some(task) = stack.pop() {
        match task {
            Task::Enter(WtoElem::Vertex(v)) => {
                ancestors[v.index()] = heads.clone();
            }
            Task::Enter(elem @ WtoElem::Component { head, body }) => {
                heads.push(*head);
                ancestors[head.index()] = heads.clone();
                let mut members = Vec::new();
                elem.flatten_into(&mut members);
                comp_nodes.push((*head, members));
                stack.push(Task::ExitHead);
                for child in body.iter().rev() {
                    stack.push(Task::Enter(child));
                }
            }
            Task::ExitHead => {
                let _ = heads.pop();
            }
        }
    }

    // Invariant 1: every edge either goes strictly forward or targets an ancestor head.
    for &u in &flat {
        for &v in g.successors(u) {
            assert_ne!(pos[v.index()], usize::MAX);
            if pos[u.index()] >= pos[v.index()] {
                assert!(
                    ancestors[u.index()].contains(&v),
                    "invalid feedback edge {u} -> {v}; ancestors={:?}",
                    ancestors[u.index()]
                );
            }
        }
    }

    // Invariant 2: every Component { head, body } is strongly connected and has a cycle.
    let rev = g.reverse();
    for (head, members) in comp_nodes {
        let mut in_comp = vec![false; n];
        for &m in &members {
            in_comp[m.index()] = true;
        }
        if members.len() == 1 {
            assert!(
                g.successors(head).contains(&head),
                "singleton component {head} lacks self-loop"
            );
            continue;
        }
        for graph in [g, &rev] {
            let mut seen = vec![false; n];
            let mut work = vec![head];
            seen[head.index()] = true;
            while let Some(u) = work.pop() {
                for &v in graph.successors(u) {
                    if in_comp[v.index()] && !seen[v.index()] {
                        seen[v.index()] = true;
                        work.push(v);
                    }
                }
            }
            for &m in &members {
                assert!(
                    seen[m.index()],
                    "component headed by {head} is not strongly connected at {m}"
                );
            }
        }
    }
}

/// Independent textbook recursive Bourdoncle (1993, Figure 4) reference oracle
/// for exact structural WTO tree parity on small random graphs (`A1-24`).
fn classical_bourdoncle_wto(g: &DiGraph, entry: NodeId) -> Vec<WtoElem> {
    let mut dfn = vec![0u32; g.node_count()];
    let mut num = 0u32;
    let mut stack = Vec::new();
    let mut out = Vec::new();
    let _ = visit_bourdoncle(g, entry.0, &mut dfn, &mut num, &mut stack, &mut out);
    out.reverse();
    out
}

fn classical_bourdoncle_wto_all(g: &DiGraph) -> Vec<WtoElem> {
    let mut dfn = vec![0u32; g.node_count()];
    let mut num = 0u32;
    let mut stack = Vec::new();
    let mut out = Vec::new();
    for u in g.nodes() {
        if dfn[u.index()] == 0 {
            let _ = visit_bourdoncle(g, u.0, &mut dfn, &mut num, &mut stack, &mut out);
        }
    }
    out.reverse();
    out
}

fn visit_bourdoncle(
    g: &DiGraph,
    v: u32,
    dfn: &mut [u32],
    num: &mut u32,
    stack: &mut Vec<u32>,
    part: &mut Vec<WtoElem>,
) -> u32 {
    stack.push(v);
    *num += 1;
    let d = *num;
    dfn[v as usize] = d;
    let mut head = d;
    let mut is_loop = false;
    for &succ in g.successors(NodeId(v)) {
        let w = succ.0;
        let min = if dfn[w as usize] == 0 {
            visit_bourdoncle(g, w, dfn, num, stack, part)
        } else {
            dfn[w as usize]
        };
        if min <= head {
            head = min;
            is_loop = true;
        }
    }
    if head == d {
        dfn[v as usize] = u32::MAX;
        let mut elem = stack.pop().unwrap_or(v);
        if is_loop {
            while elem != v {
                dfn[elem as usize] = 0;
                elem = stack.pop().unwrap_or(v);
            }
            let mut body = Vec::new();
            for &succ in g.successors(NodeId(v)) {
                if dfn[succ.index()] == 0 {
                    let _ = visit_bourdoncle(g, succ.0, dfn, num, stack, &mut body);
                }
            }
            body.reverse();
            part.push(WtoElem::Component {
                head: NodeId(v),
                body,
            });
        } else {
            part.push(WtoElem::Vertex(NodeId(v)));
        }
    }
    head
}

#[test]
fn lengauer_tarjan_and_loop_nesting_wto_match_oracles_across_300_random_graphs() {
    let mut rng = SplitMix(0x51a7_c0de_f00d_beef);
    for trial in 0..300usize {
        let n = 2 + rng.next_usize(26);
        let edge_count = rng.next_usize(n * 3 + 1);
        let mut b = DiGraphBuilder::with_nodes(n).with_edge_capacity(edge_count);
        for _ in 0..edge_count {
            let u = NodeId(rng.next_usize(n) as u32);
            let v = NodeId(rng.next_usize(n) as u32);
            b.add_edge(u, v);
        }
        let g = b.build();
        let entry = NodeId((trial % n) as u32);

        // 1. Differential Dominators check against O(V^3) textbook fixed-point oracle.
        let (expected_reach, expected_dom) = naive_dom_sets(&g, entry);
        let dom = Dominators::compute(&g, entry).unwrap();
        for u in 0..n {
            let u_id = NodeId(u as u32);
            assert_eq!(dom.is_reachable(u_id), expected_reach[u], "trial {trial}");
            for a in 0..n {
                let a_id = NodeId(a as u32);
                assert_eq!(
                    dom.dominates(a_id, u_id),
                    expected_reach[u] && expected_dom[u].contains(a),
                    "dominates({a}, {u}) mismatch on trial {trial}"
                );
            }
            // Verify idom is the unique strict dominator dominated by all other strict dominators.
            if expected_reach[u] && u != entry.index() {
                let idom = dom.idom(u_id).expect("reachable non-entry has idom");
                assert!(dom.strictly_dominates(idom, u_id));
                for a in expected_dom[u].ones() {
                    if a != u {
                        assert!(dom.dominates(NodeId(a as u32), idom));
                    }
                }
            } else {
                assert_eq!(dom.idom(u_id), None);
            }
        }

        // 2. Bourdoncle WTO invariants + strong connectivity + exact textbook Bourdoncle parity.
        let wto = bourdoncle_wto(&g, entry).unwrap();
        verify_wto_invariants(&g, &wto, &expected_reach);
        assert_eq!(
            wto,
            classical_bourdoncle_wto(&g, entry),
            "single-entry WTO diverged from textbook Bourdoncle on trial {trial}"
        );
        let all_wto = bourdoncle_wto_all(&g);
        let all_present = vec![true; n];
        verify_wto_invariants(&g, &all_wto, &all_present);
        assert_eq!(
            all_wto,
            classical_bourdoncle_wto_all(&g),
            "full-graph WTO diverged from textbook Bourdoncle on trial {trial}"
        );
    }
}

#[test]
fn adversarial_s1_01_chain_with_joins_and_s1_02_deep_dispatcher() {
    // S1-01: chain 0->1->...->m plus m joins J_k with preds {0, m} (V = 2m+1, E = 3m).
    let m = 2_000usize;
    let mut b = DiGraphBuilder::with_nodes(2 * m + 1).with_edge_capacity(3 * m);
    for i in 0..m {
        b.add_edge(NodeId(i as u32), NodeId((i + 1) as u32));
    }
    for k in 0..m {
        let j = NodeId((m + 1 + k) as u32);
        b.add_edge(NodeId(0), j);
        b.add_edge(NodeId(m as u32), j);
    }
    let join_g = b.build();
    let dom = Dominators::compute(&join_g, NodeId(0)).unwrap();
    for i in 1..=m {
        assert_eq!(dom.idom(NodeId(i as u32)), Some(NodeId((i - 1) as u32)));
    }
    for k in 0..m {
        assert_eq!(dom.idom(NodeId((m + 1 + k) as u32)), Some(NodeId(0)));
    }

    // S1-02 / A1-07: deeply nested dispatcher 0->1->...->n-1 with back-edges (n-1)->i.
    // Exercises iterative build, flatten, Clone, PartialEq, Debug, and Drop on a
    // 10,000-deep nested WtoElem tower without stack overflow.
    let n = 10_000usize;
    let mut wb = DiGraphBuilder::with_nodes(n).with_edge_capacity(2 * n);
    for i in 0..n - 1 {
        wb.add_edge(NodeId(i as u32), NodeId((i + 1) as u32));
    }
    for i in 0..n {
        wb.add_edge(NodeId((n - 1) as u32), NodeId(i as u32));
    }
    let disp = wb.build();
    let wto = bourdoncle_wto(&disp, NodeId(0)).unwrap();
    assert_eq!(wto.len(), 1);
    assert_eq!(wto[0].head(), NodeId(0));
    let cloned = wto[0].clone();
    assert_eq!(wto[0], cloned);
    assert_ne!(wto[0], WtoElem::Vertex(NodeId(0)));
    assert_ne!(WtoElem::Vertex(NodeId(0)), WtoElem::Vertex(NodeId(1)));
    assert_ne!(
        WtoElem::Component {
            head: NodeId(0),
            body: vec![WtoElem::Vertex(NodeId(1))]
        },
        WtoElem::Component {
            head: NodeId(0),
            body: vec![WtoElem::Vertex(NodeId(1)), WtoElem::Vertex(NodeId(2))]
        }
    );
    let dbg_str = format!("{:?}", wto[0]);
    assert!(dbg_str.starts_with("Component { head: NodeId(0), body: [Component { head: NodeId(1)"));
    assert!(dbg_str.contains("NodeId(9999)"));
    let multi_dbg = format!(
        "{:?}",
        WtoElem::Component {
            head: NodeId(0),
            body: vec![WtoElem::Vertex(NodeId(1)), WtoElem::Vertex(NodeId(2))],
        }
    );
    assert_eq!(
        multi_dbg,
        "Component { head: NodeId(0), body: [Vertex(NodeId(1)), Vertex(NodeId(2))] }"
    );
    let mut flat = Vec::with_capacity(n);
    wto[0].flatten_into(&mut flat);
    assert_eq!(flat.len(), n);
    for (i, &node) in flat.iter().enumerate() {
        assert_eq!(node, NodeId(i as u32));
    }

    // Empty graph edge case for bourdoncle_wto_all.
    let empty = DiGraph::default();
    assert!(bourdoncle_wto_all(&empty).is_empty());

    // Irreducible cross-edge feeding an outer loop through an inner loop:
    // 0 -> 1 -> 2 -> 3 -> 1, 0 -> 4 -> 3, 2 -> 0.
    let irred_cross = DiGraph::from_edges(
        5,
        &[
            (NodeId(0), NodeId(1)),
            (NodeId(1), NodeId(2)),
            (NodeId(2), NodeId(3)),
            (NodeId(3), NodeId(1)),
            (NodeId(0), NodeId(4)),
            (NodeId(4), NodeId(3)),
            (NodeId(2), NodeId(0)),
        ],
    );
    let ic_wto = bourdoncle_wto(&irred_cross, NodeId(0)).unwrap();
    verify_wto_invariants(&irred_cross, &ic_wto, &[true; 5]);
}
