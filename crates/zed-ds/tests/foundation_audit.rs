//! Foundation soundness & edge-case audit tests for `zed-ds`.

use zed_ds::{
    Arena, BitSet, DenseMap, DiGraph, DiGraphBuilder, Dominators, DsError, NodeId, bourdoncle_wto,
    bourdoncle_wto_all, tarjan_scc, topo_sort,
};

#[test]
fn bitset_shift_mask_word_boundaries_0_63_64_127_128_191_192() {
    let mut a = BitSet::new();
    let boundaries = [0usize, 1, 62, 63, 64, 65, 127, 128, 191, 192, 255, 256];
    for &b in &boundaries {
        assert!(!a.contains(b));
        assert!(a.insert(b));
        assert!(!a.insert(b));
        assert!(a.contains(b));
    }
    assert_eq!(a.count_ones(), boundaries.len());
    assert_eq!(a.ones().collect::<Vec<_>>(), boundaries);

    // Cross-word union, intersection, difference, subset, disjoint.
    let mut b = BitSet::with_capacity(260);
    for &bit in &[63usize, 64, 128, 256, 319, 320] {
        assert!(b.insert(bit));
    }

    let mut u = a.clone();
    u.union_with(&b);
    assert!(a.is_subset(&u));
    assert!(b.is_subset(&u));
    assert!(u.contains(319) && u.contains(320));

    let mut inter = a.clone();
    inter.intersect_with(&b);
    assert_eq!(inter.ones().collect::<Vec<_>>(), vec![63, 64, 128, 256]);
    assert!(!a.is_disjoint(&b));

    let mut diff = a.clone();
    diff.difference_with(&b);
    assert!(diff.is_disjoint(&b));
    assert_eq!(diff.count_ones(), boundaries.len() - 4);

    // Sparse clear leaves empty semantic equality with fresh BitSet.
    diff.clear();
    assert!(diff.is_empty());
    assert_eq!(diff, BitSet::new());
}

#[test]
fn dense_map_resize_remove_reinsert_and_arena_try_push() {
    let mut arena: Arena<NodeId, String> = Arena::new();
    let mut ids = Vec::new();
    for i in 0..64 {
        let id = arena.try_push(format!("v{i}")).expect("arena push");
        ids.push(id);
    }
    assert_eq!(arena.len(), 64);

    let mut map: DenseMap<NodeId, usize> = DenseMap::new();
    for (idx, &id) in ids.iter().enumerate() {
        assert_eq!(map.insert(id, idx * 10), None);
    }
    assert_eq!(map.len(), 64);

    // Remove every even slot (tombstone-equivalent `None`), verify odd slots intact.
    for (idx, &id) in ids.iter().enumerate() {
        if idx % 2 == 0 {
            assert_eq!(map.remove(id), Some(idx * 10));
            assert_eq!(map.remove(id), None);
            assert!(!map.contains_key(id));
        }
    }
    assert_eq!(map.len(), 32);

    // Reinsert removed slots with new values and verify deterministic ascending iteration.
    for (idx, &id) in ids.iter().enumerate() {
        if idx % 2 == 0 {
            let v = map.get_or_insert_with(id, || idx * 100);
            assert_eq!(*v, idx * 100);
        }
    }
    assert_eq!(map.len(), 64);
    let keys: Vec<NodeId> = map.keys().collect();
    assert_eq!(keys, ids);
}

#[test]
fn dominators_and_frontiers_handle_empty_self_loop_disconnected_and_irreducible_cfgs() {
    // 1. Empty graph rejects entry NodeId(0) cleanly without panicking.
    let empty = DiGraph::default();
    assert_eq!(
        Dominators::compute(&empty, NodeId(0)),
        Err(DsError::NodeOutOfBounds {
            node: NodeId(0),
            node_count: 0,
        })
    );
    assert!(bourdoncle_wto_all(&empty).is_empty());
    assert_eq!(topo_sort(&empty), Ok(Vec::new()));

    // 2. Single-node self-loop: 0 -> 0. Entry is a join point so DF[0] = [0].
    let self_loop = DiGraph::from_edges(1, &[(NodeId(0), NodeId(0))]);
    let dom_self = Dominators::compute(&self_loop, NodeId(0)).expect("self loop dom");
    assert!(dom_self.is_reachable(NodeId(0)));
    assert_eq!(dom_self.idom(NodeId(0)), None);
    assert!(dom_self.dominates(NodeId(0), NodeId(0)));
    assert!(!dom_self.strictly_dominates(NodeId(0), NodeId(0)));
    assert_eq!(dom_self.dom_frontiers(&self_loop), vec![vec![NodeId(0)]]);
    assert_eq!(topo_sort(&self_loop), Err(vec![NodeId(0), NodeId(0)]));

    // 3. Disconnected graph: {0 -> 1} and unreachable cycle {2 -> 3, 3 -> 2}.
    let disc = DiGraph::from_edges(
        4,
        &[
            (NodeId(0), NodeId(1)),
            (NodeId(2), NodeId(3)),
            (NodeId(3), NodeId(2)),
        ],
    );
    let dom_disc = Dominators::compute(&disc, NodeId(0)).expect("disconnected dom");
    assert!(dom_disc.is_reachable(NodeId(0)) && dom_disc.is_reachable(NodeId(1)));
    assert!(!dom_disc.is_reachable(NodeId(2)) && !dom_disc.is_reachable(NodeId(3)));
    assert!(!dom_disc.dominates(NodeId(2), NodeId(2)));
    assert!(!dom_disc.dominates(NodeId(0), NodeId(2)));
    assert_eq!(dom_disc.idom(NodeId(1)), Some(NodeId(0)));
    assert_eq!(dom_disc.idom(NodeId(2)), None);
    assert_eq!(dom_disc.dom_frontiers(&disc), vec![vec![]; 4]);

    // 4. Irreducible two-entry loop: 0 -> 1, 0 -> 2, 1 -> 2, 2 -> 1.
    let mut b = DiGraphBuilder::with_nodes(3);
    b.try_add_edge(NodeId(0), NodeId(1)).expect("e1");
    b.try_add_edge(NodeId(0), NodeId(2)).expect("e2");
    b.try_add_edge(NodeId(1), NodeId(2)).expect("e3");
    b.try_add_edge(NodeId(2), NodeId(1)).expect("e4");
    let irred = b.build();

    let dom_irred = Dominators::compute(&irred, NodeId(0)).expect("irreducible dom");
    assert_eq!(dom_irred.idom(NodeId(1)), Some(NodeId(0)));
    assert_eq!(dom_irred.idom(NodeId(2)), Some(NodeId(0)));
    assert!(!dom_irred.dominates(NodeId(1), NodeId(2)));
    assert!(!dom_irred.dominates(NodeId(2), NodeId(1)));
    assert_eq!(
        dom_irred.dom_frontiers(&irred),
        vec![vec![], vec![NodeId(2)], vec![NodeId(1)]]
    );

    // Mismatched graph passed to dom_frontiers returns empty frontiers without panicking.
    assert_eq!(dom_irred.dom_frontiers(&disc), vec![vec![]; 4]);

    // SCC & WTO on irreducible loop.
    let scc = tarjan_scc(&irred);
    assert!(!scc.is_dag(&irred));
    assert_eq!(scc.component_id(NodeId(1)), scc.component_id(NodeId(2)));
    let wto = bourdoncle_wto(&irred, NodeId(0)).expect("irreducible wto");
    assert!(!wto.is_empty());
}
