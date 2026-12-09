//! Flat-arena e-graph container reusing [`zed_ds::UnionFind`] (`R7-02a/egraph-core`).
//!
//! Provides hashconsed e-node insertion (`add`, `add_secret`, `add_ac_flattened`),
//! zero-allocation `find`/`equiv` queries, monotone `@cryptosafe` secret-bit
//! tracking, proof-forest inspection, and canonical BLAKE3 digest delegation.
//! Union and strictly iterative `O(n log n)` deferred congruence closure live
//! in [`super::rebuild`].

#![forbid(unsafe_code)]

use zed_ds::UnionFind;
use zed_hash::{Digest, FastHashMap};

use super::analysis::{ConstLattice, EClassData};
use super::hash::{CanonicalDigests, compute_canonical_digests};
use super::node::{EAcOp, EClassId, EGraphError, EGraphLimits, ENode, ENodeId};
use super::proof::{ProofEdge, ProofEdgeId, ProofForest, ProofStep};
use super::rebuild::{CongruencePair, register_parents};

/// Flat-arena equality-saturation e-graph with deferred congruence closure.
#[derive(Clone, Debug)]
pub struct EGraph {
    pub(crate) uf: UnionFind,
    pub(crate) limits: EGraphLimits,
    pub(crate) raw_nodes: Vec<ENode>,
    pub(crate) canon_nodes: Vec<ENode>,
    pub(crate) node_class: Vec<EClassId>,
    pub(crate) classes: Vec<EClassData>,
    pub(crate) hashcons: FastHashMap<ENode, (EClassId, ENodeId)>,
    pub(crate) pending: Vec<EClassId>,
    pub(crate) pending_merges: Vec<CongruencePair>,
    pub(crate) proof: ProofForest,
    pub(crate) num_live_classes: usize,
    pub(crate) clean: bool,
}

impl Default for EGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl EGraph {
    /// Creates an empty e-graph using [`EGraphLimits::default`].
    #[must_use]
    pub fn new() -> Self {
        Self {
            uf: UnionFind::new(),
            limits: EGraphLimits::default(),
            raw_nodes: Vec::new(),
            canon_nodes: Vec::new(),
            node_class: Vec::new(),
            classes: Vec::new(),
            hashcons: FastHashMap::default(),
            pending: Vec::new(),
            pending_merges: Vec::new(),
            proof: ProofForest::default(),
            num_live_classes: 0,
            clean: true,
        }
    }

    /// Creates an empty e-graph enforcing validated resource `limits`.
    pub fn with_limits(limits: EGraphLimits) -> Result<Self, EGraphError> {
        Self::with_capacity(0, limits)
    }

    /// Creates an empty e-graph with pre-reserved arena capacity and validated `limits`.
    pub fn with_capacity(nodes: usize, limits: EGraphLimits) -> Result<Self, EGraphError> {
        limits.validate()?;
        Ok(Self {
            uf: UnionFind::new(),
            limits,
            raw_nodes: Vec::with_capacity(nodes),
            canon_nodes: Vec::with_capacity(nodes),
            node_class: Vec::with_capacity(nodes),
            classes: Vec::with_capacity(nodes),
            hashcons: FastHashMap::with_capacity_and_hasher(nodes, Default::default()),
            pending: Vec::new(),
            pending_merges: Vec::new(),
            proof: ProofForest::with_capacity(nodes),
            num_live_classes: 0,
            clean: true,
        })
    }

    /// Returns the active resource limits of this e-graph.
    #[must_use]
    pub const fn limits(&self) -> EGraphLimits {
        self.limits
    }

    /// Returns the total number of distinct e-nodes interned in the arena.
    #[must_use]
    pub fn num_nodes(&self) -> usize {
        self.raw_nodes.len()
    }

    /// Returns the number of currently live canonical equivalence classes.
    #[must_use]
    pub const fn num_classes(&self) -> usize {
        self.num_live_classes
    }

    /// Returns the total number of e-class slots allocated in the arena.
    #[must_use]
    pub fn total_classes(&self) -> usize {
        self.classes.len()
    }

    /// Returns the number of canonical e-node entries currently indexed in the hashcons table.
    #[must_use]
    pub fn hashcons_len(&self) -> usize {
        self.hashcons.len()
    }

    /// Returns `true` when congruence invariants are up to date (`pending` is empty).
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.clean
    }

    /// Resolves `id` to its canonical e-class leader with iterative path halving
    /// (`O(alpha(n))` amortized, zero heap allocations).
    pub fn find(&mut self, id: EClassId) -> Result<EClassId, EGraphError> {
        self.check_class_id(id)?;
        Ok(EClassId(self.uf.find(id.0)))
    }

    /// Resolves `id` to its canonical e-class leader without mutating path links.
    pub fn find_immutable(&self, id: EClassId) -> Result<EClassId, EGraphError> {
        self.check_class_id(id)?;
        Ok(EClassId(self.uf.find_immutable(id.0)))
    }

    /// Returns `true` when `a` and `b` currently belong to the same e-class.
    pub fn equiv(&mut self, a: EClassId, b: EClassId) -> Result<bool, EGraphError> {
        let ra = self.find(a)?;
        let rb = self.find(b)?;
        Ok(ra == rb)
    }

    /// Looks up the canonical e-class for `node` without inserting into the arena.
    pub fn lookup(&mut self, node: &ENode) -> Result<Option<EClassId>, EGraphError> {
        node.validate_children(self.classes.len())?;
        let mut canon = node.clone();
        let uf = &mut self.uf;
        canon.canonicalize_with(|c| EClassId(uf.find(c.0)));
        Ok(self
            .hashcons
            .get(&canon)
            .map(|&(cid, _)| EClassId(self.uf.find(cid.0))))
    }

    /// Interns `node` into the e-graph, returning its canonical [`EClassId`].
    ///
    /// If any child e-class is marked secret, the returned e-class inherits
    /// `secret = true` monotonically.
    pub fn add(&mut self, node: ENode) -> Result<EClassId, EGraphError> {
        self.add_with_secret(node, false)
    }

    /// Interns `node` and marks its e-class `@cryptosafe` secret (propagating
    /// monotonically to all transitive parent classes even on a hashcons hit).
    pub fn add_secret(&mut self, node: ENode) -> Result<EClassId, EGraphError> {
        self.add_with_secret(node, true)
    }

    fn add_with_secret(
        &mut self,
        mut node: ENode,
        force_secret: bool,
    ) -> Result<EClassId, EGraphError> {
        node.validate_children(self.classes.len())?;
        if let ENode::AcMulti(_, ref args) = node
            && args.len() > self.limits.max_ac_arity
        {
            return Err(EGraphError::AcArityLimitExceeded {
                arity: args.len(),
                limit: self.limits.max_ac_arity,
            });
        }
        let uf = &mut self.uf;
        node.canonicalize_with(|c| EClassId(uf.find(c.0)));
        if let Some(&(existing_cid, _)) = self.hashcons.get(&node) {
            let root = EClassId(self.uf.find(existing_cid.0));
            if force_secret {
                self.mark_secret(root)?;
            }
            return Ok(root);
        }
        if self.raw_nodes.len() >= self.limits.max_nodes {
            return Err(EGraphError::NodeLimitExceeded {
                limit: self.limits.max_nodes,
            });
        }
        if self.classes.len() >= self.limits.max_classes {
            return Err(EGraphError::ClassLimitExceeded {
                limit: self.limits.max_classes,
            });
        }

        let mut secret = force_secret;
        node.for_each_child(|child| {
            if self.classes[child.0 as usize].secret {
                secret = true;
            }
        });

        let class_raw = self.uf.make_set()?;
        let class_id = EClassId(class_raw);
        let node_id = ENodeId(u32::try_from(self.raw_nodes.len()).unwrap_or(u32::MAX));

        self.raw_nodes.push(node.clone());
        self.canon_nodes.push(node.clone());
        self.node_class.push(class_id);
        self.classes
            .push(EClassData::singleton(node_id, &node, secret));
        self.proof.add_node();
        self.num_live_classes += 1;

        register_parents(&mut self.classes, node_id, class_id, &node);
        self.hashcons.insert(node, (class_id, node_id));
        Ok(class_id)
    }

    /// Interns an associative-commutative multiset node, iteratively flattening
    /// any singleton child class carrying the same [`EAcOp`] (strictly acyclic
    /// because singleton classes were never merged) while enforcing `max_ac_arity`.
    pub fn add_ac_flattened(
        &mut self,
        op: EAcOp,
        args: &[EClassId],
    ) -> Result<EClassId, EGraphError> {
        let mut stack: Vec<EClassId> = Vec::with_capacity(args.len());
        for &arg in args.iter().rev() {
            stack.push(self.find(arg)?);
        }
        let mut flat: Vec<EClassId> = Vec::with_capacity(args.len());

        while let Some(cur) = stack.pop() {
            let root = EClassId(self.uf.find(cur.0));
            if let Some(inner) = self.singleton_ac_children(root, op) {
                let projected = flat
                    .len()
                    .saturating_add(stack.len())
                    .saturating_add(inner.len());
                if projected > self.limits.max_ac_arity {
                    return Err(EGraphError::AcArityLimitExceeded {
                        arity: projected,
                        limit: self.limits.max_ac_arity,
                    });
                }
                for &child in inner.iter().rev() {
                    stack.push(child);
                }
            } else {
                flat.push(root);
                if flat.len() > self.limits.max_ac_arity {
                    return Err(EGraphError::AcArityLimitExceeded {
                        arity: flat.len(),
                        limit: self.limits.max_ac_arity,
                    });
                }
            }
        }
        if flat.len() == 1 {
            return Ok(flat[0]);
        }
        self.add(ENode::AcMulti(op, flat))
    }

    fn singleton_ac_children(&self, root: EClassId, op: EAcOp) -> Option<&[EClassId]> {
        let data = &self.classes[root.0 as usize];
        if data.nodes.len() != 1 {
            return None;
        }
        match &self.canon_nodes[data.nodes[0].0 as usize] {
            ENode::AcMulti(child_op, children) if *child_op == op && !children.is_empty() => {
                if data.secret
                    && !children
                        .iter()
                        .any(|c| self.classes[self.uf.find_immutable(c.0) as usize].secret)
                {
                    return None;
                }
                Some(children.as_slice())
            }
            _ => None,
        }
    }

    /// Monotonically marks `id` and every transitive parent e-class as
    /// `@cryptosafe` secret (`O(affected_edges)` strictly iterative traversal).
    pub fn mark_secret(&mut self, id: EClassId) -> Result<(), EGraphError> {
        let root = self.find(id)?;
        if self.classes[root.0 as usize].secret {
            return Ok(());
        }
        self.classes[root.0 as usize].secret = true;
        let mut worklist = vec![root];
        self.propagate_secret_worklist(&mut worklist);
        Ok(())
    }

    /// Returns `true` when `id`'s canonical e-class carries the `@cryptosafe` secret bit.
    pub fn is_secret(&mut self, id: EClassId) -> Result<bool, EGraphError> {
        let root = self.find(id)?;
        Ok(self.classes[root.0 as usize].secret)
    }

    /// Non-mutating query for whether `id`'s canonical e-class is secret.
    pub fn is_secret_immutable(&self, id: EClassId) -> Result<bool, EGraphError> {
        let root = self.find_immutable(id)?;
        Ok(self.classes[root.0 as usize].secret)
    }

    /// Returns `true` when `id`'s canonical e-class contains a `Wipe` barrier node.
    pub fn class_has_wipe(&mut self, id: EClassId) -> Result<bool, EGraphError> {
        let root = self.find(id)?;
        Ok(self.classes[root.0 as usize].has_wipe)
    }

    /// Returns the monotone constant-folding lattice value of `id`'s canonical class.
    pub fn class_const(&mut self, id: EClassId) -> Result<ConstLattice, EGraphError> {
        let root = self.find(id)?;
        Ok(self.classes[root.0 as usize].const_val.clone())
    }

    /// Returns all [`ENodeId`]s currently belonging to `id`'s canonical class.
    pub fn class_nodes(&mut self, id: EClassId) -> Result<&[ENodeId], EGraphError> {
        let root = self.find(id)?;
        Ok(&self.classes[root.0 as usize].nodes)
    }

    /// Returns the canonical representative [`ENodeId`] of `id`'s class.
    pub fn class_rep_node(&mut self, id: EClassId) -> Result<ENodeId, EGraphError> {
        let root = self.find(id)?;
        Ok(self.classes[root.0 as usize].rep_node)
    }

    /// Returns the up-to-date canonicalized [`ENode`] for `id` (resolving all
    /// child handles via the current union-find leaders and sorting `AcMulti`).
    pub fn node(&self, id: ENodeId) -> Result<ENode, EGraphError> {
        let raw = self
            .raw_nodes
            .get(id.0 as usize)
            .ok_or(EGraphError::InvalidNodeId {
                id,
                node_count: self.raw_nodes.len(),
            })?;
        let mut canon = raw.clone();
        canon.canonicalize_with(|c| EClassId(self.uf.find_immutable(c.0)));
        Ok(canon)
    }

    /// Returns the immutable insertion-time [`ENode`] for `id` (used for proof replay).
    pub fn raw_node(&self, id: ENodeId) -> Result<&ENode, EGraphError> {
        self.raw_nodes
            .get(id.0 as usize)
            .ok_or(EGraphError::InvalidNodeId {
                id,
                node_count: self.raw_nodes.len(),
            })
    }

    /// Resolves the canonical e-class currently containing e-node `id`.
    pub fn node_class(&mut self, id: ENodeId) -> Result<EClassId, EGraphError> {
        let raw_cid = *self
            .node_class
            .get(id.0 as usize)
            .ok_or(EGraphError::InvalidNodeId {
                id,
                node_count: self.node_class.len(),
            })?;
        Ok(EClassId(self.uf.find(raw_cid.0)))
    }

    /// Returns all recorded proof-forest merge edges in insertion order.
    #[must_use]
    pub fn proof_edges(&self) -> &[ProofEdge] {
        self.proof.edges()
    }

    /// Returns a specific recorded [`ProofEdge`] by handle.
    #[must_use]
    pub fn proof_edge(&self, id: ProofEdgeId) -> Option<&ProofEdge> {
        self.proof.edge(id)
    }

    /// Extracts the unique proof-forest path connecting e-nodes `a` and `b`,
    /// or `Ok(None)` if they currently reside in distinct e-classes.
    pub fn explain_nodes(
        &mut self,
        a: ENodeId,
        b: ENodeId,
    ) -> Result<Option<Vec<ProofStep>>, EGraphError> {
        let ca = self.node_class(a)?;
        let cb = self.node_class(b)?;
        if ca != cb {
            return Ok(None);
        }
        Ok(self.proof.explain_path(a, b))
    }

    /// Extracts the proof-forest path connecting the creator representative
    /// e-nodes of `a` and `b`, or `Ok(None)` if `a` and `b` are not equivalent.
    pub fn explain_classes(
        &mut self,
        a: EClassId,
        b: EClassId,
    ) -> Result<Option<Vec<ProofStep>>, EGraphError> {
        let ra = self.find(a)?;
        let rb = self.find(b)?;
        if ra != rb {
            return Ok(None);
        }
        let na = self.classes[a.0 as usize].rep_node;
        let nb = self.classes[b.0 as usize].rep_node;
        Ok(self.proof.explain_path(na, nb))
    }

    /// Computes insertion-order-invariant, alpha-invariant framed BLAKE3 digests
    /// for every live canonical e-class and the whole e-graph (`"zed.opt.egraph.v1"`).
    #[must_use]
    pub fn canonical_digests(&self) -> CanonicalDigests {
        compute_canonical_digests(self)
    }

    /// Computes the whole-graph alpha-invariant BLAKE3 content digest.
    #[must_use]
    pub fn canonical_digest(&self) -> Digest {
        compute_canonical_digests(self).graph_digest()
    }

    pub(crate) fn check_class_id(&self, id: EClassId) -> Result<(), EGraphError> {
        if (id.0 as usize) >= self.classes.len() {
            return Err(EGraphError::InvalidClassId {
                id,
                class_count: self.classes.len(),
            });
        }
        Ok(())
    }

    pub(crate) fn uf_ref(&self) -> &UnionFind {
        &self.uf
    }

    pub(crate) fn classes_ref(&self) -> &[EClassData] {
        &self.classes
    }

    pub(crate) fn canon_nodes_ref(&self) -> &[ENode] {
        &self.canon_nodes
    }
}
