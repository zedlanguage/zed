//! Static weak term-acyclicity and non-growing rule-set admission check
//! (`R7-02a/ematch-rules`, `design/04-type-system-and-verification/06-contracts-and-proofs.md §3`).
//!
//! Builds a constructor-position dependency graph over `(OpSym, arg_pos)`
//! vertices (collapsing AC multiset positions to `0`), marking edges whose
//! target embeds a variable or ground term at strictly greater constructor depth
//! as *special* (`growing`). Strictly iterative `O(V + E)` Tarjan SCC analysis
//! verifies that no strongly connected component contains a special edge.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::FastHashMap;

use super::node::{EAcOp, EBinOp, EUnaryOp};
use super::pat::{DEFAULT_MAX_PAT_NODES, EPat, EPatNode, EmatchError, PatId, PatVar};
use super::rules::EGraphRewriteRule;

const UNASSIGNED: u32 = u32::MAX;

/// Constructor operator symbol in the weak term-acyclicity dependency graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OpSym {
    /// Unary constructor.
    Unary(EUnaryOp),
    /// Non-AC binary constructor.
    Binary(EBinOp),
    /// Associative-commutative multiset constructor.
    AcMulti(EAcOp),
    /// Constant-time conditional selection constructor.
    CtSelect,
    /// Extensible tagged operator constructor.
    Op(u32),
}

/// Constructor argument position `(op, arg_index)` in the dependency graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PositionKey {
    /// Enclosing constructor symbol.
    pub op: OpSym,
    /// Zero-based argument slot (`0` for unary and symmetric AC operators).
    pub pos: u16,
}

/// Summary returned when a rule set passes [`check_weak_term_acyclicity`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AcyclicityReport {
    /// Number of distinct constructor positions in the dependency graph.
    pub vertices: usize,
    /// Total dependency edges across all admitted rules.
    pub edges: usize,
    /// Number of strictly growing (`special`) edges (all outside cycles).
    pub special_edges: usize,
    /// Number of strongly connected components inspected.
    pub scc_count: usize,
}

/// Errors returned when a rewrite rule set fails static weak term-acyclicity.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RuleAdmissionError {
    /// Underlying pattern failed structural or unbound-variable validation.
    #[error("rule {rule_id} has invalid pattern: {source}")]
    InvalidPattern {
        /// Identifier of the rejected rule.
        rule_id: u32,
        /// Structural validation failure.
        #[source]
        source: EmatchError,
    },
    /// Bare leaf LHS (variable or constant) rewrites directly into a constructor RHS.
    #[error("rule {rule_id} directly expands bare leaf LHS into a constructor RHS")]
    DirectExpansion {
        /// Identifier of the rejected rule.
        rule_id: u32,
    },
    /// Dependency graph contains a cycle with at least one strictly growing edge.
    #[error("weak term-acyclicity violated by growing cycle at {position:?} (rule {rule_id})")]
    GrowingCycle {
        /// Rule responsible for a growing edge inside the cycle.
        rule_id: u32,
        /// Constructor position inside the violating SCC.
        position: PositionKey,
    },
}

#[derive(Clone, Debug)]
struct VarOccurrence {
    var: PatVar,
    pos: PositionKey,
    depth: u32,
    ancestors: Vec<PositionKey>,
}

struct PatSummary {
    root_op: Option<OpSym>,
    max_height: u32,
    ops: Vec<OpSym>,
    var_occs: Vec<VarOccurrence>,
}

struct DepGraph {
    pos_to_id: FastHashMap<PositionKey, usize>,
    id_to_pos: Vec<PositionKey>,
    head: Vec<u32>,
    to: Vec<usize>,
    special: Vec<bool>,
    rule_id: Vec<u32>,
    next: Vec<u32>,
    special_count: usize,
}

impl DepGraph {
    fn new() -> Self {
        Self {
            pos_to_id: FastHashMap::default(),
            id_to_pos: Vec::new(),
            head: Vec::new(),
            to: Vec::new(),
            special: Vec::new(),
            rule_id: Vec::new(),
            next: Vec::new(),
            special_count: 0,
        }
    }

    fn intern(&mut self, key: PositionKey) -> usize {
        if let Some(&id) = self.pos_to_id.get(&key) {
            return id;
        }
        let id = self.id_to_pos.len();
        self.id_to_pos.push(key);
        self.pos_to_id.insert(key, id);
        self.head.push(UNASSIGNED);
        id
    }

    fn add_edge(&mut self, from: PositionKey, to: PositionKey, is_special: bool, rule_id: u32) {
        let u = self.intern(from);
        let v = self.intern(to);
        let edge_idx = u32::try_from(self.to.len()).unwrap_or(u32::MAX);
        self.to.push(v);
        self.special.push(is_special);
        self.rule_id.push(rule_id);
        self.next.push(self.head[u]);
        self.head[u] = edge_idx;
        if is_special {
            self.special_count += 1;
        }
    }
}

/// Statically verifies that `rules` is weakly term-acyclic (free of unbounded
/// constructor-growth cycles) strictly iteratively in `O(|rules|)` time.
pub fn check_weak_term_acyclicity(
    rules: &[EGraphRewriteRule],
) -> Result<AcyclicityReport, RuleAdmissionError> {
    let mut graph = DepGraph::new();
    for rule in rules {
        validate_rule_patterns(rule)?;
        add_rule_edges(&mut graph, rule)?;
    }

    let (scc_ids, scc_count) = compute_sccs(&graph);
    for (u, &head_edge) in graph.head.iter().enumerate() {
        let mut e = head_edge;
        while e != UNASSIGNED {
            let idx = e as usize;
            e = graph.next[idx];
            if graph.special[idx] && scc_ids[u] == scc_ids[graph.to[idx]] {
                return Err(RuleAdmissionError::GrowingCycle {
                    rule_id: graph.rule_id[idx],
                    position: graph.id_to_pos[u],
                });
            }
        }
    }

    Ok(AcyclicityReport {
        vertices: graph.id_to_pos.len(),
        edges: graph.to.len(),
        special_edges: graph.special_count,
        scc_count,
    })
}

fn validate_rule_patterns(rule: &EGraphRewriteRule) -> Result<(), RuleAdmissionError> {
    if let Err(source) = rule
        .lhs
        .validate(DEFAULT_MAX_PAT_NODES)
        .and_then(|()| rule.rhs.validate(DEFAULT_MAX_PAT_NODES))
        .and_then(|()| rule.rhs.validate_rhs_vars(&rule.lhs))
    {
        return Err(RuleAdmissionError::InvalidPattern {
            rule_id: rule.id,
            source,
        });
    }
    Ok(())
}

fn add_rule_edges(
    graph: &mut DepGraph,
    rule: &EGraphRewriteRule,
) -> Result<(), RuleAdmissionError> {
    let lhs_sum = summarize_pat(&rule.lhs);
    let rhs_sum = summarize_pat(&rule.rhs);

    if lhs_sum.root_op.is_none() {
        if rhs_sum.root_op.is_some() {
            return Err(RuleAdmissionError::DirectExpansion { rule_id: rule.id });
        }
        return Ok(());
    }
    let lhs_root = lhs_sum.root_op.unwrap_or(OpSym::CtSelect);

    for l_occ in &lhs_sum.var_occs {
        for r_occ in &rhs_sum.var_occs {
            if l_occ.var == r_occ.var {
                let growing = r_occ.depth > l_occ.depth;
                graph.add_edge(l_occ.pos, r_occ.pos, growing, rule.id);
                for &anc in &r_occ.ancestors {
                    if anc != r_occ.pos {
                        graph.add_edge(l_occ.pos, anc, growing, rule.id);
                    }
                }
            }
        }
    }

    if rhs_sum.max_height > lhs_sum.max_height {
        let from = PositionKey {
            op: lhs_root,
            pos: 0,
        };
        for &rhs_op in &rhs_sum.ops {
            let to = PositionKey { op: rhs_op, pos: 0 };
            graph.add_edge(from, to, true, rule.id);
        }
    } else if lhs_sum.var_occs.is_empty() && !rhs_sum.ops.is_empty() {
        let from = PositionKey {
            op: lhs_root,
            pos: 0,
        };
        for &rhs_op in &rhs_sum.ops {
            let to = PositionKey { op: rhs_op, pos: 0 };
            graph.add_edge(from, to, false, rule.id);
        }
    }
    Ok(())
}

fn op_sym_of(node: &EPatNode) -> Option<OpSym> {
    match node {
        EPatNode::Var(_)
        | EPatNode::ConstInt(_)
        | EPatNode::ConstRat(_)
        | EPatNode::ConstF64(_)
        | EPatNode::ConstF32(_)
        | EPatNode::ConstBool(_) => None,
        EPatNode::Unary(op, _) => Some(OpSym::Unary(*op)),
        EPatNode::Binary(op, _, _) => Some(OpSym::Binary(*op)),
        EPatNode::AcMulti(op, _) => Some(OpSym::AcMulti(*op)),
        EPatNode::CtSelect { .. } => Some(OpSym::CtSelect),
        EPatNode::Op { tag, .. } => Some(OpSym::Op(*tag)),
    }
}

fn summarize_pat(pat: &EPat) -> PatSummary {
    let nodes = pat.nodes();
    let root_op = op_sym_of(pat.root_node());
    let mut max_height = 0u32;
    let mut ops = Vec::new();
    let mut var_occs = Vec::new();
    let mut stack: Vec<(PatId, Vec<PositionKey>, u32)> = vec![(pat.root(), Vec::new(), 0)];

    while let Some((pid, path, depth)) = stack.pop() {
        if depth > max_height {
            max_height = depth;
        }
        let node = &nodes[pid.0 as usize];
        if let EPatNode::Var(var) = node {
            if let Some(&pos) = path.last() {
                var_occs.push(VarOccurrence {
                    var: *var,
                    pos,
                    depth,
                    ancestors: path,
                });
            }
            continue;
        }
        if let Some(op) = op_sym_of(node) {
            ops.push(op);
            let mut arg_idx = 0u16;
            node.for_each_child(|child| {
                let pos_slot = if matches!(op, OpSym::AcMulti(_)) {
                    0
                } else {
                    arg_idx
                };
                arg_idx = arg_idx.saturating_add(1);
                let mut child_path = path.clone();
                child_path.push(PositionKey { op, pos: pos_slot });
                stack.push((child, child_path, depth.saturating_add(1)));
            });
        }
    }
    ops.sort_unstable();
    ops.dedup();
    PatSummary {
        root_op,
        max_height,
        ops,
        var_occs,
    }
}

fn compute_sccs(graph: &DepGraph) -> (Vec<u32>, usize) {
    let n = graph.id_to_pos.len();
    let mut index = vec![UNASSIGNED; n];
    let mut lowlink = vec![UNASSIGNED; n];
    let mut on_stack = vec![false; n];
    let mut scc_id = vec![UNASSIGNED; n];
    let mut tarjan_stack = Vec::with_capacity(n);
    let mut call_stack: Vec<(usize, u32)> = Vec::new();
    let mut next_index = 0u32;
    let mut scc_count = 0u32;

    for start in 0..n {
        if index[start] != UNASSIGNED {
            continue;
        }
        index[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        on_stack[start] = true;
        tarjan_stack.push(start);
        call_stack.push((start, graph.head[start]));

        while let Some((u, edge)) = call_stack.last_mut() {
            let u_val = *u;
            if *edge != UNASSIGNED {
                let e_idx = *edge as usize;
                *edge = graph.next[e_idx];
                let v = graph.to[e_idx];
                if index[v] == UNASSIGNED {
                    index[v] = next_index;
                    lowlink[v] = next_index;
                    next_index += 1;
                    on_stack[v] = true;
                    tarjan_stack.push(v);
                    call_stack.push((v, graph.head[v]));
                } else if on_stack[v] {
                    lowlink[u_val] = lowlink[u_val].min(index[v]);
                }
            } else {
                call_stack.pop();
                if let Some(&(p, _)) = call_stack.last() {
                    lowlink[p] = lowlink[p].min(lowlink[u_val]);
                }
                if lowlink[u_val] == index[u_val] {
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        scc_id[w] = scc_count;
                        if w == u_val {
                            break;
                        }
                    }
                    scc_count += 1;
                }
            }
        }
    }
    (scc_id, scc_count as usize)
}
