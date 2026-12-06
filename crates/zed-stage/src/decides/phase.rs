//! Strict post-`mix` phase ordering enforcement (`design/06-03 §144, §163`).
//!
//! [`MixQuiescenceProof`] has strictly private fields and can ONLY be obtained
//! after `mix` partial evaluation and `GuardSelect` pruning reach quiescence on
//! [`CompileDag`] (or a completed [`StagedUnit`]), guaranteeing `@decides`
//! normalizers never run prior to `mix` and never form cycles back into `mix`.

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, Id, NodeId, tarjan_scc, topo_sort};
use zed_hash::{Digest, FastHashSet};

use crate::StagedUnit;
use crate::bta::BtaSummary;
use crate::dag::{CompileDag, CompileNodeId, NodeStatus};

use super::DecidesError;

/// Sealed proof token certifying that `mix` partial evaluation has reached
/// quiescence and `@decides` reflection normalizers are permitted to execute.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MixQuiescenceProof {
    settled_pe_nodes: usize,
    residual_digest: Option<Digest>,
}

impl MixQuiescenceProof {
    /// Certifies post-`mix` quiescence from a completed [`StagedUnit`].
    ///
    /// # Errors
    /// Returns [`DecidesError::MixNotQuiescent`] if `unit` has refused `Once`
    /// cycles or failed to produce a settled residual ZIR.
    pub fn from_staged_unit(unit: &StagedUnit) -> Result<Self, DecidesError> {
        if !unit.metrics.refused_cycles.is_empty() {
            return Err(DecidesError::MixNotQuiescent {
                pending_pe_nodes: unit.metrics.refused_cycles.len(),
                detail: "interleaved `Check <-> mix` DAG contains refused Wait-SCC cycles"
                    .to_owned(),
            });
        }
        let Some(ref res) = unit.residual else {
            return Err(DecidesError::MixNotQuiescent {
                pending_pe_nodes: 1,
                detail: "residual ZIR is absent; `mix` partial evaluation did not settle"
                    .to_owned(),
            });
        };
        Ok(Self {
            settled_pe_nodes: unit.metrics.pe_executions.len(),
            residual_digest: Some(res.pre_spec_hash),
        })
    }

    /// Certifies post-`mix` quiescence directly from a [`CompileDag`], its
    /// settled [`BtaSummary`], and per-node [`NodeStatus`] slice.
    ///
    /// # Errors
    /// Returns [`DecidesError::MixNotQuiescent`] if any PE/`GuardSelect` node
    /// remains unsettled (`Pending`, `InReadyPe`, `InReadyCheck`) or `Refused`.
    pub fn from_bta_and_dag(
        dag: &CompileDag,
        bta: &BtaSummary,
        statuses: &[NodeStatus],
    ) -> Result<Self, DecidesError> {
        if statuses.len() != dag.len() {
            return Err(DecidesError::MixNotQuiescent {
                pending_pe_nodes: dag.len(),
                detail: format!(
                    "DAG status vector length ({}) does not match CompileDag node count ({})",
                    statuses.len(),
                    dag.len()
                ),
            });
        }
        let mut pending_pe = 0usize;
        let mut settled_pe = 0usize;
        for (idx, status) in statuses.iter().enumerate() {
            let nid = CompileNodeId::from_u32(idx as u32);
            let Some(node) = dag.node(nid) else {
                continue;
            };
            if node.kind.is_initial_pe() {
                match status {
                    NodeStatus::Pending
                    | NodeStatus::InReadyPe
                    | NodeStatus::InReadyCheck
                    | NodeStatus::Refused
                    | NodeStatus::Poisoned => {
                        pending_pe += 1;
                    }
                    NodeStatus::FinalDynamic
                    | NodeStatus::FinalStatic(_)
                    | NodeStatus::Residualized
                    | NodeStatus::Pruned => {
                        settled_pe += 1;
                    }
                }
            }
        }
        if pending_pe > 0 {
            return Err(DecidesError::MixNotQuiescent {
                pending_pe_nodes: pending_pe,
                detail: "upstream `mix` / `GuardSelect` nodes have not settled".to_owned(),
            });
        }
        Ok(Self {
            settled_pe_nodes: settled_pe,
            residual_digest: Some(bta.digest()),
        })
    }

    /// Returns the count of settled upstream PE nodes observed when certifying quiescence.
    #[must_use]
    pub const fn settled_pe_nodes(&self) -> usize {
        self.settled_pe_nodes
    }

    /// Returns the settled `mix`/BTA digest anchored by this quiescence proof, if present.
    #[must_use]
    pub const fn residual_digest(&self) -> Option<Digest> {
        self.residual_digest
    }
}

/// Verifies strictly iteratively in `O((V + E) * ceil(|M|/64))` that EVERY
/// `@decides` node sits strictly AFTER EVERY upstream `mix` node on `dag`,
/// with zero out-of-bounds node IDs, zero cycles/back-edges from `@decides`
/// into `mix`, and global synchronization across all `mix` nodes
/// (`design/06-03 §144, §163`).
///
/// # Errors
/// Returns [`DecidesError::CycleWithMix`] if any `@decides` node can reach a
/// `mix` node or shares a cyclic SCC with one, or [`DecidesError::MixNotQuiescent`]
/// if any ID is out of bounds or any `@decides` node is not causally downstream
/// of every upstream `mix` node.
pub fn verify_decides_dag_ordering(
    dag: &CompileDag,
    mix_nodes: &[CompileNodeId],
    decides_nodes: &[CompileNodeId],
) -> Result<(), DecidesError> {
    let n = dag.len();
    for &m in mix_nodes {
        if m.index() >= n {
            return Err(DecidesError::MixNotQuiescent {
                pending_pe_nodes: 1,
                detail: format!("`mix` node {m:?} is out of bounds for DAG of size {n}"),
            });
        }
    }
    for &d in decides_nodes {
        if d.index() >= n {
            return Err(DecidesError::MixNotQuiescent {
                pending_pe_nodes: 1,
                detail: format!("`@decides` node {d:?} is out of bounds for DAG of size {n}"),
            });
        }
    }
    if mix_nodes.is_empty() || decides_nodes.is_empty() {
        return Ok(());
    }
    let mut is_mix = vec![false; n];
    let mut unique_mix = Vec::new();
    let mut seen_mix = FastHashSet::default();
    for &m in mix_nodes {
        is_mix[m.index()] = true;
        if seen_mix.insert(m) {
            unique_mix.push(m);
        }
    }
    check_no_decides_to_mix_path(dag, &is_mix, decides_nodes, n)?;
    verify_global_mix_dominance(dag, &unique_mix, decides_nodes)
}

fn check_no_decides_to_mix_path(
    dag: &CompileDag,
    is_mix: &[bool],
    decides_nodes: &[CompileNodeId],
    n: usize,
) -> Result<(), DecidesError> {
    let mut visited = vec![false; n];
    let mut parent = vec![None; n];
    let mut queue: Vec<CompileNodeId> = Vec::new();
    for &d in decides_nodes {
        if is_mix[d.index()] {
            return Err(DecidesError::CycleWithMix {
                witness: crate::CycleWitness {
                    once_node: d,
                    cycle_nodes: vec![d],
                },
            });
        }
        if !visited[d.index()] {
            visited[d.index()] = true;
            queue.push(d);
        }
    }
    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        for &(v, _) in dag.outgoing(u) {
            if is_mix[v.index()] {
                let mut cycle_nodes = reconstruct_path(u, &parent);
                cycle_nodes.push(v);
                return Err(DecidesError::CycleWithMix {
                    witness: crate::CycleWitness {
                        once_node: v,
                        cycle_nodes,
                    },
                });
            }
            if !visited[v.index()] {
                visited[v.index()] = true;
                parent[v.index()] = Some(u);
                queue.push(v);
            }
        }
    }
    Ok(())
}

fn verify_global_mix_dominance(
    dag: &CompileDag,
    unique_mix: &[CompileNodeId],
    decides_nodes: &[CompileNodeId],
) -> Result<(), DecidesError> {
    let scc = tarjan_scc(&dag.to_digraph());
    let num_c = scc.components.len();
    let mut cond_b = DiGraphBuilder::with_nodes(num_c);
    for idx in 0..dag.len() {
        let u = CompileNodeId::from_u32(idx as u32);
        let cu = scc.component_of[idx];
        for &(v, _) in dag.outgoing(u) {
            let cv = scc.component_of[v.index()];
            if cu != cv {
                cond_b.add_edge(NodeId(cu), NodeId(cv));
            }
        }
    }
    let cond_g = cond_b.build();
    let order = topo_sort(&cond_g).unwrap_or_default();
    let m_count = unique_mix.len();
    let words = m_count.div_ceil(64);
    let mut reach = vec![0u64; num_c * words];
    for (bit, &m) in unique_mix.iter().enumerate() {
        let comp = scc.component_of[m.index()] as usize;
        reach[comp * words + (bit / 64)] |= 1u64 << (bit % 64);
    }
    for cid in order {
        let u = cid.index();
        let u_base = u * words;
        for &v_node in cond_g.successors(cid) {
            let v_base = v_node.index() * words;
            for w in 0..words {
                reach[v_base + w] |= reach[u_base + w];
            }
        }
    }
    for &d in decides_nodes {
        let comp = scc.component_of[d.index()] as usize;
        let base = comp * words;
        let reached: usize = (0..words)
            .map(|w| reach[base + w].count_ones() as usize)
            .sum();
        if reached < m_count {
            let missing = m_count - reached;
            return Err(DecidesError::MixNotQuiescent {
                pending_pe_nodes: missing,
                detail: format!(
                    "`@decides` node {d:?} is missing causal synchronization from {missing} upstream `mix` node(s)"
                ),
            });
        }
    }
    Ok(())
}

fn reconstruct_path(end: CompileNodeId, parent: &[Option<CompileNodeId>]) -> Vec<CompileNodeId> {
    let mut path = vec![end];
    let mut cur = end;
    while let Some(p) = parent.get(cur.index()).copied().flatten() {
        path.push(p);
        cur = p;
    }
    path.reverse();
    path
}
