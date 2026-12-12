//! Deterministic `O(b + v + e)` `U_k` break-checkpoint DAG solver (`design/03-04 §4.3`).

use zed_ds::{DiGraphBuilder, NodeId, topo_sort};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::StmtId;

/// Sentinel [`StmtId`] marking synthetic branch-local alias nodes inside
/// [`BreakDagInput::bindings`] so cycle detection and level propagation stay
/// strictly `O(B + V + E)` without leaking alias indices into [`CheckpointLevel`].
pub(crate) const BRANCH_ALIAS_STMT: StmtId = StmtId(u32::MAX - 1);

use crate::env::TypeEnv;
use crate::gen_check::emit_gen_error_with_note;

pub use super::must_assign::{MustAssignResult, analyze_must_assign};

/// Diagnostic code: cyclic intra-step break-checkpoint DAG or primed variable
/// entering a break decision closure (`design/03-04 §4.3`).
pub const E_GEN_BREAK_CHECKPOINT_CYCLE: &str = "E_GEN_BREAK_CHECKPOINT_CYCLE";

/// Single `break;` node inside a step's intra-step break dependency DAG.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BreakNodeInput {
    /// Statement handle of this `break;`.
    pub stmt: StmtId,
    /// Source span of this `break;`.
    pub span: Span,
    /// Binding indices (`0..bindings.len()`) directly referenced in this break's
    /// reach condition (the conjunction of enclosing `if`/`match` guards).
    pub direct_reach_bindings: Vec<u32>,
    /// Indices (`0..breaks.len()`) of earlier breaks whose decision/guard directly
    /// controls a branch entering this break's reach condition.
    pub direct_break_deps: Vec<u32>,
    /// Step-local binding indices (`0..bindings.len()`) directly tested as a
    /// boolean condition of an enclosing `if` (e.g. `if neg { break; }` or
    /// `if !neg { break; }`) so downstream breaks reading bindings derived from
    /// `neg` automatically advance to level `k + 1` in `O(b + v + e)`.
    pub cond_bindings: Vec<u32>,
    /// True when this break's reach condition directly reads a primed name `x'`.
    pub direct_reads_primed: bool,
}

/// Single top-level step binding node inside the intra-step dataflow DAG.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BindingNodeInput {
    /// Binding symbol name.
    pub name: SymId,
    /// Statement handle.
    pub stmt: StmtId,
    /// Binding indices (`0..bindings.len()`) read directly by this binding's RHS.
    pub deps: Vec<u32>,
    /// True when this binding directly reads a generation variable or `::frames`.
    pub reads_gen_or_frames: bool,
    /// True when this binding directly reads a primed variable `x'` (always false in valid steps).
    pub reads_primed: bool,
}

/// Complete intra-step dependency input for [`compute_break_checkpoints`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BreakDagInput {
    /// All `break;` sites owned by the loop/for body.
    pub breaks: Vec<BreakNodeInput>,
    /// All top-level step bindings in source order.
    pub bindings: Vec<BindingNodeInput>,
}

/// One phased checkpoint barrier `k` (`k >= 1`) in `U_1 ⊆ U_2 ⊆ ... ⊆ U_m`.
///
/// Stores strictly the delta `U_k \ U_{k-1}` (`new_bindings`) so total memory
/// across all levels is `O(b + v)` even for deep break chains.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckpointLevel {
    /// 1-based checkpoint barrier level.
    pub level: u32,
    /// Indices into [`BreakDagInput::breaks`] evaluated at barrier `level`.
    pub breaks: Vec<u32>,
    /// Indices into [`BreakDagInput::bindings`] entering `U_level \ U_{level - 1}`.
    pub new_bindings: Vec<u32>,
}

/// Complete `O(b + v + e)` deterministic `U_k` break-checkpoint plan (`§4.3`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BreakCheckpointPlan {
    /// Per-break 1-based topological level (`break_levels.len() == breaks.len()`).
    pub break_levels: Vec<u32>,
    /// Per-binding earliest checkpoint level (`None` if outside every `U_k`).
    pub binding_min_level: Vec<Option<u32>>,
    /// Ordered checkpoint barriers `1..=max_level` with disjoint delta closures `U_k \ U_{k-1}`.
    pub checkpoints: Vec<CheckpointLevel>,
    /// True iff any primed update entered a break's transitive decision closure
    /// (must always be `false` on valid steps by Theorem 1).
    pub primed_in_decision_closure: bool,
    /// True iff the break dependency graph was acyclic.
    pub acyclic: bool,
    /// Per-binding flag: `true` iff the binding depends ONLY on `t` and outer scope
    /// (zero transitive dependence on generation variables or `::frames`).
    pub key_only_bindings: Vec<bool>,
}

impl BreakCheckpointPlan {
    /// Returns `true` when binding index `idx` belongs to `U_level` (`O(1)`).
    #[must_use]
    pub fn in_checkpoint(&self, binding_idx: usize, level: u32) -> bool {
        self.binding_min_level
            .get(binding_idx)
            .copied()
            .flatten()
            .is_some_and(|min_lvl| min_lvl <= level)
    }

    /// Returns `true` when binding index `idx` belongs to `U_1` (never skipped by any `break;`).
    #[must_use]
    pub fn in_u1(&self, binding_idx: usize) -> bool {
        self.in_checkpoint(binding_idx, 1)
    }
}

/// Computes exact topological `U_k` checkpoint levels, disjoint delta closures
/// `U_k \ U_{k-1}`, primed-closure isolation, and key-only step-local flags
/// in two linear `O(b + v + e)` passes using `zed_ds::topo_sort`.
#[must_use]
pub fn compute_break_checkpoints(input: &BreakDagInput) -> BreakCheckpointPlan {
    let (bind_order, bind_acyclic) = topo_sort_bindings(&input.bindings);
    let key_only_bindings = compute_key_only_flags(&input.bindings, &bind_order);

    if input.breaks.is_empty() {
        return BreakCheckpointPlan {
            break_levels: Vec::new(),
            binding_min_level: vec![None; input.bindings.len()],
            checkpoints: Vec::new(),
            primed_in_decision_closure: false,
            acyclic: bind_acyclic,
            key_only_bindings,
        };
    }

    let (break_levels, max_level, b_acyclic) = compute_break_levels(input);
    let (binding_min_level, primed_in_closure) =
        propagate_binding_levels(input, &break_levels, max_level);
    let checkpoints = bucket_checkpoint_levels(
        &break_levels,
        &input.bindings,
        &binding_min_level,
        max_level,
    );

    BreakCheckpointPlan {
        break_levels,
        binding_min_level,
        checkpoints,
        primed_in_decision_closure: primed_in_closure,
        acyclic: bind_acyclic && b_acyclic,
        key_only_bindings,
    }
}

/// Enforces `checkpoints.acyclic` fail-closed for both `loop` and `for` bodies
/// (`design/03-04 §4.3`).
pub(crate) fn check_break_checkpoint_acyclicity(
    env: &mut TypeEnv,
    plan: &BreakCheckpointPlan,
    dag: &BreakDagInput,
    fallback_span: Span,
) {
    if !plan.acyclic {
        let span = dag.breaks.first().map_or(fallback_span, |b| b.span);
        emit_gen_error_with_note(
            env,
            E_GEN_BREAK_CHECKPOINT_CYCLE,
            span,
            "cyclic intra-step dependency or `break;` checkpoint graph is forbidden".to_owned(),
            "break the dependency cycle between step-local bindings, primed updates, and `break;` guards"
                .to_owned(),
        );
    }
}

/// Computes 1-based break checkpoint levels in `O(b + v + e)` via a unified
/// `(bindings | post-cond hubs | breaks)` DAG:
/// - `0..v`: binding nodes `bind(u)` carrying max upstream break level reaching `u`
/// - `v..2v`: post-condition hubs `hub(u)` carrying max level of breaks testing `u`
/// - `2v..2v+b`: break nodes `brk(i)` with minimum level `1`.
fn compute_break_levels(input: &BreakDagInput) -> (Vec<u32>, u32, bool) {
    let v = input.bindings.len();
    let b = input.breaks.len();
    let total_nodes = v.saturating_mul(2).saturating_add(b);
    let mut builder = DiGraphBuilder::with_nodes(total_nodes).with_edge_capacity(total_nodes);
    let has_self_loop = add_unified_dag_edges(input, v, b, &mut builder);

    let graph = builder.build();
    let (order, acyclic) = match topo_sort(&graph) {
        Ok(order) => (order, !has_self_loop),
        Err(_) => (
            (0..total_nodes)
                .map(|i| NodeId(u32::try_from(i).unwrap_or(u32::MAX)))
                .collect(),
            false,
        ),
    };

    let brk_base = v.saturating_mul(2);
    let mut node_lvl = vec![0u32; total_nodes];
    for slot in node_lvl.iter_mut().skip(brk_base) {
        *slot = 1;
    }
    let mut max_level = 1u32;

    for &node in &order {
        let u = node.0 as usize;
        let cur = node_lvl[u];
        for &succ in graph.successors(node) {
            let s = succ.0 as usize;
            let cand = if s >= brk_base {
                cur.saturating_add(1)
            } else {
                cur
            };
            if cand > node_lvl[s] {
                node_lvl[s] = cand;
                if s >= brk_base {
                    max_level = max_level.max(cand);
                }
            }
        }
    }

    let levels = node_lvl[brk_base..].to_vec();
    (levels, max_level, acyclic)
}

fn add_unified_dag_edges(
    input: &BreakDagInput,
    v: usize,
    b: usize,
    builder: &mut DiGraphBuilder,
) -> bool {
    let hub_base = v;
    let brk_base = v.saturating_mul(2);
    let as_node = |idx: usize| NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
    let mut has_self_loop = false;

    for (u, bind) in input.bindings.iter().enumerate() {
        let u_bind = as_node(u);
        for &dep in &bind.deps {
            let d = dep as usize;
            if d == u {
                has_self_loop = true;
            } else if d < v {
                builder.add_edge(as_node(d), u_bind);
                builder.add_edge(as_node(hub_base + d), u_bind);
            }
        }
    }
    for (idx, brk) in input.breaks.iter().enumerate() {
        let b_node = as_node(brk_base + idx);
        for &src in &brk.direct_break_deps {
            let s = src as usize;
            if s == idx {
                has_self_loop = true;
            } else if s < b {
                builder.add_edge(as_node(brk_base + s), b_node);
            }
        }
        for &reach_v in &brk.direct_reach_bindings {
            if (reach_v as usize) < v {
                builder.add_edge(as_node(reach_v as usize), b_node);
            }
        }
        for &cond_v in &brk.cond_bindings {
            if (cond_v as usize) < v {
                builder.add_edge(b_node, as_node(hub_base + cond_v as usize));
            }
        }
    }
    has_self_loop
}

fn propagate_binding_levels(
    input: &BreakDagInput,
    break_levels: &[u32],
    max_level: u32,
) -> (Vec<Option<u32>>, bool) {
    let n_binds = input.bindings.len();
    let mut min_level: Vec<Option<u32>> = vec![None; n_binds];
    let mut primed_in_closure = false;
    let mut by_stmt: FastHashMap<StmtId, Vec<usize>> = FastHashMap::default();
    for (idx, b) in input.bindings.iter().enumerate() {
        if b.stmt != StmtId(u32::MAX) && b.stmt != BRANCH_ALIAS_STMT {
            by_stmt.entry(b.stmt).or_default().push(idx);
        }
    }
    by_stmt.retain(|_, group| group.len() > 1);

    let level_count = max_level as usize;
    let mut breaks_at_lvl: Vec<Vec<usize>> = vec![Vec::new(); level_count];
    for (b_idx, brk) in input.breaks.iter().enumerate() {
        if brk.direct_reads_primed {
            primed_in_closure = true;
        }
        if let Some(bucket) = breaks_at_lvl.get_mut(break_levels[b_idx].saturating_sub(1) as usize)
        {
            bucket.push(b_idx);
        }
    }

    let mut stack: Vec<usize> = Vec::new();
    for (lvl_idx, b_list) in breaks_at_lvl.iter().enumerate() {
        let lvl = u32::try_from(lvl_idx + 1).unwrap_or(u32::MAX);
        for &b_idx in b_list {
            for &v in &input.breaks[b_idx].direct_reach_bindings {
                let vi = v as usize;
                if vi < n_binds && min_level[vi].is_none() {
                    min_level[vi] = Some(lvl);
                    stack.push(vi);
                }
            }
        }
        while let Some(u) = stack.pop() {
            if input.bindings[u].reads_primed {
                primed_in_closure = true;
            }
            for &dep in &input.bindings[u].deps {
                let di = dep as usize;
                if di < n_binds && min_level[di].is_none() {
                    min_level[di] = Some(lvl);
                    stack.push(di);
                }
            }
            if let Some(sibs) = by_stmt.get(&input.bindings[u].stmt) {
                for &sib in sibs {
                    if min_level[sib].is_none() {
                        min_level[sib] = Some(lvl);
                        stack.push(sib);
                    }
                }
            }
        }
    }
    (min_level, primed_in_closure)
}

fn bucket_checkpoint_levels(
    break_levels: &[u32],
    bindings: &[BindingNodeInput],
    binding_min_level: &[Option<u32>],
    max_level: u32,
) -> Vec<CheckpointLevel> {
    let level_count = max_level as usize;
    let mut level_breaks: Vec<Vec<u32>> = vec![Vec::new(); level_count];
    for (b_idx, &lvl) in break_levels.iter().enumerate() {
        if let Some(bucket) = level_breaks.get_mut(lvl.saturating_sub(1) as usize) {
            bucket.push(u32::try_from(b_idx).unwrap_or(u32::MAX));
        }
    }
    let mut level_binds: Vec<Vec<u32>> = vec![Vec::new(); level_count];
    for (v_idx, &lvl_opt) in binding_min_level.iter().enumerate() {
        if bindings
            .get(v_idx)
            .is_some_and(|b| b.stmt == BRANCH_ALIAS_STMT)
        {
            continue;
        }
        if let Some(lvl) = lvl_opt
            && let Some(bucket) = level_binds.get_mut(lvl.saturating_sub(1) as usize)
        {
            bucket.push(u32::try_from(v_idx).unwrap_or(u32::MAX));
        }
    }
    (0..level_count)
        .map(|i| CheckpointLevel {
            level: u32::try_from(i + 1).unwrap_or(u32::MAX),
            breaks: std::mem::take(&mut level_breaks[i]),
            new_bindings: std::mem::take(&mut level_binds[i]),
        })
        .collect()
}

fn topo_sort_bindings(bindings: &[BindingNodeInput]) -> (Vec<NodeId>, bool) {
    let n = bindings.len();
    let mut builder = DiGraphBuilder::with_nodes(n).with_edge_capacity(n);
    let mut has_self_loop = false;
    for (u, b) in bindings.iter().enumerate() {
        let u_node = NodeId(u32::try_from(u).unwrap_or(u32::MAX));
        for &dep in &b.deps {
            let d = dep as usize;
            if d == u {
                has_self_loop = true;
            } else if d < n {
                builder.add_edge(NodeId(dep), u_node);
            }
        }
    }
    let graph = builder.build();
    match topo_sort(&graph) {
        Ok(order) => (order, !has_self_loop),
        Err(_) => (
            (0..n)
                .map(|i| NodeId(u32::try_from(i).unwrap_or(u32::MAX)))
                .collect(),
            false,
        ),
    }
}

fn compute_key_only_flags(bindings: &[BindingNodeInput], order: &[NodeId]) -> Vec<bool> {
    let mut key_only = vec![true; bindings.len()];
    for &node in order {
        let u = node.0 as usize;
        if bindings[u].reads_gen_or_frames
            || bindings[u]
                .deps
                .iter()
                .any(|&d| key_only.get(d as usize).copied().is_some_and(|ok| !ok))
        {
            key_only[u] = false;
        }
    }
    key_only
}
