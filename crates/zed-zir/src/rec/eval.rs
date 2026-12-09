//! Flat-arena constant-stack Euler-tour reference evaluator for `.fold`,
//! `.map`, and deforested `.map(...).fold(...)` (`R4-02a/fold-map-rec`).
//!
//! Uses flat arena handles ([`EulerNodeId`]) and a single shared iterative
//! work/result stack engine so arbitrarily deep recursive trees (e.g. 100,000+
//! depth) build, evaluate, and drop in `O(1)` native call stack space.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use super::{EulerSlotKind, EulerTourPlan, EulerVariantSpec, RecZirError, validate_euler_plan};

/// Compact `Copy` handle into an [`EulerTreeArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EulerNodeId(pub u32);

/// Scalar / mapped leaf payload stored inside an [`EulerTreeNode`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum EulerScalar {
    /// Unit payload `()`.
    Unit,
    /// Exact 64-bit integer payload.
    Int(i64),
    /// Boolean payload.
    Bool(bool),
    /// UTF-8 string payload.
    Str(String),
}

/// Slot payload stored in one flat-arena algebraic tree node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EulerFieldVal {
    /// Non-recursive scalar or mapped parameter payload.
    Scalar(EulerScalar),
    /// Recursive child reference in the same [`EulerTreeArena`].
    Child(EulerNodeId),
}

/// One allocated node inside an [`EulerTreeArena`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EulerTreeNode {
    /// SCC member index (`0..plan.members.len()`).
    pub member_idx: u32,
    /// Variant constructor tag.
    pub tag: SymId,
    /// Ordered field values matching [`EulerVariantSpec::slots`].
    pub fields: Vec<EulerFieldVal>,
}

/// Flat owning arena of recursive algebraic tree values (`O(1)` stack Drop).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EulerTreeArena {
    nodes: Vec<EulerTreeNode>,
}

impl EulerTreeArena {
    /// Creates an empty flat tree arena.
    #[must_use]
    pub const fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    /// Creates an arena pre-allocated for `capacity` nodes.
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            nodes: Vec::with_capacity(capacity),
        }
    }

    /// Allocates a node with previously allocated children. Returns the reserved
    /// invalid ID `u32::MAX` on error, following the flat arena convention.
    /// Use [`Self::try_alloc`] to inspect the error.
    pub fn alloc(
        &mut self,
        member_idx: u32,
        tag: SymId,
        fields: Vec<EulerFieldVal>,
    ) -> EulerNodeId {
        self.try_alloc(member_idx, tag, fields)
            .unwrap_or(EulerNodeId(u32::MAX))
    }

    /// Allocates a node after checking its child handles and the remaining ID space.
    pub fn try_alloc(
        &mut self,
        member_idx: u32,
        tag: SymId,
        fields: Vec<EulerFieldVal>,
    ) -> Result<EulerNodeId, RecZirError> {
        let id = u32::try_from(self.nodes.len())
            .ok()
            .filter(|id| *id < u32::MAX)
            .ok_or(RecZirError::EvalMismatch("tree node ID space exhausted"))?;
        if fields
            .iter()
            .any(|field| matches!(field, EulerFieldVal::Child(child) if child.0 >= id))
        {
            return Err(RecZirError::EvalMismatch("tree child must already exist"));
        }
        self.nodes.push(EulerTreeNode {
            member_idx,
            tag,
            fields,
        });
        Ok(EulerNodeId(id))
    }

    /// Borrows a node by handle.
    #[must_use]
    pub fn get(&self, id: EulerNodeId) -> Option<&EulerTreeNode> {
        self.nodes.get(id.0 as usize)
    }

    /// Returns total allocated node count.
    #[must_use]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Returns `true` when the arena contains no nodes.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

/// Execution telemetry recorded during constant-stack Euler-tour evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EulerEvalStats {
    /// Total algebraic nodes visited (exact count of `Exit` contractions).
    pub nodes_visited: usize,
    /// Peak explicit heap work-stack length (`O(depth)` on heap, `O(1)` native stack).
    pub max_work_stack: usize,
    /// Peak explicit heap result-stack length.
    pub max_result_stack: usize,
}

#[derive(Clone, Copy)]
enum EvalFrame {
    Enter(EulerNodeId),
    Exit {
        node: EulerNodeId,
        variant_idx: usize,
        child_count: usize,
    },
}

/// Evaluates a recursive `.fold` catamorphism over `(arena, root)` in strict
/// constant native call-stack space (`O(N)` time, `O(1)` call stack).
pub fn eval_euler_fold<R, F>(
    plan: &EulerTourPlan,
    arena: &EulerTreeArena,
    root: EulerNodeId,
    mut alg: F,
) -> Result<R, RecZirError>
where
    F: FnMut(u32, SymId, &[EulerScalar], &[R]) -> R,
{
    eval_euler_fold_dyn(plan, arena, root, &mut alg).map(|(val, _)| val)
}

/// Evaluates a recursive `.fold` catamorphism and returns both the contracted
/// root value and explicit heap work/result stack statistics.
pub fn eval_euler_fold_with_stats<R, F>(
    plan: &EulerTourPlan,
    arena: &EulerTreeArena,
    root: EulerNodeId,
    mut alg: F,
) -> Result<(R, EulerEvalStats), RecZirError>
where
    F: FnMut(u32, SymId, &[EulerScalar], &[R]) -> R,
{
    eval_euler_fold_dyn(plan, arena, root, &mut alg)
}

type FoldAlg<'a, R> = &'a mut dyn FnMut(u32, SymId, &[EulerScalar], &[R]) -> R;
type ScalarMapper<'a> = &'a mut dyn FnMut(SymId, &EulerScalar) -> EulerScalar;
type ExitHook<'a, R> =
    &'a mut dyn FnMut(&EulerTreeNode, &EulerVariantSpec, &[R]) -> Result<R, RecZirError>;

fn eval_euler_fold_dyn<R>(
    plan: &EulerTourPlan,
    arena: &EulerTreeArena,
    root: EulerNodeId,
    alg: FoldAlg<'_, R>,
) -> Result<(R, EulerEvalStats), RecZirError> {
    let mut scalars: Vec<EulerScalar> = Vec::new();
    run_euler_tour(plan, arena, root, &mut |node, _variant, kids| {
        scalars.clear();
        for f in &node.fields {
            if let EulerFieldVal::Scalar(s) = f {
                scalars.push(s.clone());
            }
        }
        Ok(alg(node.member_idx, node.tag, &scalars, kids))
    })
}

/// Evaluates a regular parameterized `.map` over `(arena, root)` using constant
/// native call stack, returning a newly constructed flat-arena mapped tree.
pub fn eval_euler_map<F>(
    plan: &EulerTourPlan,
    arena: &EulerTreeArena,
    root: EulerNodeId,
    mut map_scalar: F,
) -> Result<(EulerTreeArena, EulerNodeId), RecZirError>
where
    F: FnMut(SymId, &EulerScalar) -> EulerScalar,
{
    eval_euler_map_dyn(plan, arena, root, &mut map_scalar)
}

fn eval_euler_map_dyn(
    plan: &EulerTourPlan,
    arena: &EulerTreeArena,
    root: EulerNodeId,
    map_scalar: ScalarMapper<'_>,
) -> Result<(EulerTreeArena, EulerNodeId), RecZirError> {
    let mut out = EulerTreeArena::with_capacity(arena.len());
    let (new_root, _) = run_euler_tour(plan, arena, root, &mut |node, variant, kids| {
        let mut child_cursor = 0usize;
        let mut new_fields = Vec::with_capacity(node.fields.len());
        for (slot, field) in variant.slots.iter().zip(node.fields.iter()) {
            match (slot, field) {
                (EulerSlotKind::MappedParam { param, .. }, EulerFieldVal::Scalar(s)) => {
                    new_fields.push(EulerFieldVal::Scalar(map_scalar(*param, s)));
                }
                (EulerSlotKind::ScalarPayload(_), EulerFieldVal::Scalar(s)) => {
                    new_fields.push(EulerFieldVal::Scalar(s.clone()));
                }
                (EulerSlotKind::RecursiveChild { .. }, EulerFieldVal::Child(_)) => {
                    new_fields.push(EulerFieldVal::Child(kids[child_cursor]));
                    child_cursor += 1;
                }
                _ => {
                    return Err(RecZirError::EvalMismatch(
                        "slot kind disagrees with runtime field value",
                    ));
                }
            }
        }
        out.try_alloc(node.member_idx, node.tag, new_fields)
    })?;
    Ok((out, new_root))
}

/// Evaluates a deforested `.map(...).fold(...)` in a SINGLE Euler-tour pass
/// with zero intermediate tree allocation and `O(1)` native call stack.
pub fn eval_fused_map_fold<R, M, A>(
    plan: &EulerTourPlan,
    arena: &EulerTreeArena,
    root: EulerNodeId,
    mut map_scalar: M,
    mut alg: A,
) -> Result<R, RecZirError>
where
    M: FnMut(SymId, &EulerScalar) -> EulerScalar,
    A: FnMut(u32, SymId, &[EulerScalar], &[R]) -> R,
{
    eval_fused_map_fold_dyn(plan, arena, root, &mut map_scalar, &mut alg)
}

fn eval_fused_map_fold_dyn<R>(
    plan: &EulerTourPlan,
    arena: &EulerTreeArena,
    root: EulerNodeId,
    map_scalar: ScalarMapper<'_>,
    alg: FoldAlg<'_, R>,
) -> Result<R, RecZirError> {
    let mut scalars: Vec<EulerScalar> = Vec::new();
    let (val, _) = run_euler_tour(plan, arena, root, &mut |node, variant, kids| {
        scalars.clear();
        for (slot, field) in variant.slots.iter().zip(node.fields.iter()) {
            match (slot, field) {
                (EulerSlotKind::MappedParam { param, .. }, EulerFieldVal::Scalar(s)) => {
                    scalars.push(map_scalar(*param, s));
                }
                (EulerSlotKind::ScalarPayload(_), EulerFieldVal::Scalar(s)) => {
                    scalars.push(s.clone());
                }
                (EulerSlotKind::RecursiveChild { .. }, EulerFieldVal::Child(_)) => {}
                _ => {
                    return Err(RecZirError::EvalMismatch(
                        "slot kind disagrees with runtime field value",
                    ));
                }
            }
        }
        Ok(alg(node.member_idx, node.tag, &scalars, kids))
    })?;
    Ok(val)
}

fn run_euler_tour<R>(
    plan: &EulerTourPlan,
    arena: &EulerTreeArena,
    root: EulerNodeId,
    on_exit: ExitHook<'_, R>,
) -> Result<(R, EulerEvalStats), RecZirError> {
    validate_euler_plan(plan)?;
    let tag_tables = build_tag_tables(plan);
    let mut work: Vec<EvalFrame> = vec![EvalFrame::Enter(root)];
    let mut seen = FastHashSet::default();
    let mut res: Vec<R> = Vec::new();
    let mut stats = EulerEvalStats {
        nodes_visited: 0,
        max_work_stack: 1,
        max_result_stack: 0,
    };

    while let Some(frame) = work.pop() {
        match frame {
            EvalFrame::Enter(nid) => {
                let node = arena
                    .get(nid)
                    .ok_or(RecZirError::EvalMismatch("node handle out of bounds"))?;
                if !seen.insert(nid) {
                    return Err(RecZirError::EvalMismatch("tree contains a shared child"));
                }
                let (variant_idx, variant) = lookup_variant(plan, &tag_tables, node)?;
                let child_count = variant.recursive_child_count();
                work.push(EvalFrame::Exit {
                    node: nid,
                    variant_idx,
                    child_count,
                });
                push_children_reversed(node, variant, &mut work)?;
                stats.max_work_stack = stats.max_work_stack.max(work.len());
            }
            EvalFrame::Exit {
                node: nid,
                variant_idx,
                child_count,
            } => {
                let node = &arena.nodes[nid.0 as usize];
                let variant = &plan.members[node.member_idx as usize].variants[variant_idx];
                let start = res.len().saturating_sub(child_count);
                let contracted = on_exit(node, variant, &res[start..])?;
                res.truncate(start);
                res.push(contracted);
                stats.nodes_visited += 1;
                stats.max_result_stack = stats.max_result_stack.max(res.len());
            }
        }
    }

    res.pop()
        .map(|val| (val, stats))
        .ok_or(RecZirError::EvalMismatch("empty result stack after tour"))
}

fn build_tag_tables(plan: &EulerTourPlan) -> Vec<FastHashMap<SymId, usize>> {
    plan.members
        .iter()
        .map(|m| {
            let mut tbl = FastHashMap::default();
            for (vidx, v) in m.variants.iter().enumerate() {
                tbl.insert(v.tag, vidx);
            }
            tbl
        })
        .collect()
}

fn lookup_variant<'a>(
    plan: &'a EulerTourPlan,
    tag_tables: &[FastHashMap<SymId, usize>],
    node: &EulerTreeNode,
) -> Result<(usize, &'a EulerVariantSpec), RecZirError> {
    let m_idx = node.member_idx as usize;
    let member = plan
        .members
        .get(m_idx)
        .ok_or(RecZirError::EvalMismatch("member index out of bounds"))?;
    let vidx = *tag_tables
        .get(m_idx)
        .and_then(|tbl| tbl.get(&node.tag))
        .ok_or(RecZirError::EvalMismatch("unknown variant tag"))?;
    let variant = &member.variants[vidx];
    if variant.slots.len() != node.fields.len() {
        return Err(RecZirError::EvalMismatch("variant field arity mismatch"));
    }
    Ok((vidx, variant))
}

fn push_children_reversed(
    node: &EulerTreeNode,
    variant: &EulerVariantSpec,
    work: &mut Vec<EvalFrame>,
) -> Result<(), RecZirError> {
    for (slot, field) in variant.slots.iter().zip(node.fields.iter()).rev() {
        if let EulerSlotKind::RecursiveChild { .. } = slot {
            let EulerFieldVal::Child(cid) = *field else {
                return Err(RecZirError::EvalMismatch(
                    "recursive child slot requires EulerFieldVal::Child",
                ));
            };
            work.push(EvalFrame::Enter(cid));
        }
    }
    Ok(())
}
