//! Strictly iterative explicit-stack bytecode VM and canonical operator index
//! for [`super::ematch::EmatchProgram`] (`R7-02a/ematch-rules`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};

use super::core::EGraph;
use super::ematch::{EmatchConfig, EmatchInst, EmatchProgram, RootFilter};
use super::node::{EAcOp, EClassId, ENode};
use super::pat::EmatchError;

/// Maximum `AcMulti` pattern arity for full distinct-slot permutation matching;
/// larger arities match linearly in canonical sorted order to prevent factorial blowup.
const MAX_AC_PERM_ARITY: usize = 4;

/// One e-match substitution hit associating a root [`EClassId`] with canonical
/// bindings ordered by [`EmatchProgram::vars`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct EmatchHit {
    /// Canonical root e-class where the pattern matched.
    pub root: EClassId,
    /// Bound canonical [`EClassId`] per LHS pattern-variable slot.
    pub subst: Vec<EClassId>,
}

/// Read-only per-iteration canonical snapshot indexing live e-classes by root
/// operator for deterministic `O(N)` e-matching.
#[derive(Clone, Debug)]
pub struct EGraphIndex {
    live_roots: Vec<EClassId>,
    class_nodes: FastHashMap<EClassId, Vec<ENode>>,
    by_root_op: FastHashMap<RootFilter, Vec<EClassId>>,
}

impl EGraphIndex {
    /// Builds a deterministic canonical index over all live e-classes in `eg`
    /// in `O(num_nodes)` time without mutating `eg`.
    #[must_use]
    pub fn build(eg: &EGraph) -> Self {
        let uf = eg.uf_ref();
        let classes = eg.classes_ref();
        let raw_nodes = &eg.raw_nodes;
        let mut live_roots = Vec::with_capacity(eg.num_classes());
        let mut class_nodes: FastHashMap<EClassId, Vec<ENode>> =
            FastHashMap::with_capacity_and_hasher(eg.num_classes(), Default::default());
        let mut by_root_op: FastHashMap<RootFilter, Vec<EClassId>> = FastHashMap::default();
        let mut dedup: FastHashSet<ENode> = FastHashSet::default();
        let mut ops_seen: FastHashSet<RootFilter> = FastHashSet::default();

        for (raw_idx, data) in classes.iter().enumerate() {
            let raw_u32 = u32::try_from(raw_idx).unwrap_or(u32::MAX);
            if uf.find_immutable(raw_u32) != raw_u32 {
                continue;
            }
            let root = EClassId(raw_u32);
            live_roots.push(root);
            dedup.clear();
            ops_seen.clear();
            let mut nodes = Vec::with_capacity(data.nodes.len());
            for &nid in &data.nodes {
                let mut canon = raw_nodes[nid.0 as usize].clone();
                canon.canonicalize_with(|c| EClassId(uf.find_immutable(c.0)));
                if dedup.insert(canon.clone()) {
                    if let Some(rf) = RootFilter::from_node(&canon)
                        && ops_seen.insert(rf)
                    {
                        by_root_op.entry(rf).or_default().push(root);
                    }
                    nodes.push(canon);
                }
            }
            class_nodes.insert(root, nodes);
        }
        Self {
            live_roots,
            class_nodes,
            by_root_op,
        }
    }

    /// Returns all live canonical root classes in ascending [`EClassId`] order.
    #[must_use]
    pub fn live_roots(&self) -> &[EClassId] {
        &self.live_roots
    }

    /// Returns deduplicated canonical [`ENode`]s belonging to live class `root`.
    #[must_use]
    pub fn nodes_of(&self, root: EClassId) -> &[ENode] {
        self.class_nodes.get(&root).map_or(&[], Vec::as_slice)
    }

    fn candidates(&self, filter: RootFilter) -> &[EClassId] {
        match filter {
            RootFilter::Any => &self.live_roots,
            other => self.by_root_op.get(&other).map_or(&[], Vec::as_slice),
        }
    }
}

/// Runs compiled `program` over `eg`, returning deterministic [`EmatchHit`]s
/// bounded by `config`.
pub fn run_ematch(
    eg: &EGraph,
    program: &EmatchProgram,
    config: EmatchConfig,
) -> Result<Vec<EmatchHit>, EmatchError> {
    config.validate()?;
    let index = EGraphIndex::build(eg);
    run_ematch_indexed(&index, program, config)
}

/// Runs compiled `program` against a pre-built [`EGraphIndex`] strictly
/// iteratively via an explicit stack VM.
pub fn run_ematch_indexed(
    index: &EGraphIndex,
    program: &EmatchProgram,
    config: EmatchConfig,
) -> Result<Vec<EmatchHit>, EmatchError> {
    Ok(run_ematch_indexed_tracked(index, program, config)?.0)
}

/// Runs compiled `program` against a pre-built [`EGraphIndex`], returning
/// `(hits, vm_step_limited)` so schedulers never falsely claim saturation when
/// matching was truncated by `max_vm_steps`.
pub(crate) fn run_ematch_indexed_tracked(
    index: &EGraphIndex,
    program: &EmatchProgram,
    config: EmatchConfig,
) -> Result<(Vec<EmatchHit>, bool), EmatchError> {
    config.validate()?;
    let mut hits = Vec::new();
    let mut seen_hits: FastHashSet<EmatchHit> = FastHashSet::default();
    let mut stack: Vec<(usize, Vec<EClassId>)> = Vec::new();
    let mut steps = 0usize;
    let mut step_limited = false;

    for &root in index.candidates(program.root_filter) {
        if hits.len() >= config.max_matches_per_rule {
            break;
        }
        if steps >= config.max_vm_steps {
            step_limited = true;
            break;
        }
        let regs = vec![EClassId(0); program.num_regs];
        stack.push((0, regs));
        while let Some((pc, regs)) = stack.pop() {
            if hits.len() >= config.max_matches_per_rule {
                stack.clear();
                break;
            }
            if steps >= config.max_vm_steps {
                step_limited = true;
                stack.clear();
                break;
            }
            if pc >= program.instructions.len() {
                let subst = program.var_regs.iter().map(|&r| regs[r as usize]).collect();
                let hit = EmatchHit { root, subst };
                if seen_hits.insert(hit.clone()) {
                    hits.push(hit);
                }
                continue;
            }
            steps += 1;
            step_vm(
                index,
                root,
                &program.instructions[pc],
                pc,
                &regs,
                &mut stack,
            );
        }
    }
    Ok((hits, step_limited))
}

fn step_vm(
    index: &EGraphIndex,
    root: EClassId,
    inst: &EmatchInst,
    pc: usize,
    regs: &[EClassId],
    stack: &mut Vec<(usize, Vec<EClassId>)>,
) {
    let next_pc = pc + 1;
    match inst {
        EmatchInst::BindRoot => {
            let mut next = regs.to_vec();
            next[0] = root;
            stack.push((next_pc, next));
        }
        EmatchInst::CheckEq { reg_a, reg_b } => {
            if regs[*reg_a as usize] == regs[*reg_b as usize] {
                stack.push((next_pc, regs.to_vec()));
            }
        }
        EmatchInst::MatchConst { reg, expected } => {
            if index
                .nodes_of(regs[*reg as usize])
                .iter()
                .any(|n| expected.matches_node(n))
            {
                stack.push((next_pc, regs.to_vec()));
            }
        }
        EmatchInst::MatchUnary { reg, op, child_reg } => {
            for node in index.nodes_of(regs[*reg as usize]).iter().rev() {
                if let ENode::Unary(nop, a) = node
                    && nop == op
                {
                    let mut next = regs.to_vec();
                    next[*child_reg as usize] = *a;
                    stack.push((next_pc, next));
                }
            }
        }
        EmatchInst::MatchBinary {
            reg,
            op,
            lhs_reg,
            rhs_reg,
        } => {
            for node in index.nodes_of(regs[*reg as usize]).iter().rev() {
                if let ENode::Binary(nop, a, b) = node
                    && nop == op
                {
                    let mut next = regs.to_vec();
                    next[*lhs_reg as usize] = *a;
                    next[*rhs_reg as usize] = *b;
                    stack.push((next_pc, next));
                }
            }
        }
        EmatchInst::MatchCtSelect {
            reg,
            cond_reg,
            then_reg,
            else_reg,
        } => step_ct_select(
            index,
            [*reg, *cond_reg, *then_reg, *else_reg],
            next_pc,
            regs,
            stack,
        ),
        EmatchInst::MatchOp { reg, tag, arg_regs } => {
            step_op(index, *reg, *tag, arg_regs, next_pc, regs, stack);
        }
        EmatchInst::MatchAc { reg, op, elem_regs } => {
            step_ac(index, *reg, *op, elem_regs, next_pc, regs, stack);
        }
    }
}

fn step_ct_select(
    index: &EGraphIndex,
    [reg, cond_reg, then_reg, else_reg]: [u32; 4],
    next_pc: usize,
    regs: &[EClassId],
    stack: &mut Vec<(usize, Vec<EClassId>)>,
) {
    for node in index.nodes_of(regs[reg as usize]).iter().rev() {
        if let ENode::CtSelect {
            cond,
            then_val,
            else_val,
        } = node
        {
            let mut next = regs.to_vec();
            next[cond_reg as usize] = *cond;
            next[then_reg as usize] = *then_val;
            next[else_reg as usize] = *else_val;
            stack.push((next_pc, next));
        }
    }
}

fn step_op(
    index: &EGraphIndex,
    reg: u32,
    tag: u32,
    arg_regs: &[u32],
    next_pc: usize,
    regs: &[EClassId],
    stack: &mut Vec<(usize, Vec<EClassId>)>,
) {
    for node in index.nodes_of(regs[reg as usize]).iter().rev() {
        if let ENode::Op { tag: ntag, args } = node
            && *ntag == tag
            && args.len() == arg_regs.len()
        {
            let mut next = regs.to_vec();
            for (&dst, &val) in arg_regs.iter().zip(args.iter()) {
                next[dst as usize] = val;
            }
            stack.push((next_pc, next));
        }
    }
}

fn step_ac(
    index: &EGraphIndex,
    reg: u32,
    op: EAcOp,
    elem_regs: &[u32],
    next_pc: usize,
    regs: &[EClassId],
    stack: &mut Vec<(usize, Vec<EClassId>)>,
) {
    for node in index.nodes_of(regs[reg as usize]).iter().rev() {
        if let ENode::AcMulti(nop, args) = node
            && *nop == op
            && args.len() == elem_regs.len()
        {
            push_ac_assignments(args, elem_regs, next_pc, regs, stack);
        }
    }
}

fn push_ac_assignments(
    args: &[EClassId],
    elem_regs: &[u32],
    next_pc: usize,
    regs: &[EClassId],
    stack: &mut Vec<(usize, Vec<EClassId>)>,
) {
    let k = args.len();
    if k == 0 || k > MAX_AC_PERM_ARITY {
        let mut next = regs.to_vec();
        for (&dst, &val) in elem_regs.iter().zip(args.iter()) {
            next[dst as usize] = val;
        }
        stack.push((next_pc, next));
        return;
    }
    let mut work: Vec<(usize, u8, Vec<EClassId>)> = vec![(0, 0u8, regs.to_vec())];
    let mut emitted = Vec::new();
    while let Some((slot, used_mask, cur_regs)) = work.pop() {
        if slot == k {
            emitted.push(cur_regs);
            continue;
        }
        let mut last_val: Option<EClassId> = None;
        for (i, &val) in args.iter().enumerate() {
            let bit = 1u8 << i;
            if (used_mask & bit) != 0 || last_val == Some(val) {
                continue;
            }
            last_val = Some(val);
            let mut next = cur_regs.clone();
            next[elem_regs[slot] as usize] = val;
            work.push((slot + 1, used_mask | bit, next));
        }
    }
    for assigned in emitted.into_iter().rev() {
        stack.push((next_pc, assigned));
    }
}
