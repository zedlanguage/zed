//! Metered, memoized direct-call constant folding and purity analysis for
//! [`crate::ResidualZir`].

use std::collections::VecDeque;

use zed_ds::Id;
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, RegionId, ValueId, ZirModule, ZirType,
};

use crate::eval_cache::hash_const_val;
use crate::eval_ops::{const_val_mem_bytes, eval_zir_prim_const};
pub(crate) use crate::residual_nodes::ResidualBudget;
use crate::residual_topo::{ModuleTopoDeps, push_child_regions, topo_order_region_nodes_with_deps};

/// Module-wide memoization cache for pure direct ZIR call folding and
/// per-region topological node orders (`O(V + E)` via precomputed capture deps).
pub(crate) struct FoldCache {
    calls: FastHashMap<(FuncId, Digest), ConstVal>,
    region_topo: FastHashMap<RegionId, Vec<NodeId>>,
    topo_deps: ModuleTopoDeps,
}

impl FoldCache {
    pub(crate) fn new(module: &ZirModule) -> Self {
        Self {
            calls: FastHashMap::default(),
            region_topo: FastHashMap::default(),
            topo_deps: ModuleTopoDeps::build(module),
        }
    }

    pub(crate) fn ensure_topo(&mut self, module: &ZirModule, rid: RegionId) {
        if !self.region_topo.contains_key(&rid) {
            let ordered = topo_order_region_nodes_with_deps(module, rid, &self.topo_deps);
            self.region_topo.insert(rid, ordered);
        }
    }

    pub(crate) fn topo_vec(&mut self, module: &ZirModule, rid: RegionId) -> Vec<NodeId> {
        self.ensure_topo(module, rid);
        self.region_topo.get(&rid).cloned().unwrap_or_default()
    }

    fn node_at(&self, rid: RegionId, idx: usize) -> Option<NodeId> {
        self.region_topo.get(&rid).and_then(|v| v.get(idx).copied())
    }
}

/// Computes transitive ZIR function foldability in `O(V + E)`: a function is
/// excluded when it (or any direct callee) performs a `PortCall`, makes an
/// indirect closure `Apply`, belongs to `extra_impure` (e.g. `@fuel(n)`), or
/// can produce `#stackOverflow` / `#fuelExhausted` (runtime-budget dependent).
pub(crate) fn compute_pure_funcs(
    module: &ZirModule,
    interner: &Interner,
    extra_impure: &[FuncId],
) -> Vec<bool> {
    let n = module.funcs.len();
    let mut is_pure = vec![true; n];
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut impure_q: VecDeque<usize> = VecDeque::new();

    for &fid in extra_impure {
        mark_impure(fid.index(), &mut is_pure, &mut impure_q);
    }
    for &fid in &module.cryptosafe_funcs {
        mark_impure(fid.index(), &mut is_pure, &mut impure_q);
    }
    for imp in &module.foreign_imports {
        mark_impure(imp.func.index(), &mut is_pure, &mut impure_q);
    }
    for tag in &module.linalg_tags {
        mark_impure(tag.func.index(), &mut is_pure, &mut impure_q);
    }
    for site in &module.ad_sites {
        if !site.lowered {
            mark_impure(site.func.index(), &mut is_pure, &mut impure_q);
        }
    }

    for (fid, func) in module.funcs.iter_enumerated() {
        let fidx = fid.index();
        if func_may_exhaust_runtime_budget(module, func.body, interner) {
            mark_impure(fidx, &mut is_pure, &mut impure_q);
        }
        scan_func_purity_edges(
            module,
            fidx,
            func.body,
            &mut is_pure,
            &mut callers,
            &mut impure_q,
        );
    }

    while let Some(u) = impure_q.pop_front() {
        for &caller in &callers[u] {
            mark_impure(caller, &mut is_pure, &mut impure_q);
        }
    }
    is_pure
}

fn mark_impure(fidx: usize, is_pure: &mut [bool], impure_q: &mut VecDeque<usize>) {
    if is_pure.get(fidx) == Some(&true) {
        is_pure[fidx] = false;
        impure_q.push_back(fidx);
    }
}

fn func_may_exhaust_runtime_budget(
    module: &ZirModule,
    body: RegionId,
    interner: &Interner,
) -> bool {
    module.regions.get(body).is_some_and(|reg| {
        reg.results.iter().any(|&vid| {
            module.edge_fact(vid).is_some_and(|f| {
                zir_type_contains_atom(&f.ty, interner, "stackOverflow")
                    || zir_type_contains_atom(&f.ty, interner, "fuelExhausted")
            })
        })
    })
}

fn zir_type_contains_atom(root: &ZirType, interner: &Interner, atom_name: &str) -> bool {
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Atom(Some(sym)) if interner.resolve(*sym) == Some(atom_name) => return true,
            ZirType::Union(items) | ZirType::Tuple(items) => stack.extend(items.iter()),
            ZirType::Record(fields) => {
                for (_, t) in fields {
                    stack.push(t);
                }
            }
            _ => {}
        }
    }
    false
}

fn scan_func_purity_edges(
    module: &ZirModule,
    fidx: usize,
    body: RegionId,
    is_pure: &mut [bool],
    callers: &mut [Vec<usize>],
    impure_q: &mut VecDeque<usize>,
) {
    let n = is_pure.len();
    let mut rstack = vec![body];
    while let Some(rid) = rstack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::PortCall { .. }
                | NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                } => mark_impure(fidx, is_pure, impure_q),
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } if callee.index() < n => callers[callee.index()].push(fidx),
                kind => push_child_regions(module, kind, &mut rstack),
            }
        }
    }
}

fn call_memo_key(fid: FuncId, args: &[&ConstVal], interner: &Interner) -> (FuncId, Digest) {
    let mut h = Hasher::new(Domain::Value);
    h.write_tag(0x46);
    h.write_u32(fid.0);
    h.write_u64(args.len() as u64);
    for arg in args {
        hash_const_val(&mut h, arg, Some(interner));
    }
    (fid, h.finish())
}

struct EvalFrame {
    region: RegionId,
    cursor: usize,
    locals: FastHashMap<ValueId, ConstVal>,
    frame_bytes: usize,
    target_out: Option<ValueId>,
    memo_key: Option<(FuncId, Digest)>,
}

impl EvalFrame {
    fn insert_local(
        &mut self,
        vid: ValueId,
        val: ConstVal,
        budget: &mut ResidualBudget,
    ) -> Option<()> {
        let new_bytes = const_val_mem_bytes(&val);
        if !budget.charge_bytes(new_bytes) {
            return None;
        }
        let _ = self.locals.insert(vid, val);
        self.frame_bytes = self.frame_bytes.saturating_add(new_bytes);
        Some(())
    }

    fn insert_local_ref(
        &mut self,
        vid: ValueId,
        val: &ConstVal,
        budget: &mut ResidualBudget,
    ) -> Option<()> {
        budget
            .can_fit_val(val)
            .then(|| self.insert_local(vid, val.clone(), budget))
            .flatten()
    }
}

struct FoldCtx<'a> {
    module: &'a ZirModule,
    settled_fn_consts: &'a FastHashMap<FuncId, ConstVal>,
    func_is_pure: &'a [bool],
    interner: &'a Interner,
    cache: &'a mut FoldCache,
    budget: &'a mut ResidualBudget,
}

/// Iteratively folds a pure direct ZIR function call whose arguments are all
/// known compile-time constants, strictly respecting `budget` (`work_limit` and
/// `mem_limit_bytes`) and memoizing completed `(FuncId, args)` calls in `cache`.
#[expect(
    clippy::too_many_arguments,
    reason = "direct pure-call folding threads module, target, args, const maps, purity, interner, cache, and budget"
)]
pub(crate) fn fold_direct_pure_call<'a>(
    module: &ZirModule,
    fid: FuncId,
    arg_vals: &[ValueId],
    lookup_outer: impl Fn(ValueId) -> Option<&'a ConstVal>,
    settled_fn_consts: &FastHashMap<FuncId, ConstVal>,
    func_is_pure: &[bool],
    interner: &Interner,
    cache: &mut FoldCache,
    budget: &mut ResidualBudget,
) -> Option<ConstVal> {
    if !func_is_pure.get(fid.index()).copied().unwrap_or(false) {
        return None;
    }
    let init_args: Vec<&'a ConstVal> = arg_vals
        .iter()
        .map(|&v| lookup_outer(v))
        .collect::<Option<Vec<_>>>()?;
    let key = call_memo_key(fid, &init_args, interner);
    if let Some(cached) = cache.calls.get(&key) {
        return (budget.tick() && budget.can_fit_val(cached)).then(|| cached.clone());
    }
    let mut ctx = FoldCtx {
        module,
        settled_fn_consts,
        func_is_pure,
        interner,
        cache,
        budget,
    };
    let root_frame = make_call_frame(&mut ctx, fid, &init_args, None, Some(key))?;
    let mut stack = vec![root_frame];
    let result = run_fold_frames(&mut ctx, &mut stack);
    for frame in stack {
        ctx.budget.release_bytes(frame.frame_bytes);
    }
    result
}

fn run_fold_frames(ctx: &mut FoldCtx<'_>, stack: &mut Vec<EvalFrame>) -> Option<ConstVal> {
    while let Some(frame) = stack.last_mut() {
        let cur_region = frame.region;
        if let Some(nid) = ctx.cache.node_at(cur_region, frame.cursor) {
            frame.cursor += 1;
            if !ctx.budget.tick() || !step_fold_node(ctx, cur_region, nid, stack) {
                return None;
            }
            continue;
        }
        let mut done = stack.pop()?;
        let res_vid = ctx
            .module
            .regions
            .get(done.region)
            .filter(|r| r.results.len() == 1)
            .map(|r| r.results[0]);
        let local_val = res_vid.and_then(|vid| done.locals.remove(&vid));
        ctx.budget.release_bytes(done.frame_bytes);
        let res_val = match local_val {
            Some(v) => v,
            None => res_vid.and_then(|vid| {
                lookup_in_stack(stack, vid)
                    .filter(|v| ctx.budget.can_fit_val(v))
                    .cloned()
            })?,
        };
        if let Some(key) = done.memo_key
            && ctx.budget.charge_val(&res_val)
        {
            ctx.cache.calls.insert(key, res_val.clone());
        }
        if let Some(target_out) = done.target_out {
            if !insert_top_local(stack, &[target_out], res_val, ctx.budget) {
                return None;
            }
        } else {
            return Some(res_val);
        }
    }
    None
}

fn step_fold_node(
    ctx: &mut FoldCtx<'_>,
    cur_region: RegionId,
    nid: NodeId,
    stack: &mut Vec<EvalFrame>,
) -> bool {
    let Some(node) = ctx.module.nodes.get(nid) else {
        return false;
    };
    let ins = ctx.module.node_inputs(nid).unwrap_or(&[]);
    let outs = ctx.module.node_outputs(nid).unwrap_or(&[]);
    match node.kind {
        NodeKind::Return => true,
        NodeKind::Const(cid) => ctx
            .module
            .const_val(cid)
            .is_some_and(|val_ref| insert_top_local_ref(stack, outs, val_ref, ctx.budget)),
        NodeKind::LoadParam { index } => {
            let val = ctx
                .module
                .regions
                .get(cur_region)
                .and_then(|r| r.params.get(index as usize).copied())
                .and_then(|pvid| lookup_in_stack(stack, pvid))
                .filter(|v| ctx.budget.can_fit_val(v))
                .cloned();
            val.is_some_and(|v| insert_top_local(stack, outs, v, ctx.budget))
        }
        NodeKind::Prim(op) => {
            let max_bits = ctx.budget.max_pow_bits();
            eval_zir_prim_const(op, ins, |v| lookup_in_stack(stack, v), max_bits)
                .is_some_and(|val| insert_top_local(stack, outs, val, ctx.budget))
        }
        NodeKind::Gamma { branches } => step_fold_gamma(ctx, branches, ins, outs, stack),
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => step_fold_apply(ctx, callee, ins, outs, stack),
        _ => false,
    }
}

fn insert_top_local(
    stack: &mut [EvalFrame],
    outs: &[ValueId],
    val: ConstVal,
    budget: &mut ResidualBudget,
) -> bool {
    outs.first()
        .zip(stack.last_mut())
        .is_some_and(|(&out_vid, top)| top.insert_local(out_vid, val, budget).is_some())
}

fn insert_top_local_ref(
    stack: &mut [EvalFrame],
    outs: &[ValueId],
    val: &ConstVal,
    budget: &mut ResidualBudget,
) -> bool {
    outs.first()
        .zip(stack.last_mut())
        .is_some_and(|(&out_vid, top)| top.insert_local_ref(out_vid, val, budget).is_some())
}

fn lookup_stack_refs<'a>(stack: &'a [EvalFrame], ids: &[ValueId]) -> Option<Vec<&'a ConstVal>> {
    ids.iter().map(|&v| lookup_in_stack(stack, v)).collect()
}

fn step_fold_gamma(
    ctx: &mut FoldCtx<'_>,
    branches: zed_zir::IdSpan,
    ins: &[ValueId],
    outs: &[ValueId],
    stack: &mut Vec<EvalFrame>,
) -> bool {
    let Some(ConstVal::Bool(b_cond)) = ins.first().and_then(|&v| lookup_in_stack(stack, v)) else {
        return false;
    };
    let Some(taken) = ctx
        .module
        .gamma_branches(branches)
        .filter(|b| b.len() == 2 && outs.len() == 1)
        .map(|b| b[usize::from(*b_cond)])
    else {
        return false;
    };
    let Some(fwd_refs) = lookup_stack_refs(stack, &ins[1..]) else {
        return false;
    };
    let Some(sub) = make_region_frame(ctx, taken, &fwd_refs, Some(outs[0]), None) else {
        return false;
    };
    stack.push(sub);
    true
}

fn step_fold_apply(
    ctx: &mut FoldCtx<'_>,
    callee: FuncId,
    ins: &[ValueId],
    outs: &[ValueId],
    stack: &mut Vec<EvalFrame>,
) -> bool {
    if outs.len() != 1
        || !ctx
            .func_is_pure
            .get(callee.index())
            .copied()
            .unwrap_or(false)
    {
        return false;
    }
    if ins.is_empty()
        && let Some(cval_ref) = ctx.settled_fn_consts.get(&callee)
    {
        return insert_top_local_ref(stack, outs, cval_ref, ctx.budget);
    }
    let Some(call_refs) = lookup_stack_refs(stack, ins) else {
        return false;
    };
    let key = call_memo_key(callee, &call_refs, ctx.interner);
    if let Some(cached_ref) = ctx.cache.calls.get(&key) {
        return insert_top_local_ref(stack, outs, cached_ref, ctx.budget);
    }
    let Some(sub) = make_call_frame(ctx, callee, &call_refs, Some(outs[0]), Some(key)) else {
        return false;
    };
    stack.push(sub);
    true
}

fn make_call_frame(
    ctx: &mut FoldCtx<'_>,
    fid: FuncId,
    args: &[&ConstVal],
    target_out: Option<ValueId>,
    memo_key: Option<(FuncId, Digest)>,
) -> Option<EvalFrame> {
    let body = ctx.module.funcs.get(fid)?.body;
    make_region_frame(ctx, body, args, target_out, memo_key)
}

fn make_region_frame(
    ctx: &mut FoldCtx<'_>,
    rid: RegionId,
    param_vals: &[&ConstVal],
    target_out: Option<ValueId>,
    memo_key: Option<(FuncId, Digest)>,
) -> Option<EvalFrame> {
    let reg = ctx.module.regions.get(rid)?;
    if reg.params.len() != param_vals.len() {
        return None;
    }
    ctx.cache.ensure_topo(ctx.module, rid);
    let mut frame = EvalFrame {
        region: rid,
        cursor: 0,
        locals: FastHashMap::default(),
        frame_bytes: 0,
        target_out,
        memo_key,
    };
    for (&pvid, &val) in reg.params.iter().zip(param_vals.iter()) {
        if frame.insert_local_ref(pvid, val, ctx.budget).is_none() {
            ctx.budget.release_bytes(frame.frame_bytes);
            return None;
        }
    }
    Some(frame)
}

fn lookup_in_stack(stack: &[EvalFrame], vid: ValueId) -> Option<&ConstVal> {
    stack.iter().rev().find_map(|f| f.locals.get(&vid))
}
