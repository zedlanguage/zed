//! Iterative DAG-memoized capture-avoiding de Bruijn shifting and substitution
//! over [`TypeArena`] (`zero native recursion`, `#![forbid(unsafe_code)]`).

use zed_domains::IntDomain;
use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::error::TypeRefusal;
use crate::mu::{drain_pending_mu_unfoldings, has_free_mu_var};

/// Action performed on outer free de Bruijn variables during [`rewrite_mu_vars`].
#[derive(Clone, Copy)]
pub(crate) enum VarRewrite<'a> {
    Shift { delta: i32, cutoff: u32 },
    Unfold { target: u32, replacement: TypeId },
    RemapSingle { from: u32, to: u32 },
    RemapMap(&'a FastHashMap<u32, u32>),
    Remap(&'a [u32]),
    SubstSlice(&'a [Option<TypeId>]),
}

impl VarRewrite<'_> {
    fn skip_free_depth(&self, depth: u32) -> u32 {
        match *self {
            Self::Shift { cutoff, .. } => depth.saturating_add(cutoff),
            Self::Unfold { target, .. } => depth.saturating_add(target),
            Self::RemapSingle { .. } | Self::RemapMap(_) | Self::Remap(_) | Self::SubstSlice(_) => {
                depth
            }
        }
    }
}

type RwKey = (TypeId, u32);

enum RwStep {
    Enter(TypeId, u32),
    Core(CoreStep),
    Container(ContainerStep),
}

enum CoreStep {
    AtomPayload(RwKey, SymId),
    Tuple(RwKey, usize),
    Record(RwKey, Vec<SymId>, bool),
    Fn(RwKey, usize),
    Union(RwKey, usize),
    Inter(RwKey, usize),
    Neg(RwKey),
    Diff(RwKey),
}

enum ContainerStep {
    Array(RwKey, Option<IntDomain>),
    Set(RwKey),
    Morphism(RwKey, bool),
    BiMap(RwKey, bool),
    Range(RwKey, bool),
    Mu(RwKey, Option<SymId>),
}

struct RewriteCtx<'a, 'b> {
    arena: &'a mut TypeArena,
    op: VarRewrite<'b>,
    pending_unfold: &'a mut Vec<TypeId>,
    memo: FastHashMap<(TypeId, u32), TypeId>,
    work: Vec<RwStep>,
    vals: Vec<TypeId>,
}

/// Iterative DAG-memoized capture-avoiding de Bruijn variable rewriter.
pub(crate) fn rewrite_mu_vars(
    arena: &mut TypeArena,
    root: TypeId,
    op: VarRewrite<'_>,
    pending_unfold: &mut Vec<TypeId>,
) -> Result<TypeId, TypeRefusal> {
    if arena.mu_free_depth(root) <= op.skip_free_depth(0) {
        return Ok(root);
    }
    let mut ctx = RewriteCtx {
        arena,
        op,
        pending_unfold,
        memo: FastHashMap::default(),
        work: vec![RwStep::Enter(root, 0)],
        vals: Vec::new(),
    };
    while let Some(step) = ctx.work.pop() {
        match step {
            RwStep::Enter(id, depth) => enter_node(&mut ctx, id, depth)?,
            RwStep::Core(core) => {
                let (key, out) = finish_core(&mut ctx, core);
                commit_step(&mut ctx, key, out)?;
            }
            RwStep::Container(cont) => {
                let (key, out) = finish_container(&mut ctx, cont)?;
                commit_step(&mut ctx, key, out)?;
            }
        }
    }
    Ok(ctx.vals.pop().unwrap_or(root))
}

fn commit_step(
    ctx: &mut RewriteCtx<'_, '_>,
    key: (TypeId, u32),
    out: TypeId,
) -> Result<(), TypeRefusal> {
    ctx.arena.check_capacity()?;
    ctx.memo.insert(key, out);
    ctx.vals.push(out);
    Ok(())
}

fn enter_node(ctx: &mut RewriteCtx<'_, '_>, id: TypeId, depth: u32) -> Result<(), TypeRefusal> {
    if ctx.arena.mu_free_depth(id) <= ctx.op.skip_free_depth(depth) {
        ctx.vals.push(id);
        return Ok(());
    }
    let key = (id, depth);
    if let Some(&cached) = ctx.memo.get(&key) {
        ctx.vals.push(cached);
        return Ok(());
    }
    let Some(node) = ctx.arena.get(id).cloned() else {
        ctx.vals.push(id);
        return Ok(());
    };
    match node {
        TypeNode::MuVar(idx) => {
            let out = rewrite_var_leaf(ctx.arena, idx, depth, ctx.op, ctx.pending_unfold)?;
            commit_step(ctx, key, out)?;
        }
        TypeNode::Mu { name, body } => {
            ctx.work
                .push(RwStep::Container(ContainerStep::Mu(key, name)));
            ctx.work.push(RwStep::Enter(body, depth.saturating_add(1)));
        }
        TypeNode::AtomPayload { tag, payload } => {
            ctx.work.push(RwStep::Core(CoreStep::AtomPayload(key, tag)));
            ctx.work.push(RwStep::Enter(payload, depth));
        }
        TypeNode::Tuple(items) => {
            ctx.work
                .push(RwStep::Core(CoreStep::Tuple(key, items.len())));
            for &c in items.iter().rev() {
                ctx.work.push(RwStep::Enter(c, depth));
            }
        }
        TypeNode::Record(rec) => {
            let names: Vec<SymId> = rec.fields.iter().map(|f| f.name).collect();
            ctx.work
                .push(RwStep::Core(CoreStep::Record(key, names, rec.open)));
            for f in rec.fields.iter().rev() {
                ctx.work.push(RwStep::Enter(f.ty, depth));
            }
        }
        TypeNode::Fn { params, ret } => {
            ctx.work.push(RwStep::Core(CoreStep::Fn(key, params.len())));
            ctx.work.push(RwStep::Enter(ret, depth));
            for &p in params.iter().rev() {
                ctx.work.push(RwStep::Enter(p, depth));
            }
        }
        other => enter_container_or_bool(ctx, key, depth, other),
    }
    Ok(())
}

fn enter_container_or_bool(ctx: &mut RewriteCtx<'_, '_>, key: RwKey, depth: u32, node: TypeNode) {
    match node {
        TypeNode::Array { elem, len } => {
            ctx.work
                .push(RwStep::Container(ContainerStep::Array(key, len)));
            ctx.work.push(RwStep::Enter(elem, depth));
        }
        TypeNode::Set(elem) => {
            ctx.work.push(RwStep::Container(ContainerStep::Set(key)));
            ctx.work.push(RwStep::Enter(elem, depth));
        }
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite,
        } => {
            ctx.work
                .push(RwStep::Container(ContainerStep::Morphism(key, finite)));
            ctx.work.push(RwStep::Enter(val, depth));
            ctx.work.push(RwStep::Enter(permission, depth));
            ctx.work.push(RwStep::Enter(guarantee, depth));
        }
        TypeNode::BiMap {
            key: bk,
            val,
            total,
        } => {
            ctx.work
                .push(RwStep::Container(ContainerStep::BiMap(key, total)));
            ctx.work.push(RwStep::Enter(val, depth));
            ctx.work.push(RwStep::Enter(bk, depth));
        }
        TypeNode::Range { elem, finite } => {
            ctx.work
                .push(RwStep::Container(ContainerStep::Range(key, finite)));
            ctx.work.push(RwStep::Enter(elem, depth));
        }
        TypeNode::Union(items) => {
            ctx.work
                .push(RwStep::Core(CoreStep::Union(key, items.len())));
            for &c in items.iter().rev() {
                ctx.work.push(RwStep::Enter(c, depth));
            }
        }
        TypeNode::Inter(items) => {
            ctx.work
                .push(RwStep::Core(CoreStep::Inter(key, items.len())));
            for &c in items.iter().rev() {
                ctx.work.push(RwStep::Enter(c, depth));
            }
        }
        TypeNode::Neg(inner) => {
            ctx.work.push(RwStep::Core(CoreStep::Neg(key)));
            ctx.work.push(RwStep::Enter(inner, depth));
        }
        TypeNode::Diff(lhs, rhs) => {
            ctx.work.push(RwStep::Core(CoreStep::Diff(key)));
            ctx.work.push(RwStep::Enter(rhs, depth));
            ctx.work.push(RwStep::Enter(lhs, depth));
        }
        _ => {}
    }
}

fn intern_rewritten(
    arena: &mut TypeArena,
    node: TypeNode,
    pending_unfold: &mut Vec<TypeId>,
) -> TypeId {
    arena
        .try_intern_raw_node(node, pending_unfold)
        .unwrap_or(arena.never)
}

/// Rewrites a free `MuVar(idx)` leaf.
///
/// Precondition guaranteed by `enter_node`'s `mu_free_depth(id) > op.skip_free_depth(depth)` check:
/// `idx >= depth`, `Shift` satisfies `idx - depth >= cutoff`, and `Unfold` satisfies
/// `idx - depth >= target`.
fn rewrite_var_leaf(
    arena: &mut TypeArena,
    idx: u32,
    depth: u32,
    op: VarRewrite<'_>,
    pending_unfold: &mut Vec<TypeId>,
) -> Result<TypeId, TypeRefusal> {
    let outer = idx - depth;
    let out = match op {
        VarRewrite::Shift { delta, .. } => {
            let shifted = i64::from(idx) + i64::from(delta);
            let next = u32::try_from(shifted.max(0)).unwrap_or(u32::MAX);
            intern_rewritten(arena, TypeNode::MuVar(next), pending_unfold)
        }
        VarRewrite::Unfold {
            target,
            replacement,
        } => {
            if outer == target {
                shift_if_open(arena, replacement, depth, pending_unfold)?
            } else {
                intern_rewritten(arena, TypeNode::MuVar(idx - 1), pending_unfold)
            }
        }
        VarRewrite::RemapSingle { from, to } => {
            let mapped = if outer == from { to } else { outer };
            intern_rewritten(
                arena,
                TypeNode::MuVar(mapped.saturating_add(depth)),
                pending_unfold,
            )
        }
        VarRewrite::RemapMap(map) => {
            let mapped = map.get(&outer).copied().unwrap_or(outer);
            intern_rewritten(
                arena,
                TypeNode::MuVar(mapped.saturating_add(depth)),
                pending_unfold,
            )
        }
        VarRewrite::Remap(table) => {
            let mapped = table.get(outer as usize).copied().unwrap_or(outer);
            intern_rewritten(
                arena,
                TypeNode::MuVar(mapped.saturating_add(depth)),
                pending_unfold,
            )
        }
        VarRewrite::SubstSlice(repls) => match repls.get(outer as usize).copied().flatten() {
            Some(rep) => shift_if_open(arena, rep, depth, pending_unfold)?,
            None => intern_rewritten(arena, TypeNode::MuVar(idx), pending_unfold),
        },
    };
    Ok(out)
}

fn shift_if_open(
    arena: &mut TypeArena,
    rep: TypeId,
    depth: u32,
    pending_unfold: &mut Vec<TypeId>,
) -> Result<TypeId, TypeRefusal> {
    if depth == 0 || arena.mu_free_depth(rep) == 0 {
        return Ok(rep);
    }
    let delta = i32::try_from(depth).unwrap_or(i32::MAX);
    rewrite_mu_vars(
        arena,
        rep,
        VarRewrite::Shift { delta, cutoff: 0 },
        pending_unfold,
    )
}

fn finish_core(ctx: &mut RewriteCtx<'_, '_>, step: CoreStep) -> (RwKey, TypeId) {
    match step {
        CoreStep::AtomPayload(key, tag) => {
            let payload = ctx.vals.pop().unwrap_or(ctx.arena.never);
            (key, ctx.arena.atom_payload(tag, payload))
        }
        CoreStep::Tuple(key, len) => {
            let start = ctx.vals.len().saturating_sub(len);
            let elems: Vec<TypeId> = ctx.vals.drain(start..).collect();
            (key, ctx.arena.tuple(elems))
        }
        CoreStep::Record(key, names, open) => {
            let start = ctx.vals.len().saturating_sub(names.len());
            let tys: Vec<TypeId> = ctx.vals.drain(start..).collect();
            let pairs = names.into_iter().zip(tys);
            let rec = if open {
                ctx.arena.record(pairs)
            } else {
                ctx.arena.closed_record(pairs)
            };
            (key, rec)
        }
        CoreStep::Fn(key, params) => {
            let ret = ctx.vals.pop().unwrap_or(ctx.arena.never);
            let start = ctx.vals.len().saturating_sub(params);
            let ps: Box<[TypeId]> = ctx.vals.drain(start..).collect();
            let node = TypeNode::Fn { params: ps, ret };
            (key, intern_rewritten(ctx.arena, node, ctx.pending_unfold))
        }
        CoreStep::Union(key, len) => {
            let start = ctx.vals.len().saturating_sub(len);
            let items: Vec<TypeId> = ctx.vals.drain(start..).collect();
            (key, ctx.arena.union(items))
        }
        CoreStep::Inter(key, len) => {
            let start = ctx.vals.len().saturating_sub(len);
            let items: Vec<TypeId> = ctx.vals.drain(start..).collect();
            (key, ctx.arena.inter(items))
        }
        CoreStep::Neg(key) => {
            let inner = ctx.vals.pop().unwrap_or(ctx.arena.never);
            (key, ctx.arena.neg(inner))
        }
        CoreStep::Diff(key) => {
            let rhs = ctx.vals.pop().unwrap_or(ctx.arena.never);
            let lhs = ctx.vals.pop().unwrap_or(ctx.arena.never);
            (key, ctx.arena.diff(lhs, rhs))
        }
    }
}

fn finish_container(
    ctx: &mut RewriteCtx<'_, '_>,
    step: ContainerStep,
) -> Result<(RwKey, TypeId), TypeRefusal> {
    match step {
        ContainerStep::Array(key, len) => {
            let elem = ctx.vals.pop().unwrap_or(ctx.arena.never);
            let id = intern_rewritten(ctx.arena, TypeNode::Array { elem, len }, ctx.pending_unfold);
            Ok((key, id))
        }
        ContainerStep::Set(key) => {
            let elem = ctx.vals.pop().unwrap_or(ctx.arena.never);
            let id = intern_rewritten(ctx.arena, TypeNode::Set(elem), ctx.pending_unfold);
            Ok((key, id))
        }
        ContainerStep::Morphism(key, finite) => {
            let val = ctx.vals.pop().unwrap_or(ctx.arena.never);
            let permission = ctx.vals.pop().unwrap_or(ctx.arena.never);
            let guarantee = ctx.vals.pop().unwrap_or(ctx.arena.never);
            let node = TypeNode::Morphism {
                guarantee,
                permission,
                val,
                finite,
            };
            Ok((key, intern_rewritten(ctx.arena, node, ctx.pending_unfold)))
        }
        ContainerStep::BiMap(key, total) => {
            let val = ctx.vals.pop().unwrap_or(ctx.arena.never);
            let bk = ctx.vals.pop().unwrap_or(ctx.arena.never);
            let node = TypeNode::BiMap {
                key: bk,
                val,
                total,
            };
            Ok((key, intern_rewritten(ctx.arena, node, ctx.pending_unfold)))
        }
        ContainerStep::Range(key, finite) => {
            let elem = ctx.vals.pop().unwrap_or(ctx.arena.never);
            let id = intern_rewritten(
                ctx.arena,
                TypeNode::Range { elem, finite },
                ctx.pending_unfold,
            );
            Ok((key, id))
        }
        ContainerStep::Mu(key, name) => {
            let body = ctx.vals.pop().unwrap_or(ctx.arena.never);
            let id = if !has_free_mu_var(ctx.arena, body, 0) {
                rewrite_mu_vars(
                    ctx.arena,
                    body,
                    VarRewrite::Shift {
                        delta: -1,
                        cutoff: 1,
                    },
                    ctx.pending_unfold,
                )?
            } else {
                intern_rewritten(ctx.arena, TypeNode::Mu { name, body }, ctx.pending_unfold)
            };
            Ok((key, id))
        }
    }
}

/// Shifts free de Bruijn variables `>= cutoff` in `ty` by `delta`.
pub fn shift_mu_vars(
    arena: &mut TypeArena,
    ty: TypeId,
    delta: i32,
    cutoff: u32,
) -> Result<TypeId, TypeRefusal> {
    let mut pending = Vec::new();
    let res = rewrite_mu_vars(arena, ty, VarRewrite::Shift { delta, cutoff }, &mut pending)?;
    drain_pending_mu_unfoldings(arena, &mut pending)?;
    Ok(res)
}

/// Capture-avoidingly substitutes `MuVar(target)` inside `ty` with `replacement`,
/// shifting down outer free variables `> target` by 1.
pub fn substitute_mu_var(
    arena: &mut TypeArena,
    ty: TypeId,
    target: u32,
    replacement: TypeId,
) -> Result<TypeId, TypeRefusal> {
    let mut pending = Vec::new();
    let res = rewrite_mu_vars(
        arena,
        ty,
        VarRewrite::Unfold {
            target,
            replacement,
        },
        &mut pending,
    )?;
    drain_pending_mu_unfoldings(arena, &mut pending)?;
    Ok(res)
}
