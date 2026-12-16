//! Two-phase `@cryptosafe` secret-definition and context-sensitive transitive
//! callee propagation (`design/04-04 §7.1–§7.3`).
//!
//! 1. Propagates lexical binding secret masks across `bind_rhss` and intrinsic
//!    captured secrets of `Decl::Function` / `Decl::Method` bodies in `O(|AST| + V + E)`.
//! 2. Propagates `(arg_secret_mask & caller_cs_mask)` across live `@cryptosafe`
//!    call sites into reached callees' formal parameter definitions, `this`
//!    receivers, and body `cryptosafe_exprs` masks until fixpoint.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{CallArg, Decl, DeclId, Expr, ExprId, Stmt};

use super::super::DeadBranchTable;
use super::super::walk::{push_non_block_children, push_stmt_body_exprs};
use super::{CryptoCtx, CryptoFnInfo, CryptoScan, expr_secret_mask, push_crypto_expr_children};

#[derive(Clone, Copy)]
enum CalleeTarget {
    FnDef(DefId),
    Lambda(ExprId),
}

/// Closes `scan.secret_defs` across lexical bindings, intrinsic function captures,
/// and live `@cryptosafe` transitive callees.
pub(super) fn propagate_secret_defs(
    ctx: &CryptoCtx<'_>,
    dead: &DeadBranchTable,
    scan: &mut CryptoScan,
) {
    propagate_lexical_bindings(ctx, scan);
    propagate_intrinsic_fn_captures(ctx, scan);
    propagate_transitive_callees(ctx, dead, scan);
}

fn propagate_lexical_bindings(ctx: &CryptoCtx<'_>, scan: &mut CryptoScan) {
    let mut rhs_owners: FastHashMap<ExprId, Vec<DefId>> = FastHashMap::default();
    for &(def_id, rhs) in &scan.bind_rhss {
        rhs_owners.entry(rhs).or_default().push(def_id);
    }
    let (mut stack, mut visited) = (Vec::new(), FastHashSet::default());
    for i in 0..scan.bind_rhss.len() {
        let (def_id, rhs) = scan.bind_rhss[i];
        if let Some(owners) = rhs_owners.get(&rhs)
            && owners[0] != def_id
        {
            scan.def_rev_deps.entry(owners[0]).or_default().push(def_id);
            continue;
        }
        stack.clear();
        stack.push(rhs);
        while let Some(eid) = stack.pop() {
            if eid != rhs
                && let Some(inners) = rhs_owners.get(&eid)
            {
                for &inner in inners {
                    scan.def_rev_deps.entry(inner).or_default().push(def_id);
                }
                continue;
            }
            if !visited.insert(eid) {
                continue;
            }
            if let Some(&dm) = scan.direct_secret_exprs.get(&eid) {
                or_secret_def_raw(&mut scan.secret_defs, def_id, dm);
            }
            if let Some(Resolution::Single(used)) = ctx.resolved.expr_resolution(eid)
                && !scan.lambda_param_defs.contains(used)
            {
                scan.def_rev_deps.entry(*used).or_default().push(def_id);
            }
            push_crypto_expr_children(ctx.ast, eid, &mut stack);
        }
    }
    let seeds: Vec<(DefId, u64)> = scan.secret_defs.iter().map(|(&d, &m)| (d, m)).collect();
    flush_rev_dep_queue(scan, seeds);
}

fn propagate_intrinsic_fn_captures(ctx: &CryptoCtx<'_>, scan: &mut CryptoScan) {
    if scan.fn_infos.is_empty() {
        return;
    }
    let mut memo: DenseMap<u32, u64> = DenseMap::new();
    let fn_bodies: Vec<(DefId, ExprId)> = scan
        .fn_infos
        .iter()
        .map(|(&d, info)| (d, info.body))
        .collect();
    let mut seeds = Vec::new();
    for (fn_def, body) in fn_bodies {
        let mask = expr_secret_mask(ctx.ast, ctx.resolved, scan, body, &mut memo);
        if mask != 0 && or_secret_def_raw(&mut scan.secret_defs, fn_def, mask) {
            seeds.push((fn_def, mask));
        }
    }
    if !seeds.is_empty() {
        flush_rev_dep_queue(scan, seeds);
    }
}

fn propagate_transitive_callees(
    ctx: &CryptoCtx<'_>,
    dead: &DeadBranchTable,
    scan: &mut CryptoScan,
) {
    if scan.call_sites.is_empty() || (scan.fn_infos.is_empty() && scan.lambda_infos.is_empty()) {
        return;
    }
    let mut targets = Vec::new();
    let mut memo: DenseMap<u32, u64> = DenseMap::new();
    loop {
        let mut changed = false;
        let mut secret_changed = false;
        for idx in 0..scan.call_sites.len() {
            let call_eid = scan.call_sites[idx];
            let cs_mask = scan.cryptosafe_exprs.get(&call_eid).copied().unwrap_or(0);
            if cs_mask == 0 || dead.is_branch_dead(call_eid) {
                continue;
            }
            targets.clear();
            resolve_crypto_call_targets(ctx, scan, call_eid, &mut targets);
            if targets.is_empty() {
                continue;
            }
            let (c_cs, c_sec) =
                propagate_one_call_site(ctx, dead, scan, call_eid, cs_mask, &targets, &mut memo);
            changed |= c_cs || c_sec;
            if c_sec {
                secret_changed = true;
                memo = DenseMap::new();
            }
        }
        if !changed {
            break;
        }
        if secret_changed {
            memo = DenseMap::new();
        }
    }
}

fn resolve_crypto_call_targets(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    call_eid: ExprId,
    out: &mut Vec<CalleeTarget>,
) {
    if let Some(&sel) = ctx.env.selected_calls.get(call_eid.0)
        && scan.fn_infos.contains_key(&sel)
    {
        out.push(CalleeTarget::FnDef(sel));
        return;
    }
    match ctx.ast.expr(call_eid) {
        Some(Expr::Call { callee, .. }) => {
            if scan.lambda_infos.contains_key(callee) {
                out.push(CalleeTarget::Lambda(*callee));
                return;
            }
            push_res_targets(ctx, scan, ctx.resolved.expr_resolution(*callee), out);
        }
        Some(Expr::InfixCall { .. }) => {
            push_res_targets(ctx, scan, ctx.resolved.expr_resolution(call_eid), out);
        }
        Some(Expr::MethodCall { method, .. } | Expr::MutMethodCall { method, .. }) => {
            if let Some(cands) = ctx.env.ufcs_by_name.get(method) {
                for &d in cands {
                    if scan.fn_infos.contains_key(&d) {
                        out.push(CalleeTarget::FnDef(d));
                    }
                }
            }
        }
        _ => {}
    }
}

fn push_res_targets(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    res: Option<&Resolution>,
    out: &mut Vec<CalleeTarget>,
) {
    match res {
        Some(Resolution::Single(d)) => {
            if scan.fn_infos.contains_key(d) {
                out.push(CalleeTarget::FnDef(*d));
            } else if let Some(&lam_eid) = scan.def_lambdas.get(d)
                && scan.lambda_infos.contains_key(&lam_eid)
            {
                out.push(CalleeTarget::Lambda(lam_eid));
            }
        }
        Some(Resolution::Overload(oid)) => {
            for &d in ctx.resolved.overload_candidates(*oid) {
                if scan.fn_infos.contains_key(&d) {
                    out.push(CalleeTarget::FnDef(d));
                }
            }
        }
        _ => {}
    }
}

fn propagate_one_call_site(
    ctx: &CryptoCtx<'_>,
    dead: &DeadBranchTable,
    scan: &mut CryptoScan,
    call_eid: ExprId,
    cs_mask: u64,
    targets: &[CalleeTarget],
    memo: &mut DenseMap<u32, u64>,
) -> (bool, bool) {
    let Some(call_expr) = ctx.ast.expr(call_eid) else {
        return (false, false);
    };
    let (recv_mask, arg_masks, arg_labels) =
        eval_call_arg_masks(ctx, scan, call_eid, call_expr, cs_mask, memo);
    let union_passed = arg_masks.iter().fold(recv_mask, |acc, &m| acc | m);
    let eff_cs = cs_mask | union_passed;
    if eff_cs == 0 {
        return (false, false);
    }
    let has_recv = matches!(
        call_expr,
        Expr::MethodCall { .. } | Expr::MutMethodCall { .. }
    );
    let (mut cs_changed, mut sec_seeds) = (false, Vec::new());
    for &tgt in targets {
        let Some(info) = lookup_target_info(scan, tgt).cloned() else {
            continue;
        };
        let param_offset = usize::from(!info.is_method && has_recv);
        if has_recv {
            if info.is_method && recv_mask != 0 {
                if mark_callee_body(ctx, dead, scan, info.body, eff_cs, recv_mask) {
                    cs_changed = true;
                }
            } else if let Some((_, Some(pdef))) = info.params.first()
                && recv_mask != 0
                && or_secret_def_raw(&mut scan.secret_defs, *pdef, recv_mask)
            {
                sec_seeds.push((*pdef, recv_mask));
            }
        }
        if (info.active_cs_mask | eff_cs) != info.active_cs_mask {
            set_target_active_mask(scan, tgt, info.active_cs_mask | eff_cs);
            if mark_callee_body(ctx, dead, scan, info.body, eff_cs, 0) {
                cs_changed = true;
            }
        }
        for (pos, &amask) in arg_masks.iter().enumerate() {
            if amask == 0 {
                continue;
            }
            let pidx = map_arg_to_param(&info.params, param_offset, pos, arg_labels[pos]);
            if let Some((_, Some(pdef))) = info.params.get(pidx)
                && or_secret_def_raw(&mut scan.secret_defs, *pdef, amask)
            {
                sec_seeds.push((*pdef, amask));
            }
        }
    }
    let sec_changed = !sec_seeds.is_empty();
    if sec_changed {
        flush_rev_dep_queue(scan, sec_seeds);
    }
    (cs_changed, sec_changed)
}

fn eval_call_arg_masks(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    call_eid: ExprId,
    call_expr: &Expr,
    cs_mask: u64,
    memo: &mut DenseMap<u32, u64>,
) -> (u64, Vec<u64>, Vec<Option<SymId>>) {
    match call_expr {
        Expr::Call { args, .. } => {
            let (ms, ls) = eval_arg_slice(ctx, scan, call_eid, args, cs_mask, memo);
            (0, ms, ls)
        }
        Expr::MethodCall { receiver, args, .. } | Expr::MutMethodCall { receiver, args, .. } => {
            let rm = expr_secret_mask(ctx.ast, ctx.resolved, scan, *receiver, memo) & cs_mask;
            let (ms, ls) = eval_arg_slice(ctx, scan, call_eid, args, cs_mask, memo);
            (rm, ms, ls)
        }
        Expr::InfixCall { lhs, rhs, .. } => {
            let lm = expr_secret_mask(ctx.ast, ctx.resolved, scan, *lhs, memo) & cs_mask;
            let rm = expr_secret_mask(ctx.ast, ctx.resolved, scan, *rhs, memo) & cs_mask;
            (0, vec![lm, rm], vec![None, None])
        }
        _ => (0, Vec::new(), Vec::new()),
    }
}

fn eval_arg_slice(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    call_eid: ExprId,
    args: &[CallArg],
    cs_mask: u64,
    memo: &mut DenseMap<u32, u64>,
) -> (Vec<u64>, Vec<Option<SymId>>) {
    let mut masks = Vec::with_capacity(args.len());
    let mut labels = Vec::with_capacity(args.len());
    for (pos, arg) in args.iter().enumerate() {
        let raw_m = if let Some(v) = arg.value {
            expr_secret_mask(ctx.ast, ctx.resolved, scan, v, memo)
        } else if let Some(Resolution::Single(d)) =
            ctx.resolved.call_arg_pun_resolution(call_eid, pos)
        {
            scan.secret_defs.get(d).copied().unwrap_or(0)
        } else {
            0
        };
        masks.push(raw_m & cs_mask);
        labels.push(arg.label);
    }
    (masks, labels)
}

fn map_arg_to_param(
    params: &[(SymId, Option<DefId>)],
    param_offset: usize,
    pos: usize,
    label: Option<SymId>,
) -> usize {
    if let Some(lbl) = label
        && let Some(found) = params
            .iter()
            .enumerate()
            .skip(param_offset)
            .find_map(|(i, (nm, _))| (*nm == lbl).then_some(i))
    {
        return found;
    }
    pos + param_offset
}

fn mark_callee_body(
    ctx: &CryptoCtx<'_>,
    dead: &DeadBranchTable,
    scan: &mut CryptoScan,
    body: ExprId,
    cs_mask: u64,
    this_mask: u64,
) -> bool {
    let mut changed = false;
    let mut expr_stack = vec![body];
    let mut decl_stack = Vec::new();
    let mut kids = Vec::new();
    while !expr_stack.is_empty() || !decl_stack.is_empty() {
        drain_callee_decl_stack(ctx, &mut decl_stack, &mut expr_stack);
        while let Some(eid) = expr_stack.pop() {
            if dead.is_branch_dead(eid) {
                continue;
            }
            let Some(expr) = ctx.ast.expr(eid) else {
                continue;
            };
            let entry = scan.cryptosafe_exprs.entry(eid).or_insert(0);
            if (*entry | cs_mask) != *entry {
                *entry |= cs_mask;
                changed = true;
            }
            if this_mask != 0 && matches!(expr, Expr::This) {
                let dentry = scan.direct_secret_exprs.entry(eid).or_insert(0);
                if (*dentry | this_mask) != *dentry {
                    *dentry |= this_mask;
                    changed = true;
                }
            }
            match expr {
                Expr::Lambda { params, body: lb } => {
                    for p in params {
                        if let Some(d) = p.default {
                            expr_stack.push(d);
                        }
                    }
                    expr_stack.push(*lb);
                }
                Expr::Block { stmts, tail } => {
                    if let Some(t) = tail {
                        expr_stack.push(*t);
                    }
                    for &sid in stmts {
                        if let Some(Stmt::Decl(did)) = ctx.ast.stmt(sid) {
                            decl_stack.push(*did);
                        } else {
                            kids.clear();
                            push_stmt_body_exprs(ctx.ast, sid, &mut kids);
                            expr_stack.extend(kids.iter().copied());
                        }
                    }
                }
                _ => {
                    kids.clear();
                    push_non_block_children(expr, &mut kids);
                    expr_stack.extend(kids.iter().copied());
                }
            }
        }
    }
    changed
}

fn drain_callee_decl_stack(
    ctx: &CryptoCtx<'_>,
    decl_stack: &mut Vec<DeclId>,
    expr_stack: &mut Vec<ExprId>,
) {
    while let Some(mut did) = decl_stack.pop() {
        while let Some(Decl::Annotated { decl, .. }) = ctx.ast.decl(did) {
            did = *decl;
        }
        match ctx.ast.decl(did) {
            Some(
                Decl::Bind { value: e, .. } | Decl::Expr(e) | Decl::IndexedDef { value: e, .. },
            ) => expr_stack.push(*e),
            Some(Decl::Push { target, value }) => {
                expr_stack.push(*value);
                expr_stack.extend(target.keys.iter().copied());
            }
            _ => {}
        }
    }
}

fn lookup_target_info(scan: &CryptoScan, tgt: CalleeTarget) -> Option<&CryptoFnInfo> {
    match tgt {
        CalleeTarget::FnDef(d) => scan.fn_infos.get(&d),
        CalleeTarget::Lambda(e) => scan.lambda_infos.get(&e),
    }
}

fn set_target_active_mask(scan: &mut CryptoScan, tgt: CalleeTarget, mask: u64) {
    match tgt {
        CalleeTarget::FnDef(d) => {
            if let Some(info) = scan.fn_infos.get_mut(&d) {
                info.active_cs_mask = mask;
            }
        }
        CalleeTarget::Lambda(e) => {
            if let Some(info) = scan.lambda_infos.get_mut(&e) {
                info.active_cs_mask = mask;
            }
        }
    }
}

pub(super) fn or_secret_def_raw(
    map: &mut FastHashMap<DefId, u64>,
    def_id: DefId,
    mask: u64,
) -> bool {
    if mask == 0 {
        return false;
    }
    let entry = map.entry(def_id).or_insert(0);
    let next = *entry | mask;
    if next != *entry {
        *entry = next;
        true
    } else {
        false
    }
}

fn flush_rev_dep_queue(scan: &mut CryptoScan, mut queue: Vec<(DefId, u64)>) {
    while let Some((d, mask)) = queue.pop() {
        let Some(deps) = scan.def_rev_deps.get(&d) else {
            continue;
        };
        for &dep in deps {
            let entry = scan.secret_defs.entry(dep).or_insert(0);
            let next = *entry | mask;
            if next != *entry {
                *entry = next;
                queue.push((dep, mask));
            }
        }
    }
}

#[cfg(test)]
#[path = "cryptosafe_callee_cov_tests.rs"]
mod cov_tests;
