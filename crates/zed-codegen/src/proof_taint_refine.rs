//! Sound refinements of the forward `BoxedWord` taint analysis in
//! [`super::analyze_taint_and_calls`]:
//!
//! - **Pure short-circuit `ParBool`:** a temporal `&&&` / `|||` node whose every
//!   branch is a call-free, loop-free, pure, atom-free region producing a static
//!   `Bool` cannot yield a failure atom or diverge, so its output is not seeded
//!   as `BoxedWord` and SSA lowering evaluates it inline in registers.
//! - **Per-value typed-atom bitmasks & exhaustive `ElseHandle`:** tracked named
//!   failure atoms from unguarded callees occupy distinct bits `1..=63` while
//!   bit `0` (`UNTRACKED_BIT`) reserves untracked runtime atoms (`#stackOverflow`,
//!   ports, indirect calls, anonymous atoms, or >63 distinct atoms). A
//!   default-free `ElseHandle` strips only the named bits caught by its arms
//!   when `UNTRACKED_BIT` is absent, keeping exhaustive single and nested
//!   arm-only `else` outputs unboxed without unrelated module functions
//!   polluting them.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, IdSpan, IntrinsicId, ModuleRcPlan, NodeId, NodeKind, Purity,
    RegionId, ValueId, ZirModule, ZirType,
};

use crate::intrinsics::{
    TargetIntrinsicLowering, active_tier_for_func, effective_intrinsic_lowering, func_tier_index,
};
use crate::proof_fold::domain_fits_signed_i64;
use crate::ssa_restitute::collect_needed_restitute_funcs;
use crate::tail_call::tail_borrow::TailBorrowPlan;
use crate::tail_call::{analyze_func_tail_calls_unopt, region_has_non_tail_calls_unopt};

/// Taint bit reserved for untracked runtime atoms (guarded calls, ports,
/// indirect calls, non-inlined parallel lanes, anonymous/`Unknown` atoms, or
/// overflow past `MAX_TRACKED_ATOMS`). Never stripped by a default-free `else`.
pub(super) const UNTRACKED_BIT: u64 = 1u64 << 0;

const MAX_TRACKED_ATOMS: usize = 63;

/// Maps up to 63 named failure atoms to distinct `u64` taint bits `1..=63`,
/// failing closed to [`UNTRACKED_BIT`] if the budget is exceeded.
#[derive(Default)]
pub(super) struct AtomBits {
    by_sym: FastHashMap<SymId, u64>,
}

impl AtomBits {
    pub(super) fn intern(&mut self, sym: SymId) -> u64 {
        if let Some(&bit) = self.by_sym.get(&sym) {
            return bit;
        }
        if self.by_sym.len() >= MAX_TRACKED_ATOMS {
            return UNTRACKED_BIT;
        }
        let bit = 1u64 << (1 + self.by_sym.len());
        self.by_sym.insert(sym, bit);
        bit
    }

    pub(super) fn lookup(&self, sym: SymId) -> u64 {
        self.by_sym.get(&sym).copied().unwrap_or(0)
    }

    /// Computes the taint bitmask for an unguarded function's atom-union result
    /// type, failing closed to [`UNTRACKED_BIT`] on `Unknown` or anonymous atoms.
    pub(super) fn mask_for_type(&mut self, ty: &ZirType) -> u64 {
        let mut mask = 0u64;
        let mut stack = vec![ty];
        while let Some(t) = stack.pop() {
            match t {
                ZirType::Unknown | ZirType::Atom(None) => mask |= UNTRACKED_BIT,
                ZirType::Atom(Some(s)) => mask |= self.intern(*s),
                ZirType::Union(arms) => stack.extend(arms.iter()),
                _ => {}
            }
        }
        mask | u64::from(mask == 0)
    }
}

/// Returns, per `FuncId`, whether the function needs a `zed_rt_stack_enter`
/// guard (and can therefore return an untracked `#stackOverflow` atom).
pub(super) fn compute_func_needs_stack_guard(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    region_calls: &[bool],
) -> Vec<bool> {
    let rest_funcs = collect_needed_restitute_funcs(module, rc_plan);
    let tail_borrow = TailBorrowPlan::build(module, rc_plan);
    let mut guarded = vec![false; module.funcs.len()];
    for (fid, fdef) in module.funcs.iter_enumerated() {
        let has_any = region_calls.get(fdef.body.index()).copied().unwrap_or(true);
        if !has_any {
            continue;
        }
        if rest_funcs.contains(&fid) {
            guarded[fid.index()] = true;
            continue;
        }
        let tail_plan =
            analyze_func_tail_calls_unopt(module, rc_plan, &tail_borrow, fid, fdef.body);
        guarded[fid.index()] = region_has_non_tail_calls_unopt(module, fdef.body, &tail_plan);
    }
    guarded
}

const fn scalar_intrinsic_spec(id: IntrinsicId) -> Option<(usize, bool)> {
    match id {
        IntrinsicId::BitPopcount
        | IntrinsicId::BitClz
        | IntrinsicId::BitCtz
        | IntrinsicId::BitBswap
        | IntrinsicId::BitBitreverse => Some((1, false)),
        IntrinsicId::BitRotl | IntrinsicId::BitRotr => Some((2, false)),
        IntrinsicId::MathSqrt
        | IntrinsicId::MathAbs
        | IntrinsicId::MathFloor
        | IntrinsicId::MathCeil
        | IntrinsicId::MathTrunc
        | IntrinsicId::MathRoundEven => Some((1, true)),
        IntrinsicId::MathCopysign | IntrinsicId::MathMinIeee | IntrinsicId::MathMaxIeee => {
            Some((2, true))
        }
        IntrinsicId::MathFma => Some((3, true)),
        _ => None,
    }
}

fn compute_region_direct_func_owner(module: &ZirModule) -> Vec<Option<FuncId>> {
    let mut owners = vec![None; module.regions.len()];
    let mut stack = Vec::new();
    let mut tmp = Vec::new();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        stack.push((fdef.body, fid));
    }
    while let Some((rid, fid)) = stack.pop() {
        if let Some(slot) = owners.get_mut(rid.index()) {
            *slot = Some(fid);
        }
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    tmp.clear();
                    crate::ssa_lower_frame::push_child_regions(module, node.kind, &mut tmp);
                    for &child in &tmp {
                        stack.push((child, fid));
                    }
                }
            }
        }
    }
    owners
}

fn fact_matches_scalar_intrinsic(fact: Option<&EdgeFact>, is_math: bool) -> bool {
    let Some(f) = fact.filter(|f| !f.needs_rc()) else {
        return false;
    };
    if is_math {
        f.ty == ZirType::F64
    } else {
        f.ty == ZirType::Int && f.domain.as_ref().is_some_and(domain_fits_signed_i64)
    }
}

fn caller_lowers_intrinsic_natively(
    module: &ZirModule,
    caller_fid: FuncId,
    id: IntrinsicId,
) -> bool {
    let tier = active_tier_for_func(module, caller_fid);
    let in_cs = module.is_cryptosafe_func(caller_fid);
    match effective_intrinsic_lowering(tier.arch, &tier, id, in_cs) {
        TargetIntrinsicLowering::NativeInst { req_mask, .. } => {
            func_tier_index(module, caller_fid) > 0
                || (zed_rt::host_cpu_feature_mask() & req_mask) == req_mask
        }
        TargetIntrinsicLowering::FallbackToZedBody => false,
    }
}

/// Returns, per `NodeId`, whether a direct `Apply` lowers straight-line to a
/// hardware scalar `@intrinsic` instruction (zero software fallback recursion,
/// zero `#stackOverflow` risk, respecting `@cryptosafe` DOIT/DIT/`Zkt` gating).
pub(super) fn compute_native_intrinsic_calls(module: &ZirModule) -> Vec<bool> {
    let mut exempt = vec![false; module.nodes.len()];
    if module.intrinsics.is_empty() {
        return exempt;
    }
    let owners = compute_region_direct_func_owner(module);
    for (nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::Apply {
            target: ApplyTarget::Direct(callee_fid),
        } = node.kind
        else {
            continue;
        };
        let Some(id) = module.intrinsic_of(callee_fid) else {
            continue;
        };
        let Some((arity, is_math)) = scalar_intrinsic_spec(id) else {
            continue;
        };
        let Some(caller_fid) = owners.get(node.region.index()).copied().flatten() else {
            continue;
        };
        if !caller_lowers_intrinsic_natively(module, caller_fid, id) {
            continue;
        }
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        if ins.len() == arity
            && outs.len() == 1
            && ins
                .iter()
                .all(|&v| fact_matches_scalar_intrinsic(module.edge_fact(v), is_math))
            && fact_matches_scalar_intrinsic(module.edge_fact(outs[0]), is_math)
        {
            exempt[nid.index()] = true;
        }
    }
    exempt
}

pub(super) fn is_untyped_any(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_none_or(|f| matches!(f.ty, ZirType::Unknown))
}

pub(super) fn is_atom_union(module: &ZirModule, vid: ValueId) -> bool {
    module.edge_fact(vid).is_some_and(|f| {
        matches!(
            &f.ty,
            ZirType::Union(arms) if arms.iter().any(|t| matches!(t, ZirType::Atom(_)))
        )
    })
}

pub(super) fn is_static_bool(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| !f.needs_rc() && f.ty == ZirType::Bool)
}

pub(super) fn is_static_gamma_selector(module: &ZirModule, vid: ValueId) -> bool {
    module.edge_fact(vid).is_some_and(|f| {
        !f.needs_rc()
            && (f.ty == ZirType::Bool
                || (f.ty == ZirType::Int && f.domain.as_ref().is_some_and(domain_fits_signed_i64)))
    })
}

/// Returns `true` when `ty` contains no `Unknown` and every (possibly nested
/// `Union`) failure atom it admits is a named atom inside `allowed`
/// (`None` admits no atoms at all).
fn atoms_within(ty: &ZirType, allowed: Option<&FastHashSet<SymId>>) -> bool {
    let mut stack = vec![ty];
    while let Some(t) = stack.pop() {
        match t {
            ZirType::Unknown | ZirType::Atom(None) => return false,
            ZirType::Atom(Some(s)) if !allowed.is_some_and(|a| a.contains(s)) => return false,
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
    true
}

/// Returns `true` when `fact` lowers to a non-atom unboxed register scalar.
fn is_unboxable_scalar(fact: &EdgeFact) -> bool {
    !fact.needs_rc()
        && match &fact.ty {
            ZirType::Unit | ZirType::Bool | ZirType::F32 | ZirType::F64 => true,
            ZirType::Int => fact.domain.as_ref().is_some_and(domain_fits_signed_i64),
            _ => false,
        }
}

fn node_is_pure_scalar(module: &ZirModule, nid: NodeId, kind: NodeKind, safe: &[bool]) -> bool {
    let kind_ok = match kind {
        NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::LoadParam { .. } => true,
        NodeKind::Gamma { branches } => module.gamma_branches(branches).is_some_and(|brs| {
            brs.iter()
                .all(|br| safe.get(br.index()).copied().unwrap_or(false))
        }),
        NodeKind::ParBool { branches, .. } => par_bool_branches_pure(module, branches, safe),
        _ => false,
    };
    kind_ok
        && module.node_outputs(nid).unwrap_or(&[]).iter().all(|&v| {
            module
                .edge_fact(v)
                .is_some_and(|f| f.purity == Purity::Pure && atoms_within(&f.ty, None))
        })
}

/// Bottom-up (`order` is a region preorder) flags marking every region whose
/// nodes are exclusively `Const` / `Prim` / `LoadParam` / pure `Gamma` /
/// pure nested `ParBool` with pure, typed, atom-free outputs.
fn compute_region_pure_scalar(module: &ZirModule, order: &[RegionId]) -> Vec<bool> {
    let mut safe = vec![false; module.regions.len()];
    for &rid in order.iter().rev() {
        let ok = module.regions.get(rid).is_some_and(|reg| {
            reg.nodes.iter().all(|&nid| {
                module
                    .nodes
                    .get(nid)
                    .is_some_and(|n| node_is_pure_scalar(module, nid, n.kind, &safe))
            })
        });
        if let Some(slot) = safe.get_mut(rid.index()) {
            *slot = ok;
        }
    }
    safe
}

fn par_bool_branches_pure(module: &ZirModule, branches: IdSpan, safe: &[bool]) -> bool {
    module.par_bool_branches(branches).is_some_and(|brs| {
        !brs.is_empty()
            && brs.iter().all(|&br| {
                safe.get(br.index()).copied().unwrap_or(false)
                    && module
                        .regions
                        .get(br)
                        .and_then(|r| r.results.first())
                        .is_some_and(|&res| is_static_bool(module, res))
            })
    })
}

/// Returns, per `NodeId`, whether a temporal (`full_scan == false`) `ParBool`
/// is eligible for inline register short-circuit lowering.
pub(super) fn compute_par_bool_inline(module: &ZirModule, order: &[RegionId]) -> Vec<bool> {
    let safe = compute_region_pure_scalar(module, order);
    let mut inline = vec![false; module.nodes.len()];
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::ParBool {
            full_scan: false,
            branches,
            ..
        } = node.kind
        {
            let out_bool = module
                .node_outputs(nid)
                .is_some_and(|o| o.len() == 1 && is_static_bool(module, o[0]));
            inline[nid.index()] = out_bool && par_bool_branches_pure(module, branches, &safe);
        }
    }
    inline
}

/// Returns the exact taint bitmask of atoms admitted by `body`'s slot-0
/// `EdgeFact` that are not caught by `arms` (using `atom_bits` for named atoms
/// and [`UNTRACKED_BIT`] for `Unknown` / anonymous atoms / budget overflow).
pub(super) fn else_body_uncaught_fact_mask(
    module: &ZirModule,
    body: RegionId,
    arms: IdSpan,
    atom_bits: &mut AtomBits,
) -> u64 {
    let caught: FastHashSet<SymId> = module
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| a.atom)
        .collect();
    module
        .regions
        .get(body)
        .and_then(|r| r.results.first())
        .map_or(0, |&b0| {
            module.edge_fact(b0).map_or(UNTRACKED_BIT, |f| {
                let mut mask = 0u64;
                let mut stack = vec![&f.ty];
                while let Some(t) = stack.pop() {
                    match t {
                        ZirType::Unknown | ZirType::Atom(None) => mask |= UNTRACKED_BIT,
                        ZirType::Atom(Some(s)) if !caught.contains(s) => {
                            mask |= atom_bits.intern(*s);
                        }
                        ZirType::Union(u) => stack.extend(u.iter()),
                        _ => {}
                    }
                }
                mask
            })
        })
}

fn else_body_fact_within_arms(module: &ZirModule, body: RegionId, arms: IdSpan) -> bool {
    let caught: FastHashSet<SymId> = module
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| a.atom)
        .collect();
    module
        .regions
        .get(body)
        .and_then(|r| r.results.first())
        .is_some_and(|&b0| {
            module
                .edge_fact(b0)
                .is_some_and(|f| atoms_within(&f.ty, Some(&caught)))
        })
}

/// Computes the monotone taint bitmask escaping slot 0 of a default-free
/// `ElseHandle` given its body result's current `body_mask`.
pub(super) fn else_slot0_escape_mask(
    module: &ZirModule,
    enid: NodeId,
    (body, arms): (RegionId, IdSpan),
    body_mask: u64,
    atom_bits: &AtomBits,
) -> u64 {
    if (body_mask & UNTRACKED_BIT) != 0 {
        return body_mask;
    }
    let list = module.else_arms(arms).unwrap_or(&[]);
    let arms_mask = list
        .iter()
        .fold(0u64, |acc, a| acc | atom_bits.lookup(a.atom));
    let escaping = body_mask & !arms_mask;
    if escaping != 0 {
        return escaping;
    }
    let out_ok = module
        .node_outputs(enid)
        .and_then(|o| o.first())
        .and_then(|&o0| module.edge_fact(o0))
        .is_some_and(is_unboxable_scalar);
    if out_ok && else_body_fact_within_arms(module, body, arms) {
        0
    } else {
        body_mask
    }
}

#[inline]
pub(super) fn mark(vid: ValueId, bits: u64, masks: &mut [u64], work: &mut Vec<ValueId>) {
    if bits == 0 {
        return;
    }
    if let Some(slot) = masks.get_mut(vid.index()) {
        let next = *slot | bits;
        if next != *slot {
            *slot = next;
            work.push(vid);
        }
    }
}

pub(super) fn mark_slice(vids: &[ValueId], bits: u64, masks: &mut [u64], work: &mut Vec<ValueId>) {
    for &v in vids {
        mark(v, bits, masks, work);
    }
}

#[inline]
pub(super) fn mark_region_param(
    module: &ZirModule,
    rid: RegionId,
    idx: usize,
    bits: u64,
    masks: &mut [u64],
    work: &mut Vec<ValueId>,
) {
    if let Some(&pvid) = module.regions.get(rid).and_then(|r| r.params.get(idx)) {
        mark(pvid, bits, masks, work);
    }
}

pub(super) fn seed_lambda_taint(
    module: &ZirModule,
    region_calls: &[bool],
    (body, param_count): (RegionId, u32),
    masks: &mut [u64],
    work: &mut Vec<ValueId>,
) {
    if let Some(reg) = module.regions.get(body) {
        if region_calls.get(body.index()).copied().unwrap_or(true) {
            mark_slice(&reg.results, UNTRACKED_BIT, masks, work);
        }
        for &pvid in reg.params.iter().take(param_count as usize) {
            if is_untyped_any(module, pvid) {
                mark(pvid, UNTRACKED_BIT, masks, work);
            }
        }
    }
}
