//! Proof-driven lowering optimization analysis (`R1-08a` `proof-opts`, `O(V + E)`).

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_hash::FastHashMap;
use zed_zir::{
    EdgeFact, ModuleRcPlan, NodeId, NodeKind, OwnershipMode, PrimOp, Purity, RcOp, RegionId,
    ValueId, ZirModule, ZirType,
};

use crate::abi_map::ValRepr;
pub(crate) use crate::proof_fold::count_value_uses;
use crate::proof_fold::{
    check_arith_traps, dec_use, domain_fits_signed_i64, domain_i128_bounds, domain_singleton_i64,
    inc_use, record_const_val, region_preorder, static_gamma_choice, try_fold_prim,
    value_i128_bounds_shallow,
};
use crate::proof_niche_pair::promote_niched_pair_components;
use crate::proof_opts_bce::{BceContext, BceView, build_param_aliases};
use crate::proof_taint::analyze_taint_and_calls;
use crate::ssa_loop_prealloc::propagate_theta_loop_bounds;
use crate::ssa_slp::collect_cryptosafe_regions;
use crate::strategy::analyze_host_strategy_and_niches;
/// Scalar constant known statically during lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConstScalar {
    /// Unit constant `()`.
    Unit,
    /// Boolean constant.
    Bool(bool),
    /// Signed 64-bit integer constant.
    Int(i64),
    /// Canonical-NaN IEEE-754 `f32` constant stored as raw bits.
    F32Bits(u32),
    /// Canonical-NaN IEEE-754 `f64` constant stored as raw bits.
    F64Bits(u64),
}

/// Counts of proof-driven optimizations applied across a module.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OptStats {
    /// Values promoted to unboxed native SSA registers (skipping `Word` tag/RC).
    pub unboxed_scalars: usize,
    /// Division/modulo by-zero traps elided via `EdgeFact` domain proofs.
    pub elided_div_zero_checks: usize,
    /// Signed `i64` overflow traps elided via interval arithmetic proofs.
    pub elided_overflow_checks: usize,
    /// Array bounds checks elided via known length + index domain proofs.
    pub elided_bounds_checks: usize,
    /// Pure nodes folded to compile-time scalar constants.
    pub const_folded: usize,
    /// Unreachable `Gamma` branches eliminated statically.
    pub eliminated_branches: usize,
    /// Unused pure nodes eliminated by dead-code elimination.
    pub dce_eliminated: usize,
    /// Redundant pure operations eliminated by local SSA value numbering (CSE).
    pub lvn_eliminated: usize,
    /// Allocation nodes paired with Perceus [`RcOp::TryReuse`] in-place reuse.
    pub reuse_sites: usize,
    /// Local tail-called lambdas eliminated via dominator contification (`R2-04`).
    pub contified_lambdas: usize,
    /// Self-recursive tail calls lowered to zero-frame loop-header jumps (`R2-04`).
    pub tail_calls_lowered: usize,
    /// Union/singleton values eligible for safe niche tag elimination (`R7-00`).
    pub niche_unboxed: usize,
    /// Native Cranelift linear-algebra kernels lowered via `zed-codegen/src/linalg/` (`R6-02a`).
    pub linalg_kernels_lowered: usize,
}

/// Per-node optimization decisions consumed by SSA lowering.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NodeOptInfo {
    /// When `true`, this pure node has zero live uses and may be skipped entirely.
    pub is_dead: bool,
    /// When `Some(v)`, this node's output aliases an already-computed value in the region.
    pub cse_alias: Option<ValueId>,
    /// When `Some(c)`, this pure node evaluates statically to `c`.
    pub const_fold: Option<ConstScalar>,
    /// When `true`, `Div`/`Mod` operand is proved valid (non-zero for `Div`, `>= 1` for `Mod`).
    pub elide_div_zero: bool,
    /// When `true`, `i64` arithmetic is proved free of signed overflow.
    pub elide_overflow: bool,
    /// When `true`, `ArrayGet`/`ArraySet`/`BytesGet` index is proved within `0..len`.
    pub elide_bounds: bool,
    /// When `Some(idx)`, `Gamma` statically selects branch `idx` (others are dead).
    pub static_gamma_branch: Option<usize>,
    /// When `Some(src)`, this allocation reuses the dying RC heap block of `src`.
    pub reuse_from: Option<ValueId>,
}

/// Complete module-wide proof optimization plan.
#[derive(Clone, Debug)]
pub struct ModuleOptPlan {
    /// Whether proof-driven optimizations were enabled.
    pub enabled: bool,
    /// Native SSA representation selected for every [`ValueId`].
    pub val_reprs: DenseMap<ValueId, ValRepr>,
    /// Per-node optimization annotations.
    pub node_opts: DenseMap<NodeId, NodeOptInfo>,
    /// Summary counters verifying which optimizations fired.
    pub stats: OptStats,
    /// Canonical BLAKE3 digest of the validated `zed_codegen::strategy` lowering plan (`R7-00`).
    pub strategy_plan_digest: [u8; 32],
    /// Precomputed bottom-up flag per [`RegionId`] indicating whether any `Apply` exists.
    pub(crate) region_calls: Vec<bool>,
    /// Per-[`ValueId`] failure-atom taint flags from `proof_taint` (`true` = may carry atom).
    pub(crate) atom_tainted: Vec<bool>,
}

impl ModuleOptPlan {
    /// Returns the chosen [`ValRepr`] for `vid` (defaulting to [`ValRepr::BoxedWord`]).
    #[must_use]
    pub fn repr(&self, vid: ValueId) -> ValRepr {
        self.val_reprs
            .get(vid)
            .copied()
            .unwrap_or(ValRepr::BoxedWord)
    }

    /// Returns the [`NodeOptInfo`] for `nid`.
    #[must_use]
    pub fn node(&self, nid: NodeId) -> NodeOptInfo {
        self.node_opts.get(nid).copied().unwrap_or_default()
    }

    /// Returns `true` when `rid` or any nested non-lambda child region contains an `Apply`.
    #[must_use]
    pub(crate) fn region_has_calls(&self, rid: RegionId) -> bool {
        self.region_calls.get(rid.index()).copied().unwrap_or(true)
    }
}

/// Computes a deterministic `O(V + E)` [`ModuleOptPlan`] for `module` and `rc_plan`.
#[must_use]
pub fn analyze_module_opts(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    enabled: bool,
) -> ModuleOptPlan {
    let mut node_opts = DenseMap::with_capacity(module.nodes.len());
    let mut stats = OptStats::default();
    let order = region_preorder(module);
    let taint = analyze_taint_and_calls(module, rc_plan, &order);
    let (forced_boxed, region_calls) = (taint.forced_boxed, taint.region_has_calls);
    let aliases = if enabled {
        build_param_aliases(module)
    } else {
        Default::default()
    };
    let mut val_reprs = init_val_reprs(module, enabled, &forced_boxed, &aliases, &mut stats);
    for (nid, _) in module.nodes.iter_enumerated() {
        node_opts.insert(nid, NodeOptInfo::default());
    }
    if enabled {
        let mut use_counts = count_value_uses(module);
        let mut state = RegionOptState {
            module,
            rc_plan,
            val_reprs: &val_reprs,
            forced_boxed: &forced_boxed,
            use_counts: &mut use_counts,
            known_consts: DenseMap::with_capacity(module.values.len()),
            known_bounds: DenseMap::with_capacity(module.values.len()),
            known_array_len: DenseMap::with_capacity(module.values.len()),
            bce: BceContext::new(collect_cryptosafe_regions(module), &aliases),
            node_opts: &mut node_opts,
            stats: &mut stats,
        };
        seed_value_facts(&mut state, &aliases);
        order.iter().for_each(|&r| analyze_region(&mut state, r));
        propagate_theta_loop_bounds(module, &state.known_bounds, state.node_opts, state.stats);
        cascade_pure_dce(
            module,
            rc_plan,
            &order,
            &mut use_counts,
            &mut node_opts,
            &mut stats,
        );
    }
    let (strategy_plan_digest, niche_unboxed) = analyze_host_strategy_and_niches(module, enabled);
    stats.niche_unboxed =
        niche_unboxed + promote_niched_pair_components(module, rc_plan, enabled, &mut val_reprs);
    // Invalidate cross-repr TryReuse so ssa_ump_elide emits dec_rc(from).
    for (nid, _) in module.nodes.iter_enumerated() {
        if let Some(info) = node_opts.get_mut(nid)
            && let Some(from) = info.reuse_from
        {
            let fr = val_reprs.get(from).copied().unwrap_or(ValRepr::BoxedWord);
            let out_r = module
                .node_outputs(nid)
                .and_then(|o| val_reprs.get(*o.first()?).copied());
            if !matches!(fr, ValRepr::BoxedWord | ValRepr::NichedPtr(_)) || out_r != Some(fr) {
                info.reuse_from = None;
                stats.reuse_sites = stats.reuse_sites.saturating_sub(1);
            }
        }
    }
    ModuleOptPlan {
        enabled,
        val_reprs,
        node_opts,
        stats,
        strategy_plan_digest,
        region_calls,
        atom_tainted: forced_boxed,
    }
}

fn init_val_reprs(
    module: &ZirModule,
    enabled: bool,
    forced_boxed: &[bool],
    aliases: &[Option<ValueId>],
    stats: &mut OptStats,
) -> DenseMap<ValueId, ValRepr> {
    let mut val_reprs = DenseMap::with_capacity(module.values.len());
    for (vid, _) in module.values.iter_enumerated() {
        let is_forced = forced_boxed.get(vid.index()).copied().unwrap_or(false);
        let is_state = module
            .edge_fact(vid)
            .is_some_and(|f| matches!(f.ty, ZirType::State(_)));
        let repr = if is_forced || (!is_state && !enabled) {
            ValRepr::BoxedWord
        } else if is_state {
            ValRepr::UnboxedUnit
        } else {
            let base = select_val_repr(module.edge_fact(vid));
            let fit = |(lo, hi)| lo >= i128::from(i64::MIN) && hi <= i128::from(i64::MAX);
            if base == ValRepr::BoxedWord
                && value_i128_bounds_shallow(module, forced_boxed, aliases, vid, 0).is_some_and(fit)
            {
                ValRepr::UnboxedI64
            } else {
                base
            }
        };
        if enabled && repr != ValRepr::BoxedWord {
            stats.unboxed_scalars += 1;
        }
        val_reprs.insert(vid, repr);
    }
    val_reprs
}

struct RegionOptState<'a> {
    module: &'a ZirModule,
    rc_plan: &'a ModuleRcPlan,
    val_reprs: &'a DenseMap<ValueId, ValRepr>,
    forced_boxed: &'a [bool],
    use_counts: &'a mut [u32],
    known_consts: DenseMap<ValueId, Option<ConstScalar>>,
    known_bounds: DenseMap<ValueId, Option<(i128, i128)>>,
    known_array_len: DenseMap<ValueId, Option<usize>>,
    bce: BceContext,
    node_opts: &'a mut DenseMap<NodeId, NodeOptInfo>,
    stats: &'a mut OptStats,
}

macro_rules! bce_view {
    ($st:expr) => {
        BceView {
            module: $st.module,
            known_consts: &$st.known_consts,
            known_bounds: &$st.known_bounds,
            val_reprs: $st.val_reprs,
            forced_boxed: $st.forced_boxed,
        }
    };
}

fn cascade_pure_dce(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    order: &[RegionId],
    use_counts: &mut [u32],
    node_opts: &mut DenseMap<NodeId, NodeOptInfo>,
    stats: &mut OptStats,
) {
    for rplan in order.iter().rev().filter_map(|&rid| rc_plan.region(rid)) {
        for &nid in rplan.node_order.iter().rev() {
            if let Some(node) = module.nodes.get(nid) {
                let inputs = module.node_inputs(nid).unwrap_or(&[]);
                let outputs = module.node_outputs(nid).unwrap_or(&[]);
                if is_rc_free_node(module, rc_plan.node(nid), outputs)
                    && is_pure_dce_eligible(module, node.kind, outputs, use_counts)
                {
                    let mut updated = node_opts.get(nid).copied().unwrap_or_default();
                    updated.is_dead = true;
                    node_opts.insert(nid, updated);
                    stats.dce_eliminated += 1;
                    if let Some(prev) = updated.cse_alias {
                        dec_use(use_counts, prev);
                    } else if updated.const_fold.is_none() {
                        inputs.iter().for_each(|&v| dec_use(use_counts, v));
                    }
                }
            }
        }
    }
}

fn select_val_repr(fact: Option<&EdgeFact>) -> ValRepr {
    let Some(f) = fact.filter(|f| !f.needs_rc()) else {
        return ValRepr::BoxedWord;
    };
    match &f.ty {
        ZirType::Unit | ZirType::State(_) => ValRepr::UnboxedUnit,
        ZirType::Bool => ValRepr::UnboxedBool,
        ZirType::F32 => ValRepr::UnboxedF32,
        ZirType::F64 => ValRepr::UnboxedF64,
        ZirType::Atom(Some(_)) => ValRepr::UnboxedAtom,
        ZirType::Int if f.domain.as_ref().is_some_and(domain_fits_signed_i64) => {
            ValRepr::UnboxedI64
        }
        _ => ValRepr::BoxedWord,
    }
}

fn seed_value_facts(st: &mut RegionOptState<'_>, aliases: &[Option<ValueId>]) {
    for (vid, _) in st.module.values.iter_enumerated() {
        let (mut c, mut b) = (None, None);
        if !st.forced_boxed.get(vid.index()).copied().unwrap_or(false) {
            if let Some(dom) = st
                .module
                .edge_fact(vid)
                .filter(|f| f.purity == Purity::Pure && f.ty == ZirType::Int)
                .and_then(|f| f.domain.as_ref())
            {
                b = domain_i128_bounds(dom);
                c = domain_singleton_i64(dom).map(ConstScalar::Int);
            }
            b = b
                .or_else(|| value_i128_bounds_shallow(st.module, st.forced_boxed, aliases, vid, 0));
        }
        st.known_consts.insert(vid, c);
        st.known_bounds.insert(vid, b);
    }
}

fn analyze_region(st: &mut RegionOptState<'_>, rid: RegionId) {
    let Some(rplan) = st.rc_plan.region(rid) else {
        return;
    };
    let mut lvn: FastHashMap<(PrimOp, ValueId, Option<ValueId>), ValueId> = FastHashMap::default();
    for &nid in &rplan.node_order {
        let Some(node) = st.module.nodes.get(nid) else {
            continue;
        };
        let inputs = st.module.node_inputs(nid).unwrap_or(&[]);
        let outputs = st.module.node_outputs(nid).unwrap_or(&[]);
        let nops = st.rc_plan.node(nid);
        let mut info = NodeOptInfo::default();
        for &op in nops.map_or(&[][..], |o| o.pre.as_slice()) {
            if let RcOp::TryReuse { from, target_node } = op
                && target_node == nid
            {
                info.reuse_from = Some(from);
                st.stats.reuse_sites += 1;
            }
        }
        let rc_free = is_rc_free_node(st.module, nops, outputs);
        match node.kind {
            NodeKind::Const(cid) => {
                if let (Some(cv), Some(&out)) = (st.module.const_val(cid), outputs.first())
                    && st
                        .module
                        .edge_fact(out)
                        .is_none_or(|f| f.purity == Purity::Pure)
                {
                    record_const_val(cv, out, &mut st.known_consts, &mut st.known_bounds);
                }
            }
            NodeKind::Prim(op) => {
                analyze_prim_node(st, (rid, op), inputs, outputs, rc_free, &mut lvn, &mut info);
            }
            NodeKind::Gamma { branches } => {
                let br_count = st
                    .module
                    .gamma_branches(branches)
                    .map_or(0, <[RegionId]>::len);
                if let Some(&sel) = inputs.first()
                    && !st.forced_boxed.get(sel.index()).copied().unwrap_or(false)
                    && let Some(chosen) = static_gamma_choice(&st.known_consts, sel, br_count)
                {
                    info.static_gamma_branch = Some(chosen);
                    st.stats.eliminated_branches += br_count.saturating_sub(1);
                }
            }
            _ => {}
        }
        st.bce
            .on_node(bce_view!(st), rid, node.kind, inputs, outputs);
        st.node_opts.insert(nid, info);
    }
}

fn is_rc_free_node(m: &ZirModule, nops: Option<&zed_zir::NodeRcOps>, outs: &[ValueId]) -> bool {
    nops.is_none_or(|o| {
        o.pre.is_empty()
            && o.post.is_empty()
            && o.input_modes.iter().all(|&m| m == OwnershipMode::Borrowed)
    }) && outs
        .iter()
        .all(|&v| m.edge_fact(v).is_some_and(|f| !f.needs_rc()))
}

fn is_pure_dce_eligible(m: &ZirModule, kind: NodeKind, outs: &[ValueId], uses: &[u32]) -> bool {
    !outs.is_empty()
        && !matches!(kind, NodeKind::Prim(PrimOp::WriteHoleSlot))
        && matches!(
            kind,
            NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::LoadParam { .. }
        )
        && outs.iter().all(|&v| {
            uses.get(v.index()).copied() == Some(0)
                && m.edge_fact(v).is_some_and(|f| f.purity == Purity::Pure)
        })
}

fn analyze_prim_node(
    st: &mut RegionOptState<'_>,
    (rid, op): (RegionId, PrimOp),
    inputs: &[ValueId],
    outputs: &[ValueId],
    rc_free: bool,
    lvn: &mut FastHashMap<(PrimOp, ValueId, Option<ValueId>), ValueId>,
    info: &mut NodeOptInfo,
) {
    let Some(&out) = outputs.first() else { return };
    if matches!(
        op,
        PrimOp::RtCompile
            | PrimOp::GrammarParse
            | PrimOp::GrammarSerialize
            | PrimOp::GrammarParseRecover
            | PrimOp::StoreOp
    ) {
        return;
    }
    if matches!(op, PrimOp::ArrayMake | PrimOp::BytesMake) {
        st.known_array_len.insert(out, Some(inputs.len()));
        return;
    }
    let is_tainted = |v: ValueId| st.forced_boxed.get(v.index()).copied().unwrap_or(false);
    if inputs.iter().all(|&v| !is_tainted(v)) {
        st.bce.check_array_bounds(
            bce_view!(st),
            &mut st.known_array_len,
            (rid, op, out),
            inputs,
            info,
            st.stats,
        );
    }
    if is_tainted(out) || inputs.iter().any(|&v| is_tainted(v)) {
        return;
    }
    let pure_one = rc_free
        && outputs.len() == 1
        && !matches!(op, PrimOp::WriteHoleSlot)
        && st
            .module
            .edge_fact(out)
            .is_some_and(|f| f.purity == Purity::Pure);
    if pure_one && let Some(folded) = try_fold_prim(op, inputs, &st.known_consts) {
        info.const_fold = Some(folded);
        st.known_consts.insert(out, Some(folded));
        if let ConstScalar::Int(k) = folded {
            st.known_bounds
                .insert(out, Some((i128::from(k), i128::from(k))));
        }
        inputs.iter().for_each(|&v| dec_use(st.use_counts, v));
        st.stats.const_folded += 1;
        return;
    }
    check_arith_traps(op, inputs, out, &mut st.known_bounds, info, st.stats);
    let unboxed = |&v| {
        st.val_reprs
            .get(v)
            .is_some_and(|&r| r != ValRepr::BoxedWord)
    };
    if pure_one && inputs.iter().all(unboxed) && (1..=2).contains(&inputs.len()) {
        let key = (op, inputs[0], inputs.get(1).copied());
        if let Some(&prev) = lvn.get(&key) {
            info.cse_alias = Some(prev);
            inc_use(st.use_counts, prev);
            inputs.iter().for_each(|&v| dec_use(st.use_counts, v));
            st.stats.lvn_eliminated += 1;
        } else {
            lvn.insert(key, out);
        }
    }
}

#[cfg(test)]
#[path = "proof_opts_tests.rs"]
mod tests;
