//! Proof-driven lowering optimization analysis (`R1-08a` `proof-opts`, `O(V + E)`).

use zed_ds::{DenseMap, Id};
use zed_hash::FastHashMap;
use zed_zir::{
    EdgeFact, ModuleRcPlan, NodeId, NodeKind, OwnershipMode, PrimOp, Purity, RcOp, RegionId,
    ValueId, ZirModule, ZirType,
};

use crate::abi_map::ValRepr;
use crate::proof_fold::{
    check_arith_traps, domain_fits_signed_i64, domain_i128_bounds, domain_singleton_i64,
    record_const_val, region_preorder, static_gamma_choice, try_fold_prim,
};
use crate::proof_taint::{analyze_taint_and_calls, compute_region_has_calls};
use crate::ssa_loop_prealloc::propagate_theta_loop_bounds;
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
    /// When `true`, `ArrayGet` index is proved within `0..len`.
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

    let (forced_boxed, region_calls) = if enabled {
        let taint = analyze_taint_and_calls(module, rc_plan, &order);
        (taint.forced_boxed, taint.region_has_calls)
    } else {
        (Vec::new(), compute_region_has_calls(module, &order))
    };

    let val_reprs = init_val_reprs(module, enabled, &forced_boxed, &mut stats);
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
            node_opts: &mut node_opts,
            stats: &mut stats,
        };
        seed_value_facts(
            module,
            &forced_boxed,
            &mut state.known_consts,
            &mut state.known_bounds,
        );
        for &rid in &order {
            analyze_region(&mut state, rid);
        }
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
    stats.niche_unboxed = niche_unboxed;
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
    stats: &mut OptStats,
) -> DenseMap<ValueId, ValRepr> {
    let mut val_reprs = DenseMap::with_capacity(module.values.len());
    for (vid, _) in module.values.iter_enumerated() {
        let repr = if enabled && !forced_boxed.get(vid.index()).copied().unwrap_or(false) {
            select_val_repr(module.edge_fact(vid))
        } else {
            ValRepr::BoxedWord
        };
        if repr != ValRepr::BoxedWord {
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
    node_opts: &'a mut DenseMap<NodeId, NodeOptInfo>,
    stats: &'a mut OptStats,
}

fn cascade_pure_dce(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    order: &[RegionId],
    use_counts: &mut [u32],
    node_opts: &mut DenseMap<NodeId, NodeOptInfo>,
    stats: &mut OptStats,
) {
    for &rid in order.iter().rev() {
        let Some(rplan) = rc_plan.region(rid) else {
            continue;
        };
        for &nid in rplan.node_order.iter().rev() {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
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
                    for &inp in inputs {
                        dec_use(use_counts, inp);
                    }
                }
            }
        }
    }
}

fn dec_use(use_counts: &mut [u32], vid: ValueId) {
    if let Some(c) = use_counts.get_mut(vid.index()) {
        *c = c.saturating_sub(1);
    }
}

fn inc_use(use_counts: &mut [u32], vid: ValueId) {
    if let Some(c) = use_counts.get_mut(vid.index()) {
        *c = c.saturating_add(1);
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

fn seed_value_facts(
    module: &ZirModule,
    forced_boxed: &[bool],
    known_consts: &mut DenseMap<ValueId, Option<ConstScalar>>,
    known_bounds: &mut DenseMap<ValueId, Option<(i128, i128)>>,
) {
    for (vid, _) in module.values.iter_enumerated() {
        let (mut c, mut b) = (None, None);
        if !forced_boxed.get(vid.index()).copied().unwrap_or(false)
            && let Some(dom) = module
                .edge_fact(vid)
                .filter(|f| f.purity == Purity::Pure && f.ty == ZirType::Int)
                .and_then(|f| f.domain.as_ref())
        {
            b = domain_i128_bounds(dom);
            c = domain_singleton_i64(dom).map(ConstScalar::Int);
        }
        known_consts.insert(vid, c);
        known_bounds.insert(vid, b);
    }
}

pub(crate) fn count_value_uses(module: &ZirModule) -> Vec<u32> {
    let mut uses = vec![0u32; module.values.len()];
    for (_, region) in module.regions.iter_enumerated() {
        for &res in &region.results {
            inc_use(&mut uses, res);
        }
    }
    for (nid, _) in module.nodes.iter_enumerated() {
        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            inc_use(&mut uses, inp);
        }
    }
    uses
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

        if let Some(ops) = nops {
            for &op in &ops.pre {
                if let RcOp::TryReuse { from, target_node } = op
                    && target_node == nid
                {
                    info.reuse_from = Some(from);
                    st.stats.reuse_sites += 1;
                }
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
                analyze_prim_node(st, op, inputs, outputs, rc_free, &mut lvn, &mut info);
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

        st.node_opts.insert(nid, info);
    }
}

fn is_rc_free_node(
    module: &ZirModule,
    nops: Option<&zed_zir::NodeRcOps>,
    outputs: &[ValueId],
) -> bool {
    let ops_clean = nops.is_none_or(|o| {
        o.pre.is_empty()
            && o.post.is_empty()
            && o.input_modes.iter().all(|&m| m == OwnershipMode::Borrowed)
    });
    let outs_scalar = outputs
        .iter()
        .all(|&v| module.edge_fact(v).is_some_and(|f| !f.needs_rc()));
    ops_clean && outs_scalar
}

fn is_pure_dce_eligible(
    module: &ZirModule,
    kind: NodeKind,
    outputs: &[ValueId],
    use_counts: &[u32],
) -> bool {
    if outputs.is_empty() || outputs.iter().any(|&v| use_counts[v.index()] > 0) {
        return false;
    }
    let is_pure_kind = matches!(
        kind,
        NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::LoadParam { .. }
    );
    let pure_facts = outputs.iter().all(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Pure)
    });
    is_pure_kind && pure_facts
}

fn analyze_prim_node(
    st: &mut RegionOptState<'_>,
    op: PrimOp,
    inputs: &[ValueId],
    outputs: &[ValueId],
    rc_free: bool,
    lvn: &mut FastHashMap<(PrimOp, ValueId, Option<ValueId>), ValueId>,
    info: &mut NodeOptInfo,
) {
    let Some(&out) = outputs.first() else {
        return;
    };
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
    if is_tainted(out) || inputs.iter().any(|&v| is_tainted(v)) {
        return;
    }
    if matches!(op, PrimOp::ArrayGet | PrimOp::ArraySet | PrimOp::BytesGet)
        && let [arr, idx, ..] = inputs
        && st.val_reprs.get(*idx).copied() == Some(ValRepr::UnboxedI64)
        && let (Some(len), Some((lo, hi))) = (
            st.known_array_len.get(*arr).copied().flatten(),
            st.known_bounds.get(*idx).copied().flatten(),
        )
        && lo >= 0
        && hi < len as i128
    {
        info.elide_bounds = true;
        st.stats.elided_bounds_checks += 1;
        let _ = (op == PrimOp::ArraySet).then(|| st.known_array_len.insert(out, Some(len)));
    }
    if rc_free && let Some(folded) = try_fold_prim(op, inputs, &st.known_consts) {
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
    let all_unboxed_in = inputs
        .iter()
        .all(|&v| st.val_reprs.get(v).copied().unwrap_or(ValRepr::BoxedWord) != ValRepr::BoxedWord);
    if rc_free && all_unboxed_in && (1..=2).contains(&inputs.len()) {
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
