//! Region-local algebraic, constant, CSE, and aggregate folding for AD ZIR
//! cleanup (`optimize_ad_module`).
//!
//! Handles strict-IEEE and `#reals` zero/unit/neg-one identities, bit-exact
//! signed/doubling rewrites (via `cleanup_rewrite`), constant dedup and
//! finite/checked constant folding, IEEE-754-safe pure CSE,
//! `TupleGet(TupleMake)`, `RecordGet(RecordMake/RecordWith)`, and tuple/record
//! eta-reduction in strictly `O(1)` per node.

#![forbid(unsafe_code)]

#[path = "cleanup_rewrite.rs"]
mod cleanup_rewrite;

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::{ConstVal, JvpMode, NodeId, NodeKind, PrimOp, ValueId, ZirModule, ZirType};

pub(crate) use self::cleanup_rewrite::PrimRewrite;
use self::cleanup_rewrite::try_rewrite_scalar_prim;
use super::cleanup_cse::{ConstKey, CseKey, build_cse_key, can_reuse_val, try_fold_const_prim};
use crate::ad_opt::cleanup_pred::{
    any_atom_union, extract_record_key_sym, has_atom_union, is_const_finite_nonneg,
    is_const_neg_one, is_const_neg_zero, is_const_non_neg_zero, is_const_one, is_const_pos_zero,
    is_const_zero, same_edge_type,
};
use crate::ad_opt::rebuild::resolve_alias;
use crate::ad_opt::{AdOptConfig, AdOptStats};

pub(super) struct RegionFoldState {
    pub(super) reg_vals: FastHashSet<ValueId>,
    consts: FastHashMap<ValueId, ConstVal>,
    const_dedup: FastHashMap<ConstKey, ValueId>,
    cse: FastHashMap<CseKey, ValueId>,
    tuples: FastHashMap<ValueId, Vec<ValueId>>,
    tuple_gets: FastHashMap<ValueId, (ValueId, u32)>,
    records: FastHashMap<ValueId, FastHashMap<SymId, ValueId>>,
    record_gets: FastHashMap<ValueId, (ValueId, SymId)>,
    negs: FastHashMap<ValueId, ValueId>,
    non_neg_zero: FastHashSet<ValueId>,
    nonneg_finite: FastHashSet<ValueId>,
}

impl RegionFoldState {
    pub(super) fn new(params: &[ValueId]) -> Self {
        let mut reg_vals = FastHashSet::default();
        reg_vals.extend(params.iter().copied());
        Self {
            reg_vals,
            consts: FastHashMap::default(),
            const_dedup: FastHashMap::default(),
            cse: FastHashMap::default(),
            tuples: FastHashMap::default(),
            tuple_gets: FastHashMap::default(),
            records: FastHashMap::default(),
            record_gets: FastHashMap::default(),
            negs: FastHashMap::default(),
            non_neg_zero: FastHashSet::default(),
            nonneg_finite: FastHashSet::default(),
        }
    }

    fn record_const(&mut self, out: ValueId, cv: ConstVal) {
        if is_const_non_neg_zero(&cv) {
            self.non_neg_zero.insert(out);
        }
        if is_const_finite_nonneg(&cv) {
            self.nonneg_finite.insert(out);
        }
        if let Some(ck) = ConstKey::from_val(&cv) {
            self.const_dedup.entry(ck).or_insert(out);
        }
        self.consts.insert(out, cv);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "per-node folder tracking aliases, const overrides, and prim rewrites"
)]
pub(super) fn try_alias_node(
    src: &ZirModule,
    nid: NodeId,
    config: &AdOptConfig,
    aliases: &mut FastHashMap<ValueId, ValueId>,
    const_overrides: &mut FastHashMap<NodeId, ConstVal>,
    prim_rewrites: &mut FastHashMap<NodeId, PrimRewrite>,
    st: &mut RegionFoldState,
    stats: &mut AdOptStats,
) {
    let kind = src.nodes.as_slice()[nid.index()].kind;
    let ins = src.node_inputs(nid).unwrap_or(&[]);
    let Some(&out) = src.node_outputs(nid).unwrap_or(&[]).first() else {
        return;
    };
    match kind {
        NodeKind::Const(cid) => {
            if let Some(cv) = src.const_val(cid) {
                if let Some(ck) = ConstKey::from_val(cv)
                    && let Some(&prev) = st.const_dedup.get(&ck)
                    && can_reuse_val(src, &st.reg_vals, prev, out)
                {
                    aliases.insert(out, prev);
                    return;
                }
                st.record_const(out, cv.clone());
            }
        }
        NodeKind::Prim(op) => {
            try_alias_prim(
                src,
                nid,
                op,
                ins,
                out,
                config,
                aliases,
                const_overrides,
                prim_rewrites,
                st,
                stats,
            );
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "dispatches aggregate and scalar primitive folding"
)]
fn try_alias_prim(
    src: &ZirModule,
    nid: NodeId,
    op: PrimOp,
    ins: &[ValueId],
    out: ValueId,
    config: &AdOptConfig,
    aliases: &mut FastHashMap<ValueId, ValueId>,
    const_overrides: &mut FastHashMap<NodeId, ConstVal>,
    prim_rewrites: &mut FastHashMap<NodeId, PrimRewrite>,
    st: &mut RegionFoldState,
    stats: &mut AdOptStats,
) {
    match op {
        PrimOp::TupleMake => {
            let resolved: Vec<ValueId> = ins.iter().map(|&v| resolve_alias(aliases, v)).collect();
            if config.fold_tuple_projections
                && let Some(src_tup) = match_tuple_eta(src, &resolved, out, st)
            {
                aliases.insert(out, src_tup);
                stats.tuple_projections_folded += 1;
                return;
            }
            st.tuples.insert(out, resolved);
        }
        PrimOp::TupleGet(idx) if config.fold_tuple_projections => {
            let rt = resolve_alias(aliases, ins[0]);
            st.tuple_gets.insert(out, (rt, idx));
            if let Some(elems) = st.tuples.get(&rt)
                && let Some(&target) = elems.get(idx as usize)
                && st.reg_vals.contains(&target)
                && same_edge_type(src, target, out)
            {
                aliases.insert(out, target);
                stats.tuple_projections_folded += 1;
            }
        }
        PrimOp::RecordMake | PrimOp::RecordWith(_) | PrimOp::RecordGet(_) => {
            try_alias_record(src, op, ins, out, config, aliases, st, stats);
        }
        _ => try_alias_scalar(
            src,
            nid,
            op,
            ins,
            out,
            config,
            aliases,
            const_overrides,
            prim_rewrites,
            st,
            stats,
        ),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "tracks record construction, updates, and field projections"
)]
fn try_alias_record(
    src: &ZirModule,
    op: PrimOp,
    ins: &[ValueId],
    out: ValueId,
    config: &AdOptConfig,
    aliases: &mut FastHashMap<ValueId, ValueId>,
    st: &mut RegionFoldState,
    stats: &mut AdOptStats,
) {
    match op {
        PrimOp::RecordMake => {
            let mut fields = FastHashMap::default();
            for pair in ins.as_chunks::<2>().0 {
                let rk = resolve_alias(aliases, pair[0]);
                if let Some(sym) = extract_record_key_sym(src, &st.consts, rk) {
                    fields.insert(sym, resolve_alias(aliases, pair[1]));
                }
            }
            st.records.insert(out, fields);
        }
        PrimOp::RecordWith(sym) => {
            let (rb, rv) = (
                resolve_alias(aliases, ins[0]),
                resolve_alias(aliases, ins[1]),
            );
            let same_field = st.record_gets.get(&rv) == Some(&(rb, sym))
                || st.records.get(&rb).and_then(|fs| fs.get(&sym)) == Some(&rv);
            if config.fold_tuple_projections
                && same_field
                && st.reg_vals.contains(&rb)
                && same_edge_type(src, rb, out)
            {
                aliases.insert(out, rb);
                stats.tuple_projections_folded += 1;
                return;
            }
            let mut fields = st.records.get(&rb).cloned().unwrap_or_default();
            fields.insert(sym, rv);
            st.records.insert(out, fields);
        }
        PrimOp::RecordGet(sym) if config.fold_tuple_projections => {
            let rr = resolve_alias(aliases, ins[0]);
            st.record_gets.insert(out, (rr, sym));
            if let Some(fields) = st.records.get(&rr)
                && let Some(&target) = fields.get(&sym)
                && st.reg_vals.contains(&target)
                && same_edge_type(src, target, out)
            {
                aliases.insert(out, target);
                stats.tuple_projections_folded += 1;
            }
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "applies scalar identity, constant fold, bit-exact rewrite, and pure CSE"
)]
fn try_alias_scalar(
    src: &ZirModule,
    nid: NodeId,
    op: PrimOp,
    ins: &[ValueId],
    out: ValueId,
    config: &AdOptConfig,
    aliases: &mut FastHashMap<ValueId, ValueId>,
    const_overrides: &mut FastHashMap<NodeId, ConstVal>,
    prim_rewrites: &mut FastHashMap<NodeId, PrimRewrite>,
    st: &mut RegionFoldState,
    stats: &mut AdOptStats,
) {
    if let Some(target) = simplify_scalar_prim(src, op, ins, out, config.mode, aliases, st) {
        aliases.insert(out, target);
        stats.identities_folded += 1;
        return;
    }
    let resolved: Vec<ValueId> = ins.iter().map(|&v| resolve_alias(aliases, v)).collect();
    if let Some(cv) = try_fold_const_prim(src, op, &resolved, out, &st.consts) {
        if let Some(ck) = ConstKey::from_val(&cv)
            && let Some(&prev) = st.const_dedup.get(&ck)
            && can_reuse_val(src, &st.reg_vals, prev, out)
        {
            aliases.insert(out, prev);
            stats.identities_folded += 1;
            return;
        }
        const_overrides.insert(nid, cv.clone());
        st.record_const(out, cv);
        stats.identities_folded += 1;
        return;
    }
    let rewrite =
        try_rewrite_scalar_prim(src, op, &resolved, out, &st.reg_vals, &st.consts, &st.negs);
    let (eff_op, eff_ins_buf, eff_len) = match rewrite {
        Some(rw) => {
            if rw.op == PrimOp::Neg {
                st.negs.insert(out, rw.lhs);
            }
            match rw.rhs {
                Some(r) => (rw.op, [rw.lhs, r], 2usize),
                None => (rw.op, [rw.lhs, rw.lhs], 1usize),
            }
        }
        None => (op, [ValueId(0), ValueId(0)], 0usize),
    };
    let eff_ins: &[ValueId] = if eff_len > 0 {
        &eff_ins_buf[..eff_len]
    } else {
        &resolved
    };
    if let Some(key) = build_cse_key(src, eff_op, eff_ins, out, config.mode, &st.consts)
        && let Some(&prev) = st.cse.get(&key)
        && can_reuse_val(src, &st.reg_vals, prev, out)
    {
        aliases.insert(out, prev);
        stats.identities_folded += 1;
        return;
    } else if let Some(key) = build_cse_key(src, eff_op, eff_ins, out, config.mode, &st.consts) {
        st.cse.insert(key, out);
    }
    if let Some(rw) = rewrite {
        prim_rewrites.insert(nid, rw);
        stats.identities_folded += 1;
    }
}

fn match_tuple_eta(
    src: &ZirModule,
    resolved: &[ValueId],
    out: ValueId,
    st: &RegionFoldState,
) -> Option<ValueId> {
    let first = *resolved.first()?;
    let (base, 0) = *st.tuple_gets.get(&first)? else {
        return None;
    };
    if !st.reg_vals.contains(&base) || !same_edge_type(src, base, out) {
        return None;
    }
    resolved
        .iter()
        .enumerate()
        .all(|(i, v)| st.tuple_gets.get(v) == Some(&(base, i as u32)))
        .then_some(base)
}

fn simplify_scalar_prim(
    src: &ZirModule,
    op: PrimOp,
    ins: &[ValueId],
    out: ValueId,
    mode: JvpMode,
    aliases: &FastHashMap<ValueId, ValueId>,
    st: &mut RegionFoldState,
) -> Option<ValueId> {
    let out_ty = &src.edge_facts[out.index()].ty;
    let allow_zero = mode == JvpMode::Reals || matches!(out_ty, ZirType::Rat | ZirType::Int);
    let ok = |cand: ValueId| st.reg_vals.contains(&cand) && same_edge_type(src, cand, out);
    match (op, ins) {
        (PrimOp::Neg, &[x]) => {
            let rx = resolve_alias(aliases, x);
            st.negs.insert(out, rx);
            if let Some(&orig_x) = st.negs.get(&rx)
                && ok(orig_x)
            {
                return Some(orig_x);
            }
            (allow_zero && is_const_zero(&st.consts, rx) && !has_atom_union(out_ty) && ok(rx))
                .then_some(rx)
        }
        (PrimOp::Abs, &[x]) => {
            let rx = resolve_alias(aliases, x);
            st.non_neg_zero.insert(out);
            if st.nonneg_finite.contains(&rx) {
                st.nonneg_finite.insert(out);
            }
            None
        }
        (PrimOp::Mul, &[a, b]) => simplify_mul(src, a, b, out, allow_zero, aliases, st),
        (PrimOp::Div, &[a, b]) => {
            let (ra, rb) = (resolve_alias(aliases, a), resolve_alias(aliases, b));
            if is_const_one(&st.consts, rb) && ok(ra) {
                return Some(ra);
            }
            if is_const_neg_one(&st.consts, rb)
                && let Some(&orig) = st.negs.get(&ra)
                && ok(orig)
            {
                return Some(orig);
            }
            None
        }
        (PrimOp::Add, &[a, b]) => simplify_add(src, a, b, out, allow_zero, aliases, st),
        (PrimOp::Sub, &[a, b]) => {
            let (ra, rb) = (resolve_alias(aliases, a), resolve_alias(aliases, b));
            let fold_sub = is_const_pos_zero(&st.consts, rb)
                || ((allow_zero || st.non_neg_zero.contains(&ra)) && is_const_zero(&st.consts, rb));
            (fold_sub && ok(ra)).then_some(ra)
        }
        _ => None,
    }
}

fn simplify_mul(
    src: &ZirModule,
    a: ValueId,
    b: ValueId,
    out: ValueId,
    allow_zero: bool,
    aliases: &FastHashMap<ValueId, ValueId>,
    st: &RegionFoldState,
) -> Option<ValueId> {
    let (ra, rb) = (resolve_alias(aliases, a), resolve_alias(aliases, b));
    let ok = |cand: ValueId| st.reg_vals.contains(&cand) && same_edge_type(src, cand, out);
    if is_const_one(&st.consts, rb) && ok(ra) {
        return Some(ra);
    }
    if is_const_one(&st.consts, ra) && ok(rb) {
        return Some(rb);
    }
    if is_const_neg_one(&st.consts, rb)
        && let Some(&orig) = st.negs.get(&ra)
        && ok(orig)
    {
        return Some(orig);
    }
    if is_const_neg_one(&st.consts, ra)
        && let Some(&orig) = st.negs.get(&rb)
        && ok(orig)
    {
        return Some(orig);
    }
    if !any_atom_union(src, &[ra, rb, out]) {
        if is_const_zero(&st.consts, ra) && (allow_zero || st.nonneg_finite.contains(&rb)) && ok(ra)
        {
            return Some(ra);
        }
        if is_const_zero(&st.consts, rb) && (allow_zero || st.nonneg_finite.contains(&ra)) && ok(rb)
        {
            return Some(rb);
        }
    }
    None
}

fn simplify_add(
    src: &ZirModule,
    a: ValueId,
    b: ValueId,
    out: ValueId,
    allow_zero: bool,
    aliases: &FastHashMap<ValueId, ValueId>,
    st: &mut RegionFoldState,
) -> Option<ValueId> {
    let (ra, rb) = (resolve_alias(aliases, a), resolve_alias(aliases, b));
    if st.non_neg_zero.contains(&ra) || st.non_neg_zero.contains(&rb) {
        st.non_neg_zero.insert(out);
    }
    let ok = |cand: ValueId| st.reg_vals.contains(&cand) && same_edge_type(src, cand, out);
    let fold_rb = is_const_neg_zero(&st.consts, rb)
        || ((allow_zero || st.non_neg_zero.contains(&ra)) && is_const_zero(&st.consts, rb));
    if fold_rb && ok(ra) {
        return Some(ra);
    }
    let fold_ra = is_const_neg_zero(&st.consts, ra)
        || ((allow_zero || st.non_neg_zero.contains(&rb)) && is_const_zero(&st.consts, ra));
    (fold_ra && ok(rb)).then_some(rb)
}
