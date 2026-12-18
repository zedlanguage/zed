//! Phase-1 §9.2 `O(|V| + |E|)` canonical algebraic `PrimOp` simplification pass.
//!
//! Simplifies redundant derived and scalar operations (`x + 0`, `x * 1`, `x * 0`,
//! `x - x`, `x & 0`, `x | 0`, `x ^ 0`, `x ^ x`, `!!b`, `neg(neg(x))`, `~~x`,
//! `abs(abs(x))`, self-idempotent `Gamma` `min(x, x)`/`max(x, x)`, `str ++ ""`,
//! `arr ++ []`, `bytes ++ b""`, and identity casts) in one linear pass while
//! strictly respecting `@cryptosafe`, IEEE 754 `f64`/`f32` `-0.0`/NaN rules,
//! RVSDG region closure, and Perceus RC balance.
//!
//! Strictly disjoint from `bounds_elim`, `small_array_sroa`, `cse_record_len`,
//! `gamma_hoist_sink`, `demanded_bits`, `inline*`, and `stream_fuse*`.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_num::Int;
use zed_zir::{
    ConstId, ConstVal, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirError,
    ZirModule, ZirType, validate_module,
};

use crate::wave_o8_util::compute_region_preorder_and_crypto;

/// Summary counters returned by [`canon_primops`] and [`canon_primops_validated`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PrimopCanonReport {
    /// Total algebraic/identity rewrites applied across non-`@cryptosafe` regions.
    pub rewrites: usize,
    /// Nodes eliminated by forwarding their output to an existing in-region value.
    pub nodes_eliminated: usize,
    /// Nodes folded in place into a `Const` (`x * 0`, `x - x`, `x & 0`, `x < x`).
    pub nodes_folded_to_const: usize,
    /// Self-idempotent 2-branch `Gamma` nodes (`min(x, x)` / `max(x, x)`) collapsed.
    pub gammas_collapsed: usize,
    /// `@cryptosafe` regions skipped fail-closed.
    pub cryptosafe_skipped: usize,
}

impl PrimopCanonReport {
    /// Returns `true` if the pass modified the module.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.rewrites > 0
    }
}

struct PassState {
    repl: Vec<Option<ValueId>>,
    const_id: Vec<Option<ConstId>>,
    empty_arr: Vec<bool>,
    empty_bytes: Vec<bool>,
    unary_src: Vec<Option<(PrimOp, ValueId)>>,
    int_zero: Option<ConstId>,
    bool_c: [Option<ConstId>; 2],
}

impl PassState {
    fn new(v_len: usize) -> Self {
        Self {
            repl: vec![None; v_len],
            const_id: vec![None; v_len],
            empty_arr: vec![false; v_len],
            empty_bytes: vec![false; v_len],
            unary_src: vec![None; v_len],
            int_zero: None,
            bool_c: [None, None],
        }
    }

    fn resolve(&mut self, mut vid: ValueId) -> ValueId {
        while let Some(next) = self.repl.get(vid.index()).copied().flatten() {
            if next == vid {
                break;
            }
            if let Some(nn) = self.repl.get(next.index()).copied().flatten() {
                self.repl[vid.index()] = Some(nn);
            }
            vid = next;
        }
        vid
    }

    fn int_zero(&mut self, m: &mut ZirModule) -> ConstId {
        *self
            .int_zero
            .get_or_insert_with(|| m.consts.push(ConstVal::Int(Int::from(0i64))))
    }

    fn bool_const(&mut self, m: &mut ZirModule, v: bool) -> ConstId {
        *self.bool_c[usize::from(v)].get_or_insert_with(|| m.consts.push(ConstVal::Bool(v)))
    }
}

enum Action {
    Replace { target: ValueId, gamma: bool },
    FoldIntZero,
    FoldBool(bool),
}

/// Canonicalizes algebraic `PrimOp` identities across `module` in strictly
/// iterative `O(|V| + |E|)` time, validating ZIR before and after mutation.
///
/// # Errors
/// Returns [`ZirError`] if the module fails structural validation.
pub fn canon_primops(module: &mut ZirModule) -> Result<PrimopCanonReport, ZirError> {
    validate_module(module)?;
    let report = canon_primops_validated(module);
    if report.changed() {
        validate_module(module)?;
    }
    Ok(report)
}

/// Canonicalizes algebraic `PrimOp` identities on an already-validated `ZirModule`
/// in strictly iterative `O(|V| + |E|)` time.
pub fn canon_primops_validated(module: &mut ZirModule) -> PrimopCanonReport {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut st = PassState::new(module.values.len());
    let mut report = PrimopCanonReport::default();
    for &rid in &preorder {
        if in_crypto[rid.index()] {
            report.cryptosafe_skipped += 1;
        } else {
            canon_region(module, rid, &mut st, &mut report);
        }
    }
    if report.nodes_eliminated > 0 {
        let mut batch = crate::laws::index::RewriteBatch::new(module, 0);
        if let Ok(c) = crate::laws::compact::compact_module(module, &mut batch) {
            *module = c;
        }
    }
    if report.changed() {
        module.ddg_ranks.clear();
    }
    report
}

fn canon_region(
    module: &mut ZirModule,
    rid: RegionId,
    st: &mut PassState,
    report: &mut PrimopCanonReport,
) {
    let nids = module
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    let mut removed = Vec::with_capacity(nids.len());
    for &nid in &nids {
        if let Some(range) = module
            .nodes
            .get(nid)
            .and_then(|n| n.inputs.checked_range(module.value_pool.len()))
        {
            for slot in &mut module.value_pool[range] {
                *slot = st.resolve(*slot);
            }
        }
        let act = analyze_node(module, rid, nid, st);
        removed.push(apply_action(module, nid, act, st, report));
    }
    if let Some(reg) = module.regions.get_mut(rid) {
        for rv in &mut reg.results {
            *rv = st.resolve(*rv);
        }
        let mut rem = removed.into_iter();
        reg.nodes.retain(|_| !rem.next().unwrap_or(false));
    }
}

fn analyze_node(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    st: &mut PassState,
) -> Option<Action> {
    let node = *module.nodes.get(nid)?;
    let outs = module.node_outputs(nid)?;
    if outs.len() != 1 {
        return None;
    }
    let (out, ins) = (outs[0], module.node_inputs(nid)?);
    match node.kind {
        NodeKind::Const(cid) => {
            st.const_id[out.index()] = Some(cid);
            None
        }
        NodeKind::Gamma { branches } => collapse_gamma(module, branches, ins),
        NodeKind::Prim(op) => analyze_prim(module, rid, op, ins, out, st),
        _ => None,
    }
}

fn analyze_prim(
    module: &ZirModule,
    rid: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    out: ValueId,
    st: &mut PassState,
) -> Option<Action> {
    if ins.is_empty() {
        if matches!(op, PrimOp::ArrayMake | PrimOp::SeqMake) {
            st.empty_arr[out.index()] = true;
        } else if op == PrimOp::BytesMake {
            st.empty_bytes[out.index()] = true;
        }
        return None;
    }
    if ins.len() == 1 {
        let a = ins[0];
        if let Some(act) = simplify_unary(module, rid, op, a, st) {
            return Some(act);
        }
        if matches!(
            op,
            PrimOp::Not
                | PrimOp::Neg
                | PrimOp::BitNot
                | PrimOp::Abs
                | PrimOp::StrNfc
                | PrimOp::StrNfd
                | PrimOp::StrNfkc
                | PrimOp::StrNfkd
        ) {
            st.unary_src[out.index()] = Some((op, a));
        }
        return None;
    }
    if ins.len() == 2 {
        return simplify_binary(module, op, ins[0], ins[1], out, st);
    }
    None
}

fn simplify_unary(
    module: &ZirModule,
    rid: RegionId,
    op: PrimOp,
    a: ValueId,
    st: &PassState,
) -> Option<Action> {
    let id_cast = matches!(
        (op, val_ty(module, a)),
        (PrimOp::CastToInt, Some(ZirType::Int))
            | (PrimOp::CastToF64, Some(ZirType::F64))
            | (PrimOp::CastToF32, Some(ZirType::F32))
            | (PrimOp::CastToStr, Some(ZirType::Str))
    );
    if id_cast {
        return Some(Action::Replace {
            target: a,
            gamma: false,
        });
    }
    let (inner_op, inner_val) = st.unary_src.get(a.index()).copied().flatten()?;
    let same_reg = module
        .values
        .get(inner_val)
        .is_some_and(|v| v.region == rid);
    match (op, inner_op) {
        (PrimOp::Not, PrimOp::Not)
        | (PrimOp::Neg, PrimOp::Neg)
        | (PrimOp::BitNot, PrimOp::BitNot)
            if same_reg =>
        {
            Some(Action::Replace {
                target: inner_val,
                gamma: false,
            })
        }
        (PrimOp::Abs, PrimOp::Abs)
        | (PrimOp::StrNfc, PrimOp::StrNfc)
        | (PrimOp::StrNfd, PrimOp::StrNfd)
        | (PrimOp::StrNfkc, PrimOp::StrNfkc)
        | (PrimOp::StrNfkd, PrimOp::StrNfkd) => Some(Action::Replace {
            target: a,
            gamma: false,
        }),
        _ => None,
    }
}

fn simplify_binary(
    module: &ZirModule,
    op: PrimOp,
    a: ValueId,
    b: ValueId,
    out: ValueId,
    st: &PassState,
) -> Option<Action> {
    let out_ty = val_ty(module, out);
    if matches!(out_ty, Some(ZirType::Int)) {
        return simplify_int_bin(module, op, a, b, st);
    }
    if matches!(out_ty, Some(ZirType::Bool)) {
        return simplify_bool_cmp(module, op, a, b, val_ty(module, a), st);
    }
    let is_empty = |v: ValueId| match op {
        PrimOp::Add if matches!(out_ty, Some(ZirType::Str)) => is_empty_str(module, v, st),
        PrimOp::ArrayConcat | PrimOp::SeqConcat => st.empty_arr[v.index()],
        PrimOp::BytesConcat => is_empty_bytes(module, v, st),
        _ => false,
    };
    if is_empty(b) {
        Some(Action::Replace {
            target: a,
            gamma: false,
        })
    } else if is_empty(a) {
        Some(Action::Replace {
            target: b,
            gamma: false,
        })
    } else {
        None
    }
}

fn simplify_int_bin(
    module: &ZirModule,
    op: PrimOp,
    a: ValueId,
    b: ValueId,
    st: &PassState,
) -> Option<Action> {
    let (ca, cb) = (const_int(module, a, st), const_int(module, b, st));
    let rep = |target| {
        Some(Action::Replace {
            target,
            gamma: false,
        })
    };
    match op {
        PrimOp::Add | PrimOp::BitOr if cb == Some(0) => rep(a),
        PrimOp::Add | PrimOp::BitOr if ca == Some(0) => rep(b),
        PrimOp::BitOr | PrimOp::BitAnd if a == b => rep(a),
        PrimOp::Sub | PrimOp::Shl | PrimOp::Shr if cb == Some(0) => rep(a),
        PrimOp::Sub | PrimOp::BitXor if a == b => Some(Action::FoldIntZero),
        PrimOp::BitXor if cb == Some(0) => rep(a),
        PrimOp::BitXor if ca == Some(0) => rep(b),
        PrimOp::Mul | PrimOp::BitAnd if ca == Some(0) || cb == Some(0) => Some(Action::FoldIntZero),
        PrimOp::Mul | PrimOp::Div if cb == Some(1) => rep(a),
        PrimOp::Mul if ca == Some(1) => rep(b),
        _ => None,
    }
}

fn simplify_bool_cmp(
    module: &ZirModule,
    op: PrimOp,
    a: ValueId,
    b: ValueId,
    a_ty: Option<&ZirType>,
    st: &PassState,
) -> Option<Action> {
    let (ba, bb) = (const_bool(module, a, st), const_bool(module, b, st));
    let rep = |target| {
        Some(Action::Replace {
            target,
            gamma: false,
        })
    };
    let refl = matches!(
        a_ty,
        Some(ZirType::Int | ZirType::Bool | ZirType::Str | ZirType::Bytes)
    );
    match op {
        PrimOp::And if bb == Some(true) || a == b => rep(a),
        PrimOp::And if ba == Some(true) => rep(b),
        PrimOp::And if ba == Some(false) || bb == Some(false) => Some(Action::FoldBool(false)),
        PrimOp::Or if bb == Some(false) || a == b => rep(a),
        PrimOp::Or if ba == Some(false) => rep(b),
        PrimOp::Or if ba == Some(true) || bb == Some(true) => Some(Action::FoldBool(true)),
        PrimOp::Xor if bb == Some(false) => rep(a),
        PrimOp::Xor if ba == Some(false) => rep(b),
        PrimOp::Xor if a == b => Some(Action::FoldBool(false)),
        PrimOp::Eq | PrimOp::Le | PrimOp::Ge if a == b && refl => Some(Action::FoldBool(true)),
        PrimOp::Ne | PrimOp::Lt | PrimOp::Gt if a == b && refl => Some(Action::FoldBool(false)),
        _ => None,
    }
}

fn collapse_gamma(module: &ZirModule, branches: IdSpan, ins: &[ValueId]) -> Option<Action> {
    let brs = module.gamma_branches(branches)?;
    if brs.len() != 2 || ins.len() < 2 {
        return None;
    }
    let s0 = pure_param_slot(module, brs[0])?;
    let s1 = pure_param_slot(module, brs[1])?;
    (s0 == s1)
        .then(|| ins.get(s0 + 1).copied())
        .flatten()
        .map(|target| Action::Replace {
            target,
            gamma: true,
        })
}

fn pure_param_slot(module: &ZirModule, rid: RegionId) -> Option<usize> {
    let reg = module.regions.get(rid)?;
    if reg.results.len() != 1 {
        return None;
    }
    let impure = reg.nodes.iter().any(|&nid| {
        module.nodes.get(nid).is_none_or(|n| {
            matches!(
                n.kind,
                NodeKind::PortCall { .. }
                    | NodeKind::Apply { .. }
                    | NodeKind::ElseHandle { .. }
                    | NodeKind::Theta { .. }
                    | NodeKind::Gamma { .. }
                    | NodeKind::ParFork { .. }
                    | NodeKind::DagSchedule { .. }
            )
        })
    });
    if impure {
        return None;
    }
    match module.values.get(reg.results[0])?.origin {
        ValueOrigin::RegionParam { region, index } if region == rid => Some(index as usize),
        ValueOrigin::NodeOutput { node, .. } => match module.nodes.get(node)?.kind {
            NodeKind::LoadParam { index } => Some(index as usize),
            _ => None,
        },
        _ => None,
    }
}

fn apply_action(
    module: &mut ZirModule,
    nid: NodeId,
    act: Option<Action>,
    st: &mut PassState,
    report: &mut PrimopCanonReport,
) -> bool {
    let (Some(act), Some(out)) = (
        act,
        module.node_outputs(nid).and_then(|o| o.first().copied()),
    ) else {
        return false;
    };
    match act {
        Action::Replace { target, gamma } => {
            st.repl[out.index()] = Some(target);
            report.rewrites += 1;
            report.nodes_eliminated += 1;
            report.gammas_collapsed += usize::from(gamma);
            true
        }
        Action::FoldIntZero | Action::FoldBool(_) => {
            let cid = match act {
                Action::FoldIntZero => st.int_zero(module),
                Action::FoldBool(v) => st.bool_const(module, v),
                Action::Replace { .. } => return false,
            };
            if let Some(node) = module.nodes.get_mut(nid) {
                node.kind = NodeKind::Const(cid);
                node.inputs = IdSpan::EMPTY;
                st.const_id[out.index()] = Some(cid);
                report.rewrites += 1;
                report.nodes_folded_to_const += 1;
            }
            false
        }
    }
}

fn val_ty(module: &ZirModule, vid: ValueId) -> Option<&ZirType> {
    module.edge_fact(vid).map(|f| &f.ty)
}

fn const_val_of<'a>(m: &'a ZirModule, vid: ValueId, st: &PassState) -> Option<&'a ConstVal> {
    m.const_val(st.const_id.get(vid.index()).copied().flatten()?)
}
fn const_int(m: &ZirModule, vid: ValueId, st: &PassState) -> Option<i128> {
    match const_val_of(m, vid, st)? {
        ConstVal::Int(n) => n.to_i128(),
        _ => None,
    }
}
fn const_bool(m: &ZirModule, vid: ValueId, st: &PassState) -> Option<bool> {
    match const_val_of(m, vid, st)? {
        ConstVal::Bool(b) => Some(*b),
        _ => None,
    }
}
fn is_empty_str(m: &ZirModule, vid: ValueId, st: &PassState) -> bool {
    matches!(const_val_of(m, vid, st), Some(ConstVal::Str(s)) if s.is_empty())
}
fn is_empty_bytes(m: &ZirModule, vid: ValueId, st: &PassState) -> bool {
    st.empty_bytes[vid.index()]
        || matches!(const_val_of(m, vid, st), Some(ConstVal::Bytes(b)) if b.is_empty())
}
