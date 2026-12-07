//! Saturating parameter-bit helpers, multi-owner closure-capture sets, and
//! higher-order collection operand carry rules (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BoundaryItem, DeclId, DisplayExpr, Expr, ExprId, IndexKey};

use super::analyze::TaintBuilder;
use super::lattice::TaintSet;
use super::sink_unresolved::MappedArgSlot;
use super::sink_val::ParamFnCallArg;
use super::sinks::{TaintViolation, TaintViolationKind, make_sink_violation};
use super::transfer::{TaintVal, is_domain_taint_method};
use super::{E_TAINT_INVALID_FACET, TaintSummary};

/// Maps callable parameter index `idx` to its `u64` summary mask bit, saturating
/// all slots `>= 63` onto bit 63 so wide callables fail closed without dropping taint.
#[inline]
#[must_use]
pub(super) const fn param_bit(idx: usize) -> u64 {
    if idx < 63 { 1u64 << idx } else { 1u64 << 63 }
}

/// Returns a bitmask with bits set for all `count` parameter slots (saturating
/// into bit 63 when `count >= 64`).
#[inline]
#[must_use]
pub(super) const fn all_params_mask(count: usize) -> u64 {
    if count == 0 {
        0
    } else if count >= 64 {
        u64::MAX
    } else {
        (1u64 << count) - 1
    }
}

/// Compact `Copy` multi-owner captured-parameter summary supporting up to 4
/// distinct enclosing callables with fail-closed ancestor saturation beyond 4.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct OuterCaptures {
    pub(super) slots: [Option<(u32, u64)>; 4],
    pub(super) saturated: bool,
}

impl OuterCaptures {
    pub(super) const EMPTY: Self = Self {
        slots: [None; 4],
        saturated: false,
    };

    #[inline]
    #[must_use]
    pub(super) const fn is_empty(self) -> bool {
        !self.saturated && self.slots[0].is_none()
    }

    #[inline]
    #[must_use]
    pub(super) const fn single(owner: u32, mask: u64) -> Self {
        if mask == 0 {
            Self::EMPTY
        } else {
            Self {
                slots: [Some((owner, mask)), None, None, None],
                saturated: false,
            }
        }
    }

    #[inline]
    #[must_use]
    pub(super) const fn add_owner(mut self, owner: u32, mask: u64) -> Self {
        if mask == 0 {
            return self;
        }
        let mut i = 0;
        while i < 4 {
            match self.slots[i] {
                Some((o, m)) if o == owner => {
                    self.slots[i] = Some((o, m | mask));
                    return self;
                }
                None => {
                    self.slots[i] = Some((owner, mask));
                    return self;
                }
                _ => {}
            }
            i += 1;
        }
        self.saturated = true;
        self
    }

    #[inline]
    #[must_use]
    pub(super) const fn join(mut self, other: Self) -> Self {
        self.saturated |= other.saturated;
        let mut i = 0;
        while i < 4 {
            if let Some((o, m)) = other.slots[i] {
                self = self.add_owner(o, m);
            }
            i += 1;
        }
        self
    }

    /// Splits captured entries belonging to `caller` into a local `param_mask`
    /// while preserving all remaining outer owners and `saturated`.
    #[inline]
    #[must_use]
    pub(super) const fn split_for_caller(self, caller: Option<u32>) -> (u64, Self) {
        let mut matched = 0u64;
        let mut rem = Self {
            slots: [None; 4],
            saturated: self.saturated,
        };
        let mut i = 0;
        while i < 4 {
            if let Some((o, m)) = self.slots[i] {
                match caller {
                    Some(c) if c == o => matched |= m,
                    _ => rem = rem.add_owner(o, m),
                }
            }
            i += 1;
        }
        (matched, rem)
    }
}

/// Returns the operand taint that a collection HOF may pass through directly
/// to its result independent of the callback's return value:
/// - `find`, `sortBy`, `sort`, `reduce` return receiver elements directly
///   (e.g., `find` returns a matching element; `sortBy`/`sort` return reordered
///   elements; `reduce` returns the sole element on a 1-element list without
///   invoking the callback).
/// - `fold`, `foldl`, `foldr`, `scan` return the initial accumulator `extra`
///   directly on an empty list (and `scan` always includes `extra` first).
/// - Element-transforming combinators (`map`, `flatMap`, `any`, `all`) emit
///   only callback outputs while preserving `recv.domain` separately.
#[must_use]
pub(super) const fn carried_operand(m: &str, recv: TaintVal, extra: TaintVal) -> TaintVal {
    if matches!(m.as_bytes(), b"find" | b"sortBy" | b"sort" | b"reduce") {
        recv
    } else if matches!(m.as_bytes(), b"fold" | b"foldl" | b"foldr" | b"scan") {
        TaintVal {
            val: extra.effective(),
            domain: extra.domain,
            secret: extra.secret,
            param_mask: extra.param_mask,
            outer: extra.outer,
        }
    } else {
        TaintVal::CLEAN
    }
}

/// Returns the operand taint that remains unsanitized even when a `@sanitizer`
/// function is supplied as a predicate, key function, or fold combiner.
#[must_use]
pub(super) fn carried_for_sanitizer_hof(
    mname: &str,
    arg_pos: usize,
    arg_label: Option<SymId>,
    interner: &Interner,
    recv: TaintVal,
    extra: TaintVal,
) -> TaintVal {
    if is_domain_taint_method(mname) {
        let is_rekey_val_cb = matches!(mname, "rekey" | "reindex")
            && match arg_label.and_then(|s| interner.resolve(s)) {
                Some("val" | "value" | "valFn") => true,
                Some("key" | "keyFn") => false,
                _ => arg_pos > 0,
            };
        if is_rekey_val_cb {
            TaintVal::CLEAN
        } else {
            recv
        }
    } else {
        carried_operand(mname, recv, extra)
    }
}

/// Appends key expressions and boundary expressions of an `IndexedDef` to `out`.
pub(super) fn push_indexed_extra_exprs(
    keys: &[IndexKey],
    boundaries: &[BoundaryItem],
    out: &mut Vec<ExprId>,
) {
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => out.push(iter),
            IndexKey::Expr { expr, .. } => out.push(expr),
        }
    }
    for b in boundaries {
        for k in &b.keys {
            match *k {
                IndexKey::Bound { iter, .. } => out.push(iter),
                IndexKey::Expr { expr, .. } => out.push(expr),
            }
        }
        out.push(b.value);
    }
}

pub(super) fn make_invalid_facet_violation(span: Span) -> TaintViolation {
    let diag = DiagDoc::error(
        E_TAINT_INVALID_FACET,
        span,
        "taint lattice capacity exceeded or invalid taint facet label; failed closed to top taint",
    );
    TaintViolation {
        kind: TaintViolationKind::InvalidFacet,
        actual: TaintSet::TOP,
        expected_max: TaintSet::CLEAN,
        span,
        boundary_span: None,
        diag,
    }
}

pub(super) fn hof_callback_arg_taints(
    mname: &str,
    recv: TaintSet,
    extra: TaintSet,
) -> Vec<TaintSet> {
    match mname {
        "fold" | "foldl" | "scan" => vec![extra, recv, recv],
        "foldr" => vec![recv, extra, recv.join(extra)],
        _ => vec![recv, recv],
    }
}

pub(super) fn hof_callback_pmask(
    mname: &str,
    cb: &TaintSummary,
    recv_val: TaintVal,
    extra_val: TaintVal,
) -> u64 {
    let pick = |flag: bool, mask: u64| if flag { mask } else { 0 };
    match mname {
        "fold" | "foldl" | "scan" => {
            pick(cb.param_flows_to_return(0), extra_val.param_mask)
                | pick(
                    cb.param_flows_to_return(1) || cb.param_flows_to_return(2),
                    recv_val.param_mask,
                )
        }
        "foldr" => {
            pick(cb.param_flows_to_return(0), recv_val.param_mask)
                | pick(cb.param_flows_to_return(1), extra_val.param_mask)
                | pick(
                    cb.param_flows_to_return(2),
                    recv_val.param_mask | extra_val.param_mask,
                )
        }
        _ => pick(
            cb.param_flows_to_return(0) || cb.param_flows_to_return(1),
            recv_val.param_mask,
        ),
    }
}

pub(super) fn gather_call_arg(
    arg: &ParamFnCallArg,
    slots: &[MappedArgSlot],
    default_span: Span,
) -> (Option<SymId>, TaintVal, Option<ExprId>, Span) {
    let mut tv = TaintVal::from_set(arg.taint, TaintSet::CLEAN);
    let mut expr = None;
    let mut span = default_span;
    for p in 0..63 {
        if (arg.param_mask >> p) & 1 != 0
            && let Some(slot) = slots.get(p)
        {
            tv = tv.join(slot.val);
            if expr.is_none() {
                expr = slot.expr;
                span = slot.span;
            }
        }
    }
    if (arg.param_mask >> 63) & 1 != 0 && slots.len() > 63 {
        for slot in &slots[63..] {
            tv = tv.join(slot.val);
            if expr.is_none() {
                expr = slot.expr;
                span = slot.span;
            }
        }
    }
    (arg.label, tv, expr, span)
}

pub(super) fn is_non_flow_leaf(expr: Option<&Expr>) -> bool {
    matches!(
        expr,
        None | Some(
            Expr::Int(_)
                | Expr::Rat(_)
                | Expr::Float(_)
                | Expr::String(_)
                | Expr::Bool(_)
                | Expr::Atom(_)
                | Expr::This
                | Expr::Unary { .. }
                | Expr::Binary { .. }
                | Expr::Range { .. }
                | Expr::StringInterp { .. }
                | Expr::Is { .. }
                | Expr::ParBool { .. }
                | Expr::Display(DisplayExpr::Empty)
                | Expr::Error
        )
    )
}

impl TaintBuilder<'_> {
    pub(super) fn register_bind_aliases(&mut self, did: DeclId, primary: Option<DefId>, nid: u32) {
        for &def_id in self.resolved.decl_all_defs(did) {
            if Some(def_id) == primary {
                continue;
            }
            self.value_bind_nodes.insert(def_id, nid);
            if let Some(p) = primary {
                self.bind_alias_defs.entry(p).or_default().push(def_id);
            }
        }
    }

    pub(super) fn record_value_bind_taint(&mut self, primary: DefId, tv: TaintVal) {
        self.record_def_var_taint(primary, tv);
        if let Some(aliases) = self.bind_alias_defs.get(&primary).cloned() {
            for alias in aliases {
                self.record_def_var_taint(alias, tv);
            }
        }
    }

    pub(super) fn record_def_outer_capture(&mut self, def_id: DefId, cap: OuterCaptures) {
        if cap.is_empty() {
            return;
        }
        let prev = self
            .def_outer_pmask
            .get(&def_id)
            .copied()
            .unwrap_or(OuterCaptures::EMPTY);
        let joined = prev.join(cap);
        if joined != prev {
            self.def_outer_pmask.insert(def_id, joined);
            if let Some(readers) = self.def_readers.get(&def_id) {
                self.dirty_nodes.extend(readers.iter().copied());
            }
        }
    }

    pub(super) fn is_ancestor_of(&self, anc: u32, mut node: u32) -> bool {
        let mut steps = 0usize;
        while steps < self.node_parent.len() {
            let Some(p) = self.node_parent.get(node as usize).copied().flatten() else {
                return false;
            };
            if p == anc {
                return true;
            }
            node = p;
            steps += 1;
        }
        false
    }

    pub(super) fn apply_captured_outer(&self, callee_nid: usize, dst: &mut TaintVal) {
        let cap = self
            .node_captured_pmask
            .get(callee_nid)
            .copied()
            .unwrap_or(OuterCaptures::EMPTY);
        if cap.is_empty() {
            return;
        }
        let (matched, rem) = cap.split_for_caller(self.cur_eval_nid);
        dst.param_mask |= matched;
        if cap.saturated
            && let Some(cur) = self.cur_eval_nid
            && self.is_ancestor_of(cur, callee_nid as u32)
        {
            dst.param_mask |= all_params_mask(self.nodes[cur as usize].params.len());
        }
        dst.outer = dst.outer.join(rem);
    }

    pub(super) fn saturate_ancestor_sink_masks(&mut self) {
        let mut cur = self.cur_eval_nid;
        let mut steps = 0usize;
        while let Some(nid) = cur
            && steps < self.node_parent.len()
        {
            let idx = nid as usize;
            let all = all_params_mask(self.nodes[idx].params.len());
            if Some(nid) == self.cur_eval_nid {
                self.cur_sink_pmask |= all;
            }
            if let Some(mask) = self.node_sink_pmask.get_mut(idx)
                && (*mask | all) != *mask
            {
                *mask |= all;
                self.dirty_nodes.push(idx);
            }
            cur = self.node_parent.get(idx).copied().flatten();
            steps += 1;
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "sink callback checker validates clean argument slots and preserves receiver taint"
    )]
    pub(super) fn eval_hof_sink_cb(
        &mut self,
        name: &str,
        span: Span,
        recv_val: TaintVal,
        extra_val: TaintVal,
        cb_arg_taints: &[TaintSet],
        carried_secret: TaintSet,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        if let Some(sink) = self.config.find_sink(name, false).cloned() {
            if (0..cb_arg_taints.len()).any(|s| sink.demands_clean_arg(s, None)) {
                self.record_sink_demand(recv_val);
                self.record_sink_demand(extra_val);
            }
            if let Some(vs) = violations {
                for (slot, &actual) in cb_arg_taints.iter().enumerate() {
                    if sink.demands_clean_arg(slot, None)
                        && !self.lattice.le(actual, TaintSet::CLEAN)
                    {
                        vs.push(make_sink_violation(
                            &sink,
                            slot,
                            actual,
                            span,
                            &self.lattice,
                        ));
                    }
                }
            }
        }
        TaintVal {
            val: recv_val.val.join(extra_val.effective()),
            domain: recv_val.domain.join(extra_val.domain),
            secret: carried_secret,
            param_mask: recv_val.param_mask | extra_val.param_mask,
            outer: recv_val.outer.join(extra_val.outer),
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "HOF value combiner joins callback output and carried receiver/init taint"
)]
pub(super) fn combine_hof_value(
    mname: &str,
    recv_val: TaintVal,
    extra_val: TaintVal,
    cb: &TaintSummary,
    cb_out_taint: TaintSet,
    carried_secret: TaintSet,
    cb_pmask: u64,
    outer: OuterCaptures,
) -> TaintVal {
    let carry = carried_operand(mname, recv_val, extra_val);
    TaintVal {
        val: cb_out_taint.join(carry.val),
        domain: recv_val
            .domain
            .join(cb.domain_taint)
            .join(extra_val.domain)
            .join(carry.domain),
        secret: carried_secret.join(cb.secret_taint).join(carry.secret),
        param_mask: cb_pmask | carry.param_mask,
        outer: outer.join(carry.outer),
    }
}
