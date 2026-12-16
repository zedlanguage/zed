//! Higher-order collection operand carry rules, exact parameter-call argument
//! gathering, and multi-owner closure-capture helpers (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BoundaryItem, DeclId, DisplayExpr, Expr, ExprId, IndexKey};

use super::analyze::TaintBuilder;
use super::closure_env::{ClosureEnvArena, ClosureEnvMap, ParamFnCallArg, SlotSetId};
use super::lattice::TaintSet;
use super::outer_calls::CallChainMap;
use super::param_flow::ParamPathBind;
use super::param_mask::{OuterCaptures, ParamMask};
use super::sink_unresolved::{MappedArgSlot, ResolvedCallArg};
use super::sinks::{TaintViolation, TaintViolationKind, make_sink_violation};
use super::transfer::{TaintVal, is_domain_taint_method};
use super::{E_TAINT_INVALID_FACET, TaintSummary};

pub(super) struct HofCbCtx<'a> {
    pub(super) mname: &'a str,
    pub(super) recv_val: &'a TaintVal,
    pub(super) extra_val: &'a TaintVal,
    pub(super) cb_arg_taints: &'a [TaintSet],
    pub(super) carried_secret: TaintSet,
    pub(super) in_cs: bool,
    pub(super) summaries: &'a [TaintSummary],
    pub(super) param_paths: &'a FastHashMap<DefId, ParamPathBind>,
    pub(super) call_chains: &'a CallChainMap,
    pub(super) expr_vals: &'a DenseMap<u32, TaintVal>,
    pub(super) closure_envs: &'a ClosureEnvMap,
}

/// Maps callable parameter index `idx` to its legacy `u64` public summary bit.
#[inline]
#[must_use]
pub(super) const fn param_bit(idx: usize) -> u64 {
    if idx < 63 { 1u64 << idx } else { 1u64 << 63 }
}

/// Returns the operand taint that a collection HOF may pass through directly
/// to its result independent of the callback's return value:
/// - `find`, `sortBy`, `sort`, `reduce` return receiver elements directly.
/// - `fold`, `foldl`, `foldr`, `scan` return the initial accumulator `extra`
///   directly on an empty list (and `scan` always includes `extra` first).
/// - Element-transforming combinators (`map`, `flatMap`, `any`, `all`) emit
///   only callback outputs while preserving `recv.domain` separately.
#[must_use]
pub(super) fn carried_operand(m: &str, recv: &TaintVal, extra: &TaintVal) -> TaintVal {
    if matches!(
        m.as_bytes(),
        b"find"
            | b"findLast"
            | b"findAny"
            | b"findKey"
            | b"findEntry"
            | b"only"
            | b"minBy"
            | b"maxBy"
            | b"argMin"
            | b"argMax"
            | b"topK"
            | b"bottomK"
            | b"sortBy"
            | b"sort"
            | b"reduce"
    ) {
        recv.clone()
    } else if matches!(m.as_bytes(), b"fold" | b"foldl" | b"foldr" | b"scan") {
        TaintVal {
            val: extra.effective(),
            domain: extra.domain,
            secret: extra.secret,
            param_mask: extra.param_mask.clone(),
            outer: extra.outer.clone(),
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
    recv: &TaintVal,
    extra: &TaintVal,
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
            recv.clone()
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
    ret_mask: &ParamMask,
    recv_val: &TaintVal,
    extra_val: &TaintVal,
) -> ParamMask {
    let mut out = ParamMask::EMPTY;
    match mname {
        "fold" | "foldl" | "scan" => {
            if ret_mask.contains(0) {
                out.union_assign(&extra_val.param_mask);
            }
            if ret_mask.contains(1) || ret_mask.contains(2) {
                out.union_assign(&recv_val.param_mask);
            }
        }
        "foldr" => {
            if ret_mask.contains(0) || ret_mask.contains(2) {
                out.union_assign(&recv_val.param_mask);
            }
            if ret_mask.contains(1) || ret_mask.contains(2) {
                out.union_assign(&extra_val.param_mask);
            }
        }
        _ => {
            if ret_mask.contains(0) || ret_mask.contains(1) {
                out.union_assign(&recv_val.param_mask);
            }
        }
    }
    out
}

/// Resolves a recorded [`ParamFnCallArg`] against mapped caller `slots`,
/// preserving `pun_def`, `src_path`, and `carried_env` for nested HOF dispatch
/// (`R6-R9-U4`).
pub(super) fn gather_call_arg(
    arg: &ParamFnCallArg,
    slots: &[MappedArgSlot],
    default_span: Span,
) -> ResolvedCallArg {
    let mut tv = TaintVal::from_set(arg.taint, TaintSet::CLEAN);
    let mut matched_one: Option<&MappedArgSlot> = None;
    let mut match_count = 0usize;
    arg.param_mask.for_each_bit(|p| {
        if let Some(slot) = slots.get(p) {
            tv.join_in_place(&slot.val);
            if matched_one.is_none() {
                matched_one = Some(slot);
            }
            match_count += 1;
        }
    });
    let slot = if let Some(src) = matched_one {
        MappedArgSlot {
            expr: src.expr,
            pun_def: src.pun_def,
            src_path: if match_count == 1 {
                src.src_path.clone()
            } else {
                Vec::new()
            },
            val: tv,
            span: src.span,
            carried_env: if match_count == 1 {
                src.carried_env
            } else {
                None
            },
        }
    } else {
        MappedArgSlot::plain(None, None, tv, default_span)
    };
    ResolvedCallArg {
        label: arg.label,
        slot,
    }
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

    pub(super) fn record_value_bind_taint(&mut self, primary: DefId, tv: &TaintVal) {
        self.record_def_var_taint(primary, tv);
        if let Some(aliases) = self.bind_alias_defs.get(&primary).cloned() {
            for alias in aliases {
                self.record_def_var_taint(alias, tv);
            }
        }
    }

    pub(super) fn record_def_outer_capture(&mut self, def_id: DefId, cap: &OuterCaptures) {
        if cap.is_empty() {
            return;
        }
        let prev = self
            .def_outer_pmask
            .get(&def_id)
            .cloned()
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
        let Some(cap) = self.node_captured_pmask.get(callee_nid) else {
            return;
        };
        if cap.is_empty() {
            return;
        }
        let (matched, rem) = cap.split_for_caller(self.cur_eval_nid);
        dst.param_mask.union_assign(&matched);
        if !rem.is_empty() {
            dst.outer = dst.outer.join(&rem);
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
        recv_val: &TaintVal,
        extra_val: &TaintVal,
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
            param_mask: recv_val.param_mask.union(&extra_val.param_mask),
            outer: recv_val.outer.join(&extra_val.outer),
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "domain-taint combinator joins callback output into domain or value slot for rekey/reindex"
    )]
    pub(super) fn finish_domain_hof_val(
        &self,
        mname: &str,
        arg_pos: usize,
        arg_label: Option<SymId>,
        recv_val: &TaintVal,
        cb: &TaintSummary,
        cb_out_taint: TaintSet,
        carried_secret: TaintSet,
        cb_pmask: ParamMask,
        outer: OuterCaptures,
    ) -> TaintVal {
        let is_rekey_val_cb = matches!(mname, "rekey" | "reindex")
            && match arg_label.and_then(|s| self.interner.resolve(s)) {
                Some("val" | "value" | "valFn") => true,
                Some("key" | "keyFn") => false,
                _ => arg_pos > 0,
            };
        let (val, domain) = if is_rekey_val_cb {
            (
                recv_val.val.join(cb_out_taint),
                recv_val.domain.join(cb.domain_taint),
            )
        } else {
            (
                recv_val.val,
                recv_val.domain.join(cb_out_taint).join(cb.domain_taint),
            )
        };
        TaintVal {
            val,
            domain,
            secret: carried_secret.join(cb.secret_taint),
            param_mask: recv_val.param_mask.union(&cb_pmask),
            outer,
        }
    }
}

pub(super) fn synth_hof_slots(
    arena: &mut ClosureEnvArena,
    mname: &str,
    recv_val: &TaintVal,
    extra_val: &TaintVal,
    span: Span,
) -> SlotSetId {
    let elem = TaintVal {
        val: recv_val.val,
        domain: TaintSet::CLEAN,
        secret: recv_val.secret,
        param_mask: recv_val.param_mask.clone(),
        outer: recv_val.outer.clone(),
    };
    let mk = |val: TaintVal| MappedArgSlot {
        expr: None,
        pun_def: None,
        src_path: Vec::new(),
        val,
        span,
        carried_env: None,
    };
    let v = match mname {
        "fold" | "foldl" | "scan" => vec![mk(extra_val.clone()), mk(elem.clone()), mk(elem)],
        "foldr" => {
            let joined = elem.join(extra_val);
            vec![mk(elem), mk(extra_val.clone()), mk(joined)]
        }
        _ => vec![mk(elem.clone()), mk(elem)],
    };
    arena.alloc_slots(v)
}

#[expect(
    clippy::too_many_arguments,
    reason = "HOF value combiner joins callback output and carried receiver/init taint"
)]
pub(super) fn combine_hof_value(
    mname: &str,
    recv_val: &TaintVal,
    extra_val: &TaintVal,
    cb: &TaintSummary,
    cb_out_taint: TaintSet,
    carried_secret: TaintSet,
    cb_pmask: ParamMask,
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
        param_mask: cb_pmask.union(&carry.param_mask),
        outer: outer.join(&carry.outer),
    }
}
