//! Strictly `O(V + E)` causal-chain forest, memoized local-binding demand-cone
//! summaries, and diagnostic trace-chain reconstruction backing
//! [`super::demand_cone`] (`design/03-02 §2.6`, `design/03-06 §6.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, Expr, ExprId, ParBoolOp};

use super::EffectTable;
use super::demand_cone_keys::{DistinctKeyHit, DkSpan};
use super::demand_cone_own::OwnEffectSpec;
use super::par_bool_diag::{EffectSiteKind, OperandEffectTrace, TraceHop};

pub(super) struct FinishUnorderedStep {
    pub(super) parent_eid: ExprId,
    pub(super) operands: Vec<ExprId>,
    pub(super) own: Option<OwnEffectSpec>,
    pub(super) pred: ChainState,
}

pub(super) struct FinishParBoolStep {
    pub(super) par_eid: ExprId,
    pub(super) op: ParBoolOp,
    pub(super) live_operands: Vec<(usize, ExprId)>,
    pub(super) forced_targets: Vec<u32>,
    pub(super) pred_conflicted: bool,
}

pub(super) struct FinishBindStep {
    pub(super) def_ids: Vec<(DefId, SymId)>,
    pub(super) rhs_eid: ExprId,
    pub(super) rhs_span: Span,
    pub(super) after_targets: Vec<u32>,
    pub(super) exposed: bool,
}

pub(super) struct FinishPushStep {
    pub(super) val_eid: ExprId,
    pub(super) span: Span,
    pub(super) keypath_only: bool,
    pub(super) key_count: usize,
    pub(super) after_cone: ExprCone,
    pub(super) pred: ChainState,
}

pub(super) struct FinishBlockStep {
    pub(super) block_eid: ExprId,
    pub(super) has_tail: bool,
    pub(super) exposed_start: usize,
    pub(super) stmt_eff_start: usize,
}

/// Dense identifier for one direct external-effect site inside a checked body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct SiteId(pub(super) u32);

/// Compact causal-order summary of non-commuting external effect sites in an
/// expression's or binding's backward demand cone.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum ChainState {
    /// Zero non-commuting external effect sites in this cone.
    #[default]
    Empty,
    /// All non-commuting sites in this cone form a total causal chain ending at `SiteId`.
    Ordered(SiteId),
    /// An internal unordered conflict has already been reported inside this cone.
    Conflicted,
}

/// First unforced external-effect witness reachable from an expression or local
/// binding for cancellable `&&&`/`|||` checks (`O(1)` per binding).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ParHit {
    pub(super) site: SiteId,
    /// Local binding index through which this site was reached, if hoisted.
    pub(super) via_local: Option<u32>,
}

/// Bottom-up `O(1)`-sized demand-cone summary produced for every live expression.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct ExprCone {
    pub(super) chain: ChainState,
    pub(super) chain_via_local: Option<u32>,
    pub(super) par_write: Option<ParHit>,
    pub(super) par_order_dep_read: Option<ParHit>,
    pub(super) dk_span: DkSpan,
}

impl ExprCone {
    pub(super) const EMPTY: Self = Self {
        chain: ChainState::Empty,
        chain_via_local: None,
        par_write: None,
        par_order_dep_read: None,
        dk_span: DkSpan::EMPTY,
    };

    pub(super) fn is_empty(&self) -> bool {
        self.chain == ChainState::Empty
            && self.par_write.is_none()
            && self.par_order_dep_read.is_none()
            && self.dk_span.is_empty()
    }
}

/// Metadata for a single direct external-effect occurrence in the active body.
#[derive(Clone, Debug)]
pub(super) struct EffectSite {
    pub(super) span: Span,
    pub(super) kind: EffectSiteKind,
    pub(super) label: String,
    pub(super) chain_id: u32,
    pub(super) chain_pos: u32,
}

/// Memoized summary of one local binding declared inside the active body.
#[derive(Clone, Debug)]
pub(super) struct LocalBindSummary {
    pub(super) name: SymId,
    pub(super) rhs_eid: ExprId,
    pub(super) rhs_span: Span,
    pub(super) cone: ExprCone,
    /// Direct data-flow + `@after(...)` local-binding dependencies (`LocalIdx`).
    pub(super) deps: Vec<u32>,
}

/// Forest of causal chains over non-commuting external effect sites plus
/// memoized local-binding summaries for one function/method/lambda body.
#[derive(Default)]
pub(super) struct RegionState {
    pub(super) sites: Vec<EffectSite>,
    chain_tails: Vec<SiteId>,
    chain_parent_site: Vec<Option<SiteId>>,
    pub(super) locals: Vec<LocalBindSummary>,
    pub(super) local_by_def: FastHashMap<DefId, u32>,
    pub(super) local_by_rhs: FastHashMap<ExprId, u32>,
    pub(super) dk_hits: Vec<DistinctKeyHit>,
    pub(super) forced_stamp: Vec<u32>,
    pub(super) visit_stamp: Vec<u32>,
    pub(super) cur_stamp: u32,
}

impl RegionState {
    pub(super) fn new() -> Self {
        Self::default()
    }

    /// Allocates a new causal effect site ordered strictly after `pred`.
    pub(super) fn alloc_site(
        &mut self,
        span: Span,
        kind: EffectSiteKind,
        label: String,
        pred: ChainState,
    ) -> SiteId {
        let id = SiteId(u32::try_from(self.sites.len()).unwrap_or(u32::MAX));
        let (chain_id, chain_pos) = match pred {
            ChainState::Ordered(parent) => {
                let p = &self.sites[parent.0 as usize];
                let cid = p.chain_id;
                let next_pos = p.chain_pos.saturating_add(1);
                if self.chain_tails[cid as usize] == parent {
                    self.chain_tails[cid as usize] = id;
                    (cid, next_pos)
                } else {
                    let new_cid = u32::try_from(self.chain_tails.len()).unwrap_or(u32::MAX);
                    self.chain_tails.push(id);
                    self.chain_parent_site.push(Some(parent));
                    (new_cid, 0)
                }
            }
            ChainState::Empty | ChainState::Conflicted => {
                let new_cid = u32::try_from(self.chain_tails.len()).unwrap_or(u32::MAX);
                self.chain_tails.push(id);
                self.chain_parent_site.push(None);
                (new_cid, 0)
            }
        };
        self.sites.push(EffectSite {
            span,
            kind,
            label,
            chain_id,
            chain_pos,
        });
        id
    }

    /// Returns `true` iff `anc <= desc` in the causal chain forest (`O(1)` on chains).
    pub(super) fn is_ancestor(&self, anc: SiteId, desc: SiteId) -> bool {
        if anc == desc {
            return true;
        }
        let target_chain = self.sites[anc.0 as usize].chain_id;
        let target_pos = self.sites[anc.0 as usize].chain_pos;
        let mut cur = desc;
        loop {
            let s = &self.sites[cur.0 as usize];
            if s.chain_id == target_chain {
                return target_pos <= s.chain_pos;
            }
            let Some(parent) = self.chain_parent_site[s.chain_id as usize] else {
                return false;
            };
            cur = parent;
        }
    }

    /// Returns the lowest common causal ancestor of two sites in the chain
    /// forest (if any), strictly iteratively without recursion.
    pub(super) fn lca_site(&self, a: SiteId, b: SiteId) -> Option<SiteId> {
        let mut a_anc: Vec<(u32, SiteId, u32)> = Vec::new();
        let mut cur = a;
        loop {
            let s = &self.sites[cur.0 as usize];
            a_anc.push((s.chain_id, cur, s.chain_pos));
            let Some(parent) = self.chain_parent_site[s.chain_id as usize] else {
                break;
            };
            cur = parent;
        }
        let mut cur_b = b;
        loop {
            let s = &self.sites[cur_b.0 as usize];
            if let Some(&(_, a_site, a_pos)) = a_anc.iter().find(|&&(cid, _, _)| cid == s.chain_id)
            {
                return Some(if a_pos <= s.chain_pos { a_site } else { cur_b });
            }
            let parent = self.chain_parent_site[s.chain_id as usize]?;
            cur_b = parent;
        }
    }

    /// Appends one `#distinctKeys` hit into the arena and returns its 1-element handle.
    pub(super) fn push_dk_hit(&mut self, hit: DistinctKeyHit) -> DkSpan {
        let start = u32::try_from(self.dk_hits.len()).unwrap_or(u32::MAX);
        self.dk_hits.push(hit);
        DkSpan { start, len: 1 }
    }

    /// Borrows the `#distinctKeys` slice referenced by `span`.
    pub(super) fn dk_slice(&self, span: DkSpan) -> &[DistinctKeyHit] {
        let start = span.start as usize;
        let end = start.saturating_add(span.len as usize);
        self.dk_hits.get(start..end).unwrap_or(&[])
    }

    /// Merges a batch of `#distinctKeys` spans in linear time per unique key,
    /// preserving all distinct keys and causally maximal hits per
    /// `(port, is_write, const_key)`.
    /// Merges two `#distinctKeys` spans via [`Self::merge_dk_spans_many`].
    pub(super) fn merge_dk_spans(&mut self, a: DkSpan, b: DkSpan) -> DkSpan {
        self.merge_dk_spans_many(&[a, b])
    }

    pub(super) fn merge_dk_spans_many(&mut self, spans: &[DkSpan]) -> DkSpan {
        let mut non_empty: Option<DkSpan> = None;
        let mut count_non_empty = 0usize;
        for &sp in spans {
            if !sp.is_empty() {
                if non_empty != Some(sp) {
                    count_non_empty += 1;
                }
                non_empty = Some(sp);
            }
        }
        if count_non_empty == 0 {
            return DkSpan::EMPTY;
        }
        if count_non_empty == 1 {
            return non_empty.unwrap_or(DkSpan::EMPTY);
        }
        let mut by_key: FastHashMap<(DefId, bool, Option<SymId>), Vec<DistinctKeyHit>> =
            FastHashMap::default();
        let mut keys_order: Vec<(DefId, bool, Option<SymId>)> = Vec::new();
        for &sp in spans {
            if sp.is_empty() {
                continue;
            }
            let s = sp.start as usize;
            let e = s.saturating_add(sp.len as usize).min(self.dk_hits.len());
            for idx in s..e {
                let hit = self.dk_hits[idx];
                let k = (hit.port_def, hit.is_write, hit.const_key);
                let bucket = by_key.entry(k).or_insert_with(|| {
                    keys_order.push(k);
                    Vec::new()
                });
                if bucket.iter().any(|m| self.is_ancestor(hit.site, m.site)) {
                    continue;
                }
                bucket.retain(|m| !self.is_ancestor(m.site, hit.site));
                bucket.push(hit);
            }
        }
        let start = u32::try_from(self.dk_hits.len()).unwrap_or(u32::MAX);
        let mut total = 0usize;
        for k in keys_order {
            if let Some(bucket) = by_key.remove(&k) {
                total += bucket.len();
                self.dk_hits.extend(bucket);
            }
        }
        let len = u32::try_from(total).unwrap_or(u32::MAX);
        DkSpan { start, len }
    }

    fn clone_dk_with_local(&mut self, span: DkSpan, lidx: u32) -> DkSpan {
        if span.is_empty() {
            return DkSpan::EMPTY;
        }
        let start = u32::try_from(self.dk_hits.len()).unwrap_or(u32::MAX);
        let mut hits: Vec<DistinctKeyHit> = self.dk_slice(span).to_vec();
        for hit in &mut hits {
            if hit.via_local.is_none() {
                hit.via_local = Some(lidx);
            }
        }
        let len = u32::try_from(hits.len()).unwrap_or(u32::MAX);
        self.dk_hits.extend(hits);
        DkSpan { start, len }
    }

    /// Registers a newly bound local variable with its memoized cone summary.
    pub(super) fn register_local(
        &mut self,
        def_id: DefId,
        name: SymId,
        rhs_eid: ExprId,
        rhs_span: Span,
        mut cone: ExprCone,
        deps: Vec<u32>,
    ) -> u32 {
        let idx = u32::try_from(self.locals.len()).unwrap_or(u32::MAX);
        if cone.chain != ChainState::Empty && cone.chain_via_local.is_none() {
            cone.chain_via_local = Some(idx);
        }
        if let Some(ref mut hit) = cone.par_write
            && hit.via_local.is_none()
        {
            hit.via_local = Some(idx);
        }
        if let Some(ref mut hit) = cone.par_order_dep_read
            && hit.via_local.is_none()
        {
            hit.via_local = Some(idx);
        }
        cone.dk_span = self.clone_dk_with_local(cone.dk_span, idx);
        self.locals.push(LocalBindSummary {
            name,
            rhs_eid,
            rhs_span,
            cone,
            deps,
        });
        self.local_by_def.insert(def_id, idx);
        self.local_by_rhs.insert(rhs_eid, idx);
        self.forced_stamp.push(0);
        self.visit_stamp.push(0);
        idx
    }

    /// Marks every local binding backward-reachable from `targets` along
    /// `data_deps U after_deps` as forced prior to an `@after(...)` barrier.
    pub(super) fn mark_forced_cone(&mut self, targets: &[u32]) -> u32 {
        self.cur_stamp = self.cur_stamp.wrapping_add(1).max(1);
        let stamp = self.cur_stamp;
        let mut stack: Vec<u32> = targets.to_vec();
        while let Some(idx) = stack.pop() {
            let slot = idx as usize;
            if slot >= self.forced_stamp.len() || self.forced_stamp[slot] == stamp {
                continue;
            }
            self.forced_stamp[slot] = stamp;
            stack.extend(self.locals[slot].deps.iter().copied());
        }
        stamp
    }

    /// Builds a structured [`OperandEffectTrace`] for rich diagnostic reporting.
    pub(super) fn build_trace(
        &self,
        operand_index: usize,
        operand_span: Span,
        site: SiteId,
        via_local: Option<u32>,
        interner: &Interner,
    ) -> OperandEffectTrace {
        let s = &self.sites[site.0 as usize];
        let mut hops = Vec::new();
        let mut binding_name = None;
        let mut binding_rhs_span = None;
        if let Some(lidx) = via_local
            && let Some(loc) = self.locals.get(lidx as usize)
        {
            let bname = interner.resolve(loc.name).unwrap_or("_").to_owned();
            hops.push(TraceHop {
                span: loc.rhs_span,
                desc: format!("unforced binding `{bname}`"),
            });
            binding_name = Some(bname);
            binding_rhs_span = Some(loc.rhs_span);
        }
        OperandEffectTrace {
            operand_index,
            operand_span,
            site_span: s.span,
            site_kind: s.kind,
            site_label: s.label.clone(),
            binding_name,
            binding_rhs_span,
            hops,
        }
    }
}

/// Extracts local-binding indices referenced by `@after(x, y, ...)` annotations.
pub(super) fn extract_after_local_targets(
    resolved: &ResolvedUnit,
    interner: &Interner,
    annots: &[Annot],
    local_by_def: &FastHashMap<DefId, u32>,
    out: &mut Vec<u32>,
) {
    for annot in annots {
        if interner.resolve(annot.name) != Some("after") {
            continue;
        }
        for arg in &annot.args {
            if let Some(val) = arg.value
                && let Some(Resolution::Single(def_id)) = resolved.expr_resolution(val)
                && let Some(&lidx) = local_by_def.get(def_id)
                && !out.contains(&lidx)
            {
                out.push(lidx);
            }
        }
    }
}

/// Formats a concise human-readable label for a direct external effect expression.
pub(super) fn describe_effect_expr(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    effects: &EffectTable,
) -> String {
    let Some(expr) = ast.expr(eid) else {
        return "external effect".to_owned();
    };
    match expr {
        Expr::Call { callee, .. } => {
            if let Some(Expr::Name(sym)) = ast.expr(*callee)
                && let Some(name) = interner.resolve(*sym)
            {
                return format!("call to `{name}`");
            }
            "external call".to_owned()
        }
        Expr::MethodCall { method, .. } | Expr::MutMethodCall { method, .. } => {
            format!(
                "method call `.{}()`",
                interner.resolve(*method).unwrap_or("method")
            )
        }
        Expr::Field { field, .. } | Expr::SafeField { field, .. } => {
            format!(
                "port field read `.{}`",
                interner.resolve(*field).unwrap_or("field")
            )
        }
        Expr::ReadFacet { facet, .. } => {
            format!(
                "port facet read `::{}`",
                interner.resolve(*facet).unwrap_or("facet")
            )
        }
        Expr::Name(sym) => format!("port read `{}`", interner.resolve(*sym).unwrap_or("port")),
        Expr::Index { receiver, .. } => match ast.expr(*receiver) {
            Some(Expr::Name(s)) => {
                format!(
                    "port index read `{}[...]`",
                    interner.resolve(*s).unwrap_or("port")
                )
            }
            _ => "port index read".to_owned(),
        },
        _ if effects.expr_writes_external(eid) => "external write".to_owned(),
        _ => "order-dependent external read".to_owned(),
    }
}
