//! Indexed unreachable-arm cover lookup for [`crate::MatchTracker`], avoiding
//! `O(n^2)` scans across large arm lists while preserving exact non-truncated
//! covering-arm reporting.

use std::collections::BTreeMap;

use zed_domains::Bound;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::{Carrier, CarrierMask};
use crate::dnf::{IntSet, normalize_dnf};
use crate::empty::EmptyEngine;
use crate::int_set::IntSpan;
use crate::union::intersect_branch_structural;
use crate::union_tracker_spans::extract_record_disc_tags;

type DiscRecordIndex = (SymId, FastHashMap<SymId, Vec<(usize, TypeId)>>);

/// Indexed storage of reachable unguarded arm covers for `O(log n + k)`
/// [`CoverIndex::find_covering`] queries.
pub(crate) struct CoverIndex {
    bare_atoms: FastHashMap<SymId, Vec<usize>>,
    payload_atoms: FastHashMap<SymId, Vec<(usize, TypeId)>>,
    int_points: BTreeMap<Int, Vec<usize>>,
    int_spans: BTreeMap<Bound, (Bound, usize)>,
    bool_arms: [Vec<usize>; 2],
    unit_arms: Vec<usize>,
    disc_records: Option<DiscRecordIndex>,
    general: Vec<(usize, TypeId, CarrierMask)>,
}

impl CoverIndex {
    pub(crate) fn new(disc_field: Option<SymId>) -> Self {
        Self {
            bare_atoms: FastHashMap::default(),
            payload_atoms: FastHashMap::default(),
            int_points: BTreeMap::new(),
            int_spans: BTreeMap::new(),
            bool_arms: [Vec::new(), Vec::new()],
            unit_arms: Vec::new(),
            disc_records: disc_field.map(|f| (f, FastHashMap::default())),
            general: Vec::new(),
        }
    }

    pub(crate) fn record(&mut self, arena: &TypeArena, arm_idx: usize, cov: TypeId) {
        match arena.get(cov) {
            Some(TypeNode::Atom(sym)) => {
                self.bare_atoms.entry(*sym).or_default().push(arm_idx);
            }
            Some(TypeNode::AtomPayload { tag, .. }) => {
                self.payload_atoms
                    .entry(*tag)
                    .or_default()
                    .push((arm_idx, cov));
            }
            Some(TypeNode::BoolLit(b)) => self.bool_arms[usize::from(*b)].push(arm_idx),
            Some(TypeNode::Unit) => self.unit_arms.push(arm_idx),
            Some(TypeNode::Int(dom)) => self.record_int(arena, arm_idx, cov, dom),
            _ => self.record_other(arena, arm_idx, cov),
        }
    }

    fn record_int(
        &mut self,
        arena: &TypeArena,
        arm_idx: usize,
        cov: TypeId,
        dom: &zed_domains::IntDomain,
    ) {
        if let Some(set) = dom.finite_set() {
            for x in set.iter() {
                self.int_points.entry(x.clone()).or_default().push(arm_idx);
            }
            return;
        }
        if dom.congruence().is_top()
            && let Some(sp) = IntSpan::from_interval(dom.interval())
            && !self.int_span_overlaps(&sp)
        {
            self.int_spans.insert(sp.lo, (sp.hi, arm_idx));
            return;
        }
        self.general.push((arm_idx, cov, arena.carriers(cov)));
    }

    fn int_span_overlaps(&self, sp: &IntSpan) -> bool {
        self.int_spans
            .range(..=sp.hi.clone())
            .next_back()
            .is_some_and(|(_, (hi, _))| *hi >= sp.lo)
    }

    fn record_other(&mut self, arena: &TypeArena, arm_idx: usize, cov: TypeId) {
        if let Some((disc_field, by_tag)) = &mut self.disc_records
            && let Some(tags) = extract_record_disc_tags(arena, cov, *disc_field)
        {
            for tag in tags {
                by_tag.entry(tag).or_default().push((arm_idx, cov));
            }
            return;
        }
        self.general.push((arm_idx, cov, arena.carriers(cov)));
    }

    /// Returns all recorded arm indices whose cover intersects `base_hit`,
    /// sorted ascending and deduplicated (exact, zero truncation).
    pub(crate) fn find_covering(&self, arena: &mut TypeArena, base_hit: TypeId) -> Vec<usize> {
        let mut out = Vec::new();
        let carriers = arena.carriers(base_hit);
        for &(idx, cov, mask) in &self.general {
            if mask.intersects(carriers) && cover_hits(arena, base_hit, cov) {
                out.push(idx);
            }
        }
        if carriers.contains(Carrier::Unit)
            && !self.unit_arms.is_empty()
            && (base_hit == arena.unit || cover_hits(arena, base_hit, arena.unit))
        {
            out.extend_from_slice(&self.unit_arms);
        }
        if carriers.contains(Carrier::Bool) {
            self.collect_bool_hits(arena, base_hit, &mut out);
        }
        if carriers.contains(Carrier::Atom)
            && (!self.bare_atoms.is_empty() || !self.payload_atoms.is_empty())
        {
            self.collect_atom_hits(arena, base_hit, &mut out);
        }
        if carriers.contains(Carrier::Int)
            && (!self.int_points.is_empty() || !self.int_spans.is_empty())
        {
            self.collect_int_hits(arena, base_hit, &mut out);
        }
        if carriers.contains(Carrier::Struct) {
            self.collect_disc_record_hits(arena, base_hit, &mut out);
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    fn collect_bool_hits(&self, arena: &mut TypeArena, base_hit: TypeId, out: &mut Vec<usize>) {
        match arena.get(base_hit) {
            Some(TypeNode::BoolLit(b)) => out.extend_from_slice(&self.bool_arms[usize::from(*b)]),
            Some(TypeNode::Bool) => {
                out.extend_from_slice(&self.bool_arms[0]);
                out.extend_from_slice(&self.bool_arms[1]);
            }
            _ => {
                if !self.bool_arms[0].is_empty() && cover_hits(arena, base_hit, arena.bool_false) {
                    out.extend_from_slice(&self.bool_arms[0]);
                }
                if !self.bool_arms[1].is_empty() && cover_hits(arena, base_hit, arena.bool_true) {
                    out.extend_from_slice(&self.bool_arms[1]);
                }
            }
        }
    }

    fn collect_atom_hits(&self, arena: &mut TypeArena, base_hit: TypeId, out: &mut Vec<usize>) {
        match arena.get(base_hit) {
            Some(TypeNode::Atom(sym)) => {
                if let Some(arms) = self.bare_atoms.get(sym) {
                    out.extend_from_slice(arms);
                }
                return;
            }
            Some(TypeNode::AtomPayload { tag, .. }) => {
                if let Some(arms) = self.payload_atoms.get(tag) {
                    for &(idx, cov) in arms {
                        if cover_hits(arena, base_hit, cov) {
                            out.push(idx);
                        }
                    }
                }
                return;
            }
            _ => {}
        }
        let Ok(dnf) = normalize_dnf(arena, base_hit) else {
            self.collect_all_atom_hits(arena, base_hit, out);
            return;
        };
        if dnf.atoms.cofinite {
            self.collect_all_atom_hits(arena, base_hit, out);
            return;
        }
        for sym in &dnf.atoms.bare {
            if let Some(arms) = self.bare_atoms.get(sym) {
                out.extend_from_slice(arms);
            }
        }
        for tag in dnf.atoms.payloads.keys() {
            if let Some(arms) = self.payload_atoms.get(tag) {
                for &(idx, cov) in arms {
                    if cover_hits(arena, base_hit, cov) {
                        out.push(idx);
                    }
                }
            }
        }
    }

    fn collect_all_atom_hits(&self, arena: &mut TypeArena, base_hit: TypeId, out: &mut Vec<usize>) {
        for (&sym, arms) in &self.bare_atoms {
            let at = arena.atom(sym);
            if cover_hits(arena, base_hit, at) {
                out.extend_from_slice(arms);
            }
        }
        for arms in self.payload_atoms.values() {
            for &(idx, cov) in arms {
                if cover_hits(arena, base_hit, cov) {
                    out.push(idx);
                }
            }
        }
    }

    fn collect_int_hits(&self, arena: &mut TypeArena, base_hit: TypeId, out: &mut Vec<usize>) {
        if let Some(TypeNode::Int(dom)) = arena.get(base_hit).cloned() {
            if let Some(set) = dom.finite_set() {
                for x in set.iter() {
                    self.collect_int_point_hits(x, out);
                }
                return;
            }
            if dom.congruence().is_top()
                && let Some(sp) = IntSpan::from_interval(dom.interval())
            {
                self.collect_int_span_hits(&sp, out);
                return;
            }
        }
        if let Ok(dnf) = normalize_dnf(arena, base_hit)
            && let IntSet::Pure(spans) = dnf.int
        {
            for sp in &spans {
                self.collect_int_span_hits(sp, out);
            }
            return;
        }
        for (x, arms) in &self.int_points {
            let pt = arena.int_singleton(x.clone());
            if cover_hits(arena, base_hit, pt) {
                out.extend_from_slice(arms);
            }
        }
        for (lo, (hi, idx)) in &self.int_spans {
            let sp_ty = arena.int_interval(zed_domains::Interval::closed(lo.clone(), hi.clone()));
            if cover_hits(arena, base_hit, sp_ty) {
                out.push(*idx);
            }
        }
    }

    fn collect_int_point_hits(&self, x: &Int, out: &mut Vec<usize>) {
        if let Some(arms) = self.int_points.get(x) {
            out.extend_from_slice(arms);
        }
        let key = Bound::Finite(x.clone());
        if let Some((_, (hi, idx))) = self.int_spans.range(..=key.clone()).next_back()
            && *hi >= key
        {
            out.push(*idx);
        }
    }

    fn collect_int_span_hits(&self, sp: &IntSpan, out: &mut Vec<usize>) {
        if !self.int_points.is_empty() {
            match (&sp.lo, &sp.hi) {
                (Bound::Finite(a), Bound::Finite(b)) => {
                    for (_, arms) in self.int_points.range(a.clone()..=b.clone()) {
                        out.extend_from_slice(arms);
                    }
                }
                (Bound::Finite(a), Bound::PosInf) => {
                    for (_, arms) in self.int_points.range(a.clone()..) {
                        out.extend_from_slice(arms);
                    }
                }
                (Bound::NegInf, Bound::Finite(b)) => {
                    for (_, arms) in self.int_points.range(..=b.clone()) {
                        out.extend_from_slice(arms);
                    }
                }
                _ => {
                    for arms in self.int_points.values() {
                        out.extend_from_slice(arms);
                    }
                }
            }
        }
        for (_, (hi, idx)) in self.int_spans.range(..=sp.hi.clone()).rev() {
            if *hi < sp.lo {
                break;
            }
            out.push(*idx);
        }
    }

    fn collect_disc_record_hits(
        &self,
        arena: &mut TypeArena,
        base_hit: TypeId,
        out: &mut Vec<usize>,
    ) {
        let Some((disc_field, by_tag)) = &self.disc_records else {
            return;
        };
        if let Some(tags) = extract_record_disc_tags(arena, base_hit, *disc_field) {
            for tag in tags {
                if let Some(arms) = by_tag.get(&tag) {
                    for &(idx, cov) in arms {
                        if cover_hits(arena, base_hit, cov) {
                            out.push(idx);
                        }
                    }
                }
            }
            return;
        }
        for arms in by_tag.values() {
            for &(idx, cov) in arms {
                if cover_hits(arena, base_hit, cov) {
                    out.push(idx);
                }
            }
        }
    }
}

fn cover_hits(arena: &mut TypeArena, base_hit: TypeId, cov: TypeId) -> bool {
    let hit = intersect_branch_structural(arena, base_hit, cov);
    hit != arena.never && !EmptyEngine::new(arena).is_empty(hit).unwrap_or(true)
}
