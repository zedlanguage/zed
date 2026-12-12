//! Strictly iterative binary rule plan lowering for [`super::compile::CompiledUserGrammar`].

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_intern::SymId;

use super::compile::{BinaryItemPlan, BinaryRulePlan, CompiledUserGrammar};
use super::error::GrammarVerifyError;
use super::ir::{
    BitOrder, Endianness, GExpr, GExprId, GrammarFacet, RepeatKind, RuleKind, UserGrammarSpec,
};
use super::verify::GrammarVerifyReport;

impl CompiledUserGrammar {
    pub(super) fn lower_binary_rule(
        &mut self,
        spec: &UserGrammarSpec,
        report: &GrammarVerifyReport,
        rname: &str,
        body: GExprId,
        kind: RuleKind,
    ) -> Result<BinaryRulePlan, GrammarVerifyError> {
        if kind == RuleKind::Union {
            let mut members = Vec::new();
            let elems: &[GExprId] = match &spec.exprs[body.0 as usize] {
                GExpr::Choice { start, len } => spec.child_slice(*start, *len),
                _ => std::slice::from_ref(&body),
            };
            for &c in elems {
                let GExpr::RuleRef(sym) = spec.exprs[c.0 as usize] else {
                    return Err(invalid_binary_plan(rname));
                };
                let rid = self
                    .rule_id_by_sym(sym)
                    .ok_or_else(|| invalid_binary_plan(rname))?;
                members.push(rid);
            }
            return Ok(BinaryRulePlan::Union(members));
        }
        let items: Vec<GExprId> = match &spec.exprs[body.0 as usize] {
            GExpr::Seq { start, len } => spec.child_slice(*start, *len).to_vec(),
            _ => vec![body],
        };
        let mut plans = Vec::with_capacity(items.len());
        for id in items {
            plans.push(self.lower_binary_item(spec, report, rname, id)?);
        }
        mark_referenced_scope_fields(&mut plans);
        Ok(BinaryRulePlan::Struct(plans))
    }

    fn lower_binary_item(
        &mut self,
        spec: &UserGrammarSpec,
        report: &GrammarVerifyReport,
        rname: &str,
        id: GExprId,
    ) -> Result<BinaryItemPlan, GrammarVerifyError> {
        let GExpr::Item {
            capture,
            primary,
            repeat,
            facets_start,
            facets_len,
            ..
        } = spec.exprs[id.0 as usize]
        else {
            return Err(invalid_binary_plan(rname));
        };
        let facets = spec.item_facets(facets_start, facets_len).to_vec();
        let mut bits_opt = None;
        let mut endian = Endianness::Big;
        let mut bitorder = BitOrder::Msb;
        let mut length_field = None;
        let mut tagged: Option<(SymId, Vec<i64>)> = None;
        let mut at_offset = None;
        let mut terminated = None;
        for f in &facets {
            match f {
                GrammarFacet::Bits(b) => bits_opt = Some(*b),
                GrammarFacet::Endian(e) => endian = *e,
                GrammarFacet::BitOrder(bo) => bitorder = *bo,
                GrammarFacet::Length(lf) => length_field = Some(*lf),
                GrammarFacet::Tagged { tag_field, tags } => {
                    tagged = Some((*tag_field, tags.clone()));
                }
                GrammarFacet::At(off) => at_offset = Some(*off),
                GrammarFacet::Terminated(b) => terminated = Some(*b),
                GrammarFacet::HintAlt(_) => {}
            }
        }
        let field = capture.unwrap_or(SymId(0));
        let core = if let Some(sentinel) = terminated {
            BinaryItemPlan::TerminatedBytes { field, sentinel }
        } else if let Some(count_field) = length_field {
            let elem =
                self.lower_binary_primary(spec, rname, field, primary, bits_opt, endian, bitorder)?;
            let elem_bit_width = self.binary_plan_bit_width(report, &elem).unwrap_or(8);
            let min_count = usize::from(repeat == RepeatKind::OneOrMore);
            BinaryItemPlan::CountedRepeat {
                field,
                count_field,
                min_count,
                elem_bit_width,
                elem: Box::new(elem),
            }
        } else if let Some((tag_field, tags)) = tagged {
            self.lower_tagged_union(
                spec, rname, field, primary, tag_field, tags, bits_opt, endian, bitorder,
            )?
        } else {
            self.lower_binary_primary(spec, rname, field, primary, bits_opt, endian, bitorder)?
        };
        Ok(match at_offset {
            Some(byte_offset) => BinaryItemPlan::AtOffset {
                byte_offset,
                inner: Box::new(core),
            },
            None => core,
        })
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "tagged union lowering needs spec, rule/field names, primary, tag metadata, and layout defaults"
    )]
    fn lower_tagged_union(
        &mut self,
        spec: &UserGrammarSpec,
        rname: &str,
        field: SymId,
        primary: GExprId,
        tag_field: SymId,
        tags: Vec<i64>,
        bits_opt: Option<u16>,
        endian: Endianness,
        bitorder: BitOrder,
    ) -> Result<BinaryItemPlan, GrammarVerifyError> {
        let mut sorted_tags: Vec<(i64, u32)> = tags
            .into_iter()
            .enumerate()
            .map(|(i, t)| (t, u32::try_from(i).unwrap_or(u32::MAX)))
            .collect();
        sorted_tags.sort_unstable_by_key(|&(t, _)| t);
        let alt_ids: Vec<GExprId> = match &spec.exprs[primary.0 as usize] {
            GExpr::Choice { start, len } => spec.child_slice(*start, *len).to_vec(),
            _ => vec![primary],
        };
        let mut alts = Vec::with_capacity(alt_ids.len());
        for aid in alt_ids {
            alts.push(
                self.lower_binary_primary(spec, rname, field, aid, bits_opt, endian, bitorder)?,
            );
        }
        Ok(BinaryItemPlan::TaggedUnion {
            field,
            tag_field,
            sorted_tags,
            alts,
        })
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "iterative primary lowering tracks inherited width, endianness, and bitorder facets"
    )]
    fn lower_binary_primary(
        &mut self,
        spec: &UserGrammarSpec,
        rname: &str,
        field: SymId,
        mut primary: GExprId,
        mut bits_opt: Option<u16>,
        mut endian: Endianness,
        mut bitorder: BitOrder,
    ) -> Result<BinaryItemPlan, GrammarVerifyError> {
        while let GExpr::Item {
            primary: inner,
            facets_start,
            facets_len,
            ..
        } = spec.exprs[primary.0 as usize]
        {
            for f in spec.item_facets(facets_start, facets_len) {
                match f {
                    GrammarFacet::Bits(v) => bits_opt = Some(*v),
                    GrammarFacet::Endian(v) => endian = *v,
                    GrammarFacet::BitOrder(v) => bitorder = *v,
                    _ => {}
                }
            }
            primary = inner;
        }
        match &spec.exprs[primary.0 as usize] {
            GExpr::BytesLit(b) => {
                let bytes = b.clone();
                let (start, len) = self.push_bytes(&bytes);
                Ok(BinaryItemPlan::BytesLit { start, len })
            }
            GExpr::Scalar(sc) => {
                let bits = bits_opt.or_else(|| sc.binary_bit_width()).unwrap_or(8);
                Ok(BinaryItemPlan::Scalar {
                    field,
                    scalar: *sc,
                    bits,
                    endian,
                    bitorder,
                    record_in_scope: false,
                })
            }
            GExpr::RuleRef(sym) => {
                let rule = self
                    .rule_id_by_sym(*sym)
                    .ok_or_else(|| invalid_binary_plan(rname))?;
                Ok(BinaryItemPlan::RuleRef { field, rule })
            }
            _ => Err(invalid_binary_plan(rname)),
        }
    }

    fn binary_plan_bit_width(
        &self,
        report: &GrammarVerifyReport,
        plan: &BinaryItemPlan,
    ) -> Option<u64> {
        match plan {
            BinaryItemPlan::BytesLit { len, .. } => Some(u64::from(*len) * 8),
            BinaryItemPlan::Scalar { bits, .. } => Some(u64::from(*bits)),
            BinaryItemPlan::RuleRef { rule, .. } => report
                .rules
                .get(rule.0 as usize)
                .and_then(|r| r.fixed_bit_width),
            _ => None,
        }
    }

    /// Computes `is_pure_unconstrained_bits` for every binary rule in `O(V + E)`
    /// via bottom-up topological propagation.
    pub(super) fn compute_pure_binary_rules(&mut self) {
        let n = self.rules.len();
        let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut unresolved: Vec<usize> = vec![0; n];
        let mut candidate: Vec<bool> = vec![false; n];
        let mut seen = BTreeSet::new();

        for ri in 0..n {
            if self.rules[ri].fixed_bit_width.is_none() {
                continue;
            }
            let Some(BinaryRulePlan::Struct(items)) = self.binary_plans[ri].as_ref() else {
                continue;
            };
            seen.clear();
            let mut ok = true;
            for item in items {
                match item {
                    BinaryItemPlan::Scalar { .. } => {}
                    BinaryItemPlan::RuleRef { rule, .. } => {
                        let dep = rule.0 as usize;
                        if seen.insert(dep) {
                            dependents[dep].push(ri);
                            unresolved[ri] += 1;
                        }
                    }
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            candidate[ri] = ok;
        }

        let mut ready: Vec<usize> = (0..n)
            .filter(|&ri| candidate[ri] && unresolved[ri] == 0)
            .collect();
        while let Some(ri) = ready.pop() {
            self.rules[ri].is_pure_unconstrained_bits = true;
            for &owner in &dependents[ri] {
                unresolved[owner] = unresolved[owner].saturating_sub(1);
                if candidate[owner] && unresolved[owner] == 0 {
                    ready.push(owner);
                }
            }
        }
    }
}

fn mark_referenced_scope_fields(plans: &mut [BinaryItemPlan]) {
    let mut needed = BTreeSet::new();
    for item in plans.iter() {
        let core = match item {
            BinaryItemPlan::AtOffset { inner, .. } => inner.as_ref(),
            other => other,
        };
        match core {
            BinaryItemPlan::CountedRepeat { count_field, .. } => {
                needed.insert(*count_field);
            }
            BinaryItemPlan::TaggedUnion { tag_field, .. } => {
                needed.insert(*tag_field);
            }
            _ => {}
        }
    }
    if needed.is_empty() {
        return;
    }
    for item in plans.iter_mut() {
        let core = match item {
            BinaryItemPlan::AtOffset { inner, .. } => inner.as_mut(),
            other => other,
        };
        if let BinaryItemPlan::Scalar {
            field,
            record_in_scope,
            ..
        } = core
        {
            *record_in_scope = needed.contains(field);
        }
    }
}

fn invalid_binary_plan(rule: &str) -> GrammarVerifyError {
    GrammarVerifyError::InvalidFacet {
        rule: rule.to_owned(),
        reason: "unlowerable binary grammar item",
    }
}
