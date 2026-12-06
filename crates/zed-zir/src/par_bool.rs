//! Flat N-ary parallel temporal short-circuit boolean (`&&&` / `|||`) ZIR
//! metadata, builder helpers, validation, α-invariant hashing, binary/text
//! codecs, and captured-outer-value inspection (`design/03-02 §2.6`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_ds::DenseMap;
use zed_hash::{Digest, FastHashSet, Hasher};
use zed_span::Span;

use crate::builder::ModuleBuilder;
use crate::codec_bin_dec_reader::BinReader;
use crate::codec_bin_nodes::{write_len, write_u32};
use crate::codec_text_lex::TextLexer;
use crate::error::{CodecError, ZirError};
use crate::facts::EdgeFact;
use crate::ir::{IdSpan, NodeId, NodeKind, RegionId, ValueId, ZirModule, checked_u32};
use crate::validate::for_each_child_region;

/// Parallel boolean operator kind on [`NodeKind::ParBool`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ParBoolOp {
    /// Flat N-ary parallel conjunction (`&&&`).
    And,
    /// Flat N-ary parallel disjunction (`|||`).
    Or,
}

impl ParBoolOp {
    /// Absorbing boolean (`false` for `And`, `true` for `Or`).
    #[inline]
    #[must_use]
    pub const fn absorbing_bool(self) -> bool {
        matches!(self, Self::Or)
    }

    /// Identity boolean (`true` for `And`, `false` for `Or`).
    #[inline]
    #[must_use]
    pub const fn identity_bool(self) -> bool {
        matches!(self, Self::And)
    }

    /// Binary wire tag (`0` for `And`, `1` for `Or`).
    #[inline]
    #[must_use]
    pub const fn to_tag(self) -> u8 {
        match self {
            Self::And => 0,
            Self::Or => 1,
        }
    }

    /// Decodes a binary wire tag (`0` -> `And`, `1` -> `Or`).
    #[inline]
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::And),
            1 => Some(Self::Or),
            _ => None,
        }
    }

    /// Canonical S-expression token (`"and"` / `"or"`).
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::And => "and",
            Self::Or => "or",
        }
    }

    /// Parses a canonical S-expression token (`"and"` / `"or"`).
    #[inline]
    #[must_use]
    pub fn from_text(tok: &str) -> Option<Self> {
        match tok {
            "and" => Some(Self::And),
            "or" => Some(Self::Or),
            _ => None,
        }
    }
}

impl ZirModule {
    /// Returns the bounds-checked slice of operand branch [`RegionId`]s for a
    /// [`NodeKind::ParBool`] span.
    #[must_use]
    pub fn par_bool_branches(&self, branches: IdSpan) -> Option<&[RegionId]> {
        let range = branches.checked_range(self.region_pool.len())?;
        self.region_pool.get(range)
    }
}

impl ModuleBuilder {
    /// Emits a flat N-ary [`NodeKind::ParBool`] node (`&&&` / `|||`) owning
    /// `branches` (`len >= 2`, each of kind `RegionKind::ParBoolBranch`) with
    /// forwarded `inputs` and output edge fact `out_fact`.
    #[expect(
        clippy::too_many_arguments,
        reason = "ParBool emission specifies region, op, full_scan, forwarded inputs, branch regions, output fact, and span"
    )]
    pub fn emit_par_bool(
        &mut self,
        region: RegionId,
        op: ParBoolOp,
        full_scan: bool,
        inputs: &[ValueId],
        branches: &[RegionId],
        out_fact: EdgeFact,
        span: Span,
    ) -> Result<(NodeId, ValueId), ZirError> {
        let m = self.module_mut();
        let start = checked_u32(m.region_pool.len(), "region_pool")?;
        let len = checked_u32(branches.len(), "region_pool")?;
        m.region_pool.extend_from_slice(branches);
        let kind = NodeKind::ParBool {
            op,
            full_scan,
            branches: IdSpan::new(start, len),
        };
        let (nid, outs) = self.emit_node(region, kind, inputs, &[out_fact], span)?;
        Ok((nid, outs[0]))
    }
}

/// Validates arities of a [`NodeKind::ParBool`] node: `branches.len() >= 2`,
/// `outputs.len() == 1`, and every branch has `params.len() == inputs.len()`
/// and `results.len() == 1`.
pub(crate) fn check_par_bool_arity(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    branches: IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    if outputs.len() != 1 {
        return Err(ZirError::OutputArityMismatch {
            region: rid,
            node: nid,
            expected: 1,
            got: outputs.len(),
        });
    }
    let br_ids = module
        .par_bool_branches(branches)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: branches.start,
            len: branches.len,
            pool_len: module.region_pool.len(),
        })?;
    if br_ids.len() < 2 {
        return Err(ZirError::RegionArityMismatch {
            region: rid,
            role: "par-bool branches",
            expected: 2,
            got: br_ids.len(),
        });
    }
    for &br_id in br_ids {
        let br = module
            .regions
            .get(br_id)
            .ok_or(ZirError::RegionOutOfBounds {
                region: br_id,
                count: module.regions.len(),
            })?;
        if br.params.len() != inputs.len() {
            return Err(ZirError::RegionArityMismatch {
                region: br_id,
                role: "par-bool branch params",
                expected: inputs.len(),
                got: br.params.len(),
            });
        }
        if br.results.len() != 1 {
            return Err(ZirError::RegionArityMismatch {
                region: br_id,
                role: "par-bool branch results",
                expected: 1,
                got: br.results.len(),
            });
        }
    }
    Ok(())
}

/// α-invariantly hashes [`NodeKind::ParBool`] under distinct tag `13`.
pub(crate) fn hash_par_bool_node(
    h: &mut Hasher,
    module: &ZirModule,
    region_digests: &DenseMap<RegionId, Digest>,
    op: ParBoolOp,
    full_scan: bool,
    branches: IdSpan,
) -> Result<(), ZirError> {
    let slice = module
        .par_bool_branches(branches)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: branches.start,
            len: branches.len,
            pool_len: module.region_pool.len(),
        })?;
    h.write_tag(13);
    h.write_tag(op.to_tag());
    h.write_bool(full_scan);
    h.write_u64(slice.len() as u64);
    for &br in slice {
        let d = region_digests
            .get(br)
            .copied()
            .ok_or(ZirError::RegionOutOfBounds {
                region: br,
                count: module.regions.len(),
            })?;
        h.write_digest(d);
    }
    Ok(())
}

/// Binary-encodes [`NodeKind::ParBool`] under tag `11`.
pub(crate) fn write_par_bool_bin(
    out: &mut Vec<u8>,
    module: &ZirModule,
    op: ParBoolOp,
    full_scan: bool,
    branches: IdSpan,
) -> Result<(), CodecError> {
    let slice = module
        .par_bool_branches(branches)
        .ok_or(CodecError::Validation(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: branches.start,
            len: branches.len,
            pool_len: module.region_pool.len(),
        }))?;
    out.push(11);
    out.push(op.to_tag());
    out.push(u8::from(full_scan));
    write_len(out, slice.len());
    for &br in slice {
        write_u32(out, br.0);
    }
    Ok(())
}

/// Binary-decodes [`NodeKind::ParBool`] payload after tag `11`.
pub(crate) fn read_par_bool_bin(
    r: &mut BinReader<'_>,
    module: &mut ZirModule,
) -> Result<NodeKind, CodecError> {
    let op_off = r.pos;
    let op_tag = r.read_u8()?;
    let op = ParBoolOp::from_tag(op_tag).ok_or(CodecError::UnknownTag {
        offset: op_off,
        what: "par_bool_op",
        tag: op_tag,
    })?;
    let full_scan = r.read_bool()?;
    let count = r.read_count(4)?;
    let start = checked_u32(module.region_pool.len(), "region_pool")?;
    let len = checked_u32(count, "region_pool")?;
    module.region_pool.reserve(count);
    for _ in 0..count {
        module.region_pool.push(RegionId(r.read_u32()?));
    }
    Ok(NodeKind::ParBool {
        op,
        full_scan,
        branches: IdSpan::new(start, len),
    })
}

/// Formats [`NodeKind::ParBool`] as `(par-bool and|or full-scan|cancel r0 r1 ...)`.
pub(crate) fn write_par_bool_text(
    out: &mut String,
    module: &ZirModule,
    op: ParBoolOp,
    full_scan: bool,
    branches: IdSpan,
) -> Result<(), CodecError> {
    let slice = module
        .par_bool_branches(branches)
        .ok_or(CodecError::Validation(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: branches.start,
            len: branches.len,
            pool_len: module.region_pool.len(),
        }))?;
    let mode = if full_scan { "full-scan" } else { "cancel" };
    let _ = write!(out, "(par-bool {} {mode}", op.as_str());
    for &br in slice {
        let _ = write!(out, " r{}", br.0);
    }
    out.push(')');
    Ok(())
}

/// Parses `(par-bool and|or full-scan|cancel r0 r1 ...)` body after `par-bool`.
pub(crate) fn parse_par_bool_text(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
) -> Result<NodeKind, CodecError> {
    let op_tok = lex.next_atom()?;
    let op = ParBoolOp::from_text(op_tok)
        .ok_or_else(|| lex.err(format!("unknown par-bool op `{op_tok}`")))?;
    let mode_tok = lex.next_atom()?;
    let full_scan = match mode_tok {
        "full-scan" => true,
        "cancel" => false,
        other => return Err(lex.err(format!("unknown par-bool mode `{other}`"))),
    };
    let start = checked_u32(module.region_pool.len(), "region_pool")?;
    let mut len = 0u32;
    while !lex.peek_rparen() {
        module
            .region_pool
            .push(RegionId(lex.parse_prefixed_id('r')?));
        len += 1;
    }
    Ok(NodeKind::ParBool {
        op,
        full_scan,
        branches: IdSpan::new(start, len),
    })
}

/// Collects the sorted, deduplicated outer [`ValueId`]s defined outside `branch`
/// (and its descendant regions) that are referenced inside `branch`'s subtree.
#[must_use]
pub fn collect_branch_outer_captures(module: &ZirModule, branch: RegionId) -> Vec<ValueId> {
    let mut owned: FastHashSet<RegionId> = FastHashSet::default();
    let mut rstack = vec![branch];
    let mut subtree = Vec::new();
    while let Some(rid) = rstack.pop() {
        if !owned.insert(rid) {
            continue;
        }
        subtree.push(rid);
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    let _ = for_each_child_region(module, node.kind, |child, _| {
                        rstack.push(child);
                        Ok(())
                    });
                }
            }
        }
    }
    let mut out: Vec<ValueId> = Vec::new();
    for rid in subtree {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid)
                && !matches!(node.kind, NodeKind::Return)
            {
                for &v in module.node_inputs(nid).unwrap_or(&[]) {
                    if is_outer_value(module, &owned, v) {
                        out.push(v);
                    }
                }
            }
        }
        for &res in &reg.results {
            if is_outer_value(module, &owned, res) {
                out.push(res);
            }
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

#[inline]
fn is_outer_value(module: &ZirModule, owned_regions: &FastHashSet<RegionId>, v: ValueId) -> bool {
    module
        .values
        .get(v)
        .is_some_and(|def| !owned_regions.contains(&def.region))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::facts::{EdgeFact, ZirType};
    use zed_span::Span;

    #[test]
    fn par_bool_arity_hash_and_builder_guard_error_paths() {
        let mut b = ModuleBuilder::new();
        assert!(
            b.emit_par_bool(
                RegionId(99),
                ParBoolOp::And,
                false,
                &[],
                &[],
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            )
            .is_err()
        );
        let mut m = b.finish();
        assert!(
            check_par_bool_arity(
                &m,
                RegionId(0),
                NodeId(0),
                IdSpan::new(9, 2),
                &[],
                &[ValueId(0)]
            )
            .is_err()
        );
        m.region_pool.push(RegionId(99));
        m.region_pool.push(RegionId(100));
        assert!(
            check_par_bool_arity(
                &m,
                RegionId(0),
                NodeId(0),
                IdSpan::new(0, 2),
                &[],
                &[ValueId(0)]
            )
            .is_err()
        );
        let mut h = Hasher::new(zed_hash::Domain::Zir);
        let empty_digs: DenseMap<RegionId, Digest> = DenseMap::new();
        assert!(
            hash_par_bool_node(
                &mut h,
                &m,
                &empty_digs,
                ParBoolOp::And,
                false,
                IdSpan::new(9, 2)
            )
            .is_err()
        );
        assert!(
            hash_par_bool_node(
                &mut h,
                &m,
                &empty_digs,
                ParBoolOp::And,
                false,
                IdSpan::new(0, 2)
            )
            .is_err()
        );
        assert!(m.par_bool_branches(IdSpan::new(999, 2)).is_none());
        let mut bin_buf = Vec::new();
        assert!(
            write_par_bool_bin(&mut bin_buf, &m, ParBoolOp::And, false, IdSpan::new(999, 2))
                .is_err()
        );
        let mut txt_buf = String::new();
        assert!(
            write_par_bool_text(&mut txt_buf, &m, ParBoolOp::And, false, IdSpan::new(999, 2))
                .is_err()
        );
    }
}
