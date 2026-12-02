//! Validation and [`ModuleBuilder`] emission helpers for canonical ZIR remap nodes (`R3-02a`).

use zed_span::Span;

use crate::builder::ModuleBuilder;
use crate::error::ZirError;
use crate::facts::EdgeFact;
use crate::ir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::keypath::{LineageTransform, ValueKeyPath};
use crate::remap::{
    EmptyLevelPolicy, NodeRemapInfo, ReindexEmitSpec, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZIR_INJECTIVITY_CATALOG_VERSION_V1, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirRemapOp, ZirWitnessDetail, verify_zir_gf2_inverse,
};

fn clone_cert_shallow(src: &ZirInjectivityCert) -> ZirInjectivityCert {
    ZirInjectivityCert {
        catalog_version: src.catalog_version,
        entry: src.entry,
        invertibility: src.invertibility,
        requires_collision_atom: src.requires_collision_atom,
        digest: src.digest,
        detail: src.detail.clone(),
        sub_witnesses: Vec::with_capacity(src.sub_witnesses.len()),
    }
}

impl Clone for ZirInjectivityCert {
    fn clone(&self) -> Self {
        let mut root = clone_cert_shallow(self);
        if self.sub_witnesses.is_empty() {
            return root;
        }
        let mut refs: Vec<&Self> = vec![self];
        let mut parents: Vec<usize> = vec![0];
        let mut cursor = 0usize;
        while cursor < refs.len() {
            let cur = refs[cursor];
            for sub in cur.sub_witnesses.iter().rev() {
                refs.push(sub);
                parents.push(cursor);
            }
            cursor += 1;
        }
        let mut children: Vec<Self> = refs[1..].iter().map(|r| clone_cert_shallow(r)).collect();
        while let Some(child) = children.pop() {
            let parent = parents[children.len() + 1];
            if parent == 0 {
                root.sub_witnesses.push(child);
            } else {
                children[parent - 1].sub_witnesses.push(child);
            }
        }
        root
    }
}

impl PartialEq for ZirInjectivityCert {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            if a.catalog_version != b.catalog_version
                || a.entry != b.entry
                || a.invertibility != b.invertibility
                || a.requires_collision_atom != b.requires_collision_atom
                || a.digest != b.digest
                || a.detail != b.detail
                || a.sub_witnesses.len() != b.sub_witnesses.len()
            {
                return false;
            }
            for (sa, sb) in a.sub_witnesses.iter().zip(b.sub_witnesses.iter()) {
                stack.push((sa, sb));
            }
        }
        true
    }
}

impl Eq for ZirInjectivityCert {}

impl Drop for ZirInjectivityCert {
    fn drop(&mut self) {
        if self.sub_witnesses.is_empty() {
            return;
        }
        let mut stack = std::mem::take(&mut self.sub_witnesses);
        while let Some(mut cur) = stack.pop() {
            stack.extend(std::mem::take(&mut cur.sub_witnesses));
        }
    }
}

impl ZirInjectivityCert {
    /// Iteratively validates structural invariants of `self` and all nested `sub_witnesses`.
    #[must_use]
    pub fn verify_structure(&self) -> bool {
        let mut stack = vec![self];
        while let Some(cert) = stack.pop() {
            let ver_ok = cert.catalog_version == ZIR_INJECTIVITY_CATALOG_VERSION
                || (cert.catalog_version == ZIR_INJECTIVITY_CATALOG_VERSION_V1
                    && cert.entry != ZirCatalogEntry::BitSwizzleAffine);
            if !ver_ok {
                return false;
            }
            if matches!(cert.invertibility, ZirEdgeInvertibility::Bijective)
                && cert.requires_collision_atom
            {
                return false;
            }
            if !entry_matches_detail(cert.entry, &cert.detail) || !detail_is_valid(cert) {
                return false;
            }
            for sub in &cert.sub_witnesses {
                stack.push(sub);
            }
        }
        true
    }

    /// Returns `true` when this certificate proves a collision-free layout-preserving
    /// bijection (such as Entry 1/2/7/8 dimension permutations `(r, c) <-> (c, r)` or
    /// affine packing/unpacking) that downstream passes may apply to physical storage
    /// without altering logical keypaths or collapsing keys.
    #[must_use]
    pub const fn is_layout_preserving_bijection(&self) -> bool {
        matches!(self.invertibility, ZirEdgeInvertibility::Bijective)
            && !self.requires_collision_atom
    }
}

fn entry_matches_detail(entry: ZirCatalogEntry, detail: &ZirWitnessDetail) -> bool {
    let expected = match detail {
        ZirWitnessDetail::Identity | ZirWitnessDetail::Tagged(_) => ZirCatalogEntry::Identity,
        ZirWitnessDetail::Permutation(_) => ZirCatalogEntry::TuplePermute,
        ZirWitnessDetail::ComponentProduct { .. } => ZirCatalogEntry::ComponentProduct,
        ZirWitnessDetail::Residue { .. } => ZirCatalogEntry::WideningResidue,
        ZirWitnessDetail::MonotoneIntAffine { .. }
        | ZirWitnessDetail::MonotoneRatAffine { .. }
        | ZirWitnessDetail::MonotonePower { .. }
        | ZirWitnessDetail::PiecewiseMonotone { .. } => ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::ContiguousMod { .. } => ZirCatalogEntry::ContiguousMod,
        ZirWitnessDetail::EuclideanStride { .. } | ZirWitnessDetail::EuclideanUnpack { .. } => {
            ZirCatalogEntry::EuclideanPackUnpack
        }
        ZirWitnessDetail::AffineRank { .. } => ZirCatalogEntry::FullColumnRankAffine,
        ZirWitnessDetail::VerifiedCall { .. }
        | ZirWitnessDetail::UniqueField { .. }
        | ZirWitnessDetail::ExhaustiveLiteral { .. } => ZirCatalogEntry::VerifiedFacet,
        ZirWitnessDetail::BitSwizzle { .. } => ZirCatalogEntry::BitSwizzleAffine,
    };
    entry == expected
}

fn detail_is_valid(cert: &ZirInjectivityCert) -> bool {
    match &cert.detail {
        ZirWitnessDetail::Permutation(perm) => {
            if matches!(cert.invertibility, ZirEdgeInvertibility::Bijective) {
                LineageTransform::is_valid_bijection(perm)
            } else {
                !perm.is_empty()
            }
        }
        ZirWitnessDetail::ComponentProduct { groups } => *groups > 0,
        ZirWitnessDetail::Residue { output_arity } => *output_arity > 0,
        ZirWitnessDetail::MonotoneIntAffine { slope, .. } => !slope.is_zero(),
        ZirWitnessDetail::MonotoneRatAffine { slope, .. } => !slope.is_zero(),
        ZirWitnessDetail::MonotonePower { exp } => {
            *exp > 0
                && (*exp == 1 || !matches!(cert.invertibility, ZirEdgeInvertibility::Bijective))
        }
        ZirWitnessDetail::PiecewiseMonotone { branch_count } => *branch_count > 0,
        ZirWitnessDetail::ContiguousMod { modulus } => modulus.is_positive(),
        ZirWitnessDetail::EuclideanStride { stride } => stride.is_positive(),
        ZirWitnessDetail::EuclideanUnpack { divisor } => divisor.is_positive(),
        ZirWitnessDetail::AffineRank { rank, rows } => *rank > 0 && *rows >= *rank,
        ZirWitnessDetail::VerifiedCall { grade, .. } => grade.is_proof_grade(),
        ZirWitnessDetail::UniqueField {
            grade,
            transactional,
            ..
        } => {
            grade.is_proof_grade()
                || (*transactional
                    && cert.requires_collision_atom
                    && !matches!(cert.invertibility, ZirEdgeInvertibility::Bijective))
        }
        ZirWitnessDetail::BitSwizzle {
            width_bits,
            basis_masks,
            inverse_masks,
            outer_affine,
        } => {
            verify_zir_gf2_inverse(*width_bits, basis_masks, inverse_masks)
                && outer_affine.as_ref().is_none_or(|(stride, _)| {
                    !matches!(cert.invertibility, ZirEdgeInvertibility::Bijective)
                        || stride.abs() == zed_num::Int::from(2u64).pow(u32::from(*width_bits))
                })
        }
        ZirWitnessDetail::Identity
        | ZirWitnessDetail::Tagged(_)
        | ZirWitnessDetail::ExhaustiveLiteral { .. } => true,
    }
}

fn even_power_straddles_zero(module: &ZirModule, nid: NodeId, cert: &ZirInjectivityCert) -> bool {
    let ZirWitnessDetail::MonotonePower { exp } = cert.detail else {
        return false;
    };
    if exp < 2 || exp % 2 != 0 {
        return false;
    }
    let Some(key_fn_val) = module.node_inputs(nid).and_then(|ins| ins.get(1).copied()) else {
        return false;
    };
    let Some(ValueOrigin::NodeOutput { node: lam_nid, .. }) =
        module.values.get(key_fn_val).map(|v| v.origin)
    else {
        return false;
    };
    let Some(NodeKind::Lambda { body, .. }) = module.nodes.get(lam_nid).map(|n| n.kind) else {
        return false;
    };
    let Some(param0) = module
        .regions
        .get(body)
        .and_then(|r| r.params.first().copied())
    else {
        return false;
    };
    let Some(dom) = module.edge_fact(param0).and_then(|f| f.domain.as_ref()) else {
        return false;
    };
    if dom.is_bottom {
        return false;
    }
    if let Some(iv) = &dom.interval {
        let has_neg = iv.lo.as_ref().is_none_or(|lo| lo.is_negative());
        let has_pos = iv.hi.as_ref().is_none_or(|hi| hi.is_positive());
        if has_neg && has_pos {
            return true;
        }
    }
    if let Some(vals) = &dom.finite_set {
        let has_neg = vals.iter().any(|v| v.is_negative());
        let has_pos = vals.iter().any(|v| v.is_positive());
        if has_neg && has_pos {
            return true;
        }
    }
    false
}

/// Validates a single [`NodeRemapInfo`] entry against `module`.
pub(crate) fn validate_remap_entry(
    module: &ZirModule,
    info: &NodeRemapInfo,
) -> Result<(), ZirError> {
    let node = module
        .nodes
        .get(info.node)
        .ok_or(ZirError::NodeOutOfBounds {
            node: info.node,
            count: module.nodes.len(),
        })?;
    let expected_kind = NodeKind::Prim(info.op.expected_prim());
    if node.kind != expected_kind {
        return Err(ZirError::InvalidRemap {
            node: info.node,
            reason: "remap metadata op does not match node PrimOp",
        });
    }
    if let ZirRemapOp::Reindex { has_val_fn, .. } = info.op {
        let expected_in = if has_val_fn { 3 } else { 2 };
        let got_in = module.node_inputs(info.node).map_or(0, <[ValueId]>::len);
        if got_in != expected_in {
            return Err(ZirError::InvalidRemap {
                node: info.node,
                reason: "reindex input count does not match has_val_fn flag",
            });
        }
        if info.cert.is_none() {
            return Err(ZirError::InvalidRemap {
                node: info.node,
                reason: "reindex node must carry a verified injectivity certificate",
            });
        }
    }
    if let Some(cert) = &info.cert {
        if !cert.verify_structure() {
            return Err(ZirError::InvalidRemap {
                node: info.node,
                reason: "remap injectivity certificate failed structural invariant check",
            });
        }
        if cert.requires_collision_atom && !info.may_collide {
            return Err(ZirError::InvalidRemap {
                node: info.node,
                reason: "remap certificate requires #collision atom but may_collide is false",
            });
        }
        if even_power_straddles_zero(module, info.node, cert) {
            return Err(ZirError::InvalidRemap {
                node: info.node,
                reason: "even monotone power witness is invalid on a key domain straddling zero",
            });
        }
    }
    if let LineageTransform::Repack(perm) = &info.lineage
        && !LineageTransform::is_valid_bijection(perm)
    {
        return Err(ZirError::InvalidRemap {
            node: info.node,
            reason: "remap repack lineage permutation is not a valid bijection",
        });
    }
    Ok(())
}

impl ModuleBuilder {
    /// Attaches a validated [`NodeRemapInfo`] descriptor to an existing RVSDG node.
    pub fn attach_remap(&mut self, info: NodeRemapInfo) -> Result<(), ZirError> {
        validate_remap_entry(self.module(), &info)?;
        self.push_remap_unchecked(info)
    }

    /// Emits a canonical `PrimOp::Reindex` node with its verified [`ZirInjectivityCert`]
    /// and optional output [`ValueKeyPath`].
    #[expect(
        clippy::too_many_arguments,
        reason = "reindex emission requires region, source, key/value closures, cert spec, fact, and span"
    )]
    pub fn emit_reindex(
        &mut self,
        region: RegionId,
        source: ValueId,
        key_fn: ValueId,
        val_fn: Option<ValueId>,
        spec: ReindexEmitSpec,
        fact: EdgeFact,
        span: Span,
    ) -> Result<(NodeId, ValueId), ZirError> {
        let has_val_fn = val_fn.is_some();
        let (nid, out) = if let Some(vf) = val_fn {
            self.emit_prim(region, PrimOp::Reindex, &[source, key_fn, vf], fact, span)?
        } else {
            self.emit_prim(region, PrimOp::Reindex, &[source, key_fn], fact, span)?
        };
        let info = NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Reindex {
                move_kind: spec.move_kind,
                has_val_fn,
            },
            cert: Some(spec.cert),
            lineage: spec.lineage,
            empty_level_policy: spec.empty_level_policy,
            may_collide: spec.may_collide,
        };
        self.attach_remap(info)?;
        if let Some(mut kp) = spec.keypath {
            kp.value = out;
            self.attach_keypath(kp)?;
        }
        Ok((nid, out))
    }

    /// Emits a canonical `PrimOp::Group` node carrying its widening certificate
    /// and optional output [`ValueKeyPath`].
    #[expect(
        clippy::too_many_arguments,
        reason = "group emission takes region, source, key closure, cert, optional keypath, fact, and span"
    )]
    pub fn emit_group(
        &mut self,
        region: RegionId,
        source: ValueId,
        key_fn: ValueId,
        cert: ZirInjectivityCert,
        keypath: Option<ValueKeyPath>,
        fact: EdgeFact,
        span: Span,
    ) -> Result<(NodeId, ValueId), ZirError> {
        let (nid, out) = self.emit_prim(region, PrimOp::Group, &[source, key_fn], fact, span)?;
        let info = NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Group,
            cert: Some(cert),
            lineage: LineageTransform::Widen,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        };
        self.attach_remap(info)?;
        if let Some(mut kp) = keypath {
            kp.value = out;
            self.attach_keypath(kp)?;
        }
        Ok((nid, out))
    }

    /// Emits a canonical `PrimOp::Discard` node carrying its `top_down` mode,
    /// empty-level preservation policy, and optional output [`ValueKeyPath`].
    #[expect(
        clippy::too_many_arguments,
        reason = "discard emission takes region, source, predicate, mode, policy, optional keypath, fact, and span"
    )]
    pub fn emit_discard(
        &mut self,
        region: RegionId,
        source: ValueId,
        pred_fn: ValueId,
        top_down: bool,
        empty_level_policy: EmptyLevelPolicy,
        keypath: Option<ValueKeyPath>,
        fact: EdgeFact,
        span: Span,
    ) -> Result<(NodeId, ValueId), ZirError> {
        let (nid, out) = self.emit_prim(region, PrimOp::Discard, &[source, pred_fn], fact, span)?;
        let info = NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Discard { top_down },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy,
            may_collide: false,
        };
        self.attach_remap(info)?;
        if let Some(mut kp) = keypath {
            kp.value = out;
            self.attach_keypath(kp)?;
        }
        Ok((nid, out))
    }

    /// Emits a canonical `PrimOp::MapInverse`, `PrimOp::MapImage`, or `PrimOp::Classes`
    /// unary collection-algebra node with remap metadata and optional provenance.
    #[expect(
        clippy::too_many_arguments,
        reason = "unary remap emission takes region, op, input, optional cert, collision flag, optional keypath, fact, and span"
    )]
    pub fn emit_unary_remap(
        &mut self,
        region: RegionId,
        op: ZirRemapOp,
        input: ValueId,
        cert: Option<ZirInjectivityCert>,
        may_collide: bool,
        keypath: Option<ValueKeyPath>,
        fact: EdgeFact,
        span: Span,
    ) -> Result<(NodeId, ValueId), ZirError> {
        let prim = op.expected_prim();
        let (nid, out) = self.emit_prim(region, prim, &[input], fact, span)?;
        let info = NodeRemapInfo {
            node: nid,
            op,
            cert,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide,
        };
        self.attach_remap(info)?;
        if let Some(mut kp) = keypath {
            kp.value = out;
            self.attach_keypath(kp)?;
        }
        Ok((nid, out))
    }
}
