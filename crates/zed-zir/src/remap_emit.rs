//! Validation and [`ModuleBuilder`] emission helpers for canonical ZIR remap nodes (`R3-02a`).

use zed_span::Span;

use crate::builder::ModuleBuilder;
use crate::error::ZirError;
use crate::facts::EdgeFact;
use crate::ir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};
use crate::keypath::{LineageTransform, ValueKeyPath};
use crate::remap::{
    EmptyLevelPolicy, NodeRemapInfo, ReindexEmitSpec, ZirInjectivityCert, ZirRemapOp,
};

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
