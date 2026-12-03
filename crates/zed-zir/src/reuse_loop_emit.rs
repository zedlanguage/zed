//! Error-latching [`TrmcEmitter`] wrapping [`ModuleBuilder`] so TRMC lowering
//! and iterative region cloning record the first [`ZirError`] fail-closed.

use zed_ds::DenseMap;
use zed_intern::SymId;
use zed_span::Span;

use crate::builder::{ModuleBuilder, ParamSpec};
use crate::error::ZirError;
use crate::facts::EdgeFact;
use crate::ir::{
    ApplyTarget, ConstVal, ElseArm, FuncId, NodeId, PortOp, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule,
};
use crate::keypath::ValueKeyPath;
use crate::remap::NodeRemapInfo;

use super::ReuseLoopError;

/// Thin error-latching wrapper around [`ModuleBuilder`] recording the first
/// [`ZirError`] once and returning it fail-closed from [`Self::finish`].
pub(crate) struct TrmcEmitter {
    b: ModuleBuilder,
    err: Option<ZirError>,
}

impl TrmcEmitter {
    pub(crate) fn new() -> Self {
        Self {
            b: ModuleBuilder::new(),
            err: None,
        }
    }

    fn record<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                if self.err.is_none() {
                    self.err = Some(e);
                }
                fallback
            }
        }
    }

    /// Looks up `old` in `vmap`, latching a fail-closed [`ZirError`] if missing.
    pub(crate) fn map_val(&mut self, vmap: &DenseMap<ValueId, ValueId>, old: ValueId) -> ValueId {
        match vmap.get(old).copied() {
            Some(v) => v,
            None => {
                if self.err.is_none() {
                    self.err = Some(ZirError::ValueOutOfBounds {
                        value: old,
                        count: vmap.len(),
                    });
                }
                ValueId(0)
            }
        }
    }

    pub(crate) fn set_entry(&mut self, fid: FuncId) {
        self.b.set_entry(fid);
    }

    pub(crate) fn begin_function(
        &mut self,
        name: SymId,
        params: &[ParamSpec],
        exported: bool,
        span: Span,
    ) -> (FuncId, RegionId, Vec<ValueId>) {
        let res = self.b.begin_function(name, params, exported, span);
        self.record(res, (FuncId(0), RegionId(0), Vec::new()))
    }

    pub(crate) fn create_region(
        &mut self,
        kind: RegionKind,
        params: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let res = self.b.create_region(kind, params);
        self.record(res, (RegionId(0), Vec::new()))
    }

    pub(crate) fn set_region_results(&mut self, region: RegionId, results: &[ValueId]) {
        let res = self.b.set_region_results(region, results);
        self.record(res, ());
    }

    pub(crate) fn attach_keypath(&mut self, kp: ValueKeyPath) {
        let res = self.b.attach_keypath(kp);
        self.record(res, ());
    }

    pub(crate) fn push_remap(&mut self, info: NodeRemapInfo) {
        let res = self.b.push_remap_unchecked(info);
        self.record(res, ());
    }

    pub(crate) fn emit_const(
        &mut self,
        region: RegionId,
        val: ConstVal,
        fact: EdgeFact,
        span: Span,
    ) -> (NodeId, ValueId) {
        let res = self.b.emit_const(region, val, fact, span);
        self.record(res, (NodeId(0), ValueId(0)))
    }

    pub(crate) fn emit_prim(
        &mut self,
        region: RegionId,
        op: PrimOp,
        inputs: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> (NodeId, ValueId) {
        let res = self.b.emit_prim(region, op, inputs, fact, span);
        self.record(res, (NodeId(0), ValueId(0)))
    }

    pub(crate) fn emit_load_param(
        &mut self,
        region: RegionId,
        index: u32,
        fact: EdgeFact,
        span: Span,
    ) -> (NodeId, ValueId) {
        let res = self.b.emit_load_param(region, index, fact, span);
        self.record(res, (NodeId(0), ValueId(0)))
    }

    pub(crate) fn emit_apply(
        &mut self,
        region: RegionId,
        target: ApplyTarget,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> (NodeId, Vec<ValueId>) {
        let res = self.b.emit_apply(region, target, inputs, out_facts, span);
        self.record(res, (NodeId(0), Vec::new()))
    }

    pub(crate) fn emit_port_call(
        &mut self,
        region: RegionId,
        port: SymId,
        op: PortOp,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> (NodeId, Vec<ValueId>) {
        let res = self
            .b
            .emit_port_call(region, port, op, inputs, out_facts, span);
        self.record(res, (NodeId(0), Vec::new()))
    }

    pub(crate) fn emit_return(
        &mut self,
        region: RegionId,
        inputs: &[ValueId],
        span: Span,
    ) -> NodeId {
        let res = self.b.emit_return(region, inputs, span);
        self.record(res, NodeId(0))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors ModuleBuilder::emit_lambda signature"
    )]
    pub(crate) fn emit_lambda(
        &mut self,
        region: RegionId,
        body: RegionId,
        param_count: u32,
        result_count: u32,
        captures: &[ValueId],
        out_fact: EdgeFact,
        span: Span,
    ) -> (NodeId, ValueId) {
        let res = self.b.emit_lambda(
            region,
            body,
            param_count,
            result_count,
            captures,
            out_fact,
            span,
        );
        self.record(res, (NodeId(0), ValueId(0)))
    }

    pub(crate) fn emit_gamma(
        &mut self,
        region: RegionId,
        pred: ValueId,
        forwarded: &[ValueId],
        branches: &[RegionId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> (NodeId, Vec<ValueId>) {
        let res = self
            .b
            .emit_gamma(region, pred, forwarded, branches, out_facts, span);
        self.record(res, (NodeId(0), Vec::new()))
    }

    pub(crate) fn emit_theta(
        &mut self,
        region: RegionId,
        body: RegionId,
        inits: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> (NodeId, Vec<ValueId>) {
        let res = self.b.emit_theta(region, body, inits, out_facts, span);
        self.record(res, (NodeId(0), Vec::new()))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors ModuleBuilder::emit_else_handle signature"
    )]
    pub(crate) fn emit_else_handle(
        &mut self,
        region: RegionId,
        body: RegionId,
        arms: &[ElseArm],
        default_arm: Option<RegionId>,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> (NodeId, Vec<ValueId>) {
        let res = self
            .b
            .emit_else_handle(region, body, arms, default_arm, inputs, out_facts, span);
        self.record(res, (NodeId(0), Vec::new()))
    }

    pub(crate) fn finish(self) -> Result<ZirModule, ReuseLoopError> {
        if let Some(err) = self.err {
            return Err(err.into());
        }
        Ok(self.b.finish())
    }
}

#[cfg(test)]
mod tests {
    use zed_ds::DenseMap;

    use super::TrmcEmitter;
    use crate::ir::{RegionId, ValueId};

    #[test]
    fn trmc_emitter_latches_first_error_and_missing_map_val_fail_closed() {
        let mut e = TrmcEmitter::new();
        e.set_region_results(RegionId(999), &[]);
        e.set_region_results(RegionId(998), &[]);
        assert!(e.finish().is_err());

        let mut e2 = TrmcEmitter::new();
        let empty: DenseMap<ValueId, ValueId> = DenseMap::new();
        let _ = e2.map_val(&empty, ValueId(7));
        let _ = e2.map_val(&empty, ValueId(8));
        assert!(e2.finish().is_err());
    }
}
