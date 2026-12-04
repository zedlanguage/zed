//! Error-latching RVSDG [`ModuleBuilder`] wrapper and reusable `FxHashMap`
//! scratch for strictly `O(|patch|)` single-function lowering in
//! `zed-opt::rec_fuse`.

use zed_hash::FxHashMap;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeId, NodeRemapInfo,
    ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ValueId, ValueKeyPath, ZirError, ZirModule,
};

/// Reusable single-function clone scratch state (`O(|patch|)` per step, zero `O(V)` resets).
#[derive(Default)]
pub(crate) struct OptCloneScratch {
    pub(crate) vmap: FxHashMap<ValueId, ValueId>,
    pub(crate) rmap: FxHashMap<RegionId, RegionId>,
    pub(crate) nmap: FxHashMap<NodeId, NodeId>,
}

impl OptCloneScratch {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn clear(&mut self) {
        self.vmap.clear();
        self.rmap.clear();
        self.nmap.clear();
    }
}

/// Error-latching builder wrapper avoiding unreachable per-call `?` branches.
pub(crate) struct OptEmitter {
    builder: ModuleBuilder,
    err: Option<ZirError>,
}

impl OptEmitter {
    pub(crate) fn new() -> Self {
        Self {
            builder: ModuleBuilder::new(),
            err: None,
        }
    }

    fn latch<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                self.err.get_or_insert(e);
                fallback
            }
        }
    }

    pub(crate) fn map_val(&mut self, vmap: &FxHashMap<ValueId, ValueId>, old: ValueId) -> ValueId {
        let missing = ZirError::ValueOutOfBounds {
            value: old,
            count: vmap.len(),
        };
        self.latch(vmap.get(&old).copied().ok_or(missing), ValueId(0))
    }

    pub(crate) fn begin_function(
        &mut self,
        name: zed_intern::SymId,
        params: &[ParamSpec],
        exported: bool,
        span: Span,
    ) -> (FuncId, RegionId, Vec<ValueId>) {
        let res = self.builder.begin_function(name, params, exported, span);
        self.latch(res, (FuncId(0), RegionId(0), Vec::new()))
    }

    pub(crate) fn create_region(
        &mut self,
        kind: RegionKind,
        params: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let res = self.builder.create_region(kind, params);
        self.latch(res, (RegionId(0), Vec::new()))
    }

    pub(crate) fn set_region_results(&mut self, region: RegionId, results: &[ValueId]) {
        let res = self.builder.set_region_results(region, results);
        self.latch(res, ());
    }

    pub(crate) fn emit_const(
        &mut self,
        region: RegionId,
        val: ConstVal,
        fact: EdgeFact,
        span: Span,
    ) -> (NodeId, ValueId) {
        let res = self.builder.emit_const(region, val, fact, span);
        self.latch(res, (NodeId(0), ValueId(0)))
    }

    pub(crate) fn emit_prim(
        &mut self,
        region: RegionId,
        op: PrimOp,
        inputs: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> (NodeId, ValueId) {
        let res = self.builder.emit_prim(region, op, inputs, fact, span);
        self.latch(res, (NodeId(0), ValueId(0)))
    }

    pub(crate) fn emit_apply(
        &mut self,
        region: RegionId,
        target: ApplyTarget,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> (NodeId, Vec<ValueId>) {
        let res = self
            .builder
            .emit_apply(region, target, inputs, out_facts, span);
        self.latch(res, (NodeId(0), Vec::new()))
    }

    pub(crate) fn emit_gamma(
        &mut self,
        region: RegionId,
        pred: ValueId,
        fwds: &[ValueId],
        branches: &[RegionId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> (NodeId, Vec<ValueId>) {
        let res = self
            .builder
            .emit_gamma(region, pred, fwds, branches, out_facts, span);
        self.latch(res, (NodeId(0), Vec::new()))
    }

    pub(crate) fn emit_theta(
        &mut self,
        region: RegionId,
        body: RegionId,
        inits: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> (NodeId, Vec<ValueId>) {
        let res = self
            .builder
            .emit_theta(region, body, inits, out_facts, span);
        self.latch(res, (NodeId(0), Vec::new()))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors ModuleBuilder::emit_lambda"
    )]
    pub(crate) fn emit_lambda(
        &mut self,
        region: RegionId,
        body: RegionId,
        param_count: u32,
        result_count: u32,
        captures: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> (NodeId, ValueId) {
        let res = self.builder.emit_lambda(
            region,
            body,
            param_count,
            result_count,
            captures,
            fact,
            span,
        );
        self.latch(res, (NodeId(0), ValueId(0)))
    }

    pub(crate) fn emit_load_param(
        &mut self,
        region: RegionId,
        index: u32,
        fact: EdgeFact,
        span: Span,
    ) -> (NodeId, ValueId) {
        let res = self.builder.emit_load_param(region, index, fact, span);
        self.latch(res, (NodeId(0), ValueId(0)))
    }

    pub(crate) fn emit_return(
        &mut self,
        region: RegionId,
        inputs: &[ValueId],
        span: Span,
    ) -> NodeId {
        let res = self.builder.emit_return(region, inputs, span);
        self.latch(res, NodeId(0))
    }

    pub(crate) fn emit_port_call(
        &mut self,
        region: RegionId,
        port: zed_intern::SymId,
        op: PortOp,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> (NodeId, Vec<ValueId>) {
        let res = self
            .builder
            .emit_port_call(region, port, op, inputs, out_facts, span);
        self.latch(res, (NodeId(0), Vec::new()))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors ModuleBuilder::emit_else_handle"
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
        let res =
            self.builder
                .emit_else_handle(region, body, arms, default_arm, inputs, out_facts, span);
        self.latch(res, (NodeId(0), Vec::new()))
    }

    pub(crate) fn attach_keypath(&mut self, kp: ValueKeyPath) {
        let res = self.builder.attach_keypath(kp);
        self.latch(res, ());
    }

    pub(crate) fn attach_remap(&mut self, info: NodeRemapInfo) {
        let res = self.builder.attach_remap(info);
        self.latch(res, ());
    }

    pub(crate) fn finish(self) -> Result<ZirModule, ZirError> {
        match self.err {
            Some(e) => Err(e),
            None => Ok(self.builder.finish()),
        }
    }
}

#[cfg(test)]
mod tests {
    use zed_hash::FxHashMap;
    use zed_zir::{ValueId, ZirError};

    use super::{OptCloneScratch, OptEmitter};

    #[test]
    fn opt_emitter_latches_first_error_and_missing_map_val() {
        let mut sc = OptCloneScratch::new();
        sc.vmap.insert(ValueId(0), ValueId(1));
        sc.clear();
        assert!(sc.vmap.is_empty());

        let mut e = OptEmitter::new();
        let empty = FxHashMap::default();
        assert_eq!(e.map_val(&empty, ValueId(7)), ValueId(0));
        // Second error does not overwrite first latched error.
        assert_eq!(e.map_val(&empty, ValueId(8)), ValueId(0));
        assert!(matches!(
            e.finish(),
            Err(ZirError::ValueOutOfBounds {
                value: ValueId(7),
                ..
            })
        ));
    }
}
