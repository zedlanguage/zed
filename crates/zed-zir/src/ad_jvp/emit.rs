//! Latched-error wrapper around [`ModuleBuilder`] for forward-mode JVP emission.
//!
//! Eliminates repeated fallible arena-overflow plumbing while guaranteeing
//! fail-closed error propagation: any [`ZirError`] or [`JvpError`] latched
//! during region emission aborts [`JvpBuilder::finish`] before returning a
//! module.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;

use crate::builder::{ModuleBuilder, ParamSpec};
use crate::error::ZirError;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{
    ApplyTarget, ConstVal, ElseArm, FuncId, NodeId, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule,
};

use super::JvpError;

/// Fail-closed latched-error RVSDG builder used throughout JVP translation.
pub(crate) struct JvpBuilder {
    inner: ModuleBuilder,
    first_err: Option<JvpError>,
}

impl JvpBuilder {
    pub(crate) fn new() -> Self {
        Self {
            inner: ModuleBuilder::new(),
            first_err: None,
        }
    }

    pub(crate) fn module(&self) -> &ZirModule {
        self.inner.module()
    }

    pub(crate) fn set_entry(&mut self, func: FuncId) {
        self.inner.set_entry(func);
    }

    pub(crate) fn has_err(&self) -> bool {
        self.first_err.is_some()
    }

    pub(crate) fn latch_err(&mut self, err: JvpError) {
        if self.first_err.is_none() {
            self.first_err = Some(err);
        }
    }

    fn latch<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                self.latch_err(JvpError::from(e));
                fallback
            }
        }
    }

    pub(crate) fn expect_n<const N: usize>(
        &mut self,
        slice: &[ValueId],
        node: NodeId,
        reason: &'static str,
    ) -> [ValueId; N] {
        if let Ok(arr) = slice.try_into() {
            arr
        } else {
            self.latch_err(JvpError::MalformedOperand { node, reason });
            [ValueId(0); N]
        }
    }

    pub(crate) fn finish(self) -> Result<ZirModule, JvpError> {
        if let Some(err) = self.first_err {
            return Err(err);
        }
        Ok(self.inner.finish())
    }

    pub(crate) fn begin_function(
        &mut self,
        name: SymId,
        params: &[ParamSpec],
        exported: bool,
        span: Span,
    ) -> (FuncId, RegionId, Vec<ValueId>) {
        let res = self.inner.begin_function(name, params, exported, span);
        self.latch(res, (FuncId(0), RegionId(0), Vec::new()))
    }

    pub(crate) fn create_region(
        &mut self,
        kind: RegionKind,
        params: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let res = self.inner.create_region(kind, params);
        self.latch(res, (RegionId(0), Vec::new()))
    }

    pub(crate) fn set_region_results(&mut self, region: RegionId, results: &[ValueId]) {
        let res = self.inner.set_region_results(region, results);
        self.latch(res, ());
    }

    pub(crate) fn emit_const(
        &mut self,
        region: RegionId,
        val: ConstVal,
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.inner.emit_const(region, val, fact, span);
        self.latch(res, (NodeId(0), ValueId(0))).1
    }

    pub(crate) fn emit_const_ty(
        &mut self,
        region: RegionId,
        val: ConstVal,
        ty: ZirType,
        span: Span,
    ) -> ValueId {
        self.emit_const(region, val, EdgeFact::typed(ty), span)
    }

    pub(crate) fn emit_prim(
        &mut self,
        region: RegionId,
        op: PrimOp,
        inputs: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.inner.emit_prim(region, op, inputs, fact, span);
        self.latch(res, (NodeId(0), ValueId(0))).1
    }

    pub(crate) fn emit_prim_ty(
        &mut self,
        region: RegionId,
        op: PrimOp,
        inputs: &[ValueId],
        ty: ZirType,
        span: Span,
    ) -> ValueId {
        self.emit_prim(region, op, inputs, EdgeFact::typed(ty), span)
    }

    pub(crate) fn emit_load_param(
        &mut self,
        region: RegionId,
        index: u32,
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.inner.emit_load_param(region, index, fact, span);
        self.latch(res, (NodeId(0), ValueId(0))).1
    }

    pub(crate) fn emit_apply(
        &mut self,
        region: RegionId,
        target: ApplyTarget,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Vec<ValueId> {
        let res = self
            .inner
            .emit_apply(region, target, inputs, out_facts, span);
        self.latch(res, (NodeId(0), Vec::new())).1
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
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.inner.emit_lambda(
            region,
            body,
            param_count,
            result_count,
            captures,
            fact,
            span,
        );
        self.latch(res, (NodeId(0), ValueId(0))).1
    }

    pub(crate) fn emit_gamma(
        &mut self,
        region: RegionId,
        pred: ValueId,
        inputs: &[ValueId],
        branches: &[RegionId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Vec<ValueId> {
        let res = self
            .inner
            .emit_gamma(region, pred, inputs, branches, out_facts, span);
        self.latch(res, (NodeId(0), Vec::new())).1
    }

    pub(crate) fn emit_theta(
        &mut self,
        region: RegionId,
        body: RegionId,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Vec<ValueId> {
        let res = self.inner.emit_theta(region, body, inputs, out_facts, span);
        self.latch(res, (NodeId(0), Vec::new())).1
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
    ) -> Vec<ValueId> {
        let res =
            self.inner
                .emit_else_handle(region, body, arms, default_arm, inputs, out_facts, span);
        self.latch(res, (NodeId(0), Vec::new())).1
    }

    pub(crate) fn emit_return(&mut self, region: RegionId, values: &[ValueId], span: Span) {
        let res = self.inner.emit_return(region, values, span);
        self.latch(res, NodeId(0));
    }
}
