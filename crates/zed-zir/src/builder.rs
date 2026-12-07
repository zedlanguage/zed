//! Scoped RVSDG builder for constructing valid flat-arena [`ZirModule`] graphs.
//!
//! All allocations append directly into [`ZirModule`]'s flat arenas and pools
//! with parallel `node_spans` and `edge_facts` maintained in lockstep.

use zed_ds::{BitSet, Id};
use zed_intern::SymId;
use zed_span::Span;

use crate::error::ZirError;
use crate::facts::{EdgeFact, Purity, ZirType};
use crate::ir::{
    ApplyTarget, ConstId, ConstVal, ElseArm, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind,
    PortOp, PrimOp, Region, RegionId, RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule,
    arena_push, checked_u32,
};
use crate::keypath::ValueKeyPath;
use crate::keypath_hash::validate_keypath_entry;
use crate::remap::NodeRemapInfo;

/// Parameter descriptor passed when creating a region.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamSpec {
    /// Optional debug binder name (ignored by α-invariant hashing).
    pub name: Option<SymId>,
    /// Explicit edge fact attached to the bound parameter value.
    pub fact: EdgeFact,
}

impl ParamSpec {
    /// Creates an unnamed parameter with `fact`.
    #[must_use]
    pub const fn new(fact: EdgeFact) -> Self {
        Self { name: None, fact }
    }

    /// Creates a named parameter with `fact`.
    #[must_use]
    pub const fn named(name: SymId, fact: EdgeFact) -> Self {
        Self {
            name: Some(name),
            fact,
        }
    }

    /// Creates a named parameter with a simple [`ZirType`].
    #[must_use]
    pub const fn typed(name: Option<SymId>, ty: ZirType) -> Self {
        Self {
            name,
            fact: EdgeFact::typed(ty),
        }
    }
}

/// Incremental flat-arena builder producing a [`ZirModule`].
#[derive(Clone, Debug, Default)]
pub struct ModuleBuilder {
    module: ZirModule,
    keypath_seen: BitSet,
    remap_seen: BitSet,
}

impl ModuleBuilder {
    /// Creates an empty builder.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            module: ZirModule::new(),
            keypath_seen: BitSet::new(),
            remap_seen: BitSet::new(),
        }
    }

    /// Borrows the module under construction.
    #[must_use]
    pub const fn module(&self) -> &ZirModule {
        &self.module
    }

    pub(crate) fn module_mut(&mut self) -> &mut ZirModule {
        &mut self.module
    }

    /// Records an `@intrinsic("<id>")` tag for top-level function `func`.
    pub fn record_intrinsic(&mut self, func: FuncId, id: crate::IntrinsicId) {
        self.module
            .intrinsics
            .push(crate::IntrinsicTag { func, id });
    }

    /// Marks top-level function `func` as `@cryptosafe` for constant-time intrinsic gating.
    pub fn record_cryptosafe(&mut self, func: FuncId) {
        self.module.cryptosafe_funcs.push(func);
    }

    /// Consumes the builder and returns the completed [`ZirModule`].
    #[must_use]
    pub fn finish(self) -> ZirModule {
        self.module
    }

    /// Sets the designated entry function.
    pub fn set_entry(&mut self, func: FuncId) {
        self.module.entry = Some(func);
    }

    /// Interns a constant payload in the module constant pool and returns its [`ConstId`].
    pub fn add_const(&mut self, val: ConstVal) -> Result<ConstId, ZirError> {
        arena_push(&mut self.module.consts, val, "consts")
    }

    /// Creates a new [`Region`] of `kind` with the given parameters and returns `(region_id, param_values)`.
    pub fn create_region(
        &mut self,
        kind: RegionKind,
        params: &[ParamSpec],
    ) -> Result<(RegionId, Vec<ValueId>), ZirError> {
        let rid = arena_push(
            &mut self.module.regions,
            Region {
                kind,
                params: Vec::with_capacity(params.len()),
                nodes: Vec::new(),
                results: Vec::new(),
            },
            "regions",
        )?;

        let mut param_ids = Vec::with_capacity(params.len());
        for (idx, spec) in params.iter().enumerate() {
            let slot = checked_u32(idx, "params")?;
            let vid = self.push_value(
                ValueDef {
                    region: rid,
                    origin: ValueOrigin::RegionParam {
                        region: rid,
                        index: slot,
                    },
                    name: spec.name,
                },
                spec.fact.clone(),
            )?;
            param_ids.push(vid);
        }
        if let Some(region) = self.module.regions.get_mut(rid) {
            region.params = param_ids.clone();
        }
        Ok((rid, param_ids))
    }

    /// Sets the result values yielded by `region`.
    pub fn set_region_results(
        &mut self,
        region: RegionId,
        results: &[ValueId],
    ) -> Result<(), ZirError> {
        let count = self.module.regions.len();
        let reg = self
            .module
            .regions
            .get_mut(region)
            .ok_or(ZirError::RegionOutOfBounds { region, count })?;
        reg.results.clear();
        reg.results.extend_from_slice(results);
        Ok(())
    }

    /// Registers a top-level function owning `body` and returns its [`FuncId`].
    pub fn add_function(
        &mut self,
        name: SymId,
        body: RegionId,
        exported: bool,
        span: Span,
    ) -> Result<FuncId, ZirError> {
        arena_push(
            &mut self.module.funcs,
            FuncDef {
                name,
                body,
                exported,
                span,
            },
            "funcs",
        )
    }

    /// Convenience helper creating a `RegionKind::Function` region and registering a [`FuncDef`].
    pub fn begin_function(
        &mut self,
        name: SymId,
        params: &[ParamSpec],
        exported: bool,
        span: Span,
    ) -> Result<(FuncId, RegionId, Vec<ValueId>), ZirError> {
        self.create_region(RegionKind::Function, params)
            .and_then(|(body, param_vals)| {
                self.add_function(name, body, exported, span)
                    .map(|fid| (fid, body, param_vals))
            })
    }

    /// Updates the [`EdgeFact`] attached to `value`.
    pub fn set_fact(&mut self, value: ValueId, fact: EdgeFact) -> Result<(), ZirError> {
        let count = self.module.values.len();
        let slot = self
            .module
            .edge_facts
            .get_mut(value.index())
            .ok_or(ZirError::ValueOutOfBounds { value, count })?;
        *slot = fact;
        Ok(())
    }

    /// Attaches a provenance [`ValueKeyPath`] descriptor to an existing SSA value.
    pub fn attach_keypath(&mut self, kp: ValueKeyPath) -> Result<(), ZirError> {
        validate_keypath_entry(&kp, self.module.values.len())?;
        if !self.keypath_seen.insert(kp.value.index()) {
            return Err(ZirError::InvalidKeyPath {
                value: kp.value,
                reason: "duplicate keypath annotation on value",
            });
        }
        self.module.keypaths.push(kp);
        Ok(())
    }

    pub(crate) fn push_remap_unchecked(&mut self, info: NodeRemapInfo) -> Result<(), ZirError> {
        if !self.remap_seen.insert(info.node.index()) {
            return Err(ZirError::InvalidRemap {
                node: info.node,
                reason: "duplicate remap metadata on node",
            });
        }
        self.module.remaps.push(info);
        Ok(())
    }

    /// Emits a `Const` node into `region` with `fact` and returns `(node_id, output_value)`.
    pub fn emit_const(
        &mut self,
        region: RegionId,
        val: ConstVal,
        fact: EdgeFact,
        span: Span,
    ) -> Result<(NodeId, ValueId), ZirError> {
        self.add_const(val)
            .and_then(|cid| self.emit_single_out(region, NodeKind::Const(cid), &[], fact, span))
    }

    /// Emits a `Prim` node into `region` and returns `(node_id, output_value)`.
    pub fn emit_prim(
        &mut self,
        region: RegionId,
        op: PrimOp,
        inputs: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> Result<(NodeId, ValueId), ZirError> {
        self.emit_single_out(region, NodeKind::Prim(op), inputs, fact, span)
    }

    /// Emits a `Lambda` closure node owning `body` with explicit `captures`.
    #[expect(
        clippy::too_many_arguments,
        reason = "lambda emission takes region, body, call/result arities, captures, fact, and span"
    )]
    pub fn emit_lambda(
        &mut self,
        region: RegionId,
        body: RegionId,
        param_count: u32,
        result_count: u32,
        captures: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> Result<(NodeId, ValueId), ZirError> {
        let kind = NodeKind::Lambda {
            body,
            param_count,
            result_count,
        };
        self.emit_single_out(region, kind, captures, fact, span)
    }

    /// Emits a direct or indirect `Apply` node into `region`.
    pub fn emit_apply(
        &mut self,
        region: RegionId,
        target: ApplyTarget,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Result<(NodeId, Vec<ValueId>), ZirError> {
        self.emit_node(region, NodeKind::Apply { target }, inputs, out_facts, span)
    }

    /// Emits a `Gamma` multi-way branch node owning `branches`.
    pub fn emit_gamma(
        &mut self,
        region: RegionId,
        predicate: ValueId,
        forwarded: &[ValueId],
        branches: &[RegionId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Result<(NodeId, Vec<ValueId>), ZirError> {
        let branch_res = push_pool_slice(&mut self.module.region_pool, branches, "region_pool");
        branch_res.and_then(|branch_span| {
            let mut inputs = Vec::with_capacity(1 + forwarded.len());
            inputs.push(predicate);
            inputs.extend_from_slice(forwarded);
            self.emit_node(
                region,
                NodeKind::Gamma {
                    branches: branch_span,
                },
                &inputs,
                out_facts,
                span,
            )
        })
    }

    /// Emits a `Theta` structured loop node owning `body`.
    pub fn emit_theta(
        &mut self,
        region: RegionId,
        body: RegionId,
        loop_carried: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Result<(NodeId, Vec<ValueId>), ZirError> {
        self.emit_node(
            region,
            NodeKind::Theta { body },
            loop_carried,
            out_facts,
            span,
        )
    }

    /// Emits an `ElseHandle` failure-atom dispatch node.
    #[expect(
        clippy::too_many_arguments,
        reason = "ElseHandle structurally requires body, arms, default arm, inputs, facts, and span"
    )]
    pub fn emit_else_handle(
        &mut self,
        region: RegionId,
        body: RegionId,
        arms: &[ElseArm],
        default_arm: Option<RegionId>,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Result<(NodeId, Vec<ValueId>), ZirError> {
        let arm_res = push_pool_slice(&mut self.module.else_arm_pool, arms, "else_arm_pool");
        arm_res.and_then(|arm_span| {
            let kind = NodeKind::ElseHandle {
                body,
                arms: arm_span,
                default_arm,
            };
            self.emit_node(region, kind, inputs, out_facts, span)
        })
    }

    /// Emits a `PortCall` node into `region`.
    pub fn emit_port_call(
        &mut self,
        region: RegionId,
        port: SymId,
        op: PortOp,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Result<(NodeId, Vec<ValueId>), ZirError> {
        let mut impure_facts = out_facts.to_vec();
        for f in &mut impure_facts {
            f.purity = Purity::Impure;
        }
        self.emit_node(
            region,
            NodeKind::PortCall { port, op },
            inputs,
            &impure_facts,
            span,
        )
    }

    /// Emits an explicit `LoadParam` node reading `region.params[index]`.
    pub fn emit_load_param(
        &mut self,
        region: RegionId,
        index: u32,
        fact: EdgeFact,
        span: Span,
    ) -> Result<(NodeId, ValueId), ZirError> {
        self.emit_single_out(region, NodeKind::LoadParam { index }, &[], fact, span)
    }

    /// Emits an explicit `Return` node forwarding `values`.
    pub fn emit_return(
        &mut self,
        region: RegionId,
        values: &[ValueId],
        span: Span,
    ) -> Result<NodeId, ZirError> {
        let (nid, _) = self.emit_node(region, NodeKind::Return, values, &[], span)?;
        Ok(nid)
    }

    /// Low-level helper emitting any [`NodeKind`] with explicit input values and output facts.
    pub fn emit_node(
        &mut self,
        region: RegionId,
        kind: NodeKind,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Result<(NodeId, Vec<ValueId>), ZirError> {
        let reg_count = self.module.regions.len();
        if region.index() >= reg_count {
            return Err(ZirError::RegionOutOfBounds {
                region,
                count: reg_count,
            });
        }
        let in_span = push_pool_slice(&mut self.module.value_pool, inputs, "value_pool")?;
        let nid = NodeId(checked_u32(self.module.nodes.len(), "nodes")?);

        let mut out_ids = Vec::with_capacity(out_facts.len());
        for (idx, fact) in out_facts.iter().enumerate() {
            let slot = checked_u32(idx, "outputs")?;
            let vid = self.push_value(
                ValueDef {
                    region,
                    origin: ValueOrigin::NodeOutput {
                        node: nid,
                        index: slot,
                    },
                    name: None,
                },
                fact.clone(),
            )?;
            out_ids.push(vid);
        }
        let out_span = push_pool_slice(&mut self.module.value_pool, &out_ids, "value_pool")?;
        let pushed_nid = arena_push(
            &mut self.module.nodes,
            Node {
                region,
                kind,
                inputs: in_span,
                outputs: out_span,
            },
            "nodes",
        )?;
        self.module.node_spans.push(span);
        if let Some(reg) = self.module.regions.get_mut(region) {
            reg.nodes.push(pushed_nid);
        }
        Ok((pushed_nid, out_ids))
    }

    fn emit_single_out(
        &mut self,
        region: RegionId,
        kind: NodeKind,
        inputs: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> Result<(NodeId, ValueId), ZirError> {
        let (nid, outs) = self.emit_node(region, kind, inputs, &[fact], span)?;
        Ok((nid, outs[0]))
    }

    fn push_value(&mut self, def: ValueDef, fact: EdgeFact) -> Result<ValueId, ZirError> {
        arena_push(&mut self.module.values, def, "values").inspect(|_| {
            self.module.edge_facts.push(fact);
        })
    }
}

fn push_pool_slice<T: Copy>(
    pool: &mut Vec<T>,
    slice: &[T],
    what: &'static str,
) -> Result<IdSpan, ZirError> {
    checked_u32(pool.len(), what).and_then(|start| {
        checked_u32(slice.len(), what).map(|len| {
            pool.extend_from_slice(slice);
            IdSpan::new(start, len)
        })
    })
}
