//! Static last-use memory planning stub and backwards-compatible [`ZirGraph`] surface.
//!
//! Preserves the existing `ZirGraph`, `ZirRegion`, `ZirNode`, `ZirOp`,
//! `OwnershipMode`, and `MemoryPlan` APIs consumed by `zed-opt`, `zed-verify`,
//! `zed-codegen`, and `zed-driver`, while providing a lossless bridge into the
//! canonical flat-arena RVSDG [`ZirModule`].

use zed_hash::{ContentAddress, FramedHasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;

use crate::builder::{ModuleBuilder, ParamSpec};
use crate::error::ZirError;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, NodeId, PrimOp, RegionId, RegionKind, ValueId, ZirModule};

/// Ownership mode assigned by static last-use analysis (Perceus-style RC planning).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OwnershipMode {
    /// Callee or consumer takes ownership and must drop or forward the value.
    Owned,
    /// Consumer borrows the value without incrementing or decrementing RC.
    Borrowed,
}

/// Operation performed by a legacy [`ZirNode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ZirOp {
    /// 64-bit signed integer constant.
    ConstI64(i64),
    /// Boolean constant.
    ConstBool(bool),
    /// Exact integer addition of two node outputs.
    AddI64,
    /// Exact integer subtraction of two node outputs.
    SubI64,
    /// Exact integer multiplication of two node outputs.
    MulI64,
    /// Tuple construction from input nodes.
    MakeTuple,
    /// Conditional selection `(cond, then_val, else_val)`.
    Select,
}

/// Single node inside a legacy [`ZirRegion`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZirNode {
    /// Operation discriminant and immediate payload.
    pub op: ZirOp,
    /// Indices of earlier nodes in the same region whose outputs feed this node.
    pub inputs: Vec<NodeId>,
}

/// Acyclic data-dependency region (topologically ordered by [`NodeId`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ZirRegion {
    /// Nodes in strict topological order (every input must satisfy `input.0 < node_idx`).
    pub nodes: Vec<ZirNode>,
    /// Output node returned by the region, if non-empty.
    pub result: Option<NodeId>,
}

/// Complete legacy ZIR module graph.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ZirGraph {
    /// Regions stored in a flat vector; region 0 is the root region.
    pub regions: Vec<ZirRegion>,
}

/// Static ownership plan for every node input in a [`ZirGraph`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemoryPlan {
    /// Per-region, per-node, per-input ownership decisions.
    pub input_modes: Vec<Vec<Vec<OwnershipMode>>>,
}

impl ZirGraph {
    /// Validates topological DAG order, arities, and result handles in `O(V + E)`.
    pub fn validate(&self) -> Result<(), ZirError> {
        if self.regions.is_empty() {
            return Err(ZirError::EmptyGraph);
        }
        for (r_idx, region) in self.regions.iter().enumerate() {
            let rid = RegionId(u32::try_from(r_idx).unwrap_or(u32::MAX));
            for (n_idx, node) in region.nodes.iter().enumerate() {
                let nid = NodeId(u32::try_from(n_idx).unwrap_or(u32::MAX));
                if let Some(expected) = fixed_arity(node.op)
                    && node.inputs.len() != expected
                {
                    return Err(ZirError::ArityMismatch {
                        region: rid,
                        node: nid,
                        expected,
                        got: node.inputs.len(),
                    });
                }
                for &inp in &node.inputs {
                    if inp.0 as usize >= n_idx {
                        return Err(ZirError::NonTopologicalInput {
                            region: rid,
                            node: nid,
                            input: inp,
                        });
                    }
                }
            }
            if let Some(res) = region.result
                && (res.0 as usize) >= region.nodes.len()
            {
                return Err(ZirError::InvalidResult {
                    region: rid,
                    result: res,
                });
            }
        }
        Ok(())
    }

    /// Computes a deterministic, domain-separated BLAKE3-256 content address.
    #[must_use]
    pub fn content_address(&self) -> ContentAddress {
        let mut h = FramedHasher::with_domain("zed.zir.v1");
        h.write_u64(self.regions.len() as u64);
        for region in &self.regions {
            h.write_u64(region.nodes.len() as u64);
            for node in &region.nodes {
                hash_op(&mut h, node.op);
                h.write_u64(node.inputs.len() as u64);
                for &inp in &node.inputs {
                    h.write_u32(inp.0);
                }
            }
            match region.result {
                Some(res) => {
                    h.write_tag(1);
                    h.write_u32(res.0);
                }
                None => h.write_tag(0),
            }
        }
        h.finish()
    }

    /// Computes a last-use ownership plan in `O(V + E)`: the final use of each
    /// node output receives [`OwnershipMode::Owned`], earlier uses [`OwnershipMode::Borrowed`].
    #[must_use]
    pub fn plan_memory(&self) -> MemoryPlan {
        let mut input_modes = Vec::with_capacity(self.regions.len());
        for region in &self.regions {
            let mut last_use: Vec<Option<(usize, usize)>> = vec![None; region.nodes.len()];
            for (n_idx, node) in region.nodes.iter().enumerate() {
                for (i_idx, &inp) in node.inputs.iter().enumerate() {
                    if let Some(slot) = last_use.get_mut(inp.0 as usize) {
                        *slot = Some((n_idx, i_idx));
                    }
                }
            }
            let mut region_modes = Vec::with_capacity(region.nodes.len());
            for (n_idx, node) in region.nodes.iter().enumerate() {
                let mut modes = Vec::with_capacity(node.inputs.len());
                for (i_idx, &inp) in node.inputs.iter().enumerate() {
                    let is_returned = region.result == Some(inp);
                    let is_last = !is_returned
                        && last_use.get(inp.0 as usize).copied().flatten() == Some((n_idx, i_idx));
                    modes.push(if is_last {
                        OwnershipMode::Owned
                    } else {
                        OwnershipMode::Borrowed
                    });
                }
                region_modes.push(modes);
            }
            input_modes.push(region_modes);
        }
        MemoryPlan { input_modes }
    }

    /// Lifts a validated [`ZirGraph`] into a canonical flat-arena RVSDG [`ZirModule`].
    pub fn to_module(&self, interner: &mut Interner) -> Result<ZirModule, ZirError> {
        self.validate()?;
        let mut builder = ModuleBuilder::new();
        for (idx, region) in self.regions.iter().enumerate() {
            let name = interner.intern(&format!("region_{idx}"));
            let (fid, rid, _) = builder.begin_function(name, &[], idx == 0, Span::synthetic())?;
            if idx == 0 {
                builder.set_entry(fid);
            }
            let mut vals: Vec<ValueId> = Vec::with_capacity(region.nodes.len());
            for node in &region.nodes {
                let inputs: Vec<ValueId> = node
                    .inputs
                    .iter()
                    .filter_map(|inp| vals.get(inp.0 as usize).copied())
                    .collect();
                let out = lower_legacy_node(&mut builder, rid, node.op, &inputs)?;
                vals.push(out);
            }
            if let Some(res) = region.result
                && let Some(&res_val) = vals.get(res.0 as usize)
            {
                builder.set_region_results(rid, &[res_val])?;
            }
        }
        Ok(builder.finish())
    }
}

fn lower_legacy_node(
    builder: &mut ModuleBuilder,
    rid: RegionId,
    op: ZirOp,
    inputs: &[ValueId],
) -> Result<ValueId, ZirError> {
    let span = Span::synthetic();
    match op {
        ZirOp::ConstI64(v) => Ok(builder
            .emit_const(
                rid,
                ConstVal::Int(Int::from(v)),
                EdgeFact::typed(ZirType::Int),
                span,
            )?
            .1),
        ZirOp::ConstBool(b) => Ok(builder
            .emit_const(rid, ConstVal::Bool(b), EdgeFact::typed(ZirType::Bool), span)?
            .1),
        ZirOp::AddI64 => Ok(builder
            .emit_prim(
                rid,
                PrimOp::Add,
                inputs,
                EdgeFact::typed(ZirType::Int),
                span,
            )?
            .1),
        ZirOp::SubI64 => Ok(builder
            .emit_prim(
                rid,
                PrimOp::Sub,
                inputs,
                EdgeFact::typed(ZirType::Int),
                span,
            )?
            .1),
        ZirOp::MulI64 => Ok(builder
            .emit_prim(
                rid,
                PrimOp::Mul,
                inputs,
                EdgeFact::typed(ZirType::Int),
                span,
            )?
            .1),
        ZirOp::MakeTuple => {
            let elem_tys: Vec<ZirType> = inputs
                .iter()
                .map(|&v| {
                    builder
                        .module()
                        .edge_fact(v)
                        .map_or(ZirType::Unknown, |f| f.ty.clone())
                })
                .collect();
            Ok(builder
                .emit_prim(
                    rid,
                    PrimOp::TupleMake,
                    inputs,
                    EdgeFact::typed(ZirType::Tuple(elem_tys)),
                    span,
                )?
                .1)
        }
        ZirOp::Select => lower_legacy_select(builder, rid, inputs, span),
    }
}

fn lower_legacy_select(
    builder: &mut ModuleBuilder,
    rid: RegionId,
    inputs: &[ValueId],
    span: Span,
) -> Result<ValueId, ZirError> {
    let [cond, then_val, else_val] = *inputs else {
        return Err(ZirError::ArityMismatch {
            region: rid,
            node: NodeId(0),
            expected: 3,
            got: inputs.len(),
        });
    };
    let then_fact = builder
        .module()
        .edge_fact(then_val)
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    let else_fact = builder
        .module()
        .edge_fact(else_val)
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    let specs = [ParamSpec::new(then_fact.clone()), ParamSpec::new(else_fact)];
    let (r_false, p_false) = builder.create_region(RegionKind::GammaBranch, &specs)?;
    builder.set_region_results(r_false, &[p_false[1]])?;
    let (r_true, p_true) = builder.create_region(RegionKind::GammaBranch, &specs)?;
    builder.set_region_results(r_true, &[p_true[0]])?;
    let (_, outs) = builder.emit_gamma(
        rid,
        cond,
        &[then_val, else_val],
        &[r_false, r_true],
        &[then_fact],
        span,
    )?;
    Ok(outs[0])
}

fn fixed_arity(op: ZirOp) -> Option<usize> {
    match op {
        ZirOp::ConstI64(_) | ZirOp::ConstBool(_) => Some(0),
        ZirOp::AddI64 | ZirOp::SubI64 | ZirOp::MulI64 => Some(2),
        ZirOp::Select => Some(3),
        ZirOp::MakeTuple => None,
    }
}

fn hash_op(h: &mut FramedHasher, op: ZirOp) {
    match op {
        ZirOp::ConstI64(v) => {
            h.write_tag(1);
            h.write_i64(v);
        }
        ZirOp::ConstBool(b) => {
            h.write_tag(2);
            h.write_tag(u8::from(b));
        }
        ZirOp::AddI64 => h.write_tag(3),
        ZirOp::SubI64 => h.write_tag(4),
        ZirOp::MulI64 => h.write_tag(5),
        ZirOp::MakeTuple => h.write_tag(6),
        ZirOp::Select => h.write_tag(7),
    }
}
