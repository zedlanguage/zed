//! Zero-allocation `Theta` string/bytes builder and concat-chain fusion (`string_builder_fuse`).
//!
//! Performs two strictly sound, `@cryptosafe`-respecting RVSDG rewrites:
//! 1. **Multi-way concat-chain fusion (`chain`):** Flattens associative `StrConcat`
//!    (`Add`/`SeqConcat` on `Utf8String`) and `BytesConcat` trees, folding empty-string/
//!    empty-bytes identities and adjacent constants, coalescing `BytesMake` batches, and
//!    lowering `k >= 3` string concat chains into a single exact-size `ArrayMake` + `StrJoin`
//!    pass instead of `k - 1` intermediate heap allocations.
//! 2. **`Theta` loop-carried builder fusion (`theta_builder`):** Recognizes uniquely owned
//!    (`RC == 1`) loop-carried `acc' = acc ++ chunk` string (and `StrBytes`-chunk bytes)
//!    accumulation inside `Theta` loops (direct or `Gamma`-guarded, straight-line or
//!    `Gamma`-branched), lowering into amortized `O(n)` `ArrayPush` accumulation followed
//!    by a single exact-size `StrJoin(chunks, "")` pass after the loop.

#![forbid(unsafe_code)]

mod bytes_chain;
mod chain;
#[cfg(test)]
mod tests;
mod theta_builder;

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    ConstId, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, RegionId, ValueDef,
    ValueId, ValueOrigin, ZirModule, ZirType, validate_module,
};

use crate::wave_o8_util::{compute_region_preorder_and_crypto, push_value_pool};

/// Summary counters produced by [`fuse_string_builders`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StringBuilderFuseReport {
    /// Multi-way `StrConcat` chains lowered to single-pass `ArrayMake` + `StrJoin`.
    pub str_chains_fused: usize,
    /// Empty-string / empty-bytes identities and adjacent constants folded.
    pub identities_folded: usize,
    /// Multi-way `BytesConcat` chains coalesced or balanced.
    pub bytes_chains_fused: usize,
    /// `Theta` loops lowered from `O(n^2)` concat accumulation to `O(n)` builder + `StrJoin`.
    pub theta_builders_fused: usize,
    /// Regions skipped due to `@cryptosafe` barrier.
    pub cryptosafe_skipped: usize,
}

impl StringBuilderFuseReport {
    /// Returns the total number of semantic-preserving rewrites applied.
    #[must_use]
    pub const fn total_rewrites(&self) -> usize {
        self.str_chains_fused
            + self.identities_folded
            + self.bytes_chains_fused
            + self.theta_builders_fused
    }

    /// Returns `true` iff at least one rewrite fired.
    #[must_use]
    pub const fn changed(&self) -> bool {
        self.total_rewrites() > 0
    }
}

/// Runs multi-way concat-chain fusion and `Theta` string/bytes builder fusion across `module`.
pub fn fuse_string_builders(module: &mut ZirModule) -> StringBuilderFuseReport {
    let mut report = StringBuilderFuseReport::default();
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let gamma_parents = build_gamma_parent_map(module);
    for &rid in &preorder {
        if in_crypto.get(rid.index()).copied().unwrap_or(false) {
            report.cryptosafe_skipped += 1;
            continue;
        }
        theta_builder::fuse_theta_builders_in_region(module, rid, &gamma_parents, &mut report);
        chain::fuse_concat_chains_in_region(module, rid, &mut report);
    }
    report
}

fn build_gamma_parent_map(module: &ZirModule) -> FastHashMap<RegionId, NodeId> {
    let mut map = FastHashMap::default();
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Gamma { branches } = node.kind {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                map.entry(br).or_insert(nid);
            }
        }
    }
    map
}

pub(super) fn unwrap_gamma_param(
    module: &ZirModule,
    gamma_parents: &FastHashMap<RegionId, NodeId>,
    mut vid: ValueId,
) -> ValueId {
    for _ in 0..4 {
        let Some(ValueOrigin::RegionParam { region, index }) =
            module.values.get(vid).map(|v| v.origin)
        else {
            break;
        };
        let Some(&gnid) = gamma_parents.get(&region) else {
            break;
        };
        let Some(outer) = module
            .node_inputs(gnid)
            .and_then(|ins| ins.get(1 + index as usize))
            .copied()
        else {
            break;
        };
        vid = outer;
    }
    vid
}

/// Runs [`fuse_string_builders`] and rolls back to a clean snapshot if ZIR validation fails.
pub fn fuse_string_builders_validated(module: &mut ZirModule) -> StringBuilderFuseReport {
    if validate_module(module).is_err() {
        return StringBuilderFuseReport::default();
    }
    let snapshot = module.clone();
    let report = fuse_string_builders(module);
    if report.changed() && validate_module(module).is_err() {
        *module = snapshot;
        return StringBuilderFuseReport::default();
    }
    report
}

/// Returns `true` iff `vid` has a known `ZirType::Str` edge fact.
pub(super) fn is_str_val(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_facts
        .get(vid.index())
        .is_some_and(|ef| ef.ty == ZirType::Str)
}

/// Returns `true` iff `nid` is a binary string concatenation (`Add` or `SeqConcat` on `Utf8String`).
pub(super) fn is_str_concat_node(module: &ZirModule, nid: NodeId) -> bool {
    let is_op = module
        .nodes
        .get(nid)
        .is_some_and(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Add | PrimOp::SeqConcat)));
    if !is_op {
        return false;
    }
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    ins.len() == 2
        && outs.len() == 1
        && is_str_val(module, outs[0])
        && is_str_val(module, ins[0])
        && is_str_val(module, ins[1])
}

/// Returns the constant string literal of `vid`, if `vid` is a `ConstVal::Str` node output.
pub(super) fn str_const_of(module: &ZirModule, vid: ValueId) -> Option<&str> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    match module.consts.get(cid) {
        Some(ConstVal::Str(s)) => Some(s.as_str()),
        _ => None,
    }
}

/// Returns `true` iff `vid` is the empty string literal `""`.
pub(super) fn is_empty_str_const(module: &ZirModule, vid: ValueId) -> bool {
    str_const_of(module, vid).is_some_and(str::is_empty)
}

/// Emits a new single-output node in `region` (caller inserts `NodeId` into `region.nodes`).
pub(super) fn alloc_1out_node(
    module: &mut ZirModule,
    region: RegionId,
    kind: NodeKind,
    inputs: &[ValueId],
    ty: ZirType,
) -> (NodeId, ValueId) {
    let in_span = push_value_pool(module, inputs);
    let nid = module.nodes.push(Node {
        region,
        kind,
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(Span::synthetic());
    let vid = module.values.push(ValueDef {
        region,
        origin: ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        name: None,
    });
    module.edge_facts.push(EdgeFact::typed(ty));
    let out_span = push_value_pool(module, &[vid]);
    if let Some(n) = module.nodes.get_mut(nid) {
        n.outputs = out_span;
    }
    (nid, vid)
}

/// Neutralizes a single-output node into `Const(unit_cid)` with empty inputs.
pub(super) fn neutralize_node(module: &mut ZirModule, nid: NodeId, unit_cid: ConstId) {
    if let Some(n) = module.nodes.get_mut(nid) {
        n.kind = NodeKind::Const(unit_cid);
        n.inputs = IdSpan::EMPTY;
    }
    let outs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    for ov in outs {
        if let Some(ef) = module.edge_facts.get_mut(ov.index()) {
            *ef = EdgeFact::typed(ZirType::Unit);
        }
    }
}
