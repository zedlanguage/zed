//! Hash-consed `ZirView` compile-time introspection API (`design/04-06 §8.2`):
//! `O(1)` zero-alloc `kind`, `operands`, `address` (64-hex BLAKE3, compile-time
//! stage only), and `value_type`; iterative `O(n + e)` topological post-order
//! `reachable`; lazy `O(n + e)` `uses` in `reachable` order; deterministic
//! declaration-reference ordering `(unit_name, decl_name, written_pos)`; and
//! `#notReadable` handling for foreign `local` / bodyless `@foreign` decls.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_ds::Id;
use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_span::Span;
use zed_types::TypeId;
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, PortOp, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use super::E_INTROSPECT_STAGE_VIOLATION;
use super::constraints::EvalStage;
use super::zir_view_hash::compute_node_digests;

/// Reason a referenced declaration's ZIR body is `#notReadable` (`design/04-06 §8.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NotReadableReason {
    /// `local` declaration belonging to another compilation unit.
    ForeignLocal,
    /// Bodyless `@foreign` declaration signature.
    BodylessForeign,
}

/// Body readability of a referenced declaration [`ZirRef`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ZirRefReadability {
    /// Body region is readable in the module.
    Readable(RegionId),
    /// Body is opaque (`#notReadable`).
    NotReadable(NotReadableReason),
}

/// Declaration metadata supplied when constructing a [`ZirView`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclRefMeta {
    /// Target ZIR function handle.
    pub func_id: FuncId,
    /// Qualified owning compilation unit name.
    pub unit_name: String,
    /// Semantic declaration name.
    pub decl_name: String,
    /// Written declaration position within the unit (for deterministic ordering).
    pub written_pos: u32,
    /// Static function shape type.
    pub shape_ty: TypeId,
    /// `true` iff declared `local` in a foreign unit (`#notReadable`).
    pub is_foreign_local: bool,
    /// `true` iff declared as a bodyless `@foreign` signature (`#notReadable`).
    pub is_bodyless_foreign: bool,
}

/// Introspected declaration reference exposed by `#reference(arrows: [Ref])`
/// (`design/04-06 §8.2`), ordered strictly by `(unit_name, decl_name, written_pos)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZirRef {
    /// Target ZIR function handle.
    pub func_id: FuncId,
    /// Qualified unit name (primary sort key).
    pub unit_name: String,
    /// Semantic declaration name (secondary sort key).
    pub decl_name: String,
    /// Written position within unit (tertiary sort key).
    pub written_pos: u32,
    /// Static function shape type.
    pub shape: TypeId,
    /// Whether the target body ZIR is readable or `#notReadable`.
    pub zir: ZirRefReadability,
}

/// `Copy`, zero-allocation view of an introspected ZIR node kind (`O(1)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ZirNodeKindView {
    /// Constant literal.
    Const,
    /// Primitive operation.
    Prim(PrimOp),
    /// Nested lambda / closure region.
    Lambda(RegionId),
    /// Direct declaration call (`#reference`).
    Reference(FuncId),
    /// Indirect closure call.
    ApplyIndirect,
    /// Multi-branch `Gamma` conditional/match.
    Gamma,
    /// Tail-controlled `Theta` loop.
    Theta(RegionId),
    /// Failure-atom `ElseHandle` region.
    ElseHandle(RegionId),
    /// Flat N-ary parallel boolean (`&&&` / `|||`) region.
    ParBool,
    /// Work-stealing parallel fork (`ParFork`) region.
    ParFork,
    /// Partial-order DAG schedule (`DagSchedule`) region.
    DagSchedule,
    /// Ordered effectful port interaction.
    PortCall(PortOp),
    /// Region parameter load.
    LoadParam(u32),
    /// Region return.
    Return,
}

#[derive(Clone, Debug, Default)]
struct RegionUseIndex {
    uses_by_val: FastHashMap<ValueId, Vec<NodeId>>,
}

/// Hash-consed introspection view over a [`ZirModule`] (`design/04-06 §8.2`).
#[derive(Clone, Debug)]
pub struct ZirView<'a> {
    module: &'a ZirModule,
    node_digests: Vec<Digest>,
    node_hex_addrs: Vec<String>,
    decl_by_func: FastHashMap<FuncId, ZirRef>,
    lazy_uses: FastHashMap<RegionId, RegionUseIndex>,
}

impl<'a> ZirView<'a> {
    /// Builds a [`ZirView`] over `module`, precomputing canonical α-invariant
    /// 64-hex BLAKE3 node addresses in one iterative `O(V + E)` pass.
    #[must_use]
    pub fn build(module: &'a ZirModule, interner: &Interner, decls: Vec<DeclRefMeta>) -> Self {
        let mut decl_by_func = FastHashMap::default();
        for meta in decls {
            let zir = if meta.is_bodyless_foreign {
                ZirRefReadability::NotReadable(NotReadableReason::BodylessForeign)
            } else if meta.is_foreign_local {
                ZirRefReadability::NotReadable(NotReadableReason::ForeignLocal)
            } else if let Some(fdef) = module.funcs.get(meta.func_id) {
                ZirRefReadability::Readable(fdef.body)
            } else {
                ZirRefReadability::NotReadable(NotReadableReason::BodylessForeign)
            };
            decl_by_func.insert(
                meta.func_id,
                ZirRef {
                    func_id: meta.func_id,
                    unit_name: meta.unit_name,
                    decl_name: meta.decl_name,
                    written_pos: meta.written_pos,
                    shape: meta.shape_ty,
                    zir,
                },
            );
        }
        let node_digests = compute_node_digests(module, interner, &decl_by_func);
        let node_hex_addrs = node_digests.iter().map(Digest::to_hex).collect();
        Self {
            module,
            node_digests,
            node_hex_addrs,
            decl_by_func,
            lazy_uses: FastHashMap::default(),
        }
    }

    /// Returns the `O(1)` zero-allocation [`ZirNodeKindView`] for `node`.
    #[must_use]
    pub fn kind(&self, node: NodeId) -> Option<ZirNodeKindView> {
        let n = self.module.nodes.get(node)?;
        Some(match n.kind {
            NodeKind::Const(_) => ZirNodeKindView::Const,
            NodeKind::Prim(op) => ZirNodeKindView::Prim(op),
            NodeKind::Lambda { body, .. } => ZirNodeKindView::Lambda(body),
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => ZirNodeKindView::Reference(fid),
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } => ZirNodeKindView::ApplyIndirect,
            NodeKind::Gamma { .. } => ZirNodeKindView::Gamma,
            NodeKind::Theta { body } => ZirNodeKindView::Theta(body),
            NodeKind::ElseHandle { body, .. } => ZirNodeKindView::ElseHandle(body),
            NodeKind::ParBool { .. } => ZirNodeKindView::ParBool,
            NodeKind::ParFork { .. } => ZirNodeKindView::ParFork,
            NodeKind::DagSchedule { .. } => ZirNodeKindView::DagSchedule,
            NodeKind::PortCall { op, .. } => ZirNodeKindView::PortCall(op),
            NodeKind::LoadParam { index } => ZirNodeKindView::LoadParam(index),
            NodeKind::Return => ZirNodeKindView::Return,
        })
    }

    /// Returns the `O(1)` zero-allocation input operand slice of `node`.
    #[must_use]
    pub fn operands(&self, node: NodeId) -> Option<&'a [ValueId]> {
        self.module.node_inputs(node)
    }

    /// Returns the `O(1)` zero-allocation canonical 64-hex-digit BLAKE3 address
    /// of `node` (strictly compile-time stage only, `design/04-06 §8.2`).
    pub fn address(
        &self,
        node: NodeId,
        stage: EvalStage,
        span: Span,
    ) -> Result<&str, Box<DiagDoc>> {
        if stage == EvalStage::Runtime {
            return Err(Box::new(
                DiagDoc::error(
                    E_INTROSPECT_STAGE_VIOLATION,
                    span,
                    "`Zir::address` is restricted to compile-time stage",
                )
                .with_note("runtime values cannot observe canonical content addresses"),
            ));
        }
        self.node_hex_addrs
            .get(node.index())
            .map(String::as_str)
            .ok_or_else(|| {
                Box::new(DiagDoc::error(
                    E_INTROSPECT_STAGE_VIOLATION,
                    span,
                    format!("ZIR node `{node}` is out of bounds"),
                ))
            })
    }

    /// Returns the raw canonical BLAKE3 [`Digest`] for `node` in `O(1)`.
    #[must_use]
    pub fn node_digest(&self, node: NodeId) -> Option<Digest> {
        self.node_digests.get(node.index()).copied()
    }

    /// Returns the `O(1)` zero-allocation static [`ZirType`] attached to `val`.
    #[must_use]
    pub fn value_type(&self, val: ValueId) -> Option<&'a ZirType> {
        self.module.edge_fact(val).map(|ef| &ef.ty)
    }

    /// Looks up the [`ZirRef`] descriptor for a direct declaration call `fid`.
    #[must_use]
    pub fn decl_ref(&self, fid: FuncId) -> Option<&ZirRef> {
        self.decl_by_func.get(&fid)
    }

    /// Iterative `O(n + e)` topological post-order DFS of all nodes reachable
    /// from `root_region`, visiting shared DAG nodes strictly once (`design/04-06 §8.2`).
    #[must_use]
    pub fn reachable(&self, root_region: RegionId) -> Vec<NodeId> {
        let mut order = Vec::new();
        let mut visited: FastHashSet<NodeId> = FastHashSet::default();
        let mut stack: Vec<(NodeId, bool)> = Vec::new();
        self.push_region_roots(root_region, &mut stack);
        while let Some((nid, expanded)) = stack.pop() {
            if expanded {
                order.push(nid);
                continue;
            }
            if !visited.insert(nid) {
                continue;
            }
            stack.push((nid, true));
            self.push_node_dependencies(nid, &mut stack);
        }
        order
    }

    /// Returns all nodes in `root_region` referencing `target` in exact
    /// `reachable(root_region)` order, lazily building the per-region index once
    /// in `O(n + e)` (`design/04-06 §8.2`).
    #[must_use]
    pub fn uses(&mut self, root_region: RegionId, target: ValueId) -> &[NodeId] {
        if !self.lazy_uses.contains_key(&root_region) {
            let order = self.reachable(root_region);
            let mut uses_by_val: FastHashMap<ValueId, Vec<NodeId>> = FastHashMap::default();
            for &nid in &order {
                if let Some(inputs) = self.module.node_inputs(nid) {
                    for &v in inputs {
                        let list = uses_by_val.entry(v).or_default();
                        if list.last() != Some(&nid) {
                            list.push(nid);
                        }
                    }
                }
            }
            self.lazy_uses
                .insert(root_region, RegionUseIndex { uses_by_val });
        }
        self.lazy_uses
            .get(&root_region)
            .and_then(|idx| idx.uses_by_val.get(&target))
            .map_or(&[], Vec::as_slice)
    }

    /// Collects all direct declaration references reachable from `root_region`,
    /// deduplicated and deterministically sorted by `(unit_name, decl_name, written_pos)`
    /// — never by content address (`design/04-06 §8.2`).
    #[must_use]
    pub fn refs_for_region(&self, root_region: RegionId) -> Vec<ZirRef> {
        let mut seen: FastHashSet<FuncId> = FastHashSet::default();
        let mut refs = Vec::new();
        for nid in self.reachable(root_region) {
            if let Some(node) = self.module.nodes.get(nid)
                && let NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                } = node.kind
                && seen.insert(fid)
                && let Some(r) = self.decl_by_func.get(&fid)
            {
                refs.push(r.clone());
            }
        }
        refs.sort_by(|a, b| {
            (&a.unit_name, &a.decl_name, a.written_pos).cmp(&(
                &b.unit_name,
                &b.decl_name,
                b.written_pos,
            ))
        });
        refs
    }

    fn push_region_roots(&self, region_id: RegionId, stack: &mut Vec<(NodeId, bool)>) {
        let Some(region) = self.module.regions.get(region_id) else {
            return;
        };
        for &val in region.results.iter().rev() {
            if let Some(vdef) = self.module.values.get(val)
                && let ValueOrigin::NodeOutput { node, .. } = vdef.origin
            {
                stack.push((node, false));
            }
        }
        for &nid in region.nodes.iter().rev() {
            if let Some(n) = self.module.nodes.get(nid)
                && matches!(n.kind, NodeKind::PortCall { .. } | NodeKind::Return)
            {
                stack.push((nid, false));
            }
        }
    }

    fn push_node_dependencies(&self, nid: NodeId, stack: &mut Vec<(NodeId, bool)>) {
        for &val in self
            .module
            .node_inputs(nid)
            .unwrap_or_default()
            .iter()
            .rev()
        {
            if let Some(vdef) = self.module.values.get(val)
                && let ValueOrigin::NodeOutput { node, .. } = vdef.origin
            {
                stack.push((node, false));
            }
        }
        let Some(node) = self.module.nodes.get(nid) else {
            return;
        };
        match node.kind {
            NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => {
                self.push_region_roots(body, stack);
            }
            NodeKind::Gamma { branches }
            | NodeKind::ParBool { branches, .. }
            | NodeKind::ParFork { branches, .. }
            | NodeKind::DagSchedule {
                chunks: branches, ..
            } => {
                for &br in self
                    .module
                    .gamma_branches(branches)
                    .unwrap_or_default()
                    .iter()
                    .rev()
                {
                    self.push_region_roots(br, stack);
                }
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                if let Some(def_reg) = default_arm {
                    self.push_region_roots(def_reg, stack);
                }
                for arm in self.module.else_arms(arms).unwrap_or_default().iter().rev() {
                    self.push_region_roots(arm.handler, stack);
                }
                self.push_region_roots(body, stack);
            }
            _ => {}
        }
    }
}
