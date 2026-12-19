//! Low-level flat-arena node and value-pool emission helpers for [`ModuleBuilder`].

use zed_ds::Id;
use zed_span::Span;

use crate::builder::ModuleBuilder;
use crate::error::ZirError;
use crate::facts::{EdgeFact, Purity};
use crate::ir::{
    IdSpan, Node, NodeId, NodeKind, RegionId, ValueDef, ValueId, ValueOrigin, arena_push,
    checked_u32,
};

impl ModuleBuilder {
    pub(super) fn check_region(&self, region: RegionId) -> Result<(), ZirError> {
        let count = self.module.regions.len();
        if region.index() >= count {
            return Err(ZirError::RegionOutOfBounds { region, count });
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "shared node emission core avoiding temporary input and fact vectors"
    )]
    pub(super) fn emit_node_core(
        &mut self,
        region: RegionId,
        kind: NodeKind,
        prefix_in: Option<ValueId>,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        force_impure: bool,
        span: Span,
    ) -> Result<(NodeId, Vec<ValueId>), ZirError> {
        self.check_region(region)?;
        let in_span = push_pool_with_prefix(&mut self.module.value_pool, prefix_in, inputs)?;
        let nid = NodeId(checked_u32(self.module.nodes.len(), "nodes")?);
        let mut out_ids = Vec::with_capacity(out_facts.len());
        for (idx, fact) in out_facts.iter().enumerate() {
            let mut cloned = fact.clone();
            if force_impure {
                cloned.purity = Purity::Impure;
            }
            let vid = checked_u32(idx, "outputs").and_then(|index| {
                self.push_value(
                    ValueDef {
                        region,
                        origin: ValueOrigin::NodeOutput { node: nid, index },
                        name: None,
                    },
                    cloned,
                )
            })?;
            out_ids.push(vid);
        }
        push_pool_slice(&mut self.module.value_pool, &out_ids, "value_pool").and_then(|out_span| {
            self.push_node_record(region, kind, in_span, out_span, span)
                .map(|pushed_nid| (pushed_nid, out_ids))
        })
    }

    pub(super) fn emit_single_out(
        &mut self,
        region: RegionId,
        kind: NodeKind,
        inputs: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> Result<(NodeId, ValueId), ZirError> {
        self.check_region(region)?;
        push_pool_slice(&mut self.module.value_pool, inputs, "value_pool").and_then(|in_span| {
            checked_u32(self.module.nodes.len(), "nodes").and_then(|raw_nid| {
                let def = ValueDef {
                    region,
                    origin: ValueOrigin::NodeOutput {
                        node: NodeId(raw_nid),
                        index: 0,
                    },
                    name: None,
                };
                self.push_value(def, fact).and_then(|vid| {
                    checked_u32(self.module.value_pool.len(), "value_pool").and_then(|out_start| {
                        self.module.value_pool.push(vid);
                        let out_span = IdSpan::new(out_start, 1);
                        self.push_node_record(region, kind, in_span, out_span, span)
                            .map(|pushed_nid| (pushed_nid, vid))
                    })
                })
            })
        })
    }

    fn push_node_record(
        &mut self,
        region: RegionId,
        kind: NodeKind,
        inputs: IdSpan,
        outputs: IdSpan,
        span: Span,
    ) -> Result<NodeId, ZirError> {
        let node = Node {
            region,
            kind,
            inputs,
            outputs,
        };
        arena_push(&mut self.module.nodes, node, "nodes").inspect(|&pushed_nid| {
            self.module.node_spans.push(span);
            if let Some(reg) = self.module.regions.get_mut(region) {
                reg.nodes.push(pushed_nid);
            }
        })
    }

    pub(super) fn push_value(
        &mut self,
        def: ValueDef,
        fact: EdgeFact,
    ) -> Result<ValueId, ZirError> {
        arena_push(&mut self.module.values, def, "values").inspect(|_| {
            self.module.edge_facts.push(fact);
        })
    }
}

fn push_pool_with_prefix(
    pool: &mut Vec<ValueId>,
    prefix: Option<ValueId>,
    inputs: &[ValueId],
) -> Result<IdSpan, ZirError> {
    match prefix {
        Some(first) => checked_u32(pool.len(), "value_pool").and_then(|start| {
            checked_u32(1 + inputs.len(), "value_pool").map(|len| {
                pool.reserve(1 + inputs.len());
                pool.push(first);
                pool.extend_from_slice(inputs);
                IdSpan::new(start, len)
            })
        }),
        None => push_pool_slice(pool, inputs, "value_pool"),
    }
}

pub(super) fn push_pool_slice<T: Copy>(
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
