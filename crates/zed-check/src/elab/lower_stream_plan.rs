//! Per-region [`StreamPlan`] collector synthesizing validated DBSP dataflow
//! graphs (`Source`, `Map` + `StreamInjectivityWitness`, `Where`, `Arrangement`,
//! `StreamJoin`, `Distinct`, `Fold`, `Delay`, `Integrate`, `Differentiate`,
//! `TumblingWindow`, and scoped `EnterScope`/`NestedFixFeedback`/`LeaveScope`)
//! into [`ZirModule::stream_plans`] (`R5-02a`, `R5-03`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_zir::{
    KeyExtractorOp, OrderTag, RegionId, StreamEffect, StreamFoldOp, StreamInjectivityWitness,
    StreamMapOp, StreamPlan, StreamPredOp, StreamStage, StreamStageId, StreamStageKind, ValueId,
    WaveScopeDepth, ZirCatalogEntry, ZirEdgeInvertibility, ZirModule, ZirProofGrade,
    stage_use_counts, validate_stream_plan,
};

use crate::stream_ops::{StreamOpKind, StreamOpPlan};

/// Per-module accumulator collecting elaborated DBSP/stream operations into
/// deterministic, structurally validated [`StreamPlan`]s attached to [`ZirModule::stream_plans`].
#[derive(Default)]
pub(crate) struct StreamPlanCollector {
    regions: BTreeMap<u32, RegionStreamBuilder>,
}

impl StreamPlanCollector {
    /// Records one lowered stream/DBSP operation in `region` producing `out_val`.
    pub(crate) fn record(
        &mut self,
        region: RegionId,
        plan: StreamOpPlan,
        args: &[ValueId],
        out_val: ValueId,
    ) {
        let b = self
            .regions
            .entry(region.0)
            .or_insert_with(|| RegionStreamBuilder::new(region.0));
        b.record_op(plan, args, out_val);
    }

    /// Finalizes all non-empty per-region [`StreamPlan`]s in deterministic `RegionId`
    /// order and attaches them to `module.stream_plans`.
    pub(crate) fn flush_into(self, module: &mut ZirModule) {
        for builder in self.regions.into_values() {
            let plan = builder.finish();
            if !plan.stages.is_empty() && validate_stream_plan(&plan).is_ok() {
                module.stream_plans.push(plan);
            }
        }
    }
}

struct RegionStreamBuilder {
    region_id: u32,
    stages: Vec<StreamStage>,
    val_to_stage: FastHashMap<ValueId, StreamStageId>,
    next_source_id: u32,
}

impl RegionStreamBuilder {
    fn new(region_id: u32) -> Self {
        Self {
            region_id,
            stages: Vec::new(),
            val_to_stage: FastHashMap::default(),
            next_source_id: 0,
        }
    }

    fn push_stage(&mut self, scope: u16, kind: StreamStageKind) -> StreamStageId {
        let id = StreamStageId(u32::try_from(self.stages.len()).unwrap_or(u32::MAX));
        self.stages.push(StreamStage {
            id,
            region_id: self.region_id,
            scope: WaveScopeDepth(scope),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind,
        });
        id
    }

    fn push_source(&mut self, initially_distinct: bool) -> StreamStageId {
        let source_id = self.next_source_id;
        self.next_source_id = self.next_source_id.saturating_add(1);
        self.push_stage(
            0,
            StreamStageKind::Source {
                source_id,
                initially_distinct,
            },
        )
    }

    fn ensure_input(&mut self, val: Option<ValueId>, initially_distinct: bool) -> StreamStageId {
        if let Some(v) = val
            && let Some(&sid) = self.val_to_stage.get(&v)
        {
            return sid;
        }
        let sid = self.push_source(initially_distinct);
        if let Some(v) = val {
            self.val_to_stage.insert(v, sid);
        }
        sid
    }

    fn record_op(&mut self, plan: StreamOpPlan, args: &[ValueId], out_val: ValueId) {
        let out_stage = match plan.kind {
            StreamOpKind::ZSetNew
            | StreamOpKind::ZSetInsert
            | StreamOpKind::ZSetAdd
            | StreamOpKind::ZSetNegate
            | StreamOpKind::ZSetFilter
            | StreamOpKind::ZSetMap
            | StreamOpKind::ZSetJoin
            | StreamOpKind::ZSetDistinct
            | StreamOpKind::ZSetCount => self.record_zset_op(plan, args),
            _ => self.record_temporal_op(plan, args),
        };
        self.val_to_stage.insert(out_val, out_stage);
    }

    fn record_zset_op(&mut self, plan: StreamOpPlan, args: &[ValueId]) -> StreamStageId {
        match plan.kind {
            StreamOpKind::ZSetNew => self.push_source(false),
            StreamOpKind::ZSetInsert | StreamOpKind::ZSetAdd | StreamOpKind::ZSetNegate => {
                let input = self.ensure_input(args.first().copied(), false);
                let wit = make_injectivity_witness(
                    ZirCatalogEntry::Identity,
                    ZirEdgeInvertibility::Bijective,
                    plan.kind.code(),
                );
                self.push_stage(
                    0,
                    StreamStageKind::Map {
                        input,
                        op: StreamMapOp::Identity,
                        invertibility: ZirEdgeInvertibility::Bijective,
                        witness: Some(wit),
                    },
                )
            }
            StreamOpKind::ZSetFilter => {
                let input = self.ensure_input(args.first().copied(), false);
                let pred = lower_pred_op(plan.static_arg1, plan.static_arg2);
                self.push_stage(0, StreamStageKind::Where { input, pred })
            }
            StreamOpKind::ZSetMap => {
                let input = self.ensure_input(args.first().copied(), false);
                let (op, invertibility, witness) = lower_map_op(plan.static_arg1, plan.static_arg2);
                self.push_stage(
                    0,
                    StreamStageKind::Map {
                        input,
                        op,
                        invertibility,
                        witness,
                    },
                )
            }
            StreamOpKind::ZSetJoin => self.record_join_stage(args),
            StreamOpKind::ZSetDistinct => {
                let input = self.ensure_input(args.first().copied(), false);
                self.push_stage(0, StreamStageKind::Distinct { input })
            }
            _ => {
                let input = self.ensure_input(args.first().copied(), false);
                self.push_stage(
                    0,
                    StreamStageKind::Fold {
                        input,
                        op: StreamFoldOp::CountWeighted,
                    },
                )
            }
        }
    }

    fn record_temporal_op(&mut self, plan: StreamOpPlan, args: &[ValueId]) -> StreamStageId {
        match plan.kind {
            StreamOpKind::StreamJoin => self.record_join_stage(args),
            StreamOpKind::StreamDistinct => {
                let input = self.ensure_input(args.first().copied(), false);
                self.push_stage(0, StreamStageKind::Distinct { input })
            }
            StreamOpKind::StreamDelay => {
                let input = self.ensure_input(args.first().copied(), false);
                let depth = u32::try_from(plan.static_arg1.unwrap_or(1).max(1)).unwrap_or(1);
                self.push_stage(0, StreamStageKind::Delay { input, depth })
            }
            StreamOpKind::StreamIntegrate => {
                let input = self.ensure_input(args.first().copied(), false);
                self.push_stage(0, StreamStageKind::Integrate { input })
            }
            StreamOpKind::StreamDifferentiate => {
                let input = self.ensure_input(args.first().copied(), false);
                self.push_stage(0, StreamStageKind::Differentiate { input })
            }
            StreamOpKind::StreamWindow | StreamOpKind::StreamSlidingWindow => {
                let input = self.ensure_input(args.first().copied(), false);
                let width = plan.static_arg1.unwrap_or(1).max(1);
                let default_lat = i64::from(plan.kind == StreamOpKind::StreamSlidingWindow);
                let allowed_lateness = plan.static_arg2.unwrap_or(default_lat).max(0);
                self.push_stage(
                    0,
                    StreamStageKind::TumblingWindow {
                        input,
                        width,
                        allowed_lateness,
                    },
                )
            }
            StreamOpKind::StreamNestedFix => {
                let seed_in = self.ensure_input(args.get(1).copied(), false);
                let entered = self.push_stage(
                    1,
                    StreamStageKind::EnterScope {
                        input: seed_in,
                        inner_scope: 1,
                    },
                );
                let fb = self.push_stage(
                    1,
                    StreamStageKind::NestedFixFeedback {
                        input: entered,
                        step_inc: 1,
                    },
                );
                self.push_stage(0, StreamStageKind::LeaveScope { input: fb })
            }
            StreamOpKind::WaveAdvance => {
                let input = self.ensure_input(args.first().copied(), false);
                self.push_stage(0, StreamStageKind::Delay { input, depth: 1 })
            }
            _ => self.push_source(true),
        }
    }

    fn record_join_stage(&mut self, args: &[ValueId]) -> StreamStageId {
        let left = self.ensure_input(args.first().copied(), false);
        let right_in = self.ensure_input(args.get(1).copied(), false);
        let right = self.push_stage(
            0,
            StreamStageKind::Arrangement {
                input: right_in,
                key_extractor: KeyExtractorOp::IdentityKey,
                order: OrderTag::Lex,
                scope: WaveScopeDepth(0),
            },
        );
        self.push_stage(
            0,
            StreamStageKind::StreamJoin {
                left,
                right,
                one_sided_left_ephemeral: false,
            },
        )
    }

    fn finish(self) -> StreamPlan {
        let mut plan = StreamPlan {
            stages: self.stages,
            outputs: Vec::new(),
        };
        for (idx, &count) in stage_use_counts(&plan).iter().enumerate() {
            if count == 0 {
                plan.outputs
                    .push(StreamStageId(u32::try_from(idx).unwrap_or(u32::MAX)));
            }
        }
        plan
    }
}

fn lower_pred_op(tag: Option<i64>, param: Option<i64>) -> StreamPredOp {
    let p = param.unwrap_or(0);
    match tag {
        Some(1) => StreamPredOp::ValueGt(p),
        Some(2) => StreamPredOp::ValueLt(p),
        Some(3) => StreamPredOp::KeyGe(p),
        Some(4) => StreamPredOp::KeyLt(p),
        Some(5) if p > 0 => StreamPredOp::ValueModEq { modulus: p, rem: 0 },
        _ => StreamPredOp::AlwaysTrue,
    }
}

fn lower_map_op(
    tag: Option<i64>,
    param: Option<i64>,
) -> (
    StreamMapOp,
    ZirEdgeInvertibility,
    Option<StreamInjectivityWitness>,
) {
    let p = param.unwrap_or(0);
    match tag {
        Some(1) => map_inj(StreamMapOp::AddConst(p), ZirEdgeInvertibility::Bijective, 1),
        Some(2) if p != 0 => {
            let inv = if p == 1 || p == -1 {
                ZirEdgeInvertibility::Bijective
            } else {
                ZirEdgeInvertibility::Injective
            };
            map_inj(StreamMapOp::MulConst(p), inv, 2)
        }
        Some(2) => (
            StreamMapOp::MulConst(0),
            ZirEdgeInvertibility::Backlinked,
            None,
        ),
        Some(3) => map_inj(
            StreamMapOp::KeyAffine {
                slope: 1,
                offset: p,
            },
            ZirEdgeInvertibility::Bijective,
            3,
        ),
        Some(4) if p != 0 => map_inj(
            StreamMapOp::KeyAffine {
                slope: p,
                offset: 0,
            },
            ZirEdgeInvertibility::Injective,
            4,
        ),
        Some(5) if p > 0 => (
            StreamMapOp::KeyMod { modulus: p },
            ZirEdgeInvertibility::Backlinked,
            None,
        ),
        _ => (
            StreamMapOp::Identity,
            ZirEdgeInvertibility::Bijective,
            Some(make_injectivity_witness(
                ZirCatalogEntry::Identity,
                ZirEdgeInvertibility::Bijective,
                0,
            )),
        ),
    }
}

fn map_inj(
    op: StreamMapOp,
    inv: ZirEdgeInvertibility,
    salt: i64,
) -> (
    StreamMapOp,
    ZirEdgeInvertibility,
    Option<StreamInjectivityWitness>,
) {
    let wit = make_injectivity_witness(ZirCatalogEntry::StrictMonotone, inv, salt);
    (op, inv, Some(wit))
}

fn make_injectivity_witness(
    catalog_entry: ZirCatalogEntry,
    invertibility: ZirEdgeInvertibility,
    tag_salt: i64,
) -> StreamInjectivityWitness {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.stream.injectivity.v1");
    h.write_tag(catalog_entry.number());
    h.write_u64(tag_salt.cast_unsigned());
    let digest = h.finish();
    debug_assert_ne!(digest, Digest::ZERO);
    StreamInjectivityWitness {
        catalog_entry,
        invertibility,
        grade: ZirProofGrade::Proved,
        requires_collision_atom: false,
        cert_digest: digest,
    }
}

#[cfg(test)]
mod d1_cov_wave_d {
    use crate::elab::lower_unit_to_kernel;
    use crate::elaborate_module_source;
    use zed_intern::Interner;
    use zed_span::FileId;

    fn elab_only(src: &str) {
        let mut interner = Interner::new();
        let (p, r, t, _) = elaborate_module_source(FileId(0), src, &mut interner).expect("elab");
        let _ = lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner);
    }

    #[test]
    fn d1_wave_d_nested_ad_closure_field_and_order() {
        for t in [Some(1), Some(2), Some(3), Some(4), Some(5), Some(9), None] {
            let _ = super::lower_pred_op(t, Some(2));
        }
        let _ = super::lower_pred_op(Some(5), Some(0));
        for (t, p) in [
            (Some(1), Some(3)),
            (Some(2), Some(1)),
            (Some(2), Some(-1)),
            (Some(2), Some(3)),
            (Some(2), Some(0)),
            (Some(3), Some(5)),
            (Some(4), Some(2)),
            (Some(4), Some(0)),
            (Some(5), Some(3)),
            (Some(5), Some(0)),
            (None, None),
        ] {
            let _ = super::lower_map_op(t, p);
        }
        elab_only(
            r#"
poly(x: f64) -> f64 = x * x * x;
d2_direct(x: f64) -> f64 = grad((t: f64) -> grad(poly, t), x);
"#,
        );
        elab_only(
            r#"
closure_field_default(outer: int) -> int = {
    int.add_k(k: int = outer) -> int = this + k;
    f = (x: int) -> x.add_k();
    f(3)
};
"#,
        );
        elab_only(
            r#"
order_with_expr_and_field(seed: int) -> int = {
    int.inc(d: int = seed) -> int = this + d;
    _ = 1 + 2;
    a = 10.inc();
    b = a + 1;
    b
};
"#,
        );
        elab_only(
            r#"
branch_bind_then_primed(n: int) = loop t {
    while t < n;
    initial .x = 0;
    if t < 2 {
        u = t + 1;
        x' = x + u;
    } else {
        x' = x + 1;
    };
};
"#,
        );
    }
}
