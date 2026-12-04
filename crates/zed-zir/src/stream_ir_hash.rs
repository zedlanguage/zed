//! `O(V + E)` α-invariant BLAKE3 content addressing for [`StreamPlan`] and
//! [`ArrangementKey`] (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};

use crate::remap::{ZirEdgeInvertibility, ZirProofGrade};
use crate::stream_ir::{
    ArrangementKey, FusedChainStep, FusedTerminalFold, KeyExtractorOp, OrderTag, StreamEffect,
    StreamFoldOp, StreamInjectivityWitness, StreamMapOp, StreamPlan, StreamPredOp, StreamStage,
    StreamStageKind, WaveScopeDepth,
};

/// Domain-separated BLAKE3 tag for whole-[`StreamPlan`] content digests.
pub const STREAM_IR_HASH_TAG: &str = "zed.zir.stream_ir.plan.v1";

/// Domain-separated BLAKE3 tag for α-invariant [`ArrangementKey`] digests.
pub const ARRANGEMENT_KEY_HASH_TAG: &str = "zed.zir.stream_ir.arrangement_key.v1";

const STAGE_ALPHA_HASH_TAG: &str = "zed.zir.stream_ir.stage_alpha.v1";

/// Computes an α-invariant [`ArrangementKey`] committing enclosing `region_id`,
/// `scope`, `order`, `effect`, `key_extractor`, and upstream `input_alpha_digest`.
#[must_use]
pub fn compute_arrangement_key(
    region_id: u32,
    scope: WaveScopeDepth,
    order: OrderTag,
    effect: StreamEffect,
    key_extractor: KeyExtractorOp,
    input_alpha_digest: Digest,
) -> ArrangementKey {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(ARRANGEMENT_KEY_HASH_TAG);
    h.write_u32(region_id);
    h.write_u32(u32::from(scope.0));
    write_order_tag(&mut h, order);
    write_effect(&mut h, effect);
    write_key_extractor(&mut h, key_extractor);
    h.write_bytes(input_alpha_digest.as_bytes());
    ArrangementKey(h.finish())
}

/// Computes per-stage α-invariant BLAKE3 digests in a single `O(V + E)` topological pass.
///
/// Upstream inputs are committed strictly by their α-digests (never by raw
/// [`crate::stream_ir::StreamStageId`] numbers), so two α-equivalent dataflow subgraphs
/// always hash identically.
#[must_use]
pub fn compute_stage_alpha_digests(plan: &StreamPlan) -> Vec<Digest> {
    let mut has_back_edge = false;
    let mut digests = Vec::with_capacity(plan.stages.len());
    for (idx, stage) in plan.stages.iter().enumerate() {
        if crate::stream_ir::stage_inputs(&stage.kind)
            .into_iter()
            .flatten()
            .any(|inp| inp.index() >= idx)
        {
            has_back_edge = true;
            break;
        }
        digests.push(hash_acyclic_stage(stage, &digests));
    }
    if has_back_edge {
        return crate::stream_ir_hash_scc::compute_cyclic_stage_alpha_digests(plan);
    }
    digests
}

pub(crate) fn hash_acyclic_stage(stage: &StreamStage, prev_digests: &[Digest]) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(STAGE_ALPHA_HASH_TAG);
    write_stage_header(&mut h, stage);
    write_stage_kind_alpha(&mut h, &stage.kind, prev_digests);
    h.finish()
}

/// Computes the canonical structural BLAKE3 digest of `plan` in `O(V + E)`.
#[must_use]
pub fn compute_stream_plan_digest(plan: &StreamPlan) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(STREAM_IR_HASH_TAG);
    h.write_u64(plan.stages.len() as u64);
    for stage in &plan.stages {
        h.write_u32(stage.id.0);
        write_stage_header(&mut h, stage);
        write_stage_kind_structural(&mut h, &stage.kind);
    }
    h.write_u64(plan.outputs.len() as u64);
    for out in &plan.outputs {
        h.write_u32(out.0);
    }
    h.finish()
}

pub(crate) fn write_stage_header(h: &mut Hasher, stage: &StreamStage) {
    h.write_u32(stage.region_id);
    h.write_u32(u32::from(stage.scope.0));
    write_order_tag(h, stage.order);
    write_effect(h, stage.effect);
}

fn write_order_tag(h: &mut Hasher, order: OrderTag) {
    match order {
        OrderTag::Lex => h.write_tag(0),
        OrderTag::Wave => h.write_tag(1),
        OrderTag::Arrival => h.write_tag(2),
        OrderTag::CustomComparator(fp) => {
            h.write_tag(3);
            h.write_u64(fp);
        }
    }
}

fn write_effect(h: &mut Hasher, effect: StreamEffect) {
    match effect {
        StreamEffect::Pure => h.write_tag(0),
        StreamEffect::MayFailPure { failure_tag } => {
            h.write_tag(1);
            h.write_u32(failure_tag);
        }
        StreamEffect::Impure { port_id } => {
            h.write_tag(2);
            h.write_u32(port_id);
        }
    }
}

fn write_invertibility(h: &mut Hasher, inv: ZirEdgeInvertibility) {
    h.write_tag(match inv {
        ZirEdgeInvertibility::Bijective => 0,
        ZirEdgeInvertibility::Injective => 1,
        ZirEdgeInvertibility::FinitelyInvertible => 2,
        ZirEdgeInvertibility::Backlinked => 3,
    });
}

fn write_proof_grade(h: &mut Hasher, grade: ZirProofGrade) {
    h.write_tag(match grade {
        ZirProofGrade::Axiom => 0,
        ZirProofGrade::CheckedExhaustive => 1,
        ZirProofGrade::Proved => 2,
        ZirProofGrade::Bounded => 3,
        ZirProofGrade::Obligated => 4,
        ZirProofGrade::Assumed => 5,
        ZirProofGrade::Unknown => 6,
    });
}

fn write_witness(h: &mut Hasher, witness: Option<&StreamInjectivityWitness>) {
    match witness {
        None => h.write_tag(0),
        Some(w) => {
            h.write_tag(1);
            h.write_u8(w.catalog_entry.number());
            write_invertibility(h, w.invertibility);
            write_proof_grade(h, w.grade);
            h.write_bool(w.requires_collision_atom);
            h.write_bytes(w.cert_digest.as_bytes());
        }
    }
}

fn write_key_extractor(h: &mut Hasher, key: KeyExtractorOp) {
    match key {
        KeyExtractorOp::IdentityKey => h.write_tag(0),
        KeyExtractorOp::AffineKey { slope, offset } => {
            h.write_tag(1);
            h.write_i64(slope);
            h.write_i64(offset);
        }
        KeyExtractorOp::ModBucket { modulus } => {
            h.write_tag(2);
            h.write_i64(modulus);
        }
        KeyExtractorOp::ValueAsKey => h.write_tag(3),
        KeyExtractorOp::CustomKey { op_hash } => {
            h.write_tag(4);
            h.write_bytes(op_hash.as_bytes());
        }
    }
}

fn write_map_op(h: &mut Hasher, op: StreamMapOp) {
    match op {
        StreamMapOp::Identity => h.write_tag(0),
        StreamMapOp::AddConst(c) => {
            h.write_tag(1);
            h.write_i64(c);
        }
        StreamMapOp::MulConst(c) => {
            h.write_tag(2);
            h.write_i64(c);
        }
        StreamMapOp::CheckedDivConst(d) => {
            h.write_tag(3);
            h.write_i64(d);
        }
        StreamMapOp::KeyAffine { slope, offset } => {
            h.write_tag(4);
            h.write_i64(slope);
            h.write_i64(offset);
        }
        StreamMapOp::KeyMod { modulus } => {
            h.write_tag(5);
            h.write_i64(modulus);
        }
        StreamMapOp::TagValue(tag) => {
            h.write_tag(6);
            h.write_u32(tag);
        }
        StreamMapOp::ExternalPort { port_id } => {
            h.write_tag(7);
            h.write_u32(port_id);
        }
    }
}

fn write_pred_op(h: &mut Hasher, pred: StreamPredOp) {
    match pred {
        StreamPredOp::AlwaysTrue => h.write_tag(0),
        StreamPredOp::ValueGt(t) => {
            h.write_tag(1);
            h.write_i64(t);
        }
        StreamPredOp::ValueLt(t) => {
            h.write_tag(2);
            h.write_i64(t);
        }
        StreamPredOp::ValueModEq { modulus, rem } => {
            h.write_tag(3);
            h.write_i64(modulus);
            h.write_i64(rem);
        }
        StreamPredOp::KeyGe(t) => {
            h.write_tag(4);
            h.write_i64(t);
        }
        StreamPredOp::KeyLt(t) => {
            h.write_tag(5);
            h.write_i64(t);
        }
    }
}

fn write_fold_op(h: &mut Hasher, fold: StreamFoldOp) {
    h.write_tag(match fold {
        StreamFoldOp::SumWeighted => 0,
        StreamFoldOp::CountWeighted => 1,
        StreamFoldOp::MinValue => 2,
        StreamFoldOp::MaxValue => 3,
    });
}

fn write_fused_steps(
    h: &mut Hasher,
    steps: &[FusedChainStep],
    terminal_fold: Option<FusedTerminalFold>,
) {
    h.write_u64(steps.len() as u64);
    for step in steps {
        match *step {
            FusedChainStep::Map { op, effect } => {
                h.write_tag(0);
                write_map_op(h, op);
                write_effect(h, effect);
            }
            FusedChainStep::Where { pred, effect } => {
                h.write_tag(1);
                write_pred_op(h, pred);
                write_effect(h, effect);
            }
        }
    }
    match terminal_fold {
        None => h.write_tag(0),
        Some(f) => {
            h.write_tag(1);
            write_fold_op(h, f.op);
            write_effect(h, f.effect);
        }
    }
}

pub(crate) fn write_kind_payload(h: &mut Hasher, kind: &StreamStageKind) {
    match kind {
        StreamStageKind::Source {
            source_id,
            initially_distinct,
        } => {
            h.write_tag(0);
            h.write_u32(*source_id);
            h.write_bool(*initially_distinct);
        }
        StreamStageKind::Map {
            op,
            invertibility,
            witness,
            ..
        } => {
            h.write_tag(1);
            write_map_op(h, *op);
            write_invertibility(h, *invertibility);
            write_witness(h, witness.as_ref());
        }
        StreamStageKind::Where { pred, .. } => {
            h.write_tag(2);
            write_pred_op(h, *pred);
        }
        StreamStageKind::FlatMap {
            fanout_bound, op, ..
        } => {
            h.write_tag(3);
            match fanout_bound {
                None => h.write_tag(0),
                Some(b) => {
                    h.write_tag(1);
                    h.write_u32(*b);
                }
            }
            write_map_op(h, *op);
        }
        StreamStageKind::Distinct { .. } => h.write_tag(4),
        StreamStageKind::Delay { depth, .. } => {
            h.write_tag(5);
            h.write_u32(*depth);
        }
        _ => write_stateful_kind_payload(h, kind),
    }
}

fn write_stateful_kind_payload(h: &mut Hasher, kind: &StreamStageKind) {
    match kind {
        StreamStageKind::Integrate { .. } => h.write_tag(6),
        StreamStageKind::Differentiate { .. } => h.write_tag(7),
        StreamStageKind::Arrangement {
            key_extractor,
            order,
            scope,
            ..
        } => {
            h.write_tag(8);
            write_key_extractor(h, *key_extractor);
            write_order_tag(h, *order);
            h.write_u32(u32::from(scope.0));
        }
        StreamStageKind::StreamJoin {
            one_sided_left_ephemeral,
            ..
        } => {
            h.write_tag(9);
            h.write_bool(*one_sided_left_ephemeral);
        }
        StreamStageKind::StreamSemijoin {
            one_sided_left_ephemeral,
            ..
        } => {
            h.write_tag(10);
            h.write_bool(*one_sided_left_ephemeral);
        }
        StreamStageKind::TumblingWindow {
            width,
            allowed_lateness,
            ..
        } => {
            h.write_tag(11);
            h.write_i64(*width);
            h.write_i64(*allowed_lateness);
        }
        StreamStageKind::Fold { op, .. } => {
            h.write_tag(12);
            write_fold_op(h, *op);
        }
        StreamStageKind::FusedPushPull {
            steps,
            terminal_fold,
            ..
        } => {
            h.write_tag(13);
            write_fused_steps(h, steps, *terminal_fold);
        }
        StreamStageKind::EnterScope { inner_scope, .. } => {
            h.write_tag(14);
            h.write_u32(u32::from(*inner_scope));
        }
        StreamStageKind::LeaveScope { .. } => h.write_tag(15),
        StreamStageKind::NestedFixFeedback { step_inc, .. } => {
            h.write_tag(16);
            h.write_u32(*step_inc);
        }
        _ => {}
    }
}

fn write_stage_kind_alpha(h: &mut Hasher, kind: &StreamStageKind, prev_digests: &[Digest]) {
    write_kind_payload(h, kind);
    for inp in crate::stream_ir::stage_inputs(kind).into_iter().flatten() {
        let d = prev_digests
            .get(inp.index())
            .copied()
            .unwrap_or(Digest::ZERO);
        h.write_bytes(d.as_bytes());
    }
}

fn write_stage_kind_structural(h: &mut Hasher, kind: &StreamStageKind) {
    write_kind_payload(h, kind);
    for inp in crate::stream_ir::stage_inputs(kind).into_iter().flatten() {
        h.write_u32(inp.0);
    }
}
