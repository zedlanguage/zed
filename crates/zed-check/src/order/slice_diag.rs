//! Range-slice view plan synthesis, key-order requirement discharge, and
//! structured `E_UNPROVED_KEY_ORDER` diagnostics with verified surface repairs
//! (`R3-02b2`).

use zed_diag::{DerivationStep, DiagDoc, Label, RepairOption, RepairSafety, Severity};
use zed_hash::{ContentAddress, Domain, Hasher};
use zed_span::{BytePos, Span};
use zed_types::{FloatDomain, TypeArena, TypeId, TypeNode};

use crate::order::lattice::{
    OrderDir, OrderKeyId, SeqOrderFact, write_order_fact, write_order_key,
};

/// Stable diagnostic code: `sliceByKey` invoked on a sequence without a
/// statically proved compatible key [`crate::order::OrderRelation`].
pub const E_UNPROVED_KEY_ORDER: &str = "E_UNPROVED_KEY_ORDER";

const SLICE_PLAN_TAG: &str = "zed.order.range_slice.v1";

/// Classification of a range-slice view operation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RangeSliceKind {
    /// Positional rank/index slice (`slice(lo..hi)`, `slice(lo, hi)`, `take`, `drop`).
    Positional,
    /// Key-ordered PAM range-slice view (`sliceByKey(lo..hi)` / `sliceByKey(k, lo..hi)`).
    KeyOrdered {
        /// Key projection along which the slice bounds compare.
        key_id: OrderKeyId,
        /// Proven ordering direction of the underlying sequence (`None` if trivial or rejected).
        dir: Option<OrderDir>,
    },
}

/// Content-addressed static plan for a range-slice view operation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RangeSlicePlan {
    /// Slice view kind (`Positional` vs `KeyOrdered`).
    pub kind: RangeSliceKind,
    /// Order fact observed on the input sequence.
    pub input_order: SeqOrderFact,
    /// Order fact propagated to the output slice view.
    pub output_order: SeqOrderFact,
    /// `true` when every static order precondition was satisfied.
    pub order_proven: bool,
    /// `true` when an explicit `sliceByKey` callback may evaluate to a failure atom,
    /// requiring left-to-right linear evaluation for 4-way differential parity.
    pub key_fn_may_fail: bool,
    /// `true` when an explicit `sliceByKey` callback is a pure identity/key projection
    /// (`(k, v) -> k` on `Map`, or `x -> x` / `(k, v) -> k` / `(k, v) -> v` on `Set`)
    /// eligible for `O(log n)` persistent tree splitting.
    pub key_proj_identity: bool,
    /// Deterministic justification of the plan or rejection.
    pub rationale: String,
    /// Framed BLAKE3-256 plan digest (`Domain::Cert`).
    pub digest: ContentAddress,
}

impl RangeSlicePlan {
    /// Recomputes and verifies [`Self::digest`] against all semantic fields.
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        hash_slice_plan(
            &self.kind,
            &self.input_order,
            &self.output_order,
            self.order_proven,
            self.key_fn_may_fail,
            self.key_proj_identity,
        ) == self.digest
    }

    /// Attaches explicit `sliceByKey` callback purity/projection flags and updates [`Self::digest`].
    #[must_use]
    pub fn with_key_fn_flags(mut self, key_fn_may_fail: bool, key_proj_identity: bool) -> Self {
        self.key_fn_may_fail = key_fn_may_fail;
        self.key_proj_identity = key_proj_identity;
        self.digest = hash_slice_plan(
            &self.kind,
            &self.input_order,
            &self.output_order,
            self.order_proven,
            self.key_fn_may_fail,
            self.key_proj_identity,
        );
        self
    }

    /// Constructs a verified positional slice plan preserving `input_order`
    /// (refined to `Trivial` when `output_trivial == true`).
    #[must_use]
    pub fn positional(
        input_order: &SeqOrderFact,
        output_trivial: bool,
        rationale: impl Into<String>,
    ) -> Self {
        let output_order = input_order
            .preserve_subsequence()
            .refine_trivial(output_trivial);
        let kind = RangeSliceKind::Positional;
        let digest = hash_slice_plan(&kind, input_order, &output_order, true, false, false);
        Self {
            kind,
            input_order: input_order.clone(),
            output_order,
            order_proven: true,
            key_fn_may_fail: false,
            key_proj_identity: false,
            rationale: rationale.into(),
            digest,
        }
    }
}

/// Widens a refined scalar key type (e.g. `int[x mod 2 == 1]` or `int[1..=5]`)
/// to its base order-comparable carrier (`int`, `f64`, `bool`, etc.) iteratively.
pub(crate) fn widen_to_order_carrier(arena: &mut TypeArena, root: TypeId) -> TypeId {
    let mut work = vec![root];
    let mut out = Vec::new();
    while let Some(ty) = work.pop() {
        match arena.get(ty).cloned() {
            Some(TypeNode::Int(_)) => out.push(arena.int_ty),
            Some(TypeNode::BoolLit(_)) => out.push(arena.bool_ty),
            Some(TypeNode::Float(fd)) => match fd {
                FloatDomain::F64(_) => out.push(arena.f64_ty),
                FloatDomain::F32(_) => out.push(arena.f32_ty),
                _ => out.push(ty),
            },
            Some(TypeNode::Union(members)) if !members.is_empty() => work.extend(members),
            _ => out.push(ty),
        }
    }
    if out.len() == 1 {
        out[0]
    } else {
        arena.union(out)
    }
}

/// Context needed to diagnose and synthesize verified repairs when `sliceByKey`
/// lacks a proven compatible key order.
#[derive(Clone, Copy, Debug)]
pub struct SliceByKeyDiagCtx<'a> {
    /// Span of the entire `sliceByKey(...)` call expression.
    pub call_span: Span,
    /// Span of the receiver expression (insertion point for `.sortBy(...)`).
    pub receiver_span: Span,
    /// Optional raw source text for verifying repair edits via `RepairOption::apply`.
    pub source: Option<&'a str>,
    /// Optional surface text of the explicit key lambda passed to `sliceByKey`.
    pub explicit_key_text: Option<&'a str>,
    /// Whether the receiver is an array whose bounds could alternatively use positional `.slice(...)`.
    pub offer_positional_slice_hint: bool,
}

/// Result of checking `sliceByKey`'s static order requirement.
#[derive(Clone, Debug)]
pub enum SliceByKeyCheck {
    /// Compatible key order statically proven; view executes in `O(log n)` without sorting.
    Proven(RangeSlicePlan),
    /// Required key order not proven; carries both the rejected plan and a
    /// structured 4-part [`DiagDoc`] (`E_UNPROVED_KEY_ORDER`) with verified repairs.
    Rejected {
        /// Rejected plan recorded for downstream inspection.
        plan: RangeSlicePlan,
        /// Structured diagnostic with causal derivation and verified surface repairs.
        diag: Box<DiagDoc>,
    },
}

/// Verifies that `input_order` satisfies `sliceByKey`'s key-order precondition
/// for `required_key` (or any proven order when `required_key` is `None`).
#[must_use]
pub fn check_slice_by_key_requirement(
    input_order: &SeqOrderFact,
    required_key: Option<&OrderKeyId>,
    output_trivial: bool,
    ctx: SliceByKeyDiagCtx<'_>,
) -> SliceByKeyCheck {
    match input_order {
        SeqOrderFact::Trivial => {
            let key_id = required_key.cloned().unwrap_or_else(OrderKeyId::identity);
            let kind = RangeSliceKind::KeyOrdered { key_id, dir: None };
            let output_order = SeqOrderFact::Trivial;
            let digest = hash_slice_plan(&kind, input_order, &output_order, true, false, false);
            SliceByKeyCheck::Proven(RangeSlicePlan {
                kind,
                input_order: SeqOrderFact::Trivial,
                output_order,
                order_proven: true,
                key_fn_may_fail: false,
                key_proj_identity: false,
                rationale:
                    "input has static length <= 1; `sliceByKey` order precondition holds vacuously"
                        .to_owned(),
                digest,
            })
        }
        SeqOrderFact::Ordered(rel) if required_key.is_none_or(|k| *k == rel.key_id) => {
            let kind = RangeSliceKind::KeyOrdered {
                key_id: rel.key_id.clone(),
                dir: Some(rel.dir),
            };
            let output_order = input_order
                .preserve_subsequence()
                .refine_trivial(output_trivial);
            let digest = hash_slice_plan(&kind, input_order, &output_order, true, false, false);
            SliceByKeyCheck::Proven(RangeSlicePlan {
                kind,
                input_order: input_order.clone(),
                output_order,
                order_proven: true,
                key_fn_may_fail: false,
                key_proj_identity: false,
                rationale: format!(
                    "input is statically proven {} by `{}`; `sliceByKey` executes as O(log n) PAM split",
                    rel.dir.as_str(),
                    rel.key_id.canonical,
                ),
                digest,
            })
        }
        other => {
            let req_key = required_key.cloned().unwrap_or_else(OrderKeyId::identity);
            let kind = RangeSliceKind::KeyOrdered {
                key_id: req_key.clone(),
                dir: None,
            };
            let output_order = SeqOrderFact::Unknown.refine_trivial(output_trivial);
            let digest = hash_slice_plan(&kind, other, &output_order, false, false, false);
            let rationale = format!(
                "`sliceByKey` requires sequence ordered by `{}`, found {}",
                req_key.canonical,
                other.describe(),
            );
            let plan = RangeSlicePlan {
                kind,
                input_order: other.clone(),
                output_order,
                order_proven: false,
                key_fn_may_fail: false,
                key_proj_identity: false,
                rationale,
                digest,
            };
            let diag = Box::new(build_unproved_key_order_diag(other, &req_key, ctx));
            SliceByKeyCheck::Rejected { plan, diag }
        }
    }
}

fn build_unproved_key_order_diag(
    observed: &SeqOrderFact,
    req_key: &OrderKeyId,
    ctx: SliceByKeyDiagCtx<'_>,
) -> DiagDoc {
    let key_expr = ctx
        .explicit_key_text
        .map(str::to_owned)
        .unwrap_or_else(|| req_key.surface_lambda_hint());
    let headline = format!(
        "`sliceByKey` requires a sequence statically ordered by `{}`, but found {}",
        req_key.canonical,
        observed.describe(),
    );
    let mut repairs = Vec::new();
    let insert_span = Span::new(
        ctx.receiver_span.file,
        ctx.receiver_span.end,
        ctx.receiver_span.end,
    );
    let sort_repair = RepairOption::single(
        insert_span,
        format!(".sortBy({key_expr})"),
        format!("sort sequence first via `.sortBy({key_expr})`"),
    )
    .with_safety(RepairSafety::LocalControlOrFallback);
    if repair_valid(&sort_repair, ctx.source, ctx.receiver_span) {
        repairs.push(sort_repair);
    }

    if ctx.offer_positional_slice_hint
        && let Some(src) = ctx.source
        && let Some(pos_repair) = build_positional_slice_repair(src, ctx.call_span)
    {
        repairs.push(pos_repair);
    }

    DiagDoc {
        code: E_UNPROVED_KEY_ORDER.into(),
        severity: Severity::Error,
        headline,
        labels: vec![Label::primary(
            ctx.call_span,
            format!(
                "key order `{}` is not statically proven here",
                req_key.canonical
            ),
        )],
        derivation: vec![
            DerivationStep::new(
                Some(ctx.receiver_span),
                format!("observed static order on receiver: {}", observed.describe()),
            ),
            DerivationStep::new(
                Some(ctx.call_span),
                format!(
                    "`sliceByKey` requires input ordered by `{}` (`asc` or `desc`)",
                    req_key.canonical
                ),
            ),
        ],
        notes: vec![format!(
            "establish the required order with `.sortBy({key_expr})` before calling `.sliceByKey(...)`, or use positional `.slice(...)` for index ranges"
        )],
        active_constraints: Vec::new(),
        target_blocker: None,
        repairs,
    }
}

fn build_positional_slice_repair(src: &str, call_span: Span) -> Option<RepairOption> {
    let start = call_span.start.0 as usize;
    let end = call_span.end.0 as usize;
    let slice = src.get(start..end)?;
    let rel = slice.find(".sliceByKey(")?;
    let abs_start = start + rel + 1;
    let abs_end = abs_start + "sliceByKey".len();
    let method_span = Span::new(
        call_span.file,
        BytePos(u32::try_from(abs_start).ok()?),
        BytePos(u32::try_from(abs_end).ok()?),
    );
    let opt = RepairOption::single(
        method_span,
        "slice",
        "replace `.sliceByKey(...)` with positional `.slice(...)`",
    )
    .with_safety(RepairSafety::LocalControlOrFallback);
    repair_valid(&opt, Some(src), call_span).then_some(opt)
}

fn repair_valid(opt: &RepairOption, source: Option<&str>, anchor: Span) -> bool {
    if anchor.is_synthetic() {
        return false;
    }
    source.is_none_or(|src| opt.apply(src, anchor.file).is_ok())
}

fn hash_slice_plan(
    kind: &RangeSliceKind,
    input: &SeqOrderFact,
    output: &SeqOrderFact,
    order_proven: bool,
    key_fn_may_fail: bool,
    key_proj_identity: bool,
) -> ContentAddress {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(SLICE_PLAN_TAG);
    match kind {
        RangeSliceKind::Positional => h.write_u8(1),
        RangeSliceKind::KeyOrdered { key_id, dir } => {
            h.write_u8(2);
            write_order_key(&mut h, key_id);
            h.write_u8(dir.map_or(0, OrderDir::hash_tag));
        }
    }
    write_order_fact(&mut h, input);
    write_order_fact(&mut h, output);
    h.write_u8(u8::from(order_proven));
    h.write_u8(u8::from(key_fn_may_fail));
    h.write_u8(u8::from(key_proj_identity));
    h.finish()
}
