//! Aggregate (`Record`, `Tuple`, `AtomPayload`, `Union`) C-ABI representability
//! helpers for [`super::represent`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_types::{RecordType, TypeId, TypeNode};

use super::model::FfiViolation;
use super::represent::{CReprKind, CReprSummary, ReprCtx, align_up_checked, unrep};

pub(super) fn eval_record_repr(
    ctx: &ReprCtx<'_>,
    rec: &RecordType,
    memo: &FastHashMap<TypeId, CReprSummary>,
) -> Result<CReprSummary, FfiViolation> {
    if rec.open {
        return Err(unrep(
            ctx.span,
            ctx.context,
            "open structural record `{..}` has unknown C ABI layout; declare a closed `@foreign struct`",
            None,
            None,
        ));
    }
    let tys: Vec<TypeId> = rec.fields.iter().map(|f| f.ty).collect();
    eval_seq_fields_repr(ctx, &tys, "struct", memo)
}

fn agg_size_overflow(ctx: &ReprCtx<'_>, detail: String) -> FfiViolation {
    FfiViolation::SizeOverflow {
        span: ctx.span,
        detail,
    }
}

pub(super) fn eval_seq_fields_repr(
    ctx: &ReprCtx<'_>,
    tys: &[TypeId],
    label: &str,
    memo: &FastHashMap<TypeId, CReprSummary>,
) -> Result<CReprSummary, FfiViolation> {
    let mut off = 0u64;
    let mut max_align = 1u64;
    for &tid in tys {
        let s = memo[&tid];
        max_align = max_align.max(s.align);
        let Some(aligned) = align_up_checked(off, s.align) else {
            return Err(agg_size_overflow(
                ctx,
                format!("{label} field offset overflow in {}", ctx.context),
            ));
        };
        let Some(next_off) = aligned.checked_add(s.size) else {
            return Err(agg_size_overflow(
                ctx,
                format!("{label} size overflow in {}", ctx.context),
            ));
        };
        off = next_off;
    }
    let Some(total) = align_up_checked(off, max_align) else {
        return Err(agg_size_overflow(
            ctx,
            format!("{label} total size overflow in {}", ctx.context),
        ));
    };
    Ok(CReprSummary {
        kind: CReprKind::ClosedStruct,
        size: total,
        align: max_align,
    })
}

pub(super) fn eval_tagged_payload(
    ctx: &ReprCtx<'_>,
    p_sum: CReprSummary,
) -> Result<CReprSummary, FfiViolation> {
    let align = 4u64.max(p_sum.align);
    let Some(p_off) = align_up_checked(4, p_sum.align) else {
        return Err(agg_size_overflow(
            ctx,
            format!("tagged payload offset overflow in {}", ctx.context),
        ));
    };
    let Some(end) = p_off.checked_add(p_sum.size) else {
        return Err(agg_size_overflow(
            ctx,
            format!("tagged payload size overflow in {}", ctx.context),
        ));
    };
    let Some(total) = align_up_checked(end, align) else {
        return Err(agg_size_overflow(
            ctx,
            format!("tagged payload total size overflow in {}", ctx.context),
        ));
    };
    Ok(CReprSummary {
        kind: CReprKind::TaggedUnion,
        size: total,
        align,
    })
}

pub(super) fn eval_union_repr(
    ctx: &ReprCtx<'_>,
    members: &[TypeId],
    memo: &FastHashMap<TypeId, CReprSummary>,
) -> Result<CReprSummary, FfiViolation> {
    if members
        .iter()
        .all(|&m| matches!(ctx.arena.get(m), Some(TypeNode::Atom(_))))
    {
        return Ok(CReprSummary {
            kind: CReprKind::CEnum,
            size: 4,
            align: 4,
        });
    }
    let all_tagged = members.iter().all(|&m| {
        matches!(
            ctx.arena.get(m),
            Some(TypeNode::Atom(_) | TypeNode::AtomPayload { .. })
        )
    });
    if !all_tagged {
        return Err(unrep(
            ctx.span,
            ctx.context,
            "untagged set-theoretic union has no unambiguous C ABI discriminant; wrap arms in distinct `#tag(payload)` variants",
            None,
            None,
        ));
    }
    let mut payload_size = 0u64;
    let mut payload_align = 1u64;
    for &m in members {
        if let Some(TypeNode::AtomPayload { payload, .. }) = ctx.arena.get(m) {
            let ps = memo[payload];
            payload_size = payload_size.max(ps.size);
            payload_align = payload_align.max(ps.align);
        }
    }
    eval_tagged_payload(
        ctx,
        CReprSummary {
            kind: CReprKind::ClosedStruct,
            size: payload_size,
            align: payload_align,
        },
    )
}
