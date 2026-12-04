//! Codec class requirement verification and `then` meet-class composition
//! (`compose_codec_then`, `compose_codec_chain`, `design/03-03 §§3.7-3.8`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{SubtypeChecker, TypeArena, TypeId, format_type};

use crate::codec::{CodecClass, CodecProofRoute, CodecSpec, E_CODEC_CONTRACT};

/// Validates that `codec` soundly satisfies `required` (`CanonicalCodec > Codec > LossyCodec`)
/// and that its certification route and invertibility tier do not violate class soundness.
pub fn check_codec_class_requirement(
    codec: &CodecSpec,
    required: CodecClass,
    use_span: Span,
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    let cname = interner.resolve(codec.name).unwrap_or("codec");
    if !codec.proof_route.certifies(codec.class) {
        return Err(Box::new(
            DiagDoc::error(
                E_CODEC_CONTRACT,
                use_span,
                format!(
                    "codec `{cname}` claims `{}` without a lossless certification proof (`UnprovedLossy`)",
                    codec.class.as_surface_name()
                ),
            )
            .with_secondary_label(codec.span, format!("codec `{cname}` defined here"))
            .with_note("provide a static lossless proof route or downgrade to `LossyCodec` (`design/03-03 §3.8`)"),
        ));
    }
    let min_tier = codec.class.default_invertibility();
    if !codec.invertibility.satisfies(min_tier) {
        return Err(Box::new(
            DiagDoc::error(
                E_CODEC_CONTRACT,
                use_span,
                format!(
                    "codec `{cname}` claims `{}` with incompatible invertibility tier `{}` (requires at least `{}`)",
                    codec.class.as_surface_name(),
                    codec.invertibility.as_atom(),
                    min_tier.as_atom()
                ),
            )
            .with_secondary_label(codec.span, format!("codec `{cname}` defined here"))
            .with_note("push-pull invertibility must satisfy the codec class floor (`design/03-03 §§3.7-3.8`)"),
        ));
    }
    if !codec.class.satisfies(required) {
        return Err(Box::new(
            DiagDoc::error(
                E_CODEC_CONTRACT,
                use_span,
                format!(
                    "cannot promote `{}` `{cname}` to `{}`",
                    codec.class.as_surface_name(),
                    required.as_surface_name()
                ),
            )
            .with_secondary_label(
                codec.span,
                format!("codec `{cname}` has class `{}`", codec.class.as_surface_name()),
            )
            .with_note("`LossyCodec` cannot satisfy lossless `Codec` or `CanonicalCodec` requirements (`design/03-03 §3.8`)"),
        ));
    }
    Ok(())
}

/// Checks bidirectional wire compatibility at a `first.then(second)` junction using `checker`.
fn check_junction_compat(
    first: &CodecSpec,
    second: &CodecSpec,
    checker: &mut SubtypeChecker<'_>,
    interner: &Interner,
    compose_span: Span,
) -> Result<(), Box<DiagDoc>> {
    let f_name = interner.resolve(first.name).unwrap_or("first");
    let s_name = interner.resolve(second.name).unwrap_or("second");
    let dec_ok = checker
        .is_subtype(first.value_ty, second.wire_ty)
        .unwrap_or(false);
    if !dec_ok {
        let out_s = format_type(checker.arena(), interner, first.value_ty);
        let in_s = format_type(checker.arena(), interner, second.wire_ty);
        return Err(Box::new(
            DiagDoc::error(
                E_CODEC_CONTRACT,
                compose_span,
                format!(
                    "`{f_name}.then({s_name})` decode wire mismatch: `{f_name}` yields `{out_s}` which is not a subtype of `{s_name}` wire input `{in_s}`"
                ),
            )
            .with_secondary_label(first.span, format!("`{f_name}` outputs `{out_s}`"))
            .with_secondary_label(second.span, format!("`{s_name}` expects wire `{in_s}`")),
        ));
    }
    let enc_ok = checker
        .is_subtype(second.wire_ty, first.value_ty)
        .unwrap_or(false);
    if !enc_ok {
        let out_s = format_type(checker.arena(), interner, first.value_ty);
        let in_s = format_type(checker.arena(), interner, second.wire_ty);
        return Err(Box::new(
            DiagDoc::error(
                E_CODEC_CONTRACT,
                compose_span,
                format!(
                    "`{f_name}.then({s_name})` encode wire mismatch: `{s_name}` encodes to `{in_s}` which is not a subtype of `{f_name}` value input `{out_s}`"
                ),
            )
            .with_secondary_label(first.span, format!("`{f_name}` encodes from `{out_s}`"))
            .with_secondary_label(second.span, format!("`{s_name}` emits wire `{in_s}`")),
        ));
    }
    Ok(())
}

/// Composes `first.then(second)` with strict class/invertibility lattice meet,
/// bidirectional wire-type compatibility checking, and failure-atom unioning
/// (`design/03-03 §3.8`).
pub fn compose_codec_then(
    first: &CodecSpec,
    second: &CodecSpec,
    arena: &mut TypeArena,
    interner: &Interner,
    compose_span: Span,
) -> Result<CodecSpec, Box<DiagDoc>> {
    check_codec_class_requirement(first, first.class, compose_span, interner)?;
    check_codec_class_requirement(second, second.class, compose_span, interner)?;
    {
        let mut checker = SubtypeChecker::new(arena);
        check_junction_compat(first, second, &mut checker, interner, compose_span)?;
    }
    let class = first.class.meet(second.class);
    let invertibility = first.invertibility.meet(second.invertibility);
    let proof_route = if class.is_lossless() {
        CodecProofRoute::StackInduction
    } else {
        CodecProofRoute::UnprovedLossy
    };
    let error_ty = union_error_ty(arena, first.error_ty, second.error_ty);
    let extra_error_atoms = merge_sorted_syms(&first.extra_error_atoms, &second.extra_error_atoms);
    Ok(CodecSpec {
        name: second.name,
        class,
        invertibility,
        proof_route,
        wire_ty: first.wire_ty,
        value_ty: second.value_ty,
        error_ty,
        error_mask: first.error_mask.union(second.error_mask),
        extra_error_atoms,
        count_unit: second.count_unit,
        layer_count: first.layer_count.saturating_add(second.layer_count),
        span: compose_span,
    })
}

/// Composes an `N`-layer `then` chain iteratively in `O(N)` time using a single
/// memoized [`SubtypeChecker`] and single-pass error aggregation.
pub fn compose_codec_chain(
    layers: &[CodecSpec],
    arena: &mut TypeArena,
    interner: &Interner,
    compose_span: Span,
) -> Result<CodecSpec, Box<DiagDoc>> {
    let Some((first, rest)) = layers.split_first() else {
        return Err(Box::new(DiagDoc::error(
            E_CODEC_CONTRACT,
            compose_span,
            "cannot compose an empty codec chain",
        )));
    };
    check_codec_class_requirement(first, first.class, compose_span, interner)?;
    if rest.is_empty() {
        return Ok(first.clone());
    }
    {
        let mut checker = SubtypeChecker::new(arena);
        let mut prev = first;
        for next in rest {
            check_codec_class_requirement(next, next.class, compose_span, interner)?;
            check_junction_compat(prev, next, &mut checker, interner, compose_span)?;
            prev = next;
        }
    }
    let mut class = first.class;
    let mut invertibility = first.invertibility;
    let mut error_mask = first.error_mask;
    let mut layer_count = first.layer_count;
    let mut error_ty = first.error_ty;
    let mut extra_error_atoms = first.extra_error_atoms.clone();
    let mut last = first;
    for next in rest {
        class = class.meet(next.class);
        invertibility = invertibility.meet(next.invertibility);
        error_mask = error_mask.union(next.error_mask);
        layer_count = layer_count.saturating_add(next.layer_count);
        error_ty = union_error_ty(arena, error_ty, next.error_ty);
        if !next.extra_error_atoms.is_empty() {
            extra_error_atoms.extend_from_slice(&next.extra_error_atoms);
        }
        last = next;
    }
    if extra_error_atoms.len() > 1 {
        extra_error_atoms.sort_unstable();
        extra_error_atoms.dedup();
    }
    let proof_route = if class.is_lossless() {
        CodecProofRoute::StackInduction
    } else {
        CodecProofRoute::UnprovedLossy
    };
    Ok(CodecSpec {
        name: last.name,
        class,
        invertibility,
        proof_route,
        wire_ty: first.wire_ty,
        value_ty: last.value_ty,
        error_ty,
        error_mask,
        extra_error_atoms,
        count_unit: last.count_unit,
        layer_count,
        span: compose_span,
    })
}

fn union_error_ty(arena: &mut TypeArena, a: TypeId, b: TypeId) -> TypeId {
    if a == b || b == arena.never {
        a
    } else if a == arena.never {
        b
    } else {
        arena.union([a, b])
    }
}

fn merge_sorted_syms(a: &[SymId], b: &[SymId]) -> Vec<SymId> {
    if a.is_empty() {
        return b.to_vec();
    }
    if b.is_empty() {
        return a.to_vec();
    }
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                out.push(a[i]);
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}
