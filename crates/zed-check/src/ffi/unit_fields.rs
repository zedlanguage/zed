//! Field-level AST layout facet extraction (`with at(N)`, `with bits(k)`,
//! `with align(n)`) and SysV vs Win64 bit-field / offset placement for
//! `@foreign struct` fields inside [`super::unit`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, Expr, StructField, Type as AstType, TypeFacet, TypeId as AstTypeId,
};

use super::model::{FfiTargetAbi, FfiViolation};
use super::represent::align_up_checked;
use super::unit_helpers::ParsedStructAnnots;

#[derive(Clone, Copy)]
pub(super) struct AstActiveBitUnit {
    pub(super) offset: u64,
    pub(super) unit_bytes: u64,
    pub(super) used_bits: u8,
}

#[derive(Clone, Copy, Default)]
pub(super) struct AstFieldLayoutFacets {
    pub(super) explicit_offset: Option<u64>,
    pub(super) explicit_align: Option<u32>,
    pub(super) bit_width: Option<u8>,
}

pub(super) struct AstStructAccum {
    pub(super) cur_offset: u64,
    pub(super) max_align: u64,
    pub(super) active_bf: Option<AstActiveBitUnit>,
    pub(super) runtime_fields: Vec<(SymId, u64, u64, u64)>,
    pub(super) erased_fields: Vec<SymId>,
    pub(super) seen_fields: zed_hash::FastHashSet<SymId>,
}

pub(super) fn collect_struct_deps(
    ast: &AstArena,
    fields: &[StructField],
    parsed: &ParsedStructAnnots,
    idx_of: &FastHashMap<SymId, usize>,
) -> FastHashSet<usize> {
    let mut deps = FastHashSet::default();
    let mut stack = Vec::new();
    for f in fields {
        if let StructField::Typed { name, ty, .. } = f
            && !parsed.erased_fields.contains(name)
        {
            stack.push(*ty);
        }
    }
    while let Some(tid) = stack.pop() {
        match ast.ty(tid) {
            Some(AstType::Name(path)) => {
                if let Some(&last) = path.last()
                    && let Some(&dep_idx) = idx_of.get(&last)
                {
                    deps.insert(dep_idx);
                }
            }
            Some(AstType::Array(elem)) => stack.push(*elem),
            Some(AstType::Or(arms)) => stack.extend(arms.iter().copied()),
            _ => {}
        }
    }
    deps
}

pub(super) fn parse_field_layout_facets(
    ast: &AstArena,
    ty: AstTypeId,
    interner: &Interner,
    ctx: &str,
    span: Span,
    violations: &mut Vec<FfiViolation>,
) -> Option<AstFieldLayoutFacets> {
    let mut out = AstFieldLayoutFacets::default();
    let Some(facets) = ast.type_facets(ty) else {
        return Some(out);
    };
    let mut ok = true;
    for f in facets {
        match interner.resolve(f.facet).unwrap_or("") {
            "at" => match extract_u64_facet_arg(ast, f, interner) {
                Some(v) => out.explicit_offset = Some(v),
                None => {
                    violations.push(FfiViolation::AlignmentMismatch {
                        span: f.span,
                        detail: format!(
                            "`with at(...)` on {ctx} requires a non-negative byte offset"
                        ),
                    });
                    ok = false;
                }
            },
            "align" => {
                match extract_u64_facet_arg(ast, f, interner).and_then(|v| u32::try_from(v).ok()) {
                    Some(a) if a > 0 && a.is_power_of_two() => out.explicit_align = Some(a),
                    _ => {
                        violations.push(FfiViolation::AlignmentMismatch {
                        span: f.span,
                        detail: format!(
                            "`with align(...)` on {ctx} requires a positive power-of-two alignment"
                        ),
                    });
                        ok = false;
                    }
                }
            }
            "bits" => match extract_u64_facet_arg(ast, f, interner)
                .and_then(|v| u8::try_from(v).ok())
            {
                Some(b) => out.bit_width = Some(b),
                None => {
                    violations.push(FfiViolation::InvalidAttr {
                        span: f.span,
                        detail: format!("`with bits(...)` on {ctx} requires an integer bit width"),
                    });
                    ok = false;
                }
            },
            _ => {}
        }
    }
    if ok {
        let _ = span;
        Some(out)
    } else {
        None
    }
}

fn extract_u64_facet_arg(ast: &AstArena, facet: &TypeFacet, interner: &Interner) -> Option<u64> {
    let eid = facet.args.first()?.value?;
    let Some(Expr::Int(sym)) = ast.expr(eid) else {
        return None;
    };
    interner.resolve(*sym)?.replace('_', "").parse::<u64>().ok()
}

pub(super) fn ast_bitfield_max_bits(
    ast: &AstArena,
    tid: AstTypeId,
    target: FfiTargetAbi,
    interner: &Interner,
) -> Option<u8> {
    let Some(AstType::Name(path)) = ast.ty(tid) else {
        return None;
    };
    let name = path.last().and_then(|&s| interner.resolve(s))?;
    match name {
        "bool" => Some(1),
        "i8" | "u8" => Some(8),
        "i16" | "u16" => Some(16),
        "i32" | "u32" => Some(32),
        "i64" | "u64" => Some(64),
        "isize" | "usize" => u8::try_from(target.ptr_size().saturating_mul(8)).ok(),
        _ => None,
    }
}

pub(super) fn place_ast_field_with_facets(
    acc: &mut AstStructAccum,
    fname: SymId,
    (f_sz, f_nat_al): (u64, u64),
    facets: AstFieldLayoutFacets,
    meta: AstPlaceMeta<'_>,
    violations: &mut Vec<FfiViolation>,
) {
    let nat_al = f_nat_al.max(u64::from(facets.explicit_align.unwrap_or(1)));
    let eff_al = match meta.pack {
        Some(p) => nat_al.min(u64::from(p)),
        None => nat_al,
    };
    acc.max_align = acc.max_align.max(eff_al);

    if let Some(bit_w) = facets.bit_width {
        validate_and_place_ast_bitfield(
            acc,
            fname,
            (f_sz, eff_al),
            bit_w,
            facets.explicit_offset.is_some(),
            meta,
            violations,
        );
        return;
    }

    acc.active_bf = None;
    let Some(off) = resolve_ast_normal_offset(
        acc.cur_offset,
        eff_al,
        facets.explicit_offset,
        meta,
        violations,
    ) else {
        return;
    };
    let Some(end) = off.checked_add(f_sz) else {
        violations.push(FfiViolation::SizeOverflow {
            span: meta.span,
            detail: format!("size overflow after {}", meta.ctx),
        });
        return;
    };
    acc.cur_offset = end;
    acc.runtime_fields.push((fname, off, f_sz, eff_al));
}

fn validate_and_place_ast_bitfield(
    acc: &mut AstStructAccum,
    fname: SymId,
    size_align: (u64, u64),
    bit_w: u8,
    has_explicit_offset: bool,
    meta: AstPlaceMeta<'_>,
    violations: &mut Vec<FfiViolation>,
) {
    if has_explicit_offset {
        violations.push(FfiViolation::InvalidAttr {
            span: meta.span,
            detail: format!(
                "`with bits({bit_w})` on {} cannot combine with `with at(...)`",
                meta.ctx
            ),
        });
        return;
    }
    let Some(max_bits) = meta.bitfield_max_bits else {
        violations.push(FfiViolation::InvalidAttr {
            span: meta.span,
            detail: format!(
                "`with bits({bit_w})` on {} requires `bool` or a fixed-width integer field",
                meta.ctx
            ),
        });
        return;
    };
    if bit_w == 0 || bit_w > max_bits {
        violations.push(FfiViolation::InvalidAttr {
            span: meta.span,
            detail: format!(
                "`with bits({bit_w})` on {} must be in `1..={max_bits}`",
                meta.ctx
            ),
        });
        return;
    }
    place_ast_bitfield(acc, fname, size_align, bit_w, meta, violations);
}

fn resolve_ast_normal_offset(
    cur_offset: u64,
    eff_al: u64,
    explicit_offset: Option<u64>,
    meta: AstPlaceMeta<'_>,
    violations: &mut Vec<FfiViolation>,
) -> Option<u64> {
    match explicit_offset {
        Some(req) => {
            if req < cur_offset {
                violations.push(FfiViolation::AlignmentMismatch {
                    span: meta.span,
                    detail: format!(
                        "`with at({req})` on {} overlaps prior fields ending at `{cur_offset}`",
                        meta.ctx
                    ),
                });
                return None;
            }
            if req % eff_al != 0 {
                violations.push(FfiViolation::AlignmentMismatch {
                    span: meta.span,
                    detail: format!(
                        "`with at({req})` on {} is not aligned to `{eff_al}` bytes",
                        meta.ctx
                    ),
                });
                return None;
            }
            Some(req)
        }
        None => {
            let aligned = align_up_checked(cur_offset, eff_al);
            if aligned.is_none() {
                violations.push(FfiViolation::SizeOverflow {
                    span: meta.span,
                    detail: format!("offset overflow before {}", meta.ctx),
                });
            }
            aligned
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct AstPlaceMeta<'a> {
    pub(super) target: FfiTargetAbi,
    pub(super) pack: Option<u32>,
    pub(super) bitfield_max_bits: Option<u8>,
    pub(super) ctx: &'a str,
    pub(super) span: Span,
}

fn place_ast_bitfield(
    acc: &mut AstStructAccum,
    fname: SymId,
    (unit_bytes, eff_al): (u64, u64),
    bit_w: u8,
    meta: AstPlaceMeta<'_>,
    violations: &mut Vec<FfiViolation>,
) {
    let can_pack = acc.active_bf.is_some_and(|u| {
        let same_size_ok = !meta.target.msvc_bitfield_rules() || u.unit_bytes == unit_bytes;
        let cap_bits = u16::try_from(u.unit_bytes.saturating_mul(8)).unwrap_or(u16::MAX);
        same_size_ok && u16::from(u.used_bits) + u16::from(bit_w) <= cap_bits
    });
    if can_pack && let Some(unit) = acc.active_bf.as_mut() {
        unit.used_bits = unit.used_bits.saturating_add(bit_w);
        acc.runtime_fields
            .push((fname, unit.offset, unit_bytes, eff_al));
        return;
    }
    let Some(off) = align_up_checked(acc.cur_offset, eff_al) else {
        violations.push(FfiViolation::SizeOverflow {
            span: meta.span,
            detail: format!("offset overflow before {}", meta.ctx),
        });
        return;
    };
    let Some(end) = off.checked_add(unit_bytes) else {
        violations.push(FfiViolation::SizeOverflow {
            span: meta.span,
            detail: format!("size overflow after {}", meta.ctx),
        });
        return;
    };
    acc.cur_offset = end;
    acc.active_bf = Some(AstActiveBitUnit {
        offset: off,
        unit_bytes,
        used_bits: bit_w,
    });
    acc.runtime_fields.push((fname, off, unit_bytes, eff_al));
}
