//! Scalar literal, integer range, and `is` match-pattern predicate emitters
//! for [`ZirLowerer`].

use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{Pat, PatId, RangeKind, Type as AstType};
use zed_types::{Carrier, FloatKind};
use zed_zir::{ConstVal, EdgeFact, PrimOp, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_pat::emit_lit_eq;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_ty::{parse_rat_lit, unescape_string_lit};
use crate::elab::pat_ty::PatType;
use crate::lit::{parse_float_lexeme, parse_int_lexeme};

pub(crate) fn emit_atom_tag_pred(
    ctx: &mut ZirLowerer<'_>,
    name: SymId,
    has_payload_pat: bool,
    scrut: ValueId,
    ty: &PatType,
    bool_f: &EdgeFact,
    span: Span,
) -> ValueId {
    if !has_payload_pat {
        if ty.may_have_atom_payload(&ctx.typed.arena, name) {
            return emit_lit_eq(
                ctx,
                scrut,
                ConstVal::Atom(name),
                ZirType::Atom(Some(name)),
                bool_f,
                span,
            );
        }
        return ctx.emit_prim(
            ctx.cur_region,
            PrimOp::AtomIs(name),
            &[scrut],
            bool_f.clone(),
            span,
        );
    }
    let has_tag = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::AtomIs(name),
        &[scrut],
        bool_f.clone(),
        span,
    );
    if !ty.may_have_bare_atom(&ctx.typed.arena, name) {
        return has_tag;
    }
    let is_bare = emit_lit_eq(
        ctx,
        scrut,
        ConstVal::Atom(name),
        ZirType::Atom(Some(name)),
        bool_f,
        span,
    );
    let not_bare = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::Not,
        &[is_bare],
        bool_f.clone(),
        span,
    );
    ctx.emit_prim(
        ctx.cur_region,
        PrimOp::And,
        &[has_tag, not_bare],
        bool_f.clone(),
        span,
    )
}

pub(crate) fn scalar_pat_const(ctx: &ZirLowerer<'_>, pat: &Pat) -> Option<(ConstVal, ZirType)> {
    match pat {
        Pat::Bool(b) => Some((ConstVal::Bool(*b), ZirType::Bool)),
        Pat::Int { neg, text } => {
            let raw = ctx.interner.resolve(*text).unwrap_or("0");
            let n = parse_int_lexeme(raw, *neg).unwrap_or_else(Int::zero);
            Some((ConstVal::Int(n), ZirType::Int))
        }
        Pat::Rat { neg, text } => {
            let raw = ctx.interner.resolve(*text).unwrap_or("0r");
            let base = match parse_rat_lit(raw) {
                Some(r) => r,
                None => Rat::from_int(Int::zero()),
            };
            let r = if *neg { base.neg() } else { base };
            Some((ConstVal::Rat(r), ZirType::Rat))
        }
        Pat::Float { neg, text } => {
            let raw = ctx.interner.resolve(*text).unwrap_or("0.0");
            let (v, kind) = parse_float_lexeme(raw, *neg).unwrap_or((0.0, FloatKind::F64));
            match kind {
                FloatKind::F32 | FloatKind::F16 | FloatKind::Bf16 => {
                    Some((ConstVal::F32(CanonF32::new(v as f32)), ZirType::F32))
                }
                FloatKind::F64 => Some((ConstVal::F64(CanonF64::new(v)), ZirType::F64)),
            }
        }
        Pat::String(sym) => {
            let s = ctx
                .interner
                .resolve(*sym)
                .and_then(unescape_string_lit)
                .unwrap_or_default();
            Some((ConstVal::Str(s), ZirType::Str))
        }
        Pat::Tuple(items) if items.is_empty() => Some((ConstVal::Unit, ZirType::Unit)),
        _ => None,
    }
}

pub(crate) fn emit_range_pred(
    ctx: &mut ZirLowerer<'_>,
    scrut: ValueId,
    low: PatId,
    kind: RangeKind,
    high: Option<PatId>,
    bool_f: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let lo_int = pat_int_val(ctx, low, span)?;
    let lo_c = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(lo_int),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let ge_lo = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::Ge,
        &[scrut, lo_c],
        bool_f.clone(),
        span,
    );
    let Some(hi_pid) = high else {
        return Ok(ge_lo);
    };
    let hi_int = pat_int_val(ctx, hi_pid, span)?;
    let hi_c = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(hi_int),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let op = if matches!(kind, RangeKind::Below) {
        PrimOp::Lt
    } else {
        PrimOp::Le
    };
    let hi_cmp = ctx.emit_prim(ctx.cur_region, op, &[scrut, hi_c], bool_f.clone(), span);
    Ok(ctx.emit_prim(
        ctx.cur_region,
        PrimOp::And,
        &[ge_lo, hi_cmp],
        bool_f.clone(),
        span,
    ))
}

fn pat_int_val(ctx: &ZirLowerer<'_>, pid: PatId, span: Span) -> Result<Int, ElabError> {
    if let Some(Pat::Int { neg, text }) = ctx.ast.pat(pid)
        && let Some(raw) = ctx.interner.resolve(*text)
        && let Some(n) = parse_int_lexeme(raw, *neg)
    {
        return Ok(n);
    }
    Err(ElabError::UnsupportedExpr {
        kind: "non-integer range pattern bound",
        span,
    })
}

pub(crate) fn emit_is_pat_pred(
    ctx: &mut ZirLowerer<'_>,
    pid: PatId,
    scrut: ValueId,
    scrut_ty: &PatType,
    ast_ty: zed_syntax::ast::TypeId,
    bool_f: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    if let Some(spec) = crate::interval_set::extract_is_pat_spec(ctx.typed, pid) {
        return Ok(crate::interval_set::emit_zir_test_interval_set(
            ctx, &spec, scrut, span,
        ));
    }
    match ctx.ast.ty(ast_ty) {
        Some(AstType::Atom(sym)) => Ok(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::AtomIs(*sym),
            &[scrut],
            bool_f.clone(),
            span,
        )),
        Some(AstType::AnyAtom) => Ok(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::IsAnyAtom,
            &[scrut],
            bool_f.clone(),
            span,
        )),
        Some(AstType::LitBool(b)) => Ok(emit_lit_eq(
            ctx,
            scrut,
            ConstVal::Bool(*b),
            ZirType::Bool,
            bool_f,
            span,
        )),
        Some(AstType::LitInt { neg, text }) => {
            let raw = ctx.interner.resolve(*text).unwrap_or("0");
            let n = parse_int_lexeme(raw, *neg).unwrap_or_else(Int::zero);
            Ok(emit_lit_eq(
                ctx,
                scrut,
                ConstVal::Int(n),
                ZirType::Int,
                bool_f,
                span,
            ))
        }
        Some(AstType::Name(path)) if path.len() == 1 => {
            let name = ctx.interner.resolve(path[0]).unwrap_or("");
            emit_named_is_pred(ctx, pid, scrut, scrut_ty, name, bool_f, span)
        }
        _ => {
            if let Some(spec) = crate::elab::lower_is::classify_dynamic_is_pat(ctx.typed, pid) {
                return Ok(crate::elab::lower_is::emit_zir_type_test(
                    ctx, &spec, scrut, span,
                ));
            }
            Err(ElabError::UnsupportedExpr {
                kind: "dynamic non-atom `is` match pattern",
                span,
            })
        }
    }
}

fn emit_named_is_pred(
    ctx: &mut ZirLowerer<'_>,
    pid: PatId,
    scrut: ValueId,
    scrut_ty: &PatType,
    name: &str,
    bool_f: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let target_carrier = match name {
        "int" => Some(Carrier::Int),
        "bool" => Some(Carrier::Bool),
        "f64" => Some(Carrier::F64),
        "f32" => Some(Carrier::F32),
        "rat" => Some(Carrier::Rat),
        "Utf8String" | "String" => Some(Carrier::Utf8String),
        "Bytes" => Some(Carrier::Bytes),
        "Unit" => Some(Carrier::Unit),
        _ => None,
    };
    let Some(carrier) = target_carrier else {
        if let Some(spec) = crate::elab::lower_is::classify_dynamic_is_pat(ctx.typed, pid) {
            return Ok(crate::elab::lower_is::emit_zir_type_test(
                ctx, &spec, scrut, span,
            ));
        }
        return Err(ElabError::UnsupportedExpr {
            kind: "dynamic non-atom `is` match pattern",
            span,
        });
    };
    let scrut_carriers = scrut_ty.carriers(&ctx.typed.arena);
    if !scrut_carriers.contains(carrier) {
        return Ok(ctx.emit_const(ctx.cur_region, ConstVal::Bool(false), bool_f.clone(), span));
    }
    if scrut_carriers == carrier.mask() {
        return Ok(ctx.emit_const(ctx.cur_region, ConstVal::Bool(true), bool_f.clone(), span));
    }
    if scrut_carriers.diff(Carrier::Atom.mask()) == carrier.mask() {
        let is_atom = ctx.emit_prim(
            ctx.cur_region,
            PrimOp::IsAnyAtom,
            &[scrut],
            bool_f.clone(),
            span,
        );
        return Ok(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::Not,
            &[is_atom],
            bool_f.clone(),
            span,
        ));
    }
    if let Some(spec) = crate::elab::lower_is::classify_dynamic_is_pat(ctx.typed, pid) {
        return Ok(crate::elab::lower_is::emit_zir_type_test(
            ctx, &spec, scrut, span,
        ));
    }
    Err(ElabError::UnsupportedExpr {
        kind: "dynamic multi-carrier `is` match pattern",
        span,
    })
}
