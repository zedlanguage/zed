//! Data-constructor and control-flow expression alpha-hashing helpers
//! factored from [`super`] so every module and function stays compact.

use zed_hash::Hasher;
use zed_intern::StringInterner;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, DisplayExpr, Expr, ExprId, Param, TypeId,
};

use crate::export_hash::HashWork;
use crate::export_hash::hash_sym_slice;
use crate::export_hash_gen::{hash_step_expr_match_for, hash_with_facet_expr};

pub(super) fn hash_step_expr_data(
    arena: &AstArena,
    expr: &Expr,
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    match expr {
        Expr::Tuple(items) => {
            h.write_tag(0x55);
            h.write_u64(u64::try_from(items.len()).unwrap_or(u64::MAX));
            for &e in items.iter().rev() {
                work.push(HashWork::Expr(e));
            }
        }
        Expr::Array(items) => {
            h.write_tag(0x56);
            h.write_u64(u64::try_from(items.len()).unwrap_or(u64::MAX));
            for &e in items.iter().rev() {
                work.push(HashWork::Expr(e));
            }
        }
        Expr::Record(fields) => {
            h.write_tag(0x57);
            h.write_u64(u64::try_from(fields.len()).unwrap_or(u64::MAX));
            for f in fields.iter().rev() {
                h.write_str(interner.resolve_or_empty(f.name));
                if let Some(v) = f.value {
                    work.push(HashWork::Expr(v));
                } else {
                    work.push(HashWork::NameRef(f.name));
                }
            }
        }
        Expr::ParBool { op, operands } => {
            h.write_tag(0x86);
            h.write_u8(*op as u8);
            h.write_u64(u64::try_from(operands.len()).unwrap_or(u64::MAX));
            for &e in operands.iter().rev() {
                work.push(HashWork::Expr(e));
            }
        }
        Expr::Annotated { annots, expr } => {
            h.write_tag(0x87);
            h.write_u64(u64::try_from(annots.len()).unwrap_or(u64::MAX));
            work.push(HashWork::Expr(*expr));
            for a in annots.iter().rev() {
                h.write_str(interner.resolve_or_empty(a.name));
                h.write_bool(a.has_parens);
                crate::export_hash_ty::hash_call_args(&a.args, interner, h, work);
            }
        }
        Expr::Display(display) => hash_display_expr(display, h, work),
        other => hash_step_expr_range_with(arena, other, interner, h, work),
    }
}

fn hash_display_expr(display: &DisplayExpr, h: &mut Hasher, work: &mut Vec<HashWork>) {
    match display {
        DisplayExpr::Empty => h.write_tag(0x5A),
        DisplayExpr::Set(items) => {
            // Distinct unused tag 0x68 (disjoint from Expr::Block = 0x5B).
            h.write_tag(0x68);
            h.write_u64(u64::try_from(items.len()).unwrap_or(u64::MAX));
            for &e in items.iter().rev() {
                work.push(HashWork::Expr(e));
            }
        }
        DisplayExpr::Map(entries) => {
            // Distinct unused tag 0x85 (disjoint from Expr::If = 0x5C).
            h.write_tag(0x85);
            h.write_u64(u64::try_from(entries.len()).unwrap_or(u64::MAX));
            for &(k, v) in entries.iter().rev() {
                work.push(HashWork::Expr(v));
                work.push(HashWork::Expr(k));
            }
        }
        DisplayExpr::BiMap(entries) => {
            h.write_tag(0x87);
            h.write_u64(u64::try_from(entries.len()).unwrap_or(u64::MAX));
            for &(k, v) in entries.iter().rev() {
                work.push(HashWork::Expr(v));
                work.push(HashWork::Expr(k));
            }
        }
    }
}

fn hash_step_expr_range_with(
    arena: &AstArena,
    expr: &Expr,
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    match expr {
        Expr::Is { expr, negated, ty } => {
            h.write_tag(0x58);
            h.write_bool(*negated);
            work.push(HashWork::Type(*ty));
            work.push(HashWork::Expr(*expr));
        }
        Expr::Range { start, kind, end } => {
            h.write_tag(0x59);
            h.write_u8(*kind as u8);
            h.write_bool(end.is_some());
            if let Some(e) = end {
                work.push(HashWork::Expr(*e));
            }
            work.push(HashWork::Expr(*start));
        }
        Expr::With { base, updates } => {
            // Distinct unused tag 0x66 (disjoint from DisplayExpr::Empty = 0x5A).
            h.write_tag(0x66);
            h.write_u64(u64::try_from(updates.len()).unwrap_or(u64::MAX));
            for u in updates.iter().rev() {
                hash_sym_slice(&u.path, interner, h);
                work.push(HashWork::Expr(u.value));
            }
            work.push(HashWork::Expr(*base));
        }
        Expr::WithFacet { base, facet, args } => {
            hash_with_facet_expr(*base, *facet, args, interner, h, work);
        }
        Expr::Without { base, facet, args } => {
            crate::walk_spec::hash_without_expr(*base, *facet, args.as_deref(), interner, h, work);
        }
        Expr::Remap(r) => crate::walk_remap::hash_remap_expr(r, interner, h, work),
        other => hash_step_expr_ctrl(arena, other, h, work),
    }
}

fn hash_step_expr_ctrl(arena: &AstArena, expr: &Expr, h: &mut Hasher, work: &mut Vec<HashWork>) {
    match expr {
        Expr::Block { stmts, tail } => {
            h.write_tag(0x5B);
            h.write_u64(u64::try_from(stmts.len()).unwrap_or(u64::MAX));
            h.write_bool(tail.is_some());
            work.push(HashWork::PopScope);
            if let Some(t) = tail {
                work.push(HashWork::Expr(*t));
            }
            for &s in stmts.iter().rev() {
                work.push(HashWork::Stmt(s));
            }
            work.push(HashWork::PushScope);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            h.write_tag(0x5C);
            h.write_bool(else_branch.is_some());
            if let Some(e) = else_branch {
                work.push(HashWork::Expr(*e));
            }
            work.push(HashWork::Expr(*then_branch));
            work.push(HashWork::Expr(*cond));
        }
        Expr::Lambda { params, body } => {
            h.write_tag(0x5D);
            h.write_u64(u64::try_from(params.len()).unwrap_or(u64::MAX));
            work.push(HashWork::PopScope);
            work.push(HashWork::Expr(*body));
            for p in params.iter().rev() {
                h.write_bool(arena.is_erased_param(p));
                h.write_bool(p.ty.is_some());
                h.write_bool(p.default.is_some());
                work.push(HashWork::BindParam {
                    name: p.name,
                    public_name: true,
                });
                if let Some(d) = p.default {
                    work.push(HashWork::Expr(d));
                }
                if let Some(t) = p.ty {
                    work.push(HashWork::Type(t));
                }
            }
            work.push(HashWork::PushScope);
        }
        other => hash_step_expr_match_for(other, h, work),
    }
}

pub(super) fn hash_dot_bind_meta(
    meta: &zed_syntax::DotBindMeta,
    stmt: &zed_syntax::ast::Stmt,
    interner: &StringInterner,
    h: &mut Hasher,
) {
    match stmt {
        zed_syntax::ast::Stmt::Bind { targets, .. } => {
            hash_dot_bind_meta_targets(meta, targets, interner, h);
        }
        zed_syntax::ast::Stmt::IndexedDef { name, .. } => {
            hash_dot_bind_meta_targets(meta, &[BindTarget::Name(*name)], interner, h);
        }
        _ => hash_dot_bind_meta_targets(meta, &[], interner, h),
    }
}

pub(crate) fn hash_decl_dot_meta(
    arena: &AstArena,
    id: DeclId,
    decl: &Decl,
    interner: &StringInterner,
    h: &mut Hasher,
) -> bool {
    if arena.syntax_mode() != zed_syntax::SyntaxMode::DotAssign {
        return false;
    }
    let Some(meta) = arena.decl_dot_meta(id) else {
        return false;
    };
    match decl {
        Decl::Bind { targets, .. } => hash_dot_bind_meta_targets(meta, targets, interner, h),
        Decl::IndexedDef { name, .. } => {
            hash_dot_bind_meta_targets(meta, &[BindTarget::Name(*name)], interner, h);
        }
        _ => hash_dot_bind_meta_targets(meta, &[], interner, h),
    }
    true
}

fn hash_dot_bind_meta_targets(
    meta: &zed_syntax::DotBindMeta,
    targets: &[BindTarget],
    interner: &StringInterner,
    h: &mut Hasher,
) {
    h.write_tag(0x7A);
    h.write_u64(u64::try_from(meta.exposed_targets.len()).unwrap_or(u64::MAX));
    for &exp in &meta.exposed_targets {
        h.write_bool(exp);
    }
    for (i, t) in targets.iter().enumerate() {
        if meta.target_exposed(i)
            && let BindTarget::Name(sym) = t
        {
            h.write_str(interner.resolve_or_empty(*sym));
        }
    }
    match &meta.destruct {
        zed_syntax::BindDestructShape::Plain => h.write_tag(0),
        zed_syntax::BindDestructShape::Tuple { whole_exposed } => {
            h.write_tag(1);
            h.write_bool(*whole_exposed);
        }
        zed_syntax::BindDestructShape::Record {
            whole_exposed,
            fields,
        } => {
            h.write_tag(2);
            h.write_bool(*whole_exposed);
            h.write_u64(u64::try_from(fields.len()).unwrap_or(u64::MAX));
            for f in fields {
                h.write_str(interner.resolve_or_empty(f.field));
                h.write_bool(f.exposed);
            }
        }
    }
    h.write_bool(meta.ack_target.is_some());
    if let Some((sym, exp)) = meta.ack_target {
        h.write_bool(exp);
        if exp {
            h.write_str(interner.resolve_or_empty(sym));
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "bind alpha-hasher frames top-level exports, nested local flags, and alpha targets"
)]
pub(crate) fn hash_decl_bind(
    has_dot_meta: bool,
    local: bool,
    targets: &[BindTarget],
    ty: Option<TypeId>,
    value: ExprId,
    include_name: bool,
    bind_in_alpha: bool,
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_tag(0x06);
    if bind_in_alpha && local {
        h.write_tag(0x37);
    }
    h.write_u64(u64::try_from(targets.len()).unwrap_or(u64::MAX));
    h.write_bool(ty.is_some());
    let write_target_names = include_name || (bind_in_alpha && !local && !has_dot_meta);
    for t in targets {
        match t {
            BindTarget::Name(sym) => {
                h.write_tag(0x0A);
                if write_target_names {
                    h.write_str(interner.resolve_or_empty(*sym));
                }
            }
            BindTarget::Wild => h.write_tag(0x0B),
        }
    }
    if bind_in_alpha {
        for t in targets.iter().rev() {
            if let BindTarget::Name(sym) = t {
                work.push(HashWork::BindLocal(*sym));
            }
        }
    }
    work.push(HashWork::Expr(value));
    if let Some(t) = ty {
        work.push(HashWork::Type(t));
    }
}

pub(crate) fn push_hash_law_body(
    arena: &AstArena,
    params: &[Param],
    body: ExprId,
    proof: Option<ExprId>,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_u64(u64::try_from(params.len()).unwrap_or(u64::MAX));
    for p in params {
        h.write_bool(arena.is_erased_param(p));
        h.write_bool(p.ty.is_some());
        h.write_bool(p.default.is_some());
    }
    h.write_bool(proof.is_some());
    work.push(HashWork::PopScope);
    if let Some(p) = proof {
        work.push(HashWork::Expr(p));
    }
    work.push(HashWork::Expr(body));
    for p in params.iter().rev() {
        work.push(HashWork::BindLocal(p.name));
        if let Some(d) = p.default {
            work.push(HashWork::Expr(d));
        }
        if let Some(t) = p.ty {
            work.push(HashWork::Type(t));
        }
    }
    work.push(HashWork::PushScope);
}

pub(crate) fn hash_type_refines(
    arena: &zed_syntax::ast::AstArena,
    id: zed_syntax::ast::TypeId,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    let brackets = arena.type_bracket_refines(id);
    let wheres = arena.type_where_refines(id);
    if brackets.is_none() && wheres.is_none() {
        return;
    }
    h.write_tag(0x88);
    let groups = brackets.unwrap_or(&[]);
    h.write_u64(u64::try_from(groups.len()).unwrap_or(u64::MAX));
    for group in groups {
        h.write_u64(u64::try_from(group.len()).unwrap_or(u64::MAX));
        for item in group {
            hash_bracket_item(*item, h, work);
        }
    }
    let wrs = wheres.unwrap_or(&[]);
    h.write_u64(u64::try_from(wrs.len()).unwrap_or(u64::MAX));
    for wr in wrs.iter().rev() {
        h.write_bool(wr.binder.is_some());
        if let Some(b) = wr.binder {
            work.push(HashWork::PopScope);
            work.push(HashWork::Expr(wr.pred));
            work.push(HashWork::BindLocal(b));
            work.push(HashWork::PushScope);
        } else {
            work.push(HashWork::Expr(wr.pred));
        }
    }
}

fn hash_bracket_item(
    item: zed_syntax::ast::BracketRefineItem,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    use zed_syntax::ast::{BracketRefineItem, MeasureConstraint};
    match item {
        BracketRefineItem::Cmp {
            binder, op, rhs, ..
        } => {
            h.write_tag(0x01);
            h.write_bool(binder.is_some());
            h.write_u8(op as u8);
            work.push(HashWork::Expr(rhs));
        }
        BracketRefineItem::FloatClass { class, .. } => {
            h.write_tag(0x02);
            h.write_u8(class as u8);
        }
        BracketRefineItem::Measure {
            measure,
            constraint,
            ..
        } => {
            h.write_tag(0x03);
            h.write_u8(measure as u8);
            match constraint {
                MeasureConstraint::Range { low, kind, high } => {
                    h.write_tag(0x01);
                    h.write_u8(kind as u8);
                    h.write_bool(low.is_some());
                    h.write_bool(high.is_some());
                    work.extend(high.map(HashWork::Expr));
                    work.extend(low.map(HashWork::Expr));
                }
                MeasureConstraint::Cmp { op, rhs } => {
                    h.write_tag(0x02);
                    h.write_u8(op as u8);
                    work.push(HashWork::Expr(rhs));
                }
            }
        }
        BracketRefineItem::Range {
            low, kind, high, ..
        } => {
            h.write_tag(0x04);
            h.write_u8(kind as u8);
            h.write_bool(low.is_some());
            h.write_bool(high.is_some());
            work.extend(high.map(HashWork::Expr));
            work.extend(low.map(HashWork::Expr));
        }
        BracketRefineItem::UnknownWord { .. } => h.write_tag(0x05),
    }
}

pub(crate) fn push_ref_type_refines(
    arena: &zed_syntax::ast::AstArena,
    id: zed_syntax::ast::TypeId,
    work: &mut Vec<crate::export_hash_refs::RefWork>,
) {
    use crate::export_hash_refs::RefWork;
    use zed_syntax::ast::{BracketRefineItem, MeasureConstraint};
    if let Some(wrs) = arena.type_where_refines(id) {
        for wr in wrs.iter().rev() {
            if let Some(b) = wr.binder {
                work.push(RefWork::PopScope);
                work.push(RefWork::Expr(wr.pred));
                work.push(RefWork::Bind(b));
                work.push(RefWork::PushScope);
            } else {
                work.push(RefWork::Expr(wr.pred));
            }
        }
    }
    if let Some(groups) = arena.type_bracket_refines(id) {
        for group in groups.iter().rev() {
            for item in group.iter().rev() {
                match *item {
                    BracketRefineItem::Cmp { rhs, .. }
                    | BracketRefineItem::Measure {
                        constraint: MeasureConstraint::Cmp { rhs, .. },
                        ..
                    } => work.push(RefWork::Expr(rhs)),
                    BracketRefineItem::Measure {
                        constraint: MeasureConstraint::Range { low, high, .. },
                        ..
                    }
                    | BracketRefineItem::Range { low, high, .. } => {
                        work.extend(high.map(RefWork::Expr));
                        work.extend(low.map(RefWork::Expr));
                    }
                    _ => {}
                }
            }
        }
    }
}
