//! Type, pattern, UFCS, qualified-unit, and binder helpers for [`WalkCtx`].

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, Decl, DeclId, ExprId, Param, Pat, PatField, PatId, StringPart, Type, TypeId,
    TypeParamDecl,
};

use crate::model::{DefKind, Namespace, Resolution, ResolveError, UnitId, Visibility};
use crate::units::PublicLookup;
use crate::walk::{MAX_TYPO_SUGGESTIONS, WalkCtx, Work};
use crate::walk_expr::push_annot_args;

impl WalkCtx<'_> {
    pub(crate) fn step_type(&mut self, id: TypeId, work: &mut Vec<Work>) {
        let Some(ty) = self.arena.ty(id) else {
            return;
        };
        let span = self.arena.type_span(id).unwrap_or_else(Span::synthetic);
        self.push_type_refine_work(id, work);
        match ty {
            Type::Name(path) => {
                let res = self.resolve_type_path(path, span);
                let _ = self.type_res.insert(id.0, res);
            }
            Type::Apply { path, args } => {
                let res = self.resolve_type_path(path, span);
                let _ = self.type_res.insert(id.0, res);
                for arg in args.iter().rev() {
                    work.push(Work::Type(arg.ty));
                }
            }
            Type::AtomApply { args, .. } => {
                for arg in args.iter().rev() {
                    work.push(Work::Type(arg.ty));
                }
            }
            Type::Range {
                base, low, high, ..
            } => {
                if let Some(h) = high {
                    work.push(Work::Expr(*h));
                }
                if let Some(l) = low {
                    work.push(Work::Expr(*l));
                }
                work.push(Work::Type(*base));
            }
            Type::Array(inner) | Type::Not(inner) => work.push(Work::Type(*inner)),
            Type::Tuple(items) | Type::And(items) | Type::Or(items) => {
                for &item in items.iter().rev() {
                    work.push(Work::Type(item));
                }
            }
            Type::Record(fields) => {
                for field in fields.iter().rev() {
                    work.push(Work::Type(field.ty));
                }
            }
            Type::Diff { base, without } => {
                work.push(Work::Type(*without));
                work.push(Work::Type(*base));
            }
            Type::BiMap { key, val } => {
                work.push(Work::Type(*val));
                work.push(Work::Type(*key));
            }
            Type::Arrow { params, ret, .. } => {
                work.push(Work::Type(*ret));
                if let Some(upper) = self.arena.arrow_domain_upper(id) {
                    work.push(Work::Type(upper));
                }
                for p in params.iter().rev() {
                    self.push_arrow_param_type(p.name, p.ty, span, work);
                }
            }
            Type::Atom(_)
            | Type::AnyAtom
            | Type::Infer
            | Type::Hole
            | Type::LitInt { .. }
            | Type::LitRat { .. }
            | Type::LitFloat { .. }
            | Type::LitBool(_)
            | Type::LitString(_)
            | Type::Error => {}
        }
    }

    pub(crate) fn step_pat(&mut self, id: PatId, allow_or_rebind: bool, work: &mut Vec<Work>) {
        let Some(pat) = self.arena.pat(id) else {
            return;
        };
        let span = self.arena.pat_span(id).unwrap_or_else(Span::synthetic);
        match pat {
            Pat::Name(sym) => self.bind_pat_var(Some(id), *sym, span, allow_or_rebind),
            Pat::Ctor { path, fields } => {
                let res = self.resolve_type_path(path, span);
                let _ = self.pat_res.insert(id.0, res);
                push_pat_fields(fields, allow_or_rebind, work);
            }
            Pat::Atom {
                fields, positional, ..
            } => {
                push_pat_fields(fields, allow_or_rebind, work);
                push_pat_slice(positional, allow_or_rebind, work);
            }
            Pat::Record(fields) => push_pat_fields(fields, allow_or_rebind, work),
            Pat::Tuple(items) => push_pat_slice(items, allow_or_rebind, work),
            Pat::List { items, rest } => {
                if let Some(sym) = rest {
                    let rest_span = if items.is_empty() {
                        span
                    } else {
                        Span::new(span.file, span.end, span.end)
                    };
                    push_pat_var(None, *sym, rest_span, allow_or_rebind, work);
                }
                push_pat_slice(items, allow_or_rebind, work);
            }
            Pat::Or(alts) => {
                for (idx, &alt) in alts.iter().enumerate().rev() {
                    work.push(Work::Pat {
                        id: alt,
                        allow_or_rebind: allow_or_rebind || idx > 0,
                    });
                }
            }
            Pat::Is { binder, ty } => {
                if let Some(sym) = binder {
                    push_pat_var(Some(id), *sym, span, allow_or_rebind, work);
                }
                work.push(Work::Type(*ty));
            }
            Pat::Range { low, high, .. } => {
                if let Some(h) = high {
                    work.push(Work::Pat {
                        id: *h,
                        allow_or_rebind,
                    });
                }
                work.push(Work::Pat {
                    id: *low,
                    allow_or_rebind,
                });
            }
            Pat::Wild
            | Pat::Bool(_)
            | Pat::Int { .. }
            | Pat::Rat { .. }
            | Pat::Float { .. }
            | Pat::String(_)
            | Pat::Error => {}
        }
    }

    pub(crate) fn bind_pat_var(
        &mut self,
        pat_id: Option<PatId>,
        name: SymId,
        span: Span,
        allow_or_rebind: bool,
    ) {
        match self
            .env
            .define_value(name, DefKind::Local, Visibility::Local, span, false, false)
        {
            Ok(def_id) => {
                if let Some(id) = pat_id {
                    let _ = self.pat_res.insert(id.0, Resolution::Single(def_id));
                }
            }
            Err(ResolveError::DuplicateDef { .. }) if allow_or_rebind => {
                if let Some(id) = pat_id
                    && let Some(existing) = self.env.lookup_value(name)
                {
                    let _ = self.pat_res.insert(id.0, existing);
                }
            }
            Err(err) => self.errors.push(err),
        }
    }

    pub(crate) fn step_bind_local(&mut self, target: BindTarget, span: Span, must_read: bool) {
        let BindTarget::Name(sym) = target else {
            return;
        };
        match self
            .env
            .define_value(sym, DefKind::Local, Visibility::Local, span, false, false)
        {
            Ok(def_id) => {
                if must_read {
                    self.record_must_read(def_id, sym);
                }
            }
            Err(err) => self.errors.push(err),
        }
    }

    pub(crate) fn step_bind_param(&mut self, param: Param, work: &mut Vec<Work>) {
        work.push(Work::DefineParam {
            name: param.name,
            span: param.span,
        });
        if let Some(default) = param.default {
            work.push(Work::Expr(default));
        }
        if let Some(ty) = param.ty {
            work.push(Work::Type(ty));
        }
    }

    pub(crate) fn step_define_param(&mut self, name: SymId, span: Span) {
        if let Err(err) =
            self.env
                .define_value(name, DefKind::Param, Visibility::Local, span, false, false)
        {
            self.errors.push(err);
        }
    }

    pub(crate) fn step_bind_type_param(&mut self, tp: TypeParamDecl) {
        if let Err(err) = self.env.define_type(
            tp.name,
            DefKind::TypeParam,
            Visibility::Local,
            tp.span,
            false,
        ) {
            self.errors.push(err);
        }
    }

    pub(crate) fn step_resolve_annots(&mut self, decl_id: DeclId, work: &mut Vec<Work>) {
        if let Some(Decl::Annotated { annots, .. }) = self.arena.decl(decl_id) {
            for annot in annots.iter().rev() {
                push_annot_args(annot, work);
            }
        }
    }

    pub(crate) fn check_push_target_root(&mut self, path: &[SymId], span: Span) {
        if path.len() == 2
            && !self.env.has_non_prelude_value(path[0])
            && let Some(target_unit) = self.env.lookup_unit_alias(path[0])
        {
            let _ = self.resolve_unit_value_member(target_unit, path[1], span);
            return;
        }
        if let Some(&first) = path.first()
            && let Ok(Some(res)) = self.env.lookup_value_checked(first)
        {
            self.mark_resolution_read(res);
        }
    }

    pub(crate) fn resolve_value_ref(&mut self, name: SymId, span: Span) -> Resolution {
        match self.env.lookup_value_checked(name) {
            Ok(Some(res)) => {
                self.mark_resolution_read(res);
                self.record_scope_ref(name, Namespace::Value, span, res);
                return res;
            }
            Err(candidates) => {
                self.errors.push(ResolveError::AmbiguousName {
                    name,
                    span,
                    candidates,
                });
                return Resolution::Error;
            }
            Ok(None) => {}
        }
        if let Some(unit_id) = self.env.lookup_unit_alias(name) {
            return Resolution::UnitQual(unit_id);
        }
        match self.env.lookup_type_checked(name) {
            Ok(Some(ty_def))
                if self.env.defs.get(ty_def).is_some_and(|info| {
                    matches!(info.kind, DefKind::Struct)
                        || self.prelude_struct_defs.contains(&ty_def)
                }) =>
            {
                self.mark_def_read(ty_def);
                let res = Resolution::Single(ty_def);
                self.record_scope_ref(name, Namespace::Type, span, res);
                return res;
            }
            Err(candidates) => {
                self.errors.push(ResolveError::AmbiguousName {
                    name,
                    span,
                    candidates,
                });
                return Resolution::Error;
            }
            _ => {}
        }
        let suggestions = self
            .env
            .suggest_value_typos(self.interner, name, MAX_TYPO_SUGGESTIONS);
        self.errors.push(ResolveError::UnresolvedName {
            name,
            namespace: Namespace::Value,
            span,
            suggestions,
        });
        Resolution::Error
    }

    pub(crate) fn resolve_unit_value_member(
        &mut self,
        target_unit: UnitId,
        member: SymId,
        span: Span,
    ) -> Resolution {
        let Some(info) = self.units.unit(target_unit) else {
            return Resolution::Error;
        };
        match info.exports.lookup_public_value(member) {
            PublicLookup::Found(defs) => {
                if defs.len() == 1 {
                    Resolution::Single(defs[0])
                } else {
                    let set_id = self.env.overloads.intern(member, defs.to_vec());
                    Resolution::Overload(set_id)
                }
            }
            PublicLookup::Private => {
                self.errors.push(ResolveError::PrivateItem {
                    name: member,
                    unit: info.name,
                    span,
                });
                Resolution::Error
            }
            PublicLookup::Missing => match info.exports.lookup_public_type(member) {
                PublicLookup::Found(ty_def) => Resolution::Single(ty_def),
                PublicLookup::Private => {
                    self.errors.push(ResolveError::PrivateItem {
                        name: member,
                        unit: info.name,
                        span,
                    });
                    Resolution::Error
                }
                PublicLookup::Missing => {
                    let query = self.interner.resolve_or_empty(member);
                    let suggestions =
                        info.exports
                            .suggest_public(self.interner, query, MAX_TYPO_SUGGESTIONS);
                    self.errors.push(ResolveError::UnknownImportItem {
                        unit: info.name,
                        item: member,
                        span,
                        suggestions,
                    });
                    Resolution::Error
                }
            },
        }
    }

    pub(crate) fn resolve_type_path(&mut self, path: &[SymId], span: Span) -> Resolution {
        if let [single] = path {
            let found =
                crate::numeric_types::lookup_or_builtin_type(self.env, self.interner, *single);
            match found {
                Ok(Some(def)) => {
                    self.mark_def_read(def);
                    let res = Resolution::Single(def);
                    self.record_scope_ref(*single, Namespace::Type, span, res);
                    return res;
                }
                Err(candidates) => {
                    self.errors.push(ResolveError::AmbiguousName {
                        name: *single,
                        span,
                        candidates,
                    });
                    return Resolution::Error;
                }
                Ok(None) => {}
            }
            let suggestions =
                self.env
                    .suggest_type_typos(self.interner, *single, MAX_TYPO_SUGGESTIONS);
            self.errors.push(ResolveError::UnresolvedName {
                name: *single,
                namespace: Namespace::Type,
                span,
                suggestions,
            });
            return Resolution::Error;
        }
        if let [unit_alias, item] = path
            && let Some(target_unit) = self.env.lookup_unit_alias(*unit_alias)
        {
            let Some(info) = self.units.unit(target_unit) else {
                return Resolution::Error;
            };
            return match info.exports.lookup_public_type(*item) {
                PublicLookup::Found(def) => Resolution::Single(def),
                PublicLookup::Private => {
                    self.errors.push(ResolveError::PrivateItem {
                        name: *item,
                        unit: info.name,
                        span,
                    });
                    Resolution::Error
                }
                PublicLookup::Missing => {
                    let query = self.interner.resolve_or_empty(*item);
                    let suggestions =
                        info.exports
                            .suggest_public(self.interner, query, MAX_TYPO_SUGGESTIONS);
                    self.errors.push(ResolveError::UnknownImportItem {
                        unit: info.name,
                        item: *item,
                        span,
                        suggestions,
                    });
                    Resolution::Error
                }
            };
        }
        self.errors.push(ResolveError::UnknownUnit {
            path: path.to_vec(),
            span,
        });
        Resolution::Error
    }
}

fn push_pat_slice(pats: &[PatId], allow_or_rebind: bool, work: &mut Vec<Work>) {
    for &id in pats.iter().rev() {
        work.push(Work::Pat {
            id,
            allow_or_rebind,
        });
    }
}

impl WalkCtx<'_> {
    pub(crate) fn step_string_interp(
        &mut self,
        id: ExprId,
        parts: &[StringPart],
        work: &mut Vec<Work>,
    ) {
        if let Some(sym) = self.interner.get("Utf8String")
            && let Some(res) = self.env.lookup_value(sym)
        {
            match res {
                Resolution::Single(d) => self.mark_def_read(d),
                Resolution::Overload(s) => self.mark_overload_set_read(s),
                _ => {}
            }
            let _ = self.expr_res.insert(id.0, res);
        }
        for part in parts.iter().rev() {
            if let StringPart::Hole(hole) = part {
                work.push(Work::Expr(*hole));
            }
        }
    }
}

fn push_pat_var(
    pat_id: Option<PatId>,
    name: SymId,
    span: Span,
    allow_or_rebind: bool,
    work: &mut Vec<Work>,
) {
    work.push(Work::BindPatVar {
        pat_id,
        name,
        span,
        allow_or_rebind,
    });
}

fn push_pat_fields(fields: &[PatField], allow_or_rebind: bool, work: &mut Vec<Work>) {
    for field in fields.iter().rev() {
        if let Some(sub) = field.pat {
            work.push(Work::Pat {
                id: sub,
                allow_or_rebind,
            });
        } else {
            push_pat_var(None, field.name, field.span, allow_or_rebind, work);
        }
    }
}
