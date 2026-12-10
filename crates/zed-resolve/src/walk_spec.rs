//! Resolution and alpha-hashing helpers for `interface`, `law`, `proof`,
//! `emit`, `without`, struct laws, and callable proof trailers.

#![forbid(unsafe_code)]

use zed_hash::Hasher;
use zed_intern::{StringInterner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, CallArg, Decl, DeclId, Expr, ExprId, InterfaceMember, Param, PushTarget, StructLaw,
    TypeParamDecl,
};

use crate::export_hash::{HashWork, LocalHashEnv};
use crate::export_hash_gen::{hash_push, push_ref_push};
use crate::export_hash_refs::{RefWork, push_call_arg_refs};
use crate::export_hash_ty::{AlphaScope, hash_call_args, hash_sym_slice, hash_type_params};
use crate::model::{DefKind, ScopeKind, Visibility};
use crate::walk::{WalkCtx, Work};

impl WalkCtx<'_> {
    pub(crate) fn step_spec_decl(
        &mut self,
        id: DeclId,
        decl: &Decl,
        is_top: bool,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        match decl {
            Decl::Interface {
                local,
                name,
                type_params,
                members,
            } => self.step_interface_decl(
                id,
                *local,
                *name,
                type_params,
                members,
                is_top,
                span,
                work,
            ),
            Decl::Law {
                local,
                name,
                params,
                body,
                proof,
            } => self.step_law_decl(id, *local, *name, params, *body, *proof, is_top, span, work),
            Decl::Proof {
                local,
                name,
                params,
                body,
            } => self.step_proof_decl(id, *local, *name, params, *body, is_top, span, work),
            _ => {}
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "interface resolver receives extracted fields without re-querying arena"
    )]
    pub(crate) fn step_interface_decl(
        &mut self,
        id: DeclId,
        local: bool,
        name: SymId,
        type_params: &[TypeParamDecl],
        members: &[InterfaceMember],
        is_top: bool,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        let owner_def = if is_top {
            local.then(|| self.decl_defs.get(id.0).copied()).flatten()
        } else {
            self.bind_nested_type(name, DefKind::Type, local, span, id)
        };
        if let Some(def_id) = owner_def {
            work.push(Work::LeaveDeclBody(def_id));
            self.enter_active_decl(def_id);
        }
        work.push(Work::ExitScope);
        for member in members.iter().rev() {
            if let InterfaceMember::Law {
                params,
                body,
                span: lspan,
                ..
            } = member
            {
                push_law_scope(params, *body, None, *lspan, work);
            }
        }
        for (fname, _, mspan) in self
            .arena
            .interface_imported_field_bindings(members)
            .into_iter()
            .rev()
        {
            work.push(Work::BindLocal {
                target: BindTarget::Name(fname),
                span: mspan,
                must_read: false,
            });
        }
        for member in members.iter().rev() {
            match member {
                InterfaceMember::Field { name, ty, span } => {
                    work.push(Work::BindLocal {
                        target: BindTarget::Name(*name),
                        span: *span,
                        must_read: false,
                    });
                    work.push(Work::Type(*ty));
                }
                InterfaceMember::Import { path, args, span } => {
                    args.iter().rev().for_each(|a| work.push(Work::Type(a.ty)));
                    let _ = self.resolve_type_path(path, *span);
                }
                InterfaceMember::Law { .. } => {}
            }
        }
        if let Some(def_id) = owner_def {
            self.leave_active_decl(def_id);
        }
        for tp in type_params.iter().rev() {
            work.push(Work::BindTypeParam(*tp));
        }
        work.push(Work::EnterScope {
            kind: ScopeKind::Struct,
            span,
        });
        if let Some(def_id) = owner_def {
            work.push(Work::EnterDeclBody(def_id));
        }
    }

    pub(crate) fn push_struct_laws(&self, laws: &[StructLaw], work: &mut Vec<Work>) {
        for law in laws.iter().rev() {
            push_law_scope(&law.params, law.body, None, law.span, work);
        }
    }

    pub(crate) fn push_decl_proofs(&self, id: DeclId, work: &mut Vec<Work>) {
        for &proof in self.arena.decl_proofs(id).iter().rev() {
            work.push(Work::Expr(proof));
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "law resolver receives extracted AST fields and worklist"
    )]
    pub(crate) fn step_law_decl(
        &mut self,
        id: DeclId,
        local: bool,
        name: SymId,
        params: &[Param],
        body: ExprId,
        proof: Option<ExprId>,
        is_top: bool,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if !is_top {
            let vis = if local || self.is_dot_assign() {
                Visibility::Local
            } else {
                Visibility::Public
            };
            match self
                .env
                .define_value(name, DefKind::Value, vis, span, false, false)
            {
                Ok(def_id) => self.record_decl_def(id, def_id),
                Err(err) => self.errors.push(err),
            }
        }
        push_law_scope(params, body, proof, span, work);
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "proof resolver receives extracted AST fields and worklist"
    )]
    pub(crate) fn step_proof_decl(
        &mut self,
        id: DeclId,
        local: bool,
        name: Option<SymId>,
        params: &[Param],
        body: ExprId,
        is_top: bool,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if !is_top && let Some(sym) = name {
            let vis = if local || self.is_dot_assign() {
                Visibility::Local
            } else {
                Visibility::Public
            };
            match self
                .env
                .define_value(sym, DefKind::Value, vis, span, false, false)
            {
                Ok(def_id) => self.record_decl_def(id, def_id),
                Err(err) => self.errors.push(err),
            }
        }
        push_law_scope(params, body, None, span, work);
    }
}

fn push_law_scope(
    params: &[Param],
    body: ExprId,
    proof: Option<ExprId>,
    span: Span,
    work: &mut Vec<Work>,
) {
    work.push(Work::ExitScope);
    if let Some(p) = proof {
        work.push(Work::Expr(p));
    }
    work.push(Work::Expr(body));
    for p in params.iter().rev() {
        work.push(Work::BindParam(*p));
    }
    work.push(Work::EnterScope {
        kind: ScopeKind::Function,
        span,
    });
}

pub(crate) fn hash_emit_stmt(
    target: Option<&PushTarget>,
    value: ExprId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    alpha: &AlphaScope,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    if let Some(t) = target {
        hash_push(0x3E, t, value, interner, local_env, alpha, h, work);
    } else {
        h.write_tag(0x3D);
        work.push(HashWork::Expr(value));
    }
}

pub(crate) fn hash_without_expr(
    base: ExprId,
    facet: SymId,
    args: Option<&[CallArg]>,
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_tag(0x88);
    h.write_str(interner.resolve_or_empty(facet));
    h.write_bool(args.is_some());
    if let Some(call_args) = args {
        hash_call_args(call_args, interner, h, work);
    }
    work.push(HashWork::Expr(base));
}

pub(crate) fn hash_spec_decl(
    decl: &Decl,
    include_name: bool,
    interner: &StringInterner,
    ty_alpha: &mut AlphaScope,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    match decl {
        Decl::Interface {
            name,
            type_params,
            members,
            ..
        } => {
            h.write_tag(0x0C);
            if include_name {
                h.write_str(interner.resolve_or_empty(*name));
            }
            ty_alpha.push_scope();
            work.push(HashWork::PopTypeScope);
            hash_type_params(type_params, interner, ty_alpha, h);
            h.write_u64(u64::try_from(members.len()).unwrap_or(u64::MAX));
            for m in members.iter().rev() {
                match m {
                    InterfaceMember::Field { name: fnm, ty, .. } => {
                        h.write_tag(0x01);
                        h.write_str(interner.resolve_or_empty(*fnm));
                        work.push(HashWork::Type(*ty));
                    }
                    InterfaceMember::Import { path, args, .. } => {
                        h.write_tag(0x02);
                        hash_sym_slice(path, interner, h);
                        for a in args.iter().rev() {
                            work.push(HashWork::Type(a.ty));
                        }
                    }
                    InterfaceMember::Law {
                        name: lnm,
                        params,
                        body,
                        ..
                    } => {
                        h.write_tag(0x03);
                        h.write_str(interner.resolve_or_empty(*lnm));
                        push_hash_law_body(params, *body, None, h, work);
                    }
                }
            }
        }
        Decl::Law {
            name,
            params,
            body,
            proof,
            ..
        } => {
            h.write_tag(0x0D);
            if include_name {
                h.write_str(interner.resolve_or_empty(*name));
            }
            push_hash_law_body(params, *body, *proof, h, work);
        }
        Decl::Proof {
            name, params, body, ..
        } => {
            h.write_tag(0x0E);
            h.write_bool(name.is_some());
            if include_name && let Some(sym) = name {
                h.write_str(interner.resolve_or_empty(*sym));
            }
            push_hash_law_body(params, *body, None, h, work);
        }
        _ => {}
    }
}

fn push_hash_law_body(
    params: &[Param],
    body: ExprId,
    proof: Option<ExprId>,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_u64(u64::try_from(params.len()).unwrap_or(u64::MAX));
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

pub(crate) fn push_scan_ctrl_children(expr: &Expr, work: &mut Vec<crate::grants_scan::ScanWork>) {
    use crate::grants_scan::ScanWork;
    match expr {
        Expr::Block { stmts, tail } => {
            work.extend(tail.map(ScanWork::Expr));
            work.extend(stmts.iter().copied().map(ScanWork::Stmt));
        }
        Expr::Lambda { params, body } => {
            work.push(ScanWork::Expr(*body));
            work.extend(params.iter().filter_map(|p| p.default).map(ScanWork::Expr));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.extend(else_branch.map(ScanWork::Expr));
            work.extend([ScanWork::Expr(*then_branch), ScanWork::Expr(*cond)]);
        }
        Expr::With { base, updates } => {
            work.extend(updates.iter().map(|u| ScanWork::Expr(u.value)));
            work.push(ScanWork::Expr(*base));
        }
        Expr::Else { expr, arms } => {
            work.extend(arms.iter().map(|a| ScanWork::Expr(a.body)));
            work.push(ScanWork::Expr(*expr));
        }
        Expr::Match { scrutinee, arms } => {
            for a in arms {
                work.push(ScanWork::Expr(a.body));
                work.extend(a.guard.map(ScanWork::Expr));
            }
            work.push(ScanWork::Expr(*scrutinee));
        }
        Expr::For { gens, guard, body } => {
            work.push(ScanWork::Expr(*body));
            work.extend(guard.map(ScanWork::Expr));
            work.extend(gens.iter().map(|g| ScanWork::Expr(g.iter)));
        }
        Expr::Loop { body, .. } => work.push(ScanWork::Expr(*body)),
        _ => {}
    }
}

pub(crate) fn push_ref_spec_decl(decl: &Decl, out: &mut Vec<SymId>, work: &mut Vec<RefWork>) {
    match decl {
        Decl::Interface { members, .. } => {
            for m in members.iter().rev() {
                match m {
                    InterfaceMember::Field { ty, .. } => work.push(RefWork::Type(*ty)),
                    InterfaceMember::Import { path, args, .. } => {
                        if let [sym] = path.as_slice() {
                            out.push(*sym);
                        }
                        work.extend(args.iter().rev().map(|a| RefWork::Type(a.ty)));
                    }
                    InterfaceMember::Law { params, body, .. } => {
                        push_ref_law_scope(params, *body, None, work);
                    }
                }
            }
        }
        Decl::Law {
            params,
            body,
            proof,
            ..
        } => push_ref_law_scope(params, *body, *proof, work),
        Decl::Proof { params, body, .. } => push_ref_law_scope(params, *body, None, work),
        _ => {}
    }
}

pub(crate) fn push_ref_struct_laws(laws: &[StructLaw], work: &mut Vec<RefWork>) {
    for law in laws.iter().rev() {
        push_ref_law_scope(&law.params, law.body, None, work);
    }
}

fn push_ref_law_scope(
    params: &[Param],
    body: ExprId,
    proof: Option<ExprId>,
    work: &mut Vec<RefWork>,
) {
    work.push(RefWork::PopScope);
    work.extend(proof.map(RefWork::Expr));
    work.push(RefWork::Expr(body));
    for p in params.iter().rev() {
        work.push(RefWork::Bind(p.name));
        work.extend(p.default.map(RefWork::Expr));
        work.extend(p.ty.map(RefWork::Type));
    }
    work.push(RefWork::PushScope);
}

pub(crate) fn push_ref_emit(
    target: Option<&PushTarget>,
    value: ExprId,
    alpha: &AlphaScope,
    out: &mut Vec<SymId>,
    work: &mut Vec<RefWork>,
) {
    if let Some(t) = target {
        push_ref_push(t, value, alpha, out, work);
    } else {
        work.push(RefWork::Expr(value));
    }
}

pub(crate) fn push_ref_without(
    base: ExprId,
    args: Option<&[CallArg]>,
    alpha: &AlphaScope,
    out: &mut Vec<SymId>,
    work: &mut Vec<RefWork>,
) {
    if let Some(a) = args {
        push_call_arg_refs(a, alpha, out, work);
    }
    work.push(RefWork::Expr(base));
}
