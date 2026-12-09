//! Formatting expansion helpers (`Fmt` and `CanonFmt`) for `without`,
//! `interface`, `law`, `proof`, `emit`, struct laws, and proof trailers.

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::ast::{
    CallArg, Decl, DeclId, ExprId, InterfaceMember, Param, PushTarget, StructLaw, TypeParamDecl,
};

use super::canon::CanonFmt;
use super::{Fmt, PREC_LAMBDA, PREC_REDUCE, TPREC_BOUNDS};

impl Fmt<'_> {
    pub(super) fn expand_without(
        &mut self,
        id: ExprId,
        base: ExprId,
        facet: SymId,
        args: Option<&[CallArg]>,
        ind: usize,
    ) {
        self.push_expr(base, PREC_REDUCE, ind, false);
        self.push_str(" without ");
        self.push_sym(facet);
        if let Some(call_args) = args {
            self.push_expr_call_args(id, call_args, ind);
        }
    }

    pub(super) fn expand_emit(&mut self, target: Option<&PushTarget>, value: ExprId, ind: usize) {
        self.push_str("emit ");
        if let Some(t) = target {
            self.push_push_inner(t, value, ind);
        } else {
            self.push_expr(value, PREC_LAMBDA, ind, false);
            self.push_char(';');
        }
    }

    pub(super) fn expand_interface(
        &mut self,
        local: bool,
        name: SymId,
        type_params: &[TypeParamDecl],
        members: &[InterfaceMember],
        ind: usize,
    ) {
        if local {
            self.push_str("local ");
        }
        self.push_str("interface ");
        self.push_sym(name);
        self.push_type_param_decls(type_params);
        self.push_str(" { ");
        for (i, member) in members.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            self.push_interface_member(member, ind);
        }
        self.push_str(" }");
    }

    fn push_interface_member(&mut self, member: &InterfaceMember, ind: usize) {
        match member {
            InterfaceMember::Field { name, ty, .. } => {
                self.push_sym(*name);
                self.push_str(": ");
                self.push_ty(*ty, TPREC_BOUNDS);
            }
            InterfaceMember::Import { path, args, .. } => {
                self.push_str("import ");
                self.push_path(path);
                if !args.is_empty() {
                    self.push_type_args(args);
                }
            }
            InterfaceMember::Law {
                name, params, body, ..
            } => {
                self.push_str("law ");
                self.push_sym(*name);
                self.push_inline_params(params, ind);
                self.push_str(" = ");
                self.push_expr(*body, PREC_LAMBDA, ind, false);
            }
        }
    }

    pub(super) fn push_struct_law(&mut self, law: &StructLaw, ind: usize) {
        self.push_str("law ");
        self.push_sym(law.name);
        self.push_inline_params(&law.params, ind);
        self.push_str(" = ");
        self.push_expr(law.body, PREC_LAMBDA, ind, false);
    }

    fn push_inline_params(&mut self, params: &[Param], ind: usize) {
        self.push_char('(');
        for (i, p) in params.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            if self.arena.is_erased_param(p) {
                self.push_str("@erased ");
            }
            self.push_sym(p.name);
            if let Some(ty) = p.ty {
                self.push_str(": ");
                self.push_ty(ty, TPREC_BOUNDS);
            }
            if let Some(def) = p.default {
                self.push_str(" = ");
                self.push_expr(def, PREC_LAMBDA, ind, false);
            }
        }
        self.push_char(')');
    }

    pub(super) fn expand_spec_decl(&mut self, id: DeclId, decl: &Decl, ind: usize) {
        match decl {
            Decl::Interface {
                local,
                name,
                type_params,
                members,
            } => self.expand_interface(*local, *name, type_params, members, ind),
            Decl::Law {
                local,
                name,
                params,
                body,
                proof,
            } => {
                if *local {
                    self.push_str("local ");
                }
                self.push_str("law ");
                self.push_sym(*name);
                self.push_decl_params(id, params, ind);
                self.push_str(" = ");
                self.push_expr(*body, PREC_LAMBDA, ind, false);
                if let Some(p) = proof {
                    self.push_str(" proof ");
                    self.push_expr(*p, PREC_LAMBDA, ind, false);
                } else {
                    self.push_char(';');
                }
            }
            Decl::Proof {
                local,
                name,
                params,
                body,
            } => self.expand_proof(id, *local, *name, params, *body, ind),
            _ => {}
        }
    }

    pub(super) fn expand_proof(
        &mut self,
        id: DeclId,
        local: bool,
        name: Option<SymId>,
        params: &[Param],
        body: ExprId,
        ind: usize,
    ) {
        if local {
            self.push_str("local ");
        }
        self.push_str("proof");
        if let Some(n) = name {
            self.push_char(' ');
            self.push_sym(n);
            if !params.is_empty() {
                self.push_decl_params(id, params, ind);
            }
        }
        self.push_char(' ');
        self.push_expr(body, PREC_LAMBDA, ind, false);
    }

    pub(super) fn push_decl_proof_trailers(&mut self, id: DeclId, ind: usize) {
        for &proof in self.arena.decl_proofs(id) {
            self.push_str(" proof ");
            self.push_expr(proof, PREC_LAMBDA, ind, false);
        }
    }
}

impl CanonFmt<'_> {
    pub(super) fn expand_without(
        &mut self,
        id: ExprId,
        base: ExprId,
        facet: SymId,
        args: Option<&[CallArg]>,
    ) {
        self.push_expr(base, PREC_REDUCE, false);
        self.push_static(" without ");
        self.push_sym(facet);
        if let Some(call_args) = args {
            self.push_expr_call_args(id, call_args);
        }
    }

    pub(super) fn expand_emit(&mut self, target: Option<&PushTarget>, value: ExprId) {
        self.push_static("emit ");
        if let Some(t) = target {
            self.push_push_inner(t, value);
        } else {
            self.push_expr(value, PREC_LAMBDA, false);
            self.push_char(';');
        }
    }

    pub(super) fn expand_interface(
        &mut self,
        local: bool,
        name: SymId,
        type_params: &[TypeParamDecl],
        members: &[InterfaceMember],
        end_pos: u32,
    ) {
        self.begin_frame();
        if local {
            self.push_static("local ");
        }
        self.push_static("interface ");
        self.push_sym(name);
        self.push_type_param_decls(type_params);
        if members.is_empty() {
            self.push_static(" {}");
            self.end_group();
            return;
        }
        self.push_static(" {");
        self.begin_frame();
        self.push_line();
        let mut prev_end: Option<u32> = None;
        for (i, member) in members.iter().enumerate() {
            let m_span = interface_member_span(member);
            let next_bound = members
                .get(i + 1)
                .map_or(end_pos, |m| interface_member_span(m).start.0);
            if i > 0 {
                self.push_line();
            }
            self.push_drain_leading(m_span.start.0, false, prev_end, true);
            self.push_interface_member(member);
            if i + 1 < members.len() {
                self.push_char(',');
            } else {
                self.push_trailing_comma();
            }
            self.push_drain_trailing(m_span.end.0, next_bound, false);
            prev_end = Some(m_span.end.0);
        }
        self.push_drain_dangling(end_pos, prev_end);
        self.end_nest();
        self.push_line();
        self.push_char('}');
        self.end_group();
    }

    fn push_interface_member(&mut self, member: &InterfaceMember) {
        match member {
            InterfaceMember::Field { name, ty, .. } => {
                self.push_sym(*name);
                self.push_static(": ");
                self.push_ty(*ty, TPREC_BOUNDS);
            }
            InterfaceMember::Import { path, args, .. } => {
                self.push_static("import ");
                self.push_path(path);
                if !args.is_empty() {
                    self.push_type_args(args);
                }
            }
            InterfaceMember::Law {
                name, params, body, ..
            } => {
                self.push_static("law ");
                self.push_sym(*name);
                self.push_inline_params(params);
                self.push_static(" = ");
                self.push_expr(*body, PREC_LAMBDA, false);
            }
        }
    }

    pub(super) fn push_struct_law(&mut self, law: &StructLaw) {
        self.push_static("law ");
        self.push_sym(law.name);
        self.push_inline_params(&law.params);
        self.push_static(" = ");
        self.push_expr(law.body, PREC_LAMBDA, false);
    }

    fn push_inline_params(&mut self, params: &[Param]) {
        self.push_char('(');
        for (i, p) in params.iter().enumerate() {
            if i > 0 {
                self.push_static(", ");
            }
            if self.arena.is_erased_param(p) {
                self.push_static("@erased ");
            }
            self.push_sym(p.name);
            if let Some(ty) = p.ty {
                self.push_static(": ");
                self.push_ty(ty, TPREC_BOUNDS);
            }
            if let Some(def) = p.default {
                self.push_static(" = ");
                self.push_expr(def, PREC_LAMBDA, false);
            }
        }
        self.push_char(')');
    }

    pub(super) fn expand_spec_decl(&mut self, id: DeclId, decl: &Decl, end_pos: u32) {
        match decl {
            Decl::Interface {
                local,
                name,
                type_params,
                members,
            } => self.expand_interface(*local, *name, type_params, members, end_pos),
            Decl::Law {
                local,
                name,
                params,
                body,
                proof,
            } => self.expand_law(id, *local, *name, params, *body, *proof),
            Decl::Proof {
                local,
                name,
                params,
                body,
            } => self.expand_proof(id, *local, *name, params, *body),
            _ => {}
        }
    }

    pub(super) fn expand_law(
        &mut self,
        id: DeclId,
        local: bool,
        name: SymId,
        params: &[Param],
        body: ExprId,
        proof: Option<ExprId>,
    ) {
        if local {
            self.push_static("local ");
        }
        self.push_static("law ");
        self.push_sym(name);
        self.push_decl_params(id, params);
        self.push_static(" = ");
        self.push_expr(body, PREC_LAMBDA, false);
        if let Some(p) = proof {
            self.push_static(" proof ");
            self.push_block_body(p);
        } else {
            self.push_char(';');
        }
    }

    pub(super) fn expand_proof(
        &mut self,
        id: DeclId,
        local: bool,
        name: Option<SymId>,
        params: &[Param],
        body: ExprId,
    ) {
        if local {
            self.push_static("local ");
        }
        self.push_static("proof");
        if let Some(n) = name {
            self.push_char(' ');
            self.push_sym(n);
            if !params.is_empty() {
                self.push_decl_params(id, params);
            }
        }
        self.push_char(' ');
        self.push_block_body(body);
    }

    pub(super) fn push_decl_proof_trailers(&mut self, id: DeclId) {
        for &proof in self.arena.decl_proofs(id) {
            self.push_static(" proof ");
            self.push_block_body(proof);
        }
    }
}

fn interface_member_span(member: &InterfaceMember) -> zed_span::Span {
    match member {
        InterfaceMember::Field { span, .. }
        | InterfaceMember::Import { span, .. }
        | InterfaceMember::Law { span, .. } => *span,
    }
}
