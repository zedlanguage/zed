//! Typed fields in member laws and structural integer restrictions.
#![forbid(unsafe_code)]

use zed_domains::Interval;
use zed_intern::Interner;
use zed_syntax::ast::{
    AstArena, Decl, DeclId, Expr, ExprId, InterfaceMember, Param, StructField, TypeId,
};

/// Field binders visible inside a law, excluding names shadowed by law parameters.
pub fn law_params(ast: &AstArena, owner: DeclId, params: &[Param], body: ExprId) -> Vec<Param> {
    let mut used = zed_hash::FastHashSet::default();
    let mut stack = vec![body];
    while let Some(id) = stack.pop() {
        match ast.expr(id) {
            Some(Expr::Name(name)) => {
                used.insert(*name);
            }
            Some(Expr::Block { tail, .. }) => stack.extend(tail),
            Some(expr) => crate::effects::push_non_block_children(expr, &mut stack),
            None => {}
        }
    }
    let mut result = params.to_vec();
    for p in params {
        used.remove(&p.name);
    }
    each_field(ast, owner, |name, ty, span| {
        if used.contains(&name) {
            result.push(Param {
                name,
                ty: Some(ty),
                span,
                default: None,
            });
        }
    });
    result
}

fn each_field(
    ast: &AstArena,
    owner: DeclId,
    mut field: impl FnMut(zed_intern::SymId, TypeId, zed_span::Span),
) {
    match ast.decl(owner) {
        Some(Decl::Struct { fields, .. }) => {
            for f in fields {
                if let StructField::Typed { name, ty, span, .. } = f {
                    field(*name, *ty, *span);
                }
            }
        }
        Some(Decl::Interface { members, .. }) => {
            for f in members {
                if let InterfaceMember::Field { name, ty, span } = f {
                    field(*name, *ty, *span);
                }
            }
        }
        _ => {}
    }
}

/// A single integer field bound can be enforced through structural subtyping.
pub fn field_bound(
    ast: &AstArena,
    interner: &Interner,
    owner: DeclId,
    params: &[Param],
    body: ExprId,
) -> Option<(TypeId, Interval)> {
    let (name, interval) = super::require::bound(ast, interner, body)?;
    if params.iter().any(|p| p.name == name) {
        return None;
    }
    let mut field_ty = None;
    each_field(ast, owner, |field, ty, _| {
        if field == name {
            field_ty = Some(ty);
        }
    });
    let ty = field_ty?;
    super::integer_domain(ast, interner, ty)?;
    Some((ty, interval))
}

pub(crate) fn register(env: &mut crate::TypeEnv, inputs: &crate::CheckInputs<'_>, owner: DeclId) {
    let mut apply = |params: &[Param], body| {
        if let Some((ty, interval)) = field_bound(inputs.ast, inputs.interner, owner, params, body)
        {
            let restriction = env.arena.int_interval(interval);
            let prior = env.member_bounds.get(&ty).copied().unwrap_or(env.arena.any);
            let bound = env.arena.inter([prior, restriction]);
            env.member_bounds.insert(ty, bound);
        }
    };
    for law in inputs.ast.struct_laws(owner) {
        apply(&law.params, law.body);
    }
    if let Some(Decl::Interface { members, .. }) = inputs.ast.decl(owner) {
        for member in members {
            if let InterfaceMember::Law { params, body, .. } = member {
                apply(params, *body);
            }
        }
    }
}

impl crate::TypeEnv {
    pub(crate) fn has_type_refinements(&self, ast: &AstArena, ty: TypeId) -> bool {
        self.member_bounds.contains_key(&ty)
            || ast.type_bracket_refines(ty).is_some()
            || ast.type_where_refines(ty).is_some()
    }

    pub(crate) fn restrict_member(
        &mut self,
        ty: TypeId,
        base: zed_types::TypeId,
    ) -> zed_types::TypeId {
        match self.member_bounds.get(&ty) {
            Some(&bound) => self.arena.inter([base, bound]),
            None => base,
        }
    }
}
