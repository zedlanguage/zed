//! Exhaustive type, pattern, call-argument, and symbol-slice hashing helpers
//! backing [`crate::export_hash`].
//!
//! Every `Type` and `Pat` AST variant carries a distinct tag plus complete
//! framing (lengths, booleans, signs, range kinds, and presence flags) so no
//! two semantically distinct ASTs can collide under `@hash`.

use zed_hash::{FastHashMap, Hasher};
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Pat, PatField, PatId, StructField, Type, TypeArg, TypeId,
    TypeParamDecl,
};

use crate::export_hash::{HashWork, LocalHashEnv};
use crate::export_hash_expr::hash_local_ref;
use crate::export_hash_gen::{hash_arrow_type, hash_type_side_tables_prefix};

/// `O(1)`-lookup alpha-renaming environment backed by per-symbol slot stacks
/// and a scope undo trail (lookup-only hash map; never iterated).
pub(crate) struct AlphaScope {
    bindings: FastHashMap<SymId, Vec<u32>>,
    trail: Vec<SymId>,
    scope_marks: Vec<usize>,
    next_slot: u32,
}

impl AlphaScope {
    pub(crate) fn new() -> Self {
        Self {
            bindings: FastHashMap::default(),
            trail: Vec::new(),
            scope_marks: vec![0],
            next_slot: 0,
        }
    }

    pub(crate) fn push_scope(&mut self) {
        self.scope_marks.push(self.trail.len());
    }

    pub(crate) fn pop_scope(&mut self) {
        if self.scope_marks.len() > 1
            && let Some(mark) = self.scope_marks.pop()
        {
            while self.trail.len() > mark {
                if let Some(sym) = self.trail.pop()
                    && let Some(stack) = self.bindings.get_mut(&sym)
                {
                    let _ = stack.pop();
                }
            }
        }
    }

    pub(crate) fn bind(&mut self, sym: SymId) -> u32 {
        let slot = self.next_slot;
        self.next_slot = self.next_slot.saturating_add(1);
        self.bindings.entry(sym).or_default().push(slot);
        self.trail.push(sym);
        slot
    }

    pub(crate) fn lookup(&self, sym: SymId) -> Option<u32> {
        self.bindings
            .get(&sym)
            .and_then(|stack| stack.last().copied())
    }
}

pub(crate) fn hash_annots(
    annots: &[Annot],
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_u64(u64::try_from(annots.len()).unwrap_or(u64::MAX));
    for a in annots {
        h.write_str(interner.resolve_or_empty(a.name));
        h.write_bool(a.has_parens);
        hash_call_args(&a.args, interner, h, work);
    }
}

pub(crate) fn hash_type_params(
    params: &[TypeParamDecl],
    interner: &StringInterner,
    ty_alpha: &mut AlphaScope,
    h: &mut Hasher,
) {
    h.write_u64(u64::try_from(params.len()).unwrap_or(u64::MAX));
    for p in params {
        let _ = ty_alpha.bind(p.name);
        h.write_str(interner.resolve_or_empty(p.name));
    }
}

pub(crate) fn hash_lit(tag: u8, sym: SymId, interner: &StringInterner, h: &mut Hasher) {
    h.write_tag(tag);
    h.write_str(interner.resolve_or_empty(sym));
}

fn hash_signed_lit(tag: u8, neg: bool, text: SymId, interner: &StringInterner, h: &mut Hasher) {
    h.write_tag(tag);
    h.write_bool(neg);
    h.write_str(interner.resolve_or_empty(text));
}

pub(crate) fn hash_type_args(
    args: &[TypeArg],
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_u64(u64::try_from(args.len()).unwrap_or(u64::MAX));
    for arg in args {
        h.write_bool(arg.name.is_some());
        if let Some(name) = arg.name {
            h.write_str(interner.resolve_or_empty(name));
        }
    }
    for arg in args.iter().rev() {
        work.push(HashWork::Type(arg.ty));
    }
}

pub(crate) fn hash_step_type(
    arena: &AstArena,
    id: TypeId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    ty_alpha: &AlphaScope,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    let Some(ty) = arena.ty(id) else {
        return;
    };
    hash_type_side_tables_prefix(arena, id, interner, h, work);
    match ty {
        Type::Name(path) => {
            h.write_tag(0x70);
            hash_type_path(path, interner, local_env, ty_alpha, h);
        }
        Type::Apply { path, args } => {
            h.write_tag(0x71);
            hash_type_path(path, interner, local_env, ty_alpha, h);
            hash_type_args(args, interner, h, work);
        }
        Type::Atom(sym) => hash_lit(0x72, *sym, interner, h),
        Type::AtomApply { name, args } => {
            h.write_tag(0x73);
            h.write_str(interner.resolve_or_empty(*name));
            hash_type_args(args, interner, h, work);
        }
        Type::AnyAtom => h.write_tag(0x74),
        Type::Infer => h.write_tag(0x75),
        Type::Hole => h.write_tag(0xF2),
        Type::LitInt { neg, text } => hash_signed_lit(0x76, *neg, *text, interner, h),
        Type::LitRat { neg, text } => hash_signed_lit(0x77, *neg, *text, interner, h),
        Type::LitFloat { neg, text } => hash_signed_lit(0x78, *neg, *text, interner, h),
        Type::LitBool(b) => {
            h.write_tag(0x79);
            h.write_bool(*b);
        }
        Type::LitString(s) => hash_lit(0x7A, *s, interner, h),
        other => hash_step_type_compound(arena, id, other, interner, h, work),
    }
}

fn hash_step_type_compound(
    arena: &AstArena,
    id: TypeId,
    ty: &Type,
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    match ty {
        Type::Range {
            base,
            low,
            kind,
            high,
        } => {
            h.write_tag(0x7B);
            h.write_u8(*kind as u8);
            h.write_bool(low.is_some());
            h.write_bool(high.is_some());
            if let Some(hi) = high {
                work.push(HashWork::Expr(*hi));
            }
            if let Some(lo) = low {
                work.push(HashWork::Expr(*lo));
            }
            work.push(HashWork::Type(*base));
        }
        Type::Array(inner) => {
            if let Some(dims) = arena.array_type_dims(id) {
                h.write_tag(0x85);
                h.write_u64(u64::try_from(dims.len()).unwrap_or(u64::MAX));
                for d in dims {
                    h.write_bool(d.name.is_some());
                    if let Some(name) = d.name {
                        h.write_str(interner.resolve_or_empty(name));
                    }
                    h.write_bool(d.extent.is_some());
                }
                for d in dims.iter().rev() {
                    if let Some(ext) = d.extent {
                        work.push(HashWork::Expr(ext));
                    }
                }
            } else {
                h.write_tag(0x7C);
            }
            work.push(HashWork::Type(*inner));
        }
        Type::Tuple(items) => hash_type_list(0x7D, items, h, work),
        Type::Record(fields) => {
            h.write_tag(0x7E);
            h.write_u64(u64::try_from(fields.len()).unwrap_or(u64::MAX));
            for f in fields {
                h.write_str(interner.resolve_or_empty(f.name));
            }
            for f in fields.iter().rev() {
                work.push(HashWork::Type(f.ty));
            }
        }
        Type::Not(inner) => {
            h.write_tag(0x7F);
            work.push(HashWork::Type(*inner));
        }
        Type::And(items) => hash_type_list(0x80, items, h, work),
        Type::Or(items) => hash_type_list(0x81, items, h, work),
        Type::Diff { base, without } => {
            h.write_tag(0x82);
            work.push(HashWork::Type(*without));
            work.push(HashWork::Type(*base));
        }
        Type::Arrow {
            params,
            partial,
            ret,
        } => hash_arrow_type(arena, id, (params, *partial, *ret), interner, h, work),
        Type::Error => h.write_tag(0x84),
        _ => {}
    }
}

fn hash_type_list(tag: u8, items: &[TypeId], h: &mut Hasher, work: &mut Vec<HashWork>) {
    h.write_tag(tag);
    h.write_u64(u64::try_from(items.len()).unwrap_or(u64::MAX));
    work.extend(items.iter().rev().copied().map(HashWork::Type));
}

#[expect(
    clippy::too_many_arguments,
    reason = "pattern alpha-hasher updates shared hasher, value/type alpha scopes, and worklist"
)]
pub(crate) fn hash_step_pat(
    arena: &AstArena,
    id: PatId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    ty_alpha: &AlphaScope,
    h: &mut Hasher,
    alpha: &mut AlphaScope,
    work: &mut Vec<HashWork>,
) {
    let Some(pat) = arena.pat(id) else {
        return;
    };
    match pat {
        Pat::Wild => h.write_tag(0x90),
        Pat::Name(sym) => {
            h.write_tag(0x91);
            h.write_u32(alpha.bind(*sym));
        }
        Pat::Bool(b) => {
            h.write_tag(0x92);
            h.write_bool(*b);
        }
        Pat::Int { neg, text } => hash_signed_lit(0x93, *neg, *text, interner, h),
        Pat::Rat { neg, text } => hash_signed_lit(0x94, *neg, *text, interner, h),
        Pat::Float { neg, text } => hash_signed_lit(0x95, *neg, *text, interner, h),
        Pat::String(s) => hash_lit(0x96, *s, interner, h),
        other => hash_step_pat_compound(other, interner, local_env, ty_alpha, h, work),
    }
}

fn hash_step_pat_compound(
    pat: &Pat,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    ty_alpha: &AlphaScope,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    match pat {
        Pat::Atom {
            name,
            fields,
            positional,
        } => {
            h.write_tag(0x97);
            h.write_str(interner.resolve_or_empty(*name));
            h.write_u64(u64::try_from(positional.len()).unwrap_or(u64::MAX));
            hash_pat_fields(fields, interner, h, work);
            for &p in positional.iter().rev() {
                work.push(HashWork::Pat(p));
            }
        }
        Pat::Ctor { path, fields } => {
            h.write_tag(0x98);
            hash_type_path(path, interner, local_env, ty_alpha, h);
            hash_pat_fields(fields, interner, h, work);
        }
        Pat::Tuple(items) => hash_pat_list(0x99, items, h, work),
        Pat::List { items, rest } => {
            h.write_tag(0x9A);
            h.write_u64(u64::try_from(items.len()).unwrap_or(u64::MAX));
            h.write_bool(rest.is_some());
            if let Some(sym) = rest {
                work.push(HashWork::BindLocal(*sym));
            }
            for &p in items.iter().rev() {
                work.push(HashWork::Pat(p));
            }
        }
        Pat::Record(fields) => {
            h.write_tag(0x9B);
            hash_pat_fields(fields, interner, h, work);
        }
        Pat::Or(items) => hash_pat_list(0x9C, items, h, work),
        Pat::Is { binder, ty } => {
            h.write_tag(0x9D);
            h.write_bool(binder.is_some());
            if let Some(sym) = binder {
                work.push(HashWork::BindLocal(*sym));
            }
            work.push(HashWork::Type(*ty));
        }
        Pat::Range { low, kind, high } => {
            h.write_tag(0x9E);
            h.write_u8(*kind as u8);
            h.write_bool(high.is_some());
            if let Some(hi) = high {
                work.push(HashWork::Pat(*hi));
            }
            work.push(HashWork::Pat(*low));
        }
        Pat::Error => h.write_tag(0x9F),
        _ => {}
    }
}

fn hash_pat_list(tag: u8, items: &[PatId], h: &mut Hasher, work: &mut Vec<HashWork>) {
    h.write_tag(tag);
    h.write_u64(u64::try_from(items.len()).unwrap_or(u64::MAX));
    for &p in items.iter().rev() {
        work.push(HashWork::Pat(p));
    }
}

fn hash_pat_fields(
    fields: &[PatField],
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_u64(u64::try_from(fields.len()).unwrap_or(u64::MAX));
    for f in fields {
        h.write_str(interner.resolve_or_empty(f.name));
    }
    for f in fields.iter().rev() {
        if let Some(sub) = f.pat {
            work.push(HashWork::Pat(sub));
        } else {
            work.push(HashWork::BindLocal(f.name));
        }
    }
}

pub(crate) fn hash_call_args(
    args: &[CallArg],
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_u64(u64::try_from(args.len()).unwrap_or(u64::MAX));
    for arg in args {
        h.write_bool(arg.label.is_some());
        if let Some(lbl) = arg.label {
            h.write_str(interner.resolve_or_empty(lbl));
        }
    }
    for arg in args.iter().rev() {
        if let Some(val) = arg.value {
            work.push(HashWork::Expr(val));
        } else if let Some(lbl) = arg.label {
            work.push(HashWork::NameRef(lbl));
        }
    }
}

pub(crate) fn hash_sym_slice(syms: &[SymId], interner: &StringInterner, h: &mut Hasher) {
    h.write_u64(u64::try_from(syms.len()).unwrap_or(u64::MAX));
    for &s in syms {
        h.write_str(interner.resolve_or_empty(s));
    }
}

pub(crate) fn hash_type_path(
    path: &[SymId],
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    ty_alpha: &AlphaScope,
    h: &mut Hasher,
) {
    if let [sym] = path {
        if let Some(slot) = ty_alpha.lookup(*sym) {
            h.write_tag(0x69);
            h.write_u32(slot);
        } else {
            h.write_tag(0x6A);
            hash_local_ref(*sym, interner, local_env, h);
        }
    } else {
        h.write_tag(0x6B);
        hash_sym_slice(path, interner, h);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "struct alpha-hasher hashes header, laws, fields, and local type imports into shared hasher"
)]
pub(crate) fn hash_struct_decl(
    arena: &AstArena,
    name: SymId,
    include_name: bool,
    type_params: &[TypeParamDecl],
    fields: &[StructField],
    laws: &[zed_syntax::ast::StructLaw],
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    ty_alpha: &mut AlphaScope,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_tag(0x04);
    if include_name {
        h.write_str(interner.resolve_or_empty(name));
    }
    ty_alpha.push_scope();
    work.push(HashWork::PopTypeScope);
    hash_type_params(type_params, interner, ty_alpha, h);
    h.write_u64(u64::try_from(laws.len()).unwrap_or(u64::MAX));
    for law in laws.iter().rev() {
        h.write_tag(0x12);
        h.write_str(interner.resolve_or_empty(law.name));
        crate::export_hash_expr::push_hash_law_body(arena, &law.params, law.body, None, h, work);
    }
    h.write_u64(u64::try_from(fields.len()).unwrap_or(u64::MAX));
    for field in fields.iter().rev() {
        match field {
            StructField::Typed {
                local,
                name: fname,
                ty,
                default,
                ..
            } => {
                h.write_tag(0x10);
                h.write_bool(*local);
                h.write_bool(default.is_some());
                h.write_str(interner.resolve_or_empty(*fname));
                if let Some(d) = default {
                    work.push(HashWork::Expr(*d));
                }
                work.push(HashWork::Type(*ty));
            }
            StructField::Import { path, args, .. } => {
                h.write_tag(0x11);
                hash_type_path(path, interner, local_env, ty_alpha, h);
                h.write_u64(u64::try_from(args.len()).unwrap_or(u64::MAX));
                for arg in args.iter().rev() {
                    h.write_bool(arg.name.is_some());
                    if let Some(n) = arg.name {
                        h.write_str(interner.resolve_or_empty(n));
                    }
                    work.push(HashWork::Type(arg.ty));
                }
            }
        }
    }
}
