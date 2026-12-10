//! Strictly iterative AST annotation and C-layout extraction helpers for
//! [`super::unit`] and [`super::unit_decls`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Expr, Type as AstType, TypeFacet, TypeId as AstTypeId,
};

use super::model::{FfiTargetAbi, FfiViolation};

pub(super) struct ParsedStructAnnots {
    pub(super) is_foreign: bool,
    pub(super) pack: Option<u32>,
    pub(super) min_align: Option<u32>,
    pub(super) erased_fields: FastHashSet<SymId>,
    pub(super) has_layout_hint: bool,
    pub(super) has_wire_layout: bool,
}

pub(super) fn parse_struct_annots(
    ast: &AstArena,
    annots: &[Annot],
    interner: &Interner,
    violations: &mut Vec<FfiViolation>,
) -> ParsedStructAnnots {
    let mut out = ParsedStructAnnots {
        is_foreign: false,
        pack: None,
        min_align: None,
        erased_fields: FastHashSet::default(),
        has_layout_hint: false,
        has_wire_layout: false,
    };
    for a in annots {
        match interner.resolve(a.name).unwrap_or("") {
            "foreign" => out.is_foreign = true,
            "packed" => {
                out.pack = Some(parse_u32_annot_arg(ast, a, interner, "packed", violations))
            }
            "align" => {
                out.min_align = Some(parse_u32_annot_arg(ast, a, interner, "align", violations));
            }
            "erased" => {
                for arg in &a.args {
                    if let Some(eid) = arg.value
                        && let Some(Expr::Name(sym)) = ast.expr(eid)
                    {
                        out.erased_fields.insert(*sym);
                    }
                }
            }
            "layout" => out.has_layout_hint = true,
            "wireLayout" => out.has_wire_layout = true,
            _ => {}
        }
    }
    out
}

fn parse_u32_annot_arg(
    ast: &AstArena,
    annot: &Annot,
    interner: &Interner,
    kind: &str,
    violations: &mut Vec<FfiViolation>,
) -> u32 {
    if let Some(arg) = annot.args.first()
        && let Some(eid) = arg.value
        && let Some(Expr::Int(sym)) = ast.expr(eid)
        && let Some(txt) = interner.resolve(*sym)
        && let Ok(val) = txt.replace('_', "").parse::<u32>()
    {
        return val;
    }
    violations.push(FfiViolation::AlignmentMismatch {
        span: annot.span,
        detail: format!("`@{kind}(n)` requires a positive power-of-two integer literal"),
    });
    0
}

pub(super) fn extract_string_arg(
    ast: &AstArena,
    args: &[CallArg],
    idx: usize,
    interner: &Interner,
) -> Option<String> {
    let val = args.get(idx)?.value?;
    let Some(Expr::String(sym)) = ast.expr(val) else {
        return None;
    };
    let raw = interner.resolve(*sym)?;
    Some(raw.trim_matches('"').to_owned())
}

pub(super) fn ast_type_has_secret_iter(
    ast: &AstArena,
    root: AstTypeId,
    interner: &Interner,
) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if let Some(facets) = ast.type_facets(tid)
            && facets.iter().any(|f| facet_is_secret(ast, f, interner))
        {
            return true;
        }
        let Some(ty) = ast.ty(tid) else {
            continue;
        };
        match ty {
            AstType::Apply { args, .. } | AstType::AtomApply { args, .. } => {
                stack.extend(args.iter().map(|a| a.ty));
            }
            AstType::Array(inner) | AstType::Not(inner) | AstType::Range { base: inner, .. } => {
                stack.push(*inner);
            }
            AstType::Tuple(xs) | AstType::And(xs) | AstType::Or(xs) => {
                stack.extend(xs.iter().copied());
            }
            AstType::Record(fs) => stack.extend(fs.iter().map(|f| f.ty)),
            AstType::Diff { base, without } => {
                stack.push(*base);
                stack.push(*without);
            }
            AstType::Arrow { params, ret, .. } => {
                stack.extend(params.iter().map(|p| p.ty));
                stack.push(*ret);
            }
            _ => {}
        }
    }
    false
}

fn facet_is_secret(ast: &AstArena, facet: &TypeFacet, interner: &Interner) -> bool {
    match interner.resolve(facet.facet) {
        Some("secret") => true,
        Some("taint") => facet.args.iter().any(|arg| {
            arg.value.is_some_and(|v| match ast.expr(v) {
                Some(Expr::Atom(s) | Expr::Name(s)) => interner.resolve(*s) == Some("secret"),
                Some(Expr::String(s)) => interner
                    .resolve(*s)
                    .is_some_and(|raw| raw.trim_matches('"') == "secret"),
                _ => false,
            })
        }),
        _ => false,
    }
}

pub(super) fn ast_type_has_atom(
    ast: &AstArena,
    root: AstTypeId,
    interner: &Interner,
    atom_name: &str,
) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        match ast.ty(tid) {
            Some(AstType::Atom(s) | AstType::AtomApply { name: s, .. })
                if interner.resolve(*s) == Some(atom_name) =>
            {
                return true;
            }
            Some(AstType::Or(xs)) => stack.extend(xs.iter().copied()),
            _ => {}
        }
    }
    false
}

pub(super) fn ast_type_is_ptr_or_handle(
    ast: &AstArena,
    tid: AstTypeId,
    interner: &Interner,
    opaque_structs: &FastHashSet<SymId>,
) -> bool {
    let mut stack = vec![tid];
    while let Some(cur) = stack.pop() {
        match ast.ty(cur) {
            Some(AstType::Apply { path, .. })
                if path.last().and_then(|&s| interner.resolve(s)) == Some("Ptr") =>
            {
                return true;
            }
            Some(AstType::Name(path))
                if path.last().is_some_and(|s| {
                    opaque_structs.contains(s) || interner.resolve(*s) == Some("Fd")
                }) =>
            {
                return true;
            }
            Some(AstType::Or(xs)) => stack.extend(xs.iter().copied()),
            _ => {}
        }
    }
    false
}

pub(super) struct AstLayoutCtx<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) target: FfiTargetAbi,
    pub(super) struct_layouts: &'a FastHashMap<SymId, (u64, u64)>,
    pub(super) opaque_structs: &'a FastHashSet<SymId>,
    pub(super) interner: &'a Interner,
    pub(super) allow_lost_atom: bool,
    pub(super) allow_isolate_atoms: bool,
    pub(super) allow_arena_mode: bool,
}

/// Strictly iterative post-order AST surface type C-ABI `(size, align)` evaluator.
pub(super) fn ast_type_c_layout(
    ctx: &AstLayoutCtx<'_>,
    root: AstTypeId,
    context: &str,
    span: Span,
) -> Result<(u64, u64), FfiViolation> {
    let mut memo: FastHashMap<AstTypeId, (u64, u64)> = FastHashMap::default();
    let mut work: Vec<(AstTypeId, bool)> = vec![(root, false)];
    let mut root_res = (0u64, 1u64);

    while let Some((tid, expanded)) = work.pop() {
        if memo.contains_key(&tid) {
            continue;
        }
        let Some(ty) = ctx.ast.ty(tid) else {
            return Err(unrep_ast(span, context, "missing AST type node", None));
        };
        if !expanded {
            work.push((tid, true));
            match ty {
                AstType::Array(elem) => {
                    if extract_fixed_array_len(ctx.ast, tid, ctx.interner).is_some() {
                        work.push((*elem, false));
                    }
                }
                AstType::Or(arms) => {
                    let mut or_stack: Vec<AstTypeId> = arms.iter().rev().copied().collect();
                    while let Some(arm) = or_stack.pop() {
                        match ctx.ast.ty(arm) {
                            Some(AstType::Or(nested)) => {
                                or_stack.extend(nested.iter().rev().copied());
                            }
                            Some(AstType::Atom(_)) => {}
                            _ => work.push((arm, false)),
                        }
                    }
                }
                _ => {}
            }
            continue;
        }
        let res = eval_ast_type_node(ctx, tid, tid == root, ty, &memo, context, span)?;
        if tid == root {
            root_res = res;
        }
        memo.insert(tid, res);
    }

    Ok(root_res)
}

fn extract_fixed_array_len(ast: &AstArena, tid: AstTypeId, interner: &Interner) -> Option<u64> {
    let dims = ast.array_type_dims(tid)?;
    if dims.len() != 1 {
        return None;
    }
    let ext = dims[0].extent?;
    let Some(Expr::Int(sym)) = ast.expr(ext) else {
        return None;
    };
    let len = interner
        .resolve(*sym)?
        .replace('_', "")
        .parse::<u64>()
        .ok()?;
    (len > 0).then_some(len)
}

fn eval_ast_type_node(
    ctx: &AstLayoutCtx<'_>,
    tid: AstTypeId,
    is_root: bool,
    ty: &AstType,
    memo: &FastHashMap<AstTypeId, (u64, u64)>,
    context: &str,
    span: Span,
) -> Result<(u64, u64), FfiViolation> {
    match ty {
        AstType::Name(path) => eval_ast_name_type(ctx, path, context, span),
        AstType::Apply { path, .. } => {
            let head = path
                .last()
                .and_then(|&s| ctx.interner.resolve(s))
                .unwrap_or("");
            match head {
                "Ptr" => Ok((ctx.target.ptr_size(), ctx.target.ptr_align())),
                "Map" | "Set" if ctx.allow_arena_mode => {
                    Ok((ctx.target.ptr_size() * 2, ctx.target.ptr_align()))
                }
                "Map" | "Set" | "Range" => Err(unrep_ast(
                    span,
                    context,
                    &format!("dynamic `{head}(...)` collection cannot cross raw C11 ABI"),
                    None,
                )),
                other => Err(unrep_ast(
                    span,
                    context,
                    &format!("generic type `{other}(...)` is not C ABI representable"),
                    None,
                )),
            }
        }
        AstType::Array(elem) => {
            let Some(len) = extract_fixed_array_len(ctx.ast, tid, ctx.interner) else {
                if ctx.allow_arena_mode {
                    return Ok((ctx.target.ptr_size() * 2, ctx.target.ptr_align()));
                }
                return Err(unrep_ast(
                    span,
                    context,
                    "dynamic `[T]` array requires constant length `[T; N]` for raw C ABI",
                    None,
                ));
            };
            let (e_sz, e_al) = memo[elem];
            let Some(total) = e_sz.checked_mul(len) else {
                return Err(FfiViolation::SizeOverflow {
                    span,
                    detail: format!("fixed array byte size overflow in {context}"),
                });
            };
            Ok((total, e_al))
        }
        AstType::Tuple(xs) if xs.is_empty() => Ok((0, 1)),
        AstType::Tuple(_) | AstType::Record(_) if ctx.allow_arena_mode => {
            Ok((ctx.target.ptr_size() * 2, ctx.target.ptr_align()))
        }
        AstType::Atom(_) => Ok((4, 4)),
        AstType::Or(arms) => eval_ast_or_type(ctx, is_root, arms, memo, context, span),
        AstType::Arrow { .. } => Err(unrep_ast(
            span,
            context,
            "GC/RC closure arrow type cannot cross C FFI directly",
            None,
        )),
        _ => Err(unrep_ast(
            span,
            context,
            "surface type is not C ABI representable",
            None,
        )),
    }
}

fn eval_ast_or_type(
    ctx: &AstLayoutCtx<'_>,
    is_root: bool,
    arms: &[AstTypeId],
    memo: &FastHashMap<AstTypeId, (u64, u64)>,
    context: &str,
    span: Span,
) -> Result<(u64, u64), FfiViolation> {
    let mut atom_names: Vec<&str> = Vec::new();
    let mut non_atoms: Vec<AstTypeId> = Vec::new();
    let mut work: Vec<AstTypeId> = arms.iter().rev().copied().collect();
    while let Some(arm) = work.pop() {
        match ctx.ast.ty(arm) {
            Some(AstType::Or(nested)) => work.extend(nested.iter().rev().copied()),
            Some(AstType::Atom(sym)) => {
                atom_names.push(ctx.interner.resolve(*sym).unwrap_or(""));
            }
            _ => non_atoms.push(arm),
        }
    }
    if non_atoms.is_empty() {
        return Ok((4, 4));
    }
    if non_atoms.len() > 1 {
        return Err(unrep_ast(
            span,
            context,
            "untagged multi-payload union has no unambiguous C ABI layout",
            None,
        ));
    }
    let payload_id = non_atoms[0];
    let allow_lost = ctx.allow_lost_atom && is_root;
    let allow_iso = ctx.allow_isolate_atoms && is_root;
    let remaining_atoms: Vec<&str> = atom_names
        .into_iter()
        .filter(|&a| {
            !(allow_lost && a == "lost")
                && !(allow_iso && matches!(a, "signal" | "exit"))
                && !(ctx.allow_arena_mode && is_root)
        })
        .collect();
    if remaining_atoms.is_empty()
        && let Some(&pair) = memo.get(&payload_id)
    {
        return Ok(pair);
    }
    let is_nullable_ptr = remaining_atoms.len() == 1
        && remaining_atoms[0] == "none"
        && ast_is_ptr_type(ctx.ast, payload_id, ctx.interner);
    if is_nullable_ptr {
        return Ok((ctx.target.ptr_size(), ctx.target.ptr_align()));
    }
    Err(unrep_ast(
        span,
        context,
        "untagged `T | #atom` union has no raw C11 ABI layout; only `Ptr(T) | #none` or `@foreign` return `#lost` is permitted",
        None,
    ))
}

fn ast_is_ptr_type(ast: &AstArena, tid: AstTypeId, interner: &Interner) -> bool {
    matches!(
        ast.ty(tid),
        Some(AstType::Apply { path, .. })
            if path.last().and_then(|&s| interner.resolve(s)) == Some("Ptr")
    )
}

fn eval_ast_name_type(
    ctx: &AstLayoutCtx<'_>,
    path: &[SymId],
    context: &str,
    span: Span,
) -> Result<(u64, u64), FfiViolation> {
    if let Some(&last) = path.last() {
        if ctx.opaque_structs.contains(&last) {
            let sname = ctx.interner.resolve(last).unwrap_or("Handle");
            return Err(FfiViolation::InvalidAttr {
                span,
                detail: format!(
                    "opaque `@foreign struct {sname}` cannot be passed by value in {context}; wrap in `Ptr({sname})`"
                ),
            });
        }
        if let Some(&(sz, al)) = ctx.struct_layouts.get(&last) {
            return Ok((sz, al));
        }
    }
    match path
        .last()
        .and_then(|&s| ctx.interner.resolve(s))
        .unwrap_or("")
    {
        "bool" | "i8" | "u8" => Ok((1, 1)),
        "i16" | "u16" => Ok((2, 2)),
        "i32" | "u32" | "f32" | "Fd" => Ok((4, 4)),
        "i64" | "u64" | "f64" => Ok((8, 8)),
        "isize" | "usize" => Ok((ctx.target.ptr_size(), ctx.target.ptr_align())),
        "int" => Err(unrep_ast(
            span,
            context,
            "unbounded `int` has no fixed C ABI width; use `i32`/`i64`/`u32`/`u64`",
            Some("i64"),
        )),
        "rat" => Err(unrep_ast(
            span,
            context,
            "arbitrary-precision `rat` is not C ABI representable",
            Some("f64"),
        )),
        "Utf8String" | "Bytes" if ctx.allow_arena_mode => {
            Ok((ctx.target.ptr_size() * 2, ctx.target.ptr_align()))
        }
        "Utf8String" | "Bytes" => Err(unrep_ast(
            span,
            context,
            "`Utf8String`/`Bytes` is not a raw C11 scalar; use `Ptr(u8)` with length or `--c-library`",
            None,
        )),
        other => Err(unrep_ast(
            span,
            context,
            &format!("type `{other}` is not a verified C ABI type"),
            None,
        )),
    }
}

fn unrep_ast(span: Span, context: &str, reason: &str, snippet: Option<&str>) -> FfiViolation {
    FfiViolation::UnrepresentableType {
        span,
        context: context.to_owned(),
        reason: reason.to_owned(),
        repair_snippet: snippet.map(ToOwned::to_owned),
        repair_label: snippet.map(|s| format!("replace with `{s}`")),
    }
}
