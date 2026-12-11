//! AST surface-type and struct-layout lowering helpers for [`super::c_spec`]
//! (`R7-03a/c-layout`, `R7-03a/dag-export`).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use anyhow::{Result, bail};
use zed_codegen::c_abi::{CFieldDef, CPrim, CType, CTypeArena, CTypeId, LayoutAttr};
use zed_hash::{FastHashSet, FxHashMap};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Decl, DeclId, Expr, StructField, Type as AstType, TypeId as AstTypeId,
};

pub(super) struct LowerSpecCtx<'a> {
    pub(super) arena: &'a mut CTypeArena,
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) prefix: &'a str,
    pub(super) structs: FxHashMap<String, CTypeId>,
    pub(super) str_struct_tid: Option<CTypeId>,
}

impl LowerSpecCtx<'_> {
    pub(super) fn ensure_str_struct(&mut self) -> CTypeId {
        if let Some(tid) = self.str_struct_tid {
            return tid;
        }
        let len_ty = self.arena.prim(CPrim::SizeT);
        let u8_ty = self.arena.prim(CPrim::U8);
        let ptr_ty = self.arena.ptr(u8_ty, true, true);
        let tid = self.arena.c_struct(
            format!("{}_str", self.prefix),
            vec![CFieldDef::new("len", len_ty), CFieldDef::new("ptr", ptr_ty)],
            LayoutAttr::default(),
        );
        self.str_struct_tid = Some(tid);
        tid
    }
}

pub(super) fn unwrap_decl_annots(ast: &AstArena, mut id: DeclId) -> (Vec<Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(id) {
        annots.extend(a.iter().cloned());
        id = *decl;
    }
    (annots, id)
}

struct RawStruct<'a> {
    name: String,
    fields: &'a [StructField],
    annots: Vec<Annot>,
    erased: FastHashSet<SymId>,
}

pub(super) fn lower_all_structs_topo(
    ctx: &mut LowerSpecCtx<'_>,
    top_decls: &[DeclId],
) -> Result<Vec<CTypeId>> {
    let mut raw_structs: Vec<RawStruct<'_>> = Vec::new();
    let mut exported_types = Vec::new();
    for &raw in top_decls {
        let (annots, id) = unwrap_decl_annots(ctx.ast, raw);
        let Some(Decl::Struct {
            name,
            fields,
            local: false,
            ..
        }) = ctx.ast.decl(id)
        else {
            continue;
        };
        let sname = ctx.interner.resolve_or_empty(*name).to_owned();
        if fields.is_empty() {
            let tid = ctx.arena.opaque(sname.clone());
            ctx.structs.insert(sname, tid);
            continue;
        }
        let erased = collect_erased_syms(ctx.ast, &annots, ctx.interner);
        raw_structs.push(RawStruct {
            name: sname,
            fields,
            annots,
            erased,
        });
    }
    let ordered = topo_order_structs(ctx.ast, ctx.interner, &raw_structs)?;
    for idx in ordered {
        let rs = &raw_structs[idx];
        let attr = parse_layout_attr(ctx.ast, &rs.annots, ctx.interner)?;
        let mut c_fields = Vec::new();
        for f in rs.fields {
            if let StructField::Typed { name, ty, .. } = f {
                if rs.erased.contains(name) {
                    continue;
                }
                let fname = ctx.interner.resolve_or_empty(*name).to_owned();
                let fty = lower_surface_to_c_checked(ctx, *ty, false)?;
                let mut fdef = CFieldDef::new(fname, fty);
                apply_field_facets(ctx.ast, *ty, ctx.interner, &mut fdef)?;
                c_fields.push(fdef);
            }
        }
        let tid = ctx.arena.c_struct(rs.name.clone(), c_fields, attr);
        ctx.structs.insert(rs.name.clone(), tid);
        exported_types.push(tid);
    }
    Ok(exported_types)
}

fn topo_order_structs(
    ast: &AstArena,
    interner: &Interner,
    raw_structs: &[RawStruct<'_>],
) -> Result<Vec<usize>> {
    let idx_of: FxHashMap<&str, usize> = raw_structs
        .iter()
        .enumerate()
        .map(|(i, s)| (s.name.as_str(), i))
        .collect();
    let mut in_deg = vec![0usize; raw_structs.len()];
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); raw_structs.len()];
    for (idx, rs) in raw_structs.iter().enumerate() {
        let mut deps = FastHashSet::default();
        for f in rs.fields {
            if let StructField::Typed { name, ty, .. } = f
                && !rs.erased.contains(name)
            {
                collect_value_struct_deps(ast, *ty, interner, &idx_of, &mut deps);
            }
        }
        in_deg[idx] = deps.len();
        for d in deps {
            dependents[d].push(idx);
        }
    }
    let mut ready: VecDeque<usize> = in_deg
        .iter()
        .enumerate()
        .filter(|&(_, &d)| d == 0)
        .map(|(i, _)| i)
        .collect();
    let mut ordered = Vec::with_capacity(raw_structs.len());
    while let Some(idx) = ready.pop_front() {
        ordered.push(idx);
        for &next in &dependents[idx] {
            in_deg[next] -= 1;
            if in_deg[next] == 0 {
                ready.push_back(next);
            }
        }
    }
    if ordered.len() != raw_structs.len() {
        bail!("cyclic value-embedded struct layout cannot be lowered to C ABI");
    }
    Ok(ordered)
}

fn collect_value_struct_deps(
    ast: &AstArena,
    root: AstTypeId,
    interner: &Interner,
    idx_of: &FxHashMap<&str, usize>,
    deps: &mut FastHashSet<usize>,
) {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        match ast.ty(tid) {
            Some(AstType::Name(path)) => {
                if let Some(n) = path.last().and_then(|&s| interner.resolve(s))
                    && let Some(&i) = idx_of.get(n)
                {
                    deps.insert(i);
                }
            }
            Some(AstType::Array(elem)) => stack.push(*elem),
            _ => {}
        }
    }
}

fn collect_erased_syms(
    ast: &AstArena,
    annots: &[Annot],
    interner: &Interner,
) -> FastHashSet<SymId> {
    let mut out = FastHashSet::default();
    for a in annots {
        if interner.resolve(a.name) == Some("erased") {
            for arg in &a.args {
                if let Some(eid) = arg.value
                    && let Some(Expr::Name(sym)) = ast.expr(eid)
                {
                    out.insert(*sym);
                }
            }
        }
    }
    out
}

fn parse_layout_attr(ast: &AstArena, annots: &[Annot], interner: &Interner) -> Result<LayoutAttr> {
    let mut attr = LayoutAttr::default();
    for a in annots {
        match interner.resolve(a.name).unwrap_or("") {
            "packed" => attr.pack = Some(parse_u32_annot(ast, a, interner, "packed")?),
            "align" => attr.min_align = Some(parse_u32_annot(ast, a, interner, "align")?),
            _ => {}
        }
    }
    Ok(attr)
}

fn parse_u32_annot(ast: &AstArena, annot: &Annot, interner: &Interner, kind: &str) -> Result<u32> {
    if let Some(eid) = annot.args.first().and_then(|a| a.value)
        && let Some(Expr::Int(sym)) = ast.expr(eid)
        && let Some(txt) = interner.resolve(*sym)
        && let Ok(val) = txt.replace('_', "").parse::<u32>()
        && val > 0
        && val.is_power_of_two()
    {
        return Ok(val);
    }
    bail!("`@{kind}(n)` requires a positive power-of-two integer literal")
}

fn apply_field_facets(
    ast: &AstArena,
    ty: AstTypeId,
    interner: &Interner,
    fdef: &mut CFieldDef,
) -> Result<()> {
    let Some(facets) = ast.type_facets(ty) else {
        return Ok(());
    };
    for f in facets {
        let name = interner.resolve(f.facet).unwrap_or("");
        let val = f
            .args
            .first()
            .and_then(|a| a.value)
            .and_then(|eid| match ast.expr(eid) {
                Some(Expr::Int(sym)) => {
                    interner.resolve(*sym)?.replace('_', "").parse::<u64>().ok()
                }
                _ => None,
            });
        match name {
            "at" => {
                let Some(off) = val else {
                    bail!("`with at(...)` requires a non-negative integer offset");
                };
                *fdef = fdef.clone().with_offset(off);
            }
            "align" => {
                let Some(al) = val.and_then(|v| u32::try_from(v).ok()) else {
                    bail!("`with align(...)` requires a positive power-of-two alignment");
                };
                *fdef = fdef.clone().with_align(al);
            }
            "bits" => {
                let Some(bits) = val.and_then(|v| u8::try_from(v).ok()) else {
                    bail!("`with bits(...)` requires an integer bit width");
                };
                *fdef = fdef.clone().with_bits(bits);
            }
            _ => {}
        }
    }
    Ok(())
}

enum CWrap {
    Ptr,
    Array(u64),
    NullablePtr,
}

pub(super) fn lower_surface_to_c_checked(
    ctx: &mut LowerSpecCtx<'_>,
    root: AstTypeId,
    allow_arena: bool,
) -> Result<CTypeId> {
    let mut wrappers = Vec::new();
    let mut cur = root;
    let mut arena_ok = allow_arena;
    let mut cty = loop {
        match ctx.ast.ty(cur) {
            Some(AstType::Name(path)) => {
                let name = path
                    .last()
                    .map_or("", |s| ctx.interner.resolve_or_empty(*s));
                break lower_named_c_type(ctx, name, arena_ok)?;
            }
            Some(AstType::Apply { path, args }) => {
                let head = path
                    .last()
                    .and_then(|&s| ctx.interner.resolve(s))
                    .unwrap_or("");
                if head == "Ptr"
                    && let [a0] = args.as_slice()
                {
                    wrappers.push(CWrap::Ptr);
                    cur = a0.ty;
                    arena_ok = false;
                    continue;
                }
                bail!("generic type `{head}(...)` is not a valid C ABI type");
            }
            Some(AstType::Array(elem)) => {
                let Some(len) = extract_fixed_array_len(ctx.ast, cur, ctx.interner) else {
                    bail!("dynamic `[T]` array requires constant length `[T; N]` for raw C ABI");
                };
                wrappers.push(CWrap::Array(len));
                cur = *elem;
                arena_ok = false;
            }
            Some(AstType::Tuple(items)) if items.is_empty() => break ctx.arena.prim(CPrim::Void),
            Some(AstType::Or(arms)) => match peel_or_to_c(ctx, arms)? {
                Some(inner) => {
                    wrappers.push(CWrap::NullablePtr);
                    cur = inner;
                    arena_ok = false;
                }
                None => break ctx.arena.prim(CPrim::I32),
            },
            _ => bail!("surface type is not C ABI representable"),
        }
    };
    while let Some(w) = wrappers.pop() {
        cty = match w {
            CWrap::Ptr => ctx.arena.ptr(cty, false, false),
            CWrap::Array(len) => ctx.arena.array(cty, len),
            CWrap::NullablePtr => {
                if let Some(&CType::Pointer {
                    pointee, is_const, ..
                }) = ctx.arena.get(cty)
                {
                    ctx.arena.ptr(pointee, is_const, true)
                } else {
                    bail!("untagged union has no unambiguous raw C11 ABI layout");
                }
            }
        };
    }
    Ok(cty)
}

fn lower_named_c_type(
    ctx: &mut LowerSpecCtx<'_>,
    name: &str,
    allow_arena: bool,
) -> Result<CTypeId> {
    if let Some(&sid) = ctx.structs.get(name) {
        return Ok(sid);
    }
    Ok(match name {
        "bool" => ctx.arena.prim(CPrim::Bool),
        "i8" => ctx.arena.prim(CPrim::I8),
        "u8" => ctx.arena.prim(CPrim::U8),
        "i16" => ctx.arena.prim(CPrim::I16),
        "u16" => ctx.arena.prim(CPrim::U16),
        "i32" | "Fd" => ctx.arena.prim(CPrim::I32),
        "u32" => ctx.arena.prim(CPrim::U32),
        "i64" => ctx.arena.prim(CPrim::I64),
        "u64" => ctx.arena.prim(CPrim::U64),
        "isize" => ctx.arena.prim(CPrim::SSizeT),
        "usize" => ctx.arena.prim(CPrim::SizeT),
        "f32" => ctx.arena.prim(CPrim::F32),
        "f64" => ctx.arena.prim(CPrim::F64),
        "Unit" => ctx.arena.prim(CPrim::Void),
        "Utf8String" if allow_arena => ctx.ensure_str_struct(),
        "int" => bail!("unbounded `int` has no fixed C ABI width; use `i32`/`i64`/`u32`/`u64`"),
        other => bail!("type `{other}` is not a valid C ABI type"),
    })
}

fn peel_or_to_c(ctx: &LowerSpecCtx<'_>, arms: &[AstTypeId]) -> Result<Option<AstTypeId>> {
    let mut non_atoms = Vec::new();
    let mut atoms = Vec::new();
    let mut stack: Vec<AstTypeId> = arms.iter().rev().copied().collect();
    while let Some(a) = stack.pop() {
        match ctx.ast.ty(a) {
            Some(AstType::Or(nested)) => stack.extend(nested.iter().rev().copied()),
            Some(AstType::Atom(sym)) => atoms.push(ctx.interner.resolve_or_empty(*sym)),
            _ => non_atoms.push(a),
        }
    }
    if non_atoms.is_empty() {
        return Ok(None);
    }
    if non_atoms.len() == 1 && atoms.as_slice() == ["none"] {
        return Ok(Some(non_atoms[0]));
    }
    bail!("untagged union has no unambiguous raw C11 ABI layout")
}

pub(super) fn extract_fixed_array_len(
    ast: &AstArena,
    tid: AstTypeId,
    interner: &Interner,
) -> Option<u64> {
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

pub(super) fn extract_str_arg(
    ast: &AstArena,
    args: &[CallArg],
    idx: usize,
    interner: &Interner,
) -> Option<String> {
    let val = args.get(idx)?.value?;
    let Some(Expr::String(sym)) = ast.expr(val) else {
        return None;
    };
    Some(interner.resolve(*sym)?.trim_matches('"').to_owned())
}

pub(super) fn extract_str_named(
    ast: &AstArena,
    args: &[CallArg],
    key: &str,
    interner: &Interner,
) -> Option<String> {
    for arg in args {
        if arg.label.and_then(|s| interner.resolve(s)) == Some(key)
            && let Some(eid) = arg.value
            && let Some(Expr::String(sym)) = ast.expr(eid)
        {
            return Some(interner.resolve(*sym)?.trim_matches('"').to_owned());
        }
    }
    None
}

pub(super) fn extract_bool_named(
    ast: &AstArena,
    args: &[CallArg],
    key: &str,
    interner: &Interner,
) -> Option<bool> {
    for arg in args {
        if arg.label.and_then(|s| interner.resolve(s)) == Some(key)
            && let Some(eid) = arg.value
            && let Some(Expr::Bool(b)) = ast.expr(eid)
        {
            return Some(*b);
        }
    }
    None
}

#[cfg(test)]
#[path = "c_spec_types_tests.rs"]
mod tests;
