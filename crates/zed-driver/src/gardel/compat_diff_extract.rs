//! Surface extraction (`CompatSurface`), C-ABI struct layout solver, and
//! iterative port-capability scanner for `zedc diff --compat`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, Decl, DeclId, Expr, ExprId, InterfaceMember, Param, Stmt,
    StructField, Type as AstType, TypeId,
};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

use super::compat_diff::port_name_from_field;
use super::compat_diff_types::{CompatType, lower_ast_compat_type};
use crate::DriverError;
use crate::agent_ast_walk::{WalkItem, push_expr_children, push_stmt_children};

#[derive(Clone, Debug)]
pub(super) struct CompatParam {
    pub(super) name: String,
    pub(super) ty: CompatType,
    pub(super) has_default: bool,
}

#[derive(Clone, Debug)]
pub(super) struct CompatFunc {
    pub(super) kind: &'static str,
    pub(super) params: Vec<CompatParam>,
    pub(super) ret: CompatType,
    pub(super) ports: BTreeSet<String>,
    pub(super) is_foreign: bool,
    pub(super) foreign_target: Option<(String, String)>,
    pub(super) c_export: Option<String>,
}

#[derive(Clone, Debug)]
pub(super) struct CompatField {
    pub(super) name: String,
    pub(super) ty: CompatType,
    pub(super) has_default: bool,
}

#[derive(Clone, Debug)]
pub(super) struct CompatStruct {
    pub(super) is_foreign: bool,
    pub(super) packed: Option<u32>,
    pub(super) align: Option<u32>,
    pub(super) fields: Vec<CompatField>,
    pub(super) layout: Option<(u64, u64)>,
}

#[derive(Clone, Debug, Default)]
pub(super) struct CompatSurface {
    pub(super) funcs: BTreeMap<String, CompatFunc>,
    pub(super) structs: BTreeMap<String, CompatStruct>,
    pub(super) types: BTreeMap<String, CompatType>,
    pub(super) interfaces: BTreeMap<String, BTreeMap<String, String>>,
    pub(super) values: BTreeMap<String, CompatType>,
    pub(super) struct_layouts: BTreeMap<String, (u64, u64)>,
}

pub(super) fn extract_compat_surface(
    label: &str,
    source: &str,
    mode: SyntaxMode,
) -> Result<CompatSurface, DriverError> {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), source, &mut interner, mode);
    if !parsed.errors.is_empty() {
        return Err(DriverError::CompileFailed {
            error_count: parsed.errors.len(),
            rendered: format!(
                "failed to parse `{label}` for --compat diff ({} error(s))",
                parsed.errors.len()
            ),
        });
    }
    let mut surf = CompatSurface::default();
    let ast = &parsed.arena;
    for &raw_id in &parsed.top_decls {
        let (annots, inner_id) = unwrap_annots(ast, raw_id);
        extract_decl(ast, inner_id, &annots, &interner, &mut surf);
    }
    compute_struct_layouts(&mut surf);
    Ok(surf)
}

fn unwrap_annots(ast: &AstArena, mut id: DeclId) -> (Vec<Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(id) {
        annots.extend(a.iter().cloned());
        id = *decl;
    }
    (annots, id)
}

fn extract_decl(
    ast: &AstArena,
    id: DeclId,
    annots: &[Annot],
    interner: &Interner,
    surf: &mut CompatSurface,
) {
    match ast.decl(id) {
        Some(Decl::Function {
            name,
            params,
            ret_ty,
            body,
            local: false,
            ..
        }) => {
            let fn_name = interner.resolve_or_empty(*name).to_owned();
            let func = build_compat_func(ast, "fn", params, *ret_ty, *body, annots, interner);
            surf.funcs.insert(fn_name, func);
        }
        Some(Decl::Method {
            receiver,
            name,
            params,
            ret_ty,
            body,
            local: false,
            ..
        }) => {
            let fn_name = format!(
                "{}.{}",
                interner.resolve_or_empty(*receiver),
                interner.resolve_or_empty(*name)
            );
            let func = build_compat_func(ast, "method", params, *ret_ty, *body, annots, interner);
            surf.funcs.insert(fn_name, func);
        }
        Some(Decl::Signature {
            name,
            ty,
            local: false,
        }) => extract_sig_decl(ast, *name, *ty, annots, interner, surf),
        Some(Decl::Struct {
            name,
            fields,
            local: false,
            ..
        }) => extract_struct(ast, *name, fields, annots, interner, surf),
        Some(Decl::TypeAlias {
            name,
            ty,
            local: false,
            ..
        }) => {
            surf.types.insert(
                interner.resolve_or_empty(*name).to_owned(),
                lower_ast_compat_type(ast, *ty, interner),
            );
        }
        Some(Decl::Interface {
            name,
            members,
            local: false,
            ..
        }) => extract_interface(ast, *name, members, interner, surf),
        Some(Decl::Bind {
            targets,
            ty,
            local: false,
            ..
        }) => extract_bind_decl(ast, targets, *ty, interner, surf),
        _ => {}
    }
}

fn extract_bind_decl(
    ast: &AstArena,
    targets: &[BindTarget],
    ty: Option<TypeId>,
    interner: &Interner,
    surf: &mut CompatSurface,
) {
    let cty = ty.map_or_else(
        || CompatType::Named("_".to_owned()),
        |t| lower_ast_compat_type(ast, t, interner),
    );
    for t in targets {
        if let BindTarget::Name(sym) = t {
            surf.values
                .insert(interner.resolve_or_empty(*sym).to_owned(), cty.clone());
        }
    }
}

fn extract_sig_decl(
    ast: &AstArena,
    name: zed_intern::SymId,
    ty: TypeId,
    annots: &[Annot],
    interner: &Interner,
    surf: &mut CompatSurface,
) {
    let Some(AstType::Arrow { params, ret, .. }) = ast.ty(ty) else {
        return;
    };
    let fn_name = interner.resolve_or_empty(name).to_owned();
    let cp: Vec<CompatParam> = params
        .iter()
        .enumerate()
        .map(|(i, p)| CompatParam {
            name: p.name.map_or_else(
                || format!("arg{i}"),
                |s| interner.resolve_or_empty(s).to_owned(),
            ),
            ty: lower_ast_compat_type(ast, p.ty, interner),
            has_default: false,
        })
        .collect();
    let foreign_target = extract_foreign_target(ast, annots, interner);
    let is_foreign = foreign_target.is_some();
    let mut ports = collect_annot_ports(ast, annots, interner);
    if is_foreign {
        ports.insert("Foreign".to_owned());
    }
    surf.funcs.insert(
        fn_name,
        CompatFunc {
            kind: if is_foreign { "foreign" } else { "fn" },
            params: cp,
            ret: lower_ast_compat_type(ast, *ret, interner),
            ports,
            is_foreign,
            foreign_target,
            c_export: None,
        },
    );
}

fn extract_interface(
    ast: &AstArena,
    name: zed_intern::SymId,
    members: &[InterfaceMember],
    interner: &Interner,
    surf: &mut CompatSurface,
) {
    let mut map = BTreeMap::new();
    for mem in members {
        match mem {
            InterfaceMember::Field { name, ty, .. } => {
                map.insert(
                    interner.resolve_or_empty(*name).to_owned(),
                    lower_ast_compat_type(ast, *ty, interner).display_str(),
                );
            }
            InterfaceMember::Law { name, .. } => {
                map.insert(
                    format!("law:{}", interner.resolve_or_empty(*name)),
                    "law".to_owned(),
                );
            }
            InterfaceMember::Import { .. } => {}
        }
    }
    surf.interfaces
        .insert(interner.resolve_or_empty(name).to_owned(), map);
}

fn build_compat_func(
    ast: &AstArena,
    kind: &'static str,
    params: &[Param],
    ret_ty: Option<TypeId>,
    body: ExprId,
    annots: &[Annot],
    interner: &Interner,
) -> CompatFunc {
    let cp: Vec<CompatParam> = params
        .iter()
        .map(|p| CompatParam {
            name: interner.resolve_or_empty(p.name).to_owned(),
            ty: p.ty.map_or_else(
                || CompatType::Named("Any".to_owned()),
                |t| lower_ast_compat_type(ast, t, interner),
            ),
            has_default: p.default.is_some(),
        })
        .collect();
    let ret = ret_ty.map_or(CompatType::Unit, |t| {
        lower_ast_compat_type(ast, t, interner)
    });
    let mut ports = collect_annot_ports(ast, annots, interner);
    for p in &cp {
        if matches!(&p.ty, CompatType::Named(n) if n == "MainArgs") {
            ports.insert("MainArgs".to_owned());
        }
    }
    collect_body_ports(ast, body, interner, &mut ports);
    let c_export = extract_c_export_name(ast, annots, interner);
    CompatFunc {
        kind,
        params: cp,
        ret,
        ports,
        is_foreign: false,
        foreign_target: None,
        c_export,
    }
}

fn extract_struct(
    ast: &AstArena,
    name: zed_intern::SymId,
    fields: &[StructField],
    annots: &[Annot],
    interner: &Interner,
    surf: &mut CompatSurface,
) {
    let is_foreign = annots
        .iter()
        .any(|a| interner.resolve(a.name) == Some("foreign"));
    let packed = extract_u32_annot(ast, annots, interner, "packed");
    let align = extract_u32_annot(ast, annots, interner, "align");
    let mut cfs = Vec::new();
    for f in fields {
        if let StructField::Typed {
            name: fname,
            ty,
            default,
            local: false,
            ..
        } = f
        {
            cfs.push(CompatField {
                name: interner.resolve_or_empty(*fname).to_owned(),
                ty: lower_ast_compat_type(ast, *ty, interner),
                has_default: default.is_some(),
            });
        }
    }
    surf.structs.insert(
        interner.resolve_or_empty(name).to_owned(),
        CompatStruct {
            is_foreign,
            packed,
            align,
            fields: cfs,
            layout: None,
        },
    );
}

fn compute_struct_layouts(surf: &mut CompatSurface) {
    let max_passes = surf.structs.len().max(1);
    for _ in 0..max_passes {
        let mut progress = false;
        for (name, st) in &mut surf.structs {
            if st.layout.is_some() {
                continue;
            }
            if let Some(pair) = compute_one_struct_layout(st, &surf.struct_layouts) {
                surf.struct_layouts.insert(name.clone(), pair);
                st.layout = Some(pair);
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }
}

fn compute_one_struct_layout(
    st: &CompatStruct,
    known: &BTreeMap<String, (u64, u64)>,
) -> Option<(u64, u64)> {
    let mut offset = 0u64;
    let mut max_align = u64::from(st.align.unwrap_or(1).max(1));
    let pack = st.packed.map(u64::from);
    for f in &st.fields {
        let (fsz, fal) = f.ty.c_abi_layout(known)?;
        let eff = pack.map_or(fal, |p| fal.min(p)).max(1);
        offset = offset.checked_next_multiple_of(eff)?.checked_add(fsz)?;
        max_align = max_align.max(eff);
    }
    Some((offset.checked_next_multiple_of(max_align)?, max_align))
}

fn extract_foreign_target(
    ast: &AstArena,
    annots: &[Annot],
    interner: &Interner,
) -> Option<(String, String)> {
    let a = annots
        .iter()
        .find(|a| interner.resolve(a.name) == Some("foreign"))?;
    Some((
        annot_str_arg(ast, a, 0, interner)?,
        annot_str_arg(ast, a, 1, interner)?,
    ))
}

fn extract_c_export_name(ast: &AstArena, annots: &[Annot], interner: &Interner) -> Option<String> {
    let a = annots
        .iter()
        .find(|a| interner.resolve(a.name) == Some("export"))?;
    if annot_str_arg(ast, a, 0, interner).as_deref() != Some("c") {
        return None;
    }
    let sym = a
        .args
        .iter()
        .find(|arg| arg.label.and_then(|s| interner.resolve(s)) == Some("name"))
        .and_then(|arg| arg.value)
        .and_then(|e| match ast.expr(e) {
            Some(Expr::String(sym)) => Some(interner.resolve(*sym)?.trim_matches('"').to_owned()),
            _ => None,
        });
    Some(sym.unwrap_or_default())
}

fn annot_str_arg(ast: &AstArena, annot: &Annot, idx: usize, interner: &Interner) -> Option<String> {
    let Expr::String(sym) = ast.expr(annot.args.get(idx)?.value?)? else {
        return None;
    };
    Some(interner.resolve(*sym)?.trim_matches('"').to_owned())
}

fn extract_u32_annot(
    ast: &AstArena,
    annots: &[Annot],
    interner: &Interner,
    want: &str,
) -> Option<u32> {
    let a = annots
        .iter()
        .find(|a| interner.resolve(a.name) == Some(want))?;
    let Expr::Int(sym) = ast.expr(a.args.first()?.value?)? else {
        return None;
    };
    interner.resolve(*sym)?.replace('_', "").parse::<u32>().ok()
}

fn collect_annot_ports(ast: &AstArena, annots: &[Annot], interner: &Interner) -> BTreeSet<String> {
    let mut ports = BTreeSet::new();
    for a in annots
        .iter()
        .filter(|a| matches!(interner.resolve(a.name), Some("requires" | "ports" | "cap")))
    {
        for eid in a.args.iter().filter_map(|arg| arg.value) {
            match ast.expr(eid) {
                Some(Expr::Name(s) | Expr::Atom(s)) => {
                    ports.insert(interner.resolve_or_empty(*s).to_owned());
                }
                Some(Expr::String(s)) => {
                    ports.insert(interner.resolve_or_empty(*s).trim_matches('"').to_owned());
                }
                _ => {}
            }
        }
    }
    ports
}

fn record_port_sym(sym: zed_intern::SymId, interner: &Interner, ports: &mut BTreeSet<String>) {
    if let Some(p) = port_name_from_field(interner.resolve_or_empty(sym)) {
        ports.insert(p.to_owned());
    }
}

fn collect_body_ports(
    ast: &AstArena,
    root: ExprId,
    interner: &Interner,
    ports: &mut BTreeSet<String>,
) {
    let mut stack = vec![WalkItem::Expr(root)];
    while let Some(item) = stack.pop() {
        match item {
            WalkItem::Expr(eid) => {
                if let Some(Expr::Field { field: s, .. } | Expr::Name(s)) = ast.expr(eid) {
                    record_port_sym(*s, interner, ports);
                }
                push_expr_children(ast, eid, &mut stack);
            }
            WalkItem::Stmt(sid) => {
                if let Some(Stmt::Push { target, .. }) = ast.stmt(sid) {
                    if let Some(ps) = target.port {
                        record_port_sym(ps, interner, ports);
                    }
                    for &seg in &target.path {
                        record_port_sym(seg, interner, ports);
                    }
                }
                push_stmt_children(ast, sid, &mut stack);
            }
            WalkItem::Decl(_) => {}
        }
    }
}
