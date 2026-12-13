//! Variance-aware semantic API/ABI compatibility classifier comparing two
//! extracted [`CompatSurface`] snapshots (`O(n log n)` deterministic).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use super::compat_diff_decls::{diff_interfaces, diff_structs, diff_types, diff_values};
use super::compat_diff_extract::{CompatFunc, CompatSurface};
use super::compat_diff_types::{CompatChange, CompatClass, CompatType, compat_is_subtype};

struct FnDiffCtx<'a> {
    unit: &'a str,
    name: &'a str,
    ofn: &'a CompatFunc,
    nfn: &'a CompatFunc,
    old_layouts: &'a BTreeMap<String, (u64, u64)>,
    new_layouts: &'a BTreeMap<String, (u64, u64)>,
    osig: String,
    nsig: String,
}

impl FnDiffCtx<'_> {
    fn push(
        &self,
        out: &mut Vec<CompatChange>,
        class: CompatClass,
        reason: &'static str,
        detail: String,
    ) {
        out.push(CompatChange {
            unit: self.unit.to_owned(),
            name: self.name.to_owned(),
            kind: self.ofn.kind,
            class,
            reason,
            detail,
            old_sig: self.osig.clone(),
            new_sig: self.nsig.clone(),
        });
    }
}

pub(super) fn diff_surfaces(
    unit: &str,
    old: &CompatSurface,
    new: &CompatSurface,
    out: &mut Vec<CompatChange>,
) {
    diff_funcs(unit, old, new, out);
    diff_structs(unit, old, new, out);
    diff_types(unit, old, new, out);
    diff_interfaces(unit, old, new, out);
    diff_values(unit, old, new, out);
}

fn format_func_sig(f: &CompatFunc) -> String {
    let ps: Vec<String> = f
        .params
        .iter()
        .map(|p| {
            let def = if p.has_default { " = ..." } else { "" };
            format!("{}: {}{def}", p.name, p.ty.display_str())
        })
        .collect();
    format!("({}) -> {}", ps.join(", "), f.ret.display_str())
}

fn diff_funcs(unit: &str, old: &CompatSurface, new: &CompatSurface, out: &mut Vec<CompatChange>) {
    for (name, ofn) in &old.funcs {
        let Some(nfn) = new.funcs.get(name) else {
            out.push(CompatChange {
                unit: unit.to_owned(),
                name: name.clone(),
                kind: ofn.kind,
                class: CompatClass::Breaking,
                reason: "export-removed",
                detail: format!("exported {} `{name}` was removed or renamed", ofn.kind),
                old_sig: format_func_sig(ofn),
                new_sig: String::new(),
            });
            continue;
        };
        let ctx = FnDiffCtx {
            unit,
            name,
            ofn,
            nfn,
            old_layouts: &old.struct_layouts,
            new_layouts: &new.struct_layouts,
            osig: format_func_sig(ofn),
            nsig: format_func_sig(nfn),
        };
        diff_single_func(&ctx, out);
    }
    for (name, nfn) in &new.funcs {
        if !old.funcs.contains_key(name) {
            out.push(CompatChange {
                unit: unit.to_owned(),
                name: name.clone(),
                kind: nfn.kind,
                class: CompatClass::Compatible,
                reason: "export-added",
                detail: format!("new exported {} `{name}` added", nfn.kind),
                old_sig: String::new(),
                new_sig: format_func_sig(nfn),
            });
        }
    }
}

fn diff_single_func(ctx: &FnDiffCtx<'_>, out: &mut Vec<CompatChange>) {
    if ctx.ofn.is_foreign != ctx.nfn.is_foreign
        || ctx.ofn.foreign_target != ctx.nfn.foreign_target
        || ctx.ofn.c_export != ctx.nfn.c_export
    {
        ctx.push(
            out,
            CompatClass::Breaking,
            "abi-layout-drift",
            format!("FFI/C-export symbol binding changed on `{}`", ctx.name),
        );
    }
    diff_func_params(ctx, out);
    diff_func_return(ctx, out);
    diff_func_ports(ctx, out);
}

fn diff_func_params(ctx: &FnDiffCtx<'_>, out: &mut Vec<CompatChange>) {
    let (op_len, np_len) = (ctx.ofn.params.len(), ctx.nfn.params.len());
    let is_c_abi = ctx.ofn.is_foreign || ctx.ofn.c_export.is_some();
    if np_len < op_len {
        ctx.push(
            out,
            CompatClass::Breaking,
            "param-arity-changed",
            format!("parameter count shrank from {op_len} to {np_len}"),
        );
    } else if np_len > op_len {
        let all_opt = ctx.nfn.params[op_len..].iter().all(|p| p.has_default);
        let (class, reason) = if all_opt && !is_c_abi {
            (CompatClass::Compatible, "optional-param-added")
        } else {
            (CompatClass::Breaking, "param-arity-changed")
        };
        ctx.push(
            out,
            class,
            reason,
            format!("parameter count grew from {op_len} to {np_len} (all_optional={all_opt})"),
        );
    }
    for (op, np) in ctx.ofn.params.iter().zip(ctx.nfn.params.iter()) {
        if op.has_default && !np.has_default {
            ctx.push(
                out,
                CompatClass::Breaking,
                "param-default-removed",
                format!("default value removed from parameter `{}`", op.name),
            );
        }
        if op.ty == np.ty {
            continue;
        }
        if is_c_abi && op.ty.c_abi_layout(ctx.old_layouts) != np.ty.c_abi_layout(ctx.new_layouts) {
            ctx.push(
                out,
                CompatClass::Breaking,
                "abi-layout-drift",
                format!(
                    "C ABI layout drifted on parameter `{}`: `{}` -> `{}`",
                    op.name,
                    op.ty.display_str(),
                    np.ty.display_str()
                ),
            );
            continue;
        }
        let (class, reason, verb) = if compat_is_subtype(&op.ty, &np.ty) {
            (CompatClass::Compatible, "param-domain-widened", "widened")
        } else {
            (
                CompatClass::Breaking,
                "param-domain-narrowed",
                "narrowed/incompatible",
            )
        };
        ctx.push(
            out,
            class,
            reason,
            format!(
                "parameter `{}` domain {verb}: `{}` -> `{}`",
                op.name,
                op.ty.display_str(),
                np.ty.display_str()
            ),
        );
    }
}

fn diff_func_return(ctx: &FnDiffCtx<'_>, out: &mut Vec<CompatChange>) {
    if ctx.ofn.ret == ctx.nfn.ret {
        return;
    }
    let is_c_abi = ctx.ofn.is_foreign || ctx.ofn.c_export.is_some();
    if is_c_abi
        && ctx.ofn.ret.c_abi_layout(ctx.old_layouts) != ctx.nfn.ret.c_abi_layout(ctx.new_layouts)
    {
        ctx.push(
            out,
            CompatClass::Breaking,
            "abi-layout-drift",
            format!(
                "C ABI return layout drifted: `{}` -> `{}`",
                ctx.ofn.ret.display_str(),
                ctx.nfn.ret.display_str()
            ),
        );
        return;
    }
    let (ov, oa) = ctx.ofn.ret.split_union();
    let (nv, na) = ctx.nfn.ret.split_union();
    let added: Vec<&String> = na.difference(&oa).collect();
    let removed: Vec<&String> = oa.difference(&na).collect();
    if !added.is_empty() {
        ctx.push(
            out,
            CompatClass::Breaking,
            "failure-atom-added",
            format!("new failure atom(s) added: {added:?}"),
        );
    } else if !removed.is_empty() {
        ctx.push(
            out,
            CompatClass::Compatible,
            "failure-atom-removed",
            format!("failure atom(s) removed: {removed:?}"),
        );
    }
    let old_val = CompatType::Union {
        values: ov,
        atoms: BTreeSet::new(),
    };
    let new_val = CompatType::Union {
        values: nv,
        atoms: BTreeSet::new(),
    };
    if old_val != new_val {
        let (class, reason, verb) = if compat_is_subtype(&new_val, &old_val) {
            (
                CompatClass::Compatible,
                "return-domain-narrowed",
                "narrowed",
            )
        } else {
            (
                CompatClass::Breaking,
                "return-domain-widened",
                "widened/incompatible",
            )
        };
        ctx.push(
            out,
            class,
            reason,
            format!(
                "return domain {verb}: `{}` -> `{}`",
                old_val.display_str(),
                new_val.display_str()
            ),
        );
    }
}

fn diff_func_ports(ctx: &FnDiffCtx<'_>, out: &mut Vec<CompatChange>) {
    let added: Vec<&String> = ctx.nfn.ports.difference(&ctx.ofn.ports).collect();
    let removed: Vec<&String> = ctx.ofn.ports.difference(&ctx.nfn.ports).collect();
    if !added.is_empty() {
        ctx.push(
            out,
            CompatClass::Breaking,
            "port-capability-added",
            format!("new required port capability(s): {added:?}"),
        );
    }
    if !removed.is_empty() {
        ctx.push(
            out,
            CompatClass::Compatible,
            "port-capability-removed",
            format!("removed required port capability(s): {removed:?}"),
        );
    }
}
