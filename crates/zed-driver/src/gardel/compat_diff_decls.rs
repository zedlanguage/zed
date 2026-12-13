//! Struct, type-alias, interface, and public-value compatibility comparison
//! helpers split from `compat_diff_compare` (`<= 500` LOC per file).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use super::compat_diff_extract::{CompatField, CompatStruct, CompatSurface};
use super::compat_diff_types::{CompatChange, CompatClass, compat_is_subtype};

fn push_change(
    out: &mut Vec<CompatChange>,
    who: (&str, String, &'static str),
    verdict: (CompatClass, &'static str),
    detail: String,
    sigs: (&str, &str),
) {
    out.push(CompatChange {
        unit: who.0.to_owned(),
        name: who.1,
        kind: who.2,
        class: verdict.0,
        reason: verdict.1,
        detail,
        old_sig: sigs.0.to_owned(),
        new_sig: sigs.1.to_owned(),
    });
}

pub(super) fn diff_structs(
    unit: &str,
    old: &CompatSurface,
    new: &CompatSurface,
    out: &mut Vec<CompatChange>,
) {
    for (name, ost) in &old.structs {
        let osig = format_struct_sig(ost);
        let Some(nst) = new.structs.get(name) else {
            push_change(
                out,
                (unit, name.clone(), "struct"),
                (CompatClass::Breaking, "export-removed"),
                format!("exported struct `{name}` was removed"),
                (&osig, ""),
            );
            continue;
        };
        let nsig = format_struct_sig(nst);
        let abi_change = ost.is_foreign != nst.is_foreign
            || ost.packed != nst.packed
            || ost.align != nst.align
            || ((ost.is_foreign || nst.is_foreign)
                && (ost.layout != nst.layout || !struct_fields_equal(&ost.fields, &nst.fields)));
        if abi_change {
            push_change(
                out,
                (unit, name.clone(), "struct"),
                (CompatClass::Breaking, "abi-layout-drift"),
                format!(
                    "@foreign/ABI struct `{name}` layout drifted: {:?} -> {:?}",
                    ost.layout, nst.layout
                ),
                (&osig, &nsig),
            );
            continue;
        }
        diff_struct_fields(unit, name, ost, nst, (&osig, &nsig), out);
    }
    for (name, nst) in &new.structs {
        if !old.structs.contains_key(name) {
            let nsig = format_struct_sig(nst);
            push_change(
                out,
                (unit, name.clone(), "struct"),
                (CompatClass::Compatible, "export-added"),
                format!("new exported struct `{name}` added"),
                ("", &nsig),
            );
        }
    }
}

fn struct_fields_equal(a: &[CompatField], b: &[CompatField]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b.iter())
            .all(|(x, y)| x.name == y.name && x.ty == y.ty)
}

fn diff_struct_fields(
    unit: &str,
    name: &str,
    ost: &CompatStruct,
    nst: &CompatStruct,
    sigs: (&str, &str),
    out: &mut Vec<CompatChange>,
) {
    let old_map: BTreeMap<&str, &CompatField> =
        ost.fields.iter().map(|f| (f.name.as_str(), f)).collect();
    let new_map: BTreeMap<&str, &CompatField> =
        nst.fields.iter().map(|f| (f.name.as_str(), f)).collect();
    for (fname, of) in &old_map {
        let qn = format!("{name}.{fname}");
        match new_map.get(fname) {
            None => push_change(
                out,
                (unit, qn, "struct"),
                (CompatClass::Breaking, "struct-field-removed"),
                format!("public field `{fname}` removed from struct `{name}`"),
                sigs,
            ),
            Some(nf) => {
                if of.has_default && !nf.has_default {
                    push_change(
                        out,
                        (unit, qn.clone(), "struct"),
                        (CompatClass::Breaking, "struct-field-default-removed"),
                        format!("default value removed from field `{name}.{fname}`"),
                        sigs,
                    );
                }
                if nf.ty != of.ty {
                    let equiv =
                        compat_is_subtype(&nf.ty, &of.ty) && compat_is_subtype(&of.ty, &nf.ty);
                    let verdict = if equiv {
                        (CompatClass::Compatible, "struct-field-equivalent")
                    } else {
                        (CompatClass::Breaking, "struct-field-changed")
                    };
                    push_change(
                        out,
                        (unit, qn, "struct"),
                        verdict,
                        format!(
                            "field `{name}.{fname}` changed: `{}` -> `{}`",
                            of.ty.display_str(),
                            nf.ty.display_str()
                        ),
                        sigs,
                    );
                }
            }
        }
    }
    for (fname, nf) in &new_map {
        if !old_map.contains_key(fname) {
            let verdict = if nf.has_default {
                (CompatClass::Compatible, "struct-optional-field-added")
            } else {
                (CompatClass::Breaking, "struct-required-field-added")
            };
            push_change(
                out,
                (unit, format!("{name}.{fname}"), "struct"),
                verdict,
                format!(
                    "field `{name}.{fname}` added (has_default={})",
                    nf.has_default
                ),
                sigs,
            );
        }
    }
}

fn format_struct_sig(st: &CompatStruct) -> String {
    let fs: Vec<String> = st
        .fields
        .iter()
        .map(|f| format!("{}: {}", f.name, f.ty.display_str()))
        .collect();
    match st.layout {
        Some((sz, al)) if st.is_foreign => {
            format!("@foreign {{{}}} [size={sz}, align={al}]", fs.join(", "))
        }
        _ => format!("{{{}}}", fs.join(", ")),
    }
}

pub(super) fn diff_types(
    unit: &str,
    old: &CompatSurface,
    new: &CompatSurface,
    out: &mut Vec<CompatChange>,
) {
    for (name, oty) in &old.types {
        let os = oty.display_str();
        match new.types.get(name) {
            None => push_change(
                out,
                (unit, name.clone(), "type"),
                (CompatClass::Breaking, "export-removed"),
                format!("exported type `{name}` was removed"),
                (&os, ""),
            ),
            Some(nty) if nty != oty => {
                let ns = nty.display_str();
                let verdict = if compat_is_subtype(oty, nty) && compat_is_subtype(nty, oty) {
                    (CompatClass::Compatible, "type-equivalent")
                } else {
                    (CompatClass::Breaking, "type-alias-changed")
                };
                push_change(
                    out,
                    (unit, name.clone(), "type"),
                    verdict,
                    format!("type alias `{name}` changed: `{os}` -> `{ns}`"),
                    (&os, &ns),
                );
            }
            Some(_) => {}
        }
    }
    for (name, nty) in &new.types {
        if !old.types.contains_key(name) {
            let ns = nty.display_str();
            push_change(
                out,
                (unit, name.clone(), "type"),
                (CompatClass::Compatible, "export-added"),
                format!("new exported type `{name}` added"),
                ("", &ns),
            );
        }
    }
}

pub(super) fn diff_interfaces(
    unit: &str,
    old: &CompatSurface,
    new: &CompatSurface,
    out: &mut Vec<CompatChange>,
) {
    for (name, om) in &old.interfaces {
        let os = format!("{} member(s)", om.len());
        match new.interfaces.get(name) {
            None => push_change(
                out,
                (unit, name.clone(), "interface"),
                (CompatClass::Breaking, "export-removed"),
                format!("exported interface `{name}` removed"),
                (&os, ""),
            ),
            Some(nm) if nm != om => {
                let ns = format!("{} member(s)", nm.len());
                push_change(
                    out,
                    (unit, name.clone(), "interface"),
                    (CompatClass::Breaking, "interface-changed"),
                    format!("interface `{name}` members changed"),
                    (&os, &ns),
                );
            }
            Some(_) => {}
        }
    }
    for (name, nm) in &new.interfaces {
        if !old.interfaces.contains_key(name) {
            let ns = format!("{} member(s)", nm.len());
            push_change(
                out,
                (unit, name.clone(), "interface"),
                (CompatClass::Compatible, "export-added"),
                format!("new exported interface `{name}` added"),
                ("", &ns),
            );
        }
    }
}

pub(super) fn diff_values(
    unit: &str,
    old: &CompatSurface,
    new: &CompatSurface,
    out: &mut Vec<CompatChange>,
) {
    for (name, oty) in &old.values {
        let os = oty.display_str();
        match new.values.get(name) {
            None => push_change(
                out,
                (unit, name.clone(), "value"),
                (CompatClass::Breaking, "export-removed"),
                format!("exported value `{name}` removed"),
                (&os, ""),
            ),
            Some(nty) if nty != oty => {
                let ns = nty.display_str();
                let verdict = if compat_is_subtype(nty, oty) {
                    (CompatClass::Compatible, "value-domain-narrowed")
                } else {
                    (CompatClass::Breaking, "value-domain-widened")
                };
                push_change(
                    out,
                    (unit, name.clone(), "value"),
                    verdict,
                    format!("exported value `{name}` type changed: `{os}` -> `{ns}`"),
                    (&os, &ns),
                );
            }
            Some(_) => {}
        }
    }
    for (name, nty) in &new.values {
        if !old.values.contains_key(name) {
            let ns = nty.display_str();
            push_change(
                out,
                (unit, name.clone(), "value"),
                (CompatClass::Compatible, "export-added"),
                format!("new exported value `{name}` added"),
                ("", &ns),
            );
        }
    }
}
