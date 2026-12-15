//! Zero-dependency RFC 8259 JSON formatting and Zed value surface/canonical renderers.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt::Write as _;

use zed_diag::{DiagDoc, Severity, render_plain_batch};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_span::SourceMap;
use zed_types::{TypeArena, TypeId, TypeNode};

use crate::inspect::{InspectionReport, push_inspection_fields};

/// Optional static type context used to distinguish `[T]` arrays from `(T, ...)`
/// tuples (both represented as `Value::Tuple` in `zed-kernel`), matching `zed-rt`.
#[derive(Clone, Copy)]
pub struct TypeGuide<'a> {
    pub ty: TypeId,
    pub arena: &'a TypeArena,
}

impl<'a> TypeGuide<'a> {
    pub fn opt(ty: Option<TypeId>, arena: &'a TypeArena) -> Option<Self> {
        ty.map(|ty| Self { ty, arena })
    }

    fn with_ty(self, ty: Option<TypeId>) -> Option<Self> {
        ty.map(|ty| Self {
            ty,
            arena: self.arena,
        })
    }
}

fn visit_type_nodes(arena: &TypeArena, root: TypeId, mut visit: impl FnMut(&TypeNode)) {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match arena.get(cur) {
            Some(TypeNode::Union(members)) => stack.extend(members.iter().copied()),
            Some(TypeNode::Mu { body, .. }) => stack.push(*body),
            Some(node) => visit(node),
            None => {}
        }
    }
}

fn merge_slot(slot: &mut Option<Option<TypeId>>, ty: TypeId) {
    *slot = match *slot {
        None => Some(Some(ty)),
        Some(Some(prev)) if prev == ty => Some(Some(prev)),
        Some(_) => Some(None),
    };
}

fn classify_seq(guide: Option<TypeGuide<'_>>, len: usize) -> (bool, Vec<Option<TypeId>>) {
    let Some(g) = guide else {
        return (false, vec![None; len]);
    };
    let (mut has_arr, mut arr_elem) = (false, None);
    let (mut has_tup, mut slots): (bool, Vec<Option<Option<TypeId>>>) = (false, vec![None; len]);
    visit_type_nodes(g.arena, g.ty, |node| match node {
        TypeNode::Array { elem, .. } => {
            has_arr = true;
            merge_slot(&mut arr_elem, *elem);
        }
        TypeNode::Tuple(elems) if elems.len() == len => {
            has_tup = true;
            for (slot, &et) in slots.iter_mut().zip(elems.iter()) {
                merge_slot(slot, et);
            }
        }
        _ => {}
    });
    if has_arr && !has_tup {
        (true, vec![arr_elem.flatten(); len])
    } else if has_tup && !has_arr {
        (false, slots.into_iter().map(Option::flatten).collect())
    } else {
        (false, vec![None; len])
    }
}

fn field_guide(guide: Option<TypeGuide<'_>>, field: SymId) -> Option<TypeGuide<'_>> {
    let g = guide?;
    let mut found: Option<Option<TypeId>> = None;
    visit_type_nodes(g.arena, g.ty, |node| {
        if let TypeNode::Record(rec) = node
            && let Some(fty) = rec.field(field)
        {
            merge_slot(&mut found, fty);
        }
    });
    g.with_ty(found.flatten())
}

fn atom_payload_guide(guide: Option<TypeGuide<'_>>, tag: SymId) -> Option<TypeGuide<'_>> {
    let g = guide?;
    let mut found: Option<Option<TypeId>> = None;
    visit_type_nodes(g.arena, g.ty, |node| {
        if let TypeNode::AtomPayload { tag: t, payload } = node
            && *t == tag
        {
            merge_slot(&mut found, *payload);
        }
    });
    g.with_ty(found.flatten())
}

pub fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

pub fn format_surface(val: &Value, interner: &Interner) -> String {
    format_surface_guided(val, None, interner)
}

pub fn format_surface_guided(
    val: &Value,
    guide: Option<TypeGuide<'_>>,
    interner: &Interner,
) -> String {
    match val {
        Value::Unit => "()".to_owned(),
        Value::Bool(b) => b.to_string(),
        Value::Int(i) => i.to_string(),
        Value::Rat(r) => format!("{r}"),
        Value::F64(f) => format_f64_surface(f.get()),
        Value::Str(s) => format!("{s:?}"),
        Value::Bytes(bs) => format!("bytes[{}]", bs.len()),
        Value::Atom { name, payload } => format_atom_surface(*name, payload, guide, interner),
        Value::Tuple(items) => {
            let (is_arr, elem_tys) = classify_seq(guide, items.len());
            let parts: Vec<String> = items
                .iter()
                .zip(elem_tys)
                .map(|(v, ety)| {
                    format_surface_guided(v, guide.and_then(|g| g.with_ty(ety)), interner)
                })
                .collect();
            if is_arr {
                format!("[{}]", parts.join(", "))
            } else {
                format!("({})", parts.join(", "))
            }
        }
        Value::Record(map) => format_record_surface(map, guide, interner),
        Value::KeyPath(kp) => kp
            .iter()
            .map(|v| format!("[{}]", format_surface(v, interner)))
            .collect(),
        Value::Range(r) => format!("{r:?}"),
        Value::IntervalSet(iv) => format_interval_set_surface(iv),
        Value::Family(m) => format_family_surface(m, interner),
        Value::Closure(_) => "<fn>".to_owned(),
        Value::Lazy(_) => "<lazy>".to_owned(),
        Value::UnboundKey => "<unbound>".to_owned(),
    }
}

fn format_f64_surface(x: f64) -> String {
    if x.is_nan() {
        "NaN".to_owned()
    } else if x.is_infinite() {
        if x.is_sign_negative() { "-inf" } else { "inf" }.to_owned()
    } else if x.fract() == 0.0 && x.abs() < 1e15 {
        format!("{x:.1}")
    } else {
        format!("{x}")
    }
}

fn format_atom_surface(
    name: SymId,
    payload: &[Value],
    guide: Option<TypeGuide<'_>>,
    interner: &Interner,
) -> String {
    let nm = interner.resolve_or_empty(name);
    if payload.is_empty() {
        format!("#{nm}")
    } else {
        let pg = (payload.len() == 1)
            .then(|| atom_payload_guide(guide, name))
            .flatten();
        let args: Vec<String> = payload
            .iter()
            .map(|v| format_surface_guided(v, pg, interner))
            .collect();
        format!("#{nm}({})", args.join(", "))
    }
}

fn format_record_surface(
    map: &BTreeMap<SymId, Value>,
    guide: Option<TypeGuide<'_>>,
    interner: &Interner,
) -> String {
    if map.is_empty() {
        return "{}".to_owned();
    }
    let parts: Vec<String> = map
        .iter()
        .map(|(k, v)| {
            format!(
                "{}: {}",
                interner.resolve_or_empty(*k),
                format_surface_guided(v, field_guide(guide, *k), interner)
            )
        })
        .collect();
    format!("{{ {} }}", parts.join(", "))
}

fn format_interval_set_surface(iv: &[(i64, i64)]) -> String {
    let parts: Vec<String> = iv
        .iter()
        .map(|(lo, hi)| {
            if lo == hi {
                format!("{lo}")
            } else {
                format!("{lo}..={hi}")
            }
        })
        .collect();
    format!("IntervalSet[{}]", parts.join(", "))
}

fn format_family_surface(m: &BTreeMap<Value, Value>, interner: &Interner) -> String {
    if is_seq_family(m) {
        let parts: Vec<String> = m.values().map(|v| format_surface(v, interner)).collect();
        format!("[{}]", parts.join(", "))
    } else {
        let parts: Vec<String> = m
            .iter()
            .map(|(k, v)| {
                format!(
                    "{} -> {}",
                    format_surface(k, interner),
                    format_surface(v, interner)
                )
            })
            .collect();
        format!("{{ {} }}", parts.join(", "))
    }
}

pub fn format_canonical_guided(
    val: &Value,
    guide: Option<TypeGuide<'_>>,
    interner: &Interner,
) -> String {
    match val {
        Value::Unit => "unit".to_owned(),
        Value::Bool(b) => format!("bool:{b}"),
        Value::Int(i) => format!("int:{i}"),
        Value::Rat(r) => format!("rat:{r}"),
        Value::F64(f) => format!("f64:0x{:016x}", f.to_bits()),
        Value::Str(s) => format!("str:{s:?}"),
        Value::Bytes(bs) => format!("bytes:{}", bs.len()),
        Value::Atom { name, payload } => {
            let nm = interner.resolve_or_empty(*name);
            if payload.is_empty() {
                format!("atom:#{nm}")
            } else {
                let pg = (payload.len() == 1)
                    .then(|| atom_payload_guide(guide, *name))
                    .flatten();
                let args: Vec<String> = payload
                    .iter()
                    .map(|v| format_canonical_guided(v, pg, interner))
                    .collect();
                format!("atom:#{nm}({})", args.join(","))
            }
        }
        Value::Tuple(items) => {
            let (is_arr, elem_tys) = classify_seq(guide, items.len());
            let parts: Vec<String> = items
                .iter()
                .zip(elem_tys)
                .map(|(v, ety)| {
                    format_canonical_guided(v, guide.and_then(|g| g.with_ty(ety)), interner)
                })
                .collect();
            if is_arr {
                format!("array:[{}]", parts.join(","))
            } else {
                format!("tuple:({})", parts.join(","))
            }
        }
        Value::Record(map) => {
            let parts: Vec<String> = map
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{}={}",
                        interner.resolve_or_empty(*k),
                        format_canonical_guided(v, field_guide(guide, *k), interner)
                    )
                })
                .collect();
            format!("record:{{{}}}", parts.join(","))
        }
        Value::IntervalSet(iv) => format!("interval_set:{iv:?}"),
        Value::Family(m) => {
            let parts: Vec<String> = m
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{}=>{}",
                        format_canonical_guided(k, None, interner),
                        format_canonical_guided(v, None, interner)
                    )
                })
                .collect();
            format!("family:[{}]", parts.join(","))
        }
        other => format_surface_guided(other, guide, interner),
    }
}

fn is_seq_family(m: &BTreeMap<Value, Value>) -> bool {
    if m.is_empty() {
        return true;
    }
    m.keys()
        .enumerate()
        .all(|(i, k)| matches!(k, Value::Int(n) if n.to_i64() == Some(i as i64)))
}

fn value_kind(val: &Value, guide: Option<TypeGuide<'_>>) -> &'static str {
    match val {
        Value::Unit => "unit",
        Value::Bool(_) => "bool",
        Value::Int(_) => "int",
        Value::Rat(_) => "rat",
        Value::F64(_) => "f64",
        Value::Str(_) => "str",
        Value::Bytes(_) => "bytes",
        Value::Atom { .. } => "atom",
        Value::Tuple(items) if classify_seq(guide, items.len()).0 => "list",
        Value::Tuple(_) => "tuple",
        Value::Record(_) => "record",
        Value::Family(m) if is_seq_family(m) => "list",
        Value::Family(_) => "map",
        Value::IntervalSet(_) => "interval_set",
        _ => "other",
    }
}

fn value_number(val: &Value) -> Option<f64> {
    match val {
        Value::Int(i) => i.to_i64().map(|n| n as f64),
        Value::F64(f) => {
            let x = f.get();
            x.is_finite().then_some(x)
        }
        _ => None,
    }
}

fn push_field_entry(
    out: &mut String,
    val: &Value,
    guide: Option<TypeGuide<'_>>,
    interner: &Interner,
) {
    out.push_str("{\"surface\":");
    let surf = match val {
        Value::Str(s) => s.clone(),
        other => format_surface_guided(other, guide, interner),
    };
    push_json_str(out, &surf);
    out.push_str(",\"canonical\":");
    push_json_str(out, &format_canonical_guided(val, guide, interner));
    out.push_str(",\"kind\":");
    push_json_str(out, value_kind(val, guide));
    if let Some(num) = value_number(val) {
        let _ = write!(out, ",\"number\":{num}");
    }
    if let Value::Bool(b) = val {
        let _ = write!(out, ",\"bool\":{b}");
    }
    out.push('}');
}

#[expect(clippy::too_many_arguments, reason = "internal JSON envelope builder")]
pub fn encode_success(
    val: &Value,
    guide: Option<TypeGuide<'_>>,
    stdout: &str,
    inlays: &[String],
    warnings: &[DiagDoc],
    sources: &SourceMap,
    interner: &Interner,
    inspection: &InspectionReport,
) -> String {
    let mut out = String::with_capacity(1024);
    out.push_str("{\"ok\":true,\"value\":");
    push_json_str(&mut out, &format_surface_guided(val, guide, interner));
    out.push_str(",\"canonical\":");
    push_json_str(&mut out, &format_canonical_guided(val, guide, interner));
    out.push_str(",\"stdout\":");
    push_json_str(&mut out, stdout);
    out.push_str(",\"fields\":{\"result\":");
    push_field_entry(&mut out, val, guide, interner);
    if let Value::Record(map) = val {
        for (k, v) in map {
            let name = interner.resolve_or_empty(*k);
            if name == "result" {
                continue;
            }
            out.push(',');
            push_json_str(&mut out, name);
            out.push(':');
            push_field_entry(&mut out, v, field_guide(guide, *k), interner);
        }
    }
    out.push_str("},\"inlays\":[");
    for (i, item) in inlays.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(&mut out, item);
    }
    out.push_str("],\"diagnostics\":");
    push_diagnostics(&mut out, warnings, sources);
    push_inspection_fields(&mut out, inspection);
    out.push('}');
    out
}

pub fn encode_error(message: &str, diags: &[DiagDoc], sources: Option<&SourceMap>) -> String {
    let mut out = String::with_capacity(512);
    out.push_str("{\"ok\":false,\"error\":");
    push_json_str(&mut out, message);
    out.push_str(",\"diagnostics\":");
    if let Some(src) = sources {
        push_diagnostics(&mut out, diags, src);
    } else {
        out.push_str("[]");
    }
    out.push('}');
    out
}

fn push_diagnostics(out: &mut String, diags: &[DiagDoc], sources: &SourceMap) {
    out.push('[');
    for (i, d) in diags.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let sev = match d.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note | Severity::Remark => "note",
        };
        let (line, col, end_line, end_col) = d
            .labels
            .iter()
            .find(|l| l.primary)
            .or_else(|| d.labels.first())
            .and_then(|l| {
                let s = sources.line_col(l.span.file, l.span.start)?;
                let e = sources.line_col(l.span.file, l.span.end)?;
                Some((s.line, s.col, e.line, e.col))
            })
            .unwrap_or((1, 1, 1, 1));
        let rendered = render_plain_batch(std::slice::from_ref(d), sources);
        out.push_str("{\"code\":");
        push_json_str(out, d.code.as_str());
        out.push_str(",\"severity\":");
        push_json_str(out, sev);
        out.push_str(",\"message\":");
        push_json_str(out, &d.headline);
        let _ = write!(
            out,
            ",\"line\":{line},\"col\":{col},\"endLine\":{end_line},\"endCol\":{end_col},\"rendered\":"
        );
        push_json_str(out, &rendered);
        out.push('}');
    }
    out.push(']');
}
