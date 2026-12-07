//! Iterative explicit-worklist [`std::fmt::Debug`] for [`Value`] and
//! [`Closure`], matching Rust's derived format in both compact (`{:?}`) and
//! alternate (`{:#?}`) modes with zero native recursion.

use std::fmt::{self, Write as _};

use zed_intern::SymId;

use crate::value::{Closure, Value};

const INDENT_CHUNK: &str = "                                                                ";

fn write_indent(f: &mut fmt::Formatter<'_>, levels: usize) -> fmt::Result {
    let mut rem = levels.saturating_mul(4);
    while rem > 0 {
        let chunk = rem.min(INDENT_CHUNK.len());
        f.write_str(&INDENT_CHUNK[..chunk])?;
        rem -= chunk;
    }
    Ok(())
}

struct IndentWriter<'a, 'b> {
    f: &'a mut fmt::Formatter<'b>,
    indent: usize,
}

impl fmt::Write for IndentWriter<'_, '_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for (idx, part) in s.split('\n').enumerate() {
            if idx > 0 {
                self.f.write_str("\n")?;
                write_indent(self.f, self.indent)?;
            }
            self.f.write_str(part)?;
        }
        Ok(())
    }
}

fn write_leaf_alt(f: &mut fmt::Formatter<'_>, val: &dyn fmt::Debug, indent: usize) -> fmt::Result {
    let mut writer = IndentWriter { f, indent };
    write!(writer, "{val:#?}")
}

fn write_leaf(
    f: &mut fmt::Formatter<'_>,
    val: &dyn fmt::Debug,
    indent: usize,
    alt: bool,
) -> fmt::Result {
    if alt {
        write_leaf_alt(f, val, indent)
    } else {
        fmt::Debug::fmt(val, f)
    }
}

fn fmt_leaf_tuple(
    f: &mut fmt::Formatter<'_>,
    name: &'static str,
    val: &dyn fmt::Debug,
    indent: usize,
    alt: bool,
) -> fmt::Result {
    if !alt {
        return f.debug_tuple(name).field(&val).finish();
    }
    f.write_str(name)?;
    f.write_str("(\n")?;
    let inner = indent.saturating_add(1);
    write_indent(f, inner)?;
    write_leaf_alt(f, val, inner)?;
    f.write_str(",\n")?;
    write_indent(f, indent)?;
    f.write_str(")")
}

enum DebugOp<'a> {
    Val(&'a Value),
    Closure(&'a Closure),
    Sym(SymId),
    List(std::slice::Iter<'a, Value>, bool),
    SymMap(std::collections::btree_map::Iter<'a, SymId, Value>, bool),
    ValMap(std::collections::btree_map::Iter<'a, Value, Value>, bool),
    Str(&'static str),
    Dedent,
    NewlineIndent,
}

fn push_container_tuple<'a>(
    f: &mut fmt::Formatter<'_>,
    stack: &mut Vec<DebugOp<'a>>,
    name: &'static str,
    inner: DebugOp<'a>,
    indent: &mut usize,
    alt: bool,
) -> fmt::Result {
    f.write_str(name)?;
    if !alt {
        f.write_str("(")?;
        stack.push(DebugOp::Str(")"));
        stack.push(inner);
        return Ok(());
    }
    f.write_str("(\n")?;
    *indent = indent.saturating_add(1);
    write_indent(f, *indent)?;
    stack.push(DebugOp::Str(")"));
    stack.push(DebugOp::NewlineIndent);
    stack.push(DebugOp::Dedent);
    stack.push(DebugOp::Str(","));
    stack.push(inner);
    Ok(())
}

fn step_value<'a>(
    val: &'a Value,
    f: &mut fmt::Formatter<'_>,
    stack: &mut Vec<DebugOp<'a>>,
    indent: &mut usize,
    alt: bool,
) -> fmt::Result {
    match val {
        Value::Unit => f.write_str("Unit"),
        Value::UnboundKey => f.write_str("UnboundKey"),
        Value::Bool(b) => fmt_leaf_tuple(f, "Bool", b, *indent, alt),
        Value::Int(n) => fmt_leaf_tuple(f, "Int", n, *indent, alt),
        Value::Rat(r) => fmt_leaf_tuple(f, "Rat", r, *indent, alt),
        Value::F64(x) => fmt_leaf_tuple(f, "F64", x, *indent, alt),
        Value::Str(s) => fmt_leaf_tuple(f, "Str", s, *indent, alt),
        Value::Bytes(bs) => fmt_leaf_tuple(f, "Bytes", bs, *indent, alt),
        Value::Range(r) => fmt_leaf_tuple(f, "Range", r, *indent, alt),
        Value::IntervalSet(ivs) => fmt_leaf_tuple(f, "IntervalSet", ivs, *indent, alt),
        Value::Lazy(id) => fmt_leaf_tuple(f, "Lazy", id, *indent, alt),
        Value::Atom { name, payload } => step_atom(*name, payload, f, stack, indent, alt),
        Value::Tuple(xs) => push_container_tuple(
            f,
            stack,
            "Tuple",
            DebugOp::List(xs.iter(), true),
            indent,
            alt,
        ),
        Value::KeyPath(xs) => push_container_tuple(
            f,
            stack,
            "KeyPath",
            DebugOp::List(xs.iter(), true),
            indent,
            alt,
        ),
        Value::Record(fields) => push_container_tuple(
            f,
            stack,
            "Record",
            DebugOp::SymMap(fields.iter(), true),
            indent,
            alt,
        ),
        Value::Family(entries) => push_container_tuple(
            f,
            stack,
            "Family",
            DebugOp::ValMap(entries.iter(), true),
            indent,
            alt,
        ),
        Value::Closure(cl) => {
            push_container_tuple(f, stack, "Closure", DebugOp::Closure(cl), indent, alt)
        }
    }
}

fn step_atom<'a>(
    name: SymId,
    payload: &'a [Value],
    f: &mut fmt::Formatter<'_>,
    stack: &mut Vec<DebugOp<'a>>,
    indent: &mut usize,
    alt: bool,
) -> fmt::Result {
    if !alt {
        write!(f, "Atom {{ name: {name:?}, payload: ")?;
        stack.push(DebugOp::Str(" }"));
        stack.push(DebugOp::List(payload.iter(), true));
        return Ok(());
    }
    f.write_str("Atom {\n")?;
    *indent = indent.saturating_add(1);
    write_indent(f, *indent)?;
    f.write_str("name: ")?;
    write_leaf_alt(f, &name, *indent)?;
    f.write_str(",\n")?;
    write_indent(f, *indent)?;
    f.write_str("payload: ")?;
    stack.push(DebugOp::Str("}"));
    stack.push(DebugOp::NewlineIndent);
    stack.push(DebugOp::Dedent);
    stack.push(DebugOp::Str(","));
    stack.push(DebugOp::List(payload.iter(), true));
    Ok(())
}

fn step_closure<'a>(
    cl: &'a Closure,
    f: &mut fmt::Formatter<'_>,
    stack: &mut Vec<DebugOp<'a>>,
    indent: &mut usize,
    alt: bool,
) -> fmt::Result {
    if !alt {
        write!(
            f,
            "Closure {{ params: {:?}, body: {:?}, captures: ",
            cl.params, cl.body
        )?;
        stack.push(DebugOp::Str(" }"));
        stack.push(DebugOp::SymMap(cl.captures.iter(), true));
        return Ok(());
    }
    f.write_str("Closure {\n")?;
    *indent = indent.saturating_add(1);
    write_indent(f, *indent)?;
    f.write_str("params: ")?;
    write_leaf_alt(f, &cl.params, *indent)?;
    f.write_str(",\n")?;
    write_indent(f, *indent)?;
    f.write_str("body: ")?;
    write_leaf_alt(f, &cl.body, *indent)?;
    f.write_str(",\n")?;
    write_indent(f, *indent)?;
    f.write_str("captures: ")?;
    stack.push(DebugOp::Str("}"));
    stack.push(DebugOp::NewlineIndent);
    stack.push(DebugOp::Dedent);
    stack.push(DebugOp::Str(","));
    stack.push(DebugOp::SymMap(cl.captures.iter(), true));
    Ok(())
}

fn write_collection_sep(
    f: &mut fmt::Formatter<'_>,
    indent: &mut usize,
    alt: bool,
    open: &'static str,
    first: bool,
) -> fmt::Result {
    if first {
        f.write_str(open)?;
        if alt {
            *indent = indent.saturating_add(1);
            f.write_str("\n")?;
            write_indent(f, *indent)?;
        }
    } else if alt {
        f.write_str(",\n")?;
        write_indent(f, *indent)?;
    } else {
        f.write_str(", ")?;
    }
    Ok(())
}

fn write_collection_close(
    f: &mut fmt::Formatter<'_>,
    indent: &mut usize,
    alt: bool,
    close: &'static str,
) -> fmt::Result {
    if alt {
        f.write_str(",\n")?;
        *indent = indent.saturating_sub(1);
        write_indent(f, *indent)?;
    }
    f.write_str(close)
}

fn step_list<'a>(
    mut iter: std::slice::Iter<'a, Value>,
    first: bool,
    f: &mut fmt::Formatter<'_>,
    stack: &mut Vec<DebugOp<'a>>,
    indent: &mut usize,
    alt: bool,
) -> fmt::Result {
    if let Some(item) = iter.next() {
        write_collection_sep(f, indent, alt, "[", first)?;
        stack.push(DebugOp::List(iter, false));
        stack.push(DebugOp::Val(item));
        Ok(())
    } else if first {
        f.write_str("[]")
    } else {
        write_collection_close(f, indent, alt, "]")
    }
}

fn step_sym_map<'a>(
    mut iter: std::collections::btree_map::Iter<'a, SymId, Value>,
    first: bool,
    f: &mut fmt::Formatter<'_>,
    stack: &mut Vec<DebugOp<'a>>,
    indent: &mut usize,
    alt: bool,
) -> fmt::Result {
    if let Some((&k, v)) = iter.next() {
        write_collection_sep(f, indent, alt, "{", first)?;
        stack.push(DebugOp::SymMap(iter, false));
        stack.push(DebugOp::Val(v));
        stack.push(DebugOp::Str(": "));
        stack.push(DebugOp::Sym(k));
        Ok(())
    } else if first {
        f.write_str("{}")
    } else {
        write_collection_close(f, indent, alt, "}")
    }
}

fn step_val_map<'a>(
    mut iter: std::collections::btree_map::Iter<'a, Value, Value>,
    first: bool,
    f: &mut fmt::Formatter<'_>,
    stack: &mut Vec<DebugOp<'a>>,
    indent: &mut usize,
    alt: bool,
) -> fmt::Result {
    if let Some((k, v)) = iter.next() {
        write_collection_sep(f, indent, alt, "{", first)?;
        stack.push(DebugOp::ValMap(iter, false));
        stack.push(DebugOp::Val(v));
        stack.push(DebugOp::Str(": "));
        stack.push(DebugOp::Val(k));
        Ok(())
    } else if first {
        f.write_str("{}")
    } else {
        write_collection_close(f, indent, alt, "}")
    }
}

fn run_debug_worklist(root: DebugOp<'_>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let alt = f.alternate();
    let mut indent: usize = 0;
    let mut stack = vec![root];
    while let Some(op) = stack.pop() {
        match op {
            DebugOp::Val(v) => step_value(v, f, &mut stack, &mut indent, alt)?,
            DebugOp::Closure(cl) => step_closure(cl, f, &mut stack, &mut indent, alt)?,
            DebugOp::Sym(s) => write_leaf(f, &s, indent, alt)?,
            DebugOp::List(iter, first) => step_list(iter, first, f, &mut stack, &mut indent, alt)?,
            DebugOp::SymMap(iter, first) => {
                step_sym_map(iter, first, f, &mut stack, &mut indent, alt)?;
            }
            DebugOp::ValMap(iter, first) => {
                step_val_map(iter, first, f, &mut stack, &mut indent, alt)?;
            }
            DebugOp::Str(s) => f.write_str(s)?,
            DebugOp::Dedent => indent = indent.saturating_sub(1),
            DebugOp::NewlineIndent => {
                f.write_str("\n")?;
                write_indent(f, indent)?;
            }
        }
    }
    Ok(())
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        run_debug_worklist(DebugOp::Val(self), f)
    }
}

impl fmt::Debug for Closure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        run_debug_worklist(DebugOp::Closure(self), f)
    }
}
