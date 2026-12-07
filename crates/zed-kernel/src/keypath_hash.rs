//! Iterative canonical BLAKE3 hashing and diagnostic formatting for kernel
//! [`KeyStep`] and [`Value`] provenance addresses (zero native recursion).

use std::fmt::Write as _;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::Int;

use crate::error::KernelError;
use crate::keypath::KeyStep;
use crate::term::TermId;
use crate::value::Value;
use crate::value_ord::value_has_lazy;

pub use crate::term_hash::{term_node_digest, term_node_digest_with_interner};

/// Hashes an exact [`Int`] identically across small and arbitrary-precision forms.
pub(crate) fn hash_int_canon(h: &mut Hasher, value: &Int) {
    if let Some(small) = value.as_small() {
        let mut buf = small.to_le_bytes();
        let mut len = buf.len();
        if small >= 0 {
            while len > 1 && buf[len - 1] == 0 && (buf[len - 2] & 0x80) == 0 {
                len -= 1;
            }
        } else {
            while len > 1 && buf[len - 1] == 0xff && (buf[len - 2] & 0x80) != 0 {
                len -= 1;
            }
        }
        if small == 0 {
            buf[0] = 0;
            len = 1;
        }
        h.write_bytes(&buf[..len]);
    } else {
        h.write_bytes(&value.to_bigint().to_signed_bytes_le());
    }
}

fn write_sym_opt(h: &mut Hasher, sym: SymId, interner: Option<&Interner>) {
    if let Some(i) = interner {
        h.write_str(i.resolve_or_empty(sym));
    } else {
        h.write_u32(sym.0);
    }
}

/// Hashes one [`KeyStep`] with explicit variant framing and UTF-8 symbol resolution.
pub(crate) fn hash_key_step(h: &mut Hasher, step: &KeyStep, interner: &Interner) {
    match step {
        KeyStep::Key(v) => h.write_variant(0, |h| hash_value_iter(h, v, interner)),
        KeyStep::Rank(r) => h.write_variant(1, |h| h.write_u64(*r)),
        KeyStep::Gen(t) => h.write_variant(2, |h| h.write_i64(*t)),
        KeyStep::Wave { epoch, coords } => h.write_variant(3, |h| {
            h.write_u64(*epoch);
            h.write_u64(coords.len() as u64);
            for &c in coords {
                h.write_u64(c);
            }
        }),
        KeyStep::Field(sym) => {
            h.write_variant(4, |h| h.write_str(interner.resolve_or_empty(*sym)));
        }
        KeyStep::SiteRank(rank) => h.write_variant(5, |h| h.write_u32(*rank)),
        KeyStep::SeqKey(seq) => h.write_variant(6, |h| h.write_u64(*seq)),
    }
}

enum HashWork<'a> {
    Enter(&'a Value),
    FinishAtom {
        name: SymId,
        count: usize,
    },
    FinishSeq {
        tag: u8,
        count: usize,
    },
    FinishRecord {
        keys: Vec<(Option<&'a str>, SymId)>,
    },
    FinishFamily {
        count: usize,
    },
    FinishClosure {
        body: TermId,
        params: &'a [SymId],
        cap_keys: Vec<(Option<&'a str>, SymId)>,
    },
}

/// Hashes a kernel [`Value`] iteratively and interner-independently (zero native recursion).
pub(crate) fn hash_value_iter(h: &mut Hasher, root: &Value, interner: &Interner) {
    hash_value_iter_opt(h, root, Some(interner));
}

/// Hashes a kernel [`Value`] iteratively with optional UTF-8 symbol resolution
///, hashing full `Value::Closure` captures and extensional `IntRange`s.
pub(crate) fn hash_value_iter_opt(h: &mut Hasher, root: &Value, interner: Option<&Interner>) {
    h.write_digest(value_digest_iter(root, interner));
}

/// Computes the canonical, interner-independent BLAKE3 digest of `root`,
/// rejecting any unmaterialized [`Value::Lazy`] handle so digests never depend
/// on arena allocation order.
pub fn try_value_digest(root: &Value, interner: Option<&Interner>) -> Result<Digest, KernelError> {
    if value_has_lazy(root) {
        return Err(KernelError::UnboundedFamily("digest"));
    }
    Ok(value_digest_iter(root, interner))
}

pub(crate) fn value_digest_iter(root: &Value, interner: Option<&Interner>) -> Digest {
    let mut work: Vec<HashWork<'_>> = vec![HashWork::Enter(root)];
    let mut results: Vec<Digest> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            HashWork::Enter(val) => enter_value_digest(val, interner, &mut work, &mut results),
            finish => {
                let d = finish_value_digest(finish, interner, &mut results);
                results.push(d);
            }
        }
    }
    match results.pop() {
        Some(d) => d,
        None => Hasher::new(Domain::Value).finish(),
    }
}

fn finish_value_digest(
    task: HashWork<'_>,
    interner: Option<&Interner>,
    results: &mut Vec<Digest>,
) -> Digest {
    let mut h = Hasher::new(Domain::Value);
    match task {
        HashWork::FinishAtom { name, count } => {
            let start = results.len().saturating_sub(count);
            h.write_tag(7);
            write_sym_opt(&mut h, name, interner);
            h.write_u64(count as u64);
            for d in results.drain(start..) {
                h.write_digest(d);
            }
        }
        HashWork::FinishSeq { tag, count } => {
            let start = results.len().saturating_sub(count);
            h.write_tag(tag);
            h.write_u64(count as u64);
            for d in results.drain(start..) {
                h.write_digest(d);
            }
        }
        HashWork::FinishRecord { keys } => {
            let start = results.len().saturating_sub(keys.len());
            h.write_tag(9);
            h.write_u64(keys.len() as u64);
            for ((name, sym), d) in keys.into_iter().zip(results.drain(start..)) {
                write_opt_named_sym(&mut h, name, sym);
                h.write_digest(d);
            }
        }
        HashWork::FinishFamily { count } => {
            let start = results.len().saturating_sub(count * 2);
            let mut pairs: Vec<(Digest, Digest)> = Vec::with_capacity(count);
            let mut it = results.drain(start..);
            while let (Some(kd), Some(vd)) = (it.next(), it.next()) {
                pairs.push((kd, vd));
            }
            drop(it);
            pairs.sort_unstable();
            h.write_tag(12);
            h.write_u64(pairs.len() as u64);
            for (kd, vd) in pairs {
                h.write_digest(kd);
                h.write_digest(vd);
            }
        }
        HashWork::FinishClosure {
            body,
            params,
            cap_keys,
        } => {
            let start = results.len().saturating_sub(cap_keys.len());
            h.write_tag(13);
            h.write_u32(body.0);
            h.write_u64(params.len() as u64);
            for &p in params {
                write_sym_opt(&mut h, p, interner);
            }
            h.write_u64(cap_keys.len() as u64);
            for ((name, sym), d) in cap_keys.into_iter().zip(results.drain(start..)) {
                write_opt_named_sym(&mut h, name, sym);
                h.write_digest(d);
            }
        }
        HashWork::Enter(_) => {}
    }
    h.finish()
}

fn write_opt_named_sym(h: &mut Hasher, name: Option<&str>, sym: SymId) {
    if let Some(s) = name {
        h.write_str(s);
    } else {
        h.write_u32(sym.0);
    }
}

fn sort_sym_map_entries<'a>(
    fields: &'a std::collections::BTreeMap<SymId, Value>,
    interner: Option<&'a Interner>,
) -> Vec<(Option<&'a str>, SymId, &'a Value)> {
    let mut ordered: Vec<(Option<&str>, SymId, &Value)> = fields
        .iter()
        .map(|(k, v)| (interner.map(|i| i.resolve_or_empty(*k)), *k, v))
        .collect();
    ordered.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
    ordered
}

fn enter_value_digest<'a>(
    val: &'a Value,
    interner: Option<&'a Interner>,
    work: &mut Vec<HashWork<'a>>,
    results: &mut Vec<Digest>,
) {
    match val {
        Value::Atom { name, payload } => {
            work.push(HashWork::FinishAtom {
                name: *name,
                count: payload.len(),
            });
            for p in payload.iter().rev() {
                work.push(HashWork::Enter(p));
            }
        }
        Value::Tuple(elems) => {
            work.push(HashWork::FinishSeq {
                tag: 8,
                count: elems.len(),
            });
            for e in elems.iter().rev() {
                work.push(HashWork::Enter(e));
            }
        }
        Value::KeyPath(parts) => {
            work.push(HashWork::FinishSeq {
                tag: 10,
                count: parts.len(),
            });
            for p in parts.iter().rev() {
                work.push(HashWork::Enter(p));
            }
        }
        Value::Record(fields) => {
            let ordered = sort_sym_map_entries(fields, interner);
            let keys = ordered.iter().map(|(n, s, _)| (*n, *s)).collect();
            work.push(HashWork::FinishRecord { keys });
            for (_, _, v) in ordered.into_iter().rev() {
                work.push(HashWork::Enter(v));
            }
        }
        Value::Family(entries) => {
            work.push(HashWork::FinishFamily {
                count: entries.len(),
            });
            for (k, v) in entries.iter().rev() {
                work.push(HashWork::Enter(v));
                work.push(HashWork::Enter(k));
            }
        }
        Value::Closure(cl) => {
            let ordered = sort_sym_map_entries(&cl.captures, interner);
            let cap_keys = ordered.iter().map(|(n, s, _)| (*n, *s)).collect();
            work.push(HashWork::FinishClosure {
                body: cl.body,
                params: &cl.params,
                cap_keys,
            });
            for (_, _, v) in ordered.into_iter().rev() {
                work.push(HashWork::Enter(v));
            }
        }
        leaf => results.push(hash_leaf_value(leaf)),
    }
}

fn hash_leaf_value(val: &Value) -> Digest {
    let mut h = Hasher::new(Domain::Value);
    match val {
        Value::Unit => h.write_tag(0),
        Value::Bool(b) => h.write_variant(1, |h| h.write_bool(*b)),
        Value::Int(i) => h.write_variant(2, |h| hash_int_canon(h, i)),
        Value::Rat(r) => h.write_variant(3, |h| {
            hash_int_canon(h, r.num_ref());
            hash_int_canon(h, r.den_ref());
        }),
        Value::F64(f) => h.write_variant(4, |h| h.write_u64(f.to_bits())),
        Value::Str(s) => h.write_variant(5, |h| h.write_str(s)),
        Value::Bytes(b) => h.write_variant(6, |h| h.write_bytes(b)),
        Value::Range(r) => h.write_variant(11, |h| match r.extensional_key() {
            None => h.write_tag(0),
            Some((start, None)) => {
                h.write_tag(1);
                hash_int_canon(h, start);
            }
            Some((start, Some(last))) => {
                h.write_tag(2);
                hash_int_canon(h, start);
                hash_int_canon(h, &last);
            }
        }),
        Value::IntervalSet(ivs) => h.write_variant(16, |h| {
            h.write_u64(ivs.len() as u64);
            for &(lo, hi) in ivs {
                h.write_i64(lo);
                h.write_i64(hi);
            }
        }),
        Value::Lazy(_) => h.write_tag(14),
        Value::UnboundKey => h.write_tag(15),
        _ => {}
    }
    h.finish()
}

enum DiagTask<'a> {
    Val(&'a Value),
    Text(&'static str),
    FieldPrefix(&'a str),
}

/// Iteratively formats a [`Value`] for diagnostic provenance strings (zero native recursion).
pub(crate) fn format_value_diag(out: &mut String, root: &Value, interner: &Interner) {
    let mut stack: Vec<DiagTask<'_>> = vec![DiagTask::Val(root)];
    while let Some(task) = stack.pop() {
        match task {
            DiagTask::Text(s) => out.push_str(s),
            DiagTask::FieldPrefix(name) => {
                out.push_str(name);
                out.push_str(": ");
            }
            DiagTask::Val(v) => push_value_diag(out, v, interner, &mut stack),
        }
    }
}

fn push_joined_diag<'a>(
    out: &mut String,
    open: &'static str,
    close: &'static str,
    items: &'a [Value],
    stack: &mut Vec<DiagTask<'a>>,
) {
    out.push_str(open);
    stack.push(DiagTask::Text(close));
    for (i, item) in items.iter().enumerate().rev() {
        stack.push(DiagTask::Val(item));
        if i > 0 {
            stack.push(DiagTask::Text(", "));
        }
    }
}

fn push_value_diag<'a>(
    out: &mut String,
    val: &'a Value,
    interner: &'a Interner,
    stack: &mut Vec<DiagTask<'a>>,
) {
    match val {
        Value::Unit => out.push_str("()"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Int(i) => {
            let _ = write!(out, "{i}");
        }
        Value::Rat(r) => {
            let _ = write!(out, "{r}");
        }
        Value::F64(f) => {
            let _ = write!(out, "{}", f.get());
        }
        Value::Str(s) => {
            let _ = write!(out, "{s:?}");
        }
        Value::Bytes(b) => {
            let _ = write!(out, "bytes({})", b.len());
        }
        Value::Atom { name, payload } => {
            out.push('#');
            out.push_str(interner.resolve_or_empty(*name));
            if !payload.is_empty() {
                push_joined_diag(out, "(", ")", payload, stack);
            }
        }
        Value::Tuple(elems) => push_joined_diag(out, "(", ")", elems, stack),
        Value::Record(fields) => {
            out.push('{');
            stack.push(DiagTask::Text("}"));
            let mut ordered: Vec<(&str, &Value)> = fields
                .iter()
                .map(|(k, v)| (interner.resolve_or_empty(*k), v))
                .collect();
            ordered.sort_by(|a, b| a.0.cmp(b.0));
            for (i, (k, v)) in ordered.into_iter().enumerate().rev() {
                stack.push(DiagTask::Val(v));
                stack.push(DiagTask::FieldPrefix(k));
                if i > 0 {
                    stack.push(DiagTask::Text(", "));
                }
            }
        }
        Value::KeyPath(parts) => push_joined_diag(out, "[", "]", parts, stack),
        Value::Range(r) => match &r.end {
            None => {
                let _ = write!(out, "{}..", r.start);
            }
            Some(end) if r.inclusive => {
                let _ = write!(out, "{}..={end}", r.start);
            }
            Some(end) => {
                let _ = write!(out, "{}..<{end}", r.start);
            }
        },
        Value::IntervalSet(ivs) => {
            let _ = write!(out, "IntervalSet({})", ivs.len());
        }
        Value::Family(m) => {
            let _ = write!(out, "family({})", m.len());
        }
        Value::Closure(cl) => {
            let _ = write!(out, "closure(t{})", cl.body.0);
        }
        Value::Lazy(fid) => {
            let _ = write!(out, "lazy(f{})", fid.0);
        }
        Value::UnboundKey => out.push_str("<unbound>"),
    }
}
