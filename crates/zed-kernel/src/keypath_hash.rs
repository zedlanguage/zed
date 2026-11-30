//! Iterative canonical BLAKE3 hashing and diagnostic formatting for kernel
//! [`KeyStep`], [`Value`], and [`TermId`] provenance addresses (zero native recursion).

use std::fmt::Write as _;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::Int;

use crate::keypath::KeyStep;
use crate::term::{Term, TermArena, TermId};
use crate::value::Value;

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
    FinishAtom { name: SymId, count: usize },
    FinishSeq { tag: u8, count: usize },
    FinishRecord { names: Vec<&'a str> },
    FinishFamily { count: usize },
}

/// Hashes a kernel [`Value`] iteratively and interner-independently (zero native recursion).
///
/// Both `Value::Record` fields (sorted by UTF-8 name) and `Value::Family` entries
/// (sorted by interner-independent `(key_digest, val_digest)`) produce identical
/// digests regardless of `Interner` `SymId` assignment order.
pub(crate) fn hash_value_iter(h: &mut Hasher, root: &Value, interner: &Interner) {
    h.write_digest(value_digest_iter(root, interner));
}

fn value_digest_iter(root: &Value, interner: &Interner) -> Digest {
    let mut work: Vec<HashWork<'_>> = vec![HashWork::Enter(root)];
    let mut results: Vec<Digest> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            HashWork::Enter(val) => enter_value_digest(val, interner, &mut work, &mut results),
            HashWork::FinishAtom { name, count } => {
                let start = results.len().saturating_sub(count);
                let mut h = Hasher::new(Domain::Value);
                h.write_tag(7);
                h.write_str(interner.resolve_or_empty(name));
                h.write_u64(count as u64);
                for d in results.drain(start..) {
                    h.write_digest(d);
                }
                results.push(h.finish());
            }
            HashWork::FinishSeq { tag, count } => {
                let start = results.len().saturating_sub(count);
                let mut h = Hasher::new(Domain::Value);
                h.write_tag(tag);
                h.write_u64(count as u64);
                for d in results.drain(start..) {
                    h.write_digest(d);
                }
                results.push(h.finish());
            }
            HashWork::FinishRecord { names } => {
                let start = results.len().saturating_sub(names.len());
                let mut h = Hasher::new(Domain::Value);
                h.write_tag(9);
                h.write_u64(names.len() as u64);
                for (name, d) in names.into_iter().zip(results.drain(start..)) {
                    h.write_str(name);
                    h.write_digest(d);
                }
                results.push(h.finish());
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
                let mut h = Hasher::new(Domain::Value);
                h.write_tag(12);
                h.write_u64(pairs.len() as u64);
                for (kd, vd) in pairs {
                    h.write_digest(kd);
                    h.write_digest(vd);
                }
                results.push(h.finish());
            }
        }
    }
    results
        .pop()
        .unwrap_or_else(|| Hasher::new(Domain::Value).finish())
}

fn enter_value_digest<'a>(
    val: &'a Value,
    interner: &'a Interner,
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
            let mut ordered: Vec<(&str, &Value)> = fields
                .iter()
                .map(|(k, v)| (interner.resolve_or_empty(*k), v))
                .collect();
            ordered.sort_by(|a, b| a.0.cmp(b.0));
            let names: Vec<&str> = ordered.iter().map(|(n, _)| *n).collect();
            work.push(HashWork::FinishRecord { names });
            for (_, v) in ordered.into_iter().rev() {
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
        Value::Range(r) => h.write_variant(11, |h| {
            hash_int_canon(h, &r.start);
            h.write_option(r.end.as_ref(), hash_int_canon);
            h.write_bool(r.inclusive);
        }),
        Value::Closure(cl) => h.write_variant(13, |h| {
            h.write_u32(cl.body.0);
            h.write_u64(cl.params.len() as u64);
        }),
        Value::Lazy(fid) => h.write_variant(14, |h| h.write_u32(fid.0)),
        Value::UnboundKey => h.write_tag(15),
        _ => {}
    }
    h.finish()
}

/// Derives a deterministic static node digest for a kernel [`TermId`] beneath `root_addr`.
#[must_use]
pub fn term_node_digest(arena: &TermArena, tid: TermId, root_addr: Digest) -> Digest {
    let mut h = Hasher::new(Domain::Value);
    h.write_tag(0xA4);
    h.write_digest(root_addr);
    h.write_u32(tid.0);
    let kind_tag: u8 = match arena.get(tid) {
        Some(Term::Lit(_)) => 1,
        Some(Term::Var(_)) => 2,
        Some(Term::Let { .. }) => 3,
        Some(Term::Lambda { .. }) => 4,
        Some(Term::App { .. }) => 5,
        Some(Term::Prim { .. }) => 6,
        Some(Term::If { .. }) => 7,
        Some(Term::Else { .. }) => 8,
        Some(Term::Match { .. }) => 9,
        Some(Term::Tuple(_)) => 10,
        Some(Term::Record(_)) => 11,
        Some(Term::RecordWith { .. }) => 12,
        Some(Term::Field { .. }) => 13,
        Some(Term::Range { .. }) => 14,
        Some(Term::Fam { .. }) => 15,
        Some(Term::Reindex { .. }) => 16,
        Some(Term::Discard { .. }) => 17,
        Some(Term::Fold { .. }) => 18,
        Some(Term::Fix { .. }) => 19,
        Some(Term::Gen { .. }) => 20,
        Some(Term::Port(_)) => 21,
        Some(Term::Atom { .. }) => 22,
        Some(Term::KeyPath(_)) => 23,
        None => 0,
    };
    h.write_tag(kind_tag);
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
