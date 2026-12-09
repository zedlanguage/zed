//! Rust fixtures and expected results for the solver differential.

use super::*;

/// The Rust side of the probe table, built in the same interning order as `build_table()`.
pub(super) struct RustTable {
    pub(super) arena: TypeArena,
    pub(super) interner: Interner,
    pub(super) ids: Vec<TypeId>,
}

/// Builds `mu name. #nil | #cons((elem, name))`, matching `list_of` in the probe.
fn list_of(
    a: &mut TypeArena,
    nil: SymId,
    cons: SymId,
    name: SymId,
    elem: TypeId,
) -> Result<TypeId, Box<dyn Error>> {
    let v = a.mu_var(0);
    let pair = a.tuple([elem, v]);
    let cons_ty = a.atom_payload(cons, pair);
    let nil_ty = a.atom(nil);
    let body = a.union([nil_ty, cons_ty]);
    Ok(a.mu(Some(name), body).map_err(|e| format!("mu: {e:?}"))?)
}

pub(super) fn rust_table() -> Result<RustTable, Box<dyn Error>> {
    let mut a = TypeArena::new();
    let mut it = Interner::new();
    let [s_ok, s_err, s_some, s_nil, s_cons, s_list, s_a, s_b] =
        ["ok", "err", "some", "nil", "cons", "List", "a", "b"].map(|s| it.intern(s));
    let mut ids = vec![a.never, a.any, a.int_ty];
    let three = a.int_singleton(Int::from(3i64));
    let one = a.int_singleton(Int::from(1i64));
    let five = a.int_singleton(Int::from(5i64));
    let s135 = a.union([one, three, five]);
    let not3 = a.diff(a.int_ty, three);
    ids.extend([three, s135, not3, a.bool_ty, a.bool_true]);
    let ok = a.atom(s_ok);
    let err = a.atom(s_err);
    let res = a.union([ok, err]);
    let some_int = a.atom_payload(s_some, a.int_ty);
    let some3 = a.atom_payload(s_some, three);
    let tup = a.tuple([three, ok]);
    let tup2 = a.tuple([a.int_ty, res]);
    let arr = a.array(s135);
    let arr_int = a.array(a.int_ty);
    let f1 = a.func([a.int_ty], a.bool_true);
    let f2 = a.func([three], a.bool_ty);
    let rec = a.record([(s_a, three), (s_b, ok)]);
    let rec2 = a.record([(s_a, a.int_ty)]);
    let crec = a.closed_record([(s_a, three)]);
    let neg_ok = a.neg(ok);
    let inter = a.inter([s135, not3]);
    let map = a.map(a.str_ty, a.int_ty);
    let set = a.set(s135);
    ids.extend([
        ok, err, res, some_int, some3, tup, tup2, arr, arr_int, f1, f2, rec, rec2,
    ]);
    ids.extend([crec, neg_ok, inter, map, set]);
    let int_ty = a.int_ty;
    ids.push(list_of(&mut a, s_nil, s_cons, s_list, int_ty)?);
    ids.push(list_of(&mut a, s_nil, s_cons, s_list, three)?);
    ids.extend([a.str_ty, a.f64_ty, a.unit]);
    for sym in [s_ok, s_err, s_some, s_nil] {
        let tag = a.atom(sym);
        ids.push(a.record([(s_a, tag)]));
    }
    ids.push(a.union(ids[31..35].iter().copied()));
    ids.push(a.rat_ty);
    ids.push(a.atom(s_a));
    ids.push(a.union([ids[37], ok]));
    let zero = zed_num::CanonF64::new(0.0);
    let one_float = zed_num::CanonF64::new(1.0);
    ids.push(a.f64_interval(zed_domains::FloatInterval64::closed(zero, one_float, false)));
    Ok(RustTable {
        arena: a,
        interner: it,
        ids,
    })
}

pub(super) fn rel_char(r: Result<bool, TypeRefusal>) -> char {
    match r {
        Ok(true) => '1',
        Ok(false) => '0',
        Err(_) => 'R',
    }
}

/// Expected `run_rel(op)` output: row-major `n x n` matrix for ops 0-2, one row for op 3.
pub(super) fn rust_rel(t: &RustTable, op: i64) -> String {
    if op == 3 {
        let mut ck = SubtypeChecker::new(&t.arena);
        return t
            .ids
            .iter()
            .map(|&x| rel_char(ck.is_inhabited(x)))
            .collect();
    }
    let mut out = String::new();
    for &x in &t.ids {
        for &y in &t.ids {
            out.push(rel_char(match op {
                0 => zed_types::is_subtype(&t.arena, x, y),
                1 => zed_types::is_equiv(&t.arena, x, y),
                _ => zed_types::is_disjoint(&t.arena, x, y),
            }));
        }
    }
    out
}

pub(super) fn rust_components(t: &RustTable) -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    let some = t.interner.get("some").ok_or("some")?;
    let field = t.interner.get("a").ok_or("a")?;
    for &id in &t.ids {
        let mut a = t.arena.clone();
        for projected in [
            zed_types::project_tuple_elem(&mut a, id, 2, 1),
            zed_types::project_atom_payload(&mut a, id, some),
            zed_types::project_record_field(&mut a, id, field),
            zed_types::narrow_union_type(&mut a, id, t.ids[10])?,
        ] {
            out += &zed_types::format_type(&a, &t.interner, projected);
            out.push('|');
        }
        out.push('\n');
    }
    Ok(out)
}

pub(super) fn rust_lookup(t: &RustTable) -> String {
    use zed_types::{LookupOutcome, MissAtomKind};
    let mut out = String::new();
    for &id in &t.ids {
        let mut a = t.arena.clone();
        for &key in &t.ids {
            out.push('|');
            match zed_types::classify_lookup(&mut a, id, key) {
                LookupOutcome::InvalidReceiver => out.push('I'),
                LookupOutcome::AlwaysMiss => out.push('M'),
                LookupOutcome::Total(v) => {
                    out.push('T');
                    out += &zed_types::format_type(&a, &t.interner, v);
                }
                LookupOutcome::Fallible { val, miss } => {
                    out.push(match miss {
                        MissAtomKind::NotFound => 'F',
                        MissAtomKind::OutOfBounds => 'B',
                    });
                    out += &zed_types::format_type(&a, &t.interner, val);
                }
            }
        }
        out.push('\n');
    }
    out
}

pub(super) fn rust_tracker(t: &RustTable, k: usize, pk: usize) -> Result<String, Box<dyn Error>> {
    use zed_types::{MatchTracker, PatArena, PatNode};
    let mut a = t.arena.clone();
    let mut tracker = MatchTracker::new(&mut a, t.ids[k])?;
    let mut pats = PatArena::default();
    let exact = pats.alloc(PatNode::Exact(t.ids[pk]));
    let lit = pats.alloc(PatNode::StrLit(t.interner.get("ok").ok_or("ok")?));
    let lit2 = pats.alloc(PatNode::StrLit(t.interner.get("err").ok_or("err")?));
    let both = pats.alloc(PatNode::Or(vec![lit, lit2]));
    let wild = pats.alloc(PatNode::Wild);
    let ok = pats.alloc(PatNode::Atom {
        name: t.interner.get("ok").ok_or("ok")?,
        payload: None,
    });
    let pattern = match k {
        28 => both,
        14 => pats.alloc(PatNode::Tuple(vec![exact, ok])),
        35 => pats.alloc(PatNode::Record {
            struct_ty: None,
            fields: vec![(t.interner.get("a").ok_or("a")?, ok)],
        }),
        11 => pats.alloc(PatNode::Atom {
            name: t.interner.get("some").ok_or("some")?,
            payload: Some(exact),
        }),
        36 => pats.alloc(PatNode::RatLit(zed_num::Rat::from_int(Int::from(0)))),
        19 => pats.alloc(PatNode::Opaque(t.ids[pk])),
        _ => exact,
    };
    let mut out = String::new();
    for i in 0..4 {
        let pat = if i == 3 { wild } else { pattern };
        let r = tracker.check_arm(&mut a, &pats, i, pat, i == 0)?;
        out.push(if r.reachable { '+' } else { '-' });
        for arm in r.covering_arms {
            out += &format!("{arm},");
        }
        let matched = zed_types::format_type(&a, &t.interner, r.matched_ty);
        let exhaustive = rel_char(tracker.is_exhaustive(&mut a));
        let mut witness = String::new();
        for w in tracker.missing_witnesses(&mut a, &t.interner, 3)? {
            witness += &zed_types::format_witness(&a, &t.interner, &w);
            witness.push(';');
        }
        out += &format!("|{matched}|{exhaustive}|{witness}\n");
    }
    Ok(out)
}

pub(super) fn rust_alts(t: &RustTable, nested: bool) -> Result<String, Box<dyn Error>> {
    use zed_types::{MatchTracker, PatArena, PatNode};
    let mut a = t.arena.clone();
    let mut tracker = MatchTracker::new(&mut a, t.ids[if nested { 14 } else { 4 }])?;
    let mut pats = PatArena::new();
    let first = pats.alloc(PatNode::Exact(t.ids[3]));
    let last = pats.alloc(PatNode::Exact(t.ids[4]));
    let either = pats.alloc(PatNode::Or(vec![first, first, last]));
    let wild = pats.alloc(PatNode::Wild);
    let root = if nested {
        pats.alloc(PatNode::Tuple(vec![either, wild]))
    } else {
        either
    };
    let mut out = String::new();
    let context = a.int_ty;
    for arm in 0..2 {
        let snap = tracker.snapshot(&mut a);
        for alt in 0..4 {
            let r = MatchTracker::check_or_alt_reachable(
                &mut a, &pats, &snap, root, either, alt, context,
            )?;
            out.push(if r { '1' } else { '0' });
        }
        tracker.check_arm(&mut a, &pats, arm, root, false)?;
    }
    Ok(out)
}
