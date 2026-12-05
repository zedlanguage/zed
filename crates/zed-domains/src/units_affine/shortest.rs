//! `$O(\sum s \log s)` build / `$O(d \log d)` query single-alias shortest-form
//! unit index backed by a hash-consed unique-representation treap (`§4.13`).

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Rat;

use crate::units::{Unit, UnitAxisId, UnitDeclKind, UnitRegistry, UnitVec};
use crate::units_affine::print::{append_kind, axis_display_name, format_pos_neg_terms};
use crate::units_affine::treap::TreapPool;

const PRELUDE_PRIORITY: &[&str] = &[
    "N", "J", "W", "Pa", "Hz", "C", "V", "Ω", "F", "S", "Wb", "T", "H", "kat", "Bq", "Gy", "Sv",
];

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct AliasRank {
    is_program: bool,
    prelude_idx: usize,
    name: String,
}

#[derive(Clone, Debug)]
struct IndexedAlias {
    name: String,
    rank: AliasRank,
    kind: Option<SymId>,
    vec: UnitVec,
}

/// Shortest single-alias representation returned by [`ShortestUnitIndex::query_shortest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShortestForm {
    /// Rendered canonical string (e.g. `"J"`, `"N m"`, `"J/K"`, `"Gy"`).
    pub rendered: String,
    /// Number of unit factors (`1` for `A^p`, `2` for `A^p b^q`).
    pub factor_count: usize,
}

#[derive(Clone, Copy, Debug)]
struct DelCandidate {
    alias_idx: usize,
    coord: UnitAxisId,
}

/// `$O(\sum s \log s)` single-alias shortest-form index per kind (`§4.13`).
#[derive(Clone, Debug)]
pub struct ShortestUnitIndex {
    aliases: Vec<IndexedAlias>,
    exact_dir: FastHashMap<(Option<SymId>, u128), Vec<usize>>,
    del_axis_dir: FastHashMap<(Option<SymId>, u128, UnitAxisId), Vec<usize>>,
    any_del_dir: FastHashMap<(Option<SymId>, u128), Vec<DelCandidate>>,
}

impl ShortestUnitIndex {
    /// Builds the shortest-form index once over all resolved aliases in `registry`
    /// in `$O(\sum s \log s)` time (`§4.13`).
    #[must_use]
    pub fn build(registry: &UnitRegistry) -> Self {
        let mut aliases: Vec<IndexedAlias> = Vec::new();
        for (i, def) in registry.decls.iter().enumerate() {
            let Some(res) = registry.resolved_decls[i].as_ref() else {
                continue;
            };
            if res.kind != UnitDeclKind::Alias || !res.unit.is_linear() || res.unit.vec.is_one() {
                continue;
            }
            aliases.push(IndexedAlias {
                name: def.name.clone(),
                rank: alias_rank(&def.name),
                kind: res.unit.kind,
                vec: res.unit.vec.clone(),
            });
        }
        aliases.sort_by(|a, b| a.rank.cmp(&b.rank));

        let mut pool = TreapPool::new();
        let mut exact_dir: FastHashMap<(Option<SymId>, u128), Vec<usize>> = FastHashMap::default();
        let mut del_axis_dir: FastHashMap<(Option<SymId>, u128, UnitAxisId), Vec<usize>> =
            FastHashMap::default();
        let mut any_del_dir: FastHashMap<(Option<SymId>, u128), Vec<DelCandidate>> =
            FastHashMap::default();

        for (idx, alias) in aliases.iter().enumerate() {
            index_one_alias(
                idx,
                alias,
                &mut pool,
                &mut exact_dir,
                &mut del_axis_dir,
                &mut any_del_dir,
            );
        }

        Self {
            aliases,
            exact_dir,
            del_axis_dir,
            any_del_dir,
        }
    }

    /// Number of indexed aliases.
    #[must_use]
    pub fn alias_count(&self) -> usize {
        self.aliases.len()
    }

    /// Queries the single-alias shortest form (`A^p` or `A^p b^q`) strictly better
    /// than the base form of `unit` in `$O(d \log d)` time (`§4.13`).
    #[must_use]
    pub fn query_shortest(
        &self,
        unit: &Unit,
        registry: &UnitRegistry,
        interner: &Interner,
    ) -> Option<ShortestForm> {
        if !unit.is_linear() {
            return None;
        }
        let entries = unit.vec.entries();
        let d = entries.len();
        if d <= 1 {
            return None;
        }

        let mut pool = TreapPool::new();
        let norm = normalize_entries(entries);
        let root = pool.build_sorted(&norm);
        let dir_hash = pool.node_hash(root);

        if let Some(bucket) = self.exact_dir.get(&(unit.kind, dir_hash)) {
            for &idx in bucket {
                if let Some(p) = verify_exact_pow(&unit.vec, &self.aliases[idx].vec) {
                    let rendered = render_alias_pow(&self.aliases[idx], &p, unit.kind, interner);
                    return Some(ShortestForm {
                        rendered,
                        factor_count: 1,
                    });
                }
            }
        }
        if d == 2 {
            return None;
        }

        let mut best: Option<(usize, UnitAxisId, String)> = None;
        if let Some(cands) = self.any_del_dir.get(&(unit.kind, dir_hash)) {
            for &c in cands {
                consider_best(&mut best, c.alias_idx, c.coord, registry);
            }
        }
        let norm_drop0 = normalize_entries(&entries[1..]);
        let r0 = pool.build_sorted(&norm_drop0);
        let h0 = pool.node_hash(r0);
        self.probe_deleted_dir(unit.kind, h0, entries[0].0, &mut best, registry);

        for &(bi, _) in &entries[1..] {
            let del_root = pool.delete(root, bi);
            let hi = pool.node_hash(del_root);
            self.probe_deleted_dir(unit.kind, hi, bi, &mut best, registry);
        }

        let (alias_idx, coord, coord_name) = best?;
        let alias = &self.aliases[alias_idx];
        let (p, q) = verify_alias_plus_coord(&unit.vec, &alias.vec, coord)?;
        let rendered = render_alias_plus_coord(alias, &p, &coord_name, &q, unit.kind, interner);
        Some(ShortestForm {
            rendered,
            factor_count: 2,
        })
    }

    fn probe_deleted_dir(
        &self,
        kind: Option<SymId>,
        del_hash: u128,
        coord: UnitAxisId,
        best: &mut Option<(usize, UnitAxisId, String)>,
        registry: &UnitRegistry,
    ) {
        if let Some(bucket) = self.exact_dir.get(&(kind, del_hash))
            && let Some(&idx) = bucket.first()
        {
            consider_best(best, idx, coord, registry);
        }
        if let Some(bucket) = self.del_axis_dir.get(&(kind, del_hash, coord))
            && let Some(&idx) = bucket.first()
        {
            consider_best(best, idx, coord, registry);
        }
    }
}

fn index_one_alias(
    idx: usize,
    alias: &IndexedAlias,
    pool: &mut TreapPool,
    exact_dir: &mut FastHashMap<(Option<SymId>, u128), Vec<usize>>,
    del_axis_dir: &mut FastHashMap<(Option<SymId>, u128, UnitAxisId), Vec<usize>>,
    any_del_dir: &mut FastHashMap<(Option<SymId>, u128), Vec<DelCandidate>>,
) {
    let entries = alias.vec.entries();
    let norm = normalize_entries(entries);
    let root = pool.build_sorted(&norm);
    let dir_hash = pool.node_hash(root);
    push_first_idx(exact_dir.entry((alias.kind, dir_hash)).or_default(), idx);

    if entries.len() >= 2 {
        let norm_drop0 = normalize_entries(&entries[1..]);
        let r0 = pool.build_sorted(&norm_drop0);
        let h0 = pool.node_hash(r0);
        let b0 = entries[0].0;
        push_first_idx(del_axis_dir.entry((alias.kind, h0, b0)).or_default(), idx);
        insert_any_del(any_del_dir, alias.kind, h0, idx, b0);

        for &(bi, _) in &entries[1..] {
            let del_root = pool.delete(root, bi);
            let hi = pool.node_hash(del_root);
            push_first_idx(del_axis_dir.entry((alias.kind, hi, bi)).or_default(), idx);
            insert_any_del(any_del_dir, alias.kind, hi, idx, bi);
        }
    }
}

fn consider_best(
    best: &mut Option<(usize, UnitAxisId, String)>,
    alias_idx: usize,
    coord: UnitAxisId,
    registry: &UnitRegistry,
) {
    let b_name = axis_display_name(registry, coord);
    let replace = match best {
        None => true,
        Some((cur_idx, _, cur_name)) => {
            (alias_idx, b_name.as_str()) < (*cur_idx, cur_name.as_str())
        }
    };
    if replace {
        *best = Some((alias_idx, coord, b_name));
    }
}

fn insert_any_del(
    map: &mut FastHashMap<(Option<SymId>, u128), Vec<DelCandidate>>,
    kind: Option<SymId>,
    hash: u128,
    alias_idx: usize,
    coord: UnitAxisId,
) {
    let entry = map.entry((kind, hash)).or_default();
    if entry.is_empty() {
        entry.push(DelCandidate { alias_idx, coord });
    }
}

fn push_first_idx(vec: &mut Vec<usize>, idx: usize) {
    if vec.is_empty() {
        vec.push(idx);
    }
}

fn verify_exact_pow(v: &UnitVec, a: &UnitVec) -> Option<Rat> {
    let ve = v.entries();
    let ae = a.entries();
    if ve.len() != ae.len() || ve.is_empty() || ve[0].0 != ae[0].0 {
        return None;
    }
    let p = ve[0].1.div(&ae[0].1).ok()?;
    for ((va, vexp), (aa, aexp)) in ve.iter().zip(ae.iter()) {
        if va != aa || *vexp != aexp.mul(&p) {
            return None;
        }
    }
    Some(p)
}

fn verify_alias_plus_coord(v: &UnitVec, a: &UnitVec, b: UnitAxisId) -> Option<(Rat, Rat)> {
    let first_non_b = v.entries().iter().find(|(ax, _)| *ax != b)?;
    let a_coeff = a.exponent(first_non_b.0);
    let p = first_non_b.1.div(&a_coeff).ok()?;
    let neg_p = p.neg();
    let residual = v.add_scaled(a, &neg_p);
    let (res_ax, q) = residual.as_single_axis()?;
    (res_ax == b).then(|| (p, q.clone()))
}

fn render_alias_pow(
    alias: &IndexedAlias,
    p: &Rat,
    kind: Option<SymId>,
    interner: &Interner,
) -> String {
    let mut pos = Vec::new();
    let mut neg = Vec::new();
    if p.is_positive() {
        pos.push((alias.name.clone(), p.clone()));
    } else {
        neg.push((alias.name.clone(), p.abs()));
    }
    let body = format_pos_neg_terms(&mut pos, &mut neg);
    if *p == Rat::one() && alias.kind == kind {
        body
    } else {
        append_kind(body, kind, interner)
    }
}

fn render_alias_plus_coord(
    alias: &IndexedAlias,
    p: &Rat,
    b_name: &str,
    q: &Rat,
    kind: Option<SymId>,
    interner: &Interner,
) -> String {
    let mut pos = Vec::new();
    let mut neg = Vec::new();
    if p.is_positive() {
        pos.push((alias.name.clone(), p.clone()));
    } else {
        neg.push((alias.name.clone(), p.abs()));
    }
    if q.is_positive() {
        pos.push((b_name.to_owned(), q.clone()));
    } else {
        neg.push((b_name.to_owned(), q.abs()));
    }
    let body = format_pos_neg_terms(&mut pos, &mut neg);
    append_kind(body, kind, interner)
}

fn alias_rank(name: &str) -> AliasRank {
    if let Some(pos) = PRELUDE_PRIORITY.iter().position(|&p| p == name) {
        AliasRank {
            is_program: false,
            prelude_idx: pos,
            name: String::new(),
        }
    } else {
        AliasRank {
            is_program: true,
            prelude_idx: usize::MAX,
            name: name.to_owned(),
        }
    }
}

fn normalize_entries(entries: &[(UnitAxisId, Rat)]) -> Vec<(UnitAxisId, Rat)> {
    let Some((_, first_exp)) = entries.first() else {
        return Vec::new();
    };
    let inv = first_exp.recip().unwrap_or(Rat::one());
    entries.iter().map(|(ax, e)| (*ax, e.mul(&inv))).collect()
}
