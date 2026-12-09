//! Rust oracles for collection, recursive type, subtype and document interfaces.

use super::*;
use std::fmt::Write;
use zed_types::{KeyValidity, MuError, RecursiveApp, RecursiveParamDef, TyDoc};

fn key_label(key: KeyValidity) -> &'static str {
    match key {
        KeyValidity::Valid => "valid",
        KeyValidity::ContainsFunction => "function",
        KeyValidity::MayContainNan(f) => f.name(),
    }
}

pub(super) fn collection_row(t: &RustTable, id: TypeId) -> String {
    let a = &t.arena;
    format!(
        "{}/{}|{}{}",
        key_label(zed_types::is_valid_key_type(a, id)),
        key_label(zed_types::coll_rules::is_valid_key_type_declared_fields(
            a, id
        )),
        u8::from(zed_types::is_finite_collection(a, id)),
        u8::from(zed_types::coll_rules::is_finite_iterable(a, id))
    )
}

pub(super) fn witness_row(t: &RustTable, id: TypeId) -> Result<String, Box<dyn Error>> {
    let a = &t.arena;
    let mut scratch = a.clone();
    let mut out = match zed_types::find_witness(&mut scratch, &t.interner, id)? {
        Some(w) => zed_types::format_witness(&scratch, &t.interner, &w),
        None => "-".into(),
    };
    out.push('|');
    let mut scratch = a.clone();
    match zed_types::find_witnesses(&mut scratch, &t.interner, id, 3) {
        Ok(ws) => {
            for w in ws {
                write!(
                    out,
                    "{};",
                    zed_types::format_witness(&scratch, &t.interner, &w)
                )?;
            }
        }
        Err(e) => write!(out, "{e}")?,
    }
    Ok(out)
}

pub(super) fn subtype_row(t: &RustTable, id: TypeId) -> String {
    let a = &t.arena;
    let other = a.int_ty;
    [
        a.try_is_subtype(id, other),
        a.try_is_empty(id),
        a.try_is_equiv(id, other),
        a.try_is_disjoint(id, other),
        Ok(a.is_subtype(id, other)),
        SubtypeChecker::new(a).is_empty(id),
    ]
    .into_iter()
    .map(rel_char)
    .collect()
}

pub(super) fn print_row(t: &RustTable, id: TypeId) -> String {
    let a = &t.arena;
    let d = a.ty_doc(id, &t.interner);
    let doc = TyDoc::Group {
        open: "[",
        sep: ",",
        close: "]",
        parts: vec![
            TyDoc::Paren(Box::new(d.clone())),
            TyDoc::Seq(vec![TyDoc::Text("λ".into()), d]),
        ],
    };
    let copy = doc.clone();
    format!(
        "{}|{}|{}{}|{}:{}",
        zed_types::format_type_diff(a, &t.interner, a.int_ty, id).summary(),
        a.format_type(id, &t.interner),
        u8::from(copy == doc),
        u8::from(copy.render().is_empty()),
        copy.rendered_len(),
        copy.render()
    )
}

fn validation(result: Result<(), MuError>) -> String {
    result.map_or_else(|e| e.to_string(), |()| "ok".into())
}

fn regular(grows: bool) -> String {
    let mut a = TypeArena::new();
    let v = a.mu_var(0);
    let pair = a.tuple([v, v]);
    let arg = if grows { pair } else { v };
    let eq = |target, ty| RecursiveParamDef {
        name: None,
        param_count: 1,
        apps: vec![RecursiveApp {
            target,
            args: vec![ty],
        }],
    };
    let end = RecursiveParamDef {
        name: None,
        param_count: 1,
        apps: vec![],
    };
    let single = zed_types::validate_regular_def(&a, &eq(0, arg));
    let mutual = zed_types::validate_regular_group(&a, &[eq(1, arg), eq(0, v)]);
    let chain = zed_types::validate_regular_group(&a, &[eq(1, arg), end]);
    // These definitions induce exactly the two explicit adjacency lists in the Zed fixture.
    let cycle = u8::from(matches!(mutual, Err(MuError::NonRegular { .. })));
    let acyclic = u8::from(matches!(chain, Err(MuError::NonRegular { .. })));
    format!(
        "{}|{}|{}|{cycle}{acyclic}",
        validation(single),
        validation(mutual),
        validation(chain)
    )
}

pub(super) fn mu(t: &RustTable) -> Result<String, Box<dyn Error>> {
    let mut a = t.arena.clone();
    let list = t.ids[26];
    let v = a.mu_var(0);
    let p = a.tuple([v, a.int_ty]);
    let zs = zed_types::validate_mu(&a, v);
    let zp = zed_types::validate_mu(&a, p);
    let zg = zed_types::validate_mu_group(&a, &[(None, p)]);
    // mu eliminates dead binders. Substitution changes exactly the free occurrence on this tuple.
    let free =
        |target| zed_types::substitute_mu_var(&mut a.clone(), p, target, a.bool_ty).map(|r| r != p);
    let flags = [
        zs.is_ok(),
        zp.is_ok(),
        free(0)?,
        free(1)?,
        zed_types::has_negative_recursive_occurrence(&a, list),
        zed_types::is_fold_eligible(&a, list),
    ];
    let flags: String = flags
        .into_iter()
        .map(|b| if b { '1' } else { '0' })
        .collect();
    let c = a.carriers(list).bits();
    let f = a.full_carriers(list).bits();
    let shift = zed_types::shift_mu_vars(&mut a.clone(), p, 1, 0)?;
    let sub = zed_types::substitute_mu_var(&mut a.clone(), p, 0, a.bool_ty)?;
    let unfold = t.arena.clone().unfold_mu(list)?;
    let head = zed_types::unfold_head(&mut t.arena.clone(), list)?;
    let Some(zed_types::TypeNode::Tuple(children)) = a.get(p) else {
        return Err("expected tuple".into());
    };
    let order: String = children.iter().map(|id| format!("{}@2,", id.0)).collect();
    // An open tuple of a variable and int contains no raw recursive binder.
    Ok(format!(
        "{}\n{}\n{}|{}|{}|{flags}|{}{}0|{order}|{c},{f}|{c},{f}|{}|{}|{}|{}",
        regular(false),
        regular(true),
        validation(zs),
        validation(zp),
        validation(zg),
        a.mu_free_depth(p),
        u8::from(a.contains_mu(p)),
        shift.0,
        sub.0,
        unfold.0,
        head.0
    ))
}

pub(super) fn refusals() -> String {
    let domain = TypeRefusal {
        kind: zed_types::TypeRefusalKind::Domain(zed_domains::RefusalKind::ModulusOverflow),
        reason: "limit".into(),
        repair_hint: "reduce",
    };
    format!(
        "{}|{domain}",
        TypeRefusal::compound_dnf_cross_product("split")
    )
}

pub(super) fn helpers(t: &RustTable, id: TypeId) -> Result<String, Box<dyn Error>> {
    use zed_types::{
        Dnf, EmptyEngine, FloatKind, FloatSet, MatchTracker, PatArena, PatNode, PayloadExpr,
        TypeWitness,
    };
    let a = &t.arena;
    let d = Dnf::empty().union(zed_types::normalize_dnf(a, id)?);
    let empty = EmptyEngine::new(a).is_dnf_empty(d)?;
    let payload = PayloadExpr::Pos(id).union(PayloadExpr::Pos(a.bool_ty));
    let floats = FloatSet::empty().union(FloatSet::full(FloatKind::F64));
    let scalar = |tr: MatchTracker| tr.fast_scalar_carrier().map_or(-1, |c| c as i32);
    let tr = MatchTracker::new(&mut a.clone(), id)?;
    let mut pats = PatArena::new();
    let pat = pats.alloc(PatNode::Exact(id));
    let Some(PatNode::Exact(actual)) = pats.get(pat) else {
        return Err("expected exact pattern".into());
    };
    let mut ranges = a.clone();
    let range = ranges.range(id);
    let Some(zed_types::TypeNode::Range { elem, finite }) = ranges.get(range) else {
        return Err("expected range".into());
    };
    let w = TypeWitness::Int(Int::from(i64::from(id.0)));
    Ok(format!(
        "{}|{}{}|{}{}|{},{}|{}:{}|{}|{}",
        u8::from(empty),
        u8::from(payload.clone() == payload),
        u8::from(payload == PayloadExpr::Any),
        floats.ranges.len(),
        u8::from(floats.may_nan),
        scalar(MatchTracker::empty(a)),
        scalar(tr),
        pat.0,
        actual.0,
        zed_types::format_witness(a, &t.interner, &w),
        format_args!("{}:{}", elem.0, u8::from(*finite))
    ))
}
