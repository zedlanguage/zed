//! Function matching, full `EdgeFact` + security-seed signature verification,
//! canonical finite-domain enumeration, deterministic probe generation, and
//! witness formatting for [`crate::mix::equiv`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{ConstVal, FuncId, NodeKind, ZirModule, ZirType};

use crate::bta::BtaSeeds;
use crate::bta::trick_domain::extract_finite_domain;
use crate::mix::equiv::{EquivConfig, EquivalenceMismatch};
use crate::residual_topo::push_child_regions;

pub(crate) fn match_module_funcs(
    before: &ZirModule,
    after: &ZirModule,
    scope_func: Option<&str>,
    interner: &Interner,
) -> Result<Vec<(String, FuncId, FuncId)>, EquivalenceMismatch> {
    let b_map = index_unique_funcs("before", before, interner)?;
    let a_map = index_unique_funcs("after", after, interner)?;
    if let Some(target) = scope_func {
        let Some(&bf) = b_map.get(target) else {
            return Err(missing_fn(target, "before"));
        };
        let Some(&af) = a_map.get(target) else {
            return Err(missing_fn(target, "after"));
        };
        return Ok(vec![(target.to_owned(), bf, af)]);
    }
    let mut extra_after: Vec<String> = a_map
        .keys()
        .filter(|k| !b_map.contains_key(k.as_str()))
        .cloned()
        .collect();
    extra_after.sort();
    if let Some(func_name) = extra_after.into_iter().next() {
        return Err(missing_fn(&func_name, "before"));
    }
    let mut names: Vec<String> = b_map.keys().cloned().collect();
    names.sort();
    let mut pairs = Vec::with_capacity(names.len());
    for name in names {
        let bf = b_map[&name];
        let Some(&af) = a_map.get(&name) else {
            return Err(missing_fn(&name, "after"));
        };
        pairs.push((name, bf, af));
    }
    Ok(pairs)
}

fn missing_fn(func_name: &str, missing_side: &'static str) -> EquivalenceMismatch {
    EquivalenceMismatch::MissingFunction {
        func_name: func_name.to_owned(),
        missing_side,
    }
}

fn sig_err(func_name: &str, reason: impl Into<String>) -> EquivalenceMismatch {
    EquivalenceMismatch::SignatureMismatch {
        func_name: func_name.to_owned(),
        reason: reason.into(),
    }
}

fn index_unique_funcs(
    side: &'static str,
    module: &ZirModule,
    interner: &Interner,
) -> Result<FastHashMap<String, FuncId>, EquivalenceMismatch> {
    let mut map: FastHashMap<String, FuncId> = FastHashMap::default();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        let name = match interner.resolve(fdef.name) {
            Some(s) => s.to_owned(),
            None => format!("f{}", fid.0),
        };
        if map.insert(name.clone(), fid).is_some() {
            return Err(EquivalenceMismatch::CompilationFailed {
                side,
                reason: format!("duplicate function name `{name}`"),
            });
        }
    }
    Ok(map)
}

pub(crate) fn check_signatures(
    name: &str,
    before: &ZirModule,
    before_seeds: &BtaSeeds,
    bf: FuncId,
    after: &ZirModule,
    after_seeds: &BtaSeeds,
    af: FuncId,
) -> Result<(), EquivalenceMismatch> {
    let breg = before
        .funcs
        .get(bf)
        .and_then(|f| before.regions.get(f.body));
    let areg = after.funcs.get(af).and_then(|f| after.regions.get(f.body));
    let (Some(br), Some(ar)) = (breg, areg) else {
        return Err(sig_err(name, "missing function body region"));
    };
    if br.params.len() != ar.params.len() || br.results.len() != ar.results.len() {
        return Err(sig_err(
            name,
            format!(
                "arity changed ({}->{} vs {}->{})",
                br.params.len(),
                br.results.len(),
                ar.params.len(),
                ar.results.len()
            ),
        ));
    }
    if before_seeds.cryptosafe_funcs.contains(&bf) != after_seeds.cryptosafe_funcs.contains(&af) {
        return Err(sig_err(name, "@cryptosafe isolation annotation changed"));
    }
    check_param_facts(
        name,
        before,
        before_seeds,
        bf,
        &br.params,
        after,
        after_seeds,
        af,
        &ar.params,
    )?;
    check_result_facts(name, before, &br.results, after, &ar.results)
}

#[expect(
    clippy::too_many_arguments,
    reason = "parameter fact parity compares both modules, seeds, func ids, and parameter value lists"
)]
fn check_param_facts(
    name: &str,
    before: &ZirModule,
    before_seeds: &BtaSeeds,
    bf: FuncId,
    b_params: &[zed_zir::ValueId],
    after: &ZirModule,
    after_seeds: &BtaSeeds,
    af: FuncId,
    a_params: &[zed_zir::ValueId],
) -> Result<(), EquivalenceMismatch> {
    for (idx, (&bp, &ap)) in b_params.iter().zip(a_params.iter()).enumerate() {
        if let (Some(bef), Some(aef)) = (before.edge_fact(bp), after.edge_fact(ap))
            && (bef.ty != aef.ty || bef.domain != aef.domain || bef.purity != aef.purity)
        {
            return Err(sig_err(
                name,
                format!("parameter {idx} type/domain/purity changed"),
            ));
        }
        let slot = u32::try_from(idx).unwrap_or(u32::MAX);
        if before_seeds.secret_params.contains(&(bf, slot))
            != after_seeds.secret_params.contains(&(af, slot))
            || before_seeds.untrusted_params.contains(&(bf, slot))
                != after_seeds.untrusted_params.contains(&(af, slot))
        {
            return Err(sig_err(
                name,
                format!("parameter {idx} security classification changed"),
            ));
        }
    }
    Ok(())
}

fn check_result_facts(
    name: &str,
    before: &ZirModule,
    b_results: &[zed_zir::ValueId],
    after: &ZirModule,
    a_results: &[zed_zir::ValueId],
) -> Result<(), EquivalenceMismatch> {
    for (idx, (&brv, &arv)) in b_results.iter().zip(a_results.iter()).enumerate() {
        if let (Some(bef), Some(aef)) = (before.edge_fact(brv), after.edge_fact(arv))
            && (bef.ty != aef.ty || bef.purity != aef.purity)
        {
            return Err(sig_err(name, format!("result {idx} type/purity changed")));
        }
    }
    Ok(())
}

pub(crate) fn is_pure_func_tree(module: &ZirModule, fid: FuncId) -> bool {
    let Some(fdef) = module.funcs.get(fid) else {
        return false;
    };
    let mut rstack = vec![fdef.body];
    while let Some(rid) = rstack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            if matches!(node.kind, NodeKind::PortCall { .. }) {
                return false;
            }
            push_child_regions(module, node.kind, &mut rstack);
        }
    }
    true
}

pub(crate) fn enumerate_exact_finite_domain(
    module: &ZirModule,
    fid: FuncId,
    interner: &Interner,
    config: &EquivConfig,
) -> Option<Vec<Vec<ConstVal>>> {
    let params = &module.regions.get(module.funcs.get(fid)?.body)?.params;
    if params.is_empty() {
        return Some(vec![Vec::new()]);
    }
    let mut per_param = Vec::with_capacity(params.len());
    let mut total = 1usize;
    for &pvid in params {
        let ef = module.edge_fact(pvid)?;
        let dom = extract_finite_domain(ef, interner, config.max_exhaustive_domain).ok()?;
        total = total.checked_mul(dom.len())?;
        if total > config.max_exhaustive_domain {
            return None;
        }
        per_param.push(dom);
    }
    Some(cartesian_product(&per_param))
}

pub(crate) fn build_probe_inputs(
    module: &ZirModule,
    fid: FuncId,
    config: &EquivConfig,
) -> Vec<Vec<ConstVal>> {
    let Some(reg) = module
        .funcs
        .get(fid)
        .and_then(|f| module.regions.get(f.body))
    else {
        return Vec::new();
    };
    if reg.params.is_empty() {
        return vec![Vec::new()];
    }
    let mut per_param = Vec::with_capacity(reg.params.len());
    for &pvid in &reg.params {
        let ty = module.edge_fact(pvid).map(|f| &f.ty);
        let vals = match ty {
            Some(ZirType::Bool) => vec![ConstVal::Bool(false), ConstVal::Bool(true)],
            Some(ZirType::Unit) => vec![ConstVal::Unit],
            Some(ZirType::Atom(Some(s))) => vec![ConstVal::Atom(*s)],
            Some(ZirType::Int) | Some(ZirType::Unknown) | None => config
                .probe_ints
                .iter()
                .take(4)
                .map(|&n| ConstVal::Int(Int::from(n)))
                .collect(),
            _ => return Vec::new(),
        };
        per_param.push(vals);
    }
    let mut out = cartesian_product(&per_param);
    out.truncate(config.max_exhaustive_domain.max(1));
    out
}

fn cartesian_product(axes: &[Vec<ConstVal>]) -> Vec<Vec<ConstVal>> {
    let mut acc: Vec<Vec<ConstVal>> = vec![Vec::with_capacity(axes.len())];
    for axis in axes {
        let mut next = Vec::with_capacity(acc.len().saturating_mul(axis.len()));
        for prefix in &acc {
            for item in axis {
                let mut row = prefix.clone();
                row.push(item.clone());
                next.push(row);
            }
        }
        acc = next;
    }
    acc
}

/// Formats a [`ConstVal`] into a concise deterministic diagnostic string.
#[must_use]
pub fn format_const_witness(val: &ConstVal, interner: &Interner) -> String {
    match val {
        ConstVal::Unit => "()".to_owned(),
        ConstVal::Bool(b) => b.to_string(),
        ConstVal::Int(n) => n.to_string(),
        ConstVal::Rat(r) => r.to_string(),
        ConstVal::F64(f) => f.get().to_string(),
        ConstVal::F32(f) => f.get().to_string(),
        ConstVal::Str(s) => format!("{s:?}"),
        ConstVal::Bytes(b) => format!("Bytes(len={})", b.len()),
        ConstVal::Atom(s) => format!("#{}", interner.resolve(*s).unwrap_or("atom")),
    }
}
