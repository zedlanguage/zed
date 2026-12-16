//! Acyclicity, transitive-reduction, ring-membership, and status-monotonicity
//! validators for `docs/plan_dag.md` macro rows and nested module sub-DAGs.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use anyhow::{Context, Result, bail};

use crate::plan_dag::{PlanRow, PlanStatus, RingRow, SubPlanRow, parse_plan_status};
use crate::verify_acyclic;

pub(crate) fn validate_rings(rings: &[RingRow], rows: &[PlanRow]) -> Result<()> {
    if rings.is_empty() {
        return Ok(());
    }
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for ring in rings {
        if !seen.insert(ring.id.as_str()) {
            bail!("duplicate ring id `{}` in `## Rings`", ring.id);
        }
    }
    for row in rows {
        let matched = rings.iter().any(|r| {
            row.id == r.id
                || row.id.strip_prefix(&r.id).is_some_and(|rest| {
                    rest.starts_with('-')
                        || rest.starts_with('.')
                        || rest.starts_with(':')
                        || rest.starts_with('_')
                })
        });
        if !matched {
            bail!(
                "plan_dag row `{}` does not match any ring declared in `## Rings`",
                row.id
            );
        }
    }
    Ok(())
}

fn check_redundant_edges<'a>(
    context_label: &str,
    node_id: &str,
    needs: &'a [String],
    ancestors: &BTreeMap<&'a str, BTreeSet<&'a str>>,
) -> Result<BTreeSet<&'a str>> {
    let mut set = BTreeSet::new();
    let mut seen_direct = BTreeSet::new();
    for need in needs {
        if !seen_direct.insert(need.as_str()) {
            bail!(
                "redundant edge in {context_label}: `{node_id}` lists duplicate prerequisite `{need}`"
            );
        }
        set.insert(need.as_str());
        if let Some(sub) = ancestors.get(need.as_str()) {
            set.extend(sub.iter().copied());
        }
    }
    for need in needs {
        for other in needs {
            if other != need
                && ancestors
                    .get(other.as_str())
                    .is_some_and(|anc| anc.contains(need.as_str()))
            {
                bail!(
                    "redundant edge in {context_label}: `{node_id}` needs `{need}`, already implied through `{other}`"
                );
            }
        }
    }
    Ok(set)
}

fn check_status_prerequisites(
    node_label: &str,
    status: PlanStatus,
    needs: &[String],
    status_of: impl Fn(&str) -> PlanStatus,
) -> Result<()> {
    if status == PlanStatus::Done {
        for need in needs {
            if status_of(need) != PlanStatus::Done {
                bail!("{node_label} is marked Done but prerequisite `{need}` is not Done");
            }
        }
    } else if status == PlanStatus::Verified {
        for need in needs {
            let need_st = status_of(need);
            if need_st != PlanStatus::Done && need_st != PlanStatus::Verified {
                bail!(
                    "{node_label} is marked Verified but prerequisite `{need}` is neither Done nor Verified"
                );
            }
        }
    }
    Ok(())
}

pub(crate) fn validate_plan_rows(rows: &[PlanRow]) -> Result<()> {
    let mut by_id: BTreeMap<&str, &PlanRow> = BTreeMap::new();
    let mut edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for row in rows {
        if by_id.insert(row.id.as_str(), row).is_some() {
            bail!("duplicate plan_dag row id `{}`", row.id);
        }
        edges.insert(row.id.clone(), row.needs.clone());
    }
    for row in rows {
        for need in &row.needs {
            if !by_id.contains_key(need.as_str()) {
                bail!("plan_dag row `{}` needs unknown id `{need}`", row.id);
            }
        }
    }
    verify_acyclic(&edges).context("docs/plan_dag.md contains a cycle")?;

    let mut order: Vec<&str> = rows.iter().map(|r| r.id.as_str()).collect();
    order.sort_by_key(|id| by_id[id].level);
    let mut ancestors: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();

    for id in order {
        let row = by_id[id];
        let mut expected_level = 0i32;
        for n in &row.needs {
            let next = by_id[n.as_str()]
                .level
                .checked_add(1)
                .with_context(|| format!("plan_dag row `{}` level overflow from `{n}`", row.id))?;
            expected_level = expected_level.max(next);
        }
        if row.level != expected_level {
            bail!(
                "plan_dag row `{}` has level {}, expected {} from its needs",
                row.id,
                row.level,
                expected_level
            );
        }
        let anc = check_redundant_edges("plan_dag.md", &row.id, &row.needs, &ancestors)?;
        check_status_prerequisites(
            &format!("plan_dag row `{}`", row.id),
            parse_plan_status(&row.title),
            &row.needs,
            |need| parse_plan_status(&by_id[need].title),
        )?;
        ancestors.insert(id, anc);
    }
    Ok(())
}

pub(crate) fn validate_sub_plan_rows(rows: &[PlanRow], sub_rows: &[SubPlanRow]) -> Result<()> {
    let parent_by_id: BTreeMap<&str, &PlanRow> = rows.iter().map(|r| (r.id.as_str(), r)).collect();
    let mut grouped: BTreeMap<&str, Vec<&SubPlanRow>> = BTreeMap::new();
    let mut seen: BTreeSet<(&str, &str)> = BTreeSet::new();

    for sub in sub_rows {
        if !parent_by_id.contains_key(sub.parent.as_str()) {
            bail!(
                "module sub-DAG row `{}/{}` references unknown parent `{}`",
                sub.parent,
                sub.id,
                sub.parent
            );
        }
        if !seen.insert((sub.parent.as_str(), sub.id.as_str())) {
            bail!("duplicate module sub-DAG id `{}/{}`", sub.parent, sub.id);
        }
        grouped.entry(sub.parent.as_str()).or_default().push(sub);
    }
    for (parent_id, group) in grouped {
        validate_single_sub_dag(parent_by_id[parent_id], &group)?;
    }
    Ok(())
}

struct SubDagIndex<'a> {
    by_id: BTreeMap<&'a str, &'a SubPlanRow>,
    dependents: BTreeMap<&'a str, Vec<&'a str>>,
    in_deg: BTreeMap<&'a str, usize>,
}

fn build_sub_dag_index<'a>(parent_id: &str, group: &[&'a SubPlanRow]) -> Result<SubDagIndex<'a>> {
    let by_id: BTreeMap<&str, &SubPlanRow> = group.iter().map(|s| (s.id.as_str(), *s)).collect();
    let mut edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut dependents: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut in_deg: BTreeMap<&str, usize> = BTreeMap::new();

    for &sub in group {
        in_deg.insert(sub.id.as_str(), sub.needs.len());
        for need in &sub.needs {
            if need == &sub.id {
                bail!("self-loop in module sub-DAG `{parent_id}`: `{}`", sub.id);
            }
            if !by_id.contains_key(need.as_str()) {
                bail!(
                    "module sub-DAG `{parent_id}/{}` needs unknown intra-parent id `{need}`",
                    sub.id
                );
            }
            dependents
                .entry(need.as_str())
                .or_default()
                .push(sub.id.as_str());
        }
        edges.insert(sub.id.clone(), sub.needs.clone());
    }
    verify_acyclic(&edges)
        .with_context(|| format!("module sub-DAG `{parent_id}` contains a cycle"))?;
    Ok(SubDagIndex {
        by_id,
        dependents,
        in_deg,
    })
}

fn check_sub_parent_status(
    parent_id: &str,
    parent_status: PlanStatus,
    sub_id: &str,
    status: PlanStatus,
) -> Result<()> {
    if parent_status == PlanStatus::Done && status != PlanStatus::Done {
        bail!(
            "module sub-DAG `{parent_id}/{sub_id}` is not Done while parent `{parent_id}` is Done"
        );
    }
    if parent_status == PlanStatus::Verified
        && status != PlanStatus::Done
        && status != PlanStatus::Verified
    {
        bail!(
            "module sub-DAG `{parent_id}/{sub_id}` is neither Done nor Verified while parent `{parent_id}` is Verified"
        );
    }
    Ok(())
}

fn validate_single_sub_dag(parent: &PlanRow, group: &[&SubPlanRow]) -> Result<()> {
    let parent_id = parent.id.as_str();
    let parent_status = parse_plan_status(&parent.title);
    let mut idx = build_sub_dag_index(parent_id, group)?;

    let mut queue: VecDeque<&str> = idx
        .in_deg
        .iter()
        .filter_map(|(&id, &deg)| (deg == 0).then_some(id))
        .collect();
    let mut ancestors: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let ctx_label = format!("module sub-DAG `{parent_id}`");

    while let Some(id) = queue.pop_front() {
        let sub = idx.by_id[id];
        let anc = check_redundant_edges(&ctx_label, id, &sub.needs, &ancestors)?;
        let status = parse_plan_status(&sub.title);
        check_sub_parent_status(parent_id, parent_status, id, status)?;
        check_status_prerequisites(
            &format!("module sub-DAG `{parent_id}/{id}`"),
            status,
            &sub.needs,
            |need| parse_plan_status(&idx.by_id[need].title),
        )?;
        ancestors.insert(id, anc);
        if let Some(deps) = idx.dependents.get(id) {
            for &dep in deps {
                if let Some(d) = idx.in_deg.get_mut(dep) {
                    *d -= 1;
                    if *d == 0 {
                        queue.push_back(dep);
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn check_redundant_edges_rejects_duplicate_direct_needs() {
    let ancestors: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let needs = vec!["A".to_owned(), "A".to_owned()];
    let res = check_redundant_edges("docs/plan_dag.md", "B", &needs, &ancestors);
    assert!(
        res.is_err(),
        "duplicate direct prerequisite `A, A` must be rejected as redundant"
    );
}
