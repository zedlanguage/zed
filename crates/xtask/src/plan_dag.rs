//! Parser and validator for `docs/plan_dag.md`, including both macro rows
//! (`## Items by level`) and nested module sub-DAGs (`## Module sub-DAGs`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;

use anyhow::{Context, Result, bail};

use crate::verify_acyclic;

/// Live execution status extracted from a `docs/plan_dag.md` row title prefix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PlanStatus {
    Done,
    Verified,
    Verifying,
    Active,
    Blocked,
    Waiting,
    Scheduled,
}

/// Summary counts computed from `docs/plan_dag.md`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct PlanSummary {
    pub(crate) total: usize,
    pub(crate) done: usize,
    pub(crate) verified: usize,
    pub(crate) verifying: usize,
    pub(crate) active: usize,
    pub(crate) ready: usize,
    pub(crate) blocked: usize,
    pub(crate) sub_parents: usize,
    pub(crate) sub_total: usize,
    pub(crate) sub_done: usize,
}

/// Parsed row from the `## Items by level` table of `docs/plan_dag.md`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PlanRow {
    pub(crate) level: i32,
    pub(crate) id: String,
    pub(crate) title: String,
    pub(crate) needs: Vec<String>,
}

/// Parsed row from the `## Module sub-DAGs` table of `docs/plan_dag.md`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SubPlanRow {
    pub(crate) parent: String,
    pub(crate) id: String,
    pub(crate) title: String,
    pub(crate) needs: Vec<String>,
}

pub(crate) fn parse_plan_status(title: &str) -> PlanStatus {
    let trimmed = title.trim();
    for (prefix, status) in [
        ("Done", PlanStatus::Done),
        ("Verified", PlanStatus::Verified),
        ("Verifying", PlanStatus::Verifying),
        ("Active", PlanStatus::Active),
        ("Blocked", PlanStatus::Blocked),
        ("Waiting", PlanStatus::Waiting),
        ("Deferred", PlanStatus::Waiting),
    ] {
        if let Some(rest) = trimmed.strip_prefix(prefix) {
            if rest.starts_with(':') {
                return status;
            }
            if let Some(after_bracket) = rest.trim_start().strip_prefix('[')
                && let Some((_, tail)) = after_bracket.split_once(']')
                && tail.starts_with(':')
            {
                return status;
            }
            if status == PlanStatus::Done
                && rest.chars().next().is_some_and(|c| !c.is_alphanumeric())
            {
                return PlanStatus::Done;
            }
        }
    }
    PlanStatus::Scheduled
}

fn split_unescaped_pipes(line: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut chars = line.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\\' && chars.peek() == Some(&'|') {
            let _ = chars.next();
            cur.push('|');
        } else if ch == '|' {
            parts.push(std::mem::take(&mut cur));
        } else {
            cur.push(ch);
        }
    }
    parts.push(cur);
    parts
}

fn parse_needs_cell(raw: &str) -> Vec<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed == "none" {
        Vec::new()
    } else {
        trimmed
            .split(',')
            .map(|s| s.trim().to_owned())
            .filter(|s| !s.is_empty())
            .collect()
    }
}

pub(crate) fn parse_plan_dag(markdown: &str) -> Result<Vec<PlanRow>> {
    let lines: Vec<&str> = markdown.lines().collect();
    let Some(start) = lines
        .iter()
        .position(|l| l.starts_with("## Items by level"))
    else {
        bail!("docs/plan_dag.md missing `## Items by level` section");
    };
    let mut rows = Vec::new();
    for line in &lines[start + 1..] {
        if line.starts_with("## ") {
            break;
        }
        if !line.starts_with('|') {
            continue;
        }
        let cols = split_unescaped_pipes(line);
        if cols.len() < 9 {
            continue;
        }
        let Ok(level) = cols[1].trim().parse::<i32>() else {
            continue;
        };
        let id = cols[2].trim().to_owned();
        let title = cols[3..cols.len() - 5].join("|").trim().to_owned();
        let needs = parse_needs_cell(&cols[cols.len() - 3]);
        rows.push(PlanRow {
            level,
            id,
            title,
            needs,
        });
    }
    Ok(rows)
}

pub(crate) fn parse_sub_plan_dag(markdown: &str) -> Result<Vec<SubPlanRow>> {
    let lines: Vec<&str> = markdown.lines().collect();
    let Some(start) = lines
        .iter()
        .position(|l| l.starts_with("## Module sub-DAGs"))
    else {
        return Ok(Vec::new());
    };
    let mut rows = Vec::new();
    for line in &lines[start + 1..] {
        if line.starts_with("## ") {
            break;
        }
        if !line.starts_with('|') {
            continue;
        }
        let cols = split_unescaped_pipes(line);
        if cols.len() < 7 {
            continue;
        }
        let parent = cols[1].trim();
        let id = cols[2].trim();
        if parent.is_empty()
            || id.is_empty()
            || parent == "Parent"
            || parent.chars().all(|c| c == '-')
        {
            continue;
        }
        let title = cols[3..cols.len() - 3].join("|").trim().to_owned();
        let needs = parse_needs_cell(&cols[cols.len() - 3]);
        rows.push(SubPlanRow {
            parent: parent.to_owned(),
            id: id.to_owned(),
            title,
            needs,
        });
    }
    Ok(rows)
}

pub(crate) fn validate_plan_rows(rows: &[PlanRow]) -> Result<()> {
    let mut by_id: BTreeMap<String, &PlanRow> = BTreeMap::new();
    let mut edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for row in rows {
        if by_id.insert(row.id.clone(), row).is_some() {
            bail!("duplicate plan_dag row id `{}`", row.id);
        }
        edges.insert(row.id.clone(), row.needs.clone());
    }
    for row in rows {
        for need in &row.needs {
            if !by_id.contains_key(need) {
                bail!("plan_dag row `{}` needs unknown id `{need}`", row.id);
            }
        }
    }
    verify_acyclic(&edges).context("docs/plan_dag.md contains a cycle")?;

    let mut ancestors: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut order: Vec<String> = rows.iter().map(|r| r.id.clone()).collect();
    order.sort_by_key(|id| by_id[id].level);

    for id in &order {
        let row = by_id[id];
        let expected_level = if row.needs.is_empty() {
            0
        } else {
            row.needs
                .iter()
                .map(|n| by_id[n].level + 1)
                .max()
                .unwrap_or(0)
        };
        if row.level != expected_level {
            bail!(
                "plan_dag row `{}` has level {}, expected {} from its needs",
                row.id,
                row.level,
                expected_level
            );
        }
        let mut set = BTreeSet::new();
        for need in &row.needs {
            set.insert(need.clone());
            if let Some(sub) = ancestors.get(need) {
                set.extend(sub.iter().cloned());
            }
        }
        for need in &row.needs {
            for other in &row.needs {
                if other != need && ancestors.get(other).is_some_and(|anc| anc.contains(need)) {
                    bail!(
                        "redundant edge in plan_dag.md: `{}` needs `{need}`, already implied through `{other}`",
                        row.id
                    );
                }
            }
        }
        let status = parse_plan_status(&row.title);
        if status == PlanStatus::Done {
            for need in &row.needs {
                if parse_plan_status(&by_id[need].title) != PlanStatus::Done {
                    bail!(
                        "plan_dag row `{}` is marked Done but prerequisite `{need}` is not Done",
                        row.id
                    );
                }
            }
        }
        if status == PlanStatus::Verified {
            for need in &row.needs {
                let need_st = parse_plan_status(&by_id[need].title);
                if need_st != PlanStatus::Done && need_st != PlanStatus::Verified {
                    bail!(
                        "plan_dag row `{}` is marked Verified but prerequisite `{need}` is neither Done nor Verified",
                        row.id
                    );
                }
            }
        }
        ancestors.insert(id.clone(), set);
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

fn validate_single_sub_dag(parent: &PlanRow, group: &[&SubPlanRow]) -> Result<()> {
    let parent_id = parent.id.as_str();
    let parent_status = parse_plan_status(&parent.title);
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

    // Compute exact ancestors in deterministic topological order to reject redundant edges.
    let mut queue: VecDeque<&str> = in_deg
        .iter()
        .filter_map(|(&id, &deg)| (deg == 0).then_some(id))
        .collect();
    let mut ancestors: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();

    while let Some(id) = queue.pop_front() {
        let sub = by_id[id];
        let mut set = BTreeSet::new();
        for need in &sub.needs {
            set.insert(need.as_str());
            if let Some(anc) = ancestors.get(need.as_str()) {
                set.extend(anc.iter().copied());
            }
        }
        for need in &sub.needs {
            for other in &sub.needs {
                if other != need
                    && ancestors
                        .get(other.as_str())
                        .is_some_and(|anc| anc.contains(need.as_str()))
                {
                    bail!(
                        "redundant edge in module sub-DAG `{parent_id}`: `{id}` needs `{need}`, already implied through `{other}`"
                    );
                }
            }
        }
        let status = parse_plan_status(&sub.title);
        if parent_status == PlanStatus::Done && status != PlanStatus::Done {
            bail!(
                "module sub-DAG `{parent_id}/{id}` is not Done while parent `{parent_id}` is Done"
            );
        }
        if parent_status == PlanStatus::Verified
            && status != PlanStatus::Done
            && status != PlanStatus::Verified
        {
            bail!(
                "module sub-DAG `{parent_id}/{id}` is neither Done nor Verified while parent `{parent_id}` is Verified"
            );
        }
        if status == PlanStatus::Done {
            for need in &sub.needs {
                if parse_plan_status(&by_id[need.as_str()].title) != PlanStatus::Done {
                    bail!(
                        "module sub-DAG `{parent_id}/{id}` is marked Done but prerequisite `{need}` is not Done"
                    );
                }
            }
        }
        if status == PlanStatus::Verified {
            for need in &sub.needs {
                let need_st = parse_plan_status(&by_id[need.as_str()].title);
                if need_st != PlanStatus::Done && need_st != PlanStatus::Verified {
                    bail!(
                        "module sub-DAG `{parent_id}/{id}` is marked Verified but prerequisite `{need}` is neither Done nor Verified"
                    );
                }
            }
        }
        ancestors.insert(id, set);
        if let Some(deps) = dependents.get(id) {
            for &dep in deps {
                if let Some(d) = in_deg.get_mut(dep) {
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

pub(crate) fn summarize_plan_rows(rows: &[PlanRow], sub_rows: &[SubPlanRow]) -> PlanSummary {
    let statuses: BTreeMap<&str, PlanStatus> = rows
        .iter()
        .map(|r| (r.id.as_str(), parse_plan_status(&r.title)))
        .collect();
    let sub_parents: BTreeSet<&str> = sub_rows.iter().map(|s| s.parent.as_str()).collect();
    let sub_done = sub_rows
        .iter()
        .filter(|s| parse_plan_status(&s.title) == PlanStatus::Done)
        .count();
    let mut summary = PlanSummary {
        total: rows.len(),
        sub_parents: sub_parents.len(),
        sub_total: sub_rows.len(),
        sub_done,
        ..PlanSummary::default()
    };
    for row in rows {
        match statuses[row.id.as_str()] {
            PlanStatus::Done => summary.done += 1,
            PlanStatus::Verified => summary.verified += 1,
            PlanStatus::Verifying => summary.verifying += 1,
            PlanStatus::Active => summary.active += 1,
            PlanStatus::Blocked => summary.blocked += 1,
            PlanStatus::Waiting => {}
            PlanStatus::Scheduled => {
                if row
                    .needs
                    .iter()
                    .all(|n| statuses.get(n.as_str()) == Some(&PlanStatus::Done))
                {
                    summary.ready += 1;
                }
            }
        }
    }
    summary
}

pub(crate) fn check_plan_dag(root: &Path) -> Result<PlanSummary> {
    let path = root.join("docs/plan_dag.md");
    let text = std::fs::read_to_string(&path)
        .with_context(|| format!("failed to read {}", path.display()))?;
    let rows = parse_plan_dag(&text)?;
    if rows.is_empty() {
        bail!("docs/plan_dag.md parsed 0 rows");
    }
    validate_plan_rows(&rows)?;
    let sub_rows = parse_sub_plan_dag(&text)?;
    validate_sub_plan_rows(&rows, &sub_rows)?;
    Ok(summarize_plan_rows(&rows, &sub_rows))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_and_validates_module_sub_dags_and_rejects_invalid_cases() {
        let md = "# Plan
## Items by level
| Level | Id | Title | Size | Hard | Needs | Files |
|---|---|---|---|---|---|---|
| 0 | R0-01 | Done: root | S | no | none | `a` |
| 1 | R0-02 | Active [w]: child | M | no | R0-01 | `b` |

## Module sub-DAGs
| Parent | Id | Title | Needs | Files |
|---|---|---|---|---|
| R0-01 | id | Done: Copy \\| u32 handle | none | `id.rs` |
| R0-01 | arena | Done: Owning arena | id | `arena.rs` |
| R0-02 | base | Done: Base types | none | `base.rs` |
| R0-02 | mid | Active [w]: Mid pass | base | `mid.rs` |
| R0-02 | top | Top facade | mid | `lib.rs` |
";
        let rows = parse_plan_dag(md).unwrap();
        let subs = parse_sub_plan_dag(md).unwrap();
        assert_eq!(rows.len(), 2);
        assert_eq!(subs.len(), 5);
        assert_eq!(subs[0].title, "Done: Copy | u32 handle");
        assert!(validate_plan_rows(&rows).is_ok());
        assert!(validate_sub_plan_rows(&rows, &subs).is_ok());
        let sum = summarize_plan_rows(&rows, &subs);
        assert_eq!(sum.sub_parents, 2);
        assert_eq!(sum.sub_total, 5);
        assert_eq!(sum.sub_done, 3);

        // Unknown parent rejected.
        assert!(
            validate_sub_plan_rows(
                &rows,
                &[SubPlanRow {
                    parent: "R9-99".to_owned(),
                    id: "x".to_owned(),
                    title: "orphan".to_owned(),
                    needs: vec![],
                }]
            )
            .is_err()
        );

        // Duplicate (Parent, Id) rejected.
        assert!(
            validate_sub_plan_rows(
                &rows,
                &[
                    SubPlanRow {
                        parent: "R0-02".to_owned(),
                        id: "dup".to_owned(),
                        title: "first".to_owned(),
                        needs: vec![],
                    },
                    SubPlanRow {
                        parent: "R0-02".to_owned(),
                        id: "dup".to_owned(),
                        title: "second".to_owned(),
                        needs: vec![],
                    },
                ]
            )
            .is_err()
        );

        // Unknown intra-parent Need rejected.
        assert!(
            validate_sub_plan_rows(
                &rows,
                &[SubPlanRow {
                    parent: "R0-02".to_owned(),
                    id: "a".to_owned(),
                    title: "bad ref".to_owned(),
                    needs: vec!["missing".to_owned()],
                }]
            )
            .is_err()
        );

        // Self-loop rejected.
        assert!(
            validate_sub_plan_rows(
                &rows,
                &[SubPlanRow {
                    parent: "R0-02".to_owned(),
                    id: "a".to_owned(),
                    title: "self".to_owned(),
                    needs: vec!["a".to_owned()],
                }]
            )
            .is_err()
        );

        // Cycle inside sub-DAG rejected.
        assert!(
            validate_sub_plan_rows(
                &rows,
                &[
                    SubPlanRow {
                        parent: "R0-02".to_owned(),
                        id: "a".to_owned(),
                        title: "a".to_owned(),
                        needs: vec!["b".to_owned()],
                    },
                    SubPlanRow {
                        parent: "R0-02".to_owned(),
                        id: "b".to_owned(),
                        title: "b".to_owned(),
                        needs: vec!["a".to_owned()],
                    },
                ]
            )
            .is_err()
        );

        // Redundant intra-parent edge rejected.
        assert!(
            validate_sub_plan_rows(
                &rows,
                &[
                    SubPlanRow {
                        parent: "R0-02".to_owned(),
                        id: "a".to_owned(),
                        title: "Done: a".to_owned(),
                        needs: vec![],
                    },
                    SubPlanRow {
                        parent: "R0-02".to_owned(),
                        id: "b".to_owned(),
                        title: "Done: b".to_owned(),
                        needs: vec!["a".to_owned()],
                    },
                    SubPlanRow {
                        parent: "R0-02".to_owned(),
                        id: "c".to_owned(),
                        title: "c".to_owned(),
                        needs: vec!["a".to_owned(), "b".to_owned()],
                    },
                ]
            )
            .is_err()
        );

        // Done sub-node before prerequisite Done rejected.
        assert!(
            validate_sub_plan_rows(
                &rows,
                &[
                    SubPlanRow {
                        parent: "R0-02".to_owned(),
                        id: "a".to_owned(),
                        title: "Active [w]: a".to_owned(),
                        needs: vec![],
                    },
                    SubPlanRow {
                        parent: "R0-02".to_owned(),
                        id: "b".to_owned(),
                        title: "Done: b".to_owned(),
                        needs: vec!["a".to_owned()],
                    },
                ]
            )
            .is_err()
        );

        // Non-Done sub-node inside a Done parent rejected.
        assert!(
            validate_sub_plan_rows(
                &rows,
                &[SubPlanRow {
                    parent: "R0-01".to_owned(),
                    id: "a".to_owned(),
                    title: "Active [w]: still open".to_owned(),
                    needs: vec![],
                }]
            )
            .is_err()
        );

        // Verified status parsing, summary count, and prerequisite checks.
        assert_eq!(parse_plan_status("Verified: queued"), PlanStatus::Verified);
        let ver_rows = vec![
            PlanRow {
                level: 0,
                id: "R0-01".to_owned(),
                title: "Done: root".to_owned(),
                needs: vec![],
            },
            PlanRow {
                level: 1,
                id: "R0-02".to_owned(),
                title: "Verified: queued to land".to_owned(),
                needs: vec!["R0-01".to_owned()],
            },
        ];
        assert!(validate_plan_rows(&ver_rows).is_ok());
        assert_eq!(summarize_plan_rows(&ver_rows, &[]).verified, 1);
        assert!(
            validate_sub_plan_rows(
                &ver_rows,
                &[
                    SubPlanRow {
                        parent: "R0-02".to_owned(),
                        id: "a".to_owned(),
                        title: "Done: ok".to_owned(),
                        needs: vec![],
                    },
                    SubPlanRow {
                        parent: "R0-02".to_owned(),
                        id: "b".to_owned(),
                        title: "Verified: ok".to_owned(),
                        needs: vec!["a".to_owned()],
                    },
                ]
            )
            .is_ok()
        );
        // Active sub-node inside Verified parent rejected.
        assert!(
            validate_sub_plan_rows(
                &ver_rows,
                &[SubPlanRow {
                    parent: "R0-02".to_owned(),
                    id: "a".to_owned(),
                    title: "Active [w]: unfinished".to_owned(),
                    needs: vec![],
                }]
            )
            .is_err()
        );
    }
}
