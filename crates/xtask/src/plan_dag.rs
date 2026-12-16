//! Parser and summary model for `docs/plan_dag.md`, including macro rows
//! (`## Items by level`), optional rings (`## Rings`), and nested module
//! sub-DAGs (`## Module sub-DAGs`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context, Result, bail};

use crate::plan_dag_validate::{validate_plan_rows, validate_rings, validate_sub_plan_rows};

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

/// Parsed row from the optional `## Rings` (`## Layers` / `## Phases`) table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RingRow {
    pub(crate) id: String,
    pub(crate) name: String,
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
    let mut bs = 0usize;
    for ch in line.chars() {
        if ch == '\\' {
            bs += 1;
            continue;
        }
        if ch == '|' && bs % 2 == 1 {
            for _ in 0..bs / 2 {
                cur.push('\\');
            }
            cur.push('|');
            bs = 0;
            continue;
        }
        for _ in 0..bs {
            cur.push('\\');
        }
        bs = 0;
        if ch == '|' {
            parts.push(std::mem::take(&mut cur));
        } else {
            cur.push(ch);
        }
    }
    for _ in 0..bs {
        cur.push('\\');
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

pub(crate) fn parse_rings(markdown: &str) -> Vec<RingRow> {
    let lines: Vec<&str> = markdown.lines().collect();
    let Some(start) = lines.iter().position(|l| {
        let lower = l.trim_start().to_ascii_lowercase();
        lower.starts_with("## rings")
            || lower.starts_with("## layers")
            || lower.starts_with("## phases")
    }) else {
        return Vec::new();
    };
    let mut rings = Vec::new();
    for line in &lines[start + 1..] {
        if line.starts_with("## ") {
            break;
        }
        if !line.starts_with('|') {
            continue;
        }
        let cols = split_unescaped_pipes(line);
        if cols.len() < 4 {
            continue;
        }
        let id = cols[1].trim();
        let lower_id = id.to_ascii_lowercase();
        if id.is_empty()
            || id.chars().all(|c| c == '-')
            || matches!(lower_id.as_str(), "ring" | "layer" | "phase" | "id")
        {
            continue;
        }
        let name = cols[2..cols.len() - 1].join("|").trim().to_owned();
        rings.push(RingRow {
            id: id.to_owned(),
            name: if name.is_empty() { id.to_owned() } else { name },
        });
    }
    rings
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
    let rings = parse_rings(&text);
    let rows = parse_plan_dag(&text)?;
    if rows.is_empty() {
        bail!("docs/plan_dag.md parsed 0 rows");
    }
    validate_rings(&rings, &rows)?;
    validate_plan_rows(&rows)?;
    let sub_rows = parse_sub_plan_dag(&text)?;
    validate_sub_plan_rows(&rows, &sub_rows)?;
    Ok(summarize_plan_rows(&rows, &sub_rows))
}
