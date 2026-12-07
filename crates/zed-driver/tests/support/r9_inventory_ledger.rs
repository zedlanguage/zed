//! Shared post-bootstrap Rust-vs-Zed parity ledger parser and validator used by
//! both `r9_rust_zed_inventory.rs` and `r9_rust_zed_inventory_scaling.rs`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

pub const VALID_CLASSES: &[&str] = &[
    "PARITY_COMPLETE_R8_01",
    "POST_R8_SEALED_PORT_NOW",
    "POST_R8_INFLIGHT_PORT_NEXT",
    "HOST_ONLY_INFRA",
];

#[derive(Debug, Clone)]
pub struct CrateRollupRow {
    pub files: usize,
    pub loc: usize,
    pub parity: usize,
    pub sealed: usize,
    pub inflight: usize,
    pub host_only: usize,
}

#[derive(Debug, Clone)]
pub struct ManifestRow {
    pub crate_name: String,
    pub path: String,
    pub loc: usize,
    pub class_name: String,
    pub target: String,
}

#[derive(Debug)]
pub struct ParsedLedger {
    pub rollups: BTreeMap<String, CrateRollupRow>,
    pub inflight_prefixes: Vec<String>,
    pub manifest: Vec<ManifestRow>,
}

pub fn strip_backticks(s: &str) -> &str {
    let t = s.trim();
    t.strip_prefix('`')
        .and_then(|u| u.strip_suffix('`'))
        .unwrap_or(t)
}

pub fn split_md_cells(line: &str) -> Vec<&str> {
    let trimmed = line.trim();
    let inner = trimmed
        .strip_prefix('|')
        .and_then(|s| s.strip_suffix('|'))
        .unwrap_or(trimmed);
    inner.split('|').map(str::trim).collect()
}

/// Strict path-boundary prefix matcher rejecting empty prefixes and partial directory names.
pub fn prefix_covers(path: &str, prefix: &str) -> bool {
    if prefix.is_empty() {
        return false;
    }
    if prefix.ends_with('/') {
        return path.starts_with(prefix);
    }
    if prefix.ends_with(".rs") {
        return path == prefix;
    }
    path == prefix
        || path
            .strip_prefix(prefix)
            .is_some_and(|rest| rest.starts_with('/') || rest == ".rs")
}

fn parse_rollup_row(
    cells: &[&str],
    out: &mut BTreeMap<String, CrateRollupRow>,
) -> Result<(), String> {
    if cells.len() < 8 {
        return Err(format!("short rollup row: {cells:?}"));
    }
    let cname = strip_backticks(cells[0]).to_owned();
    let row = CrateRollupRow {
        files: cells[1].parse::<usize>().map_err(|e| e.to_string())?,
        loc: cells[2].parse::<usize>().map_err(|e| e.to_string())?,
        parity: cells[3].parse::<usize>().map_err(|e| e.to_string())?,
        sealed: cells[4].parse::<usize>().map_err(|e| e.to_string())?,
        inflight: cells[5].parse::<usize>().map_err(|e| e.to_string())?,
        host_only: cells[6].parse::<usize>().map_err(|e| e.to_string())?,
    };
    if out.insert(cname.clone(), row).is_some() {
        return Err(format!("duplicate rollup crate `{cname}`"));
    }
    Ok(())
}

fn parse_manifest_row(cells: &[&str], out: &mut Vec<ManifestRow>) -> Result<(), String> {
    if cells.len() < 6 {
        return Err(format!("short manifest row: {cells:?}"));
    }
    let class_name = strip_backticks(cells[3]).to_owned();
    if !VALID_CLASSES.contains(&class_name.as_str()) {
        return Err(format!("unknown classification `{class_name}`"));
    }
    out.push(ManifestRow {
        crate_name: strip_backticks(cells[0]).to_owned(),
        path: strip_backticks(cells[1]).to_owned(),
        loc: cells[2].parse::<usize>().map_err(|e| e.to_string())?,
        class_name,
        target: cells[4].trim().to_owned(),
    });
    Ok(())
}

pub fn parse_parity_ledger(md: &str) -> Result<ParsedLedger, String> {
    let mut section = 0u8;
    let mut rollups = BTreeMap::new();
    let mut inflight_prefixes = Vec::new();
    let mut manifest = Vec::new();
    for line in md.lines() {
        let t = line.trim();
        if t.starts_with("### 22-Crate Parity Rollup") {
            section = 1;
            continue;
        }
        if t.starts_with("## 4. Tracked ") {
            section = 4;
            continue;
        }
        if t.starts_with("## 5. Exhaustive Mechanical") {
            section = 5;
            continue;
        }
        if t.starts_with("## ") || t.starts_with("### ") {
            section = 0;
            continue;
        }
        if !t.starts_with('|')
            || t.starts_with("| ---")
            || t.starts_with("| Crate")
            || t.starts_with("| Prefix")
        {
            continue;
        }
        let cells = split_md_cells(t);
        if section == 1 {
            parse_rollup_row(&cells, &mut rollups)?;
        } else if section == 4 && cells.len() >= 4 {
            let prefix = strip_backticks(cells[0]).to_owned();
            if prefix.is_empty() {
                return Err("empty Section 4 inflight prefix".to_owned());
            }
            inflight_prefixes.push(prefix);
        } else if section == 5 {
            parse_manifest_row(&cells, &mut manifest)?;
        }
    }
    Ok(ParsedLedger {
        rollups,
        inflight_prefixes,
        manifest,
    })
}
