//! Execute instrumented kernel terms with isolated, committed coverage events.
#![forbid(unsafe_code)]
use super::{
    CoverArgs,
    probes::{Site, instrument},
};
use crate::info_and_test::harness;
use anyhow::{Context, Result};
use serde_json::json;
use std::{collections::BTreeMap, fmt::Write};
use zed_kernel::{MemoryPorts, Value};

pub(super) fn run(args: CoverArgs) -> Result<String> {
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let label = args.file.display().to_string();
    let harness::Suite {
        mut unit,
        rows,
        source_len,
        origins,
    } = harness::open(&args.file, mode, true)?;
    let port = unit.interner.intern("<coverage>");
    let (arena, mut sites) = instrument(&unit, source_len, port)?;
    remap(&mut sites, unit.file_id, origins, &label);
    let arity = zed_driver::entry_arity(&unit, false);
    let mut calls = Vec::new();
    for row in &rows {
        for name in row.names {
            calls.push((name, vec![]));
        }
    }
    if calls.is_empty()
        && arity.is_some()
        && let Some(name) = unit.interner.get("main")
    {
        let args = if arity == Some(1) {
            vec![zed_driver::build_kernel_main_args(
                &mut unit.interner,
                &[&label],
            )]
        } else {
            vec![]
        };
        calls.push((name, args));
    }
    let kernel = &mut unit
        .staged
        .elaborated
        .as_mut()
        .context("missing kernel oracle")?
        .kernel;
    kernel.arena = arena;
    let mut ports = MemoryPorts::new();
    ports.add_log(port);
    zed_check::elab::KernelOracle::register_stdio_outputs(&mut ports, &mut unit.interner);
    for (name, values) in calls {
        kernel.eval_call_with_ports(name, &values, &mut ports, &mut unit.interner)?;
    }
    for event in ports.output_entries(port) {
        if let Value::Int(id) = &event.value
            && let Some(idx) = id.to_i64()
        {
            sites[idx as usize].hits += 1;
        }
    }
    let checked = unit.elaborated().context("missing checked ZIR")?;
    let z = &checked.module;
    let count = |m: &zed_zir::ZirModule| {
        m.nodes
            .iter_enumerated()
            .filter(|(_, n)| matches!(n.kind, zed_zir::NodeKind::Gamma { .. }))
            .count()
    };
    let unreachable =
        count(z).saturating_sub(unit.residual().map_or(0, |r| count(&r.residual_module)));
    let atoms = failure_exits(z, &unit.interner);
    render(&label, &sites, &atoms, unreachable, args.json)
}

fn remap(
    sites: &mut [Site],
    file_id: zed_span::FileId,
    origins: Option<harness::Origins>,
    label: &str,
) {
    if let Some((sources, origins)) = origins {
        for site in sites {
            let linked = zed_span::Span::new(
                file_id,
                zed_span::BytePos(site.start_byte),
                zed_span::BytePos(site.end_byte),
            );
            if let Some(span) = origins.get(&linked)
                && let Some(file) = sources.get(span.file)
            {
                site.file = file.name().to_owned();
                site.start_byte = span.start.0;
                site.end_byte = span.end.0;
                site.line = file.line_col(span.start).line;
                site.end_line = file.line_col(span.end).line;
            } else {
                site.file = format!("<linked {label}>");
            }
        }
    }
}

fn failure_exits<'a>(
    z: &zed_zir::ZirModule,
    interner: &'a zed_intern::Interner,
) -> Vec<(&'a str, &'a str)> {
    let mut atoms = Vec::new();
    for (_, func) in z.funcs.iter_enumerated() {
        let mut stack = vec![func.body];
        let owner = interner.resolve_or_empty(func.name);
        while let Some(region) = stack.pop() {
            for node in z
                .regions
                .get(region)
                .into_iter()
                .flat_map(|r| &r.nodes)
                .filter_map(|&id| z.nodes.get(id))
            {
                super::push_child_regions(z, &node.kind, &mut stack);
                let atom = match node.kind {
                    zed_zir::NodeKind::Const(c) => match z.const_val(c) {
                        Some(zed_zir::ConstVal::Atom(a)) => Some(*a),
                        _ => None,
                    },
                    zed_zir::NodeKind::Prim(zed_zir::PrimOp::AtomWrap(a)) => Some(a),
                    _ => None,
                };
                if let Some(a) = atom {
                    atoms.push((owner, interner.resolve_or_empty(a)));
                }
            }
        }
    }
    atoms
}

fn percent(taken: usize, total: usize) -> f64 {
    if total == 0 {
        100.0
    } else {
        100.0 * taken as f64 / total as f64
    }
}

fn render(
    label: &str,
    sites: &[Site],
    atoms: &[(&str, &str)],
    unreachable: usize,
    json_mode: bool,
) -> Result<String> {
    let mut counts = BTreeMap::new();
    let mut branches = 0;
    let mut reached = 0;
    let mut entries = 0;
    let mut called = 0;
    for s in sites {
        let counts = counts.entry(&s.func).or_insert((0, 0, 0));
        if s.kind == "function" {
            counts.0 += s.hits;
            entries += 1;
            called += usize::from(s.hits > 0);
        } else {
            branches += 1;
            counts.2 += 1;
            if s.hits > 0 {
                reached += 1;
                counts.1 += 1;
            }
        }
    }
    let branch_percent = percent(reached, branches);
    let functions = counts.into_iter().map(|(name, (hits, covered, total))| {
        json!({"name": name, "hits": hits, "branches": total, "branch_percent": percent(covered, total)})
    }).collect::<Vec<_>>();
    if json_mode {
        let sites = sites
            .iter()
            .map(|s| {
                let mut record = json!(s);
                record["status"] = json!(if s.hits > 0 { "reached" } else { "uncovered" });
                record["coverage_percent"] = json!(100 * usize::from(s.hits > 0));
                record["detail"] = json!(format!("lines {}-{}", s.line, s.end_line));
                record
            })
            .collect::<Vec<_>>();
        let failures = atoms
            .iter()
            .map(|(func, atom)| json!({"func":func, "atom":atom}))
            .collect::<Vec<_>>();
        return Ok(json!({"schema":"zedc.cover.v1","file":label,"reached":reached,"unreachable":unreachable,
            "uncovered":branches-reached,"branch_percent":branch_percent,"function_percent":percent(called,entries),
            "functions":functions,"sites":sites,"failure_exits":failures}).to_string());
    }
    let mut out = format!(
        "cover {label}: branches {reached}/{branches} ({branch_percent:.2}%), functions {called}/{entries} ({:.2}%)",
        percent(called, entries)
    );
    for f in functions {
        let _ = write!(
            out,
            "\n  {}: branch coverage {}%",
            f["name"], f["branch_percent"]
        );
    }
    for s in sites {
        let _ = write!(
            out,
            "\n  {} {}[{}] lines {}-{}: {} hits",
            s.func, s.kind, s.arm, s.line, s.end_line, s.hits
        );
    }
    for (func, atom) in atoms {
        let _ = write!(out, "\n  [failure-exit] {func} -> #{atom}");
    }
    Ok(out)
}
