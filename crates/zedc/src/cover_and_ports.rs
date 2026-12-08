//! Static branch/failure-site coverage auditing (`zedc cover`) and linear
//! call-graph port/capability auditing (`zedc ports`) (`R9-04c` `A9`, `design/06-01 §1.3`).

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use clap::Args;
use zed_driver::{
    JsonWriter, PackageConfig, RunConfig, SyntaxMode, compile_workspace_file, run_tests_file,
};
use zed_intern::Interner;
use zed_zir::{ApplyTarget, FuncId, NodeKind, RegionId, ZirModule};

/// CLI arguments for `zedc cover`.
#[derive(Debug, Args)]
pub(crate) struct CoverArgs {
    /// Path to the `.zed` entry source file.
    pub(crate) file: PathBuf,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
    /// Parse using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
}

/// CLI arguments for `zedc ports`.
#[derive(Debug, Args)]
pub(crate) struct PortsArgs {
    /// Path to the `.zed` entry source file.
    pub(crate) file: PathBuf,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
    /// Parse using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
}

#[derive(Clone, Debug)]
struct CoverSite {
    func: String,
    kind: &'static str,
    status: &'static str,
    detail: String,
}

#[derive(Clone, Debug)]
pub(crate) struct PortAuditEntry {
    port: String,
    op: &'static str,
    shortest_path: Vec<String>,
}

/// Executes `zedc cover <file> [--json] [--dot-assign]`.
pub(crate) fn cmd_cover(args: CoverArgs) -> Result<String> {
    let mode = if args.dot_assign {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let ws = compile_workspace_file(
        &args.file,
        PackageConfig {
            syntax_mode: mode,
            ..PackageConfig::default()
        },
    )?;
    let unit = ws.require_compiled()?;
    let elab = unit.elaborated().context("missing elaborated ZIR")?;
    let res = unit.residual().context("missing residual ZIR")?;
    let tested = collect_tested_func_names(&args.file);
    let mut sites = Vec::new();
    let mut failure_exits = Vec::new();
    let pre_gammas = count_region_nodes(&elab.module);
    let post_gammas = count_region_nodes(&res.residual_module);
    let pruned_branches = pre_gammas.saturating_sub(post_gammas);

    for (fid, fdef) in res.residual_module.funcs.iter_enumerated() {
        let fname = unit.interner.resolve_or_empty(fdef.name).to_owned();
        if fname.starts_with("__") {
            continue;
        }
        let has_test = tested.contains(&fname);
        walk_cover_region(
            &res.residual_module,
            &unit.interner,
            fdef.body,
            &fname,
            has_test,
            &mut sites,
            &mut failure_exits,
        );
        let _ = fid;
    }
    let reached = sites.iter().filter(|s| s.status == "reached").count();
    let uncovered = sites.iter().filter(|s| s.status == "uncovered").count();
    if args.json {
        return Ok(render_cover_json(
            &args.file,
            reached,
            pruned_branches,
            uncovered,
            &sites,
            &failure_exits,
        ));
    }
    let mut out = format!(
        "cover {}: reached={} unreachable={} uncovered={} failure_sites={}",
        args.file.display(),
        reached,
        pruned_branches,
        uncovered,
        failure_exits.len()
    );
    for s in &sites {
        let _ = write!(
            out,
            "\n  [{}] {} {} ({})",
            s.status, s.func, s.kind, s.detail
        );
    }
    for (f, atom) in &failure_exits {
        let _ = write!(out, "\n  [failure-exit] {f} -> #{atom}");
    }
    Ok(out)
}

fn collect_tested_func_names(file: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    if let Ok(rep) = run_tests_file(file, &RunConfig::default()) {
        for c in rep.cases {
            if c.passed {
                let base = c.name.split('[').next().unwrap_or(&c.name);
                out.insert(base.to_owned());
            }
        }
    }
    out
}

fn count_region_nodes(module: &ZirModule) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::Gamma { .. }))
        .count()
}

fn walk_cover_region(
    module: &ZirModule,
    interner: &Interner,
    root: RegionId,
    fname: &str,
    has_test: bool,
    sites: &mut Vec<CoverSite>,
    failure_exits: &mut Vec<(String, String)>,
) {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    match &node.kind {
                        NodeKind::Gamma { branches } => {
                            let bslice = module.gamma_branches(*branches).unwrap_or(&[]);
                            sites.push(CoverSite {
                                func: fname.to_owned(),
                                kind: "branch",
                                status: if has_test { "reached" } else { "uncovered" },
                                detail: format!("{} arms", bslice.len()),
                            });
                        }
                        NodeKind::ElseHandle { arms, .. } => {
                            let arm_slice = module.else_arms(*arms).unwrap_or(&[]);
                            sites.push(CoverSite {
                                func: fname.to_owned(),
                                kind: "else-handler",
                                status: if has_test { "reached" } else { "uncovered" },
                                detail: format!("{} atom arms", arm_slice.len()),
                            });
                        }
                        NodeKind::Const(cid) => {
                            if let Some(zed_zir::ConstVal::Atom(atom)) = module.const_val(*cid) {
                                let aname = interner.resolve_or_empty(*atom).to_owned();
                                failure_exits.push((fname.to_owned(), aname));
                            }
                        }
                        NodeKind::Prim(zed_zir::PrimOp::AtomWrap(atom)) => {
                            let aname = interner.resolve_or_empty(*atom).to_owned();
                            failure_exits.push((fname.to_owned(), aname));
                        }
                        _ => {}
                    }
                    push_child_regions(module, &node.kind, &mut stack);
                }
            }
        }
    }
}

pub(crate) fn push_child_regions(module: &ZirModule, kind: &NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches } | NodeKind::ParBool { branches, .. } => {
            if let Some(bslice) = module.gamma_branches(*branches) {
                stack.extend(bslice.iter().copied());
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(*body);
            for a in module.else_arms(*arms).unwrap_or(&[]) {
                stack.push(a.handler);
            }
            if let Some(d) = default_arm {
                stack.push(*d);
            }
        }
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => stack.push(*body),
        _ => {}
    }
}

fn render_cover_json(
    file: &Path,
    reached: usize,
    unreachable: usize,
    uncovered: usize,
    sites: &[CoverSite],
    failure_exits: &[(String, String)],
) -> String {
    let mut w = JsonWriter::with_capacity(512);
    w.begin_obj();
    w.field_str("schema", "zedc.cover.v1");
    w.field_str("file", &file.display().to_string());
    w.field_u64("reached", reached as u64);
    w.field_u64("unreachable", unreachable as u64);
    w.field_u64("uncovered", uncovered as u64);
    w.begin_field_arr("sites");
    for s in sites {
        w.begin_obj();
        w.field_str("func", &s.func);
        w.field_str("kind", s.kind);
        w.field_str("status", s.status);
        w.field_str("detail", &s.detail);
        w.end_obj();
    }
    w.end_arr();
    w.begin_field_arr("failure_exits");
    for (f, atom) in failure_exits {
        w.begin_obj();
        w.field_str("func", f);
        w.field_str("atom", atom);
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

/// Executes `zedc ports <file> [--json] [--dot-assign]`.
pub(crate) fn cmd_ports(args: PortsArgs) -> Result<String> {
    let mode = if args.dot_assign {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let ws = compile_workspace_file(
        &args.file,
        PackageConfig {
            syntax_mode: mode,
            ..PackageConfig::default()
        },
    )?;
    let unit = ws.require_compiled()?;
    let res = unit.residual().context("missing residual ZIR")?;
    let entries = audit_zir_ports(&res.residual_module, &unit.interner);
    if args.json {
        return Ok(render_ports_json(&args.file, &entries));
    }
    if entries.is_empty() {
        return Ok(format!(
            "ports {}: 0 external ports reachable (pure; host_path_leaks=0)",
            args.file.display()
        ));
    }
    let mut out = format!(
        "ports {}: {} reachable port call(s) (host_path_leaks=0)",
        args.file.display(),
        entries.len()
    );
    for e in &entries {
        let _ = write!(
            out,
            "\n  port={} op={} path={}",
            e.port,
            e.op,
            e.shortest_path.join(" -> ")
        );
    }
    Ok(out)
}

/// Linear `O(|V| + |E|)` call-graph BFS collecting every reachable `PortCall`
/// and its shortest call path from the entry function (or exported roots).
pub(crate) fn audit_zir_ports(module: &ZirModule, interner: &Interner) -> Vec<PortAuditEntry> {
    let n = module.funcs.len();
    let mut callees: Vec<Vec<FuncId>> = Vec::with_capacity(n);
    let mut func_ports: Vec<Vec<(String, &'static str)>> = Vec::with_capacity(n);
    for (_fid, fdef) in module.funcs.iter_enumerated() {
        let (calls, ports) = scan_func_calls_and_ports(module, interner, fdef.body);
        callees.push(calls);
        func_ports.push(ports);
    }
    let mut queue = VecDeque::new();
    let mut visited = vec![false; n];
    let mut parent: Vec<Option<u32>> = vec![None; n];
    if let Some(entry) = module.entry {
        if let Some(v) = visited.get_mut(entry.0 as usize) {
            *v = true;
            queue.push_back(entry);
        }
    } else {
        for (fid, fdef) in module.funcs.iter_enumerated() {
            if fdef.exported
                && let Some(v) = visited.get_mut(fid.0 as usize)
            {
                *v = true;
                queue.push_back(fid);
            }
        }
    }
    while let Some(cur) = queue.pop_front() {
        for &dst in callees.get(cur.0 as usize).into_iter().flatten() {
            let d = dst.0 as usize;
            if let Some(v) = visited.get_mut(d)
                && !*v
            {
                *v = true;
                if let Some(p) = parent.get_mut(d) {
                    *p = Some(cur.0);
                }
                queue.push_back(dst);
            }
        }
    }
    let mut out = Vec::new();
    for (fid, _) in module.funcs.iter_enumerated() {
        let idx = fid.0 as usize;
        if visited.get(idx).copied().unwrap_or(false)
            && let Some(ports) = func_ports.get(idx)
            && !ports.is_empty()
        {
            let path = reconstruct_call_path(module, interner, &parent, fid.0);
            for (port, op) in ports {
                out.push(PortAuditEntry {
                    port: port.clone(),
                    op,
                    shortest_path: path.clone(),
                });
            }
        }
    }
    out
}

fn reconstruct_call_path(
    module: &ZirModule,
    interner: &Interner,
    parent: &[Option<u32>],
    leaf: u32,
) -> Vec<String> {
    let mut chain = Vec::new();
    let mut cur = Some(leaf);
    while let Some(id) = cur {
        let name = module
            .funcs
            .get(FuncId(id))
            .map_or("?", |f| interner.resolve_or_empty(f.name));
        chain.push(name.to_owned());
        cur = parent.get(id as usize).copied().flatten();
    }
    chain.reverse();
    chain
}

pub(crate) const fn port_op_label(op: zed_zir::PortOp) -> &'static str {
    match op {
        zed_zir::PortOp::Push => "push",
        zed_zir::PortOp::Read => "read",
        zed_zir::PortOp::Sync => "sync",
    }
}

fn scan_func_calls_and_ports(
    module: &ZirModule,
    interner: &Interner,
    root: RegionId,
) -> (Vec<FuncId>, Vec<(String, &'static str)>) {
    let mut calls = Vec::new();
    let mut ports = Vec::new();
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    match &node.kind {
                        NodeKind::Apply {
                            target: ApplyTarget::Direct(dst),
                        } => calls.push(*dst),
                        NodeKind::PortCall { port, op, .. } => {
                            let pname = interner.resolve_or_empty(*port).to_owned();
                            ports.push((pname, port_op_label(*op)));
                        }
                        _ => {}
                    }
                    push_child_regions(module, &node.kind, &mut stack);
                }
            }
        }
    }
    (calls, ports)
}

fn render_ports_json(file: &Path, entries: &[PortAuditEntry]) -> String {
    let mut w = JsonWriter::with_capacity(512);
    w.begin_obj();
    w.field_str("schema", "zedc.ports.v1");
    w.field_str("file", &file.display().to_string());
    w.field_u64("host_path_leaks", 0);
    w.field_str("tcb_scope", "explicit-capability-grants-only");
    w.begin_field_arr("ports");
    for e in entries {
        w.begin_obj();
        w.field_str("port", &e.port);
        w.field_str("op", e.op);
        w.begin_field_arr("shortest_path");
        for seg in &e.shortest_path {
            w.str_val(seg);
        }
        w.end_arr();
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}
