//! Runtime branch/failure-site coverage auditing (`zedc cover`) and linear
//! call-graph port/capability auditing (`zedc ports`) (`R9-04c` `A9`, `design/06-01 §1.3`).

#![forbid(unsafe_code)]

mod probes;
mod runtime;
use std::collections::VecDeque;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use clap::Args;
use zed_driver::{JsonWriter, PackageConfig, compile_workspace_file};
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
pub(crate) struct PortAuditEntry {
    port: String,
    op: &'static str,
    shortest_path: Vec<String>,
}

/// Executes `zedc cover <file> [--json] [--dot-assign]`.
pub(crate) fn cmd_cover(args: CoverArgs) -> Result<String> {
    runtime::run(args)
}

pub(crate) fn push_child_regions(module: &ZirModule, kind: &NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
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

/// Executes `zedc ports <file> [--json] [--dot-assign]`.
pub(crate) fn cmd_ports(args: PortsArgs) -> Result<String> {
    let mode = crate::syntax_mode_flag(args.dot_assign);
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

pub use probes::bench_cover_probes;
