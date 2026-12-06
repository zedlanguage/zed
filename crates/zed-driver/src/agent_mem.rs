//! Static memory, representation, and Perceus RC plan projection (`zedc mem`)
//! directly over `zed-zir::ZirModule` and `zed-zir::ModuleRcPlan`.

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use zed_intern::Interner;
use zed_zir::{
    AliasClass, FuncId, ModuleRcPlan, NodeKind, OwnershipMode, RcOp, RegionId, ValueRepr, ZirModule,
};

use crate::agent_json::{JsonWriter, hash_source_hex};
use crate::diag_bridge::DiagFormat;
use crate::pipeline::{CompileConfig, compile_source};
use crate::prelude::PRELUDE_MANGLE_PREFIX;
use crate::unit_link::compile_workspace_file;
use crate::workspace_loader::PackageConfig;
use crate::{DriverError, io_err};

/// Tallied Perceus RC and reuse operations for one function or module.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RcOpCounts {
    /// Reference-count increment (`RcOp::Dup`) count.
    pub dup: usize,
    /// Reference-count decrement (`RcOp::Drop`) count.
    pub drop: usize,
    /// Perceus in-place reuse (`RcOp::TryReuse`) count.
    pub try_reuse: usize,
    /// Outcome-conditioned argument restitution edge count (`§2.4.1`).
    pub restitute: usize,
    /// Dying-aggregate field take (`DismantleTake`, `§2.4.2`) count.
    pub dismantle_take: usize,
    /// Residual-shell drop (`DropResidual`, `§2.4.2`) count.
    pub drop_residual: usize,
}

impl RcOpCounts {
    fn add_assign(&mut self, other: Self) {
        self.dup += other.dup;
        self.drop += other.drop;
        self.try_reuse += other.try_reuse;
        self.restitute += other.restitute;
        self.dismantle_take += other.dismantle_take;
        self.drop_residual += other.drop_residual;
    }
}

/// Value representation breakdown from `ZirModule::edge_facts`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReprCounts {
    /// Total SSA values owned by the function/module.
    pub total: usize,
    /// Unboxed immediate scalars requiring zero reference counting.
    pub unboxed_scalar: usize,
    /// Heap-allocated reference-counted values.
    pub heap_rc: usize,
    /// Tagged union / mixed values that may hold a heap object.
    pub mixed: usize,
}

impl ReprCounts {
    fn add_assign(&mut self, other: Self) {
        self.total += other.total;
        self.unboxed_scalar += other.unboxed_scalar;
        self.heap_rc += other.heap_rc;
        self.mixed += other.mixed;
    }
}

/// Static alias-class breakdown from `ModuleRcPlan::inferred_alias`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AliasCounts {
    /// Proven uniquely owned values (`AliasClass::Unique`).
    pub unique: usize,
    /// Potentially shared values (`AliasClass::Shared`).
    pub shared: usize,
    /// Borrowed values (`AliasClass::Borrowed`).
    pub borrowed: usize,
    /// Region-scoped values (`AliasClass::Region`).
    pub region: usize,
    /// Unrefined values (`AliasClass::Unknown`).
    pub unknown: usize,
}

impl AliasCounts {
    fn add_assign(&mut self, other: Self) {
        self.unique += other.unique;
        self.shared += other.shared;
        self.borrowed += other.borrowed;
        self.region += other.region;
        self.unknown += other.unknown;
    }
}

/// Per-function RC and representation projection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FuncMemSummary {
    /// Numeric [`FuncId`] index in `ZirModule`.
    pub func_id: u32,
    /// Surface function name.
    pub name: String,
    /// `true` if publicly exported.
    pub exported: bool,
    /// `true` if designated module entry function.
    pub is_entry: bool,
    /// `true` if demand-linked from the embedded standard prelude.
    pub is_prelude: bool,
    /// Number of RVSDG regions belonging to this function.
    pub region_count: usize,
    /// Number of owned parameters inferred by borrow inference.
    pub owned_params: usize,
    /// Number of borrowed parameters inferred by borrow inference.
    pub borrowed_params: usize,
    /// Value representation counts.
    pub reprs: ReprCounts,
    /// Alias-class counts across values in this function.
    pub aliases: AliasCounts,
    /// Perceus RC and reuse operation counts.
    pub rc_ops: RcOpCounts,
}

/// Complete module-level memory and Perceus RC plan projection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemReport {
    /// Logical source file path/name.
    pub file: String,
    /// Exact BLAKE3 hex digest of the canonical `.zed` file.
    pub unit_hash: String,
    /// Total functions analyzed (including entry/prelude).
    pub func_count: usize,
    /// Aggregate value representation counts across all functions.
    pub total_reprs: ReprCounts,
    /// Aggregate alias-class counts across all functions.
    pub total_aliases: AliasCounts,
    /// Aggregate Perceus RC operation counts across all functions.
    pub total_rc_ops: RcOpCounts,
    /// Per-function summaries in canonical `FuncId` order.
    pub functions: Vec<FuncMemSummary>,
}

/// Compiles `path` (using multi-unit workspace linking when needed) and
/// projects its residual [`ModuleRcPlan`] into a [`MemReport`].
pub fn mem_report_file(path: &Path) -> Result<MemReport, DriverError> {
    let source = fs::read_to_string(path).map_err(io_err)?;
    let label = path.display().to_string();
    let ws = compile_workspace_file(path, PackageConfig::default())?;
    let unit = ws.require_compiled()?;
    let res = unit.residual().ok_or(DriverError::MissingEntry)?;
    Ok(project_module_rc_plan(
        &label,
        &source,
        &res.residual_module,
        &res.residual_rc_plan,
        &unit.interner,
    ))
}

/// Compiles `source` and projects its residual [`ModuleRcPlan`] into a [`MemReport`].
pub fn mem_report_source(file_name: &str, source: &str) -> Result<MemReport, DriverError> {
    let unit = compile_source(file_name, source, CompileConfig::default())?;
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(DiagFormat::Plain),
        });
    }
    let res = unit.residual().ok_or(DriverError::MissingEntry)?;
    Ok(project_module_rc_plan(
        file_name,
        source,
        &res.residual_module,
        &res.residual_rc_plan,
        &unit.interner,
    ))
}

/// Pure projection from an already-compiled [`ZirModule`] and [`ModuleRcPlan`].
#[must_use]
pub fn project_module_rc_plan(
    file_name: &str,
    source: &str,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    interner: &Interner,
) -> MemReport {
    let mut functions = Vec::with_capacity(module.funcs.len());
    let mut total_reprs = ReprCounts::default();
    let mut total_aliases = AliasCounts::default();
    let mut total_rc_ops = RcOpCounts::default();

    for (fid, fdef) in module.funcs.iter_enumerated() {
        let summary = project_func(module, rc_plan, interner, fid, fdef);
        total_reprs.add_assign(summary.reprs);
        total_aliases.add_assign(summary.aliases);
        total_rc_ops.add_assign(summary.rc_ops);
        functions.push(summary);
    }

    MemReport {
        file: file_name.to_owned(),
        unit_hash: hash_source_hex(source),
        func_count: functions.len(),
        total_reprs,
        total_aliases,
        total_rc_ops,
        functions,
    }
}

/// Renders a [`MemReport`] in concise plain text or deterministic JSON.
#[must_use]
pub fn render_mem_report(report: &MemReport, json: bool) -> String {
    if !json {
        return render_mem_plain(report);
    }
    let mut w = JsonWriter::with_capacity(512 + report.functions.len() * 240);
    w.begin_obj();
    w.field_str("schema", "zedc.mem.v1");
    w.field_str("file", &report.file);
    w.field_str("unit_hash", &report.unit_hash);
    w.field_usize("func_count", report.func_count);
    write_repr_obj(&mut w, "values", report.total_reprs);
    write_alias_obj(&mut w, "aliases", report.total_aliases);
    write_rc_obj(&mut w, "rc_ops", report.total_rc_ops);
    w.begin_field_arr("functions");
    for f in &report.functions {
        write_func_mem_json(&mut w, f);
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

fn project_func(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    interner: &Interner,
    fid: FuncId,
    fdef: &zed_zir::FuncDef,
) -> FuncMemSummary {
    let root_region = fdef.body;
    let name = interner.resolve_or_empty(fdef.name).to_owned();
    let is_prelude = name.starts_with(PRELUDE_MANGLE_PREFIX);
    let params = rc_plan.func_params(fid);
    let owned_params = params
        .iter()
        .filter(|&&m| m == OwnershipMode::Owned)
        .count();
    let borrowed_params = params
        .iter()
        .filter(|&&m| m == OwnershipMode::Borrowed)
        .count();

    let regions = collect_func_regions_iter(module, root_region);
    let mut reprs = ReprCounts::default();
    let mut aliases = AliasCounts::default();
    let mut rc_ops = RcOpCounts::default();

    for &rid in &regions {
        let Some(region) = module.regions.get(rid) else {
            continue;
        };
        for &vid in &region.params {
            tally_value(module, rc_plan, vid, &mut reprs, &mut aliases);
        }
        if let Some(rplan) = rc_plan.region(rid) {
            tally_rc_ops(&rplan.entry_ops, &mut rc_ops);
            tally_rc_ops(&rplan.exit_ops, &mut rc_ops);
        }
        for &nid in &region.nodes {
            if let Some(outs) = module.node_outputs(nid) {
                for &vid in outs {
                    tally_value(module, rc_plan, vid, &mut reprs, &mut aliases);
                }
            }
            if let Some(nops) = rc_plan.node(nid) {
                tally_rc_ops(&nops.pre, &mut rc_ops);
                tally_rc_ops(&nops.post, &mut rc_ops);
            }
        }
    }

    FuncMemSummary {
        func_id: fid.0,
        name,
        exported: fdef.exported,
        is_entry: module.entry == Some(fid),
        is_prelude,
        region_count: regions.len(),
        owned_params,
        borrowed_params,
        reprs,
        aliases,
        rc_ops,
    }
}

pub(crate) fn collect_func_regions_iter(module: &ZirModule, root: RegionId) -> Vec<RegionId> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        out.push(rid);
        let Some(region) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &region.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => stack.push(body),
                NodeKind::Gamma { branches } => {
                    if let Some(list) = module.gamma_branches(branches) {
                        stack.extend(list.iter().copied());
                    }
                }
                NodeKind::ParBool { branches, .. } => {
                    if let Some(list) = module.par_bool_branches(branches) {
                        stack.extend(list.iter().copied());
                    }
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    if let Some(list) = module.else_arms(arms) {
                        for arm in list {
                            stack.push(arm.handler);
                        }
                    }
                    if let Some(def_r) = default_arm {
                        stack.push(def_r);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

fn tally_value(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    vid: zed_zir::ValueId,
    reprs: &mut ReprCounts,
    aliases: &mut AliasCounts,
) {
    reprs.total += 1;
    let repr = module
        .edge_fact(vid)
        .map_or(ValueRepr::Mixed, zed_zir::EdgeFact::value_repr);
    match repr {
        ValueRepr::UnboxedScalar => reprs.unboxed_scalar += 1,
        ValueRepr::HeapRc => reprs.heap_rc += 1,
        ValueRepr::Mixed => reprs.mixed += 1,
    }
    match rc_plan.alias(vid) {
        AliasClass::Unique => aliases.unique += 1,
        AliasClass::Shared => aliases.shared += 1,
        AliasClass::Borrowed => aliases.borrowed += 1,
        AliasClass::Region(_) => aliases.region += 1,
        AliasClass::Unknown => aliases.unknown += 1,
    }
}

fn tally_rc_ops(ops: &[RcOp], counts: &mut RcOpCounts) {
    for op in ops {
        match op {
            RcOp::Dup(_) => counts.dup += 1,
            RcOp::Drop(_) => counts.drop += 1,
            RcOp::TryReuse { .. } => counts.try_reuse += 1,
            RcOp::Restitute { .. } => counts.restitute += 1,
            RcOp::DismantleTake { .. } => counts.dismantle_take += 1,
            RcOp::DropResidual { .. } => counts.drop_residual += 1,
        }
    }
}

fn render_mem_plain(report: &MemReport) -> String {
    let mut out = String::new();
    let r = report.total_reprs;
    let rc = report.total_rc_ops;
    let _ = writeln!(
        out,
        "mem {} (funcs={}, values={} [unboxed={}, heap_rc={}, mixed={}], rc=[dup={}, drop={}, reuse={}, restitute={}, dismantle={}, drop_residual={}])",
        report.file,
        report.func_count,
        r.total,
        r.unboxed_scalar,
        r.heap_rc,
        r.mixed,
        rc.dup,
        rc.drop,
        rc.try_reuse,
        rc.restitute,
        rc.dismantle_take,
        rc.drop_residual
    );
    for f in &report.functions {
        let tag = if f.is_entry {
            "entry"
        } else if f.is_prelude {
            "prelude"
        } else if f.exported {
            "pub"
        } else {
            "local"
        };
        let _ = writeln!(
            out,
            "  {:<20} [{:<7}] params(own={}, bor={}) vals(unbox={}, rc={}, mix={}) ops(dup={}, drop={}, reuse={}, rest={}, dism={}, resdrop={})",
            f.name,
            tag,
            f.owned_params,
            f.borrowed_params,
            f.reprs.unboxed_scalar,
            f.reprs.heap_rc,
            f.reprs.mixed,
            f.rc_ops.dup,
            f.rc_ops.drop,
            f.rc_ops.try_reuse,
            f.rc_ops.restitute,
            f.rc_ops.dismantle_take,
            f.rc_ops.drop_residual
        );
    }
    out.trim_end_matches('\n').to_owned()
}

fn write_func_mem_json(w: &mut JsonWriter, f: &FuncMemSummary) {
    w.begin_obj();
    w.field_u64("func_id", u64::from(f.func_id));
    w.field_str("name", &f.name);
    w.field_bool("exported", f.exported);
    w.field_bool("is_entry", f.is_entry);
    w.field_bool("is_prelude", f.is_prelude);
    w.field_usize("region_count", f.region_count);
    w.begin_field_obj("params");
    w.field_usize("total", f.owned_params + f.borrowed_params);
    w.field_usize("owned", f.owned_params);
    w.field_usize("borrowed", f.borrowed_params);
    w.end_obj();
    write_repr_obj(w, "values", f.reprs);
    write_alias_obj(w, "aliases", f.aliases);
    write_rc_obj(w, "rc_ops", f.rc_ops);
    w.end_obj();
}

fn write_repr_obj(w: &mut JsonWriter, key: &str, r: ReprCounts) {
    w.begin_field_obj(key);
    w.field_usize("total", r.total);
    w.field_usize("unboxed_scalar", r.unboxed_scalar);
    w.field_usize("heap_rc", r.heap_rc);
    w.field_usize("mixed", r.mixed);
    w.end_obj();
}

fn write_alias_obj(w: &mut JsonWriter, key: &str, a: AliasCounts) {
    w.begin_field_obj(key);
    w.field_usize("unique", a.unique);
    w.field_usize("shared", a.shared);
    w.field_usize("borrowed", a.borrowed);
    w.field_usize("region", a.region);
    w.field_usize("unknown", a.unknown);
    w.end_obj();
}

fn write_rc_obj(w: &mut JsonWriter, key: &str, rc: RcOpCounts) {
    w.begin_field_obj(key);
    w.field_usize("dup", rc.dup);
    w.field_usize("drop", rc.drop);
    w.field_usize("try_reuse", rc.try_reuse);
    w.field_usize("restitute", rc.restitute);
    w.field_usize("dismantle_take", rc.dismantle_take);
    w.field_usize("drop_residual", rc.drop_residual);
    w.end_obj();
}
