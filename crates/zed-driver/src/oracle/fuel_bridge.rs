//! End-to-end surface `@fuel(n)` bridge connecting `zed-stage` `RecEffectsTable`
//! to `zed-codegen` (`FuelLimits`) and `zed-kernel` (`FuncFuelTable`) for
//! 4-way differential parity (`0` `unsafe`).

use std::collections::BTreeMap;

use zed_check::ElaboratedUnit;
use zed_codegen::strategy::TargetSpec;
use zed_codegen::{AotObject, FuelLimits, FuelSccPlan, JitConfig, JitModule};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FuncFuelEntry, FuncFuelTable, FuncMemoTable, Prim, Term,
    TermArena, TermId, Value,
};
use zed_resolve::DefId;
use zed_rt::{MainLimits, PortCaps};
use zed_stage::PublishedEndingVerdict;
use zed_zir::{FuncId, ModuleRcPlan, ZirModule};

use crate::DriverError;
use crate::kernel_port_bridge::KernelRtPortBridge;
use crate::oracle::tree_shake_bridge::{compile_jit_shaken, emit_aot_shaken};
use crate::pipeline::{BuildConfig, CompiledUnit};

/// Extracts per-function native `zed-codegen` [`FuelLimits`] anchored to one
/// canonical [`FuelSccPlan`] built from `elab.module` for 4-way SCC parity.
#[must_use]
pub(crate) fn extract_codegen_fuel_limits(unit: &CompiledUnit) -> FuelLimits {
    let Some(elab) = unit.elaborated() else {
        return FuelLimits::new();
    };
    let (limits, _) = collect_fueled_rows(unit, elab);
    if limits.is_empty() {
        return limits;
    }
    let plan = FuelSccPlan::build(&elab.module, &limits);
    limits.with_scc_plan(&plan)
}

fn collect_fueled_rows(
    unit: &CompiledUnit,
    elab: &ElaboratedUnit,
) -> (FuelLimits, Vec<(DefId, FuncId, u64, SymId)>) {
    let default_atom = SymId(unit.atoms.fuel_exhausted);
    let mut limits = FuelLimits::new();
    let mut rows = Vec::new();
    for (&def_id, eff) in &unit.staged.rec_effects.defs {
        let fuel =
            match eff.ending {
                PublishedEndingVerdict::FuelBounded {
                    fuel, exhaust_atom, ..
                } => Some((fuel, exhaust_atom)),
                _ => unit.staged.typed.termination_verdict(def_id).and_then(|v| {
                    Some((v.fuel_limit?, v.fuel_exhaust_atom.unwrap_or(default_atom)))
                }),
            };
        if let Some((lim, atom)) = fuel
            && let Some(&fid) = elab.func_ids.get(def_id)
        {
            limits.insert(fid, lim);
            rows.push((def_id, fid, lim, atom));
        }
    }
    (limits, rows)
}

/// Compiles `module` via Cranelift JIT specialized for `target`, pruning
/// unreachable functions down to `module.entry` and remapping `unit`'s
/// `@fuel(n)` limits whenever present.
pub(crate) fn compile_jit_for_unit(
    unit: Option<&CompiledUnit>,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    cfg: JitConfig,
    exec: (bool, &TargetSpec),
) -> Result<JitModule, DriverError> {
    compile_jit_shaken(unit, module, rc_plan, cfg, exec)
}

/// Emits a relocatable AOT object for `unit`, pruning unreachable functions
/// down to `entry` + explicit `@export(...)` roots and remapping `@fuel(n)`
/// limits whenever present.
pub(crate) fn emit_aot_for_unit(
    unit: &CompiledUnit,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    config: &BuildConfig,
) -> Result<AotObject, DriverError> {
    emit_aot_shaken(unit, module, rc_plan, config)
}

/// Evaluates `unit`'s `main()` in `zed-kernel` with full per-function/SCC
/// `@fuel(n)` budgets, capability ports, `Store`/`StoreTxn`, resilience policies,
/// and `MainLimits` matching native JIT and AOT step-for-step.
pub(crate) fn eval_kernel_main_with_policy(
    unit: &mut CompiledUnit,
    caps: &PortCaps,
    limits: MainLimits,
) -> Result<Value, DriverError> {
    let main_sym = unit.interner.get("main").ok_or(DriverError::MissingEntry)?;
    let func_fuel = extract_kernel_func_fuel(unit);
    let mut ports = KernelRtPortBridge::new(caps.clone(), limits, unit.atoms, &mut unit.interner);
    let elab = unit
        .staged
        .elaborated
        .as_ref()
        .ok_or(DriverError::MissingEntry)?;
    let func_memo = extract_kernel_func_memo(unit);
    if func_fuel.is_empty() && func_memo.is_empty() {
        return elab
            .kernel
            .eval_call_with_ports(main_sym, &[], &mut ports, &mut unit.interner)
            .map_err(DriverError::from);
    }
    let fn_sym = elab
        .kernel
        .functions
        .iter()
        .find_map(|&(n, _, s)| (n == main_sym).then_some(s))
        .ok_or(DriverError::MissingEntry)?;
    let mut arena = elab.kernel.arena.clone();
    let callee = arena.alloc(Term::Var(fn_sym));
    let mut body = arena.alloc(Term::App {
        callee,
        args: Vec::new(),
    });
    for &(sym, val_term) in elab.kernel.preamble.iter().rev() {
        body = arena.alloc(Term::Let {
            name: sym,
            value: val_term,
            body,
        });
    }
    let atoms = BuiltinAtoms::from_interner(&mut unit.interner);
    EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_func_fuel(func_fuel)
    .with_func_memo(func_memo)
    .eval(body)
    .map_err(DriverError::from)
}

fn extract_kernel_func_memo(unit: &CompiledUnit) -> FuncMemoTable {
    let mut table = FuncMemoTable::new();
    let Some(elab) = unit.elaborated() else {
        return table;
    };
    if elab.module.memoized_funcs.is_empty() {
        return table;
    }
    let memo_set: FastHashSet<FuncId> = elab.module.memoized_funcs.iter().copied().collect();
    let preamble_map: FastHashMap<SymId, TermId> = elab.kernel.preamble.iter().copied().collect();
    let fn_sym_by_def: FastHashMap<DefId, SymId> = elab
        .kernel
        .functions
        .iter()
        .map(|&(_, d, s)| (d, s))
        .collect();
    for (def_id, &fid) in elab.func_ids.iter() {
        if memo_set.contains(&fid)
            && let Some(sym) = fn_sym_by_def.get(&def_id)
            && let Some(&val_tid) = preamble_map.get(sym)
            && let Some(body_tid) = extract_fn_body_term(&elab.kernel.arena, &preamble_map, val_tid)
        {
            table.fn_bodies.insert(body_tid, fid.0);
        }
    }
    table
}

fn extract_kernel_func_fuel(unit: &CompiledUnit) -> FuncFuelTable {
    let mut table = FuncFuelTable::new();
    let Some(elab) = unit.elaborated() else {
        return table;
    };
    let scc_entries = collect_fueled_def_entries(unit, elab);
    if !scc_entries.is_empty() {
        let preamble_map: FastHashMap<SymId, TermId> =
            elab.kernel.preamble.iter().copied().collect();
        let fn_sym_by_def: FastHashMap<DefId, SymId> = elab
            .kernel
            .functions
            .iter()
            .map(|&(_, d, s)| (d, s))
            .collect();
        for (body_tid, entry) in scc_entries.into_iter().filter_map(|(def_id, entry)| {
            fn_sym_by_def
                .get(&def_id)
                .and_then(|s| preamble_map.get(s))
                .and_then(|&v| extract_fn_body_term(&elab.kernel.arena, &preamble_map, v))
                .map(|b| (b, entry))
        }) {
            table.fn_bodies.insert(body_tid, entry);
            collect_nested_loop_step_bodies(&elab.kernel.arena, body_tid, entry.scc_id, &mut table);
        }
    }
    table
}

fn collect_fueled_def_entries(
    unit: &CompiledUnit,
    elab: &ElaboratedUnit,
) -> Vec<(DefId, FuncFuelEntry)> {
    let (raw, rows) = collect_fueled_rows(unit, elab);
    let plan = FuelSccPlan::build(&elab.module, &raw);
    rows.into_iter()
        .map(|(def_id, fid, limit, exhaust_atom)| {
            (
                def_id,
                FuncFuelEntry {
                    scc_id: plan.scc_id_of(fid),
                    limit: plan.effective_limit(fid).unwrap_or(limit),
                    exhaust_atom,
                },
            )
        })
        .collect()
}

fn extract_fn_body_term(
    arena: &TermArena,
    preamble_map: &FastHashMap<SymId, TermId>,
    val_tid: TermId,
) -> Option<TermId> {
    arena.get(val_tid).and_then(|t| match t {
        Term::Lambda { body, .. } => Some(*body),
        Term::Let { value, .. } => extract_z_combinator_body(arena, *value),
        Term::Prim {
            prim: Prim::TupleGet,
            args,
        } if args.len() == 2 => {
            extract_scc_tuple_member_body(arena, preamble_map, args[0], args[1])
        }
        _ => None,
    })
}

fn extract_scc_tuple_member_body(
    arena: &TermArena,
    preamble_map: &FastHashMap<SymId, TermId>,
    scc_arg: TermId,
    idx_arg: TermId,
) -> Option<TermId> {
    let scc_sym = match arena.get(scc_arg) {
        Some(Term::Var(s)) => Some(*s),
        _ => None,
    };
    let slot = match arena.get(idx_arg) {
        Some(Term::Lit(Value::Int(n))) => n.to_i64().and_then(|v| usize::try_from(v).ok()),
        _ => None,
    };
    scc_sym
        .zip(slot)
        .and_then(|(s, idx)| preamble_map.get(&s).map(|&tid| (tid, idx)))
        .and_then(|(scc_tid, idx)| match arena.get(scc_tid) {
            Some(Term::Let { value: pack, .. }) => Some((*pack, idx)),
            _ => None,
        })
        .and_then(|(pack, idx)| match arena.get(pack) {
            Some(Term::Lambda { body: tup, .. }) => Some((*tup, idx)),
            _ => None,
        })
        .and_then(|(tup, idx)| match arena.get(tup) {
            Some(Term::Tuple(elems)) => elems.get(idx).copied(),
            _ => None,
        })
        .and_then(|lam| match arena.get(lam) {
            Some(Term::Lambda { body, .. }) => Some(*body),
            _ => None,
        })
}

fn extract_z_combinator_body(arena: &TermArena, gen_tid: TermId) -> Option<TermId> {
    arena.get(gen_tid).and_then(|t| match t {
        Term::Lambda { params, body } if params.len() == 1 => match arena.get(*body) {
            Some(Term::Lambda { body: inner, .. }) => Some(*inner),
            _ => None,
        },
        _ => None,
    })
}

fn is_z_app_pair(arena: &TermArena, app_tid: TermId, f_sym: SymId) -> bool {
    matches!(
        arena.get(app_tid),
        Some(Term::App { callee, args })
            if args.len() == 1 && is_z_half_lam(arena, *callee, f_sym) && is_z_half_lam(arena, args[0], f_sym)
    )
}

fn is_z_half_lam(arena: &TermArena, tid: TermId, f_sym: SymId) -> bool {
    matches!(
        arena.get(tid),
        Some(Term::Lambda { params, body })
            if params.len() == 1
                && matches!(
                    arena.get(*body),
                    Some(Term::App { callee, .. }) if matches!(arena.get(*callee), Some(Term::Var(s)) if *s == f_sym)
                )
    )
}

fn is_euler_driver_z_body(arena: &TermArena, gen_tid: TermId) -> bool {
    let Some(Term::Lambda { params: gp, body }) = arena.get(gen_tid) else {
        return false;
    };
    let Some(Term::Lambda { params, body: sb }) = arena.get(*body) else {
        return false;
    };
    let Some(Term::If { cond, then_br, .. }) = (gp.len() == 1 && params.len() == 2)
        .then(|| arena.get(*sb))
        .flatten()
    else {
        return false;
    };
    let (w_s, r_s) = (params[0], params[1]);
    let eq0 = matches!(
        arena.get(*cond),
        Some(Term::Prim { prim: Prim::Eq, args }) if args.len() == 2
            && matches!(arena.get(args[0]), Some(Term::Prim { prim: Prim::ArrayLen, args: a }) if a.len() == 1 && arena.get(a[0]) == Some(&Term::Var(w_s)))
            && matches!(arena.get(args[1]), Some(Term::Lit(Value::Int(n))) if n.is_zero())
    );
    let pop1 = matches!(
        arena.get(*then_br),
        Some(Term::Prim { prim: Prim::TupleGet, args }) if args.len() == 2
            && matches!(arena.get(args[0]), Some(Term::Prim { prim: Prim::ArrayPop, args: a }) if a.len() == 1 && arena.get(a[0]) == Some(&Term::Var(r_s)))
            && matches!(arena.get(args[1]), Some(Term::Lit(Value::Int(n))) if n.to_i64() == Some(1))
    );
    eq0 && pop1
}

fn collect_nested_loop_step_bodies(
    arena: &TermArena,
    root: TermId,
    owner_scc: u32,
    table: &mut FuncFuelTable,
) {
    let mut visited = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if visited.insert(tid)
            && let Some(term) = arena.get(tid)
        {
            if let Term::Gen { step, .. } = term {
                table.gen_terms.insert(*step, owner_scc);
            }
            if let Term::Let { name, value, body } = term
                && is_z_app_pair(arena, *body, *name)
                && let Some(step_body) = extract_z_combinator_body(arena, *value)
            {
                if !is_euler_driver_z_body(arena, *value) {
                    table.loop_step_bodies.insert(step_body, owner_scc);
                }
                stack.push(step_body);
                continue;
            }
            push_term_children(term, &mut stack);
        }
    }
}

fn push_term_children(term: &Term, stack: &mut Vec<TermId>) {
    match term {
        Term::Let {
            value: a, body: b, ..
        }
        | Term::Else {
            expr: a,
            fallback: b,
            ..
        }
        | Term::Fam {
            domain: a, body: b, ..
        }
        | Term::Discard {
            source: a, pred: b, ..
        }
        | Term::Fix {
            init: a, step: b, ..
        } => stack.extend([*a, *b]),
        Term::If {
            cond: a,
            then_br: b,
            else_br: c,
        }
        | Term::Gen {
            init: a,
            step: b,
            guard: c,
            ..
        } => stack.extend([*a, *b, *c]),
        Term::Lambda { body: a, .. } | Term::Field { target: a, .. } => stack.push(*a),
        Term::App { callee, args } => {
            stack.push(*callee);
            stack.extend_from_slice(args);
        }
        Term::Tuple(xs)
        | Term::KeyPath(xs)
        | Term::Atom { payload: xs, .. }
        | Term::Prim { args: xs, .. }
        | Term::ParBool { operands: xs, .. }
        | Term::ParFork { branches: xs, .. } => stack.extend_from_slice(xs),
        Term::DagSchedule { chunks, .. } => stack.extend(chunks.iter().map(|c| c.body)),
        Term::Record(fs) => stack.extend(fs.iter().map(|&(_, v)| v)),
        Term::RecordWith { target, updates } => {
            stack.push(*target);
            stack.extend(updates.iter().map(|&(_, v)| v));
        }
        Term::Match { scrutinee, arms } => {
            stack.push(*scrutinee);
            stack.extend(arms.iter().map(|a| a.body));
        }
        Term::Range {
            start: a, end: opt, ..
        }
        | Term::Fold {
            source: a,
            identity: opt,
            ..
        } => {
            stack.push(*a);
            stack.extend(*opt);
        }
        Term::Reindex {
            source,
            new_key,
            new_val,
            ..
        } => {
            stack.extend([*source, *new_key]);
            stack.extend(*new_val);
        }
        Term::Lit(_) | Term::Var(_) | Term::Port(_) => {}
    }
}

#[cfg(test)]
#[path = "fuel_bridge_tests.rs"]
mod tests;
