//! End-to-end surface `@fuel(n)` bridge connecting `zed-stage` `RecEffectsTable`
//! to `zed-codegen` (`FuelLimits`) and `zed-kernel` (`FuncFuelTable`) for
//! 4-way differential parity (`0` `unsafe`).

use std::collections::BTreeMap;

use zed_check::ElaboratedUnit;
use zed_codegen::{
    AotConfig, AotObject, FuelLimits, FuelSccPlan, JitConfig, JitModule, emit_module_object,
    emit_module_object_with_fuel,
};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FuncFuelEntry, FuncFuelTable, MemoryPorts, Prim, Term,
    TermArena, TermId, Value,
};
use zed_resolve::DefId;
use zed_stage::PublishedEndingVerdict;
use zed_zir::{FuncId, ModuleRcPlan, ZirModule};

use crate::DriverError;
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

/// Compiles `module` via Cranelift JIT, attaching `unit`'s `@fuel(n)` limits
/// whenever any function in the unit is fuel-bounded.
pub(crate) fn compile_jit_for_unit(
    unit: Option<&CompiledUnit>,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    cfg: JitConfig,
) -> Result<JitModule, DriverError> {
    if let Some(u) = unit {
        let fuel = extract_codegen_fuel_limits(u);
        if !fuel.is_empty() {
            return JitModule::compile_with_fuel(module, rc_plan, cfg, &fuel)
                .map_err(DriverError::from);
        }
    }
    JitModule::compile(module, rc_plan, cfg).map_err(DriverError::from)
}

/// Emits a relocatable AOT object for `unit`, attaching `@fuel(n)` limits
/// whenever any function in the unit is fuel-bounded.
pub(crate) fn emit_aot_for_unit(
    unit: &CompiledUnit,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    config: &BuildConfig,
) -> Result<AotObject, DriverError> {
    let module_name = unit
        .sources
        .get(unit.file_id)
        .map_or("zed_unit", |f| f.name())
        .to_owned();
    let cfg = AotConfig {
        opt_level: config.opt_level,
        enable_proof_opts: config.enable_proof_opts,
        atoms: unit.atoms,
        emit_dwarf: config.emit_dwarf,
        emit_main: true,
        stack_limit: config.stack_limit,
        port_caps: config.port_caps.clone(),
        output_mode: config.output_mode,
        comp_dir: config.comp_dir.clone(),
        module_name,
    };
    let fuel = extract_codegen_fuel_limits(unit);
    let (srcs, interner) = (Some(&unit.sources), Some(&unit.interner));
    let res = if !fuel.is_empty() {
        emit_module_object_with_fuel(module, rc_plan, srcs, interner, &cfg, &fuel)
    } else {
        emit_module_object(module, rc_plan, srcs, interner, &cfg)
    };
    res.map_err(DriverError::from)
}

/// Evaluates `unit`'s `main()` in `zed-kernel` with full per-function/SCC
/// `@fuel(n)` runtime budget enforcement matching native JIT and AOT step-for-step.
pub(crate) fn eval_kernel_main_with_fuel(unit: &mut CompiledUnit) -> Result<Value, DriverError> {
    let (main_sym, elab) = unit
        .interner
        .get("main")
        .zip(unit.staged.elaborated.as_ref())
        .ok_or(DriverError::MissingEntry)?;
    let func_fuel = extract_kernel_func_fuel(unit);
    if func_fuel.is_empty() {
        return elab
            .kernel
            .eval_call(main_sym, &[], &mut unit.interner)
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
    let (mut ports, atoms) = (
        MemoryPorts::new(),
        BuiltinAtoms::from_interner(&mut unit.interner),
    );
    EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_func_fuel(func_fuel)
    .eval(body)
    .map_err(DriverError::from)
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
mod tests {
    use super::*;
    use zed_num::Int;

    #[test]
    fn fuel_bridge_term_extractors_and_reindex_edges() {
        let mut arena = TermArena::new();
        let sym = SymId(1);
        let lit = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
        let var = arena.alloc(Term::Var(sym));
        let lam_lit = arena.alloc(Term::Lambda {
            params: vec![sym],
            body: lit,
        });
        let tup_lit = arena.alloc(Term::Tuple(vec![lit]));
        let lam_tup = arena.alloc(Term::Lambda {
            params: vec![sym],
            body: tup_lit,
        });
        let mk_let = |a: &mut TermArena, v| {
            a.alloc(Term::Let {
                name: sym,
                value: v,
                body: lit,
            })
        };
        let (let_bad_pack, let_bad_tup, let_bad_lam) = (
            mk_let(&mut arena, lit),
            mk_let(&mut arena, lam_lit),
            mk_let(&mut arena, lam_tup),
        );
        let (mut pre, mut stack, mut tbl) =
            (FastHashMap::default(), Vec::new(), FuncFuelTable::new());
        assert!(extract_fn_body_term(&arena, &pre, lit).is_none());
        assert!(extract_z_combinator_body(&arena, lit).is_none());
        assert!(extract_z_combinator_body(&arena, lam_lit).is_none());
        assert!(extract_scc_tuple_member_body(&arena, &pre, lit, var).is_none());
        for bad_scc in [lit, let_bad_pack, let_bad_tup, let_bad_lam] {
            pre.insert(sym, bad_scc);
            assert!(extract_scc_tuple_member_body(&arena, &pre, var, lit).is_none());
        }
        let reindex = Term::Reindex {
            source: lit,
            key_var: sym,
            val_var: Some(sym),
            new_key: var,
            new_val: Some(lam_lit),
            witness: zed_kernel::ReindexWitness::Identity,
        };
        push_term_children(&reindex, &mut stack);
        assert_eq!(stack, vec![lit, var, lam_lit]);
        let gen_tid = arena.alloc(Term::Gen {
            state_var: sym,
            step_var: None,
            init: lit,
            step: var,
            guard: lam_lit,
            guard_pos: zed_kernel::GuardPos::Before,
        });
        collect_nested_loop_step_bodies(&arena, gen_tid, 3, &mut tbl);
        assert_eq!(tbl.gen_terms.get(&var), Some(&3));
    }
}
