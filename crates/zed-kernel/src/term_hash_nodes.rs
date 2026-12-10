//! Per-variant structural term hashing dispatch for [`crate::term_hash`].

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};

use crate::analysis::collect_pattern_bindings;
use crate::keypath_hash::hash_value_iter_opt;
use crate::term::{
    DiscardMode, FixKind, FoldOp, GuardPos, PortOp, ReindexWitness, Term, TermArena, TermId,
};
use crate::term_hash::{TermWork, hash_pattern_iter, hash_sym};

pub(crate) fn push_bound_child(work: &mut Vec<TermWork>, child: TermId, binds: &[SymId]) {
    if binds.is_empty() {
        work.push(TermWork::Enter(child));
        return;
    }
    work.push(TermWork::PopBinds(binds.len()));
    work.push(TermWork::Enter(child));
    for &b in binds.iter().rev() {
        work.push(TermWork::PushBind(b));
    }
}

pub(crate) fn enter_term_hash(
    arena: &TermArena,
    tid: TermId,
    interner: Option<&Interner>,
    binders: &[SymId],
    work: &mut Vec<TermWork>,
    results: &mut Vec<(Digest, usize)>,
) {
    let Some(term) = arena.get(tid) else {
        let mut h = Hasher::new(Domain::Value);
        h.write_tag(0);
        results.push((h.finish(), usize::MAX));
        return;
    };
    let entry_depth = binders.len();
    let mut h = Hasher::new(Domain::Value);
    match term {
        Term::Lit(val) => {
            h.write_tag(1);
            hash_value_iter_opt(&mut h, val, interner);
            results.push((h.finish(), usize::MAX));
        }
        Term::Var(sym) => {
            h.write_tag(2);
            if let Some(pos) = binders.iter().rposition(|b| b == sym) {
                h.write_tag(0);
                h.write_u64((binders.len() - 1 - pos) as u64);
                results.push((h.finish(), pos));
            } else {
                h.write_tag(1);
                hash_sym(&mut h, *sym, interner);
                results.push((h.finish(), usize::MAX));
            }
        }
        Term::Let { name, value, body } => {
            h.write_tag(3);
            finish_term(tid, h, 2, entry_depth, work);
            push_bound_child(work, *body, &[*name]);
            work.push(TermWork::Enter(*value));
        }
        Term::Lambda { params, body } => {
            h.write_tag(4);
            h.write_u64(params.len() as u64);
            finish_term(tid, h, 1, entry_depth, work);
            push_bound_child(work, *body, params);
        }
        Term::App { callee, args } => {
            h.write_tag(5);
            finish_term(tid, h, 1 + args.len(), entry_depth, work);
            for &a in args.iter().rev() {
                work.push(TermWork::Enter(a));
            }
            work.push(TermWork::Enter(*callee));
        }
        Term::Prim { prim, args } => {
            h.write_tag(6);
            hash_prim(&mut h, *prim);
            finish_term(tid, h, args.len(), entry_depth, work);
            for &a in args.iter().rev() {
                work.push(TermWork::Enter(a));
            }
        }
        other => enter_term_hash_ctrl(tid, other, interner, entry_depth, h, work),
    }
}

fn enter_term_hash_ctrl(
    tid: TermId,
    term: &Term,
    interner: Option<&Interner>,
    entry_depth: usize,
    mut h: Hasher,
    work: &mut Vec<TermWork>,
) {
    match term {
        Term::If {
            cond,
            then_br,
            else_br,
        } => {
            h.write_tag(7);
            finish_term(tid, h, 3, entry_depth, work);
            work.push(TermWork::Enter(*else_br));
            work.push(TermWork::Enter(*then_br));
            work.push(TermWork::Enter(*cond));
        }
        Term::Else {
            expr,
            atoms,
            bind,
            fallback,
        } => {
            h.write_tag(8);
            h.write_u64(atoms.len() as u64);
            for &a in atoms {
                hash_sym(&mut h, a, interner);
            }
            h.write_bool(bind.is_some());
            finish_term(tid, h, 2, entry_depth, work);
            if let Some(b) = bind {
                push_bound_child(work, *fallback, &[*b]);
            } else {
                work.push(TermWork::Enter(*fallback));
            }
            work.push(TermWork::Enter(*expr));
        }
        Term::Match { scrutinee, arms } => {
            h.write_tag(9);
            h.write_u64(arms.len() as u64);
            for arm in arms {
                hash_pattern_iter(&mut h, &arm.pattern, interner);
            }
            finish_term(tid, h, 1 + arms.len(), entry_depth, work);
            for arm in arms.iter().rev() {
                let mut binds = Vec::new();
                collect_pattern_bindings(&arm.pattern, &mut binds);
                push_bound_child(work, arm.body, &binds);
            }
            work.push(TermWork::Enter(*scrutinee));
        }
        other => enter_term_hash_data(tid, other, interner, entry_depth, h, work),
    }
}

fn enter_term_hash_data(
    tid: TermId,
    term: &Term,
    interner: Option<&Interner>,
    entry_depth: usize,
    mut h: Hasher,
    work: &mut Vec<TermWork>,
) {
    match term {
        Term::Tuple(elems) => {
            h.write_tag(10);
            finish_term(tid, h, elems.len(), entry_depth, work);
            for &e in elems.iter().rev() {
                work.push(TermWork::Enter(e));
            }
        }
        Term::Record(fields) => {
            h.write_tag(11);
            h.write_u64(fields.len() as u64);
            for (k, _) in fields {
                hash_sym(&mut h, *k, interner);
            }
            finish_term(tid, h, fields.len(), entry_depth, work);
            for (_, v) in fields.iter().rev() {
                work.push(TermWork::Enter(*v));
            }
        }
        Term::RecordWith { target, updates } => {
            h.write_tag(12);
            h.write_u64(updates.len() as u64);
            for (k, _) in updates {
                hash_sym(&mut h, *k, interner);
            }
            finish_term(tid, h, 1 + updates.len(), entry_depth, work);
            for (_, v) in updates.iter().rev() {
                work.push(TermWork::Enter(*v));
            }
            work.push(TermWork::Enter(*target));
        }
        Term::Field { target, field } => {
            h.write_tag(13);
            hash_sym(&mut h, *field, interner);
            finish_term(tid, h, 1, entry_depth, work);
            work.push(TermWork::Enter(*target));
        }
        Term::Range {
            start,
            end,
            inclusive,
        } => {
            h.write_tag(14);
            h.write_bool(end.is_some());
            h.write_bool(*inclusive);
            finish_term(tid, h, 1 + usize::from(end.is_some()), entry_depth, work);
            if let Some(e) = end {
                work.push(TermWork::Enter(*e));
            }
            work.push(TermWork::Enter(*start));
        }
        Term::Atom { name, payload } => {
            h.write_tag(22);
            hash_sym(&mut h, *name, interner);
            finish_term(tid, h, payload.len(), entry_depth, work);
            for &p in payload.iter().rev() {
                work.push(TermWork::Enter(p));
            }
        }
        Term::KeyPath(parts) => {
            h.write_tag(23);
            finish_term(tid, h, parts.len(), entry_depth, work);
            for &p in parts.iter().rev() {
                work.push(TermWork::Enter(p));
            }
        }
        other => enter_term_hash_gen_fam(tid, other, interner, entry_depth, h, work),
    }
}

fn enter_term_hash_gen_fam(
    tid: TermId,
    term: &Term,
    interner: Option<&Interner>,
    entry_depth: usize,
    mut h: Hasher,
    work: &mut Vec<TermWork>,
) {
    match term {
        Term::Fam {
            domain,
            key_var,
            body,
        } => {
            h.write_tag(15);
            finish_term(tid, h, 2, entry_depth, work);
            push_bound_child(work, *body, &[*key_var]);
            work.push(TermWork::Enter(*domain));
        }
        Term::Reindex {
            source,
            key_var,
            val_var,
            new_key,
            new_val,
            witness,
        } => {
            h.write_tag(16);
            h.write_bool(val_var.is_some());
            h.write_bool(new_val.is_some());
            hash_witness(&mut h, *witness, interner);
            let mut binds = vec![*key_var];
            if let Some(vv) = val_var {
                binds.push(*vv);
            }
            finish_term(
                tid,
                h,
                2 + usize::from(new_val.is_some()),
                entry_depth,
                work,
            );
            if let Some(nv) = new_val {
                push_bound_child(work, *nv, &binds);
            }
            push_bound_child(work, *new_key, &binds);
            work.push(TermWork::Enter(*source));
        }
        Term::Discard {
            source,
            key_var,
            val_var,
            pred,
            mode,
        } => {
            h.write_tag(17);
            h.write_tag(match mode {
                DiscardMode::Shallow => 0,
                DiscardMode::TopDown => 1,
            });
            finish_term(tid, h, 2, entry_depth, work);
            push_bound_child(work, *pred, &[*key_var, *val_var]);
            work.push(TermWork::Enter(*source));
        }
        other => enter_term_hash_gen_rec(tid, other, interner, entry_depth, h, work),
    }
}

fn enter_term_hash_gen_rec(
    tid: TermId,
    term: &Term,
    interner: Option<&Interner>,
    entry_depth: usize,
    mut h: Hasher,
    work: &mut Vec<TermWork>,
) {
    match term {
        Term::Fold {
            source,
            op,
            identity,
            depth,
            policy,
        } => {
            h.write_tag(18);
            h.write_u32(*depth);
            h.write_tag(policy.to_tag());
            let op_children = match op {
                FoldOp::Prim(p) => {
                    h.write_tag(0);
                    hash_prim(&mut h, *p);
                    0
                }
                FoldOp::Func { consumes_atoms, .. } => {
                    h.write_tag(1);
                    h.write_bool(*consumes_atoms);
                    1
                }
            };
            h.write_bool(identity.is_some());
            finish_term(
                tid,
                h,
                1 + op_children + usize::from(identity.is_some()),
                entry_depth,
                work,
            );
            if let Some(id_t) = identity {
                work.push(TermWork::Enter(*id_t));
            }
            if let FoldOp::Func { func, .. } = op {
                work.push(TermWork::Enter(*func));
            }
            work.push(TermWork::Enter(*source));
        }
        Term::Fix {
            self_var,
            init,
            step,
            kind,
        } => enter_term_hash_fix(tid, *self_var, *init, *step, *kind, entry_depth, h, work),
        other => enter_term_hash_gen_io(tid, other, interner, entry_depth, h, work),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "unpacks copyable Term::Fix fields cleanly into dedicated hash helper"
)]
fn enter_term_hash_fix(
    tid: TermId,
    self_var: SymId,
    init: TermId,
    step: TermId,
    kind: FixKind,
    entry_depth: usize,
    mut h: Hasher,
    work: &mut Vec<TermWork>,
) {
    h.write_tag(19);
    match kind {
        FixKind::Lattice { join } => {
            h.write_tag(0);
            finish_term(tid, h, 3, entry_depth, work);
            work.push(TermWork::Enter(join));
            push_bound_child(work, step, &[self_var]);
            work.push(TermWork::Enter(init));
        }
        FixKind::Definedness { key_var, domain } => {
            h.write_tag(1);
            h.write_bool(domain.is_some());
            finish_term(tid, h, 2 + usize::from(domain.is_some()), entry_depth, work);
            if let Some(d) = domain {
                work.push(TermWork::Enter(d));
            }
            push_bound_child(work, step, &[self_var, key_var]);
            work.push(TermWork::Enter(init));
        }
    }
}

fn enter_term_hash_gen_io(
    tid: TermId,
    term: &Term,
    interner: Option<&Interner>,
    entry_depth: usize,
    mut h: Hasher,
    work: &mut Vec<TermWork>,
) {
    match term {
        Term::Gen {
            state_var,
            step_var,
            init,
            step,
            guard,
            guard_pos,
        } => {
            h.write_tag(20);
            h.write_bool(step_var.is_some());
            h.write_tag(match guard_pos {
                GuardPos::Before => 0,
                GuardPos::After => 1,
            });
            let mut binds = vec![*state_var];
            if let Some(sv) = step_var {
                binds.push(*sv);
            }
            finish_term(tid, h, 3, entry_depth, work);
            push_bound_child(work, *guard, &binds);
            push_bound_child(work, *step, &binds);
            work.push(TermWork::Enter(*init));
        }
        Term::Port(op) => {
            h.write_tag(21);
            match *op {
                PortOp::Read { port } => {
                    h.write_tag(0);
                    hash_sym(&mut h, port, interner);
                    finish_term(tid, h, 0, entry_depth, work);
                }
                PortOp::Lookup { port, key } => {
                    h.write_tag(1);
                    hash_sym(&mut h, port, interner);
                    finish_term(tid, h, 1, entry_depth, work);
                    work.push(TermWork::Enter(key));
                }
                PortOp::Push { port, key, value } => {
                    h.write_tag(2);
                    hash_sym(&mut h, port, interner);
                    h.write_bool(key.is_some());
                    finish_term(tid, h, 1 + usize::from(key.is_some()), entry_depth, work);
                    work.push(TermWork::Enter(value));
                    if let Some(k) = key {
                        work.push(TermWork::Enter(k));
                    }
                }
                PortOp::Sync { port, op, args } => {
                    h.write_tag(3);
                    hash_sym(&mut h, port, interner);
                    h.write_u64(u64::from(op));
                    finish_term(tid, h, 1, entry_depth, work);
                    work.push(TermWork::Enter(args));
                }
            }
        }
        Term::ParBool { .. } | Term::ParFork { .. } | Term::DagSchedule { .. } => {
            crate::eval_par_fork::hash_par_term(tid, term, h, entry_depth, interner, work);
        }
        _ => {}
    }
}

pub(crate) fn finish_term_pub(
    tid: TermId,
    h: Hasher,
    child_count: usize,
    entry_depth: usize,
    work: &mut Vec<TermWork>,
) {
    finish_term(tid, h, child_count, entry_depth, work);
}
pub(crate) fn hash_sym_pub(h: &mut Hasher, sym: zed_intern::SymId, interner: Option<&Interner>) {
    hash_sym(h, sym, interner);
}
fn finish_term(
    tid: TermId,
    h: Hasher,
    child_count: usize,
    entry_depth: usize,
    work: &mut Vec<TermWork>,
) {
    work.push(TermWork::Finish {
        tid,
        header: h.finish(),
        child_count,
        entry_depth,
    });
}
fn hash_witness(h: &mut Hasher, w: ReindexWitness, interner: Option<&Interner>) {
    match w {
        ReindexWitness::Identity => h.write_tag(0),
        ReindexWitness::Residue => h.write_tag(1),
        ReindexWitness::Catalog(s) => {
            h.write_tag(2);
            hash_sym(h, s, interner);
        }
    }
}
fn hash_prim(h: &mut Hasher, prim: crate::term::Prim) {
    h.write_str(&format!("{prim:?}"));
}
