//! Three-region binary relational joins and structural `diff` for the reference
//! kernel (`R3-02b2`).

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::coll_prims::take_n;
use crate::error::{BuiltinAtoms, KernelError};
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::family::LazyFamilyNode;
use crate::seq_prims::expect_i64;
use crate::term::Prim;
use crate::value::{Value, merge_failure_atoms};

const POL_DROP: i64 = 0;
const POL_KEEP: i64 = 1;
const POL_ASSERT_EMPTY: i64 = 2;

const ABS_NONE: i64 = 1;
const ABS_NOT_FOUND: i64 = 2;

const JOIN3_FLAG_HAS_HANDLERS: i64 = 1024;
const JOIN3_FLAG_LEFT_SEMI: i64 = 2048;

const DIFF_SYMMETRIC: i64 = 0;
const DIFF_LEFT_ONLY: i64 = 1;
const DIFF_RIGHT_ONLY: i64 = 2;
const DIFF_ADDED_OR_CHANGED: i64 = 3;

#[derive(Clone, Copy)]
struct Join3Cfg {
    left_pol: i64,
    both_pol: i64,
    right_pol: i64,
    left_abs: i64,
    right_abs: i64,
    has_handlers: bool,
    left_semi: bool,
}

impl Join3Cfg {
    const fn decode(flags: i64) -> Self {
        Self {
            left_pol: flags & 3,
            both_pol: (flags >> 2) & 3,
            right_pol: (flags >> 4) & 3,
            left_abs: (flags >> 6) & 3,
            right_abs: (flags >> 8) & 3,
            has_handlers: (flags & JOIN3_FLAG_HAS_HANDLERS) != 0,
            left_semi: (flags & JOIN3_FLAG_LEFT_SEMI) != 0,
        }
    }
}

struct Join3Handlers {
    on_left: Value,
    on_both: Value,
    on_right: Value,
}

#[derive(Default)]
struct RegionErrors {
    left: Option<Value>,
    both: Option<Value>,
    right: Option<Value>,
}

impl RegionErrors {
    fn first_priority(self) -> Option<Value> {
        self.left.or(self.both).or(self.right)
    }
}

impl EvalSession<'_, '_> {
    /// Evaluates `Prim::Join3` with operands `(left, right, flags [, onL, onB, onR])`.
    pub(crate) fn eval_join3(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let prim = Prim::Join3;
        if args.len() != 3 && args.len() != 6 {
            return Err(KernelError::TypeMismatch { prim }.into());
        }
        let mut it = args.into_iter();
        let lhs = it.next().ok_or(KernelError::TypeMismatch { prim })?;
        let rhs = it.next().ok_or(KernelError::TypeMismatch { prim })?;
        let flags_val = it.next().ok_or(KernelError::TypeMismatch { prim })?;
        let cfg = Join3Cfg::decode(expect_i64(&flags_val, prim)?);
        let handlers = if cfg.has_handlers {
            let on_left = it.next().ok_or(KernelError::TypeMismatch { prim })?;
            let on_both = it.next().ok_or(KernelError::TypeMismatch { prim })?;
            let on_right = it.next().ok_or(KernelError::TypeMismatch { prim })?;
            Some(Join3Handlers {
                on_left,
                on_both,
                on_right,
            })
        } else {
            None
        };
        if let Some(atom_res) = check_join3_arg_atoms(&lhs, &rhs, handlers.as_ref(), self.atoms) {
            return Ok(EvalOutcome::Value(atom_res));
        }
        let left_entries = self.sorted_entries_of(prim, "join", lhs)?;
        let right_entries = self.sorted_entries_of(prim, "join", rhs)?;
        self.run_join3_merge(&left_entries, &right_entries, cfg, handlers.as_ref())
    }

    fn run_join3_merge(
        &mut self,
        left: &[(Value, Value)],
        right: &[(Value, Value)],
        cfg: Join3Cfg,
        handlers: Option<&Join3Handlers>,
    ) -> Result<EvalOutcome, EvalBreak> {
        let (mut i, mut j) = (0usize, 0usize);
        let mut out = BTreeMap::new();
        let mut errs = RegionErrors::default();
        let mut assert_violated = false;

        while i < left.len() || j < right.len() {
            let ord = match (left.get(i), right.get(j)) {
                (Some((lk, _)), Some((rk, _))) => self.cmp_keys(lk, rk),
                (Some(_), None) => Ordering::Less,
                (None, Some(_)) => Ordering::Greater,
                (None, None) => break,
            };
            let (k, outcome, pol, err_slot) = match ord {
                Ordering::Less => {
                    let (k, va) = &left[i];
                    i += 1;
                    let o = if cfg.left_pol == POL_KEEP {
                        Some(self.emit_join3_left(k, va, cfg, handlers)?)
                    } else {
                        None
                    };
                    (k, o, cfg.left_pol, &mut errs.left)
                }
                Ordering::Equal => {
                    let (k, va) = &left[i];
                    let (_, vb) = &right[j];
                    i += 1;
                    j += 1;
                    let o = if cfg.both_pol == POL_KEEP {
                        Some(self.emit_join3_both(k, va, vb, cfg, handlers)?)
                    } else {
                        None
                    };
                    (k, o, cfg.both_pol, &mut errs.both)
                }
                Ordering::Greater => {
                    let (k, vb) = &right[j];
                    j += 1;
                    let o = if cfg.right_pol == POL_KEEP {
                        Some(self.emit_join3_right(k, vb, cfg, handlers)?)
                    } else {
                        None
                    };
                    (k, o, cfg.right_pol, &mut errs.right)
                }
            };
            if pol == POL_ASSERT_EMPTY {
                assert_violated = true;
            } else if let Some(res) = outcome {
                let val = match res {
                    EvalOutcome::Value(v) => v,
                    dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
                };
                if cfg.has_handlers && val.is_atom() {
                    if err_slot.is_none() {
                        *err_slot = Some(val);
                    }
                } else {
                    out.insert(k.clone(), val);
                }
            }
        }
        if assert_violated {
            return Ok(EvalOutcome::Value(Value::atom(self.atoms.assert_empty)));
        }
        if let Some(err_atom) = errs.first_priority() {
            return Ok(EvalOutcome::Value(err_atom));
        }
        Ok(EvalOutcome::Value(Value::Family(out)))
    }

    fn emit_join3_left(
        &mut self,
        k: &Value,
        va: &Value,
        cfg: Join3Cfg,
        handlers: Option<&Join3Handlers>,
    ) -> Result<EvalOutcome, EvalBreak> {
        if let Some(h) = handlers {
            let two_arg = matches!(h.on_left, Value::Closure(ref c) if c.params.len() == 2);
            let call_args = if two_arg {
                vec![k.clone(), va.clone()]
            } else {
                vec![va.clone()]
            };
            return self
                .apply_value_call(h.on_left.clone(), call_args)
                .map_err(EvalBreak::Err);
        }
        let val = if cfg.both_pol == POL_KEEP {
            Value::Tuple(vec![va.clone(), absence_atom(cfg.right_abs, self.atoms)])
        } else if cfg.right_pol == POL_KEEP && cfg.both_pol == POL_DROP {
            Value::Atom {
                name: self.atoms.left,
                payload: vec![va.clone()],
            }
        } else {
            va.clone()
        };
        Ok(EvalOutcome::Value(val))
    }

    fn emit_join3_both(
        &mut self,
        k: &Value,
        va: &Value,
        vb: &Value,
        cfg: Join3Cfg,
        handlers: Option<&Join3Handlers>,
    ) -> Result<EvalOutcome, EvalBreak> {
        if let Some(h) = handlers {
            let three_arg = matches!(h.on_both, Value::Closure(ref c) if c.params.len() == 3);
            let call_args = if three_arg {
                vec![k.clone(), va.clone(), vb.clone()]
            } else {
                vec![va.clone(), vb.clone()]
            };
            return self
                .apply_value_call(h.on_both.clone(), call_args)
                .map_err(EvalBreak::Err);
        }
        let val = if cfg.left_semi {
            va.clone()
        } else {
            Value::Tuple(vec![va.clone(), vb.clone()])
        };
        Ok(EvalOutcome::Value(val))
    }

    fn emit_join3_right(
        &mut self,
        k: &Value,
        vb: &Value,
        cfg: Join3Cfg,
        handlers: Option<&Join3Handlers>,
    ) -> Result<EvalOutcome, EvalBreak> {
        if let Some(h) = handlers {
            let two_arg = matches!(h.on_right, Value::Closure(ref c) if c.params.len() == 2);
            let call_args = if two_arg {
                vec![k.clone(), vb.clone()]
            } else {
                vec![vb.clone()]
            };
            return self
                .apply_value_call(h.on_right.clone(), call_args)
                .map_err(EvalBreak::Err);
        }
        let val = if cfg.both_pol == POL_KEEP {
            Value::Tuple(vec![absence_atom(cfg.left_abs, self.atoms), vb.clone()])
        } else if cfg.left_pol == POL_KEEP && cfg.both_pol == POL_DROP {
            Value::Atom {
                name: self.atoms.right,
                payload: vec![vb.clone()],
            }
        } else {
            vb.clone()
        };
        Ok(EvalOutcome::Value(val))
    }

    /// Evaluates `Prim::JoinDiff` with operands `(old_coll, new_coll, mode_int)`.
    pub(crate) fn eval_join_diff(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let prim = Prim::JoinDiff;
        let [old_c, new_c, mode_val] = take_n::<3>(args, prim)?;
        let mode = expect_i64(&mode_val, prim)?;
        if old_c.is_atom() || new_c.is_atom() {
            let mut found = Vec::new();
            if old_c.is_atom() {
                found.push(old_c);
            }
            if new_c.is_atom() {
                found.push(new_c);
            }
            return Ok(merge_failure_atoms(found, self.atoms));
        }
        if let (Value::Lazy(f1), Value::Lazy(f2)) = (&old_c, &new_c)
            && let (
                Some(LazyFamilyNode::PMap { root: r1 }),
                Some(LazyFamilyNode::PMap { root: r2 }),
            ) = (self.families.get(*f1), self.families.get(*f2))
            && r1 == r2
        {
            return Ok(Value::Family(BTreeMap::new()));
        }
        let left = self.sorted_diff_entries_of(prim, "diff", old_c)?;
        let right = self.sorted_diff_entries_of(prim, "diff", new_c)?;
        Ok(Value::Family(self.merge_diff_entries(&left, &right, mode)?))
    }

    fn merge_diff_entries(
        &mut self,
        left: &[(Value, Value)],
        right: &[(Value, Value)],
        mode: i64,
    ) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        let mut out = BTreeMap::new();
        let (mut i, mut j) = (0usize, 0usize);
        while i < left.len() || j < right.len() {
            let ord = match (left.get(i), right.get(j)) {
                (Some((lk, _)), Some((rk, _))) => self.cmp_keys(lk, rk),
                (Some(_), None) => Ordering::Less,
                (None, Some(_)) => Ordering::Greater,
                (None, None) => break,
            };
            match ord {
                Ordering::Less => {
                    let (k, va) = &left[i];
                    i += 1;
                    record_diff_left(&mut out, k, va, mode, self.atoms);
                }
                Ordering::Equal => {
                    let (k, va) = &left[i];
                    let (_, vb) = &right[j];
                    i += 1;
                    j += 1;
                    if !self.diff_values_equal(va, vb)? {
                        record_diff_changed(&mut out, k, va, vb, mode, self.atoms);
                    }
                }
                Ordering::Greater => {
                    let (k, vb) = &right[j];
                    j += 1;
                    record_diff_right(&mut out, k, vb, mode, self.atoms);
                }
            }
        }
        Ok(out)
    }

    pub(crate) fn sorted_entries_of(
        &mut self,
        prim: Prim,
        op_name: &'static str,
        val: Value,
    ) -> Result<Vec<(Value, Value)>, EvalBreak> {
        let map = self.materialize_coll_entries(prim, op_name, val)?;
        let mut entries: Vec<(Value, Value)> = map.into_iter().collect();
        entries.sort_by(|(ka, _), (kb, _)| self.cmp_keys(ka, kb));
        Ok(entries)
    }
}

fn record_diff_left(
    out: &mut BTreeMap<Value, Value>,
    k: &Value,
    va: &Value,
    mode: i64,
    atoms: BuiltinAtoms,
) {
    if mode == DIFF_SYMMETRIC {
        out.insert(
            k.clone(),
            Value::Atom {
                name: atoms.removed,
                payload: vec![va.clone()],
            },
        );
    } else if mode == DIFF_LEFT_ONLY {
        out.insert(k.clone(), va.clone());
    }
}

fn record_diff_changed(
    out: &mut BTreeMap<Value, Value>,
    k: &Value,
    va: &Value,
    vb: &Value,
    mode: i64,
    atoms: BuiltinAtoms,
) {
    if mode == DIFF_SYMMETRIC {
        out.insert(
            k.clone(),
            Value::Atom {
                name: atoms.changed,
                payload: vec![Value::Tuple(vec![va.clone(), vb.clone()])],
            },
        );
    } else if mode == DIFF_ADDED_OR_CHANGED {
        out.insert(k.clone(), vb.clone());
    }
}

fn record_diff_right(
    out: &mut BTreeMap<Value, Value>,
    k: &Value,
    vb: &Value,
    mode: i64,
    atoms: BuiltinAtoms,
) {
    if mode == DIFF_SYMMETRIC {
        out.insert(
            k.clone(),
            Value::Atom {
                name: atoms.added,
                payload: vec![vb.clone()],
            },
        );
    } else if mode == DIFF_RIGHT_ONLY || mode == DIFF_ADDED_OR_CHANGED {
        out.insert(k.clone(), vb.clone());
    }
}

fn absence_atom(abs_tag: i64, atoms: BuiltinAtoms) -> Value {
    match abs_tag {
        ABS_NOT_FOUND => Value::atom(atoms.not_found),
        ABS_NONE => Value::atom(atoms.none),
        _ => Value::atom(atoms.none),
    }
}

fn check_join3_arg_atoms(
    lhs: &Value,
    rhs: &Value,
    handlers: Option<&Join3Handlers>,
    atoms: BuiltinAtoms,
) -> Option<Value> {
    let mut found = Vec::new();
    if lhs.is_atom() {
        found.push(lhs.clone());
    }
    if rhs.is_atom() {
        found.push(rhs.clone());
    }
    if let Some(h) = handlers {
        if h.on_left.is_atom() {
            found.push(h.on_left.clone());
        }
        if h.on_both.is_atom() {
            found.push(h.on_both.clone());
        }
        if h.on_right.is_atom() {
            found.push(h.on_right.clone());
        }
    }
    if found.is_empty() {
        None
    } else {
        Some(merge_failure_atoms(found, atoms))
    }
}
