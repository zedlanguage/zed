//! Small trusted 7-generator Zed kernel: values, arena-backed terms, and reference evaluator.
//!
//! Intentionally decoupled from type-emptiness search, pretty-printers, and
//! polynomial solvers so `zed-kernel` stays tiny, auditable, and fast to build.
//!
//! The seven kernel generators are:
//! 1. `Fam` — build a morphism over a domain
//! 2. `Reindex` — change keys with an explicit injectivity witness
//! 3. `Discard` — filter a morphism domain by a predicate
//! 4. `Fold` — collapse a level with an operator
//! 5. `Fix` — definedness or monotone fixpoint
//! 6. `Gen` — generation sequence over steps/waves
//! 7. `Port` — sole boundary to the outside world

use std::collections::BTreeMap;

use thiserror::Error;
use zed_intern::SymId;
use zed_num::{CanonF64, Int, NumError, Rat};

/// Compact arena handle for a kernel [`Term`] inside [`TermArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TermId(pub u32);

/// Errors returned by the reference kernel evaluator.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum KernelError {
    /// Referenced an out-of-bounds [`TermId`].
    #[error("unknown term id {0:?}")]
    InvalidTerm(TermId),
    /// Referenced an unbound variable.
    #[error("unbound variable {0:?}")]
    UnboundVar(SymId),
    /// Applied a primitive to values of incompatible kinds.
    #[error("type mismatch in primitive `{prim:?}`")]
    TypeMismatch {
        /// Primitive that failed.
        prim: Prim,
    },
    /// Invoked a kernel form whose runtime semantics belong to a later layer.
    #[error("kernel generator `{0}` is not yet runnable in the bootstrap evaluator")]
    NotYetRunnable(&'static str),
}

/// Core primitive operations in the kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Prim {
    /// Exact integer addition.
    Add,
    /// Exact integer subtraction.
    Sub,
    /// Exact integer multiplication.
    Mul,
    /// Floor integer division (returns `#divByZero` atom on 0).
    Div,
    /// Positive-modulus Euclidean remainder.
    Mod,
    /// Equality returning a `Bool`.
    Eq,
    /// Less-than returning a `Bool`.
    Lt,
}

/// Semantic value in the reference kernel.
///
/// Maps (`Family`) use `BTreeMap` so value ordering and equality are 100%
/// deterministic across runs and platforms.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Value {
    /// Unit value `()`.
    Unit,
    /// Boolean value.
    Bool(bool),
    /// Exact unbounded integer.
    Int(Int),
    /// Exact canonical rational.
    Rat(Rat),
    /// Canonical-NaN IEEE `f64`.
    F64(CanonF64),
    /// UTF-8 string value.
    Str(String),
    /// Named atom (used for both data tags and failure values like `#divByZero`).
    Atom {
        /// Interned atom name.
        name: SymId,
        /// Optional payload values.
        payload: Vec<Value>,
    },
    /// Fixed-arity tuple.
    Tuple(Vec<Value>),
    /// Extensional finite morphism `K -> V`.
    Family(BTreeMap<Value, Value>),
}

/// Core term AST including all seven Zed kernel generators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    /// Constant semantic value.
    Lit(Value),
    /// Variable lookup.
    Var(SymId),
    /// Local binding `let name = value in body`.
    Let {
        /// Bound variable symbol.
        name: SymId,
        /// Value term.
        value: TermId,
        /// Body term.
        body: TermId,
    },
    /// Primitive application.
    Prim {
        /// Primitive operator.
        prim: Prim,
        /// Operand terms.
        args: Vec<TermId>,
    },
    /// Conditional branch `if cond { then_br } else { else_br }`.
    If {
        /// Condition term.
        cond: TermId,
        /// True branch.
        then_br: TermId,
        /// False branch.
        else_br: TermId,
    },
    /// Generator 1: build a morphism over a finite domain.
    Fam {
        /// Domain term evaluating to a `Family`.
        domain: TermId,
        /// Bound key variable.
        key_var: SymId,
        /// Value body term.
        body: TermId,
    },
    /// Generator 2: reindex keys of a morphism.
    Reindex {
        /// Source morphism.
        source: TermId,
        /// Key-transform body over `key_var`.
        key_var: SymId,
        /// New key expression.
        new_key: TermId,
    },
    /// Generator 3: filter a morphism domain by a boolean predicate.
    Discard {
        /// Source morphism.
        source: TermId,
        /// Bound key variable.
        key_var: SymId,
        /// Bound value variable.
        val_var: SymId,
        /// Predicate term.
        pred: TermId,
    },
    /// Generator 4: collapse morphism values with a binary primitive and identity.
    Fold {
        /// Source morphism.
        source: TermId,
        /// Binary reduction primitive.
        op: Prim,
        /// Identity term for an empty domain.
        identity: TermId,
    },
    /// Generator 5: fixpoint over a step term.
    Fix {
        /// Self variable bound inside `step`.
        self_var: SymId,
        /// Step term.
        step: TermId,
    },
    /// Generator 6: generation sequence `(init, step, stop)`.
    Gen {
        /// Initial frame term.
        init: TermId,
        /// Step term.
        step: TermId,
        /// Termination predicate term.
        stop: TermId,
    },
    /// Generator 7: named external port boundary.
    Port {
        /// Interned port name.
        name: SymId,
    },
}

/// Flat owning arena of kernel terms.
#[derive(Clone, Debug, Default)]
pub struct TermArena {
    terms: Vec<Term>,
}

impl TermArena {
    /// Creates an empty term arena.
    #[must_use]
    pub const fn new() -> Self {
        Self { terms: Vec::new() }
    }

    /// Allocates `term` and returns its [`TermId`].
    pub fn alloc(&mut self, term: Term) -> TermId {
        let id = TermId(u32::try_from(self.terms.len()).unwrap_or(u32::MAX));
        self.terms.push(term);
        id
    }

    /// Borrows the term at `id`.
    #[must_use]
    pub fn get(&self, id: TermId) -> Option<&Term> {
        self.terms.get(id.0 as usize)
    }

    /// Returns the number of allocated terms.
    #[must_use]
    pub fn len(&self) -> usize {
        self.terms.len()
    }

    /// Returns `true` when the arena is empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }
}

/// Failure atom names injected explicitly by the caller (no global interner).
#[derive(Clone, Copy, Debug)]
pub struct BuiltinAtoms {
    /// `#divByZero`
    pub div_by_zero: SymId,
}

/// Deterministic big-step reference evaluator over [`TermArena`].
pub fn eval(
    arena: &TermArena,
    root: TermId,
    env: &mut BTreeMap<SymId, Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let term = arena.get(root).ok_or(KernelError::InvalidTerm(root))?;
    match term {
        Term::Lit(v) => Ok(v.clone()),
        Term::Var(sym) => env.get(sym).cloned().ok_or(KernelError::UnboundVar(*sym)),
        Term::Let { name, value, body } => {
            let val = eval(arena, *value, env, atoms)?;
            let prev = env.insert(*name, val);
            let res = eval(arena, *body, env, atoms);
            restore_binding(env, *name, prev);
            res
        }
        Term::Prim { prim, args } => {
            let mut vals = Vec::with_capacity(args.len());
            for &arg in args {
                vals.push(eval(arena, arg, env, atoms)?);
            }
            eval_prim(*prim, &vals, atoms)
        }
        Term::If {
            cond,
            then_br,
            else_br,
        } => match eval(arena, *cond, env, atoms)? {
            Value::Bool(true) => eval(arena, *then_br, env, atoms),
            Value::Bool(false) => eval(arena, *else_br, env, atoms),
            _ => Err(KernelError::TypeMismatch { prim: Prim::Eq }),
        },
        Term::Fam {
            domain,
            key_var,
            body,
        } => {
            let Value::Family(dom) = eval(arena, *domain, env, atoms)? else {
                return Err(KernelError::TypeMismatch { prim: Prim::Eq });
            };
            let mut out = BTreeMap::new();
            for key in dom.into_keys() {
                let prev = env.insert(*key_var, key.clone());
                let val = eval(arena, *body, env, atoms);
                restore_binding(env, *key_var, prev);
                out.insert(key, val?);
            }
            Ok(Value::Family(out))
        }
        Term::Discard {
            source,
            key_var,
            val_var,
            pred,
        } => {
            let Value::Family(src) = eval(arena, *source, env, atoms)? else {
                return Err(KernelError::TypeMismatch { prim: Prim::Eq });
            };
            let mut out = BTreeMap::new();
            for (k, v) in src {
                let pk = env.insert(*key_var, k.clone());
                let pv = env.insert(*val_var, v.clone());
                let keep = eval(arena, *pred, env, atoms);
                restore_binding(env, *val_var, pv);
                restore_binding(env, *key_var, pk);
                if matches!(keep?, Value::Bool(true)) {
                    out.insert(k, v);
                }
            }
            Ok(Value::Family(out))
        }
        Term::Fold {
            source,
            op,
            identity,
        } => {
            let Value::Family(src) = eval(arena, *source, env, atoms)? else {
                return Err(KernelError::TypeMismatch { prim: *op });
            };
            let mut acc = eval(arena, *identity, env, atoms)?;
            for v in src.into_values() {
                acc = eval_prim(*op, &[acc, v], atoms)?;
            }
            Ok(acc)
        }
        Term::Reindex { .. } => Err(KernelError::NotYetRunnable("reindex")),
        Term::Fix { .. } => Err(KernelError::NotYetRunnable("fix")),
        Term::Gen { .. } => Err(KernelError::NotYetRunnable("gen")),
        Term::Port { .. } => Err(KernelError::NotYetRunnable("port")),
    }
}

fn restore_binding(env: &mut BTreeMap<SymId, Value>, key: SymId, prev: Option<Value>) {
    match prev {
        Some(old) => {
            env.insert(key, old);
        }
        None => {
            env.remove(&key);
        }
    }
}

fn eval_prim(prim: Prim, args: &[Value], atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    match (prim, args) {
        (Prim::Add, [Value::Int(a), Value::Int(b)]) => Ok(Value::Int(a.add(b))),
        (Prim::Sub, [Value::Int(a), Value::Int(b)]) => Ok(Value::Int(a.sub(b))),
        (Prim::Mul, [Value::Int(a), Value::Int(b)]) => Ok(Value::Int(a.mul(b))),
        (Prim::Div, [Value::Int(a), Value::Int(b)]) => match a.div_floor(b) {
            Ok(q) => Ok(Value::Int(q)),
            Err(NumError::DivisionByZero) => Ok(Value::Atom {
                name: atoms.div_by_zero,
                payload: Vec::new(),
            }),
            Err(_) => Err(KernelError::TypeMismatch { prim }),
        },
        (Prim::Mod, [Value::Int(a), Value::Int(b)]) => match a.rem_positive(b) {
            Ok(r) => Ok(Value::Int(r)),
            Err(_) => Ok(Value::Atom {
                name: atoms.div_by_zero,
                payload: Vec::new(),
            }),
        },
        (Prim::Eq, [a, b]) => Ok(Value::Bool(a == b)),
        (Prim::Lt, [Value::Int(a), Value::Int(b)]) => Ok(Value::Bool(a < b)),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;

    use super::*;

    #[test]
    fn evaluates_all_prims_control_flow_generators_and_errors() {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms {
            div_by_zero: interner.intern("divByZero"),
        };
        let k = interner.intern("k");
        let v = interner.intern("v");
        let x = interner.intern("x");

        let mut arena = TermArena::new();
        assert!(arena.is_empty());
        let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
        let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
        let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
        let seven = arena.alloc(Term::Lit(Value::Int(Int::from(7))));
        let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
        assert_eq!(arena.len(), 5);

        let mut env = BTreeMap::new();
        assert_eq!(
            eval(&arena, TermId(999), &mut env, atoms),
            Err(KernelError::InvalidTerm(TermId(999)))
        );
        let var_x = arena.alloc(Term::Var(x));
        assert_eq!(
            eval(&arena, var_x, &mut env, atoms),
            Err(KernelError::UnboundVar(x))
        );

        // Let with shadowing and restoration
        let inner_let = arena.alloc(Term::Let {
            name: x,
            value: seven,
            body: var_x,
        });
        let outer_let = arena.alloc(Term::Let {
            name: x,
            value: one,
            body: inner_let,
        });
        assert_eq!(
            eval(&arena, outer_let, &mut env, atoms),
            Ok(Value::Int(Int::from(7)))
        );
        assert!(env.is_empty());

        // All primitives + error cases
        let sub = arena.alloc(Term::Prim {
            prim: Prim::Sub,
            args: vec![seven, three],
        });
        assert_eq!(
            eval(&arena, sub, &mut env, atoms),
            Ok(Value::Int(Int::from(4)))
        );
        let div_ok = arena.alloc(Term::Prim {
            prim: Prim::Div,
            args: vec![seven, three],
        });
        assert_eq!(
            eval(&arena, div_ok, &mut env, atoms),
            Ok(Value::Int(Int::from(2)))
        );
        let div0 = arena.alloc(Term::Prim {
            prim: Prim::Div,
            args: vec![one, zero],
        });
        assert_eq!(
            eval(&arena, div0, &mut env, atoms),
            Ok(Value::Atom {
                name: atoms.div_by_zero,
                payload: Vec::new(),
            })
        );
        let mod_ok = arena.alloc(Term::Prim {
            prim: Prim::Mod,
            args: vec![seven, three],
        });
        assert_eq!(
            eval(&arena, mod_ok, &mut env, atoms),
            Ok(Value::Int(Int::from(1)))
        );
        let mod0 = arena.alloc(Term::Prim {
            prim: Prim::Mod,
            args: vec![seven, zero],
        });
        assert_eq!(
            eval(&arena, mod0, &mut env, atoms),
            Ok(Value::Atom {
                name: atoms.div_by_zero,
                payload: Vec::new(),
            })
        );
        let eq_t = arena.alloc(Term::Prim {
            prim: Prim::Eq,
            args: vec![two, two],
        });
        assert_eq!(eval(&arena, eq_t, &mut env, atoms), Ok(Value::Bool(true)));
        let lt_t = arena.alloc(Term::Prim {
            prim: Prim::Lt,
            args: vec![one, two],
        });
        assert_eq!(eval(&arena, lt_t, &mut env, atoms), Ok(Value::Bool(true)));
        let bad_prim = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![one],
        });
        assert_eq!(
            eval(&arena, bad_prim, &mut env, atoms),
            Err(KernelError::TypeMismatch { prim: Prim::Add })
        );

        // If branches + non-bool condition error
        let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
        let b_false = arena.alloc(Term::Lit(Value::Bool(false)));
        let if_t = arena.alloc(Term::If {
            cond: b_true,
            then_br: one,
            else_br: two,
        });
        let if_f = arena.alloc(Term::If {
            cond: b_false,
            then_br: one,
            else_br: two,
        });
        let if_bad = arena.alloc(Term::If {
            cond: one,
            then_br: one,
            else_br: two,
        });
        assert_eq!(
            eval(&arena, if_t, &mut env, atoms),
            Ok(Value::Int(Int::from(1)))
        );
        assert_eq!(
            eval(&arena, if_f, &mut env, atoms),
            Ok(Value::Int(Int::from(2)))
        );
        assert!(matches!(
            eval(&arena, if_bad, &mut env, atoms),
            Err(KernelError::TypeMismatch { .. })
        ));

        // Fam + Discard + Fold
        let mut dom_map = BTreeMap::new();
        for i in 1..=4 {
            dom_map.insert(Value::Int(Int::from(i)), Value::Unit);
        }
        let dom = arena.alloc(Term::Lit(Value::Family(dom_map)));
        let k_var = arena.alloc(Term::Var(k));
        let v_var = arena.alloc(Term::Var(v));
        let doubled = arena.alloc(Term::Prim {
            prim: Prim::Mul,
            args: vec![k_var, two],
        });
        let fam = arena.alloc(Term::Fam {
            domain: dom,
            key_var: k,
            body: doubled,
        });
        let pred = arena.alloc(Term::Prim {
            prim: Prim::Lt,
            args: vec![two, v_var],
        });
        let filtered = arena.alloc(Term::Discard {
            source: fam,
            key_var: k,
            val_var: v,
            pred,
        });
        let fold = arena.alloc(Term::Fold {
            source: filtered,
            op: Prim::Add,
            identity: zero,
        });
        // values: 2, 4, 6, 8 -> keep > 2 -> 4 + 6 + 8 = 18
        assert_eq!(
            eval(&arena, fold, &mut env, atoms),
            Ok(Value::Int(Int::from(18)))
        );

        // Non-family errors and not-yet-runnable generators
        let bad_fam = arena.alloc(Term::Fam {
            domain: one,
            key_var: k,
            body: one,
        });
        let bad_disc = arena.alloc(Term::Discard {
            source: one,
            key_var: k,
            val_var: v,
            pred: b_true,
        });
        let bad_fold = arena.alloc(Term::Fold {
            source: one,
            op: Prim::Add,
            identity: zero,
        });
        assert!(eval(&arena, bad_fam, &mut env, atoms).is_err());
        assert!(eval(&arena, bad_disc, &mut env, atoms).is_err());
        assert!(eval(&arena, bad_fold, &mut env, atoms).is_err());

        for (term, name) in [
            (
                Term::Reindex {
                    source: dom,
                    key_var: k,
                    new_key: k_var,
                },
                "reindex",
            ),
            (
                Term::Fix {
                    self_var: x,
                    step: one,
                },
                "fix",
            ),
            (
                Term::Gen {
                    init: zero,
                    step: one,
                    stop: b_true,
                },
                "gen",
            ),
            (Term::Port { name: x }, "port"),
        ] {
            let tid = arena.alloc(term);
            assert_eq!(
                eval(&arena, tid, &mut env, atoms),
                Err(KernelError::NotYetRunnable(name))
            );
        }
    }
}
