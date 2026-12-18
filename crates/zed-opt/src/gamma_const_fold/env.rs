//! Scoped dominator fact environment, pure predicate evaluation, and `Gamma`
//! branch-predicate extraction for [`super`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::{ConstVal, NodeKind, PrimOp, Purity, ValueId, ValueOrigin, ZirModule, ZirType};

/// Maximum predicate AST steps inspected when extracting facts from one `Gamma`
/// scrutinee, bounding per-`Gamma` extraction to `O(1)`.
const MAX_PRED_EXTRACT_STEPS: usize = 32;

/// Exact constant or atom-tag fact known to hold for a [`ValueId`] in the
/// current dominator scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum KnownFact {
    Bool(bool),
    Int(i128),
    Atom(SymId),
    AtomTag(SymId),
}

/// Negated disequality or negated atom-tag fact known in the current dominator
/// scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[expect(
    clippy::enum_variant_names,
    reason = "negative fact variants all denote negated predicates"
)]
pub(super) enum NegFact {
    NotInt(i128),
    NotAtom(SymId),
    NotAtomTag(SymId),
}

/// Fact refined on a specific [`ValueId`] upon entering a `Gamma` arm.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ArmFact {
    Pos(ValueId, KnownFact),
    Neg(ValueId, NegFact),
}

enum UndoEntry {
    Fact {
        vid: ValueId,
        prev: Option<KnownFact>,
    },
    Neg {
        vid: ValueId,
        neg: NegFact,
    },
}

/// Trail-backed dominator-scoped fact table supporting `O(1)` scope push/pop.
#[derive(Default)]
pub(super) struct ScopedEnv {
    facts: FastHashMap<ValueId, KnownFact>,
    negs: FastHashSet<(ValueId, NegFact)>,
    neg_by_val: FastHashMap<ValueId, Vec<NegFact>>,
    trail: Vec<UndoEntry>,
}

impl ScopedEnv {
    pub(super) fn mark(&self) -> usize {
        self.trail.len()
    }

    pub(super) fn rollback(&mut self, mark: usize) {
        while self.trail.len() > mark {
            if let Some(entry) = self.trail.pop() {
                match entry {
                    UndoEntry::Fact { vid, prev } => match prev {
                        Some(f) => {
                            self.facts.insert(vid, f);
                        }
                        None => {
                            self.facts.remove(&vid);
                        }
                    },
                    UndoEntry::Neg { vid, neg } => {
                        self.negs.remove(&(vid, neg));
                        if let Some(list) = self.neg_by_val.get_mut(&vid) {
                            list.pop();
                            if list.is_empty() {
                                self.neg_by_val.remove(&vid);
                            }
                        }
                    }
                }
            }
        }
    }

    pub(super) fn get_fact(&self, vid: ValueId) -> Option<KnownFact> {
        self.facts.get(&vid).copied()
    }

    pub(super) fn has_neg(&self, vid: ValueId, neg: NegFact) -> bool {
        self.negs.contains(&(vid, neg))
    }

    pub(super) fn set_fact(&mut self, vid: ValueId, fact: KnownFact) -> bool {
        let prev = self.facts.get(&vid).copied();
        if prev == Some(fact) {
            return false;
        }
        self.facts.insert(vid, fact);
        self.trail.push(UndoEntry::Fact { vid, prev });
        true
    }

    pub(super) fn add_neg(&mut self, vid: ValueId, neg: NegFact) -> bool {
        if !self.negs.insert((vid, neg)) {
            return false;
        }
        self.neg_by_val.entry(vid).or_default().push(neg);
        self.trail.push(UndoEntry::Neg { vid, neg });
        true
    }

    pub(super) fn apply_arm_fact(&mut self, fact: ArmFact) -> bool {
        match fact {
            ArmFact::Pos(v, k) => self.set_fact(v, k),
            ArmFact::Neg(v, n) => self.add_neg(v, n),
        }
    }

    pub(super) fn copy_from(&mut self, src: ValueId, dst: ValueId) {
        if let Some(f) = self.get_fact(src) {
            self.set_fact(dst, f);
        }
        if let Some(negs) = self.neg_by_val.get(&src).cloned() {
            for neg in negs {
                self.add_neg(dst, neg);
            }
        }
    }
}

/// Converts a scalar [`ConstVal`] into a [`KnownFact`] when trackable.
pub(super) fn const_to_fact(c: &ConstVal) -> Option<KnownFact> {
    match c {
        ConstVal::Bool(b) => Some(KnownFact::Bool(*b)),
        ConstVal::Int(n) => n.to_i128().map(KnownFact::Int),
        ConstVal::Atom(sym) => Some(KnownFact::Atom(*sym)),
        _ => None,
    }
}

/// Resolves a constant branch index for a `Gamma` scrutinee in `env`.
pub(super) fn static_gamma_arm(env: &ScopedEnv, sel: ValueId, br_count: usize) -> Option<usize> {
    if br_count == 1 {
        return Some(0);
    }
    match env.get_fact(sel)? {
        KnownFact::Bool(b) => {
            let idx = usize::from(b);
            (idx < br_count).then_some(idx)
        }
        KnownFact::Int(k) => usize::try_from(k).ok().filter(|&i| i < br_count),
        KnownFact::Atom(_) | KnownFact::AtomTag(_) => None,
    }
}

fn is_pure_val(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_none_or(|f| f.purity == Purity::Pure)
}

fn is_exact_eq_type(module: &ZirModule, vid: ValueId) -> bool {
    matches!(
        module.edge_fact(vid).map(|f| &f.ty),
        Some(ZirType::Bool | ZirType::Int | ZirType::Atom(_) | ZirType::Unit)
    )
}

/// Evaluates a pure primitive node against `env`, returning a folded
/// [`ConstVal`] when its result is statically determined.
pub(super) fn eval_prim_with_env(
    module: &ZirModule,
    env: &ScopedEnv,
    op: PrimOp,
    ins: &[ValueId],
) -> Option<ConstVal> {
    match (op, ins) {
        (PrimOp::Not, [a]) => match env.get_fact(*a)? {
            KnownFact::Bool(b) => Some(ConstVal::Bool(!b)),
            _ => None,
        },
        (PrimOp::And, [a, b]) => eval_bool_binop(module, env, *a, *b, false),
        (PrimOp::Or, [a, b]) => eval_bool_binop(module, env, *a, *b, true),
        (PrimOp::Eq, [a, b]) => eval_eq_ne(module, env, *a, *b, true),
        (PrimOp::Ne, [a, b]) => eval_eq_ne(module, env, *a, *b, false),
        (PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge, [a, b]) => {
            let (KnownFact::Int(x), KnownFact::Int(y)) = (env.get_fact(*a)?, env.get_fact(*b)?)
            else {
                return None;
            };
            let res = match op {
                PrimOp::Lt => x < y,
                PrimOp::Le => x <= y,
                PrimOp::Gt => x > y,
                _ => x >= y,
            };
            Some(ConstVal::Bool(res))
        }
        (PrimOp::AtomTag, [a]) => match env.get_fact(*a)? {
            KnownFact::Atom(s) | KnownFact::AtomTag(s) => Some(ConstVal::Atom(s)),
            _ => None,
        },
        (PrimOp::AtomIs(tag), [a]) => match env.get_fact(*a) {
            Some(KnownFact::Atom(s) | KnownFact::AtomTag(s)) => Some(ConstVal::Bool(s == tag)),
            _ if env.has_neg(*a, NegFact::NotAtomTag(tag))
                || env.has_neg(*a, NegFact::NotAtom(tag)) =>
            {
                Some(ConstVal::Bool(false))
            }
            _ => None,
        },
        (PrimOp::IsAnyAtom, [a]) => match env.get_fact(*a)? {
            KnownFact::Atom(_) | KnownFact::AtomTag(_) => Some(ConstVal::Bool(true)),
            _ => None,
        },
        _ => None,
    }
}

fn eval_bool_binop(
    module: &ZirModule,
    env: &ScopedEnv,
    a: ValueId,
    b: ValueId,
    absorbing: bool,
) -> Option<ConstVal> {
    let fa = match env.get_fact(a) {
        Some(KnownFact::Bool(v)) => Some(v),
        _ => None,
    };
    let fb = match env.get_fact(b) {
        Some(KnownFact::Bool(v)) => Some(v),
        _ => None,
    };
    match (fa, fb) {
        (Some(va), Some(vb)) => Some(ConstVal::Bool(if absorbing { va || vb } else { va && vb })),
        (Some(v), None) if v == absorbing && is_pure_val(module, b) => Some(ConstVal::Bool(v)),
        (None, Some(v)) if v == absorbing && is_pure_val(module, a) => Some(ConstVal::Bool(v)),
        _ => None,
    }
}

fn eval_eq_ne(
    module: &ZirModule,
    env: &ScopedEnv,
    a: ValueId,
    b: ValueId,
    is_eq: bool,
) -> Option<ConstVal> {
    if a == b && is_exact_eq_type(module, a) {
        return Some(ConstVal::Bool(is_eq));
    }
    match (env.get_fact(a), env.get_fact(b)) {
        (Some(KnownFact::Bool(x)), Some(KnownFact::Bool(y))) => {
            Some(ConstVal::Bool((x == y) == is_eq))
        }
        (Some(KnownFact::Int(x)), Some(KnownFact::Int(y))) => {
            Some(ConstVal::Bool((x == y) == is_eq))
        }
        (Some(KnownFact::Atom(x)), Some(KnownFact::Atom(y))) => {
            Some(ConstVal::Bool((x == y) == is_eq))
        }
        (None, Some(KnownFact::Int(k))) if env.has_neg(a, NegFact::NotInt(k)) => {
            Some(ConstVal::Bool(!is_eq))
        }
        (Some(KnownFact::Int(k)), None) if env.has_neg(b, NegFact::NotInt(k)) => {
            Some(ConstVal::Bool(!is_eq))
        }
        (None, Some(KnownFact::Atom(s))) if env.has_neg(a, NegFact::NotAtom(s)) => {
            Some(ConstVal::Bool(!is_eq))
        }
        (Some(KnownFact::Atom(s)), None) if env.has_neg(b, NegFact::NotAtom(s)) => {
            Some(ConstVal::Bool(!is_eq))
        }
        _ => None,
    }
}

/// Extracts per-arm dominating path facts for a `Gamma` scrutinee `sel`.
pub(super) fn extract_gamma_arm_facts(
    module: &ZirModule,
    env: &ScopedEnv,
    sel: ValueId,
    br_count: usize,
) -> Vec<Vec<ArmFact>> {
    let mut arms = vec![Vec::new(); br_count];
    if br_count == 2 && !matches!(module.edge_fact(sel).map(|f| &f.ty), Some(ZirType::Int)) {
        let mut true_facts = Vec::new();
        let mut false_facts = Vec::new();
        extract_bool_pred_facts(module, env, sel, true, &mut true_facts);
        extract_bool_pred_facts(module, env, sel, false, &mut false_facts);
        arms[0] = false_facts;
        arms[1] = true_facts;
    } else if matches!(module.edge_fact(sel).map(|f| &f.ty), Some(ZirType::Int)) {
        for (idx, arm) in arms.iter_mut().enumerate() {
            arm.push(ArmFact::Pos(sel, KnownFact::Int(idx as i128)));
        }
    }
    arms
}

fn extract_bool_pred_facts(
    module: &ZirModule,
    env: &ScopedEnv,
    root: ValueId,
    polarity: bool,
    out: &mut Vec<ArmFact>,
) {
    let mut work = vec![(root, polarity)];
    let mut steps = 0usize;
    while let Some((vid, pol)) = work.pop() {
        if steps >= MAX_PRED_EXTRACT_STEPS {
            break;
        }
        steps += 1;
        out.push(ArmFact::Pos(vid, KnownFact::Bool(pol)));
        let Some(ValueOrigin::NodeOutput { node: nid, .. }) =
            module.values.get(vid).map(|v| v.origin)
        else {
            continue;
        };
        let Some(NodeKind::Prim(op)) = module.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        match (op, ins) {
            (PrimOp::Not, [a]) => work.push((*a, !pol)),
            (PrimOp::And, [a, b]) if pol => {
                work.push((*a, true));
                work.push((*b, true));
            }
            (PrimOp::Or, [a, b]) if !pol => {
                work.push((*a, false));
                work.push((*b, false));
            }
            (PrimOp::AtomIs(tag), [a]) => {
                let fact = if pol {
                    ArmFact::Pos(*a, KnownFact::AtomTag(tag))
                } else {
                    ArmFact::Neg(*a, NegFact::NotAtomTag(tag))
                };
                out.push(fact);
            }
            (PrimOp::Eq, [a, b]) => push_eq_facts(env, *a, *b, pol, out),
            (PrimOp::Ne, [a, b]) => push_eq_facts(env, *a, *b, !pol, out),
            _ => {}
        }
    }
}

fn push_eq_facts(env: &ScopedEnv, a: ValueId, b: ValueId, eq_holds: bool, out: &mut Vec<ArmFact>) {
    let pair = match (env.get_fact(a), env.get_fact(b)) {
        (None, Some(k)) => Some((a, k)),
        (Some(k), None) => Some((b, k)),
        _ => None,
    };
    let Some((target, fact)) = pair else {
        return;
    };
    if eq_holds {
        out.push(ArmFact::Pos(target, fact));
    } else {
        match fact {
            KnownFact::Bool(bv) => out.push(ArmFact::Pos(target, KnownFact::Bool(!bv))),
            KnownFact::Int(k) => out.push(ArmFact::Neg(target, NegFact::NotInt(k))),
            KnownFact::Atom(s) => out.push(ArmFact::Neg(target, NegFact::NotAtom(s))),
            KnownFact::AtomTag(_) => {}
        }
    }
}
