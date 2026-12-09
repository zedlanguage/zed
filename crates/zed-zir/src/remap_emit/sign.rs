//! Domain evidence for even powers in remap certificates.
#![forbid(unsafe_code)]

use zed_hash::FastHashMap;

use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, NodeId, NodeKind, PrimOp, Region, ValueId, ValueOrigin, ZirModule};
use crate::remap::{ZirInjectivityCert, ZirWitnessDetail};

fn producer(module: &ZirModule, value: ValueId) -> Option<(NodeId, NodeKind)> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(value)?.origin else {
        return None;
    };
    Some((node, module.nodes.get(node)?.kind))
}

fn literal(module: &ZirModule, value: ValueId) -> Option<u32> {
    let (_, NodeKind::Const(id)) = producer(module, value)? else {
        return None;
    };
    let ConstVal::Int(n) = module.const_val(id)? else {
        return None;
    };
    n.to_u32()
}

fn projection(module: &ZirModule, value: ValueId, key: ValueId) -> Option<u32> {
    let (node, op) = producer(module, value)?;
    match (op, module.node_inputs(node)?) {
        (NodeKind::Prim(PrimOp::TupleGet(i)), [base]) if *base == key => Some(i),
        (NodeKind::Prim(PrimOp::ArrayGet), [base, index]) if *base == key => {
            literal(module, *index)
        }
        _ => None,
    }
}

fn one_signed(fact: &EdgeFact) -> bool {
    fact.ty == ZirType::Int
        && fact.domain.as_ref().is_some_and(|dom| {
            dom.is_bottom
                || dom.interval.as_ref().is_some_and(|iv| {
                    iv.lo.as_ref().is_some_and(|lo| !lo.is_negative())
                        || iv.hi.as_ref().is_some_and(|hi| !hi.is_positive())
                })
                || dom.finite_set.as_ref().is_some_and(|vals| {
                    vals.iter().all(|v| !v.is_negative()) || vals.iter().all(|v| !v.is_positive())
                })
        })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Constant,
    Coordinate(u32),
    Other,
}

impl Source {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Constant, src) | (src, Self::Constant) => src,
            (lhs, rhs) if lhs == rhs => lhs,
            _ => Self::Other,
        }
    }
}

#[derive(Default)]
struct TupleEvidence {
    // The producer orders single-coordinate groups by input position, even when
    // output fields are permuted. Singleton inputs do not form groups.
    active: Vec<u32>,
    domains: FastHashMap<u32, bool>,
    powers: FastHashMap<(u32, u32), bool>,
    all_bases: FastHashMap<u32, bool>,
}

impl TupleEvidence {
    fn projection(&mut self, index: u32, fact: &EdgeFact) {
        *self.domains.entry(index).or_insert(true) &= one_signed(fact);
        let interval = fact.domain.as_ref().and_then(|d| d.interval.as_ref());
        if !interval.is_some_and(|iv| iv.lo.is_some() && iv.lo == iv.hi) {
            self.active.push(index);
        }
    }

    fn proves(&self, arity: usize, exp: u32, group: Option<(u32, u32)>) -> bool {
        let coordinate = match group {
            Some((_, n)) if n as usize > arity => return false,
            Some((i, n)) if n as usize == arity => Some(i),
            Some((i, n)) if n as usize == self.active.len() => Some(self.active[i as usize]),
            None if self.active.len() == 1 => Some(self.active[0]),
            _ => None,
        };
        if let Some(index) = coordinate {
            self.domains.get(&index) == Some(&true) && self.powers.get(&(index, exp)) == Some(&true)
        } else {
            // A packed group can cover several coordinates. Its ordinal need not
            // identify an input, so check every possible base for this exponent.
            self.all_bases.get(&exp) == Some(&true)
        }
    }
}

// Walk the returned key DAG in postorder. A projection is a source, a literal
// adds no dependency, and arithmetic on one coordinate retains its identity as
// a dependency (e.g. the producer normalizes k[i] + 0 before certifying it).
fn tuple_evidence(module: &ZirModule, body: &Region, key: ValueId, arity: usize) -> TupleEvidence {
    let mut evidence = TupleEvidence::default();
    let mut sources = FastHashMap::default();
    let mut work: Vec<_> = body.results.iter().map(|&v| (v, false)).collect();
    while let Some((value, exit)) = work.pop() {
        if !exit {
            if sources.contains_key(&value) {
                continue;
            }
            sources.insert(value, Source::Other);
        }
        let Some((node, kind)) = producer(module, value) else {
            continue;
        };
        let Some(args) = module.node_inputs(node) else {
            continue;
        };
        if let Some(index) = projection(module, value, key) {
            if (index as usize) < arity
                && let Some(fact) = module.edge_fact(value)
            {
                evidence.projection(index, fact);
                sources.insert(value, Source::Coordinate(index));
            }
        } else if let NodeKind::Const(_) = kind {
            sources.insert(value, Source::Constant);
        } else if exit {
            let source = |v: &ValueId| sources.get(v).copied().unwrap_or(Source::Other);
            if kind == NodeKind::Prim(PrimOp::Pow)
                && let [base, exponent] = args
                && let Some(exp) = literal(module, *exponent)
            {
                let mut signed = false;
                if let Source::Coordinate(i) = source(base) {
                    signed = evidence.domains.get(&i) == Some(&true)
                        && module.edge_fact(*base).is_some_and(one_signed);
                    *evidence.powers.entry((i, exp)).or_insert(true) &= signed;
                }
                *evidence.all_bases.entry(exp).or_insert(true) &= signed;
            }
            let dependencies = args.iter().map(source).fold(Source::Constant, Source::join);
            sources.insert(value, dependencies);
        } else {
            work.push((value, true));
            work.extend(args.iter().map(|v| (*v, false)));
        }
    }
    evidence.active.sort_unstable();
    evidence.active.dedup();
    evidence
}

fn lambda_key(module: &ZirModule, node: NodeId) -> Option<(&Region, ValueId, &EdgeFact)> {
    let lambda = *module.node_inputs(node)?.get(1)?;
    let (_, NodeKind::Lambda { body, .. }) = producer(module, lambda)? else {
        return None;
    };
    let body = module.regions.get(body)?;
    let key = *body.params.first()?;
    Some((body, key, module.edge_fact(key)?))
}

fn tuple_arity(ty: &ZirType) -> Option<usize> {
    match ty {
        ZirType::Tuple(items) => Some(items.len()),
        ZirType::Union(arms) => {
            let ZirType::Tuple(first) = arms.first()? else {
                return None;
            };
            arms.iter()
                .all(|arm| matches!(arm, ZirType::Tuple(items) if items.len() == first.len()))
                .then_some(first.len())
        }
        _ => None,
    }
}

pub(super) fn validate_power_domains(
    module: &ZirModule,
    node: NodeId,
    cert: &ZirInjectivityCert,
) -> bool {
    // Single-coordinate groups are emitted in input coordinate order. Retain the
    // group count too: singleton domains can be omitted, and a group can pack
    // several coordinates, so a group ordinal alone need not be a tuple index.
    let mut stack = vec![(cert, None)];
    let mut required = Vec::new();
    while let Some((cur, group)) = stack.pop() {
        if let ZirWitnessDetail::MonotonePower { exp } = cur.detail
            && exp >= 2
            && exp % 2 == 0
        {
            required.push((exp, group));
        }
        for (i, child) in cur.sub_witnesses.iter().enumerate() {
            let coordinate = match cur.detail {
                ZirWitnessDetail::ComponentProduct { groups } => Some((i as u32, groups)),
                _ => group,
            };
            stack.push((child, coordinate));
        }
    }
    if required.is_empty() {
        return true;
    }
    let Some((body, key, fact)) = lambda_key(module, node) else {
        return false;
    };
    if fact.ty == ZirType::Int {
        return required
            .iter()
            .all(|(_, group)| group.is_none_or(|(i, n)| i == 0 && n == 1))
            && one_signed(fact);
    }
    let Some(arity) = tuple_arity(&fact.ty) else {
        return false;
    };
    let evidence = tuple_evidence(module, body, key, arity);
    required
        .into_iter()
        .all(|(exp, group)| evidence.proves(arity, exp, group))
}

#[cfg(test)]
#[path = "sign_tests.rs"]
mod tests;
