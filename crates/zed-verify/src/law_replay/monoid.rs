//! Self-contained exact monoid classification, linear side-condition problem
//! builders, and port-commutation policy checks for independent law replay.

use zed_intern::SymId;
use zed_num::{Int, Rat};
use zed_zir::{
    ConstVal, KeyStep, LineageTransform, NodeId, NodeKind, PrimOp, ValueId, ZirModule, ZirType,
};

use crate::{LinearIneq, LinearProblem, LinearTerm, VarDomain};

use super::index::ReplayIndex;
use super::{LawReplayContext, PortCommutePolicy};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MonoidKind {
    Add,
    Mul,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    Concat,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Carrier {
    Int,
    Rat,
    Bool,
    F64,
    F32,
    Bytes,
    Array,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IdentityKind {
    IntZero,
    IntOne,
    IntMinusOne,
    RatZero,
    RatOne,
    BoolTrue,
    BoolFalse,
    FloatNegZero,
    FloatOne,
    EmptyBytes,
    EmptyArray,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct MonoidProps {
    pub(crate) associative: bool,
    pub(crate) commutative: bool,
    pub(crate) idempotent: bool,
    pub(crate) exact: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ScanMonoid {
    pub(crate) op: MonoidKind,
    pub(crate) carrier: Carrier,
    pub(crate) identity: IdentityKind,
    pub(crate) props: MonoidProps,
}

pub(crate) fn const_i64(module: &ZirModule, idx: &ReplayIndex, vid: ValueId) -> Option<i64> {
    match idx.const_of(module, vid)? {
        ConstVal::Int(n) => n.to_i64(),
        _ => None,
    }
}

pub(crate) fn is_collection_type(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Array(_) | ZirType::Map(_, _) | ZirType::Set(_) | ZirType::Range(_) => {
                return true;
            }
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
    false
}

pub(crate) fn static_empty_collection(
    module: &ZirModule,
    idx: &ReplayIndex,
    vid: ValueId,
) -> Option<PrimOp> {
    let prod = idx.producer(vid)?;
    let NodeKind::Prim(op) = module.nodes.get(prod)?.kind else {
        return None;
    };
    let inputs = module.node_inputs(prod)?;
    match op {
        PrimOp::ArrayMake | PrimOp::SeqMake | PrimOp::MapMake | PrimOp::SetMake
            if inputs.is_empty() =>
        {
            Some(op)
        }
        PrimOp::RangeMake { inclusive } if inputs.len() == 2 => {
            let (ConstVal::Int(lo), ConstVal::Int(hi)) = (
                idx.const_of(module, inputs[0])?,
                idx.const_of(module, inputs[1])?,
            ) else {
                return None;
            };
            let empty = if inclusive { lo > hi } else { lo >= hi };
            empty.then_some(op)
        }
        _ => None,
    }
}

pub(crate) fn static_singleton_collection(
    module: &ZirModule,
    idx: &ReplayIndex,
    vid: ValueId,
) -> Option<(PrimOp, ValueId)> {
    let prod = idx.producer(vid)?;
    let NodeKind::Prim(op @ (PrimOp::ArrayMake | PrimOp::SeqMake)) = module.nodes.get(prod)?.kind
    else {
        return None;
    };
    let inputs = module.node_inputs(prod)?;
    (inputs.len() == 1).then(|| (op, inputs[0]))
}

pub(crate) fn classify_scan_monoid(
    module: &ZirModule,
    idx: &ReplayIndex,
    step_fn: ValueId,
    flags: i64,
    out_ty: &ZirType,
) -> Option<(ScanMonoid, PrimOp)> {
    let out_carrier = carrier_of(out_ty)?;
    let (op, carrier) = match (flags >> 5) & 0x1F {
        1 => (MonoidKind::Add, Carrier::Int),
        2 => (MonoidKind::Mul, Carrier::Int),
        5 => (MonoidKind::BitAnd, Carrier::Int),
        6 => (MonoidKind::BitOr, Carrier::Int),
        7 => (MonoidKind::BitXor, Carrier::Int),
        8 => (MonoidKind::And, Carrier::Bool),
        9 => (MonoidKind::Or, Carrier::Bool),
        _ => {
            let prim = binary_lambda_prim(module, idx, step_fn)?;
            (monoid_kind_of(prim)?, out_carrier)
        }
    };
    if carrier != out_carrier {
        return None;
    }
    let spec = classify_monoid(op, carrier)?;
    Some((spec, prim_op_of(op, carrier)?))
}

const fn carrier_of(ty: &ZirType) -> Option<Carrier> {
    match ty {
        ZirType::Int => Some(Carrier::Int),
        ZirType::Rat => Some(Carrier::Rat),
        ZirType::Bool => Some(Carrier::Bool),
        ZirType::F64 => Some(Carrier::F64),
        ZirType::F32 => Some(Carrier::F32),
        ZirType::Bytes => Some(Carrier::Bytes),
        ZirType::Array(_) => Some(Carrier::Array),
        _ => None,
    }
}

const fn monoid_kind_of(op: PrimOp) -> Option<MonoidKind> {
    match op {
        PrimOp::Add => Some(MonoidKind::Add),
        PrimOp::Mul => Some(MonoidKind::Mul),
        PrimOp::And => Some(MonoidKind::And),
        PrimOp::Or => Some(MonoidKind::Or),
        PrimOp::BitAnd => Some(MonoidKind::BitAnd),
        PrimOp::BitOr => Some(MonoidKind::BitOr),
        PrimOp::BitXor => Some(MonoidKind::BitXor),
        PrimOp::ArrayConcat | PrimOp::BytesConcat => Some(MonoidKind::Concat),
        _ => None,
    }
}

const fn prim_op_of(op: MonoidKind, carrier: Carrier) -> Option<PrimOp> {
    match (op, carrier) {
        (MonoidKind::Add, Carrier::Int | Carrier::Rat | Carrier::F64 | Carrier::F32) => {
            Some(PrimOp::Add)
        }
        (MonoidKind::Mul, Carrier::Int | Carrier::Rat | Carrier::F64 | Carrier::F32) => {
            Some(PrimOp::Mul)
        }
        (MonoidKind::And, Carrier::Bool) => Some(PrimOp::And),
        (MonoidKind::Or, Carrier::Bool) => Some(PrimOp::Or),
        (MonoidKind::BitAnd, Carrier::Int) => Some(PrimOp::BitAnd),
        (MonoidKind::BitOr, Carrier::Int) => Some(PrimOp::BitOr),
        (MonoidKind::BitXor, Carrier::Int) => Some(PrimOp::BitXor),
        (MonoidKind::Concat, Carrier::Array) => Some(PrimOp::ArrayConcat),
        (MonoidKind::Concat, Carrier::Bytes) => Some(PrimOp::BytesConcat),
        _ => None,
    }
}

fn classify_monoid(op: MonoidKind, carrier: Carrier) -> Option<ScanMonoid> {
    use Carrier as C;
    use IdentityKind as I;
    let identity = match (op, carrier) {
        (MonoidKind::Add, C::Int) | (MonoidKind::BitOr | MonoidKind::BitXor, C::Int) => I::IntZero,
        (MonoidKind::Add, C::Rat) => I::RatZero,
        (MonoidKind::Add, C::F64 | C::F32) => I::FloatNegZero,
        (MonoidKind::Mul, C::Int) => I::IntOne,
        (MonoidKind::Mul, C::Rat) => I::RatOne,
        (MonoidKind::Mul, C::F64 | C::F32) => I::FloatOne,
        (MonoidKind::BitAnd, C::Int) => I::IntMinusOne,
        (MonoidKind::And, C::Bool) => I::BoolTrue,
        (MonoidKind::Or, C::Bool) => I::BoolFalse,
        (MonoidKind::Concat, C::Bytes) => I::EmptyBytes,
        (MonoidKind::Concat, C::Array) => I::EmptyArray,
        _ => return None,
    };
    let exact = !matches!(carrier, C::F64 | C::F32);
    let props = match op {
        MonoidKind::Add | MonoidKind::Mul => MonoidProps {
            associative: exact,
            commutative: true,
            idempotent: false,
            exact,
        },
        MonoidKind::BitXor => MonoidProps {
            associative: true,
            commutative: true,
            idempotent: false,
            exact: true,
        },
        MonoidKind::And | MonoidKind::Or | MonoidKind::BitAnd | MonoidKind::BitOr => MonoidProps {
            associative: true,
            commutative: true,
            idempotent: true,
            exact: true,
        },
        MonoidKind::Concat => MonoidProps {
            associative: true,
            commutative: false,
            idempotent: false,
            exact: true,
        },
    };
    Some(ScanMonoid {
        op,
        carrier,
        identity,
        props,
    })
}

fn binary_lambda_prim(module: &ZirModule, idx: &ReplayIndex, val: ValueId) -> Option<PrimOp> {
    let NodeKind::Lambda { body, .. } = module.nodes.get(idx.producer(val)?)?.kind else {
        return None;
    };
    let reg = module.regions.get(body)?;
    let res_prod = (reg.params.len() == 2 && reg.results.len() == 1)
        .then(|| idx.producer(reg.results[0]))
        .flatten()?;
    match module.nodes.get(res_prod)?.kind {
        NodeKind::Prim(op) if module.node_inputs(res_prod)? == [reg.params[0], reg.params[1]] => {
            Some(op)
        }
        _ => None,
    }
}

pub(crate) fn init_is_identity(
    module: &ZirModule,
    idx: &ReplayIndex,
    init: ValueId,
    id: IdentityKind,
) -> bool {
    let Some(node) = idx.producer(init).and_then(|n| module.nodes.get(n)) else {
        return false;
    };
    match node.kind {
        NodeKind::Const(cid) => module
            .const_val(cid)
            .is_some_and(|c| const_matches_identity(c, id)),
        NodeKind::Prim(PrimOp::ArrayMake) => {
            id == IdentityKind::EmptyArray && node.inputs.is_empty()
        }
        _ => false,
    }
}

fn const_matches_identity(val: &ConstVal, id: IdentityKind) -> bool {
    match (id, val) {
        (IdentityKind::IntZero, ConstVal::Int(i)) => *i == Int::zero(),
        (IdentityKind::IntOne, ConstVal::Int(i)) => *i == Int::one(),
        (IdentityKind::IntMinusOne, ConstVal::Int(i)) => *i == Int::from(-1),
        (IdentityKind::RatZero, ConstVal::Rat(r)) => *r == Rat::zero(),
        (IdentityKind::RatOne, ConstVal::Rat(r)) => *r == Rat::one(),
        (IdentityKind::BoolTrue, ConstVal::Bool(b)) => *b,
        (IdentityKind::BoolFalse, ConstVal::Bool(b)) => !*b,
        (IdentityKind::FloatNegZero, ConstVal::F64(f)) => f.to_bits() == (-0.0f64).to_bits(),
        (IdentityKind::FloatNegZero, ConstVal::F32(f)) => f.to_bits() == (-0.0f32).to_bits(),
        (IdentityKind::FloatOne, ConstVal::F64(f)) => f.to_bits() == 1.0f64.to_bits(),
        (IdentityKind::FloatOne, ConstVal::F32(f)) => f.to_bits() == 1.0f32.to_bits(),
        (IdentityKind::EmptyBytes, ConstVal::Bytes(b)) => b.is_empty(),
        _ => false,
    }
}

/// Builds the canonical [`LinearProblem`] asserting `val != 0`.
pub(crate) fn nonzero_int_problem(val: &Int) -> Option<LinearProblem> {
    if val.is_zero() {
        return None;
    }
    let (coeff, prem_bound) = if val.is_positive() {
        (Int::from(-1), val.neg())
    } else {
        (Int::one(), val.clone())
    };
    let premise = LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: coeff.clone(),
        }],
        bound: prem_bound,
    };
    let goal = LinearIneq {
        terms: vec![LinearTerm { var: 0, coeff }],
        bound: Int::from(-1),
    };
    Some(LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![premise],
        goal: Some(goal),
    })
}

/// Builds the canonical [`LinearProblem`] asserting `k1 != k2`.
pub(crate) fn distinct_ints_problem(k1: &Int, k2: &Int) -> Option<LinearProblem> {
    if k1 == k2 {
        return None;
    }
    let diff = k1.sub(k2);
    let (c0, c1, prem_bound) = if diff.is_positive() {
        (Int::from(-1), Int::one(), diff.neg())
    } else {
        (Int::one(), Int::from(-1), diff)
    };
    let terms = vec![
        LinearTerm { var: 0, coeff: c0 },
        LinearTerm { var: 1, coeff: c1 },
    ];
    let premise = LinearIneq {
        terms: terms.clone(),
        bound: prem_bound,
    };
    let goal = LinearIneq {
        terms,
        bound: Int::from(-1),
    };
    Some(LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![premise],
        goal: Some(goal),
    })
}

fn single_term_ineq(var: u32, coeff: Int, bound: Int) -> LinearIneq {
    LinearIneq {
        terms: vec![LinearTerm { var, coeff }],
        bound,
    }
}

/// Builds the canonical [`LinearProblem`] asserting `lo <= k < hi`.
pub(crate) fn in_half_open_range_problem(k: &Int, lo: &Int, hi: &Int) -> Option<LinearProblem> {
    if k < lo || k >= hi {
        return None;
    }
    Some(LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            single_term_ineq(0, Int::one(), k.clone()),
            single_term_ineq(0, Int::from(-1), lo.neg()),
        ],
        goal: Some(single_term_ineq(0, Int::one(), hi.sub(&Int::one()))),
    })
}

/// Independently verifies whether two `PortCall` nodes may commute under Law 23.
pub(crate) fn check_port_commutation(
    module: &ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    first: (NodeId, SymId),
    second: (NodeId, SymId),
    in_theta: bool,
) -> Option<(PortCommutePolicy, Option<LinearProblem>)> {
    let ((n1, p1), (n2, p2)) = (first, second);
    let (pol1, pol2) = (ctx.port_policy(p1), ctx.port_policy(p2));
    if p1 != p2 {
        return match (pol1, pol2) {
            (PortCommutePolicy::All, PortCommutePolicy::All) => {
                Some((PortCommutePolicy::All, None))
            }
            (
                PortCommutePolicy::All | PortCommutePolicy::Interchangeable,
                PortCommutePolicy::All | PortCommutePolicy::Interchangeable,
            ) => (!in_theta).then_some((PortCommutePolicy::Interchangeable, None)),
            _ => None,
        };
    }
    match pol1 {
        PortCommutePolicy::None => None,
        PortCommutePolicy::All => Some((PortCommutePolicy::All, None)),
        PortCommutePolicy::Interchangeable => {
            (!in_theta).then_some((PortCommutePolicy::Interchangeable, None))
        }
        PortCommutePolicy::DistinctKeys => {
            let k1 = port_const_int_key(module, idx, n1)?;
            let k2 = port_const_int_key(module, idx, n2)?;
            Some((
                PortCommutePolicy::DistinctKeys,
                Some(distinct_ints_problem(&k1, &k2)?),
            ))
        }
        PortCommutePolicy::Keypath => port_keypaths_disjoint(module, idx, n1, n2)
            .then_some((PortCommutePolicy::Keypath, None)),
    }
}

pub(crate) fn port_const_int_key(
    module: &ZirModule,
    idx: &ReplayIndex,
    nid: NodeId,
) -> Option<Int> {
    let payload = *module.node_inputs(nid)?.get(1)?;
    if let Some(ConstVal::Int(n)) = idx.const_of(module, payload) {
        return Some(n.clone());
    }
    let prod = idx.producer(payload)?;
    if matches!(
        module.nodes.get(prod)?.kind,
        NodeKind::Prim(PrimOp::TupleMake)
    ) {
        let first = *module.node_inputs(prod)?.first()?;
        if let Some(ConstVal::Int(n)) = idx.const_of(module, first) {
            return Some(n.clone());
        }
    }
    None
}

fn port_keypaths_disjoint(module: &ZirModule, idx: &ReplayIndex, n1: NodeId, n2: NodeId) -> bool {
    let kp_of = |nid: NodeId| idx.keypath_of(module, *module.node_inputs(nid)?.get(1)?);
    let (Some(k1), Some(k2)) = (kp_of(n1), kp_of(n2)) else {
        return false;
    };
    let same_root = match (k1.source, k2.source) {
        (None, None) => k1.origin == k2.origin,
        (Some(s1), Some(s2)) => {
            s1 == s2
                && k1.transform == LineageTransform::Preserve
                && k2.transform == LineageTransform::Preserve
        }
        _ => false,
    };
    if !same_root {
        return false;
    }
    for (s1, s2) in k1.keypath.as_slice().iter().zip(k2.keypath.as_slice()) {
        match (s1, s2) {
            (KeyStep::Field(a), KeyStep::Field(b)) if a != b => return true,
            (KeyStep::ConstKey(a), KeyStep::ConstKey(b)) if a != b => return true,
            (KeyStep::Rank(a), KeyStep::Rank(b)) if a != b => return true,
            (KeyStep::Field(_), KeyStep::Field(_))
            | (KeyStep::ConstKey(_), KeyStep::ConstKey(_))
            | (KeyStep::Rank(_), KeyStep::Rank(_)) => continue,
            (KeyStep::DynamicKey(v1), KeyStep::DynamicKey(v2)) => {
                if v1 == v2 {
                    continue;
                }
                match (idx.const_of(module, *v1), idx.const_of(module, *v2)) {
                    (Some(a), Some(b)) if a == b => continue,
                    (Some(_), Some(_)) => return true,
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    false
}
