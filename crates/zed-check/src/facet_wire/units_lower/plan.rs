//! Translates the unit checker's compiled plans (`design/04-04 §4.7`, `§4.9`,
//! `§4.10`, `§4.11`) into [`RwProgram`]s that elaboration emits verbatim.
//!
//! Conversions reproduce `zed_domains::units_affine::apply_conversion`
//! operation for operation: exact `x * s + o` for `int`/`rat`, `ceil(n / 8)`
//! as `-((-n) div 8)` for `bit -> B`, and `x * s` then `+ o` (two roundings,
//! no fused multiply-add) for floats. Comparisons are exact: integer and
//! rational operands are scaled by exact constants; a float comparison that
//! needs scaling is refused because no exact float scaling exists in general.

#![forbid(unsafe_code)]

use zed_domains::units_affine::{
    AffineTransform, CmpKind, CmpStrategy, ConstNumericVal, ConversionTransform, CrossUnitCmpPlan,
    LogTransform, NumericKind,
};
use zed_num::convert_cast::{rat_to_f32_round, rat_to_f64_round};
use zed_num::{Int, Rat};

use crate::unit_rewrite::{RwConst, RwNode, RwOp, RwProgram};

/// Program for a conversion of input 0, or `None` for the identity.
///
/// A folded constant wins over the transform: the domain planner encodes an
/// exact constant integer rescale as `Identity` plus the converted constant
/// (`plan_implicit_int_const`), so the transform alone can be wrong.
pub(super) fn conversion_prog(
    transform: &ConversionTransform,
    folded: Option<&ConstNumericVal>,
    numeric: NumericKind,
) -> Option<RwProgram> {
    let mut p = RwProgram::default();
    let x = p.push(RwNode::Input(0));
    if let Some(c) = folded {
        p.konst(const_of(c));
        return Some(p);
    }
    match transform {
        ConversionTransform::Identity => {}
        ConversionTransform::Linear(t) => linear(&mut p, x, t, numeric),
        ConversionTransform::Log(t) => log(&mut p, x, t, numeric),
    }
    (!p.is_identity()).then_some(p)
}

fn linear(p: &mut RwProgram, x: u16, t: &AffineTransform, numeric: NumericKind) {
    match t {
        AffineTransform::ExactInt { scale, offset } => {
            mul_add(
                p,
                x,
                RwConst::Int(scale.clone()),
                RwConst::Int(offset.clone()),
            );
        }
        AffineTransform::ExactRat { scale, offset } => {
            mul_add(
                p,
                x,
                RwConst::Rat(scale.clone()),
                RwConst::Rat(offset.clone()),
            );
        }
        AffineTransform::BitToByteCeil => {
            let neg = p.un(RwOp::Neg, x);
            let eight = p.konst(RwConst::Int(Int::from(8_i64)));
            let q = p.bin(RwOp::Div, neg, eight);
            p.un(RwOp::Neg, q);
        }
        AffineTransform::FloatSingleRounded {
            scale_f64_bits,
            offset_f64_bits,
            scale_f32_bits,
            offset_f32_bits,
        } => {
            let (s, o) = float_pair(
                numeric,
                (*scale_f64_bits, *offset_f64_bits),
                (*scale_f32_bits, *offset_f32_bits),
            );
            mul_add(p, x, s, o);
        }
    }
}

fn log(p: &mut RwProgram, x: u16, t: &LogTransform, numeric: NumericKind) {
    match t {
        LogTransform::ExactRat { base_scale, shift } => {
            mul_add(
                p,
                x,
                RwConst::Rat(base_scale.clone()),
                RwConst::Rat(shift.clone()),
            );
        }
        LogTransform::ExactInt { shift } => {
            mul_add(p, x, RwConst::Int(Int::one()), RwConst::Int(shift.clone()));
        }
        LogTransform::FloatSingleRounded {
            base_scale_f64_bits,
            shift_f64_bits,
            base_scale_f32_bits,
            shift_f32_bits,
        } => {
            let (s, o) = float_pair(
                numeric,
                (*base_scale_f64_bits, *shift_f64_bits),
                (*base_scale_f32_bits, *shift_f32_bits),
            );
            mul_add(p, x, s, o);
        }
    }
}

fn float_pair(numeric: NumericKind, f64s: (u64, u64), f32s: (u32, u32)) -> (RwConst, RwConst) {
    match numeric {
        NumericKind::F32 => (RwConst::F32(f32s.0), RwConst::F32(f32s.1)),
        NumericKind::Int | NumericKind::Rat | NumericKind::F64 => {
            (RwConst::F64(f64s.0), RwConst::F64(f64s.1))
        }
    }
}

/// Appends `x * s + o`, skipping a multiplication by one and an addition of
/// zero. Both skips are exact: `apply_conversion` also omits a zero offset,
/// and `x * 1` is `x` in every carrier.
fn mul_add(p: &mut RwProgram, x: u16, s: RwConst, o: RwConst) {
    let m = if is_one(&s) {
        x
    } else {
        let k = p.konst(s);
        p.bin(RwOp::Mul, x, k)
    };
    if !is_zero(&o) {
        let k = p.konst(o);
        p.bin(RwOp::Add, m, k);
    }
}

fn is_one(c: &RwConst) -> bool {
    match c {
        RwConst::Int(n) => *n == Int::one(),
        RwConst::Rat(r) => *r == Rat::one(),
        RwConst::F64(b) => f64::from_bits(*b) == 1.0,
        RwConst::F32(b) => f32::from_bits(*b) == 1.0,
        RwConst::Bool(_) | RwConst::Str(_) | RwConst::Atom(_) => false,
    }
}

fn is_zero(c: &RwConst) -> bool {
    match c {
        RwConst::Int(n) => n.is_zero(),
        RwConst::Rat(r) => r.is_zero(),
        RwConst::F64(b) => f64::from_bits(*b) == 0.0,
        RwConst::F32(b) => f32::from_bits(*b) == 0.0,
        RwConst::Bool(_) | RwConst::Str(_) | RwConst::Atom(_) => false,
    }
}

fn const_of(c: &ConstNumericVal) -> RwConst {
    match c {
        ConstNumericVal::Int(n) => RwConst::Int(n.clone()),
        ConstNumericVal::Rat(r) => RwConst::Rat(r.clone()),
        ConstNumericVal::F64(f) => RwConst::F64(f.to_bits()),
        ConstNumericVal::F32(f) => RwConst::F32(f.to_bits()),
    }
}

/// A rational constant in `numeric`'s carrier; `None` when an `int` carrier
/// would need a non-integer.
fn carrier_const(numeric: NumericKind, r: &Rat) -> Option<RwConst> {
    match numeric {
        NumericKind::Int => r.is_integer().then(|| RwConst::Int(r.num())),
        NumericKind::Rat => Some(RwConst::Rat(r.clone())),
        NumericKind::F64 => Some(RwConst::F64(rat_to_f64_round(r).to_bits())),
        NumericKind::F32 => Some(RwConst::F32(rat_to_f32_round(r).to_bits())),
    }
}

/// Program multiplying input 0 by an affine point scale (`§4.10`), or `None`
/// for scale one.
pub(super) fn point_scale_prog(scale: &Rat, numeric: NumericKind) -> Option<RwProgram> {
    if *scale == Rat::one() {
        return None;
    }
    let mut p = RwProgram::default();
    let x = p.push(RwNode::Input(0));
    let k = p.konst(carrier_const(numeric, scale)?);
    p.bin(RwOp::Mul, x, k);
    Some(p)
}

/// Why a comparison plan has no exact runtime program.
pub(super) const INEXACT_FLOAT_CMP: &str = "a cross-unit float comparison has no exact scaled form; convert one side explicitly with `.to(...)`";

/// Program comparing inputs 0 and 1 under `plan`, `Ok(None)` when the plain
/// comparison is already correct, `Err` when no exact program exists.
pub(super) fn cmp_prog(
    plan: &CrossUnitCmpPlan,
    folded: Option<bool>,
    op: CmpKind,
) -> Result<Option<RwProgram>, &'static str> {
    let mut p = RwProgram::default();
    let l = p.push(RwNode::Input(0));
    let r = p.push(RwNode::Input(1));
    if let Some(b) = folded {
        p.konst(RwConst::Bool(b));
        return Ok(Some(p));
    }
    let numeric = plan.numeric_kind;
    let float = matches!(numeric, NumericKind::F64 | NumericKind::F32);
    let (a, b) = match &plan.strategy {
        CmpStrategy::SameUnit => return Ok(None),
        _ if float => return Err(INEXACT_FLOAT_CMP),
        CmpStrategy::ScaleLhsByInt(k) => (scale_int(&mut p, l, k, numeric), r),
        CmpStrategy::ScaleRhsByInt(k) => (l, scale_int(&mut p, r, k, numeric)),
        CmpStrategy::ScaleBoth { lhs_mul, rhs_mul } => (
            scale_int(&mut p, l, lhs_mul, numeric),
            scale_int(&mut p, r, rhs_mul, numeric),
        ),
        CmpStrategy::AffinePointExact {
            lhs_scale,
            lhs_offset,
            rhs_scale,
            rhs_offset,
        } => {
            let d = [lhs_scale, lhs_offset, rhs_scale, rhs_offset]
                .iter()
                .fold(Int::one(), |acc, q| acc.lcm(&q.den()));
            let d = Rat::from_int(d);
            let mut side = |x: u16, s: &Rat, o: &Rat| {
                let s = carrier_const(numeric, &s.mul(&d)).unwrap_or(RwConst::Int(Int::zero()));
                let o = carrier_const(numeric, &o.mul(&d)).unwrap_or(RwConst::Int(Int::zero()));
                let ks = p.konst(s);
                let m = p.bin(RwOp::Mul, x, ks);
                let ko = p.konst(o);
                p.bin(RwOp::Add, m, ko)
            };
            let a = side(l, lhs_scale, lhs_offset);
            (a, side(r, rhs_scale, rhs_offset))
        }
    };
    match op {
        CmpKind::Eq => p.bin(RwOp::Eq, a, b),
        CmpKind::Ne => p.bin(RwOp::Ne, a, b),
        CmpKind::Lt => p.bin(RwOp::Lt, a, b),
        CmpKind::Le => p.bin(RwOp::Le, a, b),
        CmpKind::Gt => p.bin(RwOp::Lt, b, a),
        CmpKind::Ge => p.bin(RwOp::Le, b, a),
    };
    Ok(Some(p))
}

fn scale_int(p: &mut RwProgram, x: u16, k: &Int, numeric: NumericKind) -> u16 {
    let c = match numeric {
        NumericKind::Rat => RwConst::Rat(Rat::from_int(k.clone())),
        _ => RwConst::Int(k.clone()),
    };
    let kc = p.konst(c);
    p.bin(RwOp::Mul, x, kc)
}

/// Composes `outer` after `inner`: `outer`'s inputs read `inner`'s result,
/// and `inner` keeps its own inputs.
pub(super) fn compose(inner: &RwProgram, outer: &RwProgram) -> RwProgram {
    let mut p = inner.clone();
    let last = u16::try_from(p.nodes.len().saturating_sub(1)).unwrap_or(u16::MAX);
    let mut map: Vec<u16> = Vec::with_capacity(outer.nodes.len());
    for node in &outer.nodes {
        let at = |k: u16| map.get(usize::from(k)).copied().unwrap_or(last);
        let idx = match node {
            RwNode::Input(_) => last,
            RwNode::Const(c) => p.konst(c.clone()),
            RwNode::Prim(op, a, b) => {
                let (a, b) = (at(*a), at(*b));
                p.bin(*op, a, b)
            }
        };
        map.push(idx);
    }
    p
}
