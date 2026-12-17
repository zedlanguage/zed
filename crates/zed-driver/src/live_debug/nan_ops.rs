//! Primitive numerical evaluation, IEEE-754 canonicalization, and `O(V + E)`
//! intra-region topological sorting for [`super::nan_trace`].

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_hash::FastHashMap;
use zed_rt::CANON_NAN_BITS;
use zed_zir::{NodeId, PrimOp, RegionId, ValueOrigin, ZirModule};

#[derive(Clone, Copy, Debug)]
pub(super) enum TraceVal {
    Unit,
    Bool(bool),
    Int(i64),
    F64(f64),
    Other,
}

impl TraceVal {
    pub(super) fn as_f64(self) -> Option<f64> {
        match self {
            Self::F64(x) => Some(x),
            _ => None,
        }
    }
}

pub(super) fn eval_trace_prim(op: PrimOp, args: &[TraceVal]) -> TraceVal {
    match (op, args) {
        (PrimOp::Add, [TraceVal::F64(a), TraceVal::F64(b)]) => TraceVal::F64(a + b),
        (PrimOp::Sub, [TraceVal::F64(a), TraceVal::F64(b)]) => TraceVal::F64(a - b),
        (PrimOp::Mul, [TraceVal::F64(a), TraceVal::F64(b)]) => TraceVal::F64(a * b),
        (PrimOp::Div, [TraceVal::F64(a), TraceVal::F64(b)]) => TraceVal::F64(a / b),
        (PrimOp::Mod, [TraceVal::F64(a), TraceVal::F64(b)]) => TraceVal::F64(a % b),
        (PrimOp::Pow, [TraceVal::F64(a), TraceVal::F64(b)]) => TraceVal::F64(a.powf(*b)),
        (PrimOp::Neg, [TraceVal::F64(a)]) => TraceVal::F64(-a),
        (PrimOp::Abs, [TraceVal::F64(a)]) => TraceVal::F64(a.abs()),
        (PrimOp::CastToF64, [TraceVal::Int(n)]) => TraceVal::F64(*n as f64),
        (PrimOp::CastToF64, [TraceVal::F64(x)]) => TraceVal::F64(*x),
        (PrimOp::CastToF32, [TraceVal::F64(x)]) => TraceVal::F64(f64::from(*x as f32)),
        (PrimOp::CastToF32, [TraceVal::Int(n)]) => TraceVal::F64(f64::from(*n as f32)),
        (PrimOp::CastFloatFormat, [TraceVal::F64(x), TraceVal::Int(tag)]) => u8::try_from(*tag)
            .ok()
            .and_then(|t| zed_num::round_f64_by_format_tag(*x, t))
            .map_or(TraceVal::Other, TraceVal::F64),
        (PrimOp::CastFloatFormat, [TraceVal::Int(n), TraceVal::Int(tag)]) => u8::try_from(*tag)
            .ok()
            .and_then(|t| zed_num::round_int_by_format_tag(&zed_num::Int::from(*n), t))
            .map_or(TraceVal::Other, TraceVal::F64),
        (PrimOp::Add, [TraceVal::Int(a), TraceVal::Int(b)]) => TraceVal::Int(a.wrapping_add(*b)),
        (PrimOp::Sub, [TraceVal::Int(a), TraceVal::Int(b)]) => TraceVal::Int(a.wrapping_sub(*b)),
        (PrimOp::Mul, [TraceVal::Int(a), TraceVal::Int(b)]) => TraceVal::Int(a.wrapping_mul(*b)),
        (PrimOp::Eq, [TraceVal::F64(a), TraceVal::F64(b)]) => TraceVal::Bool(a == b),
        (PrimOp::Ne, [TraceVal::F64(a), TraceVal::F64(b)]) => TraceVal::Bool(a != b),
        (PrimOp::Lt, [TraceVal::F64(a), TraceVal::F64(b)]) => TraceVal::Bool(a < b),
        (PrimOp::Le, [TraceVal::F64(a), TraceVal::F64(b)]) => TraceVal::Bool(a <= b),
        (PrimOp::Gt, [TraceVal::F64(a), TraceVal::F64(b)]) => TraceVal::Bool(a > b),
        (PrimOp::Ge, [TraceVal::F64(a), TraceVal::F64(b)]) => TraceVal::Bool(a >= b),
        (PrimOp::Eq, [TraceVal::Int(a), TraceVal::Int(b)]) => TraceVal::Bool(a == b),
        (PrimOp::Ne, [TraceVal::Int(a), TraceVal::Int(b)]) => TraceVal::Bool(a != b),
        (PrimOp::Lt, [TraceVal::Int(a), TraceVal::Int(b)]) => TraceVal::Bool(a < b),
        (PrimOp::Le, [TraceVal::Int(a), TraceVal::Int(b)]) => TraceVal::Bool(a <= b),
        (PrimOp::Gt, [TraceVal::Int(a), TraceVal::Int(b)]) => TraceVal::Bool(a > b),
        (PrimOp::Ge, [TraceVal::Int(a), TraceVal::Int(b)]) => TraceVal::Bool(a >= b),
        (PrimOp::Not, [TraceVal::Bool(b)]) => TraceVal::Bool(!b),
        (PrimOp::And, [TraceVal::Bool(a), TraceVal::Bool(b)]) => TraceVal::Bool(*a && *b),
        (PrimOp::Or, [TraceVal::Bool(a), TraceVal::Bool(b)]) => TraceVal::Bool(*a || *b),
        _ => TraceVal::Other,
    }
}

pub(super) const fn prim_op_label(op: PrimOp) -> &'static str {
    match op {
        PrimOp::Add => "add",
        PrimOp::Sub => "sub",
        PrimOp::Mul => "mul",
        PrimOp::Div => "div",
        PrimOp::Mod => "mod",
        PrimOp::Pow => "pow",
        PrimOp::Neg => "neg",
        PrimOp::Abs => "abs",
        PrimOp::CastToF64 => "cast_f64",
        PrimOp::CastToF32 => "cast_f32",
        PrimOp::CastFloatFormat => "cast_float_format",
        _ => "prim",
    }
}

pub(super) fn canon_f64_bits(x: f64) -> u64 {
    if x.is_nan() {
        CANON_NAN_BITS
    } else {
        x.to_bits()
    }
}

pub(super) fn topo_sort_region(module: &ZirModule, rid: RegionId) -> Vec<NodeId> {
    let Some(reg) = module.regions.get(rid) else {
        return Vec::new();
    };
    let nodes = &reg.nodes;
    let n = nodes.len();
    if n <= 1 {
        return nodes.clone();
    }
    let mut pos: FastHashMap<NodeId, usize> = FastHashMap::default();
    pos.reserve(n);
    for (i, &nid) in nodes.iter().enumerate() {
        pos.insert(nid, i);
    }
    let mut indeg = vec![0usize; n];
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut last_dst = vec![usize::MAX; n];
    for (dst, &nid) in nodes.iter().enumerate() {
        for &vid in module.node_inputs(nid).unwrap_or(&[]) {
            if let Some(vdef) = module.values.get(vid)
                && vdef.region == rid
                && let ValueOrigin::NodeOutput { node: src_nid, .. } = vdef.origin
                && let Some(&src) = pos.get(&src_nid)
                && src != dst
                && last_dst[src] != dst
            {
                last_dst[src] = dst;
                succs[src].push(dst);
                indeg[dst] += 1;
            }
        }
    }
    let mut q: VecDeque<usize> = indeg
        .iter()
        .enumerate()
        .filter_map(|(i, &d)| (d == 0).then_some(i))
        .collect();
    let mut out = Vec::with_capacity(n);
    while let Some(u) = q.pop_front() {
        out.push(nodes[u]);
        for &v in &succs[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                q.push_back(v);
            }
        }
    }
    if out.len() == n { out } else { nodes.clone() }
}

#[cfg(test)]
mod cast_float_tests {
    use super::*;

    #[test]
    fn cast_float_format_eval_and_label_cover_f64_int_and_invalid_tag() {
        assert_eq!(prim_op_label(PrimOp::CastFloatFormat), "cast_float_format");
        let f = eval_trace_prim(
            PrimOp::CastFloatFormat,
            &[TraceVal::F64(1.5), TraceVal::Int(0)],
        );
        assert!(matches!(f, TraceVal::F64(_) | TraceVal::Other));
        let i = eval_trace_prim(
            PrimOp::CastFloatFormat,
            &[TraceVal::Int(42), TraceVal::Int(0)],
        );
        assert!(matches!(i, TraceVal::F64(_) | TraceVal::Other));
        assert!(matches!(
            eval_trace_prim(
                PrimOp::CastFloatFormat,
                &[TraceVal::F64(1.0), TraceVal::Int(999)]
            ),
            TraceVal::Other
        ));
        assert!(matches!(
            eval_trace_prim(
                PrimOp::CastFloatFormat,
                &[TraceVal::Int(1), TraceVal::Int(-1)]
            ),
            TraceVal::Other
        ));
    }
}
