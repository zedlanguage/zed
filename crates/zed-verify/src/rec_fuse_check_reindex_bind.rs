//! Structural certificate-to-`key_fn` body binding for
//! [`super::ContainerFuseSubKind::ReindexMapFold`].

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirInjectivityCert,
    ZirModule, ZirWitnessDetail, alpha_hash_cert,
};

/// Verifies `cert` integrity (`verify_structure` + canonical BLAKE3 digest) AND
/// structurally proves that `kf_body` computes the exact bijection declared by
/// `cert.detail` (fail-closed on mismatched bodies or unsupported variants).
#[must_use]
pub fn verify_reindex_cert_and_key_fn(
    module: &ZirModule,
    kf_node: NodeId,
    kf_body: RegionId,
    param_count: u32,
    cert: &ZirInjectivityCert,
    interner: &Interner,
) -> bool {
    if !cert.verify_structure() || cert.digest != alpha_hash_cert(cert, interner) {
        return false;
    }
    if !module.node_inputs(kf_node).unwrap_or(&[]).is_empty() {
        return false;
    }
    let reg = &module.regions.as_slice()[kf_body.index()];
    if reg.params.len() != param_count as usize || reg.results.len() != 1 || reg.params.is_empty() {
        return false;
    }
    let (k_param, res_val) = (reg.params[0], reg.results[0]);
    match &cert.detail {
        ZirWitnessDetail::Identity | ZirWitnessDetail::MonotonePower { exp: 1 } => {
            res_val == k_param
        }
        ZirWitnessDetail::MonotoneIntAffine { slope, offset } => {
            !slope.is_zero()
                && eval_symbolic_affine(module, kf_body, k_param, res_val)
                    .is_some_and(|(a, b)| a == *slope && b == *offset)
        }
        ZirWitnessDetail::Permutation(order) => {
            verify_tuple_permutation(module, kf_body, k_param, res_val, order)
        }
        ZirWitnessDetail::BitSwizzle {
            width_bits,
            basis_masks,
            outer_affine,
            ..
        } => verify_bit_swizzle_body(
            module,
            kf_body,
            k_param,
            res_val,
            *width_bits,
            basis_masks,
            outer_affine.as_ref(),
        ),
        _ => false,
    }
}

fn eval_symbolic_affine(
    module: &ZirModule,
    body: RegionId,
    k_param: ValueId,
    root: ValueId,
) -> Option<(Int, Int)> {
    let mut memo: FxHashMap<ValueId, (Int, Int)> = FxHashMap::default();
    let mut stack: Vec<(ValueId, bool)> = vec![(root, false)];
    while let Some((vid, ready)) = stack.pop() {
        if memo.contains_key(&vid) {
            continue;
        }
        if vid == k_param {
            memo.insert(vid, (Int::one(), Int::zero()));
            continue;
        }
        let vd = module.values.as_slice()[vid.index()];
        if vd.region != body {
            return None;
        }
        let ValueOrigin::NodeOutput { node, index: 0 } = vd.origin else {
            return None;
        };
        let kind = module.nodes.as_slice()[node.index()].kind;
        let ins = module.node_inputs(node).unwrap_or(&[]);
        if !ready {
            stack.push((vid, true));
            for &iv in ins {
                if !memo.contains_key(&iv) {
                    stack.push((iv, false));
                }
            }
            continue;
        }
        memo.insert(vid, eval_affine_node(module, kind, ins, &memo)?);
    }
    memo.get(&root).cloned()
}

fn eval_affine_node(
    module: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    memo: &FxHashMap<ValueId, (Int, Int)>,
) -> Option<(Int, Int)> {
    match kind {
        NodeKind::Const(cid) => match &module.consts.as_slice()[cid.index()] {
            ConstVal::Int(c) => Some((Int::zero(), c.clone())),
            _ => None,
        },
        NodeKind::Prim(PrimOp::Neg) if ins.len() == 1 => {
            let (a, b) = memo.get(&ins[0])?;
            Some((a.neg(), b.neg()))
        }
        NodeKind::Prim(PrimOp::Add) if ins.len() == 2 => {
            let ((a1, b1), (a2, b2)) = (memo.get(&ins[0])?, memo.get(&ins[1])?);
            Some((a1.add(a2), b1.add(b2)))
        }
        NodeKind::Prim(PrimOp::Sub) if ins.len() == 2 => {
            let ((a1, b1), (a2, b2)) = (memo.get(&ins[0])?, memo.get(&ins[1])?);
            Some((a1.sub(a2), b1.sub(b2)))
        }
        NodeKind::Prim(PrimOp::Mul) if ins.len() == 2 => {
            let ((a1, b1), (a2, b2)) = (memo.get(&ins[0])?, memo.get(&ins[1])?);
            if a1.is_zero() {
                Some((b1.mul(a2), b1.mul(b2)))
            } else if a2.is_zero() {
                Some((a1.mul(b2), b1.mul(b2)))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn verify_tuple_permutation(
    module: &ZirModule,
    body: RegionId,
    k_param: ValueId,
    res_val: ValueId,
    order: &[u32],
) -> bool {
    let vd = module.values.as_slice()[res_val.index()];
    let ValueOrigin::NodeOutput { node, index: 0 } = vd.origin else {
        return false;
    };
    if vd.region != body
        || module.nodes.as_slice()[node.index()].kind != NodeKind::Prim(PrimOp::TupleMake)
    {
        return false;
    }
    let ins = module.node_inputs(node).unwrap_or(&[]);
    ins.len() == order.len()
        && ins.iter().zip(order.iter()).all(|(&iv, &slot)| {
            let ivd = module.values.as_slice()[iv.index()];
            matches!(
                ivd.origin,
                ValueOrigin::NodeOutput { node: gn, index: 0 }
                    if ivd.region == body
                        && module.nodes.as_slice()[gn.index()].kind == NodeKind::Prim(PrimOp::TupleGet(slot))
                        && module.node_inputs(gn) == Some(&[k_param])
            )
        })
}

#[derive(Clone, Copy)]
struct BitSwizzleSym {
    hi_k: bool,
    cols: [u64; 64],
    xor_const: u64,
}

impl BitSwizzleSym {
    fn support(&self, w: usize) -> u64 {
        let mut s = self.xor_const;
        for &c in &self.cols[..w] {
            s |= c;
        }
        s
    }

    fn is_const(&self, w: usize) -> bool {
        !self.hi_k && self.cols[..w].iter().all(|&c| c == 0)
    }
}

const fn width_mask_u64(w: u8) -> u64 {
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

fn two_pow_int(w: u8) -> Int {
    if w < 63 {
        Int::from(1i64 << w)
    } else {
        Int::from_bigint(num_bigint::BigInt::from(1u8) << usize::from(w))
    }
}

fn verify_bit_swizzle_body(
    module: &ZirModule,
    body: RegionId,
    k_param: ValueId,
    res_val: ValueId,
    width_bits: u8,
    basis_masks: &[u64],
    outer_affine: Option<&(Int, Int)>,
) -> bool {
    let w = usize::from(width_bits);
    if w == 0 || w > 64 || basis_masks.len() != w {
        return false;
    }
    let mask_w = width_mask_u64(width_bits);
    let Some(res) = eval_bit_swizzle_sym(module, body, k_param, res_val, w, mask_w) else {
        return false;
    };
    if res.xor_const != 0 || res.cols[..w] != basis_masks[..w] {
        return false;
    }
    match outer_affine {
        Some((stride, offset)) => {
            res.hi_k && *stride == two_pow_int(width_bits) && offset.is_zero()
        }
        None => domain_proves_range_0_to_pow2(module, k_param, width_bits),
    }
}

fn domain_proves_range_0_to_pow2(module: &ZirModule, vid: ValueId, width_bits: u8) -> bool {
    let Some(dom) = module.edge_fact(vid).and_then(|ef| ef.domain.as_ref()) else {
        return false;
    };
    if dom.is_bottom {
        return false;
    }
    let Some(iv) = dom.interval.as_ref() else {
        return false;
    };
    let (Some(lo), Some(hi)) = (iv.lo.as_ref(), iv.hi.as_ref()) else {
        return false;
    };
    *lo >= Int::zero() && *hi < two_pow_int(width_bits)
}

fn eval_bit_swizzle_sym(
    module: &ZirModule,
    body: RegionId,
    k_param: ValueId,
    root: ValueId,
    w: usize,
    mask_w: u64,
) -> Option<BitSwizzleSym> {
    let mut memo: FxHashMap<ValueId, BitSwizzleSym> = FxHashMap::default();
    let mut stack: Vec<(ValueId, bool)> = vec![(root, false)];
    while let Some((vid, ready)) = stack.pop() {
        if memo.contains_key(&vid) {
            continue;
        }
        if vid == k_param {
            let mut cols = [0u64; 64];
            for (i, slot) in cols.iter_mut().take(w).enumerate() {
                *slot = 1u64 << i;
            }
            memo.insert(
                vid,
                BitSwizzleSym {
                    hi_k: true,
                    cols,
                    xor_const: 0,
                },
            );
            continue;
        }
        let vd = module.values.as_slice()[vid.index()];
        if vd.region != body {
            return None;
        }
        let ValueOrigin::NodeOutput { node, index: 0 } = vd.origin else {
            return None;
        };
        let kind = module.nodes.as_slice()[node.index()].kind;
        let ins = module.node_inputs(node).unwrap_or(&[]);
        if !ready {
            stack.push((vid, true));
            for &iv in ins {
                if !memo.contains_key(&iv) {
                    stack.push((iv, false));
                }
            }
            continue;
        }
        memo.insert(vid, eval_swizzle_node(module, kind, ins, w, mask_w, &memo)?);
    }
    memo.get(&root).copied()
}

fn eval_swizzle_node(
    module: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    w: usize,
    mask_w: u64,
    memo: &FxHashMap<ValueId, BitSwizzleSym>,
) -> Option<BitSwizzleSym> {
    match kind {
        NodeKind::Const(cid) => match &module.consts.as_slice()[cid.index()] {
            ConstVal::Int(c) => {
                let u = u64::try_from(c.as_small()?).ok()?;
                (u <= mask_w).then_some(BitSwizzleSym {
                    hi_k: false,
                    cols: [0u64; 64],
                    xor_const: u,
                })
            }
            _ => None,
        },
        NodeKind::Prim(op @ (PrimOp::BitAnd | PrimOp::BitXor | PrimOp::BitOr))
            if ins.len() == 2 =>
        {
            eval_swizzle_bitwise(op, *memo.get(&ins[0])?, *memo.get(&ins[1])?, w)
        }
        NodeKind::Prim(op @ (PrimOp::Shr | PrimOp::Shl)) if ins.len() == 2 => {
            eval_swizzle_shift(op, *memo.get(&ins[0])?, *memo.get(&ins[1])?, w, mask_w)
        }
        _ => None,
    }
}

fn eval_swizzle_bitwise(
    op: PrimOp,
    a: BitSwizzleSym,
    b: BitSwizzleSym,
    w: usize,
) -> Option<BitSwizzleSym> {
    let mut cols = [0u64; 64];
    match op {
        PrimOp::BitAnd => {
            let (other, m) = if a.is_const(w) {
                (b, a.xor_const)
            } else if b.is_const(w) {
                (a, b.xor_const)
            } else {
                return None;
            };
            for i in 0..w {
                cols[i] = other.cols[i] & m;
            }
            Some(BitSwizzleSym {
                hi_k: false,
                cols,
                xor_const: other.xor_const & m,
            })
        }
        PrimOp::BitXor => {
            for i in 0..w {
                cols[i] = a.cols[i] ^ b.cols[i];
            }
            Some(BitSwizzleSym {
                hi_k: a.hi_k ^ b.hi_k,
                cols,
                xor_const: a.xor_const ^ b.xor_const,
            })
        }
        PrimOp::BitOr => {
            if (a.hi_k && b.hi_k) || (a.support(w) & b.support(w)) != 0 {
                return None;
            }
            for i in 0..w {
                cols[i] = a.cols[i] | b.cols[i];
            }
            Some(BitSwizzleSym {
                hi_k: a.hi_k || b.hi_k,
                cols,
                xor_const: a.xor_const | b.xor_const,
            })
        }
        _ => None,
    }
}

fn eval_swizzle_shift(
    op: PrimOp,
    lhs: BitSwizzleSym,
    sh: BitSwizzleSym,
    w: usize,
    mask_w: u64,
) -> Option<BitSwizzleSym> {
    if lhs.hi_k || !sh.is_const(w) {
        return None;
    }
    let mut cols = [0u64; 64];
    match op {
        PrimOp::Shr if sh.xor_const < 64 => {
            let s = sh.xor_const as u32;
            for i in 0..w {
                cols[i] = lhs.cols[i].checked_shr(s).unwrap_or(0);
            }
            Some(BitSwizzleSym {
                hi_k: false,
                cols,
                xor_const: lhs.xor_const.checked_shr(s).unwrap_or(0),
            })
        }
        PrimOp::Shl if sh.xor_const < w as u64 => {
            let s = sh.xor_const as u32;
            if (lhs.support(w) & !(mask_w >> s)) != 0 {
                return None;
            }
            for i in 0..w {
                cols[i] = (lhs.cols[i] << s) & mask_w;
            }
            Some(BitSwizzleSym {
                hi_k: false,
                cols,
                xor_const: (lhs.xor_const << s) & mask_w,
            })
        }
        _ => None,
    }
}
