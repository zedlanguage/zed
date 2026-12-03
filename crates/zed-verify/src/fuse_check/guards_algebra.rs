//! Entry-10 `is_affine` layout guards, IEEE-754 float determinism, monoid
//! algebra classification, and `PrefixScan` soundness checks.

use zed_num::{Int, Rat};
use zed_zir::{
    ConstVal, NodeId, NodeKind, NodeRemapInfo, PrimOp, ValueId, ZirModule, ZirType,
    ZirWitnessDetail,
};

use super::guards::{lambda_body_of, resolve_region_param_alias};
use super::index::{VerifyIndex, node_ins};
use super::{FuseCheckContext, FuseCheckError};

/// Returns the constant `i64` payload of `vid`, if any.
pub(crate) fn const_i64_val(module: &ZirModule, idx: &VerifyIndex, vid: ValueId) -> Option<i64> {
    match idx.const_of(module, vid)? {
        ConstVal::Int(n) => n.to_i64(),
        _ => None,
    }
}

/// Returns `true` iff `vid` is statically proved `>= 1`.
pub(crate) fn proved_positive_int(module: &ZirModule, idx: &VerifyIndex, vid: ValueId) -> bool {
    if let Some(cv) = idx.const_of(module, vid) {
        return matches!(cv, ConstVal::Int(n) if n.is_positive());
    }
    if let Some(len) = literal_array_len(module, idx, vid) {
        return len > 0;
    }
    module
        .edge_fact(vid)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref())
        .and_then(|iv| iv.lo.as_ref())
        .is_some_and(|lo| *lo >= Int::one())
}

/// Returns `true` iff `vid` is statically proved nonzero.
pub(crate) fn proved_nonzero_int(module: &ZirModule, idx: &VerifyIndex, vid: ValueId) -> bool {
    if let Some(cv) = idx.const_of(module, vid) {
        return matches!(cv, ConstVal::Int(n) if !n.is_zero());
    }
    if let Some(len) = literal_array_len(module, idx, vid) {
        return len > 0;
    }
    module
        .edge_fact(vid)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref())
        .is_some_and(|iv| {
            iv.lo.as_ref().is_some_and(Int::is_positive)
                || iv.hi.as_ref().is_some_and(Int::is_negative)
        })
}

fn literal_array_len(module: &ZirModule, idx: &VerifyIndex, vid: ValueId) -> Option<usize> {
    let len_nid = idx.producer(vid)?;
    matches!(
        module.nodes.get(len_nid)?.kind,
        NodeKind::Prim(PrimOp::ArrayLen)
    )
    .then_some(())?;
    let arr_nid = idx.producer(*node_ins(module, len_nid).first()?)?;
    matches!(
        module.nodes.get(arr_nid)?.kind,
        NodeKind::Prim(PrimOp::ArrayMake)
    )
    .then_some(())?;
    Some(node_ins(module, arr_nid).len())
}

/// Layout bijection & Entry-10 `is_affine` classification across a fused pipeline.
#[derive(Clone, Copy)]
pub(crate) struct LayoutFlags {
    pub(crate) has_bijection: bool,
    pub(crate) is_affine: bool,
    pub(crate) linear_stride_eligible: bool,
}

impl LayoutFlags {
    pub(crate) const fn none() -> Self {
        Self {
            has_bijection: false,
            is_affine: true,
            linear_stride_eligible: true,
        }
    }

    pub(crate) fn merge(&mut self, other: Self) {
        self.has_bijection |= other.has_bijection;
        self.is_affine &= other.is_affine;
        self.linear_stride_eligible &= other.linear_stride_eligible;
    }
}

/// Evaluates §4.3 `is_affine` layout flags for one `Reindex` node.
pub(crate) fn remap_layout_flags(info: &NodeRemapInfo) -> LayoutFlags {
    let has_bij = info.is_layout_bijection();
    let affine_bij = info.is_affine_layout_bijection();
    if has_bij {
        LayoutFlags {
            has_bijection: true,
            is_affine: affine_bij,
            linear_stride_eligible: affine_bij,
        }
    } else {
        let cert_affine = info
            .cert
            .as_ref()
            .is_none_or(zed_zir::ZirInjectivityCert::is_affine);
        LayoutFlags {
            has_bijection: false,
            is_affine: cert_affine,
            linear_stride_eligible: cert_affine,
        }
    }
}

/// Returns `true` iff `info` proves a strictly increasing integer key map.
pub(crate) fn reindex_is_strictly_order_preserving(
    module: &ZirModule,
    src: ValueId,
    info: &NodeRemapInfo,
) -> bool {
    let src_has_int_keys = matches!(
        module.edge_fact(src).map(|f| &f.ty),
        Some(ZirType::Array(_) | ZirType::Range(_))
    );
    if !src_has_int_keys {
        return false;
    }
    match info.cert.as_ref().map(|c| &c.detail) {
        Some(ZirWitnessDetail::Identity) => true,
        Some(ZirWitnessDetail::MonotoneIntAffine { slope, .. }) => slope.is_positive(),
        _ => false,
    }
}

/// Iteratively returns `true` iff `ty` contains an IEEE float (`f64`/`f32`).
pub(crate) fn is_float_type(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::F64 | ZirType::F32 => return true,
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems.iter()),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            _ => {}
        }
    }
    false
}

/// Independent monoid algebra classification for `Merger` order-independence and `PrefixScan`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum MonoidKind {
    ExactCommAssoc,
    FloatCommNonAssoc,
    ExactAssocNonComm,
}

/// Classifies `(prim, ty)` and checks whether `init_const` matches its monoid identity.
pub(crate) fn classify_prim_monoid(
    prim: PrimOp,
    ty: &ZirType,
    init_const: Option<&ConstVal>,
) -> Option<MonoidKind> {
    let (kind, id_ok) = match (prim, ty) {
        (PrimOp::Add, ZirType::Int) => (
            MonoidKind::ExactCommAssoc,
            matches!(init_const, Some(ConstVal::Int(n)) if n.is_zero()),
        ),
        (PrimOp::Add, ZirType::Rat) => (
            MonoidKind::ExactCommAssoc,
            matches!(init_const, Some(ConstVal::Rat(r)) if *r == Rat::zero()),
        ),
        (PrimOp::Add, ZirType::F64) => (
            MonoidKind::FloatCommNonAssoc,
            matches!(init_const, Some(ConstVal::F64(f)) if f.to_bits() == (-0.0f64).to_bits()),
        ),
        (PrimOp::Add, ZirType::F32) => (
            MonoidKind::FloatCommNonAssoc,
            matches!(init_const, Some(ConstVal::F32(f)) if f.to_bits() == (-0.0f32).to_bits()),
        ),
        (PrimOp::Mul, ZirType::Int) => (
            MonoidKind::ExactCommAssoc,
            matches!(init_const, Some(ConstVal::Int(n)) if *n == Int::one()),
        ),
        (PrimOp::Mul, ZirType::Rat) => (
            MonoidKind::ExactCommAssoc,
            matches!(init_const, Some(ConstVal::Rat(r)) if *r == Rat::one()),
        ),
        (PrimOp::Mul, ZirType::F64) => (
            MonoidKind::FloatCommNonAssoc,
            matches!(init_const, Some(ConstVal::F64(f)) if f.to_bits() == 1.0f64.to_bits()),
        ),
        (PrimOp::Mul, ZirType::F32) => (
            MonoidKind::FloatCommNonAssoc,
            matches!(init_const, Some(ConstVal::F32(f)) if f.to_bits() == 1.0f32.to_bits()),
        ),
        (PrimOp::And, ZirType::Bool) => (
            MonoidKind::ExactCommAssoc,
            matches!(init_const, Some(ConstVal::Bool(true))),
        ),
        (PrimOp::Or, ZirType::Bool) => (
            MonoidKind::ExactCommAssoc,
            matches!(init_const, Some(ConstVal::Bool(false))),
        ),
        (PrimOp::BitAnd, ZirType::Int) => (
            MonoidKind::ExactCommAssoc,
            matches!(init_const, Some(ConstVal::Int(n)) if *n == Int::from(-1)),
        ),
        (PrimOp::BitOr | PrimOp::BitXor, ZirType::Int) => (
            MonoidKind::ExactCommAssoc,
            matches!(init_const, Some(ConstVal::Int(n)) if n.is_zero()),
        ),
        (PrimOp::BytesConcat, ZirType::Bytes) => (
            MonoidKind::ExactAssocNonComm,
            matches!(init_const, Some(ConstVal::Bytes(b)) if b.is_empty()),
        ),
        (PrimOp::ArrayConcat, ZirType::Array(_)) => (MonoidKind::ExactAssocNonComm, false),
        _ => return None,
    };
    if init_const.is_some() && !id_ok {
        return None;
    }
    Some(kind)
}

/// Verifies `PrimOp::PrefixScan` flags, `Array` output, and strict IEEE / monoid soundness.
pub(crate) fn check_prefix_scan_sound(
    module: &ZirModule,
    idx: &VerifyIndex,
    scan_nid: NodeId,
    out_ty: &ZirType,
    ctx: &FuseCheckContext,
) -> Result<bool, FuseCheckError> {
    let ins = node_ins(module, scan_nid);
    if ins.len() != 4 {
        return Err(FuseCheckError::UnsoundPrefixScan {
            node: scan_nid,
            reason: "PrefixScan must have 4 inputs",
        });
    }
    if !matches!(out_ty, ZirType::Array(_)) {
        return Err(FuseCheckError::UnsoundPrefixScan {
            node: scan_nid,
            reason: "PrefixScan output type must be Array",
        });
    }
    let Some(flags) = const_i64_val(module, idx, ins[1]) else {
        return Err(FuseCheckError::UnsoundPrefixScan {
            node: scan_nid,
            reason: "PrefixScan flags must be a constant Int",
        });
    };
    let dir = flags & 3;
    let strategy = (flags >> 2) & 3;
    let has_init = (flags & 16) != 0;
    let fast_op = (flags >> 5) & 0x1F;
    let allow_atom_acc = (flags & 1024) != 0;
    if dir > 1 || strategy > 2 || !has_init || fast_op != 0 || allow_atom_acc {
        return Err(FuseCheckError::UnsoundPrefixScan {
            node: scan_nid,
            reason: "unsupported PrefixScan flags (direction, strategy, init, fast_op, or atom_acc)",
        });
    }
    if strategy != 0 {
        if !ctx.determinism_relaxed {
            let has_float = is_float_type(out_ty)
                || module
                    .edge_fact(ins[0])
                    .is_some_and(|f| is_float_type(&f.ty))
                || module
                    .edge_fact(ins[3])
                    .is_some_and(|f| is_float_type(&f.ty));
            if has_float {
                return Err(FuseCheckError::StrictFloatDeterminism {
                    node: scan_nid,
                    reason: "cannot sequentialize #canonicalTree/#parallel IEEE float PrefixScan under strict determinism",
                });
            }
        }
        check_scan_step_monoid(module, idx, scan_nid, ins[2], ins[3], ctx)?;
    }
    Ok(dir == 1)
}

fn scan_err(node: NodeId, reason: &'static str) -> FuseCheckError {
    FuseCheckError::UnsoundPrefixScan { node, reason }
}

fn check_scan_step_monoid(
    module: &ZirModule,
    idx: &VerifyIndex,
    scan_nid: NodeId,
    step_fn: ValueId,
    init: ValueId,
    ctx: &FuseCheckContext,
) -> Result<(), FuseCheckError> {
    let Some(body) = lambda_body_of(module, idx, step_fn) else {
        return Err(scan_err(scan_nid, "step_fn is not a known Lambda"));
    };
    let Some(reg) = module.regions.get(body) else {
        return Err(scan_err(scan_nid, "missing step_fn body region"));
    };
    if reg.params.len() != 2 || reg.results.len() != 1 {
        return Err(scan_err(
            scan_nid,
            "step_fn must have 2 parameters and 1 result",
        ));
    }
    let Some(op_nid) = idx.producer(reg.results[0]) else {
        return Err(scan_err(scan_nid, "step_fn result is not a node output"));
    };
    let Some(NodeKind::Prim(prim)) = module.nodes.get(op_nid).map(|n| n.kind) else {
        return Err(scan_err(
            scan_nid,
            "step_fn must be a primitive binary monoid op",
        ));
    };
    let ins = node_ins(module, op_nid);
    if ins.len() != 2 {
        return Err(scan_err(scan_nid, "step_fn primitive must be binary"));
    }
    let a = resolve_region_param_alias(module, idx, body, reg, ins[0]);
    let b = resolve_region_param_alias(module, idx, body, reg, ins[1]);
    if !((a == reg.params[0] && b == reg.params[1]) || (a == reg.params[1] && b == reg.params[0])) {
        return Err(scan_err(
            scan_nid,
            "step_fn primitive must combine both parameters",
        ));
    }
    let (Some(init_f), Some(res_f)) = (module.edge_fact(init), module.edge_fact(reg.results[0]))
    else {
        return Err(scan_err(scan_nid, "missing init or step result edge fact"));
    };
    if init_f.ty != res_f.ty {
        return Err(scan_err(
            scan_nid,
            "step_fn result carrier does not match init carrier",
        ));
    }
    match classify_prim_monoid(prim, &init_f.ty, None) {
        Some(MonoidKind::ExactCommAssoc | MonoidKind::ExactAssocNonComm) => Ok(()),
        Some(MonoidKind::FloatCommNonAssoc) if ctx.determinism_relaxed => Ok(()),
        Some(MonoidKind::FloatCommNonAssoc) => Err(FuseCheckError::StrictFloatDeterminism {
            node: scan_nid,
            reason: "non-associative IEEE float PrefixScan rejected under strict determinism",
        }),
        None => Err(scan_err(
            scan_nid,
            "step_fn is not a proved associative monoid",
        )),
    }
}
