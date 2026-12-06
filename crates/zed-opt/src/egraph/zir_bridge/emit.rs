//! Post-order [`ExtractedDag`] to canonical α-hashed [`ZirModule`] emitter
//! with exact bottom-up operand-driven `EdgeFact` type derivation.

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_zir::hash::{hash_const, hash_prim_op};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, ValueId, ZirModule, ZirType,
    alpha_hash_module,
};

use super::super::extract::{ExtractedDag, ExtractedId, ExtractedNode};
use super::super::node::{EAcOp, EBinOp, EUnaryOp};
use super::{
    TAG_IEEE_FABS, TAG_IEEE_FADD, TAG_IEEE_FDIV, TAG_IEEE_FMUL, TAG_IEEE_FNEG, TAG_IEEE_FSUB,
    ZirBridgeError,
};

struct EmitCtx<'a> {
    b: ModuleBuilder,
    body: RegionId,
    params: Vec<ValueId>,
    param_types: &'a [ZirType],
    vids: Vec<ValueId>,
    val_tys: Vec<ZirType>,
    hashes: Vec<Digest>,
    interner: &'a Interner,
    sp: Span,
}

/// Lowers a post-ordered [`ExtractedDag`] strictly iteratively into a canonical
/// single-function [`ZirModule`] with exact bottom-up operand-driven `EdgeFact`
/// types, returning `(module, alpha_hash_module)`.
pub fn emit_extracted_to_zir_module(
    extracted: &ExtractedDag,
    fn_name: SymId,
    param_types: &[ZirType],
    result_type: &ZirType,
    interner: &Interner,
) -> Result<(ZirModule, Digest), ZirBridgeError> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let specs: Vec<ParamSpec> = param_types
        .iter()
        .map(|ty| ParamSpec::new(EdgeFact::typed(ty.clone())))
        .collect();
    let (fid, body, params) = b.begin_function(fn_name, &specs, false, sp)?;
    b.set_entry(fid);

    let cap = extracted.nodes.len();
    let mut ctx = EmitCtx {
        b,
        body,
        params,
        param_types,
        vids: Vec::with_capacity(cap),
        val_tys: Vec::with_capacity(cap),
        hashes: Vec::with_capacity(cap),
        interner,
        sp,
    };
    for node in &extracted.nodes {
        let (vid, ty, digest) = emit_extracted_node(&mut ctx, node)?;
        ctx.vids.push(vid);
        ctx.val_tys.push(ty);
        ctx.hashes.push(digest);
    }
    let root_vid = lookup_vid(&ctx.vids, extracted.root)?;
    if ctx.val_tys[extracted.root.0 as usize] != *result_type {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "extracted root type mismatch",
        });
    }
    ctx.b.set_region_results(ctx.body, &[root_vid])?;
    let module = ctx.b.finish();
    let digest = alpha_hash_module(&module, interner)?;
    Ok((module, digest))
}

fn lookup_vid(vids: &[ValueId], id: ExtractedId) -> Result<ValueId, ZirBridgeError> {
    vids.get(id.0 as usize)
        .copied()
        .ok_or(ZirBridgeError::UnsupportedNode {
            detail: "invalid extracted node id",
        })
}

fn emit_extracted_node(
    ctx: &mut EmitCtx<'_>,
    node: &ExtractedNode,
) -> Result<(ValueId, ZirType, Digest), ZirBridgeError> {
    if let ExtractedNode::Var(k) = node {
        let idx = *k as usize;
        let vid = ctx
            .params
            .get(idx)
            .copied()
            .ok_or(ZirBridgeError::UnsupportedNode {
                detail: "var index out of bounds",
            })?;
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(0xA1);
        h.write_u32(*k);
        return Ok((vid, ctx.param_types[idx].clone(), h.finish()));
    }
    if let Some((cv, ty)) = extracted_const(node) {
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(0xA2);
        hash_const(&mut h, &cv, ctx.interner);
        let vid = ctx
            .b
            .emit_const(ctx.body, cv, EdgeFact::typed(ty.clone()), ctx.sp)?
            .1;
        return Ok((vid, ty, h.finish()));
    }
    if let ExtractedNode::AcMulti(op, args) = node {
        return emit_ac_chain(ctx, *op, args);
    }
    let (pop, arg_ids, is_ieee) = decode_extracted_prim(node)?;
    let mut ins = Vec::with_capacity(arg_ids.len());
    let mut in_tys = Vec::with_capacity(arg_ids.len());
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(0xA4);
    hash_prim_op(&mut h, pop, ctx.interner);
    for id in arg_ids {
        ins.push(lookup_vid(&ctx.vids, id)?);
        in_tys.push(&ctx.val_tys[id.0 as usize]);
        h.write_digest(ctx.hashes[id.0 as usize]);
    }
    let out_ty = derive_prim_output_type(pop, &in_tys, is_ieee)?;
    let vid = ctx
        .b
        .emit_prim(ctx.body, pop, &ins, EdgeFact::typed(out_ty.clone()), ctx.sp)?
        .1;
    Ok((vid, out_ty, h.finish()))
}

fn extracted_const(node: &ExtractedNode) -> Option<(ConstVal, ZirType)> {
    match node {
        ExtractedNode::ConstInt(v) => Some((ConstVal::Int(v.clone()), ZirType::Int)),
        ExtractedNode::ConstRat(r) => Some((ConstVal::Rat(r.clone()), ZirType::Rat)),
        ExtractedNode::ConstF64(f) => Some((ConstVal::F64(*f), ZirType::F64)),
        ExtractedNode::ConstF32(f) => Some((ConstVal::F32(*f), ZirType::F32)),
        ExtractedNode::ConstBool(v) => Some((ConstVal::Bool(*v), ZirType::Bool)),
        _ => None,
    }
}

fn decode_extracted_prim(
    node: &ExtractedNode,
) -> Result<(PrimOp, Vec<ExtractedId>, bool), ZirBridgeError> {
    match node {
        ExtractedNode::Unary(op, a) => {
            let pop = match op {
                EUnaryOp::Neg => PrimOp::Neg,
                EUnaryOp::Abs => PrimOp::Abs,
                EUnaryOp::Not => PrimOp::Not,
                EUnaryOp::BitNot => PrimOp::BitNot,
                _ => {
                    return Err(ZirBridgeError::UnsupportedNode {
                        detail: "unsupported extracted unary op",
                    });
                }
            };
            Ok((pop, vec![*a], false))
        }
        ExtractedNode::Binary(op, x, y) => Ok((bin_op_to_prim(*op), vec![*x, *y], false)),
        ExtractedNode::Op { tag, args } => {
            let pop = match (*tag, args.len()) {
                (TAG_IEEE_FADD, 2) => PrimOp::Add,
                (TAG_IEEE_FSUB, 2) => PrimOp::Sub,
                (TAG_IEEE_FMUL, 2) => PrimOp::Mul,
                (TAG_IEEE_FDIV, 2) => PrimOp::Div,
                (TAG_IEEE_FNEG, 1) => PrimOp::Neg,
                (TAG_IEEE_FABS, 1) => PrimOp::Abs,
                _ => {
                    return Err(ZirBridgeError::UnsupportedNode {
                        detail: "unsupported custom op tag",
                    });
                }
            };
            Ok((pop, args.clone(), true))
        }
        _ => Err(ZirBridgeError::UnsupportedNode {
            detail: "unsupported extracted node",
        }),
    }
}

fn derive_prim_output_type(
    pop: PrimOp,
    in_tys: &[&ZirType],
    is_ieee: bool,
) -> Result<ZirType, ZirBridgeError> {
    if is_ieee {
        if let Some(&first) = in_tys.first()
            && matches!(first, ZirType::F64 | ZirType::F32)
            && in_tys.iter().all(|&t| t == first)
        {
            return Ok(first.clone());
        }
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "heterogeneous ieee float operands",
        });
    }
    match (pop, in_tys) {
        (PrimOp::Not, &[ZirType::Bool]) => Ok(ZirType::Bool),
        (PrimOp::Eq | PrimOp::Ne, &[a, b])
            if a == b && matches!(a, ZirType::Int | ZirType::Bool) =>
        {
            Ok(ZirType::Bool)
        }
        (PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge, &[ZirType::Int, ZirType::Int]) => {
            Ok(ZirType::Bool)
        }
        (PrimOp::Neg | PrimOp::Abs | PrimOp::BitNot, &[ZirType::Int])
        | (
            PrimOp::Sub | PrimOp::Div | PrimOp::Mod | PrimOp::Pow | PrimOp::Shl | PrimOp::Shr,
            &[ZirType::Int, ZirType::Int],
        ) => Ok(ZirType::Int),
        _ => Err(ZirBridgeError::UnsupportedNode {
            detail: "extracted prim operand type mismatch",
        }),
    }
}

fn bin_op_to_prim(op: EBinOp) -> PrimOp {
    match op {
        EBinOp::Sub => PrimOp::Sub,
        EBinOp::Div => PrimOp::Div,
        EBinOp::Mod => PrimOp::Mod,
        EBinOp::Pow => PrimOp::Pow,
        EBinOp::Shl => PrimOp::Shl,
        EBinOp::Shr => PrimOp::Shr,
        EBinOp::Eq => PrimOp::Eq,
        EBinOp::Ne => PrimOp::Ne,
        EBinOp::Lt => PrimOp::Lt,
        EBinOp::Le => PrimOp::Le,
        EBinOp::Gt => PrimOp::Gt,
        EBinOp::Ge => PrimOp::Ge,
    }
}

fn emit_ac_chain(
    ctx: &mut EmitCtx<'_>,
    op: EAcOp,
    args: &[ExtractedId],
) -> Result<(ValueId, ZirType, Digest), ZirBridgeError> {
    let (pop, expected_ty) = match op {
        EAcOp::Add => (PrimOp::Add, ZirType::Int),
        EAcOp::Mul => (PrimOp::Mul, ZirType::Int),
        EAcOp::BitAnd => (PrimOp::BitAnd, ZirType::Int),
        EAcOp::BitOr => (PrimOp::BitOr, ZirType::Int),
        EAcOp::BitXor => (PrimOp::BitXor, ZirType::Int),
        EAcOp::And => (PrimOp::And, ZirType::Bool),
        EAcOp::Or => (PrimOp::Or, ZirType::Bool),
        _ => {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "unsupported extracted ac op",
            });
        }
    };
    if args.is_empty() {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "empty ac arg list",
        });
    }
    let mut ordered: Vec<(Digest, ValueId)> = Vec::with_capacity(args.len());
    for &id in args {
        let vid = lookup_vid(&ctx.vids, id)?;
        if ctx.val_tys[id.0 as usize] != expected_ty {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "ac operand type mismatch",
            });
        }
        ordered.push((ctx.hashes[id.0 as usize], vid));
    }
    ordered.sort_unstable_by_key(|(d, _)| *d);

    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(0xA3);
    hash_prim_op(&mut h, pop, ctx.interner);
    h.write_slice(&ordered, |h, (d, _)| h.write_digest(*d));

    let fact = EdgeFact::typed(expected_ty.clone());
    let mut acc = ordered[0].1;
    for &(_, rhs) in &ordered[1..] {
        acc = ctx
            .b
            .emit_prim(ctx.body, pop, &[acc, rhs], fact.clone(), ctx.sp)?
            .1;
    }
    Ok((acc, expected_ty, h.finish()))
}
