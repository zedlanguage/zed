//! Strictly iterative ZIR <-> E-Graph <-> canonical ZIR convergence bridge
//! (`R7-02a/egraph-scale`).
//!
//! Lowers pure, statically typed, total scalar single-result ZIR expression
//! functions into [`EGraph`] while enforcing:
//! - Strict purity (`Purity::Pure`) and concrete scalar typing (rejecting
//!   `Unknown`, `Union`, `Atom`, aggregates, and mixed-type operands so
//!   neither floats nor failure atoms can ever be confused or erased),
//! - Strict IEEE 754 float isolation (homogeneous `f64`/`f32` operations stay
//!   on non-associative IEEE-tagged nodes and never flatten into `AcMulti` or
//!   trigger exact-integer rules),
//! - Totality for partial integer ops (`Div`/`Mod` non-zero const RHS; `Shr`
//!   non-negative const RHS; `Shl`/`Pow` const RHS in `0..=64`),
//! - `@cryptosafe` secret parameter tagging (`eg.mark_secret`).

#![forbid(unsafe_code)]

mod emit;

pub use emit::emit_extracted_to_zir_module;

use thiserror::Error;
use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_num::Int;
use zed_verify::egraph_verify::{CertSort, EGraphCert};
use zed_zir::{
    ConstVal, FuncDef, FuncId, NodeKind, PrimOp, Purity, Region, ValueId, ZirError, ZirModule,
    ZirType,
};

use super::cert::{CertEmitConfig, CertEmitError, emit_egraph_cert_for_extracted};
use super::core::EGraph;
use super::extract::{
    DefaultCostModel, ExtractConfig, ExtractError, ExtractedDag, extract_acyclic,
};
use super::hash::compute_canonical_digests;
use super::node::{EAcOp, EBinOp, EClassId, EGraphError, EGraphLimits, ENode, EUnaryOp};
use super::pat::EmatchError;
use super::rules::{EGraphRewriteRule, distributive_rule, standard_algebraic_rules};
use super::scheduler::{BackoffScheduler, SaturationError, SaturationReport, SchedulerConfig};

/// Non-associative IEEE 754 float addition op tag (never flattened into `AcMulti`).
pub const TAG_IEEE_FADD: u32 = 0x1001;
/// Non-associative IEEE 754 float subtraction op tag (never matched by exact `x - x -> 0`).
pub const TAG_IEEE_FSUB: u32 = 0x1002;
/// Non-associative IEEE 754 float multiplication op tag (never flattened into `AcMulti`).
pub const TAG_IEEE_FMUL: u32 = 0x1003;
/// Non-associative IEEE 754 float division op tag.
pub const TAG_IEEE_FDIV: u32 = 0x1004;
/// IEEE 754 float unary negation op tag.
pub const TAG_IEEE_FNEG: u32 = 0x1005;
/// IEEE 754 float unary absolute value op tag.
pub const TAG_IEEE_FABS: u32 = 0x1006;

/// Fail-closed errors from ZIR <-> E-Graph lowering, convergence, and re-emission.
#[derive(Debug, Error)]
pub enum ZirBridgeError {
    /// Target function handle is invalid or its body lacks a single result value.
    #[error("invalid or non-single-result ZIR function {func:?}")]
    InvalidFunction {
        /// Offending function handle.
        func: FuncId,
    },
    /// Function body contains a node, type, effect, or partial op outside the pure total subset.
    #[error("unsupported ZIR construct in pure e-graph bridge: {detail}")]
    UnsupportedNode {
        /// Short description of the rejected construct.
        detail: &'static str,
    },
    /// E-graph arena insertion or rebuild failure.
    #[error(transparent)]
    EGraph(#[from] EGraphError),
    /// E-matching or backoff scheduler configuration failure.
    #[error(transparent)]
    Ematch(#[from] EmatchError),
    /// Equality saturation failure.
    #[error(transparent)]
    Saturation(#[from] SaturationError),
    /// Acyclic extraction failure.
    #[error(transparent)]
    Extract(#[from] ExtractError),
    /// Proof certificate emission failure.
    #[error(transparent)]
    CertEmit(#[from] CertEmitError),
    /// ZIR reconstruction or α-hashing failure.
    #[error(transparent)]
    Zir(#[from] ZirError),
}

/// Configuration for [`converge_zir_func`].
#[derive(Clone, Debug, Default)]
pub struct ZirConvergeConfig {
    /// E-graph arena limits.
    pub limits: EGraphLimits,
    /// Backoff equality-saturation scheduler settings.
    pub scheduler: SchedulerConfig,
    /// Cost-guided acyclic extraction settings.
    pub extract: ExtractConfig,
    /// Certificate emitter settings (`extra_secret_vars` is auto-unioned with `secret_params`).
    pub cert: CertEmitConfig,
    /// Additional verified custom rewrite rules appended to the standard catalog.
    pub extra_rules: Vec<EGraphRewriteRule>,
    /// Zero-based parameter indices marked `@cryptosafe` secret.
    pub secret_params: Vec<u32>,
    /// Include the optional expanding distributive rule (`id = 100`).
    pub include_distributive: bool,
}

/// Complete output of [`converge_zir_func`]: canonical ZIR module + α-digest,
/// extracted DAG, canonical e-graph digest, saturation report, and proof cert.
#[derive(Clone, Debug)]
pub struct ZirConvergeResult {
    /// Reconstructed canonical single-function ZIR module.
    pub canonical_module: ZirModule,
    /// α-invariant framed BLAKE3 digest of `canonical_module`.
    pub canonical_digest: Digest,
    /// Cost-optimal extracted acyclic DAG.
    pub extracted: ExtractedDag,
    /// Compact proof certificate connecting the input expression to `extracted`.
    pub cert: EGraphCert,
    /// Insertion-order-invariant canonical BLAKE3 digest of the saturated root class.
    pub egraph_digest: Digest,
    /// Deterministic backoff saturation telemetry.
    pub saturation: SaturationReport,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ScalarTy {
    Int,
    Bool,
    F64,
    F32,
    Rat,
}

#[derive(Default)]
struct LowerEnv {
    vals: FastHashMap<ValueId, (EClassId, ScalarTy)>,
    const_ints: FastHashMap<ValueId, Int>,
}

fn resolve_single_result_func(
    module: &ZirModule,
    func: FuncId,
) -> Result<(&FuncDef, &Region), ZirBridgeError> {
    let Some(fdef) = module.funcs.get(func) else {
        return Err(ZirBridgeError::InvalidFunction { func });
    };
    let Some(region) = module.regions.get(fdef.body) else {
        return Err(ZirBridgeError::InvalidFunction { func });
    };
    if region.results.len() != 1 {
        return Err(ZirBridgeError::InvalidFunction { func });
    }
    Ok((fdef, region))
}

fn checked_scalar_ty(module: &ZirModule, vid: ValueId) -> Result<ScalarTy, ZirBridgeError> {
    let Some(fact) = module.edge_facts.get(vid.0 as usize) else {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "missing edge fact",
        });
    };
    if fact.purity != Purity::Pure {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "non-pure edge fact",
        });
    }
    match &fact.ty {
        ZirType::Int => Ok(ScalarTy::Int),
        ZirType::Bool => Ok(ScalarTy::Bool),
        ZirType::F64 => Ok(ScalarTy::F64),
        ZirType::F32 => Ok(ScalarTy::F32),
        ZirType::Rat => Ok(ScalarTy::Rat),
        _ => Err(ZirBridgeError::UnsupportedNode {
            detail: "unsupported value type",
        }),
    }
}

/// Lowers pure, statically typed, total scalar single-result ZIR function `func`
/// strictly iteratively into `eg`, returning the root [`EClassId`] of `body.results[0]`.
pub fn lower_zir_func_to_egraph(
    module: &ZirModule,
    func: FuncId,
    eg: &mut EGraph,
    secret_params: &[u32],
) -> Result<EClassId, ZirBridgeError> {
    let (_, region) = resolve_single_result_func(module, func)?;
    let mut env = LowerEnv::default();
    for (idx, &param_vid) in region.params.iter().enumerate() {
        let ty = checked_scalar_ty(module, param_vid)?;
        let slot = u32::try_from(idx).unwrap_or(u32::MAX);
        let cls = eg.add(ENode::Var(slot))?;
        if secret_params.contains(&slot) {
            eg.mark_secret(cls)?;
        }
        env.vals.insert(param_vid, (cls, ty));
    }

    for &nid in &region.nodes {
        let Some(node) = module.nodes.get(nid) else {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "missing node",
            });
        };
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        if outs.len() != 1 {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "non-single-output node",
            });
        }
        let out_vid = outs[0];
        let out_ty = checked_scalar_ty(module, out_vid)?;
        let enode = match node.kind {
            NodeKind::Const(const_id) => {
                lower_const_node(module, const_id, out_vid, out_ty, &mut env)?
            }
            NodeKind::Prim(op) => {
                let ins = module.node_inputs(nid).unwrap_or(&[]);
                lower_prim_node(op, ins, out_ty, &env)?
            }
            _ => {
                return Err(ZirBridgeError::UnsupportedNode {
                    detail: "non-pure node kind",
                });
            }
        };
        let cls = match enode {
            ENode::AcMulti(op, args) => eg.add_ac_flattened(op, &args)?,
            other => eg.add(other)?,
        };
        env.vals.insert(out_vid, (cls, out_ty));
    }

    let _ = checked_scalar_ty(module, region.results[0])?;
    env.vals
        .get(&region.results[0])
        .map(|&(cls, _)| cls)
        .ok_or(ZirBridgeError::InvalidFunction { func })
}

fn lower_const_node(
    module: &ZirModule,
    const_id: zed_zir::ConstId,
    out_vid: ValueId,
    out_ty: ScalarTy,
    env: &mut LowerEnv,
) -> Result<ENode, ZirBridgeError> {
    let Some(cv) = module.consts.get(const_id) else {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "missing constant",
        });
    };
    match (cv, out_ty) {
        (ConstVal::Int(v), ScalarTy::Int) => {
            env.const_ints.insert(out_vid, v.clone());
            Ok(ENode::ConstInt(v.clone()))
        }
        (ConstVal::Rat(r), ScalarTy::Rat) => Ok(ENode::ConstRat(r.clone())),
        (ConstVal::F64(f), ScalarTy::F64) => Ok(ENode::ConstF64(*f)),
        (ConstVal::F32(f), ScalarTy::F32) => Ok(ENode::ConstF32(*f)),
        (ConstVal::Bool(b), ScalarTy::Bool) => Ok(ENode::ConstBool(*b)),
        _ => Err(ZirBridgeError::UnsupportedNode {
            detail: "constant type mismatch or unsupported literal",
        }),
    }
}

fn lower_prim_node(
    op: PrimOp,
    ins: &[ValueId],
    out_ty: ScalarTy,
    env: &LowerEnv,
) -> Result<ENode, ZirBridgeError> {
    let mut args = Vec::with_capacity(ins.len());
    let mut in_tys = Vec::with_capacity(ins.len());
    for &iv in ins {
        let Some(&(cls, ty)) = env.vals.get(&iv) else {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "unbound input value",
            });
        };
        args.push(cls);
        in_tys.push(ty);
    }

    if in_tys
        .first()
        .is_some_and(|t| matches!(t, ScalarTy::F64 | ScalarTy::F32))
    {
        return lower_ieee_float_prim(op, args, &in_tys, out_ty);
    }
    if in_tys.first() == Some(&ScalarTy::Bool) {
        return lower_bool_prim(op, &args, &in_tys, out_ty);
    }
    if in_tys.first() == Some(&ScalarTy::Int) {
        let rhs_const = ins.get(1).and_then(|iv| env.const_ints.get(iv));
        return lower_int_prim(op, &args, &in_tys, out_ty, rhs_const);
    }
    Err(ZirBridgeError::UnsupportedNode {
        detail: "unsupported prim operand type",
    })
}

fn lower_ieee_float_prim(
    op: PrimOp,
    args: Vec<EClassId>,
    in_tys: &[ScalarTy],
    out_ty: ScalarTy,
) -> Result<ENode, ZirBridgeError> {
    let ty = in_tys[0];
    if out_ty != ty || !in_tys.iter().all(|&t| t == ty) {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "heterogeneous float prim types",
        });
    }
    let tag = match (op, args.len()) {
        (PrimOp::Add, 2) => TAG_IEEE_FADD,
        (PrimOp::Sub, 2) => TAG_IEEE_FSUB,
        (PrimOp::Mul, 2) => TAG_IEEE_FMUL,
        (PrimOp::Div, 2) => TAG_IEEE_FDIV,
        (PrimOp::Neg, 1) => TAG_IEEE_FNEG,
        (PrimOp::Abs, 1) => TAG_IEEE_FABS,
        _ => {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "unsupported float prim op",
            });
        }
    };
    Ok(ENode::Op { tag, args })
}

fn lower_bool_prim(
    op: PrimOp,
    args: &[EClassId],
    in_tys: &[ScalarTy],
    out_ty: ScalarTy,
) -> Result<ENode, ZirBridgeError> {
    if out_ty != ScalarTy::Bool || !in_tys.iter().all(|&t| t == ScalarTy::Bool) {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "heterogeneous bool prim types",
        });
    }
    match (op, args) {
        (PrimOp::Not, &[a]) => Ok(ENode::Unary(EUnaryOp::Not, a)),
        (PrimOp::And, &[a, b]) => Ok(ENode::AcMulti(EAcOp::And, vec![a, b])),
        (PrimOp::Or, &[a, b]) => Ok(ENode::AcMulti(EAcOp::Or, vec![a, b])),
        (PrimOp::Eq, &[a, b]) => Ok(ENode::Binary(EBinOp::Eq, a, b)),
        (PrimOp::Ne, &[a, b]) => Ok(ENode::Binary(EBinOp::Ne, a, b)),
        _ => Err(ZirBridgeError::UnsupportedNode {
            detail: "unsupported bool prim op",
        }),
    }
}

fn is_small_nonneg_const(rhs: Option<&Int>) -> bool {
    rhs.and_then(Int::to_i64)
        .is_some_and(|n| (0..=64).contains(&n))
}

fn lower_int_prim(
    op: PrimOp,
    args: &[EClassId],
    in_tys: &[ScalarTy],
    out_ty: ScalarTy,
    rhs_const: Option<&Int>,
) -> Result<ENode, ZirBridgeError> {
    if !in_tys.iter().all(|&t| t == ScalarTy::Int) {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "heterogeneous int prim types",
        });
    }
    match (op, args, out_ty) {
        (PrimOp::Neg, &[a], ScalarTy::Int) => Ok(ENode::Unary(EUnaryOp::Neg, a)),
        (PrimOp::Abs, &[a], ScalarTy::Int) => Ok(ENode::Unary(EUnaryOp::Abs, a)),
        (PrimOp::BitNot, &[a], ScalarTy::Int) => Ok(ENode::Unary(EUnaryOp::BitNot, a)),
        (PrimOp::Add, &[a, b], ScalarTy::Int) => Ok(ENode::AcMulti(EAcOp::Add, vec![a, b])),
        (PrimOp::Mul, &[a, b], ScalarTy::Int) => Ok(ENode::AcMulti(EAcOp::Mul, vec![a, b])),
        (PrimOp::BitAnd, &[a, b], ScalarTy::Int) => Ok(ENode::AcMulti(EAcOp::BitAnd, vec![a, b])),
        (PrimOp::BitOr, &[a, b], ScalarTy::Int) => Ok(ENode::AcMulti(EAcOp::BitOr, vec![a, b])),
        (PrimOp::BitXor, &[a, b], ScalarTy::Int) => Ok(ENode::AcMulti(EAcOp::BitXor, vec![a, b])),
        (PrimOp::Sub, &[a, b], ScalarTy::Int) => Ok(ENode::Binary(EBinOp::Sub, a, b)),
        (PrimOp::Div, &[a, b], ScalarTy::Int) if rhs_const.is_some_and(|k| !k.is_zero()) => {
            Ok(ENode::Binary(EBinOp::Div, a, b))
        }
        (PrimOp::Mod, &[a, b], ScalarTy::Int) if rhs_const.is_some_and(Int::is_positive) => {
            Ok(ENode::Binary(EBinOp::Mod, a, b))
        }
        (PrimOp::Shr, &[a, b], ScalarTy::Int) if rhs_const.is_some_and(|k| *k >= Int::zero()) => {
            Ok(ENode::Binary(EBinOp::Shr, a, b))
        }
        (PrimOp::Shl, &[a, b], ScalarTy::Int) if is_small_nonneg_const(rhs_const) => {
            Ok(ENode::Binary(EBinOp::Shl, a, b))
        }
        (PrimOp::Pow, &[a, b], ScalarTy::Int) if is_small_nonneg_const(rhs_const) => {
            Ok(ENode::Binary(EBinOp::Pow, a, b))
        }
        (PrimOp::Eq, &[a, b], ScalarTy::Bool) => Ok(ENode::Binary(EBinOp::Eq, a, b)),
        (PrimOp::Ne, &[a, b], ScalarTy::Bool) => Ok(ENode::Binary(EBinOp::Ne, a, b)),
        (PrimOp::Lt, &[a, b], ScalarTy::Bool) => Ok(ENode::Binary(EBinOp::Lt, a, b)),
        (PrimOp::Le, &[a, b], ScalarTy::Bool) => Ok(ENode::Binary(EBinOp::Le, a, b)),
        (PrimOp::Gt, &[a, b], ScalarTy::Bool) => Ok(ENode::Binary(EBinOp::Gt, a, b)),
        (PrimOp::Ge, &[a, b], ScalarTy::Bool) => Ok(ENode::Binary(EBinOp::Ge, a, b)),
        _ => Err(ZirBridgeError::UnsupportedNode {
            detail: "unsupported or non-total int prim op",
        }),
    }
}

/// Runs the full `ZirModule -> EGraph -> saturate -> extract_acyclic ->
/// emit_egraph_cert_for_extracted -> canonical ZirModule + alpha_hash` pipeline.
pub fn converge_zir_func(
    module: &ZirModule,
    func: FuncId,
    cfg: &ZirConvergeConfig,
    interner: &Interner,
) -> Result<ZirConvergeResult, ZirBridgeError> {
    let (fdef, region) = resolve_single_result_func(module, func)?;
    let mut eg = EGraph::with_capacity(region.nodes.len() * 4 + 16, cfg.limits)?;
    let root = lower_zir_func_to_egraph(module, func, &mut eg, &cfg.secret_params)?;
    let _ = eg.rebuild()?;

    let param_types: Vec<ZirType> = region
        .params
        .iter()
        .map(|v| module.edge_facts[v.0 as usize].ty.clone())
        .collect();
    let result_type = module.edge_facts[region.results[0].0 as usize].ty.clone();

    let mut rules = standard_algebraic_rules();
    if cfg.include_distributive {
        rules.push(distributive_rule());
    }
    rules.extend(cfg.extra_rules.iter().cloned());

    let sched = BackoffScheduler::new(cfg.scheduler)?;
    let saturation = sched.saturate(&mut eg, &rules)?;
    let digests = compute_canonical_digests(&eg);
    let egraph_digest = digests.class_digest(&eg, root)?;
    let extracted = extract_acyclic(&eg, root, &DefaultCostModel::default(), cfg.extract)?;

    let mut cert_cfg = cfg.cert.clone();
    cert_cfg.extra_secret_vars.extend(&cfg.secret_params);
    cert_cfg.extra_secret_vars.sort_unstable();
    cert_cfg.extra_secret_vars.dedup();
    if cert_cfg.var_sorts.is_empty() {
        cert_cfg.var_sorts = param_types
            .iter()
            .enumerate()
            .filter_map(|(i, ty)| {
                let s = match ty {
                    ZirType::Int => CertSort::Int,
                    ZirType::Rat => CertSort::Rat,
                    ZirType::F64 => CertSort::F64,
                    ZirType::F32 => CertSort::F32,
                    ZirType::Bool => CertSort::Bool,
                    _ => return None,
                };
                u32::try_from(i).ok().map(|v| (v, s))
            })
            .collect();
    }
    let cert = emit_egraph_cert_for_extracted(&eg, root, &extracted, &rules, &cert_cfg)?;

    let (canonical_module, canonical_digest) =
        emit_extracted_to_zir_module(&extracted, fdef.name, &param_types, &result_type, interner)?;
    Ok(ZirConvergeResult {
        canonical_module,
        canonical_digest,
        extracted,
        cert,
        egraph_digest,
        saturation,
    })
}
