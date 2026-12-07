//! Iterative canonical BLAKE3 hashing helpers for constants, types, facts, and node kinds.
//!
//! All symbol payloads are hashed by interned UTF-8 text (never raw `SymId`),
//! and nested [`ZirType`] trees are traversed with an explicit stack so deep
//! types never overflow the native call stack.

use zed_ds::DenseMap;
use zed_hash::{Digest, Hasher};
use zed_intern::Interner;
use zed_num::Int;

use crate::error::ZirError;
use crate::facts::{AliasClass, CostHint, DomainSummary, EdgeFact, Purity, ZirType};
use crate::ir::{
    ApplyTarget, ConstVal, FuncId, IdSpan, Node, NodeId, NodeKind, PortOp, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule,
};

/// Hashes an arbitrary-precision [`Int`] identically across small and big representations.
pub fn hash_int(h: &mut Hasher, value: &Int) {
    if let Some(small) = value.as_small() {
        let mut buf = small.to_le_bytes();
        let mut len = buf.len();
        if small >= 0 {
            while len > 1 && buf[len - 1] == 0 && (buf[len - 2] & 0x80) == 0 {
                len -= 1;
            }
        } else {
            while len > 1 && buf[len - 1] == 0xff && (buf[len - 2] & 0x80) != 0 {
                len -= 1;
            }
        }
        if small == 0 {
            buf[0] = 0;
            len = 1;
        }
        h.write_bytes(&buf[..len]);
    } else {
        let bytes = value.to_bigint().to_signed_bytes_le();
        h.write_bytes(&bytes);
    }
}

/// Hashes a [`ConstVal`] structurally, resolving atom symbols via `interner`.
pub fn hash_const(h: &mut Hasher, val: &ConstVal, interner: &Interner) {
    match val {
        ConstVal::Unit => h.write_tag(0),
        ConstVal::Bool(b) => h.write_variant(1, |h| h.write_bool(*b)),
        ConstVal::Int(i) => h.write_variant(2, |h| hash_int(h, i)),
        ConstVal::Rat(r) => h.write_variant(3, |h| {
            hash_int(h, r.num_ref());
            hash_int(h, r.den_ref());
        }),
        ConstVal::F64(f) => h.write_variant(4, |h| h.write_u64(f.to_bits())),
        ConstVal::F32(f) => h.write_variant(5, |h| h.write_u32(f.to_bits())),
        ConstVal::Str(s) => h.write_variant(6, |h| h.write_str(s)),
        ConstVal::Bytes(b) => h.write_variant(7, |h| h.write_bytes(b)),
        ConstVal::Atom(sym) => h.write_variant(8, |h| h.write_str(interner.resolve_or_empty(*sym))),
    }
}

/// Hashes a [`ZirType`] iteratively using an explicit stack (zero native recursion).
pub fn hash_type(h: &mut Hasher, root: &ZirType, interner: &Interner) {
    let mut stack: Vec<&ZirType> = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Unknown => h.write_tag(0),
            ZirType::Unit => h.write_tag(1),
            ZirType::Bool => h.write_tag(2),
            ZirType::Int => h.write_tag(3),
            ZirType::Rat => h.write_tag(4),
            ZirType::F64 => h.write_tag(5),
            ZirType::F32 => h.write_tag(6),
            ZirType::Str => h.write_tag(7),
            ZirType::Bytes => h.write_tag(8),
            ZirType::Atom(opt) => h.write_variant(9, |h| {
                h.write_option(opt.as_ref(), |h, &s| {
                    h.write_str(interner.resolve_or_empty(s));
                });
            }),
            ZirType::State(sym) => {
                h.write_variant(10, |h| h.write_str(interner.resolve_or_empty(*sym)));
            }
            ZirType::Tuple(elems) => {
                h.write_tag(11);
                h.write_u64(elems.len() as u64);
                for elem in elems.iter().rev() {
                    stack.push(elem);
                }
            }
            ZirType::Array(elem) | ZirType::Set(elem) | ZirType::Range(elem) => {
                let tag = match ty {
                    ZirType::Array(_) => 12,
                    ZirType::Set(_) => 17,
                    _ => 18,
                };
                h.write_tag(tag);
                stack.push(elem);
            }
            ZirType::Function { params, results } => {
                h.write_tag(13);
                h.write_u64(params.len() as u64);
                h.write_u64(results.len() as u64);
                for res in results.iter().rev() {
                    stack.push(res);
                }
                for param in params.iter().rev() {
                    stack.push(param);
                }
            }
            ZirType::Union(alts) => {
                h.write_tag(14);
                h.write_u64(alts.len() as u64);
                for alt in alts.iter().rev() {
                    stack.push(alt);
                }
            }
            ZirType::Record(fields) => {
                h.write_tag(15);
                h.write_u64(fields.len() as u64);
                let mut ordered: Vec<(&str, &ZirType)> = fields
                    .iter()
                    .map(|(name, fty)| (interner.resolve_or_empty(*name), fty))
                    .collect();
                ordered.sort_by(|a, b| a.0.cmp(b.0));
                for (name_str, _) in &ordered {
                    h.write_str(name_str);
                }
                for (_, fty) in ordered.into_iter().rev() {
                    stack.push(fty);
                }
            }
            ZirType::Map(k, v) => {
                h.write_tag(16);
                stack.push(v);
                stack.push(k);
            }
        }
    }
}

/// Hashes an [`EdgeFact`] modulo raw `RegionId` numbering via `region_depths`.
pub fn hash_edge_fact(
    h: &mut Hasher,
    fact: &EdgeFact,
    interner: &Interner,
    region_depths: &DenseMap<RegionId, u32>,
) {
    hash_type(h, &fact.ty, interner);
    h.write_option(fact.domain.as_ref(), hash_domain);
    match fact.alias {
        AliasClass::Unknown => h.write_tag(0),
        AliasClass::Unique => h.write_tag(1),
        AliasClass::Shared => h.write_tag(2),
        AliasClass::Borrowed => h.write_tag(3),
        AliasClass::Region(rid) => h.write_variant(4, |h| {
            let canonical_depth = region_depths.get(rid).copied().unwrap_or(u32::MAX);
            h.write_u32(canonical_depth);
        }),
    }
    match fact.purity {
        Purity::Pure => h.write_tag(0),
        Purity::ReadOnly => h.write_tag(1),
        Purity::Impure => h.write_tag(2),
    }
    match fact.cost {
        CostHint::Unknown => h.write_tag(0),
        CostHint::Constant(c) => h.write_variant(1, |h| h.write_u64(c)),
        CostHint::Linear => h.write_tag(2),
        CostHint::LinearLog => h.write_tag(3),
        CostHint::Bounded { work, alloc_bytes } => h.write_variant(4, |h| {
            h.write_u64(work);
            h.write_u64(alloc_bytes);
        }),
        CostHint::WorkSpan {
            work_lb,
            work_ub,
            depth_ub,
            alloc_bytes_ub,
            super_constant,
        } => h.write_variant(5, |h| {
            h.write_u64(work_lb);
            h.write_u64(work_ub);
            h.write_u64(depth_ub);
            h.write_u64(alloc_bytes_ub);
            h.write_bool(super_constant);
        }),
    }
    h.write_option(fact.fact_addr.as_ref(), |h, addr| h.write_digest(addr.0));
}

fn hash_domain(h: &mut Hasher, dom: &DomainSummary) {
    h.write_bool(dom.is_bottom);
    h.write_option(dom.interval.as_ref(), |h, iv| {
        h.write_option(iv.lo.as_ref(), hash_int);
        h.write_option(iv.hi.as_ref(), hash_int);
    });
    h.write_option(dom.congruence.as_ref(), |h, c| {
        hash_int(h, &c.rem);
        hash_int(h, &c.modulus);
    });
    h.write_option(dom.finite_set.as_ref(), |h, set| {
        h.write_slice(set, hash_int);
    });
}

/// Read-only context passed into [`hash_node_kind`].
pub(crate) struct NodeHashCtx<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) interner: &'a Interner,
    pub(crate) region_digests: &'a DenseMap<RegionId, Digest>,
    pub(crate) value_digests: &'a DenseMap<ValueId, Digest>,
    pub(crate) func_digests: &'a DenseMap<FuncId, Digest>,
    pub(crate) scc_ranks: Option<&'a DenseMap<FuncId, u32>>,
    pub(crate) current_func: Option<FuncId>,
}

/// Hashes a [`NodeKind`] using memoized child-region, parameter, and function digests.
pub(crate) fn hash_node_kind(
    h: &mut Hasher,
    ctx: &NodeHashCtx<'_>,
    nid: NodeId,
    node: Node,
) -> Result<(), ZirError> {
    let module = ctx.module;
    let interner = ctx.interner;
    match node.kind {
        NodeKind::Const(cid) => {
            let c = module.consts.get(cid).ok_or(ZirError::ConstOutOfBounds {
                constant: cid,
                count: module.consts.len(),
            })?;
            h.write_variant(0, |h| hash_const(h, c, interner));
        }
        NodeKind::Prim(op) => h.write_variant(1, |h| hash_prim_op(h, op, interner)),
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let bd = get_child(module, ctx.region_digests, body)?;
            h.write_variant(2, |h| {
                h.write_digest(bd);
                h.write_u32(param_count);
                h.write_u32(result_count);
            });
        }
        NodeKind::Apply { target } => hash_apply_target(h, ctx, target)?,
        NodeKind::Gamma { branches } => hash_gamma(h, module, ctx.region_digests, branches)?,
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => crate::par_bool::hash_par_bool_node(
            h,
            module,
            ctx.region_digests,
            op,
            full_scan,
            branches,
        )?,
        NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            crate::par_fork_hash::hash_par_fork_or_dag_node(
                h,
                module,
                ctx.region_digests,
                node.kind,
            )?;
        }
        NodeKind::Theta { body } => {
            let bd = get_child(module, ctx.region_digests, body)?;
            h.write_variant(7, |h| h.write_digest(bd));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => hash_else_handle(
            h,
            module,
            interner,
            ctx.region_digests,
            body,
            arms,
            default_arm,
        )?,
        NodeKind::PortCall { port, op } => {
            h.write_variant(9, |h| {
                h.write_str(interner.resolve_or_empty(port));
                hash_port_op(h, op);
            });
        }
        NodeKind::LoadParam { index } => hash_load_param(h, ctx, nid, node.region, index)?,
        NodeKind::Return => h.write_tag(11),
    }
    Ok(())
}

fn hash_load_param(
    h: &mut Hasher,
    ctx: &NodeHashCtx<'_>,
    nid: NodeId,
    region: RegionId,
    index: u32,
) -> Result<(), ZirError> {
    let reg = ctx
        .module
        .regions
        .get(region)
        .ok_or(ZirError::RegionOutOfBounds {
            region,
            count: ctx.module.regions.len(),
        })?;
    let &param_vid = reg
        .params
        .get(index as usize)
        .ok_or(ZirError::ParamIndexOutOfBounds {
            region,
            node: nid,
            index,
            param_count: reg.params.len(),
        })?;
    let param_digest =
        ctx.value_digests
            .get(param_vid)
            .copied()
            .ok_or(ZirError::ScopeViolation {
                value: param_vid,
                def_region: region,
                use_region: region,
                use_node: Some(nid),
            })?;
    h.write_variant(10, |h| {
        h.write_u32(index);
        h.write_digest(param_digest);
    });
    Ok(())
}

fn hash_apply_target(
    h: &mut Hasher,
    ctx: &NodeHashCtx<'_>,
    target: ApplyTarget,
) -> Result<(), ZirError> {
    match target {
        ApplyTarget::Direct(fid) => {
            if let Some(&d) = ctx.func_digests.get(fid) {
                h.write_variant(3, |h| h.write_digest(d));
            } else if let Some(&rank) = ctx.scc_ranks.and_then(|m| m.get(fid)) {
                if ctx.current_func == Some(fid) {
                    h.write_tag(4);
                } else {
                    h.write_variant(12, |h| h.write_u32(rank));
                }
            } else {
                return Err(ZirError::FuncOutOfBounds {
                    func: fid,
                    count: ctx.module.funcs.len(),
                });
            }
        }
        ApplyTarget::Indirect => h.write_tag(5),
    }
    Ok(())
}

fn hash_gamma(
    h: &mut Hasher,
    module: &ZirModule,
    region_digests: &DenseMap<RegionId, Digest>,
    branches: IdSpan,
) -> Result<(), ZirError> {
    let slice = module
        .gamma_branches(branches)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: branches.start,
            len: branches.len,
            pool_len: module.region_pool.len(),
        })?;
    h.write_tag(6);
    h.write_u64(slice.len() as u64);
    for &br in slice {
        h.write_digest(get_child(module, region_digests, br)?);
    }
    Ok(())
}

fn hash_else_handle(
    h: &mut Hasher,
    module: &ZirModule,
    interner: &Interner,
    region_digests: &DenseMap<RegionId, Digest>,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
) -> Result<(), ZirError> {
    let bd = get_child(module, region_digests, body)?;
    let arm_slice = module
        .else_arms(arms)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "else_arm_pool",
            start: arms.start,
            len: arms.len,
            pool_len: module.else_arm_pool.len(),
        })?;
    let mut sorted_arms: Vec<(&str, Digest)> = Vec::with_capacity(arm_slice.len());
    for arm in arm_slice {
        sorted_arms.push((
            interner.resolve_or_empty(arm.atom),
            get_child(module, region_digests, arm.handler)?,
        ));
    }
    sorted_arms.sort_unstable();
    let def_d = match default_arm {
        Some(def) => Some(get_child(module, region_digests, def)?),
        None => None,
    };
    h.write_variant(8, |h| {
        h.write_digest(bd);
        h.write_slice(&sorted_arms, |h, &(atom, hd)| {
            h.write_str(atom);
            h.write_digest(hd);
        });
        h.write_option(def_d.as_ref(), |h, &d| h.write_digest(d));
    });
    Ok(())
}

fn get_child(
    module: &ZirModule,
    region_digests: &DenseMap<RegionId, Digest>,
    child: RegionId,
) -> Result<Digest, ZirError> {
    region_digests
        .get(child)
        .copied()
        .ok_or(ZirError::RegionOutOfBounds {
            region: child,
            count: module.regions.len(),
        })
}

/// Hashes a [`RegionKind`] tag.
pub fn hash_region_kind(h: &mut Hasher, kind: RegionKind) {
    let tag = match kind {
        RegionKind::Function => 0,
        RegionKind::Lambda => 1,
        RegionKind::GammaBranch => 2,
        RegionKind::ParBoolBranch => 6,
        RegionKind::ParForkBranch => 7,
        RegionKind::DagChunk => 8,
        RegionKind::ThetaBody => 3,
        RegionKind::ElseBody => 4,
        RegionKind::ElseHandler => 5,
    };
    h.write_tag(tag);
}

fn hash_port_op(h: &mut Hasher, op: PortOp) {
    let tag = match op {
        PortOp::Read => 0,
        PortOp::Push => 1,
        PortOp::Sync => 2,
    };
    h.write_tag(tag);
}

/// Hashes a [`PrimOp`] structurally, resolving symbol operands via `interner`.
pub fn hash_prim_op(h: &mut Hasher, op: PrimOp, interner: &Interner) {
    if let Some((tag, _)) = crate::prim_meta::prim_simple_meta(op) {
        h.write_tag(tag);
        return;
    }
    match op {
        PrimOp::TupleGet(idx) => h.write_variant(25, |h| h.write_u32(idx)),
        PrimOp::AtomWrap(sym) => {
            h.write_variant(30, |h| h.write_str(interner.resolve_or_empty(sym)));
        }
        PrimOp::AtomIs(sym) => {
            h.write_variant(33, |h| h.write_str(interner.resolve_or_empty(sym)));
        }
        PrimOp::RecordGet(sym) => {
            h.write_variant(35, |h| h.write_str(interner.resolve_or_empty(sym)));
        }
        PrimOp::RecordWith(sym) => {
            h.write_variant(36, |h| h.write_str(interner.resolve_or_empty(sym)));
        }
        PrimOp::TargetHasIntrinsic(id) => {
            h.write_variant(90, |h| h.write_u32(u32::from(id.to_u16())));
        }
        _ => {}
    }
}
