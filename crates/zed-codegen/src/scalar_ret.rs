//! Multi-value unboxed Cranelift return scalarization for internal non-escaping
//! functions returning 2-tuples or 2-field structs of unboxed scalars (`Wave O12`).
//!
//! When an internal non-escaping leaf function returns `(a, b)` or
//! `struct { f0: a, f1: b }` where both elements have single-register unboxed
//! scalar representations (`i64`, `f64`, `f32`, `bool`, or bare `atom`), its
//! local `zed_fn_*` Cranelift signature is lowered to a 2-value return
//! `(r0, r1)` and unpacked directly in registers at every call site with zero
//! `zed_jit_tuple_new` / `zed_jit_record_make` heap allocation and zero RC ops.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Signature, StackSlotData, StackSlotKind, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule,
};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::LowerModuleCtx;
use crate::tail_call::tail_borrow::TailBorrowPlan;

/// Shape of a scalarized 2-element aggregate return.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScalarPairKind {
    /// 2-element tuple `(e0, e1)`.
    Tuple2,
    /// 2-field record `{ f0: e0, f1: e1 }` with distinct interned field symbols.
    Record2(SymId, SymId),
}

/// Verified multi-value scalar return specification for one internal function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ScalarRetSpec {
    /// Aggregate kind (`Tuple2` or `Record2`).
    pub kind: ScalarPairKind,
    /// Exact unboxed scalar register representations of the two elements.
    pub elem_reprs: [ValRepr; 2],
}

/// Live register pair bound to a scalarized `ValueId` during SSA lowering.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ScalarPairVal {
    pub(crate) kind: ScalarPairKind,
    pub(crate) elems: [SsaVal; 2],
}

/// Module-wide plan of internal functions lowered with multi-value unboxed returns.
#[derive(Clone, Debug, Default)]
pub struct ModuleScalarRetPlan {
    /// Map from scalarized [`FuncId`] to its 2-element [`ScalarRetSpec`].
    pub funcs: FastHashMap<FuncId, ScalarRetSpec>,
    /// `TupleMake`/`RecordMake` nodes whose heap allocation is elided in favor of register pairs.
    pub skip_alloc_nodes: FastHashSet<NodeId>,
}

impl ModuleScalarRetPlan {
    /// Looks up the scalar return specification for `fid`, if scalarized.
    #[must_use]
    pub fn get(&self, fid: FuncId) -> Option<ScalarRetSpec> {
        self.funcs.get(&fid).copied()
    }

    /// Returns `true` when `nid` is a return-position `TupleMake`/`RecordMake`
    /// elided by multi-value return scalarization.
    #[must_use]
    pub fn is_skipped_alloc(&self, nid: NodeId) -> bool {
        self.skip_alloc_nodes.contains(&nid)
    }

    /// Number of functions lowered with multi-value unboxed scalar returns.
    #[must_use]
    pub fn count(&self) -> usize {
        self.funcs.len()
    }
}

/// Returns `true` when `repr` is a single-register RC-free unboxed scalar.
#[must_use]
pub const fn is_unboxed_scalar_repr(repr: ValRepr) -> bool {
    matches!(
        repr,
        ValRepr::UnboxedI64
            | ValRepr::UnboxedF64
            | ValRepr::UnboxedF32
            | ValRepr::UnboxedBool
            | ValRepr::UnboxedAtom
    )
}

fn const_atom_sym(zir: &ZirModule, vid: ValueId) -> Option<SymId> {
    match zir.values.get(vid)?.origin {
        ValueOrigin::NodeOutput { node, .. } => match zir.nodes.get(node)?.kind {
            NodeKind::Const(cid) => match zir.const_val(cid) {
                Some(ConstVal::Atom(sym)) => Some(*sym),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

fn build_excluded_funcs(
    zir: &ZirModule,
    tail_borrow: Option<&TailBorrowPlan>,
) -> FastHashSet<FuncId> {
    let mut excl = FastHashSet::default();
    excl.extend(zir.memoized_funcs.iter().copied());
    excl.extend(zir.intrinsics.iter().map(|t| t.func));
    excl.extend(zir.foreign_imports.iter().map(|i| i.func));
    excl.extend(zir.c_exports.iter().map(|e| e.func));
    excl.extend(zir.linalg_tags.iter().map(|t| t.func));
    excl.extend(zir.ad_sites.iter().map(|s| s.func));
    for tv in &zir.tier_variants {
        excl.insert(tv.base_func);
        excl.insert(tv.variant_func);
    }
    if let Some(tb) = tail_borrow {
        excl.extend(
            zir.funcs
                .iter_enumerated()
                .filter_map(|(fid, _)| tb.has_mask(fid).then_some(fid)),
        );
    }
    excl
}

struct ModuleUseIndex {
    val_use_nodes: FastHashMap<ValueId, Vec<NodeId>>,
    region_result_vids: FastHashSet<ValueId>,
    direct_calls: FastHashMap<FuncId, Vec<NodeId>>,
}

fn build_module_use_index(zir: &ZirModule) -> ModuleUseIndex {
    let mut val_use_nodes: FastHashMap<ValueId, Vec<NodeId>> = FastHashMap::default();
    let mut region_result_vids: FastHashSet<ValueId> = FastHashSet::default();
    let mut direct_calls: FastHashMap<FuncId, Vec<NodeId>> = FastHashMap::default();

    for (_, reg) in zir.regions.iter_enumerated() {
        for &r in &reg.results {
            region_result_vids.insert(r);
        }
        for &nid in &reg.nodes {
            if let Some(node) = zir.nodes.get(nid)
                && let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = node.kind
            {
                direct_calls.entry(callee).or_default().push(nid);
            }
            if let Some(ins) = zir.node_inputs(nid) {
                for &v in ins {
                    val_use_nodes.entry(v).or_default().push(nid);
                }
            }
        }
    }
    ModuleUseIndex {
        val_use_nodes,
        region_result_vids,
        direct_calls,
    }
}

fn match_return_make(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    body: RegionId,
    ret_vid: ValueId,
    uses: &ModuleUseIndex,
) -> Option<(NodeId, ScalarRetSpec)> {
    if opt.repr(ret_vid) != ValRepr::BoxedWord {
        return None;
    }
    if uses
        .val_use_nodes
        .get(&ret_vid)
        .is_some_and(|u| !u.is_empty())
    {
        return None;
    }
    let ValueOrigin::NodeOutput { node: make_nid, .. } = zir.values.get(ret_vid)?.origin else {
        return None;
    };
    let node = zir.nodes.get(make_nid)?;
    if node.region != body {
        return None;
    }
    let ins = zir.node_inputs(make_nid)?;
    match node.kind {
        NodeKind::Prim(PrimOp::TupleMake) if ins.len() == 2 => {
            let (r0, r1) = (opt.repr(ins[0]), opt.repr(ins[1]));
            if is_unboxed_scalar_repr(r0) && is_unboxed_scalar_repr(r1) {
                Some((
                    make_nid,
                    ScalarRetSpec {
                        kind: ScalarPairKind::Tuple2,
                        elem_reprs: [r0, r1],
                    },
                ))
            } else {
                None
            }
        }
        NodeKind::Prim(PrimOp::RecordMake) if ins.len() == 4 => {
            let f0 = const_atom_sym(zir, ins[0])?;
            let f1 = const_atom_sym(zir, ins[2])?;
            if f0 == f1 {
                return None;
            }
            let (r0, r1) = (opt.repr(ins[1]), opt.repr(ins[3]));
            if is_unboxed_scalar_repr(r0) && is_unboxed_scalar_repr(r1) {
                Some((
                    make_nid,
                    ScalarRetSpec {
                        kind: ScalarPairKind::Record2(f0, f1),
                        elem_reprs: [r0, r1],
                    },
                ))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn all_call_sites_non_escaping(
    zir: &ZirModule,
    calls: &[NodeId],
    kind: ScalarPairKind,
    uses: &ModuleUseIndex,
) -> bool {
    if calls.is_empty() {
        return false;
    }
    calls.iter().all(|&call_nid| {
        let Some(call_region) = zir.nodes.get(call_nid).map(|n| n.region) else {
            return false;
        };
        let Some(&[out_vid]) = zir.node_outputs(call_nid) else {
            return false;
        };
        !uses.region_result_vids.contains(&out_vid)
            && uses
                .val_use_nodes
                .get(&out_vid)
                .into_iter()
                .flatten()
                .all(|&unid| {
                    let Some(unode) = zir.nodes.get(unid) else {
                        return false;
                    };
                    unode.region == call_region
                        && match (kind, unode.kind) {
                            (ScalarPairKind::Tuple2, NodeKind::Prim(PrimOp::TupleGet(idx))) => {
                                idx <= 1
                            }
                            (
                                ScalarPairKind::Record2(f0, f1),
                                NodeKind::Prim(PrimOp::RecordGet(sym)),
                            ) => sym == f0 || sym == f1,
                            _ => false,
                        }
                })
    })
}

/// Analyzes `zir` in `O(V + E)` to identify internal non-escaping leaf
/// functions eligible for unboxed 2-scalar Cranelift multi-value returns.
#[must_use]
pub fn analyze_scalar_returns(zir: &ZirModule, opt: &ModuleOptPlan) -> ModuleScalarRetPlan {
    analyze_scalar_returns_inner(zir, opt, None, &FastHashSet::default())
}

pub(crate) fn analyze_scalar_returns_excluding(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    tail_borrow: &TailBorrowPlan,
    extra_excluded: &FastHashSet<FuncId>,
) -> ModuleScalarRetPlan {
    analyze_scalar_returns_inner(zir, opt, Some(tail_borrow), extra_excluded)
}

fn analyze_scalar_returns_inner(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    tail_borrow: Option<&TailBorrowPlan>,
    extra_excluded: &FastHashSet<FuncId>,
) -> ModuleScalarRetPlan {
    let mut plan = ModuleScalarRetPlan::default();
    if !opt.enabled {
        return plan;
    }
    let excluded = build_excluded_funcs(zir, tail_borrow);
    let uses = build_module_use_index(zir);

    for (fid, fdef) in zir.funcs.iter_enumerated() {
        if excluded.contains(&fid)
            || extra_excluded.contains(&fid)
            || opt.region_has_calls(fdef.body)
        {
            continue;
        }
        let Some(reg) = zir.regions.get(fdef.body).filter(|r| r.results.len() == 1) else {
            continue;
        };
        let Some((make_nid, spec)) = match_return_make(zir, opt, fdef.body, reg.results[0], &uses)
        else {
            continue;
        };
        let Some(calls) = uses.direct_calls.get(&fid) else {
            continue;
        };
        if !all_call_sites_non_escaping(zir, calls, spec.kind, &uses) {
            continue;
        }
        plan.funcs.insert(fid, spec);
        plan.skip_alloc_nodes.insert(make_nid);
    }
    plan
}

/// Appends the 2 unboxed scalar return parameters of `spec` onto `sig.returns`.
pub(crate) fn push_scalar_ret_sig(spec: ScalarRetSpec, sig: &mut Signature) {
    spec.elem_reprs[0].push_abi_params(&mut sig.returns);
    spec.elem_reprs[1].push_abi_params(&mut sig.returns);
}

/// Extracts element `idx` (`0` or `1`) from a scalarized `Tuple2` register pair.
pub(crate) fn project_tuple_pair(
    builder: &mut FunctionBuilder<'_>,
    pair: ScalarPairVal,
    idx: u32,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    if pair.kind != ScalarPairKind::Tuple2 || idx > 1 {
        return None;
    }
    Some(convert_repr(builder, pair.elems[idx as usize], out_repr))
}

/// Extracts field `sym` from a scalarized `Record2` register pair.
pub(crate) fn project_record_pair(
    builder: &mut FunctionBuilder<'_>,
    pair: ScalarPairVal,
    sym: SymId,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let ScalarPairKind::Record2(f0, f1) = pair.kind else {
        return None;
    };
    let elem = if sym == f0 {
        pair.elems[0]
    } else if sym == f1 {
        pair.elems[1]
    } else {
        return None;
    };
    Some(convert_repr(builder, elem, out_repr))
}

/// Boxes a 2-scalar multi-value return back into a heap `Word` inside a C-ABI
/// `zed_entry_*` wrapper so external callers observe an identical `Word` ABI.
pub(crate) fn box_scalar_pair_in_wrapper<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    spec: ScalarRetSpec,
    raw_res: &[Value],
) -> Result<(Value, Value), crate::CodegenError> {
    let mut pos = 0;
    let v0 = SsaVal::from_slice(spec.elem_reprs[0], raw_res, &mut pos)?;
    let v1 = SsaVal::from_slice(spec.elem_reprs[1], raw_res, &mut pos)?;
    let atoms_ptr = if let Some(did) = mctx.atoms_data {
        let gv = mctx.clif.declare_data_in_func(did, builder.func);
        builder.ins().symbol_value(types::I64, gv)
    } else {
        builder.ins().iconst(types::I64, mctx.atoms_ptr)
    };
    let words: Vec<SsaVal> = match spec.kind {
        ScalarPairKind::Tuple2 => vec![v0, v1],
        ScalarPairKind::Record2(f0, f1) => {
            let k0 = SsaVal::Atom(builder.ins().iconst(types::I64, i64::from(f0.0)));
            let k1 = SsaVal::Atom(builder.ins().iconst(types::I64, i64::from(f1.0)));
            vec![k0, v0, k1, v1]
        }
    };
    let slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        (words.len() * 16) as u32,
        3,
    ));
    for (i, &w) in words.iter().enumerate() {
        let (wt, wp) = box_to_word(builder, w);
        let off = (i * 16) as i32;
        builder.ins().stack_store(types::I64, wt, slot, off);
        builder.ins().stack_store(types::I64, wp, slot, off + 8);
    }
    let ptr = builder.ins().stack_addr(types::I64, slot, 0);
    let len = builder.ins().iconst(types::I64, words.len() as i64);
    let sym = match spec.kind {
        ScalarPairKind::Tuple2 => mctx.rt.tuple_new,
        ScalarPairKind::Record2(..) => mctx.rt.record_make,
    };
    let callee = mctx.clif.declare_func_in_func(sym, builder.func);
    let call = builder.ins().call(callee, &[ctx_val, atoms_ptr, ptr, len]);
    let res = builder.inst_results(call);
    Ok((res[0], res[1]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelift_codegen::ir::Function;
    use cranelift_frontend::FunctionBuilderContext;
    use zed_span::Span;
    use zed_zir::EdgeFact;
    use zed_zir::builder::{ModuleBuilder, ParamSpec};

    #[test]
    fn scalar_ret_helpers_cover_none_paths() {
        let sp = Span::synthetic();
        let mut b = ModuleBuilder::new();
        let pspec = [ParamSpec {
            name: None,
            fact: EdgeFact::default(),
        }];
        let (_, body, ps) = b.begin_function(SymId(1), &pspec, false, sp).expect("fn");
        let (_, c_int) = b
            .emit_const(body, ConstVal::Bool(true), EdgeFact::default(), sp)
            .expect("const");
        let (_, add) = b
            .emit_prim(body, PrimOp::Add, &[ps[0], c_int], EdgeFact::default(), sp)
            .expect("add");
        b.set_region_results(body, &[add]).expect("res");
        let zir = b.finish();

        assert_eq!(const_atom_sym(&zir, ps[0]), None);
        assert_eq!(const_atom_sym(&zir, add), None);
        assert_eq!(const_atom_sym(&zir, c_int), None);

        let mut func = Function::new();
        let mut fb_ctx = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut func, &mut fb_ctx);
        let blk = builder.create_block();
        builder.switch_to_block(blk);
        let i0 = SsaVal::I64(builder.ins().iconst(types::I64, 1));
        let i1 = SsaVal::I64(builder.ins().iconst(types::I64, 2));
        let tup = ScalarPairVal {
            kind: ScalarPairKind::Tuple2,
            elems: [i0, i1],
        };
        let rec = ScalarPairVal {
            kind: ScalarPairKind::Record2(SymId(10), SymId(20)),
            elems: [i0, i1],
        };
        assert!(project_tuple_pair(&mut builder, tup, 2, ValRepr::UnboxedI64).is_none());
        assert!(project_tuple_pair(&mut builder, rec, 0, ValRepr::UnboxedI64).is_none());
        assert!(project_record_pair(&mut builder, tup, SymId(10), ValRepr::UnboxedI64).is_none());
        assert!(project_record_pair(&mut builder, rec, SymId(99), ValRepr::UnboxedI64).is_none());
        assert!(project_tuple_pair(&mut builder, tup, 0, ValRepr::UnboxedI64).is_some());
        assert!(project_record_pair(&mut builder, rec, SymId(10), ValRepr::UnboxedI64).is_some());
        assert!(project_record_pair(&mut builder, rec, SymId(20), ValRepr::UnboxedI64).is_some());
        let empty_opt =
            crate::proof_opts::analyze_module_opts(&zir, &zed_zir::ModuleRcPlan::default(), false);
        let empty_plan = analyze_scalar_returns(&zir, &empty_opt);
        assert!(empty_plan.funcs.is_empty());
        let mut b2 = ModuleBuilder::new();
        let (_, r0, _) = b2.begin_function(SymId(2), &[], false, sp).expect("f0");
        b2.set_region_results(r0, &[]).expect("res0");
        let (_, r1, _) = b2.begin_function(SymId(3), &[], false, sp).expect("f1");
        let (_, c0) = b2
            .emit_const(r1, ConstVal::Bool(true), EdgeFact::default(), sp)
            .expect("c");
        let (_, rm) = b2
            .emit_prim(
                r1,
                PrimOp::RecordMake,
                &[c0, c0, c0, c0],
                EdgeFact::default(),
                sp,
            )
            .expect("rm");
        b2.set_region_results(r1, &[rm]).expect("res1");
        let z2 = b2.finish();
        let opt2 =
            crate::proof_opts::analyze_module_opts(&z2, &zed_zir::ModuleRcPlan::default(), true);
        assert!(analyze_scalar_returns(&z2, &opt2).funcs.is_empty());
        builder.ins().return_(&[]);
        builder.seal_all_blocks();
    }
}
