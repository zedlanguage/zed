//! Certified scoped bump `RegionArena` Cranelift SSA lowerer (`UMP-3B-WIRE`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, FuncRef, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::{ObjTag, builtin_atom, tag};
use zed_verify::verify_region_arena_placements;
use zed_zir::{
    ArenaComponent, EdgeFact, ModuleRcPlan, NodeId, NodeKind, PrimOp, RegionId, StaticMemoryPlan,
    StaticPlacement, ValueId, ValueOrigin, ZirModule, plan_region_arenas,
};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::proof_opts::{ModuleOptPlan, NodeOptInfo};
use crate::scalar_ret_lower::ScalarRetState;
use crate::ssa_flat_mut::CtRcScopeIndex;
use crate::ssa_flat_vec::{FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, guard_step};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_share::ShareLowerIndex;

type AdmittedComp = (
    RegionId,
    Vec<(NodeId, bool)>,
    Vec<(NodeId, u32)>,
    Vec<ValueId>,
);

/// Per-module certified `RegionArena` codegen lowering state.
#[derive(Default)]
pub(crate) struct ArenaLowerState {
    comps: Vec<AdmittedComp>,
    regions: FastHashSet<RegionId>,
    allocs: FastHashMap<NodeId, bool>,
    tgets: FastHashMap<NodeId, u32>,
    elided: FastHashSet<ValueId>,
    active_marks: Vec<Value>,
}

impl ArenaLowerState {
    pub(crate) fn build(
        zir: &ZirModule,
        rc: &ModuleRcPlan,
        opt: &ModuleOptPlan,
        mem_plan: &mut StaticMemoryPlan,
        is_stack_excluded: impl Fn(ValueId) -> bool,
        scalar: &ScalarRetState,
    ) -> Self {
        let mut arena_plan = mem_plan.clone();
        for (vid, pl) in arena_plan.value_placement.iter_mut() {
            if pl.is_stack_local()
                && let Some(vdef) = zir.values.get(vid)
                && let ValueOrigin::NodeOutput { node, index: 0 } = vdef.origin
                && matches!(
                    zir.nodes.get(node).map(|n| n.kind),
                    Some(NodeKind::Prim(PrimOp::ArrayMake | PrimOp::TupleMake))
                )
            {
                *pl = StaticPlacement::Heap;
            }
        }
        let plan = plan_region_arenas(zir, rc, &mut arena_plan);
        if plan.components.is_empty()
            || verify_region_arena_placements(zir, rc, &arena_plan).is_err()
        {
            return Self::default();
        }
        *mem_plan = arena_plan;
        let mut uses = vec![Vec::new(); zir.values.len()];
        for (nid, _) in zir.nodes.iter_enumerated() {
            for &iv in zir.node_inputs(nid).unwrap_or(&[]) {
                if let Some(s) = uses.get_mut(iv.index()) {
                    s.push(nid);
                }
            }
        }
        let mut reg_results = FastHashSet::default();
        for (_, reg) in zir.regions.iter_enumerated() {
            reg_results.extend(reg.results.iter().copied());
        }
        let comps = plan
            .components
            .iter()
            .filter_map(|c| {
                admit_comp(zir, opt, scalar, &is_stack_excluded, &uses, &reg_results, c)
            })
            .collect();
        let mut st = Self {
            comps,
            ..Self::default()
        };
        st.rebuild();
        st
    }

    pub(crate) fn prune_excluded(
        &mut self,
        zir: &ZirModule,
        sh: &ShareLowerIndex,
        ct: &CtRcScopeIndex,
    ) {
        let before = self.comps.len();
        self.comps.retain(|c| {
            c.3.iter()
                .all(|&v| !sh.is_atomic(zir, v) && !ct.is_ct(zir, v))
        });
        if self.comps.len() != before {
            self.rebuild();
        }
    }

    pub(crate) fn clear_func(&mut self) {
        self.active_marks.clear();
    }
    #[inline]
    pub(crate) fn is_arena_elided(&self, vid: ValueId) -> bool {
        self.elided.contains(&vid)
    }

    fn rebuild(&mut self) {
        self.regions.clear();
        self.allocs.clear();
        self.tgets.clear();
        self.elided.clear();
        for (reg, allocs, tgets, elided) in &self.comps {
            self.regions.insert(*reg);
            self.allocs.extend(allocs.iter().copied());
            self.tgets.extend(tgets.iter().copied());
            self.elided.extend(elided.iter().copied());
        }
    }
}

fn admit_comp(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    scalar: &ScalarRetState,
    is_stack_excluded: &dyn Fn(ValueId) -> bool,
    uses: &[Vec<NodeId>],
    reg_results: &FastHashSet<ValueId>,
    comp: &ArenaComponent,
) -> Option<AdmittedComp> {
    let cset: FastHashSet<ValueId> = comp.values.iter().copied().collect();
    let (mut allocs, mut tgets, mut elided) = (Vec::new(), Vec::new(), comp.values.clone());
    let needs_rc = |v| zir.edge_fact(v).is_some_and(EdgeFact::needs_rc);
    let uses_of = |v: ValueId| uses.get(v.index()).map_or(&[][..], Vec::as_slice);
    for &vid in &comp.values {
        let ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        } = zir.values.get(vid)?.origin
        else {
            return None;
        };
        if opt.repr(vid) != ValRepr::BoxedWord
            || reg_results.contains(&vid)
            || is_stack_excluded(vid)
            || scalar.plan.is_skipped_alloc(nid)
            || opt.node(nid).reuse_from.is_some()
        {
            return None;
        }
        let ins = zir.node_inputs(nid).unwrap_or(&[]);
        let kind = match zir.nodes.get(nid)?.kind {
            NodeKind::Prim(PrimOp::ArrayMake)
                if ins.iter().all(|&iv| opt.repr(iv) == ValRepr::UnboxedI64) =>
            {
                false
            }
            NodeKind::Prim(PrimOp::TupleMake)
                if ins.iter().all(|&iv| !needs_rc(iv) || cset.contains(&iv)) =>
            {
                true
            }
            _ => return None,
        };
        allocs.push((nid, kind));
        for &unid in uses_of(vid) {
            match zir.nodes.get(unid)?.kind {
                NodeKind::Prim(PrimOp::ArrayLen | PrimOp::ArrayGet) if !kind => {}
                NodeKind::Prim(PrimOp::TupleMake)
                    if cset.contains(zir.node_outputs(unid)?.first()?) => {}
                NodeKind::Prim(PrimOp::TupleGet(idx)) if kind => {
                    let _ = i32::try_from(idx)
                        .ok()
                        .and_then(|i| i.checked_mul(16))
                        .and_then(|o| FLAT_DATA_OFF.checked_add(o))?;
                    let ov = *zir.node_outputs(unid)?.first()?;
                    if needs_rc(ov) {
                        let safe = !reg_results.contains(&ov)
                            && opt.repr(ov) == ValRepr::BoxedWord
                            && uses_of(ov).iter().all(|&u| {
                                matches!(
                                    zir.nodes.get(u).map(|n| n.kind),
                                    Some(NodeKind::Prim(PrimOp::ArrayLen | PrimOp::ArrayGet))
                                )
                            });
                        if !safe {
                            return None;
                        }
                        elided.push(ov);
                    }
                    tgets.push((unid, idx));
                }
                _ => return None,
            }
        }
    }
    Some((comp.enclosing_region, allocs, tgets, elided))
}

fn decl_rt<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, id: ClifFuncId) -> FuncRef {
    fl.mctx.clif.declare_func_in_func(id, fl.builder.func)
}
fn call_rt<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    id: ClifFuncId,
    args: &[Value],
) -> (Value, Value) {
    let c = decl_rt(fl, id);
    let inst = fl.builder.ins().call(c, args);
    let r = fl.builder.inst_results(inst);
    (r[0], *r.get(1).unwrap_or(&r[0]))
}

pub(crate) fn enter<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, rid: RegionId) -> Option<Value> {
    if !fl.mctx.ext.ump.arena.regions.contains(&rid) {
        return None;
    }
    let mark = call_rt(fl, fl.mctx.rt.ump_arena.enter, &[fl.ctx_val]).0;
    fl.mctx.ext.ump.arena.active_marks.push(mark);
    fl.mctx.ext.ump.stats.arena_regions_lowered += 1;
    Some(mark)
}

pub(crate) fn pop_mark<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, mark: Option<Value>) {
    if mark.is_some() {
        let _ = fl.mctx.ext.ump.arena.active_marks.pop();
    }
}

pub(crate) fn leave<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, mark: Option<Value>) {
    if let Some(m) = mark {
        let _ = fl.mctx.ext.ump.arena.active_marks.pop();
        let c = decl_rt(fl, fl.mctx.rt.ump_arena.leave);
        fl.builder.ins().call(c, &[fl.ctx_val, m]);
    }
}

pub(crate) fn emit_arena_leave_all_active<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>) {
    let marks = fl.mctx.ext.ump.arena.active_marks.clone();
    if !marks.is_empty() {
        let c = decl_rt(fl, fl.mctx.rt.ump_arena.leave);
        for m in marks.into_iter().rev() {
            fl.builder.ins().call(c, &[fl.ctx_val, m]);
        }
    }
}

pub(crate) fn try_lower<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    opt: NodeOptInfo,
) -> Option<Vec<SsaVal>> {
    if opt.reuse_from.is_none()
        && let Some(&kind) = fl.mctx.ext.ump.arena.allocs.get(&nid)
    {
        fl.mctx.ext.ump.stats.arena_allocs_lowered += 1;
        return Some(vec![if kind {
            emit_arena_tuple(fl, inputs)
        } else {
            emit_arena_flat_i64(fl, inputs)
        }]);
    }
    let idx = fl.mctx.ext.ump.arena.tgets.get(&nid).copied()?;
    let r = outputs
        .first()
        .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
    Some(vec![emit_arena_tuple_get(fl, inputs, idx, r)])
}

fn switch_seal(b: &mut FunctionBuilder<'_>, blk: Block) {
    b.switch_to_block(blk);
    b.seal_block(blk);
}

fn is_nonnull_heap(b: &mut FunctionBuilder<'_>, wt: Value, wp: Value) -> Value {
    let h = b.ins().icmp_imm_s(IntCC::Equal, wt, tag::HEAP_PTR as i64);
    let nz = b.ins().icmp_imm_s(IntCC::NotEqual, wp, 0);
    b.ins().band(h, nz)
}

fn emit_arena_flat_i64<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, inputs: &[ValueId]) -> SsaVal {
    let len_v = fl.builder.ins().iconst(types::I64, inputs.len() as i64);
    let id = fl.mctx.rt.ump_arena.alloc_flat_i64;
    let (wt, wp) = call_rt(fl, id, &[fl.ctx_val, len_v]);
    if !inputs.is_empty() {
        let (fill, done) = (fl.builder.create_block(), fl.builder.create_block());
        let ok = is_nonnull_heap(&mut fl.builder, wt, wp);
        fl.builder.ins().brif(ok, fill, &[], done, &[]);
        switch_seal(&mut fl.builder, fill);
        let mf = MachMemFlags::trusted();
        for (i, &iv) in inputs.iter().enumerate() {
            let ev = fl.val(iv);
            if let SsaVal::I64(v) = convert_repr(&mut fl.builder, ev, ValRepr::UnboxedI64) {
                fl.builder
                    .ins()
                    .store(mf, v, wp, FLAT_DATA_OFF + (i as i32) * 8);
            }
        }
        fl.builder.ins().jump(done, &[]);
        switch_seal(&mut fl.builder, done);
    }
    SsaVal::Word(wt, wp)
}

fn emit_arena_tuple<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, inputs: &[ValueId]) -> SsaVal {
    let vals = fl.vals(inputs);
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &vals);
    let id = fl.mctx.rt.ump_arena.alloc_tuple;
    let (wt, wp) = call_rt(fl, id, &[fl.ctx_val, ptr, len]);
    SsaVal::Word(wt, wp)
}

fn emit_arena_tuple_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx: u32,
    out_repr: ValRepr,
) -> SsaVal {
    let tup = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let (tt, tp) = box_to_word(&mut fl.builder, tup);
    let (oob, merge) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.set_cold_block(oob);
    let b = &mut fl.builder;
    b.append_block_param(merge, types::I64);
    b.append_block_param(merge, types::I64);
    let ok1 = is_nonnull_heap(b, tt, tp);
    guard_step(b, ok1, oob);
    let mf = MachMemFlags::trusted();
    let tg = b.ins().uload8(types::I64, mf, tp, FLAT_TAG_OFF);
    let is_t = b.ins().icmp_imm_s(IntCC::Equal, tg, ObjTag::Tuple as i64);
    let len = b.ins().uload32(mf, tp, FLAT_LEN_OFF);
    let in_b = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedGreaterThan, len, i64::from(idx));
    let ok2 = b.ins().band(is_t, in_b);
    guard_step(b, ok2, oob);
    let off = FLAT_DATA_OFF + (idx as i32) * 16;
    let vals = [
        b.ins().load(types::I64, mf, tp, off),
        b.ins().load(types::I64, mf, tp, off + 8),
    ];
    b.ins().jump(merge, &vals.map(BlockArg::Value));
    switch_seal(b, oob);
    let oob_v = [
        b.ins().iconst(types::I64, tag::ATOM as i64),
        b.ins()
            .iconst(types::I64, i64::from(builtin_atom::OUT_OF_BOUNDS)),
    ];
    b.ins().jump(merge, &oob_v.map(BlockArg::Value));
    switch_seal(b, merge);
    let ps = b.block_params(merge);
    unbox_from_word(b, out_repr, ps[0], ps[1])
}

#[cfg(test)]
#[path = "ssa_ump_arena_tests.rs"]
mod tests;
