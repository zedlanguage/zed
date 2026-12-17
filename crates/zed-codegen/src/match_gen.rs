//! Cranelift SSA `.rodata` constant lookup-table (`LUT`), dense `br_table`
//! jump-table, and iterative balanced binary-split switch lowering plus CLIF
//! IR dump helper (`R2-02` `switch-gen` + `R9-04b` `match-switch-lut`).

pub(crate) mod interval_set;
mod lut;
mod lut_emit;

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockCall, InstBuilder, JumpTableData, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_rt::tag;
use zed_zir::{ModuleRcPlan, RegionId, ValueId, ZirModule};

use crate::abi_map::{AtomTable, SsaVal, ValRepr, convert_repr};
use crate::match_plan::{
    ScrutineeSource, SwitchAnalysisCtx, SwitchArm, SwitchKind, collect_switch_chain,
};
use crate::proof_opts::{ModuleOptPlan, analyze_module_opts};
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_coll::{emit_record_get, emit_tuple_get};
use crate::ssa_ctrl::bind_region_params;
use crate::ssa_entry::emit_rc_ops;
use crate::ssa_lower::{FuncLowerCtx, lower_module_with_clif_dump, lower_region_outcome};
use crate::tail_call::prepare_module_for_codegen;
use crate::tail_lower::{
    RegionOutcome, finish_lazy_merge, jump_to_lazy_merge, pop_tail_cleanup, push_tail_cleanup,
};
use crate::{CodegenError, OptLevel, host_isa};

const MAX_BR_TABLE_SPAN: u128 = 4096;
const MIN_BR_TABLE_CASES: usize = 3;

/// Emits an iterative `O(1)` dense `br_table` / `O(log K)` balanced binary-split
/// dispatch from the current Cranelift block to sorted `(key, target_blk)` cases
/// or `default_blk` (zero native Rust recursion).
pub(crate) fn emit_switch_dispatch(
    builder: &mut FunctionBuilder<'_>,
    key_i64: Value,
    cases: &[(i64, Block)],
    default_blk: Block,
) {
    let mut work: Vec<(Option<Block>, usize, usize)> = vec![(None, 0, cases.len())];
    while let Some((blk_opt, start, end)) = work.pop() {
        if let Some(blk) = blk_opt {
            builder.switch_to_block(blk);
            builder.seal_block(blk);
        }
        let slice = &cases[start..end];
        match slice {
            [] => {
                builder.ins().jump(default_blk, &[]);
            }
            [(k, target)] => {
                let kv = builder.ins().iconst(types::I64, *k);
                let eq = builder.ins().icmp(IntCC::Equal, key_i64, kv);
                builder.ins().brif(eq, *target, &[], default_blk, &[]);
            }
            [(k0, t0), _] => {
                let next_blk = builder.create_block();
                let kv = builder.ins().iconst(types::I64, *k0);
                let eq = builder.ins().icmp(IntCC::Equal, key_i64, kv);
                builder.ins().brif(eq, *t0, &[], next_blk, &[]);
                work.push((Some(next_blk), start + 1, end));
            }
            _ => {
                if let Some((lo, span)) = should_use_br_table(slice) {
                    emit_br_table(builder, key_i64, slice, lo, span, default_blk);
                } else {
                    let mid = start + slice.len() / 2;
                    let pivot = builder.ins().iconst(types::I64, cases[mid].0);
                    let is_lt = builder.ins().icmp(IntCC::SignedLessThan, key_i64, pivot);
                    let lt_blk = builder.create_block();
                    let ge_blk = builder.create_block();
                    builder.ins().brif(is_lt, lt_blk, &[], ge_blk, &[]);
                    work.push((Some(ge_blk), mid, end));
                    work.push((Some(lt_blk), start, mid));
                }
            }
        }
    }
}

fn should_use_br_table(slice: &[(i64, Block)]) -> Option<(i64, usize)> {
    if slice.len() < MIN_BR_TABLE_CASES {
        return None;
    }
    let lo = slice[0].0;
    let hi = slice[slice.len() - 1].0;
    if hi < lo {
        return None;
    }
    let span = u128::try_from(i128::from(hi) - i128::from(lo) + 1).ok()?;
    if span <= MAX_BR_TABLE_SPAN && (slice.len() * 4 >= span as usize || span <= 16) {
        Some((lo, span as usize))
    } else {
        None
    }
}

fn emit_br_table(
    builder: &mut FunctionBuilder<'_>,
    key_i64: Value,
    slice: &[(i64, Block)],
    lo: i64,
    span: usize,
    default_blk: Block,
) {
    let delta = if lo == 0 {
        key_i64
    } else {
        let base = builder.ins().iconst(types::I64, lo);
        builder.ins().isub(key_i64, base)
    };
    let span_val = builder.ins().iconst(types::I64, span as i64);
    let in_range = builder.ins().icmp(IntCC::UnsignedLessThan, delta, span_val);
    let tbl_blk = builder.create_block();
    builder.ins().brif(in_range, tbl_blk, &[], default_blk, &[]);

    builder.switch_to_block(tbl_blk);
    builder.seal_block(tbl_blk);
    let idx32 = builder.ins().ireduce(types::I32, delta);

    let default_call = BlockCall::new(
        default_blk,
        std::iter::empty(),
        &mut builder.func.dfg.value_lists,
    );
    let mut table_calls = vec![default_call; span];
    for &(k, target) in slice {
        if let Ok(offset) = usize::try_from(i128::from(k) - i128::from(lo))
            && let Some(slot) = table_calls.get_mut(offset)
        {
            *slot = BlockCall::new(
                target,
                std::iter::empty(),
                &mut builder.func.dfg.value_lists,
            );
        }
    }
    let jt = builder.create_jump_table(JumpTableData::new(default_call, &table_calls));
    builder.ins().br_table(idx32, jt);
}

/// Attempts to collapse a right-nested 2-way `Gamma` decision chain into a
/// single multi-way `br_table` / balanced binary-split switch preserving RC.
#[expect(
    clippy::too_many_arguments,
    reason = "lowers collapsed Gamma switch chains with forwarded region parameters and tail context"
)]
pub(crate) fn try_emit_gamma_switch_chain<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sel_vid: ValueId,
    fwd_vids: &[ValueId],
    else0: RegionId,
    then0: RegionId,
    outputs: &[ValueId],
    out_reprs: &[ValRepr],
    in_tail: bool,
) -> Result<Option<RegionOutcome>, CodegenError> {
    let actx = SwitchAnalysisCtx {
        zir: fl.mctx.zir,
        rc: fl.mctx.rc,
        opt: fl.mctx.opt,
        val_uses: &fl.mctx.val_uses,
        val_map: &fl.val_map,
        ct_scopes: Some(&fl.mctx.ct_rc_scopes),
    };
    let Some(plan) = collect_switch_chain(&actx, sel_vid, fwd_vids, else0, then0, outputs.len())
    else {
        return Ok(None);
    };
    if let Some(lut_out) = lut::try_emit_rodata_lut(fl, &plan, out_reprs)? {
        return Ok(Some(lut_out));
    }
    let mut merge_blk: Option<Block> = None;
    let default_blk = fl.builder.create_block();
    let key_i64 = extract_switch_key(fl, plan.scrut, plan.kind, default_blk);
    let mut key_map: BTreeMap<i64, Block> = BTreeMap::new();
    let mut active_arms: Vec<(Block, &SwitchArm)> = Vec::with_capacity(plan.arms.len());
    for arm in &plan.arms {
        let mut arm_blk: Option<Block> = None;
        for &k in &arm.keys {
            if let Entry::Vacant(slot) = key_map.entry(k) {
                let blk = *arm_blk.get_or_insert_with(|| fl.builder.create_block());
                slot.insert(blk);
            }
        }
        if let Some(blk) = arm_blk {
            active_arms.push((blk, arm));
        }
    }
    let cases: Vec<(i64, Block)> = key_map.into_iter().collect();
    emit_switch_dispatch(&mut fl.builder, key_i64, &cases, default_blk);
    for (blk, arm) in active_arms {
        emit_switch_arm_block(
            fl,
            blk,
            arm.then_rid,
            &arm.fwd_vids,
            &arm.env_aliases,
            &arm.prefix_rc,
            &arm.suffix_rc,
            &mut merge_blk,
            out_reprs,
            in_tail,
        )?;
    }

    emit_switch_arm_block(
        fl,
        default_blk,
        plan.default_rid,
        &plan.default_fwd_vids,
        &plan.default_env_aliases,
        &plan.default_prefix_rc,
        &plan.default_suffix_rc,
        &mut merge_blk,
        out_reprs,
        in_tail,
    )?;

    Ok(Some(finish_lazy_merge(
        &mut fl.builder,
        merge_blk,
        out_reprs,
    )?))
}

fn bind_peeled_env_aliases<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    env_aliases: &[(ValueId, ValueId)],
) {
    for &(param_vid, outer_vid) in env_aliases {
        let ov = fl.val(outer_vid);
        let cv = convert_repr(&mut fl.builder, ov, fl.mctx.opt.repr(param_vid));
        fl.set_val(param_vid, cv);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers one collapsed switch arm with prefix/suffix RC ops and optional tail-jump cleanup"
)]
fn emit_switch_arm_block<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    blk: Block,
    rid: RegionId,
    fwd_vids: &[ValueId],
    env_aliases: &[(ValueId, ValueId)],
    prefix_rc: &[zed_zir::RcOp],
    suffix_rc: &[zed_zir::RcOp],
    merge_blk: &mut Option<Block>,
    out_reprs: &[ValRepr],
    in_tail: bool,
) -> Result<(), CodegenError> {
    fl.builder.switch_to_block(blk);
    fl.builder.seal_block(blk);
    fl.rc_ledger.push_scope();
    fl.rc_ledger.apply_rc_ops(fl.mctx.rc, rid, prefix_rc);
    emit_rc_ops(fl, rid, prefix_rc, None);
    bind_peeled_env_aliases(fl, env_aliases);
    let fwd_vals = fl.vals(fwd_vids);
    bind_region_params(fl, rid, &fwd_vals);
    if in_tail {
        push_tail_cleanup(fl, suffix_rc, &[]);
    }
    let outcome = lower_region_outcome(fl, rid, in_tail);
    fl.rc_ledger.pop_scope();
    if in_tail {
        pop_tail_cleanup(fl);
    }
    let outcome = outcome?;
    if let RegionOutcome::Value(res) = outcome {
        emit_rc_ops(fl, rid, suffix_rc, None);
        jump_to_lazy_merge(&mut fl.builder, merge_blk, &res, out_reprs);
    }
    Ok(())
}

fn extract_switch_key<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    scrut: ScrutineeSource,
    kind: SwitchKind,
    default_blk: Block,
) -> Value {
    let (key, valid_opt) = extract_switch_key_guarded(fl, scrut, kind);
    if let Some(valid) = valid_opt {
        let ok_blk = fl.builder.create_block();
        fl.builder.ins().brif(valid, ok_blk, &[], default_blk, &[]);
        fl.builder.switch_to_block(ok_blk);
        fl.builder.seal_block(ok_blk);
    }
    key
}

pub(super) fn extract_switch_key_guarded<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    scrut: ScrutineeSource,
    kind: SwitchKind,
) -> (Value, Option<Value>) {
    let (val, release_src) = match scrut {
        ScrutineeSource::Value(vid) => (fl.val(vid), None),
        ScrutineeSource::RecordField(base, field) => (
            emit_record_get(fl, &[base], field.0, ValRepr::BoxedWord, false),
            Some(base),
        ),
        ScrutineeSource::TupleElem(base, idx) => (
            emit_tuple_get(fl, &[base], idx, ValRepr::BoxedWord, false),
            Some(base),
        ),
    };
    decode_switch_key_val(fl, kind, val, release_src)
}

fn decode_switch_key_val<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    kind: SwitchKind,
    val: SsaVal,
    release_src: Option<ValueId>,
) -> (Value, Option<Value>) {
    match (kind, val) {
        (SwitchKind::Int, SsaVal::I64(v)) | (SwitchKind::Atom, SsaVal::Atom(v)) => (v, None),
        (SwitchKind::Atom, SsaVal::Word(wt, wp)) => {
            let callee = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
            let call = fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
            let id = fl.builder.inst_results(call)[0];
            if let Some(base) = release_src {
                let sym = fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, base);
                let dec = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
                fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
            }
            let zero = fl.builder.ins().iconst(types::I64, 0);
            let valid = fl
                .builder
                .ins()
                .icmp(IntCC::SignedGreaterThanOrEqual, id, zero);
            (id, Some(valid))
        }
        (SwitchKind::Int, SsaVal::Word(wt, wp)) => {
            if let Some(base) = release_src {
                let sym = fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, base);
                let dec = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
                fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
            }
            let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
            let is_int = fl.builder.ins().icmp(IntCC::Equal, wt, int_tag);
            (wp, Some(is_int))
        }
        _ => {
            let zero = fl.builder.ins().iconst(types::I64, 0);
            let fls = fl.builder.ins().iconst(types::I8, 0);
            (zero, Some(fls))
        }
    }
}

/// Summary of one recognized RVSDG `Gamma` switch decision chain (`match_plan`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SwitchPlanSummary {
    /// Number of flattened switch arms (`>= 2`).
    pub arm_count: usize,
    /// Total distinct literal or tag keys across all recognized arms.
    pub key_count: usize,
}

/// Runs `match_plan::collect_switch_chain` directly across every root `Gamma`
/// node in `zir` without Cranelift lowering.
#[must_use]
pub fn analyze_module_switch_plans(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
) -> Vec<SwitchPlanSummary> {
    let val_uses = crate::proof_opts::count_value_uses(zir);
    let mut val_map = crate::ssa_lower::FuncValMap::with_len(zir.values.len());
    let dummy = Value::from_u32(0);
    for (vid, _) in zir.values.iter_enumerated() {
        val_map.insert(vid, SsaVal::Word(dummy, dummy));
    }
    let ct_scopes = crate::ssa_flat_mut::CtRcScopeIndex::build(zir);
    let ctx = SwitchAnalysisCtx {
        zir,
        rc,
        opt,
        val_uses: &val_uses,
        val_map: &val_map,
        ct_scopes: Some(&ct_scopes),
    };
    let mut out = Vec::new();
    for fdef in zir.funcs.values() {
        let Some(rplan) = rc.region(fdef.body) else {
            continue;
        };
        for &nid in &rplan.node_order {
            let Some(zed_zir::NodeKind::Gamma { branches }) = zir.nodes.get(nid).map(|n| n.kind)
            else {
                continue;
            };
            let brs = zir.gamma_branches(branches).unwrap_or(&[]);
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            let outs = zir.node_outputs(nid).unwrap_or(&[]);
            if brs.len() == 2
                && !ins.is_empty()
                && let Some(plan) =
                    collect_switch_chain(&ctx, ins[0], &ins[1..], brs[0], brs[1], outs.len())
            {
                out.push(SwitchPlanSummary {
                    arm_count: plan.arms.len(),
                    key_count: plan.arms.iter().map(|a| a.keys.len()).sum(),
                });
            }
        }
    }
    out
}

/// Lowers `zir` into Cranelift IR and returns the textual CLIF dump of all
/// top-level functions (used to verify jump-table `br_table`, decision-tree,
/// and `SharePlan` atomic/non-atomic RC code generation directly).
pub fn dump_module_clif(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    opt: OptLevel,
    enable_proof_opts: bool,
) -> Result<String, CodegenError> {
    dump_module_clif_inner(zir, rc, atoms, opt, enable_proof_opts, None)
}

/// Lowers `zir` into Cranelift IR with explicit [`zed_zir::ShareRoots`] and
/// returns the textual CLIF dump of all top-level functions.
pub fn dump_module_clif_with_share_roots(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    opt: OptLevel,
    enable_proof_opts: bool,
    share_roots: &zed_zir::ShareRoots,
) -> Result<String, CodegenError> {
    dump_module_clif_inner(zir, rc, atoms, opt, enable_proof_opts, Some(share_roots))
}

fn dump_module_clif_inner(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    opt: OptLevel,
    enable_proof_opts: bool,
    share_roots: Option<&zed_zir::ShareRoots>,
) -> Result<String, CodegenError> {
    let prepared = prepare_module_for_codegen(zir, rc)?;
    let p_zir = prepared.zir();
    let p_rc = prepared.rc();
    let opt_plan = analyze_module_opts(p_zir, p_rc, enable_proof_opts);
    let isa = host_isa(opt)?;
    let builder = ObjectBuilder::new(isa, "zed_clif_dump", default_libcall_names())?;
    let mut obj = ObjectModule::new(builder);
    let rt = declare_rt_symbols(&mut obj)?;
    let (_, dump) =
        lower_module_with_clif_dump(p_zir, p_rc, &opt_plan, &mut obj, rt, atoms, share_roots)?;
    Ok(dump)
}
