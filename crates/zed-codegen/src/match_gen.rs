//! Cranelift SSA dense `br_table` jump-table and iterative balanced binary-split
//! switch lowering plus CLIF IR dump helper (`R2-02` `switch-gen`).

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockCall, InstBuilder, JumpTableData, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_rt::tag;
use zed_zir::{ModuleRcPlan, RegionId, ValueId, ZirModule, verify_rc_balance};

use crate::abi_map::{AtomTable, SsaVal, ValRepr};
use crate::match_plan::{
    ScrutineeSource, SwitchAnalysisCtx, SwitchArm, SwitchKind, collect_switch_chain,
};
use crate::proof_opts::analyze_module_opts;
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_coll::{emit_record_get, emit_tuple_get};
use crate::ssa_ctrl::{
    append_merge_params, bind_region_params, jump_with_results, unpack_block_results,
};
use crate::ssa_entry::emit_rc_ops;
use crate::ssa_lower::{FuncLowerCtx, lower_module_with_clif_dump};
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
    let span = (i128::from(hi) - i128::from(lo) + 1) as u128;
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
        let offset = (i128::from(k) - i128::from(lo)) as usize;
        table_calls[offset] = BlockCall::new(
            target,
            std::iter::empty(),
            &mut builder.func.dfg.value_lists,
        );
    }
    let jt = builder.create_jump_table(JumpTableData::new(default_call, &table_calls));
    builder.ins().br_table(idx32, jt);
}

/// Attempts to collapse a right-nested 2-way `Gamma` decision chain into a
/// single multi-way `br_table` / balanced binary-split switch preserving RC.
pub(crate) fn try_emit_gamma_switch_chain<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sel_vid: ValueId,
    else0: RegionId,
    then0: RegionId,
    outputs: &[ValueId],
    out_reprs: &[ValRepr],
) -> Result<Option<Vec<SsaVal>>, CodegenError> {
    let actx = SwitchAnalysisCtx {
        zir: fl.mctx.zir,
        rc: fl.mctx.rc,
        opt: fl.mctx.opt,
        val_uses: &fl.mctx.val_uses,
        val_map: &fl.val_map,
    };
    let Some(plan) = collect_switch_chain(&actx, sel_vid, else0, then0, outputs.len()) else {
        return Ok(None);
    };
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, out_reprs);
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
        fl.builder.switch_to_block(blk);
        fl.builder.seal_block(blk);
        emit_rc_ops(fl, &arm.prefix_rc, None);
        bind_region_params(fl, arm.then_rid, &[]);
        let res = crate::ssa_lower::lower_region(fl, arm.then_rid)?;
        emit_rc_ops(fl, &arm.suffix_rc, None);
        jump_with_results(&mut fl.builder, merge_blk, &res, out_reprs);
    }

    fl.builder.switch_to_block(default_blk);
    fl.builder.seal_block(default_blk);
    emit_rc_ops(fl, &plan.default_prefix_rc, None);
    bind_region_params(fl, plan.default_rid, &[]);
    let def_res = crate::ssa_lower::lower_region(fl, plan.default_rid)?;
    emit_rc_ops(fl, &plan.default_suffix_rc, None);
    jump_with_results(&mut fl.builder, merge_blk, &def_res, out_reprs);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    Ok(Some(unpack_block_results(
        &fl.builder,
        merge_blk,
        out_reprs,
    )?))
}

fn extract_switch_key<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    scrut: ScrutineeSource,
    kind: SwitchKind,
    default_blk: Block,
) -> Value {
    let (val, release_temp) = match scrut {
        ScrutineeSource::Value(vid) => (fl.val(vid), false),
        ScrutineeSource::RecordField(base, field) => (
            emit_record_get(fl, &[base], field.0, ValRepr::BoxedWord),
            true,
        ),
        ScrutineeSource::TupleElem(base, idx) => {
            (emit_tuple_get(fl, &[base], idx, ValRepr::BoxedWord), true)
        }
    };
    match (kind, val) {
        (SwitchKind::Int, SsaVal::I64(v)) | (SwitchKind::Atom, SsaVal::Atom(v)) => v,
        (SwitchKind::Atom, SsaVal::Word(wt, wp)) => {
            let callee = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
            let call = fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
            let id = fl.builder.inst_results(call)[0];
            if release_temp {
                let dec = fl
                    .mctx
                    .clif
                    .declare_func_in_func(fl.mctx.rt.dec_rc, fl.builder.func);
                fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
            }
            id
        }
        (SwitchKind::Int, SsaVal::Word(wt, wp)) => {
            if release_temp {
                let dec = fl
                    .mctx
                    .clif
                    .declare_func_in_func(fl.mctx.rt.dec_rc, fl.builder.func);
                fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
            }
            let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
            let is_int = fl.builder.ins().icmp(IntCC::Equal, wt, int_tag);
            let ok_blk = fl.builder.create_block();
            fl.builder.ins().brif(is_int, ok_blk, &[], default_blk, &[]);
            fl.builder.switch_to_block(ok_blk);
            fl.builder.seal_block(ok_blk);
            wp
        }
        _ => fl.builder.ins().iconst(types::I64, -1),
    }
}

/// Lowers `zir` into Cranelift IR and returns the textual CLIF dump of all
/// top-level functions (used to verify jump-table `br_table` and binary-split
/// decision-tree code generation directly).
pub fn dump_module_clif(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    opt: OptLevel,
    enable_proof_opts: bool,
) -> Result<String, CodegenError> {
    verify_rc_balance(zir, rc)?;
    let opt_plan = analyze_module_opts(zir, rc, enable_proof_opts);
    let isa = host_isa(opt)?;
    let builder = ObjectBuilder::new(isa, "zed_clif_dump", default_libcall_names())?;
    let mut obj = ObjectModule::new(builder);
    let rt = declare_rt_symbols(&mut obj)?;
    let (_, dump) = lower_module_with_clif_dump(zir, rc, &opt_plan, &mut obj, rt, atoms)?;
    Ok(dump)
}
