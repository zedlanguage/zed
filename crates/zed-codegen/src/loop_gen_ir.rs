//! Pure Cranelift SSA IR builders (`0` `unsafe`) for all four [`LoopExecPlan`]
//! lowering strategies (`DirectRingBuffer`, `Unswitched1DStencil`,
//! `Skewed2DWavefront`, `ParallelPatchUpdate`), compiling bound ZIR
//! [`LoopBodyProgram`] regions directly to native SSA when attached.

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    AbiParam, BlockArg, Function, InstBuilder, MachMemFlags, Signature, Value, types,
};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use crate::loop_gen_body::LoopBodyProgram;
use crate::loop_gen_body_ssa::{FailSink, emit_body_ssa};

pub(crate) fn init_i64_sig(sig: &mut Signature, param_count: usize) {
    for _ in 0..param_count {
        sig.params.push(AbiParam::new(types::I64));
    }
    sig.returns.push(AbiParam::new(types::I64));
}

fn load_i64_elem(b: &mut FunctionBuilder<'_>, base: Value, idx: Value) -> Value {
    let shift = b.ins().ishl_imm_u(idx, 3);
    let addr = b.ins().iadd(base, shift);
    b.ins().load(types::I64, MachMemFlags::trusted(), addr, 0)
}

fn store_i64_elem(b: &mut FunctionBuilder<'_>, base: Value, idx: Value, val: Value) {
    let shift = b.ins().ishl_imm_u(idx, 3);
    let addr = b.ins().iadd(base, shift);
    b.ins().store(MachMemFlags::trusted(), val, addr, 0);
}

/// Emits `(prev1_ptr, prev_k_ptr, out_ptr, step, n_vars) -> 0` implementing either
/// the bound ZIR `DirectRing` body or the canonical guarded `k`-frame ring recurrence.
pub(crate) fn build_direct_ring_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    body_prog: Option<&LoopBodyProgram>,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let ps = b.block_params(entry);
    let (prev1, prevk, out_ptr, step, n_vars) = (ps[0], ps[1], ps[2], ps[3], ps[4]);
    let zero = b.ins().iconst(types::I64, 0);

    let header = b.create_block();
    b.append_block_param(header, types::I64);
    let body = b.create_block();
    let exit = b.create_block();
    b.ins().jump(header, &[BlockArg::Value(zero)]);

    b.switch_to_block(header);
    let idx = b.block_params(header)[0];
    let cond = b.ins().icmp(IntCC::SignedLessThan, idx, n_vars);
    b.ins().brif(cond, body, &[], exit, &[]);

    b.switch_to_block(body);
    b.seal_block(body);
    let v1 = load_i64_elem(&mut b, prev1, idx);
    let vk = load_i64_elem(&mut b, prevk, idx);
    let v_plus1 = b.ins().iadd_imm_s(idx, 1);
    let next_val = if let Some(prog) = body_prog {
        emit_body_ssa(&mut b, prog, &[v1, vk, step, idx], FailSink::None)
    } else {
        let sum1 = b.ins().iadd(v1, vk);
        let sum2 = b.ins().iadd(sum1, step);
        b.ins().iadd(sum2, v_plus1)
    };
    store_i64_elem(&mut b, out_ptr, idx, next_val);
    b.ins().jump(header, &[BlockArg::Value(v_plus1)]);
    b.seal_block(header);

    b.switch_to_block(exit);
    b.seal_block(exit);
    b.ins().return_(&[zero]);
    b.finalize(target_cfg);
}

/// Emits `(prev_ptr, out_ptr, start, end, fail_idx_out) -> atom_or_neg1` for the
/// **100% branchless interior** of a three-region boundary-unswitched 1D stencil
/// (`design/05-03 §6.4(2)`): zero bounds checks occur inside `start..end`.
pub(crate) fn build_stencil_1d_interior_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    weights: [i64; 3],
    divisor: i64,
    fail_threshold: Option<(i64, u32)>,
    body_prog: Option<&LoopBodyProgram>,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let ps = b.block_params(entry);
    let (prev_ptr, out_ptr, start, end, fail_idx_out) = (ps[0], ps[1], ps[2], ps[3], ps[4]);
    let ok_sentinel = b.ins().iconst(types::I64, -1);

    let header = b.create_block();
    b.append_block_param(header, types::I64);
    let body = b.create_block();
    let exit = b.create_block();
    b.append_block_param(exit, types::I64);
    b.ins().jump(header, &[BlockArg::Value(start)]);

    b.switch_to_block(header);
    let idx = b.block_params(header)[0];
    let cond = b.ins().icmp(IntCC::SignedLessThan, idx, end);
    b.ins()
        .brif(cond, body, &[], exit, &[BlockArg::Value(ok_sentinel)]);

    b.switch_to_block(body);
    b.seal_block(body);
    let idx_m1 = b.ins().iadd_imm_s(idx, -1);
    let idx_p1 = b.ins().iadd_imm_s(idx, 1);
    let vl = load_i64_elem(&mut b, prev_ptr, idx_m1);
    let vc = load_i64_elem(&mut b, prev_ptr, idx);
    let vr = load_i64_elem(&mut b, prev_ptr, idx_p1);
    let val = if let Some(prog) = body_prog {
        emit_body_ssa(
            &mut b,
            prog,
            &[vl, vc, vr],
            FailSink::LoopExit {
                exit_blk: exit,
                fail_idx_out,
                idx_val: idx,
            },
        )
    } else {
        let div_v = b.ins().iconst(types::I64, divisor);
        let raw = emit_weighted_3pt(&mut b, vl, vc, vr, weights, div_v);
        emit_stencil_threshold_check(&mut b, raw, fail_threshold, exit, fail_idx_out, idx);
        raw
    };
    store_i64_elem(&mut b, out_ptr, idx, val);
    b.ins().jump(header, &[BlockArg::Value(idx_p1)]);
    b.seal_block(header);

    b.switch_to_block(exit);
    b.seal_block(exit);
    let ret = b.block_params(exit)[0];
    b.ins().return_(&[ret]);
    b.finalize(target_cfg);
}

fn emit_stencil_threshold_check(
    b: &mut FunctionBuilder<'_>,
    val: Value,
    fail_threshold: Option<(i64, u32)>,
    exit: cranelift_codegen::ir::Block,
    fail_idx_out: Value,
    idx: Value,
) {
    if let Some((limit, atom_id)) = fail_threshold {
        let fail_blk = b.create_block();
        let store_blk = b.create_block();
        let over = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, val, limit);
        b.ins().brif(over, fail_blk, &[], store_blk, &[]);

        b.switch_to_block(fail_blk);
        b.seal_block(fail_blk);
        b.ins().store(MachMemFlags::trusted(), idx, fail_idx_out, 0);
        let atom_v = b.ins().iconst(types::I64, i64::from(atom_id));
        b.ins().jump(exit, &[BlockArg::Value(atom_v)]);

        b.switch_to_block(store_blk);
        b.seal_block(store_blk);
    }
}

/// Emits `(prev_ptr, len, idx, fail_atom_out) -> new_val` computing clamped boundary cells
/// (`lo = max(0, idx - 1)`, `hi = min(len - 1, idx + 1)`), writing `-1` or `atom_id` to
/// `*fail_atom_out`.
pub(crate) fn build_stencil_1d_boundary_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    weights: [i64; 3],
    divisor: i64,
    fail_threshold: Option<(i64, u32)>,
    body_prog: Option<&LoopBodyProgram>,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let ps = b.block_params(entry);
    let (prev_ptr, len, idx, fail_atom_out) = (ps[0], ps[1], ps[2], ps[3]);
    let neg1 = b.ins().iconst(types::I64, -1);
    b.ins()
        .store(MachMemFlags::trusted(), neg1, fail_atom_out, 0);

    let zero = b.ins().iconst(types::I64, 0);
    let last = b.ins().iadd_imm_s(len, -1);
    let lo_raw = b.ins().iadd_imm_s(idx, -1);
    let lo_lt = b.ins().icmp(IntCC::SignedLessThan, lo_raw, zero);
    let lo = b.ins().select(lo_lt, zero, lo_raw);
    let hi_raw = b.ins().iadd_imm_s(idx, 1);
    let hi_gt = b.ins().icmp(IntCC::SignedGreaterThan, hi_raw, last);
    let hi = b.ins().select(hi_gt, last, hi_raw);

    let vl = load_i64_elem(&mut b, prev_ptr, lo);
    let vc = load_i64_elem(&mut b, prev_ptr, idx);
    let vr = load_i64_elem(&mut b, prev_ptr, hi);
    let val = if let Some(prog) = body_prog {
        emit_body_ssa(
            &mut b,
            prog,
            &[vl, vc, vr],
            FailSink::BoundaryOut { fail_atom_out },
        )
    } else {
        let div_v = b.ins().iconst(types::I64, divisor);
        let raw = emit_weighted_3pt(&mut b, vl, vc, vr, weights, div_v);
        if let Some((limit, atom_id)) = fail_threshold {
            let over = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, raw, limit);
            let atom_v = b.ins().iconst(types::I64, i64::from(atom_id));
            let fail_out = b.ins().select(over, atom_v, neg1);
            b.ins()
                .store(MachMemFlags::trusted(), fail_out, fail_atom_out, 0);
        }
        raw
    };
    b.ins().return_(&[val]);
    b.finalize(target_cfg);
}

fn emit_weighted_3pt(
    b: &mut FunctionBuilder<'_>,
    vl: Value,
    vc: Value,
    vr: Value,
    weights: [i64; 3],
    div_v: Value,
) -> Value {
    let tl = b.ins().imul_imm_s(vl, weights[0]);
    let tc = b.ins().imul_imm_s(vc, weights[1]);
    let tr = b.ins().imul_imm_s(vr, weights[2]);
    let sum0 = b.ins().iadd(tl, tc);
    let sum1 = b.ins().iadd(sum0, tr);
    b.ins().sdiv(sum1, div_v)
}

/// Emits `(a_ptr, b_ptr, grid_ptr, cols, r, c) -> dp[r, c]` implementing either
/// the bound ZIR `Wavefront2D` cell body or the Corpus `#3` Levenshtein recurrence.
pub(crate) fn build_edit_2d_cell_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    body_prog: Option<&LoopBodyProgram>,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let ps = b.block_params(entry);
    let (a_ptr, b_ptr, grid_ptr, cols, r, c) = (ps[0], ps[1], ps[2], ps[3], ps[4], ps[5]);

    let r_zero_blk = b.create_block();
    let chk_c_blk = b.create_block();
    let c_zero_blk = b.create_block();
    let inner_blk = b.create_block();

    let is_r0 = b.ins().icmp_imm_s(IntCC::Equal, r, 0);
    b.ins().brif(is_r0, r_zero_blk, &[], chk_c_blk, &[]);

    b.switch_to_block(r_zero_blk);
    b.seal_block(r_zero_blk);
    b.ins().return_(&[c]);

    b.switch_to_block(chk_c_blk);
    b.seal_block(chk_c_blk);
    let is_c0 = b.ins().icmp_imm_s(IntCC::Equal, c, 0);
    b.ins().brif(is_c0, c_zero_blk, &[], inner_blk, &[]);

    b.switch_to_block(c_zero_blk);
    b.seal_block(c_zero_blk);
    b.ins().return_(&[r]);

    b.switch_to_block(inner_blk);
    b.seal_block(inner_blk);
    let rm1 = b.ins().iadd_imm_s(r, -1);
    let cm1 = b.ins().iadd_imm_s(c, -1);
    let row_prev = b.ins().imul(rm1, cols);
    let row_cur = b.ins().imul(r, cols);
    let idx_up = b.ins().iadd(row_prev, c);
    let idx_left = b.ins().iadd(row_cur, cm1);
    let idx_diag = b.ins().iadd(row_prev, cm1);

    let up_v = load_i64_elem(&mut b, grid_ptr, idx_up);
    let left_v = load_i64_elem(&mut b, grid_ptr, idx_left);
    let diag_v = load_i64_elem(&mut b, grid_ptr, idx_diag);

    let a_addr = b.ins().iadd(a_ptr, rm1);
    let b_addr = b.ins().iadd(b_ptr, cm1);
    let ca = b
        .ins()
        .uload8(types::I64, MachMemFlags::trusted(), a_addr, 0);
    let cb = b
        .ins()
        .uload8(types::I64, MachMemFlags::trusted(), b_addr, 0);
    let best = if let Some(prog) = body_prog {
        emit_body_ssa(
            &mut b,
            prog,
            &[ca, cb, up_v, left_v, diag_v, r, c],
            FailSink::None,
        )
    } else {
        let neq = b.ins().icmp(IntCC::NotEqual, ca, cb);
        let one = b.ins().iconst(types::I64, 1);
        let zero = b.ins().iconst(types::I64, 0);
        let cost = b.ins().select(neq, one, zero);
        let del = b.ins().iadd_imm_s(up_v, 1);
        let ins = b.ins().iadd_imm_s(left_v, 1);
        let sub = b.ins().iadd(diag_v, cost);
        let m1 = b.ins().smin(del, ins);
        b.ins().smin(m1, sub)
    };
    b.ins().return_(&[best]);
    b.finalize(target_cfg);
}

/// Emits `(in_ptr, out_ptr, start, end, fail_idx_out) -> atom_or_neg1` reading
/// `in_ptr[idx]` for `idx in start..end` and writing `out_ptr[idx - start]`
/// using either the bound ZIR `ParallelPatch` body or `in[idx] * scale + bias`.
pub(crate) fn build_patch_range_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    scale: i64,
    bias: i64,
    fail_on_val: Option<(i64, u32)>,
    body_prog: Option<&LoopBodyProgram>,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let ps = b.block_params(entry);
    let (in_ptr, out_ptr, start, end, fail_idx_out) = (ps[0], ps[1], ps[2], ps[3], ps[4]);
    let ok_sentinel = b.ins().iconst(types::I64, -1);

    let header = b.create_block();
    b.append_block_param(header, types::I64);
    let body = b.create_block();
    let exit = b.create_block();
    b.append_block_param(exit, types::I64);
    b.ins().jump(header, &[BlockArg::Value(start)]);

    b.switch_to_block(header);
    let idx = b.block_params(header)[0];
    let cond = b.ins().icmp(IntCC::SignedLessThan, idx, end);
    b.ins()
        .brif(cond, body, &[], exit, &[BlockArg::Value(ok_sentinel)]);

    b.switch_to_block(body);
    b.seal_block(body);
    let cur = load_i64_elem(&mut b, in_ptr, idx);
    let next = if let Some(prog) = body_prog {
        emit_body_ssa(
            &mut b,
            prog,
            &[cur, idx],
            FailSink::LoopExit {
                exit_blk: exit,
                fail_idx_out,
                idx_val: idx,
            },
        )
    } else {
        if let Some((bad_in, atom_id)) = fail_on_val {
            let fail_blk = b.create_block();
            let ok_blk = b.create_block();
            let is_bad = b.ins().icmp_imm_s(IntCC::Equal, cur, bad_in);
            b.ins().brif(is_bad, fail_blk, &[], ok_blk, &[]);

            b.switch_to_block(fail_blk);
            b.seal_block(fail_blk);
            b.ins().store(MachMemFlags::trusted(), idx, fail_idx_out, 0);
            let atom_v = b.ins().iconst(types::I64, i64::from(atom_id));
            b.ins().jump(exit, &[BlockArg::Value(atom_v)]);

            b.switch_to_block(ok_blk);
            b.seal_block(ok_blk);
        }
        let scaled = b.ins().imul_imm_s(cur, scale);
        b.ins().iadd_imm_s(scaled, bias)
    };
    let out_idx = b.ins().isub(idx, start);
    store_i64_elem(&mut b, out_ptr, out_idx, next);
    let next_i = b.ins().iadd_imm_s(idx, 1);
    b.ins().jump(header, &[BlockArg::Value(next_i)]);
    b.seal_block(header);

    b.switch_to_block(exit);
    b.seal_block(exit);
    let ret = b.block_params(exit)[0];
    b.ins().return_(&[ret]);
    b.finalize(target_cfg);
}

/// Extracts a verified scalar loop body program from ZIR `region`, gating every
/// arithmetic and comparison op on proved `i64` non-overflow and exact scalar types.
pub fn extract_loop_body(
    module: &zed_zir::ZirModule,
    region: zed_zir::RegionId,
    kind: crate::loop_gen_body::LoopBodyKind,
    interner: &zed_intern::Interner,
) -> Result<LoopBodyProgram, crate::loop_gen::LoopGenError> {
    use crate::CodegenError;
    use crate::loop_gen_body::{BodyInst, compute_loop_body_digest};
    use crate::loop_gen_body_extract::{BodyExtractor, bad_body, edge_i64_bounds};
    use crate::loop_gen_body_ssa::BodyValType;
    use crate::proof_opts::analyze_module_opts;
    use zed_ds::Id;
    use zed_zir::{ZirType, alpha_hash_module, plan_module_rc, validate_module};

    validate_module(module).map_err(CodegenError::from)?;
    let rc = plan_module_rc(module).map_err(CodegenError::from)?;
    let opt = analyze_module_opts(module, &rc, true);
    let alpha = alpha_hash_module(module, interner).map_err(CodegenError::from)?;
    let reg = module
        .regions
        .get(region)
        .ok_or(bad_body("region id oob"))?;
    if reg.params.len() != kind.expected_params() {
        return Err(bad_body("loop body param count mismatch"));
    }
    let mut ext = BodyExtractor::new(
        module,
        &opt,
        &rc,
        kind.allows_fail(),
        false,
        reg.params.len(),
        reg.nodes.len(),
    );
    for (idx, &param) in reg.params.iter().enumerate() {
        if module.edge_fact(param).map(|ef| &ef.ty) != Some(&ZirType::Int) {
            return Err(bad_body("loop body param must be Int"));
        }
        let b = edge_i64_bounds(module, param).ok_or(bad_body("loop param lacks i64 bounds"))?;
        ext.val_slots[param.index()] =
            Some(ext.push(BodyInst::Param(idx as u32), BodyValType::Int, Some(b)));
    }
    let res = ext.lower_single_region(region, kind.allows_fail())?;
    if ext.slot_types[res as usize] != BodyValType::Int {
        return Err(bad_body("loop body must yield Int"));
    }
    let pcnt = reg.params.len() as u32;
    let digest = compute_loop_body_digest(kind, pcnt, &ext.insts, res, ext.has_guard_fail, alpha);
    Ok(LoopBodyProgram {
        kind,
        param_count: pcnt,
        insts: ext.insts,
        result_slot: res,
        has_guard_fail: ext.has_guard_fail,
        module_alpha_digest: alpha,
        digest,
    })
}
