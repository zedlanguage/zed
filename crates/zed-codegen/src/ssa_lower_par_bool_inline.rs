//! Inline Cranelift SSA lowering for [`zed_zir::NodeKind::ParBool`]:
//! - **`full_scan == true` (`@cryptosafe`):** Eager branch-free inline lowering
//!   (register-only `band`/`bor` whenever every branch yields an unboxed `Bool`).
//! - **`active_fuel.is_some()` (`@fuel`):** Sequential short-circuiting inline
//!   lowering inside the enclosing fueled worker so `Theta` back-edges,
//!   intra-SCC calls, `FrameCallable` stack slots, and Perceus `FuelRcLedger`
//!   early-exit unwinds remain active inside every operand (`R4-R10-U1`).
//! - **Pure unboxed-`Bool` or sub-`tau_fork` short-circuit:** sequential inline
//!   lowering in registers with static absorbing-prefix folding (`false &&& _`,
//!   `true ||| _`) and identity-branch elision (`0 B` heap, zero thunks).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{ConstVal, IdSpan, NodeKind, ParBoolOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_ctrl::bind_region_params;
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::tail_lower::{append_merge_params, jump_with_results, unpack_block_results};

/// Returns `Some(b)` iff `rid` is a pure, side-effect-free, atom-free branch
/// region whose single result is a static boolean constant `ConstVal::Bool(b)`.
pub(super) fn pure_const_bool_branch(zir: &ZirModule, rid: RegionId) -> Option<bool> {
    let reg = zir.regions.get(rid)?;
    if reg.results.len() != 1 {
        return None;
    }
    for &nid in &reg.nodes {
        let node = zir.nodes.get(nid)?;
        if !matches!(node.kind, NodeKind::Const(_)) {
            return None;
        }
    }
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(reg.results[0])?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = zir.nodes.get(node)?.kind else {
        return None;
    };
    match zir.const_val(cid)? {
        ConstVal::Bool(b) => Some(*b),
        _ => None,
    }
}

/// Scans `br_ids` left-to-right across pure boolean-constant branches:
/// - Returns `Some(absorbing)` as soon as a pure absorbing constant is reached
///   (`false` for `&&&`, `true` for `|||`) after only pure identity constants.
/// - Returns `Some(!absorbing)` when every branch is a pure identity constant.
/// - Returns `None` once a non-constant branch is encountered first.
pub(super) fn static_absorbing_prefix_value(
    zir: &ZirModule,
    op: ParBoolOp,
    br_ids: &[RegionId],
) -> Option<bool> {
    if br_ids.is_empty() {
        return None;
    }
    let absorbing = matches!(op, ParBoolOp::Or);
    for &br_rid in br_ids {
        let b = pure_const_bool_branch(zir, br_rid)?;
        if b == absorbing {
            return Some(b);
        }
    }
    Some(!absorbing)
}

/// Returns `true` when at most one branch in `br_ids` is non-identity, so no
/// parallel sibling exists to amortize `tau_fork` thunk-outlining overhead.
pub(super) fn has_single_non_identity_branch(
    zir: &ZirModule,
    op: ParBoolOp,
    br_ids: &[RegionId],
) -> bool {
    let identity = matches!(op, ParBoolOp::And);
    let mut non_id = 0usize;
    for &br_rid in br_ids {
        if pure_const_bool_branch(zir, br_rid) != Some(identity) {
            non_id += 1;
            if non_id > 1 {
                return false;
            }
        }
    }
    true
}

pub(super) fn emit_par_bool_full_scan<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: ParBoolOp,
    branches: IdSpan,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<Vec<SsaVal>, CodegenError> {
    let br_ids = fl
        .mctx
        .zir
        .par_bool_branches(branches)
        .unwrap_or(&[])
        .to_vec();
    let fwd_vals = fl.vals(inputs);
    fl.rc_ledger.push_scope();
    let mut vals = Vec::with_capacity(br_ids.len());
    for &br in &br_ids {
        bind_region_params(fl, br, &fwd_vals);
        let res = lower_region(fl, br)?;
        let val = res.first().copied().unwrap_or(SsaVal::Unit);
        fl.rc_ledger.track_owned_word(val);
        vals.push(val);
    }
    if vals.iter().all(|v| matches!(v, SsaVal::Bool(_)))
        && let Some(&SsaVal::Bool(first)) = vals.first()
    {
        fl.rc_ledger.pop_scope();
        let mut acc = first;
        for &v in &vals[1..] {
            if let SsaVal::Bool(b) = v {
                acc = match op {
                    ParBoolOp::And => fl.builder.ins().band(acc, b),
                    ParBoolOp::Or => fl.builder.ins().bor(acc, b),
                };
            }
        }
        return Ok(vec![convert_repr(
            &mut fl.builder,
            SsaVal::Bool(acc),
            out_repr,
        )]);
    }
    let (words_ptr, words_len) = pack_words_to_slot(&mut fl.builder, &vals);
    let op_val = fl.builder.ins().iconst(types::I8, i64::from(op.to_tag()));
    let combine_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.par_bool_combine_full_scan, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(combine_fn, &[fl.ctx_val, op_val, words_ptr, words_len]);
    fl.rc_ledger.pop_scope();
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    Ok(vec![unbox_from_word(&mut fl.builder, out_repr, rt, rp)])
}

/// Lowers `NodeKind::ParBool` (`full_scan == false`) inline inside an active
/// `@fuel` worker, for a pure unboxed-`Bool` output, or for sub-`tau_fork`
/// static-absorbing / single-active-lane nodes, short-circuiting left-to-right
/// on the absorbing boolean or any failure atom with zero heap allocations.
pub(super) fn emit_par_bool_fueled_short_circuit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: ParBoolOp,
    branches: IdSpan,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<Vec<SsaVal>, CodegenError> {
    let br_ids = fl
        .mctx
        .zir
        .par_bool_branches(branches)
        .unwrap_or(&[])
        .to_vec();
    if let Some(const_val) = static_absorbing_prefix_value(fl.mctx.zir, op, &br_ids) {
        let c = fl.builder.ins().iconst(types::I8, i64::from(const_val));
        return Ok(vec![convert_repr(
            &mut fl.builder,
            SsaVal::Bool(c),
            out_repr,
        )]);
    }
    let identity = matches!(op, ParBoolOp::And);
    let active_brs: Vec<RegionId> = br_ids
        .into_iter()
        .filter(|&br| pure_const_bool_branch(fl.mctx.zir, br) != Some(identity))
        .collect();
    let (&last_br, init_brs) = crate::need(active_brs.split_last(), "empty par_bool branches")?;
    let fwd_vals = fl.vals(inputs);
    if init_brs.is_empty() {
        bind_region_params(fl, last_br, &fwd_vals);
        let last_res = lower_region(fl, last_br)?;
        let last_val = last_res.first().copied().unwrap_or(SsaVal::Unit);
        return Ok(vec![convert_repr(&mut fl.builder, last_val, out_repr)]);
    }
    let out_reprs = [out_repr];
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, &out_reprs);
    for &br in init_brs {
        bind_region_params(fl, br, &fwd_vals);
        let res = lower_region(fl, br)?;
        let raw_val = res.first().copied().unwrap_or(SsaVal::Unit);
        let next_blk = fl.builder.create_block();
        let keep_going = is_par_bool_non_absorbing(&mut fl.builder, op, raw_val);
        let out_val = convert_repr(&mut fl.builder, raw_val, out_repr);
        let mut raw_args = Vec::with_capacity(2);
        out_val.push_values(&mut raw_args);
        let merge_args: Vec<BlockArg> = raw_args.into_iter().map(BlockArg::Value).collect();
        fl.builder
            .ins()
            .brif(keep_going, next_blk, &[], merge_blk, &merge_args);
        fl.builder.switch_to_block(next_blk);
        fl.builder.seal_block(next_blk);
    }
    bind_region_params(fl, last_br, &fwd_vals);
    let last_res = lower_region(fl, last_br)?;
    let last_val = last_res.first().copied().unwrap_or(SsaVal::Unit);
    jump_with_results(&mut fl.builder, merge_blk, &[last_val], &out_reprs);
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    unpack_block_results(&fl.builder, merge_blk, &out_reprs)
}

fn is_par_bool_non_absorbing(
    builder: &mut FunctionBuilder<'_>,
    op: ParBoolOp,
    val: SsaVal,
) -> Value {
    match val {
        SsaVal::Bool(b) => match op {
            ParBoolOp::And => builder.ins().icmp_imm_s(IntCC::NotEqual, b, 0),
            ParBoolOp::Or => builder.ins().icmp_imm_s(IntCC::Equal, b, 0),
        },
        other => {
            let (wt, wp) = box_to_word(builder, other);
            let is_bool = builder.ins().icmp_imm_s(IntCC::Equal, wt, tag::BOOL as i64);
            let is_identity = match op {
                ParBoolOp::And => builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0),
                ParBoolOp::Or => builder.ins().icmp_imm_s(IntCC::Equal, wp, 0),
            };
            builder.ins().band(is_bool, is_identity)
        }
    }
}

#[cfg(test)]
mod par_bool_fold_cov_tests {
    use super::*;
    use crate::strategy::{TargetKind, TargetSpec};
    use crate::{AotConfig, JitConfig, JitModule, emit_module_object};
    use zed_intern::SymId;
    use zed_num::Int;
    use zed_rt::{OwnedWord, RtContext, Word};
    use zed_span::Span;
    use zed_zir::par_fold_flags::{self, ParFoldFlags};
    use zed_zir::{
        DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
        ZirType, plan_module_rc,
    };

    fn add_pb2(b: &mut ModuleBuilder, sym: SymId, op: ParBoolOp, fs: bool, f: &EdgeFact) {
        let sp = Span::synthetic();
        let ps = [ParamSpec::new(f.clone()), ParamSpec::new(f.clone())];
        let (_, r, p) = b.begin_function(sym, &ps, true, sp).expect("fn");
        let (b0, p0) = b.create_region(RegionKind::ParBoolBranch, &ps).expect("b0");
        b.set_region_results(b0, &[p0[0]]).expect("r0");
        let (b1, p1) = b.create_region(RegionKind::ParBoolBranch, &ps).expect("b1");
        b.set_region_results(b1, &[p1[1]]).expect("r1");
        let (_, res) = b
            .emit_par_bool(r, op, fs, &p, &[b0, b1], f.clone(), sp)
            .expect("pb");
        b.set_region_results(r, &[res]).expect("rr");
    }

    fn emit_pf(
        b: &mut ModuleBuilder,
        r: RegionId,
        coll: ValueId,
        (op, policy, carrier): (u8, u8, u8),
        out: EdgeFact,
    ) -> ValueId {
        let sp = Span::synthetic();
        let flg = ParFoldFlags {
            op,
            policy,
            carrier,
            empty_returns_atom: false,
        };
        let inf = EdgeFact::typed(ZirType::Int);
        let (_, fv) = b
            .emit_const(r, ConstVal::Int(Int::from(flg.encode())), inf, sp)
            .expect("f");
        b.emit_prim(r, PrimOp::ParFold, &[coll, fv], out, sp)
            .expect("pf")
            .1
    }

    #[test]
    fn par_bool_inline_and_serial_cov() {
        let sp = Span::synthetic();
        let (bf, unk, inf) = (
            EdgeFact::typed(ZirType::Bool),
            EdgeFact::unknown(),
            EdgeFact::typed(ZirType::Int),
        );
        let mut mb = ModuleBuilder::new();
        let (re, _) = mb
            .create_region(RegionKind::ParBoolBranch, &[])
            .expect("re");
        mb.set_region_results(re, &[]).expect("re_r");
        let (rpr, rp) = mb
            .create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(bf.clone())])
            .expect("rp");
        mb.set_region_results(rpr, &[rp[0]]).expect("rp_r");
        let (ri, _) = mb
            .create_region(RegionKind::ParBoolBranch, &[])
            .expect("ri");
        let (_, ci) = mb
            .emit_const(ri, ConstVal::Int(Int::from(7)), inf, sp)
            .expect("ci");
        mb.set_region_results(ri, &[ci]).expect("ri_r");
        let m0 = mb.finish();
        assert_eq!(pure_const_bool_branch(&m0, re), None);
        assert_eq!(pure_const_bool_branch(&m0, rpr), None);
        assert_eq!(pure_const_bool_branch(&m0, ri), None);
        assert_eq!(
            static_absorbing_prefix_value(&m0, ParBoolOp::And, &[]),
            None
        );

        let mut b = ModuleBuilder::new();
        for (sym, op, fs, f) in [
            (SymId(101), ParBoolOp::And, false, &bf),
            (SymId(102), ParBoolOp::Or, false, &bf),
            (SymId(103), ParBoolOp::And, true, &bf),
            (SymId(104), ParBoolOp::Or, true, &unk),
            (SymId(105), ParBoolOp::And, false, &unk),
            (SymId(106), ParBoolOp::Or, false, &unk),
        ] {
            add_pb2(&mut b, sym, op, fs, f);
        }
        let m = b.finish();
        let rc = plan_module_rc(&m).expect("rc");
        let wasm_cfg = AotConfig {
            emit_main: false,
            target: TargetSpec::new(TargetKind::WasmScalar),
            ..AotConfig::default()
        };
        assert!(
            !emit_module_object(&m, &rc, None, None, &wasm_cfg)
                .expect("aot")
                .bytes
                .is_empty()
        );
        let jit = JitModule::compile(&m, &rc, JitConfig::default()).expect("jit");
        let mut ctx = RtContext::new(64);
        let (t, f) = (OwnedWord::bool(true), OwnedWord::bool(false));
        for (sym, a, c, exp) in [
            (SymId(101), &t, &f, false),
            (SymId(102), &f, &t, true),
            (SymId(103), &t, &t, true),
            (SymId(104), &f, &t, true),
            (SymId(105), &t, &t, true),
            (SymId(106), &f, &t, true),
        ] {
            assert_eq!(
                jit.call_by_name_owned(sym, &mut ctx, &[a, c])
                    .expect("c")
                    .as_raw_word(),
                Word::bool(exp)
            );
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    #[test]
    fn par_fold_inline_i64_bool_or_and_parallel_dispatch_cov() {
        use par_fold_flags::{carrier as ca, op as po, policy as pp};
        let sp = Span::synthetic();
        let iv = IntInterval::closed(Int::from(0), Int::from(100));
        let i64_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv));
        let (inf, bf, unk) = (
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Bool),
            EdgeFact::unknown(),
        );
        let arr_i = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
        let arr_b = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)));
        let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
        let mut b = ModuleBuilder::new();

        let bp = [ParamSpec::new(bf.clone()), ParamSpec::new(bf.clone())];
        let (_, r_bor, p_bor) = b.begin_function(SymId(201), &bp, true, sp).expect("bor");
        let (_, ba) = b
            .emit_prim(r_bor, PrimOp::ArrayMake, &p_bor, arr_b, sp)
            .expect("ba");
        let r_bo = emit_pf(
            &mut b,
            r_bor,
            ba,
            (po::OR, pp::CANONICAL_TREE, ca::BOOL),
            bf,
        );
        b.set_region_results(r_bor, &[r_bo]).expect("rr");

        let i64_ops = [
            (SymId(202), po::BIT_AND, 2i64),
            (SymId(203), po::BIT_OR, 7i64),
            (SymId(204), po::BIT_XOR, 5i64),
            (SymId(205), po::MIN, 3i64),
            (SymId(206), po::MAX, 6i64),
        ];
        for (sym, op, _) in i64_ops {
            let (_, r, _) = b.begin_function(sym, &[], true, sp).expect("fn");
            let (_, c6) = b
                .emit_const(r, ConstVal::Int(Int::from(6)), i64_f.clone(), sp)
                .expect("c6");
            let (_, c3) = b
                .emit_const(r, ConstVal::Int(Int::from(3)), i64_f.clone(), sp)
                .expect("c3");
            let (_, ia) = b
                .emit_prim(r, PrimOp::ArrayMake, &[c6, c3], arr_i.clone(), sp)
                .expect("ia");
            let res = emit_pf(
                &mut b,
                r,
                ia,
                (op, pp::CANONICAL_TREE, ca::INT),
                i64_f.clone(),
            );
            b.set_region_results(r, &[res]).expect("rr");
        }
        for (sym, car, pol) in [
            (SymId(210), ca::F64, pp::COMPENSATED_F64),
            (SymId(211), ca::F64, pp::EXACT_F64),
            (SymId(212), ca::F64, pp::CANONICAL_TREE),
            (SymId(213), ca::INT, pp::CANONICAL_TREE),
            (SymId(214), ca::BOOL, pp::CANONICAL_TREE),
        ] {
            let (_, r, p) = b
                .begin_function(sym, &[ParamSpec::new(unk.clone())], true, sp)
                .expect("f");
            let res = emit_pf(&mut b, r, p[0], (po::ADD, pol, car), unk.clone());
            b.set_region_results(r, &[res]).expect("rr");
        }
        let ip = [ParamSpec::new(inf.clone()), ParamSpec::new(inf.clone())];
        let (_, rn, pn) = b.begin_function(SymId(215), &ip, true, sp).expect("neg");
        let (_, ea) = b
            .emit_prim(rn, PrimOp::ArrayMake, &[], arr_i, sp)
            .expect("ea");
        let _ = emit_pf(
            &mut b,
            rn,
            ea,
            (po::ADD, pp::CANONICAL_TREE, ca::INT),
            inf.clone(),
        );
        let _ = emit_pf(
            &mut b,
            rn,
            ea,
            (po::ADD, pp::CANONICAL_TREE, ca::F64),
            unk.clone(),
        );
        let _ = emit_pf(&mut b, rn, ea, (po::ADD, pp::COMPENSATED_F64, ca::F64), unk);
        let (_, dr) = b
            .emit_prim(rn, PrimOp::RangeMake { inclusive: false }, &pn, rng_f, sp)
            .expect("dr");
        let rd = emit_pf(&mut b, rn, dr, (po::ADD, pp::CANONICAL_TREE, ca::INT), inf);
        b.set_region_results(rn, &[rd]).expect("rr");

        let m = b.finish();
        let rc = plan_module_rc(&m).expect("rc");
        let jit = JitModule::compile(&m, &rc, JitConfig::default()).expect("jit");
        let mut ctx = RtContext::new(64);
        let (f, t) = (OwnedWord::bool(false), OwnedWord::bool(true));
        assert_eq!(
            jit.call_by_name_owned(SymId(201), &mut ctx, &[&f, &t])
                .expect("c")
                .as_raw_word(),
            Word::bool(true)
        );
        for (sym, _, exp) in i64_ops {
            assert_eq!(
                jit.call_by_name_owned(sym, &mut ctx, &[])
                    .expect("c")
                    .as_raw_word(),
                Word::int(exp)
            );
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
