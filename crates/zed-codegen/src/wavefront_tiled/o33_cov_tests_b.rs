//! Targeted Wave O33 unit tests exercising `family_opt` and `family_ir` edge branches (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::types;
use cranelift_codegen::ir::{AbiParam, Function, InstBuilder, Signature, UserFuncName};
use cranelift_codegen::isa::{CallConv, TargetFrontendConfig};
use cranelift_codegen::settings::{self, Flags};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use zed_hash::Digest;

use crate::loop_gen_body::{
    BodyBinOp, BodyInst, BodyUnOp, LoopBodyKind, LoopBodyProgram, compute_loop_body_digest,
};
use crate::wavefront_tiled::family_ir::build_wavefront_tile_2d_family_cb_ir;
use crate::wavefront_tiled::family_ir::opt::{
    MinMaxKind, body_can_fast_emit, body_uses_param, dedup_body_insts, emit_wavefront_body_ssa,
    match_minmax_select, reassociate_left_critical_path,
};
use crate::wavefront_tiled::unswitch::{SeqElemKind, WavefrontTileInputSpec};

fn host_frontend_cfg() -> TargetFrontendConfig {
    let isa = cranelift_native::builder()
        .expect("host isa")
        .finish(Flags::new(settings::builder()))
        .expect("isa");
    isa.frontend_config()
}

fn mk_prog(insts: Vec<BodyInst>, result_slot: u32, has_guard_fail: bool) -> LoopBodyProgram {
    let digest = compute_loop_body_digest(
        LoopBodyKind::Wavefront2D,
        7,
        &insts,
        result_slot,
        has_guard_fail,
        Digest::ZERO,
    );
    LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 7,
        insts,
        result_slot,
        has_guard_fail,
        module_alpha_digest: Digest::ZERO,
        digest,
    }
}

fn compile_body_to_clif(prog: &LoopBodyProgram) -> String {
    let mut sig = Signature::new(CallConv::SystemV);
    for _ in 0..7 {
        sig.params.push(AbiParam::new(types::I64));
    }
    sig.returns.push(AbiParam::new(types::I64));
    let mut func = Function::with_name_signature(UserFuncName::user(0, 0), sig);
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let args: Vec<_> = b.block_params(entry).to_vec();
    let res = emit_wavefront_body_ssa(&mut b, prog, &args);
    b.ins().return_(&[res]);
    b.finalize(host_frontend_cfg());
    func.display().to_string()
}

#[test]
fn o33_family_opt_cse_reassoc_and_all_peepholes() {
    let prog_dup = mk_prog(
        vec![
            BodyInst::Param(2),
            BodyInst::Param(3),
            BodyInst::Param(4),
            BodyInst::ConstInt(1),
            BodyInst::Bin(BodyBinOp::Add, 0, 3),
            BodyInst::Bin(BodyBinOp::Add, 0, 3),
            BodyInst::Bin(BodyBinOp::Add, 1, 3),
            BodyInst::Bin(BodyBinOp::Lt, 6, 5),
            BodyInst::Select {
                cond: 7,
                then_val: 6,
                else_val: 4,
            },
            BodyInst::Bin(BodyBinOp::Gt, 8, 2),
            BodyInst::Select {
                cond: 9,
                then_val: 2,
                else_val: 8,
            },
        ],
        10,
        false,
    );
    assert!(body_can_fast_emit(&prog_dup));
    assert!(body_uses_param(&prog_dup, 3));
    assert!(!body_uses_param(&prog_dup, 6));
    let deduped = dedup_body_insts(&prog_dup);
    assert!(deduped.insts.len() < prog_dup.insts.len());
    assert_eq!(
        match_minmax_select(&deduped.insts, deduped.result_slot),
        Some((MinMaxKind::Min, deduped.insts.len() as u32 - 3, 2))
    );
    let reassoc = reassociate_left_critical_path(&prog_dup);
    let clif = compile_body_to_clif(&reassoc);
    assert!(clif.contains("smin"));

    let guard_prog = mk_prog(
        vec![
            BodyInst::Param(3),
            BodyInst::Un(BodyUnOp::Neg, 0),
            BodyInst::GuardFail {
                cond: 1,
                fail_on_true: true,
                atom_id: 1,
            },
        ],
        1,
        true,
    );
    assert!(!body_can_fast_emit(&guard_prog));
    let _ = dedup_body_insts(&guard_prog);
    let _ = reassociate_left_critical_path(&guard_prog);

    let ops_prog = mk_prog(
        vec![
            BodyInst::Param(0),
            BodyInst::Param(1),
            BodyInst::ConstInt(1),
            BodyInst::ConstInt(0),
            BodyInst::ConstBool(true),
            BodyInst::Un(BodyUnOp::Neg, 0),
            BodyInst::Un(BodyUnOp::Abs, 5),
            BodyInst::Un(BodyUnOp::Not, 6),
            BodyInst::Un(BodyUnOp::BitNot, 7),
            BodyInst::Bin(BodyBinOp::Add, 8, 2),
            BodyInst::Bin(BodyBinOp::Add, 9, 1),
            BodyInst::Bin(BodyBinOp::Sub, 10, 2),
            BodyInst::Bin(BodyBinOp::Sub, 11, 1),
            BodyInst::Bin(BodyBinOp::Mul, 12, 1),
            BodyInst::Bin(BodyBinOp::And, 13, 1),
            BodyInst::Bin(BodyBinOp::Or, 14, 1),
            BodyInst::Bin(BodyBinOp::Xor, 15, 1),
            BodyInst::Bin(BodyBinOp::BitAnd, 16, 1),
            BodyInst::Bin(BodyBinOp::BitOr, 17, 1),
            BodyInst::Bin(BodyBinOp::BitXor, 18, 1),
            BodyInst::Bin(BodyBinOp::Shl, 19, 2),
            BodyInst::Bin(BodyBinOp::Shr, 20, 2),
            BodyInst::Bin(BodyBinOp::Ne, 21, 1),
            BodyInst::Select {
                cond: 22,
                then_val: 2,
                else_val: 3,
            },
            BodyInst::Bin(BodyBinOp::Le, 23, 1),
            BodyInst::Select {
                cond: 24,
                then_val: 3,
                else_val: 2,
            },
            BodyInst::Bin(BodyBinOp::Ge, 25, 1),
            BodyInst::Select {
                cond: 26,
                then_val: 0,
                else_val: 1,
            },
            BodyInst::Bin(BodyBinOp::Gt, 27, 4),
            BodyInst::Select {
                cond: 28,
                then_val: 27,
                else_val: 4,
            },
            BodyInst::Select {
                cond: 4,
                then_val: 29,
                else_val: 0,
            },
            BodyInst::Bin(BodyBinOp::Eq, 30, 1),
        ],
        31,
        false,
    );
    let clif_ops = compile_body_to_clif(&ops_prog);
    assert!(clif_ops.contains("smax"));
    assert!(clif_ops.contains("iabs"));
}

#[test]
fn o33_family_ir_covers_none_u8_uses_c_and_guarded_loop() {
    let cfg = host_frontend_cfg();
    let c_body = mk_prog(
        vec![
            BodyInst::Param(2),
            BodyInst::Param(6),
            BodyInst::Bin(BodyBinOp::Add, 0, 1),
        ],
        2,
        false,
    );
    let div_body = mk_prog(
        vec![
            BodyInst::Param(2),
            BodyInst::ConstInt(2),
            BodyInst::Bin(BodyBinOp::Div, 0, 1),
        ],
        2,
        false,
    );
    for (a_kind, b_kind, body) in [
        (SeqElemKind::None, SeqElemKind::U8, Some(&c_body)),
        (SeqElemKind::U8, SeqElemKind::None, Some(&div_body)),
        (SeqElemKind::U8, SeqElemKind::U8, None),
    ] {
        let mut sig = Signature::new(CallConv::SystemV);
        for _ in 0..9 {
            sig.params.push(AbiParam::new(types::I64));
        }
        sig.returns.push(AbiParam::new(types::I64));
        let mut func = Function::with_name_signature(UserFuncName::user(0, 1), sig);
        let spec = WavefrontTileInputSpec {
            a_kind,
            b_kind,
            extra_count: 0,
        };
        build_wavefront_tile_2d_family_cb_ir(&mut func, cfg, body, spec);
        assert!(!func.display().to_string().is_empty());
    }
}

#[test]
fn o33_family_opt_remaining_cmp_reassoc_and_guard_branches() {
    let cmp_prog = mk_prog(
        vec![
            BodyInst::Param(0),
            BodyInst::Param(1),
            BodyInst::ConstInt(1),
            BodyInst::ConstInt(0),
            BodyInst::Bin(BodyBinOp::Lt, 0, 1),
            BodyInst::Select {
                cond: 4,
                then_val: 3,
                else_val: 2,
            },
            BodyInst::Bin(BodyBinOp::Gt, 0, 1),
            BodyInst::Select {
                cond: 6,
                then_val: 3,
                else_val: 2,
            },
            BodyInst::Bin(BodyBinOp::Ne, 0, 1),
            BodyInst::Select {
                cond: 8,
                then_val: 3,
                else_val: 2,
            },
            BodyInst::Bin(BodyBinOp::Ge, 0, 1),
            BodyInst::Select {
                cond: 10,
                then_val: 3,
                else_val: 2,
            },
            BodyInst::Bin(BodyBinOp::Add, 5, 7),
            BodyInst::Bin(BodyBinOp::Add, 9, 11),
            BodyInst::Bin(BodyBinOp::Add, 12, 13),
        ],
        14,
        false,
    );
    let _ = compile_body_to_clif(&cmp_prog);

    let mismatch_minmax = mk_prog(
        vec![
            BodyInst::Param(2),
            BodyInst::Param(3),
            BodyInst::Param(4),
            BodyInst::Bin(BodyBinOp::Gt, 0, 1),
            BodyInst::Select {
                cond: 3,
                then_val: 0,
                else_val: 1,
            },
            BodyInst::Bin(BodyBinOp::Lt, 4, 2),
            BodyInst::Select {
                cond: 5,
                then_val: 4,
                else_val: 2,
            },
        ],
        6,
        false,
    );
    let _ = reassociate_left_critical_path(&mismatch_minmax);

    let both_left = mk_prog(
        vec![
            BodyInst::Param(3),
            BodyInst::ConstInt(1),
            BodyInst::Bin(BodyBinOp::Add, 0, 1),
            BodyInst::Bin(BodyBinOp::Lt, 0, 2),
            BodyInst::Select {
                cond: 3,
                then_val: 0,
                else_val: 2,
            },
            BodyInst::Param(2),
            BodyInst::Bin(BodyBinOp::Lt, 4, 5),
            BodyInst::Select {
                cond: 6,
                then_val: 4,
                else_val: 5,
            },
        ],
        7,
        false,
    );
    let _ = reassociate_left_critical_path(&both_left);

    let guard_prog = mk_prog(
        vec![
            BodyInst::Param(0),
            BodyInst::GuardFail {
                cond: 0,
                fail_on_true: true,
                atom_id: 1,
            },
        ],
        1,
        true,
    );
    let _ = compile_body_to_clif(&guard_prog);
}
