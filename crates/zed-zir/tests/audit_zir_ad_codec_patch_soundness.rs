//! Pre-v0.0.1 soundness & adversarial audit tests for `zed-zir` Slice B:
//! 1. Forward & Reverse AD (`ad_jvp`, `ad_vjp`, `ad_splice`): kinks (`Abs`,
//!    `Min`, `Max`), `Pow` (const int/float & general `a^b`, fail-closed
//!    runtime `Int` exponent), fan-out accumulation, `Theta` + Revolve
//!    checkpointing, RC balance, and fail-closed purity/port rejections.
//! 2. Binary & Text ZIR Codecs (`codec_bin*`, `codec_text*`): round-trip
//!    determinism, prefix-truncation sweeps, OOM-DoS length-prefix refusals,
//!    invalid UTF-8, deep type nesting > 2048, trailing bytes, unknown tags.
//! 3. Live-Patch (`patch_*`): structural validation fail-closed checks, codec
//!    adversarial fuzzing, and `eval_patch_plan` vs `eval_lowered_patch_zir`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, BINARY_FLAGS_FULL, BINARY_MAGIC, BINARY_VERSION, ConstVal, EdgeFact, FuncId,
    JvpConfig, JvpKinkPolicy, JvpMathCatalog, JvpMathOp, ModuleBuilder, PATCH_CODEC_MAGIC,
    PATCH_CODEC_VERSION, ParamSpec, PatchDomainPrune, PatchEditSpec, PatchEvalAtoms,
    PatchEvalInput, PatchEvalVal, PatchKeyPresence, PatchOpKind, PatchPlan, PatchTargetKind,
    PatchUpdateOp, PortOp, PrimOp, Purity, RegionKind, SplicePlan, VjpConfig, VjpTapePolicy,
    ZirModule, ZirType, alpha_hash_module, decode_binary, decode_patch_plan, decode_text,
    encode_binary, encode_patch_plan, encode_text, eval_lowered_patch_zir, eval_patch_plan,
    eval_splice_plan, gradient_function, jvp_module, lower_patch_plan_to_zir,
    lower_splice_plan_to_zir, plan_module_rc, validate_module, validate_patch_plan,
    verify_rc_balance, vjp_module,
};

type AuditRes = Result<(), Box<dyn Error>>;

fn verify_sound(module: &ZirModule) -> AuditRes {
    validate_module(module)?;
    let rc_plan = plan_module_rc(module)?;
    verify_rc_balance(module, &rc_plan)?;
    Ok(())
}

fn build_math_catalog(
    interner: &mut Interner,
    mb: &mut ModuleBuilder,
) -> Result<(JvpMathCatalog, [FuncId; 9]), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut cat = JvpMathCatalog::new();
    let ops = [
        JvpMathOp::Sin,
        JvpMathOp::Cos,
        JvpMathOp::Tan,
        JvpMathOp::Exp,
        JvpMathOp::Log,
        JvpMathOp::Sqrt,
        JvpMathOp::Fma,
        JvpMathOp::Min,
        JvpMathOp::Max,
    ];
    let mut fids = [FuncId(0); 9];
    for (i, op) in ops.into_iter().enumerate() {
        let sym = interner.intern(op.canonical_name());
        let specs: Vec<ParamSpec> = (0..op.arity())
            .map(|_| ParamSpec::typed(None, ZirType::F64))
            .collect();
        let (fid, body, params) = mb.begin_function(sym, &specs, false, sp)?;
        mb.set_region_results(body, &[params[0]])?;
        cat.register(op, fid);
        fids[i] = fid;
    }
    Ok((cat, fids))
}

fn map_plan(edits: Vec<PatchEditSpec>, interner: &Interner) -> PatchPlan {
    let prune = PatchDomainPrune {
        may_emit_exists: true,
        may_emit_missing: true,
        may_emit_oob: false,
    };
    PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        prune,
        edits,
        None,
        Span::synthetic(),
        interner,
    )
}

#[test]
fn ad_kinks_pow_fanout_and_revolve_soundness() -> AuditRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let sp = Span::synthetic();
    let ff = EdgeFact::typed(ZirType::F64);
    let mut mb = ModuleBuilder::new();
    let (cat, fids) = build_math_catalog(&mut interner, &mut mb)?;
    let fname = interner.intern("kink_pow_fanout");
    let ps = [
        ParamSpec::typed(None, ZirType::F64),
        ParamSpec::typed(None, ZirType::F64),
    ];
    let (fid, b, p) = mb.begin_function(fname, &ps, true, sp)?;
    let (_, c0) = mb.emit_const(b, ConstVal::F64(CanonF64::new(0.0)), ff.clone(), sp)?;
    let (_, c2) = mb.emit_const(
        b,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c25) = mb.emit_const(b, ConstVal::F64(CanonF64::new(2.5)), ff.clone(), sp)?;
    let (_, abs_x) = mb.emit_prim(b, PrimOp::Abs, &[p[0]], ff.clone(), sp)?;
    let (_, min_v) = mb.emit_apply(
        b,
        ApplyTarget::Direct(fids[7]),
        &[abs_x, p[1]],
        std::slice::from_ref(&ff),
        sp,
    )?;
    let (_, max_v) = mb.emit_apply(
        b,
        ApplyTarget::Direct(fids[8]),
        &[min_v[0], c0],
        std::slice::from_ref(&ff),
        sp,
    )?;
    let (_, pow_i) = mb.emit_prim(b, PrimOp::Pow, &[p[0], c2], ff.clone(), sp)?;
    let (_, pow_f) = mb.emit_prim(b, PrimOp::Pow, &[max_v[0], c25], ff.clone(), sp)?;
    let (_, pow_g) = mb.emit_prim(b, PrimOp::Pow, &[p[0], p[1]], ff.clone(), sp)?;
    let (_, exp_x) = mb.emit_apply(
        b,
        ApplyTarget::Direct(fids[3]),
        &[p[0]],
        std::slice::from_ref(&ff),
        sp,
    )?;
    let (_, log_x) = mb.emit_apply(
        b,
        ApplyTarget::Direct(fids[4]),
        &[exp_x[0]],
        std::slice::from_ref(&ff),
        sp,
    )?;
    let (_, s1) = mb.emit_prim(b, PrimOp::Add, &[pow_i, pow_f], ff.clone(), sp)?;
    let (_, s2) = mb.emit_prim(b, PrimOp::Add, &[s1, pow_g], ff.clone(), sp)?;
    let (_, out) = mb.emit_prim(b, PrimOp::Add, &[s2, log_x[0]], ff, sp)?;
    mb.set_region_results(b, &[out])?;
    mb.set_entry(fid);
    let module = mb.finish();
    verify_sound(&module)?;

    for policy in [
        JvpKinkPolicy::NotDifferentiableAtom(nd),
        JvpKinkPolicy::ZeroSubgradient,
    ] {
        let jcfg = JvpConfig::strict_ieee(nd)
            .with_kink_policy(policy)
            .with_math(cat.clone());
        verify_sound(&jvp_module(&module, &jcfg)?.module)?;

        let vcfg = VjpConfig::strict_ieee(nd)
            .with_kink_policy(policy)
            .with_math(cat.clone())
            .with_tape_policy(VjpTapePolicy::Checkpointed {
                max_slots: 4,
                step_hint: Some(16),
            });
        let vres = vjp_module(&module, &vcfg)?;
        verify_sound(&vres.module)?;
        assert!(vres.stats.fanout_accumulations >= 2);
    }

    let gcfg = VjpConfig::reals(nd)
        .with_kink_policy(JvpKinkPolicy::ZeroSubgradient)
        .with_math(cat);
    verify_sound(&gradient_function(&module, fid, &gcfg)?.module)?;
    Ok(())
}

#[test]
fn ad_theta_revolve_and_fail_closed_rejections() -> AuditRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let sp = Span::synthetic();
    let ff = EdgeFact::typed(ZirType::F64);
    let inf = EdgeFact::typed(ZirType::Int);
    let ps = [
        ParamSpec::typed(None, ZirType::F64),
        ParamSpec::typed(None, ZirType::Int),
    ];

    // 1. Theta loop under LinearTape and Checkpointed (Revolve) policies.
    let mut mb = ModuleBuilder::new();
    let fname = interner.intern("theta_loop");
    let (fid, b, p) = mb.begin_function(fname, &ps, true, sp)?;
    let (_, one_i) = mb.emit_const(b, ConstVal::Int(Int::from(1)), inf.clone(), sp)?;
    let (_, zero_i) = mb.emit_const(b, ConstVal::Int(Int::from(0)), inf.clone(), sp)?;
    let (tb, tp) = mb.create_region(RegionKind::ThetaBody, &ps)?;
    let (_, nx) = mb.emit_prim(tb, PrimOp::Mul, &[tp[0], tp[0]], ff.clone(), sp)?;
    let (_, nn) = mb.emit_prim(tb, PrimOp::Sub, &[tp[1], one_i], inf.clone(), sp)?;
    let (_, cond) = mb.emit_prim(
        tb,
        PrimOp::Gt,
        &[nn, zero_i],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(tb, &[cond, nx, nn])?;
    let (_, tres) = mb.emit_theta(b, tb, &[p[0], p[1]], &[ff.clone(), inf], sp)?;
    mb.set_region_results(b, &[tres[0]])?;
    mb.set_entry(fid);
    let theta_mod = mb.finish();
    verify_sound(&theta_mod)?;

    for policy in [
        VjpTapePolicy::LinearTape,
        VjpTapePolicy::Checkpointed {
            max_slots: 3,
            step_hint: Some(12),
        },
        VjpTapePolicy::Checkpointed {
            max_slots: 3,
            step_hint: None,
        },
    ] {
        let cfg = VjpConfig::strict_ieee(nd).with_tape_policy(policy);
        verify_sound(&vjp_module(&theta_mod, &cfg)?.module)?;
    }

    // 2. Runtime Int exponent in Pow must fail closed in both JVP and VJP.
    let mut mb_pow = ModuleBuilder::new();
    let pow_sym = interner.intern("pow_runtime_int");
    let (pfid, pb, pp) = mb_pow.begin_function(pow_sym, &ps, true, sp)?;
    let (_, pw) = mb_pow.emit_prim(pb, PrimOp::Pow, &[pp[0], pp[1]], ff, sp)?;
    mb_pow.set_region_results(pb, &[pw])?;
    mb_pow.set_entry(pfid);
    let pow_mod = mb_pow.finish();
    assert!(jvp_module(&pow_mod, &JvpConfig::strict_ieee(nd)).is_err());
    assert!(vjp_module(&pow_mod, &VjpConfig::strict_ieee(nd)).is_err());

    // 3. PortCall must fail closed in both JVP and VJP.
    let mut mb_port = ModuleBuilder::new();
    let port_sym = interner.intern("io_port");
    let state_ty = ZirType::State(port_sym);
    let io_fn = interner.intern("impure_io");
    let (ifid, ib, ip) =
        mb_port.begin_function(io_fn, &[ParamSpec::typed(None, state_ty.clone())], true, sp)?;
    let (_, pouts) = mb_port.emit_port_call(
        ib,
        port_sym,
        PortOp::Sync,
        &[ip[0]],
        &[EdgeFact::typed(state_ty).with_purity(Purity::Impure)],
        sp,
    )?;
    mb_port.set_region_results(ib, &[pouts[0]])?;
    mb_port.set_entry(ifid);
    let port_mod = mb_port.finish();
    assert!(jvp_module(&port_mod, &JvpConfig::strict_ieee(nd)).is_err());
    assert!(vjp_module(&port_mod, &VjpConfig::strict_ieee(nd)).is_err());
    Ok(())
}

#[test]
fn codec_binary_and_text_roundtrip_and_adversarial_inputs() -> AuditRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let fname = interner.intern("codec_rich");
    let rec_ty = ZirType::Record(vec![
        (interner.intern("a"), ZirType::Int),
        (interner.intern("b"), ZirType::F64),
    ]);
    let ps = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, rec_ty),
    ];
    let (fid, b, p) = mb.begin_function(fname, &ps, true, sp)?;
    let inf = EdgeFact::typed(ZirType::Int);
    let (_, k1) = mb.emit_const(b, ConstVal::Int(Int::from(7)), inf.clone(), sp)?;
    let (_, sum) = mb.emit_prim(b, PrimOp::Add, &[p[0], k1], inf, sp)?;
    mb.set_region_results(b, &[sum])?;
    mb.set_entry(fid);
    let module = mb.finish();
    validate_module(&module)?;

    // Exact round-trip determinism in binary & text codecs.
    let bin = encode_binary(&module, &interner)?;
    let mut dec_i = Interner::new();
    let dec_bin = decode_binary(&bin, &mut dec_i)?;
    assert_eq!(
        alpha_hash_module(&module, &interner)?,
        alpha_hash_module(&dec_bin, &dec_i)?
    );
    assert_eq!(bin, encode_binary(&dec_bin, &dec_i)?);

    let txt = encode_text(&module, &interner)?;
    let mut txt_i = Interner::new();
    let dec_txt = decode_text(&txt, &mut txt_i)?;
    assert_eq!(
        alpha_hash_module(&module, &interner)?,
        alpha_hash_module(&dec_txt, &txt_i)?
    );

    // Prefix truncation sweep + trailing byte + OOM-DoS + invalid UTF-8.
    for cut in 0..bin.len() {
        let mut ti = Interner::new();
        assert!(decode_binary(&bin[..cut], &mut ti).is_err());
    }
    let mut trailing = bin;
    trailing.push(0xFF);
    let mut tmp_i = Interner::new();
    assert!(decode_binary(&trailing, &mut tmp_i).is_err());

    let mut dos = Vec::new();
    dos.extend_from_slice(&BINARY_MAGIC);
    dos.extend_from_slice(&BINARY_VERSION.to_le_bytes());
    dos.extend_from_slice(&BINARY_FLAGS_FULL.to_le_bytes());
    dos.extend_from_slice(&u32::MAX.to_le_bytes());
    assert!(decode_binary(&dos, &mut tmp_i).is_err());

    let mut bad_utf8 = Vec::new();
    bad_utf8.extend_from_slice(&BINARY_MAGIC);
    bad_utf8.extend_from_slice(&BINARY_VERSION.to_le_bytes());
    bad_utf8.extend_from_slice(&0u16.to_le_bytes());
    bad_utf8.extend_from_slice(&1u32.to_le_bytes());
    bad_utf8.extend_from_slice(&2u32.to_le_bytes());
    bad_utf8.extend_from_slice(&[0xFF, 0xFE]);
    assert!(decode_binary(&bad_utf8, &mut tmp_i).is_err());

    // Deeply nested text type (> MAX_TYPE_DEPTH = 2048) & unknown tag fail closed.
    let mut deep_txt = String::from("(zir-module (version 1) (funcs (func \"f\" (params (p0 ");
    for _ in 0..2100 {
        deep_txt.push_str("(array ");
    }
    deep_txt.push_str("int");
    for _ in 0..2100 {
        deep_txt.push(')');
    }
    deep_txt.push_str(")))))");
    assert!(decode_text(&deep_txt, &mut tmp_i).is_err());
    assert!(decode_text("(zir-module (unknown-tag 123))", &mut tmp_i).is_err());
    Ok(())
}

#[test]
fn patch_validate_codec_and_interp_parity_soundness() -> AuditRes {
    let interner = Interner::new();
    let atoms = PatchEvalAtoms::canonical();
    let dyn_p = PatchKeyPresence::Dynamic;

    // 1. Duplicate/unsorted keys must fail closed in validate_patch_plan.
    let dup = map_plan(
        vec![
            PatchEditSpec::set(0, 10, 0, 1, dyn_p),
            PatchEditSpec::set(1, 10, 0, 2, dyn_p),
        ],
        &interner,
    );
    assert!(validate_patch_plan(&dup).is_err());

    // 2. Valid sorted Map patch covering set, insert, delete, update (AddConst/MulConst).
    let plan = map_plan(
        vec![
            PatchEditSpec::set(0, 10, 0, 100, dyn_p),
            PatchEditSpec::insert(1, 20, 0, 200, dyn_p),
            PatchEditSpec::delete(2, 30, 0, dyn_p),
            PatchEditSpec::update(3, 40, 0, PatchUpdateOp::AddConst(5), dyn_p),
            PatchEditSpec::update(4, 50, 0, PatchUpdateOp::AddConst(-50), dyn_p),
            PatchEditSpec::update(5, 60, 0, PatchUpdateOp::MulConst(2), dyn_p),
        ],
        &interner,
    );
    validate_patch_plan(&plan)?;

    let encoded = encode_patch_plan(&plan, &interner);
    let mut dec_i = Interner::new();
    assert_eq!(plan.digest, decode_patch_plan(&encoded, &mut dec_i)?.digest);
    for cut in 0..encoded.len() {
        let mut ti = Interner::new();
        assert!(decode_patch_plan(&encoded[..cut], &mut ti).is_err());
    }
    let mut bad_tail = encoded;
    bad_tail.push(0x01);
    assert!(decode_patch_plan(&bad_tail, &mut dec_i).is_err());
    let mut bad_hdr = Vec::new();
    bad_hdr.extend_from_slice(&PATCH_CODEC_MAGIC);
    bad_hdr.extend_from_slice(&(PATCH_CODEC_VERSION + 99).to_le_bytes());
    assert!(decode_patch_plan(&bad_hdr, &mut dec_i).is_err());

    // Reference evaluator vs lowered RVSDG interpreter parity.
    let base: BTreeMap<i64, PatchEvalVal> = [
        (10, PatchEvalVal::Int(1)),
        (30, PatchEvalVal::Int(3)),
        (40, PatchEvalVal::Int(4)),
        (50, PatchEvalVal::Int(100)),
        (60, PatchEvalVal::Int(7)),
    ]
    .into_iter()
    .collect();
    let input = PatchEvalInput::Map(base);
    let ref_res = eval_patch_plan(&plan, &input, atoms)?;
    let mut m = ZirModule::new();
    let mut li = Interner::new();
    let lowered = lower_patch_plan_to_zir(&mut m, &plan, &mut li)?;
    verify_sound(&m)?;
    assert_eq!(
        ref_res,
        eval_lowered_patch_zir(&m, &lowered, &input, atoms)?
    );

    // 3. SplicePlan parity on Seq.
    let gp = PatchKeyPresence::GuaranteedPresent;
    let splice = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(3),
        PatchDomainPrune::pruned_all(),
        vec![
            PatchEditSpec::set(0, 0, 0, 42, gp),
            PatchEditSpec::insert(1, 1, 1, 99, gp),
        ],
        None,
        Span::synthetic(),
        &interner,
    );
    let seq_in = PatchEvalInput::RankArray(vec![
        PatchEvalVal::Int(1),
        PatchEvalVal::Int(2),
        PatchEvalVal::Int(3),
    ]);
    let s_ref = eval_splice_plan(&splice, &seq_in, atoms)?;
    let mut sm = ZirModule::new();
    let mut si = Interner::new();
    let s_low = lower_splice_plan_to_zir(&mut sm, &splice, &mut si)?;
    verify_sound(&sm)?;
    assert_eq!(s_ref, eval_lowered_patch_zir(&sm, &s_low, &seq_in, atoms)?);

    // 4. Overflowing AddConst on i64::MAX preserves ref == interp parity without panic.
    let ov_plan = map_plan(
        vec![PatchEditSpec::update(
            0,
            1,
            0,
            PatchUpdateOp::AddConst(1),
            dyn_p,
        )],
        &interner,
    );
    let ov_in = PatchEvalInput::Map([(1, PatchEvalVal::Int(i64::MAX))].into_iter().collect());
    let ov_ref = eval_patch_plan(&ov_plan, &ov_in, atoms);
    let mut om = ZirModule::new();
    let mut oi = Interner::new();
    let o_low = lower_patch_plan_to_zir(&mut om, &ov_plan, &mut oi)?;
    let ov_int = eval_lowered_patch_zir(&om, &o_low, &ov_in, atoms);
    assert_eq!(ov_ref.is_ok(), ov_int.is_ok());
    if let (Ok(r), Ok(i)) = (ov_ref, ov_int) {
        assert_eq!(r, i);
    }
    Ok(())
}
