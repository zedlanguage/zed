//! Error-propagation and pure-prefix predicate unit tests for `ssa_flat_else`.

use cranelift_module::default_libcall_names;
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, NodeId, ParamSpec,
    PrimOp, RegionKind, ZirType, plan_module_rc,
};

use crate::proof_opts::analyze_module_opts;
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_flat_else::{AnalysisCtx, is_pure_unboxed_prefix_node};
use crate::ssa_lower::lower_module;
use crate::ssa_share::ShareLowerIndex;
use crate::{AtomTable, OptLevel, host_isa};

#[test]
fn pure_prefix_covers_float_add_cmp_div_and_error_propagation()
-> Result<(), Box<dyn std::error::Error>> {
    let sp = Span::synthetic();
    let (f64_f, i_f, b_f) = (
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let ps_def = [ParamSpec::new(f64_f.clone()), ParamSpec::new(i_f.clone())];
    let (fid, r, ps) = b.begin_function(it.intern("prefix_mix"), &ps_def, true, sp)?;
    b.set_entry(fid);
    let (n_fadd, fsum) = b.emit_prim(r, PrimOp::Add, &[ps[0], ps[0]], f64_f, sp)?;
    let (n_lt, cmp) = b.emit_prim(r, PrimOp::Lt, &[fsum, ps[0]], b_f, sp)?;
    let (n_div, q) = b.emit_prim(r, PrimOp::Div, &[ps[1], ps[1]], i_f, sp)?;
    let (_, tup) = b.emit_prim(
        r,
        PrimOp::TupleMake,
        &[fsum, cmp, q],
        EdgeFact::default(),
        sp,
    )?;
    b.set_region_results(r, &[tup])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let opt = analyze_module_opts(&m, &rc, true);
    let share = ShareLowerIndex::build(&m, None, false)?;
    let ctx = AnalysisCtx {
        zir: &m,
        rc: &rc,
        opt: &opt,
        share: &share,
    };
    assert!(!is_pure_unboxed_prefix_node(ctx, NodeId(9999)));
    assert!(is_pure_unboxed_prefix_node(ctx, n_fadd));
    assert!(is_pure_unboxed_prefix_node(ctx, n_lt));
    assert!(!is_pure_unboxed_prefix_node(ctx, n_div));
    let atoms = AtomTable::from_interner(&mut it);
    let i64_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(100)),
    ));
    let f64_t = EdgeFact::typed(ZirType::F64);
    for case in 0..3u8 {
        let mut mb = ModuleBuilder::new();
        let bytes_f = EdgeFact::typed(ZirType::Bytes);
        let bf = EdgeFact::typed(ZirType::Bool);
        let (f, r0, ps0) = mb.begin_function(
            it.intern("err_prop"),
            &[
                ParamSpec::new(bytes_f),
                ParamSpec::new(bf),
                ParamSpec::new(i64_f.clone()),
                ParamSpec::new(f64_t.clone()),
            ],
            true,
            sp,
        )?;
        mb.set_entry(f);
        let (bad_nid, out_v) = if case == 0 {
            let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
            let (bn, bad) =
                mb.emit_prim(eb, PrimOp::BitAnd, &[ps0[2], ps0[2]], i64_f.clone(), sp)?;
            let (_, g) = mb.emit_prim(eb, PrimOp::BytesGet, &[ps0[0], bad], i64_f.clone(), sp)?;
            mb.set_region_results(eb, &[g])?;
            let oob = it.intern("outOfBounds");
            let ap = [ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))];
            let (eh, _) = mb.create_region(RegionKind::ElseHandler, &ap)?;
            let (_, z) = mb.emit_const(eh, ConstVal::Int(Int::from(0)), i64_f.clone(), sp)?;
            mb.set_region_results(eh, &[z])?;
            let e = mb
                .emit_else_handle(
                    r0,
                    eb,
                    &[ElseArm {
                        atom: oob,
                        handler: eh,
                    }],
                    None,
                    &[],
                    std::slice::from_ref(&i64_f),
                    sp,
                )?
                .1[0];
            (bn, e)
        } else {
            let (bf_r, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
            let (bt_r, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
            let (n1, vf) = if case == 1 {
                mb.emit_prim(bf_r, PrimOp::Add, &[ps0[3], ps0[3]], f64_t.clone(), sp)?
            } else {
                mb.emit_const(bf_r, ConstVal::F64(CanonF64::new(1.0)), f64_t.clone(), sp)?
            };
            let (n2, vt) = if case == 2 {
                mb.emit_prim(bt_r, PrimOp::Add, &[ps0[3], ps0[3]], f64_t.clone(), sp)?
            } else {
                mb.emit_const(bt_r, ConstVal::F64(CanonF64::new(2.0)), f64_t.clone(), sp)?
            };
            mb.set_region_results(bf_r, &[vf])?;
            mb.set_region_results(bt_r, &[vt])?;
            let g = mb
                .emit_gamma(
                    r0,
                    ps0[1],
                    &[],
                    &[bf_r, bt_r],
                    std::slice::from_ref(&f64_t),
                    sp,
                )?
                .1[0];
            (if case == 1 { n1 } else { n2 }, g)
        };
        mb.set_region_results(r0, &[out_v])?;
        let mut zm = mb.finish();
        let zrc = plan_module_rc(&zm)?;
        let zopt = analyze_module_opts(&zm, &zrc, true);
        if let Some(n) = zm.nodes.get_mut(bad_nid) {
            n.inputs.len = 0;
        }
        let isa = host_isa(OptLevel::Speed)?;
        let ob = ObjectBuilder::new(isa, "flat_else_err", default_libcall_names())?;
        let mut obj = ObjectModule::new(ob);
        let rt = declare_rt_symbols(&mut obj)?;
        assert!(lower_module(&zm, &zrc, &zopt, &mut obj, rt, atoms, 0).is_err());
    }
    Ok(())
}

#[test]
fn const_shift_and_prefix_needs_guard_cover_all_ops() -> Result<(), Box<dyn std::error::Error>> {
    use cranelift_codegen::ir::{InstBuilder, types};
    use cranelift_frontend::FunctionBuilder;

    use crate::abi_map::{SsaVal, ValRepr};
    use crate::proof_opts::{ConstScalar, NodeOptInfo};
    use crate::ssa_flat_else::ssa_flat_else_prefix::{
        const_shift_0_63, prefix_needs_guard, prefix_node_is_nonheap_on_fast_path,
        rc_ops_only_nonheap_drops, unbox_int_guarded,
    };

    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let sp = Span::synthetic();
    let unk = EdgeFact::default();
    let (_, r0, ps) =
        mb.begin_function(it.intern("f"), &[ParamSpec::new(unk.clone())], true, sp)?;
    let p0 = ps[0];
    let (n_c8, v_c8) = mb.emit_const(r0, ConstVal::Int(Int::from(8)), unk.clone(), sp)?;
    let (n_add, v_add) = mb.emit_prim(r0, PrimOp::Add, &[p0, v_c8], unk.clone(), sp)?;
    let (n_sub, v_sub) = mb.emit_prim(r0, PrimOp::Sub, &[p0, v_c8], unk.clone(), sp)?;
    let (n_mul, v_mul) = mb.emit_prim(r0, PrimOp::Mul, &[p0, v_c8], unk.clone(), sp)?;
    let (n_neg, v_neg) = mb.emit_prim(r0, PrimOp::Neg, &[p0], unk.clone(), sp)?;
    let (n_bnot, v_bnot) = mb.emit_prim(r0, PrimOp::BitNot, &[p0], unk.clone(), sp)?;
    let (n_shr_dyn, v_shr) = mb.emit_prim(r0, PrimOp::Shr, &[p0, p0], unk.clone(), sp)?;
    let (n_shl_const, v_shl) = mb.emit_prim(r0, PrimOp::Shl, &[p0, v_c8], unk.clone(), sp)?;
    let (n_and, v_and) = mb.emit_prim(r0, PrimOp::BitAnd, &[p0, v_c8], unk.clone(), sp)?;
    let f_sym = it.intern("x");
    let (n_rec, v_rec) = mb.emit_prim(r0, PrimOp::RecordGet(f_sym), &[p0], unk.clone(), sp)?;
    let (n_tup, v_tup) = mb.emit_prim(r0, PrimOp::TupleGet(0), &[p0], unk.clone(), sp)?;
    mb.set_region_results(r0, &[v_and])?;
    let zir = mb.finish();

    let mut opt = analyze_module_opts(&zir, &zed_zir::ModuleRcPlan::default(), false);
    assert_eq!(const_shift_0_63(&zir, &opt, p0), None);
    assert_eq!(const_shift_0_63(&zir, &opt, v_c8), Some(8));
    opt.node_opts.insert(
        n_c8,
        NodeOptInfo {
            const_fold: Some(ConstScalar::Int(12)),
            ..NodeOptInfo::default()
        },
    );
    assert_eq!(const_shift_0_63(&zir, &opt, v_c8), Some(12));
    opt.node_opts.insert(
        n_c8,
        NodeOptInfo {
            const_fold: Some(ConstScalar::Int(64)),
            ..NodeOptInfo::default()
        },
    );
    assert_eq!(const_shift_0_63(&zir, &opt, v_c8), None);

    let mut opt2 = analyze_module_opts(&zir, &zed_zir::ModuleRcPlan::default(), false);
    for v in [
        p0, v_c8, v_add, v_sub, v_mul, v_neg, v_bnot, v_shr, v_shl, v_and, v_rec, v_tup,
    ] {
        opt2.val_reprs.insert(v, ValRepr::UnboxedI64);
    }
    for n in [
        n_add,
        n_sub,
        n_mul,
        n_neg,
        n_shr_dyn,
        n_shl_const,
        n_rec,
        n_tup,
    ] {
        assert!(prefix_needs_guard(&zir, &opt2, &[n]));
    }
    assert!(!prefix_needs_guard(&zir, &opt2, &[n_and]));
    assert!(!prefix_needs_guard(&zir, &opt2, &[n_bnot]));
    assert!(rc_ops_only_nonheap_drops(&[zed_zir::RcOp::Drop(p0)], &[p0]));
    assert!(!rc_ops_only_nonheap_drops(&[zed_zir::RcOp::Dup(p0)], &[p0]));
    for n in [n_add, n_mul, n_neg, n_bnot, n_rec, n_tup] {
        assert!(prefix_node_is_nonheap_on_fast_path(&zir, &opt2, n));
    }
    assert!(prefix_node_is_nonheap_on_fast_path(&zir, &opt, n_c8));

    let mut func = cranelift_codegen::ir::Function::new();
    let mut fb_ctx = cranelift_frontend::FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let entry = b.create_block();
    let slow = b.create_block();
    b.switch_to_block(entry);
    b.seal_block(entry);
    let c1 = b.ins().iconst(types::I64, 1);
    let c2 = b.ins().iconst(types::I64, 2);
    assert!(unbox_int_guarded(&mut b, SsaVal::I64(c1), slow).is_some());
    assert!(unbox_int_guarded(&mut b, SsaVal::Word(c1, c2), slow).is_some());
    assert!(unbox_int_guarded(&mut b, SsaVal::Unit, slow).is_none());
    b.ins().jump(slow, &[]);
    b.switch_to_block(slow);
    b.seal_block(slow);
    b.ins().return_(&[]);
    Ok(())
}

#[test]
fn guarded_field_and_arith_fused_else_jit_fast_and_slow() -> Result<(), Box<dyn std::error::Error>>
{
    use crate::{JitConfig, JitModule};

    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_arr = it.intern("arr");
    let f_idx = it.intern("idx");
    let oob = it.intern("outOfBounds");
    let unk = EdgeFact::default();
    let i_f = EdgeFact::typed(ZirType::Int);

    // Build: (rec, tup) -> { let a = rec.arr; let i = (~(-tup.0) * 1) + rec.idx; a[i] }
    // else #outOfBounds -> -1
    let mut mb = ModuleBuilder::new();
    let (fid, r0, ps) = mb.begin_function(
        it.intern("guarded_chain"),
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let (_, v_arr) = mb.emit_prim(eb, PrimOp::RecordGet(f_arr), &[ps[0]], unk.clone(), sp)?;
    let (_, v_idx) = mb.emit_prim(eb, PrimOp::RecordGet(f_idx), &[ps[0]], unk.clone(), sp)?;
    let (_, v_t0) = mb.emit_prim(eb, PrimOp::TupleGet(0), &[ps[1]], unk.clone(), sp)?;
    let (_, v_neg) = mb.emit_prim(eb, PrimOp::Neg, &[v_t0], unk.clone(), sp)?;
    let (_, v_bnot) = mb.emit_prim(eb, PrimOp::BitNot, &[v_neg], unk.clone(), sp)?;
    let (_, v_one) = mb.emit_const(eb, ConstVal::Int(Int::from(1)), unk.clone(), sp)?;
    let (_, v_mul) = mb.emit_prim(eb, PrimOp::Mul, &[v_bnot, v_one], unk.clone(), sp)?;
    let (_, v_sum) = mb.emit_prim(eb, PrimOp::Add, &[v_mul, v_idx], unk.clone(), sp)?;
    let (_, v_got) = mb.emit_prim(eb, PrimOp::ArrayGet, &[v_arr, v_sum], i_f.clone(), sp)?;
    mb.set_region_results(eb, &[v_got])?;
    let ap = [ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))];
    let (eh, _) = mb.create_region(RegionKind::ElseHandler, &ap)?;
    let (_, v_fb) = mb.emit_const(eh, ConstVal::Int(Int::from(-1)), i_f.clone(), sp)?;
    mb.set_region_results(eh, &[v_fb])?;
    let (_, e_outs) = mb.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        None,
        &[],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    mb.set_region_results(r0, &[e_outs[0]])?;
    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    let atoms = AtomTable::from_interner(&mut it);
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let _jit = JitModule::compile(&m, &rc, cfg)?;
    Ok(())
}

#[test]
fn guarded_prefix_shifts_bitwise_scalars_and_tuple_fallback()
-> Result<(), Box<dyn std::error::Error>> {
    use cranelift_codegen::ir::{InstBuilder, types};
    use cranelift_frontend::FunctionBuilder;

    use crate::abi_map::{SsaVal, ValRepr};
    use crate::ssa_flat_else::ssa_flat_else_prefix::ssa_flat_else_field::preserve_unboxed_scalar;
    use crate::{JitConfig, JitModule};

    {
        let mut func = cranelift_codegen::ir::Function::new();
        let mut fb_ctx = cranelift_frontend::FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
        let entry = b.create_block();
        b.switch_to_block(entry);
        b.seal_block(entry);
        let (ci, cf, cb) = (
            b.ins().iconst(types::I64, 7),
            b.ins().f64const(1.5),
            b.ins().iconst(types::I8, 1),
        );
        for sv in [SsaVal::I64(ci), SsaVal::F64(cf), SsaVal::Bool(cb)] {
            assert!(!matches!(
                preserve_unboxed_scalar(&mut b, sv, ValRepr::BoxedWord, true),
                SsaVal::Word(_, _)
            ));
        }
        assert!(matches!(
            preserve_unboxed_scalar(&mut b, SsaVal::I64(ci), ValRepr::BoxedWord, false),
            SsaVal::Word(_, _)
        ));
        b.ins().return_(&[]);
    }

    let sp = Span::synthetic();
    let mut it = Interner::new();
    let (f_i, f_f, f_b) = (it.intern("fi"), it.intern("ff"), it.intern("fb"));
    let oob = it.intern("outOfBounds");
    let unk = EdgeFact::default();
    let i_any = EdgeFact::typed(ZirType::Int);
    let i_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(i64::MIN), Int::from(i64::MAX)),
    ));
    let f_t = EdgeFact::typed(ZirType::F64);
    let b_t = EdgeFact::typed(ZirType::Bool);

    // Every input used once in eb => zero RC pre/post ops => FusedElse fires for all ops.
    let mut mb = ModuleBuilder::new();
    let i_sm = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(-16), Int::from(16)),
    ));
    let p_specs = [
        ParamSpec::new(unk.clone()),
        ParamSpec::new(unk.clone()),
        ParamSpec::new(i_f.clone()),
        ParamSpec::new(i_f.clone()),
        ParamSpec::new(i_sm.clone()),
    ];
    let (fid, r0, ps) =
        mb.begin_function(it.intern("guarded_bitwise_scalars"), &p_specs, true, sp)?;
    mb.set_entry(fid);
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let (_, v_ri) = mb.emit_prim(eb, PrimOp::RecordGet(f_i), &[ps[1]], i_f.clone(), sp)?;
    let (_, v_rf) = mb.emit_prim(eb, PrimOp::RecordGet(f_f), &[ps[1]], f_t.clone(), sp)?;
    let (_, v_rb) = mb.emit_prim(eb, PrimOp::RecordGet(f_b), &[ps[1]], b_t, sp)?;
    let (_, v_c1a) = mb.emit_const(eb, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, v_c1b) = mb.emit_const(eb, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, v_c1c) = mb.emit_const(eb, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, v_c2a) = mb.emit_const(eb, ConstVal::Int(Int::from(2)), i_f.clone(), sp)?;
    let (_, v_c2b) = mb.emit_const(eb, ConstVal::Int(Int::from(2)), i_f.clone(), sp)?;
    let (_, v_cf) = mb.emit_const(eb, ConstVal::F64(CanonF64::new(2.5)), unk.clone(), sp)?;
    let (_, _vf) = mb.emit_prim(eb, PrimOp::Add, &[v_rf, v_cf], f_t, sp)?;
    let (_, v_vc) = mb.emit_prim(eb, PrimOp::Add, &[v_c1a, v_c2b], unk, sp)?;
    let _ = v_rb;
    let (_, v_shrc) = mb.emit_prim(eb, PrimOp::Shr, &[v_ri, v_c1a], i_f.clone(), sp)?;
    let (_, v_en) = mb.emit_prim(eb, PrimOp::Neg, &[ps[4]], i_sm.clone(), sp)?;
    let (_, v_ea) = mb.emit_prim(eb, PrimOp::Add, &[v_en, ps[4]], i_sm.clone(), sp)?;
    let (_, v_es) = mb.emit_prim(eb, PrimOp::Sub, &[v_ea, ps[4]], i_sm.clone(), sp)?;
    let (_, v_em) = mb.emit_prim(eb, PrimOp::Mul, &[v_es, ps[4]], i_sm, sp)?;
    let (_, v_shrd) = mb.emit_prim(eb, PrimOp::Shr, &[v_em, ps[2]], i_any.clone(), sp)?;
    let (_, v_shlc) = mb.emit_prim(eb, PrimOp::Shl, &[ps[4], v_c1b], i_f.clone(), sp)?;
    let (_, v_shlc) = mb.emit_prim(eb, PrimOp::BitXor, &[v_shlc, v_shrc], i_f.clone(), sp)?;
    let (_, v_shlc) = mb.emit_prim(eb, PrimOp::BitXor, &[v_shlc, v_shrd], i_f.clone(), sp)?;
    let (_, v_shld) = mb.emit_prim(eb, PrimOp::Shl, &[v_shlc, ps[3]], i_any, sp)?;
    let (_, v_ba) = mb.emit_prim(eb, PrimOp::BitAnd, &[v_shld, v_c2a], i_f.clone(), sp)?;
    let (_, v_bo) = mb.emit_prim(eb, PrimOp::BitOr, &[v_ba, v_c1c], i_f.clone(), sp)?;
    let (_, v_bx) = mb.emit_prim(eb, PrimOp::BitXor, &[v_bo, v_vc], i_f.clone(), sp)?;
    let (_, v_got) = mb.emit_prim(eb, PrimOp::ArrayGet, &[ps[0], v_bx], i_f.clone(), sp)?;
    mb.set_region_results(eb, &[v_got])?;
    let ap = [ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))];
    let (eh, _) = mb.create_region(RegionKind::ElseHandler, &ap)?;
    let (_, v_fb) = mb.emit_const(eh, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    mb.set_region_results(eh, &[v_fb])?;
    let arm = [ElseArm {
        atom: oob,
        handler: eh,
    }];
    let (_, e_outs) = mb.emit_else_handle(r0, eb, &arm, None, &[], &[i_f], sp)?;
    mb.set_region_results(r0, &[e_outs[0]])?;
    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    let atoms = AtomTable::from_interner(&mut it);
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let _jit = JitModule::compile(&m, &rc, cfg)?;
    Ok(())
}

#[test]
fn pre_chain_fused_set_input_i64_and_f64_chains() -> Result<(), Box<dyn std::error::Error>> {
    use crate::{JitConfig, JitModule};
    let (sp, mut it, unk) = (Span::synthetic(), Interner::new(), EdgeFact::default());
    let oob = it.intern("outOfBounds");
    let i_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(i64::MIN), Int::from(i64::MAX)),
    ));
    let (f_t, mut mb) = (EdgeFact::typed(ZirType::F64), ModuleBuilder::new());
    let arr_i = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let arr_u = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let ps_spec = [
        ParamSpec::new(arr_i.clone()),
        ParamSpec::new(arr_f.clone()),
        ParamSpec::new(i_f.clone()),
        ParamSpec::new(arr_u.clone()),
    ];
    let (fid, r0, ps) = mb.begin_function(it.intern("chained_fused_sets"), &ps_spec, true, sp)?;
    mb.set_entry(fid);
    let ap = [ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))];
    let mut finals = Vec::new();
    for (mut cur, arr_ty, kind_id) in [
        (ps[0], arr_i, 0u8),
        (ps[1], arr_f, 1u8),
        (ps[3], arr_u, 2u8),
    ] {
        for _ in 0..2 {
            let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
            let (_, vd) = mb.emit_const(eb, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
            let (_, vi) = mb.emit_prim(eb, PrimOp::Add, &[ps[2], vd], i_f.clone(), sp)?;
            let v_set = match kind_id {
                0 => {
                    mb.emit_const(eb, ConstVal::Int(Int::from(7)), i_f.clone(), sp)?
                        .1
                }
                1 => {
                    mb.emit_const(eb, ConstVal::F64(CanonF64::new(1.5)), f_t.clone(), sp)?
                        .1
                }
                _ => mb.emit_const(eb, ConstVal::Bool(true), unk.clone(), sp)?.1,
            };
            let vs_ty = EdgeFact::typed(ZirType::Union(vec![
                arr_ty.ty.clone(),
                ZirType::Atom(Some(oob)),
            ]));
            let (_, vs) = mb.emit_prim(eb, PrimOp::ArraySet, &[cur, vi, v_set], vs_ty, sp)?;
            mb.set_region_results(eb, &[vs])?;
            let (eh, _) = mb.create_region(RegionKind::ElseHandler, &ap)?;
            let (_, v0) = mb.emit_const(eh, ConstVal::Int(Int::from(0)), unk.clone(), sp)?;
            mb.set_region_results(eh, &[v0])?;
            let arm = [ElseArm {
                atom: oob,
                handler: eh,
            }];
            let (_, outs) =
                mb.emit_else_handle(r0, eb, &arm, None, &[], std::slice::from_ref(&arr_ty), sp)?;
            cur = outs[0];
        }
        finals.push(cur);
    }
    let (_, l0) = mb.emit_prim(r0, PrimOp::ArrayLen, &[finals[0]], i_f.clone(), sp)?;
    let (_, l1) = mb.emit_prim(r0, PrimOp::ArrayLen, &[finals[1]], i_f.clone(), sp)?;
    let (_, sum) = mb.emit_prim(r0, PrimOp::Add, &[l0, l1], i_f, sp)?;
    mb.set_region_results(r0, &[sum])?;
    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    let atoms = AtomTable::from_interner(&mut it);
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let _jit = JitModule::compile(&m, &rc, cfg)?;
    Ok(())
}
