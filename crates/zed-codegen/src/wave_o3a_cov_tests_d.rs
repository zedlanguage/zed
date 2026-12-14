//! Targeted unit coverage tests for `ssa_niche_pair` and `ssa_type_test` (`Wave O3-A`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Function, InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionId, RegionKind, TYPE_TEST_SPEC_MAGIC, TypeTestCarrier, TypeTestNode,
    TypeTestSpec, ValueId, ZirError, ZirType, plan_module_rc,
};

use crate::abi_map::{AtomTable, ValRepr};
use crate::match_gen::dump_module_clif;
use crate::obj_emit::{AotConfig, emit_module_object};
use crate::ssa_niche_pair::emit_niched_is_node;
use crate::{JitConfig, JitModule, OptLevel, analyze_module_opts};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn tree_ty(leaf: SymId) -> ZirType {
    ZirType::Union(vec![
        ZirType::Atom(Some(leaf)),
        ZirType::Tuple(vec![ZirType::Unknown, ZirType::Unknown]),
    ])
}

fn add_tail_self_rec(
    b: &mut ModuleBuilder,
    name: SymId,
    ty: &ZirType,
    base_const: ConstVal,
    base_ty: ZirType,
) -> Result<FuncId, ZirError> {
    let sp = Span::synthetic();
    let ps3 = [
        ParamSpec::typed(None, ty.clone()),
        ParamSpec::typed(None, ty.clone()),
        ParamSpec::typed(None, ZirType::Bool),
    ];
    let (fid, root, p) = b.begin_function(name, &ps3, true, sp)?;
    let ps2 = [
        ParamSpec::typed(None, ty.clone()),
        ParamSpec::typed(None, ty.clone()),
    ];
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &ps2)?;
    let (_, bc) = b.emit_const(b0, base_const, EdgeFact::typed(base_ty), sp)?;
    b.set_region_results(b0, &[bc])?;
    let (b1, b1p) = b.create_region(RegionKind::GammaBranch, &ps2)?;
    let (_, cf) = b.emit_const(
        b1,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let out_f = [EdgeFact::typed(ty.clone())];
    let (_, tc) = b.emit_apply(
        b1,
        ApplyTarget::Direct(fid),
        &[b1p[0], b1p[0], cf],
        &out_f,
        sp,
    )?;
    b.set_region_results(b1, &[tc[0]])?;
    let (_, out) = b.emit_gamma(root, p[2], &[p[0], p[1]], &[b0, b1], &out_f, sp)?;
    b.set_region_results(root, &[out[0]])?;
    Ok(fid)
}

fn add_reuse_and_get_fns(
    b: &mut ModuleBuilder,
    names: &mut Interner,
    leaf: SymId,
    ty: &ZirType,
) -> Result<(SymId, SymId), ZirError> {
    let sp = Span::synthetic();
    let reuse_name = names.intern("reuse_tree");
    let rps = [
        ParamSpec::typed(None, ty.clone()),
        ParamSpec::typed(None, ZirType::Bool),
    ];
    let (rf, rr, rp) = b.begin_function(reuse_name, &rps, true, sp)?;
    b.set_entry(rf);
    let lf = EdgeFact::typed(ZirType::Atom(Some(leaf)));
    let tf = EdgeFact::typed(ty.clone());
    let (_, al0) = b.emit_const(rr, ConstVal::Atom(leaf), lf.clone(), sp)?;
    let (_, t1) = b.emit_prim(rr, PrimOp::TupleMake, &[rp[0], al0], tf.clone(), sp)?;
    let ps1 = [ParamSpec::typed(None, ty.clone())];
    let (r0, r0p) = b.create_region(RegionKind::GammaBranch, &ps1)?;
    b.set_region_results(r0, &[r0p[0]])?;
    let (r1, _) = b.create_region(RegionKind::GammaBranch, &ps1)?;
    let (_, al1) = b.emit_const(r1, ConstVal::Atom(leaf), lf, sp)?;
    let (_, mk) = b.emit_prim(r1, PrimOp::TupleMake, &[al1, al1], tf.clone(), sp)?;
    b.set_region_results(r1, &[mk])?;
    let (_, ro) = b.emit_gamma(rr, rp[1], &[t1], &[r0, r1], std::slice::from_ref(&tf), sp)?;
    b.set_region_results(rr, &[ro[0]])?;

    let get_name = names.intern("get_tree");
    let (_, gr, gp) = b.begin_function(get_name, &ps1, true, sp)?;
    let (_, gl) = b.emit_prim(gr, PrimOp::TupleGet(0), &[gp[0]], tf.clone(), sp)?;
    let (_, g_r) = b.emit_prim(gr, PrimOp::TupleGet(1), &[gp[0]], tf.clone(), sp)?;
    let (_, sw) = b.emit_prim(gr, PrimOp::TupleMake, &[g_r, gl], tf, sp)?;
    b.set_region_results(gr, &[sw])?;
    Ok((reuse_name, get_name))
}

fn add_non_tail_niche_rec(
    b: &mut ModuleBuilder,
    name: SymId,
    leaf: SymId,
    ty: &ZirType,
) -> Result<FuncId, ZirError> {
    let sp = Span::synthetic();
    let tf = EdgeFact::typed(ty.clone());
    let lf = EdgeFact::typed(ZirType::Atom(Some(leaf)));
    let ps = [
        ParamSpec::typed(None, ty.clone()),
        ParamSpec::typed(None, ZirType::Bool),
    ];
    let (fid, root, p) = b.begin_function(name, &ps, true, sp)?;
    let ps1 = [ParamSpec::typed(None, ty.clone())];
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &ps1)?;
    let (_, a0) = b.emit_const(b0, ConstVal::Atom(leaf), lf.clone(), sp)?;
    b.set_region_results(b0, &[a0])?;
    let (b1, b1p) = b.create_region(RegionKind::GammaBranch, &ps1)?;
    let (_, cf) = b.emit_const(
        b1,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, sub) = b.emit_apply(
        b1,
        ApplyTarget::Direct(fid),
        &[b1p[0], cf],
        std::slice::from_ref(&tf),
        sp,
    )?;
    let (_, a1) = b.emit_const(b1, ConstVal::Atom(leaf), lf, sp)?;
    let (_, mk) = b.emit_prim(b1, PrimOp::TupleMake, &[sub[0], a1], tf.clone(), sp)?;
    b.set_region_results(b1, &[mk])?;
    let (_, out) = b.emit_gamma(root, p[1], &[p[0]], &[b0, b1], &[tf], sp)?;
    b.set_region_results(root, &[out[0]])?;
    Ok(fid)
}

#[test]
fn ssa_niche_pair_covers_get_reuse_tail_rc_stack_guard_aot_and_is_node() -> TestRes {
    let mut clif_fn = Function::new();
    let mut fctx = FunctionBuilderContext::new();
    let mut bdr = FunctionBuilder::new(&mut clif_fn, &mut fctx);
    let blk = bdr.create_block();
    bdr.switch_to_block(blk);
    bdr.seal_block(blk);
    let raw = bdr.ins().iconst(types::I64, 16);
    let _ = emit_niched_is_node(&mut bdr, raw);
    bdr.ins().return_(&[]);
    bdr.finalize(crate::host_isa(OptLevel::Fast).unwrap().frontend_config());

    let mut names = Interner::new();
    let leaf = names.intern("leaf");
    let ty = tree_ty(leaf);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (reuse_name, get_name) = add_reuse_and_get_fns(&mut b, &mut names, leaf, &ty)?;
    let _ = add_tail_self_rec(
        &mut b,
        names.intern("tail_niche"),
        &ty,
        ConstVal::Atom(leaf),
        ZirType::Atom(Some(leaf)),
    )?;
    let _ = add_tail_self_rec(
        &mut b,
        names.intern("tail_word"),
        &ZirType::Unknown,
        ConstVal::Int(Int::from(0)),
        ZirType::Unknown,
    )?;
    let _ = add_non_tail_niche_rec(&mut b, names.intern("rec_niche"), leaf, &ty)?;
    let (_, zr, _) = b.begin_function(names.intern("zero_ret"), &[], true, sp)?;
    b.set_region_results(zr, &[])?;
    let zir = b.finish();

    let atoms = AtomTable::from_interner(&mut names);
    let rc = plan_module_rc(&zir)?;
    assert!(rc.rc_stats().reuses > 0);
    let opt = analyze_module_opts(&zir, &rc, true);
    assert!(
        opt.val_reprs
            .iter()
            .any(|(_, r)| matches!(r, ValRepr::NichedPtr(_)))
    );
    let clif = dump_module_clif(&zir, &rc, atoms, OptLevel::Speed, true)?;
    assert!(clif.contains("function ") && clif.contains("call "));
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        emit_dwarf: false,
        emit_main: false,
        ..AotConfig::default()
    };
    let obj = emit_module_object(&zir, &rc, None, Some(&names), &aot_cfg)?;
    assert!(!obj.bytes.is_empty());

    let jit_cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&zir, &rc, jit_cfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let a_leaf = OwnedWord::atom(leaf.0);
    let inner = ctx.heap.alloc_tuple_owned(&[&a_leaf, &a_leaf])?;
    let outer = ctx.heap.alloc_tuple_owned(&[&a_leaf, &inner])?;
    let b_false = OwnedWord::bool(false);
    let out_get = jit.call_by_name_owned(get_name, &mut ctx, &[&outer])?;
    let out_reuse = jit.call_by_name_owned(reuse_name, &mut ctx, &[&outer, &b_false])?;
    for w in [out_get, out_reuse, outer, inner] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn emit_tt(
    b: &mut ModuleBuilder,
    r: RegionId,
    bytes: Vec<u8>,
    scrut: ValueId,
) -> Result<ValueId, ZirError> {
    let sp = Span::synthetic();
    let (_, desc) = b.emit_const(
        r,
        ConstVal::Bytes(bytes),
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    Ok(b.emit_prim(
        r,
        PrimOp::RangeContains,
        &[desc, scrut],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?
    .1)
}

fn build_type_test_checks(
    p: &[ValueId],
    c_unit: ValueId,
    c_atom: ValueId,
) -> Vec<(Vec<u8>, ValueId)> {
    use TypeTestCarrier as C;
    let mut bad = TYPE_TEST_SPEC_MAGIC.to_vec();
    bad.push(0xFF);
    let not_spec = TypeTestSpec {
        negated: false,
        root: 1,
        nodes: vec![TypeTestNode::Carrier(C::Int), TypeTestNode::Not(0)],
    };
    let enc = |c, neg| TypeTestSpec::carrier(c, neg).encode();
    vec![
        (enc(C::Unit, false), c_unit),
        (enc(C::Bool, true), c_unit),
        (enc(C::Bool, false), p[1]),
        (enc(C::Int, false), p[1]),
        (enc(C::Int, false), p[2]),
        (enc(C::Bool, false), p[2]),
        (enc(C::Float, false), p[3]),
        (enc(C::Int, false), p[3]),
        (enc(C::AnyAtom, false), c_atom),
        (enc(C::Int, false), c_atom),
        (enc(C::Unit, false), p[0]),
        (enc(C::Unit, true), p[0]),
        (enc(C::Bool, false), p[0]),
        (enc(C::Float, false), p[0]),
        (enc(C::Any, false), p[0]),
        (enc(C::Never, false), p[0]),
        (enc(C::Int, false), p[0]),
        (not_spec.encode(), p[0]),
        (bad, p[0]),
    ]
}

#[test]
fn ssa_type_test_covers_all_carriers_ssa_vals_negated_and_fallback() -> TestRes {
    let mut names = Interner::new();
    let leaf = names.intern("leaf");
    let main_sym = names.intern("tt_main");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let i64_fact = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(0i64), Int::from(100i64))),
            ..DomainSummary::default()
        }),
        ..EdgeFact::default()
    };
    let ps = [
        ParamSpec::typed(None, ZirType::Unknown),
        ParamSpec::typed(None, ZirType::Bool),
        ParamSpec::new(i64_fact),
        ParamSpec::typed(None, ZirType::F64),
    ];
    let (fid, r, p) = b.begin_function(main_sym, &ps, true, sp)?;
    b.set_entry(fid);
    let (_, c_unit) = b.emit_const(r, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, c_atom) = b.emit_const(
        r,
        ConstVal::Atom(leaf),
        EdgeFact::typed(ZirType::Atom(Some(leaf))),
        sp,
    )?;
    let checks = build_type_test_checks(&p, c_unit, c_atom);
    let mut acc = emit_tt(&mut b, r, checks[0].0.clone(), checks[0].1)?;
    for (bytes, scrut) in &checks[1..] {
        let v = emit_tt(&mut b, r, bytes.clone(), *scrut)?;
        acc = b
            .emit_prim(
                r,
                PrimOp::Xor,
                &[acc, v],
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?
            .1;
    }
    b.set_region_results(r, &[acc])?;

    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&zir, &rc, cfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let a = [
        OwnedWord::int(42),
        OwnedWord::bool(true),
        OwnedWord::int(7),
        OwnedWord::f64(1.5),
    ];
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[&a[0], &a[1], &a[2], &a[3]])?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
