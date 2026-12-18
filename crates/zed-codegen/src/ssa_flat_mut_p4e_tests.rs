//! Targeted Wave P4E unit & JIT coverage tests for `ssa_flat_mut_licm`,
//! `ssa_flat_mut_nested`, and `ssa_flat_mut_bce`.

use super::*;
use crate::jit::{JitConfig, JitModule};
use crate::{AtomTable, OptLevel};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_rt::RtContext;
use zed_span::SourceMap;
use zed_zir::{
    ConstVal, ElseArm, IdSpan, Node, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind,
    ValueDef, ValueOrigin, ZirModule,
};

const STACK_LIMIT: u32 = 1 << 16;

fn vdef(origin: ValueOrigin) -> ValueDef {
    ValueDef {
        origin,
        region: RegionId(0),
        name: None,
    }
}

fn compile_and_eval_int(tag: &str, src: &str, pe: bool) -> i64 {
    let mut sm = SourceMap::new();
    let fid = sm
        .add_file(format!("{tag}.zed"), src.to_owned())
        .expect("add file");
    let mut it = Interner::new();
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut it);
    assert!(
        p.errors.is_empty() && !r.has_errors() && !t.has_errors(),
        "{tag}: check failed: p={:?} r={} t={}",
        p.errors,
        r.has_errors(),
        t.has_errors()
    );
    let u = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &it).expect("elab");
    let cfg = JitConfig {
        opt_level: if pe { OptLevel::Speed } else { OptLevel::Fast },
        enable_proof_opts: pe,
        atoms: AtomTable::from_interner(&mut it),
    };
    let jit = JitModule::compile(&u.module, &u.rc_plan, cfg).expect("jit");
    let mut ctx = RtContext::new(STACK_LIMIT);
    let w = jit.call_entry_owned(&mut ctx).expect("run");
    let v = w.as_raw_word().as_int().expect("int");
    ctx.heap.release(w).expect("release");
    assert_eq!(ctx.heap.live_objects(), 0, "{tag}: leaked objects");
    v
}

#[test]
fn p4e_mut_nested_2d_base_affine_and_multi_range() {
    let src = r#"
mk_i64(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  out' = out.push(i + 1);
  out'
};
grid_update(g0: [int]) -> int = {
  out = loop r {
    initial .g = g0;
    while r < 4;
    base = r * 8;
    base2 = (3 - r) * 8;
    inner = loop c {
      initial .gi = g;
      while c < 8;
      v1 = gi[base + c] else #outOfBounds -> 0;
      v2 = gi[c + base2] else #outOfBounds -> 0;
      gi' = gi.set(base + c, v1 + v2 + c + 1) else #outOfBounds -> gi;
    };
    g' = inner.gi;
  };
  sum = loop k {
    initial .s = 0;
    while k < 32;
    s' = s + (out.g[k] else #outOfBounds -> 0);
  };
  sum.s
};
nested_swap_and_dup(a0: [int], b0: [int], n: int) -> int = {
  r1 = loop i {
    initial .a = a0; initial .b = b0;
    while i < 2;
    sw = loop j {
      initial .x = a; initial .y = b;
      while j < n;
      x' = y.set(j, (y[j] else #outOfBounds -> 0) + 1) else #outOfBounds -> y;
      y' = x;
    };
    dp = loop k {
      initial .p = sw.x; initial .q = sw.x;
      while k < 1;
      p' = p.set(k, (q[k] else #outOfBounds -> 0) + 2) else #outOfBounds -> p;
      q' = q;
    };
    a' = dp.p; b' = sw.y;
  };
  (r1.a[0] else #outOfBounds -> 0) + (r1.b[0] else #outOfBounds -> 0)
};
main() -> int = grid_update(mk_i64(32)) + nested_swap_and_dup(mk_i64(8), mk_i64(8), 4);
"#;
    let fast = compile_and_eval_int("p4e_2d_fast", src, false);
    let opt = compile_and_eval_int("p4e_2d_opt", src, true);
    assert_eq!(fast, opt);
    assert!(opt > 0);
}

#[test]
fn p4e_mut_decrementing_and_reversed_bounds_loops() {
    let src = r#"
run_all() -> int = {
  a0: [int] = [1, 2, 3, 4, 5, 6, 7, 8];
  r1 = loop {
    initial .a = a0; initial .i = 7;
    while i > 0;
    a' = a.set(i, (a[i] else #outOfBounds -> 0) + (a[i - 1] else #outOfBounds -> 0))
      else #outOfBounds -> a;
    i' = i - 1;
  };
  r2 = loop {
    initial .a = r1.a; initial .j = 7;
    while j >= 0;
    a' = a.set(j, (a[j] else #outOfBounds -> 0) + 1) else #outOfBounds -> a;
    j' = j - 1;
  };
  r3 = loop {
    initial .a = r2.a; initial .k = 7;
    while k != 0;
    a' = a.set(k, (a[k] else #outOfBounds -> 0) + 2) else #outOfBounds -> a;
    k' = k - 1;
  };
  r4 = loop {
    initial .a = r3.a; initial .m = 7;
    while 0 != m;
    a' = a.set(m, (a[m] else #outOfBounds -> 0) + 3) else #outOfBounds -> a;
    m' = m - 1;
  };
  r5 = loop {
    initial .a = r4.a; initial .p = 0;
    while 8 > p;
    a' = a.set(p, (a[p] else #outOfBounds -> 0) + 4) else #outOfBounds -> a;
    p' = p + 1;
  };
  r6 = loop {
    initial .a = r5.a; initial .q = 7;
    while 0 < q;
    a' = a.set(q, (a[q] else #outOfBounds -> 0) + 5) else #outOfBounds -> a;
    q' = q - 1;
  };
  r7 = loop {
    initial .a = r6.a; initial .t = 0;
    while t <= 6;
    a' = a.set(t, (a[t] else #outOfBounds -> 0) + 1) else #outOfBounds -> a;
    t' = t + 2;
  };
  (r7.a[0] else #outOfBounds -> 0)
    + (r7.a[3] else #outOfBounds -> 0)
    + (r7.a[7] else #outOfBounds -> 0)
};
main() -> int = run_all();
"#;
    let fast = compile_and_eval_int("p4e_dec_fast", src, false);
    let opt = compile_and_eval_int("p4e_dec_opt", src, true);
    assert_eq!(fast, opt);
    assert!(opt > 0);
}

#[test]
fn p4e_region_has_array_set_and_const_false_unit() {
    let mut zir = ZirModule::new();
    let c_false = zir.consts.push(ConstVal::Bool(false));
    let c_true = zir.consts.push(ConstVal::Bool(true));
    let n_cf = zir.nodes.push(Node {
        kind: NodeKind::Const(c_false),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let n_ct = zir.nodes.push(Node {
        kind: NodeKind::Const(c_true),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let v_false = zir.values.push(vdef(ValueOrigin::NodeOutput {
        node: n_cf,
        index: 0,
    }));
    let v_true = zir.values.push(vdef(ValueOrigin::NodeOutput {
        node: n_ct,
        index: 0,
    }));
    assert!(is_const_false_val(&zir, v_false));
    assert!(!is_const_false_val(&zir, v_true));

    let n_set = zir.nodes.push(Node {
        kind: NodeKind::Prim(PrimOp::ArraySet),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let r_set = zir.regions.push(Region {
        kind: RegionKind::ThetaBody,
        params: vec![],
        nodes: vec![n_set],
        results: vec![],
    });
    let r_empty = zir.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: vec![],
        nodes: vec![],
        results: vec![],
    });
    assert!(!region_has_array_set(&zir, r_empty));
    assert!(region_has_array_set(&zir, r_set));

    let n_theta = zir.nodes.push(Node {
        kind: NodeKind::Theta { body: r_set },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let r_with_theta = zir.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: vec![],
        nodes: vec![n_theta],
        results: vec![],
    });
    let arm_start = zir.else_arm_pool.len() as u32;
    zir.else_arm_pool.push(ElseArm {
        atom: SymId::from_index(1).expect("sym"),
        handler: r_empty,
    });
    let n_else = zir.nodes.push(Node {
        kind: NodeKind::ElseHandle {
            body: r_empty,
            arms: IdSpan::new(arm_start, 1),
            default_arm: Some(r_with_theta),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let r_with_else = zir.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: vec![],
        nodes: vec![n_else],
        results: vec![],
    });
    let br_start = zir.region_pool.len() as u32;
    zir.region_pool.push(r_with_else);
    let n_gamma = zir.nodes.push(Node {
        kind: NodeKind::Gamma {
            branches: IdSpan::new(br_start, 1),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let r_top = zir.regions.push(Region {
        kind: RegionKind::Function,
        params: vec![],
        nodes: vec![n_gamma],
        results: vec![],
    });
    assert!(region_has_array_set(&zir, r_top));
}

#[test]
fn p4e_scan_helpers_and_affine_base_offset_unit() {
    let mut zir = ZirModule::new();
    let p0 = zir.values.push(vdef(ValueOrigin::RegionParam {
        region: RegionId(0),
        index: 0,
    }));
    let p1 = zir.values.push(vdef(ValueOrigin::RegionParam {
        region: RegionId(0),
        index: 1,
    }));
    let base_v = zir.values.push(vdef(ValueOrigin::RegionParam {
        region: RegionId(0),
        index: 2,
    }));
    let lp_out = zir.values.push(vdef(ValueOrigin::NodeOutput {
        node: NodeId(0),
        index: 0,
    }));
    let n_lp = zir.nodes.push(Node {
        kind: NodeKind::LoadParam { index: 0 },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let _r0 = zir.regions.push(Region {
        kind: RegionKind::ThetaBody,
        params: vec![p0, p1, base_v],
        nodes: vec![n_lp],
        results: vec![],
    });
    assert_eq!(
        ssa_flat_mut_nested::affine_base_offset(&zir, lp_out, p0, |_| false),
        Some((None, 0))
    );
    let mut ps = FastHashSet::default();
    ps.insert(p0);
    let mut scan = MutScan::default();
    let reg = zir.regions.get(RegionId(0)).expect("r0");
    ssa_flat_mut_nested::scan_load_param(reg, 0, &[lp_out], &ps, &mut scan);
    assert_eq!(scan.aliases.get(&lp_out), Some(&p0));
    ssa_flat_mut_nested::disqualify_inputs(&[p0], true, &ps, &mut scan);
    assert!(scan.exit_escaped.contains(&p0));
    ssa_flat_mut_nested::scan_array_set(&[lp_out, p1], &[p1], true, &ps, &mut scan);
    assert!(scan.disqualified.contains(&p0));
    assert!(ssa_flat_mut_bce::detect_general_theta_ind(&zir, RegionId(999), &[]).is_none());
    let r_bad_cond = zir.regions.push(Region {
        kind: RegionKind::ThetaBody,
        params: vec![p0],
        nodes: vec![],
        results: vec![p0],
    });
    assert!(ssa_flat_mut_bce::detect_general_theta_ind(&zir, r_bad_cond, &[p0]).is_none());
}

#[test]
fn p4e_nested_theta_scan_and_reuse_direct() {
    use crate::abi_map::ConstBlobPool;
    use crate::proof_opts::analyze_module_opts;
    use crate::rt_symbols::declare_rt_symbols;
    use crate::ssa_ctrl::ssa_lower_par_bool::ParBoolLowerState;
    use crate::ssa_ctrl_branch::FuncValMap;
    use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
    use crate::ssa_lower_ext::LowerExtState;
    use crate::ssa_lower_fuel::ledger::FuelRcLedger;
    use crate::ssa_share::ShareLowerIndex;

    use crate::ssa_slp::ModuleSlpState;
    use cranelift_codegen::ir::{Function, InstBuilder, types};
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
    use cranelift_jit::{JITBuilder, JITModule};
    use cranelift_module::default_libcall_names;
    use zed_ds::DenseMap;
    use zed_hash::FastHashMap;
    use zed_rt::ObjTag;
    use zed_zir::ModuleRcPlan;

    let mut zir = ZirModule::new();
    let p0 = zir.values.push(vdef(ValueOrigin::RegionParam {
        region: RegionId(0),
        index: 0,
    }));
    let p1 = zir.values.push(vdef(ValueOrigin::RegionParam {
        region: RegionId(0),
        index: 1,
    }));
    let r_inner = zir.regions.push(Region {
        kind: RegionKind::ThetaBody,
        params: vec![p0, p1],
        nodes: vec![],
        results: vec![p1, p0, p0],
    });
    let rc = ModuleRcPlan::default();
    let isa = crate::host_isa(OptLevel::Speed).expect("isa");
    let mut clif = JITModule::new(JITBuilder::with_isa(isa, default_libcall_names()));
    let opt = analyze_module_opts(&zir, &rc, true);
    let rt = declare_rt_symbols(&mut clif).expect("rt");
    let share = ShareLowerIndex::build(&zir, None, false).expect("share");
    let mut mctx = LowerModuleCtx {
        zir: &zir,
        rc: &rc,
        opt: &opt,
        share,
        clif: &mut clif,
        rt,
        atoms: AtomTable::default(),
        atoms_ptr: 0,
        atoms_data: None,
        funcs: DenseMap::new(),
        rest_funcs: FastHashMap::default(),
        lambdas: FastHashMap::default(),
        blobs: ConstBlobPool::default(),
        names: None,
        record_debug: false,
        span_table: Vec::new(),
        debug_funcs: Vec::new(),
        val_uses: crate::proof_opts::count_value_uses(&zir),
        clif_dump: None,
        inspect_capture: None,
        tail_calls_lowered: 0,
        loop_gen_thetas_lowered: 0,
        linalg_kernels_lowered: 0,
        val_map_scratch: FuncValMap::with_len(zir.values.len()),
        ext: LowerExtState::default(),
        par_bool: ParBoolLowerState::default(),
        slp: ModuleSlpState::new(&zir, true, None),
        wavefront_2d_families: FastHashMap::default(),
        ct_rc_scopes: crate::ssa_flat_mut::CtRcScopeIndex::default(),
    };
    let mut func = Function::new();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let entry = builder.create_block();
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let ctx_val = builder.ins().iconst(types::I64, 0);
    let cp = builder.ins().iconst(types::I64, 16);
    let mut fl = FuncLowerCtx {
        mctx: &mut mctx,
        builder,
        ctx_val,
        val_map: FuncValMap::with_len(zir.values.len()),
        tail_loop: None,
        restitute_mask: None,
        rc_ledger: FuelRcLedger::default(),
    };
    let mut ps = FastHashSet::default();
    ps.insert(p0);
    let mut scan = MutScan::default();
    ssa_flat_mut_nested::scan_mut_flat_nested_theta(
        &fl,
        RegionId(999),
        &[p0],
        &[p0],
        false,
        &ps,
        &mut scan,
    );
    assert!(scan.disqualified.contains(&p0));
    let mut scan2 = MutScan::default();
    ssa_flat_mut_nested::scan_mut_flat_nested_theta(
        &fl,
        r_inner,
        &[p0, p0],
        &[p0, p1],
        false,
        &ps,
        &mut scan2,
    );
    assert!(scan2.disqualified.contains(&p0));
    let mh = HoistedMutFlat {
        pre_ptr: cp,
        obj_tag: cp,
        len: cp,
        known_tag: Some(ObjTag::FlatI64),
        invariant_ok: None,
    };
    fl.mctx.ext.hoisted_mut_flat_vecs.insert(p0, mh);
    assert!(ssa_flat_mut_nested::try_reuse_outer_mut_flat(&mut fl, None, cp, None).is_none());
    assert!(
        ssa_flat_mut_nested::try_reuse_outer_mut_flat(&mut fl, Some(p0), cp, Some(ObjTag::FlatF64))
            .is_none()
    );
}
