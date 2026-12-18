//! Targeted Wave P4E unit & JIT coverage tests for `ssa_flat_header_licm`,
//! `ssa_flat_header_licm_ext`, and `ssa_flat_licm`.

use super::*;
use crate::jit::{JitConfig, JitModule};
use crate::ssa_flat_licm::{
    FlatLicmCache, HoistedFlatArray, collect_theta_invariant_flat_gets, zir_type_to_flat_tag,
};
use crate::{AtomTable, OptLevel, ValRepr};
use zed_intern::Interner;
use zed_rt::{ObjTag, RtContext};
use zed_span::SourceMap;
use zed_zir::{
    EdgeFact, IdSpan, ModuleRcPlan, Node, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind,
    ValueDef, ValueId, ValueOrigin, ZirModule, ZirType,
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
fn p4e_header_licm_inv_len_mut_len_str_and_nested_loops() {
    let src = r#"
mk_arr(n: int, scale: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < 16;
  out' = out.push((i + 1) * scale);
  out'
};
run(a0: [int], b: [int]) -> int = {
  r1 = loop i {
    initial .a = a0;
    initial .acc = 0;
    while i < 16;
    la = a.len();
    lb = b.len();
    va = a[i] else #outOfBounds -> 0;
    vb = b[i] else #outOfBounds -> 0;
    a' = a.set(i, va + vb + la + lb) else #outOfBounds -> a;
    acc' = acc + va + la + lb;
  };
  r2 = loop outer {
    initial .tot = r1.acc;
    while outer < 2;
    inner = loop j {
      initial .s0 = tot;
      while j < 16;
      add = if j < b.len() { b[j] else #outOfBounds -> 0 } else { 0 };
      s0' = s0 + add;
    };
    tot' = inner.s0;
  };
  r2.tot
};
main() -> int = run(mk_arr(16, 1), mk_arr(16, 10));
"#;
    let fast = compile_and_eval_int("p4e_hdr_fast", src, false);
    let opt = compile_and_eval_int("p4e_hdr_opt", src, true);
    assert_eq!(fast, opt);
    assert!(opt > 0);
}

#[test]
fn p4e_header_licm_else_handle_and_str_byte_at() {
    let src = r#"
safe_read(a: [int], n: int) -> int = {
  r = loop i {
    initial .sum = 0;
    while i < 16;
    v = a[i] else #outOfBounds -> 0;
    sum' = sum + v + a.len();
  };
  r.sum
};
main() -> int = safe_read([3, 5, 7, 11], 4);
"#;
    let fast = compile_and_eval_int("p4e_else_fast", src, false);
    let opt = compile_and_eval_int("p4e_else_opt", src, true);
    assert_eq!(fast, opt);
}

#[test]
fn p4e_is_gamma_invariant_carried_edge_cases() {
    let mut zir = ZirModule::new();
    let p0 = zir.values.push(vdef(ValueOrigin::RegionParam {
        region: RegionId(0),
        index: 0,
    }));
    assert!(!is_gamma_invariant_carried(&zir, p0, ValueId(999)));
    let p1 = zir.values.push(vdef(ValueOrigin::RegionParam {
        region: RegionId(0),
        index: 1,
    }));
    assert!(!is_gamma_invariant_carried(&zir, p0, p1));
    let v_bad_node = zir.values.push(vdef(ValueOrigin::NodeOutput {
        node: NodeId(999),
        index: 0,
    }));
    assert!(!is_gamma_invariant_carried(&zir, p0, v_bad_node));
    let n_non_gamma = zir.nodes.push(Node {
        kind: NodeKind::Prim(PrimOp::Add),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let v_non_gamma = zir.values.push(vdef(ValueOrigin::NodeOutput {
        node: n_non_gamma,
        index: 0,
    }));
    assert!(!is_gamma_invariant_carried(&zir, p0, v_non_gamma));
    let n_bad_span = zir.nodes.push(Node {
        kind: NodeKind::Gamma {
            branches: IdSpan::new(999, 2),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let v_bad_span = zir.values.push(vdef(ValueOrigin::NodeOutput {
        node: n_bad_span,
        index: 0,
    }));
    assert!(!is_gamma_invariant_carried(&zir, p0, v_bad_span));
    let n_empty_br = zir.nodes.push(Node {
        kind: NodeKind::Gamma {
            branches: IdSpan::EMPTY,
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let v_empty_br = zir.values.push(vdef(ValueOrigin::NodeOutput {
        node: n_empty_br,
        index: 0,
    }));
    assert!(!is_gamma_invariant_carried(&zir, p0, v_empty_br));
    let br_start = zir.region_pool.len() as u32;
    zir.region_pool.push(RegionId(888));
    let n_missing_reg = zir.nodes.push(Node {
        kind: NodeKind::Gamma {
            branches: IdSpan::new(br_start, 1),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let v_missing_reg = zir.values.push(vdef(ValueOrigin::NodeOutput {
        node: n_missing_reg,
        index: 0,
    }));
    assert!(!is_gamma_invariant_carried(&zir, p0, v_missing_reg));
    let empty_reg = zir.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: vec![],
        nodes: vec![],
        results: vec![],
    });
    let br_start2 = zir.region_pool.len() as u32;
    zir.region_pool.push(empty_reg);
    let n_no_res = zir.nodes.push(Node {
        kind: NodeKind::Gamma {
            branches: IdSpan::new(br_start2, 1),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let v_no_res = zir.values.push(vdef(ValueOrigin::NodeOutput {
        node: n_no_res,
        index: 0,
    }));
    assert!(!is_gamma_invariant_carried(&zir, p0, v_no_res));
}

#[test]
fn p4e_scan_collect_and_union_tag_edge_cases() {
    let mut zir = ZirModule::new();
    assert_eq!(
        zir_type_to_flat_tag(&ZirType::Union(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Array(Box::new(ZirType::Int)),
        ])),
        Some(ObjTag::FlatI64)
    );
    assert_eq!(
        zir_type_to_flat_tag(&ZirType::Union(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Array(Box::new(ZirType::F64)),
        ])),
        None
    );
    let p_arr = zir.values.push(vdef(ValueOrigin::RegionParam {
        region: RegionId(0),
        index: 0,
    }));
    let p_str = zir.values.push(vdef(ValueOrigin::RegionParam {
        region: RegionId(0),
        index: 1,
    }));
    let init_arr = zir.values.push(vdef(ValueOrigin::RegionParam {
        region: RegionId(0),
        index: 2,
    }));
    let lp_out = zir.values.push(vdef(ValueOrigin::NodeOutput {
        node: NodeId(0),
        index: 0,
    }));
    let get1_out = zir.values.push(vdef(ValueOrigin::NodeOutput {
        node: NodeId(1),
        index: 0,
    }));
    let get2_out = zir.values.push(vdef(ValueOrigin::NodeOutput {
        node: NodeId(2),
        index: 0,
    }));
    let idx_v = zir.values.push(vdef(ValueOrigin::RegionParam {
        region: RegionId(0),
        index: 3,
    }));
    zir.edge_facts.resize(zir.values.len(), EdgeFact::default());
    zir.edge_facts[init_arr.0 as usize] = EdgeFact {
        ty: ZirType::Union(vec![ZirType::Array(Box::new(ZirType::Int)), ZirType::Int]),
        ..EdgeFact::default()
    };
    let lp_os = zir.value_pool.len() as u32;
    zir.value_pool.push(lp_out);
    let n_lp = zir.nodes.push(Node {
        kind: NodeKind::LoadParam { index: 0 },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::new(lp_os, 1),
        region: RegionId(0),
    });
    let g1_is = zir.value_pool.len() as u32;
    zir.value_pool.extend_from_slice(&[lp_out, idx_v]);
    let g1_os = zir.value_pool.len() as u32;
    zir.value_pool.push(get1_out);
    let n_g1 = zir.nodes.push(Node {
        kind: NodeKind::Prim(PrimOp::ArrayGet),
        inputs: IdSpan::new(g1_is, 2),
        outputs: IdSpan::new(g1_os, 1),
        region: RegionId(0),
    });
    let g2_is = zir.value_pool.len() as u32;
    zir.value_pool.extend_from_slice(&[p_arr, idx_v]);
    let g2_os = zir.value_pool.len() as u32;
    zir.value_pool.push(get2_out);
    let n_g2 = zir.nodes.push(Node {
        kind: NodeKind::Prim(PrimOp::ArrayGet),
        inputs: IdSpan::new(g2_is, 2),
        outputs: IdSpan::new(g2_os, 1),
        region: RegionId(0),
    });
    let sb_is = zir.value_pool.len() as u32;
    zir.value_pool.extend_from_slice(&[p_str, idx_v]);
    let n_sb = zir.nodes.push(Node {
        kind: NodeKind::Prim(PrimOp::StrByteAt),
        inputs: IdSpan::new(sb_is, 2),
        outputs: IdSpan::EMPTY,
        region: RegionId(0),
    });
    let body = zir.regions.push(Region {
        kind: RegionKind::ThetaBody,
        params: vec![p_arr, p_str],
        nodes: vec![NodeId(999), n_lp, n_g1, n_g2, n_sb],
        results: vec![idx_v, p_arr, p_str],
    });
    let scan = scan_theta_body_array_uses(&zir, body);
    assert!(scan.read_strs.contains(&p_str));
    assert_eq!(scan.aliases.get(&lp_out), Some(&p_arr));
    let (cands, _) =
        collect_theta_hoist_candidates_with_scan(&zir, body, &[p_arr, p_str], &[init_arr, p_str]);
    assert_eq!(cands.len(), 1);
    assert_eq!(cands[0].preheader_vid, init_arr);
    let mut opt = crate::proof_opts::analyze_module_opts(&zir, &ModuleRcPlan::default(), true);
    opt.val_reprs.insert(get1_out, ValRepr::UnboxedI64);
    opt.val_reprs.insert(get2_out, ValRepr::UnboxedF64);
    let tags = ext::collect_read_get_tags(&zir, &opt, body, &scan.aliases);
    assert!(!tags.contains_key(&p_arr));
    opt.val_reprs.insert(get2_out, ValRepr::UnboxedI64);
    let tags2 = ext::collect_read_get_tags(&zir, &opt, body, &scan.aliases);
    assert_eq!(tags2.get(&p_arr).map(|(t, _)| *t), Some(ObjTag::FlatI64));
    let empty_tags = ext::collect_read_get_tags(&zir, &opt, RegionId(999), &scan.aliases);
    assert!(empty_tags.is_empty());
    let inv_gets = collect_theta_invariant_flat_gets(&zir, &opt, body);
    assert!(inv_gets.is_empty() || inv_gets[0].0 == p_arr);
    let mut cache = FlatLicmCache::default();
    let e = HoistedFlatArray {
        ptr: cranelift_codegen::ir::Value::from_u32(1),
        eff_len: cranelift_codegen::ir::Value::from_u32(2),
        want_tag: ObjTag::FlatI64,
    };
    assert!(cache.insert_entry(p_arr, e).is_none());
    assert!(cache.has_matching(p_arr, ObjTag::FlatI64));
}

#[test]
fn p4e_flat_tag_len_and_mut_invariant_header_binding_direct() {
    use crate::abi_map::ConstBlobPool;
    use crate::proof_opts::analyze_module_opts;
    use crate::rt_symbols::declare_rt_symbols;
    use crate::ssa_ctrl::ssa_lower_par_bool::ParBoolLowerState;
    use crate::ssa_ctrl_branch::FuncValMap;
    use crate::ssa_flat_mut_licm::HoistedMutFlat;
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

    let mut zir = ZirModule::new();
    let p0 = zir.values.push(vdef(ValueOrigin::RegionParam {
        region: RegionId(0),
        index: 0,
    }));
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
    let tag_v = builder.ins().iconst(types::I64, ObjTag::FlatI64 as i64);
    let len_v = builder.ins().iconst(types::I64, 8);
    let inv_v = builder.ins().iconst(types::I8, 1);
    let mut fl = FuncLowerCtx {
        mctx: &mut mctx,
        builder,
        ctx_val,
        val_map: FuncValMap::with_len(zir.values.len()),
        tail_loop: None,
        restitute_mask: None,
        rc_ledger: FuelRcLedger::default(),
    };
    let hdr = HoistedFlatHeader {
        obj_tag: tag_v,
        len: len_v,
    };
    assert_eq!(flat_tag_val(&mut fl, cp, Some(hdr)), tag_v);
    assert_eq!(flat_len_val(&mut fl, cp, Some(hdr)), len_v);
    let mut undo = Vec::new();
    ext::bind_flat_licm_from_header(&mut fl, cp, hdr, ObjTag::FlatI64, &[p0], &mut undo);
    // Calling again when already matching hits the early-return path
    ext::bind_flat_licm_from_header(&mut fl, cp, hdr, ObjTag::FlatI64, &[p0], &mut undo);
    let mh = HoistedMutFlat {
        pre_ptr: cp,
        obj_tag: tag_v,
        len: len_v,
        known_tag: Some(ObjTag::FlatI64),
        invariant_ok: Some(inv_v),
    };
    fl.mctx.ext.hoisted_mut_flat_vecs.insert(p0, mh);
    let mut scan = BodyArrayScan::default();
    scan.len_arrs.insert(p0);
    let mut bindings = Vec::new();
    ext::bind_mut_invariant_len_headers(&fl, &[p0], &scan, &mut bindings);
    assert_eq!(bindings.len(), 1);
}
