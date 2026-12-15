#![forbid(unsafe_code)]

use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_intern::SymId;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind, Region,
    RegionId, RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule, ZirType, plan_module_rc,
};

use crate::abi_map::{AtomTable, ValRepr};
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_lower::{LowerOpts, lower_module_inner};
use crate::{
    AotConfig, CodegenError, JitConfig, JitModule, OptLevel, analyze_module_opts,
    emit_module_object,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn empty_region(kind: RegionKind) -> Region {
    Region {
        kind,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    }
}

fn sync(z: &mut ZirModule) {
    z.edge_facts.resize_with(z.values.len(), EdgeFact::default);
    z.node_spans.resize_with(z.nodes.len(), Span::synthetic);
}

fn push_param(z: &mut ZirModule, rid: RegionId, index: u32) -> ValueId {
    let v = z.values.push(ValueDef {
        region: rid,
        origin: ValueOrigin::RegionParam { region: rid, index },
        name: None,
    });
    if let Some(r) = z.regions.get_mut(rid) {
        r.params.push(v);
    }
    v
}

fn push_node(
    z: &mut ZirModule,
    rid: RegionId,
    kind: NodeKind,
    ins: &[ValueId],
) -> (NodeId, ValueId) {
    let out = z.values.push(ValueDef {
        region: rid,
        origin: ValueOrigin::NodeOutput {
            node: NodeId(0),
            index: 0,
        },
        name: None,
    });
    let is = z.value_pool.len() as u32;
    z.value_pool.extend_from_slice(ins);
    let os = z.value_pool.len() as u32;
    z.value_pool.push(out);
    let nid = z.nodes.push(Node {
        kind,
        inputs: IdSpan::new(is, ins.len() as u32),
        outputs: IdSpan::new(os, 1),
        region: rid,
    });
    if let Some(v) = z.values.get_mut(out) {
        v.origin = ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        };
    }
    if let Some(r) = z.regions.get_mut(rid) {
        r.nodes.push(nid);
    }
    (nid, out)
}

fn add_func(z: &mut ZirModule, name: u32) -> (FuncId, RegionId) {
    let rid = z.regions.push(empty_region(RegionKind::Function));
    let fid = z.funcs.push(FuncDef {
        name: SymId(name),
        body: rid,
        exported: true,
        span: Span::new(FileId(0), BytePos(1), BytePos(10)),
    });
    (fid, rid)
}

fn dir_call(z: &mut ZirModule, rid: RegionId, f: FuncId, ins: &[ValueId]) -> (NodeId, ValueId) {
    push_node(
        z,
        rid,
        NodeKind::Apply {
            target: ApplyTarget::Direct(f),
        },
        ins,
    )
}

fn ind_call(z: &mut ZirModule, rid: RegionId, ins: &[ValueId]) -> (NodeId, ValueId) {
    push_node(
        z,
        rid,
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        },
        ins,
    )
}

fn gamma2(
    z: &mut ZirModule,
    rid: RegionId,
    b0: RegionId,
    b1: RegionId,
    ins: &[ValueId],
) -> ValueId {
    let bs = z.region_pool.len() as u32;
    z.region_pool.extend_from_slice(&[b0, b1]);
    push_node(
        z,
        rid,
        NodeKind::Gamma {
            branches: IdSpan::new(bs, 2),
        },
        ins,
    )
    .1
}

fn set_res(z: &mut ZirModule, rid: RegionId, v: ValueId) -> TestRes {
    z.regions
        .get_mut(rid)
        .ok_or("missing region")?
        .results
        .push(v);
    Ok(())
}

#[test]
fn tail_lower_direct_indirect_all_tail_gamma_lambda_and_debug_srcloc() -> TestRes {
    let mut z = ZirModule::new();
    let (f0, r0) = add_func(&mut z, 10);
    let x0 = push_param(&mut z, r0, 0);
    set_res(&mut z, r0, x0)?;

    // f1(x) = f0(x) — direct tail call without self-tail or borrow mask (L164, L312-316).
    let (f1, r1) = add_func(&mut z, 11);
    let x1 = push_param(&mut z, r1, 0);
    let (_, o_dir) = dir_call(&mut z, r1, f0, &[x1]);
    set_res(&mut z, r1, o_dir)?;

    // f2(f, x) = f(x) — indirect tail call (L298, L336).
    let (f2, r2) = add_func(&mut z, 12);
    let (p_f, p_x) = (push_param(&mut z, r2, 0), push_param(&mut z, r2, 1));
    let (_, o_ind) = ind_call(&mut z, r2, &[p_f, p_x]);
    set_res(&mut z, r2, o_ind)?;

    // f3(b, f, x) = if b { f(x) } else { f(x) } — all-tail Gamma (L399).
    let (f3, r3) = add_func(&mut z, 13);
    let (b3, ff3, x3) = (
        push_param(&mut z, r3, 0),
        push_param(&mut z, r3, 1),
        push_param(&mut z, r3, 2),
    );
    let gb0 = z.regions.push(empty_region(RegionKind::GammaBranch));
    let (gf0, gx0) = (push_param(&mut z, gb0, 0), push_param(&mut z, gb0, 1));
    let (_, go0) = ind_call(&mut z, gb0, &[gf0, gx0]);
    set_res(&mut z, gb0, go0)?;
    let gb1 = z.regions.push(empty_region(RegionKind::GammaBranch));
    let (gf1, gx1) = (push_param(&mut z, gb1, 0), push_param(&mut z, gb1, 1));
    let (_, go1) = ind_call(&mut z, gb1, &[gf1, gx1]);
    set_res(&mut z, gb1, go1)?;
    let g_out = gamma2(&mut z, r3, gb0, gb1, &[b3, ff3, x3]);
    set_res(&mut z, r3, g_out)?;

    // f4(b, f) = \y -> if b { f(y) } else { y } — escaping closure with tail + normal exit (L263-271).
    let (f4, r4) = add_func(&mut z, 14);
    let (b4, ff4) = (push_param(&mut z, r4, 0), push_param(&mut z, r4, 1));
    let lbody = z.regions.push(empty_region(RegionKind::Lambda));
    let (lb_y, lb_b, lb_f) = (
        push_param(&mut z, lbody, 0),
        push_param(&mut z, lbody, 1),
        push_param(&mut z, lbody, 2),
    );
    let lg0 = z.regions.push(empty_region(RegionKind::GammaBranch));
    let (lgf0, lgy0) = (push_param(&mut z, lg0, 0), push_param(&mut z, lg0, 1));
    let (_, lgo0) = ind_call(&mut z, lg0, &[lgf0, lgy0]);
    set_res(&mut z, lg0, lgo0)?;
    let lg1 = z.regions.push(empty_region(RegionKind::GammaBranch));
    let (_lgf1, lgy1) = (push_param(&mut z, lg1, 0), push_param(&mut z, lg1, 1));
    set_res(&mut z, lg1, lgy1)?;
    let l_out = gamma2(&mut z, lbody, lg0, lg1, &[lb_b, lb_f, lb_y]);
    set_res(&mut z, lbody, l_out)?;
    let (_, clo) = push_node(
        &mut z,
        r4,
        NodeKind::Lambda {
            body: lbody,
            param_count: 1,
            result_count: 1,
        },
        &[b4, ff4],
    );
    set_res(&mut z, r4, clo)?;

    // f5(b, x) = let clo = f4(b, x); f3(b, clo, x) — keeps closure inside JitModule.
    let (f5, r5) = add_func(&mut z, 15);
    let (b5, x5) = (push_param(&mut z, r5, 0), push_param(&mut z, r5, 1));
    let (_, clo5) = dir_call(&mut z, r5, f4, &[b5, x5]);
    let (_, o5) = dir_call(&mut z, r5, f3, &[b5, clo5, x5]);
    set_res(&mut z, r5, o5)?;

    // f6(b, x) = if b { f6(false, x) } else { x } — self-tail loop for ObjectModule coverage.
    let (f6, r6) = add_func(&mut z, 16);
    let (b6, x6) = (push_param(&mut z, r6, 0), push_param(&mut z, r6, 1));
    let sb0 = z.regions.push(empty_region(RegionKind::GammaBranch));
    let sx0 = push_param(&mut z, sb0, 0);
    set_res(&mut z, sb0, sx0)?;
    let sb1 = z.regions.push(empty_region(RegionKind::GammaBranch));
    let sx1 = push_param(&mut z, sb1, 0);
    let cf = z.consts.push(ConstVal::Bool(false));
    let (_, cfalse) = push_node(&mut z, sb1, NodeKind::Const(cf), &[]);
    let (_, srec) = dir_call(&mut z, sb1, f6, &[cfalse, sx1]);
    set_res(&mut z, sb1, srec)?;
    let o6 = gamma2(&mut z, r6, sb0, sb1, &[b6, x6]);
    set_res(&mut z, r6, o6)?;

    sync(&mut z);
    z.edge_facts[b3.0 as usize].ty = ZirType::Bool;
    z.edge_facts[b6.0 as usize].ty = ZirType::Bool;
    z.edge_facts[lb_b.0 as usize].ty = ZirType::Bool;
    for (i, sp) in z.node_spans.iter_mut().enumerate() {
        if i % 2 == 0 {
            *sp = Span::new(FileId(0), BytePos(2), BytePos(8));
        }
    }
    let rc = plan_module_rc(&z)?;
    for emit_dwarf in [true, false] {
        let aot = emit_module_object(
            &z,
            &rc,
            None,
            None,
            &AotConfig {
                opt_level: OptLevel::Speed,
                emit_dwarf,
                emit_main: false,
                ..AotConfig::default()
            },
        )?;
        assert!(!aot.bytes.is_empty());
    }
    let jit = JitModule::compile(
        &z,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let (v42, t_word) = (OwnedWord::int(42), OwnedWord::bool(true));
    assert_eq!(
        jit.call_func_owned(f1, &mut rt, &[&v42])?.as_int(),
        Some(42)
    );
    assert_eq!(
        jit.call_func_owned(f5, &mut rt, &[&t_word, &v42])?.as_int(),
        Some(42)
    );
    assert_eq!(
        jit.call_func_owned(f6, &mut rt, &[&t_word, &v42])?.as_int(),
        Some(42)
    );
    let _ = f2;
    Ok(())
}

#[test]
fn tail_lower_rejects_non_boxed_stack_guarded_return_fail_closed() -> TestRes {
    // Build a function with a non-tail call (needs_stack_guard == true) and force its
    // opt.val_reprs result to UnboxedI64 to verify the fail-closed guard at tail_lower.rs:469.
    let mut z = ZirModule::new();
    let (f_rec, r_rec) = add_func(&mut z, 20);
    let x = push_param(&mut z, r_rec, 0);
    let (_, c) = push_node(
        &mut z,
        r_rec,
        NodeKind::Apply {
            target: ApplyTarget::Direct(f_rec),
        },
        &[x],
    );
    let c1 = z.consts.push(ConstVal::Int(Int::from(1)));
    let (_, one) = push_node(&mut z, r_rec, NodeKind::Const(c1), &[]);
    let (_, sum) = push_node(
        &mut z,
        r_rec,
        NodeKind::Prim(zed_zir::PrimOp::Add),
        &[c, one],
    );
    z.regions.get_mut(r_rec).ok_or("r_rec")?.results.push(sum);
    sync(&mut z);

    let rc = plan_module_rc(&z)?;
    let mut opt = analyze_module_opts(&z, &rc, true);
    opt.val_reprs.insert(sum, ValRepr::UnboxedI64);

    let isa = crate::host_isa(OptLevel::Speed)?;
    let obj_builder = ObjectBuilder::new(
        isa,
        "tail_guard_neg",
        cranelift_module::default_libcall_names(),
    )?;
    let mut obj_mod = ObjectModule::new(obj_builder);
    let rt_syms = declare_rt_symbols(&mut obj_mod)?;
    let err = lower_module_inner(
        &z,
        &rc,
        &opt,
        &mut obj_mod,
        rt_syms,
        AtomTable::default(),
        LowerOpts::default(),
    )
    .err()
    .ok_or("expected fail-closed Backend error for non-boxed stack-guarded return")?;
    assert!(
        matches!(err, CodegenError::Backend(ref msg) if msg.contains("single boxed word")),
        "unexpected error: {err:?}"
    );
    Ok(())
}

#[test]
fn tail_lower_finish_lazy_merge_none_and_non_tail_cleanup_edges() -> TestRes {
    use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx};
    use crate::tail_lower::{RegionOutcome, finish_lazy_merge, lower_tail_node};
    use cranelift_codegen::ir::{Function, InstBuilder, types};
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
    use cranelift_module::Module;

    let mut func = Function::new();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let entry = builder.create_block();
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    assert!(matches!(
        finish_lazy_merge(&mut builder, None, &[ValRepr::BoxedWord])?,
        RegionOutcome::TailJumped
    ));
    let bad_merge = builder.create_block();
    assert!(finish_lazy_merge(&mut builder, Some(bad_merge), &[ValRepr::BoxedWord]).is_err());

    let mut z = ZirModule::new();
    let (_f0, r0) = add_func(&mut z, 30);
    let c0 = z.consts.push(ConstVal::Int(Int::from(0)));
    let (n_ret, _) = push_node(&mut z, r0, NodeKind::Const(c0), &[]);
    let (n_bad_gamma, _) = push_node(&mut z, r0, NodeKind::Const(c0), &[]);
    // Build a valid self-tail func (f1) and direct-tail func (f2) so analyze_func_tail_calls
    // marks n_self and n_dir, then invoke lower_tail_node with header_blk=None / empty funcs
    // to exercise L331 and L333 error propagation cleanly.
    let (f1, r1) = add_func(&mut z, 31);
    let x1 = push_param(&mut z, r1, 0);
    let (n_self, o_self) = push_node(
        &mut z,
        r1,
        NodeKind::Apply {
            target: ApplyTarget::Direct(f1),
        },
        &[x1],
    );
    z.regions.get_mut(r1).ok_or("r1")?.results.push(o_self);
    let (f2, r2) = add_func(&mut z, 32);
    let x2 = push_param(&mut z, r2, 0);
    let (n_dir, o_dir) = push_node(
        &mut z,
        r2,
        NodeKind::Apply {
            target: ApplyTarget::Direct(f1),
        },
        &[x2],
    );
    z.regions.get_mut(r2).ok_or("r2")?.results.push(o_dir);
    sync(&mut z);
    let rc = plan_module_rc(&z)?;
    let opt = analyze_module_opts(&z, &rc, false);
    let borrow = crate::tail_call::tail_borrow::TailBorrowPlan::build(&z, &rc);
    let plan_self =
        crate::tail_call::analyze_func_tail_calls_with_plan(&z, &rc, &opt, &borrow, None, f1, r1);
    let plan_dir =
        crate::tail_call::analyze_func_tail_calls_with_plan(&z, &rc, &opt, &borrow, None, f2, r2);
    if let Some(n) = z.nodes.get_mut(n_bad_gamma) {
        n.kind = NodeKind::Gamma {
            branches: IdSpan::new(999, 1),
        };
    }
    let isa = crate::host_isa(OptLevel::Speed)?;
    let mut clif = ObjectModule::new(ObjectBuilder::new(
        isa,
        "tail_cleanup_edges",
        cranelift_module::default_libcall_names(),
    )?);
    let rt = declare_rt_symbols(&mut clif)?;
    let share = crate::ssa_share::ShareLowerIndex::build(&z, None, false)?;
    let mut mctx = LowerModuleCtx {
        wavefront_2d_families: Default::default(),
        ct_rc_scopes: crate::ssa_flat_mut::CtRcScopeIndex::default(),
        zir: &z,
        rc: &rc,
        opt: &opt,
        share,
        clif: &mut clif,
        rt,
        atoms: Default::default(),
        atoms_ptr: 0,
        atoms_data: None,
        funcs: Default::default(),
        rest_funcs: Default::default(),
        lambdas: Default::default(),
        blobs: Default::default(),
        names: None,
        record_debug: false,
        span_table: Vec::new(),
        debug_funcs: Vec::new(),
        val_uses: vec![0; z.values.len()],
        clif_dump: None,
        inspect_capture: None,
        tail_calls_lowered: 0,
        loop_gen_thetas_lowered: 0,
        linalg_kernels_lowered: 0,
        val_map_scratch: FuncValMap::with_len(z.values.len()),
        ext: Default::default(),
        par_bool: Default::default(),
        slp: Default::default(),
    };
    let mut fctx = mctx.clif.make_context();
    let mut fb2 = FunctionBuilderContext::new();
    let mut b2 = FunctionBuilder::new(&mut fctx.func, &mut fb2);
    let e2 = b2.create_block();
    b2.switch_to_block(e2);
    b2.seal_block(e2);
    let ctx_val = b2.ins().iconst(types::I64, 0);
    let mut fl = FuncLowerCtx {
        mctx: &mut mctx,
        builder: b2,
        ctx_val,
        val_map: FuncValMap::with_len(z.values.len()),
        tail_loop: None,
        restitute_mask: None,
        rc_ledger: Default::default(),
    };
    assert!(matches!(
        lower_tail_node(&mut fl, r0, n_ret, &[])?,
        RegionOutcome::TailJumped
    ));
    assert!(lower_tail_node(&mut fl, r0, n_bad_gamma, &[]).is_err());
    fl.tail_loop = Some(crate::tail_lower::TailLoopState {
        body_rid: r1,
        header_blk: None,
        param_reprs: Vec::new(),
        carried_indices: Vec::new(),
        borrowed_slots: Vec::new(),
        needs_stack_guard: false,
        lambda_clo: None,
        plan: plan_self,
        cleanup_stack: Vec::new(),
    });
    assert!(lower_tail_node(&mut fl, r1, n_self, &[]).is_err());
    fl.tail_loop = Some(crate::tail_lower::TailLoopState {
        body_rid: r2,
        header_blk: None,
        param_reprs: Vec::new(),
        carried_indices: Vec::new(),
        borrowed_slots: Vec::new(),
        needs_stack_guard: false,
        lambda_clo: None,
        plan: plan_dir,
        cleanup_stack: Vec::new(),
    });
    assert!(lower_tail_node(&mut fl, r2, n_dir, &[]).is_err());
    Ok(())
}
