#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::{CanonF64, Int};
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, DomainSummary, EdgeFact, FuncDef, FuncId, IdSpan, IntInterval,
    Node, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind, ValueDef, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use crate::leaf_inline::inline_small_leaf_calls;
use crate::ssa_o15b_fast::{
    is_compound_node, is_single_boxed_word_return, maybe_inline_leaf_calls,
};
use crate::{JitConfig, JitModule, OptLevel, ValRepr};

fn new_reg(zir: &mut ZirModule, kind: RegionKind) -> RegionId {
    zir.regions.push(Region {
        kind,
        params: vec![],
        nodes: vec![],
        results: vec![],
    })
}

fn new_param(zir: &mut ZirModule, region: RegionId, index: u32) -> ValueId {
    let v = zir.values.push(ValueDef {
        region,
        origin: ValueOrigin::RegionParam { region, index },
        name: None,
    });
    if let Some(r) = zir.regions.get_mut(region) {
        r.params.push(v);
    }
    v
}

fn dummy_span() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
}

fn sync_parallel_tables(zir: &mut ZirModule) {
    while zir.edge_facts.len() < zir.values.len() {
        zir.edge_facts.push(EdgeFact::default());
    }
    while zir.node_spans.len() < zir.nodes.len() {
        zir.node_spans.push(dummy_span());
    }
}

fn push_vals(zir: &mut ZirModule, vs: &[ValueId]) -> IdSpan {
    let start = zir.value_pool.len() as u32;
    zir.value_pool.extend_from_slice(vs);
    IdSpan::new(start, vs.len() as u32)
}

fn add_node(zir: &mut ZirModule, rid: RegionId, kind: NodeKind, ins: &[ValueId]) -> ValueId {
    let out = zir.values.push(ValueDef {
        region: rid,
        origin: ValueOrigin::NodeOutput {
            node: NodeId(0),
            index: 0,
        },
        name: None,
    });
    let in_sp = push_vals(zir, ins);
    let out_sp = push_vals(zir, &[out]);
    let nid = zir.nodes.push(Node {
        kind,
        inputs: in_sp,
        outputs: out_sp,
        region: rid,
    });
    if let Some(v) = zir.values.get_mut(out) {
        v.origin = ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        };
    }
    if let Some(r) = zir.regions.get_mut(rid) {
        r.nodes.push(nid);
    }
    out
}

fn make_leaf_add_module(caller_calls: usize) -> (ZirModule, FuncId, FuncId) {
    let mut zir = ZirModule::new();
    let c_body = new_reg(&mut zir, RegionKind::Function);
    let c_p0 = new_param(&mut zir, c_body, 0);
    let cid = zir.consts.push(ConstVal::Int(Int::from(1i64)));
    let c_one = add_node(&mut zir, c_body, NodeKind::Const(cid), &[]);
    let c_sum = add_node(
        &mut zir,
        c_body,
        NodeKind::Prim(PrimOp::Add),
        &[c_p0, c_one],
    );
    if let Some(r) = zir.regions.get_mut(c_body) {
        r.results.push(c_sum);
    }
    let callee_fid = zir.funcs.push(FuncDef {
        name: SymId(1),
        body: c_body,
        span: dummy_span(),
        exported: false,
    });
    let m_body = new_reg(&mut zir, RegionKind::Function);
    let m_p0 = new_param(&mut zir, m_body, 0);
    let mut cur = m_p0;
    for _ in 0..caller_calls {
        cur = add_node(
            &mut zir,
            m_body,
            NodeKind::Apply {
                target: ApplyTarget::Direct(callee_fid),
            },
            &[cur],
        );
    }
    if let Some(r) = zir.regions.get_mut(m_body) {
        r.results.push(cur);
    }
    let caller_fid = zir.funcs.push(FuncDef {
        name: SymId(2),
        body: m_body,
        span: dummy_span(),
        exported: true,
    });
    sync_parallel_tables(&mut zir);
    (zir, callee_fid, caller_fid)
}

#[test]
fn o15b_fast_helpers_cover_opt_levels_and_node_predicates() {
    assert!(is_single_boxed_word_return(&[ValRepr::BoxedWord]));
    assert!(!is_single_boxed_word_return(&[ValRepr::UnboxedI64]));
    assert!(!is_single_boxed_word_return(&[
        ValRepr::BoxedWord,
        ValRepr::BoxedWord
    ]));
    assert!(is_compound_node(NodeKind::Gamma {
        branches: IdSpan::EMPTY
    }));
    assert!(is_compound_node(NodeKind::Theta { body: RegionId(0) }));
    assert!(is_compound_node(NodeKind::ElseHandle {
        body: RegionId(0),
        arms: IdSpan::EMPTY,
        default_arm: None,
    }));
    assert!(!is_compound_node(NodeKind::Const(ConstId(0))));
    let (zir, _, _) = make_leaf_add_module(1);
    let mut active_zir = None;
    let mut active_rc = None;
    assert!(maybe_inline_leaf_calls(false, &zir, &mut active_zir, &mut active_rc).is_ok());
    assert!(active_zir.is_none());
    assert!(maybe_inline_leaf_calls(true, &zir, &mut active_zir, &mut active_rc).is_ok());
    assert!(active_zir.is_some());
    assert!(active_rc.is_some());
}

#[test]
fn o15b_self_tail_licm_unit_covers_i64_f64_and_disabled() {
    for (elem_ty, init_const) in [
        (ZirType::Int, ConstVal::Int(Int::from(0i64))),
        (ZirType::F64, ConstVal::F64(CanonF64::new(0.0))),
    ] {
        let (mut zir, body) = {
            let mut z = ZirModule::new();
            let b = new_reg(&mut z, RegionKind::Function);
            (z, b)
        };
        let p_arr = new_param(&mut zir, body, 0);
        let p_i = new_param(&mut zir, body, 1);
        let p_acc = new_param(&mut zir, body, 2);
        let c_lim = zir.consts.push(ConstVal::Int(Int::from(2i64)));
        let c_one = zir.consts.push(ConstVal::Int(Int::from(1i64)));
        let _c_init = zir.consts.push(init_const);
        let v_lim = add_node(&mut zir, body, NodeKind::Const(c_lim), &[]);
        let v_cond = add_node(&mut zir, body, NodeKind::Prim(PrimOp::Ge), &[p_i, v_lim]);
        let b_base = new_reg(&mut zir, RegionKind::GammaBranch);
        let _ba = new_param(&mut zir, b_base, 0);
        let _bi = new_param(&mut zir, b_base, 1);
        let b_acc = new_param(&mut zir, b_base, 2);
        if let Some(r) = zir.regions.get_mut(b_base) {
            r.results.push(b_acc);
        }
        let b_rec = new_reg(&mut zir, RegionKind::GammaBranch);
        let r_arr = new_param(&mut zir, b_rec, 0);
        let r_i = new_param(&mut zir, b_rec, 1);
        let r_acc = new_param(&mut zir, b_rec, 2);
        let v_elem = add_node(
            &mut zir,
            b_rec,
            NodeKind::Prim(PrimOp::ArrayGet),
            &[r_arr, r_i],
        );
        let v_one = add_node(&mut zir, b_rec, NodeKind::Const(c_one), &[]);
        let v_ni = add_node(&mut zir, b_rec, NodeKind::Prim(PrimOp::Add), &[r_i, v_one]);
        let v_nacc = add_node(
            &mut zir,
            b_rec,
            NodeKind::Prim(PrimOp::Add),
            &[r_acc, v_elem],
        );
        let fid = FuncId(0);
        let v_tail = add_node(
            &mut zir,
            b_rec,
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            },
            &[r_arr, v_ni, v_nacc],
        );
        if let Some(r) = zir.regions.get_mut(b_rec) {
            r.results.push(v_tail);
        }
        let b_start = zir.region_pool.len() as u32;
        zir.region_pool.extend_from_slice(&[b_base, b_rec]);
        let v_out = add_node(
            &mut zir,
            body,
            NodeKind::Gamma {
                branches: IdSpan::new(b_start, 2),
            },
            &[v_cond, p_arr, p_i, p_acc],
        );
        if let Some(r) = zir.regions.get_mut(body) {
            r.results.push(v_out);
        }
        let pushed = zir.funcs.push(FuncDef {
            name: SymId(1),
            body,
            span: dummy_span(),
            exported: true,
        });
        assert_eq!(pushed, fid);
        zir.entry = Some(fid);
        sync_parallel_tables(&mut zir);
        let dom = DomainSummary {
            interval: Some(IntInterval::closed(Int::from(0i64), Int::from(1000i64))),
            ..DomainSummary::default()
        };
        for v in [v_elem, p_acc, b_acc, r_acc, v_nacc] {
            if let Some(f) = zir.edge_facts.get_mut(v.0 as usize) {
                f.ty = elem_ty.clone();
                if elem_ty == ZirType::Int {
                    f.domain = Some(dom.clone());
                }
            }
        }
        for v in [p_i, r_i, v_lim, v_one, v_ni] {
            if let Some(f) = zir.edge_facts.get_mut(v.0 as usize) {
                f.ty = ZirType::Int;
                f.domain = Some(dom.clone());
            }
        }
        let rc = zed_zir::plan_module_rc(&zir).expect("rc plan");
        for (opt_level, proof) in [(OptLevel::Speed, true), (OptLevel::Fast, false)] {
            let cfg = JitConfig {
                opt_level,
                enable_proof_opts: proof,
                ..JitConfig::default()
            };
            let _ = JitModule::compile(&zir, &rc, cfg).expect("compile self-tail licm");
        }
    }
}

#[test]
fn leaf_inline_blocked_tables_and_arity_mismatch() {
    use zed_zir::{
        TierVariantEntry, ZirAdKind, ZirAdSite, ZirFfiPrim, ZirForeignImport, ZirLinalgOp,
        ZirLinalgTag,
    };
    let (zir, leaf_fid, _caller_fid) = make_leaf_add_module(1);
    let body = zir.funcs.get(leaf_fid).expect("leaf").body;
    for mode in 0..5 {
        let mut z = zir.clone();
        match mode {
            0 => z.foreign_imports.push(ZirForeignImport {
                func: leaf_fid,
                library: "m".to_owned(),
                symbol: "sin".to_owned(),
                isolated: false,
                commutes_all: false,
                params: Vec::new(),
                param_consumes: Vec::new(),
                ret: ZirFfiPrim::I64,
                ret_must_consume: false,
                release_symbol: None,
                lost_atom: u32::MAX,
                signal_atom: u32::MAX,
                exit_atom: u32::MAX,
                none_atom: u32::MAX,
                ret_refinement: None,
            }),
            1 => z.linalg_tags.push(ZirLinalgTag {
                func: leaf_fid,
                op: ZirLinalgOp::Dot { k: None },
                layout: None,
                dim_mismatch_atom: SymId(1),
                singular_atom: SymId(2),
            }),
            2 => z.ad_sites.push(ZirAdSite {
                func: leaf_fid,
                primal_func: leaf_fid,
                kind: ZirAdKind::Jvp,
                axis: 0,
                use_reals: false,
                kinks_zero: false,
                checkpoints: None,
                steps: None,
                lowered: false,
            }),
            3 => z.tier_variants.push(TierVariantEntry {
                base_func: leaf_fid,
                tier_idx: 0,
                variant_func: leaf_fid,
            }),
            _ => {
                if let Some(r) = z.regions.get_mut(body) {
                    r.params.pop();
                }
            }
        }
        let n = inline_small_leaf_calls(&mut z);
        assert_eq!(n, 0, "mode {mode} should block inlining");
    }
}

#[test]
fn boxed_f64_cmp_unboxed_bool_and_bool_binops_cover_all_ops() {
    let mut zir = ZirModule::new();
    let body = new_reg(&mut zir, RegionKind::Function);
    let p_bf = new_param(&mut zir, body, 0);
    let p_uf = new_param(&mut zir, body, 1);
    let p_b1 = new_param(&mut zir, body, 2);
    let p_b2 = new_param(&mut zir, body, 3);
    let v_fadd = add_node(&mut zir, body, NodeKind::Prim(PrimOp::Add), &[p_bf, p_uf]);
    let mut bool_outs = Vec::new();
    for op in [
        PrimOp::Eq,
        PrimOp::Ne,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
    ] {
        bool_outs.push(add_node(&mut zir, body, NodeKind::Prim(op), &[p_bf, p_uf]));
    }
    let mut acc = bool_outs[0];
    for op in [
        PrimOp::And,
        PrimOp::Or,
        PrimOp::Xor,
        PrimOp::Eq,
        PrimOp::Ne,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
    ] {
        let r = add_node(&mut zir, body, NodeKind::Prim(op), &[p_b1, p_b2]);
        bool_outs.push(r);
        acc = add_node(&mut zir, body, NodeKind::Prim(PrimOp::Xor), &[acc, r]);
        bool_outs.push(acc);
    }
    if let Some(r) = zir.regions.get_mut(body) {
        r.results.push(acc);
    }
    let fid = zir.funcs.push(FuncDef {
        name: SymId(1),
        body,
        span: dummy_span(),
        exported: true,
    });
    zir.entry = Some(fid);
    sync_parallel_tables(&mut zir);
    for &fv in &[p_uf, v_fadd] {
        if let Some(f) = zir.edge_facts.get_mut(fv.0 as usize) {
            f.ty = ZirType::F64;
        }
    }
    for &bv in &[p_b1, p_b2] {
        if let Some(f) = zir.edge_facts.get_mut(bv.0 as usize) {
            f.ty = ZirType::Bool;
        }
    }
    for &bv in &bool_outs {
        if let Some(f) = zir.edge_facts.get_mut(bv.0 as usize) {
            f.ty = ZirType::Bool;
        }
    }
    let rc = zed_zir::plan_module_rc(&zir).expect("rc plan");
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        ..JitConfig::default()
    };
    let _ = JitModule::compile(&zir, &rc, cfg).expect("compile boxed_f64_cmp_bool");
}

#[test]
fn o15b_self_tail_licm_else_handle_and_all_carried_paths() {
    let mut zir = ZirModule::new();
    let body = new_reg(&mut zir, RegionKind::Function);
    let p_arr = new_param(&mut zir, body, 0);
    let p_i = new_param(&mut zir, body, 1);
    let c_zero = zir.consts.push(ConstVal::Int(Int::from(0i64)));
    let c_one = zir.consts.push(ConstVal::Int(Int::from(1i64)));
    let v_z = add_node(&mut zir, body, NodeKind::Const(c_zero), &[]);
    let v_cond = add_node(&mut zir, body, NodeKind::Prim(PrimOp::Le), &[p_i, v_z]);
    let b_base = new_reg(&mut zir, RegionKind::GammaBranch);
    let _ba = new_param(&mut zir, b_base, 0);
    let bi = new_param(&mut zir, b_base, 1);
    zir.regions.get_mut(b_base).expect("r").results.push(bi);
    let b_rec = new_reg(&mut zir, RegionKind::GammaBranch);
    let r_arr = new_param(&mut zir, b_rec, 0);
    let r_i = new_param(&mut zir, b_rec, 1);
    let eb = new_reg(&mut zir, RegionKind::ElseBody);
    let e_arr = new_param(&mut zir, eb, 0);
    let e_i = new_param(&mut zir, eb, 1);
    let _v_any = add_node(
        &mut zir,
        eb,
        NodeKind::Prim(PrimOp::ArrayGet),
        &[e_arr, e_i],
    );
    zir.regions.get_mut(eb).expect("r").results.push(e_i);
    let dr = new_reg(&mut zir, RegionKind::ElseHandler);
    for k in 0..3 {
        let _ = new_param(&mut zir, dr, k);
    }
    let d_z = add_node(&mut zir, dr, NodeKind::Const(c_zero), &[]);
    zir.regions.get_mut(dr).expect("r").results.push(d_z);
    let v_eh = add_node(
        &mut zir,
        b_rec,
        NodeKind::ElseHandle {
            body: eb,
            arms: IdSpan::EMPTY,
            default_arm: Some(dr),
        },
        &[r_arr, r_i],
    );
    let v_one = add_node(&mut zir, b_rec, NodeKind::Const(c_one), &[]);
    let v_ni = add_node(&mut zir, b_rec, NodeKind::Prim(PrimOp::Sub), &[v_eh, v_one]);
    let fid = FuncId(0);
    let v_tail = add_node(
        &mut zir,
        b_rec,
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        },
        &[r_arr, v_ni],
    );
    zir.regions.get_mut(b_rec).expect("r").results.push(v_tail);
    let b_start = zir.region_pool.len() as u32;
    zir.region_pool.extend_from_slice(&[b_base, b_rec]);
    let v_out = add_node(
        &mut zir,
        body,
        NodeKind::Gamma {
            branches: IdSpan::new(b_start, 2),
        },
        &[v_cond, p_arr, p_i],
    );
    zir.regions.get_mut(body).expect("r").results.push(v_out);
    zir.funcs.push(FuncDef {
        name: SymId(1),
        body,
        span: dummy_span(),
        exported: true,
    });
    zir.entry = Some(fid);
    sync_parallel_tables(&mut zir);
    let rc = zed_zir::plan_module_rc(&zir).expect("rc");
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        ..JitConfig::default()
    };
    let _ = JitModule::compile(&zir, &rc, cfg).expect("compile else_handle self-tail");
    // Cover collect_invariant_array_gets dangling region/node & non-Int/F64 ArrayGet.
    let mut z2 = zir.clone();
    let v_str = add_node(
        &mut z2,
        b_rec,
        NodeKind::Prim(PrimOp::ArrayGet),
        &[r_arr, r_i],
    );
    if let Some(r) = z2.regions.get_mut(b_rec) {
        r.nodes.push(NodeId(999));
    }
    let br_oob = z2.region_pool.len() as u32;
    z2.region_pool.push(RegionId(999));
    let _ = add_node(
        &mut z2,
        b_rec,
        NodeKind::Gamma {
            branches: IdSpan::new(br_oob, 1),
        },
        &[v_cond],
    );
    sync_parallel_tables(&mut z2);
    z2.edge_facts[v_str.0 as usize].ty = zed_zir::ZirType::Bool;
    let _ = JitModule::compile(
        &z2,
        &zed_zir::ModuleRcPlan::default(),
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            ..JitConfig::default()
        },
    );
}
