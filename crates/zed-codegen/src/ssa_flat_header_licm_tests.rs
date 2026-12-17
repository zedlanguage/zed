//! Unit tests sealing `>= 95.0%` R/F/L coverage on `ssa_flat_licm.rs`.

#![forbid(unsafe_code)]

#[expect(
    clippy::panic,
    reason = "test helper unwraps setup Result without per-call ? branches"
)]
fn ok<T, E: std::fmt::Display>(r: Result<T, E>) -> T {
    match r {
        Ok(v) => v,
        Err(e) => panic!("unexpected test error: {e}"),
    }
}

use cranelift_codegen::ir::Value;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType};

use super::{HoistedFlatHeader, HoistedFlatTable, collect_theta_hoist_candidates};

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn hoisted_table_restore_and_candidate_scan_cover_aliases_mutations_and_nested_regions() {
    let mut tbl = HoistedFlatTable::default();
    let v0 = Value::from_u32(1);
    let h1 = HoistedFlatHeader {
        obj_tag: Value::from_u32(2),
        len: Value::from_u32(3),
    };
    let h2 = HoistedFlatHeader {
        obj_tag: Value::from_u32(4),
        len: Value::from_u32(5),
    };
    assert!(tbl.insert(v0, h1).is_none());
    let prev = tbl.insert(v0, h2);
    assert!(prev.is_some());
    assert_eq!(tbl.get(v0).map(|h| h.obj_tag), Some(h2.obj_tag));
    tbl.restore(vec![(v0, prev)]);
    assert_eq!(tbl.get(v0).map(|h| h.obj_tag), Some(h1.obj_tag));
    tbl.restore(vec![(v0, None)]);
    assert!(tbl.get(v0).is_none());

    // Build a Theta reading invariant carried arr (via LoadParam, Gamma, ElseHandle, nested Theta)
    // AND mutating a second carried arr (which must be excluded) AND reading a non-array int.
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let atom_f = EdgeFact::typed(ZirType::Atom(None));
    let (_, rid, fps) = b
        .begin_function(
            it.intern("licm_scan"),
            &[
                ParamSpec {
                    name: Some(it.intern("ro")),
                    fact: arr_f.clone(),
                },
                ParamSpec {
                    name: Some(it.intern("rw")),
                    fact: arr_f.clone(),
                },
                ParamSpec {
                    name: Some(it.intern("n")),
                    fact: int_f.clone(),
                },
            ],
            true,
            sp(),
        )
        .expect("fn");

    let (tb, tps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec {
                    name: None,
                    fact: arr_f.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: arr_f.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: int_f.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: arr_f.clone(),
                },
            ],
        )
        .expect("tb");
    // LoadParam alias + ArrayLen on ro (carried[0]) and captured fps[0] (duplicate pre_vid!)
    let (_, lp0) = b.emit_load_param(tb, 0, arr_f.clone(), sp()).expect("lp0");
    let (_, _) = b
        .emit_prim(tb, PrimOp::ArrayLen, &[lp0], int_f.clone(), sp())
        .expect("len0");
    let (_, _) = b
        .emit_prim(tb, PrimOp::ArrayLen, &[tps[3]], int_f.clone(), sp())
        .expect("len3");
    // Non-array read skipped cleanly
    let (_, _) = b
        .emit_prim(tb, PrimOp::ArrayLen, &[tps[2]], int_f.clone(), sp())
        .expect("len_n");
    // Mutating rw via ArrayPush excludes it
    let (_, zero) = b
        .emit_const(tb, ConstVal::Int(Int::from(0)), int_f.clone(), sp())
        .expect("z");
    let (_, _) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[tps[1], zero], int_f.clone(), sp())
        .expect("get_rw");
    let (_, rw2) = b
        .emit_prim(tb, PrimOp::ArrayPush, &[tps[1], zero], arr_f.clone(), sp())
        .expect("push_rw");

    // Nested Gamma, ElseHandle (with arm + default_arm), and nested Theta
    let (_, cond) = b
        .emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("c");
    let (g0, g0p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec {
                name: None,
                fact: arr_f.clone(),
            }],
        )
        .expect("g0");
    let (_, gl0) = b
        .emit_prim(g0, PrimOp::ArrayLen, &[g0p[0]], int_f.clone(), sp())
        .expect("gl0");
    b.set_region_results(g0, &[gl0]).expect("g0r");
    let (g1, g1p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec {
                name: None,
                fact: arr_f.clone(),
            }],
        )
        .expect("g1");
    let (_, gl1) = b
        .emit_prim(g1, PrimOp::ArrayLen, &[g1p[0]], int_f.clone(), sp())
        .expect("gl1");
    b.set_region_results(g1, &[gl1]).expect("g1r");
    let _ = b
        .emit_gamma(
            tb,
            cond,
            &[tps[0]],
            &[g0, g1],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gam");

    let (eb, ebp) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec {
                name: None,
                fact: arr_f.clone(),
            }],
        )
        .expect("eb");
    let (_, el) = b
        .emit_prim(eb, PrimOp::ArrayGet, &[ebp[0], zero], int_f.clone(), sp())
        .expect("el");
    b.set_region_results(eb, &[el]).expect("ebr");
    let (ea, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec {
                name: None,
                fact: atom_f.clone(),
            }],
        )
        .expect("ea");
    b.set_region_results(ea, &[zero]).expect("ear");
    let (ed, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec {
                name: None,
                fact: atom_f,
            }],
        )
        .expect("ed");
    b.set_region_results(ed, &[zero]).expect("edr");
    let _ = b
        .emit_else_handle(
            tb,
            eb,
            &[ElseArm {
                atom: it.intern("oob"),
                handler: ea,
            }],
            Some(ed),
            &[tps[0]],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("eh");

    let (nt, ntps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec {
                name: None,
                fact: arr_f.clone(),
            }],
        )
        .expect("nt");
    let (_, nstop) = b
        .emit_const(nt, ConstVal::Bool(false), bool_f, sp())
        .expect("ns");
    let _ = b
        .emit_prim(nt, PrimOp::ArrayLen, &[ntps[0]], int_f.clone(), sp())
        .expect("nl");
    b.set_region_results(nt, &[nstop, ntps[0]]).expect("ntr");
    let _ = b
        .emit_theta(tb, nt, &[tps[0]], std::slice::from_ref(&arr_f), sp())
        .expect("nt_emit");

    b.set_region_results(tb, &[cond, tps[0], rw2, tps[2], tps[3]])
        .expect("tbr");
    let th_ins = [fps[0], fps[1], fps[2], fps[0]];
    let (_, th_outs) = b
        .emit_theta(
            rid,
            tb,
            &th_ins,
            &[arr_f.clone(), arr_f.clone(), int_f, arr_f],
            sp(),
        )
        .expect("th");
    b.set_region_results(rid, &[th_outs[0]]).expect("rr");
    let m = b.finish();

    let cands = collect_theta_hoist_candidates(&m, tb, &tps, &th_ins);
    assert_eq!(cands.len(), 1);
    assert_eq!(cands[0].preheader_vid, fps[0]);
    assert_eq!(cands[0].carried_indices, vec![0, 3]);
    assert!(collect_theta_hoist_candidates(&m, zed_zir::RegionId(99), &tps, &th_ins).is_empty());
}

#[test]
fn hoist_theta_flat_headers_covers_captured_nested_and_disabled_opt() {
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_zir::plan_module_rc;

    use crate::{JitConfig, JitModule};

    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (fid, rid, fps) = ok(b.begin_function(
        it.intern("nested_cap_licm"),
        &[
            ParamSpec {
                name: Some(it.intern("cap")),
                fact: arr_f.clone(),
            },
            ParamSpec {
                name: Some(it.intern("mut_outer")),
                fact: arr_f.clone(),
            },
        ],
        true,
        sp(),
    ));
    b.set_entry(fid);
    let (_, z0) = ok(b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp()));
    let (outer_tb, outer_tps) = ok(b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec {
                name: None,
                fact: arr_f.clone(),
            },
            ParamSpec {
                name: None,
                fact: int_f.clone(),
            },
            ParamSpec {
                name: None,
                fact: arr_f.clone(),
            },
        ],
    ));
    // Direct capture read of outer `fps[0]` + invariant carried param `outer_tps[2]` (covers bind_carried!)
    let (_, len_cap) = ok(b.emit_prim(outer_tb, PrimOp::ArrayLen, &[fps[0]], int_f.clone(), sp()));
    let (_, len_car) = ok(b.emit_prim(
        outer_tb,
        PrimOp::ArrayLen,
        &[outer_tps[2]],
        int_f.clone(),
        sp(),
    ));
    // Locally built array read inside Theta (local_defs contains root -> skipped!)
    let (_, loc_arr) = ok(b.emit_prim(outer_tb, PrimOp::ArrayMake, &[z0], arr_f.clone(), sp()));
    let (_, len_loc) = ok(b.emit_prim(outer_tb, PrimOp::ArrayLen, &[loc_arr], int_f.clone(), sp()));
    // Invariant carried param outer_tps[0] whose outer init_v fps[1] is directly mutated -> skipped!
    let (_, len_mut) = ok(b.emit_prim(
        outer_tb,
        PrimOp::ArrayLen,
        &[outer_tps[0]],
        int_f.clone(),
        sp(),
    ));
    let (_, _) = ok(b.emit_prim(
        outer_tb,
        PrimOp::ArrayPush,
        &[fps[1], z0],
        arr_f.clone(),
        sp(),
    ));
    // Inner Theta reading the SAME captured `fps[0]` -> hits `hoisted_flat_vecs.get(cp)` cache!
    let (inner_tb, inner_tps) = ok(b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec {
            name: None,
            fact: int_f.clone(),
        }],
    ));
    let (_, inner_len) =
        ok(b.emit_prim(inner_tb, PrimOp::ArrayLen, &[fps[0]], int_f.clone(), sp()));
    let (_, inner_sum) = ok(b.emit_prim(
        inner_tb,
        PrimOp::Add,
        &[inner_tps[0], inner_len],
        int_f.clone(),
        sp(),
    ));
    let (_, stop_i) = ok(b.emit_const(inner_tb, ConstVal::Bool(false), bool_f.clone(), sp()));
    ok(b.set_region_results(inner_tb, &[stop_i, inner_sum]));
    let (_, inner_outs) = ok(b.emit_theta(
        outer_tb,
        inner_tb,
        &[z0],
        std::slice::from_ref(&int_f),
        sp(),
    ));
    let (_, s1) = ok(b.emit_prim(
        outer_tb,
        PrimOp::Add,
        &[len_cap, len_loc],
        int_f.clone(),
        sp(),
    ));
    let (_, s2) = ok(b.emit_prim(outer_tb, PrimOp::Add, &[s1, len_mut], int_f.clone(), sp()));
    let (_, s3) = ok(b.emit_prim(
        outer_tb,
        PrimOp::Add,
        &[s2, inner_outs[0]],
        int_f.clone(),
        sp(),
    ));
    let (_, s4) = ok(b.emit_prim(outer_tb, PrimOp::Add, &[s3, len_car], int_f.clone(), sp()));
    let (_, stop_o) = ok(b.emit_const(outer_tb, ConstVal::Bool(false), bool_f, sp()));
    ok(b.set_region_results(outer_tb, &[stop_o, outer_tps[0], s4, outer_tps[2]]));
    let (_, th_outs) = ok(b.emit_theta(
        rid,
        outer_tb,
        &[fps[1], z0, fps[0]],
        &[arr_f.clone(), int_f.clone(), arr_f],
        sp(),
    ));
    ok(b.set_region_results(rid, &[th_outs[1]]));
    let m = b.finish();
    let rc = ok(plan_module_rc(&m));

    // Run both proof_opts enabled AND disabled (covers `!fl.mctx.opt.enabled` early return!)
    for enable_proof_opts in [true, false] {
        let cfg = JitConfig {
            enable_proof_opts,
            ..JitConfig::default()
        };
        let jit = ok(JitModule::compile(&m, &rc, cfg));
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let i10 = OwnedWord::int(10);
        let i20 = OwnedWord::int(20);
        let i30 = OwnedWord::int(30);
        let i40 = OwnedWord::int(40);
        let i50 = OwnedWord::int(50);
        let a1 = ok(ctx.heap.alloc_array_owned(&[&i10, &i20, &i30]));
        let a2 = ok(ctx.heap.alloc_array_owned(&[&i40, &i50]));
        let out = ok(jit.call_by_name_owned(it.intern("nested_cap_licm"), &mut ctx, &[&a1, &a2]));
        // len_cap(3) + len_loc(1) + len_mut(2) + inner_len(3) + len_car(3) = 12
        assert_eq!(out.as_int(), Some(12));
        let _ = ctx.heap.release(out);
        let _ = ctx.heap.release(a1);
        let _ = ctx.heap.release(a2);
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
