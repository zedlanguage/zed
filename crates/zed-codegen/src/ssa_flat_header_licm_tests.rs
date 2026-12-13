//! Unit tests sealing `>= 95.0%` R/F/L coverage on `ssa_flat_licm.rs`.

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
        .emit_gamma(tb, cond, &[tps[0]], &[g0, g1], &[int_f.clone()], sp())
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
            &[int_f.clone()],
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
        .emit_theta(tb, nt, &[tps[0]], &[arr_f.clone()], sp())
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
