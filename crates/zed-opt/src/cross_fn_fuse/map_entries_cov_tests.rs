//! Unit & coverage tests for `hoist_intra`, `hoist_map_entries`, and `ElseHandle` `ParFold`.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::par_fold_flags::op as pf_op;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ZirError,
    ZirModule, ZirType,
};

use super::{CrossFnFuseConfig, fuse_cross_function_collections};

type TestRes = Result<(), ZirError>;

fn sp() -> Span {
    Span::synthetic()
}
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn fm() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn fs() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn fa() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn emit_eh_const(
    b: &mut ModuleBuilder,
    root: zed_zir::RegionId,
    eb: zed_zir::RegionId,
    atom: SymId,
    c: i64,
) -> Result<zed_zir::ValueId, ZirError> {
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fi())])?;
    let h = b.emit_const(eh, ConstVal::Int(Int::from(c)), fi(), sp())?.1;
    b.set_region_results(eh, &[h])?;
    Ok(b.emit_else_handle(
        root,
        eb,
        &[ElseArm { atom, handler: eh }],
        None,
        &[],
        &[fi()],
        sp(),
    )?
    .1[0])
}

#[derive(Clone, Copy)]
struct EntryFoldOpts {
    with_gamma_set: bool,
    captured_gamma: bool,
    unguarded_prod: bool,
    rhs_acc_and_pure_expr: bool,
    bool_and_fold: bool,
    use_sub_bad: bool,
    with_extra_slots: bool,
    extra_keys_use: bool,
    two_live_accs: bool,
}

fn emit_map_builder(
    b: &mut ModuleBuilder,
    root: zed_zir::RegionId,
    n: zed_zir::ValueId,
    with_gamma_set: bool,
    captured_gamma: bool,
    unguarded: bool,
) -> Result<zed_zir::ValueId, ZirError> {
    let c0 = b
        .emit_const(root, ConstVal::Int(Int::from(0)), fi(), sp())?
        .1;
    let c1 = b
        .emit_const(root, ConstVal::Int(Int::from(1)), fi(), sp())?
        .1;
    let em = b.emit_prim(root, PrimOp::MapMake, &[], fm(), sp())?.1;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fm())],
    )?;
    let v = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi(), sp())?.1;
    let m_next = if with_gamma_set {
        let p = b.emit_prim(tb, PrimOp::Gt, &[tp[0], c0], fb(), sp())?.1;
        if captured_gamma {
            let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(gb0, &[tp[1]])?;
            let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let ms = b
                .emit_prim(gb1, PrimOp::MapSet, &[tp[1], tp[0], v], fm(), sp())?
                .1;
            b.set_region_results(gb1, &[ms])?;
            b.emit_gamma(tb, p, &[], &[gb0, gb1], &[fm()], sp())?.1[0]
        } else {
            // Forward non-map `c1` before `tp[1]` to exercise `is_map` closure on non-map input.
            let (gb0, gp0) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::new(fi()), ParamSpec::new(fm())],
            )?;
            b.set_region_results(gb0, &[gp0[1]])?;
            let (gb1, gp1) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::new(fi()), ParamSpec::new(fm())],
            )?;
            let ms = b
                .emit_prim(gb1, PrimOp::MapSet, &[gp1[1], tp[0], v], fm(), sp())?
                .1;
            b.set_region_results(gb1, &[ms])?;
            b.emit_gamma(tb, p, &[c1, tp[1]], &[gb0, gb1], &[fm()], sp())?
                .1[0]
        }
    } else {
        b.emit_prim(tb, PrimOp::MapSet, &[tp[1], tp[0], v], fm(), sp())?
            .1
    };
    let ni = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi(), sp())?.1;
    let cont = b.emit_prim(tb, PrimOp::Lt, &[ni, n], fb(), sp())?.1;
    b.set_region_results(tb, &[cont, ni, m_next])?;
    if unguarded {
        return Ok(b
            .emit_node(
                root,
                NodeKind::Theta { body: tb },
                &[c0, em],
                &[fi(), fm()],
                sp(),
            )?
            .1[1]);
    }
    let cond = b.emit_prim(root, PrimOp::Lt, &[c0, n], fb(), sp())?.1;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b0, &[c0, em])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let touts = b
        .emit_node(
            b1,
            NodeKind::Theta { body: tb },
            &[c0, em],
            &[fi(), fm()],
            sp(),
        )?
        .1;
    b.set_region_results(b1, &touts)?;
    Ok(
        b.emit_gamma(root, cond, &[], &[b0, b1], &[fi(), fm()], sp())?
            .1[1],
    )
}

fn build_entries_fold_module(opts: EntryFoldOpts) -> Result<(ZirModule, Interner), ZirError> {
    let mut b = ModuleBuilder::new();
    let mut int = Interner::new();
    let nf = int.intern("notFound");
    let _ = int.intern("empty");
    let (fid, root, ps) = b.begin_function(
        int.intern("entries_main"),
        &[ParamSpec::new(fi())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let c0 = b
        .emit_const(root, ConstVal::Int(Int::from(0)), fi(), sp())?
        .1;
    let c1 = b
        .emit_const(root, ConstVal::Int(Int::from(1)), fi(), sp())?
        .1;
    let c2 = b
        .emit_const(root, ConstVal::Int(Int::from(2)), fi(), sp())?
        .1;
    let ctrue = b.emit_const(root, ConstVal::Bool(true), fb(), sp())?.1;
    let m = emit_map_builder(
        &mut b,
        root,
        ps[0],
        opts.with_gamma_set,
        opts.captured_gamma,
        opts.unguarded_prod,
    )?;
    let ks = b.emit_prim(root, PrimOp::MapKeys, &[m], fa(), sp())?.1;
    let extra_klen = if opts.extra_keys_use {
        Some(b.emit_prim(root, PrimOp::ArrayLen, &[ks], fi(), sp())?.1)
    } else {
        None
    };
    let klen = b.emit_prim(root, PrimOp::ArrayLen, &[ks], fi(), sp())?.1;
    let guard = b.emit_prim(root, PrimOp::Lt, &[c0, klen], fb(), sp())?.1;

    let acc_fact = if opts.bool_and_fold { fb() } else { fi() };
    let acc_init = if opts.bool_and_fold { ctrue } else { c0 };
    // Forward `acc_init` through Gamma to exercise `resolve_branch_val` closure.
    let (zbr, zp) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(acc_fact.clone())])?;
    let (rbr, rp) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(acc_fact.clone())])?;
    let licm_len = b.emit_prim(rbr, PrimOp::ArrayLen, &[ks], fi(), sp())?.1;

    let mut t_specs = vec![ParamSpec::new(fi()), ParamSpec::new(acc_fact.clone())];
    let mut t_inits = vec![c0, rp[0]];
    let mut t_facts = vec![fi(), acc_fact.clone()];
    if opts.with_extra_slots {
        t_specs.extend([
            ParamSpec::new(fi()),
            ParamSpec::new(fa()),
            ParamSpec::new(fm()),
        ]);
        t_inits.extend([c0, ks, m]);
        t_facts.extend([fi(), fa(), fm()]);
    }
    t_specs.push(ParamSpec::new(fi()));
    t_inits.push(licm_len);
    t_facts.push(fi());

    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &t_specs)?;
    let (k_src, m_src) = if opts.with_extra_slots {
        (tp[3], tp[4])
    } else {
        (ks, m)
    };
    let k = b
        .emit_prim(tb, PrimOp::ArrayGet, &[k_src, tp[0]], fi(), sp())?
        .1;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let gv = b.emit_prim(eb, PrimOp::MapGet, &[m_src, k], fi(), sp())?.1;
    b.set_region_results(eb, &[gv])?;
    let v = emit_eh_const(&mut b, tb, eb, nf, 0)?;
    let acc_next = if opts.bool_and_fold {
        let pos = b.emit_prim(tb, PrimOp::Gt, &[v, c0], fb(), sp())?.1;
        b.emit_prim(tb, PrimOp::And, &[pos, tp[1]], fb(), sp())?.1
    } else if opts.rhs_acc_and_pure_expr {
        let k2 = b.emit_prim(tb, PrimOp::Mul, &[k, c2], fi(), sp())?.1;
        let term = b.emit_prim(tb, PrimOp::Add, &[k2, v], fi(), sp())?.1;
        b.emit_prim(tb, PrimOp::Add, &[term, tp[1]], fi(), sp())?.1
    } else {
        let op = if opts.use_sub_bad {
            PrimOp::Sub
        } else {
            PrimOp::Add
        };
        let t1 = b.emit_prim(tb, op, &[tp[1], k], fi(), sp())?.1;
        b.emit_prim(tb, op, &[t1, v], fi(), sp())?.1
    };
    let j_next = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi(), sp())?.1;
    let len_p = *tp.last().unwrap_or(&tp[0]);
    let cont = b.emit_prim(tb, PrimOp::Lt, &[j_next, len_p], fb(), sp())?.1;
    let mut t_res = vec![cont, j_next, acc_next];
    if opts.with_extra_slots {
        let dc = b.emit_const(tb, ConstVal::Int(Int::from(9)), fi(), sp())?.1;
        t_res.extend([dc, tp[3], tp[4]]);
    }
    t_res.push(len_p);
    b.set_region_results(tb, &t_res)?;
    let touts = b
        .emit_node(rbr, NodeKind::Theta { body: tb }, &t_inits, &t_facts, sp())?
        .1;
    b.set_region_results(zbr, &[c0, zp[0]])?;
    b.set_region_results(rbr, &[touts[0], touts[1]])?;
    let gouts = b
        .emit_gamma(
            root,
            guard,
            &[acc_init],
            &[zbr, rbr],
            &[fi(), acc_fact],
            sp(),
        )?
        .1;
    let ret = if opts.two_live_accs {
        b.emit_prim(root, PrimOp::Add, &[gouts[0], gouts[1]], fi(), sp())?
            .1
    } else if let Some(ek) = extra_klen {
        b.emit_prim(root, PrimOp::Add, &[gouts[1], ek], fi(), sp())?
            .1
    } else {
        gouts[1]
    };
    b.set_region_results(root, &[ret])?;
    Ok((b.finish(), int))
}

#[test]
fn cov_map_entries_fold_all_variants_and_rejections() -> TestRes {
    let base = EntryFoldOpts {
        with_gamma_set: false,
        captured_gamma: false,
        unguarded_prod: false,
        rhs_acc_and_pure_expr: false,
        bool_and_fold: false,
        use_sub_bad: false,
        with_extra_slots: false,
        extra_keys_use: false,
        two_live_accs: false,
    };
    let good_cases = [
        EntryFoldOpts {
            with_extra_slots: true,
            rhs_acc_and_pure_expr: true,
            ..base
        },
        EntryFoldOpts {
            with_gamma_set: true,
            unguarded_prod: true,
            ..base
        },
        EntryFoldOpts {
            with_gamma_set: true,
            captured_gamma: true,
            bool_and_fold: true,
            ..base
        },
    ];
    for (i, opts) in good_cases.into_iter().enumerate() {
        let (m, int) = build_entries_fold_module(opts)?;
        let res = fuse_cross_function_collections(&m, &int, &CrossFnFuseConfig::default())
            .map_err(|_| ZirError::EmptyGraph)?;
        assert_eq!(res.stats.cross_fn_collections_fused, 1, "good case {i}");
    }
    let bad_cases = [
        EntryFoldOpts {
            use_sub_bad: true,
            ..base
        },
        EntryFoldOpts {
            extra_keys_use: true,
            ..base
        },
        EntryFoldOpts {
            two_live_accs: true,
            ..base
        },
    ];
    for (i, opts) in bad_cases.into_iter().enumerate() {
        let (bad, int) = build_entries_fold_module(opts)?;
        let res = fuse_cross_function_collections(&bad, &int, &CrossFnFuseConfig::default())
            .map_err(|_| ZirError::EmptyGraph)?;
        assert_eq!(res.stats.cross_fn_collections_fused, 0, "bad case {i}");
    }
    Ok(())
}

#[test]
fn cov_intra_else_const_query_and_else_parfold_map_and_set() -> TestRes {
    // 1. Intra-proc Map + ElseHandle { Const(3), MapGet(m, 3) }
    {
        let mut b = ModuleBuilder::new();
        let mut int = Interner::new();
        let nf = int.intern("notFound");
        let _ = int.intern("empty");
        let (fid, root, ps) =
            b.begin_function(int.intern("intra_get"), &[ParamSpec::new(fi())], true, sp())?;
        b.set_entry(fid);
        let m = emit_map_builder(&mut b, root, ps[0], false, false, false)?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let c3 = b.emit_const(eb, ConstVal::Int(Int::from(3)), fi(), sp())?.1;
        let gv = b.emit_prim(eb, PrimOp::MapGet, &[m, c3], fi(), sp())?.1;
        b.set_region_results(eb, &[gv])?;
        let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fi())])?;
        let hm1 = b
            .emit_const(eh, ConstVal::Int(Int::from(-1)), fi(), sp())?
            .1;
        b.set_region_results(eh, &[hm1])?;
        let out = b
            .emit_else_handle(
                root,
                eb,
                &[ElseArm {
                    atom: nf,
                    handler: eh,
                }],
                None,
                &[],
                &[fi()],
                sp(),
            )?
            .1[0];
        b.set_region_results(root, &[out])?;
        let res = fuse_cross_function_collections(&b.finish(), &int, &CrossFnFuseConfig::default())
            .map_err(|_| ZirError::EmptyGraph)?;
        assert_eq!(res.stats.cross_fn_collections_fused, 1);
    }

    // 2. Intra-proc Map + ElseHandle { MapValues|MapKeys(m), ParFold(+) }
    for proj in [PrimOp::MapValues, PrimOp::MapKeys] {
        let mut b = ModuleBuilder::new();
        let mut int = Interner::new();
        let em = int.intern("empty");
        let (fid, root, ps) = b.begin_function(
            int.intern("intra_pf_map"),
            &[ParamSpec::new(fi())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let m = emit_map_builder(&mut b, root, ps[0], false, false, false)?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let vs = b.emit_prim(eb, proj, &[m], fa(), sp())?.1;
        let cf = b
            .emit_const(
                eb,
                ConstVal::Int(Int::from(i64::from(pf_op::ADD))),
                fi(),
                sp(),
            )?
            .1;
        let pf = b.emit_prim(eb, PrimOp::ParFold, &[vs, cf], fi(), sp())?.1;
        b.set_region_results(eb, &[pf])?;
        let out = emit_eh_const(&mut b, root, eb, em, 0)?;
        b.set_region_results(root, &[out])?;
        let res = fuse_cross_function_collections(&b.finish(), &int, &CrossFnFuseConfig::default())
            .map_err(|_| ZirError::EmptyGraph)?;
        assert_eq!(res.stats.cross_fn_collections_fused, 1);
    }

    // 3. Intra-proc Set + ElseHandle { ParFold(s, max) } AND { SeqOrderedValues(s), ParFold(max) }
    for direct_set in [true, false] {
        let mut b = ModuleBuilder::new();
        let mut int = Interner::new();
        let em = int.intern("empty");
        let (fid, root, ps) = b.begin_function(SymId(901), &[ParamSpec::new(fi())], true, sp())?;
        b.set_entry(fid);
        let c0 = b
            .emit_const(root, ConstVal::Int(Int::from(0)), fi(), sp())?
            .1;
        let c1 = b
            .emit_const(root, ConstVal::Int(Int::from(1)), fi(), sp())?
            .1;
        let es = b.emit_prim(root, PrimOp::SetMake, &[], fs(), sp())?.1;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fs())],
        )?;
        let ns = b
            .emit_prim(tb, PrimOp::SetInsert, &[tp[1], tp[0]], fs(), sp())?
            .1;
        let ni = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi(), sp())?.1;
        let cont = b.emit_prim(tb, PrimOp::Lt, &[ni, ps[0]], fb(), sp())?.1;
        b.set_region_results(tb, &[cont, ni, ns])?;
        let s = b
            .emit_node(
                root,
                NodeKind::Theta { body: tb },
                &[c0, es],
                &[fi(), fs()],
                sp(),
            )?
            .1[1];
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let src_v = if direct_set {
            s
        } else {
            b.emit_prim(eb, PrimOp::SeqOrderedValues, &[s], fa(), sp())?
                .1
        };
        let cf = b
            .emit_const(
                eb,
                ConstVal::Int(Int::from(i64::from(pf_op::MAX))),
                fi(),
                sp(),
            )?
            .1;
        let pf = b
            .emit_prim(eb, PrimOp::ParFold, &[src_v, cf], fi(), sp())?
            .1;
        b.set_region_results(eb, &[pf])?;
        let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fi())])?;
        let hm1 = b
            .emit_const(eh, ConstVal::Int(Int::from(-1)), fi(), sp())?
            .1;
        b.set_region_results(eh, &[hm1])?;
        let out = b
            .emit_else_handle(
                root,
                eb,
                &[ElseArm {
                    atom: em,
                    handler: eh,
                }],
                None,
                &[],
                &[fi()],
                sp(),
            )?
            .1[0];
        b.set_region_results(root, &[out])?;
        let res = fuse_cross_function_collections(&b.finish(), &int, &CrossFnFuseConfig::default())
            .map_err(|_| ZirError::EmptyGraph)?;
        assert_eq!(res.stats.cross_fn_collections_fused, 1);
    }
    Ok(())
}
