use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionKind,
    ZirError, ZirModule, ZirType,
};

fn add_state_helper(b: &mut ModuleBuilder, interner: &mut Interner) -> Result<(), ZirError> {
    let syn = Span::synthetic();
    let io = interner.intern("io");
    let st_f = EdgeFact::typed(ZirType::State(io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, sr, sp) = b.begin_function(
        interner.intern("state_side"),
        &[ParamSpec::new(st_f.clone())],
        false,
        syn,
    )?;
    let (_, c1) = b.emit_const(sr, ConstVal::Int(Int::from(1)), int_f, syn)?;
    let (_, out) = b.emit_port_call(
        sr,
        io,
        PortOp::Push,
        &[sp[0], c1],
        std::slice::from_ref(&st_f),
        syn,
    )?;
    b.set_region_results(sr, &out)?;
    Ok(())
}

/// Builds `n` sequential self-recursive loops `L_0 -> L_1 -> ... -> L_{n-1}` where `L_{k+1}`
/// is defined in, and tail-called from, the exit branch of `L_k` (`R10-U5` / `R10-E2`).
pub(super) fn build_chained_exit_loops_res(
    n: usize,
    with_state: bool,
) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::unknown();

    let mut b = ModuleBuilder::new();
    if with_state {
        add_state_helper(&mut b, &mut interner)?;
    }
    let (fid, r0, ps) = b.begin_function(
        interner.intern("chained_exit_loops"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let mut host = r0;
    let mut cur_arg = ps[1];
    let mut stages = Vec::with_capacity(n);
    for _ in 0..n {
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
        )?;
        let (b_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c1) = b.emit_const(b_rec, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
        let (_, inc) = b.emit_prim(b_rec, PrimOp::Add, &[lp[1], c1], int_f.clone(), syn)?;
        let (_, rc) = b.emit_apply(
            b_rec,
            ApplyTarget::Indirect,
            &[lp[0], lp[0], inc],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(b_rec, &rc)?;
        let (b_exit, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        stages.push((host, cur_arg, lr, b_rec, b_exit));
        host = b_exit;
        cur_arg = lp[1];
    }
    b.set_region_results(host, &[cur_arg])?;

    for &(host_r, arg_v, lr, b_rec, b_exit) in stages.iter().rev() {
        let (_, g) = b.emit_gamma(
            lr,
            ps[0],
            &[],
            &[b_rec, b_exit],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(lr, &g)?;
        let (_, lv) = b.emit_lambda(host_r, lr, 2, 1, &[], unk_f.clone(), syn)?;
        let (_, entry) = b.emit_apply(
            host_r,
            ApplyTarget::Indirect,
            &[lv, lv, arg_v],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(host_r, &entry)?;
    }
    Ok(b.finish())
}

pub(super) fn build_diamond_join_with_state_res(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let mut b = ModuleBuilder::new();
    add_state_helper(&mut b, &mut interner)?;
    let (fid, r0, ps) = b.begin_function(
        interner.intern("diamond_state_chain"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);
    let (base_r, bp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(base_r, &[bp[0]])?;
    let (_, mut next_v) = b.emit_lambda(r0, base_r, 1, 1, &[], fn_f.clone(), syn)?;
    for _ in 1..n {
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(fn_f.clone()),
            ],
        )?;
        let mut brs = Vec::with_capacity(2);
        for k in 1..=2i64 {
            let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, ck) = b.emit_const(br, ConstVal::Int(Int::from(k)), int_f.clone(), syn)?;
            let (_, ak) = b.emit_prim(br, PrimOp::Add, &[lp[0], ck], int_f.clone(), syn)?;
            let (_, rk) = b.emit_apply(
                br,
                ApplyTarget::Indirect,
                &[lp[2], ak],
                std::slice::from_ref(&int_f),
                syn,
            )?;
            b.set_region_results(br, &rk)?;
            brs.push(br);
        }
        let (_, g) = b.emit_gamma(lr, lp[1], &[], &brs, std::slice::from_ref(&int_f), syn)?;
        b.set_region_results(lr, &g)?;
        let (_, lv) = b.emit_lambda(r0, lr, 1, 1, &[ps[0], next_v], fn_f.clone(), syn)?;
        next_v = lv;
    }
    let (_, call) = b.emit_apply(r0, ApplyTarget::Indirect, &[next_v, ps[1]], &[int_f], syn)?;
    b.set_region_results(r0, &call)?;
    Ok(b.finish())
}
