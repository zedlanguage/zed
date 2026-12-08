//! Shared ZIR module builders for `validate_ports_r7_scaling`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType,
};

fn sp() -> Span {
    Span::synthetic()
}

struct PolyStepCtx {
    r: RegionId,
    id_fid: FuncId,
    ho_fn: ValueId,
    p_io: SymId,
    st_io: EdgeFact,
    int_f: EdgeFact,
    unk: EdgeFact,
}

fn emit_poly_step(
    b: &mut ModuleBuilder,
    ctx: &PolyStepCtx,
    i: usize,
    cur_st: ValueId,
    cur_int: ValueId,
) -> Result<(ValueId, ValueId), Box<dyn Error>> {
    let (_, st_d) = b.emit_apply(
        ctx.r,
        ApplyTarget::Direct(ctx.id_fid),
        &[cur_st],
        std::slice::from_ref(&ctx.unk),
        sp(),
    )?;
    let (_, int_d) = b.emit_apply(
        ctx.r,
        ApplyTarget::Direct(ctx.id_fid),
        &[cur_int],
        std::slice::from_ref(&ctx.unk),
        sp(),
    )?;
    let (_, int_sum) = b.emit_prim(
        ctx.r,
        PrimOp::Add,
        &[int_d[0], int_d[0]],
        ctx.int_f.clone(),
        sp(),
    )?;

    let (lb, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ctx.unk.clone())])?;
    b.set_region_results(lb, &[lps[0]])?;
    let (_, lam) = b.emit_lambda(ctx.r, lb, 1, 1, &[], ctx.unk.clone(), sp())?;
    let (_, st_l) = b.emit_apply(
        ctx.r,
        ApplyTarget::Indirect,
        &[lam, st_d[0]],
        std::slice::from_ref(&ctx.unk),
        sp(),
    )?;
    let (_, int_l) = b.emit_apply(
        ctx.r,
        ApplyTarget::Indirect,
        &[lam, int_sum],
        std::slice::from_ref(&ctx.unk),
        sp(),
    )?;
    let (_, c1) = b.emit_const(
        ctx.r,
        ConstVal::Int(Int::from(i as i64)),
        ctx.int_f.clone(),
        sp(),
    )?;
    let (_, int_next) =
        b.emit_prim(ctx.r, PrimOp::Add, &[int_l[0], c1], ctx.int_f.clone(), sp())?;

    let (_, st_ho) = b.emit_apply(
        ctx.r,
        ApplyTarget::Indirect,
        &[ctx.ho_fn, st_l[0]],
        std::slice::from_ref(&ctx.st_io),
        sp(),
    )?;
    let (_, st_next) = b.emit_port_call(
        ctx.r,
        ctx.p_io,
        PortOp::Push,
        &[st_ho[0], int_next],
        std::slice::from_ref(&ctx.st_io),
        sp(),
    )?;
    Ok((st_next[0], int_next))
}

pub(super) fn build_poly_calls_module(n: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk = EdgeFact::unknown();
    let fn_st = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io)],
    });

    let mut b = ModuleBuilder::new();
    let (id_fid, id_r, id_ps) = b.begin_function(
        interner.intern("id_unk"),
        &[ParamSpec::new(unk.clone())],
        false,
        sp(),
    )?;
    b.set_region_results(id_r, &[id_ps[0]])?;

    let (main_fid, r, ps) = b.begin_function(
        interner.intern("main"),
        &[
            ParamSpec::new(st_io.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(fn_st),
        ],
        true,
        sp(),
    )?;
    b.set_entry(main_fid);

    let ctx = PolyStepCtx {
        r,
        id_fid,
        ho_fn: ps[2],
        p_io,
        st_io,
        int_f,
        unk,
    };
    let (mut cur_st, mut cur_int) = (ps[0], ps[1]);
    for i in 0..n {
        (cur_st, cur_int) = emit_poly_step(&mut b, &ctx, i, cur_st, cur_int)?;
    }
    b.set_region_results(r, &[cur_st, cur_int])?;
    Ok(b.finish())
}

fn wire_ring_body(
    b: &mut ModuleBuilder,
    rid: RegionId,
    ps: &[ValueId],
    next_fid: FuncId,
    bool_f: &EdgeFact,
    unk: &EdgeFact,
) -> Result<(), Box<dyn Error>> {
    let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(b0, &[bp0[0]])?;
    let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    let (_, cf) = b.emit_const(b1, ConstVal::Bool(false), bool_f.clone(), sp())?;
    let (_, c0) = b.emit_const(b1, ConstVal::Int(Int::from(0)), unk.clone(), sp())?;
    let (_, call) = b.emit_apply(
        b1,
        ApplyTarget::Direct(next_fid),
        &[cf, bp1[0], c0],
        std::slice::from_ref(unk),
        sp(),
    )?;
    b.set_region_results(b1, &[call[0]])?;
    let (_, g) = b.emit_gamma(
        rid,
        ps[0],
        &[ps[1]],
        &[b0, b1],
        std::slice::from_ref(unk),
        sp(),
    )?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(())
}

pub(super) fn build_mutual_scc_ring_module(n: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk = EdgeFact::unknown();

    let mut b = ModuleBuilder::new();
    let mut funcs = Vec::with_capacity(n);
    for i in 0..n {
        let name = interner.intern(&format!("ring_{i}"));
        let (fid, rid, ps) = b.begin_function(
            name,
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(unk.clone()),
                ParamSpec::new(unk.clone()),
            ],
            false,
            sp(),
        )?;
        funcs.push((fid, rid, ps));
    }

    // Ring call `f_i -> f_{(i+1) % n}` where `ps[1]` is threaded through the ring and
    // `ps[2]` is an independent per-function Unknown param (`n` distinct Poly classes in 1 SCC!).
    for i in 0..n {
        let (_, rid, ref ps) = funcs[i];
        let next_fid = funcs[(i + 1) % n].0;
        wire_ring_body(&mut b, rid, ps, next_fid, &bool_f, &unk)?;
    }

    let (mf, mr, mps) = b.begin_function(
        interner.intern("main_ring"),
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(st_io),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), unk.clone(), sp())?;
    let (_, r1) = b.emit_apply(
        mr,
        ApplyTarget::Direct(funcs[0].0),
        &[mps[0], mps[1], c0],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    let (_, r2) = b.emit_apply(
        mr,
        ApplyTarget::Direct(funcs[0].0),
        &[mps[0], mps[2], c0],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(mr, PrimOp::Add, &[r2[0], r2[0]], int_f, sp())?;
    b.set_region_results(mr, &[r1[0], sum])?;
    Ok(b.finish())
}

pub(super) fn build_nested_gamma_root_consts_module(
    d: usize,
    t: usize,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (mf, mr, mp) = b.begin_function(
        interner.intern("main_nest"),
        &[ParamSpec::new(st_io), ParamSpec::new(bool_f)],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let mut cs = Vec::with_capacity(t);
    for k in 0..t {
        let (_, c) = b.emit_const(mr, ConstVal::Int(Int::from(k as i64)), int_f.clone(), sp())?;
        cs.push(c);
    }
    let (inner, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut last = cs[0];
    for &c in &cs {
        let (_, s) = b.emit_prim(inner, PrimOp::Add, &[c, c], int_f.clone(), sp())?;
        last = s;
    }
    b.set_region_results(inner, &[last])?;
    let mut cur = inner;
    for lvl in 0..d {
        let host = if lvl + 1 == d {
            mr
        } else {
            b.create_region(RegionKind::GammaBranch, &[])?.0
        };
        let (_, go) = b.emit_gamma(host, mp[1], &[], &[cur], std::slice::from_ref(&int_f), sp())?;
        if host != mr {
            b.set_region_results(host, &[go[0]])?;
            cur = host;
        } else {
            b.set_region_results(mr, &[mp[0], go[0]])?;
        }
    }
    Ok(b.finish())
}

pub(super) fn build_nested_gamma_state_tokens_module(
    d: usize,
    t: usize,
    use_root_unit_tokens: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();

    let (drain_fid, drain_r, _) = b.begin_function(
        interner.intern("drain_state"),
        &[ParamSpec::new(st_io.clone())],
        false,
        sp(),
    )?;
    let (_, dz) = b.emit_const(drain_r, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
    b.set_region_results(drain_r, &[dz])?;

    let mut main_params = vec![ParamSpec::new(bool_f)];
    if !use_root_unit_tokens {
        main_params.resize_with(1 + t, || ParamSpec::new(st_io.clone()));
    }
    let (mf, mr, mp) =
        b.begin_function(interner.intern("main_r9_nest"), &main_params, true, sp())?;
    b.set_entry(mf);
    let (_, cu) = b.emit_const(mr, ConstVal::Unit, unit_f, sp())?;
    let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;

    let (inner, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut last = c0;
    if use_root_unit_tokens {
        for k in 0..t {
            let pk = interner.intern(&format!("p_{k}"));
            let st_k = EdgeFact::typed(ZirType::State(pk));
            let _ = b.emit_port_call(inner, pk, PortOp::Push, &[cu, c0], &[st_k], sp())?;
        }
    } else {
        for &sv in &mp[1..] {
            let (_, out) = b.emit_apply(
                inner,
                ApplyTarget::Direct(drain_fid),
                &[sv],
                std::slice::from_ref(&int_f),
                sp(),
            )?;
            last = out[0];
        }
    }
    b.set_region_results(inner, &[last])?;

    let mut cur = inner;
    for lvl in 0..d {
        let host = if lvl + 1 == d {
            mr
        } else {
            b.create_region(RegionKind::GammaBranch, &[])?.0
        };
        let (_, go) = b.emit_gamma(host, mp[0], &[], &[cur], std::slice::from_ref(&int_f), sp())?;
        if host != mr {
            b.set_region_results(host, &[go[0]])?;
            cur = host;
        } else {
            b.set_region_results(mr, &[go[0]])?;
        }
    }
    Ok(b.finish())
}
