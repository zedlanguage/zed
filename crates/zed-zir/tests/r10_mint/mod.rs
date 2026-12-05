//! Shared module builders for Round-10 root-port mint accounting tests
//! (`validate_ports_r10.rs`) and PMU benchmarks (`validate_ports_r10_scaling.rs`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::slice::from_ref;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, RegionId, RegionKind,
    ValueId, ZirError, ZirModule, ZirType,
};

pub type Built = Result<(ZirModule, Interner), Box<dyn Error>>;

pub fn sp() -> Span {
    Span::synthetic()
}

pub fn int(b: &mut ModuleBuilder, r: RegionId, k: i64) -> Result<ValueId, ZirError> {
    let fact = EdgeFact::typed(ZirType::Int);
    Ok(b.emit_const(r, ConstVal::Int(Int::from(k)), fact, sp())?.1)
}

/// Mints the root token of `port` in region `r` (root `Unit` const used as state input).
pub fn mint(b: &mut ModuleBuilder, r: RegionId, port: SymId) -> Result<(), ZirError> {
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let (_, u) = b.emit_const(r, ConstVal::Unit, unit_f, sp())?;
    let k = int(b, r, 7)?;
    let st = EdgeFact::typed(ZirType::State(port));
    b.emit_port_call(r, port, PortOp::Push, &[u, k], from_ref(&st), sp())?;
    Ok(())
}

fn port(i: &mut Interner, k: usize) -> SymId {
    i.intern(&format!("p_{k}"))
}

/// `mint_all()` mints `ports` distinct ports once; `main(b)` holds `calls` nested
/// two-branch Gammas whose branches call `mint_all()` on mutually exclusive paths
/// (`calls + 1` call sites). Module size is `O(ports + calls)`.
pub fn build_gamma_fanout(calls: usize, ports: usize) -> Built {
    let mut i = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (mint_fid, mint_r, _) = b.begin_function(i.intern("mint_all"), &[], false, sp())?;
    for k in 0..ports {
        let pk = port(&mut i, k);
        mint(&mut b, mint_r, pk)?;
    }
    let z = int(&mut b, mint_r, 0)?;
    b.set_region_results(mint_r, &[z])?;
    let (mf, mr, mp) = b.begin_function(i.intern("main"), &[ParamSpec::new(bool_f)], true, sp())?;
    b.set_entry(mf);
    let call = ApplyTarget::Direct(mint_fid);
    let (inner, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, o) = b.emit_apply(inner, call, &[], from_ref(&int_f), sp())?;
    b.set_region_results(inner, &[o[0]])?;
    let mut cur = inner;
    for lvl in 0..calls {
        let host = if lvl + 1 == calls {
            mr
        } else {
            b.create_region(RegionKind::GammaBranch, &[])?.0
        };
        let (call_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, co) = b.emit_apply(call_br, call, &[], from_ref(&int_f), sp())?;
        b.set_region_results(call_br, &[co[0]])?;
        let (_, go) = b.emit_gamma(host, mp[0], &[], &[cur, call_br], from_ref(&int_f), sp())?;
        b.set_region_results(host, &[go[0]])?;
        cur = host;
    }
    Ok((b.finish(), i))
}

/// Call chain `f_0 -> f_1 -> ... -> f_{n-1}` with entry `f_0`; `f_k` mints its own port
/// `p_k` iff `k >= first_minter`. The callee `f_1` therefore mints (transitively)
/// `n - max(first_minter, 1)` distinct ports.
pub fn build_mint_chain(n: usize, first_minter: usize) -> Built {
    let mut i = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let mut funcs = Vec::with_capacity(n);
    for k in 0..n {
        let (fid, rid, _) = b.begin_function(i.intern(&format!("f_{k}")), &[], k == 0, sp())?;
        funcs.push((fid, rid));
    }
    b.set_entry(funcs[0].0);
    for k in 0..n {
        let (_, rid) = funcs[k];
        if k >= first_minter {
            let pk = port(&mut i, k);
            mint(&mut b, rid, pk)?;
        }
        if k + 1 < n {
            let next = ApplyTarget::Direct(funcs[k + 1].0);
            let (_, o) = b.emit_apply(rid, next, &[], from_ref(&int_f), sp())?;
            b.set_region_results(rid, &[o[0]])?;
        } else {
            let z = int(&mut b, rid, 0)?;
            b.set_region_results(rid, &[z])?;
        }
    }
    Ok((b.finish(), i))
}

/// One SCC ring `ring_k(b) = if b { mint p_{k mod ports} } else { ring_{k+1 mod n}(b) }`
/// called from `main(b)`; with `extra_mint`, `main` also mints `p_0` after the call.
pub fn build_mint_ring(n: usize, ports: usize, extra_mint: bool) -> Built {
    let mut i = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let mut funcs = Vec::with_capacity(n);
    for k in 0..n {
        let name = i.intern(&format!("ring_{k}"));
        funcs.push(b.begin_function(name, &[ParamSpec::new(bool_f.clone())], false, sp())?);
    }
    for k in 0..n {
        let (_, rid, ref ps) = funcs[k];
        let next = ApplyTarget::Direct(funcs[(k + 1) % n].0);
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let pk = port(&mut i, k % ports);
        mint(&mut b, b0, pk)?;
        let z = int(&mut b, b0, 0)?;
        b.set_region_results(b0, &[z])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, o) = b.emit_apply(b1, next, &[ps[0]], from_ref(&int_f), sp())?;
        b.set_region_results(b1, &[o[0]])?;
        let (_, g) = b.emit_gamma(rid, ps[0], &[], &[b0, b1], from_ref(&int_f), sp())?;
        b.set_region_results(rid, &[g[0]])?;
    }
    let (mf, mr, mp) = b.begin_function(i.intern("main"), &[ParamSpec::new(bool_f)], true, sp())?;
    b.set_entry(mf);
    let first = ApplyTarget::Direct(funcs[0].0);
    let (_, r) = b.emit_apply(mr, first, &[mp[0]], from_ref(&int_f), sp())?;
    if extra_mint {
        let p0 = port(&mut i, 0);
        mint(&mut b, mr, p0)?;
    }
    b.set_region_results(mr, &[r[0]])?;
    Ok((b.finish(), i))
}
