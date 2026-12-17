//! Deterministic seeded RVSDG ZIR module generators for UMP-6A adversarial fuzzing.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::AtomTable;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, ForkMode, IntInterval, JoinMode,
    ModuleBuilder, ParForkEmitSpec, ParamSpec, PrimOp, RegionKind, WorkQuantum, ZirModule, ZirType,
};

pub struct Rng(u64);

impl Rng {
    pub const fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn range(&mut self, n: usize) -> usize {
        if n == 0 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }

    pub fn coin(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

pub fn sp() -> Span {
    Span::synthetic()
}

pub fn i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(-10_000),
        Int::from(10_000),
    )))
}

pub fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

pub fn arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

pub fn map_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

pub fn set_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}

pub fn tup2_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}

pub struct BuiltMod {
    pub module: ZirModule,
    pub interner: Interner,
    pub atoms: AtomTable,
    pub jit_runnable: bool,
    pub input_arr: Vec<i64>,
}

fn c_int(
    mb: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    v: i64,
) -> Result<zed_zir::ValueId, Box<dyn Error>> {
    Ok(mb
        .emit_const(r, ConstVal::Int(Int::from(v)), i64_f(), sp())?
        .1)
}

/// Shape 0: Nested 2-way/3-way Gamma mixing Unique, KnownShared, Dynamic, and outer captures.
fn gen_nested_gamma(rng: &mut Rng) -> Result<BuiltMod, Box<dyn Error>> {
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let f_main = it.intern("main");
    let mut mb = ModuleBuilder::new();
    let pspecs = [ParamSpec::new(arr_f()), ParamSpec::new(i64_f())];
    let (fid, r0, ps) = mb.begin_function(f_main, &pspecs, true, sp())?;
    mb.set_entry(fid);
    let (c0, c1, c2) = (
        c_int(&mut mb, r0, 0)?,
        c_int(&mut mb, r0, rng.range(7) as i64 + 1)?,
        c_int(&mut mb, r0, rng.range(9) as i64 + 2)?,
    );
    let (_, outer_u) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1, c2], arr_f(), sp())?;
    let (_, shared_a) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c2], arr_f(), sp())?;
    let (_, sh_len) = mb.emit_prim(r0, PrimOp::ArrayLen, &[shared_a], i64_f(), sp())?;
    let (_, cond_o) = mb.emit_prim(r0, PrimOp::Gt, &[ps[1], c0], bool_f(), sp())?;

    let (b0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, b0_p) = mb.emit_prim(b0, PrimOp::ArrayPush, &[outer_u, c1], arr_f(), sp())?;
    let (_, b0_s) = mb.emit_prim(b0, PrimOp::ArraySet, &[b0_p, c0, sh_len], arr_f(), sp())?;
    mb.set_region_results(b0, &[b0_s])?;

    let (b1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cond_i) = mb.emit_prim(b1, PrimOp::Lt, &[ps[1], c2], bool_f(), sp())?;
    let (i0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let src = if rng.coin() { ps[0] } else { shared_a };
    let (_, i0_v) = mb.emit_prim(i0, PrimOp::ArrayPush, &[src, c2], arr_f(), sp())?;
    mb.set_region_results(i0, &[i0_v])?;
    let (i1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, i1_v) = mb.emit_prim(i1, PrimOp::ArrayPush, &[outer_u, c2], arr_f(), sp())?;
    mb.set_region_results(i1, &[i1_v])?;
    let (_, ig) = mb.emit_gamma(b1, cond_i, &[], &[i0, i1], &[arr_f()], sp())?;
    mb.set_region_results(b1, &[ig[0]])?;

    let (_, g_out) = mb.emit_gamma(r0, cond_o, &[], &[b0, b1], &[arr_f()], sp())?;
    let (_, tup) = mb.emit_prim(r0, PrimOp::TupleMake, &[sh_len, c1], tup2_f(), sp())?;
    let (_, t0) = mb.emit_prim(r0, PrimOp::TupleGet(0), &[tup], i64_f(), sp())?;
    let (_, gl) = mb.emit_prim(r0, PrimOp::ArrayLen, &[g_out[0]], i64_f(), sp())?;
    let (_, ans) = mb.emit_prim(r0, PrimOp::Add, &[gl, t0], i64_f(), sp())?;
    mb.set_region_results(r0, &[ans])?;
    Ok(BuiltMod {
        module: mb.finish(),
        interner: it,
        atoms,
        jit_runnable: true,
        input_arr: vec![1, 2],
    })
}

/// Shape 1: Theta loops with linear Unique ArrayPush/ArraySet/MapSet + outer capture.
fn gen_theta_loop(rng: &mut Rng) -> Result<BuiltMod, Box<dyn Error>> {
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let f_main = it.intern("main");
    let mut mb = ModuleBuilder::new();
    let pspecs = [ParamSpec::new(arr_f()), ParamSpec::new(i64_f())];
    let (fid, r0, ps) = mb.begin_function(f_main, &pspecs, true, sp())?;
    mb.set_entry(fid);
    let (c0, c1) = (c_int(&mut mb, r0, 0)?, c_int(&mut mb, r0, 1)?);
    let lim = c_int(&mut mb, r0, rng.range(4) as i64 + 2)?;
    let (_, init_a) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_f(), sp())?;
    let (_, init_m) = mb.emit_prim(r0, PrimOp::MapMake, &[c0, c1], map_f(), sp())?;
    let (_, outer_a) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_f(), sp())?;

    let tspecs = [
        ParamSpec::new(i64_f()),
        ParamSpec::new(arr_f()),
        ParamSpec::new(map_f()),
    ];
    let (body, bps) = mb.create_region(RegionKind::ThetaBody, &tspecs)?;
    let (_, i_next) = mb.emit_prim(body, PrimOp::Add, &[bps[0], c1], i64_f(), sp())?;
    let (_, cont) = mb.emit_prim(body, PrimOp::Lt, &[i_next, lim], bool_f(), sp())?;
    let (_, a_p) = mb.emit_prim(body, PrimOp::ArrayPush, &[bps[1], i_next], arr_f(), sp())?;
    let a_next = if rng.coin() {
        mb.emit_prim(body, PrimOp::ArraySet, &[a_p, c0, i_next], arr_f(), sp())?
            .1
    } else {
        a_p
    };
    let (_, m_next) = mb.emit_prim(
        body,
        PrimOp::MapSet,
        &[bps[2], i_next, i_next],
        map_f(),
        sp(),
    )?;
    if rng.coin() {
        let (_, ol) = mb.emit_prim(body, PrimOp::ArrayLen, &[outer_a], i64_f(), sp())?;
        let _ = mb.emit_prim(body, PrimOp::Add, &[ol, ps[1]], i64_f(), sp())?;
    }
    mb.set_region_results(body, &[cont, i_next, a_next, m_next])?;
    let out_fs = [i64_f(), arr_f(), map_f()];
    let (_, outs) = mb.emit_theta(r0, body, &[c0, init_a, init_m], &out_fs, sp())?;
    let (_, alen) = mb.emit_prim(r0, PrimOp::ArrayLen, &[outs[1]], i64_f(), sp())?;
    let (_, mlen) = mb.emit_prim(r0, PrimOp::MapLen, &[outs[2]], i64_f(), sp())?;
    let (_, sum) = mb.emit_prim(r0, PrimOp::Add, &[alen, mlen], i64_f(), sp())?;
    mb.set_region_results(r0, &[sum])?;
    Ok(BuiltMod {
        module: mb.finish(),
        interner: it,
        atoms,
        jit_runnable: true,
        input_arr: vec![1, 2],
    })
}

/// Shape 2: ElseHandle error-restitution arms (`#outOfBounds` / `#notFound`).
fn gen_else_handle(rng: &mut Rng) -> Result<BuiltMod, Box<dyn Error>> {
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let (f_main, a_oob, a_nf) = (
        it.intern("main"),
        it.intern("outOfBounds"),
        it.intern("notFound"),
    );
    let mut mb = ModuleBuilder::new();
    let pspecs = [ParamSpec::new(arr_f()), ParamSpec::new(i64_f())];
    let (fid, r0, ps) = mb.begin_function(f_main, &pspecs, true, sp())?;
    mb.set_entry(fid);
    let c1 = c_int(&mut mb, r0, 1)?;
    let idx = c_int(&mut mb, r0, if rng.coin() { 99 } else { 0 })?;
    let (_, mp) = mb.emit_prim(r0, PrimOp::MapMake, &[c1, idx], map_f(), sp())?;
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let use_map = rng.coin();
    let (_, vb) = if use_map {
        mb.emit_prim(eb, PrimOp::MapGet, &[mp, idx], EdgeFact::unknown(), sp())?
    } else {
        mb.emit_prim(
            eb,
            PrimOp::ArrayGet,
            &[ps[0], idx],
            EdgeFact::unknown(),
            sp(),
        )?
    };
    mb.set_region_results(eb, &[vb])?;
    let hspec = [ParamSpec::new(EdgeFact::unknown())];
    let (eh, _) = mb.create_region(RegionKind::ElseHandler, &hspec)?;
    let (_, ra) = mb.emit_prim(eh, PrimOp::ArrayMake, &[c1, ps[1]], arr_f(), sp())?;
    let (_, rl) = mb.emit_prim(eh, PrimOp::ArrayLen, &[ra], i64_f(), sp())?;
    mb.set_region_results(eh, &[rl])?;
    let (ed, _) = mb.create_region(RegionKind::ElseHandler, &hspec)?;
    mb.set_region_results(ed, &[c1])?;
    let arm = ElseArm {
        atom: if use_map { a_nf } else { a_oob },
        handler: eh,
    };
    let (_, eo) = mb.emit_else_handle(r0, eb, &[arm], Some(ed), &[], &[i64_f()], sp())?;
    mb.set_region_results(r0, &[eo[0]])?;
    Ok(BuiltMod {
        module: mb.finish(),
        interner: it,
        atoms,
        jit_runnable: true,
        input_arr: vec![10, 20],
    })
}

/// Shape 3: Multi-caller private helpers mixing Unique, Dynamic, and self-recursion.
fn gen_multi_caller_helpers(rng: &mut Rng) -> Result<BuiltMod, Box<dyn Error>> {
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let (f_u, f_x, f_r, f_m) = (
        it.intern("pu"),
        it.intern("px"),
        it.intern("pr"),
        it.intern("main"),
    );
    let mut mb = ModuleBuilder::new();
    let pspecs = [ParamSpec::new(arr_f()), ParamSpec::new(i64_f())];
    let (u_fid, r_u, ups) = mb.begin_function(f_u, &pspecs, false, sp())?;
    let (_, uo) = mb.emit_prim(r_u, PrimOp::ArrayPush, &[ups[0], ups[1]], arr_f(), sp())?;
    mb.set_region_results(r_u, &[uo])?;

    let (x_fid, r_x, xps) = mb.begin_function(f_x, &pspecs, false, sp())?;
    let (_, xo) = mb.emit_prim(r_x, PrimOp::ArrayPush, &[xps[0], xps[1]], arr_f(), sp())?;
    mb.set_region_results(r_x, &[xo])?;

    let (rc_fid, r_rc, rcps) = mb.begin_function(f_r, &pspecs, false, sp())?;
    let (z0, z1) = (c_int(&mut mb, r_rc, 0)?, c_int(&mut mb, r_rc, 1)?);
    let (_, done) = mb.emit_prim(r_rc, PrimOp::Le, &[rcps[1], z0], bool_f(), sp())?;
    let (rb0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(rb0, &[rcps[0]])?;
    let (rb1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, p1) = mb.emit_prim(rb1, PrimOp::ArrayPush, &[rcps[0], rcps[1]], arr_f(), sp())?;
    let (_, nm1) = mb.emit_prim(rb1, PrimOp::Sub, &[rcps[1], z1], i64_f(), sp())?;
    let (_, rr) = mb.emit_apply(
        rb1,
        ApplyTarget::Direct(rc_fid),
        &[p1, nm1],
        &[arr_f()],
        sp(),
    )?;
    mb.set_region_results(rb1, &[rr[0]])?;
    let (_, rg) = mb.emit_gamma(r_rc, done, &[], &[rb0, rb1], &[arr_f()], sp())?;
    mb.set_region_results(r_rc, &[rg[0]])?;

    let (m_fid, r_m, mps) = mb.begin_function(f_m, &pspecs, true, sp())?;
    mb.set_entry(m_fid);
    let c1 = c_int(&mut mb, r_m, rng.range(3) as i64 + 1)?;
    let (_, a1) = mb.emit_prim(r_m, PrimOp::ArrayMake, &[c1], arr_f(), sp())?;
    let (_, a2) = mb.emit_prim(r_m, PrimOp::ArrayMake, &[c1], arr_f(), sp())?;
    let (_, r1) = mb.emit_apply(r_m, ApplyTarget::Direct(u_fid), &[a1, c1], &[arr_f()], sp())?;
    let (_, r2) = mb.emit_apply(r_m, ApplyTarget::Direct(x_fid), &[a2, c1], &[arr_f()], sp())?;
    let (_, r3) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(x_fid),
        &[mps[0], c1],
        &[arr_f()],
        sp(),
    )?;
    let (_, r4) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(rc_fid),
        &[r1[0], c1],
        &[arr_f()],
        sp(),
    )?;
    let (_, l2) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[r2[0]], i64_f(), sp())?;
    let (_, l3) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[r3[0]], i64_f(), sp())?;
    let (_, l4) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[r4[0]], i64_f(), sp())?;
    let (_, s1) = mb.emit_prim(r_m, PrimOp::Add, &[l2, l3], i64_f(), sp())?;
    let (_, s2) = mb.emit_prim(r_m, PrimOp::Add, &[s1, l4], i64_f(), sp())?;
    mb.set_region_results(r_m, &[s2])?;
    Ok(BuiltMod {
        module: mb.finish(),
        interner: it,
        atoms,
        jit_runnable: true,
        input_arr: vec![5, 6],
    })
}

/// Shape 4: @cryptosafe, @memoized, and ParFork isolation boundaries.
fn gen_isolation_boundaries(rng: &mut Rng) -> Result<BuiltMod, Box<dyn Error>> {
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let (f_ct, f_mm, f_m) = (it.intern("ct"), it.intern("mm"), it.intern("main"));
    let mut mb = ModuleBuilder::new();
    let (ct_fid, r_ct, _) = mb.begin_function(f_ct, &[], false, sp())?;
    let ck = c_int(&mut mb, r_ct, 7)?;
    let (_, ca) = mb.emit_prim(r_ct, PrimOp::ArrayMake, &[ck], arr_f(), sp())?;
    let (_, cl) = mb.emit_prim(r_ct, PrimOp::ArrayLen, &[ca], i64_f(), sp())?;
    mb.set_region_results(r_ct, &[cl])?;

    let (mm_fid, r_mm, _) = mb.begin_function(f_mm, &[], false, sp())?;
    let mk = c_int(&mut mb, r_mm, 3)?;
    let (_, ma) = mb.emit_prim(r_mm, PrimOp::ArrayMake, &[mk], arr_f(), sp())?;
    mb.set_region_results(r_mm, &[ma])?;

    let pspecs = [ParamSpec::new(arr_f()), ParamSpec::new(i64_f())];
    let (m_fid, r0, _) = mb.begin_function(f_m, &pspecs, true, sp())?;
    mb.set_entry(m_fid);
    let k1 = c_int(&mut mb, r0, rng.range(5) as i64 + 1)?;
    let (_, ct_r) = mb.emit_apply(r0, ApplyTarget::Direct(ct_fid), &[], &[i64_f()], sp())?;
    let (_, mm_r) = mb.emit_apply(r0, ApplyTarget::Direct(mm_fid), &[], &[arr_f()], sp())?;
    let (_, mp) = mb.emit_prim(r0, PrimOp::ArrayPush, &[mm_r[0], k1], arr_f(), sp())?;
    let (_, ml) = mb.emit_prim(r0, PrimOp::ArrayLen, &[mp], i64_f(), sp())?;
    let use_par = rng.coin();
    let out = if use_par {
        let (p0, _) = mb.create_region(RegionKind::ParForkBranch, &[])?;
        let (_, pa) = mb.emit_prim(p0, PrimOp::ArrayMake, &[k1], arr_f(), sp())?;
        let (_, pa2) = mb.emit_prim(p0, PrimOp::ArrayPush, &[pa, k1], arr_f(), sp())?;
        mb.set_region_results(p0, &[pa2])?;
        let (p1, _) = mb.create_region(RegionKind::ParForkBranch, &[])?;
        let (_, pb) = mb.emit_prim(p1, PrimOp::ArrayMake, &[k1], arr_f(), sp())?;
        mb.set_region_results(p1, &[pb])?;
        let q = WorkQuantum::constant(64, 64, 0);
        let spec = ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[p0, p1],
            branch_quanta: vec![q, q],
            out_facts: &[arr_f(), arr_f()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        };
        let (_, po) = mb.emit_par_fork(r0, spec, sp())?;
        let (_, pl) = mb.emit_prim(r0, PrimOp::ArrayLen, &[po[0]], i64_f(), sp())?;
        mb.emit_prim(r0, PrimOp::Add, &[pl, ct_r[0]], i64_f(), sp())?
            .1
    } else {
        mb.emit_prim(r0, PrimOp::Add, &[ml, ct_r[0]], i64_f(), sp())?
            .1
    };
    mb.set_region_results(r0, &[out])?;
    let mut m = mb.finish();
    m.cryptosafe_funcs.push(ct_fid);
    m.memoized_funcs.push(mm_fid);
    Ok(BuiltMod {
        module: m,
        interner: it,
        atoms,
        jit_runnable: !use_par,
        input_arr: vec![1],
    })
}

/// Shape 5: RecordMake/With/Get, Tuple, MapMake/Set/Get, SetMake/Insert, ClosureMake.
fn gen_rich_aggregates(rng: &mut Rng) -> Result<BuiltMod, Box<dyn Error>> {
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let (f_main, k_x, k_y) = (it.intern("main"), it.intern("x"), it.intern("y"));
    let rec_f = EdgeFact::typed(ZirType::Record(vec![
        (k_x, ZirType::Int),
        (k_y, ZirType::Int),
    ]));
    let mut mb = ModuleBuilder::new();
    let pspecs = [ParamSpec::new(arr_f()), ParamSpec::new(i64_f())];
    let (fid, r0, ps) = mb.begin_function(f_main, &pspecs, true, sp())?;
    mb.set_entry(fid);
    let (_, kx_v) = mb.emit_const(
        r0,
        ConstVal::Atom(k_x),
        EdgeFact::typed(ZirType::Atom(Some(k_x))),
        sp(),
    )?;
    let (_, ky_v) = mb.emit_const(
        r0,
        ConstVal::Atom(k_y),
        EdgeFact::typed(ZirType::Atom(Some(k_y))),
        sp(),
    )?;
    let c1 = c_int(&mut mb, r0, rng.range(11) as i64 + 1)?;
    let c2 = c_int(&mut mb, r0, rng.range(11) as i64 + 2)?;
    let (_, r_0) = mb.emit_prim(
        r0,
        PrimOp::RecordMake,
        &[kx_v, c1, ky_v, c2],
        rec_f.clone(),
        sp(),
    )?;
    let (_, r_1) = mb.emit_prim(r0, PrimOp::RecordWith(k_x), &[r_0, ps[1]], rec_f, sp())?;
    let (_, rx) = mb.emit_prim(r0, PrimOp::RecordGet(k_x), &[r_1], i64_f(), sp())?;
    let (_, s0) = mb.emit_prim(r0, PrimOp::SetMake, &[c1], set_f(), sp())?;
    let (_, s1) = mb.emit_prim(r0, PrimOp::SetInsert, &[s0, c2], set_f(), sp())?;
    let (_, sl) = mb.emit_prim(r0, PrimOp::SetLen, &[s1], i64_f(), sp())?;
    let (_, m0) = mb.emit_prim(r0, PrimOp::MapMake, &[c1, rx], map_f(), sp())?;
    let (_, m1) = mb.emit_prim(r0, PrimOp::MapSet, &[m0, c2, sl], map_f(), sp())?;
    let (_, ml) = mb.emit_prim(r0, PrimOp::MapLen, &[m1], i64_f(), sp())?;
    let (_, arr) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1, c2], arr_f(), sp())?;
    let (_, arr1) = mb.emit_prim(r0, PrimOp::ArrayPush, &[arr, ml], arr_f(), sp())?;
    let (_, al) = mb.emit_prim(r0, PrimOp::ArrayLen, &[arr1], i64_f(), sp())?;
    let lspecs = [ParamSpec::new(i64_f()), ParamSpec::new(i64_f())];
    let (lam_r, lps) = mb.create_region(RegionKind::Lambda, &lspecs)?;
    let (_, lv) = mb.emit_prim(lam_r, PrimOp::Add, &[lps[0], lps[1]], i64_f(), sp())?;
    mb.set_region_results(lam_r, &[lv])?;
    let (_, clo) = mb.emit_lambda(r0, lam_r, 1, 1, &[c1], EdgeFact::unknown(), sp())?;
    let (_, cl_out) = mb.emit_apply(r0, ApplyTarget::Indirect, &[clo, al], &[i64_f()], sp())?;
    let (_, ans) = mb.emit_prim(r0, PrimOp::Add, &[cl_out[0], sl], i64_f(), sp())?;
    mb.set_region_results(r0, &[ans])?;
    Ok(BuiltMod {
        module: mb.finish(),
        interner: it,
        atoms,
        jit_runnable: true,
        input_arr: vec![3, 4],
    })
}

pub fn gen_module_by_shape(shape: usize, rng: &mut Rng) -> Result<BuiltMod, Box<dyn Error>> {
    match shape % 6 {
        0 => gen_nested_gamma(rng),
        1 => gen_theta_loop(rng),
        2 => gen_else_handle(rng),
        3 => gen_multi_caller_helpers(rng),
        4 => gen_isolation_boundaries(rng),
        _ => gen_rich_aggregates(rng),
    }
}
