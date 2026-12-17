//! Third targeted Slice B coverage suite closing final `zed-codegen` regions.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    AotConfig, AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif, emit_module_object,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, SourceMap, Span};
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, DomainSummary, EdgeFact, IntInterval, IntrinsicId,
    IntrinsicTag, ModuleBuilder, ParamSpec, PrimOp, RegionKind, TargetArch, TierVariantEntry,
    ZirLinalgOp, ZirLinalgTag, ZirStructuredKind, ZirType, cpu_feat, plan_module_rc,
};

type Res = Result<(), Box<dyn Error>>;

#[test]
fn slice_b_cov3_close_linalg_slp_intrinsics_and_match_gen() -> Res {
    let mut interner = Interner::new();
    let mut sm = SourceMap::new();
    let fid0 = sm.add_file("cov3.zed", "let x = 1\nlet y = 2\n")?;
    let sp = Span::new(fid0, BytePos(0), BytePos(9));
    let mut mb = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let i_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(i64::MIN), Int::from(i64::MAX)),
    ));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk = EdgeFact::unknown();

    // 1. SLP: diamond dependency DAG + 3 f64 Divs across depths.
    let (rs, pss) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
        ],
    )?;
    let (_, d1) = mb.emit_prim(rs, PrimOp::Div, &[pss[0], pss[1]], f64_f.clone(), sp)?;
    let (_, x) = mb.emit_prim(rs, PrimOp::Add, &[pss[2], pss[3]], f64_f.clone(), sp)?;
    let (_, y) = mb.emit_prim(rs, PrimOp::Add, &[x, x], f64_f.clone(), sp)?;
    let (_, z) = mb.emit_prim(rs, PrimOp::Add, &[y, x], f64_f.clone(), sp)?;
    let (_, d2) = mb.emit_prim(rs, PrimOp::Div, &[z, pss[4]], f64_f.clone(), sp)?;
    let (_, u) = mb.emit_prim(rs, PrimOp::Add, &[d1, d1], f64_f.clone(), sp)?;
    let (_, d3) = mb.emit_prim(rs, PrimOp::Div, &[u, pss[1]], f64_f.clone(), sp)?;
    let (_, s1) = mb.emit_prim(rs, PrimOp::Add, &[d2, d3], f64_f.clone(), sp)?;
    mb.set_region_results(rs, &[s1])?;
    let slp_fid = mb.add_function(interner.intern("slp_dep_and_indep"), rs, true, sp)?;

    // 2. Intrinsic callees: 2-arg boxed word (BitRotl -> intrinsics_emit.rs:362), pop_word, aes, bad arity/type.
    let (r_pop, p_pop) = mb.create_region(RegionKind::Function, &[ParamSpec::new(unk.clone())])?;
    mb.set_region_results(r_pop, &[p_pop[0]])?;
    let pop_w_fid = mb.add_function(interner.intern("pop_word"), r_pop, false, sp)?;

    let (r_rot, p_rot) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
    )?;
    mb.set_region_results(r_rot, &[p_rot[0]])?;
    let rot_w_fid = mb.add_function(interner.intern("rotl_word"), r_rot, true, sp)?;

    let (r_aes, p_aes) = mb.create_region(RegionKind::Function, &[ParamSpec::new(i_f.clone())])?;
    mb.set_region_results(r_aes, &[p_aes[0]])?;
    let aes_fid = mb.add_function(interner.intern("aes_non_scalar"), r_aes, false, sp)?;

    let (r_clz2, p_clz2) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec::new(i_f.clone()), ParamSpec::new(i_f.clone())],
    )?;
    mb.set_region_results(r_clz2, &[p_clz2[0]])?;
    let clz2_fid = mb.add_function(interner.intern("clz_arity2"), r_clz2, true, sp)?;

    let (r_clzf, p_clzf) =
        mb.create_region(RegionKind::Function, &[ParamSpec::new(f64_f.clone())])?;
    mb.set_region_results(r_clzf, &[p_clzf[0]])?;
    let clzf_fid = mb.add_function(interner.intern("clz_f64"), r_clzf, true, sp)?;

    // 3. Cryptosafe multi-tier function + opposite-ownership tier (base Owned via TupleMake, t0 Borrowed).
    let (rcs_b, pcs_b) = mb.create_region(RegionKind::Function, &[ParamSpec::new(unk.clone())])?;
    let (_, tup_b) = mb.emit_prim(
        rcs_b,
        PrimOp::TupleMake,
        &[pcs_b[0], pcs_b[0]],
        unk.clone(),
        sp,
    )?;
    mb.set_region_results(rcs_b, &[tup_b])?;
    let cs_base = mb.add_function(interner.intern("cs_tier_base"), rcs_b, true, sp)?;

    let (rcs_0, _pcs_0) = mb.create_region(RegionKind::Function, &[ParamSpec::new(unk.clone())])?;
    let (_, z0) = mb.emit_const(rcs_0, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    mb.set_region_results(rcs_0, &[z0])?;
    let cs_t0 = mb.add_function(interner.intern("cs_tier_t0"), rcs_0, false, sp)?;

    let (rcs_1, pcs_1) = mb.create_region(RegionKind::Function, &[ParamSpec::new(unk.clone())])?;
    let (_, tup_1) = mb.emit_prim(
        rcs_1,
        PrimOp::TupleMake,
        &[pcs_1[0], pcs_1[0]],
        unk.clone(),
        sp,
    )?;
    mb.set_region_results(rcs_1, &[tup_1])?;
    let cs_t1 = mb.add_function(interner.intern("cs_tier_t1"), rcs_1, false, sp)?;

    // Lambda calling pop_word inside a module with cryptosafe_funcs non-empty -> intrinsics_emit.rs:200.
    let mk_v3_edge = |mb: &mut ModuleBuilder,
                      interner: &mut Interner,
                      name: &str|
     -> Result<zed_zir::FuncId, Box<dyn Error>> {
        let (r, ps) = mb.create_region(
            RegionKind::Function,
            &[
                ParamSpec::new(unk.clone()),
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(f64_f.clone()),
            ],
        )?;
        let (rlam, plam) = mb.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
        let (_, lres) = mb.emit_apply(
            rlam,
            ApplyTarget::Direct(pop_w_fid),
            &[plam[0]],
            std::slice::from_ref(&unk),
            sp,
        )?;
        mb.set_region_results(rlam, &[lres[0]])?;
        let _ = mb.emit_lambda(r, rlam, 1, 1, &[], unk.clone(), sp)?;
        let (_, _) = mb.emit_apply(
            r,
            ApplyTarget::Direct(pop_w_fid),
            &[ps[0]],
            std::slice::from_ref(&unk),
            sp,
        )?;
        let (_, _) = mb.emit_apply(
            r,
            ApplyTarget::Direct(rot_w_fid),
            &[ps[0], ps[0]],
            std::slice::from_ref(&unk),
            sp,
        )?;
        let (_, _) = mb.emit_apply(
            r,
            ApplyTarget::Direct(rot_w_fid),
            &[ps[1], ps[0]],
            std::slice::from_ref(&unk),
            sp,
        )?;
        let (_, _) = mb.emit_apply(
            r,
            ApplyTarget::Direct(aes_fid),
            &[ps[1]],
            std::slice::from_ref(&i_f),
            sp,
        )?;
        let (_, _) = mb.emit_apply(
            r,
            ApplyTarget::Direct(clz2_fid),
            &[ps[1], ps[1]],
            std::slice::from_ref(&i_f),
            sp,
        )?;
        let (_, _) = mb.emit_apply(
            r,
            ApplyTarget::Direct(clzf_fid),
            &[ps[2]],
            std::slice::from_ref(&f64_f),
            sp,
        )?;
        let (_, _) = mb.emit_apply(
            r,
            ApplyTarget::Direct(cs_base),
            &[ps[0]],
            std::slice::from_ref(&unk),
            sp,
        )?;
        let (_, _) = mb.emit_prim(
            r,
            PrimOp::TargetHasIntrinsic(IntrinsicId::BitBswap),
            &[],
            bool_f.clone(),
            sp,
        )?;
        mb.set_region_results(r, &[ps[1]])?;
        Ok(mb.add_function(interner.intern(name), r, name == "v3_edge_base", sp)?)
    };
    let v3_base = mk_v3_edge(&mut mb, &mut interner, "v3_edge_base")?;
    let v3_t0 = mk_v3_edge(&mut mb, &mut interner, "v3_edge_t0")?;
    let v3_t1 = mk_v3_edge(&mut mb, &mut interner, "v3_edge_t1")?;

    // 4. Linalg Symmetric with real Span + SourceMap + emit_dwarf.
    let (r_la, p_la) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
    )?;
    mb.set_region_results(r_la, &[p_la[0]])?;
    let la_dbg = mb.add_function(interner.intern("la_sym_dbg"), r_la, true, sp)?;

    // 5. Gamma switch chain on RecordField (Atom) with lexical outer `pm[0]` (0 branch params) -> match_gen.rs:306, 334!
    let field_tag = interner.intern("tag");
    let atoms_list = [
        interner.intern("k0"),
        interner.intern("k1"),
        interner.intern("k2"),
        interner.intern("k3"),
    ];
    let (rm, pm) = mb.create_region(RegionKind::Function, &[ParamSpec::new(unk.clone())])?;
    let outer_rec = pm[0];
    let mut cur_r = rm;
    let mut g_stack = Vec::new();
    for (idx, &sym) in atoms_list.iter().enumerate() {
        let (_, fv) = mb.emit_prim(
            cur_r,
            PrimOp::RecordGet(field_tag),
            &[outer_rec],
            unk.clone(),
            sp,
        )?;
        let (_, eq) = mb.emit_prim(cur_r, PrimOp::AtomIs(sym), &[fv], bool_f.clone(), sp)?;
        let (r_then, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v_hit) = mb.emit_const(
            r_then,
            ConstVal::Int(Int::from(idx as i64)),
            i_f.clone(),
            sp,
        )?;
        mb.set_region_results(r_then, &[v_hit])?;
        let (r_else, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        g_stack.push((cur_r, eq, r_then, r_else));
        cur_r = r_else;
    }
    let (_, v_def) = mb.emit_const(cur_r, ConstVal::Int(Int::from(-1)), i_f.clone(), sp)?;
    mb.set_region_results(cur_r, &[v_def])?;
    let mut prev_res = v_def;
    while let Some((pr, eq, r_then, r_else)) = g_stack.pop() {
        mb.set_region_results(r_else, &[prev_res])?;
        let (_, g_out) = mb.emit_gamma(
            pr,
            eq,
            &[],
            &[r_else, r_then],
            std::slice::from_ref(&i_f),
            sp,
        )?;
        prev_res = g_out[0];
    }
    mb.set_region_results(rm, &[prev_res])?;
    let match_rec_fid = mb.add_function(interner.intern("match_rec_field_atom"), rm, true, sp)?;

    // 5b. 4-arm Int switch on RecordField -> hits match_gen.rs:346-350 (release_src for SwitchKind::Int).
    let (rm2, pm2) = mb.create_region(RegionKind::Function, &[ParamSpec::new(unk.clone())])?;
    let outer_rec2 = pm2[0];
    let mut cur_r2 = rm2;
    let mut g_stack2 = Vec::new();
    for k in 0_i64..4 {
        let (_, fv) = mb.emit_prim(
            cur_r2,
            PrimOp::RecordGet(field_tag),
            &[outer_rec2],
            unk.clone(),
            sp,
        )?;
        let (_, ck) = mb.emit_const(cur_r2, ConstVal::Int(Int::from(k)), i_f.clone(), sp)?;
        let (_, eq) = mb.emit_prim(cur_r2, PrimOp::Eq, &[fv, ck], bool_f.clone(), sp)?;
        let (r_then, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v_hit) =
            mb.emit_const(r_then, ConstVal::Int(Int::from(k + 10)), i_f.clone(), sp)?;
        mb.set_region_results(r_then, &[v_hit])?;
        let (r_else, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        g_stack2.push((cur_r2, eq, r_then, r_else));
        cur_r2 = r_else;
    }
    let (_, v_def2) = mb.emit_const(cur_r2, ConstVal::Int(Int::from(-2)), i_f.clone(), sp)?;
    mb.set_region_results(cur_r2, &[v_def2])?;
    let mut prev2 = v_def2;
    while let Some((pr, eq, r_then, r_else)) = g_stack2.pop() {
        mb.set_region_results(r_else, &[prev2])?;
        let (_, g_out) = mb.emit_gamma(
            pr,
            eq,
            &[],
            &[r_else, r_then],
            std::slice::from_ref(&i_f),
            sp,
        )?;
        prev2 = g_out[0];
    }
    mb.set_region_results(rm2, &[prev2])?;
    let match_rec_int_fid =
        mb.add_function(interner.intern("match_rec_field_int"), rm2, true, sp)?;

    // 5c. 4-arm Int switch on Bool scrutinee -> hits match_gen.rs:355-359 (_ => zero, fls).
    let (rm3, pm3) = mb.create_region(RegionKind::Function, &[ParamSpec::new(bool_f.clone())])?;
    let b_scrut = pm3[0];
    let mut cur_r3 = rm3;
    let mut g_stack3 = Vec::new();
    for k in 0_i64..4 {
        let (_, ck) = mb.emit_const(cur_r3, ConstVal::Int(Int::from(k)), i_f.clone(), sp)?;
        let (_, eq) = mb.emit_prim(cur_r3, PrimOp::Eq, &[b_scrut, ck], bool_f.clone(), sp)?;
        let (r_then, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v_hit) =
            mb.emit_const(r_then, ConstVal::Int(Int::from(k + 20)), i_f.clone(), sp)?;
        mb.set_region_results(r_then, &[v_hit])?;
        let (r_else, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        g_stack3.push((cur_r3, eq, r_then, r_else));
        cur_r3 = r_else;
    }
    let (_, v_def3) = mb.emit_const(cur_r3, ConstVal::Int(Int::from(-3)), i_f.clone(), sp)?;
    mb.set_region_results(cur_r3, &[v_def3])?;
    let mut prev3 = v_def3;
    while let Some((pr, eq, r_then, r_else)) = g_stack3.pop() {
        mb.set_region_results(r_else, &[prev3])?;
        let (_, g_out) = mb.emit_gamma(
            pr,
            eq,
            &[],
            &[r_else, r_then],
            std::slice::from_ref(&i_f),
            sp,
        )?;
        prev3 = g_out[0];
    }
    mb.set_region_results(rm3, &[prev3])?;
    let match_bool_int_fid = mb.add_function(interner.intern("match_bool_int"), rm3, true, sp)?;

    // Entry calling all targets so none are pruned.
    let (re, pe) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(unk),
            ParamSpec::new(i_f.clone()),
            ParamSpec::new(f64_f.clone()),
        ],
    )?;
    let (_, _) = mb.emit_apply(
        re,
        ApplyTarget::Direct(v3_base),
        &[pe[0], pe[1], pe[2]],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    let (_, _) = mb.emit_apply(
        re,
        ApplyTarget::Direct(match_rec_fid),
        &[pe[0]],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    let (_, _) = mb.emit_apply(
        re,
        ApplyTarget::Direct(match_rec_int_fid),
        &[pe[0]],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    let (_, cb) = mb.emit_const(re, ConstVal::Bool(true), bool_f, sp)?;
    let (_, _) = mb.emit_apply(
        re,
        ApplyTarget::Direct(match_bool_int_fid),
        &[cb],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    let (_, _) = mb.emit_apply(
        re,
        ApplyTarget::Direct(slp_fid),
        &[pe[2], pe[2], pe[2], pe[2], pe[2]],
        &[f64_f],
        sp,
    )?;
    let (_, _) = mb.emit_apply(
        re,
        ApplyTarget::Direct(la_dbg),
        &[pe[0], pe[0]],
        &[EdgeFact::unknown()],
        sp,
    )?;
    let (_, _) = mb.emit_apply(
        re,
        ApplyTarget::Direct(aes_fid),
        &[pe[1]],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    mb.set_region_results(re, &[pe[1]])?;
    let entry_fid = mb.add_function(interner.intern("entry_cov3"), re, true, sp)?;

    mb.set_entry(entry_fid);
    let mut zir = mb.finish();
    zir.intrinsics.push(IntrinsicTag {
        func: pop_w_fid,
        id: IntrinsicId::BitPopcount,
    });
    zir.intrinsics.push(IntrinsicTag {
        func: rot_w_fid,
        id: IntrinsicId::BitRotl,
    });
    zir.intrinsics.push(IntrinsicTag {
        func: aes_fid,
        id: IntrinsicId::CryptoAesEncRound,
    });
    zir.intrinsics.push(IntrinsicTag {
        func: clz2_fid,
        id: IntrinsicId::BitClz,
    });
    zir.intrinsics.push(IntrinsicTag {
        func: clzf_fid,
        id: IntrinsicId::BitClz,
    });
    zir.cryptosafe_funcs.push(cs_base);
    zir.cpu_tiers = vec![
        CpuTierSpec::baseline(TargetArch::X86_64),
        CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::X86_V3),
    ];
    zir.tier_variants.push(TierVariantEntry {
        base_func: v3_base,
        tier_idx: 0,
        variant_func: v3_t0,
    });
    zir.tier_variants.push(TierVariantEntry {
        base_func: v3_base,
        tier_idx: 1,
        variant_func: v3_t1,
    });
    zir.tier_variants.push(TierVariantEntry {
        base_func: cs_base,
        tier_idx: 0,
        variant_func: cs_t0,
    });
    zir.tier_variants.push(TierVariantEntry {
        base_func: cs_base,
        tier_idx: 1,
        variant_func: cs_t1,
    });
    zir.linalg_tags.push(ZirLinalgTag {
        func: la_dbg,
        op: ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::Symmetric,
            n: None,
            rhs_cols: None,
        },
        layout: None,
        dim_mismatch_atom: interner.intern("dimensionMismatch"),
        singular_atom: interner.intern("singularMatrix"),
    });

    let atoms = AtomTable::from_interner(&mut interner);
    let rc = plan_module_rc(&zir)?;
    let _clif = dump_module_clif(&zir, &rc, atoms, OptLevel::Speed, true)?;
    let _jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            atoms,
            ..JitConfig::default()
        },
    )?;
    let aot_cfg = AotConfig {
        emit_dwarf: true,
        emit_main: true,
        atoms,
        ..AotConfig::default()
    };
    let aot = emit_module_object(&zir, &rc, Some(&sm), Some(&interner), &aot_cfg)?;
    assert!(!aot.bytes.is_empty());

    let mut zir_bad_tier = zir.clone();
    zir_bad_tier.cpu_tiers[1] = CpuTierSpec::from_host_mask(TargetArch::Aarch64, cpu_feat::X86_V3);
    let _ = JitModule::compile(&zir_bad_tier, &rc, JitConfig::default());

    let mut zir_bad_la = zir;
    zir_bad_la.linalg_tags[0].op = ZirLinalgOp::MatmulDense {
        m: Some(usize::MAX),
        k: Some(usize::MAX),
        n: Some(usize::MAX),
        swizzle: None,
    };
    assert!(JitModule::compile(&zir_bad_la, &rc, JitConfig::default()).is_err());
    Ok(())
}
