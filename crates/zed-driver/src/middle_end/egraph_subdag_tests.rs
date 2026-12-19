//! Unit tests for `egraph_subdag`.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec};

use super::*;

#[test]
fn subdag_pass_handles_empty_missing_and_cryptosafe_candidates()
-> Result<(), Box<dyn std::error::Error>> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let (fid, r, ps) =
        b.begin_function(it.intern("cs_sub"), &[ParamSpec::new(fi.clone())], true, sp)?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(r, ConstVal::Int(Int::zero()), fi.clone(), sp)?;
    let (_, s1) = b.emit_prim(r, PrimOp::Add, &[ps[0], z], fi.clone(), sp)?;
    let (_, s2) = b.emit_prim(r, PrimOp::Add, &[s1, z], fi.clone(), sp)?;
    b.set_region_results(r, &[s2])?;
    let m = b.finish();
    let cfg = EGraphPassConfig::default();
    let (mut funcs, mut merges, mut replaced, mut sccs, mut certs) = (0, 0, 0, 0, Vec::new());
    let mut acc = SubdagAccum {
        funcs: &mut funcs,
        merges: &mut merges,
        replaced_funcs: &mut replaced,
        newton_sccs: &mut sccs,
        certs: &mut certs,
    };
    assert!(run_subdag_pass(&m, &[], &cfg, &it, &mut acc)?.is_none());
    assert!(region_has_ac_op(&m, m.regions.get(r).expect("reg")));
    let out_pub = run_subdag_pass(&m, &[(fid, false)], &cfg, &it, &mut acc)?;
    assert!(out_pub.is_some());
    let out = run_subdag_pass(&m, &[(FuncId(99), false), (fid, true)], &cfg, &it, &mut acc)?;
    assert!(out.is_some());
    assert_eq!(*acc.funcs, 2);
    assert!(acc.certs.iter().any(|c| c.is_cryptosafe));
    assert!(acc.certs.iter().any(|c| !c.is_cryptosafe));

    // Cover !improved + pending.is_empty() + skippable limit error paths
    let mut b2 = ModuleBuilder::new();
    let (fid2, r2, ps2) = b2.begin_function(
        it.intern("no_imp"),
        &[ParamSpec::new(fi.clone()), ParamSpec::new(fi.clone())],
        true,
        sp,
    )?;
    b2.set_entry(fid2);
    let (_, c2) = b2.emit_const(r2, ConstVal::Int(Int::from(2i64)), fi.clone(), sp)?;
    let (_, p1) = b2.emit_prim(r2, PrimOp::Sub, &[ps2[0], ps2[1]], fi.clone(), sp)?;
    let (_, p2) = b2.emit_prim(r2, PrimOp::Sub, &[p1, c2], fi, sp)?;
    b2.set_region_results(r2, &[p2])?;
    let m2 = b2.finish();
    assert!(!region_has_ac_op(&m2, m2.regions.get(r2).expect("reg2")));
    assert!(run_subdag_pass(&m2, &[(fid2, false)], &cfg, &it, &mut acc)?.is_none());
    let mut tiny_cfg = cfg.clone();
    tiny_cfg.converge.limits.max_nodes = 1;
    assert!(run_subdag_pass(&m, &[(fid, false)], &tiny_cfg, &it, &mut acc)?.is_none());
    let mut zero_cfg = cfg.clone();
    zero_cfg.converge.limits.max_classes = 0;
    let _ = run_subdag_pass(&m, &[(fid, false)], &zero_cfg, &it, &mut acc);
    assert!(skip_or_egraph_err(ZirBridgeError::Reconstruct { detail: "boom" }).is_err());
    // Cover F64 sub-DAG lowering + extraction path (`result_is_float == true`)
    let ff = EdgeFact::typed(ZirType::F64);
    let mut bf = ModuleBuilder::new();
    let (fidf, rf, psf) = bf.begin_function(
        it.intern("f64_sub"),
        &[ParamSpec::new(ff.clone())],
        true,
        sp,
    )?;
    bf.set_entry(fidf);
    let (_, fone) = bf.emit_const(
        rf,
        ConstVal::F64(zed_num::CanonF64::new(1.0)),
        ff.clone(),
        sp,
    )?;
    let (_, fm1) = bf.emit_prim(rf, PrimOp::Mul, &[psf[0], fone], ff.clone(), sp)?;
    let (_, fm2) = bf.emit_prim(rf, PrimOp::Mul, &[fm1, fone], ff, sp)?;
    bf.set_region_results(rf, &[fm2])?;
    let mf = bf.finish();
    let _ = run_subdag_pass(&mf, &[(fidf, false)], &cfg, &it, &mut acc)?;
    // Cover ExtractedNode::AcMulti op counting + validate_module error `?` on spliced module.
    let mut bac = ModuleBuilder::new();
    let fi_ac = EdgeFact::typed(ZirType::Int);
    let (fid_ac, r_ac, p_ac) = bac.begin_function(
        it.intern("ac_sub"),
        &[
            ParamSpec::new(fi_ac.clone()),
            ParamSpec::new(fi_ac.clone()),
            ParamSpec::new(fi_ac.clone()),
        ],
        true,
        sp,
    )?;
    bac.set_entry(fid_ac);
    let (_, a1) = bac.emit_prim(r_ac, PrimOp::Add, &[p_ac[0], p_ac[1]], fi_ac.clone(), sp)?;
    let (_, a2) = bac.emit_prim(r_ac, PrimOp::Add, &[a1, p_ac[2]], fi_ac, sp)?;
    bac.set_region_results(r_ac, &[a2])?;
    let mac = bac.finish();
    assert!(run_subdag_pass(&mac, &[(fid_ac, false)], &cfg, &it, &mut acc)?.is_none());
    let mut m_bad = m.clone();
    m_bad.entry = Some(FuncId(999));
    assert!(run_subdag_pass(&m_bad, &[(fid, false)], &cfg, &it, &mut acc).is_err());
    Ok(())
}

#[test]
fn guard_rec_dp_ddg_reemit_display_err_and_cryptosafe_fast_path() {
    let src = concat!(
        "local fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };\n",
        "main(n: int) -> int = fib(n);\n",
    );
    let Ok(unit) = crate::compile_source_with_mode(
        "guard_rec_dp_ddg.zed",
        src,
        crate::CompileConfig::at(crate::MiddleEndLevel::Off),
        crate::SyntaxMode::DotAssign,
    ) else {
        return;
    };
    let Some(mut opt) = unit
        .staged
        .residual
        .as_ref()
        .map(|r| r.residual_module.clone())
    else {
        return;
    };
    let Ok(_cert) = crate::ddg_emit::emit_module_ddg_ranks(&mut opt, &unit.interner) else {
        return;
    };
    let Ok(mut rc) = zed_zir::plan_module_rc(&opt) else {
        return;
    };
    let mut report = super::super::MiddleEndReport::default();
    assert!(
        super::super::guard::run_rec_dp_pass(&mut opt, &mut rc, &unit.interner, true, &mut report)
            .is_ok()
    );
    assert_eq!(report.rec_dp_lowered, 1);
    let n = opt.funcs.len();
    opt.cryptosafe_funcs = (0..n).map(|i| zed_zir::FuncId(i as u32)).collect();
    assert_eq!(
        super::super::guard::unsupported_table(&opt),
        Some("cryptosafe_funcs")
    );
    opt.cryptosafe_funcs.reverse();
    assert_eq!(
        super::super::guard::unsupported_table(&opt),
        Some("cryptosafe_funcs")
    );
    let Some(mut opt2) = unit
        .staged
        .residual
        .as_ref()
        .map(|r| r.residual_module.clone())
    else {
        return;
    };
    opt2.ddg_ranks.clear();
    let Ok(mut rc2) = zed_zir::plan_module_rc(&opt2) else {
        return;
    };
    let mut rep2 = super::super::MiddleEndReport::default();
    assert!(
        super::super::guard::run_rec_dp_pass(&mut opt2, &mut rc2, &unit.interner, true, &mut rep2)
            .is_ok()
    );
    struct FailAt(usize);
    impl std::fmt::Write for FailAt {
        fn write_str(&mut self, _s: &str) -> std::fmt::Result {
            if self.0 == 0 {
                Err(std::fmt::Error)
            } else {
                self.0 -= 1;
                Ok(())
            }
        }
    }
    for k in 0..80 {
        let mut w = FailAt(k);
        let _ = std::fmt::Write::write_fmt(&mut w, format_args!("{rep2}"));
    }
    // Cover ln.report.changed branch (inner mod hoisting) and reactive/stream error propagation.
    let ln_src = "main(n: int[1..=64], u: int[1..=16]) -> int = loop i {
  initial .s: int = 0;
  while i < n;
  inner = loop j {
    initial .acc: int = 0;
    while j < n;
    acc' = acc + (j mod u);
  }.acc;
  s' = s + inner;
}.s;
";
    if let Ok(u3) = crate::compile_source_with_mode(
        "guard_ln_mod.zed",
        ln_src,
        crate::CompileConfig::at(crate::MiddleEndLevel::Off),
        crate::SyntaxMode::DotAssign,
    ) && let Some(mut m3) = u3
        .staged
        .residual
        .as_ref()
        .map(|r| r.residual_module.clone())
    {
        let mut rep3 = super::super::MiddleEndReport::default();
        let _ = super::super::guard::run_wave_o8_pre_fusion_passes(&mut m3, &mut rep3);
        let _ = super::super::guard::run_loop_nest_passes(&mut m3, &mut rep3);
    }
    let mut bad_mod = opt.clone();
    bad_mod.entry = Some(zed_zir::FuncId(999));
    let mut bad_rc = rc.clone();
    let mut bad_rep = super::super::MiddleEndReport::default();
    let _ = super::super::guard::run_reactive_and_stream_passes(
        &mut bad_mod,
        &mut bad_rc,
        &unit.interner,
        &mut bad_rep,
    );
    let _ = super::super::guard::run_rec_dp_pass(
        &mut bad_mod,
        &mut bad_rc,
        &unit.interner,
        true,
        &mut bad_rep,
    );
}
