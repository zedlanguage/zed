//! Error-propagation and pure-prefix predicate unit tests for `ssa_flat_else`.

use cranelift_module::default_libcall_names;
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, NodeId, ParamSpec,
    PrimOp, RegionKind, ZirType, plan_module_rc,
};

use crate::proof_opts::analyze_module_opts;
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_flat_else::{AnalysisCtx, is_pure_unboxed_prefix_node};
use crate::ssa_lower::lower_module;
use crate::ssa_share::ShareLowerIndex;
use crate::{AtomTable, OptLevel, host_isa};

#[test]
fn pure_prefix_covers_float_add_cmp_div_and_error_propagation()
-> Result<(), Box<dyn std::error::Error>> {
    let sp = Span::synthetic();
    let (f64_f, i_f, b_f) = (
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let ps_def = [ParamSpec::new(f64_f.clone()), ParamSpec::new(i_f.clone())];
    let (fid, r, ps) = b.begin_function(it.intern("prefix_mix"), &ps_def, true, sp)?;
    b.set_entry(fid);
    let (n_fadd, fsum) = b.emit_prim(r, PrimOp::Add, &[ps[0], ps[0]], f64_f, sp)?;
    let (n_lt, cmp) = b.emit_prim(r, PrimOp::Lt, &[fsum, ps[0]], b_f, sp)?;
    let (n_div, q) = b.emit_prim(r, PrimOp::Div, &[ps[1], ps[1]], i_f, sp)?;
    let (_, tup) = b.emit_prim(
        r,
        PrimOp::TupleMake,
        &[fsum, cmp, q],
        EdgeFact::default(),
        sp,
    )?;
    b.set_region_results(r, &[tup])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let opt = analyze_module_opts(&m, &rc, true);
    let share = ShareLowerIndex::build(&m, None, false)?;
    let ctx = AnalysisCtx {
        zir: &m,
        rc: &rc,
        opt: &opt,
        share: &share,
    };
    assert!(!is_pure_unboxed_prefix_node(ctx, NodeId(9999)));
    assert!(is_pure_unboxed_prefix_node(ctx, n_fadd));
    assert!(is_pure_unboxed_prefix_node(ctx, n_lt));
    assert!(!is_pure_unboxed_prefix_node(ctx, n_div));
    let atoms = AtomTable::from_interner(&mut it);
    let i64_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(100)),
    ));
    let f64_t = EdgeFact::typed(ZirType::F64);
    for case in 0..3u8 {
        let mut mb = ModuleBuilder::new();
        let bytes_f = EdgeFact::typed(ZirType::Bytes);
        let bf = EdgeFact::typed(ZirType::Bool);
        let (f, r0, ps0) = mb.begin_function(
            it.intern("err_prop"),
            &[
                ParamSpec::new(bytes_f),
                ParamSpec::new(bf),
                ParamSpec::new(i64_f.clone()),
                ParamSpec::new(f64_t.clone()),
            ],
            true,
            sp,
        )?;
        mb.set_entry(f);
        let (bad_nid, out_v) = if case == 0 {
            let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
            let (bn, bad) =
                mb.emit_prim(eb, PrimOp::BitAnd, &[ps0[2], ps0[2]], i64_f.clone(), sp)?;
            let (_, g) = mb.emit_prim(eb, PrimOp::BytesGet, &[ps0[0], bad], i64_f.clone(), sp)?;
            mb.set_region_results(eb, &[g])?;
            let oob = it.intern("outOfBounds");
            let ap = [ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))];
            let (eh, _) = mb.create_region(RegionKind::ElseHandler, &ap)?;
            let (_, z) = mb.emit_const(eh, ConstVal::Int(Int::from(0)), i64_f.clone(), sp)?;
            mb.set_region_results(eh, &[z])?;
            let e = mb
                .emit_else_handle(
                    r0,
                    eb,
                    &[ElseArm {
                        atom: oob,
                        handler: eh,
                    }],
                    None,
                    &[],
                    std::slice::from_ref(&i64_f),
                    sp,
                )?
                .1[0];
            (bn, e)
        } else {
            let (bf_r, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
            let (bt_r, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
            let (n1, vf) = if case == 1 {
                mb.emit_prim(bf_r, PrimOp::Add, &[ps0[3], ps0[3]], f64_t.clone(), sp)?
            } else {
                mb.emit_const(bf_r, ConstVal::F64(CanonF64::new(1.0)), f64_t.clone(), sp)?
            };
            let (n2, vt) = if case == 2 {
                mb.emit_prim(bt_r, PrimOp::Add, &[ps0[3], ps0[3]], f64_t.clone(), sp)?
            } else {
                mb.emit_const(bt_r, ConstVal::F64(CanonF64::new(2.0)), f64_t.clone(), sp)?
            };
            mb.set_region_results(bf_r, &[vf])?;
            mb.set_region_results(bt_r, &[vt])?;
            let g = mb
                .emit_gamma(
                    r0,
                    ps0[1],
                    &[],
                    &[bf_r, bt_r],
                    std::slice::from_ref(&f64_t),
                    sp,
                )?
                .1[0];
            (if case == 1 { n1 } else { n2 }, g)
        };
        mb.set_region_results(r0, &[out_v])?;
        let mut zm = mb.finish();
        let zrc = plan_module_rc(&zm)?;
        let zopt = analyze_module_opts(&zm, &zrc, true);
        if let Some(n) = zm.nodes.get_mut(bad_nid) {
            n.inputs.len = 0;
        }
        let isa = host_isa(OptLevel::Speed)?;
        let ob = ObjectBuilder::new(isa, "flat_else_err", default_libcall_names())?;
        let mut obj = ObjectModule::new(ob);
        let rt = declare_rt_symbols(&mut obj)?;
        assert!(lower_module(&zm, &zrc, &zopt, &mut obj, rt, atoms, 0).is_err());
    }
    Ok(())
}
