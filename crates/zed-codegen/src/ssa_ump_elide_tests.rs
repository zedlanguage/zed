//! Unit tests for `ssa_ump_elide` stack-origin propagation and depth bounds.

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType};

use super::UmpLowerState;

#[test]
fn stack_origin_tracks_gamma_load_param_and_depth_limit() -> Result<(), Box<dyn std::error::Error>>
{
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let af = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let bf = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();
    let (mf, mr, mps) = mb.begin_function(f_main, &[ParamSpec::new(af.clone())], true, sp)?;
    mb.set_entry(mf);
    let (_, lp) = mb.emit_load_param(mr, 0, af.clone(), sp)?;
    let (_, kt) = mb.emit_const(mr, ConstVal::Bool(true), bf, sp)?;
    let (gf, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(gf, &[lp])?;
    let (gt, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = mb.emit_const(
        gt,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, a0) = mb.emit_prim(gt, PrimOp::ArrayMake, &[c0], af.clone(), sp)?;
    mb.set_region_results(gt, &[a0])?;
    let (_, gm) = mb.emit_gamma(mr, kt, &[], &[gf, gt], &[af], sp)?;
    mb.set_region_results(mr, &[gm[0]])?;
    let m = mb.finish();
    let rc = zed_zir::plan_module_rc(&m)?;
    let mut st = UmpLowerState::build(&m, &rc, &crate::ssa_lower_frame::FrameLowerIndex::default());
    let mut ex = FastHashSet::default();
    ex.insert(mps[0]);
    assert!(st.is_stack_excluded(&m, &ex, gm[0]));
    assert!(!st.may_originate_on_stack(&m, &ex, gm[0], 0));
    st.frame_excluded.insert(a0);
    assert!(st.is_stack_excluded(&m, &FastHashSet::default(), a0));
    Ok(())
}
