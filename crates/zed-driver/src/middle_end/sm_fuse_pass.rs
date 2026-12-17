//! Release middle-end bridge for [`zed_opt::fuse_state_machines`]
//! (Unified Memory Plan Phase UMP-5: Law M4 producer-consumer state-machine
//! product co-specialization).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::{SmFuseConfig, fuse_state_machines};
use zed_zir::{ModuleRcPlan, ZirModule};

use super::validate_and_plan_rc;
use crate::DriverError;

/// Runs Law M4 producer-consumer state-machine product co-specialization over
/// `opt` in `MiddleEndLevel::Release` (skipped when `!allow_rec_transform` or
/// `@cryptosafe`), refreshing DDG edge ranks and `rc` when at least one pair
/// fuses.
pub(super) fn run_sm_fuse_pass(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
) -> Result<bool, DriverError> {
    if !allow_rec_transform || !opt.cryptosafe_funcs.is_empty() {
        return Ok(false);
    }
    let had_ddg = !opt.ddg_ranks.is_empty();
    let res = fuse_state_machines(opt, interner, &SmFuseConfig::release());
    if res.stats.total_fusions() == 0 {
        return Ok(false);
    }
    if had_ddg {
        crate::ddg_emit::emit_module_ddg_ranks(opt, interner)?;
    }
    validate_and_plan_rc(opt).map(|new_rc| {
        *rc = new_rc;
        true
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType};

    fn build_sm_fusible_zir() -> (ZirModule, Interner) {
        let sp = Span::synthetic();
        let mut it = Interner::new();
        let fi = EdgeFact::typed(ZirType::Int);
        let fb = EdgeFact::typed(ZirType::Bool);
        let arr_ty = ZirType::Array(Box::new(ZirType::Int));
        let fa = EdgeFact::typed(arr_ty.clone());
        let mut b = ModuleBuilder::new();
        let (root, rp) = b
            .create_region(
                RegionKind::Function,
                &[ParamSpec::typed(None, ZirType::Int)],
            )
            .expect("root");
        let n = rp[0];
        let fid = b
            .add_function(it.intern("pipeline"), root, true, sp)
            .expect("fn");
        let (_, zero) = b
            .emit_const(root, ConstVal::Int(Int::zero()), fi.clone(), sp)
            .expect("0");
        let (_, one) = b
            .emit_const(root, ConstVal::Int(Int::one()), fi.clone(), sp)
            .expect("1");
        let (_, empty) = b
            .emit_prim(root, PrimOp::ArrayMake, &[], fa.clone(), sp)
            .expect("mk");

        let (p_body, pp) = b
            .create_region(
                RegionKind::ThetaBody,
                &[
                    ParamSpec::typed(None, ZirType::Int),
                    ParamSpec::typed(None, arr_ty),
                ],
            )
            .expect("pb");
        let (_, parr1) = b
            .emit_prim(p_body, PrimOp::ArrayPush, &[pp[1], pp[0]], fa.clone(), sp)
            .expect("push");
        let (_, pi2) = b
            .emit_prim(p_body, PrimOp::Add, &[pp[0], one], fi.clone(), sp)
            .expect("inc");
        let (_, pcont) = b
            .emit_prim(p_body, PrimOp::Lt, &[pi2, n], fb.clone(), sp)
            .expect("lt");
        b.set_region_results(p_body, &[pcont, pi2, parr1])
            .expect("pres");
        let (_, pouts) = b
            .emit_theta(root, p_body, &[zero, empty], &[fi.clone(), fa], sp)
            .expect("pt");
        let mid = pouts[1];

        let (_, mlen) = b
            .emit_prim(root, PrimOp::ArrayLen, &[mid], fi.clone(), sp)
            .expect("len");
        let (c_body, cp) = b
            .create_region(
                RegionKind::ThetaBody,
                &[
                    ParamSpec::typed(None, ZirType::Int),
                    ParamSpec::typed(None, ZirType::Int),
                ],
            )
            .expect("cb");
        let (_, elem) = b
            .emit_prim(c_body, PrimOp::ArrayGet, &[mid, cp[0]], fi.clone(), sp)
            .expect("get");
        let (_, csum2) = b
            .emit_prim(c_body, PrimOp::Add, &[cp[1], elem], fi.clone(), sp)
            .expect("sum");
        let (_, ci2) = b
            .emit_prim(c_body, PrimOp::Add, &[cp[0], one], fi.clone(), sp)
            .expect("cinc");
        let (_, ccont) = b
            .emit_prim(c_body, PrimOp::Lt, &[ci2, mlen], fb, sp)
            .expect("clt");
        b.set_region_results(c_body, &[ccont, ci2, csum2])
            .expect("cres");
        let (_, couts) = b
            .emit_theta(root, c_body, &[zero, zero], &[fi.clone(), fi], sp)
            .expect("ct");
        b.set_region_results(root, &[couts[1]]).expect("mres");
        b.set_entry(fid);
        (b.finish(), it)
    }

    #[test]
    fn sm_fuse_pass_guards_and_refreshes_ddg_when_prepopulated() {
        let (mut m_base, it) = build_sm_fusible_zir();
        let mut rc = validate_and_plan_rc(&mut m_base).expect("rc");

        assert!(!run_sm_fuse_pass(&mut m_base, &mut rc, &it, false).expect("skip fuel"));

        let mut m_cs = m_base.clone();
        m_cs.cryptosafe_funcs.push(zed_zir::FuncId(0));
        let mut rc_cs = validate_and_plan_rc(&mut m_cs).expect("rc_cs");
        assert!(!run_sm_fuse_pass(&mut m_cs, &mut rc_cs, &it, true).expect("skip cs"));

        let mut empty = ZirModule::new();
        let mut empty_rc = validate_and_plan_rc(&mut empty).expect("empty rc");
        assert!(!run_sm_fuse_pass(&mut empty, &mut empty_rc, &it, true).expect("noop"));

        let mut m_plain = m_base.clone();
        let mut rc_plain = validate_and_plan_rc(&mut m_plain).expect("rc plain");
        assert!(run_sm_fuse_pass(&mut m_plain, &mut rc_plain, &it, true).expect("plain"));

        let mut m_ddg = m_base;
        let _ = crate::ddg_emit::emit_module_ddg_ranks(&mut m_ddg, &it).expect("emit ddg");
        assert!(!m_ddg.ddg_ranks.is_empty());
        let mut rc_ddg = validate_and_plan_rc(&mut m_ddg).expect("rc ddg");
        assert!(run_sm_fuse_pass(&mut m_ddg, &mut rc_ddg, &it, true).expect("ddg fuse"));
        assert!(!m_ddg.ddg_ranks.is_empty());
    }
}
