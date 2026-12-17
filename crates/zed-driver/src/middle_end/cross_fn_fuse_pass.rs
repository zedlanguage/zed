//! Release middle-end bridge for [`zed_opt::fuse_cross_function_collections`]
//! (`Wave O24`: inter-procedural producer-consumer collection deforestation).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::{CrossFnFuseConfig, fuse_cross_function_collections};
use zed_zir::{ModuleRcPlan, ZirModule};

use super::{MiddleEndReport, validate_and_plan_rc};
use crate::DriverError;

/// Runs inter-procedural producer-consumer collection deforestation over `opt`
/// in `MiddleEndLevel::Release` (skipped when `!allow_rec_transform`, e.g.,
/// fuel-bounded `@fuel(n)` verification units), refreshing DDG edge ranks and
/// `rc` when at least one cross-function collection cluster fuses.
pub(super) fn run_cross_fn_fuse_pass(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    if !allow_rec_transform || !opt.cryptosafe_funcs.is_empty() {
        return Ok(false);
    }
    fuse_cross_function_collections(opt, interner, &CrossFnFuseConfig::release())
        .map_err(DriverError::from)
        .and_then(|out| {
            report.cross_fn_collections_fused += out.stats.cross_fn_collections_fused;
            report.cross_fn_intermediate_arrays_eliminated +=
                out.stats.cross_fn_intermediate_arrays_eliminated;
            if out.stats.cross_fn_collections_fused == 0 {
                return Ok(false);
            }
            let had_ddg = !opt.ddg_ranks.is_empty();
            *opt = out.module;
            let ddg_res = if had_ddg {
                crate::ddg_emit::emit_module_ddg_ranks(opt, interner).map(|_| ())
            } else {
                Ok(())
            };
            ddg_res
                .and_then(|()| validate_and_plan_rc(opt))
                .map(|new_rc| {
                    *rc = new_rc;
                    true
                })
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cross_fn_fusion_reemits_ddg_when_prepopulated() {
        let src = concat!(
            "make_xs(n: int) -> [int] = for i in 0..<n { i + 1 };\n",
            "sum_xs(xs: [int]) -> int = loop i {\n",
            "  initial acc = 0;\n",
            "  while i < xs.len;\n",
            "  v = xs[i] else #outOfBounds -> 0;\n",
            "  acc' = acc + v;\n",
            "  acc'\n",
            "};\n",
            "main() -> int = sum_xs(make_xs(8));\n",
        );
        let unit = crate::compile_source(
            "cf_ddg.zed",
            src,
            crate::CompileConfig {
                middle_end: crate::MiddleEndLevel::Off,
                ..crate::CompileConfig::default()
            },
        )
        .expect("compile");
        let mut opt = unit.residual().expect("residual").residual_module.clone();
        let _ = crate::ddg_emit::emit_module_ddg_ranks(&mut opt, &unit.interner);
        let mut rc = validate_and_plan_rc(&mut opt).expect("rc");
        let mut report = MiddleEndReport::default();
        let changed = run_cross_fn_fuse_pass(&mut opt, &mut rc, &unit.interner, true, &mut report)
            .expect("fuse");
        assert!(changed);
        assert!(report.cross_fn_collections_fused >= 1);
    }
}
