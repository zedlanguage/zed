//! Targeted branch-coverage unit tests for `zed-opt/src/fuse`.

use super::super::analyze_high::{
    analyze_high_where_map, callee_lambda_body_of, lambda_where_map_safe, type_admits_non_skip_atom,
};
use super::super::guards::{
    fuse_region_cannot_fail, is_node_directly_impure, prefix_scan_sound_to_sequentialize,
};
use super::ModuleIndex;
use super::{unwrap_non_atom_guards, value_outside_regions};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, NodeKind,
    ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ValueId, ZirError, ZirType,
};

fn mk_br(
    b: &mut ModuleBuilder,
    v: ValueId,
    ff: &EdgeFact,
    add: bool,
) -> Result<RegionId, ZirError> {
    let (r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    if add {
        let _ = b.emit_prim(r, PrimOp::Add, &[v, v], ff.clone(), Span::synthetic())?;
    }
    b.set_region_results(r, &[v])?;
    Ok(r)
}

#[path = "cov_tests_a.rs"]
mod cov_tests_a;
#[path = "cov_tests_b.rs"]
mod cov_tests_b;
#[path = "cov_tests_c.rs"]
mod cov_tests_c;
#[path = "cov_tests_d.rs"]
mod cov_tests_d;
#[path = "cov_tests_e.rs"]
mod cov_tests_e;
