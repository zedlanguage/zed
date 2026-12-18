//! Targeted branch-coverage unit tests for `zed-verify/src/fuse_check`.

use super::super::FuseCheckContext;
use super::super::guards_algebra::LayoutFlags;
use super::super::index::{EditBatch, VerifyIndex};
use super::super::prune::{
    unwrap_non_atom_guards, validate_guarded_branches, value_outside_regions,
};
use super::super::replay_high::emit_vertical_high;
use crate::fuse_check::analyze_high::{
    analyze_high_node, analyze_high_where_map, callee_lambda_body_of, lambda_where_map_safe,
    type_admits_non_skip_atom,
};
use crate::fuse_check::replay_vert::VerticalChain;
use zed_ds::Id;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PortOp, PrimOp, RegionId,
    RegionKind, ValueId, ZirError, ZirType,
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
