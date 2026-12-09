//! A boolean Gamma refines its selector only inside the selected branch.
#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::{StageTag, build_residual_zir};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, RegionKind, ZirType};

#[test]
fn repeated_predicate_splices_the_correct_arm_and_expires_at_the_join()
-> Result<(), Box<dyn std::error::Error>> {
    let mut names = Interner::new();
    let mut builder = ModuleBuilder::new();
    let span = Span::synthetic();
    let int = EdgeFact::typed(ZirType::Int);
    let (_, root, params) = builder.begin_function(
        names.intern("choose"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Bool))],
        true,
        span,
    )?;

    let mut branches = Vec::new();
    let mut constants = Vec::new();
    for outer in 0..2 {
        let (branch, _) = builder.create_region(RegionKind::GammaBranch, &[])?;
        let mut leaves = Vec::new();
        for inner in 0..2 {
            let (leaf, _) = builder.create_region(RegionKind::GammaBranch, &[])?;
            let (_, value) = builder.emit_const(
                leaf,
                ConstVal::Int(Int::from(2 * outer + inner)),
                int.clone(),
                span,
            )?;
            builder.set_region_results(leaf, &[value])?;
            leaves.push(leaf);
            constants.push(value);
        }
        let (_, result) = builder.emit_gamma(
            branch,
            params[0],
            &[],
            &leaves,
            std::slice::from_ref(&int),
            span,
        )?;
        builder.set_region_results(branch, &result)?;
        branches.push(branch);
    }
    let (_, first) = builder.emit_gamma(
        root,
        params[0],
        &[],
        &branches,
        std::slice::from_ref(&int),
        span,
    )?;
    let mut later = Vec::new();
    for _ in 0..2 {
        let (branch, _) = builder.create_region(RegionKind::GammaBranch, &[])?;
        builder.set_region_results(branch, &first)?;
        later.push(branch);
    }
    let (_, result) = builder.emit_gamma(root, params[0], &[], &later, &[int], span)?;
    builder.set_region_results(root, &result)?;

    let residual = build_residual_zir(&builder.finish(), &FastHashMap::default(), &names)?;
    assert_eq!(residual.pruned_branches, 2);
    assert_eq!(residual.side_table.get(params[0]), Some(&StageTag::Dynamic));
    for (i, id) in constants.into_iter().enumerate() {
        assert_eq!(
            residual.side_table.get(id) == Some(&StageTag::Pruned),
            i == 1 || i == 2
        );
    }
    assert_eq!(
        residual
            .residual_module
            .nodes
            .iter_enumerated()
            .filter(|(_, node)| matches!(node.kind, NodeKind::Gamma { .. }))
            .count(),
        2
    );
    Ok(())
}
