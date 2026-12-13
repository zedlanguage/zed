//! Per-function `@cryptosafe` region and node protection masks for `zed-opt`.
//!
//! Computes the transitive set of regions and nodes reachable from any function
//! listed in `module.cryptosafe_funcs` in strictly `O(V + E)` iterative time
//! (zero allocation when `module.cryptosafe_funcs` is empty), so non-CT
//! algebraic laws and Weld fusion skip `@cryptosafe` functions while still
//! optimizing sibling public functions in the same module.

use zed_ds::Id;
use zed_zir::{RegionId, ZirModule};

use super::purity_cache::for_each_child_region;

/// Returns a dense `RegionId -> bool` mask marking every region transitively
/// belonging to any function in `module.cryptosafe_funcs`.
///
/// Returns an empty `Vec` in `O(1)` when `module.cryptosafe_funcs` is empty.
pub(crate) fn build_cryptosafe_regions(module: &ZirModule) -> Vec<bool> {
    if module.cryptosafe_funcs.is_empty() {
        return Vec::new();
    }
    let mut marked = vec![false; module.regions.len()];
    let mut stack: Vec<RegionId> = Vec::with_capacity(module.cryptosafe_funcs.len());
    for &fid in &module.cryptosafe_funcs {
        if let Some(func) = module.funcs.get(fid)
            && let Some(slot) = marked.get_mut(func.body.index())
            && !*slot
        {
            *slot = true;
            stack.push(func.body);
        }
    }
    while let Some(rid) = stack.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                for_each_child_region(module, nid, |child| {
                    if let Some(slot) = marked.get_mut(child.index())
                        && !*slot
                    {
                        *slot = true;
                        stack.push(child);
                    }
                });
            }
        }
    }
    marked
}

/// Returns a dense `NodeId -> bool` mask marking every node whose enclosing
/// region belongs to a `@cryptosafe` function.
///
/// Returns an empty `Vec` in `O(1)` when `module.cryptosafe_funcs` is empty.
pub(crate) fn build_cryptosafe_nodes(module: &ZirModule) -> Vec<bool> {
    let cs_regions = build_cryptosafe_regions(module);
    if cs_regions.is_empty() {
        return Vec::new();
    }
    let mut nodes = vec![false; module.nodes.len()];
    for (nid, node) in module.nodes.iter_enumerated() {
        if cs_regions
            .get(node.region.index())
            .copied()
            .unwrap_or(false)
        {
            nodes[nid.index()] = true;
        }
    }
    nodes
}

#[cfg(test)]
mod tests {
    use zed_ds::Id;
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType};

    use super::super::index::ModuleIndex;

    #[test]
    fn load_param_increments_param_use_count() -> Result<(), zed_zir::ZirError> {
        let (mut i, mut b) = (Interner::new(), ModuleBuilder::new());
        let (sp, f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
        let (fid, r, ps) =
            b.begin_function(i.intern("lp"), &[ParamSpec::new(f.clone())], true, sp)?;
        b.set_entry(fid);
        let (_, lp) = b.emit_load_param(r, 0, f.clone(), sp)?;
        let (_, s) = b.emit_prim(r, PrimOp::Add, &[ps[0], lp], f, sp)?;
        b.set_region_results(r, &[s])?;
        let idx = ModuleIndex::build(&b.finish());
        assert_eq!(idx.use_counts[ps[0].index()], 2);
        assert!(!idx.is_single_use(ps[0]));
        Ok(())
    }

    #[test]
    fn build_cryptosafe_regions_and_nodes_cover_nested_regions_and_empty()
    -> Result<(), zed_zir::ZirError> {
        use super::{build_cryptosafe_nodes, build_cryptosafe_regions};
        use zed_zir::{ConstVal, RegionKind};

        let (mut i, mut b) = (Interner::new(), ModuleBuilder::new());
        let (sp, i_f, b_f) = (
            Span::synthetic(),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Bool),
        );
        let (f_cs, r_cs, p_cs) =
            b.begin_function(i.intern("ct"), &[ParamSpec::new(i_f.clone())], true, sp)?;
        let (_, cond) = b.emit_const(r_cs, ConstVal::Bool(true), b_f, sp)?;
        let (br0, bp0) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])?;
        b.set_region_results(br0, &[bp0[0]])?;
        let (br1, bp1) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])?;
        b.set_region_results(br1, &[bp1[0]])?;
        let (_, g_out) = b.emit_gamma(
            r_cs,
            cond,
            &[p_cs[0]],
            &[br0, br1],
            std::slice::from_ref(&i_f),
            sp,
        )?;
        b.set_region_results(r_cs, &[g_out[0]])?;
        let (_f_pub, r_pub, p_pub) =
            b.begin_function(i.intern("pub_fn"), &[ParamSpec::new(i_f.clone())], true, sp)?;
        let (_, sum) = b.emit_prim(r_pub, PrimOp::Add, &[p_pub[0], p_pub[0]], i_f, sp)?;
        b.set_region_results(r_pub, &[sum])?;
        b.set_entry(f_cs);
        let mut m = b.finish();
        assert!(build_cryptosafe_regions(&m).is_empty());
        assert!(build_cryptosafe_nodes(&m).is_empty());

        // Mark `f_cs` twice to exercise both fresh and already-marked branches.
        m.cryptosafe_funcs.push(f_cs);
        m.cryptosafe_funcs.push(f_cs);
        let regs = build_cryptosafe_regions(&m);
        assert!(regs[r_cs.index()] && regs[br0.index()] && regs[br1.index()]);
        assert!(!regs[r_pub.index()]);
        let nodes = build_cryptosafe_nodes(&m);
        assert!(nodes.iter().any(|&v| v) && nodes.iter().any(|&v| !v));
        Ok(())
    }
}
