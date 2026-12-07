//! Unit tests for `reactive::effects` edge paths (`orphan` and already-visited regions).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, RegionKind, ZirType};

use super::effects::compute_func_impurity;

#[test]
fn compute_func_impurity_skips_orphan_and_revisited_regions() -> Result<(), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(interner.intern("f0"), &[], true, sp)?;
    let (g_shared, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(g_shared, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    b.set_region_results(g_shared, &[c1])?;
    let (_, cond) = b.emit_const(r0, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)?;
    let (_, go) = b.emit_gamma(
        r0,
        cond,
        &[],
        &[g_shared, g_shared],
        std::slice::from_ref(&fi),
        sp,
    )?;
    b.set_region_results(r0, &[go[0]])?;

    // Orphan region unowned by any function exercises `owner == None` continue.
    let (r_orphan, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, oc) = b.emit_const(r_orphan, ConstVal::Int(Int::from(9)), fi, sp)?;
    b.set_region_results(r_orphan, &[oc])?;

    let imp = compute_func_impurity(&b.finish());
    assert_eq!(imp, vec![false]);
    Ok(())
}
