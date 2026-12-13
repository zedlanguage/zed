//! Pure scalar sub-DAG e-graph saturation, independent `Grade::Proved`
//! certificate replay, and in-place splicing inside `Theta` loop bodies and
//! `Gamma` branch regions for [`super::egraph_pass`].

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::egraph::EGraph;
use zed_opt::egraph::cert::emit_egraph_cert_for_extracted;
use zed_opt::egraph::zir_bridge::{
    PureSubdag, SubdagConfig, SubdagReplacement, ZirBridgeError, collect_nested_regions,
    emit_extracted_to_zir_module, extract_pure_subdags_in_region, lower_pure_subdag_to_egraph,
    splice_extracted_subdags_into_module,
};
use zed_opt::egraph::{ExtractedDag, ExtractedNode};
use zed_span::Span;
use zed_zir::{FuncId, NodeKind, PrimOp, Region, ZirModule, ZirType, validate_module};

use super::egraph_pass::{
    EGraphCertEntry, EGraphPassConfig, build_cert_and_policy, check_egraph_cert_with_policy,
    egraph_err, egraph_err_val, is_skippable_egraph_err, saturate_and_extract,
};
use crate::DriverError;

/// Mutable accumulators updated by [`run_subdag_pass`].
pub(super) struct SubdagAccum<'a> {
    pub(super) funcs: &'a mut usize,
    pub(super) merges: &'a mut usize,
    pub(super) replaced_funcs: &'a mut usize,
    pub(super) newton_sccs: &'a mut usize,
    pub(super) certs: &'a mut Vec<EGraphCertEntry>,
}

struct PendingSubdag {
    subdag: PureSubdag,
    extracted: ExtractedDag,
    span: Span,
}

/// Runs bounded pure scalar sub-DAG e-graph convergence over `candidates`
/// (functions containing `Theta`/`Gamma` or non-flat ops skipped by whole-func
/// lowering) and splices all independently verified improvements into `module`.
pub(super) fn run_subdag_pass(
    module: &ZirModule,
    candidates: &[(FuncId, bool)],
    cfg: &EGraphPassConfig,
    interner: &Interner,
    acc: &mut SubdagAccum<'_>,
) -> Result<Option<ZirModule>, DriverError> {
    if candidates.is_empty() {
        return Ok(None);
    }
    let sd_cfg = SubdagConfig::default();
    let mut pending: Vec<PendingSubdag> = Vec::new();
    let mut touched_funcs = 0usize;

    for &(fid, is_cryptosafe) in candidates {
        let Some(fdef) = module.funcs.get(fid) else {
            continue;
        };
        let regions = collect_nested_regions(module, fdef.body, sd_cfg.max_regions_per_func);
        let mut func_improved = false;
        for rid in regions {
            let subdags = extract_pure_subdags_in_region(module, rid, sd_cfg);
            for sd in subdags {
                let Some((entry, extracted)) =
                    converge_one_subdag(module, fid, fdef.name, is_cryptosafe, &sd, cfg, interner)?
                else {
                    continue;
                };
                *acc.merges += entry.rule_merges;
                *acc.newton_sccs += entry.newton_sccs;
                acc.certs.push(entry);
                pending.push(PendingSubdag {
                    subdag: sd,
                    extracted,
                    span: fdef.span,
                });
                func_improved = true;
            }
        }
        if func_improved {
            *acc.funcs += 1;
            touched_funcs += 1;
        }
    }

    if pending.is_empty() {
        return Ok(None);
    }
    let repls: Vec<SubdagReplacement<'_>> = pending
        .iter()
        .map(|p| SubdagReplacement {
            region: p.subdag.region,
            root_node: p.subdag.root_node,
            root_value: p.subdag.root_value,
            root_type: p.subdag.root_type.clone(),
            var_values: p.subdag.var_values.clone(),
            var_types: p.subdag.var_types.clone(),
            extracted: &p.extracted,
            span: p.span,
        })
        .collect();
    let spliced =
        splice_extracted_subdags_into_module(module, &repls, interner).map_err(egraph_err_val)?;
    validate_module(&spliced).map_err(egraph_err_val)?;
    *acc.replaced_funcs += touched_funcs;
    Ok(Some(spliced))
}

fn skip_or_egraph_err(
    err: ZirBridgeError,
) -> Result<Option<(EGraphCertEntry, ExtractedDag)>, DriverError> {
    if is_skippable_egraph_err(&err) {
        Ok(None)
    } else {
        Err(egraph_err(&err))
    }
}

fn converge_one_subdag(
    module: &ZirModule,
    fid: FuncId,
    fn_name: zed_intern::SymId,
    is_cryptosafe: bool,
    sd: &PureSubdag,
    cfg: &EGraphPassConfig,
    interner: &Interner,
) -> Result<Option<(EGraphCertEntry, ExtractedDag)>, DriverError> {
    let mut eg = EGraph::with_capacity(sd.node_ids.len() * 4 + 16, cfg.converge.limits)
        .map_err(egraph_err_val)?;
    let root = match lower_pure_subdag_to_egraph(module, sd, &mut eg, is_cryptosafe) {
        Ok(r) => r,
        Err(err) => return skip_or_egraph_err(err),
    };
    if let Err(err) = eg.rebuild() {
        return skip_or_egraph_err(ZirBridgeError::EGraph(err));
    }

    let result_is_float = matches!(sd.root_type, ZirType::F64 | ZirType::F32);
    let sat = saturate_and_extract(&mut eg, root, result_is_float, cfg)?;
    let extracted_ops = sat
        .extracted
        .nodes
        .iter()
        .filter(|n| !matches!(n, ExtractedNode::Var(_)))
        .count();
    let improved = sat.saturation.total_merges > 0 || extracted_ops < sd.node_ids.len();
    if !improved {
        return Ok(None);
    }

    let secret_vars: Vec<u32> = if is_cryptosafe {
        (0..sd.var_values.len())
            .filter_map(|i| u32::try_from(i).ok())
            .collect()
    } else {
        Vec::new()
    };
    let (cert_cfg, policy) = build_cert_and_policy(cfg, &sd.var_types, &secret_vars);
    let cert = emit_egraph_cert_for_extracted(&eg, root, &sat.extracted, &sat.rules, &cert_cfg)
        .map_err(egraph_err_val)?;
    let verify_report = check_egraph_cert_with_policy(&cert, &policy)?;
    let (_canon_mod, canonical_digest) = emit_extracted_to_zir_module(
        &sat.extracted,
        fn_name,
        &sd.var_types,
        &sd.root_type,
        interner,
    )
    .map_err(egraph_err_val)?;

    let entry = EGraphCertEntry {
        func_id: fid,
        func_name: interner.resolve_or_empty(fn_name).to_owned(),
        is_cryptosafe,
        rule_merges: sat.saturation.rule_merges,
        total_merges: sat.saturation.total_merges,
        newton_sccs: sat.newton_sccs,
        root_tree_cost: sat.extracted.total_tree_cost,
        root_dag_cost: sat.extracted.total_dag_cost,
        canonical_digest,
        cert,
        verify_report,
    };
    Ok(Some((entry, sat.extracted)))
}

pub(super) fn region_has_ac_op(module: &ZirModule, region: &Region) -> bool {
    use PrimOp::{Add, And, BitAnd, BitOr, BitXor, Mul, Or};
    region.nodes.iter().any(|&nid| {
        module.nodes.get(nid).is_some_and(|n| {
            matches!(
                n.kind,
                NodeKind::Prim(Add | Mul | BitAnd | BitOr | BitXor | And | Or)
            )
        })
    })
}

#[cfg(test)]
mod tests {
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
        Ok(())
    }
}
