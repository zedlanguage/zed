//! Coverage tests for `zed-stage` FFI impure-stub preservation across
//! `compile_unit_interleaved`, `spec_dedup`, and `mix_module` (`R7-03a`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::effects::{ExternalEffects, FactSummary};
use zed_check::elab::elaborate_unit_checked;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::Resolution;
use zed_span::FileId;
use zed_stage::{
    BtaSeeds, CompileNodeId, MixConfig, MixResidualCache, SpecArg, SpecDeadBranches,
    SpecDedupInput, SpecId, SpecOutcome, StageLimits, build_deduplicated_residual_zir,
    build_residual_zir, compile_unit_interleaved, compute_spec_key, mix_module,
};
use zed_syntax::ast::{Expr, ExprId};
use zed_zir::{ConstVal, Purity, ZirType, validate_module};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn ffi_impure_stub_metadata_and_return_type_preserved_across_spec_dedup_and_mix() -> TestRes {
    let src = r#"
@foreign("m", "ext_mul")
ext_mul: (a: i64, b: i64) -> i64;

@export("c", name: "staged_wrap")
wrap(a: i64, b: i64) -> i64 = ext_mul(a, b);

add_k(k: i64, x: i64) -> int = ext_mul(k, x) + (k * 3);

caller(x: i64) -> int = wrap(6, x) + add_k(2, x);

main() -> int = caller(7);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(staged.parsed.errors.is_empty());
    assert!(staged.resolved.errors.is_empty());
    assert!(
        !staged.typed.has_errors(),
        "unexpected type errors: {:?}",
        staged.typed.diags.as_slice()
    );

    let elab = elaborate_unit_checked(
        &staged.parsed.arena,
        &staged.parsed.top_decls,
        &staged.resolved,
        &staged.typed,
        &interner,
    )?;
    assert_eq!(elab.module.foreign_imports.len(), 1);
    assert_eq!(elab.module.c_exports.len(), 1);
    let ext_fid = elab.module.foreign_imports[0].func;
    let ext_def = elab
        .func_ids
        .iter()
        .find_map(|(did, &fid)| (fid == ext_fid).then_some(did))
        .ok_or("missing ext_mul DefId")?;
    let add_k_fid = elab
        .module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (interner.resolve(f.name) == Some("add_k")).then_some(fid))
        .ok_or("missing add_k FuncId")?;
    let add_k_def = elab
        .func_ids
        .iter()
        .find_map(|(did, &fid)| (fid == add_k_fid).then_some(did))
        .ok_or("missing add_k DefId")?;

    // 1. Exercise `build_residual_zir` + `build_deduplicated_residual_zir` with BOTH
    //    an FFI stub clone AND a kept `add_k(2, Dynamic)` clone so `spec_dedup::emit`
    //    executes `copy_ffi_metadata_from`.
    let empty_consts = FastHashMap::default();
    let base_res = build_residual_zir(&elab.module, &empty_consts, &interner)?;
    let mut spec = staged.spec.clone();
    let args = vec![
        SpecArg::Const(ConstVal::Int(Int::from(2))),
        SpecArg::Dynamic,
    ];
    let c0 = spec.specs.len() as u32;
    spec.specs.push(SpecOutcome {
        id: SpecId::Clone(c0),
        def: ext_def,
        key: compute_spec_key(ext_def, &args, &interner),
        dag_node: CompileNodeId(c0),
        projected_args: args.clone(),
        dead_branches: SpecDeadBranches::default(),
        live_callees: Vec::new(),
        effects: ExternalEffects::PURE,
        facts: FactSummary::empty(),
        widened_params: Vec::new(),
        knot_tied: false,
    });
    let c1 = spec.specs.len() as u32;
    spec.specs.push(SpecOutcome {
        id: SpecId::Clone(c1),
        def: add_k_def,
        key: compute_spec_key(add_k_def, &args, &interner),
        dag_node: CompileNodeId(c1),
        projected_args: args,
        dead_branches: SpecDeadBranches::default(),
        live_callees: Vec::new(),
        effects: ExternalEffects::PURE,
        facts: FactSummary::empty(),
        widened_params: Vec::new(),
        knot_tied: false,
    });
    let add_k_call = (0..staged.parsed.arena.expr_count())
        .map(|i| ExprId(i as u32))
        .find(|&eid| {
            matches!(
                staged.parsed.arena.expr(eid),
                Some(Expr::Call { callee, .. })
                    if staged.resolved.expr_resolution(*callee)
                        == Some(&Resolution::Single(add_k_def))
            )
        })
        .ok_or("missing add_k callsite")?;
    spec.callsite_targets
        .insert((None, add_k_call), SpecId::Clone(c1));
    let dedup_in = SpecDedupInput {
        pre_spec: &elab.module,
        func_ids: &elab.func_ids,
        base_residual: &base_res,
        spec: &spec,
        ast: &staged.parsed.arena,
        top_decls: &staged.parsed.top_decls,
        resolved: &staged.resolved,
        typed: &staged.typed,
        settled_fn_consts: &empty_consts,
        extra_impure: &[],
    };
    let (dedup_res, dedup_out) =
        build_deduplicated_residual_zir(&dedup_in, StageLimits::default(), &mut interner)?;
    validate_module(&dedup_res.residual_module)?;
    assert!(dedup_out.shared_after >= 1);
    assert!(!dedup_res.residual_module.foreign_imports.is_empty());
    assert_eq!(dedup_res.residual_module.c_exports.len(), 1);

    // 2. Exercise `mix_module` on FFI module.
    let mut cache = MixResidualCache::default();
    let mixed = mix_module(
        &elab.module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    let mix_mod = &mixed.residual.residual_module;
    validate_module(mix_mod)?;
    assert_eq!(mix_mod.foreign_imports.len(), 1);
    assert_eq!(mix_mod.c_exports.len(), 1);
    let imp_fid = mix_mod.foreign_imports[0].func;
    let fdef = mix_mod
        .funcs
        .get(imp_fid)
        .ok_or("missing foreign stub func")?;
    let body = mix_mod
        .regions
        .get(fdef.body)
        .ok_or("missing foreign stub region")?;
    let ret_vid = *body.results.first().ok_or("missing stub result")?;
    let fact = mix_mod.edge_fact(ret_vid).ok_or("missing stub fact")?;
    assert_eq!(fact.purity, Purity::Impure);
    assert_eq!(fact.ty, ZirType::Int);
    Ok(())
}
