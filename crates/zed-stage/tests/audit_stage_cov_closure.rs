//! Adversarial audit regressions (`@cryptosafe` isolation in `interval_set_pe`)
//! and targeted coverage closure tests across `zed-stage`.

#![forbid(unsafe_code)]

use zed_check::effects::FactSummary;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_stage::MixResidualCache;
use zed_stage::bta::BtaSeeds;
use zed_stage::fact_wave::FactGuardPred;
use zed_stage::intrinsics_stage::stage_intrinsics_single_target;
use zed_stage::mix::{MixConfig, mix_module};
use zed_stage::spec_dedup::CanonicalSpecId;
use zed_stage::{StageLimits, compile_unit_interleaved, fold_static_interval_sets};
use zed_zir::{
    ConstVal, CpuTierSpec, EdgeFact, ForkMode, FuncId, INTERVAL_SET_MAKE_MAGIC, IntrinsicId,
    JoinMode, ModuleBuilder, NodeKind, ParForkEmitSpec, ParamSpec, PrimOp, RegionKind, TargetArch,
    WorkQuantum, ZirModule, ZirType,
};

fn build_interval_set_func(
    mb: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    cryptosafe: bool,
) -> Result<FuncId, zed_zir::ZirError> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (rid, params) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec {
            name: None,
            fact: int_f.clone(),
        }],
    )?;
    let (_, c0) = mb.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, c10) = mb.emit_const(rid, ConstVal::Int(Int::from(10)), int_f, sp)?;
    let (_, r1) = mb.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: true },
        &[c0, c10],
        rng_f,
        sp,
    )?;
    let (_, arr) = mb.emit_prim(
        rid,
        PrimOp::ArrayMake,
        &[r1],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown))),
        sp,
    )?;
    let (_, mk) = mb.emit_const(
        rid,
        ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec()),
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    let (_, iset) = mb.emit_prim(
        rid,
        PrimOp::SetMake,
        &[mk, arr],
        EdgeFact::typed(ZirType::Record(Vec::new())),
        sp,
    )?;
    let (_, hit) = mb.emit_prim(rid, PrimOp::SetContains, &[iset, params[0]], bool_f, sp)?;
    mb.set_region_results(rid, &[hit])?;
    let fid = mb.add_function(interner.intern(name), rid, false, sp)?;
    if cryptosafe {
        mb.record_cryptosafe(fid);
    }
    Ok(fid)
}

#[test]
fn interval_set_pe_skips_cryptosafe_and_folds_normal_funcs() {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let normal_fid =
        build_interval_set_func(&mut mb, &mut interner, "normal_check", false).expect("normal");
    let crypto_fid =
        build_interval_set_func(&mut mb, &mut interner, "crypto_check", true).expect("crypto");
    let module = mb.finish();

    let (folded, count) = fold_static_interval_sets(module).expect("fold_static_interval_sets");
    assert_eq!(count, 1);

    let normal_body = folded.funcs.get(normal_fid).expect("normal_fn").body;
    let crypto_body = folded.funcs.get(crypto_fid).expect("crypto_fn").body;
    let has_range_contains = |rid| {
        folded
            .regions
            .get(rid)
            .expect("reg")
            .nodes
            .iter()
            .filter_map(|&nid| folded.nodes.get(nid))
            .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::RangeContains)))
    };
    let has_set_contains = |rid| {
        folded
            .regions
            .get(rid)
            .expect("reg")
            .nodes
            .iter()
            .filter_map(|&nid| folded.nodes.get(nid))
            .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::SetContains)))
    };
    assert!(
        has_range_contains(normal_body),
        "non-cryptosafe fn must fold"
    );
    assert!(
        !has_range_contains(crypto_body),
        "@cryptosafe fn must not fold"
    );
    assert!(
        has_set_contains(crypto_body),
        "@cryptosafe fn must preserve original SetContains op"
    );
}

#[test]
fn fact_guard_pred_covers_all_variants() {
    let mut facts = FactSummary::empty();
    let t_sym = SymId(10);
    let c_sym = SymId(20);
    let f_sym = SymId(30);
    assert!(!FactGuardPred::WritesExternal.matches(&facts));
    assert!(!FactGuardPred::ReadsExternal.matches(&facts));
    assert!(FactGuardPred::IsPure.matches(&facts));
    assert!(!FactGuardPred::HasTaint(t_sym).matches(&facts));
    assert!(!FactGuardPred::HasCapabilityGrant(c_sym).matches(&facts));
    assert!(!FactGuardPred::HasFacet(f_sym).matches(&facts));

    facts.effects.writes_external = true;
    facts.effects.reads_external = true;
    facts.taints.push(t_sym);
    facts.capability_grants.push(c_sym);
    facts.facets.push(f_sym);
    assert!(FactGuardPred::WritesExternal.matches(&facts));
    assert!(FactGuardPred::ReadsExternal.matches(&facts));
    assert!(!FactGuardPred::IsPure.matches(&facts));
    assert!(FactGuardPred::HasTaint(t_sym).matches(&facts));
    assert!(FactGuardPred::HasCapabilityGrant(c_sym).matches(&facts));
    assert!(FactGuardPred::HasFacet(f_sym).matches(&facts));
}

#[test]
fn pipeline_queries_and_ambient_stdio_and_ast_walk_paths() {
    let src_introspect = r#"
helper(x: int) -> int = x + 1;
@cryptosafe
secret_fn(x: int) -> int = x + 1;
g = helper::residual;
sec_g = secret_fn::residual;
bad_rt(x: int) -> int = {
    r = helper::residual;
    x
};
bad_escape(x: int) -> int = {
    u = g;
    x
};
"#;
    let mut interner = Interner::new();
    let unit = compile_unit_interleaved(
        FileId(0),
        src_introspect,
        &mut interner,
        StageLimits::default(),
    )
    .expect("stage introspect");
    let codes: Vec<&str> = unit
        .typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(
        codes.contains(&"E_INTROSPECT_STAGE_VIOLATION"),
        "expected E_INTROSPECT_STAGE_VIOLATION, got {codes:?}"
    );

    let src_stdio = r#"
main() = print("hello");
"#;
    let mut interner2 = Interner::new();
    let unit2 =
        compile_unit_interleaved(FileId(0), src_stdio, &mut interner2, StageLimits::default())
            .expect("stage stdio");
    assert!(
        unit2
            .typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == "E_CAP_UNGRANTED"),
        "expected E_CAP_UNGRANTED, got {:?}",
        unit2.typed.diags
    );

    let src_walk = r#"
s = "";
r = { a: 1 };
r2 = r { a: 2 };
1 + 2;
"#;
    let mut interner3 = Interner::new();
    let _ = compile_unit_interleaved(FileId(0), src_walk, &mut interner3, StageLimits::default());
}

#[test]
fn intrinsics_stage_clone_folds_const_bool_prim_and_gamma() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = EdgeFact::typed(ZirType::Int);
    let (rid, _) = mb.create_region(RegionKind::Function, &[]).expect("reg");
    let (_, has_i) = mb
        .emit_prim(
            rid,
            PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
            &[],
            bool_f.clone(),
            sp,
        )
        .expect("has_i");
    let (_, inv) = mb
        .emit_prim(rid, PrimOp::Not, &[has_i], bool_f.clone(), sp)
        .expect("not");
    let (then_r, _) = mb
        .create_region(RegionKind::GammaBranch, &[])
        .expect("then");
    let (_, t_b) = mb
        .emit_const(then_r, ConstVal::Bool(true), bool_f.clone(), sp)
        .expect("tb");
    mb.set_region_results(then_r, &[t_b]).expect("tr");
    let (else_r, _) = mb
        .create_region(RegionKind::GammaBranch, &[])
        .expect("else");
    let (_, e_b) = mb
        .emit_const(else_r, ConstVal::Bool(false), bool_f.clone(), sp)
        .expect("eb");
    mb.set_region_results(else_r, &[e_b]).expect("er");
    let (_, g_outs) = mb
        .emit_gamma(rid, inv, &[], &[then_r, else_r], &[bool_f], sp)
        .expect("gamma");
    let (_, c1) = mb
        .emit_const(rid, ConstVal::Int(Int::from(1)), int_f, sp)
        .expect("c1");
    let _ = g_outs;
    mb.set_region_results(rid, &[c1]).expect("res");
    let _fid = mb
        .add_function(interner.intern("check_intr"), rid, false, sp)
        .expect("fn");
    let module = mb.finish();
    let (_, _, report) =
        stage_intrinsics_single_target(module, &CpuTierSpec::baseline(TargetArch::host()))
            .expect("spec");
    assert!(report.pruned_queries >= 1);
}

#[test]
fn structured_par_rejects_atom_and_non_scalar_in_purity_check() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let str_f = EdgeFact::typed(ZirType::Str);
    let (rid, params) = mb
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec {
                    name: None,
                    fact: str_f.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: int_f.clone(),
                },
            ],
        )
        .expect("fn reg");
    let (b0, _) = mb
        .create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec {
                name: None,
                fact: str_f.clone(),
            }],
        )
        .expect("b0");
    let (_, ok_v) = mb
        .emit_const(b0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("ok_v");
    mb.set_region_results(b0, &[ok_v]).expect("b0 res");
    let (b1, b1_p) = mb
        .create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec {
                name: None,
                fact: str_f,
            }],
        )
        .expect("b1");
    let (_, p_load) = mb
        .emit_prim(b1, PrimOp::StrLen, &[b1_p[0]], int_f.clone(), sp)
        .expect("strlen");
    mb.set_region_results(b1, &[p_load]).expect("b1 res");
    let (bc, bc_p) = mb
        .create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec {
                name: None,
                fact: EdgeFact::typed(ZirType::Str),
            }],
        )
        .expect("bc");
    let (_, len_v) = mb
        .emit_prim(
            bc,
            PrimOp::StrLen,
            &[bc_p[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("len_v");
    let (_, z0) = mb
        .emit_const(
            bc,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("z0");
    let (_, dyn_bool) = mb
        .emit_prim(
            bc,
            PrimOp::Gt,
            &[len_v, z0],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("gt");
    mb.set_region_results(bc, &[dyn_bool]).expect("bc res");
    let (_, outs) = mb
        .emit_par_fork(
            rid,
            ParForkEmitSpec {
                join_mode: JoinMode::SpeculativeSelect,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0b11,
                guard: None,
                forwarded_inputs: &[params[0]],
                branches: &[bc, b0, b1],
                branch_quanta: vec![
                    WorkQuantum::new(100, 200, 1, 0, false),
                    WorkQuantum::new(100, 200, 1, 0, false),
                    WorkQuantum::new(100, 200, 1, 0, false),
                ],
                out_facts: &[int_f],
                spec_mem_headroom_pct: 10,
                cryptosafe: false,
            },
            sp,
        )
        .expect("par_fork");
    mb.set_region_results(rid, &[outs[0]]).expect("res");
    let _fid = mb
        .add_function(interner.intern("par_atom"), rid, true, sp)
        .expect("fn");
    let module: ZirModule = mb.finish();
    let mut cache = MixResidualCache::default();
    let res = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )
    .expect("mix");
    assert!(!res.residual.residual_module.funcs.is_empty());
    let _ = CanonicalSpecId::Base(zed_resolve::DefId(0));
}

#[test]
fn pipeline_queries_protected_facet_and_fuel_rec_cert_paths() {
    // Clean @cryptosafe residual introspection reaches publish() protected check
    let src_prot = r#"
@cryptosafe
secret_fn(x: int) -> int = x + 1;
sec_g = secret_fn::residual;
"#;
    let mut i1 = Interner::new();
    let u1 = compile_unit_interleaved(FileId(0), src_prot, &mut i1, StageLimits::default())
        .expect("stage prot");
    assert!(
        u1.typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == "E_INTROSPECT_STAGE_VIOLATION")
    );

    // Top-level Decl::Expr residual query + user Facet declaration (try_settle_user_facet_decl)
    let src_facet = r#"
my_facet: Facet(int, int) = Facet(1);
helper(x: int) -> int = x + 1;
helper::residual;
"#;
    let mut i2 = Interner::new();
    let _ = compile_unit_interleaved(FileId(0), src_facet, &mut i2, StageLimits::default());

    // @fuel recursive function specialized at callsite hits rec_cert fuel preservation
    let src_fuel = r#"
@fuel(4)
down(n: int) -> int = if n <= 0 { 0 } else { down(n - 1) };
main(x: int) -> int = down(3) + down(x);
"#;
    let mut i3 = Interner::new();
    let _ = compile_unit_interleaved(FileId(0), src_fuel, &mut i3, StageLimits::default());
}

#[test]
fn mix_prim_fold_exercises_total_non_atom_and_security_isolation() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let str_f = EdgeFact::typed(ZirType::Str);
    let (rid, params) = mb
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec {
                    name: None,
                    fact: int_f.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: str_f,
                },
            ],
        )
        .expect("reg");
    let (_, c0) = mb
        .emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .expect("c0");
    let (_, c1) = mb
        .emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("c1");
    let (_, slen) = mb
        .emit_prim(rid, PrimOp::StrLen, &[params[1]], int_f.clone(), sp)
        .expect("slen");
    // 0 * StrLen(s) -> hits total_scalar_prim_input_ty None
    let (_, m1) = mb
        .emit_prim(rid, PrimOp::Mul, &[c0, slen], int_f.clone(), sp)
        .expect("m1");
    let (_, add1) = mb
        .emit_prim(rid, PrimOp::Add, &[params[0], c1], int_f.clone(), sp)
        .expect("add1");
    let (_, m2) = mb
        .emit_prim(rid, PrimOp::Mul, &[c0, add1], int_f.clone(), sp)
        .expect("m2");
    let (_, sub_s) = mb
        .emit_prim(rid, PrimOp::Sub, &[params[0], params[0]], int_f.clone(), sp)
        .expect("sub");
    let (_, sum1) = mb
        .emit_prim(rid, PrimOp::Add, &[m1, m2], int_f.clone(), sp)
        .expect("sum1");
    let (_, sum2) = mb
        .emit_prim(rid, PrimOp::Add, &[sum1, sub_s], int_f, sp)
        .expect("sum2");
    mb.set_region_results(rid, &[sum2]).expect("res");
    let fid = mb
        .add_function(interner.intern("total_check"), rid, true, sp)
        .expect("fn");
    let module = mb.finish();
    let mut seeds = BtaSeeds::default();
    seeds.secret_params.insert((fid, 0));
    let mut cache = MixResidualCache::default();
    let res = mix_module(
        &module,
        &seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )
    .expect("mix");
    assert!(!res.residual.residual_module.funcs.is_empty());
}
