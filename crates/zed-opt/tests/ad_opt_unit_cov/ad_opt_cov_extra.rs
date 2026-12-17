//! Unit coverage tests for `cleanup_pred`, `cleanup_fold`, and `revolve`.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueId, ZirType};

use super::super::cleanup_pred::{
    extract_record_key_sym, is_const_finite_nonneg, is_const_neg_one, is_const_neg_zero,
    is_const_non_neg_zero, is_const_pos_zero,
};
use super::super::{
    AdOptConfig, AdOptError, RevolveAction, RevolvePlan, optimize_ad_module, plan_revolve,
    revolve_beta, revolve_min_reps, revolve_num_forward_steps, simulate_revolve_plan,
};

fn sp() -> Span {
    Span::synthetic()
}
fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

#[test]
fn ad_opt_cleanup_pred_signed_zero_neg_one_and_record_keys() {
    let mut consts: FastHashMap<ValueId, ConstVal> = FastHashMap::default();
    consts.insert(ValueId(0), ConstVal::F64(CanonF64::new(0.0_f64)));
    consts.insert(ValueId(1), ConstVal::F64(CanonF64::new(-0.0_f64)));
    consts.insert(ValueId(2), ConstVal::F32(CanonF32::new(0.0_f32)));
    consts.insert(ValueId(3), ConstVal::F32(CanonF32::new(-0.0_f32)));
    consts.insert(ValueId(4), ConstVal::Rat(Rat::zero()));
    consts.insert(ValueId(5), ConstVal::Int(Int::zero()));
    consts.insert(ValueId(6), ConstVal::F64(CanonF64::new(-1.0_f64)));
    consts.insert(ValueId(7), ConstVal::F32(CanonF32::new(-1.0_f32)));
    consts.insert(ValueId(8), ConstVal::Rat(Rat::one().neg()));
    consts.insert(ValueId(9), ConstVal::Int(Int::one().neg()));
    consts.insert(ValueId(10), ConstVal::Bool(false));
    consts.insert(ValueId(11), ConstVal::Atom(SymId(42)));

    assert!(is_const_pos_zero(&consts, ValueId(0)));
    assert!(!is_const_pos_zero(&consts, ValueId(1)));
    assert!(is_const_pos_zero(&consts, ValueId(2)));
    assert!(!is_const_pos_zero(&consts, ValueId(3)));
    assert!(is_const_pos_zero(&consts, ValueId(4)));
    assert!(is_const_pos_zero(&consts, ValueId(5)));
    assert!(!is_const_pos_zero(&consts, ValueId(10)));

    assert!(!is_const_neg_zero(&consts, ValueId(0)));
    assert!(is_const_neg_zero(&consts, ValueId(1)));
    assert!(!is_const_neg_zero(&consts, ValueId(2)));
    assert!(is_const_neg_zero(&consts, ValueId(3)));
    assert!(!is_const_neg_zero(&consts, ValueId(4)));
    assert!(!is_const_neg_zero(&consts, ValueId(5)));
    assert!(!is_const_neg_zero(&consts, ValueId(10)));

    for id in [6, 7, 8, 9] {
        assert!(is_const_neg_one(&consts, ValueId(id)));
    }
    assert!(!is_const_neg_one(&consts, ValueId(0)));
    assert!(!is_const_neg_one(&consts, ValueId(10)));

    assert!(is_const_non_neg_zero(&ConstVal::F64(CanonF64::new(0.0))));
    assert!(!is_const_non_neg_zero(&ConstVal::F64(CanonF64::new(-0.0))));
    assert!(is_const_non_neg_zero(&ConstVal::F32(CanonF32::new(2.5))));
    assert!(!is_const_non_neg_zero(&ConstVal::F32(CanonF32::new(-0.0))));
    assert!(is_const_non_neg_zero(&ConstVal::Rat(Rat::one())));
    assert!(is_const_non_neg_zero(&ConstVal::Int(Int::from(5))));
    assert!(!is_const_non_neg_zero(&ConstVal::Bool(true)));

    assert!(is_const_finite_nonneg(&ConstVal::F64(CanonF64::new(0.0))));
    assert!(!is_const_finite_nonneg(&ConstVal::F64(CanonF64::new(-0.0))));
    assert!(!is_const_finite_nonneg(&ConstVal::F64(CanonF64::new(
        f64::INFINITY
    ))));
    assert!(!is_const_finite_nonneg(&ConstVal::F64(CanonF64::new(
        f64::NAN
    ))));
    assert!(is_const_finite_nonneg(&ConstVal::F32(CanonF32::new(3.0))));
    assert!(!is_const_finite_nonneg(&ConstVal::F32(CanonF32::new(-1.0))));
    assert!(is_const_finite_nonneg(&ConstVal::Rat(Rat::zero())));
    assert!(is_const_finite_nonneg(&ConstVal::Int(Int::zero())));
    assert!(!is_const_finite_nonneg(&ConstVal::Bool(false)));

    let mut b = ModuleBuilder::new();
    let (_, body, params) = b
        .begin_function(
            SymId(1),
            &[ParamSpec::new(ef(ZirType::Atom(Some(SymId(99)))))],
            true,
            sp(),
        )
        .expect("fn");
    b.set_region_results(body, &[params[0]]).expect("res");
    let m = b.finish();
    assert_eq!(
        extract_record_key_sym(&m, &consts, ValueId(11)),
        Some(SymId(42))
    );
    assert_eq!(
        extract_record_key_sym(&m, &consts, params[0]),
        Some(SymId(99))
    );
    assert_eq!(extract_record_key_sym(&m, &consts, ValueId(10)), None);
}

#[test]
fn ad_opt_cleanup_fold_records_eta_and_strict_ieee_identities() {
    let mut b = ModuleBuilder::new();
    let f64_t = ef(ZirType::F64);
    let rec_ty = ZirType::Record(vec![(SymId(10), ZirType::F64), (SymId(11), ZirType::F64)]);
    let tup_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::F64]);
    let (_, body, ps) = b
        .begin_function(
            SymId(1),
            &[
                ParamSpec::new(f64_t.clone()),
                ParamSpec::new(ef(tup_ty.clone())),
                ParamSpec::new(ef(rec_ty.clone())),
            ],
            true,
            sp(),
        )
        .expect("fn");
    let x = ps[0];
    let tup = ps[1];
    let k0 = b
        .emit_const(
            body,
            ConstVal::Atom(SymId(10)),
            ef(ZirType::Atom(Some(SymId(10)))),
            sp(),
        )
        .expect("k0")
        .1;
    let k1 = b
        .emit_const(
            body,
            ConstVal::Atom(SymId(11)),
            ef(ZirType::Atom(Some(SymId(11)))),
            sp(),
        )
        .expect("k1")
        .1;
    let pzero = b
        .emit_const(body, ConstVal::F64(CanonF64::new(0.0)), f64_t.clone(), sp())
        .expect("pz")
        .1;
    let nzero = b
        .emit_const(
            body,
            ConstVal::F64(CanonF64::new(-0.0)),
            f64_t.clone(),
            sp(),
        )
        .expect("nz")
        .1;
    let neg_one = b
        .emit_const(
            body,
            ConstVal::F64(CanonF64::new(-1.0)),
            f64_t.clone(),
            sp(),
        )
        .expect("m1")
        .1;
    let two = b
        .emit_const(body, ConstVal::F64(CanonF64::new(2.0)), f64_t.clone(), sp())
        .expect("2")
        .1;
    let nx = b
        .emit_prim(body, PrimOp::Neg, &[x], f64_t.clone(), sp())
        .expect("nx")
        .1;
    let m1 = b
        .emit_prim(body, PrimOp::Mul, &[nx, neg_one], f64_t.clone(), sp())
        .expect("m1")
        .1;
    let m2 = b
        .emit_prim(body, PrimOp::Mul, &[neg_one, nx], f64_t.clone(), sp())
        .expect("m2")
        .1;
    let d1 = b
        .emit_prim(body, PrimOp::Div, &[nx, neg_one], f64_t.clone(), sp())
        .expect("d1")
        .1;
    let a1 = b
        .emit_prim(body, PrimOp::Add, &[m1, nzero], f64_t.clone(), sp())
        .expect("a1")
        .1;
    let a2 = b
        .emit_prim(body, PrimOp::Add, &[nzero, m2], f64_t.clone(), sp())
        .expect("a2")
        .1;
    let s1 = b
        .emit_prim(body, PrimOp::Sub, &[d1, pzero], f64_t.clone(), sp())
        .expect("s1")
        .1;
    let ax = b
        .emit_prim(body, PrimOp::Abs, &[x], f64_t.clone(), sp())
        .expect("ax")
        .1;
    let a_pz = b
        .emit_prim(body, PrimOp::Add, &[ax, pzero], f64_t.clone(), sp())
        .expect("apz")
        .1;
    let abs2 = b
        .emit_prim(body, PrimOp::Abs, &[two], f64_t.clone(), sp())
        .expect("abs2")
        .1;
    let z_mul_l = b
        .emit_prim(body, PrimOp::Mul, &[pzero, abs2], f64_t.clone(), sp())
        .expect("zml")
        .1;
    let z_mul_r = b
        .emit_prim(body, PrimOp::Mul, &[two, pzero], f64_t.clone(), sp())
        .expect("zmr")
        .1;
    let rec = b
        .emit_prim(
            body,
            PrimOp::RecordMake,
            &[k0, a1, k1, a2],
            ef(rec_ty.clone()),
            sp(),
        )
        .expect("rec")
        .1;
    let rec_w = b
        .emit_prim(
            body,
            PrimOp::RecordWith(SymId(10)),
            &[rec, s1],
            ef(rec_ty.clone()),
            sp(),
        )
        .expect("recw")
        .1;
    let got0 = b
        .emit_prim(
            body,
            PrimOp::RecordGet(SymId(10)),
            &[rec_w],
            f64_t.clone(),
            sp(),
        )
        .expect("g0")
        .1;
    let rec_eta = b
        .emit_prim(
            body,
            PrimOp::RecordWith(SymId(10)),
            &[rec_w, got0],
            ef(rec_ty),
            sp(),
        )
        .expect("reta")
        .1;
    let got1 = b
        .emit_prim(
            body,
            PrimOp::RecordGet(SymId(11)),
            &[rec_eta],
            f64_t.clone(),
            sp(),
        )
        .expect("g1")
        .1;
    let tg0 = b
        .emit_prim(body, PrimOp::TupleGet(0), &[tup], f64_t.clone(), sp())
        .expect("tg0")
        .1;
    let tg1 = b
        .emit_prim(body, PrimOp::TupleGet(1), &[tup], f64_t.clone(), sp())
        .expect("tg1")
        .1;
    let t_eta = b
        .emit_prim(body, PrimOp::TupleMake, &[tg0, tg1], ef(tup_ty), sp())
        .expect("teta")
        .1;
    let sum = b
        .emit_prim(body, PrimOp::Add, &[got0, got1], f64_t.clone(), sp())
        .expect("sum")
        .1;
    let sum2 = b
        .emit_prim(body, PrimOp::Add, &[sum, a_pz], f64_t.clone(), sp())
        .expect("sum2")
        .1;
    let sum3 = b
        .emit_prim(body, PrimOp::Add, &[sum2, z_mul_l], f64_t.clone(), sp())
        .expect("sum3")
        .1;
    let sum4 = b
        .emit_prim(body, PrimOp::Add, &[sum3, z_mul_r], f64_t.clone(), sp())
        .expect("sum4")
        .1;
    let pr_get = b
        .emit_prim(
            body,
            PrimOp::RecordGet(SymId(10)),
            &[ps[2]],
            f64_t.clone(),
            sp(),
        )
        .expect("prg")
        .1;
    let pr_eta = b
        .emit_prim(
            body,
            PrimOp::RecordWith(SymId(10)),
            &[ps[2], pr_get],
            ef(ZirType::Record(vec![
                (SymId(10), ZirType::F64),
                (SymId(11), ZirType::F64),
            ])),
            sp(),
        )
        .expect("preta")
        .1;
    b.set_region_results(body, &[sum4, t_eta, pr_eta])
        .expect("res");
    let m = b.finish();
    let res = optimize_ad_module(&m, &AdOptConfig::strict_ieee()).expect("opt");
    assert!(res.stats.identities_folded >= 8);
    assert!(res.stats.tuple_projections_folded >= 4);
    assert!(res.stats.dead_nodes_eliminated >= 4);
}

#[test]
fn ad_opt_revolve_edge_cases_and_simulator_errors() {
    assert_eq!(revolve_beta(0, 5), 1);
    assert_eq!(revolve_beta(5, 0), 1);
    assert_eq!(revolve_min_reps(0, 4), 0);
    assert_eq!(revolve_num_forward_steps(0, 4), 0);
    assert!(revolve_num_forward_steps(16, 4) >= 16);
    assert!(matches!(
        plan_revolve(0, 2),
        Err(AdOptError::InvalidRevolveBudget { .. })
    ));
    assert!(matches!(
        plan_revolve(5, 0),
        Err(AdOptError::InvalidRevolveBudget { .. })
    ));
    let p1 = plan_revolve(1, 1).expect("1 step");
    let r1 = simulate_revolve_plan(&p1).expect("sim 1");
    assert_eq!(r1.steps_differentiated, 1);
    assert!(r1.exact_reverse_order);

    let p_many = plan_revolve(16, 4).expect("16 steps");
    let r_many = simulate_revolve_plan(&p_many).expect("sim 16");
    assert_eq!(r_many.steps_differentiated, 16);
    assert!(r_many.peak_live_slots <= 4);

    let bad_plans = [
        RevolvePlan {
            steps: 0,
            max_slots: 1,
            actions: vec![],
            optimal_reps: 0,
            total_forward_steps: 0,
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            actions: vec![RevolveAction::TakeCheckpoint { slot: 1, step: 0 }],
            optimal_reps: 0,
            total_forward_steps: 0,
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            actions: vec![RevolveAction::TakeCheckpoint { slot: 0, step: 1 }],
            optimal_reps: 0,
            total_forward_steps: 0,
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            actions: vec![RevolveAction::Advance { from: 0, to: 0 }],
            optimal_reps: 0,
            total_forward_steps: 0,
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            actions: vec![RevolveAction::Advance { from: 0, to: 2 }],
            optimal_reps: 0,
            total_forward_steps: 0,
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            actions: vec![RevolveAction::FirstTurn { step: 0 }],
            optimal_reps: 0,
            total_forward_steps: 0,
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            actions: vec![RevolveAction::YouTurn { step: 0 }],
            optimal_reps: 0,
            total_forward_steps: 0,
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            actions: vec![
                RevolveAction::Advance { from: 0, to: 1 },
                RevolveAction::FirstTurn { step: 1 },
                RevolveAction::FirstTurn { step: 0 },
            ],
            optimal_reps: 1,
            total_forward_steps: 1,
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            actions: vec![RevolveAction::Restore { slot: 0, step: 0 }],
            optimal_reps: 0,
            total_forward_steps: 0,
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            actions: vec![
                RevolveAction::Advance { from: 0, to: 1 },
                RevolveAction::FirstTurn { step: 1 },
            ],
            optimal_reps: 1,
            total_forward_steps: 1,
        },
    ];
    for bp in &bad_plans {
        assert!(
            simulate_revolve_plan(bp).is_err(),
            "expected err for {bp:?}"
        );
    }
}

#[test]
fn ad_opt_revolve_slot_overwrite_and_fold_negative_paths() {
    // Exercise TakeCheckpoint overwriting an occupied slot (step_to_slots cleanup closure).
    let overwrite_plan = RevolvePlan {
        steps: 2,
        max_slots: 1,
        optimal_reps: 1,
        total_forward_steps: 1,
        actions: vec![
            RevolveAction::TakeCheckpoint { slot: 0, step: 0 },
            RevolveAction::Advance { from: 0, to: 1 },
            RevolveAction::TakeCheckpoint { slot: 0, step: 1 },
            RevolveAction::FirstTurn { step: 1 },
        ],
    };
    assert!(simulate_revolve_plan(&overwrite_plan).is_err());
}
