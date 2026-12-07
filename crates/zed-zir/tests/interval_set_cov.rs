//! Exhaustive unit-coverage suite for `zed-zir::interval_set` and
//! `zed-zir::interval_set_ops`.

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, INTERVAL_SET_MAKE_MAGIC, INTERVAL_SET_SPEC_MAGIC, IntervalLoweringPlan,
    ModuleBuilder, ParamSpec, RegionKind, TestIntervalSetSpec, ZirError, ZirInterval, ZirType,
    decode_test_interval_set_value, emit_test_interval_set, is_interval_set_make_marker,
    is_interval_set_make_value, is_interval_set_spec_bytes, normalize_zir_intervals,
    zir_intervals_diff, zir_intervals_intersect, zir_intervals_union,
};

fn luke_spec() -> TestIntervalSetSpec {
    TestIntervalSetSpec::new(
        vec![
            ZirInterval { lo: 0, hi: 31 },
            ZirInterval { lo: 92, hi: 92 },
            ZirInterval { lo: 127, hi: 127 },
            ZirInterval { lo: 128, hi: 159 },
            ZirInterval { lo: 8234, hi: 8238 },
            ZirInterval { lo: 8294, hi: 8297 },
            ZirInterval {
                lo: 64976,
                hi: 65007,
            },
        ],
        true,
    )
    .with_constant_time(true)
}

#[test]
fn zir_interval_spec_codec_and_malformed_rejections() {
    assert_eq!(ZirInterval::new(10, 5), None);
    assert_eq!(ZirInterval::from_half_open(0, i64::MIN), None);
    assert_eq!(ZirInterval::from_half_open(5, 5), None);
    let iv = ZirInterval::from_half_open(0, 32).unwrap_or(ZirInterval::singleton(0));
    assert_eq!(iv, ZirInterval { lo: 0, hi: 31 });
    assert_eq!(iv.width_u128(), 32);
    assert!(iv.contains(0) && iv.contains(31) && !iv.contains(32));

    let spec = luke_spec();
    assert!(spec.eval_non_int());
    assert!(!spec.eval_i64(92));
    assert!(spec.eval_i64(65));
    assert_eq!(spec.total_len(), 107);
    let enc = spec.encode();
    assert!(is_interval_set_spec_bytes(&enc));
    assert!(!is_interval_set_spec_bytes(b"SHORT"));
    assert!(!is_interval_set_spec_bytes(&[0u8; 16]));
    assert!(is_interval_set_make_marker(INTERVAL_SET_MAKE_MAGIC));
    assert!(!is_interval_set_make_marker(INTERVAL_SET_SPEC_MAGIC));
    assert_eq!(TestIntervalSetSpec::decode(&enc), Some(spec.clone()));
    assert_eq!(TestIntervalSetSpec::decode(b"TINY"), None);
    assert_eq!(TestIntervalSetSpec::decode(&[0u8; 16]), None);
    let mut bad_cnt = enc.clone();
    bad_cnt[12..16].copy_from_slice(&99_u32.to_le_bytes());
    assert_eq!(TestIntervalSetSpec::decode(&bad_cnt), None);
    assert!(!spec.eval_i64(64980));
    assert!(spec.eval_i64(50000));
    let small_spec = TestIntervalSetSpec::new(vec![ZirInterval { lo: 1, hi: 5 }], false);
    assert!(small_spec.eval_i64(3) && !small_spec.eval_i64(9));

    let mut bad_flags = enc.clone();
    bad_flags[8] = 4;
    assert_eq!(TestIntervalSetSpec::decode(&bad_flags), None);
    let mut bad_pad = enc.clone();
    bad_pad[9] = 1;
    assert_eq!(TestIntervalSetSpec::decode(&bad_pad), None);
    let mut bad_len = enc;
    bad_len.push(0);
    assert_eq!(TestIntervalSetSpec::decode(&bad_len), None);
    let mut bad_inv = TestIntervalSetSpec::new(vec![ZirInterval { lo: 1, hi: 2 }], false).encode();
    bad_inv[16..24].copy_from_slice(&5_i64.to_le_bytes());
    assert_eq!(TestIntervalSetSpec::decode(&bad_inv), None);
    let mut bad_touch = TestIntervalSetSpec::new(
        vec![ZirInterval { lo: 1, hi: 2 }, ZirInterval { lo: 10, hi: 12 }],
        false,
    )
    .encode();
    bad_touch[32..40].copy_from_slice(&3_i64.to_le_bytes());
    assert_eq!(TestIntervalSetSpec::decode(&bad_touch), None);
}

#[test]
fn zir_interval_strategy_classification_all_tiers() {
    assert!(matches!(
        TestIntervalSetSpec::new(vec![], false).classify_strategy(),
        IntervalLoweringPlan::Trivial(false)
    ));
    let univ = TestIntervalSetSpec::new(
        vec![ZirInterval {
            lo: i64::MIN,
            hi: i64::MAX,
        }],
        true,
    );
    assert!(matches!(
        univ.classify_strategy(),
        IntervalLoweringPlan::Trivial(false)
    ));
    let bm = TestIntervalSetSpec::new(
        vec![ZirInterval { lo: 10, hi: 20 }, ZirInterval::singleton(40)],
        false,
    );
    assert!(matches!(
        bm.classify_strategy(),
        IntervalLoweringPlan::Bitmask64 { .. }
    ));
    let lin = TestIntervalSetSpec::new(
        vec![
            ZirInterval { lo: 0, hi: 10 },
            ZirInterval { lo: 1000, hi: 1010 },
        ],
        false,
    );
    assert!(matches!(
        lin.classify_strategy(),
        IntervalLoweringPlan::Linear { .. }
    ));
    let bs = TestIntervalSetSpec::new(
        (0..6)
            .map(|i| ZirInterval {
                lo: i * 100,
                hi: i * 100 + 5,
            })
            .collect(),
        false,
    );
    assert!(matches!(
        bs.classify_strategy(),
        IntervalLoweringPlan::RodataBitset { .. }
    ));
    assert!(matches!(
        luke_spec().classify_strategy(),
        IntervalLoweringPlan::DensePrefixSplit { .. }
    ));
    let sparse = TestIntervalSetSpec::new(
        (0..8)
            .map(|i| ZirInterval {
                lo: i * 100_000,
                hi: i * 100_000 + 5,
            })
            .collect(),
        false,
    );
    assert!(matches!(
        sparse.classify_strategy(),
        IntervalLoweringPlan::BinarySearch { .. }
    ));
}

#[test]
fn zir_interval_algebra_and_module_emit_helpers() -> Result<(), ZirError> {
    let mut a = vec![
        ZirInterval { lo: 20, hi: 30 },
        ZirInterval { lo: 0, hi: 10 },
        ZirInterval { lo: 11, hi: 15 },
    ];
    normalize_zir_intervals(&mut a);
    let b = vec![
        ZirInterval { lo: 5, hi: 25 },
        ZirInterval { lo: 40, hi: 50 },
    ];
    let u = zir_intervals_union(&a, &b);
    let i = zir_intervals_intersect(&a, &b);
    let d = zir_intervals_diff(&a, &b);
    assert_eq!(
        u,
        vec![
            ZirInterval { lo: 0, hi: 30 },
            ZirInterval { lo: 40, hi: 50 }
        ]
    );
    assert_eq!(
        i,
        vec![
            ZirInterval { lo: 5, hi: 15 },
            ZirInterval { lo: 20, hi: 25 }
        ]
    );
    assert_eq!(
        d,
        vec![ZirInterval { lo: 0, hi: 4 }, ZirInterval { lo: 26, hi: 30 }]
    );
    assert_eq!(zir_intervals_diff(&a, &[]), a);
    assert_eq!(
        zir_intervals_diff(&a, &[ZirInterval { lo: -10, hi: -1 }]),
        a
    );
    assert_eq!(zir_intervals_diff(&[], &b), vec![]);

    let spec = luke_spec();
    let mut mb = ModuleBuilder::new();
    let (rid, params) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec {
            name: None,
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    let (_, test_v) = emit_test_interval_set(&mut mb, rid, params[0], &spec, Span::synthetic())?;
    let (_, mk_v) = mb.emit_const(
        rid,
        ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec()),
        EdgeFact::typed(ZirType::Unit),
        Span::synthetic(),
    )?;
    let (_, int_v) = mb.emit_const(
        rid,
        ConstVal::Int(zed_num::Int::from(7)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, spec_v) = mb.emit_const(
        rid,
        ConstVal::Bytes(spec.encode()),
        EdgeFact::typed(ZirType::Unit),
        Span::synthetic(),
    )?;
    mb.set_region_results(rid, &[test_v])?;
    let mod_zir = mb.finish();
    assert!(is_interval_set_make_value(&mod_zir, mk_v));
    assert!(!is_interval_set_make_value(&mod_zir, params[0]));
    assert!(!is_interval_set_make_value(&mod_zir, int_v));
    assert!(!is_interval_set_make_value(&mod_zir, test_v));
    assert!(decode_test_interval_set_value(&mod_zir, params[0]).is_none());
    assert!(decode_test_interval_set_value(&mod_zir, int_v).is_none());
    assert!(decode_test_interval_set_value(&mod_zir, test_v).is_none());
    assert_eq!(decode_test_interval_set_value(&mod_zir, spec_v), Some(spec));
    Ok(())
}
