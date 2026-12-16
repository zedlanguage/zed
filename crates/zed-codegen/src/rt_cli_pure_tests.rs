//! Unit tests verifying byte-for-byte parity between `format_word_slim_into`
//! and `format_word_canonical`, plus `run_aot_pure` / `run_aot_pure_imm`
//! teardown, leak detection, and `ExitNoFreePure` behavior.

use zed_rt::{ExitReclaimPolicy, RtContext, Word};

use super::{format_word_slim_into, run_aot_pure, run_aot_pure_imm};
use crate::rt_cli::encode_output_mode_and_reclaim;
use crate::rt_cmp::format_word_canonical;

#[expect(
    unsafe_code,
    reason = "testing Word formatting parity against format_word_canonical"
)]
fn assert_slim_matches_canonical(ctx: &RtContext, w: Word) {
    let mut buf = Vec::new();
    // SAFETY: `w` is a live Word in `ctx.heap`.
    let ok = unsafe { format_word_slim_into(ctx, w, &mut buf) };
    assert!(ok, "expected format_word_slim_into to handle {w:?}");
    // SAFETY: `w` is a live Word in `ctx.heap`.
    let canon = unsafe { format_word_canonical(ctx, w) };
    assert_eq!(String::from_utf8(buf).unwrap(), canon);
}

#[test]
#[expect(unsafe_code, reason = "allocating and releasing test Words on RtHeap")]
fn format_word_slim_matches_canonical_across_scalars_bigint_and_ascii_strings() {
    let mut ctx = RtContext::new(256);
    assert_slim_matches_canonical(&ctx, Word::unit());
    assert_slim_matches_canonical(&ctx, Word::bool(true));
    assert_slim_matches_canonical(&ctx, Word::bool(false));
    for n in [0i64, 1, -1, 42, -123456789, (1i64 << 58) - 1, -(1i64 << 58)] {
        assert_slim_matches_canonical(&ctx, Word::int(n));
    }
    assert_slim_matches_canonical(&ctx, Word::f64(0.0));
    assert_slim_matches_canonical(&ctx, Word::f64(-3.5));
    assert_slim_matches_canonical(&ctx, Word::atom(7));

    // 1-limb, zero-limb, and multi-limb positive/negative BigInt cases.
    let big_pos = ctx.heap.alloc_bigint(1, &[u64::MAX]).unwrap();
    let big_neg = ctx.heap.alloc_bigint(-1, &[1u64 << 63]).unwrap();
    let big_zero = ctx.heap.alloc_bigint(0, &[]).unwrap();
    let big_wide_pos = ctx
        .heap
        .alloc_bigint(1, &[1, 2, 0x1234_5678_9abc_def0])
        .unwrap();
    let big_wide_neg = ctx.heap.alloc_bigint(-1, &[0, 1_000_000_000, 7]).unwrap();
    let big_all_zero_limbs = ctx.heap.alloc_bigint(0, &[0, 0]).unwrap();
    assert_slim_matches_canonical(&ctx, big_pos);
    assert_slim_matches_canonical(&ctx, big_neg);
    assert_slim_matches_canonical(&ctx, big_zero);
    assert_slim_matches_canonical(&ctx, big_wide_pos);
    assert_slim_matches_canonical(&ctx, big_wide_neg);
    assert_slim_matches_canonical(&ctx, big_all_zero_limbs);

    // ASCII SmallStr, RopeStr with all escape classes, and non-ASCII rejection.
    let s_small = ctx.heap.alloc_rope_str("hello world").unwrap();
    let s_esc = ctx
        .heap
        .alloc_rope_str("a\\b\"c\td\re\nf\0g\x01\x1f\x7f_long_rope_string")
        .unwrap();
    let s_utf8 = ctx.heap.alloc_rope_str("caf\u{00e9}").unwrap();
    assert_slim_matches_canonical(&ctx, s_small);
    assert_slim_matches_canonical(&ctx, s_esc);
    let mut utf8_buf = Vec::new();
    // SAFETY: `s_utf8` is a live heap Word.
    assert!(!unsafe { format_word_slim_into(&ctx, s_utf8, &mut utf8_buf) });

    // Non-scalar composite tuple is rejected cleanly.
    // SAFETY: Immediate words require no RC retention.
    let tup = unsafe { ctx.heap.alloc_tuple(&[Word::unit(), Word::bool(true)]) }.unwrap();
    let mut tup_buf = Vec::new();
    // SAFETY: `tup` is a live heap Word.
    assert!(!unsafe { format_word_slim_into(&ctx, tup, &mut tup_buf) });

    for w in [
        big_pos,
        big_neg,
        big_zero,
        big_wide_pos,
        big_wide_neg,
        big_all_zero_limbs,
        s_small,
        s_esc,
        s_utf8,
        tup,
    ] {
        // SAFETY: All words were allocated on `ctx.heap` with rc=1.
        let _ = unsafe { ctx.heap.dec_rc(w) };
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[expect(unsafe_code, reason = "C-ABI test entry wrapper")]
unsafe extern "C" fn entry_int(_ctx: *mut RtContext, _argv: *const Word, _argc: usize) -> Word {
    Word::int(7)
}

#[expect(unsafe_code, reason = "C-ABI test entry wrapper")]
unsafe extern "C" fn entry_atom(_ctx: *mut RtContext, _argv: *const Word, _argc: usize) -> Word {
    Word::atom(42)
}

#[expect(unsafe_code, reason = "C-ABI test entry wrapper")]
unsafe extern "C" fn entry_unit(_ctx: *mut RtContext, _argv: *const Word, _argc: usize) -> Word {
    Word::unit()
}

#[expect(unsafe_code, reason = "C-ABI test entry wrapper")]
unsafe extern "C" fn entry_leaking(ctx: *mut RtContext, _argv: *const Word, _argc: usize) -> Word {
    // SAFETY: Test runner supplies a live `RtContext`.
    let ctx_ref = unsafe { &mut *ctx };
    let _leaked = ctx_ref.heap.alloc_bigint(1, &[99]).unwrap();
    Word::int(0)
}

#[test]
#[expect(
    unsafe_code,
    reason = "invoking run_aot_pure and run_aot_pure_imm test wrappers"
)]
fn pure_runners_handle_modes_reclaim_policies_and_leak_detection() {
    let full_print = encode_output_mode_and_reclaim(1, ExitReclaimPolicy::FullTeardownVerify);
    let full_exit = encode_output_mode_and_reclaim(2, ExitReclaimPolicy::FullTeardownVerify);
    let full_silent = encode_output_mode_and_reclaim(0, ExitReclaimPolicy::FullTeardownVerify);
    let nofree_exit = encode_output_mode_and_reclaim(2, ExitReclaimPolicy::ExitNoFreePure);

    // SAFETY: Test entry wrappers uphold the 0-arg C-ABI contract.
    unsafe {
        assert_eq!(run_aot_pure_imm(entry_int, 256, full_print), 0);
        assert_eq!(run_aot_pure_imm(entry_int, 256, full_exit), 7);
        assert_eq!(run_aot_pure_imm(entry_atom, 256, full_exit), 1);
        assert_eq!(run_aot_pure_imm(entry_unit, 256, full_exit), 0);
        assert_eq!(run_aot_pure_imm(entry_int, 256, full_silent), 0);
        assert_eq!(run_aot_pure_imm(entry_leaking, 256, full_silent), 2);
        assert_eq!(run_aot_pure_imm(entry_leaking, 256, nofree_exit), 0);

        assert_eq!(run_aot_pure(entry_int, 256, full_print), 0);
        assert_eq!(run_aot_pure(entry_atom, 256, full_exit), 1);
        assert_eq!(run_aot_pure(entry_leaking, 256, full_silent), 2);
    }
}

fn build_const_module(cv: zed_zir::ConstVal, ty: zed_zir::ZirType) -> zed_zir::ZirModule {
    let mut b = zed_zir::ModuleBuilder::new();
    let (fid, reg, _) = b
        .begin_function(zed_intern::SymId(0), &[], true, zed_span::Span::synthetic())
        .unwrap();
    let (_, val) = b
        .emit_const(
            reg,
            cv,
            zed_zir::EdgeFact::typed(ty),
            zed_span::Span::synthetic(),
        )
        .unwrap();
    b.set_region_results(reg, &[val]).unwrap();
    let mut m = b.finish();
    m.entry = Some(fid);
    m
}

#[test]
fn obj_emit_wrappers_grants_slim_scalar_and_archive_key_coverage() {
    use zed_rt::{MainLimits, PortCaps};
    use zed_zir::{ConstVal, FuncDef, FuncId, ModuleBuilder, RegionId, ZirModule, ZirType};

    use crate::obj_emit::{
        AotConfig, emit_module_object, emit_module_object_with_exit_reclaim,
        emit_module_object_with_fuel, emit_module_object_with_fuel_and_exit_reclaim,
        encode_port_caps,
    };
    use crate::obj_emit_main::entry_ret_is_slim_scalar;
    use crate::rt_archive::{RuntimeArchiveConfig, archive_cache_key};

    let pmu_caps = PortCaps {
        pmu: true,
        ..PortCaps::deny_all()
    };
    assert_eq!(encode_port_caps(&pmu_caps) & (1 << 5), 1 << 5);

    let empty_m = ZirModule::new();
    let empty_plan =
        crate::proof_opts::analyze_module_opts(&empty_m, &zed_zir::ModuleRcPlan::default(), true);
    assert!(!entry_ret_is_slim_scalar(&empty_m, &empty_plan, FuncId(99)));

    let mut bad_reg_m = ZirModule::new();
    let bad_fid = bad_reg_m.funcs.push(FuncDef {
        name: zed_intern::SymId(0),
        body: RegionId(99),
        exported: true,
        span: zed_span::Span::synthetic(),
    });
    assert!(!entry_ret_is_slim_scalar(&bad_reg_m, &empty_plan, bad_fid));

    let mut no_res_b = ModuleBuilder::new();
    let (f_no_res, _, _) = no_res_b
        .begin_function(zed_intern::SymId(0), &[], true, zed_span::Span::synthetic())
        .unwrap();
    assert!(!entry_ret_is_slim_scalar(
        &no_res_b.finish(),
        &empty_plan,
        f_no_res
    ));

    let m_ascii = build_const_module(ConstVal::Str("ok".into()), ZirType::Str);
    let m_utf8 = build_const_module(ConstVal::Str("caf\u{00e9}".into()), ZirType::Str);
    let m_union = build_const_module(
        ConstVal::Bool(true),
        ZirType::Union(vec![ZirType::Bool, ZirType::Int]),
    );
    let m_unit_any = build_const_module(ConstVal::Unit, ZirType::Str);
    assert!(entry_ret_is_slim_scalar(
        &m_ascii,
        &empty_plan,
        m_ascii.entry.unwrap()
    ));
    assert!(!entry_ret_is_slim_scalar(
        &m_utf8,
        &empty_plan,
        m_utf8.entry.unwrap()
    ));
    assert!(entry_ret_is_slim_scalar(
        &m_union,
        &empty_plan,
        m_union.entry.unwrap()
    ));
    assert!(entry_ret_is_slim_scalar(
        &m_unit_any,
        &empty_plan,
        m_unit_any.entry.unwrap()
    ));

    // Cover obj_emit wrappers + MainLimits encoding (valid & invalid u64::MAX).
    let m_int = build_const_module(ConstVal::Int(zed_num::Int::from(1i64)), ZirType::Int);
    let rc_plan = zed_zir::plan_module_rc(&m_int).unwrap();
    let fuel = crate::FuelLimits::default();
    let cfg_limits = AotConfig {
        main_limits: MainLimits {
            max_steps: Some(1_000),
            max_wall_ns: Some(5_000_000),
            max_heap_bytes: Some(1 << 20),
            max_stack_depth: None,
        },
        ..AotConfig::default()
    };
    assert!(emit_module_object(&m_int, &rc_plan, None, None, &cfg_limits).is_ok());
    let cfg_bad_limits = AotConfig {
        main_limits: MainLimits {
            max_steps: Some(u64::MAX),
            ..MainLimits::default()
        },
        ..AotConfig::default()
    };
    assert!(emit_module_object(&m_int, &rc_plan, None, None, &cfg_bad_limits).is_err());

    let cfg = AotConfig::default();
    assert!(emit_module_object_with_fuel(&m_int, &rc_plan, None, None, &cfg, &fuel).is_ok());
    assert!(
        emit_module_object_with_exit_reclaim(
            &m_int,
            &rc_plan,
            None,
            None,
            &cfg,
            ExitReclaimPolicy::FullTeardownVerify,
        )
        .is_ok()
    );
    assert!(
        emit_module_object_with_fuel_and_exit_reclaim(
            &m_int,
            &rc_plan,
            None,
            None,
            &cfg,
            &fuel,
            ExitReclaimPolicy::ExitNoFreePure,
        )
        .is_ok()
    );

    // Cover entry_ret_is_slim_scalar non-const origin (FuncParam) fallback.
    let mut param_b = ModuleBuilder::new();
    let (f_param, r_param, params) = param_b
        .begin_function(
            zed_intern::SymId(0),
            &[zed_zir::ParamSpec::new(zed_zir::EdgeFact::typed(
                ZirType::Str,
            ))],
            true,
            zed_span::Span::synthetic(),
        )
        .unwrap();
    param_b.set_region_results(r_param, &[params[0]]).unwrap();
    assert!(!entry_ret_is_slim_scalar(
        &param_b.finish(),
        &empty_plan,
        f_param
    ));

    // Cover env/process/net grant encoding and non-synthetic span in emit_main_shim.
    let mut rich_caps = PortCaps::deny_all();
    rich_caps.env_vars.insert("PATH".to_owned());
    rich_caps.proc_spawn.insert(zed_rt::port_proc::ProcGrant {
        executable: "/bin/true".to_owned(),
        allowed_env: ["HOME".to_owned()].into_iter().collect(),
    });
    rich_caps.net_connect.insert(zed_rt::port_net::NetGrant {
        host: zed_rt::port_net::HostPattern::exact_host("example.com").unwrap(),
        ports: zed_rt::port_net::PortRange::new(443, 443).unwrap(),
    });
    let cfg_rich = AotConfig {
        port_caps: rich_caps,
        ..AotConfig::default()
    };
    assert!(emit_module_object(&m_int, &rc_plan, None, None, &cfg_rich).is_ok());

    // Cover archive_cache_key and RuntimeArchiveCache warm-hit path.
    let rt_cfg = RuntimeArchiveConfig::default();
    let key = archive_cache_key(&rt_cfg).unwrap();
    assert_eq!(key.len(), 64);
    let mut rt_cache = crate::rt_archive::RuntimeArchiveCache::default();
    let first = rt_cache.ensure(&rt_cfg).unwrap();
    let second = rt_cache.ensure(&rt_cfg).unwrap();
    assert_eq!(first.cache_key, second.cache_key);
    assert!(second.cached_hit);
}
