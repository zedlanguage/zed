//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`), Rust `zed-rt` oracle lockstep cross-checks, and
//! Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed
//! negative controls for `zed/selfhost/rt/port_io_retained/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::port_proc::ProcStatus;
use zed_rt::retained_port::{
    DomDynamicAttrs, DomHotCursor, DomPortAdapter, DomStaticNode, DomTemplate, GpuHotParticles,
    GpuPortAdapter, GpuShaderMesh, GpuUniforms, PortId, PortRetentionAction, PortRetentionProfile,
    PortRetentionProfileKind, PortSafety, PortSiteCandidate, PortStratum, RetainedHandlePool,
    RetainedPortAdapter, SiteId, SqlFilterParams, SqlHotCursor, SqlPortAdapter, SqlQueryAst,
    plan_port_retention,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const RET_CORE: &str = "rt/word_atoms.zed,hash/blake3_compress.zed,hash/blake3.zed,rt/memo/framing.zed,rt/port_io_retained/ret_types.zed,rt/port_io_retained/ret_handle_table.zed,rt/port_io_retained/ret_pool_lru.zed,rt/port_io_retained/ret_pool.zed";
const RET_PLANNER: &str = "rt/word_atoms.zed,hash/blake3_compress.zed,hash/blake3.zed,rt/memo/framing.zed,rt/port_io_retained/ret_types.zed,rt/port_io_retained/ret_planner_types.zed,rt/port_io_retained/ret_planner.zed";
const NET_PROC: &str = "rt/word_atoms.zed,rt/word.zed,rt/port_cap.zed,rt/port_io_reason_errno.zed,rt/port_io_reason.zed,rt/port_io_retained/net_error.zed,rt/port_io_retained/net_deadline.zed,rt/port_io_retained/net_registry.zed,rt/port_io_retained/proc_types.zed,rt/port_io_retained/proc_unix.zed,rt/port_io_retained/proc_registry.zed";
const FS_HOST: &str = "rt/word_atoms.zed,rt/word.zed,rt/port_cap.zed,rt/port_io_reason_errno.zed,rt/port_io_reason.zed,rt/port_io_retained/net_error.zed,rt/port_io_retained/net_deadline.zed,rt/port_io_retained/net_registry.zed,rt/port_io_retained/proc_types.zed,rt/port_io_retained/fs_types.zed,rt/port_io_retained/fs_unix.zed,rt/port_io_retained/fs_sandbox.zed,rt/port_io_retained/fs_ops.zed,rt/port_io_retained/host_types.zed,rt/port_io_retained/host_ext.zed";

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "zed_port_io_{tag}_{}_{seq}.elf",
        std::process::id()
    ))
}

fn load_bundle(rel_csv: &str, extra: Option<&str>, driver: &str) -> Result<String, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
    let mut combined = String::from(if rel_csv.contains("port_io_reason") {
        "int_dec_str(n: int) -> Utf8String = if n < 0 then \"-\" ++ int_dec_str(-n) else if n < 10 then from_codepoint(48 + bitAnd(n, 15)) else int_dec_str(n div 10) ++ from_codepoint(48 + bitAnd(n mod 10, 15));\n"
    } else {
        ""
    });
    for rel in rel_csv.split(',').chain(extra) {
        let mut skip = false;
        for line in fs::read_to_string(root.join(rel))?.lines() {
            let t = line.trim();
            let dup = rel.ends_with("_errno.zed") && t.starts_with("type IoReason");
            if skip || dup || t.starts_with("import ") {
                skip = !t.ends_with(';');
                continue;
            }
            combined.push_str(line);
            combined.push('\n');
        }
    }
    combined.push_str(driver);
    Ok(combined)
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, want, "{name}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{name}: pre-PE mismatch");
    assert_eq!(rep.jit_post_pe_canonical, want, "{name}: post-PE mismatch");
    assert_eq!(rep.aot_canonical, want, "{name}: AOT mismatch");

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "{name}: compile errors");
    let mut cfg = BuildConfig::new(temp_elf_path(name));
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes + inspect_elf64(&bytes)?.debug_bytes, 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, exp: BytesExpectation, pref: f64, hard: f64) {
    assert!(rep.assert_bytes(exp).is_ok(), "{}: {exp:?}", rep.name);
    assert!(
        rep.work_ratio <= hard,
        "{}: {:.2}x > {hard:.2}x",
        rep.name,
        rep.work_ratio
    );
    if rep.work_ratio > pref {
        eprintln!("note: {} {:.2}x > {pref:.2}x", rep.name, rep.work_ratio);
    }
}

fn digest_lo_u64(d: &[u8; 32]) -> u64 {
    u64::from_le_bytes([d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]])
}

#[test]
fn test_4way_parity_and_stripped_elf_all_suites() -> TestRes {
    let core_src = load_bundle(
        RET_CORE,
        None,
        "main() -> int { (ht, h, _, _) = handle_table_alloc(handle_table_new()); if handle_gen(h) == 1 && ht.live_count == 1 then 0 else 1 }",
    )?;
    audit_4way_and_stripped_elf("port_io_ret_core_elf", &core_src, "int:0")?;

    let np_src = load_bundle(NET_PROC, Some("rt/port_io_retained/tests_net_proc.zed"), "")?;
    audit_4way_and_stripped_elf("port_io_net_proc_suite_4way", &np_src, "int:0")?;

    let fh_src = load_bundle(FS_HOST, Some("rt/port_io_retained/tests_fs_host.zed"), "")?;
    audit_4way_and_stripped_elf("port_io_fs_host_suite_4way", &fh_src, "int:0")
}

fn mk_cand(id: u32, safety: PortSafety, res: u64) -> PortSiteCandidate {
    PortSiteCandidate {
        site_id: SiteId(id),
        port_id: PortId(1),
        adapter_verified: true,
        static_stratum: PortStratum::Static,
        dynamic_stratum: PortStratum::WaveReactive(1),
        hot_stratum: PortStratum::HotTransient,
        safety,
        expected_waves: 100,
        change_prob_ppm: 100_000,
        cost_immediate: 500,
        cost_retain: 1000,
        cost_patch: 50,
        cost_invoke: 10,
        resource_cost: res,
    }
}

fn oracle_dom_gpu() -> Result<[i64; 4], Box<dyn Error>> {
    let d_tpl = DomTemplate {
        template_id: 42,
        static_nodes: vec![DomStaticNode {
            tag_id: 1,
            base_width: 120,
            base_height: 45,
            style_hash: 0x1234_5678,
        }],
    };
    let d = RetainedHandlePool::new(
        DomPortAdapter::new(PortId(1)),
        PortRetentionProfile::balanced(),
    )
    .dispatch_wave(
        &d_tpl,
        &DomDynamicAttrs {
            theme_scale: 3,
            scroll_offset: -17,
            visible_flags: 0x55AA,
        },
        &DomHotCursor {
            cursor_x: 111,
            cursor_y: -29,
            hover_slot: 5,
        },
        PortSafety::Clean,
        PortRetentionAction::RetainPortStatic,
    )?;
    let g = RetainedHandlePool::new(
        GpuPortAdapter::new(PortId(2)),
        PortRetentionProfile::balanced(),
    )
    .dispatch_wave(
        &GpuShaderMesh {
            shader_id: 19,
            vertices: vec![[10, -20, 30], [-40, 50, -60]],
        },
        &GpuUniforms {
            scale_xyz: [2, -3, 5],
            translate_xyz: [100, -200, 300],
            material_id: 11,
        },
        &GpuHotParticles {
            particle_seed: -77,
            particle_count: 128,
            frame_tick: 9999,
        },
        PortSafety::Clean,
        PortRetentionAction::RetainPortStatic,
    )?;
    Ok([
        d.output.layout_checksum as i64,
        digest_lo_u64(&d.output.frame_digest) as i64,
        g.output.draw_checksum as i64,
        digest_lo_u64(&g.output.frame_digest) as i64,
    ])
}

fn oracle_sql_plan() -> Result<[i64; 6], Box<dyn Error>> {
    let s = RetainedHandlePool::new(
        SqlPortAdapter::new(PortId(3)),
        PortRetentionProfile::balanced(),
    )
    .dispatch_wave(
        &SqlQueryAst {
            table_id: 77,
            base_offset: -12,
            column_weights: vec![5, -13, 29],
        },
        &SqlFilterParams {
            min_key: -50,
            max_key: 150,
            multiplier: 7,
        },
        &SqlHotCursor {
            offset: 12,
            limit: 50,
            page_token: 0xDEAD_BEEF,
        },
        PortSafety::Clean,
        PortRetentionAction::RetainPortStatic,
    )?;
    let cands = vec![
        mk_cand(10, PortSafety::Clean, 120),
        mk_cand(11, PortSafety::SecretOrCryptosafe, 50),
    ];
    let pl = plan_port_retention(
        &cands,
        PortRetentionProfile {
            kind: PortRetentionProfileKind::Balanced,
            port_resource_budget: 250,
            mem_weight: 2,
            max_untrusted_handles: 1,
        },
    );
    Ok([
        s.output.aggregate_score,
        s.output.plan_checksum as i64,
        digest_lo_u64(&s.output.result_digest) as i64,
        pl.retained_site_count as i64,
        pl.total_resources_allocated as i64,
        digest_lo_u64(&pl.plan_digest) as i64,
    ])
}

#[test]
fn test_rust_oracle_lockstep_dom_gpu_sql_planner() -> TestRes {
    let dg = oracle_dom_gpu()?;
    let sp = oracle_sql_plan()?;

    let dom_drv = format!(
        r#"main() -> int = match dom_pool_submit_wave(pool_core_new(retention_budget_default()), dom_adapter_new(1),
  DomTemplate(template_id: 42, static_nodes: [DomNodeSpec(tag_id: 1, base_width: 120, base_height: 45, style_hash: 305419896)]),
  DomDynamicAttrs(theme_scale: 3, scroll_offset: -17, visible_flags: 21930),
  DomHotCursor(cursor_x: 111, cursor_y: -29, hover_slot: 5), #trusted) {{
  (_, _, o, _) -> if o.layout_checksum == {} && digest_lo_u64(o.frame_digest) == {} then 0 else 1, _ -> 2,
}};"#,
        dg[0] as u64, dg[1] as u64,
    );
    audit_4way_and_stripped_elf(
        "port_io_oracle_dom",
        &load_bundle(RET_CORE, Some("rt/port_io_retained/ret_dom.zed"), &dom_drv)?,
        "int:0",
    )?;

    let gpu_drv = format!(
        r#"main() -> int = match gpu_pool_submit_wave(pool_core_new(retention_budget_default()), gpu_adapter_new(2),
  GpuShaderMesh(shader_id: 19, vertices: [Vec3I64(x: 10, y: -20, z: 30), Vec3I64(x: -40, y: 50, z: -60)]),
  GpuUniforms(scale_xyz: Vec3I64(x: 2, y: -3, z: 5), translate_xyz: Vec3I64(x: 100, y: -200, z: 300), material_id: 11),
  GpuHotParticles(particle_seed: -77, particle_count: 128, frame_tick: 9999), #trusted) {{
  (_, _, o, _) -> if o.draw_checksum == {} && digest_lo_u64(o.frame_digest) == {} then 0 else 1, _ -> 2,
}};"#,
        dg[2] as u64, dg[3] as u64,
    );
    audit_4way_and_stripped_elf(
        "port_io_oracle_gpu",
        &load_bundle(RET_CORE, Some("rt/port_io_retained/ret_gpu.zed"), &gpu_drv)?,
        "int:0",
    )?;

    let sql_drv = format!(
        r#"main() -> int = match sql_pool_submit_wave(pool_core_new(retention_budget_default()), sql_adapter_new(3),
  SqlQueryAst(table_id: 77, base_offset: -12, column_weights: [5, -13, 29]),
  SqlFilterParams(min_key: -50, max_key: 150, multiplier: 7),
  SqlHotCursor(offset: 12, limit: 50, page_token: 3735928559), #trusted) {{
  (_, _, o, _) -> if o.aggregate_score == {} && o.plan_checksum == {} && digest_lo_u64(o.result_digest) == {} then 0 else 1, _ -> 2,
}};"#,
        sp[0], sp[1] as u64, sp[2] as u64,
    );
    audit_4way_and_stripped_elf(
        "port_io_oracle_sql",
        &load_bundle(RET_CORE, Some("rt/port_io_retained/ret_sql.zed"), &sql_drv)?,
        "int:0",
    )?;

    let pl_drv = format!(
        r#"main() -> int {{
  c1 = PortSiteCandidate(site_id: 10, port_id: 1, adapter_verified: true, static_stratum: #stratumStatic,
    dynamic_stratum: #stratumWaveReactive(1), hot_stratum: #stratumHotTransient, safety: #safetyTrusted,
    expected_waves: 100, change_prob_ppm: 100000, cost_immediate: 500, cost_retain: 1000, cost_patch: 50, cost_invoke: 10, resource_cost: 120);
  c2 = c1 with {{ site_id = 11, safety = #safetySecretOrCryptosafe, resource_cost = 50 }};
  pl = plan_port_retention([c1, c2], PlannerProfile(port_resource_budget: 250, mem_weight: 2, max_untrusted_handles: 1));
  if pl.retained_site_count == {} && pl.total_resources_allocated == {} && digest_lo_u64(pl.plan_digest) == {} then 0 else 1
}}"#,
        sp[3], sp[4], sp[5] as u64,
    );
    audit_4way_and_stripped_elf(
        "port_io_oracle_planner",
        &load_bundle(RET_PLANNER, None, &pl_drv)?,
        "int:0",
    )?;
    assert_eq!(ProcStatus::Ok.to_atom().payload(), 15);
    assert_eq!(ProcStatus::Timeout.to_atom().payload(), 10);
    Ok(())
}

#[test]
fn test_pmu_1x_to_8x_scaling() -> TestRes {
    let bench_src = load_bundle(
        RET_CORE,
        None,
        r#"bench_handle_pool(n: int) -> int {
  loop i {
    initial .ht = handle_table_new();
    initial .acc = 0;
    while i < n;
    (ht1, h1, _, _) = handle_table_alloc(ht);
    (ht2, _) = match handle_table_release(ht1, h1) { (t, idx) -> (t, idx), _ -> (ht1, 0) };
    ht' = ht2;
    acc' = acc + handle_gen(h1);
  }.acc
}
main() -> int = bench_handle_pool(16);"#,
    )?;
    let unit = compile_source_with_mode(
        "port_io_pmu",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit.interner.get("bench_handle_pool").ok_or("missing fn")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let rep_alloc = check_scaling_fresh(
        "selfhost_rt_port_io_retained_handle_table_128_to_1024",
        128,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let ok = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(
        &rep_alloc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );
    Ok(())
}

#[test]
fn test_pmu_1x_to_8x_expect_zero_o1() -> TestRes {
    let mut dom = DomPortAdapter::new(PortId(7));
    let tpl = DomTemplate {
        template_id: 1,
        static_nodes: vec![DomStaticNode {
            tag_id: 1,
            base_width: 10,
            base_height: 20,
            style_hash: 99,
        }],
    };
    let h = dom.retain(&tpl)?;
    let hot = DomHotCursor {
        cursor_x: 5,
        cursor_y: 7,
        hover_slot: 1,
    };
    let rep = check_scaling(
        "selfhost_rt_dom_invoke_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..64 {
                if let Ok(out) = dom.invoke(h, &hot) {
                    acc = acc.wrapping_add(out.layout_checksum.wrapping_add((i + n) as u64));
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep, BytesExpectation::ExpectZero, 1.5, 1.5);
    Ok(())
}

#[test]
fn test_pmu_fail_closed_negative_controls() -> TestRes {
    let quad = check_scaling(
        "port_io_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));

    let alloc_v = check_scaling_allocating(
        "port_io_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| keep(&vec![1u64; n].len()),
    )?;
    assert!(matches!(
        alloc_v.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "port_io_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
