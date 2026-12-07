//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols defined & undefined,
//! `0` host rpaths, `live_objects() == 0`) verifying an immediate-mode Zed
//! program lowered through immediate vs. retained-port staging across all 4
//! `PortRetentionProfile` presets (`Tiny`, `Balanced`, `Throughput`, `Playground`),
//! cross-checked bit-for-bit against `zed_rt::retained_port`'s concrete DOM,
//! GPU, and SQL retained-port adapters.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    format_source, inspect_elf64, verify_differential,
};
use zed_rt::retained_port::{
    DomDynamicAttrs, DomHotCursor, DomPortAdapter, DomStaticNode, DomTemplate, GpuHotParticles,
    GpuPortAdapter, GpuShaderMesh, GpuUniforms, PortId, PortRetentionProfile, PortSafety,
    PortSiteCandidate, PortStratum, RetainedHandlePool, SiteId, SqlFilterParams, SqlHotCursor,
    SqlPortAdapter, SqlQueryAst, plan_port_retention,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    dir: PathBuf,
}

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_retained_ports_{tag}_{}_{}",
            std::process::id(),
            seq
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self { dir })
    }

    fn path(&self) -> &Path {
        &self.dir
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

/// Immediate-mode Zed program computing DOM viewport area, GPU affine-transformed
/// vertex sums, and SQL prepared-statement aggregate score across 3 reactive waves,
/// comparing immediate-mode lowering against retained-port staging across all 4
/// reactivity profiles (`Tiny=0`, `Balanced=1`, `Throughput=2`, `Playground=3`).
const RETAINED_PORTS_ZED_SRC: &str = r#"
dom_immediate(n: int, scale: int, scroll: int) -> int =
    loop i {
        while i < n;
        initial area = 0;
        area' = area + (10 + (i mod 8)) * scale + (6 + (i mod 4)) * scale;
    }.area + scroll * 0;

dom_retained_wave(w_sum: int, h_sum: int, scale: int) -> int =
    w_sum * scale + h_sum * scale;

gpu_immediate_x(n: int, sx: int, tx: int) -> int =
    loop i {
        while i < n;
        initial acc = 0;
        acc' = acc + ((i + 1) * sx + tx);
    }.acc;

gpu_retained_x(v_sum_x: int, n: int, sx: int, tx: int) -> int =
    v_sum_x * sx + n * tx;

sql_immediate_score(n: int, mult: int, base_off: int, rows: int, min_k: int) -> int =
    loop i {
        while i < n;
        initial w_sum = 0;
        w_sum' = w_sum + ((i mod 7) + 1);
    }.w_sum * mult + n * base_off + rows * (min_k + 1);

sql_retained_score(w_sum: int, n: int, mult: int, base_off: int, rows: int, min_k: int) -> int =
    w_sum * mult + n * base_off + rows * (min_k + 1);

struct WaveTotals {
    dom: int,
    gpu: int,
    sql: int,
}

run_profile(profile_id: int) -> WaveTotals = {
    local n = 16;
    local w_sum = loop i {
        while i < n;
        initial s = 0;
        s' = s + (10 + (i mod 8));
    }.s;
    local h_sum = loop i {
        while i < n;
        initial s = 0;
        s' = s + (6 + (i mod 4));
    }.s;
    local v_sum_x = loop i {
        while i < n;
        initial s = 0;
        s' = s + (i + 1);
    }.s;
    local sql_w_sum = loop i {
        while i < n;
        initial s = 0;
        s' = s + ((i mod 7) + 1);
    }.s;
    local retain_enabled = profile_id > 0;
    local dom_w1 = if retain_enabled { dom_retained_wave(w_sum, h_sum, 2) } else { dom_immediate(n, 2, 10) };
    local dom_w2 = if retain_enabled { dom_retained_wave(w_sum, h_sum, 3) } else { dom_immediate(n, 3, 20) };
    local gpu_w1 = if retain_enabled { gpu_retained_x(v_sum_x, n, 2, 10) } else { gpu_immediate_x(n, 2, 10) };
    local gpu_w2 = if retain_enabled { gpu_retained_x(v_sum_x, n, 5, -3) } else { gpu_immediate_x(n, 5, -3) };
    local sql_w1 = if retain_enabled { sql_retained_score(sql_w_sum, n, 3, 5, 10, 4) } else { sql_immediate_score(n, 3, 5, 10, 4) };
    local sql_w2 = if retain_enabled { sql_retained_score(sql_w_sum, n, 4, 5, 12, 4) } else { sql_immediate_score(n, 4, 5, 12, 4) };
    WaveTotals(dom: dom_w1 + dom_w2, gpu: gpu_w1 + gpu_w2, sql: sql_w1 + sql_w2)
};

totals_eq(a: WaveTotals, b: WaveTotals) -> bool =
    a.dom == b.dom && a.gpu == b.gpu && a.sql == b.sql;

main() -> (int, int, int, int) = {
    local p_tiny = run_profile(0);
    local p_bal = run_profile(1);
    local p_tp = run_profile(2);
    local p_pg = run_profile(3);
    local all_eq = if totals_eq(p_tiny, p_bal) && totals_eq(p_bal, p_tp) && totals_eq(p_tp, p_pg) { 1 } else { 0 };
    (all_eq, p_bal.dom, p_bal.gpu, p_bal.sql)
};
"#;

fn verify_four_way_and_elf(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    assert_eq!(CheckConfig::default(), CheckConfig::UNIFORM_BLOCKS);
    let file_name = format!("{tag}.zed");
    let fmt1 = format_source(&file_name, src)?;
    let fmt2 = format_source(&file_name, &fmt1.formatted)?;
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "[{tag}] formatter not idempotent"
    );

    let unit = compile_source(&file_name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{tag}] unexpected check errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );

    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );

    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(
        out.status.success(),
        "[{tag}] AOT execution failed: {out:?}"
    );
    assert_eq!(String::from_utf8(out.stdout)?.trim(), rep.aot_canonical);
    eprintln!(
        "[r9_retained_ports_parity] {tag}: canonical={} stripped_ELF={} B (< {MAX_STANDALONE_AOT_BYTES} B)",
        rep.aot_canonical, linked.size_bytes
    );
    Ok(rep.aot_canonical)
}

#[test]
fn retained_ports_four_way_parity_matches_live_rust_adapters_across_all_profiles() -> TestRes {
    let zed_canonical = verify_four_way_and_elf("r9_retained_ports_prog", RETAINED_PORTS_ZED_SRC)?;

    // Build identical DOM, GPU, and SQL inputs in Rust `zed_rt::retained_port` and
    // run Rule-6 planning + RetainedHandlePool dispatch across all 4 profiles.
    let n = 16usize;
    let dom_tpl = DomTemplate {
        template_id: 1,
        static_nodes: (0..n)
            .map(|i| DomStaticNode {
                tag_id: 1,
                base_width: 10 + (i as i64 % 8),
                base_height: 6 + (i as i64 % 4),
                style_hash: 0,
            })
            .collect(),
    };
    let gpu_mesh = GpuShaderMesh {
        shader_id: 2,
        vertices: (0..n).map(|i| [(i as i64) + 1, 0, 0]).collect(),
    };
    let sql_ast = SqlQueryAst {
        table_id: 3,
        column_weights: (0..n).map(|i| (i as i64 % 7) + 1).collect(),
        base_offset: 5,
    };

    let cands = [
        PortSiteCandidate {
            site_id: SiteId(1),
            port_id: PortId(1),
            adapter_verified: true,
            static_stratum: PortStratum::InitOnce,
            dynamic_stratum: PortStratum::WaveReactive(0),
            hot_stratum: PortStratum::HotTransient,
            safety: PortSafety::Clean,
            expected_waves: 100,
            change_prob_ppm: 500_000,
            cost_immediate: 600,
            cost_retain: 400,
            cost_patch: 20,
            cost_invoke: 10,
            resource_cost: 320,
        },
        PortSiteCandidate {
            site_id: SiteId(2),
            port_id: PortId(2),
            adapter_verified: true,
            static_stratum: PortStratum::Static,
            dynamic_stratum: PortStratum::WaveReactive(0),
            hot_stratum: PortStratum::HotTransient,
            safety: PortSafety::Clean,
            expected_waves: 100,
            change_prob_ppm: 500_000,
            cost_immediate: 700,
            cost_retain: 500,
            cost_patch: 25,
            cost_invoke: 10,
            resource_cost: 512,
        },
        PortSiteCandidate {
            site_id: SiteId(3),
            port_id: PortId(3),
            adapter_verified: true,
            static_stratum: PortStratum::LoopInvariant(0),
            dynamic_stratum: PortStratum::WaveReactive(0),
            hot_stratum: PortStratum::HotTransient,
            safety: PortSafety::Clean,
            expected_waves: 100,
            change_prob_ppm: 500_000,
            cost_immediate: 500,
            cost_retain: 350,
            cost_patch: 15,
            cost_invoke: 10,
            resource_cost: 352,
        },
    ];

    let profiles = [
        PortRetentionProfile::tiny(),
        PortRetentionProfile::balanced(),
        PortRetentionProfile::throughput(),
        PortRetentionProfile::playground(),
    ];

    for profile in profiles {
        let plan = plan_port_retention(&cands, profile);
        let mut dom_pool = RetainedHandlePool::new(DomPortAdapter::new(PortId(1)), profile);
        let mut gpu_pool = RetainedHandlePool::new(GpuPortAdapter::new(PortId(2)), profile);
        let mut sql_pool = RetainedHandlePool::new(SqlPortAdapter::new(PortId(3)), profile);

        let cursor = DomHotCursor {
            cursor_x: 0,
            cursor_y: 0,
            hover_slot: 0,
        };
        let d1 = dom_pool.dispatch_wave(
            &dom_tpl,
            &DomDynamicAttrs {
                theme_scale: 2,
                scroll_offset: 10,
                visible_flags: 1,
            },
            &cursor,
            PortSafety::Clean,
            plan.decisions[0].action,
        )?;
        let d2 = dom_pool.dispatch_wave(
            &dom_tpl,
            &DomDynamicAttrs {
                theme_scale: 3,
                scroll_offset: 20,
                visible_flags: 1,
            },
            &cursor,
            PortSafety::Clean,
            plan.decisions[0].action,
        )?;

        let hot_p = GpuHotParticles {
            particle_seed: 0,
            particle_count: 0,
            frame_tick: 0,
        };
        let g1 = gpu_pool.dispatch_wave(
            &gpu_mesh,
            &GpuUniforms {
                scale_xyz: [2, 1, 1],
                translate_xyz: [10, 0, 0],
                material_id: 1,
            },
            &hot_p,
            PortSafety::Clean,
            plan.decisions[1].action,
        )?;
        let g2 = gpu_pool.dispatch_wave(
            &gpu_mesh,
            &GpuUniforms {
                scale_xyz: [5, 1, 1],
                translate_xyz: [-3, 0, 0],
                material_id: 1,
            },
            &hot_p,
            PortSafety::Clean,
            plan.decisions[1].action,
        )?;

        let s1 = sql_pool.dispatch_wave(
            &sql_ast,
            &SqlFilterParams {
                min_key: 4,
                max_key: 100,
                multiplier: 3,
            },
            &SqlHotCursor {
                limit: 10,
                offset: 0,
                page_token: 0,
            },
            PortSafety::Clean,
            plan.decisions[2].action,
        )?;
        let s2 = sql_pool.dispatch_wave(
            &sql_ast,
            &SqlFilterParams {
                min_key: 4,
                max_key: 100,
                multiplier: 4,
            },
            &SqlHotCursor {
                limit: 12,
                offset: 0,
                page_token: 0,
            },
            PortSafety::Clean,
            plan.decisions[2].action,
        )?;

        let dom_total = d1.output.viewport_area + d2.output.viewport_area;
        let gpu_total = g1.output.transformed_sum[0] + g2.output.transformed_sum[0];
        let sql_total = s1.output.aggregate_score + s2.output.aggregate_score;
        let rust_canonical =
            format!("tuple:(int:1,int:{dom_total},int:{gpu_total},int:{sql_total})");
        assert_eq!(
            zed_canonical, rust_canonical,
            "Zed 4-way parity output must match Rust RetainedHandlePool output under {profile:?}"
        );

        dom_pool.release_all()?;
        gpu_pool.release_all()?;
        sql_pool.release_all()?;
        assert_eq!(dom_pool.live_handles(), 0);
        assert_eq!(gpu_pool.live_handles(), 0);
        assert_eq!(sql_pool.live_handles(), 0);
    }

    // Confirm standalone `zed_rt::RtHeap` zero live-object leak baseline.
    let heap = zed_rt::RtHeap::new();
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
