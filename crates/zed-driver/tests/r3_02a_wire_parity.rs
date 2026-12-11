//! End-to-end 4-way differential parity & stripped AOT ELF audit for `R3-02a`
//! (`keypaths`, `remap-check`, `group-check`, `remap-zir`):
//!
//! 1. Runtime keypath provenance & opaque `Origin` queries (`::keypath`,
//!    `::origin.show`, `::origin.keypath`, failure forensics, `::keypaths`,
//!    `keypaths(m)`, `::names`, `keypath_shard`, `ZirModule::keypaths`, and
//!    static `E_ORIGIN_OPAQUE` rejection).
//! 2. Surface calculus-register `as`/`into` remapping across repack, transpose,
//!    widen, tupled input/output keys, labeled levels + `§6.3` `::names`
//!    propagation, `><` monoid reductions (`+`, `*`, `++`, `&&`, `||`),
//!    value-keyed `#collision` bubbling, compile-time `E_REMAP_COLLISION`
//!    rejection, empty-level preservation, array sources, and outer captures.
//! 3. Exact 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//!    AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATHs,
//!    `live_objects() == 0`) in BOTH `Legacy` and `DotAssign` syntax modes
//!    plus real `zedc build` / `zedc run` execution.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::E_REMAP_COLLISION;
use zed_check::keypath_check::E_ORIGIN_OPAQUE;
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::pipeline::compile_source_with_mode;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, compile_source,
    format_word_canonical, inspect_elf64, verify_differential,
};
use zed_intern::Interner;
use zed_kernel::{KeyPath, KeyStep, Value};
use zed_num::Int;
use zed_rt::RtContext;
use zed_zir::build_zir_lineage;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(prefix: &str) -> Result<PathBuf, Box<dyn Error>> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("zed_r3_02a_{prefix}_{}_{seq}", std::process::id()));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn audit_stripped_elf(bin: &Path) -> Result<u64, Box<dyn Error>> {
    let bytes = fs::read(bin)?;
    let size = u64::try_from(bytes.len())?;
    assert!(
        size < MAX_STANDALONE_AOT_BYTES,
        "stripped ELF `{}` is {size} B (>= 1 MB)",
        bin.display()
    );
    let info = inspect_elf64(&bytes)?;
    assert_eq!(info.debug_bytes, 0, "stripped ELF leaked debug bytes");
    let rpaths = extract_elf_rpaths(&bytes)?;
    assert!(rpaths.is_empty(), "stripped ELF leaked RPATHs: {rpaths:?}");
    let syms = extract_elf_symbol_records(&bytes)?;
    for sym in &syms {
        for forbidden in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.name.contains(forbidden),
                "stripped ELF leaked forbidden compiler symbol `{}` (matched `{forbidden}`)",
                sym.name
            );
        }
    }
    Ok(size)
}

fn assert_4way_legacy(tag: &str, src: &str, want_canon: &str) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "{tag}");
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical, "{tag}");
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "{tag}");
    assert_eq!(
        rep.aot_canonical, want_canon,
        "canonical mismatch on `{tag}`"
    );
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT binary `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    Ok(rep.aot_size_bytes)
}

fn assert_4way_dot_assign(tag: &str, src: &str, want_canon: &str) -> Result<u64, Box<dyn Error>> {
    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "dot-assign compile error for `{tag}`:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit
        .staged
        .elaborated
        .as_ref()
        .ok_or("missing elaborated ZIR")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit_cfg = JitConfig {
        atoms: unit.atoms,
        ..JitConfig::default()
    };

    let mut rt_pre = RtContext::default();
    let jit_pre = JitModule::compile(&elab.module, &elab.rc_plan, jit_cfg)?;
    let w_pre = jit_pre.call_entry_owned(&mut rt_pre)?;
    let s_pre = format_word_canonical(&rt_pre, w_pre.as_ref(&rt_pre.heap)?);
    rt_pre.heap.release(w_pre)?;
    assert_eq!(rt_pre.heap.live_objects(), 0);

    let mut rt_post = RtContext::default();
    let jit_post = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jit_cfg)?;
    let w_post = jit_post.call_entry_owned(&mut rt_post)?;
    let s_post = format_word_canonical(&rt_post, w_post.as_ref(&rt_post.heap)?);
    rt_post.heap.release(w_post)?;
    assert_eq!(rt_post.heap.live_objects(), 0);

    let tmp = temp_dir(tag)?;
    let exe_path = tmp.join(tag);
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        output_mode: AotOutputMode::PrintResult,
        atoms: unit.atoms,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        Some(&unit.sources),
        Some(&unit.interner),
        &aot_cfg,
    )?;
    link_executable(&obj, &LinkConfig::new(&exe_path))?;
    let elf_size = audit_stripped_elf(&exe_path)?;
    let out = Command::new(&exe_path).output()?;
    let _ = fs::remove_dir_all(&tmp);
    assert!(
        out.status.success(),
        "AOT binary `{tag}` failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let s_aot = String::from_utf8(out.stdout)?.trim().to_owned();

    assert_eq!(s_pre, s_post, "Pre-PE vs Post-PE mismatch on `{tag}`");
    assert_eq!(s_post, s_aot, "Post-PE vs AOT mismatch on `{tag}`");
    assert_eq!(s_aot, want_canon, "canonical mismatch on `{tag}`");
    Ok(elf_size)
}

fn find_zedc_bin() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("CARGO_BIN_EXE_zedc") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    let exe = std::env::current_exe().ok()?;
    let cand = exe.parent()?.parent()?.join("zedc");
    cand.is_file().then_some(cand)
}

#[test]
fn r3_02a_keypaths_and_origin_4way_parity_and_lineage() -> TestRes {
    let interner = Interner::new();
    let expected_shard_prefix1 = KeyPath::from_steps(vec![
        KeyStep::Key(Value::Int(Int::from(1))),
        KeyStep::Key(Value::Str("a".to_owned())),
    ])
    .shard_for_prefix(1, 16, &interner);
    let expected_shard_prefix2 = KeyPath::from_steps(vec![
        KeyStep::Key(Value::Int(Int::from(1))),
        KeyStep::Key(Value::Str("a".to_owned())),
    ])
    .shard_for_prefix(2, 16, &interner);
    let expected_shard_scalar = KeyPath::from_steps(vec![KeyStep::Key(Value::Int(Int::from(42)))])
        .shard_for_prefix(1, 8, &interner);

    let src = r#"
struct Cell { x: int }

main() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, [Utf8String], [Utf8String], [Utf8String], [Utf8String], int, int, int, int, int) = {
    local m = Map((1, Map((10, Cell(x: 7)))), (2, Map()));
    local flat = Map((2, 20), (1, 10));
    local arr = [100, 200];
    local s = Set(3, 1);
    local kp_scalar = arr::keypath;
    local kp_idx = flat[2]::keypath;
    local kp_nested = m[1][10].x::keypath;
    local ori_ok = arr[1]::origin;
    local ori_fail = flat[999]::origin;
    local kps_nested = m::keypaths;
    local kps_fn = keypaths(s);
    local kps_arr = arr::keypaths;
    local kps_rng = (1..=3)::keypaths;
    local open_err = (0..)::keypaths else #invalid -> [];
    local sh1 = keypath_shard((1, "a"), 1, 16);
    local sh2 = keypath_shard((1, "a"), 2, 16);
    local sh3 = keypath_shard(42, 1, 8);
    local sh0 = keypath_shard((1, 2), 1, 0);
    (
        kp_scalar,
        kp_idx,
        kp_nested,
        ori_ok.keypath,
        ori_fail.keypath,
        kps_nested,
        kps_fn,
        kps_arr,
        kps_rng,
        len(open_err),
        sh1,
        sh2,
        sh3,
        sh0
    )
};
"#;
    let want = format!(
        r#"tuple:(str:"[]",str:"[2]",str:"[1, 10, .x]",str:"[1]",str:"[999]",array:[str:"[1, 10]",str:"[2]"],array:[str:"[1]",str:"[3]"],array:[str:"[0]",str:"[1]"],array:[str:"[1]",str:"[2]",str:"[3]"],int:0,int:{expected_shard_prefix1},int:{expected_shard_prefix2},int:{expected_shard_scalar},int:0)"#
    );
    let elf_sz = assert_4way_legacy("r3_02a_keypaths", src, &want)?;
    eprintln!("[r3_02a_wire_parity] keypaths stripped ELF = {elf_sz} B");

    // Verify `::origin.show` classifies normal vs failure values dynamically AND populates ZirModule::keypaths!
    let src_show = r#"
main() -> (bool, bool, bool) = {
    local flat = Map((1, 10));
    local ok_s = flat[1]::origin.show;
    local fail_s = flat[99]::origin.show;
    local lit_s = (42)::origin.show;
    (
        ok_s != fail_s,
        ok_s != lit_s,
        fail_s != lit_s
    )
};
"#;
    assert_4way_legacy(
        "r3_02a_origin_show",
        src_show,
        "tuple:(bool:true,bool:true,bool:true)",
    )?;

    let unit = compile_source("kp_lineage.zed", src_show, CompileConfig::default())?;
    assert!(!unit.has_errors());
    let pre = &unit
        .staged
        .elaborated
        .as_ref()
        .ok_or("missing elaborated ZIR")?
        .module;
    assert!(
        !pre.keypaths.is_empty(),
        "expected ZirModule::keypaths populated for ::origin"
    );
    let lineage = build_zir_lineage(pre, &unit.interner)?;
    assert!(!lineage.is_empty(), "expected non-empty ZIR lineage table");
    Ok(())
}

#[test]
fn r3_02a_origin_opaque_and_invalid_keypaths_static_rejections() -> TestRes {
    let bad_origin_cases = [
        ("eq", "f(x: int) -> bool = x::origin == x::origin;\n"),
        ("ne", "f(x: int) -> bool = x::origin != x::origin;\n"),
        ("lt", "f(x: int) -> bool = x::origin < x::origin;\n"),
        ("match", "f(x: int) -> int = match x::origin { _ -> 0 };\n"),
        ("brand", "f(x: int) = x::origin.__zed_origin;\n"),
    ];
    for (tag, src) in bad_origin_cases {
        let unit = compile_source(&format!("bad_ori_{tag}.zed"), src, CompileConfig::default())?;
        assert!(
            unit.has_errors(),
            "expected E_ORIGIN_OPAQUE for `{tag}`:\n{src}"
        );
        let rendered = unit.render_diagnostics(DiagFormat::Plain);
        assert!(
            rendered.contains(E_ORIGIN_OPAQUE),
            "missing `{E_ORIGIN_OPAQUE}` for `{tag}`:\n{rendered}"
        );
    }

    let bad_kps = compile_source(
        "bad_kps.zed",
        "f(x: int) = x::keypaths;\n",
        CompileConfig::default(),
    )?;
    assert!(bad_kps.has_errors(), "expected type error for 42::keypaths");
    Ok(())
}

#[test]
fn r3_02a_as_into_repack_transpose_widen_tuples_empty_levels_4way_parity() -> TestRes {
    // 1-level repack + outer capture + array source + parenthesized form:
    let src_repack = r#"
main() -> (Map(int, int), Map(int, int), Map(int, int)) = {
    local bias = 10;
    local m = Map((1, 5), (2, 8));
    local r1 = m as k -> v into (k + 10) -> (v * 2 + bias);
    local r2 = [100, 200] as i -> v into (i + 1) -> (v + 1);
    local r3 = m as (k -> v) into ((k + 1) -> (v + 1));
    (r1, r2, r3)
};
"#;
    assert_4way_legacy(
        "r3_02a_repack",
        src_repack,
        "tuple:(map:{int:11=>int:20,int:12=>int:26},map:{int:1=>int:101,int:2=>int:201},map:{int:2=>int:6,int:3=>int:9})",
    )?;

    // 2-level transpose + empty-level preservation on affine repack + empty-level drop on transpose:
    let src_nested = r#"
main() -> (Map(int, Map(int, int)), Map(int, Map(int, int)), Map(int, Map(int, int))) = {
    local m = Map((1, Map((10, 5), (20, 7))), (2, Map()));
    local transposed = m as k1 -> k2 -> v into k2 -> k1 -> v;
    local shifted = m as k1 -> k2 -> v into (k1 + 1) -> (k2 + 1) -> (v * 10);
    local flat = Map((1, 10), (2, 20), (3, 30));
    local widened = flat as k -> v into (k mod 2) -> k -> v;
    (transposed, shifted, widened)
};
"#;
    let elf_sz = assert_4way_legacy(
        "r3_02a_nested",
        src_nested,
        "tuple:(map:{int:10=>map:{int:1=>int:5},int:20=>map:{int:1=>int:7}},map:{int:2=>map:{int:11=>int:50,int:21=>int:70},int:3=>map:{}},map:{int:0=>map:{int:2=>int:20},int:1=>map:{int:1=>int:10,int:3=>int:30}})",
    )?;
    eprintln!("[r3_02a_wire_parity] nested as/into stripped ELF = {elf_sz} B");

    // Tupled input keys -> tupled output keys AND tupled input -> nested 2-level map:
    let src_tuples = r#"
main() -> (Map((int, int), int), Map(int, Map(int, int))) = {
    local m = Map(((1, 2), 10), ((3, 4), 20));
    local swapped = m as (a, b) -> v into (b, a) -> v;
    local nested = m as (a, b) -> v into a -> b -> (v + 1);
    (swapped, nested)
};
"#;
    assert_4way_legacy(
        "r3_02a_tuples",
        src_tuples,
        "tuple:(map:{tuple:(int:2,int:1)=>int:10,tuple:(int:4,int:3)=>int:20},map:{int:1=>map:{int:2=>int:11},int:3=>map:{int:4=>int:21}})",
    )?;

    // Regression: shifted transpose dropping empty inner level AND 3-level nested
    // affine shift preserving empty inner levels at both depth 2 and depth 3:
    let src_empty_depth3 = r#"
main() -> (Map(int, Map(int, int)), Map(int, Map(int, Map(int, int)))) = {
    local m2 = Map((1, Map((10, 5))), (2, Map()));
    local tr_shift = m2 as k1 -> k2 -> v into (k2 + 1) -> (k1 + 1) -> v;
    local m3 = Map((1, Map((10, Map((100, 5))), (20, Map()))), (2, Map()));
    local sh3 = m3 as k1 -> k2 -> k3 -> v into (k1 + 1) -> (k2 + 1) -> (k3 + 1) -> v;
    (tr_shift, sh3)
};
"#;
    assert_4way_legacy(
        "r3_02a_empty_depth3",
        src_empty_depth3,
        "tuple:(map:{int:11=>map:{int:2=>int:5}},map:{int:2=>map:{int:11=>map:{int:101=>int:5},int:21=>map:{}},int:3=>map:{}})",
    )?;
    Ok(())
}

#[test]
fn r3_02a_as_into_reductions_names_and_collision_bubbling_4way_parity() -> TestRes {
    // Monoid reductions (+, *, ++, &&, ||), colliding-key group reduction, empty-level identity:
    let src_reduce = r#"
main() -> (Map(int, int), Map(int, int), Map(int, int), Map(int, Utf8String), Map(int, bool), Map(int, bool)) = {
    local m2 = Map((1, Map((10, 5), (20, 7))), (2, Map()));
    local sum_m = m2 as k1 -> k2 -> v into k1 -> v >< +;
    local prod_m = m2 as k1 -> k2 -> v into k1 -> v >< (*);
    local shift = 2;
    local flat = Map((1, 10), (2, 20), (3, 30), (4, 40));
    local parity_sum = flat as k -> v into ((k + shift) mod 2) -> v >< (+);
    local ms = Map((1, Map((1, "a"), (2, "b"))), (2, Map()));
    local cat_m = ms as k1 -> k2 -> v into k1 -> v >< ++;
    local mb = Map((1, Map((1, true), (2, false))), (2, Map()));
    local and_m = mb as k1 -> k2 -> v into k1 -> v >< &&;
    local or_m = mb as k1 -> k2 -> v into k1 -> v >< ||;
    (sum_m, prod_m, parity_sum, cat_m, and_m, or_m)
};
"#;
    assert_4way_legacy(
        "r3_02a_reduce",
        src_reduce,
        r#"tuple:(map:{int:1=>int:12,int:2=>int:0},map:{int:1=>int:35,int:2=>int:1},map:{int:0=>int:60,int:1=>int:40},map:{int:1=>str:"ab",int:2=>str:""},map:{int:1=>bool:false,int:2=>bool:true},map:{int:1=>bool:true,int:2=>bool:false})"#,
    )?;

    // Value-keyed inversion (#collision bubbling + catch) and §6.3 `::names` propagation:
    let src_coll_names = r#"
main() -> (Map(int, int), Map(int, int), (Utf8String, Utf8String, Utf8String), (Utf8String, Utf8String)) = {
    local bij = Map((1, 10), (2, 20));
    local dup = Map((1, 10), (2, 10));
    local inv_ok = bij as k -> v into v -> k else #collision -> Map((0, -1));
    local inv_bad = dup as k -> v into v -> k else #collision -> Map((0, -1));
    local m2 = Map((1, Map((10, 5))));
    local labeled = m2 as k1 -> k2 -> v into outer: k2 -> inner: k1 -> total: v;
    local direct_names = (bij as k -> v into id: k -> score: v)::names;
    (inv_ok, inv_bad, labeled::names, direct_names)
};
"#;
    assert_4way_legacy(
        "r3_02a_coll_names",
        src_coll_names,
        r#"tuple:(map:{int:10=>int:1,int:20=>int:2},map:{int:0=>int:-1},tuple:(str:"outer",str:"inner",str:"total"),tuple:(str:"id",str:"score"))"#,
    )?;

    // Regression: chained alias propagation, `else`-guarded labeled remap, and
    // unnamed collection `::names` (`design/04-01 §6.3` `"_"` sentinel):
    let src_names_chain = r#"
main() -> ((Utf8String, Utf8String, Utf8String), (Utf8String, Utf8String), (Utf8String, Utf8String)) = {
    local m2 = Map((1, Map((10, 5))));
    local labeled = m2 as k1 -> k2 -> v into outer: k2 -> inner: k1 -> total: v;
    local aliased = labeled;
    local bij = Map((1, 10), (2, 20));
    local guarded = bij as k -> v into k_out: v -> v_out: k else #collision -> Map((0, -1));
    (aliased::names, guarded::names, bij::names)
};
"#;
    assert_4way_legacy(
        "r3_02a_names_chain",
        src_names_chain,
        r#"tuple:(tuple:(str:"outer",str:"inner",str:"total"),tuple:(str:"k_out",str:"v_out"),tuple:(str:"_",str:"_"))"#,
    )?;

    // Compile-time rejection of statically colliding remaps without reducer:
    for (tag, src) in [
        (
            "mod_no_red",
            "f(m: Map(int, int)) -> Map(int, int) = m as k -> v into (k mod 2) -> v;\n",
        ),
        (
            "trunc_no_red",
            "f(m: Map(int, Map(int, int))) -> Map(int, int) = m as k1 -> k2 -> v into k1 -> v;\n",
        ),
    ] {
        let unit = compile_source(&format!("bad_{tag}.zed"), src, CompileConfig::default())?;
        assert!(
            unit.has_errors(),
            "expected static E_REMAP_COLLISION for `{tag}`"
        );
        let rendered = unit.render_diagnostics(DiagFormat::Plain);
        assert!(
            rendered.contains(E_REMAP_COLLISION),
            "missing `{E_REMAP_COLLISION}` for `{tag}`:\n{rendered}"
        );
    }
    Ok(())
}

#[test]
fn r3_02a_dot_assign_mode_and_zedc_cli_build_run_parity() -> TestRes {
    let dot_src = r#"
main() -> (Map(int, int), Utf8String, (Utf8String, Utf8String)) {
    m = Map((1, 10), (2, 20), (3, 30));
    grouped = m as k -> v into (k mod 2) -> v >< +;
    kp = m[2]::keypath;
    labeled = m as k -> v into id: k -> val: v;
    (grouped, kp, labeled::names)
}
"#;
    let dot_elf_sz = assert_4way_dot_assign(
        "r3_02a_dot_assign",
        dot_src,
        r#"tuple:(map:{int:0=>int:20,int:1=>int:40},str:"[2]",tuple:(str:"id",str:"val"))"#,
    )?;
    eprintln!("[r3_02a_wire_parity] dot-assign stripped ELF = {dot_elf_sz} B");

    // End-to-end `zedc run` and `zedc build` in BOTH Legacy and `--dot-assign` modes:
    if let Some(zedc) = find_zedc_bin() {
        let tmp = temp_dir("zedc_cli")?;
        let leg_file = tmp.join("leg.zed");
        let dot_file = tmp.join("dot.zed");
        let leg_src = r#"
main() -> int = {
    local m = Map((1, 10), (2, 20), (3, 30));
    local g = m as k -> v into (k mod 2) -> v >< +;
    local s = keypath_shard((1, "a"), 1, 16);
    (g[1] else #notFound -> 0) + (if s >= 0 && s < 16 { 1 } else { 0 })
};
"#;
        fs::write(&leg_file, leg_src)?;
        fs::write(&dot_file, dot_src)?;

        let run_leg = Command::new(&zedc).args(["run"]).arg(&leg_file).output()?;
        assert!(
            run_leg.status.success(),
            "zedc run (legacy) failed: {}",
            String::from_utf8_lossy(&run_leg.stderr)
        );
        assert_eq!(String::from_utf8(run_leg.stdout)?.trim(), "41");

        let leg_out = tmp.join("leg_bin");
        let bld_leg = Command::new(&zedc)
            .args(["build", "--strip", "-o"])
            .arg(&leg_out)
            .arg(&leg_file)
            .output()?;
        assert!(
            bld_leg.status.success(),
            "zedc build (legacy) failed: {}",
            String::from_utf8_lossy(&bld_leg.stderr)
        );
        let cli_leg_sz = audit_stripped_elf(&leg_out)?;
        let exe_leg = Command::new(&leg_out).output()?;
        assert!(exe_leg.status.success());
        assert_eq!(String::from_utf8(exe_leg.stdout)?.trim(), "int:41");

        let run_dot = Command::new(&zedc)
            .args(["run", "--dot-assign"])
            .arg(&dot_file)
            .output()?;
        assert!(
            run_dot.status.success(),
            "zedc run (--dot-assign) failed: {}",
            String::from_utf8_lossy(&run_dot.stderr)
        );
        assert_eq!(
            String::from_utf8(run_dot.stdout)?.trim(),
            "(Map((0, 20), (1, 40)), \"[2]\", (\"id\", \"val\"))"
        );

        let dot_out = tmp.join("dot_bin");
        let bld_dot = Command::new(&zedc)
            .args(["build", "--strip", "--dot-assign", "-o"])
            .arg(&dot_out)
            .arg(&dot_file)
            .output()?;
        assert!(
            bld_dot.status.success(),
            "zedc build (--dot-assign) failed: {}",
            String::from_utf8_lossy(&bld_dot.stderr)
        );
        let cli_dot_sz = audit_stripped_elf(&dot_out)?;
        let exe_dot = Command::new(&dot_out).output()?;
        assert!(exe_dot.status.success());
        assert_eq!(
            String::from_utf8(exe_dot.stdout)?.trim(),
            r#"tuple:(map:{int:0=>int:20,int:1=>int:40},str:"[2]",tuple:(str:"id",str:"val"))"#
        );
        eprintln!(
            "[r3_02a_wire_parity] zedc CLI ELFs: legacy={cli_leg_sz} B, dot-assign={cli_dot_sz} B"
        );
        let _ = fs::remove_dir_all(&tmp);
    }
    Ok(())
}
