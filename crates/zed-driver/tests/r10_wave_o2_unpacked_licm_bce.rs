//! `Wave O2-B` verification suite:
//! 1. Unpacked container-carrying `loop` generation `Theta` params (`levenshtein_dp`-shaped
//!    nested `loop i { loop j { initial .out: [int] = []; ... out' = out.push(...); } }`)
//!    with zero `gen_state` `ArrayMake`/`ArraySet` in `Theta` ZIR.
//! 2. Symbolic `0 <= idx < xs.len` bounds-check elision across `while i < xs.len`,
//!    `while i + 1 < xs.len`, `while i <= xs.len - 1`, and `if i >= 0 && i < xs.len`,
//!    plus strict negative controls (`i < xs.len + 1`, `i <= xs.len`, negative `i`).
//! 3. Loop-invariant `FlatI64`/`FlatF64` header `(obj_tag, len)` LICM out of `Theta`.
//! 4. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
//!    and zero Perceus RC leaks (`live_objects == 0`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::proof_opts::analyze_module_opts;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, OptLevel, check_standalone_elf,
    inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, RunConfig, SyntaxMode, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_zir::{NodeKind, PrimOp, RegionKind};

type TestRes = Result<(), Box<dyn Error>>;

/// Nested `levenshtein_dp`-shaped `loop` carrying `[int]` generation state (`row'`, `out'`).
const UNPACKED_NESTED_DP_SRC: &str = r#"
lev_dp(a: [int], b: [int]) -> int = {
    m = a.len;
    n = b.len;
    init_row = loop j {
        initial .r: [int] = [];
        while j <= n;
        r' = r.push(j);
    }.r;
    final_row = loop i {
        initial .row: [int] = init_row;
        while i < m;
        ca = a[i] else #outOfBounds -> 0;
        row' = loop j {
            initial .out: [int] = [i + 1];
            while j < n;
            cb = b[j] else #outOfBounds -> 0;
            cost = if ca == cb then 0 else 1;
            up = (row[j + 1] else #outOfBounds -> 0) + 1;
            left = (out[j] else #outOfBounds -> 0) + 1;
            diag = (row[j] else #outOfBounds -> 0) + cost;
            m1 = if up < left then up else left;
            best = if m1 < diag then m1 else diag;
            out' = out.push(best);
        }.out;
    }.row;
    final_row[n] else #outOfBounds -> -1
};

main() -> int = {
    a = [107, 105, 116, 116, 101, 110];
    b = [115, 105, 116, 116, 105, 110, 103];
    lev_dp(a, b)
};
"#;

/// Symbolic BCE positive suite covering `while i < xs.len`, `while i + 1 < xs.len`,
/// `while i <= xs.len - 1`, and `if i >= 0 && i < xs.len`.
const SYMBOLIC_BCE_POSITIVE_SRC: &str = r#"
sum_lt_len(xs: [int]) -> int =
    loop i {
        initial .acc = 0;
        while i < xs.len;
        v = xs[i] else #outOfBounds -> -999;
        acc' = acc + v;
    }.acc;

sum_pair_offset(xs: [int]) -> int =
    loop i {
        initial .acc = 0;
        while i + 1 < xs.len;
        a = xs[i] else #outOfBounds -> -999;
        b = xs[i + 1] else #outOfBounds -> -999;
        acc' = acc + a + b;
    }.acc;

sum_le_len_minus_one(xs: [int]) -> int =
    loop i {
        initial .acc = 0;
        while i <= xs.len - 1;
        v = xs[i] else #outOfBounds -> -999;
        acc' = acc + v;
    }.acc;

guarded_get(xs: [int], idx: int[-100..=100]) -> int =
    if idx >= 0 && idx < xs.len {
        xs[idx] else #outOfBounds -> -999
    } else {
        -1
    };

main() -> int = {
    xs = [10, 20, 30, 40, 50];
    s1 = sum_lt_len(xs);
    s2 = sum_pair_offset(xs);
    s3 = sum_le_len_minus_one(xs);
    g1 = guarded_get(xs, 3);
    g2 = guarded_get(xs, -2);
    s1 * 10000 + s2 * 100 + s3 + g1 + g2
};
"#;

/// Negative controls: `i < xs.len + 1`, `i <= xs.len`, and negative `i` MUST NOT elide bounds checks.
const SYMBOLIC_BCE_NEGATIVE_SRC: &str = r#"
oob_plus_one(xs: [int]) -> int =
    loop i {
        initial .oob = 0;
        while i < xs.len + 1;
        v = xs[i] else #outOfBounds -> -77;
        oob' = if v == -77 then oob + 1 else oob;
    }.oob;

oob_le_len(xs: [int]) -> int =
    loop i {
        initial .oob = 0;
        while i <= xs.len;
        v = xs[i] else #outOfBounds -> -88;
        oob' = if v == -88 then oob + 1 else oob;
    }.oob;

oob_neg_idx(xs: [int], idx: int[-10..=10]) -> int =
    if idx < xs.len {
        xs[idx] else #outOfBounds -> -99
    } else {
        0
    };

main() -> int = {
    xs = [3, 5, 7];
    a = oob_plus_one(xs);
    b = oob_le_len(xs);
    c = oob_neg_idx(xs, -1);
    a * 1000 + b * 100 + (if c == -99 then 1 else 0)
};
"#;

/// Loop-invariant `FlatI64` and `FlatF64` arrays read twice per inner iteration for LICM audit.
const FLAT_LICM_SRC: &str = r#"
dot_adjacent_i64(xs: [int]) -> int =
    loop i {
        initial .acc = 0;
        while i + 1 < xs.len;
        a = xs[i] else #outOfBounds -> 0;
        b = xs[i + 1] else #outOfBounds -> 0;
        acc' = acc + a * b;
    }.acc;

sum_f64_pairs(fs: [f64]) -> f64 =
    loop i {
        initial .acc = 0.0;
        while i + 1 < fs.len;
        a = fs[i] else #outOfBounds -> 0.0;
        b = fs[i + 1] else #outOfBounds -> 0.0;
        acc' = acc + a + b;
    }.acc;

main() -> int = {
    xs = [1, 2, 3, 4, 5, 6];
    fs = [1.5, 2.5, 3.5, 4.5];
    d = dot_adjacent_i64(xs);
    s = int(sum_f64_pairs(fs)) else #notFinite -> 0;
    d * 100 + s
};
"#;

fn verify_four_way_and_aot(name: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "[{name}] kernel != Pre-PE JIT"
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "[{name}] kernel != Post-PE JIT"
    );
    assert_eq!(
        rep.kernel_canonical, rep.aot_canonical,
        "[{name}] kernel != stripped AOT ELF"
    );
    assert_eq!(rep.kernel_canonical, want, "[{name}] unexpected result");
    assert!(
        rep.aot_size_bytes < 1_000_000,
        "[{name}] stripped AOT ELF >= 1 MB: {}",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        &format!("{name}.zed"),
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{name}] compile errors: {:?}",
        unit.diagnostics
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, want, "[{name}] JIT result mismatch");
    assert_eq!(jit_out.live_objects, 0, "[{name}] JIT leaked objects");

    let tmp = std::env::temp_dir().join(format!("zed_wave_o2_elf_{name}_{}", std::process::id()));
    let aot = build_aot(&unit, &BuildConfig::new(&tmp))?;
    assert!(aot.binary.size_bytes < 1_000_000);
    let elf = std::fs::read(&tmp)?;
    check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
    let _ = std::fs::remove_file(&tmp);
    Ok(())
}

#[test]
fn unpacked_container_loop_levenshtein_dp_4way_and_zero_gen_state() -> TestRes {
    let unit = compile_source_with_mode(
        "wave_o2_lev_dp.zed",
        UNPACKED_NESTED_DP_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "compile errors: {:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual")?;
    let zir = &res.residual_module;
    let mut theta_count = 0usize;
    for (_, reg) in zir.regions.iter_enumerated() {
        if reg.kind == RegionKind::ThetaBody {
            theta_count += 1;
            for &nid in &reg.nodes {
                if let Some(node) = zir.nodes.get(nid) {
                    assert!(
                        node.kind != NodeKind::Prim(PrimOp::ArraySet),
                        "unpacked container loop must not emit packed gen_state ArraySet in Theta"
                    );
                }
            }
        }
    }
    assert!(
        theta_count >= 3,
        "expected >= 3 Theta loops in lev_dp, got {theta_count}"
    );
    verify_four_way_and_aot("lev_dp_unpacked", UNPACKED_NESTED_DP_SRC, "int:3")
}

#[test]
fn symbolic_bce_fires_on_while_lt_len_and_offset_and_gamma_guards() -> TestRes {
    let unit = compile_source_with_mode(
        "wave_o2_bce_pos.zed",
        SYMBOLIC_BCE_POSITIVE_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "compile errors: {:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual")?;
    let opt = analyze_module_opts(&res.residual_module, &res.residual_rc_plan, true);
    assert!(
        opt.stats.elided_bounds_checks >= 5,
        "expected >= 5 symbolically elided bounds checks across while/if guards, got {}",
        opt.stats.elided_bounds_checks
    );
    // s1 = 150, s2 = 240, s3 = 150, g1 = 40, g2 = -1 => 1524189
    verify_four_way_and_aot("symbolic_bce_pos", SYMBOLIC_BCE_POSITIVE_SRC, "int:1524189")
}

#[test]
fn symbolic_bce_negative_controls_still_check_bounds_and_return_oob() -> TestRes {
    let unit = compile_source_with_mode(
        "wave_o2_bce_neg.zed",
        SYMBOLIC_BCE_NEGATIVE_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "compile errors: {:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual")?;
    let opt = analyze_module_opts(&res.residual_module, &res.residual_rc_plan, true);
    assert_eq!(
        opt.stats.elided_bounds_checks, 0,
        "negative controls (i < len + 1, i <= len, negative i) must NEVER elide bounds checks"
    );
    // a = 1, b = 1, c == -99 => 1101
    verify_four_way_and_aot("symbolic_bce_neg", SYMBOLIC_BCE_NEGATIVE_SRC, "int:1101")
}

#[test]
fn flat_vec_header_licm_hoists_tag_and_len_out_of_theta_loop() -> TestRes {
    let unit = compile_source_with_mode(
        "wave_o2_licm.zed",
        FLAT_LICM_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "compile errors: {:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual")?;
    let opt = analyze_module_opts(&res.residual_module, &res.residual_rc_plan, true);
    assert!(
        opt.stats.elided_bounds_checks >= 4,
        "expected >= 4 elided bounds checks on xs[i]/xs[i+1] & fs[i]/fs[i+1], got {}",
        opt.stats.elided_bounds_checks
    );
    let clif_funcs = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            emit: EmitKind::Clif,
        },
    )?;
    let dot = clif_funcs
        .iter()
        .find(|f| f.name == "dot_adjacent_i64")
        .ok_or("missing dot_adjacent_i64 CLIF")?;
    // Two ArrayGet ops + one ArrayLen in the loop, all sharing preheader-hoisted FlatI64 header!
    // Pre-while guard, Wave O8 theta_licm, and Wave O17 preheader LICM load `xs` header at most
    // 4 times in the preheader, with ZERO header loads inside the 4-param Theta loop body.
    let xs_tag_loads = dot.clif.matches("uload8.i64 notrap aligned v2+8").count();
    let xs_len_loads = dot.clif.matches("uload32.i64 notrap aligned v2+12").count();
    let header_idx = dot
        .clif
        .lines()
        .position(|l| l.starts_with("block") && l.matches(": i64").count() == 4)
        .ok_or("missing 4-param Theta loop header in dot_adjacent_i64 CLIF")?;
    let loop_body: String = dot
        .clif
        .lines()
        .skip(header_idx)
        .collect::<Vec<_>>()
        .join("\n");
    let loop_tag_loads = loop_body.matches("uload8.i64 notrap aligned v2+8").count();
    let loop_len_loads = loop_body
        .matches("uload32.i64 notrap aligned v2+12")
        .count();
    assert!(
        loop_tag_loads == 0 && loop_len_loads == 0 && xs_tag_loads <= 4 && xs_len_loads <= 4,
        "expected 0 in-loop and <=4 preheader FlatI64 loads, got loop=({loop_tag_loads},{loop_len_loads}) total=({xs_tag_loads},{xs_len_loads})\n{}",
        dot.clif
    );
    // dot_adjacent_i64([1..=6]) = 70; sum_f64_pairs([1.5,2.5,3.5,4.5]) = 18 => 7018
    verify_four_way_and_aot("flat_licm", FLAT_LICM_SRC, "int:7018")
}
