//! End-to-end `R9-04b/match-switch-lut-rust` verification suite:
//! 1. Luke's exact 98-arm `diag_ascii_byte` (`9..=126` + `_ -> "?"`) verified across
//!    all 256 bytes `0..=255` + negative/extreme ints in 4-way differential parity
//!    (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0`
//!    compiler symbols, `live_objects() == 0`) plus CLIF block/instruction win proof;
//! 2. Dense scalar `.rodata` LUTs (`int`, `bool`, `#atom`, `f64`, mixed `int | #atom | bool`);
//! 3. Range-pattern switches (`48..=57`, `65..=90`, `97..=122`, half-open `0..<10`,
//!    `Or`-mixed ranges + literals, duplicate/shadowed first-arm-wins);
//! 4. Hybrid fallback: non-constant-arm dense `br_table` jump tables + sparse 256-arm
//!    `O(log K)` balanced binary search (`k = i * 100_000`) + dense sub-cluster;
//! 5. `@cryptosafe` LUT/br_table bypass guard & Perceus RC uniformity (`live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_codegen::{AtomTable, FuelLimits, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, verify_differential,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder,
    ModuleRcPlan, ParamSpec, PrimOp, RcOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;
const LUT_LOAD: &str = "load.i64 notrap aligned readonly";

fn dump_source_clif(src: &str) -> Result<String, Box<dyn Error>> {
    let compiled = compile_source("r9_match_lut.zed", src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "compile errors: {}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let residual = compiled.residual().ok_or("missing residual ZIR")?;
    Ok(dump_module_clif(
        &residual.residual_module,
        &residual.residual_rc_plan,
        compiled.atoms,
        OptLevel::Speed,
        true,
    )?)
}

fn build_diag_ascii_byte_fn(non_const_baseline: bool) -> String {
    let mut s = String::from(if non_const_baseline {
        "diag_ascii_byte(b: int, tag: Utf8String) -> Utf8String = match b {\n"
    } else {
        "diag_ascii_byte(b: int) -> Utf8String = match b {\n"
    });
    let arms: &[(i64, &str)] = &[(9, "\\t"), (10, "\\n"), (13, "\\r")];
    for &(k, lit) in arms {
        if non_const_baseline && k == 9 {
            let _ = writeln!(s, "    {k} -> \"{lit}\" ++ tag,");
        } else {
            let _ = writeln!(s, "    {k} -> \"{lit}\",");
        }
    }
    for b in 32_u8..=126 {
        let escaped = match b {
            b'"' => "\\\"".to_owned(),
            b'\\' => "\\\\".to_owned(),
            c => (c as char).to_string(),
        };
        let _ = writeln!(s, "    {b} -> \"{escaped}\",");
    }
    s.push_str("    _ -> \"?\",\n};\n");
    s
}

#[test]
fn diag_ascii_byte_98_arms_lowers_to_single_rodata_lut_and_passes_4way_all_256_bytes() -> TestRes {
    let mut src = build_diag_ascii_byte_fn(false);
    src.push_str(
        r#"
main() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, int) = {
    local all_256 = loop t {
        while t < 256;
        initial acc = "";
        acc' = acc ++ diag_ascii_byte(t);
    }.acc;
    (
        diag_ascii_byte(-1),
        diag_ascii_byte(-1000),
        diag_ascii_byte(1000),
        diag_ascii_byte(9223372036854775807),
        all_256,
        all_256.len,
    )
};
"#,
    );
    let clif = dump_source_clif(&src)?;
    let fn0 = clif
        .split("; zed_fn_")
        .nth(1)
        .ok_or("missing diag_ascii_byte CLIF")?;
    assert!(
        fn0.contains(LUT_LOAD),
        "expected .rodata LUT load in diag_ascii_byte:\n{fn0}"
    );
    assert!(
        !fn0.contains("br_table"),
        "expected 0 br_table in diag_ascii_byte:\n{fn0}"
    );
    let lut_blocks = fn0.matches("\nblock").count();
    assert!(
        lut_blocks <= 6,
        "expected <= 6 blocks for 98-arm LUT, got {lut_blocks}:\n{fn0}"
    );

    // Compare against non-constant 98-arm baseline to verify dramatic CLIF block/size win.
    let mut base_src = build_diag_ascii_byte_fn(true);
    base_src.push_str("main() -> Utf8String = diag_ascii_byte(65, \"!\");\n");
    let base_clif = dump_source_clif(&base_src)?;
    let base_fn0 = base_clif
        .split("; zed_fn_")
        .nth(1)
        .ok_or("missing baseline CLIF")?;
    assert!(base_fn0.contains("br_table"));
    let base_blocks = base_fn0.matches("\nblock").count();
    assert!(
        base_blocks >= 95 && lut_blocks * 15 <= base_blocks,
        "expected >= 15x block reduction: lut={lut_blocks} vs base={base_blocks}"
    );

    let rep = verify_differential("r9_diag_ascii_byte_98", &src, &OracleConfig::default())?;
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_canonical.contains("int:256"));
    Ok(())
}

#[test]
fn dense_scalar_luts_int_bool_atom_f64_and_mixed_union_pass_4way_parity() -> TestRes {
    let src = r#"
type Kind = #k0 | #k1 | #k2 | #k3 | #k4;

lut_int(x: int) -> int = match x {
    -2 -> 20, -1 -> 10, 0 -> 100, 1 -> 200, 2 -> 300, 3 -> 400, _ -> -7,
};
lut_bool(x: int) -> bool = match x {
    0 -> true, 1 -> false, 2 -> true, 3 -> false, _ -> false,
};
lut_atom(x: int) -> Kind = match x {
    0 -> #k0, 1 -> #k1, 2 -> #k2, 3 -> #k3, _ -> #k4,
};
lut_f64(x: int) -> f64 = match x {
    0 -> -0.0, 1 -> 1.5, 2 -> -2.25, 3 -> 4.5, _ -> 0.0,
};
lut_mixed(x: int) -> int | bool | #none = match x {
    0 -> 42, 1 -> true, 2 -> false, 3 -> 99, _ -> #none,
};

main() -> (int, bool, Kind, f64, f64, int | bool | #none, int | bool | #none) = (
    lut_int(-2) + lut_int(0) + lut_int(3) + lut_int(99),
    lut_bool(0) && !lut_bool(1) && lut_bool(2) && !lut_bool(8),
    lut_atom(2),
    lut_f64(0),
    lut_f64(2),
    lut_mixed(1),
    lut_mixed(50),
);
"#;
    let clif = dump_source_clif(src)?;
    assert!(
        clif.matches(LUT_LOAD).count() >= 5,
        "expected >= 5 scalar LUT loads:\n{clif}"
    );
    assert!(
        !clif.contains("br_table"),
        "expected 0 br_table for all-constant scalar LUTs:\n{clif}"
    );
    let rep = verify_differential("r9_scalar_luts", src, &OracleConfig::default())?;
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_canonical.contains("f64:0x8000000000000000"));
    Ok(())
}

#[test]
fn range_patterns_or_mixed_and_shadowed_keys_compile_to_rodata_lut() -> TestRes {
    let src = r#"
type CharClass = #ctrl | #digit | #upper | #lower | #hexOrUnder | #other;

classify_ascii(b: int) -> CharClass = match b {
    (0..<10) -> #ctrl,
    (48..=57) -> #digit,
    (65..=90) -> #upper,
    (97..=122) -> #lower,
    _ -> #other,
};

classify_overlap(b: int) -> int = match b {
    (0..=5) -> 10,
    ((3..=8) | 10) -> 20,
    (9 | (11..=14)) -> 30,
    _ -> -1,
};

main() -> (CharClass, CharClass, CharClass, CharClass, CharClass, int) = (
    classify_ascii(0),
    classify_ascii(48),
    classify_ascii(65),
    classify_ascii(122),
    classify_ascii(123),
    classify_overlap(0) + classify_overlap(4) + classify_overlap(6)
        + classify_overlap(9) + classify_overlap(10) + classify_overlap(14) + classify_overlap(99),
);
"#;
    let clif = dump_source_clif(src)?;
    assert!(
        clif.matches(LUT_LOAD).count() >= 2,
        "expected range switches to emit LUT loads:\n{clif}"
    );
    assert!(
        !clif.contains("br_table"),
        "expected 0 br_table on constant range LUTs:\n{clif}"
    );
    let rep = verify_differential("r9_range_lut", src, &OracleConfig::default())?;
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    // 10 + 10 (shadowed 4 -> first arm!) + 20 + 30 + 20 + 30 + (-1) = 119
    assert!(rep.aot_canonical.contains("int:119"));
    Ok(())
}

#[test]
fn sparse_256_arm_binary_search_and_non_constant_br_table_pass_4way_parity() -> TestRes {
    let mut src = String::from("sparse_256(k: int) -> int = match k {\n");
    for i in 0..256_i64 {
        let _ = writeln!(src, "    {} -> {},", i * 100_000, i * 3 + 1);
    }
    src.push_str("    _ -> -1,\n};\n\ndense_br(k: int, y: int) -> int = match k {\n");
    for i in 0..16_i64 {
        let _ = writeln!(src, "    {i} -> y + {},", i * 5);
    }
    src.push_str(
        r#"    _ -> y - 1,
};

main() -> (int, int, int, int, int) = (
    sparse_256(0),
    sparse_256(12_800_000),
    sparse_256(25_500_000),
    sparse_256(999),
    dense_br(15, 100) + dense_br(99, 100),
);
"#,
    );
    let clif = dump_source_clif(&src)?;
    let parts: Vec<&str> = clif.split("; zed_fn_").collect();
    assert!(parts.len() >= 3);
    assert!(!parts[1].contains("br_table") && !parts[1].contains(LUT_LOAD));
    assert!(
        parts[1].contains("icmp.i64 slt"),
        "expected balanced binary search:\n{}",
        parts[1]
    );
    assert!(parts[2].contains("br_table") && !parts[2].contains(LUT_LOAD));

    let rep = verify_differential("r9_sparse_256_and_br_table", &src, &OracleConfig::default())?;
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    Ok(())
}

#[test]
fn cryptosafe_refuses_lut_and_uniform_vs_nonuniform_rc_preserve_zero_leaks() -> TestRes {
    let src = r#"
@cryptosafe
cs_match(sec: bool with taint(#secret), k: int) -> Utf8String = {
    local ok = sec &&& sec;
    if ok {
        match k {
            0 -> "z0",
            1 -> "z1",
            2 -> "z2",
            3 -> "z3",
            _ -> "zd",
        }
    } else {
        "zd"
    }
};

uniform_rc_lut(k: int, unused_s: Utf8String) -> Utf8String = match k {
    0 -> "u0",
    1 -> "u1",
    2 -> "u2",
    3 -> "u3",
    _ -> "ud",
};

nonuniform_rc_br(k: int, s: Utf8String) -> Utf8String = match k {
    0 -> s ++ "!",
    1 -> "n1",
    2 -> "n2",
    3 -> "n3",
    _ -> "nd",
};

main() -> (Utf8String, Utf8String, Utf8String, Utf8String) = (
    cs_match(true, 2),
    uniform_rc_lut(1, "drop-me"),
    nonuniform_rc_br(0, "keep"),
    nonuniform_rc_br(3, "drop"),
);
"#;
    let clif = dump_source_clif(src)?;
    let parts: Vec<&str> = clif.split("; zed_fn_").collect();
    assert!(
        parts.len() >= 4,
        "expected 3 helper functions + main:\n{clif}"
    );
    assert!(
        !parts[1].contains(LUT_LOAD) && !parts[1].contains("br_table"),
        "cryptosafe must not emit LUT/br_table:\n{}",
        parts[1]
    );
    assert!(
        parts[2].contains(LUT_LOAD) && !parts[2].contains("br_table"),
        "uniform outer RC must emit LUT:\n{}",
        parts[2]
    );
    assert!(
        parts[3].contains("br_table") && !parts[3].contains(LUT_LOAD),
        "non-uniform RC must fall back to br_table:\n{}",
        parts[3]
    );

    let rep = verify_differential("r9_cryptosafe_and_rc_lut", src, &OracleConfig::default())?;
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    Ok(())
}

fn build_fuel_lut_rc_zir() -> Result<(ZirModule, ModuleRcPlan, FuncId), Box<dyn std::error::Error>>
{
    let (mut interner, mut mb) = (Interner::new(), ModuleBuilder::new());
    let sp = Span::synthetic();
    let sf = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(-100), Int::from(100)),
    ));
    let bf = EdgeFact::typed(ZirType::Bool);
    let byf = EdgeFact::typed(ZirType::Bytes);
    let (fid, root, ps) = mb.begin_function(
        interner.intern("fuel_lut"),
        &[ParamSpec::new(sf.clone()), ParamSpec::new(sf.clone())],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (_, owned_b) = mb.emit_const(root, ConstVal::Bytes(vec![1, 2, 3, 4]), byf, sp)?;
    let (mut cur, mut pend, mut leaves) = (root, Vec::new(), Vec::new());
    for k in 0..4_i64 {
        let (_, ck) = mb.emit_const(cur, ConstVal::Int(Int::from(k)), sf.clone(), sp)?;
        let (_, eq) = mb.emit_prim(cur, PrimOp::Eq, &[ps[1], ck], bf.clone(), sp)?;
        let (tr, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (er, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, rv) = mb.emit_const(tr, ConstVal::Int(Int::from(k * 10 + 10)), sf.clone(), sp)?;
        mb.set_region_results(tr, &[rv])?;
        leaves.push(tr);
        pend.push((cur, eq, er, tr));
        cur = er;
    }
    let def_rid = cur;
    let _ = mb.emit_prim(def_rid, PrimOp::BytesLen, &[owned_b], sf.clone(), sp)?;
    let (_, mut cv) = mb.emit_const(cur, ConstVal::Int(Int::from(-1)), sf.clone(), sp)?;
    let mut outer_er = def_rid;
    let mut gnids = Vec::new();
    while let Some((r, eq, er, tr)) = pend.pop() {
        mb.set_region_results(er, &[cv])?;
        let (gn, outs) = mb.emit_gamma(r, eq, &[], &[er, tr], std::slice::from_ref(&sf), sp)?;
        gnids.push(gn);
        outer_er = er;
        cv = outs[0];
    }
    let outer_gn = *gnids.last().ok_or("missing gamma")?;
    let (_, c1) = mb.emit_const(root, ConstVal::Int(Int::from(1)), sf.clone(), sp)?;
    let (_, n1) = mb.emit_prim(root, PrimOp::Sub, &[ps[0], c1], sf.clone(), sp)?;
    let (_, rec_out) = mb.emit_apply(
        root,
        ApplyTarget::Direct(fid),
        &[n1, ps[1]],
        &[EdgeFact::unknown()],
        sp,
    )?;
    let (_, blen) = mb.emit_prim(root, PrimOp::BytesLen, &[owned_b], sf.clone(), sp)?;
    let (_, sum) = mb.emit_prim(root, PrimOp::Add, &[cv, blen], sf, sp)?;
    let (_, res_v) = mb.emit_prim(
        root,
        PrimOp::Add,
        &[rec_out[0], sum],
        EdgeFact::unknown(),
        sp,
    )?;
    mb.set_region_results(root, &[res_v])?;
    let zir = mb.finish();
    let mut rc = plan_module_rc(&zir)?;
    if let Some(nops) = rc.node_ops.get_mut(outer_gn) {
        nops.pre.push(RcOp::Dup(owned_b));
    }
    rc.moved_outer.insert(outer_gn, vec![owned_b]);
    for rid in [leaves[0], outer_er] {
        if let Some(rp) = rc.regions.get_mut(rid) {
            rp.exit_ops.push(RcOp::Drop(owned_b));
        }
    }
    Ok((zir, rc, fid))
}

#[test]
fn fuel_lut_uniform_outer_drop_zero_leaks_on_fuel_exhausted_zir() -> TestRes {
    let (zir, rc, fid) = build_fuel_lut_rc_zir()?;
    let atoms = AtomTable::default();
    let clif = dump_module_clif(&zir, &rc, atoms, OptLevel::Speed, true)?;
    assert!(clif.contains(LUT_LOAD) && !clif.contains("br_table"));
    let cfg = JitConfig {
        atoms,
        ..Default::default()
    };
    let fuel = FuelLimits::new().with_limit(fid, 1);
    let jit = JitModule::compile_with_fuel(&zir, &rc, cfg, &fuel)?;
    let mut rt = RtContext::default();
    let out = jit.call_func_owned(fid, &mut rt, &[&OwnedWord::int(5), &OwnedWord::int(2)])?;
    assert_eq!(out.as_ref(&rt.heap)?.as_atom(), Some(atoms.fuel_exhausted));
    assert!(rt.heap.stats().total_allocs >= 1);
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn fuel_lut_zed_e2e_4way_parity_and_zero_leaks() -> TestRes {
    let src = r#"
@fuel(2)
fuel_dispatch(n: int, k: int, s: Utf8String) -> int | #fuelExhausted = {
    local score = match k {
        0 -> 10,
        1 -> 20,
        2 -> 30,
        3 -> 40,
        4 -> 50,
        5 -> 60,
        _ -> -1,
    };
    if n <= 0 {
        score + s.len
    } else {
        local sub = fuel_dispatch(n - 1, k, s ++ "!") else #fuelExhausted -> -999;
        score + sub + s.len
    }
};

main() -> (int, int) = (
    fuel_dispatch(1, 3, "hi") else #fuelExhausted -> -1,
    fuel_dispatch(5, 3, "hi") else #fuelExhausted -> -1,
);
"#;
    let clif = dump_source_clif(src)?;
    assert!(clif.contains(LUT_LOAD) && !clif.contains("br_table"));
    let rep = verify_differential("r9_fuel_lut_4way", src, &OracleConfig::default())?;
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    Ok(())
}
