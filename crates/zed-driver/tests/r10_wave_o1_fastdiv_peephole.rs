//! `Wave O1-A` 4-way differential parity, CLIF zero-`sdiv`/`srem` audit,
//! `set_cold_block` verification, and negative-control soundness suite for
//! constant-divisor Euclidean `FastDiv` and scalar `i64` `bv_peephole` lowering.

#![forbid(unsafe_code)]

use std::error::Error;
use std::process::Command;

use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, OptLevel, check_standalone_elf,
    inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, RunConfig, SyntaxMode, build_aot, compile_source,
    run_jit, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

const CLIF_AUDIT_SRC: &str = r#"
type I64 = int[-9223372036854775808..=9223372036854775807];
type Small = int[-1000000..=1000000];
type NonNeg = int[0..=1000000000];

pow2_ops(a: I64) -> int = {
    d1 = a div 2;
    m1 = a mod 2;
    d2 = a div 256;
    m2 = a mod 256;
    d3 = a div 65536;
    m3 = a mod 131072;
    d4 = a div 1073741824;
    m4 = a mod 16777216;
    bitXor(bitXor(d1, m1), bitXor(bitXor(d2, m2), bitXor(bitXor(d3, m3), bitXor(d4, m4))))
};

const_odd_ops(a: I64) -> int = {
    d3 = a div 3;
    m3 = a mod 3;
    d7 = a div 7;
    m10 = a mod 10;
    d100 = a div 100;
    m1000 = a mod 1000;
    d3808 = a div 3808;
    m3808 = a mod 3808;
    d1e9 = a div 1000000000;
    m1e5 = a mod 100000;
    bitXor(
        bitXor(bitXor(d3, m3), bitXor(d7, m10)),
        bitXor(bitXor(d100, m1000), bitXor(bitXor(d3808, m3808), bitXor(d1e9, m1e5))),
    )
};

nonneg_div(a: NonNeg) -> I64 = {
    q = a div 3808;
    r = a mod 100;
    abs(a) + q + r
};

mul_peephole(x: Small) -> I64 = {
    a0 = x * 0;
    a1 = x * 1;
    am1 = x * (-1);
    am3 = x * (-3);
    am4 = x * (-4);
    am5 = x * (-5);
    am7 = x * (-7);
    a = x * 2;
    b = x * 3;
    c = x * 5;
    d = x * 7;
    e = x * 9;
    f = x * 15;
    g = x * 256;
    h = x * 257;
    z0 = (x + 0) + (0 + x) + (x - 0) + (3 * x);
    dneg = x div (-1);
    a0 + a1 + am1 + am3 + am4 + am5 + am7 + a + b + c + d + e + f + g + h + z0 + dneg
};

mul_general(x: Small) -> I64 = x * 11 + x * (-11);

dyn_guarded(a: I64, b: I64) -> int = {
    q = a div b else #divByZero -> -7;
    r = a mod b else #divByZero -> -9;
    q + r
};

main() -> int = {
    p = pow2_ops(-123456789);
    o = const_odd_ops(-987654321);
    n = nonneg_div(123456);
    m = mul_peephole(-17) + mul_general(-17);
    bitXor(bitXor(p, o), bitXor(n, m))
};
"#;

const PARITY_BOUNDARIES_SRC: &str = r#"
type I64 = int[-9223372036854775808..=9223372036854775807];

mix(acc: int, v: int) -> int = bitXor(acc * 31 + 17, v);

check_pow2(a: I64) -> int = {
    h0 = mix(0, a div 1);
    h1 = mix(h0, a mod 1);
    h2 = mix(h1, a div 2);
    h3 = mix(h2, a mod 2);
    h4 = mix(h3, a div 256);
    h5 = mix(h4, a mod 256);
    h6 = mix(h5, a div 1024);
    h7 = mix(h6, a mod 1024);
    h8 = mix(h7, a div 65536);
    h9 = mix(h8, a mod 65536);
    h10 = mix(h9, a div 131072);
    h11 = mix(h10, a mod 131072);
    h12 = mix(h11, a div 16777216);
    h13 = mix(h12, a mod 16777216);
    h14 = mix(h13, a div 1073741824);
    mix(h14, a mod 1073741824)
};

check_odd(a: I64) -> int = {
    h0 = mix(0, a div 3);
    h1 = mix(h0, a mod 3);
    h2 = mix(h1, a div 6);
    h3 = mix(h2, a mod 6);
    h4 = mix(h3, a div 7);
    h5 = mix(h4, a mod 7);
    h6 = mix(h5, a div 10);
    h7 = mix(h6, a mod 10);
    h8 = mix(h7, a div 12);
    h9 = mix(h8, a mod 12);
    h10 = mix(h9, a div 26);
    h11 = mix(h10, a mod 26);
    h12 = mix(h11, a div 100);
    h13 = mix(h12, a mod 100);
    h14 = mix(h13, a div 1000);
    h15 = mix(h14, a mod 1000);
    h16 = mix(h15, a div 3808);
    h17 = mix(h16, a mod 3808);
    h18 = mix(h17, a div 100000);
    h19 = mix(h18, a mod 100000);
    h20 = mix(h19, a div 1000000000);
    mix(h20, a mod 1000000000)
};

run_all(xs: [I64], i: int[0..=64], acc: int) -> int =
    if i >= xs.len { acc } else {
        a = xs[i] else #outOfBounds -> 0;
        h = bitXor(check_pow2(a), check_odd(a));
        ni = if i < 64 then i + 1 else 64;
        run_all(xs, ni, bitXor(acc, h))
    };

main() -> int = {
    min_i64: I64 = -9223372036854775807 - 1;
    max_i64: I64 = 9223372036854775807;
    xs: [I64] = [
        min_i64,
        -9223372036854775807,
        -1000000001,
        -1000000000,
        -3809,
        -3808,
        -3807,
        -257,
        -256,
        -255,
        -13,
        -12,
        -11,
        -10,
        -7,
        -6,
        -4,
        -3,
        -2,
        -1,
        0,
        1,
        2,
        3,
        6,
        7,
        10,
        12,
        26,
        100,
        255,
        256,
        257,
        1000,
        3807,
        3808,
        3809,
        100000,
        1000000000,
        9223372036854775806,
        max_i64,
    ];
    run_all(xs, 0, 0)
};
"#;

const NEGATIVE_CONTROLS_SRC: &str = r#"
type I64 = int[-9223372036854775808..=9223372036854775807];

div_dyn(a: I64, b: I64) -> int = a div b else #divByZero -> -111;
mod_dyn(a: I64, b: I64) -> int = a mod b else #divByZero -> -222;
div_neg1(a: I64) -> int = a div (-1);
mul_exact_big(a: I64) -> int = a * 2;

main() -> int = {
    min_i64: I64 = -9223372036854775807 - 1;
    max_i64: I64 = 9223372036854775807;
    z_div = div_dyn(42, 0);
    z_mod = mod_dyn(42, 0);
    neg_mod = mod_dyn(42, -3);
    // Exact BigInt promotion on i64::MIN / -1 == 2^63 and i64::MAX * 2 == 2^64 - 2!
    big_q = div_neg1(min_i64);
    big_m = mul_exact_big(max_i64);
    ok_q = if big_q == 9223372036854775808 then 1 else 0;
    ok_m = if big_m == 18446744073709551614 then 1 else 0;
    ok_z = if z_div == -111 && z_mod == -222 && neg_mod == -222 then 1 else 0;
    ok_q * 4 + ok_m * 2 + ok_z
};
"#;

#[test]
fn fastdiv_and_peephole_clif_zero_sdiv_audit() -> TestRes {
    let unit = compile_source(
        "o1_clif_audit.zed",
        CLIF_AUDIT_SRC,
        CompileConfig::default(),
    )?;
    assert!(!unit.has_errors(), "compile errors: {:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual")?;
    let inspected = inspect_module_codegen(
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

    let find_fn = |name: &str| -> Result<&str, Box<dyn Error>> {
        inspected
            .iter()
            .find(|f| f.name == name)
            .map(|f| f.clif.as_str())
            .ok_or_else(|| format!("missing CLIF for {name}").into())
    };

    let pow2_clif = find_fn("pow2_ops")?;
    assert!(
        !pow2_clif.contains("sdiv") && !pow2_clif.contains("srem"),
        "pow2_ops must contain ZERO sdiv/srem:\n{pow2_clif}"
    );
    assert!(
        pow2_clif.contains("sshr") && pow2_clif.contains("band"),
        "pow2_ops must lower div/mod to sshr_imm/band_imm:\n{pow2_clif}"
    );

    let odd_clif = find_fn("const_odd_ops")?;
    assert!(
        !odd_clif.contains("sdiv") && !odd_clif.contains("srem"),
        "const_odd_ops must contain ZERO sdiv/srem:\n{odd_clif}"
    );
    assert!(
        odd_clif.contains("umulhi") && odd_clif.contains("ushr"),
        "const_odd_ops must lower via umulhi + ushr_imm:\n{odd_clif}"
    );

    let nonneg_clif = find_fn("nonneg_div")?;
    assert!(
        !nonneg_clif.contains("sdiv")
            && !nonneg_clif.contains("srem")
            && !nonneg_clif.contains("iabs"),
        "nonneg_div must elide sdiv, srem, and iabs:\n{nonneg_clif}"
    );

    let mul_clif = find_fn("mul_peephole")?;
    assert!(
        !mul_clif.contains("imul") && mul_clif.contains("ishl"),
        "mul_peephole must strength-reduce all 2^k / 2^k±1 muls without imul:\n{mul_clif}"
    );

    let dyn_clif = find_fn("dyn_guarded")?;
    assert!(
        dyn_clif.contains("cold:"),
        "dyn_guarded error/overflow fallback blocks must be marked cold:\n{dyn_clif}"
    );

    let jit = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0);
    Ok(())
}

#[test]
fn four_way_differential_parity_all_boundaries_and_elf() -> TestRes {
    for (name, src, expected_opt) in [
        ("o1_parity_boundaries", PARITY_BOUNDARIES_SRC, None),
        ("o1_negative_controls", NEGATIVE_CONTROLS_SRC, Some("int:7")),
        ("o1_clif_audit", CLIF_AUDIT_SRC, None),
    ] {
        let rep = verify_differential_with_mode(
            name,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(
            rep.kernel_canonical, rep.jit_pre_pe_canonical,
            "[{name}] kernel != Pre-PE JIT"
        );
        assert_eq!(
            rep.kernel_canonical, rep.jit_post_pe_canonical,
            "[{name}] kernel != Post-PE JIT"
        );
        if let Some(want) = expected_opt {
            assert_eq!(rep.kernel_canonical, want, "[{name}] unexpected result");
        }
        // 4th way: stripped standalone AOT ELF < 1 MB with exact output parity.
        let unit = compile_source(name, src, CompileConfig::default())?;
        assert!(!unit.has_errors());
        let out_dir = std::env::temp_dir().join(format!("zed_o1_{name}_{}", std::process::id()));
        std::fs::create_dir_all(&out_dir)?;
        let exe_path = out_dir.join(name);
        let aot = build_aot(&unit, &BuildConfig::new(&exe_path))?;
        let elf_bytes = std::fs::read(&aot.binary.path)?;
        let elf_audit =
            check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
        assert!(
            elf_audit.total_bytes < 1_000_000,
            "[{name}] ELF size {} >= 1 MB",
            elf_audit.total_bytes
        );
        let output = Command::new(&aot.binary.path).output()?;
        assert!(output.status.success(), "[{name}] AOT binary failed");
        let stdout = String::from_utf8(output.stdout)?;
        assert_eq!(
            stdout.trim(),
            rep.kernel_canonical,
            "[{name}] AOT != kernel"
        );
        let _ = std::fs::remove_dir_all(&out_dir);
    }
    Ok(())
}
