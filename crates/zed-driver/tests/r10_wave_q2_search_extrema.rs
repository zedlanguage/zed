//! End-to-end 4-way differential parity, type-narrowing, NaN-rejection, and pure-Zed prelude
//! verification suite for Wave Q2 (`design/03-core-calculus-and-semantics/03-collections-and-remapping.md`
//! §3.4.1): witness searches, uniqueness, extrema, bounded `topK`/`bottomK`, `.first`/`.last` non-empty
//! narrowing, `.fold`/`.foldr`/`.reduce`/`.toArray`, and `@cryptosafe` `full_scan`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot, compile_source,
    inspect_elf64, verify_differential,
};
use zed_intern::Interner;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn assert_4way(tag: &str, src: &str, want_canon: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(
        rep.aot_canonical, want_canon,
        "canonical mismatch on `{tag}`"
    );
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT binary for `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn parity_witness_searches_and_uniqueness_across_carriers() -> TestRes {
    let src = r#"
main() -> int = {
    xs = [10, 25, 30, 45, 50];
    f1 = xs.find(x -> x > 20) else #none -> -1;
    f2 = xs.find((i, x) -> i >= 3 && x > 40) else #none -> -1;
    fl = xs.findLast(x -> x < 40) else #none -> -1;
    fa = xs.findAny(x -> x == 30) else #none -> -1;
    fk = xs.findKey(x -> x == 45) else #none -> -1;
    fe = match xs.findEntry(x -> x == 25) {
        #none -> -1,
        (k, v) -> k * 100 + v,
    };
    fm = xs.findMap(x -> if x > 40 then x + 7 else #none) else #none -> -1;
    fmiss = xs.find(x -> x > 999) else #none -> 99;

    o_sing = [42].only;
    emp: [int] = [];
    o_emp = emp.only else #empty -> 1, #multiple -> 2;
    o_mul = [1, 2].only else #empty -> 1, #multiple -> 2;
    op_one = xs.only(x -> x == 30) else #none -> -1, #multiple -> -2;
    op_mul = xs.only(x -> x > 20) else #none -> -1, #multiple -> -2;
    op_none = xs.only(x -> x > 99) else #none -> -1, #multiple -> -2;

    r_hit = (1..=10).find(x -> x * x == 49) else #none -> -1;
    s_hit = Set(3, 7, 11).find(x -> x > 5) else #none -> -1;
    m = Map((1, 100), (2, 200), (3, 300));
    m_hit = m.find((k, v) -> k == 2 && v == 200) else #none -> -1;
    bs = Bytes(65, 66, 67, 68);
    b_hit = bs.find(b -> b == 67) else #none -> -1;

    f1 + f2 + fl + fa + fk + fe + fm + fmiss
        + o_sing + o_emp + o_mul + op_one + op_mul + op_none
        + r_hit + s_hit + m_hit + b_hit
};
"#;
    // f1=25, f2=45, fl=30, fa=30, fk=3, fe=125, fm=52, fmiss=99 => 409
    // o_sing=42, o_emp=1, o_mul=2, op_one=30, op_mul=-2, op_none=-1 => 72
    // r_hit=7, s_hit=7, m_hit=200, b_hit=67 => 281
    // total = 409 + 72 + 281 = 762
    assert_4way("q2_witness_uniqueness", src, "int:762")
}

#[test]
fn parity_extrema_non_empty_narrowing_and_topk_bottomk() -> TestRes {
    let src = r#"
main() -> int = {
    xs = [30, 10, 50, 20, 40];
    // Statically non-empty array omits #empty and #none without else handlers:
    lo = xs.min;
    hi = xs.max;
    (mm_lo, mm_hi) = xs.minMax;
    fst = xs.first;
    lst = xs.last;

    // Empty array yields #empty:
    emp: [int] = [];
    emp_min = emp.min else #empty -> -7;

    // By-key extrema & argMin/argMax with stable key tie-break:
    ties = [15, 25, 35, 45];
    amin = ties.argMin(x -> x mod 10);
    amax = ties.argMax(x -> x mod 10);
    mby = xs.minBy(x -> 100 - x);
    xby = xs.maxBy(x -> 100 - x);

    // Bounded topK / bottomK (O(n log k) heap) with named `by:` and 1-arg forms:
    t2 = xs.topK(2, by: x -> x);
    b2 = xs.bottomK(2, by: x -> x);
    t0 = xs.topK(0, by: x -> x);
    t2_sum = (t2[0] else #outOfBounds -> 0) + (t2[1] else #outOfBounds -> 0);
    b2_sum = (b2[0] else #outOfBounds -> 0) + (b2[1] else #outOfBounds -> 0);

    lo + hi + mm_lo + mm_hi + fst + lst + emp_min
        + amin + amax + mby + xby + t2_sum + b2_sum + t0.len
};
"#;
    // lo=10, hi=50, mm_lo=10, mm_hi=50, fst=30, lst=40, emp_min=-7 => 183
    // amin=0, amax=0, mby=50, xby=10, t2_sum=50+40=90, b2_sum=10+20=30, t0.len=0 => 180
    // total = 183 + 180 = 363
    assert_4way("q2_extrema_topk", src, "int:363")
}

#[test]
fn parity_stubbed_reducers_fold_foldr_reduce_toarray_and_cryptosafe() -> TestRes {
    let src = r#"
@cryptosafe
ct_scan(xs: [int], target: int) -> int =
    xs.find(x -> x == target) else #none -> -1;

@cryptosafe
ct_scan_last(xs: [int], target: int) -> int =
    xs.findLast(x -> x == target) else #none -> -1;

main() -> int = {
    xs = [1, 2, 3, 4];
    fl = xs.fold(10, (acc, x) -> acc + x);
    // Right fold: 1 - (2 - (3 - (4 - 0))) = 1 - (2 - (3 - 4)) = 1 - (2 - (-1)) = 1 - 3 = -2
    fr = xs.foldr(0, (x, acc) -> x - acc);
    rd2 = xs.reduce((a, b) -> a + b, 100);
    rd1 = xs.reduce((a, b) -> a + b);
    emp: [int] = [];
    rd_emp = emp.reduce((a, b) -> a + b) else #empty -> -5;
    arr = (1..=4).toArray;
    arr_sum = arr.fold(0, (a, x) -> a + x);
    c1 = ct_scan([9, 8, 7, 6], 7);
    c2 = ct_scan_last([5, 7, 5, 7], 5);

    fl + fr + rd2 + rd1 + rd_emp + arr_sum + c1 + c2
};
"#;
    // fl=20, fr=-2, rd2=110, rd1=10, rd_emp=-5, arr_sum=10, c1=7, c2=5 => 155
    assert_4way("q2_reducers_cryptosafe", src, "int:155")
}

#[test]
fn reject_nan_capable_float_comparators() {
    let cases = [
        ("min_f64", "f(xs: [f64]) -> f64 | #empty = xs.min;"),
        ("max_f64", "f(xs: [f64]) -> f64 | #empty = xs.max;"),
        (
            "minBy_f64",
            "f(xs: [f64]) -> f64 | #empty = xs.minBy(x -> x);",
        ),
        (
            "argMax_f64",
            "f(xs: [f64]) -> int | #empty = xs.argMax(x -> x);",
        ),
        (
            "topK_f64",
            "f(xs: [f64]) -> [f64] = xs.topK(2, by: x -> x);",
        ),
    ];
    for (name, src) in cases {
        let mut interner = Interner::new();
        let (_parsed, _resolved, typed) =
            check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
        assert!(
            typed.has_errors(),
            "expected NaN-capable float comparator error on `{name}`"
        );
        let joined: String = typed
            .diags
            .as_slice()
            .iter()
            .map(|d| d.headline.as_str())
            .collect::<Vec<_>>()
            .join(" | ");
        assert!(
            joined.contains("NaN"),
            "expected NaN diagnostic on `{name}`, got: {joined}"
        );
    }
}

#[test]
fn parity_prelude_coll_search_and_stripped_aot_elf_audit() -> TestRes {
    let prelude_path = Path::new(ROOT).join("zed/prelude/coll_search.zed");
    let prelude_src = fs::read_to_string(&prelude_path)?;
    let src = format!(
        "{prelude_src}\n\nmain() -> int = {{\n\
         xs = [12, 4, 19, 7, 15];\n\
         a = find_or(xs, x -> x > 10, -1);\n\
         b = find_last_or(xs, x -> x > 10, -1);\n\
         c = find_key_or(xs, x -> x == 19, -1);\n\
         d = only_or([88], -1);\n\
         e = min_or(xs, -1) + max_or(xs, -1) + min_max_span(xs);\n\
         tk = top_k_ints(xs, 2);\n\
         bk = bottom_k_ints(xs, 2);\n\
         tk_s = (tk[0] else #outOfBounds -> 0) + (tk[1] else #outOfBounds -> 0);\n\
         bk_s = (bk[0] else #outOfBounds -> 0) + (bk[1] else #outOfBounds -> 0);\n\
         fr = foldr_ints([1, 2, 3], 0, (x, acc) -> x + acc);\n\
         rd = reduce_ints([1, 2, 3], (x, y) -> x + y, 10);\n\
         a + b + c + d + e + tk_s + bk_s + fr + rd\n\
         }};\n"
    );
    // a=12, b=15, c=2, d=88, e=4+19+15=38, tk_s=19+15=34, bk_s=4+7=11, fr=6, rd=16 => 222
    assert_4way("q2_prelude_coll_search", &src, "int:222")?;

    let out_elf =
        std::env::temp_dir().join(format!("zed_wave_q2_audit_{}.elf", std::process::id()));
    let _ = fs::remove_file(&out_elf);
    let unit = compile_source("q2_prelude_coll_search", &src, CompileConfig::default())?;
    let _ = build_aot(&unit, &BuildConfig::new(&out_elf))?;
    let bytes = fs::read(&out_elf)?;
    let _ = fs::remove_file(&out_elf);
    let size_u64 = bytes.len() as u64;
    assert!(
        size_u64 < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {size_u64} >= 1 MB",
    );
    let rpaths = extract_elf_rpaths(&bytes)?;
    assert!(
        rpaths.is_empty(),
        "expected 0 RPATH entries, got {rpaths:?}"
    );
    let info = inspect_elf64(&bytes)?;
    assert_eq!(
        info.debug_bytes, 0,
        "expected 0 debug bytes in stripped ELF"
    );
    check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    Ok(())
}

#[test]
fn wave_q2_typecheck_diagnostics_and_edge_branches() {
    let bad_cases = [
        ("pred_non_bool", "main = [1, 2].find(x -> x + 1);"),
        ("find_arity", "main = [1, 2].find();"),
        ("find_map_arity", "main = [1, 2].findMap();"),
        ("min_by_arity", "main = [1, 2].minBy();"),
        ("topk_arity", "main = [1, 2].topK();"),
        ("foldr_arity", "main = [1, 2].foldr(0);"),
        ("reduce_arity", "main = [1, 2].reduce();"),
        (
            "foldr_bad_elem",
            "main = [1, 2].foldr(0, (x: str, a: int) -> a);",
        ),
        (
            "foldr_bad_init",
            "main = [1, 2].foldr(\"hi\", (x: int, a: int) -> a);",
        ),
        ("foldr_not_fn2", "main = [1, 2].foldr(0, x -> x);"),
        (
            "reduce2_bad_init",
            "main = [1, 2].reduce((a: int, x: int) -> a, \"hi\");",
        ),
        (
            "reduce2_bad_elem",
            "main = [1, 2].reduce((a: int, x: str) -> a, 0);",
        ),
        ("reduce2_not_fn2", "main = [1, 2].reduce(x -> x, 0);"),
        (
            "reduce1_bad_elem",
            "main = [1, 2].reduce((a: str, b: str) -> a);",
        ),
        ("reduce1_not_fn2", "main = [1, 2].reduce(x -> x);"),
    ];
    for (name, code) in bad_cases {
        let mut interner = Interner::new();
        let (_, _, typed) =
            check_module_source_with_config(FileId(0), code, &mut interner, CheckConfig::default());
        assert!(typed.has_errors(), "{name} should emit type errors");
    }

    let ok_cases = [
        (
            "zero_arg_calls",
            "main = { a = [9].only(); mm = [3, 1].minMax(); arr = (1..=3).toArray(); (a, mm, arr) };",
        ),
        (
            "union_non_empty",
            "f(b: bool) = (if b then [1, 2] else [3, 4]).min; main = f(true);",
        ),
        (
            "morphism_non_empty",
            "main = { m = {1: 10, 2: 20}; m.min };",
        ),
        ("topk_natural", "main = [3, 1, 2].topK(2).len;"),
        (
            "atom_carry_ops",
            "f(b: bool) = { xs = if b then [1, 2] else #err; a = xs.topK(1, by: x -> if b then x else #bad); c = xs.foldr(0, (x, acc) -> x + acc); d = xs.reduce((acc, x) -> acc + x, 0); (a, c, d) }; main = f(true);",
        ),
        (
            "atom_fn_topk",
            "f(b: bool) = { k = if b then ((x: int) -> x) else #noFn; [1, 2].topK(1, by: k) }; main = f(true);",
        ),
    ];
    for (name, code) in ok_cases {
        let mut interner = Interner::new();
        let (_, _, typed) =
            check_module_source_with_config(FileId(0), code, &mut interner, CheckConfig::default());
        assert!(
            !typed.has_errors(),
            "{name} should typecheck cleanly: {:?}",
            typed.diags.as_slice()
        );
    }
}
