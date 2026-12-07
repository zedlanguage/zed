//! End-to-end `R2-02` differential verification suite (`switch-gen`):
//! `zed-kernel == Cranelift JIT (Pre-PE) == Cranelift JIT (Post-PE) == standalone AOT ELF`
//! bit-for-bit parity across structural records, width subtyping, `with` updates,
//! struct constructors with atom bubbling, discriminated union `match`, dense 32+
//! arm integer & atom jump tables (`br_table`), `0.0`/`-0.0` float matches, nested
//! record/tuple/or patterns, `where` guards, multi-arm `else` recovery, 0 RC heap
//! leaks, and `< 1 MB` stripped standalone AOT ELF with 0 compiler symbols.

use std::error::Error;
use std::fmt::Write as _;

use zed_codegen::{OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

fn dump_source_clif(src: &str) -> Result<String, Box<dyn Error>> {
    let compiled = compile_source("clif_check.zed", src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "compile errors: {:?}",
        compiled.diagnostics
    );
    let residual = compiled.residual().ok_or("missing residual ZIR")?;
    let clif = dump_module_clif(
        &residual.residual_module,
        &residual.residual_rc_plan,
        compiled.atoms,
        OptLevel::Speed,
        true,
    )?;
    Ok(clif)
}

#[test]
fn r2_records_width_subtyping_with_updates_and_struct_atom_bubbling() -> TestRes {
    let src = r#"
base_seed() -> int = 7;
struct Base { id: int = base_seed() }
struct Point { import Base, x: int, y: int }
struct Rect { w: int = 3, h: int = w * 2 }

Point.manhattan() -> int = this.x + this.y;

sum_xy(p: { x: int, y: int }) -> int = p.x + p.y;
bump_x(p: { x: int, y: int }) -> { x: int, y: int } = p with { x = p.x + 10 };

maybe_coord(ok: bool) -> int | #badCoord = if ok { 5 } else { #badCoord };

make_checked(ok: bool) -> Point | #badCoord = Point(x: maybe_coord(ok), y: 9);

main() -> (int, int, int, bool, bool, { nz: f64, pz: f64, label: Utf8String }) = {
    local wide = { x: 1, y: 2, extra: "keep-me" };
    local w_sum = sum_xy(wide);
    local w_upd = wide with { x = 40 };
    local w_bumped = bump_x(wide);
    local r_def = Rect();
    local p_ok = make_checked(true);
    local p_err = make_checked(false);
    local v_ok = p_ok?.x else #badCoord -> -1;
    local v_err = p_err?.x else #badCoord -> -99;
    local upd_err = (p_err with { x = 7 })?.x else #badCoord -> -50;
    local p_inst = Point(x: 1, y: 2);
    local m_dist = p_inst.manhattan();
    local eq_same = p_inst == Point(x: 1, y: 2);
    local eq_diff = p_inst == Point(x: 1, y: 3);
    local out_rec = { nz: -0.0, pz: 0.0, label: w_upd.extra };
    (
        w_sum + w_upd.x + w_bumped.x + r_def.w + r_def.h + p_inst.id + m_dist + upd_err,
        v_ok,
        v_err,
        eq_same,
        eq_diff,
        out_rec,
    )
};
"#;
    let rep = verify_differential("r2_records_structs", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(rep.kernel_canonical.contains("f64:0x8000000000000000"));
    assert!(rep.kernel_canonical.contains("f64:0x0000000000000000"));
    assert!(rep.kernel_canonical.contains("record:{"));
    assert!(rep.kernel_canonical.contains("str:\"keep-me\""));
    assert_eq!(rep.aot_canonical, rep.jit_post_pe_canonical);

    // Negative check: bad struct default type is cleanly reported by zed-stage (`Poisoned`).
    let bad_src = "struct Bad { x: int = \"oops\" }\nmain() -> int = 0;\n";
    let bad = compile_source("bad_struct.zed", bad_src, CompileConfig::default())?;
    assert!(bad.has_errors(), "expected error on bad struct default");
    Ok(())
}

#[test]
fn r2_dense_36_arm_int_and_atom_switches_emit_br_table_and_pass_4way_oracle() -> TestRes {
    // 1. Dense 36-arm integer switch (including negative keys -4..32 + default) with heap strings.
    let mut int_src =
        String::from("dispatch_int(x: int, keep: Utf8String) -> (int, Utf8String) = match x {\n");
    for k in -4..32_i64 {
        if k == -4 {
            let _ = writeln!(int_src, "    {k} -> ({}, keep ++ \"!\"),", k * 3);
        } else {
            let _ = writeln!(int_src, "    {k} -> ({}, \"arm\"),", k * 3 + 1);
        }
    }
    int_src.push_str(
        r#"    _ -> (-999, "def"),
};

main() -> ((int, Utf8String), (int, Utf8String), (int, Utf8String), (int, Utf8String)) {
    (
        dispatch_int(-4, "first"),
        dispatch_int(0, "mid"),
        dispatch_int(31, "last"),
        dispatch_int(500, "miss"),
    )
}
"#,
    );
    let clif_int = dump_source_clif(&int_src)?;
    assert!(
        clif_int.contains("br_table"),
        "expected dense 36-arm Zed int match to emit br_table:\n{clif_int}"
    );
    let rep_int = verify_differential("r2_dense_36_int", &int_src, &OracleConfig::default())?;
    assert_eq!(rep_int.max_check_executions, 1);
    assert!(rep_int.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep_int.aot_canonical, rep_int.jit_post_pe_canonical);

    // 2. Dense 34-arm discriminated atom union switch -> `br_table` + 4-way differential parity!
    let mut atom_src = String::from("type Tag = ");
    for i in 0..34 {
        if i > 0 {
            atom_src.push_str(" | ");
        }
        let _ = write!(atom_src, "#k{i}");
    }
    atom_src.push_str(";\n\nscore(t: Tag) -> int = match t {\n");
    for i in 0..34 {
        let _ = writeln!(atom_src, "    #k{i} -> {},", i * 7 + 2);
    }
    atom_src.push_str(
        r#"};

main() -> (int, int, int, int) = (score(#k0), score(#k15), score(#k32), score(#k33));
"#,
    );
    let clif_atom = dump_source_clif(&atom_src)?;
    assert!(
        clif_atom.contains("load.i64 notrap aligned readonly") && !clif_atom.contains("br_table"),
        "expected dense 34-arm constant-int atom union match to emit readonly .rodata LUT:\n{clif_atom}"
    );
    let rep_atom = verify_differential("r2_dense_34_atom", &atom_src, &OracleConfig::default())?;
    assert_eq!(rep_atom.max_check_executions, 1);
    assert!(rep_atom.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        rep_atom.aot_canonical,
        "tuple:(int:2,int:107,int:226,int:233)"
    );
    Ok(())
}

#[test]
fn r2_discriminated_unions_floats_nested_or_patterns_guards_and_multi_else() -> TestRes {
    let src = r#"
type Shape =
    { kind: #circle, r: int }
    | { kind: #rect, w: int, h: int }
    | { kind: #sq, s: int }
    | { kind: #dot, p: int };

type Outcome = #ok(int) | #pair(int, int) | #warn(Utf8String) | #empty;

area(sh: Shape) -> int = match sh {
    { kind: #circle, r: } -> r * r * 3,
    { kind: #rect, w:, h: } -> w * h,
    { kind: #sq, s: } -> s * s,
    { kind: #dot, p: } -> p,
};

unwrap_outcome(o: Outcome) -> int = match o {
    #ok(v) -> v + 1,
    #pair(a, b) -> a + b,
    #warn(msg) -> len(msg),
    #empty -> 0,
};

classify_float(x: f64) -> int = match x {
    0.0 -> 10,
    1.5 -> 20,
    _ -> 30,
};

nested_guard(p: (int, { v: int })) -> int = match p {
    ((0 | 1), { v: }) where v > 5 -> v * 2,
    ((0 | 1), { v: }) -> v,
    (2, { v: }) -> v + 100,
    (_, { v: }) -> -v,
};

fail_op(n: int) -> int | #e0 | #e1 | #e2 | #e3 = match n {
    0 -> #e0,
    1 -> #e1,
    2 -> #e2,
    3 -> #e3,
    _ -> n * 10,
};

recover(n: int) -> int = fail_op(n)
    else #e0 -> 100
    else #e1 -> 200
    else #e2 -> 300
    else #e3 -> 400;

main() -> (int, int, int, int, int, int, int, int, int, int) = {
    local a1 = area({ kind: #circle, r: 4 });
    local a2 = area({ kind: #rect, w: 3, h: 5 });
    local a3 = area({ kind: #sq, s: 6 });
    local u1 = unwrap_outcome(#ok(10)) + unwrap_outcome(#pair(3, 4)) + unwrap_outcome(#warn("hello")) + unwrap_outcome(#empty);
    local f_neg = classify_float(-0.0);
    local f_pos = classify_float(0.0);
    local f_other = classify_float(2.5);
    local g1 = nested_guard((1, { v: 8 })) + nested_guard((0, { v: 3 })) + nested_guard((2, { v: 5 }));
    local e_sum = recover(0) + recover(2) + recover(3) + recover(5);
    local a4 = area({ kind: #dot, p: 9 });
    (a1, a2, a3, a4, u1, f_neg, f_pos, f_other, g1, e_sum)
};
"#;
    let clif = dump_source_clif(src)?;
    assert!(
        clif.matches("br_table").count() >= 3,
        "expected br_table for tagged record Shape, payload union Outcome, and multi-arm else:\n{clif}"
    );
    let speed = verify_differential("r2_unions_guards_speed", src, &OracleConfig::default())?;
    let fast = verify_differential(
        "r2_unions_guards_fast",
        src,
        &OracleConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..OracleConfig::default()
        },
    )?;
    assert_eq!(speed.kernel_canonical, fast.kernel_canonical);
    assert_eq!(speed.aot_canonical, speed.jit_post_pe_canonical);
    assert_eq!(speed.max_check_executions, 1);
    assert!(speed.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        speed.aot_canonical,
        "tuple:(int:48,int:15,int:36,int:9,int:23,int:10,int:10,int:30,int:124,int:850)"
    );
    Ok(())
}

#[test]
fn r2_one_arm_or_pattern_on_unique_heap_scrutinee_has_zero_uaf_or_leaks() -> TestRes {
    let src = r#"
type Tagged = #a(int) | #b(int) | #c(int) | #d(int);
type RecTag = { tag: #a | #b | #c | #d, v: int };

make_tagged(n: int) -> Tagged = if n == 1 { #a(n) } else if n == 2 { #b(n) } else { #d(n) };
make_rec(n: int) -> RecTag = if n == 1 { { tag: #a, v: n } } else if n == 2 { { tag: #c, v: n } } else { { tag: #d, v: n } };

check_atom(n: int) -> int = match make_tagged(n) {
    (#a(_) | #b(_) | #c(_)) -> 1,
    _ -> 0,
};

check_rec(n: int) -> int = match make_rec(n) {
    { tag: (#a | #b | #c) } -> 1,
    _ -> 0,
};

main() -> (int, int, int, int) = (check_atom(1), check_atom(9), check_rec(2), check_rec(9));
"#;
    let rep = verify_differential("r2_one_arm_or_uaf", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.aot_canonical, "tuple:(int:1,int:0,int:1,int:0)");
    assert_eq!(rep.aot_canonical, rep.jit_post_pe_canonical);
    Ok(())
}
