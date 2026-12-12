//! End-to-end verification suite for `R8-01/zed-l1`:
//! Self-hosted Layer-1 compiler modules (`zed/compiler/{syntax,kernel,domains,zir}.zed`)
//! verified for:
//! 1. Zero-error parsing, idempotent `format_source`, and zero-error `zed-check`
//!    under default uniform four-form blocks on every standalone `.zed` module;
//! 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) executing:
//!    - `syntax.zed`: lexing + Pratt parsing + formatting a real Zed program with
//!      nested comments, precedence climbing (`+` vs `*`), `if/else`, Form-3 `local`
//!      blocks, calls, `#atoms`, and round-trip re-parsing invariance + lexical error detection;
//!    - `kernel.zed`: explicit iterative-frame evaluation of all 7 kernel generators
//!      (`fam`, `reindex`, `discard`, `fold`, `fix`, `gen`, `port`) plus `#divByZero`
//!      bubbling & `else` interception;
//!    - `domains.zed`: interval join/meet/add/sub/mul/widen/`excludes_zero`,
//!      Extended-Euclidean/CRT congruence meet & conflict bottom, reduced-product
//!      tightening, canonical finite-set merge, rational unit exponents, and tensor
//!      shape broadcasting;
//!    - `zir.zed`: RVSDG structural validation (valid + cycle/OOB/region-mismatch
//!      rejection), iterative DFS alpha-invariant structural hashing (renumbering &
//!      dead-node invariance), and Perceus RC liveness/borrow/insert/reuse/balance
//!      verification (`balance_ok && live_at_exit == 0`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode,
    compile_source_with_mode, format_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

const L1_MODULES: &[&str] = &["syntax.zed", "kernel.zed", "domains.zed", "zir.zed"];

fn compiler_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/compiler")
}

fn read_l1_module(name: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(compiler_dir().join(name))?)
}

fn bytes_literal_expr(raw: &[u8]) -> String {
    let mut s = String::from("Bytes(");
    for (i, &b) in raw.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&b.to_string());
    }
    s.push(')');
    s
}

fn link_l1_source(
    tag: &str,
    module_src: &str,
    driver_main: &str,
) -> Result<String, Box<dyn Error>> {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed-r8-l1-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("syntax"))?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.join("syntax/lex.zed"),
        read_l1_module("syntax/lex.zed")?,
    )?;
    let entry = dir.join("entry.zed");
    fs::write(&entry, format!("{module_src}\n\n{driver_main}\n"))?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    assert!(
        !ws.has_errors(),
        "workspace load errors in `{tag}`:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    Ok(link_workspace_to_source(&ws))
}

fn assert_4way_l1(tag: &str, module_src: &str, driver_main: &str, expected: &str) -> TestRes {
    let full = link_l1_source(tag, module_src, driver_main)?;
    let compiled =
        compile_source_with_mode(tag, &full, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !compiled.has_errors(),
        "compile errors in `{tag}`:\n{}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let rep =
        verify_differential_with_mode(tag, &full, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    eprintln!(
        "[r8_zed_l1] {tag}: 4-way PASS canonical={} aot_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn r8_zed_l1_all_4_modules_parse_format_and_check_cleanly() -> TestRes {
    for (idx, &name) in L1_MODULES.iter().enumerate() {
        let src = read_l1_module(name)?;
        assert!(!src.is_empty(), "empty L1 module {name}");
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(
            FileId(idx as u32 + 1),
            &src,
            &mut interner,
            SyntaxMode::DotAssign,
        );
        assert!(
            parsed.errors.is_empty(),
            "parse errors in `{name}`: {:?}",
            parsed.errors
        );
        let fmt1 = format_source_with_mode(name, &src, SyntaxMode::DotAssign)?;
        let fmt2 = format_source_with_mode(name, &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "formatter not idempotent on `{name}`"
        );
        // Rebound module passes zed-check under default uniform 4-form blocks via workspace linker.
        let with_stub = link_l1_source(name, &src, "main() -> int = 0;")?;
        let cu = compile_source_with_mode(
            name,
            &with_stub,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !cu.has_errors(),
            "zed-check errors in `{name}`:\n{}",
            cu.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
    }
    Ok(())
}

#[test]
fn r8_zed_l1_syntax_lex_pratt_parse_and_format_4way_parity() -> TestRes {
    let syntax_src = read_l1_module("syntax.zed")?;
    let sample_prog = b"// head\nf(x, y) = /* c1 /* c2 */ */ { local t = (x + 1) * y; if t == 10 { #ok } else { g(t, -2) } };\nz = 3 + 4 * 5;";
    let sample_lit = bytes_literal_expr(sample_prog);
    let bad_lit = bytes_literal_expr(b"x = @ + 1;");
    let unclosed_lit = bytes_literal_expr(b"x = /* unclosed");
    let missing_rp_lit = bytes_literal_expr(b"x = (1 + 2;");
    let bare_hash_lit = bytes_literal_expr(b"x = # + 1;");

    let driver = format!(
        r#"
main() -> (int, int, int, bool, Utf8String) = {{
    src = {sample_lit};
    lexed = lex_bytes(src);
    arena = parse_bytes(src);
    formatted = format_ast(src, arena);
    bad = parse_bytes({bad_lit});
    e_unclosed = parse_bytes({unclosed_lit}).error_count >= 1;
    e_missing_rp = parse_bytes({missing_rp_lit}).error_count >= 1;
    e_bare_hash = parse_bytes({bare_hash_lit}).error_count >= 1;
    (lexed.error_count, arena.error_count, bad.error_count, e_unclosed && e_missing_rp && e_bare_hash, formatted)
}};
"#
    );

    let want_fmt = "f(x, y) = { local t = (x + 1) * y; if t == 10 { #ok } else { g(t, -2) } };\\nz = 3 + 4 * 5;";
    let expected = format!("tuple:(int:0,int:0,int:1,bool:true,str:\"{want_fmt}\")");
    assert_4way_l1("r8_l1_syntax", &syntax_src, &driver, &expected)?;

    // Also verify formatting round-trip: re-parsing formatted bytes produces identical AST node count & 0 errors.
    let formatted_bytes = b"f(x, y) = { local t = (x + 1) * y; if t == 10 { #ok } else { g(t, -2) } };\nz = 3 + 4 * 5;";
    let fmt_lit = bytes_literal_expr(formatted_bytes);
    let rt_driver = format!(
        r#"
main() -> (int, int, bool) = {{
    a1 = parse_bytes({sample_lit});
    a2 = parse_bytes({fmt_lit});
    c1 = ast_checksum_loop(a1, 0, 17);
    c2 = ast_checksum_loop(a2, 0, 17);
    (a1.nodes.len, a2.nodes.len, a1.error_count == 0 && a2.error_count == 0 && c1 == c2)
}};
"#
    );
    let full_rt = link_l1_source("r8_l1_syntax_rt", &syntax_src, &rt_driver)?;
    let rep_rt = verify_differential_with_mode(
        "r8_l1_syntax_roundtrip",
        &full_rt,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep_rt.kernel_canonical, rep_rt.aot_canonical);
    assert!(
        rep_rt.aot_canonical.ends_with(",bool:true)"),
        "expected identical round-trip AST checksum, got {}",
        rep_rt.aot_canonical
    );
    Ok(())
}

const KERNEL_DRIVER_MAIN: &str = r#"
main() -> (int, int, int, int, int, int, bool) = {
    a0 = term_arena_empty();
    p0 = term_push(a0, TermNode(kind: k_var(), op: 0, a: 0, b: 0, c: 0));
    p1 = term_push(p0.arena, TermNode(kind: k_binop(), op: kop_mul(), a: p0.id, b: p0.id, c: 0));
    p2 = term_push(p1.arena, TermNode(kind: k_fam(), op: 0, a: 6, b: p1.id, c: 0));
    p3 = term_push(p2.arena, TermNode(kind: k_reindex(), op: 0, a: p2.id, b: 2, c: 1));
    p4 = term_push(p3.arena, TermNode(kind: k_const(), op: 0, a: 10, b: 0, c: 0));
    p5 = term_push(p4.arena, TermNode(kind: k_binop(), op: kop_lt(), a: p0.id, b: p4.id, c: 0));
    p6 = term_push(p5.arena, TermNode(kind: k_discard(), op: 0, a: p3.id, b: p5.id, c: 0));
    p7 = term_push(p6.arena, TermNode(kind: k_fold(), op: kfold_sum(), a: p6.id, b: 0, c: 0));
    p8 = term_push(p7.arena, TermNode(kind: k_const(), op: 0, a: 16, b: 0, c: 0));
    p9 = term_push(p8.arena, TermNode(kind: k_const(), op: 0, a: 2, b: 0, c: 0));
    p10 = term_push(p9.arena, TermNode(kind: k_binop(), op: kop_lt(), a: p0.id, b: p8.id, c: 0));
    p11 = term_push(p10.arena, TermNode(kind: k_binop(), op: kop_mul(), a: p0.id, b: p9.id, c: 0));
    p12 = term_push(p11.arena, TermNode(kind: k_if(), op: 0, a: p10.id, b: p11.id, c: p0.id));
    p13 = term_push(p12.arena, TermNode(kind: k_fix(), op: 0, a: 1, b: p12.id, c: 20));
    p14 = term_push(p13.arena, TermNode(kind: k_const(), op: 0, a: 1, b: 0, c: 0));
    p15 = term_push(p14.arena, TermNode(kind: k_binop(), op: kop_add(), a: p11.id, b: p14.id, c: 0));
    p16 = term_push(p15.arena, TermNode(kind: k_gen(), op: 0, a: 2, b: p15.id, c: 4));
    p17 = term_push(p16.arena, TermNode(kind: k_port(), op: kport_read(), a: 0, b: 0, c: 0));
    p18 = term_push(p17.arena, TermNode(kind: k_const(), op: 0, a: 5, b: 0, c: 0));
    p19 = term_push(p18.arena, TermNode(kind: k_binop(), op: kop_add(), a: p17.id, b: p18.id, c: 0));
    p20 = term_push(p19.arena, TermNode(kind: k_port(), op: kport_write(), a: p19.id, b: 0, c: 0));
    p21 = term_push(p20.arena, TermNode(kind: k_const(), op: 0, a: 0, b: 0, c: 0));
    p22 = term_push(p21.arena, TermNode(kind: k_binop(), op: kop_div(), a: p4.id, b: p21.id, c: 0));
    p23 = term_push(p22.arena, TermNode(kind: k_const(), op: 0, a: 99, b: 0, c: 0));
    p24 = term_push(p23.arena, TermNode(kind: k_else(), op: katom_div_by_zero(), a: p22.id, b: p23.id, c: 0));
    p25 = term_push(p24.arena, TermNode(kind: k_fix(), op: 0, a: 1, b: p15.id, c: 3));
    p26 = term_push(p25.arena, TermNode(kind: k_fold(), op: kfold_sum(), a: p4.id, b: 0, c: 0));

    arena = p26.arena;
    r_fold = eval_term_iterative(arena, p7.id, 0, 0, 1000);
    r_fix = eval_term_iterative(arena, p13.id, 0, 0, 1000);
    r_gen = eval_term_iterative(arena, p16.id, 0, 0, 1000);
    r_port = eval_term_iterative(arena, p20.id, 0, 37, 1000);
    r_else = eval_term_iterative(arena, p24.id, 0, 0, 1000);
    r_raw_div = eval_term_iterative(arena, p22.id, 0, 0, 1000);
    r_fix_lim = eval_term_iterative(arena, p25.id, 0, 0, 1000);
    r_bad_fold = eval_term_iterative(arena, p26.id, 0, 0, 1000);
    all_ok = r_fold.ok && r_fix.ok && r_gen.ok && r_port.ok && r_else.ok
        && !r_raw_div.ok && r_raw_div.atom_code == katom_div_by_zero()
        && !r_fix_lim.ok && r_fix_lim.atom_code == katom_step_limit()
        && !r_bad_fold.ok && r_bad_fold.atom_code == katom_bad_term();
    (r_fold.value, r_fix.value, r_gen.value, r_port.value, r_port.port_log_sum, r_else.value, all_ok)
};
"#;

#[test]
fn r8_zed_l1_kernel_7_generators_iterative_4way_parity() -> TestRes {
    let kernel_src = read_l1_module("kernel.zed")?;
    assert_4way_l1(
        "r8_l1_kernel",
        &kernel_src,
        KERNEL_DRIVER_MAIN,
        "tuple:(int:165,int:16,int:47,int:42,int:43,int:99,bool:true)",
    )?;
    Ok(())
}

#[test]
fn r8_zed_l1_domains_lattices_crt_units_and_shapes_4way_parity() -> TestRes {
    let domains_src = read_l1_module("domains.zed")?;
    let driver = r#"
main() -> (int, int, int, int, int, int, bool) = {
    // 1. Interval arithmetic, join, meet, widening, excludes_zero.
    a = iv_closed(-3, 5);
    b = iv_closed(2, 10);
    ab_meet = iv_meet(a, b);
    ab_mul = iv_mul(a, b);
    ab_widen = iv_widen(iv_closed(0, 4), iv_closed(0, 8));

    // 2. CRT congruence meet: x == 2 (mod 6) AND x == 5 (mod 9) => x == 14 (mod 18)!
    c1 = cong_new(2, 6);
    c2 = cong_new(5, 9);
    cm = cong_meet(c1, c2);
    // Conflict: x == 1 (mod 4) AND x == 2 (mod 6) => bottom!
    c_bad = cong_meet(cong_new(1, 4), cong_new(2, 6));

    // 3. Reduced product: [1..=10] & (x == 3 mod 4) => [3..=7], and negative [-4..=0] & (x == 3 mod 4) => [-1..=-1].
    rp = dom_reduce(IntDomain(iv: iv_closed(1, 10), cong: cong_new(3, 4)));
    rp_neg = dom_reduce(IntDomain(iv: iv_closed(-4, 0), cong: cong_new(-1, 4)));

    // 4. Finite-set sorted union & intersection.
    fs_u = fset_join([1, 3, 5, 9], [2, 3, 5, 8]);
    fs_i = fset_meet([1, 3, 5, 9], [2, 3, 5, 8]);

    // 5. Rational units: velocity (m/s) * time (s) / length (m) == dimensionless 1.
    meter = UnitVec(m: rat_norm(1, 1), s: rat_norm(0, 1), kg: rat_norm(0, 1));
    sec = UnitVec(m: rat_norm(0, 1), s: rat_norm(1, 1), kg: rat_norm(0, 1));
    vel = unit_div(meter, sec);
    dist = unit_mul(vel, sec);
    ratio = unit_div(dist, meter);

    // 6. Tensor shape broadcast: [2, 1, 5] & [3, 5] => ok [2, 3, 5]; mismatch & negative dims => fail.
    sh_ok = shape_broadcast([2, 1, 5], [3, 5]);
    sh_bad = shape_broadcast([2, 4], [3, 4]);
    sh_neg = shape_broadcast([-2], [-2]);

    flags = !ab_meet.is_bot
        && iv_excludes_zero(ab_meet)
        && !iv_excludes_zero(a)
        && ab_widen.has_lo && !ab_widen.has_hi
        && !cm.is_bot && c_bad.is_bot
        && !rp.iv.is_bot
        && !rp_neg.iv.is_bot && rp_neg.iv.lo == -1 && rp_neg.iv.hi == -1 && rp_neg.cong.modulus == 0
        && fs_u.len == 6 && fs_i.len == 2
        && unit_is_one(ratio)
        && sh_ok.ok && !sh_bad.ok && !sh_neg.ok && sh_ok.dims.len == 3;
    (ab_meet.lo, ab_mul.lo, cm.modulus, cm.rem, rp.iv.lo, rp.iv.hi, flags)
};
"#;
    assert_4way_l1(
        "r8_l1_domains",
        &domains_src,
        driver,
        "tuple:(int:2,int:-30,int:18,int:14,int:3,int:7,bool:true)",
    )?;
    Ok(())
}

const ZIR_DRIVER_MAIN: &str = r#"
main() -> (bool, bool, int, int, int, int, bool) = {
    m_a = ZirModule(
        regions: [ZirRegion(param_count: 1, node_start: 0, node_end: 7, result_node: 6)],
        nodes: [
            ZirNode(region: 0, kind: zir_param(), imm: 0, in0: -1, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_alloc(), imm: 1, in0: -1, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_const(), imm: 7, in0: -1, in1: -1, repr: repr_scalar()),
            ZirNode(region: 0, kind: zir_use_borrow(), imm: 0, in0: 0, in1: 2, repr: repr_scalar()),
            ZirNode(region: 0, kind: zir_use_consume(), imm: 0, in0: 1, in1: 3, repr: repr_scalar()),
            ZirNode(region: 0, kind: zir_alloc(), imm: 2, in0: 4, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_use_consume(), imm: 0, in0: 5, in1: 5, repr: repr_heap()),
        ],
    );
    m_b = ZirModule(
        regions: [ZirRegion(param_count: 1, node_start: 0, node_end: 8, result_node: 7)],
        nodes: [
            ZirNode(region: 0, kind: zir_const(), imm: 999, in0: -1, in1: -1, repr: repr_scalar()),
            ZirNode(region: 0, kind: zir_param(), imm: 0, in0: -1, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_alloc(), imm: 1, in0: -1, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_const(), imm: 7, in0: -1, in1: -1, repr: repr_scalar()),
            ZirNode(region: 0, kind: zir_use_borrow(), imm: 0, in0: 1, in1: 3, repr: repr_scalar()),
            ZirNode(region: 0, kind: zir_use_consume(), imm: 0, in0: 2, in1: 4, repr: repr_scalar()),
            ZirNode(region: 0, kind: zir_alloc(), imm: 2, in0: 5, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_use_consume(), imm: 0, in0: 6, in1: 6, repr: repr_heap()),
        ],
    );
    m_bad = ZirModule(
        regions: [ZirRegion(param_count: 0, node_start: 0, node_end: 2, result_node: 1)],
        nodes: [
            ZirNode(region: 0, kind: zir_add(), imm: 0, in0: 1, in1: -1, repr: repr_scalar()),
            ZirNode(region: 0, kind: zir_const(), imm: 1, in0: -1, in1: -1, repr: repr_scalar()),
        ],
    );
    m_bad_repr = ZirModule(
        regions: [ZirRegion(param_count: 0, node_start: 0, node_end: 1, result_node: 0)],
        nodes: [ZirNode(region: 0, kind: zir_const(), imm: 1, in0: -1, in1: -1, repr: 9)],
    );
    // Negative control for premature reuse: n0 (alloc) is STILL LIVE at n1 (alloc) because n2 uses both.
    m_live_overlap = ZirModule(
        regions: [ZirRegion(param_count: 0, node_start: 0, node_end: 3, result_node: 2)],
        nodes: [
            ZirNode(region: 0, kind: zir_alloc(), imm: 1, in0: -1, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_alloc(), imm: 2, in0: -1, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_use_consume(), imm: 0, in0: 0, in1: 1, repr: repr_heap()),
        ],
    );
    // Regression P0-1a: borrowed-only allocs MUST NOT reuse while live at n2 (reuse=0, drop=2).
    m_borrow_only = ZirModule(
        regions: [ZirRegion(param_count: 0, node_start: 0, node_end: 3, result_node: 2)],
        nodes: [
            ZirNode(region: 0, kind: zir_alloc(), imm: 1, in0: -1, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_alloc(), imm: 2, in0: -1, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_use_borrow(), imm: 0, in0: 0, in1: 1, repr: repr_scalar()),
        ],
    );
    // Regression P0-1b: n0 & n1 die strictly after n2 (2 tokens, zero double-free -> n3 & n4 reuse, n5 does not).
    m_borrow_after = ZirModule(
        regions: [ZirRegion(param_count: 0, node_start: 0, node_end: 8, result_node: 7)],
        nodes: [
            ZirNode(region: 0, kind: zir_alloc(), imm: 1, in0: -1, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_alloc(), imm: 2, in0: -1, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_use_borrow(), imm: 0, in0: 0, in1: 1, repr: repr_scalar()),
            ZirNode(region: 0, kind: zir_alloc(), imm: 3, in0: 2, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_alloc(), imm: 4, in0: 2, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_alloc(), imm: 5, in0: 2, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_use_consume(), imm: 0, in0: 3, in1: 4, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_use_consume(), imm: 0, in0: 5, in1: 6, repr: repr_heap()),
        ],
    );
    // Regression P0-2: multi-region module exercising O(|V_r|) per-region tables + unaligned packed bytes rejection.
    m_multi = ZirModule(
        regions: [
            ZirRegion(param_count: 1, node_start: 0, node_end: 3, result_node: 2),
            ZirRegion(param_count: 0, node_start: 3, node_end: 7, result_node: 6),
        ],
        nodes: [
            ZirNode(region: 0, kind: zir_param(), imm: 0, in0: -1, in1: -1, repr: repr_heap()),
            ZirNode(region: 0, kind: zir_const(), imm: 5, in0: -1, in1: -1, repr: repr_scalar()),
            ZirNode(region: 0, kind: zir_use_borrow(), imm: 0, in0: 0, in1: 1, repr: repr_scalar()),
            ZirNode(region: 1, kind: zir_alloc(), imm: 1, in0: -1, in1: -1, repr: repr_heap()),
            ZirNode(region: 1, kind: zir_use_consume(), imm: 0, in0: 3, in1: -1, repr: repr_scalar()),
            ZirNode(region: 1, kind: zir_alloc(), imm: 2, in0: 4, in1: -1, repr: repr_heap()),
            ZirNode(region: 1, kind: zir_ret(), imm: 0, in0: 5, in1: -1, repr: repr_heap()),
        ],
    );

    va = validate_zir(m_a);
    vb = validate_zir(m_b);
    vbad = validate_zir(m_bad);
    vrepr = validate_zir(m_bad_repr);
    vmulti = validate_zir(m_multi);
    ha = alpha_hash_zir(m_a);
    hb = alpha_hash_zir(m_b);
    hmulti = alpha_hash_zir(m_multi);
    rc = plan_and_verify_rc(m_a);
    rc_live = plan_and_verify_rc(m_live_overlap);
    rc_bo = plan_and_verify_rc(m_borrow_only);
    rc_ba = plan_and_verify_rc(m_borrow_after);
    rc_multi = plan_and_verify_rc(m_multi);
    bad_trunc = Bytes(1, 0, 0);
    trunc_ok = validate_packed_zir_bytes(bad_trunc) == -1 && validate_and_rc_packed_zir(bad_trunc) == -1;
    alpha_eq = ha == hb && ha > 0 && hmulti > 0;
    inv_ok = va.ok && vb.ok && vmulti.ok
        && !vbad.ok && vbad.error_code == zerr_non_topological_ref()
        && !vrepr.ok && vrepr.error_code == zerr_bad_repr()
        && rc.valid && rc.balance_ok && rc.live_at_exit == 0
        && rc_live.valid && rc_live.balance_ok && rc_live.reuse_count == 0
        && rc_bo.valid && rc_bo.balance_ok && rc_bo.reuse_count == 0 && rc_bo.drop_count == 2
        && rc_ba.valid && rc_ba.balance_ok && rc_ba.reuse_count == 2 && rc_ba.drop_count == 2
        && rc_multi.valid && rc_multi.balance_ok && rc_multi.live_at_exit == 0 && rc_multi.borrowed_params == 1 && rc_multi.reuse_count == 1
        && trunc_ok;
    (alpha_eq, inv_ok, rc.borrowed_params, rc.dup_count, rc.drop_count, rc.reuse_count, rc.balance_ok)
};
"#;

#[test]
fn r8_zed_l1_zir_validate_alpha_hash_and_perceus_rc_4way_parity() -> TestRes {
    let zir_src = read_l1_module("zir.zed")?;
    assert_4way_l1(
        "r8_l1_zir",
        &zir_src,
        ZIR_DRIVER_MAIN,
        "tuple:(bool:true,bool:true,int:1,int:1,int:0,int:1,bool:true)",
    )?;
    Ok(())
}
