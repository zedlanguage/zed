//! End-to-end verification and live Rust-vs-Zed differential parity suite for
//! the pure-Zed canonical formatter, reactive staging planner, RVSDG hoister,
//! Adapton early-cutoff reactive DAG runtime, and cross-port retained-mode
//! staging modules under `zed/bootstrap_full/{compiler,rt}/`.

#![forbid(unsafe_code)]

#[path = "r9_port_fmt_reactive/rt_bridge.rs"]
mod rt_bridge;
#[path = "r9_port_fmt_reactive/selfhost_wire_tests.rs"]
mod selfhost_wire_tests;
#[path = "r9_port_fmt_reactive/zir_bridge.rs"]
mod zir_bridge;

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source_with_mode, format_source_with_mode, inspect_elf64,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_opt::hoist::hoist_invariant_subgraphs;
use zed_rt::retained_port::{
    DomDynamicAttrs, DomHotCursor, DomPortAdapter, DomStaticNode, DomTemplate, GpuHotParticles,
    GpuPortAdapter, GpuShaderMesh, GpuUniforms, PortId, PortRetentionAction as PA,
    PortRetentionProfile as PP, PortSafety as PS, PortSiteCandidate, PortStratum as PSt,
    RetainedHandlePool, RetainedPortAdapter, RetainedPortError, SiteId, SqlFilterParams,
    SqlHotCursor, SqlPortAdapter, SqlQueryAst, WaveDispatchKind as WDK, plan_port_retention,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_span::FileId;
use zed_stage::reactive::{ReactivityProfile, plan_reactivity};
use zed_syntax::format::{
    CANON_INDENT_WIDTH, CANON_LINE_WIDTH, CanonicalFormatError, DocArena,
    format_source_canonical_with_mode, infix_operand_needs_parens, verify_formatted_ast_equality,
};
use zed_syntax::{SyntaxMode, parse_expr, parse_module_with_mode};

use rt_bridge::{rust_rdag_edge_parity, rust_reactive_dag_trace};
use zir_bridge::{build_rich_zir, enc_act, enc_reason, enc_stratum, serialize_zir_driver};

type TestRes = Result<(), Box<dyn Error>>;

const MODULES: [(&str, &str, &[&str]); 14] = [
    (
        "format_doc",
        "zed/bootstrap_full/compiler/format/doc.zed",
        &[],
    ),
    (
        "format_prec",
        "zed/bootstrap_full/compiler/format/prec.zed",
        &[],
    ),
    (
        "format_canon",
        "zed/bootstrap_full/compiler/format.zed",
        &[],
    ),
    (
        "reactive_lattice_model",
        "zed/bootstrap_full/compiler/reactive/lattice/model.zed",
        &[],
    ),
    (
        "reactive_lattice",
        "zed/bootstrap_full/compiler/reactive/lattice.zed",
        &["zed/bootstrap_full/compiler/reactive/lattice/model.zed"],
    ),
    (
        "reactive_plan",
        "zed/bootstrap_full/compiler/reactive.zed",
        &[],
    ),
    ("hoist_pass", "zed/bootstrap_full/compiler/hoist.zed", &[]),
    (
        "reactive_dag_memo",
        "zed/bootstrap_full/rt/reactive_dag/memo.zed",
        &[],
    ),
    (
        "reactive_dag_topo",
        "zed/bootstrap_full/rt/reactive_dag/topo.zed",
        &["zed/bootstrap_full/rt/reactive_dag/memo.zed"],
    ),
    (
        "reactive_dag",
        "zed/bootstrap_full/rt/reactive_dag.zed",
        &[
            "zed/bootstrap_full/rt/reactive_dag/memo.zed",
            "zed/bootstrap_full/rt/reactive_dag/topo.zed",
        ],
    ),
    (
        "retained_handle_table",
        "zed/bootstrap_full/rt/retained_port/handle_table.zed",
        &[],
    ),
    (
        "retained_planner",
        "zed/bootstrap_full/rt/retained_port/planner.zed",
        &[],
    ),
    (
        "retained_pool",
        "zed/bootstrap_full/rt/retained_port/pool.zed",
        &[],
    ),
    (
        "retained_port",
        "zed/bootstrap_full/rt/retained_port.zed",
        &[],
    ),
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_pfr_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn read_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(p)?)
}

fn strip_main(src: &str) -> String {
    let (mut out, mut skip, mut depth) = (String::with_capacity(src.len()), false, 0i32);
    for line in src.lines() {
        if !skip && line.trim_start().starts_with("main()") {
            (skip, depth) = (true, 0);
        }
        if skip {
            depth += line
                .chars()
                .map(|c| i32::from(c == '{') - i32::from(c == '}'))
                .sum::<i32>();
            if depth <= 0 && line.trim_end().ends_with(';') {
                skip = false;
            }
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn compile_checked(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    assert_eq!(CheckConfig::default(), CheckConfig::DOT_ASSIGN);
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "[{name}] {:?}", parsed.errors);
    let f1 = format_source_with_mode(name, src, SyntaxMode::DotAssign)?;
    assert_eq!(
        f1.formatted,
        format_source_with_mode(name, &f1.formatted, SyntaxMode::DotAssign)?.formatted
    );
    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

struct JitRunner {
    unit: CompiledUnit,
    jit: JitModule,
    ctx: RtContext,
}

impl JitRunner {
    fn compile(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_checked(name, src)?;
        let elab = unit.elaborated().ok_or("missing elab")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self {
            unit,
            jit,
            ctx: RtContext::new(DEFAULT_STACK_LIMIT),
        })
    }

    fn ints(&mut self, name: &str, args: &[OwnedWord]) -> Result<Vec<i64>, Box<dyn Error>> {
        let sym = self.unit.interner.get(name).ok_or(name)?;
        let refs: Vec<&OwnedWord> = args.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut self.ctx, &refs)?;
        let vals = {
            let wref = out.as_ref(&self.ctx.heap)?;
            let items = match self.ctx.heap.inspect_obj_tag(wref)? {
                ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                    self.ctx.heap.inspect_pvec_items(wref)?
                }
                ObjTag::Array => self.ctx.heap.inspect_array_items(wref)?,
                ObjTag::PamSeq => self.ctx.heap.inspect_pam_seq_items(wref)?,
                other => return Err(format!("bad tag {other:?}").into()),
            };
            let mut v = Vec::with_capacity(items.len());
            for w in items {
                v.push(w.as_word().as_int().ok_or("non-int")?);
            }
            v
        };
        self.ctx.heap.release(out)?;
        assert_eq!(self.ctx.heap.live_objects(), 0, "leak `{name}`");
        Ok(vals)
    }

    fn bytes_str(&mut self, name: &str, args: &[OwnedWord]) -> Result<String, Box<dyn Error>> {
        let mut bs = Vec::new();
        for x in self.ints(name, args)? {
            bs.push(u8::try_from(x)?);
        }
        Ok(String::from_utf8(bs)?)
    }
}

fn ints_lit(xs: &[i64]) -> String {
    let mut s = String::from("[");
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        let _ = write!(s, "{x}");
    }
    s.push(']');
    s
}

fn bytes_lit(txt: &str) -> String {
    ints_lit(&txt.bytes().map(i64::from).collect::<Vec<_>>())
}

fn verify_four_way_and_elf(tag: &str, src: &str) -> TestRes {
    let unit = compile_checked(&format!("{tag}.zed"), src)?;
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let res = unit.residual().ok_or("missing residual")?;
    let cfg = AotConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        output_mode: AotOutputMode::PrintResult,
        emit_dwarf: false,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &cfg,
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let mut lc = LinkConfig::new(tmp.path().join(tag));
    lc.strip = true;
    let linked = link_executable(&obj, &lc)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf)?;
    let syms = info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str));
    for sym in syms {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym.to_ascii_lowercase().contains(bad), "leaked `{sym}`");
        }
    }
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), rep.aot_canonical);
    eprintln!(
        "[parity] {tag}: {} ELF={} B",
        rep.aot_canonical, linked.size_bytes
    );
    Ok(())
}

#[test]
fn all_eleven_modules_parse_format_check_compose_and_4way_elf_parity() -> TestRes {
    let mut merged = String::new();
    for (tag, rel, deps) in MODULES {
        let src = read_zed(rel)?;
        assert!(src.lines().count() <= 500, "[{rel}] > 500 LOC");
        if deps.is_empty() {
            verify_four_way_and_elf(tag, &src)?;
        } else {
            let mut interner = Interner::new();
            let parsed =
                parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
            assert!(parsed.errors.is_empty(), "[{tag}] {:?}", parsed.errors);
            let f1 = format_source_with_mode(tag, &src, SyntaxMode::DotAssign)?;
            assert_eq!(
                f1.formatted,
                format_source_with_mode(tag, &f1.formatted, SyntaxMode::DotAssign)?.formatted
            );
            let mut composed = String::new();
            for dep in deps {
                composed.push_str(&strip_main(&read_zed(dep)?));
                composed.push('\n');
            }
            composed.push_str(&src);
            verify_four_way_and_elf(tag, &composed)?;
        }
        merged.push_str(&strip_main(&src));
        merged.push('\n');
    }
    merged.push_str(
        "main() -> int = fdoc_bench_layout(4) + rlat_bench_analyze(rlat_build_bench_graph(8)) + rplan_bench_solve(rplan_build_bench_input(8)) + rhoist_bench_pass(rhoist_build_bench_input(8)) + rpkn_bench_knapsack(rpkn_build_distinct_ports(8)) + rpool_bench_lru_churn(16);\n",
    );
    let _ = compile_checked("port_fmt_reactive_merged.zed", &merged)?;
    Ok(())
}

fn check_doc_engine_parity() -> TestRes {
    let mut rd = DocArena::new();
    let pcs = [
        "compute(",
        "alpha_param: int,",
        "beta_param: int",
        "gamma_param: int",
        ") -> int = {",
        "alpha_param + beta_param + gamma_param",
        "};",
        ",",
    ];
    let d: Vec<_> = pcs.iter().map(|s| rd.static_text(s)).collect();
    let (sl, ln, bl) = (rd.soft_line(), rd.line(), rd.blank_line());
    let d_tr = rd.if_break(d[7], rd.empty());
    let d_ar = rd.concat(&[sl, d[1], ln, d[2], d[7], ln, d[3], d_tr]);
    let d_an = rd.nest(CANON_INDENT_WIDTH, d_ar);
    let d_hc = rd.concat(&[d[0], d_an, sl, d[4]]);
    let d_hg = rd.group(d_hc);
    let d_bc = rd.concat(&[ln, d[5]]);
    let d_bn = rd.nest(CANON_INDENT_WIDTH, d_bc);
    let d_rc = rd.concat(&[d_hg, d_bn, ln, d[6], bl, bl, d[6]]);
    let d_root = rd.group(d_rc);

    let mut doc_src = strip_main(&read_zed("zed/bootstrap_full/compiler/format/doc.zed")?);
    writeln!(
        doc_src,
        "test_doc(w: int) -> Vec(int) = {{\n  r0 = fdoc_text_bytes(fdoc_new_arena(), {});",
        bytes_lit(pcs[0])
    )?;
    for (i, p) in pcs.iter().enumerate().skip(1) {
        writeln!(
            doc_src,
            "  r{i} = fdoc_text_bytes(r{}.arena, {});",
            i - 1,
            bytes_lit(p)
        )?;
    }
    doc_src.push_str(r#"  r8 = fdoc_if_break(r7.arena, r7.id, fdoc_empty_id());
  r9 = fdoc_concat(r8.arena, [fdoc_softline_id(), r1.id, fdoc_line_id(), r2.id, r7.id, fdoc_line_id(), r3.id, r8.id]);
  r10 = fdoc_nest(r9.arena, 2, r9.id); r11 = fdoc_concat(r10.arena, [r0.id, r10.id, fdoc_softline_id(), r4.id]);
  r12 = fdoc_group(r11.arena, r11.id); r13 = fdoc_concat(r12.arena, [fdoc_line_id(), r5.id]);
  r14 = fdoc_nest(r13.arena, 2, r13.id);
  r15 = fdoc_concat(r14.arena, [r12.id, r14.id, fdoc_line_id(), r6.id, fdoc_blankline_id(), fdoc_blankline_id(), r6.id]);
  r16 = fdoc_group(r15.arena, r15.id); fdoc_render(r16.arena, r16.id, w)
};
main() -> int = 0;"#);
    let mut doc_jit = JitRunner::compile("test_doc_parity.zed", &doc_src)?;
    for w in [20usize, 40, CANON_LINE_WIDTH] {
        assert_eq!(
            doc_jit.bytes_str("test_doc", &[OwnedWord::int(w as i64)])?,
            rd.render(d_root, w)
        );
    }
    Ok(())
}

fn check_prec_and_canonical_parity() -> TestRes {
    let mut pi = Interner::new();
    let cases = [
        ("5 + 1", true),
        ("5 + 1", false),
        ("-5", true),
        ("-5", false),
        ("-(5 + 1)", false),
        ("!5", false),
        ("5", true),
    ];
    let mut rust_prec = Vec::new();
    for &(s, lhs) in &cases {
        let (ar, id, errs) = parse_expr(FileId(0), s, &mut pi);
        assert!(errs.is_empty());
        rust_prec.push(i64::from(infix_operand_needs_parens(&ar, id, lhs)));
    }
    let triv =
        bytes_lit("/* outer /* inner */ end */\n\n   \"// fake /* not comment */\" // trail\n");
    let mut prec_src = strip_main(&read_zed("zed/bootstrap_full/compiler/format/prec.zed")?);
    writeln!(
        prec_src,
        "local b2i(b: bool) -> int = if b {{ 1 }} else {{ 0 }};"
    )?;
    writeln!(
        prec_src,
        "test_prec() -> Vec(int) = [b2i(fprec_infix_operand_needs_parens(true, false, 8, 5, false)), b2i(fprec_infix_operand_needs_parens(true, true, 8, 5, false)), b2i(fprec_infix_operand_needs_parens(true, false, 6, 0, true)), b2i(fprec_infix_operand_needs_parens(true, true, 6, 0, true)), b2i(fprec_infix_operand_needs_parens(true, true, 6, 0, false)), b2i(fprec_infix_operand_needs_parens(true, true, 7, 0, false)), b2i(fprec_infix_operand_needs_parens(true, false, 1, 0, false))];"
    )?;
    writeln!(
        prec_src,
        "test_triv() -> Vec(int) = {{ tr = fprec_extract_trivia({triv}, [32], [58], [0]); [tr.starts.len, tr.is_line[0] else #outOfBounds -> -1, tr.trailing_same_line[1] else #outOfBounds -> -1, b2i(fprec_has_blank_line_between(tr, 0, 32)), b2i(fprec_same_line(tr, 32, 62))] }};\nmain() -> int = 0;"
    )?;
    let mut prec_jit = JitRunner::compile("test_prec_parity.zed", &prec_src)?;
    assert_eq!(prec_jit.ints("test_prec", &[])?, rust_prec);
    assert_eq!(prec_jit.ints("test_triv", &[])?, [2, 0, 1, 1, 1]);

    let messy = "// header comment\nf(x:int,y:int)->int=((x+y)*2+((1)));\n\ng(a:int)->int={\nlocal t=(a*3);\nif t>10 {t+1} else {t-1}\n};\n";
    let rc1 = format_source_canonical_with_mode(FileId(0), messy, SyntaxMode::Legacy)?;
    assert!(rc1.changed);
    assert!(
        !format_source_canonical_with_mode(FileId(0), &rc1.formatted, SyntaxMode::Legacy)?.changed
    );
    let blk_c = "g(a: int) -> int {\n  local t = a * 3;\n  t + 1\n}\n// after block; comment with semicolon\nh(b: int) -> int = b + 2;\n";
    let rc_blk = format_source_canonical_with_mode(FileId(0), blk_c, SyntaxMode::Legacy)?;
    let (fa, fb) = ("f(x: int) -> int = x + 1;", "f(x: int) -> int = x + 2;");
    let (fs1, fs2, fs3) = (
        "f(x: int) -> int = 1;",
        "f(y: str) -> bool = 1;",
        "f(x: int) -> bool = 1;",
    );
    for (a, b) in [(fa, fb), (fs1, fs2), (fs1, fs3)] {
        assert!(matches!(
            verify_formatted_ast_equality(FileId(0), a, b),
            Err(CanonicalFormatError::AstMismatch { .. })
        ));
    }

    let (valid, broken) = ("ok(z: int) -> int = (z + 1);", "broken(x: int -> = +++ ;");
    let tree = format!("{valid}{broken}{messy}");
    let (s1, s2, s3) = (valid.len(), valid.len() + broken.len(), tree.len());
    let mut fmt_src = strip_main(&read_zed("zed/bootstrap_full/compiler/format.zed")?);
    let (bm, bb, bt, ba, bc, bbc, bs1, bs2, bs3, bu) = (
        bytes_lit(messy),
        bytes_lit(broken),
        bytes_lit(&tree),
        bytes_lit(fa),
        bytes_lit(fb),
        bytes_lit(blk_c),
        bytes_lit(fs1),
        bytes_lit(fs2),
        bytes_lit(fs3),
        bytes_lit("f(x: int) -> int { x + 1"),
    );
    writeln!(
        fmt_src,
        "test_out() -> Vec(int) = fmt_format_canonical({bm}).out;\ntest_blk() -> Vec(int) = fmt_format_canonical({bbc}).out;"
    )?;
    writeln!(
        fmt_src,
        "test_meta() -> Vec(int) = {{ r1 = fmt_format_canonical({bm}); r2 = fmt_format_canonical(r1.out); bad = fmt_format_canonical({bb}); unc = fmt_format_canonical({bu}); m = fmt_verify_ast_eq({ba}, {bc}); ms1 = fmt_verify_ast_eq({bs1}, {bs2}); ms2 = fmt_verify_ast_eq({bs1}, {bs3}); tr = fmt_format_tree({bt}, [0, {s1}, {s2}], [{s1}, {s2}, {s3}]); [r1.status, r1.changed, r2.status, r2.changed, bad.status, unc.status, m, ms1, ms2, tr.files_ok, tr.files_failed] }};\nmain() -> int = 0;"
    )?;
    let mut fmt_jit = JitRunner::compile("test_fmt_parity.zed", &fmt_src)?;
    assert_eq!(fmt_jit.bytes_str("test_out", &[])?, rc1.formatted);
    assert_eq!(fmt_jit.bytes_str("test_blk", &[])?, rc_blk.formatted);
    assert_eq!(
        fmt_jit.ints("test_meta", &[])?,
        [0, 1, 0, 0, 1, 1, 3, 3, 3, 2, 1]
    );
    Ok(())
}

#[test]
fn live_rust_vs_zed_canonical_formatter_parity() -> TestRes {
    check_doc_engine_parity()?;
    check_prec_and_canonical_parity()
}

#[test]
fn live_rust_vs_zed_reactive_planner_and_hoister_parity() -> TestRes {
    let (zir, spec, hp_ref, hp_lz) = build_rich_zir()?;
    let nl = zir.nodes.len();
    let driver = serialize_zir_driver(&zir, &spec, &hp_ref)?;
    let mut jit = JitRunner::compile("test_reactive_hoist_parity.zed", &driver)?;

    let profs = [
        (0i64, ReactivityProfile::tiny()),
        (1, ReactivityProfile::balanced()),
        (2, ReactivityProfile::throughput()),
        (3, ReactivityProfile::playground()),
    ];
    for (pid, prof) in profs {
        let rp = plan_reactivity(&zir, &spec, &prof)?;
        let mut exp = Vec::with_capacity(nl * 3 + 3);
        for i in 0..nl {
            exp.extend([
                enc_stratum(rp.node_strata[i]),
                enc_act(rp.node_actions[i]),
                enc_reason(rp.remarks[i].reason),
            ]);
        }
        exp.extend([
            rp.compile_work_used as i64,
            rp.lut_bytes_used as i64,
            rp.memo_bytes_used as i64,
        ]);
        assert_eq!(
            jit.ints("run_plan", &[OwnedWord::int(pid)])?,
            exp,
            "profile {pid}"
        );
    }

    for (lg, hp) in [(0i64, &hp_ref), (1, &hp_lz)] {
        let rh = hoist_invariant_subgraphs(&zir, hp)?.report;
        let mut eh = vec![
            rh.hoisted_init_once as i64,
            rh.hoisted_loop_invariant as i64,
            rh.witnesses.len() as i64,
            rh.refusals.len() as i64,
            rh.lazy_guarded_nodes.len() as i64,
        ];
        for w in &rh.witnesses {
            eh.extend([
                i64::from(w.node.0),
                i64::from(w.to_region.0),
                w.remapped_inputs as i64,
            ]);
        }
        let mut r_refs: Vec<_> = rh
            .refusals
            .iter()
            .map(|r| (i64::from(r.node.0), r.reason as i64))
            .collect();
        r_refs.sort_unstable();
        let zh = jit.ints("run_hoist", &[OwnedWord::int(lg)])?;
        assert_eq!(&zh[..eh.len()], &eh[..]);
        let mut z_refs: Vec<_> = zh[eh.len()..]
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&[a, b]| (a, b))
            .collect();
        z_refs.sort_unstable();
        assert_eq!(z_refs, r_refs);
    }
    Ok(())
}

#[test]
fn live_rust_vs_zed_reactive_dag_runtime_parity() -> TestRes {
    let (rust_seq, rust_euc) = rust_reactive_dag_trace()?;
    let rust_edges = rust_rdag_edge_parity()?;
    let zed_src = format!(
        "{}\n{}\n{}\n{}",
        strip_main(&read_zed("zed/bootstrap_full/rt/reactive_dag/memo.zed")?),
        strip_main(&read_zed("zed/bootstrap_full/rt/reactive_dag/topo.zed")?),
        strip_main(&read_zed("zed/bootstrap_full/rt/reactive_dag.zed")?),
        r#"test_waves() -> Vec(int) = {
  sp = RdagSpec(n_len: 10, node_id: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], stratum: [0, 0, 0, 1, 1, 2, 2, 2, 2, 2], action: [0, 0, 0, 2, 2, 4, 1, 4, 3, 4], max_entries: [0, 0, 0, 0, 0, 0, 0, 0, 16, 0], op: [0, 0, 7, 3, 5, 3, 4, 5, 22, 21], imm: [10, 5, 0, 0, 0, 1, 0, 0, 500, 0], lut_s: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], lut_l: [0, 0, 0, 0, 0, 0, 4, 0, 0, 0], lut_data: [100, 200, 300, 900], in_s: [0, 0, 0, 2, 2, 4, 4, 5, 7, 8], in_l: [0, 0, 2, 0, 2, 0, 1, 2, 1, 3], inputs: [0, 1, 3, 2, 5, 4, 6, 7, 8, 2, 0], is_untrusted: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], is_secret: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], outputs: [7, 9], memo_budget_bytes: 4194304, max_untrusted_entries: 1024, entry_overhead_bytes: 80);
  w0 = rdag_eval_wave(rdag_compile(sp), [0, 1], [1, 1], [7, 0]); w1 = rdag_eval_wave(w0.state, [1], [1], [1]);
  w2 = rdag_eval_wave(w1.state, [1], [1], [3]); w3 = rdag_eval_wave(w2.state, [0], [1], [99]);
  [w0.out_vals[0] else #outOfBounds -> -1, w0.out_vals[1] else #outOfBounds -> -1, w0.static_folded, w0.init_once_computed, w0.init_once_reused, w0.hot_visited, w0.early_cutoffs, w0.recomputed, w1.out_vals[0] else #outOfBounds -> -1, w1.out_vals[1] else #outOfBounds -> -1, w1.static_folded, w1.init_once_computed, w1.init_once_reused, w1.hot_visited, w1.early_cutoffs, w1.recomputed, w2.out_vals[0] else #outOfBounds -> -1, w2.out_vals[1] else #outOfBounds -> -1, w2.static_folded, w2.init_once_computed, w2.init_once_reused, w2.hot_visited, w2.early_cutoffs, w2.recomputed, w3.err]
};
test_edges() -> Vec(int) = {
  sp1 = RdagSpec(n_len: 5, node_id: [0, 1, 2, 3, 4], stratum: [1, 2, 2, 2, 2], action: [2, 4, 4, 4, 4], max_entries: [0, 0, 0, 0, 0], op: [3, 3, 3, 5, 5], imm: [100, 40, 40, 0, 0], lut_s: [0, 0, 0, 0, 0], lut_l: [0, 0, 0, 0, 0], lut_data: [], in_s: [0, 0, 0, 0, 2], in_l: [0, 0, 0, 2, 2], inputs: [1, 2, 3, 0], is_untrusted: [0, 0, 0, 0, 0], is_secret: [0, 0, 0, 0, 0], outputs: [4], memo_budget_bytes: 4096, max_untrusted_entries: 16, entry_overhead_bytes: 80);
  a0 = rdag_eval_wave(rdag_compile(sp1), [100, 40], [1, 1], [5, 10]);
  a1 = rdag_eval_wave(a0.state, [40], [1], [12]);
  a2 = rdag_eval_wave(a1.state, [100], [1], [9]);
  sp2 = RdagSpec(n_len: 4, node_id: [0, 1, 2, 3], stratum: [2, 2, 2, 2], action: [4, 4, 3, 3], max_entries: [0, 0, 4, 4], op: [3, 3, 5, 5], imm: [40, 41, 0, 0], lut_s: [0, 0, 0, 0], lut_l: [0, 0, 0, 0], lut_data: [], in_s: [0, 0, 0, 2], in_l: [0, 0, 2, 2], inputs: [0, 0, 1, 2], is_untrusted: [0, 0, 0, 1], is_secret: [0, 0, 0, 0], outputs: [2, 3], memo_budget_bytes: 160, max_untrusted_entries: 4, entry_overhead_bytes: 80);
  m0 = rdag_eval_wave(rdag_compile(sp2), [40, 41], [1, 1], [10, 20]);
  m1 = rdag_eval_wave(m0.state, [40], [1], [11]);
  m2 = rdag_eval_wave(m1.state, [40], [1], [10]);
  [a0.out_vals[0] else #outOfBounds -> -1, a1.out_vals[0] else #outOfBounds -> -1, if a2.err == 7 { 1 } else { 0 }, m1.memo_evictions, m2.memo_hits]
};
test_euc() -> Vec(int) = { xs = [-7, -7, 7, 7, -6, 13]; ys = [3, -3, -3, 0, -3, 5]; loop i { initial .o: Vec(int) = []; while i < 6; q = rdag_div_euclid(xs[i] else #outOfBounds -> 0, ys[i] else #outOfBounds -> 0); r = rdag_rem_euclid(xs[i] else #outOfBounds -> 0, ys[i] else #outOfBounds -> 0); o' = o.push(q.tag).push(q.data).push(r.tag).push(r.data); }.o };
test_guards() -> Vec(int) = [
  rdag_compile(RdagSpec(n_len: 1, node_id: [0], stratum: [2], action: [3], max_entries: [8], op: [0], imm: [1], lut_s: [0], lut_l: [0], lut_data: [], in_s: [0], in_l: [0], inputs: [], is_untrusted: [0], is_secret: [1], outputs: [0], memo_budget_bytes: 1024, max_untrusted_entries: 8, entry_overhead_bytes: 80)).err,
  rdag_compile(RdagSpec(n_len: 2, node_id: [0, 1], stratum: [2, 2], action: [4, 4], max_entries: [0, 0], op: [5, 5], imm: [0, 0], lut_s: [0, 0], lut_l: [0, 0], lut_data: [], in_s: [0, 2], in_l: [2, 2], inputs: [1, 1, 0, 0], is_untrusted: [0, 0], is_secret: [0, 0], outputs: [0], memo_budget_bytes: 1024, max_untrusted_entries: 8, entry_overhead_bytes: 80)).err,
];
main() -> int = 0;"#,
    );
    let mut jit = JitRunner::compile("test_rdag_parity.zed", &zed_src)?;
    let zw = jit.ints("test_waves", &[])?;
    assert_eq!(&zw[..rust_seq.len()], &rust_seq[..]);
    assert_eq!(zw[rust_seq.len()], 7);
    assert_eq!(jit.ints("test_edges", &[])?, rust_edges);
    assert_eq!(jit.ints("test_euc", &[])?, rust_euc);
    assert_eq!(jit.ints("test_guards", &[])?, [5, 4]);
    Ok(())
}

fn mk_cand(
    ids: (u32, u32),
    ver: bool,
    ss: PSt,
    sf: PS,
    costs: (u64, u64, u64),
) -> PortSiteCandidate {
    PortSiteCandidate {
        site_id: SiteId(ids.0),
        port_id: PortId(ids.1),
        adapter_verified: ver,
        static_stratum: ss,
        dynamic_stratum: PSt::WaveReactive(0),
        hot_stratum: PSt::HotTransient,
        safety: sf,
        expected_waves: 64,
        change_prob_ppm: 500_000,
        cost_immediate: costs.0,
        cost_retain: costs.1,
        cost_patch: 30,
        cost_invoke: 15,
        resource_cost: costs.2,
    }
}

fn dom_node(w: i64, h: i64, sh: u64) -> DomStaticNode {
    DomStaticNode {
        tag_id: 1,
        base_width: w,
        base_height: h,
        style_hash: sh,
    }
}

fn check_retained_pool_parity() -> TestRes {
    let (sec, li0) = (PS::SecretOrCryptosafe, PSt::LoopInvariant(0));
    let cands = vec![
        mk_cand((1, 1), true, PSt::Static, PS::Clean, (800, 400, 512)),
        mk_cand((2, 1), true, PSt::InitOnce, sec, (900, 200, 128)),
        mk_cand((3, 1), false, PSt::Static, PS::Clean, (800, 100, 128)),
        mk_cand((4, 1), true, li0, PS::Untrusted, (1200, 300, 768)),
        mk_cand(
            (5, 2),
            true,
            PSt::WaveReactive(0),
            PS::Clean,
            (800, 100, 128),
        ),
    ];
    let pool_src = format!(
        "{}\n{}\n{}",
        strip_main(&read_zed(
            "zed/bootstrap_full/rt/retained_port/planner.zed"
        )?),
        strip_main(&read_zed("zed/bootstrap_full/rt/retained_port/pool.zed")?),
        r#"mk_c(s: int, p: int, v: int, st: int, sf: int, ci: int, cr: int, rc: int) -> RpknCand = RpknCand(site_id: s, port_id: p, adapter_verified: v, static_stratum: rpkn_stratum(st, 0), dynamic_stratum: rpkn_stratum(3, 0), hot_stratum: rpkn_stratum(4, 0), safety: sf, expected_waves: 64, change_prob_ppm: 500000, cost_immediate: ci, cost_retain: cr, cost_patch: 30, cost_invoke: 15, resource_cost: rc);
test_rule6(pid: int) -> Vec(int) = { cs = [mk_c(1, 1, 1, 0, 0, 800, 400, 512), mk_c(2, 1, 1, 1, 2, 900, 200, 128), mk_c(3, 1, 0, 0, 0, 800, 100, 128), mk_c(4, 1, 1, 2, 1, 1200, 300, 768), mk_c(5, 2, 1, 3, 0, 800, 100, 128)]; pl = rpkn_plan_retention(cs, rpkn_profile_by_id(pid)); (loop i { initial .o: Vec(int) = []; while i < 5; o' = o.push(pl.actions[i] else #outOfBounds -> -1).push(pl.rejects[i] else #outOfBounds -> -1).push(pl.net_saved[i] else #outOfBounds -> -1).push(pl.res_alloc[i] else #outOfBounds -> -1); }.o).push(pl.total_resources).push(pl.retained_count) };
test_lru() -> Vec(int) = { p0 = rpool_new(RpoolProfile(kind: 4, port_resource_budget: 200, mem_weight: 1, max_untrusted_handles: 1)); d1 = rpool_dispatch(p0, 10, 1, 100, 0, 0, 1); d2 = rpool_dispatch(d1.pool, 10, 1, 100, 0, 0, 1); d3 = rpool_dispatch(d2.pool, 20, 2, 100, 0, 0, 1); d4 = rpool_dispatch(d3.pool, 30, 3, 100, 0, 0, 1); d5 = rpool_dispatch(d4.pool, 40, 4, 100, 2, 0, 1); fin = rpool_release_all(d5.pool); [d1.kind, d2.kind, d3.kind, d4.kind, d5.kind, fin.evict_cnt, fin.cutoff_cnt, fin.imm_cnt, fin.live_cnt, rpool_retain_secret_check(2)] };
test_no_pre_evict() -> Vec(int) = { p0 = rpool_new(RpoolProfile(kind: 4, port_resource_budget: 304, mem_weight: 1, max_untrusted_handles: 4)); d1 = rpool_dispatch(p0, 1, 1, 160, 0, 0, 1); d2 = rpool_dispatch(d1.pool, 2, 1, 64, 1, 0, 1); d3 = rpool_dispatch(d2.pool, 3, 1, 64, 1, 0, 1); d4 = rpool_dispatch(d3.pool, 4, 1, 160, 1, 0, 1); d5 = rpool_dispatch(d4.pool, 2, 1, 64, 1, 0, 1); d6 = rpool_dispatch(d5.pool, 3, 1, 64, 1, 0, 1); fin = rpool_release_all(d6.pool); [d4.kind, d4.pool.evict_cnt, d5.kind, d6.kind, fin.live_cnt] };
main() -> int = 0;"#,
    );
    let mut pool_jit = JitRunner::compile("test_rpool_parity.zed", &pool_src)?;
    let profs = [
        (0i64, PP::tiny()),
        (1, PP::balanced()),
        (2, PP::throughput()),
        (3, PP::playground()),
    ];
    for (pid, prof) in profs {
        let rp = plan_port_retention(&cands, prof);
        let mut exp = Vec::new();
        for d in &rp.decisions {
            let act = match d.action {
                PA::RetainPortStatic => 0,
                PA::RetainPortInitOnce => 1,
                PA::RetainPortLoop(_) => 2,
                PA::SubmitImmediate => 3,
            };
            exp.extend([
                act,
                d.reject_reason.map_or(0, |r| r as i64 + 1),
                d.net_cycles_saved as i64,
                d.resources_allocated as i64,
            ]);
        }
        exp.extend([
            rp.total_resources_allocated as i64,
            rp.retained_site_count as i64,
        ]);
        assert_eq!(pool_jit.ints("test_rule6", &[OwnedWord::int(pid)])?, exp);
    }

    let mut rpool = RetainedHandlePool::new(DomPortAdapter::new(PortId(1)), PP::custom(200, 1, 1));
    let mk_t = |template_id| DomTemplate {
        template_id,
        static_nodes: vec![dom_node(10, 5, 0); 2],
    };
    let (ta, tb, tc) = (mk_t(10), mk_t(20), mk_t(30));
    let da = DomDynamicAttrs {
        theme_scale: 2,
        scroll_offset: 10,
        visible_flags: 7,
    };
    let hc = DomHotCursor {
        cursor_x: 15,
        cursor_y: 9,
        hover_slot: 3,
    };
    for (tpl, sf, want) in [
        (&ta, PS::Clean, WDK::RetainedMiss),
        (&ta, PS::Clean, WDK::RetainedHitEarlyCutoff),
        (&tb, PS::Clean, WDK::RetainedMiss),
        (&tc, PS::Clean, WDK::RetainedMiss),
        (&tc, sec, WDK::Immediate),
    ] {
        assert_eq!(
            rpool
                .dispatch_wave(tpl, &da, &hc, sf, PA::RetainPortStatic)?
                .kind,
            want
        );
    }
    assert!(matches!(
        rpool.retain_init_once(&ta, sec),
        Err(RetainedPortError::SecretRetentionForbidden)
    ));
    let _ = rpool.release_all()?;
    assert_eq!(rpool.live_handles(), 0);
    let st = rpool.stats();
    assert_eq!(
        pool_jit.ints("test_lru", &[])?,
        [
            1,
            3,
            1,
            1,
            0,
            st.eviction_count as i64,
            st.early_cutoff_skips as i64,
            st.immediate_count as i64,
            0,
            1,
        ]
    );
    // Unadmittable #untrusted dispatch must fail to Immediate with 0 evictions (no pre-eviction).
    let mut rp2 = RetainedHandlePool::new(DomPortAdapter::new(PortId(1)), PP::custom(304, 1, 4));
    let tt = DomTemplate {
        template_id: 1,
        static_nodes: vec![dom_node(10, 5, 0); 6],
    };
    let tu1 = DomTemplate {
        template_id: 2,
        static_nodes: vec![],
    };
    let tu2 = DomTemplate {
        template_id: 3,
        static_nodes: vec![],
    };
    let tbig = DomTemplate {
        template_id: 4,
        static_nodes: vec![dom_node(10, 5, 0); 6],
    };
    let _ = rp2.dispatch_wave(&tt, &da, &hc, PS::Clean, PA::RetainPortStatic)?;
    let _ = rp2.dispatch_wave(&tu1, &da, &hc, PS::Untrusted, PA::RetainPortStatic)?;
    let _ = rp2.dispatch_wave(&tu2, &da, &hc, PS::Untrusted, PA::RetainPortStatic)?;
    let d_big = rp2.dispatch_wave(&tbig, &da, &hc, PS::Untrusted, PA::RetainPortStatic)?;
    assert_eq!(d_big.kind, WDK::Immediate);
    assert_eq!(rp2.stats().eviction_count, 0);
    assert_eq!(
        rp2.dispatch_wave(&tu1, &da, &hc, PS::Untrusted, PA::RetainPortStatic)?
            .kind,
        WDK::RetainedHitEarlyCutoff
    );
    assert_eq!(
        rp2.dispatch_wave(&tu2, &da, &hc, PS::Untrusted, PA::RetainPortStatic)?
            .kind,
        WDK::RetainedHitEarlyCutoff
    );
    let _ = rp2.release_all()?;
    assert_eq!(rp2.live_handles(), 0);
    assert_eq!(pool_jit.ints("test_no_pre_evict", &[])?, [0, 0, 3, 3, 0]);
    Ok(())
}

fn check_port_adapters_commutation_parity() -> TestRes {
    let dt = DomTemplate {
        template_id: 1,
        static_nodes: (0..16)
            .map(|i| dom_node(10 + (i % 8), 6 + (i % 4), (i * 13) as u64))
            .collect(),
    };
    let gm = GpuShaderMesh {
        shader_id: 2,
        vertices: (0..16).map(|i| [i + 1, (i % 9) - 4, (i % 5) + 2]).collect(),
    };
    let sa = SqlQueryAst {
        table_id: 3,
        column_weights: (0..16).map(|i| (i % 7) + 1).collect(),
        base_offset: 5,
    };
    let d_d = DomDynamicAttrs {
        theme_scale: 3,
        scroll_offset: 12,
        visible_flags: 7,
    };
    let hc = DomHotCursor {
        cursor_x: 15,
        cursor_y: 9,
        hover_slot: 3,
    };
    let g_u = GpuUniforms {
        scale_xyz: [2, 3, 4],
        translate_xyz: [10, -5, 1],
        material_id: 9,
    };
    let g_h = GpuHotParticles {
        particle_seed: 77,
        particle_count: 8,
        frame_tick: 12,
    };
    let s_f = SqlFilterParams {
        min_key: 4,
        max_key: 25,
        multiplier: 3,
    };
    let s_h = SqlHotCursor {
        limit: 10,
        offset: 2,
        page_token: 99,
    };
    let d_imm = DomPortAdapter::new(PortId(1)).submit_immediate(&dt, &d_d, &hc)?;
    let g_imm = GpuPortAdapter::new(PortId(2)).submit_immediate(&gm, &g_u, &g_h)?;
    let s_imm = SqlPortAdapter::new(PortId(3)).submit_immediate(&sa, &s_f, &s_h)?;

    let port_src = format!(
        "{}\n{}",
        strip_main(&read_zed("zed/bootstrap_full/rt/retained_port.zed")?),
        r#"test_comm() -> Vec(int) = {
  fx = rport_build_o1_fixture(16);
  gen = loop i { initial .dt: Vec(int) = []; initial .dw: Vec(int) = []; initial .dh: Vec(int) = []; initial .ds: Vec(int) = []; initial .gx: Vec(int) = []; initial .gy: Vec(int) = []; initial .gz: Vec(int) = []; initial .sw: Vec(int) = []; while i < 16; dt' = dt.push(1); dw' = dw.push(10 + (i mod 8)); dh' = dh.push(6 + (i mod 4)); ds' = ds.push(i * 13); gx' = gx.push(i + 1); gy' = gy.push((i mod 9) - 4); gz' = gz.push((i mod 5) + 2); sw' = sw.push((i mod 7) + 1); };
  dr = rport_dom_invoke(rport_dom_patch(fx.dom, 3, 12, 7), 15, 9, 3); di = rport_dom_immediate(1, gen.dt, gen.dw, gen.dh, gen.ds, 3, 12, 7, 15, 9, 3);
  gr = rport_gpu_invoke(rport_gpu_patch(fx.gpu, 2, 3, 4, 10, -5, 1, 9), 77, 8, 12); gi = rport_gpu_immediate(2, gen.gx, gen.gy, gen.gz, 2, 3, 4, 10, -5, 1, 9, 77, 8, 12);
  sr = rport_sql_invoke(rport_sql_patch(fx.sql, 4, 25, 3), 10, 2, 99); si = rport_sql_immediate(3, gen.sw, 5, 4, 25, 3, 10, 2, 99);
  comm = if dr.viewport_area == di.viewport_area && dr.hit_node == di.hit_node && dr.layout_checksum == di.layout_checksum && gr.tx_sum == gi.tx_sum && gr.ty_sum == gi.ty_sum && gr.tz_sum == gi.tz_sum && gr.draw_checksum == gi.draw_checksum && sr.row_count == si.row_count && sr.aggregate_score == si.aggregate_score && sr.plan_checksum == si.plan_checksum { 1 } else { 0 };
  [comm, dr.viewport_area, dr.hit_node, dr.layout_checksum, gr.tx_sum, gr.ty_sum, gr.tz_sum, gr.draw_checksum, sr.row_count, sr.aggregate_score, sr.plan_checksum]
};
main() -> int = 0;"#,
    );
    let mut port_jit = JitRunner::compile("test_rport_parity.zed", &port_src)?;
    let [gx, gy, gz] = g_imm.transformed_sum;
    assert_eq!(
        port_jit.ints("test_comm", &[])?,
        [
            1,
            d_imm.viewport_area,
            i64::from(d_imm.hit_node),
            d_imm.layout_checksum as i64,
            gx,
            gy,
            gz,
            g_imm.draw_checksum as i64,
            i64::from(s_imm.row_count),
            s_imm.aggregate_score,
            s_imm.plan_checksum as i64,
        ]
    );
    Ok(())
}

#[test]
fn live_rust_vs_zed_retained_port_parity() -> TestRes {
    check_retained_pool_parity()?;
    check_port_adapters_commutation_parity()
}
