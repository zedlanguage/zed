//! Pre-retirement closure audit, lockstep parity, 4-way `< 1 MB` stripped ELF parity,
//! Core-0 Hardware-PMU `1x -> 8x` scaling, and fail-closed negative controls for `zed/bootstrap/**`.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::{cell::RefCell, error::Error, fs, hint::black_box, mem, process::Command};
use zed_benchkit::{BenchError as BE, BytesExpectation as BExp, WorkExpectation as WExp, *};
use zed_check::{CheckConfig, check_module_source_with_config as check_mod};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST as DENY, ffi_call::extract_elf_rpaths, *};
use zed_driver::{SyntaxMode as SM, *};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT as STK, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{
    ast::{Decl, Expr, StructField, UnaryOp},
    parse_module_with_mode,
};
use zed_verify::{Grade, verify_trace_order_cert};
use zed_zir::{NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T> = Result<T, Box<dyn Error>>;
type JitOut = Res<(JitModule, zed_zir::FuncId, CompiledUnit)>;
static SEQ: AtomicU64 = AtomicU64::new(0);
const H64: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const FILES_LIST: &str = "ddc.zed ddc/elf_audit.zed equiv_scale_bench.zed fixpoint.zed \
    manifest.zed post_extract_verify.zed stage1.zed stage1/backend.zed \
    stage1/frontend.zed stage1/manifest.zed stage1/report.zed";

fn bdir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/bootstrap")
}
fn join_z(spec: &str) -> Res<String> {
    let mut out = String::new();
    for (i, r) in spec.split_whitespace().enumerate() {
        for l in fs::read_to_string(bdir().join(r))?.lines() {
            if i == 0 || !l.trim_start().starts_with("//!") {
                out.push_str(l);
                out.push('\n');
            }
        }
    }
    Ok(out)
}
fn mk_tmp(t: &str) -> Res<PathBuf> {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zed_bc_{t}_{}_{n}", std::process::id()));
    fs::create_dir_all(&d)?;
    Ok(fs::canonicalize(&d)?)
}
fn line_at(s: &str, off: usize) -> usize {
    let bs = &s.as_bytes()[..off.min(s.len())];
    bs.iter().fold(1, |n, &b| n + usize::from(b == b'\n'))
}

fn audit_hygiene(t: &str, s: &str) -> Result<(), String> {
    let st = ["todo", "fixme", "stub", "placeholder", "unimplemented"];
    let stub = s
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|w| st.contains(&w.to_ascii_lowercase().as_str()));
    let mut intr = Interner::new();
    let p = parse_module_with_mode(FileId(0), s, &mut intr, SM::DotAssign);
    let bad = s.lines().count() > 500
        || s.lines().any(|l| l.chars().count() > 110)
        || s.contains(&[".", "filter("].concat())
        || s.contains("->?")
        || stub
        || !p.errors.is_empty();
    if bad {
        return Err(t.into());
    }
    let (a, mut prev) = (&p.arena, None::<usize>);
    let is_int = |e| matches!(a.expr(e), Some(Expr::Int(_)));
    for &(mut id) in &p.top_decls {
        let sp = a.decl_span(id).ok_or_else(|| t.to_string())?;
        if matches!(a.decl(id), Some(Decl::Import { .. })) {
            if prev.is_some_and(|pe| line_at(s, sp.start.0 as usize) > pe + 1) {
                return Err(t.into());
            }
            prev = Some(line_at(s, sp.end.0.saturating_sub(1) as usize));
            continue;
        }
        prev = None;
        while let Some(Decl::Annotated { decl, .. }) = a.decl(id) {
            id = *decl;
        }
        let sp = a.decl_span(id).ok_or_else(|| t.to_string())?;
        let bad = match a.decl(id) {
            Some(Decl::Function { .. } | Decl::Method { .. }) => {
                let l0 = line_at(s, sp.start.0 as usize);
                line_at(s, sp.end.0.saturating_sub(1) as usize).saturating_sub(l0) >= 80
            }
            Some(Decl::Struct { fields, .. }) => fields.iter().any(|x| {
                matches!(
                    x,
                    StructField::Typed {
                        default: Some(_),
                        ..
                    }
                )
            }),
            Some(Decl::Bind { value, .. }) => {
                is_int(*value)
                    || matches!(a.expr(*value), Some(Expr::Unary { op: UnaryOp::Neg, operand }) if is_int(*operand))
            }
            _ => false,
        };
        if bad {
            return Err(t.into());
        }
    }
    Ok(())
}

fn jit_of(tag: &str, src: &str, entry: &str, zm: bool) -> JitOut {
    let u = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SM::DotAssign,
    )?;
    if u.has_errors() || u.diagnostics.warning_count() > 0 {
        return Err(u.render_diagnostics(DiagFormat::Plain).into());
    }
    let r = u.residual().ok_or("no res")?;
    let m = &r.residual_module;
    let is_ok =
        |n: &zed_zir::Node| !matches!(n.kind, NodeKind::Prim(PrimOp::MapMake | PrimOp::MapGet));
    assert!(!zm || m.nodes.values().all(is_ok), "[{tag}] residual map");
    let fid = m
        .funcs
        .iter_enumerated()
        .find_map(|(i, f)| (u.interner.resolve(f.name) == Some(entry)).then_some(i))
        .ok_or("no fn")?;
    let jc = JitConfig {
        atoms: u.atoms,
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    Ok((JitModule::compile(m, &r.residual_rc_plan, jc)?, fid, u))
}

fn verify_elf_bin(path: &Path, want: &str) -> Res<Vec<u8>> {
    let elf = fs::read(path)?;
    let lim = Some(MAX_STANDALONE_AOT_BYTES);
    assert_eq!(check_standalone_elf(&elf, DENY, lim)?.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    let run = Command::new(path)
        .env_clear()
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == want);
    Ok(elf)
}

fn four_way(src: &str, tag: &str, exp: i64) -> Res<Vec<u8>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), SM::DotAssign)?;
    let w = format!("int:{exp}");
    assert!(rep.max_check_executions == 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!([&rep.kernel_canonical, &rep.jit_pre_pe_canonical], [&w, &w]);
    assert_eq!([&rep.jit_post_pe_canonical, &rep.aot_canonical], [&w, &w]);
    let (jit, fid, u) = jit_of(tag, src, "main", false)?;
    match verify_compiled_trace_order(&u, false) {
        Ok(v) => assert_eq!(v.grade, Grade::Proved),
        Err(e) if e.to_string().contains("uncertified call-graph SCC") => {}
        Err(e) => return Err(e.into()),
    }
    let mut ctx = RtContext::new(STK);
    let out = jit.call_func_owned(fid, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(exp));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    let td = mk_tmp(tag)?;
    let built = build_aot(&u, &BuildConfig::new(td.join("aot")))?;
    let elf = verify_elf_bin(&built.binary.path, &w)?;
    let _ = fs::remove_dir_all(&td);
    eprintln!("[4way:{tag}] aot={}B debug=0 rpaths=0 out={w}", elf.len());
    Ok(elf)
}

struct Fx(RefCell<RtContext>, OwnedWord, i64);
impl Drop for Fx {
    fn drop(&mut self) {
        let w = mem::replace(&mut self.1, OwnedWord::int(0));
        let mut c = self.0.borrow_mut();
        let _ = c.heap.release(w);
        assert_eq!(c.heap.live_objects(), 0);
    }
}

fn sc(nm: &str, n0: usize, s: &str, pf: (&str, &str), ex: fn(usize) -> i64) -> Res<ScalingReport> {
    let (jit, fid, u) = jit_of(nm, s, pf.1, nm == "cm_zero")?;
    let ps = (!pf.0.is_empty())
        .then(|| u.interner.get(pf.0).ok_or("no prep"))
        .transpose()?;
    let setup = |n: usize| {
        let (mut c, nw) = (RtContext::new(STK), OwnedWord::int(n as i64));
        let a = match ps {
            Some(sym) => jit
                .call_by_name_owned(sym, &mut c, &[&nw])
                .unwrap_or(OwnedWord::int(0)),
            None => nw,
        };
        Fx(RefCell::new(c), a, ex(n))
    };
    let run = |fx: &Fx| {
        let mut c = fx.0.borrow_mut();
        let base = c.heap.live_objects();
        let o = jit
            .call_func_owned(fid, &mut c, &[&fx.1])
            .unwrap_or(OwnedWord::int(-9));
        let v = o.as_int().unwrap_or(-9);
        let _ = c.heap.release(o);
        assert_eq!((v, c.heap.live_objects()), (fx.2, base));
        black_box(v)
    };
    Ok(check_scaling(nm, n0, 5, setup, run)?)
}

fn p7(bs: &[u8]) -> String {
    let mut ws = vec![bs.len().to_string()];
    for ch in bs.chunks(7) {
        let w = ch
            .iter()
            .enumerate()
            .fold(0u64, |a, (j, &b)| a | (u64::from(b) << (8 * j)));
        ws.push(w.to_string());
    }
    format!("s1_unpack_bytes7([{}])", ws.join(", "))
}

fn check_elf_jit(elf: Vec<u8>) -> Res<()> {
    let ea = "ac(b: Bytes) -> int = {\n  r = ddc_audit_elf64_image(b);\n\
              if r.ok then 1000 else -r.error_code\n};\n";
    let src = format!("{}\n{ea}", join_z("ddc/elf_audit.zed")?);
    let (jit, fid, _) = jit_of("jit_ea", &src, "ac", false)?;
    let mut rwx = elf.clone();
    let ph = u64::from_le_bytes(rwx[32..40].try_into()?) as usize;
    let pe = u16::from_le_bytes([rwx[54], rwx[55]]) as usize;
    for i in 0..u16::from_le_bytes([rwx[56], rwx[57]]) as usize {
        let o = ph + i * pe;
        if u32::from_le_bytes([rwx[o], rwx[o + 1], rwx[o + 2], rwx[o + 3]]) == 1 {
            rwx[o + 4] = 7;
            break;
        }
    }
    let mut ctx = RtContext::new(STK);
    for (img, want) in [(elf, 1000), (rwx, -2)] {
        let w = kernel_to_word(&mut ctx, &Value::Bytes(img))?;
        let o = jit.call_func_owned(fid, &mut ctx, &[&w])?;
        assert_eq!(o.as_int(), Some(want));
        ctx.heap.release(o)?;
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn test_01_bootstrap_full_closure_hygiene_docs_and_certs() -> Res<()> {
    let mut disc = discover_zed_files(&bdir())?;
    disc.sort();
    for r in FILES_LIST.split_whitespace() {
        assert!(disc.contains(&bdir().join(r)), "missing {r}");
    }
    for path in &disc {
        let rel = path.strip_prefix(bdir()).unwrap_or(path).to_string_lossy();
        let src = fs::read_to_string(path)?;
        audit_hygiene(&rel, &src)?;
        let mut intr = Interner::new();
        let (p, r, ty) = check_mod(FileId(0), &src, &mut intr, CheckConfig::DOT_ASSIGN);
        let errs = ty.diags.error_count() + ty.diags.warning_count();
        assert!(p.errors.is_empty() && r.errors.is_empty() && errs == 0);
        let f1 = format_source_verified_with_mode(&rel, &src, SM::DotAssign)?;
        let f2 = format_source_verified_with_mode(&rel, &f1.formatted, SM::DotAssign)?;
        assert!(!f1.changed && !f2.changed);
    }
    let dc = DocSiteConfig {
        syntax_mode: SM::DotAssign,
        document_private: false,
        strict_links: true,
    };
    let drep = verify_doc_workspace(&extract_doc_workspace(&bdir(), dc)?, SM::DotAssign)?;
    assert!(drep.modules >= 11 && drep.errors.is_empty());
    let s1 = join_z("stage1.zed")? + "\nmain() -> int = s1_expected_tcb_premises();\n";
    let (_, _, u) = jit_of("s1_cert", &s1, "main", false)?;
    assert_eq!(verify_compiled_trace_order(&u, true)?.grade, Grade::Proved);
    let mut bad = u.trace_order_cert.clone().ok_or("no cert")?;
    bad.module_alpha_hash = Hasher::with_domain("tamper").finish();
    let rm = &u.residual().ok_or("no res")?.residual_module;
    assert!(verify_trace_order_cert(rm, &bad, &u.interner).is_err());
    let b82: String = (0..82).map(|i| format!("  v{i} = x + {i};\n")).collect();
    let f82 = format!("f(x: int) -> int {{\n{b82}  v81\n}}\n");
    for s in [
        "import a;\n\nimport b;\nf() -> int = 1;\n",
        "K = 7;\nf() -> int = K;\n",
        "struct S { x: int = 0 }\n",
        &f82,
    ] {
        assert!(audit_hygiene("neg", s).is_err());
    }
    let bm = extract_doc_module_source("z", "z.b", "b.zed", "/// [no_sym]\nf() -> int = 1;\n", dc)?;
    let br = verify_doc_workspace(&DocWorkspace::from_modules(vec![bm]), SM::DotAssign)?;
    let ul = DocIssueKind::UnresolvedLink;
    assert!(br.errors.iter().any(|e| e.kind == ul));
    Ok(())
}

#[test]
fn test_02_self_compilation_readiness_and_workspace_build() -> Res<()> {
    let td = mk_tmp("ws")?;
    let ds = "f( x : int ) -> int = x +  1;\n";
    assert!(format_source_verified_with_mode("d", ds, SM::DotAssign)?.changed);
    let pkg = td.join("pkg");
    fs::create_dir_all(pkg.join("boot"))?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    for f in ["stage1.zed", "ddc.zed", "fixpoint.zed"] {
        fs::write(pkg.join("boot").join(f), join_z(f)?)?;
    }
    let ws = format!(
        "import boot.ddc.{{ddc_is_hex64}};\nimport boot.fixpoint.{{fp_is_hex64}};\n\
         import boot.stage1.{{s1_expected_tcb_premises, s1_o1_release_probe}};\n\n\
         main() -> int {{\n  h = \"{H64}\".bytes();\n\
           ok = ddc_is_hex64(h) && fp_is_hex64(h) && s1_o1_release_probe(25, 420000, 0, 0, true) == 0\n\
             && s1_o1_release_probe(25, 1000000, 0, 0, true) == 1;\n\
           if ok then s1_expected_tcb_premises() + 100 else -1\n}}\n"
    );
    audit_hygiene("ws_packed", &ws)?;
    let entry = pkg.join("main.zed");
    fs::write(&entry, &ws)?;
    let cw = compile_workspace_file(&entry, PackageConfig::default())?;
    assert!(!cw.has_errors() && cw.diagnostics.warning_count() == 0);
    let bc = BuildConfig::new(td.join("ws_bin"));
    let built = build_workspace_aot(&entry, PackageConfig::default(), &bc)?;
    let _ = verify_elf_bin(&built.binary.path, "int:104")?;
    let _ = fs::remove_dir_all(&td);
    Ok(())
}

#[test]
fn test_03_lockstep_parity_and_four_way_stripped_elf_all_11_files() -> Res<()> {
    let big: Vec<u8> = (0..2500usize)
        .map(|i| ((i * 73 + 19) & 0xFF) as u8)
        .collect();
    let mut fr = vec![0u8, 2, 0, 0, 0, 0, 0, 0, 0, b's', b'1', 9];
    fr.extend_from_slice(&(big.len() as u64).to_le_bytes());
    fr.extend_from_slice(&big);
    let mut h = Hasher::with_domain("s1");
    h.write_bytes(&big);
    let dvec: Vec<String> = DENY
        .iter()
        .map(|s| format!("\"s_{s}_x\".bytes()"))
        .collect();
    let deny = dvec.join(", ");
    let prog = "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };\n\
                main() -> int = fib(8) + 7;\n";
    let _ = four_way(prog, "lock_fib8", 28)?;
    let (hex, fr7, dl) = (h.finish().to_hex(), p7(&fr), DENY.len());
    let mf_m = format!(
        "main() -> int {{\n  h = \"{hex}\".bytes(); u = s1_compiler_unit_count();\n\
         dag = match s1_validate_unit_graph(u, s1_compiler_unit_layers(), s1_compiler_dep_edges()) {{\n\
           #s1GraphOk(o) -> o.len == u, #s1GraphInvalid(_) -> false }};\n\
         cyc = match s1_validate_unit_graph(2, [0, 0], [(0, 1), (1, 0)]) {{\n\
           #s1GraphOk(_) -> false, #s1GraphInvalid(_) -> true }};\n\
         hb = s1_b3_raw_bytes_to_hex({fr7}); dc = s1_audit_runtime_symbols([{deny}]);\n\
         ok = dag && cyc && s1_error_tag(0) == \"OK\" && hb == h && dc == {dl}\n\
           && s1_audit_runtime_symbols([\"rt\".bytes()]) == 0;\n\
         if ok then s1_libzed_core_count() else -1\n}}\n"
    );
    let s1_mr = join_z("stage1/manifest.zed stage1/report.zed")?;
    let _ = four_way(&format!("{s1_mr}\n{mf_m}"), "s1_mf_rp", 14)?;
    let p_esc = prog.replace('\n', "\\n");
    let fb_m = format!(
        "main() -> int {{\n  fe = s1_frontend_compile(\"{p_esc}\".bytes());\n\
         z1 = s1_opt_zir(s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id));\n\
         cg = s1_codegen_clif_and_elf(z1, 0, 0); ev = s1_eval_zir(z1);\n\
         if s1_expected_tcb_premises() == 4 && fe.ok && s1_validate_zir(z1) == 0\n\
           && s1_verify_zir_cert(z1) > 0 && cg.ok && ev[0] then ev[1] else -1\n}}\n"
    );
    let s1_fb = join_z("stage1/frontend.zed stage1/backend.zed stage1.zed")?;
    let elf = four_way(&format!("{s1_fb}\n{fb_m}"), "s1_fe_be", 28)?;
    let df_m = format!(
        "main() -> int {{\n  h = \"{H64}\".bytes();\n\
         if ddc_is_hex64(h) && fp_is_hex64(h) && fp_verify_cross_dir_pair(h, h, 64, 64)\n\
           && !ddc_audit_elf64_image(\"BAD\".bytes()).ok then 307 else -1\n}}\n"
    );
    let df = join_z("ddc/elf_audit.zed ddc.zed fixpoint.zed")?;
    let _ = four_way(&format!("{df}\n{df_m}"), "ddc_fp", 307)?;
    let emp_m = "main() -> int {\n  d = BmDigest256(d0: 1, d1: 2, d2: 3, d3: 4);\n\
        bm = bm_dig_to_hex(d).byte_len == 64\n\
          && bm_valid_chain_tags(\"rust-bootstrap-v0.1\".bytes(), \"zed0-v0.1\".bytes());\n\
        if esb_self_check()[0] && bm && pev_self_check()[0] then 519 else -1\n}\n";
    let emp = join_z("equiv_scale_bench.zed manifest.zed post_extract_verify.zed")?;
    let _ = four_way(&format!("{emp}\n{emp_m}"), "emp", 519)?;
    check_elf_jit(elf)
}

#[test]
fn test_04_core0_pmu_scaling_and_zero_residual_const_maps() -> Res<()> {
    let u_h = "pa(n: int) -> [int] = [n * 7] ++ loop i {\n\
        initial .w: [int] = []; while i < n; w' = w.push(27410143614427489); }.w;\n\
        bu(ws: [int]) -> int = s1_unpack_bytes7(ws).len;\n\
        po1(n: int) -> Stage1DigestTable = s1_build_digest_table(n);\n\
        bo1(t: Stage1DigestTable) -> int = loop k {\n\
        initial .s = 0; while k < 64; i = k mod t.unit_count else #divByZero -> 0;\n\
        s' = s + if s1_o1_lookup_unit_digest(t, i) > 0 then 1 else 0; }.s;\n";
    let s1m = format!("{}\n{u_h}", join_z("stage1/manifest.zed")?);
    let ep = "p_esb(n: int) -> EquivBenchInput = esb_build_equiv_input(n);\n";
    let esb = format!("{}\n{ep}", join_z("equiv_scale_bench.zed")?);
    let hex_h = "bh(n: int) -> int = loop i {\n  initial .a = 0; while i < n;\n\
        b1 = bm_dig_to_hex(BmDigest256(d0: i + 1, d1: i + 2, d2: 3, d3: 4)).byte_len;\n\
        b2 = pev_dig_to_hex(PevDigest256(d0: i + 5, d1: 6, d2: 7, d3: 8)).byte_len;\n\
        a' = a + b1 + b2; }.a;\n";
    let hs = format!(
        "{}\n{hex_h}",
        join_z("manifest.zed post_extract_verify.zed")?
    );
    let cm = "CA = { #a -> 3, #b -> 5 }; CB = { 0 -> 11, 1 -> 13 };\n\
        bcm(n: int) -> int = loop i { initial .a = 0; while i < n;\n\
        a' = a + if i mod 2 == 0 then CA[#a] + CB[0] else CA[#b] + CB[1]; }.a;\n";
    let (ma, ez) = (BExp::MustAllocate, BExp::ExpectZero);
    let (lin, sub) = (
        WExp::Linear { min_ratio: 1.5 },
        WExp::Sublinear { max_ratio: 1.5 },
    );
    let f2 = ("p_esb", "esb_bench_equiv_and_scale_linear");
    let f5 = |n: usize| ((n / 2) * 32 + (n % 2) * 14) as i64;
    let rs = [
        (
            sc("s1_ascii", 1024, &s1m, ("pa", "bu"), |n| (n * 7) as i64)?,
            ma,
            lin,
        ),
        (sc("esb_lin", 64, &esb, f2, |n| n as i64)?, ma, lin),
        (sc("s1_o1", 256, &s1m, ("po1", "bo1"), |_| 64)?, ez, sub),
        (
            sc("bm_pev_hex", 256, &hs, ("", "bh"), |n| (n * 128) as i64)?,
            ez,
            lin,
        ),
        (sc("cm_zero", 4096, cm, ("", "bcm"), f5)?, ez, lin),
    ];
    for (r, b, w) in rs {
        r.assert_bytes(b)?;
        r.assert_work(w)?;
        eprintln!("[pmu:{}] {r:?}", r.name);
    }
    Ok(())
}

#[test]
fn test_05_fail_closed_negative_controls() -> Res<()> {
    let qz = "bq(n: int) -> int = loop i {\n  initial .o = \"\".bytes();\n\
              while i < n; o' = o ++ Bytes(97);\n}.o.len;\n";
    let qr = sc("neg_quad", 512, qz, ("", "bq"), |n| n as i64);
    let qe = qr.as_ref().err().and_then(|e| e.downcast_ref::<BE>());
    assert!(matches!(
        qe,
        Some(BE::WorkLimitExceeded { .. } | BE::BytesLimitExceeded { .. })
    ));
    let az = "af(n: int) -> int = loop i {\n  initial .a: [int] = [];\n\
              while i < n; a' = a.push(i);\n}.a.len;\n";
    let r = sc("neg_ez", 256, az, ("", "af"), |n| n as i64)?;
    assert!(matches!(
        r.assert_bytes(BExp::ExpectZero),
        Err(BE::UnexpectedAllocation { .. })
    ));
    let zf = "zf(n: int) -> int = n + 1;\n";
    let r = sc("neg_ma", 64, zf, ("", "zf"), |n| (n + 1) as i64)?;
    assert!(matches!(
        r.assert_bytes(BExp::MustAllocate),
        Err(BE::UnexpectedZeroBytes { .. })
    ));
    let pt = "pt(n: int) -> EquivDigestTable = esb_build_equiv_table(n);\n";
    let es = format!("{}\n{pt}", join_z("equiv_scale_bench.zed")?);
    let nf = ("pt", "esb_bench_linear_scan_neg");
    let r = sc("neg_lin", 256, &es, nf, |n| n as i64)?;
    let sl = WExp::Sublinear { max_ratio: 1.5 };
    assert!(matches!(
        r.assert_work(sl),
        Err(BE::SublinearLimitExceeded { .. })
    ));
    let dn = "main() -> int {\n  d0 = S1UnitDigest(unit_id: 0, layer: 0, loc: 10,\n\
        expected_hex: \"aa\".bytes(), actual_hex: \"zz\".bytes());\n\
        u = match s1_compute_source_manifest([d0], \"aa\".bytes()) {\n\
          #s1ManifestOk(_) -> false, #s1ManifestTampered(_) -> true };\n\
        op = ddc_audit_x86_64_routine(Bytes(15, 5, 195), 0, 3);\n\
        tg = bm_valid_chain_tags(\"rust-bootstrap-v0.2\".bytes(), \"zed0-v0.1\".bytes());\n\
        if u && !op.ok && !tg then 909 else -1\n}\n";
    let nf = join_z("stage1/manifest.zed ddc/elf_audit.zed manifest.zed")?;
    let _ = four_way(&format!("{nf}\n{dn}"), "neg_dom", 909)?;
    Ok(())
}
