//! Complete 31/31 corpus parity under the DDC audit harness.

use std::error::Error;
use std::fs;

use zed_check::effects::analyze_unit_effects;
use zed_check::standard_prelude_with_collections;
use zed_check::taint::{
    E_TAINT_RETURN_VIOLATION, TaintConfig, TaintLabelId, TaintLattice,
    analyze_unit_taint_with_config,
};
use zed_codegen::OptLevel;
use zed_driver::oracle::MAX_STANDALONE_AOT_BYTES;
use zed_driver::{RunConfig, SyntaxMode, load_workspace_from_file, run_zir_jit};
use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, ProgramLayout, load_corpus};
use zed_syntax::parse_module_with_mode;

use crate::ddc::eval_tcb_json;
use crate::real_stage1::{
    Stage1Config, TempDirGuard, ensure_native_stage1_exe, link_and_run_user_hw, repo_root,
    run_hermetic_emit,
};
use crate::{JsonVal, TestRes, compile_dot, dot_pkg, eval_kernel_canon, fmt_dot, jfield, read_rel};

fn check_corpus_unit(
    fid: FileId,
    lbl: &str,
    src: &str,
    tcfg: &TaintConfig,
) -> Result<(String, usize), Box<dyn Error>> {
    let mut int = Interner::new();
    let p = parse_module_with_mode(fid, src, &mut int, SyntaxMode::DotAssign);
    assert!(p.errors.is_empty(), "parse `{lbl}`: {:?}", p.errors);
    let f1 = fmt_dot(lbl, src)?;
    assert_eq!(f1.formatted, fmt_dot(lbl, &f1.formatted)?.formatted);
    let prel = standard_prelude_with_collections(&mut int);
    let r = resolve_unit(&p.arena, &p.top_decls, &int, &prel);
    let e = analyze_unit_effects(&p.arena, &p.top_decls, &r, &mut int);
    let t = analyze_unit_taint_with_config(&p.arena, &p.top_decls, &r, None, &e, &int, tcfg);
    assert!(!t.has_errors(), "taint `{lbl}`: {:?}", t.diags);
    Ok((f1.formatted, t.total_sanitizer_calls()))
}

fn audit_corpus_31(
    tcfg: &TaintConfig,
    tamper: bool,
) -> Result<(Digest, usize, usize), Box<dyn Error>> {
    let manifest = load_corpus(&repo_root().join("zed/corpus"))?;
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);
    let (mut seen, mut h) = (FastHashSet::default(), Hasher::new(Domain::Module));
    h.write_str("zed.ddc.corpus31.v1");
    let (mut units, mut c20, pkg) = (0usize, 0usize, dot_pkg());
    for entry in &manifest.entries {
        assert!(seen.insert(entry.number));
        let inp = fs::read_to_string(&entry.input_path)?;
        let outp = fs::read_to_string(&entry.expected_output_path)?;
        assert!(!inp.is_empty() && !outp.is_empty());
        h.write_u64(u64::from(entry.number));
        h.write_str(&entry.slug);
        h.write_str(&inp);
        h.write_str(&outp);
        match &entry.layout {
            ProgramLayout::SingleFile(p) => {
                let mut src = fs::read_to_string(p)?;
                if tamper && entry.number == 1 {
                    src.push_str("\n_tamper_marker = 1;\n");
                }
                let (canon, san) =
                    check_corpus_unit(FileId(u32::from(entry.number)), &entry.slug, &src, tcfg)?;
                c20 = if entry.number == 20 { san } else { c20 };
                h.write_str(&canon);
                units += 1;
            }
            ProgramLayout::Package { main, .. } => {
                let ws = load_workspace_from_file(main, &pkg)?;
                assert!(ws.package_root.is_some() && ws.units.len() == ws.compile_order.len());
                for (i, u) in ws.units.iter().enumerate() {
                    let fid = FileId(u32::from(entry.number) * 100 + u32::try_from(i)?);
                    let (canon, _) = check_corpus_unit(fid, &u.dotted, &u.source, tcfg)?;
                    h.write_str(&u.dotted);
                    h.write_str(&canon);
                    units += 1;
                }
            }
        }
    }
    assert_eq!((seen.len(), units), (31, 39));
    Ok((h.finish(), units, c20))
}

#[test]
fn r8_ddc_corpus_all_31_parity() -> TestRes {
    let mut lat = TaintLattice::standard();
    let uid = lat.register_label("user")?;
    lat.add_order(TaintLabelId::UNTRUSTED, uid)?;
    let tcfg = TaintConfig::standard().with_lattice(lat);
    let (da, ua, sa) = audit_corpus_31(&tcfg, false)?;
    let (db, ub, sb) = audit_corpus_31(&tcfg, false)?;
    let (dt, _, _) = audit_corpus_31(&tcfg, true)?;
    assert!(da == db && da != dt && (ua, ub, sa, sb) == (39, 39, 1, 1));
    let unsan = read_rel("zed/corpus/20-taint.zed")?.replace(
        "lines.map(l -> \"<li>${sanitize(l)}</li>\")",
        "lines.map(l -> \"<li>${l}</li>\")",
    );
    let mut ti = Interner::new();
    let tp = parse_module_with_mode(FileId(20), &unsan, &mut ti, SyntaxMode::DotAssign);
    let tprel = standard_prelude_with_collections(&mut ti);
    let tr = resolve_unit(&tp.arena, &tp.top_decls, &ti, &tprel);
    let te = analyze_unit_effects(&tp.arena, &tp.top_decls, &tr, &mut ti);
    let tt = analyze_unit_taint_with_config(&tp.arena, &tp.top_decls, &tr, None, &te, &ti, &tcfg);
    assert!(
        tt.diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_TAINT_RETURN_VIOLATION)
    );

    let s1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let work = TempDirGuard::new("ddc_corpus_hw")?;
    for (tag, src, want_i64) in [
        (
            "c05_max_prefix",
            "max_pref(xs: [int]) -> int = { s = loop i { while i < xs.len; initial run = 0; initial .best = 0; r = run + (xs[i] else #outOfBounds -> 0); run' = r; best' = if r > best { r } else { best }; }; s.best }; main() -> int = max_pref([3, -1, 4, -2, 5]);\n",
            9i64,
        ),
        (
            "c27_parent_chain",
            "depth(p: [int], start: int) -> int = { s = loop { initial cur = start; initial .d = 0; while cur >= 0 && d < p.len; cur' = p[cur] else #outOfBounds -> -1; d' = d + 1; }; s.d }; main() -> int = depth([-1, 0, 1, 2], 3);\n",
            4i64,
        ),
    ] {
        let want = format!("int:{want_i64}");
        let u = compile_dot(tag, src)?;
        let (el, rs) = (u.elaborated().ok_or("pre")?, u.residual().ok_or("post")?);
        let fc = RunConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..RunConfig::default()
        };
        let sc = RunConfig::default();
        let of = run_zir_jit(&el.module, &el.rc_plan, u.atoms, &u.interner, &fc, None)?;
        let (rm, rr) = (&rs.residual_module, &rs.residual_rc_plan);
        let os = run_zir_jit(rm, rr, u.atoms, &u.interner, &sc, None)?;
        let kcanon = eval_kernel_canon(&u)?;
        assert!(of.live_objects == 0 && os.live_objects == 0);
        assert!(of.canonical == want && os.canonical == want && kcanon == want);
        let src_p = work.path().join(format!("{tag}.zed"));
        let obj_p = work.path().join(format!("{tag}.o"));
        fs::write(&src_p, src)?;
        run_hermetic_emit(tag, &s1.path, work.path(), &src_p, &obj_p)?;
        let (hw_v, bin_len) = link_and_run_user_hw(work.path(), tag, &obj_p, true)?;
        assert!(bin_len < MAX_STANDALONE_AOT_BYTES as usize);
        assert_eq!(hw_v, want_i64, "[{tag}] native stage1_x64 != kernel/JIT");
    }
    let (ch, h1a, h1b, h2) = (da.to_hex(), "a".repeat(64), "b".repeat(64), "c".repeat(64));
    let ds: [&str; 9] = [&h1a, &h1b, &h2, &h2, &h2, &h2, &h1a, &h1b, &ch];
    let ok_m = [
        6_558_576, 7_100_000, 1_382_816, 1_761_096, 42, 4, 0, 4, 6, 31,
    ];
    let bad_m = [
        6_558_576, 7_100_000, 1_382_816, 1_761_096, 42, 4, 0, 4, 6, 30,
    ];
    assert!(jfield(&eval_tcb_json(ds, ok_m, true)?, "ok")? == &JsonVal::Bool(true));
    assert!(jfield(&eval_tcb_json(ds, bad_m, true)?, "error_code")? == &JsonVal::Int(7));
    eprintln!("[r8_ddc_audit] 31/31 corpus parity PASS: 39/39 units, manifest_blake3={ch}");
    Ok(())
}
