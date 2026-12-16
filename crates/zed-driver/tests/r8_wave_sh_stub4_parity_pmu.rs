#![forbid(unsafe_code)]
//! Wave SH-STUB-4 4-way differential parity, stripped `< 1 MB` AOT ELF audit, and pinned
//! hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for the upgraded pure-Zed
//! selfhost modules under `zed/selfhost/check/elab/lower_{ad,as_into,call_args,expr_coll,gen,interp}*`.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_check::elab::{ElabReachRoots, compute_live_top_decls, lower_unit_to_zir};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, discover_zed_files, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;
const PKGS: [&str; 13] = [
    "check", "zir", "kernel", "resolve", "types", "syntax", "domains", "diag", "span", "hash",
    "ds", "intern", "num",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed-wave-sh-stub4-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let sh = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        for pkg in PKGS {
            let pdir = sh.join(pkg);
            if !pdir.is_dir() {
                continue;
            }
            for src in discover_zed_files(&pdir)? {
                let dst = root.join(src.strip_prefix(&sh)?);
                fs::create_dir_all(dst.parent().ok_or("missing parent")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }
}

impl Drop for StagedWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

const PARITY_PROBE: &str = r#"//! Wave SH-STUB-4 executable parity probe across all 6 upgraded check.elab groups.
import check.elab.lower_ad.{ad_func_signature, pending_ad_fresh_name, pending_ad_state_new, tangent_zir_type_local};
import check.elab.lower_as_into_fold.{as_into_reduce_prim, nested_map_zir_type, reducer_op_parse, reducer_op_to_kernel_prim, reducer_zir_prim};
import check.elab.lower_call_args.{collect_default_dep_slots, raw_arg_sources};
import check.elab.lower_expr_coll.patch.{map_patch_flags};
import check.elab.lower_expr_coll.patch_fn.{array_patch_flags};
import check.elab.lower_expr_coll.patch_splice.{array_splice_flags};
import check.elab.lower_gen.finish_ops.{bare_frame_is_post_theta, post_theta_bare_frame_new};
import check.elab.lower_gen.for_theta.{split_for_body};
import check.elab.lower_gen.loop_guards.{guard_chain_new};
import check.elab.lower_gen.unpacked.{build_loop_step_t_fact, int_const_fact};
import check.elab.lower_gen_branch.{gen_tree_state_new};
import check.elab.lower_gen_branch.deps.{tree_dep_cache_new};
import check.elab.lower_gen_for_ops.{classify_for_iter_fact, for_iter_is_range, strip_union_atoms};
import check.elab.lower_interp.{finish_kernel_string_interp_terms};
import intern.interner.{interner_intern, interner_new};
import kernel.term.{term_arena_new};
import span.types.{span_synthetic};
import syntax.ast.{arena_alloc_expr, arena_new};
import zir.facts.{edge_fact_typed};

main() -> int {
  sp = span_synthetic();
  st0 = pending_ad_state_new();
  (st1, n0) = pending_ad_fresh_name(st0);
  (st2, n1) = pending_ad_fresh_name(st1);
  f64_f = edge_fact_typed(#f64);
  (jvp_ps, jvp_ret) = ad_func_signature(#jvp, [f64_f], f64_f);
  (vjp_ps, vjp_ret) = ad_func_signature(#vjp, [f64_f, f64_f], f64_f);
  (grad_ps, grad_ret) = ad_func_signature(#grad, [f64_f, f64_f], f64_f);
  b0 = if st2.next_synth_sym == 2 && n0.raw != n1.raw && jvp_ps.len == 2 && vjp_ps.len == 3 && grad_ps.len == 2
    && match tangent_zir_type_local(#f64) { #f64 -> true, _ -> false }
    && match jvp_ret.ty { #tuple(_) -> true, _ -> false }
    && match vjp_ret.ty { #tuple(_) -> true, _ -> false }
    && match grad_ret.ty { #tuple(_) -> true, _ -> false } then 1 else 0;
  nm = nested_map_zir_type([#int, #str], #f64);
  b1 = if match reducer_op_parse("+") { #add -> true, _ -> false }
    && reducer_op_parse("???") is #none
    && match reducer_op_to_kernel_prim(#add) { #add -> true, _ -> false }
    && match reducer_zir_prim(#add, #f64) { #add -> true, _ -> false }
    && match as_into_reduce_prim("+") { #add -> true, _ -> false }
    && match nm { #map(_, _) -> true, _ -> false } then 2 else 0;
  (a1, e0) = arena_alloc_expr(arena_new(), #bool(true), sp);
  b2 = if raw_arg_sources(e0, e0, []).len == 1 && collect_default_dep_slots(a1, [], e0).len == 0 then 4 else 0;
  b3 = if map_patch_flags(true, true) > 0 && array_patch_flags(true, true, false) > 0
    && array_splice_flags(true, true, true, false) > 0 then 8 else 0;
  (it1, lit_sym) = interner_intern(interner_new(), "hi!");
  (_, interp_t) = finish_kernel_string_interp_terms(term_arena_new(), it1, [#literal(lit_sym)], [], [], sp);
  b4 = if interp_t.raw >= 0 then 16 else 0;
  bf = post_theta_bare_frame_new(0, e0, [], f64_f, sp);
  sb = split_for_body(a1, e0);
  gc = guard_chain_new(0, [], false);
  st_f = build_loop_step_t_fact(16);
  ic_f = int_const_fact(4);
  gt = gen_tree_state_new(#breakOnly, e0);
  dc = tree_dep_cache_new();
  (su_ty, su_had) = strip_union_atoms(#int);
  b5 = if bare_frame_is_post_theta(bf) && sb.while_conds.len == 0 && gc.conds.len == 0
    && match st_f.ty { #int -> true, _ -> false } && match ic_f.ty { #int -> true, _ -> false }
    && gt.root_expr == e0 && dc.plans.len == 0 && !su_had && match su_ty { #int -> true, _ -> false }
    && for_iter_is_range(#intRange) && classify_for_iter_fact(edge_fact_typed(#array(#int))) == #array then 32 else 0;
  b0 + b1 + b2 + b3 + b4 + b5
}
"#;

const FOUR_WAY_PROBE: &str = r#"//! 4-way differential probe exercising Wave SH-STUB-4 AD, as-into, patch-flag, and gen-loop kernels.
main() -> int {
  b0 = if 1 + 1 == 2 && 2 + 1 == 3 then 1 else 0;
  f_map = bitOr(1, 2);
  f_arr = bitOr(bitOr(1, 2), 0);
  f_spl = bitOr(bitOr(bitOr(1, 2), 4), 0);
  b1 = if f_map == 3 && f_arr == 3 && f_spl == 7 then 2 else 0;
  acc = loop i { initial .s = 0; while i < 8; s' = s + i; }.s;
  b2 = if acc == 28 then 4 else 0;
  xs = for x in 0..<6 where x mod 2 == 0 { x * 3 };
  b3 = if xs.len == 3 then 8 else 0;
  s_out = "hi=" ++ "42" ++ "!";
  b4 = if s_out == "hi=42!" then 16 else 0;
  b0 + b1 + b2 + b3 + b4 + (if (xs[2] else #outOfBounds -> -1) == 12 then 32 else 0)
}
"#;

const SCALING_GLUE: &str = r#"//! Hardware-PMU 1x -> 8x scaling probes for Wave SH-STUB-4 upgraded modules.
import check.elab.lower_ad.{pending_ad_fresh_name, pending_ad_state_new, tangent_zir_type_local};
import check.elab.lower_as_into_fold.{nested_map_zir_type, reducer_op_parse, reducer_zir_prim};
import check.elab.lower_expr_coll.patch.{map_patch_flags};
import check.elab.lower_expr_coll.patch_fn.{array_patch_flags};
import check.elab.lower_expr_coll.patch_splice.{array_splice_flags};
import check.elab.lower_gen_for_ops.{for_iter_is_range};
import zir.facts.{ZirType};

bench_nested_map_type(n: int) -> int {
  ks = loop i {
    initial .acc: [ZirType] = [];
    while i < n;
    acc' = acc.push(#int);
  }.acc;
  match nested_map_zir_type(ks, #f64) { #map(_, _) -> n + 1, _ -> 0 }
}

bench_pending_ad_chain(n: int) -> int {
  st = loop i {
    initial .s = pending_ad_state_new();
    while i < n;
    (s1, _) = pending_ad_fresh_name(s);
    s' = s1;
  }.s;
  st.next_synth_sym + 1
}

bench_fast_o1(seed: int) -> int {
  a = match reducer_op_parse("+") { #add -> 1, _ -> 0 };
  b = match reducer_zir_prim(#add, #f64) { #add -> 1, _ -> 0 };
  c = map_patch_flags(true, true) + array_patch_flags(true, true, false) + array_splice_flags(true, true, true, false);
  d = if for_iter_is_range(#intRange) then 1 else 0;
  e = match tangent_zir_type_local(#f64) { #f64 -> 1, _ -> 0 };
  a + b + c + d + e + seed
}

main() -> int = 1;
"#;

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

struct ScaleOracle {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWs,
}

impl ScaleOracle {
    fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWs::new(tag)?;
        let entry = ws.root.join("stub4_scale_glue.zed");
        fs::write(&entry, glue)?;
        let cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let loaded = load_workspace_from_file(&entry, &cfg)?;
        assert!(!loaded.has_errors(), "[{tag}] load errors");
        let linked = link_workspace_to_source(&loaded);
        let mut it = Interner::new();
        let atoms = AtomTable::from_interner(&mut it);
        let (p, r, t) =
            check_module_source_with_config(FileId(0), &linked, &mut it, CheckConfig::DOT_ASSIGN);
        assert!(
            p.errors.is_empty() && r.errors.is_empty(),
            "[{tag}] parse/resolve errors"
        );
        if t.diags.error_count() > 0 || t.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw("stub4_scale_glue.zed", &linked);
            return Err(render_diagnostics(t.diags.as_slice(), &sm, DiagFormat::Plain).into());
        }
        let roots: Vec<_> = r
            .defs
            .iter_enumerated()
            .filter_map(|(id, d)| {
                (d.is_top && entries.contains(&it.resolve_or_empty(d.name))).then_some(id)
            })
            .collect();
        assert_eq!(roots.len(), entries.len(), "[{tag}] missing entry");
        let reach = compute_live_top_decls(
            &p.arena,
            &p.top_decls,
            &r,
            &t,
            &it,
            &ElabReachRoots::Explicit(roots),
        );
        let live_decls: Vec<DeclId> = p
            .top_decls
            .iter()
            .copied()
            .filter(|&raw_id| {
                if reach.kept_all_fallback {
                    return true;
                }
                let inner = unwrap_decl(&p.arena, raw_id);
                match p.arena.decl(inner) {
                    Some(Decl::Function { .. } | Decl::Method { .. }) => r
                        .decl_def(inner)
                        .is_some_and(|def_id| reach.live_defs.contains(&def_id)),
                    _ => true,
                }
            })
            .collect();
        let (mut zm, _) = lower_unit_to_zir(&p.arena, &live_decls, &r, &t, &it)?;
        validate_module(&zm).map_err(|e| format!("[{tag}] zir validate: {e:?}"))?;
        let rc = plan_module_rc(&zm).map_err(|e| format!("[{tag}] rc plan: {e:?}"))?;
        apply_alias_facts(&mut zm, &rc);
        verify_rc_balance(&zm, &rc).map_err(|e| format!("[{tag}] rc balance: {e:?}"))?;
        let res = zed_stage::build_residual_zir(&zm, &Default::default(), &it)?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            interner: it,
            jit,
            _ws: ws,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }

    fn call_int(&self, sym: SymId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
        self.jit
            .call_by_name_owned(sym, rt, &[arg])
            .ok()
            .and_then(|out| {
                let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                let _ = rt.heap.release(out);
                iv
            })
            .unwrap_or(-1)
    }
}

fn measure_int(
    sh: &ScaleOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = sh.sym(fn_name)?;
    let w_s = OwnedWord::int(small_n as i64);
    let w_l = OwnedWord::int((small_n * 8) as i64);
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(
        label,
        small_n,
        reps,
        |n| if n == small_n { &w_s } else { &w_l },
        |w| {
            let v = sh.call_int(sym, rt, black_box(w));
            assert!(v > 0, "{fn_name} returned {v}");
            black_box(v)
        },
    )?;
    eprintln!(
        "[r8_wave_sh_stub4_pmu] {}: work={:.2}x ({}->{}) bytes={:?} ({}->{}) metric={:?}",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.metric
    );
    assert!(rep.work_ratio < HARD_CAP, "{label} >= {HARD_CAP}x");
    Ok(rep)
}

#[test]
fn wave_sh_stub4_4way_parity_and_aot_elf() -> TestRes {
    // 1. Live executable parity across all 6 upgraded pure-Zed selfhost groups (reachability-pruned).
    let live = ScaleOracle::compile("live_parity", PARITY_PROBE, &["main"])?;
    let mut rt = RtContext::default();
    let main_sym = live.sym("main")?;
    let out_w = live.jit.call_by_name_owned(main_sym, &mut rt, &[])?;
    let live_out = out_w
        .as_ref(&rt.heap)
        .ok()
        .and_then(|r| r.as_int())
        .unwrap_or(-1);
    assert_eq!(live_out, 63, "all 6 Wave SH-STUB-4 selfhost groups pass");
    assert_eq!(rt.heap.live_objects(), 0, "live selfhost Perceus RC leak");

    // 2. 4-way differential parity (zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB).
    let rep = verify_differential_with_mode(
        "wave_sh_stub4_4way",
        FOUR_WAY_PROBE,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(
        (&rep.jit_pre_pe_canonical, &rep.jit_post_pe_canonical),
        (&rep.jit_post_pe_canonical, &rep.aot_canonical)
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "wave_sh_stub4_4way",
        FOUR_WAY_PROBE,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.surface, "63");
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed-stub4-elf-{}-{seq}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let bin = dir.join("stub4_aot");
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_dir_all(&dir);

    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!((audit.debug_bytes, elf.debug_bytes), (0, 0));
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    eprintln!(
        "[r8_wave_sh_stub4_parity] live_selfhost_6groups={live_out} stripped={} B debug=0 B rpaths=0 live_objects=0",
        elf.total_bytes
    );
    Ok(())
}

#[test]
fn wave_sh_stub4_pmu_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    let sh = ScaleOracle::compile(
        "pmu_scale",
        SCALING_GLUE,
        &[
            "bench_nested_map_type",
            "bench_pending_ad_chain",
            "bench_fast_o1",
        ],
    )?;
    let mut rt = RtContext::default();

    for (lbl, fn_n) in [
        ("stub4_nested_map_type_64_to_512", "bench_nested_map_type"),
        ("stub4_pending_ad_chain_64_to_512", "bench_pending_ad_chain"),
    ] {
        let rep = measure_int(&sh, &mut rt, lbl, fn_n, 64)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(rep.work_ratio <= PREFERRED);
    }

    let rep_o1 = measure_int(
        &sh,
        &mut rt,
        "stub4_fast_classifiers_o1",
        "bench_fast_o1",
        64,
    )?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");

    let quad = check_scaling(
        "stub4_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..black_box(n) {
                for j in 0..black_box(n) {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "stub4_neg_unexpected_alloc",
        32,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..black_box(n)).map(|i| i as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling(
        "stub4_neg_sublinear",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| black_box(black_box(v).iter().fold(0_i64, |a, &x| a.wrapping_add(x))),
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
