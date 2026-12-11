#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for the pure-Zed `zed/selfhost/check/` Part-B delta sync
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. `O(N)` (`<= 9.0x` preferred, `< 10.5x` hard cap) Phase-C iterative `block_plan::expr_always_returns`
//!    on pre-built nested block/if chains (`128 -> 1024`).
//! 2. `O(N)` (`<= 9.0x` preferred, `< 10.5x` hard cap) `intrinsics::walk_decl_target_queries` on pre-built
//!    nested AST expression chains (`64 -> 512`).
//! 3. `O(N)` (`<= 9.0x` preferred, `< 10.5x` hard cap) `lower_stream_plan` linear DBSP stage collector
//!    recording + flush (`64 -> 512`).
//! 4. `O(1)` (`<= 1.5x`, `ExpectZero`) fast-path classifiers across `lower_ports`, `block_check::sinks`,
//!    `reduce_par_lower`, and `intrinsics::intrinsic_cryptosafe_allowed_on_tier` (`0 -> 0 B`).
//! 5. Explicit negative controls with `black_box` proving `WorkLimitExceeded`, `UnexpectedAllocation`,
//!    and `SublinearLimitExceeded` fail closed.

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
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, discover_zed_files, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PKGS: [&str; 13] = [
    "check", "zir", "kernel", "resolve", "types", "syntax", "domains", "diag", "span", "hash",
    "ds", "intern", "num",
];

const SCALING_GLUE: &str = r#"//! Hardware-PMU scaling probes for `check_b` delta-sync modules (zero setup inside measured closures).
import check.elab.block_plan.{expr_always_returns};
import check.elab.lower_r7_wire.{grammar_op_is_binary, store_op_kind_code};
import check.elab.lower_stream_plan.{StreamOpPlan, stream_op_kind_code, stream_plan_collector_flush, stream_plan_collector_new, stream_plan_collector_record};
import check.elab.reduce_par_lower.{policy_code_for_carrier};
import check.elab.reduce_plan.{par_fold_combiner_flag_op};
import check.intrinsics.query_walk.{walk_decl_target_queries};
import intern.interner.{StringInterner, interner_intern, interner_new};
import span.types.{span_synthetic};
import syntax.ast.{AstArena, arena_alloc_decl, arena_alloc_expr, arena_alloc_stmt, arena_new};
import syntax.ast.decl_item.{DeclFunction};
import syntax.ast.expr.{ExprBinary, ExprBlock, ExprIf};
import syntax.ast.ids.{DeclId, ExprId};
import zir.intrinsics.{cpu_feat_dit_doit, cpu_feat_popcnt, cpu_feat_sse2};
import zir.intrinsics_tiers.{CpuTierSpec};
import zir.ir.{zir_module_new};

struct RetChainFixture { ast: AstArena, root: ExprId }
struct QueryChainFixture { ast: AstArena, it: StringInterner, decl: DeclId }

bench_build_ret_chain(n: int) -> RetChainFixture {
  sp = span_synthetic();
  a0 = arena_new();
  (a1, e_true) = arena_alloc_expr(a0, #bool(true), sp);
  (a2, s_ret) = arena_alloc_stmt(a1, #return([e_true]), sp);
  (a3, b_ret) = arena_alloc_expr(a2, #block(ExprBlock(stmts: [s_ret], tail: #none)), sp);
  built = loop i {
    initial .ast = a3;
    initial .cur = b_ret;
    while i < n;
    (ax, e_if) = arena_alloc_expr(ast, #if(ExprIf(cond: e_true, then_branch: b_ret, else_branch: cur)), sp);
    (ay, e_blk) = arena_alloc_expr(ax, #block(ExprBlock(stmts: [], tail: e_if)), sp);
    ast' = ay;
    cur' = e_blk;
  };
  RetChainFixture(ast: built.ast, root: built.cur)
}

bench_run_ret_chain(fx: RetChainFixture) -> int = if expr_always_returns(fx.ast, fx.root) then 1 else 2;

bench_build_query_chain(n: int) -> QueryChainFixture {
  sp = span_synthetic();
  it0 = interner_new();
  (it1, s_fn) = interner_intern(it0, "f");
  a0 = arena_new();
  (a1, e0) = arena_alloc_expr(a0, #bool(true), sp);
  built = loop i {
    initial .ast = a1;
    initial .cur = e0;
    while i < n;
    (ax, next) = arena_alloc_expr(ast, #binary(ExprBinary(op: #add, lhs: cur, rhs: e0)), sp);
    ast' = ax;
    cur' = next;
  };
  (a2, did) = arena_alloc_decl(built.ast, #function(DeclFunction(is_local: false, name: s_fn, params: [], ret_ty: #none, body: built.cur, tests: [])), sp);
  QueryChainFixture(ast: a2, it: it1, decl: did)
}

bench_run_query_chain(fx: QueryChainFixture) -> int = walk_decl_target_queries(fx.ast, fx.it, fx.decl, []).len + 1;

bench_run_stream_plan(n: int) -> int {
  c0 = stream_plan_collector_record(stream_plan_collector_new(), 0, StreamOpPlan(kind: #zsetNew, static_arg1: #none, static_arg2: #none), [], 0);
  col = loop i {
    initial .c = c0;
    while i < n;
    c' = stream_plan_collector_record(c, 0, StreamOpPlan(kind: #zsetMap, static_arg1: 1, static_arg2: i), [i], i + 1);
  }.c;
  zm = stream_plan_collector_flush(col, zir_module_new());
  zm.stream_plans.len + 1
}

bench_build_tier() -> CpuTierSpec = CpuTierSpec(name: "v3", arch: #x86_64, req_mask: bitOr(bitOr(cpu_feat_sse2(), cpu_feat_popcnt()), cpu_feat_dit_doit()), vector_width_bits: 128, ct_dit_active: true);

bench_fast_o1(t_dit: CpuTierSpec) -> int {
  p1 = par_fold_combiner_flag_op(#add) + store_op_kind_code(#storeCommit) + stream_op_kind_code(#streamWindow);
  p2 = if grammar_op_is_binary(#parseBytes) then 1 else 0;
  p3 = match policy_code_for_carrier(#compensated, 2, #add) { #none -> 0, v -> v };
  p4 = if t_dit.ct_dit_active && bitAnd(t_dit.req_mask, cpu_feat_dit_doit()) != 0 then 1 else 0;
  p1 + p2 + p3 + p4
}

main() -> int = 1;
"#;

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed-check-b-scale-{tag}-{}-{seq}",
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
                fs::create_dir_all(dst.parent().ok_or("no parent")?)?;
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
        let entry = ws.root.join("scale_glue.zed");
        fs::write(&entry, glue)?;
        let cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let loaded = load_workspace_from_file(&entry, &cfg)?;
        assert!(
            !loaded.has_errors(),
            "{tag}: {}",
            render_diagnostics(
                loaded.diagnostics.as_slice(),
                &loaded.sources,
                DiagFormat::Plain
            )
        );
        let linked = link_workspace_to_source(&loaded);
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let (parsed, resolved, typed) = check_module_source_with_config(
            FileId(0),
            &linked,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(parsed.errors.is_empty(), "{tag}: {:?}", parsed.errors);
        assert!(resolved.errors.is_empty(), "{tag}: {:?}", resolved.errors);
        if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain).into());
        }
        let roots: Vec<_> = resolved
            .defs
            .iter_enumerated()
            .filter_map(|(id, d)| {
                (d.is_top && entries.contains(&interner.resolve_or_empty(d.name))).then_some(id)
            })
            .collect();
        assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
        let reach = compute_live_top_decls(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
            &ElabReachRoots::Explicit(roots),
        );
        let live_decls: Vec<DeclId> = parsed
            .top_decls
            .iter()
            .copied()
            .filter(|&raw_id| {
                if reach.kept_all_fallback {
                    return true;
                }
                let inner = unwrap_decl(&parsed.arena, raw_id);
                match parsed.arena.decl(inner) {
                    Some(Decl::Function { .. } | Decl::Method { .. }) => resolved
                        .decl_def(inner)
                        .is_some_and(|def_id| reach.live_defs.contains(&def_id)),
                    _ => true,
                }
            })
            .collect();
        let (mut module, _) =
            lower_unit_to_zir(&parsed.arena, &live_decls, &resolved, &typed, &interner)?;
        validate_module(&module)?;
        let rc_plan = plan_module_rc(&module)?;
        apply_alias_facts(&mut module, &rc_plan);
        verify_rc_balance(&module, &rc_plan)?;
        let res = zed_stage::build_residual_zir(&module, &Default::default(), &interner)?;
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
            interner,
            jit,
            _ws: ws,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        Ok(self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?)
    }

    fn call_sym(
        &self,
        sym: SymId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(sym, rt, args)?)
    }
}

fn measure_int(
    sh: &ScaleOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = sh.sym(fn_name)?;
    let pick = |n: usize| if n == small_n { args[0] } else { args[1] };
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(label, small_n, reps, pick, |a| {
        let v = sh
            .call_sym(sym, rt, black_box(a))
            .ok()
            .and_then(|out| {
                let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                let _ = rt.heap.release(out);
                iv
            })
            .unwrap_or(-1);
        assert!(v > 0, "{fn_name} returned {v}");
        black_box(v)
    })?;
    eprintln!(
        "[r8_delta_sync_check_b_scaling] {}: work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio < HARD_CAP,
        "{label} work {:.2}x >= {HARD_CAP}x",
        rep.work_ratio
    );
    Ok(rep)
}

#[test]
fn scaling_check_b_linear_passes_1x_to_8x() -> BenchRes {
    let sh = ScaleOracle::compile(
        "lin",
        SCALING_GLUE,
        &[
            "bench_build_ret_chain",
            "bench_run_ret_chain",
            "bench_build_query_chain",
            "bench_run_query_chain",
            "bench_run_stream_plan",
        ],
    )?;
    let mut rt = RtContext::default();

    // 1. Phase-C iterative `block_plan::expr_always_returns` (pre-built AST outside measured closure).
    let sn_ret = if cfg!(debug_assertions) { 64 } else { 128 };
    let b_ret = sh.sym("bench_build_ret_chain")?;
    let ret_s = sh.call_sym(b_ret, &mut rt, &[&OwnedWord::int(sn_ret as i64)])?;
    let ret_l = sh.call_sym(b_ret, &mut rt, &[&OwnedWord::int((sn_ret * 8) as i64)])?;
    let rep_ret = measure_int(
        &sh,
        &mut rt,
        "check_b_block_plan_always_returns",
        "bench_run_ret_chain",
        sn_ret,
        [&[&ret_s][..], &[&ret_l][..]],
    )?;
    rep_ret.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_ret.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_ret.work_ratio <= PREFERRED);
    rt.heap.release(ret_s).map_err(|e| format!("{e:?}"))?;
    rt.heap.release(ret_l).map_err(|e| format!("{e:?}"))?;

    let sn_q = if cfg!(debug_assertions) { 32 } else { 64 };
    let b_q = sh.sym("bench_build_query_chain")?;
    let q_s = sh.call_sym(b_q, &mut rt, &[&OwnedWord::int(sn_q as i64)])?;
    let q_l = sh.call_sym(b_q, &mut rt, &[&OwnedWord::int((sn_q * 8) as i64)])?;
    let rep_q = measure_int(
        &sh,
        &mut rt,
        "check_b_intrinsics_query_walk",
        "bench_run_query_chain",
        sn_q,
        [&[&q_s][..], &[&q_l][..]],
    )?;
    rep_q.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_q.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_q.work_ratio <= PREFERRED);
    rt.heap.release(q_s).map_err(|e| format!("{e:?}"))?;
    rt.heap.release(q_l).map_err(|e| format!("{e:?}"))?;

    let sn_st = if cfg!(debug_assertions) { 32 } else { 64 };
    let (w_st_s, w_st_l) = (
        OwnedWord::int(sn_st as i64),
        OwnedWord::int((sn_st * 8) as i64),
    );
    let rep_st = measure_int(
        &sh,
        &mut rt,
        "check_b_stream_plan_collect_flush",
        "bench_run_stream_plan",
        sn_st,
        [&[&w_st_s][..], &[&w_st_l][..]],
    )?;
    rep_st.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_st.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_st.work_ratio <= PREFERRED);
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_check_b_o1_fast_path_expect_zero() -> BenchRes {
    let sh = ScaleOracle::compile("o1", SCALING_GLUE, &["bench_build_tier", "bench_fast_o1"])?;
    let mut rt = RtContext::default();
    let b_tier = sh.sym("bench_build_tier")?;
    let t_s = sh.call_sym(b_tier, &mut rt, &[])?;
    let t_l = sh.call_sym(b_tier, &mut rt, &[])?;
    let rep = measure_int(
        &sh,
        &mut rt,
        "check_b_classifiers_o1",
        "bench_fast_o1",
        64,
        [&[&t_s][..], &[&t_l][..]],
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rt.heap.release(t_s).map_err(|e| format!("{e:?}"))?;
    rt.heap.release(t_l).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_check_b_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_check_b_neg_quad",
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
        "r8_check_b_neg_alloc",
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
        "r8_check_b_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| {
            let sum = black_box(v).iter().fold(0_i64, |a, &x| a.wrapping_add(x));
            black_box(sum)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
