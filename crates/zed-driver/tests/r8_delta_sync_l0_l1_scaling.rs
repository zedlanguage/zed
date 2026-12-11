//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for synced L0/L1 selfhost deltas
//! (`span`, `ds`, `num`, `intern`, `domains`, `kernel`).
//!
//! All fixtures are built strictly outside measured closures, inputs and outputs pass through
//! `zed_benchkit::black_box`, and all three fail-closed negative controls
//! (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`) are verified.
#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, WorkMetric,
    black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type Res<T> = Result<T, Box<dyn Error>>;

const MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n\
cprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";

const SCALING_L0_DOM_ENTRY: &str = r#"//! PMU scaling entry for synced span/ds/domains deltas.
import span.utf8.{clamp_source_len_bytes};
import ds.dense_map.{DenseMap, dense_map_insert, dense_map_new};
import ds.id.{u32_max};
import domains.core_ds.{get_int, repeat_int};
import domains.diff_csr.{WeightedCsr, build_weighted_csr};
import domains.diff_scc_bfct.{solve_mixed_scc};
import domains.constraint.{VarId};
import domains.interval.{iv_closed};
import domains.preimage.{narrow_guards};
import domains.preimage_int.{Guard};
import domains.product_scalar.{ScalarDomain, sdom_int_interval};
import domains.units.parse_num.{collapse_slash_spaces};
import domains.wto_val.{wto_config_landmarks, wto_config_new, wto_config_with_landmarks};
import hash.blake3.{blake3_new};

make_crlf_bytes(n: int) -> Bytes = (loop i { initial .s = ""; while i < n; s' = s ++ "a"; }.s ++ "\r\n").bytes();
make_dense_map(n: int) -> DenseMap = loop i { initial .m = dense_map_new(); while i < n; (m1, p) = dense_map_insert(m, i, i * 3); _ = p else #none -> 0; m' = m1; }.m;
make_landmarks(n: int) -> [int] = loop i { initial .xs: [int] = []; while i < n; xs' = xs.push(n - i); }.xs;
struct EqSccFixture { csr: WeightedCsr, comp_of: [int], comp: [int], local_idx: [int], pots: [int] }
make_eq_scc_fixture(n: int) -> EqSccFixture {
  es = loop i { initial .fs: [int] = []; initial .ts: [int] = []; initial .ws: [int] = []; while i + 1 < n; fs' = fs.push(i).push(i + 1); ts' = ts.push(i + 1).push(i); ws' = ws.push(2).push(-2); };
  idxs = loop i { initial .a: [int] = []; while i < n; a' = a.push(i); }.a;
  EqSccFixture(csr: build_weighted_csr(n, es.fs, es.ts, es.ws), comp_of: repeat_int(n, 0), comp: idxs, local_idx: idxs, pots: repeat_int(n, 0))
}
struct RelGuardFixture { env: [ScalarDomain], guards: [Guard] }
make_rel_guards(n: int) -> RelGuardFixture {
  iv = sdom_int_interval(iv_closed(#finite(v: 0), #finite(v: 1000)));
  env = loop i { initial .acc: [ScalarDomain] = []; while i < n; acc' = acc.push(iv); }.acc;
  guards = loop i { initial .gs: [Guard] = []; while i + 1 < n; gs' = gs.push(#varCmpVar(x: VarId(id: i), op: #le, y: VarId(id: i + 1))); }.gs;
  RelGuardFixture(env:, guards:)
}
make_slash_str(n: int) -> Utf8String = loop i { initial .s = "m"; while i < n; s' = s ++ "  /  s"; }.s;
span_clamp_o1(bs: Bytes) -> int = clamp_source_len_bytes(bs, bs.len + 8);
ds_dense_map_sentinel_o1(m: DenseMap) -> int { (m1, p) = dense_map_insert(m, u32_max(), 99); match p { #none -> m1.len, _ -> -1 } }
span_clamp_crlf_o1(bs: Bytes) -> int = clamp_source_len_bytes(bs, bs.len - 1);
diff_scc_eq_chain_linear(fx: EqSccFixture) -> int = match solve_mixed_scc(fx.csr, fx.comp_of, 0, fx.comp, fx.local_idx, fx.pots) { #mixedOk(ps) -> get_int(ps, ps.len - 1, 0), _ -> -1 };
preimage_rel_chain_nlogn(fx: RelGuardFixture) -> int = match narrow_guards(fx.env, fx.guards) { #preOk(#preNarrowed(out)) -> out.len, _ -> -1 };
collapse_slash_linear(s: Utf8String) -> int = collapse_slash_spaces(s).byte_len();
blake3_xof_linear(n: int) -> int = blake3_new().finalize_xof(n).len;
wto_landmarks_nlogn(xs: [int]) -> int = wto_config_landmarks(wto_config_with_landmarks(wto_config_new(), xs)).len;
collapse_slash_quadratic(n: int) -> int {
  s = make_slash_str(n);
  loop i { initial .acc = 0; while i < n; acc' = acc + collapse_slash_linear(s); }.acc
}
main() -> int = 0;
"#;

const SCALING_KERNEL_ENTRY: &str = r#"//! PMU scaling entry for kernel deltas + PSeq/UF/Sweep hardening.
import kernel.coll_store.{CollStore, coll_store_from_vals};
import kernel.error.{builtin_atoms_from_interner, opt_interner_none};
import kernel.eval_state.{eval_session_memo_stats, eval_session_new, eval_session_with_func_memo};
import kernel.eval_types.{FuncMemoTable, eval_config_default, func_memo_table_new};
import kernel.eval_wire.{eval_session_eval};
import kernel.join_nway_sweep.{IvTriple, sweep_interval_overlaps};
import kernel.port.{memory_ports_new};
import kernel.prim_str_ext.{store_pvec_vals};
import kernel.pseq.{EMPTY_SEQ, PSeqArena, pseq_arena_new, pseq_push, pseq_to_vec};
import kernel.remap_classes.{ClassEdge, build_min_key_classes};
import kernel.term.{TermArena, term_alloc, term_arena_new};
import kernel.type_test.{eval_test_or_interval_set_store};
import kernel.value_types.{TermId, ValArena, ValId, val_arena_new, val_bytes, val_get, val_i64};
import intern.interner.{interner_intern, interner_new};
import num.int.convert.{int_to_i64};

struct TypeTestFixture { store: CollStore, spec_val: ValId, arr_val: ValId }
make_type_test_fixture(n: int) -> TypeTestFixture {
  spec = [90, 69, 68, 84, 89, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 160, 134, 1, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0];
  (va1, spec_val) = val_bytes(val_arena_new(), spec);
  built = loop i { initial .va = va1; initial .xs: [ValId] = []; while i < n; (va2, v) = val_i64(va, i); va' = va2; xs' = xs.push(v); };
  (store, arr_val) = store_pvec_vals(coll_store_from_vals(built.va), built.xs);
  TypeTestFixture(store:, spec_val:, arr_val:)
}
struct MemoFixture { arena: TermArena, vals: ValArena, root: TermId, body: TermId }
make_memo_fixture(n: int) -> MemoFixture {
  (it0, _atoms) = builtin_atoms_from_interner(interner_new());
  (it1, sym_a) = interner_intern(it0, "a"); (_it2, sym_f) = interner_intern(it1, "f");
  (va1, v1) = val_i64(val_arena_new(), 1);
  (ta1, t_a) = term_alloc(term_arena_new(), #var(sym_a)); (ta2, t_1) = term_alloc(ta1, #lit(v1));
  (ta3, body) = term_alloc(ta2, #prim(#add, [t_a, t_1])); (ta4, t_lam) = term_alloc(ta3, #lambda([sym_a], body));
  (ta5, t_f) = term_alloc(ta4, #var(sym_f));
  chain = loop i {
    initial .ta = ta5; initial .va = va1; initial .acc = t_1; while i < n;
    (va2, vi) = val_i64(va, i); (tb1, t_i) = term_alloc(ta, #lit(vi));
    (tb2, c1) = term_alloc(tb1, #app(t_f, [t_i])); (tb3, c2) = term_alloc(tb2, #app(t_f, [t_i]));
    (tb4, s1) = term_alloc(tb3, #prim(#add, [acc, c1])); (tb5, s2) = term_alloc(tb4, #prim(#add, [s1, c2]));
    ta' = tb5; va' = va2; acc' = s2;
  };
  (ta_fin, root) = term_alloc(chain.ta, #letBind(sym_f, t_lam, chain.acc));
  MemoFixture(arena: ta_fin, vals: chain.va, root:, body:)
}
struct PSeqFixture { arena: PSeqArena, root: int }
make_pseq_fixture(n: int) -> PSeqFixture {
  st = loop i { initial .a = pseq_arena_new(16); initial .r = EMPTY_SEQ; while i < n; (a1, r1) = pseq_push(a, r, i); a' = a1; r' = r1; };
  PSeqFixture(arena: st.a, root: st.r)
}
struct RemapFixture { va: ValArena, nodes: [ValId], edges: [ClassEdge], ivs: [IvTriple] }
make_remap_fixture(n: int) -> RemapFixture {
  ns = loop i { initial .va = val_arena_new(); initial .vs: [ValId] = []; while i < n + 2; (v1, vid) = val_i64(va, i); va' = v1; vs' = vs.push(vid); };
  es = loop i { initial .out: [ClassEdge] = []; while i + 1 < n; out' = out.push(ClassEdge(a: ns.vs[i] else #outOfBounds -> ValId(raw: 0), b: ns.vs[i + 1] else #outOfBounds -> ValId(raw: 0))); }.out;
  ivs = loop i { initial .out: [IvTriple] = []; while i < n; lo = ns.vs[i] else #outOfBounds -> ValId(raw: 0); hi = ns.vs[i + 2] else #outOfBounds -> ValId(raw: 0); out' = out.push(IvTriple(lo:, hi:, idx: i, val: lo)); }.out;
  RemapFixture(va: ns.va, nodes: ns.vs.slice(0, n), edges: es, ivs:)
}
kernel_type_test_array_linear(fx: TypeTestFixture) -> int = match eval_test_or_interval_set_store(fx.store, [fx.spec_val, fx.arr_val]) { #ok(st, v) -> match val_get(st.vals, v) { #bool(true) -> 1, _ -> 0 }, _ -> -1 };
kernel_memo_chain_linear(fx: MemoFixture) -> int {
  (_it, atoms) = builtin_atoms_from_interner(interner_new());
  tbl = FuncMemoTable(fn_bodies: func_memo_table_new().fn_bodies.set(fx.body.raw, 0));
  s0 = eval_session_with_func_memo(eval_session_new(fx.arena, fx.vals, Map(), memory_ports_new(), atoms, eval_config_default()), tbl);
  match eval_session_eval(s0, fx.root) {
    #ok(s1, v) -> { (hits, _m) = eval_session_memo_stats(s1); vi = match val_get(s1.store.vals, v) { #int(k) -> int_to_i64(k) else #none -> 0, _ -> 0 }; hits + (if vi > 0 then 1 else 0) },
    _ -> -1,
  }
}
kernel_pseq_to_vec_linear(fx: PSeqFixture) -> int = pseq_to_vec(fx.arena, fx.root).len;
kernel_remap_classes_nlogn(fx: RemapFixture) -> int { (va1, cls) = build_min_key_classes(fx.va, fx.nodes, fx.edges, opt_interner_none()); match val_get(va1, cls) { #family(fs) -> fs.len, _ -> -1 } }
kernel_join_sweep_nlogn(fx: RemapFixture) -> int { (_, ov) = sweep_interval_overlaps(fx.va, fx.ivs, fx.ivs, true, opt_interner_none()); ov.len }
main() -> int = 0;
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Res<Self> {
        static SEQ: AtomicU64 = AtomicU64::new(1);
        let dir = std::env::temp_dir().join(format!(
            "zed_r8_delta_scale_{tag}_{}_{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn copy_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for ent in fs::read_dir(src)? {
        let ent = ent?;
        let to = dst.join(ent.file_name());
        if ent.file_type()?.is_dir() {
            copy_tree(&ent.path(), &to)?;
        } else {
            fs::copy(ent.path(), &to)?;
        }
    }
    Ok(())
}

struct JitBench {
    unit: CompiledUnit,
    jit: JitModule,
}

impl JitBench {
    fn compile(tag: &str, pkgs: &[&str], entry_src: &str) -> Res<Self> {
        let tmp = TempDirGuard::new(tag)?;
        fs::write(tmp.0.join("zed.manifest"), MANIFEST)?;
        let selfhost = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        for pkg in pkgs {
            copy_tree(&selfhost.join(pkg), &tmp.0.join(pkg))?;
        }
        let entry = tmp.0.join("entry.zed");
        fs::write(&entry, entry_src)?;
        let ws = load_workspace_from_file(
            &entry,
            &PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                ..PackageConfig::default()
            },
        )?;
        assert!(
            !ws.has_errors(),
            "[{tag}] load failed:\n{}",
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
        );
        let unit = compile_source_with_mode(
            tag,
            &link_workspace_to_source(&ws),
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "[{tag}] compile failed:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn func_id(&self, name: &str) -> Res<FuncId> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let idx = self
            .unit
            .residual()
            .ok_or("missing residual")?
            .residual_module
            .funcs
            .values()
            .position(|f| f.name == sym)
            .ok_or_else(|| format!("missing residual `{name}`"))?;
        Ok(FuncId(u32::try_from(idx)?))
    }

    fn call_i64(&self, fid: FuncId, rt: &mut RtContext, arg: &OwnedWord, failed: &mut bool) -> i64 {
        let Ok(val) = self.jit.call_func_owned(fid, rt, &[black_box(arg)]) else {
            *failed = true;
            return 0;
        };
        let obs = val
            .as_ref(&rt.heap)
            .ok()
            .and_then(|r| r.as_int())
            .unwrap_or_else(|| {
                *failed = true;
                0
            });
        if rt.heap.release(val).is_err() {
            *failed = true;
        }
        black_box(obs)
    }
}

fn verify_and_log(name: &str, rep: &ScalingReport, mode: u8, max_ratio: f64) -> TestRes {
    if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[{name}] {:?} work {} -> {} ({:.3}x), bytes {} -> {} ({:?})",
        rep.metric,
        rep.work_small,
        rep.work_large,
        rep.work_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.bytes_ratio
    );
    match mode {
        0 => {
            rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
            rep.assert_bytes(BytesExpectation::ExpectZero)?;
        }
        1 => {
            rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
            rep.assert_bytes(BytesExpectation::MustAllocate)?;
            assert!(
                rep.bytes_ratio.is_some_and(|r| r <= 1.5),
                "[{name}] O(1) bytes ratio {:?} > 1.5x",
                rep.bytes_ratio
            );
        }
        _ => {
            rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
            rep.assert_bytes(BytesExpectation::MustAllocate)?;
            assert!(
                rep.work_ratio <= max_ratio,
                "[{name}] work {:.3}x > {max_ratio}x",
                rep.work_ratio
            );
            assert!(
                rep.bytes_ratio.is_some_and(|r| r <= max_ratio),
                "[{name}] bytes {:?} > {max_ratio}x",
                rep.bytes_ratio
            );
        }
    }
    Ok(())
}

#[test]
fn pinned_delta_sync_l0_and_domains_scaling() -> TestRes {
    let jb = JitBench::compile(
        "delta_l0_dom_scale",
        &["span", "hash", "ds", "domains"],
        SCALING_L0_DOM_ENTRY,
    )?;
    let mut rt = RtContext::default();
    let mk = |name: &str, n: i64, r: &mut RtContext| -> Res<OwnedWord> {
        let f = jb.func_id(name)?;
        Ok(jb.jit.call_func_owned(f, r, &[&OwnedWord::int(n)])?)
    };
    let (bs_s, bs_l) = (
        mk("make_crlf_bytes", 256, &mut rt)?,
        mk("make_crlf_bytes", 2048, &mut rt)?,
    );
    let (dm_s, dm_l) = (
        mk("make_dense_map", 64, &mut rt)?,
        mk("make_dense_map", 512, &mut rt)?,
    );
    let (dg_s, dg_l) = (
        mk("make_eq_scc_fixture", 128, &mut rt)?,
        mk("make_eq_scc_fixture", 1024, &mut rt)?,
    );
    let (rg_s, rg_l) = (
        mk("make_rel_guards", 32, &mut rt)?,
        mk("make_rel_guards", 256, &mut rt)?,
    );
    let (sl_s, sl_l) = (
        mk("make_slash_str", 128, &mut rt)?,
        mk("make_slash_str", 1024, &mut rt)?,
    );
    let (lm_s, lm_l) = (
        mk("make_landmarks", 512, &mut rt)?,
        mk("make_landmarks", 4096, &mut rt)?,
    );
    let (xof_s, xof_l) = (OwnedWord::int(256), OwnedWord::int(2048));

    let mut slash_rep = None;
    for &(name, small_n, pair, mode, max_r) in &[
        ("span_clamp_o1", 256usize, [&bs_s, &bs_l], 0u8, 1.5),
        ("span_clamp_crlf_o1", 256, [&bs_s, &bs_l], 1, 1.5),
        ("ds_dense_map_sentinel_o1", 64, [&dm_s, &dm_l], 1, 1.5),
        ("diff_scc_eq_chain_linear", 128, [&dg_s, &dg_l], 2, 10.5),
        ("preimage_rel_chain_nlogn", 32, [&rg_s, &rg_l], 2, 10.5),
        ("collapse_slash_linear", 128, [&sl_s, &sl_l], 2, 9.0),
        ("blake3_xof_linear", 256, [&xof_s, &xof_l], 2, 9.0),
        ("wto_landmarks_nlogn", 512, [&lm_s, &lm_l], 2, 10.5),
    ] {
        let fid = jb.func_id(name)?;
        let mut failed = false;
        let rep = check_scaling(
            name,
            small_n,
            3,
            |n| pair[usize::from(n != small_n)],
            |arg| jb.call_i64(fid, &mut rt, arg, &mut failed),
        )?;
        assert!(!failed, "[{name}] call failed");
        verify_and_log(name, &rep, mode, max_r)?;
        if name == "collapse_slash_linear" {
            slash_rep = Some(rep);
        }
    }

    let lin = slash_rep.ok_or("missing slash report")?;
    assert!(matches!(
        lin.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    let quad_fid = jb.func_id("collapse_slash_quadratic")?;
    let mut q_failed = false;
    let q_res = check_scaling(
        "collapse_slash_quadratic_neg_ctrl",
        16,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| jb.call_i64(quad_fid, &mut rt, arg, &mut q_failed),
    );
    assert!(!q_failed && matches!(q_res, Err(BenchError::WorkLimitExceeded { .. })));

    for w in [
        bs_s, bs_l, dm_s, dm_l, dg_s, dg_l, rg_s, rg_l, sl_s, sl_l, lm_s, lm_l,
    ] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "RtHeap leaked");
    Ok(())
}

#[test]
fn pinned_delta_sync_kernel_scaling() -> TestRes {
    let jb = JitBench::compile(
        "delta_kernel_scale",
        &["span", "ds", "num", "intern", "hash", "kernel"],
        SCALING_KERNEL_ENTRY,
    )?;
    let mut rt = RtContext::default();
    let mk = |name: &str, n: i64, r: &mut RtContext| -> Res<OwnedWord> {
        let f = jb.func_id(name)?;
        Ok(jb.jit.call_func_owned(f, r, &[&OwnedWord::int(n)])?)
    };
    let (tt_s, tt_l) = (
        mk("make_type_test_fixture", 64, &mut rt)?,
        mk("make_type_test_fixture", 512, &mut rt)?,
    );
    let (mm_s, mm_l) = (
        mk("make_memo_fixture", 16, &mut rt)?,
        mk("make_memo_fixture", 128, &mut rt)?,
    );
    let (ps_s, ps_l) = (
        mk("make_pseq_fixture", 256, &mut rt)?,
        mk("make_pseq_fixture", 2048, &mut rt)?,
    );
    let (rm_s, rm_l) = (
        mk("make_remap_fixture", 512, &mut rt)?,
        mk("make_remap_fixture", 4096, &mut rt)?,
    );

    for &(name, small_n, pair, max_r) in &[
        (
            "kernel_type_test_array_linear",
            64usize,
            [&tt_s, &tt_l],
            10.5,
        ),
        ("kernel_memo_chain_linear", 16, [&mm_s, &mm_l], 10.5),
        ("kernel_pseq_to_vec_linear", 256, [&ps_s, &ps_l], 9.0),
        ("kernel_remap_classes_nlogn", 512, [&rm_s, &rm_l], 10.5),
        ("kernel_join_sweep_nlogn", 512, [&rm_s, &rm_l], 10.5),
    ] {
        let fid = jb.func_id(name)?;
        let mut failed = false;
        let rep = check_scaling(
            name,
            small_n,
            3,
            |n| pair[usize::from(n != small_n)],
            |arg| jb.call_i64(fid, &mut rt, arg, &mut failed),
        )?;
        assert!(!failed, "[{name}] call failed");
        verify_and_log(name, &rep, 2, max_r)?;
    }

    for w in [tt_s, tt_l, mm_s, mm_l, ps_s, ps_l, rm_s, rm_l] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "RtHeap leaked");
    Ok(())
}
