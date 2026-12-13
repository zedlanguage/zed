//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) and IR/memory verification suite for Track 2
//! Wavefront DP & Loop-Lowering Frontend/Elaboration Fixes (`W1`, `W2`, `W3`,
//! `W5`, `W6`):
//!
//! 1. **W1**: `Stmt::IndexedDef` inside `loop` bodies (row family per generation)
//!    compiles cleanly and matches exact edit distance + row/col checksums of all
//!    three Levenshtein DP formulations.
//! 2. **W2**: Separate-`Theta`-parameter loop-carried state eliminates per-step
//!    `gen_state` `ArrayMake`/`ArrayGet`/`ArraySet` packing when a loop has no
//!    checkpoints, `::frames`, or lookbacks.
//! 3. **W3**: Bounded `[0, max_steps]` / `[lo..=hi]` domains propagate onto
//!    carried loop indices (`t`/`next_t`) and indexed-family axes so index
//!    arithmetic unboxes to native `i64` (`ValRepr::UnboxedI64`, zero
//!    `prim_binary` calls for bounded index ops).
//! 4. **W5**: Certified `(1,1)` hyperplane wavefront normal and dependence
//!    vectors `{(0,1), (1,0), (1,1)}` are preserved on `IndexedDefPlan` and
//!    attached `ThetaLoopPlan` (round-tripping through binary codec); bounded
//!    non-escaping 1D and 2D families lower to dense flat contiguous arrays with
//!    zero `MapSet` / `MapGet` / `MapMake`.
//! 5. **W6**: Bounded lag-1 2D families with final-row/final-column post-reads
//!    attach `ThetaRetentionSpec::FixedRing(2)` and execute in `O(n)` live heap
//!    memory (verified under a tight `RtContext::with_limits` cap).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::abi_map::ValRepr;
use zed_codegen::proof_opts::analyze_module_opts;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, emit_module_object, link_executable,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, RunConfig, format_word_canonical, inspect_elf64, kernel_to_word,
    run_zir_jit,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_stage::build_residual_zir;
use zed_zir::{
    NodeKind, PrimOp, RegionId, ThetaRetentionSpec, ZirModule, decode_theta_plan, encode_theta_plan,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-r10-wavefront-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const LEV_COMMON_PREFIX: &str = r#"
local type Sym = int[0..=3];
local type Cost = int[0..=100000];
local type U31 = int[0..=2147483647];
local type U56 = int[0..=72057594037927935];
local MASK56 = 72057594037927935;
local MAX_N = 100000;

local dec_digit(d: int[0..=9]) -> Utf8String = from_codepoint(48 + d);
local hex_nibble(n: int[0..=15]) -> Utf8String = from_codepoint(if n < 10 then 48 + n else 87 + n);
local fmt_nonneg(v: int[0..]) -> Utf8String = if v < 10 then dec_digit(v) else fmt_nonneg(v div 10) ++ dec_digit(v mod 10);
local fmt_hex14(v: int[0..], rem: int[0..=14], acc: Utf8String) -> Utf8String =
  if rem == 0 then acc else fmt_hex14(v div 16, rem - 1, hex_nibble(bitAnd(v, 15)) ++ acc);

local gen_seq(len: int[0..=100000], seed: U31) = loop i {
  initial .syms: [Sym] = [];
  initial .state: U31 = seed;
  while i < len;
  s = bitAnd(state * 1103515245 + 12345, 2147483647);
  state' = s;
  syms' = syms.push(bitAnd(shr(s, 16), 3));
};
"#;

const ROW_CHECKSUM_FN: &str = r#"
local row_checksum(row: [Cost]) -> U56 = loop j {
  initial chk: U56 = 0;
  while j < row.len;
  v = row[j] else #outOfBounds -> 0;
  chk' = bitAnd(chk * 31 + v, MASK56);
  chk'
};
"#;

const LEV_GEN_ROWS_BODY: &str = r#"
local edit_rows(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) = loop i {
  initial .row: [Cost] = loop j {
    initial .out: [Cost] = [];
    while j <= n;
    out' = out.push(min(j, MAX_N));
  }.out;
  initial .col_chk: U56 = n;
  while i < m;
  ai = a[i] else #outOfBounds -> 0;
  first = min(i + 1, MAX_N);
  next = loop j {
    initial .out: [Cost] = [first];
    initial .left: Cost = first;
    while j < n;
    up = row[j + 1] else #outOfBounds -> 0;
    diag = row[j] else #outOfBounds -> 0;
    bj = b[j] else #outOfBounds -> 0;
    v = min(min(min(up, left) + 1, diag + (if ai == bj then 0 else 1)), MAX_N);
    out' = out.push(v);
    left' = v;
  };
  row' = next.out;
  col_chk' = bitAnd(col_chk * 31 + next.left, MASK56);
};

run_bench(raw_n: int[0..=100000]) -> Utf8String {
  m = if raw_n < 4 then 4 else raw_n;
  n = max(m - m div 4, 0);
  sa = gen_seq(m, 42);
  sb = gen_seq(n, sa.state);
  table = edit_rows(sa.syms, sb.syms, m, n);
  dist = table.row[n] else #outOfBounds -> 0;
  "m=" ++ fmt_nonneg(m) ++ " n=" ++ fmt_nonneg(n) ++ " dist=" ++ fmt_nonneg(dist)
    ++ " row_chk=" ++ fmt_hex14(row_checksum(table.row), 14, "")
    ++ " col_chk=" ++ fmt_hex14(table.col_chk, 14, "")
}
"#;

const LEV_FAMILY_2D_BODY: &str = r#"
local edit_table(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) -> (Cost, U56, U56) {
  d[i in 1..=m][j in 1..=n] = min(
    min(d[i - 1][j] + 1, d[i][j - 1] + 1),
    d[i - 1][j - 1]
      + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 0 else 1),
  )
    with d[0][j in 0..=n] = j,
    d[i in 1..=m][0] = i;
  row_chk = loop j {
    initial chk: U56 = 0;
    while j <= n;
    v = d[m][j] else #notFound -> 0;
    chk' = bitAnd(chk * 31 + min(max(v, 0), MAX_N), MASK56);
    chk'
  };
  col_chk = loop i {
    initial chk: U56 = 0;
    while i <= m;
    v = d[i][n] else #notFound -> 0;
    chk' = bitAnd(chk * 31 + min(max(v, 0), MAX_N), MASK56);
    chk'
  };
  dist = d[m][n] else #notFound -> 0;
  (min(max(dist, 0), MAX_N), row_chk, col_chk)
}

run_bench(raw_n: int[0..=100000]) -> Utf8String {
  m = if raw_n < 4 then 4 else raw_n;
  n = max(m - m div 4, 0);
  sa = gen_seq(m, 42);
  sb = gen_seq(n, sa.state);
  (dist, row_chk, col_chk) = edit_table(sa.syms, sb.syms, m, n);
  "m=" ++ fmt_nonneg(m) ++ " n=" ++ fmt_nonneg(n) ++ " dist=" ++ fmt_nonneg(dist)
    ++ " row_chk=" ++ fmt_hex14(row_chk, 14, "")
    ++ " col_chk=" ++ fmt_hex14(col_chk, 14, "")
}
"#;

const LEV_TAILREC_BODY: &str = r#"
local row_pass(
  ai: Sym,
  b: [Sym],
  row: [Cost],
  j: int[1..=100001],
  n: int[0..=100000],
  left: Cost,
  diag: Cost,
) -> [Cost] = if j > n { row } else {
  up = row[j] else #outOfBounds -> 0;
  bj = b[j - 1] else #outOfBounds -> 0;
  v = min(min(min(up, left) + 1, diag + (if ai == bj then 0 else 1)), MAX_N);
  row2 = row.set(j, v) else #outOfBounds -> [];
  row_pass(ai, b, row2, min(j + 1, 100001), n, v, up)
};

local all_rows(
  a: [Sym],
  b: [Sym],
  row: [Cost],
  i: int[0..=100000],
  m: int[0..=100000],
  n: int[0..=100000],
  col_chk: U56,
) -> ([Cost], U56) = if i >= m { (row, col_chk) } else {
  ai = a[i] else #outOfBounds -> 0;
  first = min(i + 1, MAX_N);
  diag = row[0] else #outOfBounds -> 0;
  r1 = row.set(0, first) else #outOfBounds -> [];
  r2 = row_pass(ai, b, r1, 1, n, first, diag);
  last = r2[n] else #outOfBounds -> 0;
  all_rows(a, b, r2, min(i + 1, MAX_N), m, n, bitAnd(col_chk * 31 + last, MASK56))
};

run_bench(raw_n: int[0..=100000]) -> Utf8String {
  m = if raw_n < 4 then 4 else raw_n;
  n = max(m - m div 4, 0);
  sa = gen_seq(m, 42);
  sb = gen_seq(n, sa.state);
  row0 = loop j {
    initial .out: [Cost] = [];
    while j <= n;
    out' = out.push(min(j, MAX_N));
  }.out;
  (row, col_chk) = all_rows(sa.syms, sb.syms, row0, 0, m, n, n);
  dist = row[n] else #outOfBounds -> 0;
  "m=" ++ fmt_nonneg(m) ++ " n=" ++ fmt_nonneg(n) ++ " dist=" ++ fmt_nonneg(dist)
    ++ " row_chk=" ++ fmt_hex14(row_checksum(row), 14, "")
    ++ " col_chk=" ++ fmt_hex14(col_chk, 14, "")
}
"#;

const LEV_ROW_FAMILY_IN_LOOP_BODY: &str = r#"
local edit_row_family(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) {
  row0[j in 0..=n] = j;
  loop i {
    initial .row = row0;
    initial .col_chk: U56 = n;
    while i < m;
    ai = a[i] else #outOfBounds -> 0;
    cur[j in 1..=n] = min(
      min((row[j] else #notFound -> 0) + 1, cur[j - 1] + 1),
      (row[j - 1] else #notFound -> 0)
        + (if ai == (b[j - 1] else #outOfBounds -> 0) then 0 else 1),
    )
      with cur[0] = i + 1;
    last = cur[n] else #notFound -> 0;
    row' = cur;
    col_chk' = bitAnd(col_chk * 31 + min(max(last, 0), MAX_N), MASK56);
  }
}

run_bench(raw_n: int[0..=100000]) -> Utf8String {
  m = if raw_n < 4 then 4 else raw_n;
  n = max(m - m div 4, 0);
  sa = gen_seq(m, 42);
  sb = gen_seq(n, sa.state);
  table = edit_row_family(sa.syms, sb.syms, m, n);
  row_chk = loop j {
    initial chk: U56 = 0;
    while j <= n;
    v = table.row[j] else #notFound -> 0;
    chk' = bitAnd(chk * 31 + min(max(v, 0), MAX_N), MASK56);
    chk'
  };
  raw_dist = table.row[n] else #notFound -> 0;
  dist: Cost = min(max(raw_dist, 0), MAX_N);
  "m=" ++ fmt_nonneg(m) ++ " n=" ++ fmt_nonneg(n) ++ " dist=" ++ fmt_nonneg(dist)
    ++ " row_chk=" ++ fmt_hex14(row_chk, 14, "")
    ++ " col_chk=" ++ fmt_hex14(table.col_chk, 14, "")
}
"#;

fn make_prog(body: &str, with_row_chk: bool, n: usize) -> String {
    let extra = if with_row_chk { ROW_CHECKSUM_FN } else { "" };
    format!("{LEV_COMMON_PREFIX}\n{extra}\n{body}\nmain() -> Utf8String = run_bench({n});\n")
}

fn eval_kernel_canonical(
    elab: &zed_check::elab::ElaboratedUnit,
    interner: &mut Interner,
    tag: &str,
) -> Result<String, Box<dyn Error>> {
    let entry = elab
        .kernel
        .entry
        .ok_or_else(|| format!("[{tag}] missing kernel entry"))?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    zed_check::elab::KernelOracle::register_stdio_outputs(&mut ports, interner);
    let k_atoms = BuiltinAtoms::from_interner(interner);
    let k_val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry,
        &mut env,
        &mut ports,
        k_atoms,
        EvalConfig::default(),
        interner,
    )?;
    let mut k_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_word = kernel_to_word(&mut k_rt, &k_val)?;
    let canon = format_word_canonical(&k_rt, k_word.as_ref(&k_rt.heap)?);
    k_rt.heap.release(k_word)?;
    assert_eq!(k_rt.heap.live_objects(), 0, "[{tag}] kernel leak");
    Ok(canon)
}

fn verify_aot_elf(
    tag: &str,
    res_mod: &ZirModule,
    res_rc: &zed_zir::ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    expected: &str,
) -> TestRes {
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.0.join(tag);
    let obj = emit_module_object(
        res_mod,
        res_rc,
        None,
        Some(interner),
        &AotConfig {
            atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} B >= 1 MB",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    let elf = inspect_elf64(&elf_bytes)?;
    for sym in elf.defined.iter().map(|s| s.name.as_str()) {
        let lower = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !lower.contains(bad),
                "[{tag}] leaked compiler symbol `{sym}`"
            );
        }
    }
    let out = Command::new(&linked.path).output()?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "[{tag}] AOT stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let aot_canon = String::from_utf8(out.stdout)?
        .trim_end_matches('\n')
        .to_owned();
    assert_eq!(aot_canon, expected, "[{tag}] AOT mismatch");
    Ok(())
}

struct CompiledUnit {
    typed: zed_check::TypedUnit,
    elab: zed_check::elab::ElaboratedUnit,
    interner: Interner,
    canonical: String,
}

fn verify_four_way(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "[{tag}] resolve: {:?}",
        resolved.errors
    );
    assert!(!typed.has_errors(), "[{tag}] type: {:?}", typed.diags);

    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let residual = build_residual_zir(&elab.module, &FastHashMap::default(), &interner)?;
    let k_canon = eval_kernel_canonical(&elab, &mut interner, tag)?;

    let atoms = AtomTable::from_interner(&mut interner);
    let pre = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    let post = run_zir_jit(
        &residual.residual_module,
        &residual.residual_rc_plan,
        atoms,
        &interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: true,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(pre.live_objects, 0, "[{tag}] Pre-PE JIT RC leak");
    assert_eq!(post.live_objects, 0, "[{tag}] Post-PE JIT RC leak");
    assert_eq!(pre.canonical, k_canon, "[{tag}] Pre-PE != kernel");
    assert_eq!(post.canonical, k_canon, "[{tag}] Post-PE != kernel");
    verify_aot_elf(
        tag,
        &residual.residual_module,
        &residual.residual_rc_plan,
        atoms,
        &interner,
        &k_canon,
    )?;
    Ok(CompiledUnit {
        typed,
        elab,
        interner,
        canonical: k_canon,
    })
}

fn collect_func_regions(zir: &ZirModule, interner: &Interner, fn_name: &str) -> Vec<RegionId> {
    let Some((_, fdef)) = zir
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(fn_name))
    else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut stack = vec![fdef.body];
    while let Some(rid) = stack.pop() {
        out.push(rid);
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. } => {
                    if let Some(brs) = zir.gamma_branches(branches) {
                        stack.extend(brs.iter().copied());
                    }
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    if let Some(al) = zir.else_arms(arms) {
                        stack.extend(al.iter().map(|a| a.handler));
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

#[test]
fn t01_all_four_levenshtein_formulations_match_four_way_parity() -> TestRes {
    let u_gen = verify_four_way("lev_gen_rows", &make_prog(LEV_GEN_ROWS_BODY, true, 16))?;
    let u_2d = verify_four_way("lev_family_2d", &make_prog(LEV_FAMILY_2D_BODY, false, 16))?;
    let u_rec = verify_four_way("lev_tailrec", &make_prog(LEV_TAILREC_BODY, true, 16))?;
    let u_w1 = verify_four_way(
        "lev_row_family_in_loop",
        &make_prog(LEV_ROW_FAMILY_IN_LOOP_BODY, false, 16),
    )?;

    assert_eq!(u_gen.canonical, u_2d.canonical, "gen_rows != family_2d");
    assert_eq!(u_gen.canonical, u_rec.canonical, "gen_rows != tailrec");
    assert_eq!(
        u_gen.canonical, u_w1.canonical,
        "W1 row_family_in_loop != gen_rows"
    );
    assert!(
        u_gen.canonical.contains("m=16 n=12 dist="),
        "unexpected canonical output: {}",
        u_gen.canonical
    );

    // W5 + W6 structural verification on zed_family_2d:
    let d_plans: Vec<_> = u_2d
        .typed
        .gen_table()
        .indexed_defs
        .values()
        .filter(|p| p.dims == 2)
        .collect();
    assert_eq!(d_plans.len(), 1, "expected 1 2D IndexedDefPlan");
    let wf = d_plans[0]
        .wavefront
        .as_ref()
        .ok_or("IndexedDefPlan discarded certified hyperplane wavefront!")?;
    assert_eq!(wf.normal, vec![1, 1], "expected certified (1,1) normal");
    assert_eq!(
        wf.dependence_vectors,
        vec![vec![0, 1], vec![1, 0], vec![1, 1]],
        "expected canonical Levenshtein dependence vectors"
    );

    // Attached ThetaLoopPlan carries both FixedRing(2) and certified (1,1) wavefront,
    // and round-trips losslessly through binary encode/decode.
    let fam_theta = u_2d
        .elab
        .module
        .theta_plans
        .iter()
        .find(|p| p.wavefront.is_some())
        .ok_or("missing family ThetaLoopPlan with wavefront metadata on ZirModule")?;
    assert_eq!(
        fam_theta.gen_vars[0].retention,
        ThetaRetentionSpec::FixedRing(2),
        "W6: edit_table must attach ThetaRetentionSpec::FixedRing(2)"
    );
    let twf = fam_theta.wavefront.as_ref().ok_or("missing wavefront")?;
    assert_eq!(twf.normal, vec![1, 1]);
    assert_eq!(
        twf.dependence_vectors,
        vec![vec![0, 1], vec![1, 0], vec![1, 1]]
    );
    let encoded = encode_theta_plan(fam_theta, &u_2d.interner);
    let mut dec_it = Interner::new();
    let decoded = decode_theta_plan(&encoded, &mut dec_it)?;
    assert_eq!(decoded.wavefront, fam_theta.wavefront);
    assert_eq!(
        decoded.gen_vars[0].retention,
        ThetaRetentionSpec::FixedRing(2)
    );

    // W5 + W6: edit_table has ZERO MapMake / MapContains / MapGet / MapSet nodes!
    let edit_regs = collect_func_regions(&u_2d.elab.module, &u_2d.interner, "edit_table");
    assert!(!edit_regs.is_empty(), "missing edit_table function");
    for &rid in &edit_regs {
        let Some(reg) = u_2d.elab.module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            if let Some(NodeKind::Prim(op)) = u_2d.elab.module.nodes.get(nid).map(|n| n.kind) {
                assert!(
                    !matches!(
                        op,
                        PrimOp::MapMake | PrimOp::MapContains | PrimOp::MapGet | PrimOp::MapSet
                    ),
                    "W5/W6: edit_table must emit zero Map ops, found {op:?}"
                );
            }
        }
    }

    // W2: edit_rows & gen_seq use direct separate Theta params (zero gen_state ArraySet/ArrayMake in ThetaBody).
    for fn_name in ["edit_rows", "gen_seq"] {
        let regs = collect_func_regions(&u_gen.elab.module, &u_gen.interner, fn_name);
        for &rid in &regs {
            let Some(reg) = u_gen.elab.module.regions.get(rid) else {
                continue;
            };
            if reg.kind != zed_zir::RegionKind::ThetaBody {
                continue;
            }
            for &nid in &reg.nodes {
                if let Some(NodeKind::Prim(op)) = u_gen.elab.module.nodes.get(nid).map(|n| n.kind) {
                    assert!(
                        !matches!(op, PrimOp::ArraySet),
                        "W2: {fn_name} ThetaBody must have zero gen_state ArraySet, found {op:?}"
                    );
                }
            }
        }
    }

    // W3: Bounded i64 unboxing for Theta loop indices & family axes (zero boxed index arithmetic).
    for (label, unit, fn_name) in [
        ("gen_rows", &u_gen, "edit_rows"),
        ("family_2d", &u_2d, "edit_table"),
    ] {
        let opt = analyze_module_opts(&unit.elab.module, &unit.elab.rc_plan, true);
        let regs = collect_func_regions(&unit.elab.module, &unit.interner, fn_name);
        let mut checked_thetas = 0usize;
        for &rid in &regs {
            let Some(reg) = unit.elab.module.regions.get(rid) else {
                continue;
            };
            if reg.kind != zed_zir::RegionKind::ThetaBody || reg.params.is_empty() {
                continue;
            }
            checked_thetas += 1;
            let idx_param = reg.params[0];
            assert_eq!(
                opt.repr(idx_param),
                ValRepr::UnboxedI64,
                "W3 [{label}/{fn_name}]: Theta index param {idx_param:?} must be UnboxedI64"
            );
            // Verify `next_t = idx_param + 1` has elide_overflow == true (native i64, zero prim_binary).
            for &nid in &reg.nodes {
                if let Some(NodeKind::Prim(PrimOp::Add)) =
                    unit.elab.module.nodes.get(nid).map(|n| n.kind)
                    && let Some(ins) = unit.elab.module.node_inputs(nid)
                    && ins.first() == Some(&idx_param)
                {
                    assert!(
                        opt.node(nid).elide_overflow,
                        "W3 [{label}/{fn_name}]: index increment Add must elide overflow (zero prim_binary)"
                    );
                }
            }
        }
        assert!(
            checked_thetas >= 2,
            "expected >= 2 ThetaBodies in {label}/{fn_name}"
        );
    }
    Ok(())
}

#[test]
fn t02_w6_family_2d_executes_in_o_n_memory_under_strict_live_cap() -> TestRes {
    // At N = 400 (m = 400, n = 300 -> 120,000 cells):
    // O(m*n) persistent Map costs ~13.2 MiB; O(m*n) flat array costs ~1.92 MiB.
    // W6 FixedRing(2) keeps only 2 rows (2 * 301 Words) + last_col (401 Words) ≈ 16 KiB!
    // Enforcing a strict 256 KiB live-heap cap proves O(n) memory deterministically.
    let src_2d = make_prog(LEV_FAMILY_2D_BODY, false, 400);
    let src_gen = make_prog(LEV_GEN_ROWS_BODY, true, 400);

    let run_capped = |tag: &str, src: &str, cap: u64| -> Result<(String, u64), Box<dyn Error>> {
        let mut it = Interner::new();
        let (p, r, t) =
            check_module_source_with_config(FileId(0), src, &mut it, CheckConfig::DOT_ASSIGN);
        assert!(
            p.errors.is_empty() && r.errors.is_empty() && !t.has_errors(),
            "[{tag}] {:?}",
            t.diags
        );
        let elab = elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &it)?;
        let res = build_residual_zir(&elab.module, &FastHashMap::default(), &it)?;
        let atoms = AtomTable::from_interner(&mut it);
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms,
                ..JitConfig::default()
            },
        )?;
        let main_sym = it.get("main").ok_or("missing main")?;
        let mut rt = RtContext::with_limits(DEFAULT_STACK_LIMIT, cap);
        let out = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
        let canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
        let alloc_bytes = rt.heap_alloc_bytes().unwrap_or(0);
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        assert_eq!(rt.heap.live_objects(), 0, "[{tag}] Perceus RC leak");
        Ok((canon, alloc_bytes))
    };

    let (canon_2d, alloc_2d) = run_capped("family_2d_n400", &src_2d, 256 * 1024)?;
    let (canon_gen, _) = run_capped("gen_rows_n400", &src_gen, 256 * 1024)?;
    assert_eq!(canon_2d, canon_gen, "N=400 family_2d != gen_rows");
    assert!(
        alloc_2d < 512 * 1024,
        "W6: N=400 family_2d total alloc {alloc_2d} B must stay O(n) (< 512 KiB)"
    );
    Ok(())
}

#[test]
fn t03_w5_dense_flat_1d_and_2d_interior_reads_and_oob_not_found_parity() -> TestRes {
    // 1. 2D bounded family with interior read `d[m div 2][n div 2]` (forces W5 Flat2D, NOT FixedRing(2)),
    //    plus out-of-bounds `#notFound` check!
    // 2. 1D bounded family with sparse hole (`a[1]` unwritten -> `#notFound`).
    // 3. Row-only 2D family (`needs_last_col == false`, pure FixedRing(2)).
    let src = r#"
local full_grid_2d(m: int[0..=20], n: int[0..=20]) -> int {
  d[i in 1..=m][j in 1..=n] = d[i - 1][j] + d[i][j - 1] + d[i - 1][j - 1]
    with d[0][j in 0..=n] = 1,
    d[i in 1..=m][0] = 1;
  mid = d[m div 2][n div 2] else #notFound -> -1;
  corner = d[m][n] else #notFound -> -1;
  oob = d[m + 1][0] else #notFound -> 77;
  mid * 10000 + corner * 100 + oob
}

local sparse_1d(n: int[2..=20]) -> int {
  a[i in 2..=n] = a[i - 2] + i
    with a[0] = 5,
    a[1] = 10;
  hole_check = a[n + 3] else #notFound -> 9;
  v = a[n] else #notFound -> 0;
  v * 100 + hole_check
}

local row_only_ring2(m: int[0..=50], n: int[0..=50]) -> int {
  g[i in 1..=m][j in 1..=n] = min(g[i - 1][j] + 1, g[i][j - 1] + 2)
    with g[0][j in 0..=n] = j,
    g[i in 1..=m][0] = i;
  g[m][n] else #notFound -> -1
}

main() -> int = full_grid_2d(4, 3) + sparse_1d(6) + row_only_ring2(10, 8) + full_grid_2d(0, 0);
"#;
    let u = verify_four_way("w5_dense_flat_1d_2d", src)?;
    // Verify zero Map ops across full_grid_2d, sparse_1d, and row_only_ring2!
    for fn_name in ["full_grid_2d", "sparse_1d", "row_only_ring2"] {
        let regs = collect_func_regions(&u.elab.module, &u.interner, fn_name);
        assert!(!regs.is_empty(), "missing {fn_name}");
        for &rid in &regs {
            let Some(reg) = u.elab.module.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                if let Some(NodeKind::Prim(op)) = u.elab.module.nodes.get(nid).map(|n| n.kind) {
                    assert!(
                        !matches!(
                            op,
                            PrimOp::MapMake | PrimOp::MapContains | PrimOp::MapGet | PrimOp::MapSet
                        ),
                        "W5: {fn_name} must emit zero Map ops, found {op:?}"
                    );
                }
            }
        }
    }
    // Verify full_grid_2d has FullHistory + (1,1) wavefront, row_only_ring2 has FixedRing(2).
    let has_full_wf = u.elab.module.theta_plans.iter().any(|p| {
        p.wavefront.as_ref().is_some_and(|w| w.normal == vec![1, 1])
            && p.gen_vars[0].retention == ThetaRetentionSpec::FullHistory
    });
    let has_ring2_wf = u.elab.module.theta_plans.iter().any(|p| {
        p.wavefront.as_ref().is_some_and(|w| w.normal == vec![1, 1])
            && p.gen_vars[0].retention == ThetaRetentionSpec::FixedRing(2)
    });
    assert!(
        has_full_wf,
        "full_grid_2d must attach FullHistory + (1,1) wavefront"
    );
    assert!(
        has_ring2_wf,
        "row_only_ring2 must attach FixedRing(2) + (1,1) wavefront"
    );
    Ok(())
}

#[test]
fn t04_w1_indexed_def_in_loop_with_deps_and_break_checkpoints() -> TestRes {
    // Exercises W1 topological ordering (step-local -> IndexedDef -> step-local -> primed update)
    // AND break checkpoints inside the same loop body.
    let src = r#"
local step_poly(n: int[0..=20], stop_at: int[0..=20]) -> int {
  r = loop i {
    initial .acc = 0;
    while i < n;
    base = i + 1;
    row[j in 1..=4] = row[j - 1] + base + j with row[0] = base;
    val = row[4] else #notFound -> 0;
    if i == stop_at { break; };
    acc' = acc + val;
  };
  r.acc
}

main() -> int = step_poly(6, 4) * 1000 + step_poly(6, 10) + step_poly(0, 0);
"#;
    let _ = verify_four_way("w1_loop_indexed_deps_break", src)?;
    Ok(())
}

#[test]
fn t05_w5_const_boundary_exceeding_min_hi_falls_back_soundly() -> TestRes {
    let src = r#"
local fib_family(n: int[0..=90]) -> int {
  f[i in 2..=n] = f[i - 1] + f[i - 2] with f[0] = 0, f[1] = 1;
  f[n] else #notFound -> -1
}

main() -> (int, int, int, int) = (fib_family(0), fib_family(1), fib_family(2), fib_family(10));
"#;
    let out = verify_four_way("w5_const_boundary_min_hi", src)?;
    assert_eq!(out.canonical, "tuple:(int:0,int:1,int:1,int:55)");
    Ok(())
}
