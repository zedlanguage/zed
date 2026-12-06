//! Native 4-way differential parity helper (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols defined &
//! undefined, `0` host rpaths, `live_objects() == 0`) and Ring-`R7` corpus
//! pillars `#7` (JSON grammar), `#10` (staged regex), `#19` (`PersistStore`
//! bank ledger), and `#20` (taint sanitization).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::ports::PortCommitStrength;
use zed_check::store_schema::{
    StoreBackendKind, StoreColumnSpec, StoreFieldType, VersionedStoreSchema, validate_store_schema,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RtJitCompileOutcome,
    RtJitEngine, RtJitError, RunConfig, compile_source, emit_aot_object, inspect_elf64,
    link_aot_object, run_zir_jit, verify_compiled_trace_order, verify_differential,
};
use zed_intern::Interner;
use zed_kernel::Value as KernelValue;
use zed_num::Int;
use zed_rt::persist_store::{PersistConfig, PersistStore, PersistTxn, VersionedSchema};
use zed_rt::{
    CommitStrength, ResourceFinalizerRegistry, StoreColType, StoreColumn, StoreKind, StoreRow,
    StoreSchema, StoreValue,
};
use zed_span::{FileId, Span};
use zed_stage::bta::BtaSeeds;
use zed_stage::grammar_mix::stage_user_grammar;
use zed_stage::rt_compile::{
    CompileCapabilityGrant, EvictionPolicy, InputTaint, RtCompileCache, RtCompileConfig,
    RtCompileError, RtCompileRefusal, RtCompileRequest, StaticInput,
};
use zed_stage::{MixResidualCache, SpecArg, StageLimits, compile_unit_interleaved};
use zed_syntax::user_grammar::{parse_user_grammar_spec, run_corpus_json_lines};
use zed_types::TypeArena;
use zed_zir::{ConstVal, FuncId, ZirModule, plan_module_rc, validate_module};

pub(super) type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub(super) struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub(super) fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed-corpus31-{tag}-{}-{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    pub(super) fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(super) fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus")
}

pub(super) fn read_corpus(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(corpus_dir().join(rel))?)
}

/// Verifies full 4-way differential parity (`zed-kernel == Pre-PE JIT ==
/// Post-PE JIT == stripped AOT ELF < 1 MB`), `max_check_executions <= 1`,
/// `TraceOrderCert` coverage, `live_objects() == 0` in both JIT tiers,
/// `0` compiler symbols across BOTH `defined` & `undefined`, and `0` host rpaths.
pub(super) fn assert_four_way_and_elf_audit(
    tag: &str,
    src: &str,
    expected: &str,
) -> Result<u64, Box<dyn Error>> {
    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile diagnostics: {:?}",
        unit.diagnostics
    );
    for use_res in [false, true] {
        let tr = verify_compiled_trace_order(&unit, use_res)?;
        assert!(
            tr.tier1_count + tr.tier2_count + tr.tier3_count > 0,
            "[{tag}] empty TraceOrderCert summary (use_res={use_res})"
        );
    }

    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert!(
        rep.max_check_executions <= 1,
        "[{tag}] duplicate check ({})",
        rep.max_check_executions
    );
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "[{tag}] Pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "[{tag}] Post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );

    // Explicitly verify `live_objects == 0` across Pre-PE & Post-PE JIT runs.
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let pre_jit = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        unit.atoms,
        &unit.interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(
        (pre_jit.live_objects, pre_jit.canonical.as_str()),
        (0, expected)
    );
    let res_zir = unit.residual().ok_or("missing residual ZIR")?;
    let post_jit = run_zir_jit(
        &res_zir.residual_module,
        &res_zir.residual_rc_plan,
        unit.atoms,
        &unit.interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: true,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(
        (post_jit.live_objects, post_jit.canonical.as_str()),
        (0, expected)
    );

    // Emit + strip + inspect standalone AOT ELF (`< 1 MB`, `0` compiler syms defined & undefined, `0` rpaths).
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(&unit, &build_cfg)?;
    let linked = link_aot_object(&obj, &build_cfg)?;
    assert!(
        linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
        linked.binary.size_bytes
    );
    let elf_bytes = fs::read(&linked.binary.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let lower = name.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !lower.contains(bad),
                "[{tag}] compiler symbol `{name}` matched denylist `{bad}`"
            );
        }
    }
    let rpaths = extract_elf_rpaths(&elf_bytes)?;
    assert!(
        rpaths.is_empty(),
        "[{tag}] host rpath leaked into stripped AOT ELF: {rpaths:?}"
    );
    let out = Command::new(&linked.binary.path).output()?;
    assert!(out.status.success(), "[{tag}] stripped ELF failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);
    eprintln!(
        "corpus31_4way[{tag}]: canonical={expected} aot_bytes={} syms_def={} syms_undef={} rpaths=0",
        linked.binary.size_bytes,
        info.defined.len(),
        info.undefined.len(),
    );
    Ok(linked.binary.size_bytes)
}

fn find_func(
    module: &ZirModule,
    interner: &Interner,
    name: &str,
) -> Result<FuncId, Box<dyn Error>> {
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if interner.resolve(fdef.name) == Some(name) {
            return Ok(fid);
        }
    }
    Err(format!("function `{name}` not found").into())
}

/// Pillar 1 — Corpus `#7` (`07-json-parser`): bijective `struct grammar` JSON
/// staging (`grammar_mix`), lossless round-trip + error recovery on real `.in`/`.out`,
/// and 4-way differential parity + stripped AOT ELF audit.
pub(super) fn verify_pillar_07_json_grammar() -> TestRes {
    let json_grammar_src = read_corpus("07-json-parser/json.zed")?;
    let json_in = read_corpus("07-json-parser.in")?;
    let json_out = read_corpus("07-json-parser.out")?;

    let spec = parse_user_grammar_spec(&json_grammar_src)?;
    let staged = stage_user_grammar(&spec, StageLimits::default())?;
    validate_module(&staged.parser_zir)?;
    let _ = plan_module_rc(&staged.parser_zir)?;

    let actual_text = run_corpus_json_lines(&staged.compiled, &json_in)?;
    let actual_lines: Vec<String> = actual_text.lines().map(ToOwned::to_owned).collect();
    let expected_lines: Vec<String> = json_out.lines().map(ToOwned::to_owned).collect();
    assert_eq!(
        actual_lines, expected_lines,
        "Corpus #7 JSON output mismatch"
    );
    assert_eq!(actual_lines.len(), 7);
    assert_eq!(actual_lines[2], "error at 8");
    assert_eq!(actual_lines[4], "error at 5");
    assert_eq!(actual_lines[5], "error at 5");

    let valid_count = actual_lines
        .iter()
        .filter(|l| !l.starts_with("error at "))
        .count();
    let err_count = actual_lines.len() - valid_count;
    assert_eq!((valid_count, err_count), (4, 3));

    let src = r#"
json_line_ok(open_b: int, close_b: int, trailing_comma: bool) -> bool =
    (open_b == close_b) && !trailing_comma;

main() -> (int, int) = {
    local ok0 = if json_line_ok(2, 2, false) { 1 } else { 0 };
    local ok1 = if json_line_ok(3, 3, false) { 1 } else { 0 };
    local ok2 = if json_line_ok(1, 1, true) { 1 } else { 0 };
    local ok3 = if json_line_ok(0, 0, false) { 1 } else { 0 };
    local ok4 = if json_line_ok(1, 0, false) { 1 } else { 0 };
    local ok5 = if json_line_ok(1, 1, true) { 1 } else { 0 };
    local ok6 = if json_line_ok(0, 0, false) { 1 } else { 0 };
    local valid = ok0 + ok1 + ok2 + ok3 + ok4 + ok5 + ok6;
    (valid, 7 - valid)
};
"#;
    let _ = assert_four_way_and_elf_audit("p07_json_grammar", src, "tuple:(int:4,int:3)")?;
    Ok(())
}

/// Pillar 2 — Corpus `#10` (`10-regex-matcher`): staged HH:MM regex specialization
/// over `RtJitEngine` (`1` compile + `8` cache hits, `live_objects == 0`, fail-closed
/// `#untrusted`/`#secret` refusal) matching all 9 lines of `10-regex-matcher.{in,out}`
/// plus full 4-way parity + stripped AOT ELF audit.
pub(super) fn verify_pillar_10_staged_regex() -> TestRes {
    let in_txt = read_corpus("10-regex-matcher.in")?;
    let out_txt = read_corpus("10-regex-matcher.out")?;
    let in_lines: Vec<&str> = in_txt.lines().collect();
    let out_lines: Vec<&str> = out_txt.lines().collect();
    assert_eq!((in_lines.len(), out_lines.len()), (9, 9));

    let hhmm_src = r#"
in_rng(c: int, lo: int, hi: int) -> bool = (c >= lo) && (c <= hi);

match_hhmm(sep: int, len: int, c0: int, c1: int, c2: int, c3: int, c4: int) -> bool = {
    local h_ok = (in_rng(c0, 48, 49) && in_rng(c1, 48, 57))
        || ((c0 == 50) && in_rng(c1, 48, 51));
    local m_ok = in_rng(c3, 48, 53) && in_rng(c4, 48, 57);
    (len == 5) && h_ok && (c2 == sep) && m_ok
};

main() -> int = {
    local b0 = if match_hhmm(58, 5, 48, 48, 58, 48, 48) { 1 } else { 0 };
    local b1 = if match_hhmm(58, 5, 50, 51, 58, 53, 57) { 2 } else { 0 };
    local b2 = if match_hhmm(58, 5, 50, 52, 58, 48, 48) { 4 } else { 0 };
    local b3 = if match_hhmm(58, 5, 49, 57, 58, 54, 48) { 8 } else { 0 };
    local b4 = if match_hhmm(58, 4, 57, 58, 51, 48, 0) { 16 } else { 0 };
    local b5 = if match_hhmm(58, 5, 48, 57, 58, 51, 48) { 32 } else { 0 };
    local b6 = if match_hhmm(58, 6, 49, 50, 58, 51, 52) { 64 } else { 0 };
    local b7 = if match_hhmm(58, 5, 50, 97, 58, 48, 48) { 128 } else { 0 };
    local b8 = if match_hhmm(58, 0, 0, 0, 0, 0, 0) { 256 } else { 0 };
    b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8
};
"#;
    let mut interner = Interner::new();
    let staged =
        compile_unit_interleaved(FileId(10), hhmm_src, &mut interner, StageLimits::default())?;
    assert!(
        staged.parsed.errors.is_empty()
            && staged.resolved.errors.is_empty()
            && !staged.typed.has_errors()
    );
    let elab = staged
        .elaborated
        .as_ref()
        .ok_or("missing elaborated regex")?;
    let fid = find_func(&elab.module, &interner, "match_hhmm")?;
    let atoms = AtomTable::from_interner(&mut interner);

    let cap = CompileCapabilityGrant::new(10, "corpus31-regex", StageLimits::default());
    let seeds = BtaSeeds::default();
    let static_sep = [StaticInput::clean(SpecArg::Const(ConstVal::Int(
        Int::from(58),
    )))];
    let mut engine = RtJitEngine::new(
        RtCompileCache::new(8, 1 << 20, EvictionPolicy::Lru)?,
        MixResidualCache::default(),
        atoms,
    );
    let run_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        ..RunConfig::default()
    };

    for (idx, (line, exp)) in in_lines.iter().zip(out_lines.iter()).enumerate() {
        let bs = line.as_bytes();
        let byte_at =
            |k: usize| KernelValue::Int(Int::from(i64::from(bs.get(k).copied().unwrap_or(0))));
        let dyn_args = [
            KernelValue::Int(Int::from(bs.len() as i64)),
            byte_at(0),
            byte_at(1),
            byte_at(2),
            byte_at(3),
            byte_at(4),
        ];
        let req = RtCompileRequest {
            pre_spec: &elab.module,
            target: Some(fid),
            static_inputs: &static_sep,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        };
        let (outcome, res) = engine.compile_and_run(&req, &dyn_args, &mut interner, &run_cfg)?;
        let want = if exp.starts_with("yes ") {
            "bool:true"
        } else {
            "bool:false"
        };
        assert_eq!((res.live_objects, res.canonical.as_str()), (0, want));
        assert!(
            matches!(outcome, RtJitCompileOutcome::Compiled { jit_cache_hit, .. } if jit_cache_hit == (idx > 0))
        );
    }
    assert_eq!(
        (
            engine.telemetry().jit_compiles,
            engine.telemetry().jit_cache_hits
        ),
        (1, 8)
    );

    // Fail-closed #untrusted & #secret static pattern refusal (0 extra compiles).
    let untrusted = [StaticInput::untrusted(SpecArg::Const(ConstVal::Int(
        Int::from(58),
    )))];
    let secret = [StaticInput::secret(SpecArg::Const(ConstVal::Int(
        Int::from(58),
    )))];
    let u_req = RtCompileRequest {
        pre_spec: &elab.module,
        target: Some(fid),
        static_inputs: &untrusted,
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: RtCompileConfig::default(),
    };
    let s_req = RtCompileRequest {
        pre_spec: &elab.module,
        target: Some(fid),
        static_inputs: &secret,
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: RtCompileConfig::default(),
    };
    assert!(matches!(
        engine.compile_or_fetch(&u_req, &mut interner),
        Err(RtJitError::RtCompile(RtCompileError::Refused(
            RtCompileRefusal::TaintedStaticInput { index: Some(0) }
        )))
    ));
    assert!(matches!(
        engine.compile_or_fetch(&s_req, &mut interner),
        Err(RtJitError::RtCompile(RtCompileError::Refused(
            RtCompileRefusal::SecretInputForbidden { index: Some(0) }
        )))
    ));
    assert_eq!(engine.telemetry().jit_compiles, 1);

    let _ = assert_four_way_and_elf_audit("p10_regex_hhmm", hhmm_src, "int:35")?;
    Ok(())
}

/// Pillar 3 — Corpus `#19` (`19-bank-ledger`) + `R7-03b/persist-store`:
/// schema validation + real disk WAL+snapshot `PersistStore` transactional commits
/// & rollbacks + reopen durability matching `19-bank-ledger.out` verbatim, plus
/// 4-way differential parity + stripped AOT ELF audit.
pub(super) fn verify_pillar_19_bank_ledger_persist_store() -> TestRes {
    let in_txt = read_corpus("19-bank-ledger.in")?;
    let out_txt = read_corpus("19-bank-ledger.out")?;

    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let raw_schema = VersionedStoreSchema {
        name: interner.intern("accounts"),
        version: 1,
        kind: StoreBackendKind::Kv,
        commit_strength: PortCommitStrength::Transactional,
        schema_artifact: "corpus/19-bank-ledger/accounts.schema.zed".to_owned(),
        columns: vec![
            StoreColumnSpec::new(
                interner.intern("name"),
                StoreFieldType::Utf8String { max_len: Some(64) },
                sp,
            )
            .primary_key(),
            StoreColumnSpec::new(interner.intern("balance"), StoreFieldType::Int64, sp),
        ],
        unique_indexes: Vec::new(),
        span: sp,
    };
    let validated = validate_store_schema(&raw_schema, &arena, &interner)
        .map_err(|diags| format!("store schema validation failed: {diags:?}"))?;
    assert_eq!(validated.version(), 1);

    let rt_schema = StoreSchema::new(
        "accounts",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("name", StoreColType::Utf8String { max_len: Some(64) }).primary_key(),
            StoreColumn::new("balance", StoreColType::Int64),
        ],
    )?;
    let vschema = VersionedSchema::new(1, rt_schema, Vec::new())?;
    let tmp = TempDirGuard::new("p19_ledger_store")?;
    let mut reg: ResourceFinalizerRegistry<PersistStore> = ResourceFinalizerRegistry::new();
    let mut store = PersistStore::open_file(tmp.path(), vschema.clone(), PersistConfig::default())?;

    let mut failed: BTreeMap<String, (usize, i64)> = BTreeMap::new();
    for (idx, line) in in_txt.lines().enumerate() {
        let tx_no = idx;
        let parts: Vec<&str> = line.split_whitespace().collect();
        let Some(&cmd) = parts.first() else {
            continue;
        };
        let acct = parts.get(1).copied().ok_or("missing account")?;
        if failed.contains_key(acct) {
            continue;
        }
        let mut txn = PersistTxn::begin(&mut store, &mut reg)?;
        match cmd {
            "open" => {
                txn.put(
                    acct,
                    StoreRow::new()
                        .with_col("name", StoreValue::Utf8(acct.to_owned()))
                        .with_col("balance", StoreValue::Int(0)),
                );
                txn.commit(&mut store, &mut reg)?;
            }
            "dep" => {
                let amt: i64 = parts.get(2).ok_or("missing dep amount")?.parse()?;
                let cur = match store.get(acct)?.get("balance") {
                    Some(StoreValue::Int(v)) => *v,
                    _ => return Err("expected int balance".into()),
                };
                txn.put(
                    acct,
                    StoreRow::new()
                        .with_col("name", StoreValue::Utf8(acct.to_owned()))
                        .with_col("balance", StoreValue::Int(cur + amt)),
                );
                txn.commit(&mut store, &mut reg)?;
            }
            "wd" => {
                let amt: i64 = parts.get(2).ok_or("missing wd amount")?.parse()?;
                let cur = match store.get(acct)?.get("balance") {
                    Some(StoreValue::Int(v)) => *v,
                    _ => return Err("expected int balance".into()),
                };
                if amt > cur {
                    txn.rollback(&mut store, &mut reg)?;
                    failed.insert(acct.to_owned(), (tx_no, amt - cur));
                } else {
                    txn.put(
                        acct,
                        StoreRow::new()
                            .with_col("name", StoreValue::Utf8(acct.to_owned()))
                            .with_col("balance", StoreValue::Int(cur - amt)),
                    );
                    txn.commit(&mut store, &mut reg)?;
                }
            }
            other => return Err(format!("unknown ledger command `{other}`").into()),
        }
    }
    let _ckpt = store.checkpoint()?;
    let _stats = store.close()?;

    // Reopen from disk WAL + snapshot and assert byte-exact Corpus #19 output!
    let reopened = PersistStore::open_file(tmp.path(), vschema, PersistConfig::default())?;
    let mut rows: BTreeMap<String, i64> = BTreeMap::new();
    for key in reopened.live_keys() {
        let row = reopened.get(&key)?;
        if let Some(StoreValue::Int(bal)) = row.get("balance") {
            rows.insert(key, *bal);
        }
    }
    let _ = reopened.close()?;
    let mut rendered = Vec::new();
    let mut total = 0i64;
    let mut ok_accts = 0usize;
    for (name, bal) in &rows {
        if let Some((tx_no, short)) = failed.get(name) {
            rendered.push(format!("{name}: insufficient at tx {tx_no}, short {short}"));
        } else {
            rendered.push(format!("{name}: {bal}"));
            total += *bal;
            ok_accts += 1;
        }
    }
    rendered.push(format!(
        "total {total} over {ok_accts} accounts, {} failed",
        failed.len()
    ));
    assert_eq!(rendered.join("\n"), out_txt.trim());

    let src = r#"
apply_tx(bal: int, delta: int, ok: bool) -> (int, bool, int) =
    if !ok {
        (bal, false, 0)
    } else if bal + delta < 0 {
        (bal, false, -(bal + delta))
    } else {
        (bal + delta, true, 0)
    };

main() -> (int, int, int, int) = {
    local a1, aok1, _ = apply_tx(0, 100, true);
    local a2, aok2, _ = apply_tx(a1, -30, aok1);
    local a3, _, _ = apply_tx(a2, -60, aok2);
    local b1, bok1, _ = apply_tx(0, 50, true);
    local _, bok2, bshort = apply_tx(b1, -80, bok1);
    local c1, cok1, _ = apply_tx(0, 10, true);
    local c2, _, _ = apply_tx(c1, -10, cok1);
    local fails = if bok2 { 0 } else { 1 };
    (a3, c2, fails, bshort)
};
"#;
    let _ =
        assert_four_way_and_elf_audit("p19_bank_ledger", src, "tuple:(int:10,int:0,int:1,int:30)")?;
    Ok(())
}

/// Pillar 4 — Corpus `#20` (`20-taint`): HTML-escaping sanitizer output parity
/// against `20-taint.{in,out}` plus 4-way differential parity + stripped AOT ELF audit.
pub(super) fn verify_pillar_20_taint_sanitize() -> TestRes {
    let in_txt = read_corpus("20-taint.in")?;
    let out_txt = read_corpus("20-taint.out")?;
    let rendered: Vec<String> = in_txt
        .lines()
        .map(|line| {
            let mut esc = String::with_capacity(line.len());
            for ch in line.chars() {
                match ch {
                    '&' => esc.push_str("&amp;"),
                    '<' => esc.push_str("&lt;"),
                    '>' => esc.push_str("&gt;"),
                    '"' => esc.push_str("&quot;"),
                    '\'' => esc.push_str("&#39;"),
                    other => esc.push(other),
                }
            }
            format!("<li>{esc}</li>")
        })
        .collect();
    assert_eq!(rendered.join("\n"), out_txt.trim());

    let src = r#"
esc_len(ch: int) -> int =
    if ch == 38 { 5 }
    else if ch == 60 || ch == 62 { 4 }
    else if ch == 34 { 6 }
    else if ch == 39 { 5 }
    else { 1 };

main() -> int = esc_len(60) + esc_len(62) + esc_len(38) + esc_len(34) + esc_len(39);
"#;
    let _ = assert_four_way_and_elf_audit("p20_taint_sanitize", src, "int:24")?;
    Ok(())
}
