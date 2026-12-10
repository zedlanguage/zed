//! Shared JIT worker, input generators, and runtime fixtures for
//! `r8_selfhost_port_syntax_user_grammar_scaling.rs`.

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock, mpsc};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode, kernel_to_word,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::SymId;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_syntax::user_grammar::{
    CompiledUserGrammar, compile_corpus_json_grammar, parse_user_grammar_spec, verify_user_grammar,
};

pub(super) type TestRes = Result<(), Box<dyn Error>>;

const BENCH_PATH: &str = "zed/selfhost/syntax/tests/bench_user_grammar.zed";

pub(super) struct BenchJit {
    pub(super) jit: JitModule,
    pub(super) compile_json: SymId,
    pub(super) compile_spec: SymId,
    pub(super) parse_spec: SymId,
    pub(super) text_roundtrip: SymId,
    pub(super) text_recover: SymId,
    pub(super) verify_spec: SymId,
    pub(super) validate_bytes: SymId,
    pub(super) lookup_tagged: SymId,
    pub(super) bsearch_tags: SymId,
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn compile_bench() -> Result<BenchJit, Box<dyn Error>> {
    let config = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&repo_root().join(BENCH_PATH), &config)?;
    if ws.has_errors() {
        let diags = ws.diagnostics.as_slice();
        return Err(render_diagnostics(diags, &ws.sources, DiagFormat::Plain).into());
    }
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(
        "ug_bench",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "ug_bench compile failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let sym = |name: &str| -> Result<SymId, Box<dyn Error>> {
        unit.interner
            .get(name)
            .ok_or_else(|| format!("missing JIT symbol `{name}`").into())
    };
    Ok(BenchJit {
        jit,
        compile_json: sym("bench_ug_compile_json")?,
        compile_spec: sym("bench_ug_compile_spec")?,
        parse_spec: sym("bench_ug_parse_spec")?,
        text_roundtrip: sym("bench_ug_text_roundtrip")?,
        text_recover: sym("bench_ug_text_recover")?,
        verify_spec: sym("bench_ug_verify_spec")?,
        validate_bytes: sym("bench_ug_validate_bytes")?,
        lookup_tagged: sym("bench_ug_lookup_tagged")?,
        bsearch_tags: sym("bench_ug_bsearch_tag_zero_alloc")?,
    })
}

/// Fixture owning pre-encoded runtime words (built outside the measured closure).
pub(super) struct UgFixture {
    pub(super) ctx: RefCell<RtContext>,
    pub(super) words: Vec<OwnedWord>,
    pub(super) n: usize,
    pub(super) expected: i64,
}

impl Drop for UgFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        for w in self.words.drain(..) {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "UgFixture leaked RtHeap objects"
        );
    }
}

pub(super) fn encode_bytes_array(
    ctx: &mut RtContext,
    bytes: &[u8],
) -> Result<OwnedWord, Box<dyn Error>> {
    let mut items = Vec::with_capacity(bytes.len());
    for &b in bytes {
        items.push(kernel_to_word(ctx, &Value::Int(i64::from(b).into()))?);
    }
    let refs: Vec<&OwnedWord> = items.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in items {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

/// Zero-allocation invocation of a JIT entry taking `1..=5` pre-encoded `OwnedWord`s.
pub(super) fn call_words(bench: &BenchJit, sym: SymId, fx: &UgFixture) -> i64 {
    let mut ctx = fx.ctx.borrow_mut();
    let w = fx.words.as_slice();
    let res = match w {
        [a] => bench.jit.call_by_name_owned(sym, &mut ctx, &[a]),
        [a, b, c] => bench.jit.call_by_name_owned(sym, &mut ctx, &[a, b, c]),
        [a, b, c, d] => bench.jit.call_by_name_owned(sym, &mut ctx, &[a, b, c, d]),
        [a, b, c, d, e] => bench
            .jit
            .call_by_name_owned(sym, &mut ctx, &[a, b, c, d, e]),
        _ => return -9,
    };
    let Ok(out) = res else {
        return -10;
    };
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_int())
        .unwrap_or(-11);
    let _ = ctx.heap.release(out);
    val
}

type BenchFn = Box<dyn FnOnce(&BenchJit) -> Result<(), String> + Send>;
type BenchJob = (BenchFn, mpsc::SyncSender<Result<(), String>>);

pub(super) fn with_bench(f: impl FnOnce(&BenchJit) -> TestRes + Send + 'static) -> TestRes {
    static WORKER: OnceLock<Result<Mutex<mpsc::Sender<BenchJob>>, String>> = OnceLock::new();
    let tx = WORKER.get_or_init(|| {
        let (tx, rx) = mpsc::channel::<BenchJob>();
        let (init_tx, init_rx) = mpsc::sync_channel::<Result<(), String>>(1);
        std::thread::Builder::new()
            .name("syntax-ug-bench".to_owned())
            .stack_size(64 << 20)
            .spawn(move || {
                let bench = match compile_bench() {
                    Ok(b) => {
                        let _ = init_tx.send(Ok(()));
                        b
                    }
                    Err(e) => {
                        let _ = init_tx.send(Err(e.to_string()));
                        return;
                    }
                };
                while let Ok((job, reply)) = rx.recv() {
                    let _ = reply.send(job(&bench));
                }
            })
            .map_err(|e| e.to_string())?;
        init_rx
            .recv()
            .map_err(|_| "ug bench worker init closed".to_owned())??;
        Ok(Mutex::new(tx))
    });
    let lock = tx.as_ref().map_err(|e| e.clone())?;
    let (rtx, rrx) = mpsc::sync_channel(1);
    let job: BenchFn = Box::new(move |b| f(b).map_err(|e| e.to_string()));
    let guard = lock.lock().map_err(|_| "ug bench worker lock poisoned")?;
    guard
        .send((job, rtx))
        .map_err(|_| "ug bench worker exited")?;
    drop(guard);
    rrx.recv()
        .map_err(|_| "ug bench worker dropped reply")?
        .map_err(Into::into)
}

pub(super) fn build_wide_json(n: usize) -> String {
    let mut out = String::with_capacity(n * 44 + 4);
    out.push('[');
    for i in 0..n {
        if i > 0 {
            out.push(',');
        }
        let num = 1_000 + i;
        let _ = write!(
            out,
            r#"{{"k{i:04}":{num},"v":[true,false,null],"s":"item {i:04}"}}"#
        );
    }
    out.push(']');
    out
}

pub(super) fn build_deep_json(depth: usize) -> String {
    format!("{}0{}", "[".repeat(depth), "]".repeat(depth))
}

pub(super) fn build_lr_sum(n: usize) -> String {
    let mut out = String::with_capacity(n * 3);
    out.push('1');
    for i in 1..n {
        out.push(if i % 2 == 0 { '+' } else { '-' });
        let _ = write!(out, "{}", (i % 9) + 1);
    }
    out
}

pub(super) fn build_mixed_recovery(n: usize) -> String {
    let mut out = String::with_capacity(n * 28);
    for i in 0..n {
        let num = 1_000 + i;
        if i % 3 == 0 {
            let _ = writeln!(out, r#"{{"a": {num},}}"#);
        } else {
            let _ = writeln!(out, r#"{{"a": {num}, "b": [1, true]}}"#);
        }
    }
    out
}

pub(super) fn build_rule_chain_src(n: usize) -> String {
    let half = (n / 2).max(2);
    let mut out = String::from("struct Root grammar { a: R0 \";\" }\n");
    for i in 0..half {
        let body = if i + 1 < half {
            format!("R{}", i + 1)
        } else {
            "T0".to_owned()
        };
        let _ = writeln!(out, "struct R{i} grammar {{ x: {body} }}");
    }
    for i in 0..half {
        let body = if i + 1 < half {
            format!("T{}", i + 1)
        } else {
            "digit+".to_owned()
        };
        let _ = writeln!(out, "type T{i} = Utf8String matching grammar {{ {body} }};");
    }
    out
}

pub(super) fn make_text_fixture(
    bench: &BenchJit,
    gram_src: Option<&str>,
    root: &str,
    input: String,
    n: usize,
    recover: bool,
) -> UgFixture {
    let mut ctx = RtContext::default();
    let g_word = match gram_src {
        None => bench
            .jit
            .call_by_name_owned(bench.compile_json, &mut ctx, &[])
            .ok(),
        Some(src) => kernel_to_word(&mut ctx, &Value::Str(src.to_owned()))
            .ok()
            .and_then(|sw| {
                let g = bench
                    .jit
                    .call_by_name_owned(bench.compile_spec, &mut ctx, &[&sw])
                    .ok();
                let _ = ctx.heap.release(sw);
                g
            }),
    };
    let expected = match gram_src {
        None => compile_corpus_json_grammar().ok(),
        Some(src) => parse_user_grammar_spec(src)
            .ok()
            .and_then(|sp| CompiledUserGrammar::compile(&sp).ok()),
    }
    .map_or(-99, |g| {
        if recover {
            g.parse_text_recovering(root, &input, b'\n')
                .map_or(-98, |b| {
                    i64::try_from(b.ok_count * 1000 + b.error_count).unwrap_or(i64::MAX)
                })
        } else {
            g.parse_text(root, &input)
                .and_then(|d| Ok((g.serialize_text(&d)?, d.node_count())))
                .map_or(-97, |(p, nc)| {
                    i64::try_from(p.len() * 1000 + nc).unwrap_or(i64::MAX)
                })
        }
    });
    let r_word = kernel_to_word(&mut ctx, &Value::Str(root.to_owned())).ok();
    let i_word = kernel_to_word(&mut ctx, &Value::Str(input)).ok();
    let words = match (g_word, r_word, i_word) {
        (Some(a), Some(b), Some(c)) => vec![a, b, c],
        _ => Vec::new(),
    };
    assert_eq!(words.len(), 3, "text fixture setup failed for n={n}");
    UgFixture {
        ctx: RefCell::new(ctx),
        words,
        n,
        expected,
    }
}

pub(super) fn make_verify_fixture(bench: &BenchJit, n: usize) -> UgFixture {
    let src = build_rule_chain_src(n);
    let expected = parse_user_grammar_spec(&src)
        .ok()
        .and_then(|sp| verify_user_grammar(&sp).ok())
        .map_or(-99, |r| {
            i64::try_from(r.rules.len() * 1000 + r.constraints.len()).unwrap_or(i64::MAX)
        });
    let mut ctx = RtContext::default();
    let sp = kernel_to_word(&mut ctx, &Value::Str(src))
        .ok()
        .and_then(|sw| {
            let out = bench
                .jit
                .call_by_name_owned(bench.parse_spec, &mut ctx, &[&sw])
                .ok();
            let _ = ctx.heap.release(sw);
            out
        });
    let words: Vec<OwnedWord> = sp.into_iter().collect();
    assert_eq!(words.len(), 1, "verify fixture failed for n={n}");
    UgFixture {
        ctx: RefCell::new(ctx),
        words,
        n,
        expected,
    }
}

pub(super) fn make_bin_length_fixture(
    bench: &BenchJit,
    src: &str,
    n: usize,
    reps: i64,
) -> UgFixture {
    let mut buf = Vec::with_capacity(4 + n * 4);
    buf.extend_from_slice(&u32::try_from(n).unwrap_or(u32::MAX).to_be_bytes());
    buf.resize(4 + n * 4, 0x11);
    let expected = i64::try_from(buf.len()).unwrap_or(0) * reps;
    let mut ctx = RtContext::default();
    let g_w = kernel_to_word(&mut ctx, &Value::Str(src.to_owned()))
        .ok()
        .and_then(|sw| {
            let g = bench
                .jit
                .call_by_name_owned(bench.compile_spec, &mut ctx, &[&sw])
                .ok();
            let _ = ctx.heap.release(sw);
            g
        });
    let r_w = kernel_to_word(&mut ctx, &Value::Str("Frame".to_owned())).ok();
    let b_w = encode_bytes_array(&mut ctx, &buf).ok();
    let rep_w = kernel_to_word(&mut ctx, &Value::Int(reps.into())).ok();
    let words = match (g_w, r_w, b_w, rep_w) {
        (Some(a), Some(b), Some(c), Some(d)) => vec![a, b, c, d],
        _ => Vec::new(),
    };
    assert_eq!(words.len(), 4);
    UgFixture {
        ctx: RefCell::new(ctx),
        words,
        n,
        expected,
    }
}

pub(super) fn make_bin_tagged_fixture(bench: &BenchJit, n: usize, reps: usize) -> UgFixture {
    let arms = vec!["u8"; n].join(" | ");
    let tags: Vec<String> = (0..n).map(|i| (i * 3 + 1).to_string()).collect();
    let src = format!(
        "struct Pkt grammar {{ tag: u16 with endian(#big) body: ({arms}) with tagged(tag, {}) }}",
        tags.join(", ")
    );
    let expected: i64 = (0..reps).map(|i| i64::try_from(i % n).unwrap_or(0)).sum();
    let mut ctx = RtContext::default();
    let g_w = kernel_to_word(&mut ctx, &Value::Str(src))
        .ok()
        .and_then(|sw| {
            let g = bench
                .jit
                .call_by_name_owned(bench.compile_spec, &mut ctx, &[&sw])
                .ok();
            let _ = ctx.heap.release(sw);
            g
        });
    let r_w = kernel_to_word(&mut ctx, &Value::Str("Pkt".to_owned())).ok();
    let f_w = kernel_to_word(&mut ctx, &Value::Str("body".to_owned())).ok();
    let n_w = kernel_to_word(&mut ctx, &Value::Int(i64::try_from(n).unwrap_or(1).into())).ok();
    let rep_w = kernel_to_word(
        &mut ctx,
        &Value::Int(i64::try_from(reps).unwrap_or(1).into()),
    )
    .ok();
    let words = match (g_w, r_w, f_w, n_w, rep_w) {
        (Some(a), Some(b), Some(c), Some(d), Some(e)) => vec![a, b, c, d, e],
        _ => Vec::new(),
    };
    assert_eq!(words.len(), 5);
    UgFixture {
        ctx: RefCell::new(ctx),
        words,
        n,
        expected,
    }
}

fn encode_i64_array(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut items = Vec::with_capacity(vals.len());
    for &v in vals {
        items.push(kernel_to_word(ctx, &Value::Int(v.into()))?);
    }
    let refs: Vec<&OwnedWord> = items.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in items {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

pub(super) fn call_bsearch_tags(bench: &BenchJit, fx: &UgFixture, reps: usize) -> i64 {
    let mut ctx = fx.ctx.borrow_mut();
    let [keys, alts] = fx.words.as_slice() else {
        return -9;
    };
    let mut acc = 0i64;
    for i in 0..reps {
        let tag = i64::try_from((i % fx.n) * 3 + 1).unwrap_or(0);
        let tw = OwnedWord::int(tag);
        let Ok(out) =
            bench
                .jit
                .call_by_name_owned(bench.bsearch_tags, &mut ctx, &[keys, alts, &tw])
        else {
            return -10;
        };
        let val = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_int())
            .unwrap_or(-11);
        let _ = ctx.heap.release(out);
        acc = acc.wrapping_add(val);
    }
    acc
}

pub(super) fn make_bsearch_tags_fixture(n: usize, reps: usize) -> UgFixture {
    let keys: Vec<i64> = (0..n)
        .map(|i| i64::try_from(i * 3 + 1).unwrap_or(0))
        .collect();
    let alts: Vec<i64> = (0..n).map(|i| i64::try_from(i).unwrap_or(0)).collect();
    let expected: i64 = (0..reps).map(|i| i64::try_from(i % n).unwrap_or(0)).sum();
    let mut ctx = RtContext::default();
    let k_w = encode_i64_array(&mut ctx, &keys).ok();
    let a_w = encode_i64_array(&mut ctx, &alts).ok();
    let words = match (k_w, a_w) {
        (Some(a), Some(b)) => vec![a, b],
        _ => Vec::new(),
    };
    assert_eq!(words.len(), 2);
    UgFixture {
        ctx: RefCell::new(ctx),
        words,
        n,
        expected,
    }
}
