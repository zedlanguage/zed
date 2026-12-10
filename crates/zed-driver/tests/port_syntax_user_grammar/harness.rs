//! Shared JIT harness and workspace staging utilities for `r8_selfhost_port_syntax_user_grammar`.

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock, mpsc};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, kernel_to_word, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;

use super::{PROBE_ENTRIES, repo_root};

const WORKER_STACK_BYTES: usize = 64 << 20;

pub(super) struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub(super) fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed_r8_port_ug_{label}_{}_{id}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        fs::create_dir(&dir)?;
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

pub(super) fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

/// Copies live `zed/selfhost/{span,intern,hash,ds,syntax}` into a temporary package root with `entry.zed`.
pub(super) fn stage_workspace(
    label: &str,
    entry_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(label)?;
    let src = repo_root().join("zed/selfhost");
    let manifest = src.join("zed.manifest");
    if manifest.exists() {
        fs::copy(&manifest, tmp.path().join("zed.manifest"))?;
    }
    let mut dirs: Vec<PathBuf> = ["span", "intern", "hash", "ds", "syntax"]
        .into_iter()
        .map(|sub| src.join(sub))
        .collect();
    while let Some(dir) = dirs.pop() {
        let dst_dir = tmp.path().join(dir.strip_prefix(&src)?);
        fs::create_dir_all(&dst_dir)?;
        for item in fs::read_dir(dir)? {
            let path = item?.path();
            let dst = tmp.path().join(path.strip_prefix(&src)?);
            if path.is_dir() {
                fs::create_dir_all(&dst)?;
                dirs.push(path);
            } else {
                fs::copy(path, dst)?;
            }
        }
    }
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    Ok((tmp, entry))
}

pub(super) fn link_entry(entry: &Path) -> Result<String, Box<dyn Error>> {
    let ws = load_workspace_from_file(entry, &dot_pkg_config())?;
    if ws.has_errors() {
        let diags = ws.diagnostics.as_slice();
        return Err(render_diagnostics(diags, &ws.sources, DiagFormat::Plain).into());
    }
    Ok(link_workspace_to_source(&ws))
}

pub(super) fn check_linked(
    linked: &str,
    interner: &mut Interner,
    tag: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
) {
    let (parsed, resolved, typed) = zed_check::check_module_source_with_config(
        FileId(0),
        linked,
        interner,
        zed_check::CheckConfig::DOT_ASSIGN,
    );
    assert!(parsed.errors.is_empty(), "[{tag}] {:?}", parsed.errors);
    assert!(
        typed.diags.error_count() == 0 && typed.diags.warning_count() == 0,
        "[{tag}] {:?}",
        typed.diags
    );
    assert!(resolved.errors.is_empty(), "[{tag}] {:?}", resolved.errors);
    (parsed, resolved, typed)
}

struct JitHarness {
    interner: Interner,
    jit: JitModule,
    entry_syms: BTreeMap<String, SymId>,
}

impl JitHarness {
    fn compile_entries(linked: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};

        let mut interner = Interner::new();
        let atoms = zed_codegen::AtomTable::from_interner(&mut interner);
        let (parsed, resolved, typed) = check_linked(linked, &mut interner, "ug_probe");
        let mut roots = Vec::with_capacity(entries.len());
        let mut entry_syms = BTreeMap::new();
        for &want in entries {
            let suffix = format!("_pub_{want}");
            let mut found = resolved
                .defs
                .iter_enumerated()
                .filter(|(_, d)| {
                    if !d.is_top {
                        return false;
                    }
                    let raw = interner.resolve_or_empty(d.name);
                    raw == want || (raw.starts_with("__zed_u") && raw.ends_with(&suffix))
                })
                .map(|(id, d)| (id, d.name));
            let (id, sym) = found
                .next()
                .ok_or_else(|| format!("missing linked entry `{want}`"))?;
            assert!(found.next().is_none(), "ambiguous linked entry `{want}`");
            roots.push(id);
            entry_syms.insert(want.to_owned(), sym);
        }
        let elab = elaborate_unit_checked_with_roots(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &[],
            &ElabReachRoots::Explicit(roots),
            &interner,
        )?;
        let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &interner)?;
        let config = JitConfig {
            opt_level: OptLevel::Fast,
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, config)?;
        Ok(Self {
            interner,
            jit,
            entry_syms,
        })
    }

    fn call(&self, fn_name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
        let sym = self
            .entry_syms
            .get(fn_name)
            .copied()
            .or_else(|| self.interner.get(fn_name))
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
        for arg in args {
            owned.push(arg_word(&mut ctx, arg)?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &refs)?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        if ctx.heap.live_objects() != 0 {
            return Err(format!(
                "[{fn_name}] leaked {} RtHeap objects",
                ctx.heap.live_objects()
            )
            .into());
        }
        Ok(val)
    }
}

/// Encodes one argument; `Value::Tuple` encodes as a Zed array `[T]`.
fn arg_word(ctx: &mut RtContext, arg: &Value) -> Result<OwnedWord, Box<dyn Error>> {
    let Value::Tuple(xs) = arg else {
        return Ok(kernel_to_word(ctx, arg)?);
    };
    let mut items = Vec::with_capacity(xs.len());
    for x in xs {
        items.push(kernel_to_word(ctx, x)?);
    }
    let refs: Vec<&OwnedWord> = items.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in items {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn compile_all_probes() -> Result<JitHarness, Box<dyn Error>> {
    let start = std::time::Instant::now();
    let list = PROBE_ENTRIES.join(", ");
    let entry_src = format!(
        "//! User-grammar differential probe driver.\n\
         import syntax.tests.user_grammar_probe.{{{list}}};\n\
         \n\
         ug_probe_driver_tag() -> int = 0;\n"
    );
    let (_tmp, entry) = stage_workspace("ug_all_probes", &entry_src)?;
    let linked = link_entry(&entry)?;
    let j = JitHarness::compile_entries(&linked, PROBE_ENTRIES)?;
    eprintln!(
        "[ug_probe] {} entries compiled in {:.1} s",
        PROBE_ENTRIES.len(),
        start.elapsed().as_secs_f64()
    );
    Ok(j)
}

type CallReply = Result<Value, String>;
type CallReq = (String, Vec<Value>, mpsc::SyncSender<CallReply>);

pub(super) struct SharedUgProbe {
    tx: Mutex<mpsc::Sender<CallReq>>,
}

impl SharedUgProbe {
    pub(super) fn call_str(&self, fn_name: &str, args: &[Value]) -> Result<String, Box<dyn Error>> {
        let val = self.call(fn_name, args)?;
        match &val {
            Value::Str(s) => Ok(s.clone()),
            other => Err(format!("[{fn_name}] expected Str, got {other:?}").into()),
        }
    }

    pub(super) fn call_int(&self, fn_name: &str, args: &[Value]) -> Result<i64, Box<dyn Error>> {
        let val = self.call(fn_name, args)?;
        match &val {
            Value::Int(n) => n
                .to_string()
                .parse::<i64>()
                .map_err(|_| format!("[{fn_name}] int overflow: {n}").into()),
            other => Err(format!("[{fn_name}] expected Int, got {other:?}").into()),
        }
    }

    fn call(&self, fn_name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
        let (rtx, rrx) = mpsc::sync_channel(1);
        let guard = self.tx.lock().map_err(|_| "ug probe lock poisoned")?;
        guard
            .send((fn_name.to_owned(), args.to_vec(), rtx))
            .map_err(|_| "ug probe worker exited")?;
        drop(guard);
        rrx.recv()
            .map_err(|_| "ug probe worker dropped reply")?
            .map_err(Into::into)
    }
}

pub(super) fn shared_probe() -> Result<&'static SharedUgProbe, Box<dyn Error>> {
    static CELL: OnceLock<Result<SharedUgProbe, String>> = OnceLock::new();
    let res = CELL.get_or_init(|| {
        let (tx, rx) = mpsc::channel::<CallReq>();
        let (init_tx, init_rx) = mpsc::sync_channel::<Result<(), String>>(1);
        let _worker = std::thread::Builder::new()
            .name("syntax-ug-probe".to_owned())
            .stack_size(WORKER_STACK_BYTES)
            .spawn(move || {
                let harness = match compile_all_probes() {
                    Ok(h) => {
                        let _ = init_tx.send(Ok(()));
                        h
                    }
                    Err(e) => {
                        let _ = init_tx.send(Err(e.to_string()));
                        return;
                    }
                };
                while let Ok((name, args, reply)) = rx.recv() {
                    let res = harness.call(&name, &args).map_err(|e| e.to_string());
                    let _ = reply.send(res);
                }
            })
            .map_err(|e| e.to_string())?;
        init_rx
            .recv()
            .map_err(|_| "ug probe worker init closed".to_owned())??;
        Ok(SharedUgProbe { tx: Mutex::new(tx) })
    });
    match res {
        Ok(p) => Ok(p),
        Err(msg) => Err(msg.clone().into()),
    }
}
