//! Shared JIT harness for `r8_selfhost_port_syntax_core`: compiles `probe.zed` once on a
//! dedicated `DEEP_NATIVE_STACK` thread and serves every differential test synchronously.

use std::collections::BTreeMap;
use std::error::Error;
use std::sync::{Mutex, OnceLock, mpsc};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{kernel_to_word, word_to_kernel};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;

use super::{PROBE_ENTRIES, api, canon, link_entry, stage_workspace};

/// Runtime frame limit and native stack size for the depth-limit differential.
pub(super) const DEEP_FRAME_LIMIT: u32 = 1 << 16;
const DEEP_NATIVE_STACK: usize = 512 << 20;

pub(super) struct JitHarness {
    interner: Interner,
    jit: JitModule,
    entry_syms: BTreeMap<String, SymId>,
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

impl JitHarness {
    pub(super) fn compile_entries(linked: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};

        let mut interner = Interner::new();
        let atoms = zed_codegen::AtomTable::from_interner(&mut interner);
        let (parsed, resolved, typed) = check_linked(linked, &mut interner, "probe");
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

    /// Calls `fn_name` under a call-depth limit of `limit` frames, checks that the runtime heap is
    /// empty afterward, and returns the canonical result and peak depth.
    pub(super) fn call_limited(
        &self,
        fn_name: &str,
        args: &[Value],
        limit: u32,
    ) -> Result<(canon::Canon, u32), Box<dyn Error>> {
        let sym = self
            .entry_syms
            .get(fn_name)
            .copied()
            .or_else(|| self.interner.get(fn_name))
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        let mut ctx = RtContext::new(limit);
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
        Ok((canon::from_value(&val, &self.interner)?, ctx.stack.peak()))
    }
}

/// Encodes one probe argument. No probe takes a tuple, so a `Value::Tuple` is passed as an array.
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

/// Builds one staged entry re-exporting every entry from `probe.zed`, `probe_diag.zed`, and
/// `probe_api.zed`, compiling all 22 differential probes in a single Cranelift JIT pass.
fn compile_all_probes() -> Result<JitHarness, Box<dyn Error>> {
    let start = std::time::Instant::now();
    let p_list = PROBE_ENTRIES.join(", ");
    let d_list = api::DIAG_ENTRIES.join(", ");
    let a_list = api::API_ENTRIES.join(", ");
    let entry_src = format!(
        "//! Combined differential probe driver.\n\
         import syntax.tests.probe.{{{p_list}}};\n\
         import syntax.tests.probe_diag.{{{d_list}}};\n\
         import syntax.tests.probe_api.{{{a_list}}};\n\
         \n\
         probe_driver_tag() -> int = 0;\n"
    );
    let (_tmp, entry) = stage_workspace("all_probes", &entry_src)?;
    let linked = link_entry(&entry)?;
    let mut all_entries: Vec<&str> = Vec::new();
    all_entries.extend_from_slice(PROBE_ENTRIES);
    all_entries.extend_from_slice(api::DIAG_ENTRIES);
    all_entries.extend_from_slice(api::API_ENTRIES);
    let j = JitHarness::compile_entries(&linked, &all_entries)?;
    eprintln!(
        "[probe] {} combined entries compiled in {:.1} s",
        all_entries.len(),
        start.elapsed().as_secs_f64()
    );
    Ok(j)
}

type CallReply = Result<(canon::Canon, u32), String>;
type CallReq = (String, Vec<Value>, u32, mpsc::SyncSender<CallReply>);

/// Client handle to the single `PROBE_PATH` JIT worker thread.
pub(super) struct SharedProbe {
    tx: Mutex<mpsc::Sender<CallReq>>,
}

impl SharedProbe {
    pub(super) fn call(
        &self,
        fn_name: &str,
        args: &[Value],
    ) -> Result<canon::Canon, Box<dyn Error>> {
        Ok(self.call_limited(fn_name, args, DEFAULT_STACK_LIMIT)?.0)
    }

    pub(super) fn call_limited(
        &self,
        fn_name: &str,
        args: &[Value],
        limit: u32,
    ) -> Result<(canon::Canon, u32), Box<dyn Error>> {
        let (rtx, rrx) = mpsc::sync_channel(1);
        let guard = self.tx.lock().map_err(|_| "shared probe lock poisoned")?;
        guard
            .send((fn_name.to_owned(), args.to_vec(), limit, rtx))
            .map_err(|_| "shared probe worker exited")?;
        drop(guard);
        rrx.recv()
            .map_err(|_| "shared probe worker dropped reply")?
            .map_err(Into::into)
    }
}

/// Returns the shared compiled `probe.zed` worker, compiling all [`PROBE_ENTRIES`] once per binary.
pub(super) fn shared_probe() -> Result<&'static SharedProbe, Box<dyn Error>> {
    static CELL: OnceLock<Result<SharedProbe, String>> = OnceLock::new();
    let res = CELL.get_or_init(|| {
        let (tx, rx) = mpsc::channel::<CallReq>();
        let (init_tx, init_rx) = mpsc::sync_channel::<Result<(), String>>(1);
        let _worker = std::thread::Builder::new()
            .name("syntax-core-probe".to_owned())
            .stack_size(DEEP_NATIVE_STACK)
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
                while let Ok((name, args, limit, reply)) = rx.recv() {
                    let res = harness
                        .call_limited(&name, &args, limit)
                        .map_err(|e| e.to_string());
                    let _ = reply.send(res);
                }
            })
            .map_err(|e| e.to_string())?;
        init_rx
            .recv()
            .map_err(|_| "shared probe init channel closed".to_owned())??;
        Ok(SharedProbe { tx: Mutex::new(tx) })
    });
    match res {
        Ok(p) => Ok(p),
        Err(msg) => Err(msg.clone().into()),
    }
}
