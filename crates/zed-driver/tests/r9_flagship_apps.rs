//! End-to-end verification of Ring-3 flagship applications (`R9-02c/flagship-apps`):
//! 1. All 6 pure-Zed modules (`zed/apps/layout_engine/blake3_digest.zed`,
//!    `zed/apps/layout_engine.zed`, `zed/apps/benchmarks/autograd.zed`,
//!    `zed/apps/benchmarks/graph_dbsp.zed`, `zed/apps/benchmarks/codec_sim.zed`,
//!    `zed/apps/benchmarks.zed`) plus both composed apps pass LOC (`<= 500`),
//!    parse, idempotent `format_source`, `CheckConfig::UNIFORM_BLOCKS`, full
//!    4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols across `defined` &
//!    `undefined`, `0` host rpaths, `live_objects() == 0`).
//! 2. Reactive browser layout engine verified bit-for-bit against full batch
//!    layout and an independent pure-Rust BLAKE3 reference across multi-wave
//!    edits (`restyle`, `no_size_cutoff`, `resize`, `insert`, `remove`).
//! 3. Deterministic autograd engine verified across JVP, VJP, Forward-over-Reverse
//!    HVP, analytical Hessian oracle, Hessian symmetry `u^T H v == v^T H u`,
//!    central finite differences, and `#notDifferentiable` kink propagation.
//! 4. Real-world benchmark ports verified against independent Rust oracles:
//!    weighted DAG scheduler + cycle rejection, DBSP streaming join/aggregate,
//!    LZ+RLE codec round-trip + corruption rejection, and symplectic N-body
//!    conservation invariants.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source, format_source, format_word_surface, inspect_elf64, verify_differential,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext, RtHeap, WordRef};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_flagship_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn strip_main(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n")
}

struct CompiledApp {
    jit: JitModule,
    interner: Interner,
}

impl CompiledApp {
    fn compile(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source(name, src, CompileConfig::default())?;
        assert!(
            !unit.has_errors(),
            "compile errors in `{name}`:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn call(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        let sym = self
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("unknown fn `{fn_name}`"))?;
        Ok(self.jit.call_by_name_owned(sym, ctx, args)?)
    }
}

fn release_all(ctx: &mut RtContext, words: Vec<OwnedWord>) -> TestRes {
    for w in words {
        ctx.heap.release(w)?;
    }
    Ok(())
}

fn alloc_i64_vec(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let elems: Vec<OwnedWord> = vals.iter().map(|&v| OwnedWord::int(v)).collect();
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    release_all(ctx, elems)?;
    Ok(arr)
}

fn alloc_f64_vec(ctx: &mut RtContext, vals: &[f64]) -> Result<OwnedWord, Box<dyn Error>> {
    let elems: Vec<OwnedWord> = vals.iter().map(|&v| OwnedWord::f64(v)).collect();
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    release_all(ctx, elems)?;
    Ok(arr)
}

fn take_i64(ctx: &mut RtContext, w: OwnedWord) -> Result<i64, Box<dyn Error>> {
    let v = w.as_ref(&ctx.heap)?.as_int().ok_or("expected int")?;
    ctx.heap.release(w)?;
    Ok(v)
}

fn inspect_list<'a>(
    heap: &'a RtHeap,
    wref: WordRef<'a>,
) -> Result<Vec<WordRef<'a>>, Box<dyn Error>> {
    match heap.inspect_obj_tag(wref)? {
        ObjTag::Array => Ok(heap.inspect_array_items(wref)?),
        ObjTag::PVecRoot => Ok(heap.inspect_pvec_items(wref)?),
        ObjTag::PamSeq => Ok(heap.inspect_pam_seq_items(wref)?),
        other => Err(format!("expected list, got {other:?}").into()),
    }
}

fn take_i64_vec(ctx: &mut RtContext, w: OwnedWord) -> Result<Vec<i64>, Box<dyn Error>> {
    let items = inspect_list(&ctx.heap, w.as_ref(&ctx.heap)?)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(item.as_int().ok_or("list element not int")?);
    }
    ctx.heap.release(w)?;
    Ok(out)
}

fn take_f64_vec(ctx: &mut RtContext, w: OwnedWord) -> Result<Vec<f64>, Box<dyn Error>> {
    let items = inspect_list(&ctx.heap, w.as_ref(&ctx.heap)?)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(item.as_f64().ok_or("list element not f64")?);
    }
    ctx.heap.release(w)?;
    Ok(out)
}

fn take_surface(
    ctx: &mut RtContext,
    w: OwnedWord,
    interner: &Interner,
) -> Result<String, Box<dyn Error>> {
    let s = format_word_surface(ctx, w.as_ref(&ctx.heap)?, interner);
    ctx.heap.release(w)?;
    Ok(s)
}

fn verify_module_four_way_and_elf(
    tag: &str,
    src: &str,
    want_canon: &str,
) -> Result<u64, Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse errors: {:?}",
        parsed.errors
    );
    let f1 = format_source(&format!("{tag}.zed"), src)?;
    let f2 = format_source(&format!("{tag}.zed"), &f1.formatted)?;
    assert_eq!(
        f1.formatted, f2.formatted,
        "[{tag}] formatter not idempotent"
    );

    let report = verify_differential(tag, src, &OracleConfig::default())?;
    assert!(report.max_check_executions <= 1, "[{tag}] duplicate checks");
    assert!(
        report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF >= 1 MB"
    );
    assert_eq!(
        report.kernel_canonical, want_canon,
        "[{tag}] kernel mismatch"
    );
    assert_eq!(
        report.jit_pre_pe_canonical, want_canon,
        "[{tag}] pre-PE mismatch"
    );
    assert_eq!(
        report.jit_post_pe_canonical, want_canon,
        "[{tag}] post-PE mismatch"
    );
    assert_eq!(report.aot_canonical, want_canon, "[{tag}] AOT mismatch");

    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(!unit.has_errors());
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.0.join(tag)))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    zed_codegen::check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for deny in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.contains(deny),
                "[{tag}] compiler symbol `{sym}` leaked into ELF"
            );
        }
    }
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "[{tag}] host rpath leaked into ELF"
    );
    Ok(report.aot_size_bytes)
}

// Independent pure-Rust reference BLAKE3-256 implementation for cross-checking display-list digests.
fn rust_ref_blake3(msg: &[u8]) -> [u8; 32] {
    const IV: [u32; 8] = [
        0x6A09_E667,
        0xBB67_AE85,
        0x3C6E_F372,
        0xA54F_F53A,
        0x510E_527F,
        0x9B05_688C,
        0x1F83_D9AB,
        0x5BE0_CD19,
    ];
    const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

    fn g(st: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
        st[a] = st[a].wrapping_add(st[b]).wrapping_add(mx);
        st[d] = (st[d] ^ st[a]).rotate_right(16);
        st[c] = st[c].wrapping_add(st[d]);
        st[b] = (st[b] ^ st[c]).rotate_right(12);
        st[a] = st[a].wrapping_add(st[b]).wrapping_add(my);
        st[d] = (st[d] ^ st[a]).rotate_right(8);
        st[c] = st[c].wrapping_add(st[d]);
        st[b] = (st[b] ^ st[c]).rotate_right(7);
    }
    fn compress(cv: &[u32; 8], m: &[u32; 16], ctr: u64, blen: u32, flags: u32) -> [u32; 8] {
        let mut st = [
            cv[0],
            cv[1],
            cv[2],
            cv[3],
            cv[4],
            cv[5],
            cv[6],
            cv[7],
            IV[0],
            IV[1],
            IV[2],
            IV[3],
            ctr as u32,
            (ctr >> 32) as u32,
            blen,
            flags,
        ];
        let mut mw = *m;
        for r in 0..7 {
            g(&mut st, 0, 4, 8, 12, mw[0], mw[1]);
            g(&mut st, 1, 5, 9, 13, mw[2], mw[3]);
            g(&mut st, 2, 6, 10, 14, mw[4], mw[5]);
            g(&mut st, 3, 7, 11, 15, mw[6], mw[7]);
            g(&mut st, 0, 5, 10, 15, mw[8], mw[9]);
            g(&mut st, 1, 6, 11, 12, mw[10], mw[11]);
            g(&mut st, 2, 7, 8, 13, mw[12], mw[13]);
            g(&mut st, 3, 4, 9, 14, mw[14], mw[15]);
            if r < 6 {
                let mut nxt = [0u32; 16];
                for i in 0..16 {
                    nxt[i] = mw[PERM[i]];
                }
                mw = nxt;
            }
        }
        let mut out = [0u32; 8];
        for i in 0..8 {
            out[i] = st[i] ^ st[i + 8];
        }
        out
    }
    fn hash_chunk(chunk: &[u8], ctr: u64, is_root: bool) -> [u32; 8] {
        let n_blocks = if chunk.is_empty() {
            1
        } else {
            chunk.len().div_ceil(64)
        };
        let mut cv = IV;
        for b in 0..n_blocks {
            let mut blk = [0u8; 64];
            let slice = &chunk[b * 64..(b * 64 + 64).min(chunk.len())];
            blk[..slice.len()].copy_from_slice(slice);
            let mut words = [0u32; 16];
            for w in 0..16 {
                words[w] = u32::from_le_bytes([
                    blk[w * 4],
                    blk[w * 4 + 1],
                    blk[w * 4 + 2],
                    blk[w * 4 + 3],
                ]);
            }
            let mut f = 0u32;
            if b == 0 {
                f |= 1;
            }
            if b + 1 == n_blocks {
                f |= 2;
            }
            if is_root && b + 1 == n_blocks {
                f |= 8;
            }
            cv = compress(&cv, &words, ctr, slice.len() as u32, f);
        }
        cv
    }
    fn parent_cv(l: &[u32; 8], r: &[u32; 8], flags: u32) -> [u32; 8] {
        let mut m = [0u32; 16];
        m[..8].copy_from_slice(l);
        m[8..].copy_from_slice(r);
        compress(&IV, &m, 0, 64, flags)
    }

    let root_words = if msg.len() <= 1024 {
        hash_chunk(msg, 0, true)
    } else {
        let chunks: Vec<&[u8]> = msg.chunks(1024).collect();
        let mut stack: Vec<[u32; 8]> = Vec::new();
        let mut last = IV;
        for (c, ch) in chunks.iter().enumerate() {
            let mut cv = hash_chunk(ch, c as u64, false);
            if c + 1 == chunks.len() {
                last = cv;
            } else {
                let mut rem = c + 1;
                while rem & 1 == 0 {
                    if let Some(left) = stack.pop() {
                        cv = parent_cv(&left, &cv, 4);
                    }
                    rem >>= 1;
                }
                stack.push(cv);
            }
        }
        let mut cur = last;
        while let Some(left) = stack.pop() {
            let flags = if stack.is_empty() { 12 } else { 4 };
            cur = parent_cv(&left, &cur, flags);
        }
        cur
    };
    let mut out = [0u8; 32];
    for (i, w) in root_words.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
    }
    out
}

#[test]
fn r9_flagship_all_modules_parse_format_check_and_four_way_parity() -> TestRes {
    assert_eq!(CheckConfig::default(), CheckConfig::UNIFORM_BLOCKS);
    let modules = [
        (
            "r9_b3_digest",
            "zed/apps/layout_engine/blake3_digest.zed",
            "int:1",
        ),
        ("r9_layout_engine", "zed/apps/layout_engine.zed", "int:1108"),
        ("r9_autograd", "zed/apps/benchmarks/autograd.zed", "int:112"),
        (
            "r9_graph_dbsp",
            "zed/apps/benchmarks/graph_dbsp.zed",
            "int:11",
        ),
        (
            "r9_codec_sim",
            "zed/apps/benchmarks/codec_sim.zed",
            "int:11",
        ),
        ("r9_benchmarks_facade", "zed/apps/benchmarks.zed", "int:151"),
    ];
    for (tag, rel, want) in modules {
        let src = read_zed(rel)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC ({loc})");
        let sz = verify_module_four_way_and_elf(tag, &src, want)?;
        println!("FLAGSHIP_PARITY_OK:{tag}:{loc} LOC:{sz} B:{want}");
    }

    // Composed reactive layout + BLAKE3 display-list digest 4-way parity.
    let composed_layout = format!(
        "{}\n\n{}\n\n{}\n",
        strip_main(&read_zed("zed/apps/layout_engine/blake3_digest.zed")?),
        strip_main(&read_zed("zed/apps/layout_engine.zed")?),
        r#"
main() -> int {
    local vp = lay_init_viewport(1280, 720, 8, 20, 2, 16);
    local s0 = lay_full_batch(lay_build_dom(4), vp);
    local s1 = lay_apply_edit(s0, 0, 2, 88, -1, 0);
    local s2 = lay_apply_edit(s1, 2, 3, 24, 180, 36);
    local b2 = lay_full_batch(s2.dom, vp);
    local d_inc = b3_display_list_digest(s2.dom.alive, s2.xs, s2.ys, s2.ws, s2.hs, s2.dom.color_tag);
    local d_bat = b3_display_list_digest(b2.dom.alive, b2.xs, b2.ys, b2.ws, b2.hs, b2.dom.color_tag);
    local same = loop i {
        initial ok = 1;
        while i < 32 && ok == 1;
        local a = d_inc[i] else #outOfBounds -> -1;
        local b = d_bat[i] else #outOfBounds -> -2;
        ok' = if a == b { 1 } else { 0 };
    };
    lay_states_equal(s2, b2) * 100 + same.ok * 10 + (if s1.recomputed == 1 { 1 } else { 0 })
}
"#
    );
    let sz_lay =
        verify_module_four_way_and_elf("r9_composed_layout_b3", &composed_layout, "int:111")?;
    println!("FLAGSHIP_PARITY_OK:r9_composed_layout_b3:{sz_lay} B:int:111");

    // Composed flagship benchmarks suite 4-way parity.
    let composed_bench = format!(
        "{}\n\n{}\n\n{}\n\n{}\n\n{}\n",
        strip_main(&read_zed("zed/apps/benchmarks.zed")?),
        strip_main(&read_zed("zed/apps/benchmarks/autograd.zed")?),
        strip_main(&read_zed("zed/apps/benchmarks/graph_dbsp.zed")?),
        strip_main(&read_zed("zed/apps/benchmarks/codec_sim.zed")?),
        r#"
main() -> int = bm_self_check() + ad_self_check() + gd_self_check() + cs_self_check();
"#
    );
    let sz_bm =
        verify_module_four_way_and_elf("r9_composed_benchmarks", &composed_bench, "int:285")?;
    println!("FLAGSHIP_PARITY_OK:r9_composed_benchmarks:{sz_bm} B:int:285");
    Ok(())
}

#[test]
fn r9_flagship_layout_engine_reactivity_and_blake3_oracle() -> TestRes {
    let composed = format!(
        "{}\n\n{}\n\n{}\n",
        strip_main(&read_zed("zed/apps/layout_engine/blake3_digest.zed")?),
        strip_main(&read_zed("zed/apps/layout_engine.zed")?),
        r#"
lay_verify_multi_wave(panel_count: int) -> [int] {
    local vp = lay_init_viewport(1440, 900, 8, 20, 2, 32);
    local s0 = lay_full_batch(lay_build_dom(panel_count), vp);
    // Wave 1: restyle color on leaf 2 -> narrow-waist early cutoff (recomputed == 1)
    local s1 = lay_apply_edit(s0, 0, 2, 123, -1, 0);
    // Wave 2: text edit staying inside fixed badge leaf 2 -> early cutoff (recomputed == 1)
    local s2 = lay_apply_edit(s1, 1, 2, 9, 0, 0);
    // Wave 3: resize body leaf 3 inside FlexRow panel 1
    local s3 = lay_apply_edit(s2, 2, 3, 30, 220, 44);
    // Wave 4: resize body leaf 7 inside Grid2Col panel 5
    local s4 = lay_apply_edit(s3, 2, 7, 26, 190, 40);
    // Wave 5: insert new leaf under Grid2Col panel 5
    local s5 = lay_apply_edit(s4, 3, 5, 3, 15, 77);
    // Wave 6: remove single leaf 4 from FlexRow panel 1
    local s6 = lay_apply_edit(s5, 4, 4, 0, 0, 0);
    // Wave 7: remove entire FlexCol panel 9 (with all its child leaves!)
    local s7 = lay_apply_edit(s6, 4, 9, 0, 0, 0);
    // Fail-closed edits: remove root 0, insert into leaf 2, OOB node, bad edit kind
    local fc1 = lay_apply_edit(s7, 4, 0, 0, 0, 0);
    local fc2 = lay_apply_edit(fc1, 3, 2, 3, 5, 5);
    local fc3 = lay_apply_edit(fc2, 0, 99999, 1, -1, 0);
    local fc4 = lay_apply_edit(fc3, 99, 2, 1, 0, 0);
    local fc5 = lay_apply_edit(fc4, 1, 2, -5, 0, 0);
    local fc6 = lay_apply_edit(fc5, 2, 3, 10, -1, 10);
    local fc7 = lay_apply_edit(fc6, 3, 5, 3, -3, 77);

    local b1 = lay_full_batch(s1.dom, vp);
    local b2 = lay_full_batch(s2.dom, vp);
    local b3 = lay_full_batch(s3.dom, vp);
    local b4 = lay_full_batch(s4.dom, vp);
    local b5 = lay_full_batch(s5.dom, vp);
    local b6 = lay_full_batch(s6.dom, vp);
    local b7 = lay_full_batch(s7.dom, vp);

    local d_inc = b3_display_list_digest(s7.dom.alive, s7.xs, s7.ys, s7.ws, s7.hs, s7.dom.color_tag);
    local d_bat = b3_display_list_digest(b7.dom.alive, b7.xs, b7.ys, b7.ws, b7.hs, b7.dom.color_tag);
    local dig_eq = loop i {
        initial ok = 1;
        while i < 32 && ok == 1;
        local a = d_inc[i] else #outOfBounds -> -1;
        local b = d_bat[i] else #outOfBounds -> -2;
        ok' = if a == b { 1 } else { 0 };
    };
    [
        lay_states_equal(s1, b1),
        lay_states_equal(s2, b2),
        lay_states_equal(s3, b3),
        lay_states_equal(s4, b4),
        lay_states_equal(s5, b5),
        lay_states_equal(s6, b6),
        lay_states_equal(s7, b7),
        lay_states_equal(s7, fc7),
        dig_eq.ok,
        s1.recomputed,
        s2.recomputed,
        s7.early_cutoffs,
        s7.wave_id,
    ]
}

// Regression for P0-1: container `class_id` change keeping identical outer `(240, 36)` size
// MUST reposition children cleanly while preserving ancestor early cutoff.
lay_p0_1_container_class_restyle() -> [int] {
    local vp = lay_init_viewport(1280, 720, 8, 10, 2, 16);
    local d0 = lay_push_node(LayDom(), -1, 0, 0, 0, 10, 0, 0);
    local d1 = lay_push_node(d0, 0, 1, 1, 0, 20, 0, 0);
    local d2 = lay_push_node(d1, 1, 4, 3, 1, 30, 214, 10);
    local s0 = lay_full_batch(d2, vp);
    local s1 = lay_apply_edit(s0, 0, 1, 55, 2, 0);
    local b1 = lay_full_batch(s1.dom, vp);
    local pw0 = s0.ws[1] else #outOfBounds -> 0;
    local ph0 = s0.hs[1] else #outOfBounds -> 0;
    local pw1 = s1.ws[1] else #outOfBounds -> 0;
    local ph1 = s1.hs[1] else #outOfBounds -> 0;
    local cx0 = s0.xs[2] else #outOfBounds -> 0;
    local cx1 = s1.xs[2] else #outOfBounds -> 0;
    local cy0 = s0.ys[2] else #outOfBounds -> 0;
    local cy1 = s1.ys[2] else #outOfBounds -> 0;
    [lay_states_equal(s1, b1), pw0, ph0, pw1, ph1, cx0 - cx1, cy0 - cy1, s1.early_cutoffs]
}
"#
    );
    let app = CompiledApp::compile("r9_layout_oracle", &composed)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Cross-check pure-Zed BLAKE3 bit-for-bit against Rust reference across 0 B, 3 B, 64 B, 1024 B, 2500 B.
    let cases: [Vec<u8>; 5] = [
        vec![],
        b"abc".to_vec(),
        (0..64u8).collect(),
        (0..1024usize)
            .map(|i| ((i * 37 + 11) & 0xFF) as u8)
            .collect(),
        (0..2500usize)
            .map(|i| ((i * 53 + 7) & 0xFF) as u8)
            .collect(),
    ];
    for payload in &cases {
        let want = rust_ref_blake3(payload);
        let ints: Vec<i64> = payload.iter().map(|&b| i64::from(b)).collect();
        let arg = alloc_i64_vec(&mut ctx, &ints)?;
        let out = app.call(&mut ctx, "b3_hash_bytes", &[&arg])?;
        ctx.heap.release(arg)?;
        let got: Vec<u8> = take_i64_vec(&mut ctx, out)?
            .into_iter()
            .map(|x| x as u8)
            .collect();
        assert_eq!(
            got.as_slice(),
            &want[..],
            "BLAKE3 mismatch for len={}",
            payload.len()
        );
    }

    // 2. Verify 7-wave incremental layout == full batch + BLAKE3 display-list digest + early cutoff.
    let pc = OwnedWord::int(16);
    let res = app.call(&mut ctx, "lay_verify_multi_wave", &[&pc])?;
    ctx.heap.release(pc)?;
    let v = take_i64_vec(&mut ctx, res)?;
    assert_eq!(v.len(), 13);
    for (wave, &eq) in v.iter().enumerate().take(7) {
        assert_eq!(eq, 1, "incremental != full batch on wave {}", wave + 1);
    }
    assert_eq!(v[7], 1, "fail-closed edits modified state");
    assert_eq!(v[8], 1, "BLAKE3 display-list digest mismatch");
    assert_eq!(v[9], 1, "wave 1 restyle must cut off at 1 node");
    assert_eq!(
        v[10], 1,
        "wave 2 no-size-change text edit must cut off at 1 node"
    );
    assert!(v[11] >= 2, "expected >= 2 early cutoffs, got {}", v[11]);
    assert_eq!(v[12], 7, "expected wave_id == 7");

    // 3. P0-1 regression: container `class_id` restyle preserving outer `(240, 36)` repositions child by `-2 px`.
    let r_p01 = app.call(&mut ctx, "lay_p0_1_container_class_restyle", &[])?;
    let p01 = take_i64_vec(&mut ctx, r_p01)?;
    assert_eq!(
        p01,
        vec![1, 240, 36, 240, 36, 2, 2, 1],
        "P0-1 regression mismatch"
    );
    assert_eq!(ctx.heap.live_objects(), 0, "layout oracle leaked objects");
    Ok(())
}

// Independent analytical Rust oracle for `zed/apps/benchmarks/autograd.zed`.
fn rust_analytical_ad(theta: &[f64], xs: &[f64], v: &[f64]) -> (f64, Vec<f64>, Vec<f64>) {
    let n = theta.len();
    let bias = |i: usize| [-0.3, -0.2, -0.1, 0.0, 0.1, 0.2, 0.3, 0.4][i % 8];
    let wa = |i: usize| [1.0, 1.25, 1.5, 1.75][i % 4];
    let mut h = vec![0.0; n];
    let mut dh = vec![0.0; n];
    let mut d2h = vec![0.0; n];
    for i in 0..n {
        let z = theta[i] * xs[i] + bias(i);
        let den = 1.0 + 0.5 * z * z;
        h[i] = z / den;
        dh[i] = (1.0 - 0.5 * z * z) / (den * den);
        d2h[i] = z * (0.5 * z * z - 3.0) / (den * den * den);
    }
    let mut loss = 0.0;
    for i in 0..n {
        loss += 0.5 * wa(i) * h[i] * h[i] + 0.1 * theta[i] * theta[i];
        if i + 1 < n {
            loss += 0.35 * h[i] * h[i + 1];
        }
    }
    let mut dldh = vec![0.0; n];
    for i in 0..n {
        dldh[i] = wa(i) * h[i];
        if i > 0 {
            dldh[i] += 0.35 * h[i - 1];
        }
        if i + 1 < n {
            dldh[i] += 0.35 * h[i + 1];
        }
    }
    let mut grad = vec![0.0; n];
    let mut hvp = vec![0.0; n];
    for i in 0..n {
        let dhi_dti = dh[i] * xs[i];
        let d2hi_dti2 = d2h[i] * xs[i] * xs[i];
        grad[i] = dldh[i] * dhi_dti + 0.2 * theta[i];
        let diag = (wa(i) * dhi_dti * dhi_dti + dldh[i] * d2hi_dti2) + 0.2;
        let mut hv = diag * v[i];
        if i > 0 {
            hv += 0.35 * dhi_dti * (dh[i - 1] * xs[i - 1]) * v[i - 1];
        }
        if i + 1 < n {
            hv += 0.35 * dhi_dti * (dh[i + 1] * xs[i + 1]) * v[i + 1];
        }
        hvp[i] = hv;
    }
    (loss, grad, hvp)
}

#[test]
fn r9_flagship_autograd_jvp_vjp_hvp_exact_analytical_oracle() -> TestRes {
    let src = format!(
        "{}\n\n{}\n",
        strip_main(&read_zed("zed/apps/benchmarks/autograd.zed")?),
        r#"
ad_jvp_pair(th: [f64], xs: [f64], v: [f64]) -> [f64] {
    local d = ad_jvp(th, xs, v);
    [d.val, d.tan]
}
ad_vjp_grad(th: [f64], xs: [f64]) -> [f64] = ad_vjp(th, xs).grad;
ad_hvp_vec(th: [f64], xs: [f64], v: [f64]) -> [f64] = ad_hvp(th, xs, v).hvp;
ad_hvp_grad(th: [f64], xs: [f64], v: [f64]) -> [f64] = ad_hvp(th, xs, v).grad;
"#
    );
    let app = CompiledApp::compile("r9_autograd_oracle", &src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    let theta = [0.65, -0.42, 0.91, -0.28, 0.53, -0.77];
    let xs = [1.15, 0.72, -0.84, 1.31, -0.62, 0.95];
    let v = [0.51, -0.33, 0.79, 0.24, -0.61, 0.44];
    let u = [-0.43, 0.88, 0.17, -0.69, 0.32, -0.55];
    let (loss_ref, grad_ref, hvp_ref) = rust_analytical_ad(&theta, &xs, &v);
    let jvp_ref: f64 = grad_ref.iter().zip(v.iter()).map(|(a, b)| a * b).sum();

    let w_th = alloc_f64_vec(&mut ctx, &theta)?;
    let w_xs = alloc_f64_vec(&mut ctx, &xs)?;
    let w_v = alloc_f64_vec(&mut ctx, &v)?;
    let w_u = alloc_f64_vec(&mut ctx, &u)?;

    let out_jvp = app.call(&mut ctx, "ad_jvp_pair", &[&w_th, &w_xs, &w_v])?;
    let jvp_got = take_f64_vec(&mut ctx, out_jvp)?;
    assert!((jvp_got[0] - loss_ref).abs() < 1e-13, "loss mismatch");
    assert!((jvp_got[1] - jvp_ref).abs() < 1e-13, "JVP tangent mismatch");

    let out_vjp = app.call(&mut ctx, "ad_vjp_grad", &[&w_th, &w_xs])?;
    let vjp_got = take_f64_vec(&mut ctx, out_vjp)?;
    let out_hg = app.call(&mut ctx, "ad_hvp_grad", &[&w_th, &w_xs, &w_v])?;
    let hvp_grad = take_f64_vec(&mut ctx, out_hg)?;
    let out_hv = app.call(&mut ctx, "ad_hvp_vec", &[&w_th, &w_xs, &w_v])?;
    let hvp_v = take_f64_vec(&mut ctx, out_hv)?;
    let out_hu = app.call(&mut ctx, "ad_hvp_vec", &[&w_th, &w_xs, &w_u])?;
    let hvp_u = take_f64_vec(&mut ctx, out_hu)?;
    for i in 0..theta.len() {
        assert!(
            (vjp_got[i] - grad_ref[i]).abs() < 1e-13,
            "VJP grad[{i}] mismatch"
        );
        assert!(
            (hvp_grad[i] - grad_ref[i]).abs() < 1e-13,
            "HVP grad[{i}] mismatch"
        );
        assert!((hvp_v[i] - hvp_ref[i]).abs() < 1e-12, "HVP[{i}] mismatch");
    }

    // Hessian symmetry: `u^T (H v) == v^T (H u)`.
    let ut_hv: f64 = u.iter().zip(hvp_v.iter()).map(|(a, b)| a * b).sum();
    let vt_hu: f64 = v.iter().zip(hvp_u.iter()).map(|(a, b)| a * b).sum();
    assert!(
        (ut_hv - vt_hu).abs() < 1e-12,
        "Hessian symmetry violated: {ut_hv} vs {vt_hu}"
    );

    // Central finite-difference verification of HVP (`eps = 1e-6`).
    let eps = 1e-6;
    let th_plus: Vec<f64> = theta
        .iter()
        .zip(v.iter())
        .map(|(t, dv)| t + eps * dv)
        .collect();
    let th_minus: Vec<f64> = theta
        .iter()
        .zip(v.iter())
        .map(|(t, dv)| t - eps * dv)
        .collect();
    let w_tp = alloc_f64_vec(&mut ctx, &th_plus)?;
    let w_tm = alloc_f64_vec(&mut ctx, &th_minus)?;
    let out_gp = app.call(&mut ctx, "ad_vjp_grad", &[&w_tp, &w_xs])?;
    let gp = take_f64_vec(&mut ctx, out_gp)?;
    let out_gm = app.call(&mut ctx, "ad_vjp_grad", &[&w_tm, &w_xs])?;
    let gm = take_f64_vec(&mut ctx, out_gm)?;
    for i in 0..theta.len() {
        let fd = (gp[i] - gm[i]) / (2.0 * eps);
        assert!(
            (fd - hvp_v[i]).abs() < 1e-7,
            "FD HVP[{i}] mismatch: fd={fd}, ad={}",
            hvp_v[i]
        );
    }

    // Kink propagation `#notDifferentiable` at `x == 0.0`.
    let z0 = OwnedWord::f64(0.0);
    let d1 = OwnedWord::f64(1.0);
    let kink = app.call(&mut ctx, "ad_relu_jvp", &[&z0, &d1])?;
    assert_eq!(
        take_surface(&mut ctx, kink, &app.interner)?,
        "#notDifferentiable"
    );

    release_all(&mut ctx, vec![w_th, w_xs, w_v, w_u, w_tp, w_tm, z0, d1])?;
    assert_eq!(ctx.heap.live_objects(), 0, "autograd oracle leaked objects");
    Ok(())
}

#[test]
fn r9_flagship_real_world_workloads_oracle() -> TestRes {
    let src = format!(
        "{}\n\n{}\n\n{}\n\n{}\n",
        strip_main(&read_zed("zed/apps/benchmarks.zed")?),
        strip_main(&read_zed("zed/apps/benchmarks/graph_dbsp.zed")?),
        strip_main(&read_zed("zed/apps/benchmarks/codec_sim.zed")?),
        r#"
oracle_dag_layered(n: int) -> [int] {
    local g = bm_gen_layered_dag(n);
    local r = wk_dag_schedule(g.n_verts, g.u_arr, g.v_arr, g.w_arr) else #cycleDetected -> WkDagReport();
    [r.topo_len, r.shortest_sink, r.makespan, r.topo_checksum]
}
oracle_dag_cycle() -> int =
    (wk_dag_schedule(3, [0, 1, 2], [1, 2, 0], [1, 1, 1]) else #cycleDetected -> WkDagReport(topo_len: -7)).topo_len;
oracle_p0_2_mismatched_lengths() -> [int] {
    local bad_v = (wk_dag_schedule(3, [0, 1], [1], [2, 3]) else #cycleDetected -> WkDagReport(topo_len: -11)).topo_len;
    local bad_w = (wk_dag_schedule(3, [0, 1], [1, 2], [2]) else #cycleDetected -> WkDagReport(topo_len: -12)).topo_len;
    local st0 = wk_dbsp_init(3, 2);
    local st_dw = wk_dbsp_apply_wave(st0, [10, 20, 30], [0, 1, 0], [0, 1], [1]);
    local st_dg = wk_dbsp_apply_wave(st0, [10, 20, 30], [0, 1], [0], [1]);
    [bad_v, bad_w, st_dw.waves, st_dg.waves]
}
oracle_dbsp_waves(n: int) -> [int] {
    local b = bm_gen_dbsp_batch(n, 8);
    local st0 = wk_dbsp_init(n, 8);
    local st1 = wk_dbsp_apply_wave(st0, b.prices, b.groups, b.delta_prods, b.delta_weights);
    local retr_w = for i in 0..<n { if (i mod 3) == 0 { -1 } else { 0 } };
    local st2 = wk_dbsp_apply_wave(st1, b.prices, b.groups, b.delta_prods, retr_w);
    local bref = wk_dbsp_batch_ref(b.prices, b.groups, 8, st2.row_mult);
    local sum0 = st2.group_sum[0] else #outOfBounds -> 0;
    [wk_dbsp_equal(st2, bref), st2.waves, sum0]
}
oracle_lz_roundtrip(n: int) -> [int] {
    local raw = bm_gen_lz_corpus(n);
    local enc = wk_lz_compress(raw);
    local dec = wk_lz_decompress(enc) else #corruptStream -> [];
    local bad1 = match wk_lz_decompress([9, 1]) { #corruptStream -> -1, _ -> 0 };
    local bad2 = match wk_lz_decompress([1, 65]) { #corruptStream -> -1, _ -> 0 };
    local bad3 = match wk_lz_decompress([2, 10, 4]) { #corruptStream -> -1, _ -> 0 };
    [wk_bytes_equal(raw, dec), raw.len(), enc.len(), bad1, bad2, bad3]
}
oracle_symplectic(n: int, steps: int) -> [f64] {
    local r = wk_symplectic_sim(n, steps, 0.02);
    [r.init_momentum, r.final_momentum, r.momentum_drift, r.init_energy, r.final_energy, r.rel_energy_drift]
}
"#
    );
    let app = CompiledApp::compile("r9_workloads_oracle", &src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // (a) Layered DAG shortest path & makespan vs independent Rust DP oracle + cycle rejection.
    let n_v = 32usize;
    let mut dmin = vec![i64::MAX / 4; n_v];
    let mut dmax = vec![0i64; n_v];
    dmin[0] = 0;
    for i in 0..(n_v - 1) {
        let w1 = 1 + ((i * 5 + 3) % 11) as i64;
        dmin[i + 1] = dmin[i + 1].min(dmin[i] + w1);
        dmax[i + 1] = dmax[i + 1].max(dmax[i] + w1);
        if i + 2 < n_v {
            let w2 = 2 + ((i * 7 + 1) % 13) as i64;
            dmin[i + 2] = dmin[i + 2].min(dmin[i] + w2);
            dmax[i + 2] = dmax[i + 2].max(dmax[i] + w2);
        }
    }
    let w_n = OwnedWord::int(n_v as i64);
    let out_dag = app.call(&mut ctx, "oracle_dag_layered", &[&w_n])?;
    let dag_got = take_i64_vec(&mut ctx, out_dag)?;
    assert_eq!(dag_got[0], n_v as i64);
    assert_eq!(dag_got[1], dmin[n_v - 1], "shortest path mismatch");
    assert_eq!(
        dag_got[2],
        *dmax.iter().max().ok_or("empty dmax")?,
        "makespan mismatch"
    );
    let out_cyc = app.call(&mut ctx, "oracle_dag_cycle", &[])?;
    let cyc_got = take_i64(&mut ctx, out_cyc)?;
    assert_eq!(cyc_got, -7, "3-cycle must fail closed");
    let out_p02 = app.call(&mut ctx, "oracle_p0_2_mismatched_lengths", &[])?;
    let p02_got = take_i64_vec(&mut ctx, out_p02)?;
    assert_eq!(
        p02_got,
        vec![-11, -12, 0, 0],
        "P0-2 mismatched lengths must fail closed"
    );

    // (b) DBSP streaming join/aggregate vs batch reference + Rust oracle.
    let w_64 = OwnedWord::int(64);
    let out_dbsp = app.call(&mut ctx, "oracle_dbsp_waves", &[&w_64])?;
    let dbsp_got = take_i64_vec(&mut ctx, out_dbsp)?;
    let mut rust_g0 = 0i64;
    for i in 0..64i64 {
        let mult = (if i % 5 == 0 { 2 } else { 1 }) + (if i % 3 == 0 { -1 } else { 0 });
        if i % 8 == 0 {
            rust_g0 += mult * (10 + ((i * 13) % 90));
        }
    }
    assert_eq!(dbsp_got, vec![1, 2, rust_g0]);

    // (c) LZ+RLE lossless compression + real compression ratio + fail-closed corruption checks.
    let w_512 = OwnedWord::int(512);
    let out_lz = app.call(&mut ctx, "oracle_lz_roundtrip", &[&w_512])?;
    let lz_got = take_i64_vec(&mut ctx, out_lz)?;
    assert_eq!(lz_got[0], 1, "LZ+RLE roundtrip mismatch");
    assert_eq!(lz_got[1], 512);
    assert!(
        lz_got[2] < 320,
        "expected real compression (< 320), got {}",
        lz_got[2]
    );
    assert_eq!(
        &lz_got[3..6],
        &[-1, -1, -1],
        "corrupt streams must fail closed"
    );

    // (d) Symplectic N-body momentum conservation & Hamiltonian stability + bit-exact repeatability.
    let w_50 = OwnedWord::int(50);
    let out_sim1 = app.call(&mut ctx, "oracle_symplectic", &[&w_64, &w_50])?;
    let sim1 = take_f64_vec(&mut ctx, out_sim1)?;
    let out_sim2 = app.call(&mut ctx, "oracle_symplectic", &[&w_64, &w_50])?;
    let sim2 = take_f64_vec(&mut ctx, out_sim2)?;
    assert_eq!(
        sim1, sim2,
        "symplectic simulation must be bit-identical across runs"
    );
    assert!(sim1[2] < 1e-11, "momentum drift {} >= 1e-11", sim1[2]);
    assert!(sim1[5] < 1e-3, "relative energy drift {} >= 1e-3", sim1[5]);

    release_all(&mut ctx, vec![w_n, w_64, w_512, w_50])?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "workloads oracle leaked objects"
    );
    Ok(())
}
