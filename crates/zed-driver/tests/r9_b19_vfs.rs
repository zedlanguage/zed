//! Regression tests for `PB19` Worker B (`vfs/` & `vfs.zed`):
//! - `P0-1`: full-archive validation and duplicate-name rejection in TAR and ZIP VFS views (parity with Rust)
//! - `P0-2`: shared tracker `live_rc` reference counting in `vfs/cache_budget.zed`
//! - `P1-1` & `P1-2`: distinct inflation/ratio error codes (`12`/`13`) and budgeted `.tar.gz` enforcement

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, compile_source};
use zed_intern::SymId;
use zed_rt::codec_archive::{ArchiveEntry, ZipMethod, gzip_encode, tar_encode, zip_encode};
use zed_rt::vfs::{TarView, VfsSlice, ZipView};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

type TestRes = Result<(), Box<dyn Error>>;

const VFS_ZED_MODULES: &[&str] = &[
    "zed/bootstrap_full/rt/codec_archive/crc_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/gzip_dec.zed",
    "zed/bootstrap_full/rt/vfs/cache_budget.zed",
    "zed/bootstrap_full/rt/vfs/slice.zed",
    "zed/bootstrap_full/rt/vfs/tar_view.zed",
    "zed/bootstrap_full/rt/vfs.zed",
    "zed/bootstrap_full/rt/vfs/gzip_mount.zed",
];

struct CompiledJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledJit {
    fn compile(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source(name, src, CompileConfig::default())?;
        assert!(
            !unit.has_errors(),
            "compile errors in `{name}`:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated module")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing Zed symbol `{name}`").into())
    }

    fn call_int(
        &self,
        fn_name: &str,
        ctx: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<i64, Box<dyn Error>> {
        let sym = self.sym(fn_name)?;
        let out = self.jit.call_by_name_owned(sym, ctx, args)?;
        let val = out
            .as_ref(&ctx.heap)?
            .as_int()
            .ok_or_else(|| format!("`{fn_name}` did not return int"))?;
        ctx.heap.release(out)?;
        Ok(val)
    }
}

fn load_merged(rels: &[&str], trailer: &str) -> Result<String, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut out = String::new();
    for rel in rels {
        out.push_str(&fs::read_to_string(root.join(rel))?);
        out.push('\n');
    }
    out.push_str(trailer);
    out.push('\n');
    Ok(out)
}

fn fresh_ctx() -> RtContext {
    RtContext::new(DEFAULT_STACK_LIMIT)
}

fn bytes_to_pvec(ctx: &mut RtContext, data: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let words: Vec<OwnedWord> = data.iter().map(|&b| OwnedWord::int(i64::from(b))).collect();
    let refs: Vec<&OwnedWord> = words.iter().collect();
    Ok(ctx.heap.alloc_pvec_owned(&refs)?)
}

fn pvec_to_ints(ctx: &RtContext, word: &OwnedWord) -> Result<Vec<i64>, Box<dyn Error>> {
    let items = ctx.heap.inspect_pvec_items(word.as_ref(&ctx.heap)?)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(item.as_int().ok_or("expected int in Vec(int)")?);
    }
    Ok(out)
}

fn call_err_bytes_tuple(
    jit: &CompiledJit,
    fn_name: &str,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<(i64, Vec<u8>), Box<dyn Error>> {
    let sym = jit.sym(fn_name)?;
    let out = jit.jit.call_by_name_owned(sym, ctx, args)?;
    let tup = ctx.heap.inspect_tuple_items(out.as_ref(&ctx.heap)?)?;
    let err = tup[0].as_int().ok_or("missing err")?;
    let items = ctx.heap.inspect_pvec_items(tup[1])?;
    let mut bytes = Vec::with_capacity(items.len());
    for it in items {
        bytes.push(u8::try_from(it.as_int().ok_or("byte int")?)?);
    }
    ctx.heap.release(out)?;
    Ok((err, bytes))
}

const B19_VFS_DRIVER: &str = r#"
b19_tar_open(blob: Vec(int), target: Vec(int)) -> (int, Vec(int)) = {
    local empty: Vec(int) = [];
    local op = vfs_tar_open_entry(vfs_slice_from_bytes(blob, 1), target, 64);
    if op[0] != 0 { (op[0], empty) } else { vfs_slice_read_exact(op[1], 0, op[1].len) }
};

b19_zip_open(blob: Vec(int), target: Vec(int)) -> (int, Vec(int)) = {
    local empty: Vec(int) = [];
    local op = vfs_zip_open_stored_entry(vfs_slice_from_bytes(blob, 2), target, 64);
    if op[0] != 0 { (op[0], empty) } else { vfs_slice_read_exact(op[1], 0, op[1].len) }
};

b19_gz_open(blob: Vec(int), target: Vec(int), max_out: int, max_ratio: int) -> int =
    vfs_open_tar_gz_entry(vfs_slice_from_bytes(blob, 3), target, max_out, 64, max_ratio)[0];

b19_gz_budgeted(blob: Vec(int), target: Vec(int), max_tot: int, used_tot: int) -> Vec(int) = {
    local cfg = VfsBudgetConfig(
        max_total_inflated_bytes: max_tot,
        max_compression_ratio: 1000,
        max_nesting_depth: 16,
        max_open_fds: 256,
        max_entries_per_container: 64,
    );
    local a0 = VfsAllowance(cfg: cfg, depth: 0, total_inflated_bytes: used_tot);
    local tr0 = vfsc_tracker_new();
    local r = vfs_open_tar_gz_entry_budgeted(vfs_slice_from_bytes(blob, 4), target, a0, tr0, 64);
    [r.err, r.tracker.decompression_count, r.allowance.total_inflated_bytes]
};

b19_tracker_rc_regress() -> Vec(int) = {
    local tr0 = vfsc_tracker_new();
    local sp = vfsc_open_spill(tr0, true, 4, 4096, 512, 7);
    local dup_id = vfsc_open_fd(sp[1], 4, 64, 7);
    local cl = vfsc_clone_handle(sp[1], sp[2]);
    local r1 = vfsc_release_handle(cl.tr, sp[2]);
    local r2 = vfsc_release_handle(r1[0], cl.h);
    local r3 = vfsc_release_handle(r2[0], r2[1]);
    local fd1 = vfsc_open_fd(r3[0], 1, 64, 8);
    local fd2 = vfsc_open_fd(fd1[1], 1, 64, 9);
    [
        dup_id[0],
        r3[0].open_fds,
        r3[0].live_spill_files,
        r3[0].live_spill_bytes,
        r3[0].total_fds_closed,
        fd1[0],
        fd2[0],
    ]
};

main() -> int = 0;
"#;

fn build_tar_block_with_csum(mut hdr: [u8; 512]) -> [u8; 512] {
    hdr[148..156].fill(b' ');
    let sum: u32 = hdr.iter().map(|&b| u32::from(b)).sum();
    hdr[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
    hdr
}

fn push_tar_entry(out: &mut Vec<u8>, name: &[u8], body: &[u8], flip_csum: bool) {
    let mut hdr = [0u8; 512];
    hdr[..name.len()].copy_from_slice(name);
    hdr[124..136].copy_from_slice(format!("{:011o}\0", body.len()).as_bytes());
    hdr[156] = b'0';
    hdr[257..262].copy_from_slice(b"ustar");
    let mut blk = build_tar_block_with_csum(hdr);
    if flip_csum {
        blk[150] ^= 0x01;
    }
    out.extend_from_slice(&blk);
    out.extend_from_slice(body);
    while !out.len().is_multiple_of(512) {
        out.push(0);
    }
}

fn finish_tar(entries: &[(&[u8], &[u8], bool)]) -> Vec<u8> {
    let mut out = Vec::new();
    for &(name, body, flip) in entries {
        push_tar_entry(&mut out, name, body, flip);
    }
    out.resize(out.len() + 1024, 0);
    out
}

fn find_pattern(hay: &[u8], pat: &[u8]) -> Option<usize> {
    hay.windows(pat.len()).position(|w| w == pat)
}

fn check_tar_smuggling_cases(
    jit: &CompiledJit,
    ctx: &mut RtContext,
    target: &OwnedWord,
) -> TestRes {
    let tar_dup = finish_tar(&[(b"a.txt", b"benign", false), (b"a.txt", b"evil", false)]);
    let w_dup = bytes_to_pvec(ctx, &tar_dup)?;
    assert_eq!(
        call_err_bytes_tuple(jit, "b19_tar_open", ctx, &[&w_dup, target])?.0,
        4
    );
    assert!(TarView::open(VfsSlice::from_bytes(tar_dup), 64).is_err());
    ctx.heap.release(w_dup)?;

    let tar_bad = finish_tar(&[(b"a.txt", b"ok", false), (b"b.txt", b"x", true)]);
    let w_bad = bytes_to_pvec(ctx, &tar_bad)?;
    assert_eq!(
        call_err_bytes_tuple(jit, "b19_tar_open", ctx, &[&w_bad, target])?.0,
        4
    );
    ctx.heap.release(w_bad)?;

    let tar_slip = finish_tar(&[(b"a.txt", b"ok", false), (b"../x", b"x", false)]);
    let w_slip = bytes_to_pvec(ctx, &tar_slip)?;
    assert_eq!(
        call_err_bytes_tuple(jit, "b19_tar_open", ctx, &[&w_slip, target])?.0,
        1
    );
    ctx.heap.release(w_slip)?;

    let clean_tar = finish_tar(&[(b"a.txt", b"alpha", false), (b"b.txt", b"beta", false)]);
    let w_ctar = bytes_to_pvec(ctx, &clean_tar)?;
    assert_eq!(
        call_err_bytes_tuple(jit, "b19_tar_open", ctx, &[&w_ctar, target])?,
        (0, b"alpha".to_vec())
    );
    ctx.heap.release(w_ctar)?;
    Ok(())
}

#[test]
fn vfs_tar_and_zip_full_scan_rejects_smuggling_and_matches_rust() -> TestRes {
    let src = load_merged(VFS_ZED_MODULES, B19_VFS_DRIVER)?;
    let jit = CompiledJit::compile("r9_b19_vfs_scan", &src)?;
    let mut ctx = fresh_ctx();
    let target = bytes_to_pvec(&mut ctx, b"a.txt")?;

    check_tar_smuggling_cases(&jit, &mut ctx, &target)?;

    let clean_zip = zip_encode(
        &[
            ArchiveEntry::file("a.txt", b"alpha".to_vec()),
            ArchiveEntry::file("b.txt", b"beta".to_vec()),
        ],
        ZipMethod::Stored,
    )?;
    let eocd_pos = find_pattern(&clean_zip, &[0x50, 0x4b, 0x05, 0x06]).ok_or("missing EOCD")?;
    let mut bad_cnt_zip = clean_zip.clone();
    bad_cnt_zip[eocd_pos + 8..eocd_pos + 10].copy_from_slice(&1_u16.to_le_bytes());
    bad_cnt_zip[eocd_pos + 10..eocd_pos + 12].copy_from_slice(&1_u16.to_le_bytes());
    let w_zcnt = bytes_to_pvec(&mut ctx, &bad_cnt_zip)?;
    assert_eq!(
        call_err_bytes_tuple(&jit, "b19_zip_open", &mut ctx, &[&w_zcnt, &target])?.0,
        4
    );
    ctx.heap.release(w_zcnt)?;

    let mut dup_zip = clean_zip.clone();
    let p1 = find_pattern(&dup_zip, b"b.txt").ok_or("missing LFH b.txt")?;
    dup_zip[p1..p1 + 5].copy_from_slice(b"a.txt");
    let p2 = find_pattern(&dup_zip, b"b.txt").ok_or("missing CD b.txt")?;
    dup_zip[p2..p2 + 5].copy_from_slice(b"a.txt");
    let w_zdup = bytes_to_pvec(&mut ctx, &dup_zip)?;
    assert_eq!(
        call_err_bytes_tuple(&jit, "b19_zip_open", &mut ctx, &[&w_zdup, &target])?.0,
        4
    );
    assert!(ZipView::open(VfsSlice::from_bytes(dup_zip), 64).is_err());
    ctx.heap.release(w_zdup)?;

    let w_czip = bytes_to_pvec(&mut ctx, &clean_zip)?;
    assert_eq!(
        call_err_bytes_tuple(&jit, "b19_zip_open", &mut ctx, &[&w_czip, &target])?,
        (0, b"alpha".to_vec())
    );
    ctx.heap.release(w_czip)?;
    ctx.heap.release(target)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn vfs_tracker_shared_rc_and_gzip_budget_regressions() -> TestRes {
    let src = load_merged(VFS_ZED_MODULES, B19_VFS_DRIVER)?;
    let jit = CompiledJit::compile("r9_b19_vfs_budget", &src)?;
    let mut ctx = fresh_ctx();

    // P0-2: shared live_rc prevents double-release negative counters and enforces max_open_fds=1.
    let rc_out = jit
        .jit
        .call_by_name_owned(jit.sym("b19_tracker_rc_regress")?, &mut ctx, &[])?;
    assert_eq!(pvec_to_ints(&ctx, &rc_out)?, vec![12, 0, 0, 0, 1, 0, 4]);
    ctx.heap.release(rc_out)?;

    // P1-1 & P1-2: distinct inflated (12) and ratio (13) codes + budgeted remaining limit.
    let big_tar = tar_encode(&[ArchiveEntry::file("a.txt", vec![b'Z'; 9216])])?;
    assert!(big_tar.len() >= 10240);
    let big_gz = gzip_encode(&big_tar);
    let w_big = bytes_to_pvec(&mut ctx, &big_gz)?;
    let tgt = bytes_to_pvec(&mut ctx, b"a.txt")?;

    let e_inf = jit.call_int(
        "b19_gz_open",
        &mut ctx,
        &[&w_big, &tgt, &OwnedWord::int(1000), &OwnedWord::int(1000)],
    )?;
    assert_eq!(e_inf, 12, "expected vfs_err_budget_inflated (12)");

    let e_rat = jit.call_int(
        "b19_gz_open",
        &mut ctx,
        &[&w_big, &tgt, &OwnedWord::int(100_000), &OwnedWord::int(2)],
    )?;
    assert_eq!(e_rat, 13, "expected vfs_err_budget_ratio (13)");
    ctx.heap.release(w_big)?;

    // Budgeted call: max_total = 1000, already used = 900, gzip payload inflates to 200 bytes -> err 12, decompression_count == 0.
    let small_gz = gzip_encode(&[b'A'; 200]);
    let w_sm = bytes_to_pvec(&mut ctx, &small_gz)?;
    let b_out = jit.jit.call_by_name_owned(
        jit.sym("b19_gz_budgeted")?,
        &mut ctx,
        &[&w_sm, &tgt, &OwnedWord::int(1000), &OwnedWord::int(900)],
    )?;
    assert_eq!(pvec_to_ints(&ctx, &b_out)?, vec![12, 0, 900]);
    ctx.heap.release(b_out)?;
    ctx.heap.release(w_sm)?;
    ctx.heap.release(tgt)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
