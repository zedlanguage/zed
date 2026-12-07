//! Thin pure-Zed test driver shims calling real runtime entry points under
//! `zed/bootstrap_full/rt/` for live Rust-vs-Zed differential parity checks.

#![forbid(unsafe_code)]

pub const STANDALONE_4WAY_CASES: &[(&str, &str, &str)] = &[
    (
        "r9_tsv_4way",
        "zed/bootstrap_full/rt/codec_text_tsv.zed",
        "tsv_self_check()",
    ),
    (
        "r9_arc_core_4way",
        "zed/bootstrap_full/rt/codec_archive.zed",
        "arc_self_check()",
    ),
    (
        "r9_arc_cd_4way",
        "zed/bootstrap_full/rt/codec_archive/crc_deflate.zed",
        "arc_cd_self_check()",
    ),
    (
        "r9_arc_de_4way",
        "zed/bootstrap_full/rt/codec_archive/deflate_enc.zed",
        "arc_cd_enc_self_check()",
    ),
    (
        "r9_arc_bz_4way",
        "zed/bootstrap_full/rt/codec_archive/bzip2.zed",
        "arc_bz_self_check()",
    ),
    (
        "r9_arc_bze_4way",
        "zed/bootstrap_full/rt/codec_archive/bzip2_enc.zed",
        "arc_bze_self_check()",
    ),
    (
        "r9_arc_lz_4way",
        "zed/bootstrap_full/rt/codec_archive/lzma2.zed",
        "arc_lz_self_check()",
    ),
    (
        "r9_arc_xz_4way",
        "zed/bootstrap_full/rt/codec_archive/xz.zed",
        "arc_xz_self_check()",
    ),
    (
        "r9_arc_tar_4way",
        "zed/bootstrap_full/rt/codec_archive/tar.zed",
        "arc_tar_self_check()",
    ),
    (
        "r9_arc_zip_4way",
        "zed/bootstrap_full/rt/codec_archive/zip.zed",
        "arc_zip_self_check()",
    ),
    (
        "r9_arc_rar_4way",
        "zed/bootstrap_full/rt/codec_archive/rar.zed",
        "arc_rar_self_check()",
    ),
    (
        "r9_vfsc_4way",
        "zed/bootstrap_full/rt/vfs/cache_budget.zed",
        "vfsc_self_check()",
    ),
    (
        "r9_vfs_slice_4way",
        "zed/bootstrap_full/rt/vfs/slice.zed",
        "vfs_slice_self_check()",
    ),
];

pub const COMPOSED_4WAY_1MB_CASES: &[(&str, &[&str], &str)] = &[
    (
        "r9_gzip_dec_composed_4way",
        &[
            "zed/bootstrap_full/rt/codec_archive/crc_deflate.zed",
            "zed/bootstrap_full/rt/codec_archive/gzip_dec.zed",
        ],
        "arc_gzip_dec_self_check()",
    ),
    (
        "r9_vfs_composed_4way",
        &[
            "zed/bootstrap_full/rt/vfs/cache_budget.zed",
            "zed/bootstrap_full/rt/vfs/slice.zed",
            "zed/bootstrap_full/rt/vfs/tar_view.zed",
            "zed/bootstrap_full/rt/vfs.zed",
        ],
        "vfs_self_check()",
    ),
    (
        "r9_vfs_gz_composed_4way",
        &[
            "zed/bootstrap_full/rt/codec_archive/crc_deflate.zed",
            "zed/bootstrap_full/rt/codec_archive/gzip_dec.zed",
            "zed/bootstrap_full/rt/vfs/cache_budget.zed",
            "zed/bootstrap_full/rt/vfs/slice.zed",
            "zed/bootstrap_full/rt/vfs/tar_view.zed",
            "zed/bootstrap_full/rt/vfs/gzip_mount.zed",
        ],
        "vfs_gzip_mount_self_check()",
    ),
    (
        "r9_zip_deflate_composed_4way",
        &[
            "zed/bootstrap_full/rt/codec_archive/crc_deflate.zed",
            "zed/bootstrap_full/rt/codec_archive/zip.zed",
            "zed/bootstrap_full/rt/codec_archive/zip_deflate.zed",
        ],
        "arc_zip_deflate_self_check()",
    ),
    (
        "r9_zip_enc_deflate_composed_4way",
        &[
            "zed/bootstrap_full/rt/codec_archive/deflate_enc.zed",
            "zed/bootstrap_full/rt/codec_archive/zip.zed",
            "zed/bootstrap_full/rt/codec_archive/zip_enc_deflate.zed",
        ],
        "arc_zip_enc_deflate_self_check()",
    ),
];

pub const UNIFIED_WORKFLOW_DRIVER: &str = r#"
main() -> int = {
    local row = tsv_encode_row([107, 49, 118, 9, 50], [0, 2], [2, 3], tsv_mode_iana_escaped(), tsv_nl_lf(), 4096, 16);
    local gz = arc_cd_gzip_encode(row.bytes);
    local ungz = arc_cd_gzip_decode(gz, 4096, 100);
    local inner_tar = arc_tar_encode([[100, 97, 116, 97, 46, 116, 115, 118]], [0], [ungz.out]);
    local outer_zip = arc_zip_encode_stored([[112, 107, 103, 46, 116, 97, 114]], [0], [inner_tar[1]]);
    local root = vfs_slice_from_bytes(outer_zip[1], 7);
    local chain = [112, 107, 103, 46, 116, 97, 114, 33, 47, 100, 97, 116, 97, 46, 116, 115, 118];
    local m = vfs_resolve_nested_stored(root, chain, 8, 64);
    local rd = vfs_slice_read_exact(m.slice, 0, m.slice.len);
    local dec = tsv_decode(rd[1], tsv_mode_iana_escaped(), 0, 4096, 16);
    if row.err == 0 && ungz.err == 0 && inner_tar[0] == 0 && outer_zip[0] == 0
        && m.err == 0 && m.zero_copy_hops == 2 && rd[0] == 0
        && dec.err == 0 && dec.row_offsets.len == 1 && dec.field_lens.len == 2
        && arc_wrap_self_check() == 42 && arc_zip_deflate_self_check() == 42
        && vfs_gzip_mount_self_check() == 42
    { 42 } else { 0 }
};
"#;

pub const TSV_TEST_DRIVER: &str = r#"
test_tsv_enc(fields: Vec(Vec(int)), mode: int, crlf: bool) -> (int, Vec(int)) = {
    local empty: Vec(int) = [];
    local pk = loop i {
        while i < fields.len;
        initial fb = empty; initial offs = empty; initial lens = empty;
        local f = fields[i] else #outOfBounds -> empty;
        local off = fb.len;
        fb' = loop k { while k < f.len; initial t = fb; t' = t.push(f[k] else #outOfBounds -> 0); }.t;
        offs' = offs.push(off);
        lens' = lens.push(f.len);
    };
    local nl = if crlf { tsv_nl_crlf() } else { tsv_nl_lf() };
    local r = tsv_encode_row(pk.fb, pk.offs, pk.lens, mode, nl, 16777216, 65536);
    (r.err, r.bytes)
};
test_tsv_dec_meta(src: Vec(int), mode: int, has_hdr: bool, max_cols: int) -> Vec(int) = {
    local r = if has_hdr {
        tsv_decode_with_headers(src, [105, 100, 110, 97, 109, 101], [0, 2], [2, 4], mode, 0, 16777216, max_cols)
    } else {
        tsv_decode(src, mode, 0, 16777216, max_cols)
    };
    [r.err, r.err_offset, r.err_line, r.err_col, r.row_offsets.len, r.field_lens.len]
};
test_tsv_dec_flat_fields(src: Vec(int), mode: int, has_hdr: bool, max_cols: int) -> Vec(int) = {
    local r = if has_hdr {
        tsv_decode_with_headers(src, [105, 100, 110, 97, 109, 101], [0, 2], [2, 4], mode, 0, 16777216, max_cols)
    } else {
        tsv_decode(src, mode, 0, 16777216, max_cols)
    };
    loop i {
        while i < r.field_lens.len;
        initial o: Vec(int) = [];
        local off = r.field_offsets[i] else #outOfBounds -> 0;
        local ln = r.field_lens[i] else #outOfBounds -> 0;
        local o1 = if i > 0 { o.push(31) } else { o };
        o' = loop k { while k < ln; initial t = o1; t' = t.push(r.data[off + k] else #outOfBounds -> 0); }.t;
    }.o
};
main() -> int = 0;
"#;

pub const ARCHIVE_TEST_DRIVER: &str = r#"
test_append(a: Vec(int), b: Vec(int)) -> Vec(int) =
    loop k { while k < b.len; initial o = a; o' = o.push(b[k] else #outOfBounds -> 0); }.o;
test_xz_decode_full(data: Vec(int), max_out: int, max_ratio: int) -> (int, Vec(int)) = {
    local r = arc_xz_decode(data, max_out, max_ratio); (r.err, r.out)
};
test_zip_decode_full(data: Vec(int), max_out: int, max_entries: int, max_ratio: int) -> (int, int, Vec(int)) = {
    local empty: Vec(int) = [];
    local r = arc_zip_decode(data, max_out, max_entries, max_ratio);
    local empty_e = ArcZipEntry(path: empty, kind: 0, data: empty);
    local flat = loop i {
        while i < r.entries.len; initial o = empty;
        local e = r.entries[i] else #outOfBounds -> empty_e;
        o' = test_append(o, e.data);
    }.o;
    (r.err, r.entries.len, flat)
};
test_zip_encode_deflate(paths: Vec(Vec(int)), kinds: Vec(int), raws: Vec(Vec(int))) -> (int, Vec(int)) =
    arc_zip_encode_deflate(paths, kinds, raws);
test_tar_decode_auto(data: Vec(int), max_out: int, max_entries: int, max_ratio: int) -> (int, int, Vec(int)) = {
    local empty: Vec(int) = [];
    local tr = arc_tar_decode_auto(data, max_out, max_entries, max_ratio);
    local empty_e = ArcTarEntry(path: empty, kind: 0, data_start: 0, data_len: 0, data: empty);
    local flat = loop i {
        while i < tr.entries.len; initial o = empty;
        local e = tr.entries[i] else #outOfBounds -> empty_e;
        o' = test_append(o, e.data);
    }.o;
    (tr.err, tr.entries.len, flat)
};
test_rar_decode_flat(data: Vec(int), max_out: int, max_entries: int, max_ratio: int) -> (int, int, Vec(int)) = {
    local empty: Vec(int) = [];
    local r = arc_rar_decode(data, max_out, max_entries, max_ratio);
    local empty_e = ArcRarEntry(path: empty, kind: 0, data: empty);
    local flat = loop i {
        while i < r.entries.len; initial o = empty;
        local e = r.entries[i] else #outOfBounds -> empty_e;
        o' = test_append(o, e.data);
    }.o;
    (r.err, r.entries.len, flat)
};
test_fnv_pair(data: Vec(int)) -> (int, int) = { local h = arc_fnv1a_64(data); (h.lo, h.hi) };
test_crc64_pair(data: Vec(int)) -> (int, int) = { local c = arc_cd_crc64_xz(data); (c.lo, c.hi) };
test_gzip_dec_pair(data: Vec(int), max_out: int, max_ratio: int) -> (int, Vec(int)) = {
    local g = arc_cd_gzip_decode(data, max_out, max_ratio); (g.err, g.out)
};
test_bz_dec_pair(data: Vec(int), max_out: int, max_ratio: int) -> (int, Vec(int)) = {
    local b = arc_bz_decode(data, max_out, max_ratio); (b.err, b.out)
};
test_arc_index_verify(paths: Vec(Vec(int)), q_hit: Vec(int), q_miss: Vec(int)) -> Vec(int) = {
    local idx = arc_index_build(paths);
    local bad = idx with { mask = 6 };
    [arc_index_lookup_o1(idx, q_hit), arc_index_lookup_o1(idx, q_miss), arc_index_lookup_o1(bad, q_hit)]
};
main() -> int = 0;
"#;

pub const VFS_TEST_DRIVER: &str = r#"
test_vfs_resolve_bytes(blob: Vec(int), spec: Vec(int), max_depth: int) -> (int, int, Vec(int)) = {
    local empty: Vec(int) = [];
    local root = vfs_slice_from_bytes(blob, 11);
    local res = vfs_resolve_nested_stored(root, spec, max_depth, 64);
    if res.err != 0 { (res.err, res.zero_copy_hops, empty) }
    else {
        local rd = vfs_slice_read_exact(res.slice, 0, res.slice.len);
        (rd[0], res.zero_copy_hops, rd[1])
    }
};
test_vfs_tar_gz_open(targz: Vec(int), target: Vec(int)) -> (int, Vec(int)) = {
    local empty: Vec(int) = [];
    local op = vfs_open_tar_gz_entry(vfs_slice_from_bytes(targz, 29), target, 262144, 64, 100);
    if op[0] != 0 { (op[0], empty) } else { vfs_slice_read_exact(op[1], 0, op[1].len) }
};
test_vfs_tar_open(blob: Vec(int), target: Vec(int)) -> (int, Vec(int)) = {
    local empty: Vec(int) = [];
    local op = vfs_tar_open_entry(vfs_slice_from_bytes(blob, 31), target, 64);
    if op[0] != 0 { (op[0], empty) } else { vfs_slice_read_exact(op[1], 0, op[1].len) }
};
test_vfs_zip_open(blob: Vec(int), target: Vec(int)) -> (int, Vec(int)) = {
    local empty: Vec(int) = [];
    local op = vfs_zip_open_stored_entry(vfs_slice_from_bytes(blob, 33), target, 64);
    if op[0] != 0 { (op[0], empty) } else { vfs_slice_read_exact(op[1], 0, op[1].len) }
};
test_vfs_detect_fmt(blob: Vec(int)) -> int = vfs_detect_slice_format(vfs_slice_from_bytes(blob, 37));
test_vfs_subslice_ovf(blob: Vec(int), rel_off: int, sub_len: int) -> int =
    vfs_slice_subslice(vfs_slice_from_bytes(blob, 39), rel_off, sub_len)[0];
test_vfs_policy(mem_thr: int, max_spill: int, has_cap: bool, is_stored: bool, sz: int, hint: int, reads: int) -> Vec(int) = {
    local pol = VfsCachePolicy(
        mem_cache_threshold: mem_thr,
        max_mem_cache_bytes: 16777216,
        max_spill_bytes: max_spill,
        has_temp_dir_cap: has_cap,
    );
    local r = vfsc_decide_materialization(pol, is_stored, sz, hint, reads);
    [r[0], r[1]]
};
test_vfs_lru_parity() -> Vec(int) = {
    local c0 = vfsc_lru_new(100);
    local c1 = vfsc_lru_insert(c0, 1, 50)[0];
    local c2 = vfsc_lru_insert(c1, 2, 50)[0];
    local r3 = vfsc_lru_insert(c2, 3, 50);
    [r3[1], vfsc_lru_peek_min_key(r3[0]), r3[0].used_bytes, r3[0].evictions]
};
test_vfs_lru_touch_evict() -> Vec(int) = {
    local c0 = vfsc_lru_new(100);
    local c1 = vfsc_lru_insert(c0, 1, 50)[0];
    local c2 = vfsc_lru_insert(c1, 2, 50)[0];
    local g1 = vfsc_lru_get(c2, 1);
    local r3 = vfsc_lru_insert(g1[0], 3, 50);
    local g2 = vfsc_lru_get(r3[0], 2);
    local g1b = vfsc_lru_get(g2[0], 1);
    [
        r3[1], vfsc_lru_peek_min_key(r3[0]), g1b[0].used_bytes,
        g1b[0].hits, g1b[0].misses, if g2[1] { 1 } else { 0 }, if g1b[1] { 1 } else { 0 },
    ]
};
test_vfs_lru_dup_key() -> Vec(int) = {
    local c0 = vfsc_lru_new(100);
    local c1 = vfsc_lru_insert(c0, 1, 40)[0];
    local c2 = vfsc_lru_insert(c1, 2, 40)[0];
    local r_upd = vfsc_lru_insert(c2, 1, 60);
    local r_ev = vfsc_lru_insert(r_upd[0], 1, 70);
    [r_upd[1], r_upd[0].size, r_upd[0].used_bytes, r_ev[1], r_ev[0].size, r_ev[0].used_bytes]
};
test_vfs_lru_over_4096() -> Vec(int) = {
    local c0 = vfsc_lru_build_sized(5000, 64);
    local g1 = vfsc_lru_get(c0, 1);
    local r = vfsc_lru_insert(g1[0], 99999, 64);
    local g2 = vfsc_lru_get(r[0], 2);
    [r[0].size, r[0].used_bytes, r[1], vfsc_lru_peek_min_key(r[0]), if g2[1] { 1 } else { 0 }, g2[0].hits, g2[0].misses]
};
test_vfs_perceus_teardown() -> Vec(int) = {
    local tr0 = vfsc_tracker_new();
    local fd_op = vfsc_open_fd(tr0, 4, 128, 1);
    local sp_op = vfsc_open_spill(fd_op[1], true, 4, 4096, 1024, 2);
    local cl_sp = vfsc_clone_handle(sp_op[1], sp_op[2]);
    local sp_after_err = vfsc_on_error(cl_sp.h, vfsc_err_oob());
    local r_sp1 = vfsc_release_handle(cl_sp.tr, sp_after_err);
    local open_mid = r_sp1[0].open_fds;
    local spill_mid = r_sp1[0].live_spill_files;
    local r_sp2 = vfsc_release_handle(r_sp1[0], sp_op[2]);
    local dup_cl = vfsc_close_once(r_sp2[0], r_sp2[1]);
    local r_fd = vfsc_release_handle(dup_cl[1], fd_op[2]);
    [
        open_mid, spill_mid, r_fd[0].open_fds, r_fd[0].live_spill_files,
        r_fd[0].live_spill_bytes, r_fd[0].total_fds_opened, r_fd[0].total_fds_closed,
        if dup_cl[0] { 1 } else { 0 },
    ]
};
main() -> int = 0;
"#;
