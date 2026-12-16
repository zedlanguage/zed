//! Direct unit coverage for closure trampolines and happy/edge branches across
//! `rt_coll`, `rt_join_seq`, `rt_join_seq_ops`, `rt_join_scan`, `rt_join_scan_par`,
//! `rt_join_ops`, and `rt_join_nway`.

use zed_rt::Word;

use crate::rt_join_nway::{zed_jit_join_nway_owned, zed_jit_seq_filter_owned};
use crate::rt_join_ops::{zed_jit_join_diff_owned, zed_jit_join3_owned};
use crate::rt_join_scan::zed_jit_prefix_scan_owned;
use crate::rt_join_seq::{
    extract_seq_words, extract_sorted_kv, invoke_closure_borrowed, zed_jit_seq_concat_owned,
    zed_jit_seq_make_owned, zed_jit_seq_ordered_values_owned, zed_jit_seq_range_summary_owned,
    zed_jit_seq_slice_owned,
};
use crate::rt_join_seq_ops::{
    zed_jit_seq_chunk_by_owned, zed_jit_seq_slice_by_key_owned, zed_jit_seq_sort_owned,
};
use crate::rt_join_tests::{
    make_ctx_and_atoms, tramp_boom, tramp_boom_after_zero, tramp_boom_on_three, tramp_first_arg,
    tramp_true,
};

#[expect(
    unsafe_code,
    reason = "unit testing C-ABI rt_join closure and happy/edge paths"
)]
#[test]
fn rt_join_edge_closures_and_happy_paths() -> Result<(), Box<dyn std::error::Error>> {
    let (mut ctx, at) = make_ctx_and_atoms();
    let boom = Word::atom(999);

    // SAFETY: Direct unit tests on C-ABI shims with valid `ctx`/`at` and live Words.
    unsafe {
        // Additional edge & OOM closure/helper coverage across rt_coll, rt_join_seq, rt_join_seq_ops,
        // rt_join_scan, rt_join_scan_par, rt_join_ops, and rt_join_nway.
        let s_desc = ctx
            .heap
            .alloc_pam_seq(&[Word::int(10), Word::int(5), Word::int(1)])?;
        let s_asc = ctx
            .heap
            .alloc_pam_seq(&[Word::int(1), Word::int(5), Word::int(10)])?;
        let s_max2 = ctx
            .heap
            .alloc_pam_seq(&[Word::int(i64::MAX), Word::int(i64::MAX)])?;
        let b_ft = ctx
            .heap
            .alloc_pam_seq(&[Word::bool(false), Word::bool(true)])?;
        let r_ovf1 = ctx.heap.alloc_range(0, i64::MAX, 1, true)?;
        let r_ovf2 = ctx.heap.alloc_range(-10, i64::MAX, 1, false)?;
        let r_open_kv = ctx.heap.alloc_range_open(0, 1)?;
        let arr2 = ctx.heap.alloc_array(&[Word::int(7), Word::int(8)])?;
        let bytes2 = ctx.heap.alloc_bytes(&[10, 20, 30])?;
        let m_a = ctx.heap.alloc_pmap(&[(Word::int(1), Word::int(10))])?;
        let m_b = ctx
            .heap
            .alloc_pmap(&[(Word::int(1), Word::int(20)), (Word::int(2), Word::int(30))])?;
        let m_c = ctx.heap.alloc_pmap(&[(Word::int(2), Word::int(20))])?;
        let ps1 = ctx.heap.alloc_pset(&[Word::int(1), Word::int(2)])?;
        let ps2 = ctx.heap.alloc_pset(&[Word::int(2), Word::int(3)])?;
        let f_s = ctx
            .heap
            .alloc_pam_seq(&[Word::f64(1.0), Word::f64(2.0), Word::f64(3.0)])?;
        let clo_null = ctx.heap.alloc_closure(0, 1, &[])?;
        let clo_boom1 = ctx
            .heap
            .alloc_closure(tramp_boom as *const () as usize, 1, &[])?;
        let clo_boom2 = ctx
            .heap
            .alloc_closure(tramp_boom as *const () as usize, 2, &[])?;
        let clo_boom_az =
            ctx.heap
                .alloc_closure(tramp_boom_after_zero as *const () as usize, 2, &[])?;
        let clo_boom_3 =
            ctx.heap
                .alloc_closure(tramp_boom_on_three as *const () as usize, 2, &[])?;
        let clo_first2 = ctx
            .heap
            .alloc_closure(tramp_first_arg as *const () as usize, 2, &[])?;
        let clo_true2 = ctx
            .heap
            .alloc_closure(tramp_true as *const () as usize, 2, &[])?;

        // rt_coll PamSeq helpers & rt_join_seq overflow/open ranges.
        assert_eq!(crate::rt_coll::seq_len_checked(&ctx, s_desc), Some(3));
        assert_eq!(crate::rt_coll::seq_items_vec(&ctx, s_desc).len(), 3);
        assert!(crate::rt_coll::seq_items_vec(&ctx, Word::int(0)).is_empty());
        assert!(extract_seq_words(&ctx, r_ovf1).is_none());
        assert!(extract_seq_words(&ctx, r_ovf2).is_none());
        assert!(extract_sorted_kv(&ctx, r_open_kv).is_none());

        // rt_join_seq: null fn_ptr closure, extract_seq_words on BytesSlice, concat tmp cleanup, bytes slice, unsupported slice tag.
        assert_eq!(
            invoke_closure_borrowed(&mut ctx, &at, clo_null, &[]),
            Word::atom(at.type_mismatch)
        );
        assert!(extract_seq_words(&ctx, bytes2).is_some());
        assert!(extract_seq_words(&ctx, clo_null).is_none());
        let cat_ok = zed_jit_seq_concat_owned(
            &raw mut ctx,
            &raw const at,
            arr2.tag(),
            arr2.payload_bits(),
            s_desc.tag(),
            s_desc.payload_bits(),
        );
        ctx.heap.dec_rc(cat_ok)?;
        let bsl_ok = zed_jit_seq_slice_owned(
            &raw mut ctx,
            &raw const at,
            bytes2.tag(),
            bytes2.payload_bits(),
            Word::int(0).tag(),
            Word::int(0).payload_bits(),
            Word::int(2).tag(),
            Word::int(2).payload_bits(),
        );
        ctx.heap.dec_rc(bsl_ok)?;
        assert_eq!(
            zed_jit_seq_slice_owned(
                &raw mut ctx,
                &raw const at,
                clo_null.tag(),
                clo_null.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );

        // rt_join_seq_ops: sort/chunkBy/sliceByKey closure returning atom, 2-arg key fn, desc/asc bounds, PMap+kf.
        assert_eq!(
            zed_jit_seq_sort_owned(
                &raw mut ctx,
                &raw const at,
                [s_desc, Word::int(4), clo_boom1].as_ptr(),
                3
            ),
            boom
        );
        let s_by2 = zed_jit_seq_sort_owned(
            &raw mut ctx,
            &raw const at,
            [s_desc, Word::int(1 | 4), clo_first2].as_ptr(),
            3,
        );
        ctx.heap.dec_rc(s_by2)?;
        assert_eq!(
            zed_jit_seq_chunk_by_owned(
                &raw mut ctx,
                &raw const at,
                s_desc.tag(),
                s_desc.payload_bits(),
                clo_boom1.tag(),
                clo_boom1.payload_bits()
            ),
            boom
        );
        assert_eq!(
            zed_jit_seq_slice_by_key_owned(
                &raw mut ctx,
                &raw const at,
                [s_desc, Word::int(2), Word::int(0), Word::int(10), clo_boom1].as_ptr(),
                5
            ),
            boom
        );
        assert_eq!(
            zed_jit_seq_slice_by_key_owned(
                &raw mut ctx,
                &raw const at,
                [s_desc, Word::int(4), Word::unit()].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        let sbk_map_kf = zed_jit_seq_slice_by_key_owned(
            &raw mut ctx,
            &raw const at,
            [m_a, Word::int(2), Word::int(0), Word::int(10), clo_first2].as_ptr(),
            5,
        );
        ctx.heap.dec_rc(sbk_map_kf)?;
        assert_eq!(
            zed_jit_seq_slice_by_key_owned(
                &raw mut ctx,
                &raw const at,
                [bytes2, Word::int(0), Word::int(0), Word::int(10)].as_ptr(),
                4
            ),
            Word::atom(at.type_mismatch)
        );
        let sbk_asc_mid = zed_jit_seq_slice_by_key_owned(
            &raw mut ctx,
            &raw const at,
            [s_asc, Word::int(0), Word::int(2), Word::int(8)].as_ptr(),
            4,
        );
        ctx.heap.dec_rc(sbk_asc_mid)?;
        let sbk_desc_lo = zed_jit_seq_slice_by_key_owned(
            &raw mut ctx,
            &raw const at,
            [s_desc, Word::int(1), Word::int(2), Word::int(8)].as_ptr(),
            4,
        );
        ctx.heap.dec_rc(sbk_desc_lo)?;
        let r_open2 = ctx.heap.alloc_range_open(0, 1)?;
        let sbk_open_kf = zed_jit_seq_slice_by_key_owned(
            &raw mut ctx,
            &raw const at,
            [s_desc, Word::int(2 | 4), r_open2, clo_first2].as_ptr(),
            4,
        );
        ctx.heap.dec_rc(sbk_open_kf)?;
        let sbk_no_kf = zed_jit_seq_slice_by_key_owned(
            &raw mut ctx,
            &raw const at,
            [arr2, Word::int(0), Word::int(7), Word::int(9)].as_ptr(),
            4,
        );
        ctx.heap.dec_rc(sbk_no_kf)?;

        // rt_join_scan: descending min/max, canonical-tree push_tree_block & finish_tree_prefix boom closures,
        // BOOL_OR [false, true], linear lhs atom, and Blelloch overflow / missing-init / bad-init fallbacks.
        for op in [3i64, 4] {
            let r = zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [s_desc, Word::int(op << 5), Word::unit()].as_ptr(),
                3,
            );
            ctx.heap.dec_rc(r)?;
        }
        let r_or_ft = zed_jit_prefix_scan_owned(
            &raw mut ctx,
            &raw const at,
            [b_ft, Word::int(9 << 5), Word::unit()].as_ptr(),
            3,
        );
        ctx.heap.dec_rc(r_or_ft)?;
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [f_s, Word::int(1 << 2), clo_boom2].as_ptr(),
                3
            ),
            boom
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [f_s, Word::int(1 << 2), clo_boom_3].as_ptr(),
                3
            ),
            boom
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [f_s, Word::int((1 << 2) | 16), clo_boom2, Word::f64(0.0)].as_ptr(),
                4
            ),
            boom
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [f_s, Word::int(1 | (1 << 2) | 16), clo_boom2, Word::f64(0.0)].as_ptr(),
                4
            ),
            boom
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [
                    f_s,
                    Word::int(1 | (1 << 2) | 16),
                    clo_boom_az,
                    Word::f64(0.0)
                ]
                .as_ptr(),
                4
            ),
            boom
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [s_desc, Word::int(1 | 16), clo_boom2, Word::int(0)].as_ptr(),
                4
            ),
            boom
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [s_desc, Word::int(16 | (1 << 5)), Word::unit(), boom].as_ptr(),
                4
            ),
            boom
        );
        let r_atom_acc = zed_jit_prefix_scan_owned(
            &raw mut ctx,
            &raw const at,
            [s_desc, Word::int(16 | 1024 | (1 << 5)), Word::unit(), boom].as_ptr(),
            4,
        );
        ctx.heap.dec_rc(r_atom_acc)?;
        let r_tree_atom = zed_jit_prefix_scan_owned(
            &raw mut ctx,
            &raw const at,
            [f_s, Word::int(1 | (1 << 2) | 16 | 1024), clo_first2, boom].as_ptr(),
            4,
        );
        assert_eq!(
            ctx.heap.pam_seq_to_vec(r_tree_atom)?,
            vec![boom, boom, boom]
        );
        ctx.heap.dec_rc(r_tree_atom)?;
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [f_s, Word::int(1 | (1 << 2) | 16), clo_first2, boom].as_ptr(),
                4,
            ),
            boom
        );
        // Blelloch bad init type, missing init (has_init=1, 3 args), and exclusive/parallel overflow fallbacks.
        for (s_in, op, bad_init) in [
            (s_desc, 1i64, Word::bool(true)),
            (b_ft, 8i64, Word::int(0)),
            (f_s, 13i64, Word::bool(true)),
        ] {
            let r = zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [
                    s_in,
                    Word::int((2 << 2) | 16 | (op << 5)),
                    Word::unit(),
                    bad_init,
                ]
                .as_ptr(),
                4,
            );
            if r.is_heap_ptr() {
                ctx.heap.dec_rc(r)?;
            }
            let r_miss = zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [s_in, Word::int((2 << 2) | 16 | (op << 5)), Word::unit()].as_ptr(),
                3,
            );
            if r_miss.is_heap_ptr() {
                ctx.heap.dec_rc(r_miss)?;
            }
        }
        for r_ovf in [
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [s_max2, Word::int((2 << 2) | (1 << 5)), Word::unit()].as_ptr(),
                3,
            ),
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [
                    s_desc,
                    Word::int(1 | (2 << 2) | 16 | (1 << 5)),
                    Word::unit(),
                    Word::int(i64::MAX),
                ]
                .as_ptr(),
                4,
            ),
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [s_desc, Word::int(1 | (2 << 2) | (1 << 5)), Word::unit()].as_ptr(),
                3,
            ),
        ] {
            if r_ovf.is_heap_ptr() {
                ctx.heap.dec_rc(r_ovf)?;
            }
        }

        // rt_join_ops & rt_join_nway: Join3 handler-flag/boom, PSet/Bytes diff, ZipN unequal/disjoint, interval/range arity & filter.
        let j3_noh = zed_jit_join3_owned(
            &raw mut ctx,
            &raw const at,
            [m_a, m_b, Word::int(1 | (1 << 2) | (1 << 4) | 1024)].as_ptr(),
            3,
        );
        ctx.heap.dec_rc(j3_noh)?;
        assert_eq!(
            zed_jit_join3_owned(
                &raw mut ctx,
                &raw const at,
                [
                    m_a,
                    m_b,
                    Word::int(1 | (1 << 2) | (1 << 4) | 1024),
                    clo_boom1,
                    clo_boom2,
                    clo_boom1
                ]
                .as_ptr(),
                6
            ),
            boom
        );
        assert_eq!(
            zed_jit_join_diff_owned(
                &raw mut ctx,
                &raw const at,
                bytes2.tag(),
                bytes2.payload_bits(),
                m_a.tag(),
                m_a.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(1), m_a, m_b].as_ptr(),
                3
            ),
            Word::atom(at.assert_empty)
        );
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(1), m_a, m_c].as_ptr(),
                3
            ),
            Word::atom(at.assert_empty)
        );
        let d_ps = zed_jit_join_diff_owned(
            &raw mut ctx,
            &raw const at,
            ps1.tag(),
            ps1.payload_bits(),
            ps2.tag(),
            ps2.payload_bits(),
            Word::int(0).tag(),
            Word::int(0).payload_bits(),
        );
        ctx.heap.dec_rc(d_ps)?;
        let pair_tup = ctx.heap.alloc_tuple(&[Word::int(1), Word::int(2)])?;
        let tri_tup = ctx
            .heap
            .alloc_tuple(&[Word::int(1), Word::int(2), Word::int(3)])?;
        let seq_pairs = ctx.heap.alloc_pam_seq(&[pair_tup])?;
        let seq_tris = ctx.heap.alloc_pam_seq(&[tri_tup])?;
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(2), seq_tris, seq_tris, seq_tris].as_ptr(),
                4
            ),
            Word::atom(at.arity_mismatch)
        );
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(2), seq_pairs, seq_pairs].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(4), seq_pairs, seq_pairs, seq_pairs].as_ptr(),
                4
            ),
            Word::atom(at.arity_mismatch)
        );
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(4), seq_tris, seq_tris].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        let flt_ps2 = zed_jit_seq_filter_owned(
            &raw mut ctx,
            &raw const at,
            ps1.tag(),
            ps1.payload_bits(),
            clo_true2.tag(),
            clo_true2.payload_bits(),
        );
        ctx.heap.dec_rc(flt_ps2)?;
        let clo_true1 = ctx
            .heap
            .alloc_closure(tramp_true as *const () as usize, 1, &[])?;
        let clo_first1 = ctx
            .heap
            .alloc_closure(tramp_first_arg as *const () as usize, 1, &[])?;
        let s_runs = ctx.heap.alloc_pam_seq(&[
            Word::int(1),
            Word::int(1),
            Word::int(2),
            Word::int(2),
            Word::int(3),
        ])?;
        for ok_res in [
            zed_jit_seq_make_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(1), Word::int(2)].as_ptr(),
                2,
            ),
            zed_jit_seq_range_summary_owned(
                &raw mut ctx,
                &raw const at,
                s_asc.tag(),
                s_asc.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
                Word::int(3).tag(),
                Word::int(3).payload_bits(),
            ),
            zed_jit_seq_range_summary_owned(
                &raw mut ctx,
                &raw const at,
                f_s.tag(),
                f_s.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
                Word::int(3).tag(),
                Word::int(3).payload_bits(),
            ),
            zed_jit_seq_ordered_values_owned(
                &raw mut ctx,
                &raw const at,
                arr2.tag(),
                arr2.payload_bits(),
            ),
            zed_jit_seq_sort_owned(
                &raw mut ctx,
                &raw const at,
                [s_desc, Word::int(8)].as_ptr(),
                2,
            ),
            zed_jit_seq_sort_owned(
                &raw mut ctx,
                &raw const at,
                [s_desc, Word::int(2)].as_ptr(),
                2,
            ),
            zed_jit_seq_sort_owned(
                &raw mut ctx,
                &raw const at,
                [bytes2, Word::int(2)].as_ptr(),
                2,
            ),
            zed_jit_seq_sort_owned(
                &raw mut ctx,
                &raw const at,
                [s_desc, Word::int(0)].as_ptr(),
                2,
            ),
            zed_jit_seq_sort_owned(
                &raw mut ctx,
                &raw const at,
                [s_asc, Word::int(1)].as_ptr(),
                2,
            ),
            zed_jit_seq_chunk_by_owned(
                &raw mut ctx,
                &raw const at,
                s_runs.tag(),
                s_runs.payload_bits(),
                clo_first1.tag(),
                clo_first1.payload_bits(),
            ),
            zed_jit_seq_slice_by_key_owned(
                &raw mut ctx,
                &raw const at,
                [m_a, Word::int(0), Word::int(0), Word::int(5)].as_ptr(),
                4,
            ),
            zed_jit_seq_slice_by_key_owned(
                &raw mut ctx,
                &raw const at,
                [ps1, Word::int(8), Word::int(1), Word::int(2)].as_ptr(),
                4,
            ),
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(1), m_a, m_a].as_ptr(),
                3,
            ),
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(3), seq_tris, seq_tris].as_ptr(),
                3,
            ),
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(5), seq_pairs, seq_pairs].as_ptr(),
                3,
            ),
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(6), seq_pairs, seq_pairs].as_ptr(),
                3,
            ),
            zed_jit_seq_filter_owned(
                &raw mut ctx,
                &raw const at,
                ps1.tag(),
                ps1.payload_bits(),
                clo_true1.tag(),
                clo_true1.payload_bits(),
            ),
            zed_jit_seq_filter_owned(
                &raw mut ctx,
                &raw const at,
                m_a.tag(),
                m_a.payload_bits(),
                clo_true1.tag(),
                clo_true1.payload_bits(),
            ),
            zed_jit_seq_filter_owned(
                &raw mut ctx,
                &raw const at,
                m_a.tag(),
                m_a.payload_bits(),
                clo_true2.tag(),
                clo_true2.payload_bits(),
            ),
        ] {
            if ok_res.is_heap_ptr() {
                ctx.heap.dec_rc(ok_res)?;
            }
        }
        for w in [clo_true1, clo_first1, s_runs] {
            ctx.heap.dec_rc(w)?;
        }
        // Predicate failure atoms are retained per key (`Map(K, V | F_p)`).
        let flt_pset_boom = zed_jit_seq_filter_owned(
            &raw mut ctx,
            &raw const at,
            ps1.tag(),
            ps1.payload_bits(),
            clo_boom1.tag(),
            clo_boom1.payload_bits(),
        );
        assert_eq!(
            ctx.heap.pmap_entries(flt_pset_boom)?,
            vec![(Word::int(1), boom), (Word::int(2), boom)]
        );
        ctx.heap.dec_rc(flt_pset_boom)?;

        let flt_seq_boom = zed_jit_seq_filter_owned(
            &raw mut ctx,
            &raw const at,
            s_desc.tag(),
            s_desc.payload_bits(),
            clo_boom1.tag(),
            clo_boom1.payload_bits(),
        );
        assert_eq!(
            ctx.heap.pmap_entries(flt_seq_boom)?,
            vec![
                (Word::int(0), boom),
                (Word::int(1), boom),
                (Word::int(2), boom),
            ]
        );
        ctx.heap.dec_rc(flt_seq_boom)?;

        for w in [
            s_desc,
            s_asc,
            s_max2,
            b_ft,
            r_ovf1,
            r_ovf2,
            r_open_kv,
            arr2,
            bytes2,
            m_a,
            m_b,
            m_c,
            ps1,
            ps2,
            f_s,
            clo_null,
            clo_boom1,
            clo_boom2,
            clo_boom_az,
            clo_boom_3,
            clo_first2,
            clo_true2,
            r_open2,
            pair_tup,
            tri_tup,
            seq_pairs,
            seq_tris,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}
