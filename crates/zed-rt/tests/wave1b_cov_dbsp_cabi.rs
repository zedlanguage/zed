//! Coverage integration tests for `abi_dbsp.rs` (`zed_rt_dbsp_apply`) and
//! `abi_dbsp_ops.rs` (`DbspRegistry`, linear `eval_zset_filter`/`eval_zset_map`,
//! `decode_late_policy`, `read_dbsp_word`, `write_dbsp_word`).

use zed_rt::abi_dbsp::zed_rt_dbsp_apply;
use zed_rt::abi_dbsp_ops::{
    DbspRegistry, DbspSlot, FILTER_VAL_MOD_ZERO, MAP_ADD_KEY, MAP_ADD_VAL, MAP_KEY_MOD,
    MAP_MUL_KEY, MAP_MUL_VAL, decode_late_policy, eval_zset_filter, eval_zset_map,
};
use zed_rt::abi_dbsp_state::WaveScopeState;
use zed_rt::abi_dbsp_word::dbsp_op;
use zed_rt::abi_resource::zed_rt_resource_acquire;
use zed_rt::dbsp::LatePolicy;
use zed_rt::zset::{ZBatch, ZEntry};
use zed_rt::{OwnedWord, RtContext, Word, builtin_atom};

const ATOM_INV: u32 = 1001;
const ATOM_OVF: u32 = 1002;
const ATOM_FUEL: u32 = 1003;
const ATOM_OOM: u32 = 1004;

const ATOMS_LO: u64 = (ATOM_INV as u64) | ((ATOM_OVF as u64) << 32);
const ATOMS_HI: u64 = (ATOM_FUEL as u64) | ((ATOM_OOM as u64) << 32);

#[expect(unsafe_code, reason = "C-ABI helper calling zed_rt_dbsp_apply")]
unsafe fn apply(ctx: *mut RtContext, op: Word, a: Word, b: Word, c: Word) -> Word {
    // SAFETY: Caller supplies valid ctx pointer and live heap words.
    unsafe {
        zed_rt_dbsp_apply(
            ctx,
            ATOMS_LO,
            ATOMS_HI,
            op.tag(),
            op.payload(),
            a.tag(),
            a.payload(),
            b.tag(),
            b.payload(),
            c.tag(),
            c.payload(),
        )
    }
}

#[test]
fn dbsp_ops_registry_filter_map_and_policy_edges() {
    let empty = ZBatch::<i64, i64>::empty();
    assert!(eval_zset_filter(&empty, 0, 0).expect("f empty").is_empty());
    assert!(eval_zset_filter(&empty, FILTER_VAL_MOD_ZERO, 0).is_err());
    assert!(eval_zset_filter(&empty, 99, 0).is_err());
    assert!(eval_zset_map(&empty, 0, 0).expect("m empty").is_empty());
    assert!(eval_zset_map(&empty, MAP_KEY_MOD, 0).is_err());
    assert!(eval_zset_map(&empty, 99, 0).is_err());

    let max_val = ZBatch::singleton(1, i64::MAX, 1);
    assert!(eval_zset_map(&max_val, MAP_ADD_VAL, 1).is_err());
    assert!(eval_zset_map(&max_val, MAP_MUL_VAL, 2).is_err());
    let max_key = ZBatch::singleton(i64::MAX, 1, 1);
    assert!(eval_zset_map(&max_key, MAP_ADD_KEY, 1).is_err());
    assert!(eval_zset_map(&max_key, MAP_MUL_KEY, 2).is_err());
    let mod_ovf = ZBatch::from_unsorted(vec![ZEntry::new(2, 1, i64::MAX), ZEntry::new(4, 1, 1)])
        .expect("mod ovf");
    assert!(eval_zset_map(&mod_ovf, MAP_KEY_MOD, 2).is_err());

    assert_eq!(decode_late_policy(0), Some(LatePolicy::Drop));
    assert_eq!(decode_late_policy(1), Some(LatePolicy::Retract));
    assert_eq!(decode_late_policy(2), Some(LatePolicy::SideOutput));
    assert_eq!(decode_late_policy(3), Some(LatePolicy::Reject));
    assert_eq!(decode_late_policy(4), None);

    let mut reg = DbspRegistry::new();
    assert_eq!(reg.live_handles(), 0);
    assert!(!reg.free(0));
    assert!(!reg.free(1));
    assert!(!reg.free(1u64 << 32));
    assert!(!reg.free((1u64 << 32) | 50));
    assert!(reg.get(0).is_none());
    assert!(reg.get(1).is_none());
    assert!(reg.get(1u64 << 32).is_none());
    assert!(reg.get((1u64 << 32) | 50).is_none());
    assert!(reg.get_mut(0).is_none());
    assert!(reg.get_mut((1u64 << 32) | 50).is_none());

    let h0 = reg.insert(DbspSlot::ZSet(ZBatch::empty()));
    let h1 = reg.insert(DbspSlot::WaveScope(WaveScopeState::new(0)));
    let h2 = reg.insert(DbspSlot::ZSet(ZBatch::singleton(1, 2, 3)));
    assert_eq!(reg.live_handles(), 3);
    assert!(reg.zset(h1).is_none());
    assert!(reg.zset_mut(h1).is_none());
    assert!(reg.get_pair_mut(h0, h0).is_none());
    assert!(reg.get_pair_mut(h0, (1u64 << 32) | 99).is_none());
    assert!(reg.get_pair_mut((1u64 << 32) | 99, h0).is_none());
    assert!(reg.get_pair_mut(h0, h2).is_some());
    assert!(reg.get_pair_mut(h2, h0).is_some());

    assert!(reg.free(h0));
    assert!(!reg.free(h0));
    assert!(reg.get(h0).is_none());
    assert!(reg.get_mut(h0).is_none());
    assert!(reg.get_pair_mut(h0, h2).is_none());
    assert!(reg.get_pair_mut(h2, h0).is_none());
    let h0_new = reg.insert(DbspSlot::ZSet(ZBatch::empty()));
    assert_ne!(h0, h0_new);
    assert!(reg.get(h0).is_none());
    assert!(reg.get_mut(h0).is_none());
    assert!(reg.get_pair_mut(h0, h2).is_none());
    assert!(reg.get_pair_mut(h2, h0).is_none());
    assert!(reg.free(h0_new));
    assert!(reg.free(h1));
    assert!(reg.free(h2));
    assert_eq!(reg.live_handles(), 0);
}

#[test]
#[expect(unsafe_code, reason = "exercising zed_rt_dbsp_apply C-ABI word bridge")]
fn dbsp_apply_word_bridge_all_tags_atoms_depth_and_oom() {
    let mut ctx = RtContext::new(64);
    let cp = &raw mut ctx;
    let u = Word::unit();

    // SAFETY: All non-null pointers and words are owned by `ctx`.
    unsafe {
        assert_eq!(
            apply(std::ptr::null_mut(), u, u, u, u),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        let bare = Word::atom(77);
        assert_eq!(apply(cp, bare, u, u, u), bare);

        let p_ow = OwnedWord::int(9);
        let ap = ctx.heap.alloc_atom_payload_owned(88, &p_ow).expect("ap");
        let ap_w = ap.as_raw_word();
        let ret_ap = apply(cp, Word::int(dbsp_op::ZSET_COUNT), ap_w, u, u);
        assert_eq!(ret_ap, ap_w);
        ctx.heap.dec_rc(ret_ap).expect("dec ret_ap");
        ctx.heap.release(ap).expect("rel ap");

        let res_w = zed_rt_resource_acquire(cp, 1, 1, u.tag(), u.payload(), 0);
        assert_eq!(
            apply(cp, Word::int(dbsp_op::ZSET_COUNT), res_w, u, u),
            Word::atom(ATOM_INV)
        );
        ctx.heap.dec_rc(res_w).expect("dec res");

        assert_eq!(apply(cp, Word::bool(true), u, u, u), Word::atom(ATOM_INV));
        let rope = ctx.heap.alloc_rope_str("x").expect("rope");
        let mut deep = Word::int(1);
        for _ in 0..7 {
            let next = ctx.heap.alloc_tuple(&[deep]).expect("deep");
            if !deep.is_scalar() {
                ctx.heap.dec_rc(deep).expect("dec deep");
            }
            deep = next;
        }
        let bad_tup = ctx.heap.alloc_tuple(&[rope]).expect("bad tup");
        let bad_arr = ctx.heap.alloc_array(&[rope]).expect("bad arr");
        let bad_pvec = ctx.heap.alloc_pvec(&[rope]).expect("bad pvec");
        let bad_seq = ctx.heap.alloc_pam_seq(&[rope]).expect("bad seq");
        for bad in [rope, deep, bad_tup, bad_arr, bad_pvec, bad_seq] {
            assert_eq!(
                apply(cp, Word::int(dbsp_op::ZSET_NEW), bad, u, u),
                Word::atom(ATOM_INV)
            );
        }
        for w in [rope, deep, bad_tup, bad_arr, bad_pvec, bad_seq] {
            ctx.heap.dec_rc(w).expect("dec bad");
        }

        let t1 = ctx
            .heap
            .alloc_tuple(&[Word::int(1), Word::int(2), Word::int(3)])
            .expect("t1");
        let arr_w = ctx.heap.alloc_array(&[t1]).expect("arr");
        let pvec_w = ctx.heap.alloc_pvec(&[t1]).expect("pvec");
        let seq_w = ctx.heap.alloc_pam_seq(&[t1]).expect("seq");
        for src in [arr_w, pvec_w, seq_w] {
            let out = apply(cp, Word::int(dbsp_op::ZSET_NEW), src, Word::bool(false), u);
            assert!(!out.is_scalar());
            ctx.heap.dec_rc(out).expect("dec out");
        }

        let empty_pvec = ctx.heap.alloc_pvec(&[]).expect("empty pvec");
        assert_eq!(
            apply(
                cp,
                Word::int(dbsp_op::WAVE_VALIDATE_GRAPH),
                empty_pvec,
                empty_pvec,
                u
            ),
            Word::bool(true)
        );
        let min_t = ctx
            .heap
            .alloc_tuple(&[Word::int(1), Word::int(1), Word::int(i64::MIN)])
            .expect("min_t");
        let min_z = ctx.heap.alloc_pvec(&[min_t]).expect("min_z");
        assert_eq!(
            apply(cp, Word::int(dbsp_op::ZSET_NEGATE), min_z, u, u),
            Word::atom(ATOM_OVF)
        );

        let e_t = ctx
            .heap
            .alloc_tuple(&[Word::int(1), Word::int(2), Word::int(1)])
            .expect("e_t");
        let e_t2 = ctx
            .heap
            .alloc_tuple(&[Word::int(2), Word::int(3), Word::int(1)])
            .expect("e_t2");
        let e_z = ctx.heap.alloc_pvec(&[e_t, e_t2]).expect("e_z");
        let s_t = ctx
            .heap
            .alloc_tuple(&[Word::int(1), Word::int(0), Word::int(1)])
            .expect("s_t");
        let s_w0 = ctx.heap.alloc_pvec(&[s_t]).expect("s_w0");
        let s_waves = ctx.heap.alloc_pvec(&[s_w0]).expect("s_waves");
        assert_eq!(
            apply(
                cp,
                Word::int(dbsp_op::STREAM_NESTED_FIX),
                e_z,
                s_waves,
                Word::int(1)
            ),
            Word::atom(ATOM_FUEL)
        );

        for w in [
            t1, arr_w, pvec_w, seq_w, empty_pvec, min_t, min_z, e_t, e_t2, e_z, s_t, s_w0, s_waves,
        ] {
            ctx.heap.dec_rc(w).expect("dec");
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    for cap in [256u64, 320, 384, 448, 512] {
        let mut tight = RtContext::with_limits(64, cap);
        // SAFETY: All allocations belong to `tight.heap`.
        unsafe {
            let Ok(tup) = tight
                .heap
                .alloc_tuple(&[Word::int(1), Word::int(2), Word::int(1)])
            else {
                continue;
            };
            let Ok(z) = tight.heap.alloc_array(&[tup, tup, tup]) else {
                let _ = tight.heap.dec_rc(tup);
                continue;
            };
            let out = apply(&raw mut tight, Word::int(dbsp_op::ZSET_NEW), z, u, u);
            if !out.is_scalar() {
                let _ = tight.heap.dec_rc(out);
            }
            let _ = tight.heap.dec_rc(z);
            let _ = tight.heap.dec_rc(tup);
        }
        assert_eq!(tight.heap.live_objects(), 0);
    }
}
