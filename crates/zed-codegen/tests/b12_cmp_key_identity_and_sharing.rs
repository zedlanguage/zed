//! Regression tests for canonical key equality on `PMap`/`PSet`, IEEE value
//! equality, and linear visited-pair memoization on shared DAGs in
//! `word_surface_eq` and `word_ieee_order`.

#![expect(
    unsafe_code,
    reason = "tests exercise unsafe raw-Word RtHeap equality and ordering APIs"
)]

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::error::Error;

use zed_codegen::rt_cmp::{word_ieee_order, word_surface_eq};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_kernel::{Value, try_surface_eq};
use zed_num::{CanonF64, Int};
use zed_rt::{RtContext, Word};
use zed_span::SourceMap;

type TestRes = Result<(), Box<dyn Error>>;

fn kf64(v: f64) -> Value {
    Value::F64(CanonF64::new(v))
}

fn kint(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn kmap(pairs: Vec<(Value, Value)>) -> Value {
    Value::Family(BTreeMap::from_iter(pairs))
}

fn kset(items: Vec<Value>) -> Value {
    Value::Family(items.into_iter().map(|v| (v.clone(), v)).collect())
}

#[test]
fn map_and_set_key_identity_matches_kernel_surface_eq() -> TestRes {
    // SAFETY: All heap words are allocated in `ctx.heap` and released before drop.
    unsafe {
        let mut ctx = RtContext::new(256);

        let m_nan_a = ctx
            .heap
            .alloc_pmap(&[(Word::f64(f64::NAN), Word::int(1))])?;
        let m_nan_b = ctx
            .heap
            .alloc_pmap(&[(Word::f64(f64::NAN), Word::int(1))])?;
        let k_nan = kmap(vec![(kf64(f64::NAN), kint(1))]);
        assert_eq!(try_surface_eq(&k_nan, &k_nan), Some(true));
        assert!(word_surface_eq(&ctx, m_nan_a, m_nan_b));

        let m_neg0_k = ctx.heap.alloc_pmap(&[(Word::f64(-0.0), Word::int(1))])?;
        let m_pos0_k = ctx.heap.alloc_pmap(&[(Word::f64(0.0), Word::int(1))])?;
        assert_eq!(
            try_surface_eq(
                &kmap(vec![(kf64(-0.0), kint(1))]),
                &kmap(vec![(kf64(0.0), kint(1))])
            ),
            Some(false)
        );
        assert!(!word_surface_eq(&ctx, m_neg0_k, m_pos0_k));

        let s_neg0 = ctx.heap.alloc_pset(&[Word::f64(-0.0)])?;
        let s_pos0 = ctx.heap.alloc_pset(&[Word::f64(0.0)])?;
        let ks_neg0 = kset(vec![kf64(-0.0)]);
        assert_eq!(
            try_surface_eq(&ks_neg0, &kset(vec![kf64(0.0)])),
            Some(false)
        );
        assert!(!word_surface_eq(&ctx, s_neg0, s_pos0));

        let s_nan_a = ctx.heap.alloc_pset(&[Word::f64(f64::NAN)])?;
        let s_nan_b = ctx.heap.alloc_pset(&[Word::f64(f64::NAN)])?;
        let ks_nan = kset(vec![kf64(f64::NAN)]);
        assert_eq!(try_surface_eq(&ks_nan, &ks_nan), Some(false));
        assert!(!word_surface_eq(&ctx, s_nan_a, s_nan_b));

        let m_nan_self = ctx
            .heap
            .alloc_pmap(&[(Word::f64(f64::NAN), Word::f64(f64::NAN))])?;
        let m_neg0_to_pos0 = ctx.heap.alloc_pmap(&[(Word::f64(-0.0), Word::f64(0.0))])?;
        let m_pos0_to_neg0 = ctx.heap.alloc_pmap(&[(Word::f64(0.0), Word::f64(-0.0))])?;
        assert_eq!(
            try_surface_eq(&ks_neg0, &kmap(vec![(kf64(-0.0), kf64(0.0))])),
            Some(true)
        );
        assert_eq!(
            try_surface_eq(&ks_neg0, &kmap(vec![(kf64(0.0), kf64(-0.0))])),
            Some(false)
        );
        assert!(!word_surface_eq(&ctx, s_nan_a, m_nan_self));
        assert!(word_surface_eq(&ctx, s_neg0, m_neg0_to_pos0));
        assert!(!word_surface_eq(&ctx, s_neg0, m_pos0_to_neg0));

        for w in [
            m_nan_a,
            m_nan_b,
            m_neg0_k,
            m_pos0_k,
            s_neg0,
            s_pos0,
            s_nan_a,
            s_nan_b,
            m_nan_self,
            m_neg0_to_pos0,
            m_pos0_to_neg0,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn nested_key_and_value_position_surface_eq_matches_kernel() -> TestRes {
    // SAFETY: All heap words are allocated in `ctx.heap` and released before drop.
    unsafe {
        let mut ctx = RtContext::new(256);

        let s_nan_a = ctx.heap.alloc_pset(&[Word::f64(f64::NAN)])?;
        let s_nan_b = ctx.heap.alloc_pset(&[Word::f64(f64::NAN)])?;
        let m_snan_a = ctx.heap.alloc_pmap(&[(s_nan_a, Word::int(1))])?;
        let m_snan_b = ctx.heap.alloc_pmap(&[(s_nan_b, Word::int(1))])?;
        let k_snan_map = kmap(vec![(kset(vec![kf64(f64::NAN)]), kint(1))]);
        assert_eq!(try_surface_eq(&k_snan_map, &k_snan_map), Some(true));
        assert!(word_surface_eq(&ctx, m_snan_a, m_snan_b));

        let tk_nan_a = ctx.heap.alloc_tuple(&[Word::f64(f64::NAN), Word::int(1)])?;
        let tk_nan_b = ctx.heap.alloc_tuple(&[Word::f64(f64::NAN), Word::int(1)])?;
        let m_tnan_a = ctx.heap.alloc_pmap(&[(tk_nan_a, Word::int(7))])?;
        let m_tnan_b = ctx.heap.alloc_pmap(&[(tk_nan_b, Word::int(7))])?;
        let k_tnan = kmap(vec![(Value::Tuple(vec![kf64(f64::NAN), kint(1)]), kint(7))]);
        assert_eq!(try_surface_eq(&k_tnan, &k_tnan), Some(true));
        assert!(word_surface_eq(&ctx, m_tnan_a, m_tnan_b));

        let tk_neg0 = ctx.heap.alloc_tuple(&[Word::f64(-0.0), Word::int(1)])?;
        let tk_pos0 = ctx.heap.alloc_tuple(&[Word::f64(0.0), Word::int(1)])?;
        let m_tneg0 = ctx.heap.alloc_pmap(&[(tk_neg0, Word::int(7))])?;
        let m_tpos0 = ctx.heap.alloc_pmap(&[(tk_pos0, Word::int(7))])?;
        assert_eq!(
            try_surface_eq(
                &kmap(vec![(Value::Tuple(vec![kf64(-0.0), kint(1)]), kint(7))]),
                &kmap(vec![(Value::Tuple(vec![kf64(0.0), kint(1)]), kint(7))])
            ),
            Some(false)
        );
        assert!(!word_surface_eq(&ctx, m_tneg0, m_tpos0));

        let m_vnan_a = ctx
            .heap
            .alloc_pmap(&[(Word::int(1), Word::f64(f64::NAN))])?;
        let m_vnan_b = ctx
            .heap
            .alloc_pmap(&[(Word::int(1), Word::f64(f64::NAN))])?;
        let k_vnan = kmap(vec![(kint(1), kf64(f64::NAN))]);
        assert_eq!(try_surface_eq(&k_vnan, &k_vnan), Some(false));
        assert!(!word_surface_eq(&ctx, m_vnan_a, m_vnan_b));

        let m_vneg0 = ctx.heap.alloc_pmap(&[(Word::int(1), Word::f64(-0.0))])?;
        let m_vpos0 = ctx.heap.alloc_pmap(&[(Word::int(1), Word::f64(0.0))])?;
        assert_eq!(
            try_surface_eq(
                &kmap(vec![(kint(1), kf64(-0.0))]),
                &kmap(vec![(kint(1), kf64(0.0))])
            ),
            Some(true)
        );
        assert!(word_surface_eq(&ctx, m_vneg0, m_vpos0));

        for w in [
            s_nan_a, s_nan_b, m_snan_a, m_snan_b, tk_nan_a, tk_nan_b, m_tnan_a, m_tnan_b, tk_neg0,
            tk_pos0, m_tneg0, m_tpos0, m_vnan_a, m_vnan_b, m_vneg0, m_vpos0,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn jit_computed_nan_map_key_matches_kernel() -> TestRes {
    let src = r#"
eq_maps(a: Map(f64[-1.0..=1.0], int), b: Map(f64[-1.0..=1.0], int)) -> bool = a == b;

main() -> (bool, bool, bool, bool) = {
    z = 0.0 / 0.0;
    ef: Map(f64[-1.0..=1.0], int) = Map();
    es: Set(f64[-1.0..=1.0]) = Set();
    ei: Map(int, f64) = Map();
    m_neg = ef.set(-0.0, 1);
    m_pos = ef.set(0.0, 1);
    s_neg = es.insert(-0.0);
    s_pos = es.insert(0.0);
    mv_nan = ei.set(1, z);
    mv_neg = ei.set(1, -0.0);
    mv_pos = ei.set(1, 0.0);
    (m_neg == m_pos, s_neg == s_pos, mv_nan == mv_nan, mv_neg == mv_pos)
};
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("nan_key_jit.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(
        p.errors.is_empty() && !r.has_errors() && !t.has_errors(),
        "check failed: parse={:?} resolve={:?} type={:?}",
        p.errors,
        r.errors,
        t.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let main_sym = interner.intern("main");
    let eq_maps_sym = interner.intern("eq_maps");

    let k_val = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    assert_eq!(
        k_val,
        Value::Tuple(vec![
            Value::Bool(false),
            Value::Bool(false),
            Value::Bool(false),
            Value::Bool(true),
        ])
    );

    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    // SAFETY: All heap words live in `rt.heap` and are released before drop.
    unsafe {
        let mut rt = RtContext::new(256);
        let j_word = jit.call_by_name(main_sym, &mut rt, &[])?;
        let items = rt.heap.tuple_items(j_word)?;
        let got: Vec<Option<bool>> = items.iter().map(|w| w.as_bool()).collect();
        assert_eq!(got, vec![Some(false), Some(false), Some(false), Some(true)]);
        rt.heap.dec_rc(j_word)?;

        // Exercise compiled JIT `zed_rt_eq` on `{NaN -> 1} == {NaN -> 1}` (`true`).
        let m_nan_a = rt.heap.alloc_pmap(&[(Word::f64(f64::NAN), Word::int(1))])?;
        let m_nan_b = rt.heap.alloc_pmap(&[(Word::f64(f64::NAN), Word::int(1))])?;
        let eq_res = jit.call_by_name(eq_maps_sym, &mut rt, &[m_nan_a, m_nan_b])?;
        assert_eq!(eq_res.as_bool(), Some(true));
        rt.heap.dec_rc(m_nan_a)?;
        rt.heap.dec_rc(m_nan_b)?;
        assert_eq!(rt.heap.live_objects(), 0);
    }
    Ok(())
}

/// Builds a shared DAG tuple chain `t_0 = leaf`, `t_{k+1} = (t_k, t_k)` of depth `depth`.
///
/// # Safety
/// Returned `Word` is owned by `ctx.heap` and must be released with `dec_rc`.
unsafe fn build_shared_tuple_chain(
    ctx: &mut RtContext,
    leaf: Word,
    depth: usize,
) -> Result<Word, Box<dyn Error>> {
    // SAFETY: Intermediate parents take references; the previous local handle is released.
    unsafe {
        let mut cur = leaf;
        for _ in 0..depth {
            let next = ctx.heap.alloc_tuple(&[cur, cur])?;
            if !cur.is_scalar() {
                ctx.heap.dec_rc(cur)?;
            }
            cur = next;
        }
        Ok(cur)
    }
}

#[test]
fn shared_tuple_dag_depth_64_stays_linear_and_preserves_ieee_nan() -> TestRes {
    // SAFETY: All DAG tuples are owned by `ctx.heap` and released before exit.
    unsafe {
        let mut ctx = RtContext::new(256);
        let a1 = build_shared_tuple_chain(&mut ctx, Word::int(1), 64)?;
        let b1 = build_shared_tuple_chain(&mut ctx, Word::int(1), 64)?;
        let b2 = build_shared_tuple_chain(&mut ctx, Word::int(2), 64)?;
        let nan_chain = build_shared_tuple_chain(&mut ctx, Word::f64(f64::NAN), 64)?;
        let t_nan = ctx.heap.alloc_tuple(&[Word::f64(f64::NAN), Word::int(1)])?;

        // (i) Shared chain `f(1, 64)` vs `f(1, 64)`: `word_surface_eq` returns `true`.
        assert!(word_surface_eq(&ctx, a1, b1));
        assert!(!word_surface_eq(&ctx, a1, b2));
        // (ii) `f(1, 64)` vs `f(2, 64)`: `word_ieee_order` returns `Some(Some(Less))`.
        assert_eq!(word_ieee_order(&ctx, a1, b2), Some(Some(Ordering::Less)));
        assert_eq!(word_ieee_order(&ctx, b2, a1), Some(Some(Ordering::Greater)));
        assert_eq!(word_ieee_order(&ctx, a1, b1), Some(Some(Ordering::Equal)));
        // (iii) `f(NaN, 64)` vs itself: `word_ieee_order` returns `Some(None)` and `word_surface_eq` returns `false`.
        assert_eq!(word_ieee_order(&ctx, nan_chain, nan_chain), Some(None));
        assert!(!word_surface_eq(&ctx, nan_chain, nan_chain));
        // (iv) Control: `t = (NaN, 1)`, `word_surface_eq(t, t)` returns `false` (no pointer-identity shortcut).
        assert!(!word_surface_eq(&ctx, t_nan, t_nan));

        for w in [a1, b1, b2, nan_chain, t_nan] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn rope_surface_eq_and_order_cover_same_ptr_unequal_len_and_distinct_contents() -> TestRes {
    // SAFETY: All heap words are allocated in `ctx.heap` and released before exit.
    unsafe {
        let mut ctx = RtContext::new(64);
        let s32 = "a".repeat(32);
        let s24 = "a".repeat(24);
        let s32b = format!("{}b", "a".repeat(31));
        let r1 = ctx.heap.alloc_rope_str(&s32)?;
        let r2 = ctx.heap.alloc_rope_str(&s32)?;
        let r_diff_len = ctx.heap.alloc_rope_str(&s24)?;
        let r_diff_eq_len = ctx.heap.alloc_rope_str(&s32b)?;
        assert!(word_surface_eq(&ctx, r1, r1));
        assert!(word_surface_eq(&ctx, r1, r2));
        assert!(!word_surface_eq(&ctx, r1, r_diff_len));
        assert!(!word_surface_eq(&ctx, r1, r_diff_eq_len));
        assert_eq!(
            word_ieee_order(&ctx, r1, r_diff_eq_len),
            Some(Some(Ordering::Less))
        );

        let bi1 = ctx.heap.alloc_bigint(1, &[0, 0, 1])?;
        let bi2 = ctx.heap.alloc_bigint(1, &[0, 0, 2])?;
        assert!(!word_surface_eq(&ctx, bi1, bi2));
        assert_eq!(word_ieee_order(&ctx, bi1, bi2), Some(Some(Ordering::Less)));

        let iv1 = ctx.heap.alloc_interval_set(&[(1, 3), (5, 7)])?;
        let iv2 = ctx.heap.alloc_interval_set(&[(1, 3), (5, 7)])?;
        assert!(word_surface_eq(&ctx, iv1, iv2));
        assert!(zed_codegen::rt_cmp::format_word_canonical(&ctx, iv1).contains("1..=3"));

        let fl1 = ctx.heap.alloc_flat_i64(&[1, 2], 4)?;
        let fl2 = ctx.heap.alloc_flat_i64(&[1, 2], 4)?;
        let pam1 = ctx.heap.alloc_pam_seq_empty()?;
        let pam2 = ctx.heap.alloc_pam_seq_empty()?;
        assert!(word_surface_eq(&ctx, fl1, fl2));
        assert!(word_surface_eq(&ctx, pam1, pam2));

        let tup = ctx.heap.alloc_tuple(&[Word::int(1), Word::int(2)])?;
        let inner = ctx.heap.alloc_atom_payload(u32::MAX - 3, tup)?;
        let multi = ctx.heap.alloc_atom_payload(42, inner)?;
        assert_eq!(
            zed_codegen::rt_cmp::format_word_canonical(&ctx, multi),
            "atom:42(int:1,int:2)"
        );

        for w in [
            r1,
            r2,
            r_diff_len,
            r_diff_eq_len,
            bi1,
            bi2,
            iv1,
            iv2,
            fl1,
            fl2,
            pam1,
            pam2,
            multi,
            inner,
            tup,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}
