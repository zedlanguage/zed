//! Rust `zed-kernel` differential oracle cases for terms, hashing, values, ordering,
//! persistent collections (`PMap`/`PSeq`), keypaths, and interval sets.
#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::collections::BTreeMap;

use super::support::{Case, case, i128s, str_bytes_obs, zl, zlist};
use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_kernel::interval_set::{
    coalesce_kernel_intervals, kernel_intervals_contains, kernel_intervals_diff,
    kernel_intervals_intersect, kernel_intervals_total_len, kernel_intervals_union,
};
use zed_kernel::{
    BuiltinAtoms, FactAddr, KernelDagChunk, KernelError, KeyPath, KeyStep, MatchArm, Origin,
    OriginKind, ParBoolOp, ParForkJoinMode, Pattern, Prim, SurfaceOrdering, Term, TermArena, Value,
    canonical_value_cmp, collect_pattern_bindings, free_vars, ieee_order, merge_failure_atoms,
    surface_eq, surface_max, surface_min, surface_order, term_node_digest,
    term_node_digest_with_interner, try_surface_eq, try_value_digest,
};
use zed_num::{CanonF64, Int, Rat};
use zed_span::Span;

fn enc_ord(o: Ordering) -> i128 {
    match o {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    }
}

fn enc_surf(so: Option<SurfaceOrdering>) -> i128 {
    match so {
        None => -9,
        Some(SurfaceOrdering::Less) => -1,
        Some(SurfaceOrdering::Equal) => 0,
        Some(SurfaceOrdering::Greater) => 1,
        Some(SurfaceOrdering::UnorderedNan {
            left_nan,
            right_nan,
        }) => 10 + i128::from(left_nan) + 2 * i128::from(right_nan),
    }
}

fn build_alpha_obs(nx: &str, ny: &str, nz: &str, a: i64) -> Vec<i128> {
    let mut it = Interner::new();
    let sx = it.intern(nx);
    let sy = it.intern(ny);
    let sz = it.intern(nz);
    let mut ta = TermArena::new();
    let t_a = ta.alloc(Term::Lit(Value::Int(Int::from(a))));
    let t_x = ta.alloc(Term::Var(sx));
    let t_y = ta.alloc(Term::Var(sy));
    let t_z = ta.alloc(Term::Var(sz));
    let t_xy = ta.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![t_x, t_y],
    });
    let t_xyz = ta.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![t_xy, t_z],
    });
    let t_lam = ta.alloc(Term::Lambda {
        params: vec![sy],
        body: t_xyz,
    });
    let t_let = ta.alloc(Term::Let {
        name: sx,
        value: t_a,
        body: t_lam,
    });
    let seed = Hasher::new(Domain::Value).finish();
    let d_raw = term_node_digest(&ta, t_let, seed);
    let d_it = term_node_digest_with_interner(&ta, t_let, seed, Some(&it));
    let fvs = free_vars(&ta, t_let, &[]);
    let mut out = i128s(d_raw.as_bytes());
    out.extend(i128s(d_it.as_bytes()));
    out.push(fvs.len() as i128);
    for s in fvs {
        out.push(i128::from(s.raw()));
    }
    out
}

fn complex_term_obs(a: i64, b: i64) -> Vec<i128> {
    let mut it = Interner::new();
    let sx = it.intern("x");
    let sy = it.intern("y");
    let sf = it.intern("ok");
    let v1 = Value::Int(Int::from(a));
    let v2 = Value::Int(Int::from(b));
    let mut ta = TermArena::new();
    let t1 = ta.alloc(Term::Lit(v1.clone()));
    let t2 = ta.alloc(Term::Lit(v2.clone()));
    let t_rec = ta.alloc(Term::Record(vec![(sy, t2), (sx, t1)]));
    let t_pb = ta.alloc(Term::ParBool {
        op: ParBoolOp::And,
        full_scan: true,
        operands: vec![t1, t2],
    });
    let t_pf = ta.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::All,
        branches: vec![t_rec, t_pb],
    });
    let t_dag = ta.alloc(Term::DagSchedule {
        chunks: vec![KernelDagChunk {
            bind: sx,
            body: t_pf,
        }],
        outputs: vec![sx],
    });
    let p_b = Pattern::Bind(sy);
    let p_at = Pattern::Atom {
        name: sf,
        payload: vec![p_b.clone()],
    };
    let t_m = ta.alloc(Term::Match {
        scrutinee: t_dag,
        arms: vec![MatchArm {
            pattern: p_at.clone(),
            body: t2,
        }],
    });
    let seed = Hasher::new(Domain::Value).finish();
    let d_raw = term_node_digest(&ta, t_m, seed);
    let d_it = term_node_digest_with_interner(&ta, t_m, seed, Some(&it));
    // Verify `p_at` matches `Atom(ok, [a, b])` binding `sy = (a, b)` via real Rust `eval(Match)`.
    let mut mt = TermArena::new();
    let v_at = Value::Atom {
        name: sf,
        payload: vec![v1.clone(), v2.clone()],
    };
    let t_scrut = mt.alloc(Term::Lit(v_at));
    let t_ret = mt.alloc(Term::Var(sy));
    let t_eval = mt.alloc(Term::Match {
        scrutinee: t_scrut,
        arms: vec![MatchArm {
            pattern: p_at.clone(),
            body: t_ret,
        }],
    });
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let mut env = BTreeMap::new();
    let matched_val = zed_kernel::eval(&mt, t_eval, &mut env, atoms).ok();
    let matched = matches!(matched_val, Some(Value::Tuple(ref xs)) if xs.len() == 2);
    let mut pbinds = Vec::new();
    collect_pattern_bindings(&p_at, &mut pbinds);
    let mut out = i128s(d_raw.as_bytes());
    out.extend(i128s(d_it.as_bytes()));
    out.extend([i128::from(matched), 1, 1, pbinds.len() as i128]);
    out
}

/// Differential cases for `term`, `term_prim`, `term_hash`, `analysis`, and `error`.
pub fn term_hash_cases() -> Vec<Case> {
    let ps = [
        (Prim::Add, false, false, true),
        (Prim::MapMake, true, false, false),
        (Prim::Join3, false, true, false),
        (Prim::CodecApply, true, false, false),
        (Prim::IntervalSetMake, true, false, false),
        (Prim::StrSplit, true, false, false),
        (Prim::PrefixScan, false, true, false),
    ];
    let mut meta = Vec::new();
    for (p, is_coll, is_r3, is_assoc) in ps {
        meta.push(i128::from(is_coll));
        meta.push(i128::from(is_r3));
        meta.push(i128::from(is_assoc));
        meta.extend(str_bytes_obs(&format!("{p:?}")));
    }
    meta.extend(str_bytes_obs(&KernelError::OutOfFuel.to_string()));
    meta.extend(str_bytes_obs(
        &KernelError::TypeMismatch { prim: Prim::Add }.to_string(),
    ));
    [(7i64, 19i64), (-5, 0)]
        .into_iter()
        .map(|(a, b)| {
            let mut want = build_alpha_obs("x", "y", "z", a);
            let alpha2 = build_alpha_obs("p", "q", "z", a);
            // Verify alpha-invariance of the interner-backed digest in Rust too.
            assert_eq!(&want[32..64], &alpha2[32..64]);
            want.extend(alpha2);
            want.extend(complex_term_obs(a, b));
            want.extend(&meta);
            case(format!("probe_term_hash({}, {})", zl(a), zl(b)), want)
        })
        .collect()
}

/// Differential cases for `value`, `value_ord`, `value_traits`, `value_debug`, and `keypath_hash`.
pub fn value_ord_cases() -> Vec<Case> {
    let triples = [
        (
            (-0.0_f64).to_bits() as i64,
            0.0_f64.to_bits() as i64,
            f64::NAN.to_bits() as i64,
        ),
        (
            (-2.5_f64).to_bits() as i64,
            1.25_f64.to_bits() as i64,
            f64::INFINITY.to_bits() as i64,
        ),
    ];
    triples
        .into_iter()
        .map(|(b1, b2, b3)| {
            let mut it = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut it);
            let sz = it.intern("zeta");
            let sa = it.intern("alpha");
            let vu = Value::Unit;
            let vb = Value::Bool(true);
            let vi = Value::Int(Int::from(-42i64));
            let vr = Value::Rat(
                Rat::new(Int::from(3i64), Int::from(4i64)).unwrap_or_else(|_| Rat::zero()),
            );
            let vf1 = Value::F64(CanonF64::new(f64::from_bits(b1 as u64)));
            let vf2 = Value::F64(CanonF64::new(f64::from_bits(b2 as u64)));
            let vf3 = Value::F64(CanonF64::new(f64::from_bits(b3 as u64)));
            let vs = Value::Str("hi".into());
            let vbs = Value::Bytes(vec![1u8, 2, 255]);
            let vaz = Value::Atom {
                name: sz,
                payload: vec![],
            };
            let vaa = Value::Atom {
                name: sa,
                payload: vec![],
            };
            let vt = Value::Tuple(vec![vi.clone(), vs.clone()]);
            let mut rec_m = BTreeMap::new();
            rec_m.insert(sz, vi.clone());
            rec_m.insert(sa, vb.clone());
            let vrec = Value::Record(rec_m);
            let mut fam_m = BTreeMap::new();
            fam_m.insert(vaz.clone(), vi.clone());
            fam_m.insert(vaa.clone(), vb.clone());
            let vfam = Value::Family(fam_m);
            let vals = [
                &vu, &vb, &vi, &vr, &vf1, &vf2, &vf3, &vs, &vbs, &vaz, &vaa, &vt, &vrec, &vfam,
            ];
            let mut want = Vec::new();
            for a in &vals {
                for b in &vals {
                    want.push(enc_ord(a.cmp(b)));
                    want.push(enc_ord(canonical_value_cmp(a, b, &it)));
                }
            }
            let vcl = vrec.clone();
            want.extend([
                enc_surf(surface_order(&vf1, &vf2)),
                enc_surf(ieee_order(&vf1, &vf2)),
                enc_surf(surface_order(&vf1, &vf3)),
                enc_surf(ieee_order(&vf1, &vf3)),
                match try_surface_eq(&vf1, &vf2) {
                    None => -1,
                    Some(b) => i128::from(b),
                },
                i128::from(surface_eq(&vrec, &vcl)),
                i128::from(vrec == vcl),
                1,
                i128::from(surface_min(&vf1, &vf2).is_some()),
                i128::from(surface_max(&vi, &vi).is_some()),
                1,
                1,
            ]);
            let vm = merge_failure_atoms(vec![vaz, vaa], atoms);
            for v in [&vrec, &vfam, &vm] {
                if let Ok(d) = try_value_digest(v, Some(&it)) {
                    want.extend(i128s(d.as_bytes()));
                }
            }
            want.extend(str_bytes_obs(&format!("{vrec:?}")));
            let diag = KeyPath::from_value(&vrec).show(&it);
            // `KeyPath::show` wraps in `[...]`; strip outer brackets to match `format_value_diag`.
            let diag_inner = &diag[1..diag.len() - 1];
            want.extend(str_bytes_obs(diag_inner));
            case(
                format!("probe_value_ord({}, {}, {})", zl(b1), zl(b2), zl(b3)),
                want,
            )
        })
        .collect()
}

/// Differential cases for `pmap`, `pseq`, `keypath`, and `interval_set`.
pub fn pmap_pseq_keypath_interval_cases() -> Vec<Case> {
    let mut out = Vec::new();
    // 1. PMap persistence + AVL rotations across 64 keys.
    let keys: Vec<i64> = (0..64).map(|i| ((i * 37 + 11) % 64) - 32).collect();
    let rem: Vec<i64> = (0..32).map(|i| ((i * 53 + 7) % 64) - 32).collect();
    let mut map: BTreeMap<i64, i64> = BTreeMap::new();
    for &k in &keys {
        map.insert(k, k * 10 + 1);
    }
    let snap = map.clone();
    for &k in &rem {
        map.remove(&k);
    }
    let mut pw = vec![snap.len() as i128, snap.len() as i128, map.len() as i128];
    for (rk, (&k, &v)) in map.iter().enumerate() {
        pw.extend([i128::from(k), i128::from(v), rk as i128, 1]);
    }
    out.push(case(
        format!("probe_pmap_ops({}, {})", zlist(&keys), zlist(&rem)),
        pw,
    ));

    // 2. PSeq across chunk boundaries (> 64 items).
    let (n, lo, hi) = (75i64, 10usize, 48usize);
    let mut xs: Vec<i64> = (0..n).map(|i| i * 3 + 1).collect();
    let orig_1 = xs[1];
    xs[1] = 999;
    let sl = &xs[lo..hi];
    let mut sw = vec![
        i128::from(n),
        i128::from(n + 1),
        777,
        i128::from(orig_1),
        999,
        i128::from(n),
    ];
    sw.extend(sl.iter().chain(sl.iter()).map(|&x| i128::from(x)));
    out.push(case(format!("probe_pseq_ops({n}, {lo}, {hi})"), sw));

    // 3. KeyPath Widen/Repack/Truncate + Digest + Shard + PRNG + FactAddr + Origin::show.
    for seed_tag in [42i64, -17] {
        let mut it = Interner::new();
        let sf = it.intern("fieldA");
        let vk = Value::Int(Int::from(seed_tag));
        let kp0 = KeyPath::root()
            .child(KeyStep::Key(vk.clone()))
            .child(KeyStep::Field(sf));
        let kp_w = kp0.widen(KeyStep::Rank(7));
        let kp_r = kp_w.repack(&[2, 0, 1]).unwrap_or(kp_w);
        let kp_t = kp_r.truncate(2);
        let d0 = kp_r.digest(&it);
        let sh = kp_r.shard_for_prefix(2, 16, &it);
        let root_d = Hasher::new(Domain::Value).finish();
        let prng = kp_r.derive_prng_seed(root_d, &it);
        let fa = FactAddr::root(root_d).child(KeyStep::Key(vk));
        let fad = fa.digest(&it);
        let orig = Origin::new(fa, Span::synthetic(), Some(kp_t), OriginKind::FamEntry);
        let mut kw = i128s(d0.as_bytes());
        kw.extend(i128s(fad.as_bytes()));
        kw.push(i128::from(sh));
        kw.extend(i128s(prng.as_bytes()));
        kw.extend(str_bytes_obs(&kp_r.show(&it)));
        kw.extend(str_bytes_obs(&orig.show(&it)));
        out.push(case(format!("probe_keypath_ops({})", zl(seed_tag)), kw));
    }

    // 4. IntervalSet coalescing, set algebra, total_len, contains, ZEDIS spec decode.
    let raw_a = vec![(10i64, 20), (1, 5), (6, 9), (30, 30), (3, 7)];
    let raw_b = vec![(4i64, 12), (25, 40)];
    let probes = [0i64, 1, 7, 10, 20, 21, 30, 31];
    let mut ca = raw_a.clone();
    coalesce_kernel_intervals(&mut ca);
    let mut cb = raw_b.clone();
    coalesce_kernel_intervals(&mut cb);
    let u = kernel_intervals_union(&ca, &cb);
    let inter = kernel_intervals_intersect(&ca, &cb);
    let diff = kernel_intervals_diff(&ca, &cb);
    // Build a valid canonical ZEDIS v1 spec for `[(1, 20)]` (not negated).
    let mut spec = Vec::new();
    spec.extend_from_slice(b"ZEDIS\x01\x00\x00");
    spec.extend_from_slice(&[0u8, 0, 0, 0]);
    spec.extend_from_slice(&1u32.to_le_bytes());
    spec.extend_from_slice(&1i64.to_le_bytes());
    spec.extend_from_slice(&20i64.to_le_bytes());
    let pack = |ivs: &[(i64, i64)]| -> Vec<i128> {
        let mut r = Vec::new();
        for &(lo, hi) in ivs {
            r.push(i128::from(lo));
            r.push(i128::from(hi));
        }
        r.push(-1);
        r
    };
    let mut iw = pack(&ca);
    iw.extend(pack(&u));
    iw.extend(pack(&inter));
    iw.extend(pack(&diff));
    iw.push(kernel_intervals_total_len(&ca).to_i128().unwrap_or(-9));
    for &x in &probes {
        iw.push(i128::from(kernel_intervals_contains(&ca, x)));
    }
    // spec hit on probes[0]=0 -> false (0); make_items([0, 1]) coalesces to [(0, 1)] -> count=1; u/i/d ok=1.
    iw.extend([0, 1, 1, 1, 1]);
    let flat_a: Vec<i64> = raw_a.iter().flat_map(|&(l, h)| [l, h]).collect();
    let flat_b: Vec<i64> = raw_b.iter().flat_map(|&(l, h)| [l, h]).collect();
    let spec_i: Vec<i64> = spec.iter().map(|&b| i64::from(b)).collect();
    out.push(case(
        format!(
            "probe_interval_set_ops({}, {}, {}, {})",
            zlist(&flat_a),
            zlist(&flat_b),
            zlist(&probes),
            zlist(&spec_i)
        ),
        iw,
    ));
    out
}
