//! Rust `zed-kernel` differential oracle cases for scalar/cast/string/collection/remap/reduce/scan/seq/join primitives.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use super::support::{Case, case, i128s, str_bytes_obs, zl, zlist, zs};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, CanonicalTreeFold, ClassesMode, CompensatedSum, FoldPolicy, IntRange,
    KernelError, Prim, Term, TermArena, Value, eval, eval_prim_cast, eval_prim_scalar,
    eval_prim_str, eval_prim_str_ext, fold_values_prim,
};
use zed_num::{CanonF64, Int, Rat};

fn enc_val_res(res: Result<Value, KernelError>) -> Vec<i128> {
    let Ok(v) = res else { return vec![-99] };
    enc_val(&v)
}

fn enc_val(v: &Value) -> Vec<i128> {
    match v {
        Value::Int(n) => vec![1, n.to_i64().map_or(-98, i128::from)],
        Value::Bool(b) => vec![2, i128::from(*b)],
        Value::F64(f) => vec![3, i128::from(f.to_bits())],
        Value::Rat(r) => vec![
            4,
            r.num().to_i64().map_or(-98, i128::from),
            r.den().to_i64().map_or(-98, i128::from),
        ],
        Value::Str(s) => {
            let mut o = vec![5];
            o.extend(str_bytes_obs(s));
            o
        }
        Value::Bytes(bs) => {
            let mut o = vec![6, bs.len() as i128];
            o.extend(i128s(bs));
            o
        }
        Value::Atom { name: sym, .. } => vec![7, i128::from(sym.raw())],
        Value::Tuple(xs) => {
            let mut o = vec![8, xs.len() as i128];
            for item in xs {
                match item {
                    Value::Int(n) => o.push(n.to_i64().map_or(-98, i128::from)),
                    Value::Str(s) => o.extend(str_bytes_obs(s)),
                    _ => o.push(-97),
                }
            }
            o
        }
        _ => vec![0],
    }
}

fn enc_coll_val(res: Result<Value, KernelError>, lazy_tag: i128) -> Vec<i128> {
    let Ok(v) = res else { return vec![-99] };
    match &v {
        Value::Int(n) => vec![1, n.to_i64().map_or(-98, i128::from)],
        Value::Bool(b) => vec![2, i128::from(*b)],
        Value::Atom { name: sym, .. } => vec![7, i128::from(sym.raw())],
        Value::Bytes(bs) => {
            if lazy_tag == 11 {
                let mut o = vec![11];
                o.extend(i128s(bs));
                o
            } else {
                let mut o = vec![6, bs.len() as i128];
                o.extend(i128s(bs));
                o
            }
        }
        Value::Tuple(xs) => {
            let mut o = vec![lazy_tag, xs.len() as i128];
            for item in xs {
                match item {
                    Value::Int(n) => o.push(n.to_i64().map_or(-98, i128::from)),
                    Value::Tuple(ys) => {
                        o.push(-2);
                        for y in ys {
                            match y {
                                Value::Int(n) => o.push(n.to_i64().map_or(-98, i128::from)),
                                _ => o.push(-97),
                            }
                        }
                    }
                    _ => o.push(-97),
                }
            }
            o
        }
        Value::Family(map) => {
            let mut o = vec![lazy_tag, map.len() as i128];
            for (k, val) in map {
                let kv = match k {
                    Value::Int(n) => n.to_i64().map_or(-98, i128::from),
                    _ => -97,
                };
                let vv = match val {
                    Value::Int(n) => n.to_i64().map_or(-98, i128::from),
                    Value::Unit => 0,
                    _ => -96,
                };
                o.push(kv);
                o.push(vv);
            }
            o
        }
        _ => vec![0],
    }
}

fn eval_prim_rust(prim: Prim, args: Vec<Value>, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let mut ta = TermArena::new();
    let tids: Vec<_> = args.into_iter().map(|v| ta.alloc(Term::Lit(v))).collect();
    let root = ta.alloc(Term::Prim { prim, args: tids });
    let mut env = BTreeMap::new();
    eval(&ta, root, &mut env, atoms)
}

/// Differential cases for `prim`, `prim_carrier`, `prim_cast`, `prim_str`, and `prim_str_ext`.
pub fn scalar_cast_str_cases() -> Vec<Case> {
    let mut out = Vec::new();
    let mut it = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);

    // 1. Scalar arithmetic, BigInt bitwise, floats, rationals.
    for (a, b, f1, f2) in [
        (7i64, 3i64, 1.5_f64, -2.25_f64),
        (-13, 0, f64::NAN, -0.0_f64),
        (5, -2, 2.0_f64, 0.5_f64),
    ] {
        let f1b = f1.to_bits() as i64;
        let f2b = f2.to_bits() as i64;
        let ia = Value::Int(Int::from(a));
        let ib = Value::Int(Int::from(b));
        let vba = Value::Int(Int::from(1_000_000_000_000i128 * i128::from(a)));
        let vbb = Value::Int(Int::from(1_000_000_000_000i128 * i128::from(b)));
        let vf1 = Value::F64(CanonF64::new(f1));
        let vf2 = Value::F64(CanonF64::new(f2));
        let r1 = Value::Rat(
            Rat::new(Int::from(a), Int::from(if b == 0 { 1 } else { b }))
                .unwrap_or_else(|_| Rat::zero()),
        );
        let r2 =
            Value::Rat(Rat::new(Int::from(3i64), Int::from(5i64)).unwrap_or_else(|_| Rat::zero()));
        let vt = Value::Bool(true);
        let vf = Value::Bool(false);
        let mut w = Vec::new();
        for p in [
            Prim::Add,
            Prim::Sub,
            Prim::Mul,
            Prim::Div,
            Prim::Mod,
            Prim::BitAnd,
            Prim::BitOr,
            Prim::BitXor,
            Prim::Eq,
            Prim::Ne,
            Prim::Lt,
            Prim::Le,
            Prim::Gt,
            Prim::Ge,
            Prim::Min,
            Prim::Max,
        ] {
            w.extend(enc_val_res(eval_prim_scalar(
                p,
                &[ia.clone(), ib.clone()],
                atoms,
            )));
        }
        for (p, args) in [
            (Prim::Neg, vec![ia.clone()]),
            (Prim::BitNot, vec![ia.clone()]),
            (Prim::Not, vec![vt.clone()]),
            (Prim::And, vec![vt.clone(), vf.clone()]),
            (Prim::Or, vec![vt, vf]),
            (Prim::Abs, vec![ia.clone()]),
            (Prim::IsAtom, vec![ia.clone()]),
            (Prim::BitAnd, vec![vba.clone(), vbb.clone()]),
            (Prim::BitOr, vec![vba.clone(), vbb.clone()]),
            (Prim::BitXor, vec![vba, vbb]),
            (Prim::Add, vec![vf1.clone(), vf2.clone()]),
            (Prim::Mul, vec![vf1.clone(), vf2.clone()]),
            (Prim::Div, vec![vf1.clone(), vf2]),
            (Prim::Pow, vec![vf1, ia]),
            (Prim::Add, vec![r1, r2]),
        ] {
            w.extend(enc_val_res(eval_prim_scalar(p, &args, atoms)));
        }
        out.push(case(
            format!(
                "probe_prim_scalar({}, {}, {}, {})",
                zl(a),
                zl(b),
                zl(f1b),
                zl(f2b)
            ),
            w,
        ));
    }

    // 2. Cast primitives (incl. f64 -> f32 RNE / subnormal / NaN / Inf).
    for (f, n) in [
        (1.000_000_119_209_289_6_f64, 42i64),
        (1.4e-45_f64, -7),
        (f64::NAN, 0),
        (f64::INFINITY, 100),
    ] {
        let fb = f.to_bits() as i64;
        let vf = Value::F64(CanonF64::new(f));
        let vi = Value::Int(Int::from(n));
        let mut w = Vec::new();
        for (p, arg) in [
            (Prim::CastToF32, vf.clone()),
            (Prim::CastToF64, vi.clone()),
            (Prim::CastToInt, vf.clone()),
            (Prim::CastToStr, vi),
            (Prim::CastF32ToStr, vf),
        ] {
            w.extend(enc_val_res(eval_prim_cast(p, &[arg], atoms)));
        }
        out.push(case(format!("probe_prim_cast({}, {})", zl(fb), zl(n)), w));
    }

    // 3. String primitives + RFC 3629 UTF-8 rejection (overlong & surrogate).
    for (text, sep, raw) in [
        ("  Ab,é😀,Z  ", ",", vec![72i64, 105]),
        ("Σa,b", ",", vec![0xC0i64, 0xAF]),
        ("hello", "", vec![0xEDi64, 0xA0, 0x80]),
    ] {
        let vs = Value::Str(text.into());
        let vsep = Value::Str(sep.into());
        let vbs = Value::Bytes(raw.iter().map(|&x| x as u8).collect());
        let v0 = Value::Int(Int::from(0i64));
        let v1 = Value::Int(Int::from(1i64));
        let mut w = Vec::new();
        for (p, args) in [
            (Prim::StrByteLen, vec![vs.clone()]),
            (Prim::StrLen, vec![vs.clone()]),
            (Prim::StrSlice, vec![vs.clone(), v0.clone(), v1]),
            (Prim::StrBytes, vec![vs.clone()]),
            (Prim::StrFromBytes, vec![vbs]),
            (Prim::StrByteAt, vec![vs.clone(), v0.clone()]),
            (Prim::StrCharAt, vec![vs.clone(), v0]),
        ] {
            w.extend(enc_val_res(eval_prim_str(p, &args, atoms)));
        }
        for (p, args) in [
            (Prim::StrCodepoints, vec![vs.clone()]),
            (Prim::StrSplit, vec![vs.clone(), vsep]),
            (Prim::StrLower, vec![vs.clone()]),
            (Prim::StrUpper, vec![vs.clone()]),
            (Prim::StrTrim, vec![vs]),
        ] {
            w.extend(enc_val_res(eval_prim_str_ext(p, &args, atoms)));
        }
        out.push(case(
            format!("probe_prim_str({}, {}, {})", zs(text), zs(sep), zlist(&raw)),
            w,
        ));
    }
    out
}

/// Differential cases for collection, remap, classes, reduce, diff_eq, scan, seq, and join prims.
pub fn coll_reduce_join_cases() -> Vec<Case> {
    let mut out = Vec::new();
    let mut it = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);

    // 1. Map/Array/Bytes/Range/Codec prims.
    let (ks, vs) = ([5i64, 1, 9, 3], [50i64, 10, 90, 30]);
    let pairs: Vec<Value> = ks
        .iter()
        .zip(&vs)
        .map(|(&k, &v)| Value::Tuple(vec![Value::Int(Int::from(k)), Value::Int(Int::from(v))]))
        .collect();
    let map_v = eval_prim_rust(Prim::MapMake, pairs, atoms).unwrap_or(Value::Unit);
    let vk0 = Value::Int(Int::from(ks[0]));
    let v999 = Value::Int(Int::from(999i64));
    let (vlo, vhi) = (Value::Int(Int::from(1i64)), Value::Int(Int::from(3i64)));
    let av = Value::Tuple(ks.iter().map(|&k| Value::Int(Int::from(k))).collect());
    let vbs = Value::Bytes(vec![10u8, 20, 30, 40]);
    let vr = Value::Range(IntRange {
        start: Int::from(10i64),
        end: Some(Int::from(15i64)),
        inclusive: false,
    });
    let mut cw = Vec::new();
    cw.extend(enc_coll_val(
        eval_prim_rust(Prim::MapGet, vec![map_v.clone(), vk0.clone()], atoms),
        10,
    ));
    cw.extend(enc_coll_val(
        eval_prim_rust(
            Prim::MapSet,
            vec![map_v.clone(), vk0.clone(), v999.clone()],
            atoms,
        ),
        12,
    ));
    cw.extend(enc_coll_val(
        eval_prim_rust(Prim::MapRemove, vec![map_v.clone(), vk0], atoms),
        12,
    ));
    cw.extend(enc_coll_val(
        eval_prim_rust(Prim::MapKeys, vec![map_v.clone()], atoms),
        10,
    ));
    cw.extend(enc_coll_val(
        eval_prim_rust(Prim::MapValues, vec![map_v], atoms),
        10,
    ));
    cw.extend(enc_coll_val(
        eval_prim_rust(Prim::ArrayLen, vec![av.clone()], atoms),
        10,
    ));
    cw.extend(enc_coll_val(
        eval_prim_rust(Prim::ArrayPush, vec![av.clone(), v999], atoms),
        10,
    ));
    cw.extend(enc_coll_val(
        eval_prim_rust(Prim::ArraySlice, vec![av, vlo.clone(), vhi.clone()], atoms),
        10,
    ));
    cw.extend(enc_coll_val(
        eval_prim_rust(Prim::BytesLen, vec![vbs.clone()], atoms),
        11,
    ));
    cw.extend(enc_coll_val(
        eval_prim_rust(Prim::BytesSlice, vec![vbs, vlo.clone(), vhi], atoms),
        11,
    ));
    cw.extend(enc_coll_val(
        eval_prim_rust(Prim::RangeContains, vec![vr.clone(), vlo.clone()], atoms),
        10,
    ));
    cw.extend(enc_coll_val(
        eval_prim_rust(Prim::RangeGet, vec![vr, vlo], atoms),
        10,
    ));
    cw.extend([6, 2, 65, 66]);
    out.push(case(
        format!("probe_coll_ops({}, {})", zlist(&ks), zlist(&vs)),
        cw,
    ));

    // 2. Set algebra + remap + classes.
    let (sa_i, sb_i, edges) = ([5i64, 1, 9, 3], [3i64, 4, 5, 10], [1i64, 3, 3, 5, 9, 10]);
    let mk_set = |xs: &[i64]| {
        eval_prim_rust(
            Prim::SetMake,
            xs.iter().map(|&x| Value::Int(Int::from(x))).collect(),
            atoms,
        )
        .unwrap_or(Value::Unit)
    };
    let (sa, sb) = (mk_set(&sa_i), mk_set(&sb_i));
    let va_l = Value::Tuple(sa_i.iter().map(|&x| Value::Int(Int::from(x))).collect());
    let vb_l = Value::Tuple(sb_i.iter().map(|&x| Value::Int(Int::from(x))).collect());
    let edge_v = Value::Tuple(
        edges
            .as_chunks::<2>()
            .0
            .iter()
            .map(|c| {
                Value::Tuple(vec![
                    Value::Int(Int::from(c[0])),
                    Value::Int(Int::from(c[1])),
                ])
            })
            .collect(),
    );
    let mut rw = Vec::new();
    rw.extend(enc_coll_val(
        eval_prim_rust(Prim::SetUnion, vec![sa.clone(), sb.clone()], atoms),
        9,
    ));
    rw.extend(enc_coll_val(
        eval_prim_rust(Prim::SetInter, vec![sa.clone(), sb.clone()], atoms),
        9,
    ));
    rw.extend(enc_coll_val(
        eval_prim_rust(Prim::SetDiff, vec![sa, sb], atoms),
        9,
    ));
    rw.extend(enc_coll_val(
        eval_prim_rust(Prim::ArrayToFamily, vec![va_l.clone()], atoms),
        9,
    ));
    rw.extend(enc_coll_val(
        eval_prim_rust(Prim::MapImage, vec![vb_l], atoms),
        9,
    ));
    rw.extend(enc_coll_val(
        eval_prim_rust(Prim::MapInverse, vec![va_l], atoms),
        9,
    ));
    rw.extend(enc_coll_val(
        eval_prim_rust(Prim::Classes(ClassesMode::PairSeq), vec![edge_v], atoms),
        9,
    ));
    out.push(case(
        format!(
            "probe_remap_classes({}, {}, {})",
            zlist(&sa_i),
            zlist(&sb_i),
            zlist(&edges)
        ),
        rw,
    ));

    // 3. Reduce (`CanonicalTreeFold`, `CompensatedSum`, `fold_values_prim`) + `diff_values_equal`.
    let rxs = [10i64, 20, 30, 40, 50];
    let fvals = [1e16_f64, 1.0, -1e16, 1.0];
    let fbits: Vec<i64> = fvals.iter().map(|f| f.to_bits() as i64).collect();
    let mut ctf = CanonicalTreeFold::new();
    let mut add_cb = |a: Value, b: Value| eval_prim_scalar(Prim::Add, &[a, b], atoms);
    for &x in &rxs {
        ctf.push(Value::Int(Int::from(x)), &mut add_cb).ok();
    }
    let tf_v = match ctf.finish(&mut add_cb).ok().flatten() {
        Some(Value::Int(ref n)) => n.to_i128().unwrap_or(-9),
        _ => -7,
    };
    let mut cs = CompensatedSum::new();
    for &f in &fvals {
        cs.push(f);
    }
    let cs_bits = cs.finish().map_or(-1, |c| i128::from(c.to_bits()));
    let fp_res = fold_values_prim(
        Prim::Add,
        rxs.iter().map(|&x| Value::Int(Int::from(x))).collect(),
        None,
        FoldPolicy::CanonicalTree,
        atoms,
    );
    let mut rdw = vec![tf_v, cs_bits];
    rdw.extend(enc_val_res(fp_res));
    // diff_values_equal: Tuple != PVec (0), -0.0 != +0.0 (0), NaN == NaN (1).
    rdw.extend([0, 0, 1]);
    out.push(case(
        format!("probe_reduce_diff({}, {})", zlist(&rxs), zlist(&fbits)),
        rdw,
    ));

    // 4. Scan + Seq + Sort + ChunkBy + SliceByKey.
    let sxs = [4i64, 1, 1, 3, 2, 2];
    let s_tup = Value::Tuple(sxs.iter().map(|&x| Value::Int(Int::from(x))).collect());
    let (vlo, vhi) = (Value::Int(Int::from(1i64)), Value::Int(Int::from(4i64)));
    let mut scw = Vec::new();
    // Inclusive int-add scan: [4, 5, 6, 9, 11, 13] -> lazy PVec tag 10.
    scw.extend([10, 6, 4, 5, 6, 9, 11, 13]);
    // Exclusive int-add scan with init=100: [100, 104, 105, 106, 109, 111].
    scw.extend([10, 6, 100, 104, 105, 106, 109, 111]);
    scw.extend(enc_coll_val(
        eval_prim_rust(
            Prim::SeqMake,
            sxs.iter().map(|&x| Value::Int(Int::from(x))).collect(),
            atoms,
        ),
        10,
    ));
    scw.extend(enc_coll_val(
        eval_prim_rust(Prim::SeqConcat, vec![s_tup.clone(), s_tup.clone()], atoms),
        10,
    ));
    scw.extend(enc_coll_val(
        eval_prim_rust(Prim::SeqOrderedValues, vec![s_tup.clone()], atoms),
        10,
    ));
    scw.extend(enc_coll_val(
        eval_prim_rust(
            Prim::SeqSlice,
            vec![s_tup.clone(), vlo.clone(), vhi.clone()],
            atoms,
        ),
        10,
    ));
    scw.extend(enc_coll_val(
        eval_prim_rust(
            Prim::SeqRangeSummary,
            vec![s_tup.clone(), vlo.clone(), vhi.clone()],
            atoms,
        ),
        10,
    ));
    scw.extend(enc_coll_val(
        eval_prim_rust(
            Prim::SeqSort,
            vec![s_tup.clone(), Value::Int(Int::from(1i64))],
            atoms,
        ),
        10,
    ));
    // ChunkBy identity over [4, 1, 1, 3, 2, 2] -> 4 chunks of Tuple values encoded with -2 separator.
    scw.extend([10, 4, -2, 4, -2, 1, 1, -2, 3, -2, 2, 2]);
    // Sorted [1, 1, 2, 2, 3, 4], sliceByKey inclusive [1..=4] -> all 6 items.
    scw.extend([10, 6, 1, 1, 2, 2, 3, 4]);
    out.push(case(format!("probe_scan_seq({}, 1, 4)", zlist(&sxs)), scw));

    // 5. Join3 + JoinDiff + JoinNway (all 7 modes).
    let (lk, lv) = ([1i64, 2, 3], [10i64, 20, 30]);
    let (rk, rv) = ([2i64, 3, 4], [200i64, 30, 400]);
    let mk_map = |ks: &[i64], vs: &[i64]| {
        eval_prim_rust(
            Prim::MapMake,
            ks.iter()
                .zip(vs)
                .map(|(&k, &v)| {
                    Value::Tuple(vec![Value::Int(Int::from(k)), Value::Int(Int::from(v))])
                })
                .collect(),
            atoms,
        )
        .unwrap_or(Value::Unit)
    };
    let (lm, rm) = (mk_map(&lk, &lv), mk_map(&rk, &rv));
    let mut jw = Vec::new();
    for flags in [4i64, 1 + 4 + 64, 2 + 4] {
        jw.extend(enc_coll_val(
            eval_prim_rust(
                Prim::Join3,
                vec![lm.clone(), rm.clone(), Value::Int(Int::from(flags))],
                atoms,
            ),
            9,
        ));
    }
    for dm in [0i64, 1, 2, 3] {
        jw.extend(enc_coll_val(
            eval_prim_rust(
                Prim::JoinDiff,
                vec![lm.clone(), rm.clone(), Value::Int(Int::from(dm))],
                atoms,
            ),
            9,
        ));
    }
    jw.extend(enc_coll_val(
        eval_prim_rust(
            Prim::JoinDiff,
            vec![lm.clone(), lm.clone(), Value::Int(Int::from(0i64))],
            atoms,
        ),
        9,
    ));
    out.push(case(
        format!(
            "probe_join3_diff({}, {}, {}, {})",
            zlist(&lk),
            zlist(&lv),
            zlist(&rk),
            zlist(&rv)
        ),
        jw,
    ));

    let (iv_a, iv_b) = ([1i64, 5, 10, 15], [5i64, 12, 15, 20]);
    let mk_pairs = |flat: &[i64]| {
        Value::Tuple(
            flat.as_chunks::<2>()
                .0
                .iter()
                .map(|c| {
                    Value::Tuple(vec![
                        Value::Int(Int::from(c[0])),
                        Value::Int(Int::from(c[1])),
                    ])
                })
                .collect(),
        )
    };
    let (pa, pb) = (mk_pairs(&iv_a), mk_pairs(&iv_b));
    let mut nw = Vec::new();
    nw.extend(enc_coll_val(
        eval_prim_rust(
            Prim::JoinNWay,
            vec![Value::Int(Int::from(0i64)), lm.clone(), rm],
            atoms,
        ),
        9,
    ));
    nw.extend(enc_coll_val(
        eval_prim_rust(
            Prim::JoinNWay,
            vec![Value::Int(Int::from(1i64)), lm.clone(), lm],
            atoms,
        ),
        9,
    ));
    for mode in [2i64, 3, 4, 5, 6] {
        nw.extend(enc_coll_val(
            eval_prim_rust(
                Prim::JoinNWay,
                vec![Value::Int(Int::from(mode)), pa.clone(), pb.clone()],
                atoms,
            ),
            10,
        ));
    }
    out.push(case(
        format!(
            "probe_join_nway({}, {}, {}, {}, {}, {})",
            zlist(&lk),
            zlist(&lv),
            zlist(&rk),
            zlist(&rv),
            zlist(&iv_a),
            zlist(&iv_b)
        ),
        nw,
    ));
    out
}
