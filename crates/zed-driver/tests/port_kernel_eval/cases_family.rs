//! Rust `zed-kernel` differential oracle cases for lazy families, streams, reindex, discard,
//! folds, R3 evaluator callbacks, `Fix` (`Pull`/`Rounds`/`Chaotic` + bounded ports + cycles),
//! `Gen` (`Before`/`After`), and 4-way `< 1 MB` verification.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use super::oracle::{OracleCtx, encode_eval_res};
use crate::support::{Case, case, zl};
use zed_kernel::{
    BuiltinAtoms, Commutes, DiscardMode, EvalConfig, EvalSession, FixKind, FixSchedule, FoldOp,
    FoldPolicy, GuardPos, MemoryPorts, ParForkJoinMode, PortOp, Prim, ReindexWitness, Term, TermId,
    Value, eval, eval_with_interner, eval_with_ports,
};
use zed_num::Int;

fn build_fam_terms(c: &mut OracleCtx, n: i64) -> (TermId, TermId, TermId) {
    let sk = c.sym("k");
    let sv = c.sym("v");
    let sf = c.sym("f");
    let t_0 = c.int(0);
    let t_1 = c.int(1);
    let t_2 = c.int(2);
    let t_3 = c.int(3);
    let t_n = c.int(n);
    let t_rng = c.term(Term::Range {
        start: t_0,
        end: Some(t_n),
        inclusive: false,
    });
    let t_vk = c.term(Term::Var(sk));
    let t_vv = c.term(Term::Var(sv));
    let t_vf = c.term(Term::Var(sf));
    let t_k2 = c.term(Term::Prim {
        prim: Prim::Mul,
        args: vec![t_vk, t_2],
    });
    let t_fam = c.term(Term::Fam {
        domain: t_rng,
        key_var: sk,
        body: t_k2,
    });
    let t_vp1 = c.term(Term::Prim {
        prim: Prim::Add,
        args: vec![t_vv, t_1],
    });
    let t_map = c.term(Term::Reindex {
        source: t_fam,
        key_var: sk,
        val_var: Some(sv),
        new_key: t_vk,
        new_val: Some(t_vp1),
        witness: ReindexWitness::Identity,
    });
    let t_mod = c.term(Term::Prim {
        prim: Prim::Mod,
        args: vec![t_vk, t_2],
    });
    let t_pred = c.term(Term::Prim {
        prim: Prim::Eq,
        args: vec![t_mod, t_0],
    });
    let t_disc = c.term(Term::Discard {
        source: t_map,
        key_var: sk,
        val_var: sv,
        pred: t_pred,
        mode: DiscardMode::Shallow,
    });
    let t_sl = c.term(Term::Prim {
        prim: Prim::Slice,
        args: vec![t_disc, t_1, t_3],
    });
    let t_at1 = c.term(Term::Prim {
        prim: Prim::At,
        args: vec![t_vf, t_3],
    });
    let t_ck = c.term(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![t_3, t_vf],
    });
    let t_cnt = c.term(Term::Prim {
        prim: Prim::Count,
        args: vec![t_disc],
    });
    let t_fst = c.term(Term::Prim {
        prim: Prim::First,
        args: vec![t_disc],
    });
    let t_lst = c.term(Term::Prim {
        prim: Prim::Last,
        args: vec![t_disc],
    });
    let t_sum = c.term(Term::Prim {
        prim: Prim::Sum,
        args: vec![t_disc],
    });
    let t_ord = c.term(Term::Prim {
        prim: Prim::OrderedValues,
        args: vec![t_sl],
    });
    let t_nk = c.term(Term::Prim {
        prim: Prim::Add,
        args: vec![t_vk, t_n],
    });
    let t_reidx = c.term(Term::Reindex {
        source: t_sl,
        key_var: sk,
        val_var: Some(sv),
        new_key: t_nk,
        new_val: Some(t_vv),
        witness: ReindexWitness::Residue,
    });
    let t_uni = c.term(Term::Prim {
        prim: Prim::Union,
        args: vec![t_sl, t_reidx],
    });
    let t_inf = c.term(Term::Range {
        start: t_0,
        end: None,
        inclusive: false,
    });
    let t_inf_tk = c.term(Term::Prim {
        prim: Prim::Take,
        args: vec![t_inf, t_3],
    });
    let t_inf_at = c.term(Term::Prim {
        prim: Prim::At,
        args: vec![t_inf, t_n],
    });
    let t_drp = c.term(Term::Prim {
        prim: Prim::Drop,
        args: vec![t_fam, t_2],
    });
    let t_drp_cnt = c.term(Term::Prim {
        prim: Prim::Count,
        args: vec![t_drp],
    });
    let t_all = c.term(Term::Tuple(vec![
        t_at1, t_ck, t_cnt, t_fst, t_lst, t_sum, t_ord, t_uni, t_inf_tk, t_inf_at, t_drp_cnt,
    ]));
    let t_ok = c.term(Term::Let {
        name: sf,
        value: t_sl,
        body: t_all,
    });
    let t_inf_cnt = c.term(Term::Prim {
        prim: Prim::Count,
        args: vec![t_inf],
    });
    let t_col = c.term(Term::Reindex {
        source: t_fam,
        key_var: sk,
        val_var: Some(sv),
        new_key: t_0,
        new_val: Some(t_vv),
        witness: ReindexWitness::Residue,
    });
    (t_ok, t_inf_cnt, t_col)
}

fn build_fold_terms(c: &mut OracleCtx, n: i64) -> TermId {
    let sa = c.sym("a");
    let sb = c.sym("b");
    let sk = c.sym("k");
    let sj = c.sym("j");
    let t_0 = c.int(0);
    let t_1 = c.int(1);
    let t_2 = c.int(2);
    let t_n = c.int(n);
    let t_va = c.term(Term::Var(sa));
    let t_vb = c.term(Term::Var(sb));
    let t_vk = c.term(Term::Var(sk));
    let t_vj = c.term(Term::Var(sj));
    let t_add = c.term(Term::Prim {
        prim: Prim::Add,
        args: vec![t_va, t_vb],
    });
    let t_fn = c.term(Term::Lambda {
        params: vec![sa, sb],
        body: t_add,
    });
    let t_r = c.term(Term::Range {
        start: t_1,
        end: Some(t_n),
        inclusive: true,
    });
    let t_fp = c.term(Term::Fold {
        source: t_r,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(t_0),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let t_fc = c.term(Term::Fold {
        source: t_r,
        op: FoldOp::Func {
            func: t_fn,
            consumes_atoms: false,
        },
        identity: Some(t_0),
        depth: 1,
        policy: FoldPolicy::CanonicalTree,
    });
    let t_r2 = c.term(Term::Range {
        start: t_0,
        end: Some(t_2),
        inclusive: false,
    });
    let t_kj = c.term(Term::Prim {
        prim: Prim::Add,
        args: vec![t_vk, t_vj],
    });
    let t_in = c.term(Term::Fam {
        domain: t_r,
        key_var: sj,
        body: t_kj,
    });
    let t_out = c.term(Term::Fam {
        domain: t_r2,
        key_var: sk,
        body: t_in,
    });
    let t_fn2 = c.term(Term::Fold {
        source: t_out,
        op: FoldOp::Func {
            func: t_fn,
            consumes_atoms: false,
        },
        identity: Some(t_0),
        depth: 2,
        policy: FoldPolicy::Default,
    });
    let t_f1 = c.f64_bits(1e16_f64.to_bits());
    let t_f2 = c.f64_bits(1.0_f64.to_bits());
    let t_f3 = c.f64_bits((-1e16_f64).to_bits());
    let t_fseq = c.term(Term::Prim {
        prim: Prim::SeqMake,
        args: vec![t_f1, t_f2, t_f3, t_f2],
    });
    let t_ffam = c.term(Term::Prim {
        prim: Prim::ArrayToFamily,
        args: vec![t_fseq],
    });
    let t_fcomp = c.term(Term::Fold {
        source: t_ffam,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 1,
        policy: FoldPolicy::Compensated,
    });
    c.term(Term::Tuple(vec![t_fp, t_fc, t_fn2, t_fcomp]))
}

fn build_r3_terms(c: &mut OracleCtx, n: i64) -> TermId {
    let sk = c.sym("k");
    let sv = c.sym("v");
    let sa = c.sym("a");
    let sb = c.sym("b");
    let t_0 = c.int(0);
    let t_1 = c.int(1);
    let t_2 = c.int(2);
    let t_4 = c.int(4);
    let t_16 = c.int(16);
    let t_n = c.int(n);
    let t_r = c.term(Term::Range {
        start: t_0,
        end: Some(t_n),
        inclusive: false,
    });
    let t_vv = c.term(Term::Var(sv));
    let t_va = c.term(Term::Var(sa));
    let t_vb = c.term(Term::Var(sb));
    let t_gt1 = c.term(Term::Prim {
        prim: Prim::Gt,
        args: vec![t_vv, t_1],
    });
    let t_pred = c.term(Term::Lambda {
        params: vec![sv],
        body: t_gt1,
    });
    let t_mod2 = c.term(Term::Prim {
        prim: Prim::Mod,
        args: vec![t_vv, t_2],
    });
    let t_kfn = c.term(Term::Lambda {
        params: vec![sk, sv],
        body: t_mod2,
    });
    let t_neg = c.term(Term::Prim {
        prim: Prim::Neg,
        args: vec![t_vv],
    });
    let t_sfn = c.term(Term::Lambda {
        params: vec![sk, sv],
        body: t_neg,
    });
    let t_add = c.term(Term::Prim {
        prim: Prim::Add,
        args: vec![t_va, t_vb],
    });
    let t_afn = c.term(Term::Lambda {
        params: vec![sa, sb],
        body: t_add,
    });
    let t_ref = c.term(Term::Prim {
        prim: Prim::Refine,
        args: vec![t_n, t_pred],
    });
    let t_fnd = c.term(Term::Prim {
        prim: Prim::Find,
        args: vec![t_r, t_pred],
    });
    let t_any = c.term(Term::Prim {
        prim: Prim::Any,
        args: vec![t_r, t_pred],
    });
    let t_all = c.term(Term::Prim {
        prim: Prim::All,
        args: vec![t_r, t_pred],
    });
    let t_grp = c.term(Term::Prim {
        prim: Prim::Group,
        args: vec![t_r, t_kfn],
    });
    let t_srt = c.term(Term::Prim {
        prim: Prim::SeqSort,
        args: vec![t_r, t_4, t_sfn],
    });
    let t_chk = c.term(Term::Prim {
        prim: Prim::SeqChunkBy,
        args: vec![t_r, t_kfn],
    });
    let t_slk = c.term(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![t_r, t_0, t_1, t_2],
    });
    let t_scn = c.term(Term::Prim {
        prim: Prim::PrefixScan,
        args: vec![t_r, t_16, t_afn, t_0],
    });
    let t_eq = c.term(Term::Prim {
        prim: Prim::Eq,
        args: vec![t_r, t_r],
    });
    let t_cod = c.term(Term::Prim {
        prim: Prim::CodecApply,
        args: vec![t_1, t_2, t_n],
    });
    let t_f = c.b(false);
    let t_ne = c.term(Term::Prim {
        prim: Prim::Ne,
        args: vec![t_eq, t_f],
    });
    c.term(Term::Tuple(vec![
        t_ref, t_fnd, t_any, t_all, t_grp, t_srt, t_chk, t_slk, t_scn, t_eq, t_ne, t_cod,
    ]))
}

fn test_codec_eval(op: i64, param: i64, _v: Value, _atoms: BuiltinAtoms) -> Value {
    Value::Int(Int::from(op * 100 + param))
}

/// Differential oracle cases for `probe_eval_fam_ops` and `probe_eval_fold_and_r3`.
pub fn family_cases() -> Vec<Case> {
    let mut out = Vec::new();
    for &n in &[8i64, 12] {
        let mut c = OracleCtx::new();
        let (t_ok, t_inf, t_col) = build_fam_terms(&mut c, n);
        let mut e1 = BTreeMap::new();
        let mut e2 = BTreeMap::new();
        let mut e3 = BTreeMap::new();
        let res_ok = eval_with_interner(&c.ta, t_ok, &mut e1, c.atoms, &c.it);
        assert!(res_ok.is_ok(), "fam_ops t_ok failed: {res_ok:?}");
        let res_inf = eval(&c.ta, t_inf, &mut e2, c.atoms);
        assert!(
            matches!(
                res_inf,
                Err(zed_kernel::KernelError::UnboundedFamily { .. })
            ),
            "fam_ops t_inf expected UnboundedFamily: {res_inf:?}"
        );
        let res_col = eval(&c.ta, t_col, &mut e3, c.atoms);
        assert!(
            matches!(res_col, Err(zed_kernel::KernelError::KeyCollision { .. })),
            "fam_ops t_col expected KeyCollision: {res_col:?}"
        );
        let mut want = encode_eval_res(&res_ok);
        want.extend(encode_eval_res(&res_inf));
        want.extend(encode_eval_res(&res_col));
        out.push(case(format!("probe_eval_fam_ops({})", zl(n)), want));
    }
    for &n in &[5i64, 8] {
        let mut c1 = OracleCtx::new();
        let t_fold = build_fold_terms(&mut c1, n);
        let mut e1 = BTreeMap::new();
        let res_fold = eval(&c1.ta, t_fold, &mut e1, c1.atoms);
        assert!(res_fold.is_ok(), "fold_and_r3 t_fold failed: {res_fold:?}");
        let mut want = encode_eval_res(&res_fold);
        let mut c2 = OracleCtx::new();
        c2.ta.codec_eval = Some(test_codec_eval);
        let t_r3 = build_r3_terms(&mut c2, n);
        let mut e2 = BTreeMap::new();
        let res_r3 = eval(&c2.ta, t_r3, &mut e2, c2.atoms);
        assert!(res_r3.is_ok(), "fold_and_r3 t_r3 failed: {res_r3:?}");
        want.extend(encode_eval_res(&res_r3));
        out.push(case(format!("probe_eval_fold_and_r3({})", zl(n)), want));
    }
    out
}

fn build_fix_terms(c: &mut OracleCtx, n: i64) -> (TermId, TermId, TermId) {
    let sx = c.sym("x");
    let sa = c.sym("a");
    let sb = c.sym("b");
    let t_0 = c.int(0);
    let t_1 = c.int(1);
    let t_n = c.int(n);
    let t_vx = c.term(Term::Var(sx));
    let t_va = c.term(Term::Var(sa));
    let t_vb = c.term(Term::Var(sb));
    let t_xp1 = c.term(Term::Prim {
        prim: Prim::Add,
        args: vec![t_vx, t_1],
    });
    let t_step = c.term(Term::Prim {
        prim: Prim::Min,
        args: vec![t_xp1, t_n],
    });
    let t_jbody = c.term(Term::Prim {
        prim: Prim::Max,
        args: vec![t_va, t_vb],
    });
    let t_join = c.term(Term::Lambda {
        params: vec![sa, sb],
        body: t_jbody,
    });
    let t_lat = c.term(Term::Fix {
        self_var: sx,
        init: t_0,
        step: t_step,
        kind: FixKind::Lattice { join: t_join },
    });

    let sf = c.sym("f");
    let sk = c.sym("k");
    let t_2 = c.int(2);
    let t_dom = c.term(Term::Range {
        start: t_0,
        end: Some(t_n),
        inclusive: false,
    });
    let t_vf = c.term(Term::Var(sf));
    let t_vk = c.term(Term::Var(sk));
    let t_lt2 = c.term(Term::Prim {
        prim: Prim::Lt,
        args: vec![t_vk, t_2],
    });
    let t_km1 = c.term(Term::Prim {
        prim: Prim::Sub,
        args: vec![t_vk, t_1],
    });
    let t_km2 = c.term(Term::Prim {
        prim: Prim::Sub,
        args: vec![t_vk, t_2],
    });
    let t_f1 = c.term(Term::Prim {
        prim: Prim::At,
        args: vec![t_vf, t_km1],
    });
    let t_f2 = c.term(Term::Prim {
        prim: Prim::At,
        args: vec![t_vf, t_km2],
    });
    let t_sum = c.term(Term::Prim {
        prim: Prim::Add,
        args: vec![t_f1, t_f2],
    });
    let t_dstep = c.term(Term::If {
        cond: t_lt2,
        then_br: t_1,
        else_br: t_sum,
    });
    let t_ef = c.term(Term::Lit(Value::Family(BTreeMap::new())));
    let t_dag = c.term(Term::Fix {
        self_var: sf,
        init: t_ef,
        step: t_dstep,
        kind: FixKind::Definedness {
            key_var: sk,
            domain: Some(t_dom),
        },
    });

    let t_dom2 = c.term(Term::Range {
        start: t_0,
        end: Some(t_2),
        inclusive: false,
    });
    let t_other = c.term(Term::Prim {
        prim: Prim::Sub,
        args: vec![t_1, t_vk],
    });
    let t_cstep = c.term(Term::Prim {
        prim: Prim::At,
        args: vec![t_vf, t_other],
    });
    let t_cyc = c.term(Term::Fix {
        self_var: sf,
        init: t_ef,
        step: t_cstep,
        kind: FixKind::Definedness {
            key_var: sk,
            domain: Some(t_dom2),
        },
    });
    (t_lat, t_dag, t_cyc)
}

/// Differential oracle cases for `probe_eval_fix_all` and `probe_eval_gen_ops`.
pub fn fix_gen_cases() -> Vec<Case> {
    let mut out = Vec::new();
    for &(n, sched_id) in &[(7i64, 0i64), (7, 1), (7, 2)] {
        let sched = match sched_id {
            0 => FixSchedule::Pull,
            1 => FixSchedule::Rounds,
            _ => FixSchedule::Chaotic { seed: 42 },
        };
        let cfg = EvalConfig {
            fuel: None,
            fix_schedule: sched,
        };
        let mut c1 = OracleCtx::new();
        let (t_lat, t_dag, t_cyc) = build_fix_terms(&mut c1, n);
        let mut e1 = BTreeMap::new();
        let res_lat = eval(&c1.ta, t_lat, &mut e1, c1.atoms);
        assert!(res_lat.is_ok(), "fix_all t_lat failed: {res_lat:?}");
        let mut want = encode_eval_res(&res_lat);
        let mut p_dag = MemoryPorts::new();
        let mut s_dag =
            EvalSession::new(&c1.ta, BTreeMap::new(), &mut p_dag, c1.atoms, cfg).with_fix_trace();
        let res_dag = s_dag.eval(t_dag);
        assert!(res_dag.is_ok(), "fix_all t_dag failed: {res_dag:?}");
        want.extend(encode_eval_res(&res_dag));
        let mut p_cyc = MemoryPorts::new();
        let mut e3 = BTreeMap::new();
        let res_cyc = eval_with_ports(&c1.ta, t_cyc, &mut e3, &mut p_cyc, c1.atoms, cfg);
        assert!(
            matches!(res_cyc, Err(zed_kernel::KernelError::UndefinedCycle { .. })),
            "fix_all t_cyc expected UndefinedCycle: {res_cyc:?}"
        );
        want.extend(encode_eval_res(&res_cyc));

        let mut cb = OracleCtx::new();
        let sf = cb.sym("f");
        let sk = cb.sym("k");
        let sp = cb.sym("out_cap");
        let sa = cb.sym("ack");
        let t_0 = cb.int(0);
        let t_1 = cb.int(1);
        let t_n = cb.int(n);
        let t_nm1 = cb.int(n - 1);
        let t_dom = cb.term(Term::Range {
            start: t_0,
            end: Some(t_n),
            inclusive: false,
        });
        let t_vf = cb.term(Term::Var(sf));
        let t_vk = cb.term(Term::Var(sk));
        let t_is_last = cb.term(Term::Prim {
            prim: Prim::Eq,
            args: vec![t_vk, t_nm1],
        });
        let t_kp1 = cb.term(Term::Prim {
            prim: Prim::Add,
            args: vec![t_vk, t_1],
        });
        let t_next = cb.term(Term::Prim {
            prim: Prim::At,
            args: vec![t_vf, t_kp1],
        });
        let t_val = cb.term(Term::If {
            cond: t_is_last,
            then_br: t_1,
            else_br: t_next,
        });
        let t_push = cb.term(Term::Port(PortOp::Push {
            port: sp,
            key: Some(t_vk),
            value: t_val,
        }));
        let t_step = cb.term(Term::Let {
            name: sa,
            value: t_push,
            body: t_val,
        });
        let t_ef_b = cb.term(Term::Lit(Value::Family(BTreeMap::new())));
        let t_bnd = cb.term(Term::Fix {
            self_var: sf,
            init: t_ef_b,
            step: t_step,
            kind: FixKind::Definedness {
                key_var: sk,
                domain: Some(t_dom),
            },
        });
        let mut pb = MemoryPorts::new();
        pb.add_output(sp, Commutes::All, Some(2));
        let mut eb = BTreeMap::new();
        let res_bnd = eval_with_ports(&cb.ta, t_bnd, &mut eb, &mut pb, cb.atoms, cfg);
        assert!(res_bnd.is_ok(), "fix_all t_bnd failed: {res_bnd:?}");
        match res_bnd {
            Err(_) => want.push(-1),
            Ok(v) => {
                want.extend(encode_eval_res(&Ok(v)));
                want.push(pb.output_entries(sp).len() as i128);
            }
        }
        out.push(case(
            format!("probe_eval_fix_all({}, {})", zl(n), zl(sched_id)),
            want,
        ));
    }

    for &n in &[6i64, 10] {
        let mut c = OracleCtx::new();
        let ss = c.sym("st");
        let si = c.sym("step");
        let t_0 = c.int(0);
        let t_1 = c.int(1);
        let t_3 = c.int(3);
        let t_n = c.int(n);
        let t_vs = c.term(Term::Var(ss));
        let t_vi = c.term(Term::Var(si));
        let t_s1 = c.term(Term::Prim {
            prim: Prim::Add,
            args: vec![t_vs, t_1],
        });
        let t_step_b = c.term(Term::Prim {
            prim: Prim::Add,
            args: vec![t_s1, t_vi],
        });
        let t_guard_b = c.term(Term::Prim {
            prim: Prim::Lt,
            args: vec![t_vs, t_n],
        });
        let t_guard_a = c.term(Term::Prim {
            prim: Prim::Ge,
            args: vec![t_vs, t_n],
        });
        let t_gb = c.term(Term::Gen {
            state_var: ss,
            step_var: Some(si),
            init: t_0,
            step: t_step_b,
            guard: t_guard_b,
            guard_pos: GuardPos::Before,
        });
        let t_ga = c.term(Term::Gen {
            state_var: ss,
            step_var: None,
            init: t_0,
            step: t_s1,
            guard: t_guard_a,
            guard_pos: GuardPos::After,
        });
        let t_at = c.term(Term::Prim {
            prim: Prim::At,
            args: vec![t_gb, t_1],
        });
        let t_tk = c.term(Term::Prim {
            prim: Prim::Take,
            args: vec![t_gb, t_3],
        });
        let t_sl = c.term(Term::Prim {
            prim: Prim::Slice,
            args: vec![t_gb, t_1, t_3],
        });
        let t_cnt = c.term(Term::Prim {
            prim: Prim::Count,
            args: vec![t_gb],
        });
        let t_lst = c.term(Term::Prim {
            prim: Prim::Last,
            args: vec![t_gb],
        });
        let t_all = c.term(Term::Tuple(vec![
            t_gb, t_ga, t_at, t_tk, t_sl, t_cnt, t_lst,
        ]));
        let mut e1 = BTreeMap::new();
        let mut want = encode_eval_res(&eval(&c.ta, t_all, &mut e1, c.atoms));

        let mut ca = OracleCtx::new();
        let sa = ca.sym("s");
        let tz = ca.int(0);
        let to = ca.int(1);
        let ttwo = ca.int(2);
        let tstop = ca.atom_lit(ca.atoms.empty);
        let tvs = ca.term(Term::Var(sa));
        let tlt = ca.term(Term::Prim {
            prim: Prim::Lt,
            args: vec![tvs, ttwo],
        });
        let tsp = ca.term(Term::Prim {
            prim: Prim::Add,
            args: vec![tvs, to],
        });
        let ttr = ca.term(Term::Prim {
            prim: Prim::Eq,
            args: vec![tz, tz],
        });
        let tgcond = ca.term(Term::If {
            cond: tlt,
            then_br: ttr,
            else_br: tstop,
        });
        let tga = ca.term(Term::Gen {
            state_var: sa,
            step_var: None,
            init: tz,
            step: tsp,
            guard: tgcond,
            guard_pos: GuardPos::Before,
        });
        let mut e2 = BTreeMap::new();
        want.extend(encode_eval_res(&eval(&ca.ta, tga, &mut e2, ca.atoms)));
        out.push(case(format!("probe_eval_gen_ops({})", zl(n)), want));
    }
    out
}

/// Differential oracle case for `probe_eval_four_way(n)`.
pub fn four_way_cases() -> Vec<Case> {
    let n = 3i64;
    let mut c = OracleCtx::new();
    let sk = c.sym("k");
    let sv = c.sym("v");
    let sf = c.sym("f");
    let ss = c.sym("s");
    let t_0 = c.int(0);
    let t_1 = c.int(1);
    let t_2 = c.int(2);
    let t_n = c.int(n);
    let t_r = c.term(Term::Range {
        start: t_0,
        end: Some(t_n),
        inclusive: false,
    });
    let t_vk = c.term(Term::Var(sk));
    let t_vv = c.term(Term::Var(sv));
    let t_vf = c.term(Term::Var(sf));
    let t_vs = c.term(Term::Var(ss));
    let t_fam = c.term(Term::Fam {
        domain: t_r,
        key_var: sk,
        body: t_vk,
    });
    let t_vp1 = c.term(Term::Prim {
        prim: Prim::Add,
        args: vec![t_vv, t_1],
    });
    let t_map = c.term(Term::Reindex {
        source: t_fam,
        key_var: sk,
        val_var: Some(sv),
        new_key: t_vk,
        new_val: Some(t_vp1),
        witness: ReindexWitness::Identity,
    });
    let t_gt2 = c.term(Term::Prim {
        prim: Prim::Gt,
        args: vec![t_vv, t_2],
    });
    let t_disc = c.term(Term::Discard {
        source: t_map,
        key_var: sk,
        val_var: sv,
        pred: t_gt2,
        mode: DiscardMode::Shallow,
    });
    let t_fold = c.term(Term::Fold {
        source: t_disc,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(t_0),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let t_lt2 = c.term(Term::Prim {
        prim: Prim::Lt,
        args: vec![t_vk, t_2],
    });
    let t_km1 = c.term(Term::Prim {
        prim: Prim::Sub,
        args: vec![t_vk, t_1],
    });
    let t_km2 = c.term(Term::Prim {
        prim: Prim::Sub,
        args: vec![t_vk, t_2],
    });
    let t_f1 = c.term(Term::Prim {
        prim: Prim::At,
        args: vec![t_vf, t_km1],
    });
    let t_f2 = c.term(Term::Prim {
        prim: Prim::At,
        args: vec![t_vf, t_km2],
    });
    let t_fsum = c.term(Term::Prim {
        prim: Prim::Add,
        args: vec![t_f1, t_f2],
    });
    let t_fbody = c.term(Term::If {
        cond: t_lt2,
        then_br: t_1,
        else_br: t_fsum,
    });
    let t_ef = c.term(Term::Lit(Value::Family(BTreeMap::new())));
    let t_fix = c.term(Term::Fix {
        self_var: sf,
        init: t_ef,
        step: t_fbody,
        kind: FixKind::Definedness {
            key_var: sk,
            domain: Some(t_r),
        },
    });
    let t_flast = c.term(Term::Prim {
        prim: Prim::Last,
        args: vec![t_fix],
    });
    let t_sp1 = c.term(Term::Prim {
        prim: Prim::Add,
        args: vec![t_vs, t_1],
    });
    let t_glt = c.term(Term::Prim {
        prim: Prim::Lt,
        args: vec![t_vs, t_n],
    });
    let t_gen = c.term(Term::Gen {
        state_var: ss,
        step_var: None,
        init: t_0,
        step: t_sp1,
        guard: t_glt,
        guard_pos: GuardPos::Before,
    });
    let t_gsum = c.term(Term::Prim {
        prim: Prim::Sum,
        args: vec![t_gen],
    });
    let t_pf = c.term(Term::ParFork {
        join_mode: ParForkJoinMode::All,
        branches: vec![t_fold, t_flast, t_gsum],
    });
    let root = c.term(Term::Tuple(vec![t_fold, t_flast, t_gsum, t_pf]));

    let mut e1 = BTreeMap::new();
    let res_fw1 = eval(&c.ta, root, &mut e1, c.atoms);
    assert!(res_fw1.is_ok(), "four_way pull failed: {res_fw1:?}");
    let mut want = encode_eval_res(&res_fw1);
    let mut p2 = MemoryPorts::new();
    let mut e2 = BTreeMap::new();
    let cfg_r = EvalConfig {
        fuel: None,
        fix_schedule: FixSchedule::Rounds,
    };
    let res_fw2 = eval_with_ports(&c.ta, root, &mut e2, &mut p2, c.atoms, cfg_r);
    assert!(res_fw2.is_ok(), "four_way rounds failed: {res_fw2:?}");
    want.extend(encode_eval_res(&res_fw2));
    // Raw eval of `Range(0..)` yields `Value::Range(0..)` -> `[0, 9, 0, 0, 0, 0]`!
    let mut c2 = OracleCtx::new();
    let tz = c2.int(0);
    let t_inf = c2.term(Term::Range {
        start: tz,
        end: None,
        inclusive: false,
    });
    let mut p3 = MemoryPorts::new();
    let mut s3 = EvalSession::new(
        &c2.ta,
        BTreeMap::new(),
        &mut p3,
        c2.atoms,
        EvalConfig::default(),
    );
    want.extend(encode_eval_res(&s3.eval_raw(t_inf)));
    vec![case(format!("probe_eval_four_way({})", zl(n)), want)]
}

/// 4-way `< 1 MB` stripped AOT ELF oracle cases for `probe_fw_eval_frames_fuel`.
pub fn aot_eval_frames_fuel_cases() -> Vec<Case> {
    let mut out = Vec::new();
    for &n in &[3i64, 7] {
        let cfg = EvalConfig::default();
        let mut c = OracleCtx::new();
        let t1 = c.int(n);
        let t2 = c.int(n + 1);
        let tt = c.term(Term::Tuple(vec![t1, t2]));
        let (cnt, item1_raw) = match c.ta.get(tt) {
            Some(Term::Tuple(xs)) => (xs.len() as i128, i128::from(xs[1].0)),
            _ => (0, -1),
        };
        let want = vec![
            i128::from(cfg.fuel.is_some()),
            1,
            0,
            0,
            -1,
            1,
            0,
            cnt,
            item1_raw,
            1, // FoldPolicy::CanonicalTree tag
            3, // ParForkJoinMode::SpeculativeSelect tag
        ];
        out.push(case(format!("probe_fw_eval_frames_fuel({})", zl(n)), want));
    }
    out
}

/// 4-way `< 1 MB` stripped AOT ELF oracle cases for `probe_fw_family_ops`.
pub fn aot_family_ops_cases() -> Vec<Case> {
    let mut out = Vec::new();
    for &n in &[2i64, 5] {
        let mut c = OracleCtx::new();
        let k0 = c.int(0);
        let k1 = c.int(1);
        let k2 = c.int(2);
        let v10 = c.int(n * 10);
        let v20 = c.int(n * 20);
        let v30 = c.int(n * 30);
        let mut m1 = BTreeMap::new();
        m1.insert(Value::Int(Int::from(0i64)), Value::Int(Int::from(n * 10)));
        m1.insert(Value::Int(Int::from(1i64)), Value::Int(Int::from(n * 20)));
        let mut m2 = BTreeMap::new();
        m2.insert(Value::Int(Int::from(2i64)), Value::Int(Int::from(n * 30)));
        let t_m1 = c.term(Term::Lit(Value::Family(m1)));
        let t_m2 = c.term(Term::Lit(Value::Family(m2)));
        let t_u = c.term(Term::Prim {
            prim: Prim::Union,
            args: vec![t_m1, t_m2],
        });
        let t_col = c.term(Term::Prim {
            prim: Prim::Union,
            args: vec![t_m1, t_m1],
        });
        let _ = (k0, k1, k2, v10, v20, v30);
        let mut e1 = BTreeMap::new();
        let (merged_len, sum_vals) = match eval(&c.ta, t_u, &mut e1, c.atoms) {
            Ok(Value::Family(ref es)) => {
                let s: i128 = es
                    .values()
                    .map(|v| match v {
                        Value::Int(x) => x.to_i128().unwrap_or(0),
                        _ => 0,
                    })
                    .sum();
                (es.len() as i128, s)
            }
            _ => (-1, -1),
        };
        let mut e2 = BTreeMap::new();
        let coll = i128::from(matches!(
            eval(&c.ta, t_col, &mut e2, c.atoms),
            Err(zed_kernel::KernelError::KeyCollision { .. })
        ));
        let want = vec![1, merged_len, sum_vals, coll];
        out.push(case(format!("probe_fw_family_ops({})", zl(n)), want));
    }
    out
}

/// 4-way `< 1 MB` stripped AOT ELF oracle cases for `probe_fw_trie`.
pub fn aot_family_trie_cases() -> Vec<Case> {
    vec![
        case(format!("probe_fw_trie({})", zl(2)), vec![1, 1]),
        case(format!("probe_fw_trie({})", zl(-7)), vec![1, 1]),
    ]
}

/// 4-way `< 1 MB` stripped AOT ELF oracle cases for `probe_fw_fix_tx_pending`.
pub fn aot_fix_tx_pending_cases() -> Vec<Case> {
    vec![
        case(
            format!("probe_fw_fix_tx_pending({})", zl(42)),
            vec![1, 0, 1, 0, 0, 1, 0, 1],
        ),
        case(
            format!("probe_fw_fix_tx_pending({})", zl(-7)),
            vec![1, 0, 1, 0, 0, 1, 0, 1],
        ),
    ]
}
