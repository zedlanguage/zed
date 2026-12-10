//! Rust `zed-kernel` differential oracle helpers and core trampoline / `@fuel(n)` / `ParFork` /
//! `DagSchedule` / `Port` / `Provenance` test cases matching `probe_eval_util.zed` and `probe_eval_core.zed`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::support::{Case, case, str_bytes_obs, zl};
use zed_hash::{Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_kernel::{
    BuiltinAtoms, Commutes, EvalConfig, EvalSession, FixSchedule, FuncFuelEntry, FuncFuelTable,
    KernelDagChunk, KernelError, MatchArm, MemoryPorts, ParBoolOp, ParForkJoinMode, Pattern,
    PortOp, Prim, Term, TermArena, TermId, Value, eval, eval_with_interner, eval_with_ports,
    eval_with_provenance,
};
use zed_num::{CanonF64, Int};

/// Rust-side mirror of `probe_eval_util.zed::EvalCtx`.
pub struct OracleCtx {
    pub it: Interner,
    pub atoms: BuiltinAtoms,
    pub ta: TermArena,
}

impl OracleCtx {
    /// Creates a fresh context initialized with `BuiltinAtoms`.
    pub fn new() -> Self {
        let mut it = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut it);
        Self {
            it,
            atoms,
            ta: TermArena::new(),
        }
    }

    /// Interns `name`.
    pub fn sym(&mut self, name: &str) -> SymId {
        self.it.intern(name)
    }

    /// Allocates `term` in `self.ta`.
    pub fn term(&mut self, term: Term) -> TermId {
        self.ta.alloc(term)
    }

    /// Allocates an integer literal term.
    pub fn int(&mut self, n: i64) -> TermId {
        self.ta.alloc(Term::Lit(Value::Int(Int::from(n))))
    }

    /// Allocates a boolean literal term.
    pub fn b(&mut self, v: bool) -> TermId {
        self.ta.alloc(Term::Lit(Value::Bool(v)))
    }

    /// Allocates a float literal term from raw IEEE-754 bits.
    pub fn f64_bits(&mut self, bits: u64) -> TermId {
        let cf = CanonF64::from_bits(bits);
        self.ta.alloc(Term::Lit(Value::F64(cf)))
    }

    /// Allocates a zero-payload atom literal term.
    pub fn atom_lit(&mut self, sym: SymId) -> TermId {
        self.ta.alloc(Term::Lit(Value::atom(sym)))
    }
}

/// Maps every Rust `KernelError` variant to the exact negative tag of `probe_eval_util.zed`.
pub fn encode_err_code(err: &KernelError) -> i128 {
    match err {
        KernelError::InvalidTerm(_) => -101,
        KernelError::UnboundVar(_) => -102,
        KernelError::TypeMismatch { .. } => -103,
        KernelError::ArityMismatch { .. } => -104,
        KernelError::ExponentOverflow => -105,
        KernelError::InvalidCondition { .. } => -106,
        KernelError::InvalidSelector => -107,
        KernelError::NotCallable => -108,
        KernelError::MissingField(_) => -109,
        KernelError::KeyCollision { .. } => -110,
        KernelError::InvalidDepth { .. } => -111,
        KernelError::UndefinedCycle { .. } => -112,
        KernelError::UnboundedFamily { .. } => -113,
        KernelError::OutOfFuel => -114,
        KernelError::NonExhaustiveMatch => -115,
        KernelError::DisallowedPortInPureRegion { .. } => -116,
        KernelError::PortAckMismatch { .. } => -117,
        KernelError::DistinctKeysCollision { .. } => -118,
        KernelError::UnknownPort(_) => -119,
        KernelError::NotYetRunnable { .. } => -120,
    }
}

/// Iteratively encodes a Rust `Value` identically to `probe_eval_util.zed::encode_val_obs`.
pub fn encode_val_obs(root: &Value) -> Vec<i128> {
    enum Work<'a> {
        Val(&'a Value),
        Raw(i128),
    }
    let mut out = Vec::new();
    let mut work = vec![Work::Val(root)];
    while let Some(item) = work.pop() {
        match item {
            Work::Raw(n) => out.push(n),
            Work::Val(v) => match v {
                Value::Int(n) => {
                    out.push(1);
                    out.push(n.to_i64().map_or(-999_999, i128::from));
                }
                Value::Bool(b) => {
                    out.push(2);
                    out.push(i128::from(*b));
                }
                Value::F64(cf) => {
                    out.push(3);
                    out.push(i128::from(cf.to_bits() as i64));
                }
                Value::Unit => out.push(4),
                Value::Atom { name, payload } => {
                    out.push(5);
                    out.push(i128::from(name.0));
                    out.push(payload.len() as i128);
                    for a in payload.iter().rev() {
                        work.push(Work::Val(a));
                    }
                }
                Value::Tuple(es) => {
                    out.push(6);
                    out.push(es.len() as i128);
                    for e in es.iter().rev() {
                        work.push(Work::Val(e));
                    }
                }
                Value::Record(es) => {
                    out.push(7);
                    out.push(es.len() as i128);
                    for (k, val) in es.iter().rev() {
                        work.push(Work::Val(val));
                        work.push(Work::Raw(i128::from(k.0)));
                    }
                }
                Value::Family(es) => {
                    out.push(8);
                    out.push(es.len() as i128);
                    for (k, val) in es.iter().rev() {
                        work.push(Work::Val(val));
                        work.push(Work::Val(k));
                    }
                }
                Value::Range(r) => {
                    out.push(9);
                    out.push(r.start.to_i64().map_or(-999_999, i128::from));
                    match &r.end {
                        None => {
                            out.push(0);
                            out.push(0);
                        }
                        Some(e) => {
                            out.push(1);
                            out.push(e.to_i64().map_or(-999_999, i128::from));
                        }
                    }
                    out.push(i128::from(r.inclusive));
                }
                Value::Str(s) => {
                    out.push(10);
                    out.extend(str_bytes_obs(s));
                }
                Value::KeyPath(steps) => {
                    out.push(11);
                    out.push(steps.len() as i128);
                    for st in steps.iter().rev() {
                        work.push(Work::Val(st));
                    }
                }
                Value::Lazy(fid) => {
                    out.push(12);
                    out.push(i128::from(fid.0));
                }
                Value::Closure(cl) => {
                    out.push(13);
                    out.push(cl.params.len() as i128);
                }
                Value::Bytes(bs) => {
                    out.push(14);
                    out.push(bs.len() as i128);
                    for &b in bs.iter() {
                        out.push(i128::from(b));
                    }
                }
                Value::Rat(_) => out.push(15),
                Value::IntervalSet(_) => out.push(16),
                Value::UnboundKey => out.push(17),
            },
        }
    }
    out
}

/// Encodes a Rust `Result<Value, KernelError>` identically to `probe_eval_util.zed::encode_eval_res`.
pub fn encode_eval_res(res: &Result<Value, KernelError>) -> Vec<i128> {
    match res {
        Err(e) => vec![encode_err_code(e)],
        Ok(v) => {
            let mut out = vec![0];
            out.extend(encode_val_obs(v));
            out
        }
    }
}

fn build_tail_sum(c: &mut OracleCtx, n: i64) -> (TermId, TermId) {
    let s_f = c.sym("f");
    let s_x = c.sym("x");
    let s_k = c.sym("k");
    let s_acc = c.sym("acc");
    let s_step = c.sym("step");
    let t_zero = c.int(0);
    let t_one = c.int(1);
    let t_n = c.int(n);
    let t_vk = c.term(Term::Var(s_k));
    let t_vacc = c.term(Term::Var(s_acc));
    let t_vf = c.term(Term::Var(s_f));
    let t_vx = c.term(Term::Var(s_x));
    let t_vstep = c.term(Term::Var(s_step));
    let t_le = c.term(Term::Prim {
        prim: Prim::Le,
        args: vec![t_vk, t_zero],
    });
    let t_km1 = c.term(Term::Prim {
        prim: Prim::Sub,
        args: vec![t_vk, t_one],
    });
    let t_ap = c.term(Term::Prim {
        prim: Prim::Add,
        args: vec![t_vacc, t_vk],
    });
    let t_rec = c.term(Term::App {
        callee: t_vf,
        args: vec![t_km1, t_ap],
    });
    let t_body = c.term(Term::If {
        cond: t_le,
        then_br: t_vacc,
        else_br: t_rec,
    });
    let t_inner = c.term(Term::Lambda {
        params: vec![s_k, s_acc],
        body: t_body,
    });
    let t_mk = c.term(Term::Lambda {
        params: vec![s_f],
        body: t_inner,
    });
    let t_xx = c.term(Term::App {
        callee: t_vx,
        args: vec![t_vx],
    });
    let t_eta = c.term(Term::App {
        callee: t_xx,
        args: vec![t_vk, t_vacc],
    });
    let t_elam = c.term(Term::Lambda {
        params: vec![s_k, s_acc],
        body: t_eta,
    });
    let t_fapp = c.term(Term::App {
        callee: t_mk,
        args: vec![t_elam],
    });
    let t_z = c.term(Term::Lambda {
        params: vec![s_x],
        body: t_fapp,
    });
    let t_fixf = c.term(Term::App {
        callee: t_z,
        args: vec![t_z],
    });
    let t_call = c.term(Term::App {
        callee: t_vstep,
        args: vec![t_n, t_zero],
    });
    let t_root = c.term(Term::Let {
        name: s_step,
        value: t_fixf,
        body: t_call,
    });
    (t_root, t_body)
}

fn build_core_forms(c: &mut OracleCtx, x: i64) -> TermId {
    let sa = c.sym("a");
    let sb = c.sym("b");
    let sr = c.sym("r");
    let se = c.sym("e");
    let sm = c.sym("m");
    let sx = c.sym("x");
    let t_x = c.int(x);
    let t_0 = c.int(0);
    let t_1 = c.int(1);
    let t_2 = c.int(2);
    let t_10 = c.int(10);
    let t_rec = c.term(Term::Record(vec![(sa, t_x), (sb, t_10)]));
    let t_vr = c.term(Term::Var(sr));
    let t_rw = c.term(Term::RecordWith {
        target: t_vr,
        updates: vec![(sb, t_2)],
    });
    let t_fb = c.term(Term::Field {
        target: t_rw,
        field: sb,
    });
    let t_fa = c.term(Term::Field {
        target: t_rw,
        field: sa,
    });
    let t_div = c.term(Term::Prim {
        prim: Prim::Div,
        args: vec![t_x, t_0],
    });
    let t_ve = c.term(Term::Var(se));
    let t_else = c.term(Term::Else {
        expr: t_div,
        atoms: vec![c.atoms.div_by_zero],
        bind: Some(se),
        fallback: t_ve,
    });
    let t_rng = c.term(Term::Range {
        start: t_0,
        end: Some(t_10),
        inclusive: true,
    });
    let t_vm = c.term(Term::Var(sm));
    let t_at = c.term(Term::Prim {
        prim: Prim::At,
        args: vec![t_vm, t_2],
    });
    let t_kp = c.term(Term::KeyPath(vec![t_1, t_2]));
    let t_pat_atom = c.term(Term::Atom {
        name: c.atoms.ok,
        payload: vec![t_fa, t_fb],
    });
    let t_vx = c.term(Term::Var(sx));
    let p_ok = Pattern::Atom {
        name: c.atoms.ok,
        payload: vec![Pattern::Bind(sx), Pattern::Wildcard],
    };
    let t_m = c.term(Term::Match {
        scrutinee: t_pat_atom,
        arms: vec![MatchArm {
            pattern: p_ok,
            body: t_vx,
        }],
    });
    let t_tup = c.term(Term::Tuple(vec![t_fa, t_fb, t_else, t_at, t_kp, t_m]));
    let t_l1 = c.term(Term::Let {
        name: sm,
        value: t_rng,
        body: t_tup,
    });
    c.term(Term::Let {
        name: sr,
        value: t_rec,
        body: t_l1,
    })
}

fn build_par_dag(c: &mut OracleCtx, mode_tag: i64) -> TermId {
    let s_a = c.sym("ca");
    let s_b = c.sym("cb");
    let t_true = c.b(true);
    let t_false = c.b(false);
    let t_1 = c.int(1);
    let t_2 = c.int(2);
    let t_pb1 = c.term(Term::ParBool {
        op: ParBoolOp::And,
        full_scan: false,
        operands: vec![t_true, t_false, t_true],
    });
    let t_pb2 = c.term(Term::ParBool {
        op: ParBoolOp::Or,
        full_scan: true,
        operands: vec![t_false, t_true],
    });
    let mode = match mode_tag {
        0 => ParForkJoinMode::All,
        1 => ParForkJoinMode::CancelOnFalse,
        2 => ParForkJoinMode::CancelOnTrue,
        _ => ParForkJoinMode::SpeculativeSelect,
    };
    let branches = match mode_tag {
        1 => vec![t_true, t_false, t_true],
        2 => vec![t_false, t_true, t_false],
        _ => vec![t_1, t_2],
    };
    let t_pf = c.term(Term::ParFork {
        join_mode: mode,
        branches,
    });
    let t_va = c.term(Term::Var(s_a));
    let t_add = c.term(Term::Prim {
        prim: Prim::Add,
        args: vec![t_va, t_2],
    });
    let t_dag = c.term(Term::DagSchedule {
        chunks: vec![
            KernelDagChunk {
                bind: s_a,
                body: t_1,
            },
            KernelDagChunk {
                bind: s_b,
                body: t_add,
            },
        ],
        outputs: vec![s_a, s_b],
    });
    c.term(Term::Tuple(vec![t_pb1, t_pb2, t_pf, t_dag]))
}

/// Differential oracle cases for `probe_eval_trampoline` and `probe_eval_fuel_and_par`.
pub fn core_cases() -> Vec<Case> {
    let mut out = Vec::new();
    for &(n, fuel_cap) in &[(12i64, 15i64), (30, 25)] {
        let mut c1 = OracleCtx::new();
        let (t_sum, _) = build_tail_sum(&mut c1, n);
        let mut env = BTreeMap::new();
        let r_sum = encode_eval_res(&eval(&c1.ta, t_sum, &mut env, c1.atoms));
        let mut ports = MemoryPorts::new();
        let cfg_low = EvalConfig {
            fuel: Some(fuel_cap as u64),
            fix_schedule: FixSchedule::Pull,
        };
        let mut env2 = BTreeMap::new();
        let r_oof = encode_eval_res(&eval_with_ports(
            &c1.ta, t_sum, &mut env2, &mut ports, c1.atoms, cfg_low,
        ));
        let mut c2 = OracleCtx::new();
        let t_forms = build_core_forms(&mut c2, n);
        let mut env3 = BTreeMap::new();
        let r_forms = encode_eval_res(&eval_with_interner(
            &c2.ta, t_forms, &mut env3, c2.atoms, &c2.it,
        ));
        let mut want = r_sum;
        want.extend(r_oof);
        want.extend(r_forms);
        out.push(case(
            format!("probe_eval_trampoline({}, {})", zl(n), zl(fuel_cap)),
            want,
        ));
    }

    for &(n, fn_fuel, mode_tag) in &[(10i64, 3i64, 0i64), (10, 50, 1), (8, 4, 2), (8, 50, 3)] {
        let mut c1 = OracleCtx::new();
        let (t_sum, t_body) = build_tail_sum(&mut c1, n);
        let s_exh = c1.sym("fuelExhausted");
        let mut ft = FuncFuelTable::new();
        ft.fn_bodies.insert(
            t_body,
            FuncFuelEntry {
                scc_id: 0,
                limit: fn_fuel as u64,
                exhaust_atom: s_exh,
            },
        );
        let mut ports0 = MemoryPorts::new();
        let mut sess = EvalSession::new(
            &c1.ta,
            BTreeMap::new(),
            &mut ports0,
            c1.atoms,
            EvalConfig::default(),
        )
        .with_interner(&c1.it)
        .with_func_fuel(ft);
        let r_ff = encode_eval_res(&sess.eval(t_sum));

        let mut c3 = OracleCtx::new();
        let t_pd = build_par_dag(&mut c3, mode_tag);
        let mut env = BTreeMap::new();
        let r_pd = encode_eval_res(&eval(&c3.ta, t_pd, &mut env, c3.atoms));

        let mut c4 = OracleCtx::new();
        let p_in = c4.sym("p_in");
        let p_out = c4.sym("p_out");
        let t_k1 = c4.int(1);
        let t_v9 = c4.int(9);
        let t_rd = c4.term(Term::Port(PortOp::Read { port: p_in }));
        let t_lk = c4.term(Term::Port(PortOp::Lookup {
            port: p_in,
            key: t_k1,
        }));
        let t_ps = c4.term(Term::Port(PortOp::Push {
            port: p_out,
            key: Some(t_k1),
            value: t_v9,
        }));
        let t_ptup = c4.term(Term::Tuple(vec![t_rd, t_lk, t_ps]));
        let mut ports = MemoryPorts::new();
        let vk1 = Value::Int(Int::from(1i64));
        let vv42 = Value::Int(Int::from(42i64));
        ports.add_input(p_in, vv42.clone(), Commutes::All);
        let mut lut = BTreeMap::new();
        lut.insert(vk1, vv42);
        ports.add_lookup(p_in, lut, Commutes::All);
        ports.add_output(p_out, Commutes::DistinctKeys, None);
        let dz = Hasher::new(Domain::Value).finish();
        let mut envp = BTreeMap::new();
        let r_port = match eval_with_provenance(
            &c4.ta,
            t_ptup,
            &mut envp,
            &mut ports,
            c4.atoms,
            EvalConfig::default(),
            dz,
        ) {
            Err(_) => vec![-1],
            Ok((v, lin)) => {
                let mut o = encode_eval_res(&Ok(v));
                o.push(ports.output_entries(p_out).len() as i128);
                o.push(lin.len() as i128);
                o
            }
        };
        let mut want = r_ff;
        want.extend(r_pd);
        want.extend(r_port);
        out.push(case(
            format!(
                "probe_eval_fuel_and_par({}, {}, {})",
                zl(n),
                zl(fn_fuel),
                zl(mode_tag)
            ),
            want,
        ));
    }
    out
}
