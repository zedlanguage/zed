//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification (`<= 9.0x`)
//! for `zed-check` -> `zed-zir` generation `Theta` elaboration, covering:
//! 1. Multi-function end-to-end elaboration (`8 -> 64` functions),
//! 2. Single-loop `(G, L, K) = 16 -> 128` dependent `U_1 -> ... -> U_K` chains,
//! 3. Fixed-lookback `O(1)` retained ring execution (`T = 256 -> 2,048`) beside a
//!    separate full-history `::frames` loop in the same function,
//! 4. Nested-block prefix binding chain `m = 64 -> 512` before `break;`,
//! 5. Expression `break;` site count `b = 32 -> 256` inside one loop,
//! 6. Zero-allocation queries and super-linear negative controls.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::check_module_source;
use zed_check::elab::{LoweredGenUnit, build_theta_plan_from_gen, lower_gen_unit_to_zir};
use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_zir::{ConstVal, FuncId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

type CheckedModule = (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
);

fn build_checked_gen_module(fn_count: usize) -> CheckedModule {
    let mut src = String::with_capacity(fn_count * 260);
    for i in 0..fn_count {
        let _ = writeln!(
            src,
            "fn_gen_{i}(n: int) = {{\n\
               local sim = loop t {{\n\
                 while t < n;\n\
                 initial x = {i};\n\
                 a = t * 2;\n\
                 if a > 100 {{ break; }};\n\
                 b = a + x;\n\
                 x' = x + b;\n\
               }};\n\
               local ys = for k in 0..<n {{ while k < 8; k + 1 }};\n\
               (sim.x, ys)\n\
             }};"
        );
    }
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty());
    assert!(!typed.has_errors());
    (parsed, resolved, typed, interner)
}

fn build_single_loop_glk_module(n: usize) -> CheckedModule {
    let mut src = String::with_capacity(n * 180 + 256);
    src.push_str("single_glk(n: int) = {\n  local sim = loop t {\n    while t < n;\n");
    for i in 0..n {
        let _ = writeln!(src, "    initial g_{i} = {i};");
    }
    for i in 0..n {
        if i == 0 {
            let _ = writeln!(src, "    s_0 = g_0 + t;");
        } else {
            let prev = i - 1;
            let _ = writeln!(
                src,
                "    s_{i} = if b_{prev} {{ 0 }} else {{ g_{i} + s_{prev} }};"
            );
        }
        let _ = writeln!(src, "    b_{i} = s_{i} < 0;");
        let _ = writeln!(src, "    if b_{i} {{ break; }};");
    }
    for i in 0..n {
        let _ = writeln!(src, "    g_{i}' = g_{i} + s_{i};");
    }
    src.push_str("  };\n  sim.g_0\n};\n");
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), &src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);
    if let Some(gp) = typed.gen_table().loops.values().next() {
        assert_eq!(gp.checkpoints.checkpoints.len(), n);
    }
    (parsed, resolved, typed, interner)
}

fn build_prefix_chain_break_module(m: usize) -> CheckedModule {
    let mut src = String::with_capacity(m * 48 + 256);
    src.push_str(
        "prefix_brk(n: int) = {\n\
           local sim = loop t {\n\
             while t < n;\n\
             initial x = 0;\n\
             if t >= 0 {\n\
               local b_0 = t + 1;\n",
    );
    for i in 1..m {
        let prev = i - 1;
        let _ = writeln!(src, "               local b_{i} = b_{prev} + 1;");
    }
    let last = m - 1;
    let _ = writeln!(
        src,
        "               if b_{last} < 0 {{ break; }};\n\
             }};\n\
             x' = x + 1;\n\
           }};\n\
           sim.x\n\
         }};\n"
    );
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), &src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);
    (parsed, resolved, typed, interner)
}

fn build_multi_expr_breaks_module(b: usize) -> CheckedModule {
    let mut src = String::with_capacity(b * 56 + 256);
    src.push_str(
        "many_brks(n: int) = {\n  local sim = loop t {\n    while t < n;\n    initial x = 0;\n",
    );
    for i in 0..b {
        let _ = writeln!(src, "    if t == -{i} - 1 {{ break; }};");
    }
    src.push_str("    x' = x + 1;\n  };\n  sim.x\n};\n");
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), &src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);
    (parsed, resolved, typed, interner)
}

fn build_lookback_beside_full_history() -> Result<(LoweredGenUnit, FuncId), Box<dyn Error>> {
    let src = r#"
run_two(steps: int) = {
  local walk = loop t {
    while t < steps;
    initial p = 1;
    initial walk::frames[-2].p = 0;
    p' = walk::frames[t - 2].p + 1;
  };
  local hist = loop s {
    while s < 4;
    initial q = 10;
    q' = q + 1;
  };
  local all_h = hist::frames;
  (walk.p, all_h)
};
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);
    let unit = lower_gen_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let sym = interner.get("run_two").ok_or("run_two interned")?;
    let fid = unit
        .module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .map(|(id, _)| id)
        .ok_or("run_two func id")?;
    Ok((unit, fid))
}

#[derive(Clone)]
enum BVal {
    Unit,
    Bool(bool),
    Int(i64),
    Atom(SymId),
    Tuple(Vec<BVal>),
    Array(Vec<BVal>),
    Map(BTreeMap<i64, BVal>),
    Record(Vec<(SymId, BVal)>),
}

impl BVal {
    fn as_int(&self) -> i64 {
        match *self {
            Self::Int(v) => v,
            _ => 0,
        }
    }
    fn as_bool(&self) -> bool {
        matches!(*self, Self::Bool(true))
    }
}

/// Pre-allocated Perceus-faithful ZIR VM executing `ArraySet` and `MapSet`
/// in-place on owned slots (`std::mem::take`) so `O(1)` ring buffers retain
/// zero per-step heap allocations across `T = 256 -> 2,048` iterations.
struct PerceusVm {
    env: Vec<BVal>,
    stack: Vec<(RegionId, usize)>,
}

impl PerceusVm {
    fn new(val_count: usize) -> Self {
        Self {
            env: vec![BVal::Unit; val_count],
            stack: Vec::with_capacity(16),
        }
    }

    fn run(&mut self, m: &ZirModule, fid: FuncId, arg0: i64) -> i64 {
        let Some(fdef) = m.funcs.get(fid) else {
            return -1;
        };
        if let Some(breg) = m.regions.get(fdef.body)
            && let Some(&p0) = breg.params.first()
        {
            self.env[p0.index()] = BVal::Int(arg0);
        }
        self.eval_region(m, fdef.body);
        let Some(breg) = m.regions.get(fdef.body) else {
            return -1;
        };
        match &self.env[breg.results[0].index()] {
            BVal::Tuple(xs) => xs.first().map_or(-1, BVal::as_int),
            other => other.as_int(),
        }
    }

    fn eval_region(&mut self, m: &ZirModule, root_rid: RegionId) {
        let base = self.stack.len();
        self.stack.push((root_rid, 0));
        while self.stack.len() > base {
            let Some((rid, idx)) = self.stack.pop() else {
                break;
            };
            let Some(reg) = m.regions.get(rid) else {
                continue;
            };
            if idx >= reg.nodes.len() {
                continue;
            }
            self.stack.push((rid, idx + 1));
            let nid = reg.nodes[idx];
            let Some(node) = m.nodes.get(nid) else {
                continue;
            };
            let ins = m.node_inputs(nid).unwrap_or(&[]);
            let outs = m.node_outputs(nid).unwrap_or(&[]);
            match node.kind {
                NodeKind::Const(cid) => {
                    let v = match m.const_val(cid) {
                        Some(ConstVal::Bool(b)) => BVal::Bool(*b),
                        Some(ConstVal::Int(n)) => BVal::Int(n.to_i64().unwrap_or(0)),
                        Some(ConstVal::Atom(s)) => BVal::Atom(*s),
                        _ => BVal::Unit,
                    };
                    self.env[outs[0].index()] = v;
                }
                NodeKind::Prim(op) => {
                    let v = self.exec_prim(op, ins);
                    self.env[outs[0].index()] = v;
                }
                NodeKind::Gamma { branches } => {
                    let pred = self.env[ins[0].index()].as_bool();
                    if let Some(brs) = m.gamma_branches(branches) {
                        let chosen = brs[usize::from(pred)];
                        if let Some(creg) = m.regions.get(chosen) {
                            for (&p, &iv) in creg.params.iter().zip(ins.iter().skip(1)) {
                                self.env[p.index()] = self.env[iv.index()].clone();
                            }
                            self.eval_region(m, chosen);
                            if let Some(creg2) = m.regions.get(chosen) {
                                for (&ov, &rv) in outs.iter().zip(creg2.results.iter()) {
                                    self.env[ov.index()] =
                                        std::mem::replace(&mut self.env[rv.index()], BVal::Unit);
                                }
                            }
                        }
                    }
                }
                NodeKind::Theta { body } => {
                    let Some(breg) = m.regions.get(body) else {
                        continue;
                    };
                    let params = breg.params.clone();
                    let results = breg.results.clone();
                    for (&p, &iv) in params.iter().zip(ins.iter()) {
                        self.env[p.index()] =
                            std::mem::replace(&mut self.env[iv.index()], BVal::Unit);
                    }
                    loop {
                        self.eval_region(m, body);
                        let cont = self.env[results[0].index()].as_bool();
                        if cont {
                            for (&p, &rv) in params.iter().zip(results.iter().skip(1)) {
                                if p != rv {
                                    self.env[p.index()] =
                                        std::mem::replace(&mut self.env[rv.index()], BVal::Unit);
                                }
                            }
                        } else {
                            for (&ov, &rv) in outs.iter().zip(results.iter().skip(1)) {
                                self.env[ov.index()] =
                                    std::mem::replace(&mut self.env[rv.index()], BVal::Unit);
                            }
                            break;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn exec_prim(&mut self, op: PrimOp, ins: &[ValueId]) -> BVal {
        match op {
            PrimOp::Add => {
                BVal::Int(self.env[ins[0].index()].as_int() + self.env[ins[1].index()].as_int())
            }
            PrimOp::Sub => {
                BVal::Int(self.env[ins[0].index()].as_int() - self.env[ins[1].index()].as_int())
            }
            PrimOp::Mod => {
                let d = self.env[ins[1].index()].as_int();
                BVal::Int(if d == 0 {
                    0
                } else {
                    self.env[ins[0].index()].as_int().rem_euclid(d)
                })
            }
            PrimOp::Lt => {
                BVal::Bool(self.env[ins[0].index()].as_int() < self.env[ins[1].index()].as_int())
            }
            PrimOp::Ge => {
                BVal::Bool(self.env[ins[0].index()].as_int() >= self.env[ins[1].index()].as_int())
            }
            PrimOp::And => {
                BVal::Bool(self.env[ins[0].index()].as_bool() && self.env[ins[1].index()].as_bool())
            }
            PrimOp::Not => BVal::Bool(!self.env[ins[0].index()].as_bool()),
            PrimOp::IsAnyAtom => BVal::Bool(matches!(self.env[ins[0].index()], BVal::Atom(_))),
            PrimOp::TupleMake => {
                BVal::Tuple(ins.iter().map(|&v| self.env[v.index()].clone()).collect())
            }
            PrimOp::ArrayMake => {
                BVal::Array(ins.iter().map(|&v| self.env[v.index()].clone()).collect())
            }
            PrimOp::ArrayGet => match &self.env[ins[0].index()] {
                BVal::Array(xs) => {
                    let i = usize::try_from(self.env[ins[1].index()].as_int().max(0)).unwrap_or(0);
                    xs.get(i).cloned().unwrap_or(BVal::Unit)
                }
                _ => BVal::Unit,
            },
            PrimOp::ArraySet => {
                let idx = usize::try_from(self.env[ins[1].index()].as_int().max(0)).unwrap_or(0);
                let val = self.env[ins[2].index()].clone();
                // Perceus in-place update when owning the linear slot!
                match std::mem::replace(&mut self.env[ins[0].index()], BVal::Unit) {
                    BVal::Array(mut xs) => {
                        if idx < xs.len() {
                            xs[idx] = val;
                        }
                        BVal::Array(xs)
                    }
                    other => other,
                }
            }
            PrimOp::RecordMake => {
                let mut fs = Vec::with_capacity(ins.len() / 2);
                for pair in ins.as_chunks::<2>().0 {
                    if let BVal::Atom(k) = self.env[pair[0].index()] {
                        fs.push((k, self.env[pair[1].index()].clone()));
                    }
                }
                BVal::Record(fs)
            }
            PrimOp::RecordGet(sym) => match &self.env[ins[0].index()] {
                BVal::Record(fs) => fs
                    .iter()
                    .find(|(k, _)| *k == sym)
                    .map_or(BVal::Unit, |(_, v)| v.clone()),
                _ => BVal::Unit,
            },
            PrimOp::MapMake => BVal::Map(BTreeMap::new()),
            PrimOp::MapSet => {
                let k = self.env[ins[1].index()].as_int();
                let v = self.env[ins[2].index()].clone();
                match std::mem::replace(&mut self.env[ins[0].index()], BVal::Unit) {
                    BVal::Map(mut m) => {
                        m.insert(k, v);
                        BVal::Map(m)
                    }
                    other => other,
                }
            }
            _ => BVal::Unit,
        }
    }
}

fn assert_report(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
) -> TestResult {
    eprintln!(
        "[gen_zir_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn zed_check_gen_zir_scaling_suite() -> TestResult {
    let rep_e2e = check_scaling(
        "gen_zir_e2e_lower_8_to_64",
        8,
        3,
        build_checked_gen_module,
        |(parsed, resolved, typed, interner)| {
            let res =
                lower_gen_unit_to_zir(&parsed.arena, &parsed.top_decls, resolved, typed, interner);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_report(
        &rep_e2e,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    let rep_glk_plan = check_scaling(
        "gen_zir_single_loop_glk_plan_16_to_128",
        16,
        3,
        build_single_loop_glk_module,
        |(parsed, _resolved, typed, interner)| {
            let mut out = None;
            if let Some(gp) = typed.gen_table().loops.values().next() {
                let tp = build_theta_plan_from_gen(&parsed.arena, typed, gp, interner);
                assert!(tp.is_ok());
                out = tp.ok();
            }
            assert!(out.is_some());
            black_box(out)
        },
    )?;
    assert_report(
        &rep_glk_plan,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    let rep_glk_e2e = check_scaling(
        "gen_zir_single_loop_glk_e2e_16_to_128",
        16,
        3,
        build_single_loop_glk_module,
        |(parsed, resolved, typed, interner)| {
            let res =
                lower_gen_unit_to_zir(&parsed.arena, &parsed.top_decls, resolved, typed, interner);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_report(
        &rep_glk_e2e,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // Fixed-lookback-2 loop (`T = 256 -> 2,048`) beside a 4-step full-history
    // `::frames` loop in the same function: `walk` MUST execute in `O(T)` work
    // with strictly `O(1)` retained memory (`bytes_large == bytes_small`)!
    let (ring_unit, ring_fid) = build_lookback_beside_full_history()?;
    let vlen = ring_unit.module.values.len();
    let rep_ring_o1 = check_scaling_fresh(
        "gen_zir_lookback_ring_o1_memory_256_to_2048",
        256,
        3,
        |steps| (PerceusVm::new(vlen), steps as i64),
        |(mut vm, steps)| {
            let ans = vm.run(&ring_unit.module, ring_fid, steps);
            assert_eq!(ans, (steps / 2) + 1);
            black_box(ans)
        },
    )?;
    eprintln!(
        "[gen_zir_scaling] {}: work={:.2}x ({}->{}) bytes=({}->{})",
        rep_ring_o1.name,
        rep_ring_o1.work_ratio,
        rep_ring_o1.work_small,
        rep_ring_o1.work_large,
        rep_ring_o1.bytes_small,
        rep_ring_o1.bytes_large,
    );
    rep_ring_o1.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_ring_o1.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(rep_ring_o1.work_ratio <= PREFERRED_RATIO);
    assert_eq!(
        rep_ring_o1.bytes_large, rep_ring_o1.bytes_small,
        "lookback-2 ring must retain exact O(1) heap bytes across T=256->2048"
    );

    // Nested-block prefix binding chain `m = 64 -> 512` before `break;` (`O(m)` backward closure).
    let rep_prefix_m = check_scaling(
        "gen_zir_prefix_chain_before_break_64_to_512",
        64,
        3,
        build_prefix_chain_break_module,
        |(parsed, resolved, typed, interner)| {
            let res =
                lower_gen_unit_to_zir(&parsed.arena, &parsed.top_decls, resolved, typed, interner);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_report(
        &rep_prefix_m,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // Expression `break;` site count `b = 32 -> 256` inside one loop (`O(b)` by-ref level map).
    let rep_breaks_b = check_scaling(
        "gen_zir_expr_break_sites_32_to_256",
        32,
        3,
        build_multi_expr_breaks_module,
        |(parsed, resolved, typed, interner)| {
            let res =
                lower_gen_unit_to_zir(&parsed.arena, &parsed.top_decls, resolved, typed, interner);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_report(
        &rep_breaks_b,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    let rep_zero = check_scaling(
        "gen_zir_zero_alloc_queries_4096_to_32768",
        4096,
        3,
        |n| {
            let (parsed, _resolved, typed, interner) = build_checked_gen_module(1);
            let gp = typed.gen_table().loops.values().next().cloned();
            let tp = gp
                .and_then(|g| build_theta_plan_from_gen(&parsed.arena, &typed, &g, &interner).ok());
            (tp, n)
        },
        |(tp, n)| {
            let mut acc = 0u64;
            if let Some(plan) = tp {
                for _ in 0..*n {
                    acc = acc.wrapping_add(u64::from(plan.max_checkpoint_level()));
                    acc = acc.wrapping_add(u64::from(plan.has_while_guards()));
                    acc = acc.wrapping_add(u64::from(plan.may_run_zero_steps()));
                }
            }
            black_box(acc)
        },
    )?;
    assert_report(
        &rep_zero,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    let neg = check_scaling(
        "gen_zir_quadratic_negative_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i.wrapping_mul(3) ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    match neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}
