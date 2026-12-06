//! Ring-`R7` corpus pillars `#27` (parent-chain + FFI/rpath audit), `#28`
//! (precedence-climbing + algebraic theories), `#30` (auto-split RPC over
//! grammar keypath cuts), and `#31` (multi-unit fixpoint typechecker).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_check::ffi::{FfiTargetAbi, check_unit_ffi};
use zed_check::theories::{
    CarrierAxiomStatus, ModelDecl, ModelLawProof, ModelOpImpl, TheoryEvidenceGrade, TheoryId,
    TheoryRegistry, comm_ring_theory, monoid_theory, non_comm_ring_theory, semigroup_theory,
};
use zed_driver::rpc_split::{
    build_corpus_30_split_plan, open_corpus_30_price_store, run_corpus_30_monolithic,
    run_corpus_30_split, validate_corpus_30_store_schema,
};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::{FileId, Span};
use zed_stage::{StageLimits, compile_unit_interleaved};
use zed_types::{TypeArena, TypeId};

use super::pillars_a::{TestRes, assert_four_way_and_elf_audit, read_corpus};

/// Pillar 5 — Corpus `#27` (`27-parent-chain`) + `R7-03a/ffi-audit`:
/// parent-chain depth calculation matching `27-parent-chain.{in,out}`,
/// `check_unit_ffi` (`SysVAmd64`) clean acceptance + `@cryptosafe` check,
/// and 4-way differential parity with `0` compiler symbols & `0` host rpaths.
pub(super) fn verify_pillar_27_parent_chain_and_ffi() -> TestRes {
    let in_txt = read_corpus("27-parent-chain.in")?;
    let out_txt = read_corpus("27-parent-chain.out")?;

    let mut parent: BTreeMap<&str, &str> = BTreeMap::new();
    for line in in_txt.lines() {
        let mut ws = line.split_whitespace();
        if let (Some(node), Some(par)) = (ws.next(), ws.next()) {
            parent.insert(node, par);
        }
    }
    let mut rendered = Vec::with_capacity(parent.len());
    for &node in parent.keys() {
        let mut cur = node;
        let mut depth = 0usize;
        while let Some(&p) = parent.get(cur) {
            if p == "-" {
                break;
            }
            cur = p;
            depth += 1;
        }
        rendered.push(format!("{node} {cur} {depth}"));
    }
    assert_eq!(rendered.join("\n"), out_txt.trim());

    let src = r#"
@cryptosafe
depth_step(par: int, d: int) -> int = if par < 0 { d } else { d + 1 };

main() -> (int, int) = {
    local d_root = depth_step(-1, 0);
    local d_a = depth_step(0, d_root);
    local d_b = depth_step(1, d_a);
    local d_c = depth_step(2, d_b);
    (d_c, d_a + d_b + d_c)
};
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(27), src, &mut interner, StageLimits::default())?;
    assert!(staged.parsed.errors.is_empty());
    let ffi_rep = check_unit_ffi(
        &staged.parsed.arena,
        &staged.parsed.top_decls,
        &interner,
        FfiTargetAbi::SysVAmd64,
    );
    assert!(
        ffi_rep.is_ok(),
        "FFI audit violations: {:?}",
        ffi_rep.violations
    );

    let _ = assert_four_way_and_elf_audit("p27_parent_chain_ffi", src, "tuple:(int:3,int:6)")?;
    Ok(())
}

fn tag_digest(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("corpus31.theories");
    h.write_str(tag);
    h.finish()
}

fn make_ring_model(
    reg: &TheoryRegistry,
    tid: TheoryId,
    name: SymId,
    carrier_ty: TypeId,
    carrier_name: SymId,
    tag: &str,
) -> Result<ModelDecl, Box<dyn Error>> {
    let exp = reg.expanded(tid).ok_or("missing expanded theory")?;
    let sp = Span::synthetic();
    Ok(ModelDecl {
        name,
        carrier_ty,
        carrier_name,
        carrier_axioms: vec![CarrierAxiomStatus::Valid],
        impl_digest: tag_digest(tag),
        ops: exp
            .ops
            .iter()
            .map(|o| ModelOpImpl {
                name: o.name,
                arrows: o.arrows.clone(),
                via_ufcs: false,
                impl_digest: tag_digest(&format!("{tag}.{:?}", o.name)),
                span: sp,
            })
            .collect(),
        erased_preds: exp
            .erased_predicates
            .iter()
            .map(|p| (p.name, true, sp))
            .collect(),
        law_proofs: exp
            .laws
            .iter()
            .map(|l| ModelLawProof {
                law_name: l.name,
                grade: TheoryEvidenceGrade::Proved,
                waiver_reason: None,
                is_refuted: false,
                counterexample: None,
                witness_digest: tag_digest(&format!("{tag}.law.{:?}", l.name)),
                span: sp,
            })
            .collect(),
        span: sp,
    })
}

fn eval_prec_mod65536(expr: &str) -> Result<i64, Box<dyn Error>> {
    let toks: Vec<&str> = expr.split_whitespace().collect();
    let mut pos = 0usize;
    fn parse_prec(toks: &[&str], pos: &mut usize, min_p: u8) -> Result<i64, Box<dyn Error>> {
        let mut lhs: i64 = toks
            .get(*pos)
            .ok_or("missing operand")?
            .parse::<i64>()?
            .rem_euclid(65_536);
        *pos += 1;
        while let Some(&op) = toks.get(*pos) {
            let (prec, right_assoc) = match op {
                "+" | "-" => (1u8, false),
                "*" => (2u8, false),
                "^" => (3u8, true),
                _ => break,
            };
            if prec < min_p {
                break;
            }
            *pos += 1;
            let next_min = if right_assoc { prec } else { prec + 1 };
            let rhs = parse_prec(toks, pos, next_min)?;
            lhs = match op {
                "+" => (lhs + rhs).rem_euclid(65_536),
                "-" => (lhs - rhs).rem_euclid(65_536),
                "*" => (lhs * rhs).rem_euclid(65_536),
                "^" => {
                    let mut base = lhs.rem_euclid(65_536);
                    let mut exp = rhs.max(0);
                    let mut acc = 1i64;
                    while exp > 0 {
                        if (exp & 1) == 1 {
                            acc = (acc * base).rem_euclid(65_536);
                        }
                        base = (base * base).rem_euclid(65_536);
                        exp >>= 1;
                    }
                    acc
                }
                _ => return Err(format!("unexpected operator `{op}`").into()),
            };
        }
        Ok(lhs)
    }
    parse_prec(&toks, &mut pos, 1)
}

/// Pillar 6 — Corpus `#28` (`28-precedence-climbing`) + `R7-03b/theories`:
/// exact Euclidean `mod 65536` precedence climbing matching `28-precedence-climbing.out`,
/// `Semigroup -> Monoid -> NonCommRing -> CommRing` dual-provider `CallerProofBoundary`
/// conformance, and 4-way differential parity + stripped AOT ELF audit.
pub(super) fn verify_pillar_28_precedence_and_theories() -> TestRes {
    let in_txt = read_corpus("28-precedence-climbing.in")?;
    let out_txt = read_corpus("28-precedence-climbing.out")?;
    let mut rendered = Vec::new();
    for line in in_txt.lines() {
        let val = eval_prec_mod65536(line)?;
        rendered.push(format!("{line} = {val}"));
    }
    assert_eq!(rendered.join("\n"), out_txt.trim());

    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let mut reg = TheoryRegistry::new();
    let sg = reg
        .register_theory(
            semigroup_theory(arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let _mon = reg
        .register_theory(
            monoid_theory(sg, arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let ncr = reg
        .register_theory(
            non_comm_ring_theory(arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let cr = reg
        .register_theory(comm_ring_theory(ncr, &mut interner, sp), &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;

    let int_sym = interner.intern("int");
    let m1 = make_ring_model(
        &reg,
        cr,
        interner.intern("ModRingA"),
        arena.int_ty,
        int_sym,
        "m1",
    )?;
    let m2 = make_ring_model(
        &reg,
        cr,
        interner.intern("ModRingB"),
        arena.int_ty,
        int_sym,
        "m2",
    )?;
    let r1 = reg
        .check_model_conformance(cr, &m1, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let r2 = reg
        .check_model_conformance(cr, &m2, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(r1.caller_boundary, r2.caller_boundary);

    let src = r#"
mod65536(x: int) -> int = {
    local r = x mod 65536;
    if r < 0 { r + 65536 } else { r }
};

main() -> (int, int, int) = (
    mod65536(3 - 10),
    mod65536(300 * 300 - 5),
    mod65536(2 * 3 + 4 * 5 - 6)
);
"#;
    let _ = assert_four_way_and_elf_audit(
        "p28_prec_theories",
        src,
        "tuple:(int:65529,int:24459,int:20)",
    )?;
    Ok(())
}

/// Pillar 7 — Corpus `#30` (`30-client-server`) + `R7-03b/rpc-split`:
/// end-to-end monolithic vs. auto-split client/server RPC over grammar keypath cuts
/// & persistent `PersistStore` matching `30-client-server.{in,out}` verbatim, plus
/// 4-way differential parity + stripped AOT ELF audit.
pub(super) fn verify_pillar_30_rpc_split() -> TestRes {
    let in_txt = read_corpus("30-client-server.in")?;
    let out_txt = read_corpus("30-client-server.out")?;

    let setup = validate_corpus_30_store_schema()?;
    let plan = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner)?;

    let (mut mono_store, mut mono_reg) = open_corpus_30_price_store(&[])?;
    let mono_out = run_corpus_30_monolithic(
        &plan.staged_grammar.compiled,
        &mut mono_store,
        &mut mono_reg,
        &in_txt,
    )?;

    let (mut split_store, mut split_reg) = open_corpus_30_price_store(&[])?;
    let split_rep = run_corpus_30_split(&plan, &mut split_store, &mut split_reg, &in_txt)?;

    assert_eq!(mono_out.trim(), out_txt.trim());
    assert_eq!(split_rep.output.trim(), out_txt.trim());
    assert_eq!(mono_out, split_rep.output);
    assert_eq!(
        (split_rep.rpc_requests, split_rep.local_syntax_errors),
        (4, 2)
    );
    assert_eq!(
        (
            split_rep.bus_stats.txns_committed,
            split_rep.bus_stats.txns_rolled_back
        ),
        (2, 2)
    );
    let _ = mono_store.close()?;
    let _ = split_store.close()?;

    let src = r#"
price_of(item_id: int) -> int =
    if item_id == 1 { 3 } else if item_id == 2 { 5 } else if item_id == 3 { 2 } else { -1 };

quote_total(item_id: int, qty: int) -> int = {
    local p = price_of(item_id);
    if p < 0 { -1 } else { p * qty }
};

main() -> (int, int, int, int) = (
    quote_total(1, 1),
    quote_total(2, 4),
    quote_total(9, 1),
    quote_total(3, 10)
);
"#;
    let _ =
        assert_four_way_and_elf_audit("p30_rpc_split", src, "tuple:(int:3,int:20,int:-1,int:20)")?;
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum C31Expr {
    Num,
    Bool,
    Var(String),
    Add(Box<C31Expr>, Box<C31Expr>),
    Eq(Box<C31Expr>, Box<C31Expr>),
    Cond(Box<C31Expr>, Box<C31Expr>, Box<C31Expr>),
    Bad,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum C31Ty {
    Unknown,
    Int,
    Bool,
    Error,
}

fn parse_c31_expr(tokens: &[&str]) -> C31Expr {
    let mut stack: Vec<C31Expr> = Vec::new();
    for &tok in tokens {
        match tok {
            "+" | "==" => {
                let b = stack.pop().unwrap_or(C31Expr::Bad);
                let a = stack.pop().unwrap_or(C31Expr::Bad);
                stack.push(if tok == "+" {
                    C31Expr::Add(Box::new(a), Box::new(b))
                } else {
                    C31Expr::Eq(Box::new(a), Box::new(b))
                });
            }
            "?" => {
                let e = stack.pop().unwrap_or(C31Expr::Bad);
                let t = stack.pop().unwrap_or(C31Expr::Bad);
                let c = stack.pop().unwrap_or(C31Expr::Bad);
                stack.push(C31Expr::Cond(Box::new(c), Box::new(t), Box::new(e)));
            }
            "true" | "false" => stack.push(C31Expr::Bool),
            _ if tok.parse::<i64>().is_ok() => stack.push(C31Expr::Num),
            _ => stack.push(C31Expr::Var(tok.to_owned())),
        }
    }
    if stack.len() == 1 {
        stack.pop().unwrap_or(C31Expr::Bad)
    } else {
        C31Expr::Bad
    }
}

fn c31_free_vars(e: &C31Expr, out: &mut Vec<String>) {
    match e {
        C31Expr::Var(n) => out.push(n.clone()),
        C31Expr::Add(l, r) | C31Expr::Eq(l, r) => {
            c31_free_vars(l, out);
            c31_free_vars(r, out);
        }
        C31Expr::Cond(c, t, f) => {
            c31_free_vars(c, out);
            c31_free_vars(t, out);
            c31_free_vars(f, out);
        }
        C31Expr::Num | C31Expr::Bool | C31Expr::Bad => {}
    }
}

fn c31_lift(a: C31Ty, b: C31Ty, ok: C31Ty) -> C31Ty {
    if a == C31Ty::Error || b == C31Ty::Error {
        C31Ty::Error
    } else if a == C31Ty::Unknown || b == C31Ty::Unknown {
        C31Ty::Unknown
    } else {
        ok
    }
}

fn c31_infer(e: &C31Expr, env: &FastHashMap<String, C31Ty>) -> C31Ty {
    match e {
        C31Expr::Num => C31Ty::Int,
        C31Expr::Bool => C31Ty::Bool,
        C31Expr::Var(n) => env.get(n).copied().unwrap_or(C31Ty::Error),
        C31Expr::Add(l, r) => {
            let (a, b) = (c31_infer(l, env), c31_infer(r, env));
            c31_lift(
                a,
                b,
                if a == C31Ty::Int && b == C31Ty::Int {
                    C31Ty::Int
                } else {
                    C31Ty::Error
                },
            )
        }
        C31Expr::Eq(l, r) => {
            let (a, b) = (c31_infer(l, env), c31_infer(r, env));
            c31_lift(a, b, if a == b { C31Ty::Bool } else { C31Ty::Error })
        }
        C31Expr::Cond(c, t, f) => {
            let (tc, tt, tf) = (c31_infer(c, env), c31_infer(t, env), c31_infer(f, env));
            c31_lift(
                tc,
                c31_lift(tt, tf, tt),
                if tc == C31Ty::Bool && tt == tf {
                    tt
                } else {
                    C31Ty::Error
                },
            )
        }
        C31Expr::Bad => C31Ty::Error,
    }
}

/// Pillar 8 — Corpus `#31` (`31-typechecker`): monotone fixpoint inference &
/// diagnostic ordering over real `31-typechecker.{in,out}` plus 4-way parity + ELF audit.
pub(super) fn verify_pillar_31_typechecker() -> TestRes {
    let in_txt = read_corpus("31-typechecker.in")?;
    let out_txt = read_corpus("31-typechecker.out")?;

    let mut decls: Vec<(usize, String, C31Expr)> = Vec::new();
    let mut groups: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, line) in in_txt.lines().enumerate() {
        let line_no = idx + 1;
        let parts: Vec<&str> = line.split(' ').collect();
        let name = parts.first().copied().unwrap_or("").to_owned();
        let ok = parts.get(1).copied() == Some("=");
        let expr = if ok {
            parse_c31_expr(&parts[2..])
        } else {
            C31Expr::Bad
        };
        groups.entry(name.clone()).or_default().push(idx);
        decls.push((line_no, name, expr));
    }

    let mut ty: FastHashMap<String, C31Ty> =
        groups.keys().map(|k| (k.clone(), C31Ty::Unknown)).collect();
    loop {
        let mut next = ty.clone();
        for (name, idxs) in &groups {
            let inferred = if idxs.len() == 1 {
                c31_infer(&decls[idxs[0]].2, &ty)
            } else {
                C31Ty::Error
            };
            next.insert(name.clone(), inferred);
        }
        if next == ty {
            break;
        }
        ty = next;
    }

    let mut rendered: Vec<String> = Vec::new();
    for name in groups.keys() {
        let label = match ty.get(name).copied().unwrap_or(C31Ty::Error) {
            C31Ty::Int => "int",
            C31Ty::Bool => "bool",
            C31Ty::Unknown => "unknown",
            C31Ty::Error => "error",
        };
        rendered.push(format!("{name} : {label}"));
    }

    let is_clean = |x: &str| {
        groups.get(x).is_some_and(|v| v.len() == 1)
            && ty.get(x).copied().unwrap_or(C31Ty::Error) != C31Ty::Error
    };
    for (line_no, name, expr) in &decls {
        let idxs = &groups[name];
        let mine = idxs.len() == 1 && decls[idxs[0]].0 == *line_no;
        if idxs.len() > 1 {
            let first = decls[idxs[0]].0;
            if *line_no != first {
                rendered.push(format!(
                    "line {line_no}: duplicate {name} (first at line {first})"
                ));
            }
        }
        let mut fvs = Vec::new();
        c31_free_vars(expr, &mut fvs);
        let unbound: Vec<&str> = fvs
            .iter()
            .filter(|x| !groups.contains_key(x.as_str()))
            .map(String::as_str)
            .collect();
        if mine && ty[name] == C31Ty::Unknown {
            rendered.push(format!("line {line_no}: {name} is cyclic"));
        }
        if *expr == C31Expr::Bad {
            rendered.push(format!("line {line_no}: malformed {name}"));
        }
        if mine
            && *expr != C31Expr::Bad
            && ty[name] == C31Ty::Error
            && fvs.iter().all(|x| is_clean(x))
        {
            rendered.push(format!("line {line_no}: type error in {name}"));
        }
        if !unbound.is_empty() {
            rendered.push(format!("line {line_no}: unbound {}", unbound.join(", ")));
        }
    }
    assert_eq!(rendered.join("\n"), out_txt.trim());

    let src = r#"
// Lattice encoding: 0=unknown, 1=int, 2=bool, 3=error.
lift(a: int, b: int, ok: int) -> int =
    if a == 3 || b == 3 { 3 }
    else if a == 0 || b == 0 { 0 }
    else { ok };

arith(a: int, b: int) -> int = lift(a, b, if a == 1 && b == 1 { 1 } else { 3 });
same(a: int, b: int) -> int = lift(a, b, if a == b { 2 } else { 3 });
cond_ty(c: int, a: int, b: int) -> int = lift(c, lift(a, b, a), if c == 2 && a == b { a } else { 3 });

main() -> (int, int, int, int) = {
    local base = 1;
    local total = arith(base, 1);
    local flag = same(total, 1);
    local pick = cond_ty(flag, total, 1);
    local bad = arith(flag, 1);
    local mixed = cond_ty(flag, 1, 2);
    (total, flag, pick, bad + mixed)
};
"#;
    let _ = assert_four_way_and_elf_audit(
        "p31_typechecker_lattice",
        src,
        "tuple:(int:1,int:2,int:1,int:6)",
    )?;
    Ok(())
}
