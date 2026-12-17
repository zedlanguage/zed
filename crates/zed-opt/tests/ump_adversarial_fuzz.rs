//! UMP-6A: Deterministic Seeded Adversarial Differential + Forgery + Poisoned-Heap Fuzzer
//! for the Unified Memory Plan (`design/05-compilation-and-runtime/10-unified-memory-plan.md` §5).

#![forbid(unsafe_code)]

mod ump_fuzz_support;

use std::collections::BTreeMap;
use std::error::Error;

use ump_fuzz_support::{BuiltMod, Rng, arr_f, bool_f, gen_module_by_shape, i64_f, sp, tup2_f};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel as CodegenOpt, rt_owned};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Prim as KPrim, Term, TermArena, Value as KVal, eval_with_interner};
use zed_num::Int;
use zed_rt::{OwnedWord, PromotedWord, RtContext, RtError, RtHeap, Word};
use zed_verify::{
    Grade, build_memory_plan_cert, compute_memory_plan_cert_digest, verify_memory_plan_cert,
};
use zed_zir::{
    ConstVal, ModuleBuilder, NodeElisionPlan, ParamSpec, PrimOp, RegionElisionPlan, RegionKind,
    StaticCard, StaticMemoryPlan, StaticPlacement, plan_module_rc, plan_static_memory,
    validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn run_jit_checked(
    bm: &BuiltMod,
    rc: &zed_zir::ModuleRcPlan,
    opt_level: CodegenOpt,
    enable_proof_opts: bool,
) -> Result<String, Box<dyn Error>> {
    let cfg = JitConfig {
        opt_level,
        enable_proof_opts,
        atoms: bm.atoms,
    };
    let jit = JitModule::compile(&bm.module, rc, cfg)?;
    let mut ctx = RtContext::default();
    ctx.heap.set_assert_unique_poison(true);
    let entry = bm.module.entry.ok_or("missing entry")?;
    let elems: Vec<OwnedWord> = bm.input_arr.iter().map(|&n| OwnedWord::int(n)).collect();
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_pvec_owned(&refs)?;
    let arg2 = OwnedWord::int(5);
    let out = jit.call_func_owned(entry, &mut ctx, &[&arr, &arg2])?;
    let formatted = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    ctx.heap.release(arr)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak after JIT run");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "poisoned-heap Unique violation"
    );
    Ok(formatted)
}

#[test]
fn fuzz_500_rvsdg_modules_cert_and_jit_differential() -> TestRes {
    let mut rng = Rng::new(0x554D_5036_4100_0001);
    let mut jit_checked = 0usize;
    for i in 0..512 {
        let bm = gen_module_by_shape(i, &mut rng)?;
        validate_module(&bm.module)?;
        let rc = plan_module_rc(&bm.module)?;
        verify_rc_balance(&bm.module, &rc)?;
        let plan = plan_static_memory(&bm.module, &rc)?;
        let cert = build_memory_plan_cert(&bm.module, &bm.interner, &plan)?;
        let rep = verify_memory_plan_cert(&bm.module, &bm.interner, &rc, &plan, &cert)?;
        assert_eq!(rep.grade, Grade::Proved, "seed {i} failed certification");
        if bm.jit_runnable && i < 96 {
            let fast = run_jit_checked(&bm, &rc, CodegenOpt::Fast, false)?;
            let speed = run_jit_checked(&bm, &rc, CodegenOpt::Speed, true)?;
            assert_eq!(fast, speed, "JIT Fast vs Speed mismatch at seed {i}");
            jit_checked += 1;
        }
    }
    assert!(jit_checked >= 80);
    Ok(())
}

#[test]
fn fuzz_kernel_vs_jit_differential_oracle() -> TestRes {
    let mut rng = Rng::new(0x4B45_524E_454C_554D);
    for case in 0..64 {
        let a = (rng.range(40) as i64) - 20;
        let b = (rng.range(40) as i64) - 20;
        let c = (rng.range(10) as i64) + 1;

        let mut kit = Interner::new();
        let batoms = BuiltinAtoms::from_interner(&mut kit);
        let mut arena = TermArena::new();
        let ta = arena.alloc(Term::Lit(KVal::Int(Int::from(a))));
        let tb = arena.alloc(Term::Lit(KVal::Int(Int::from(b))));
        let tc = arena.alloc(Term::Lit(KVal::Int(Int::from(c))));
        let t2 = arena.alloc(Term::Lit(KVal::Int(Int::from(2))));
        let cmp = arena.alloc(Term::Prim {
            prim: KPrim::Gt,
            args: vec![ta, tb],
        });
        let sum = arena.alloc(Term::Prim {
            prim: KPrim::Add,
            args: vec![ta, tc],
        });
        let then_br = arena.alloc(Term::Prim {
            prim: KPrim::Mul,
            args: vec![sum, t2],
        });
        let diff = arena.alloc(Term::Prim {
            prim: KPrim::Sub,
            args: vec![tb, ta],
        });
        let else_br = arena.alloc(Term::Prim {
            prim: KPrim::Add,
            args: vec![diff, tc],
        });
        let root = arena.alloc(Term::If {
            cond: cmp,
            then_br,
            else_br,
        });
        let mut env = BTreeMap::new();
        let expected = match eval_with_interner(&arena, root, &mut env, batoms, &kit)? {
            KVal::Int(ref n) => format!("int:{n}"),
            other => return Err(format!("unexpected kernel value: {other:?}").into()),
        };

        let mut zit = Interner::new();
        let atoms = AtomTable::from_interner(&mut zit);
        let fm = zit.intern("main");
        let mut mb = ModuleBuilder::new();
        let pspecs = [ParamSpec::new(arr_f()), ParamSpec::new(i64_f())];
        let (fid, r0, _) = mb.begin_function(fm, &pspecs, true, sp())?;
        mb.set_entry(fid);
        let (_, za) = mb.emit_const(r0, ConstVal::Int(Int::from(a)), i64_f(), sp())?;
        let (_, zb) = mb.emit_const(r0, ConstVal::Int(Int::from(b)), i64_f(), sp())?;
        let (_, zc) = mb.emit_const(r0, ConstVal::Int(Int::from(c)), i64_f(), sp())?;
        let (_, z2) = mb.emit_const(r0, ConstVal::Int(Int::from(2)), i64_f(), sp())?;
        let (_, zcmp) = mb.emit_prim(r0, PrimOp::Gt, &[za, zb], bool_f(), sp())?;
        let (g0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, d0) = mb.emit_prim(g0, PrimOp::Sub, &[zb, za], i64_f(), sp())?;
        let (_, e0) = mb.emit_prim(g0, PrimOp::Add, &[d0, zc], i64_f(), sp())?;
        mb.set_region_results(g0, &[e0])?;
        let (g1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, s1) = mb.emit_prim(g1, PrimOp::Add, &[za, zc], i64_f(), sp())?;
        let (_, t1) = mb.emit_prim(g1, PrimOp::Mul, &[s1, z2], i64_f(), sp())?;
        mb.set_region_results(g1, &[t1])?;
        let (_, go) = mb.emit_gamma(r0, zcmp, &[], &[g0, g1], &[i64_f()], sp())?;
        let (_, tup) = mb.emit_prim(r0, PrimOp::TupleMake, &[go[0], zc], tup2_f(), sp())?;
        let (_, res) = mb.emit_prim(r0, PrimOp::TupleGet(0), &[tup], i64_f(), sp())?;
        mb.set_region_results(r0, &[res])?;
        let bm = BuiltMod {
            module: mb.finish(),
            interner: zit,
            atoms,
            jit_runnable: true,
            input_arr: vec![1],
        };
        let rc = plan_module_rc(&bm.module)?;
        let plan = plan_static_memory(&bm.module, &rc)?;
        let cert = build_memory_plan_cert(&bm.module, &bm.interner, &plan)?;
        let rep = verify_memory_plan_cert(&bm.module, &bm.interner, &rc, &plan, &cert)?;
        assert_eq!(rep.grade, Grade::Proved);
        assert_eq!(
            expected,
            run_jit_checked(&bm, &rc, CodegenOpt::Fast, false)?,
            "Fast {case}"
        );
        assert_eq!(
            expected,
            run_jit_checked(&bm, &rc, CodegenOpt::Speed, true)?,
            "Speed {case}"
        );
    }
    Ok(())
}

fn apply_forged_mutation(plan: &mut StaticMemoryPlan, kind: usize, rng: &mut Rng) -> bool {
    match kind % 7 {
        0 => {
            let cs: Vec<_> = plan
                .value_card
                .iter()
                .filter(|&(_, c)| *c != StaticCard::Unique)
                .map(|(v, _)| v)
                .collect();
            cs.get(rng.range(cs.len())).is_some_and(|&v| {
                plan.value_card.insert(v, StaticCard::Unique);
                true
            })
        }
        1 => {
            let cs: Vec<_> = plan
                .value_placement
                .iter()
                .filter(|&(_, p)| !p.is_stack_local())
                .map(|(v, _)| v)
                .collect();
            let reg = plan.region_elisions.iter().next().map(|(r, _)| r);
            if let (Some(&v), Some(enclosing_region)) = (cs.get(rng.range(cs.len())), reg) {
                plan.value_placement
                    .insert(v, StaticPlacement::StackLocal { enclosing_region });
                true
            } else {
                false
            }
        }
        2 => {
            let ns: Vec<_> = plan.node_elisions.iter().map(|(n, _)| n).collect();
            ns.get(rng.range(ns.len()))
                .and_then(|&n| plan.node_elisions.get_mut(n))
                .is_some_and(|el| {
                    match rng.range(7) {
                        0 if !el.elide_cow_check => el.elide_cow_check = true,
                        1 if !el.unconditional_reuse => el.unconditional_reuse = true,
                        2 if !el.unconditional_dismantle => el.unconditional_dismantle = true,
                        3 => el.unique_pre_drop_mask |= 1u64 << 61,
                        4 => el.shared_pre_drop_mask |= 1u64 << 61,
                        5 => el.unique_post_drop_mask |= 1u64 << 61,
                        _ => el.shared_post_drop_mask |= 1u64 << 61,
                    }
                    true
                })
        }
        3 => {
            let rs: Vec<_> = plan.region_elisions.iter().map(|(r, _)| r).collect();
            rs.get(rng.range(rs.len()))
                .and_then(|&r| plan.region_elisions.get_mut(r))
                .is_some_and(|re| {
                    match rng.range(4) {
                        0 => re.unique_entry_drop_mask |= 1u64 << 62,
                        1 => re.shared_entry_drop_mask |= 1u64 << 62,
                        2 => re.unique_exit_drop_mask |= 1u64 << 62,
                        _ => re.shared_exit_drop_mask |= 1u64 << 62,
                    }
                    true
                })
        }
        4 => {
            let fs: Vec<_> = plan
                .func_param_seeds
                .iter()
                .filter(|(_, v)| v.contains(&StaticCard::Scalar))
                .map(|(f, _)| f)
                .collect();
            fs.get(rng.range(fs.len()))
                .and_then(|&f| plan.func_param_seeds.get_mut(f))
                .is_some_and(|s| {
                    s.iter_mut()
                        .find(|c| **c == StaticCard::Scalar)
                        .is_some_and(|slot| {
                            *slot = StaticCard::Unique;
                            true
                        })
                })
        }
        5 => {
            let fs: Vec<_> = plan
                .func_return_cards
                .iter()
                .filter(|(_, v)| v.iter().any(|c| *c != StaticCard::Unique))
                .map(|(f, _)| f)
                .collect();
            fs.get(rng.range(fs.len()))
                .and_then(|&f| plan.func_return_cards.get_mut(f))
                .is_some_and(|s| {
                    s.iter_mut()
                        .find(|c| **c != StaticCard::Unique)
                        .is_some_and(|slot| {
                            *slot = StaticCard::Unique;
                            true
                        })
                })
        }
        _ => false,
    }
}

#[test]
fn fuzz_520_adversarial_cert_forgeries_rejected_fail_closed() -> TestRes {
    let mut rng = Rng::new(0xF026_E270_554D_5036);
    let mut rejected = 0usize;
    for m_idx in 0..13 {
        let bm = gen_module_by_shape(m_idx, &mut rng)?;
        let rc = plan_module_rc(&bm.module)?;
        let plan = plan_static_memory(&bm.module, &rc)?;
        let cert = build_memory_plan_cert(&bm.module, &bm.interner, &plan)?;
        assert_eq!(
            verify_memory_plan_cert(&bm.module, &bm.interner, &rc, &plan, &cert)?.grade,
            Grade::Proved
        );
        for trial in 0..40 {
            let kind = (m_idx + trial) % 7;
            if kind == 6 {
                let mut bc = cert.clone();
                let bd = Digest::from_bytes([(trial as u8).wrapping_add(1); Digest::LEN]);
                match trial % 3 {
                    0 => bc.module_digest = bd,
                    1 => bc.plan_digest = bd,
                    _ => bc.cert_digest = bd,
                }
                assert!(
                    verify_memory_plan_cert(&bm.module, &bm.interner, &rc, &plan, &bc).is_err()
                );
            } else {
                let mut fp = plan.clone();
                let fc = if apply_forged_mutation(&mut fp, kind, &mut rng) {
                    build_memory_plan_cert(&bm.module, &bm.interner, &fp)?
                } else {
                    let mut c = cert.clone();
                    c.cert_digest = Digest::from_bytes([0xEE; Digest::LEN]);
                    c
                };
                assert!(
                    verify_memory_plan_cert(&bm.module, &bm.interner, &rc, &fp, &fc).is_err(),
                    "FORGERY ACCEPTED m={m_idx} t={trial} k={kind}"
                );
            }
            rejected += 1;
        }
    }
    assert_eq!(rejected, 520);
    Ok(())
}

#[test]
fn fuzz_1024_poisoned_heap_stress_sequences() -> TestRes {
    let mut rng = Rng::new(0xDEAF_BEEF_CAFE_1024);
    for seq in 0..1024usize {
        let mut heap = RtHeap::new();
        heap.set_assert_unique_poison(true);
        let rq = if seq % 2 == 0 { 0 } else { 4 };
        heap.set_retire_quantum(rq);
        let mut live: Vec<OwnedWord> = Vec::new();
        let mut flats: Vec<Word> = Vec::new();
        let mut promoted: Vec<PromotedWord> = Vec::new();
        let mut probes = 0u64;
        for _ in 0..16 {
            match rng.range(8) {
                0 => live
                    .push(heap.alloc_rope_str_owned("ump_poisoned_heap_stress_leaf_payload_0123")?),
                1 => {
                    let a = OwnedWord::int(rng.range(99) as i64);
                    let b = OwnedWord::int(rng.range(99) as i64);
                    live.push(heap.alloc_tuple_owned(&[&a, &b])?);
                }
                2 => {
                    let (a, b, c) = (OwnedWord::int(1), OwnedWord::int(2), OwnedWord::int(3));
                    live.push(heap.alloc_array_owned(&[&a, &b, &c])?);
                }
                3 => {
                    let f = heap.alloc_flat_i64(&[10, 20, 30, 40], 4)?;
                    assert!(heap.assert_unique_inner(f)?);
                    flats.push(f);
                }
                4 if !live.is_empty() => {
                    let dup = heap.retain_owned(&live[rng.range(live.len())])?;
                    assert!(matches!(
                        heap.assert_unique_inner(dup.as_raw_word()),
                        Err(RtError::RefCount { .. })
                    ));
                    assert!(matches!(
                        heap.drop_unique_inner(dup.as_raw_word()),
                        Err(RtError::RefCount { .. })
                    ));
                    probes += 2;
                    heap.release(dup)?;
                }
                5 if !live.is_empty() => {
                    let item = live.swap_remove(rng.range(live.len()));
                    let raw = item.as_raw_word();
                    let pv = PromotedWord::promote(&mut heap, item)
                        .map_err(|(_, e)| format!("{e:?}"))?;
                    assert!(matches!(
                        heap.assert_unique_inner(raw),
                        Err(RtError::RefCount { .. })
                    ));
                    probes += 1;
                    promoted.push(pv);
                }
                6 if !live.is_empty() => {
                    let item = live.swap_remove(rng.range(live.len()));
                    assert!(heap.assert_unique_inner(item.as_raw_word())?);
                    heap.drop_unique_inner(item.into_raw_word())?;
                }
                7 if !flats.is_empty() => {
                    heap.drop_unique_inner(flats.swap_remove(rng.range(flats.len())))?;
                }
                _ => {}
            }
        }
        for item in live {
            heap.drop_unique_inner(item.into_raw_word())?;
        }
        for fw in flats {
            heap.drop_unique_inner(fw)?;
        }
        for pv in promoted {
            pv.release(&mut heap).map_err(|(_, e)| format!("{e:?}"))?;
        }
        if rq > 0 {
            let _ = heap.retire_heartbeat_step(None, true, 1024)?;
        }
        assert_eq!(heap.live_objects(), 0, "leak at seq {seq} (rq={rq})");
        assert_eq!(
            heap.unique_poison_trips(),
            probes,
            "missed trip at seq {seq}"
        );
    }
    Ok(())
}

#[test]
fn cross_language_blake3_commitment_vector() {
    let mut plan = StaticMemoryPlan::default();
    plan.value_card
        .insert(zed_zir::ValueId(0), StaticCard::Scalar);
    plan.value_card
        .insert(zed_zir::ValueId(1), StaticCard::Unique);
    plan.value_placement
        .insert(zed_zir::ValueId(0), StaticPlacement::Register);
    plan.value_placement
        .insert(zed_zir::ValueId(1), StaticPlacement::Heap);
    plan.node_elisions.insert(
        zed_zir::NodeId(0),
        NodeElisionPlan {
            elide_cow_check: true,
            ..NodeElisionPlan::default()
        },
    );
    plan.region_elisions
        .insert(zed_zir::RegionId(0), RegionElisionPlan::default());
    let pd = plan.digest();
    let cd = compute_memory_plan_cert_digest(Digest::ZERO, pd);
    assert_eq!(
        pd.to_string(),
        "384ab5dea733579b1a14527f331b9e0051e1b2dc49401f22eea0be66b85bc50b"
    );
    assert_eq!(
        cd.to_string(),
        "25746164996afc50af5da6ed9d9b9ff1ae67cd6d15015c1f5e0e844b33eb85ff"
    );
}
