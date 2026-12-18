//! Direct graph controls for failures, pthread execution, and oracle mutation.
#![forbid(unsafe_code)]
use std::{error::Error, fs, process::Command};
use zed_codegen::{
    AtomTable,
    gpu::{GpuTarget, compile_gpu, lower_gpu},
    mlir::{compile_mlir, lower_mlir, with_temporary_artifact},
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ForkMode, JoinMode, ModuleBuilder, ParForkEmitSpec, RegionKind,
    WorkQuantum, ZirModule, ZirType,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;
fn fork(mode: ForkMode, first: i64) -> Res<(ZirModule, Interner, AtomTable)> {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let span = Span::synthetic();
    let (id, r, _) = b.begin_function(names.intern("entry"), &[], true, span)?;
    b.set_entry(id);
    let guard = if mode == ForkMode::Guarded {
        Some(
            b.emit_const(
                r,
                ConstVal::Bool(true),
                EdgeFact::typed(ZirType::Bool),
                span,
            )?
            .1,
        )
    } else {
        None
    };
    let mut arms = Vec::new();
    let ty = EdgeFact::typed(ZirType::Int);
    for x in [first, 9] {
        let (arm, argv) = b.create_region(
            RegionKind::ParForkBranch,
            &[zed_zir::ParamSpec::new(ty.clone())],
        )?;
        let (_, v) = b.emit_const(arm, ConstVal::Int(Int::from(x)), ty.clone(), span)?;
        let (_, sum) = b.emit_prim(arm, zed_zir::PrimOp::Add, &[v, argv[0]], ty.clone(), span)?;
        b.set_region_results(arm, &[sum])?;
        arms.push(arm);
    }
    let (_, zero) = b.emit_const(r, ConstVal::Int(Int::from(0)), ty.clone(), span)?;
    let (_, vs) = b.emit_par_fork(
        r,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: mode,
            spec_arm_mask: 0,
            guard,
            forwarded_inputs: &[zero],
            branches: &arms,
            branch_quanta: vec![WorkQuantum::ZERO; 2],
            out_facts: &[ty.clone(), ty.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        span,
    )?;
    let (_, v) = b.emit_prim(r, zed_zir::PrimOp::Add, &vs, ty, span)?;
    b.set_region_results(r, &[v])?;
    Ok((b.finish(), names, atoms))
}
fn has_tool(bin: &str) -> bool {
    Command::new(bin)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}
fn has_mlir_toolchain() -> bool {
    has_tool("mlir-opt") && has_tool("mlir-translate") && has_tool("clang")
}
fn has_gpu_toolchain(target: GpuTarget) -> bool {
    match target {
        GpuTarget::Spirv => has_tool("glslc") && has_tool("spirv-val"),
        GpuTarget::Cuda => has_tool("nvcc") && has_mlir_toolchain(),
    }
}
fn scheme() -> Result<Vec<u8>, String> {
    Ok(include_bytes!("../src/gpu/ozaki2.cert").to_vec())
}
#[test]
fn forks_execute_and_perturbation_breaks_parity() -> Res {
    with_temporary_artifact(|output| {
        for mode in [ForkMode::Always, ForkMode::Inline, ForkMode::Guarded] {
            for (first, expected) in [(8, "17"), (10, "19")] {
                let (z, n, a) = fork(mode, first)?;
                let mlir = lower_mlir(&z, true)?;
                assert!(mlir.contains("func.call @fork"));
                for t in [GpuTarget::Cuda, GpuTarget::Spirv] {
                    let gpu_ir = lower_gpu(&z, &n, a, t, true, scheme)?;
                    assert!(!gpu_ir.is_empty());
                }
                for target in [None, Some(GpuTarget::Cuda), Some(GpuTarget::Spirv)] {
                    if let Some(t) = target {
                        if !has_gpu_toolchain(t) {
                            continue;
                        }
                        compile_gpu(&z, &n, a, t, true, output, scheme)?;
                    } else {
                        if !has_mlir_toolchain() {
                            continue;
                        }
                        compile_mlir(&z, &n, a, true, output)?;
                        if has_tool("llvm-readelf") {
                            let symbols = Command::new("llvm-readelf")
                                .args(["--dyn-syms", "--wide"])
                                .arg(output)
                                .output()?;
                            assert!(symbols.status.success());
                            let symbols = String::from_utf8(symbols.stdout)?;
                            assert_eq!(
                                symbols.contains("pthread_create"),
                                mode != ForkMode::Inline
                            );
                            assert_eq!(symbols.contains("pthread_join"), mode != ForkMode::Inline);
                        }
                    }
                    if target == Some(GpuTarget::Spirv) {
                        assert!(fs::read(output)?.starts_with(&[3, 2, 35, 7]));
                        continue;
                    }
                    let result = Command::new(output).output()?;
                    assert!(result.status.success());
                    let value = String::from_utf8(result.stdout)?;
                    assert_eq!(value.trim(), expected);
                    assert_eq!(value.trim() == "17", first == 8);
                }
            }
        }
        Ok(())
    })
}
#[test]
fn rejected_certificate_and_graph_preserve_artifacts() -> Res {
    let (mut z, n, a) = fork(ForkMode::Inline, 1)?;
    with_temporary_artifact(|path| {
        fs::write(path, "prior artifact")?;
        for t in [GpuTarget::Cuda, GpuTarget::Spirv] {
            assert!(compile_gpu(&z, &n, a, t, false, path, || Err("tampered".into())).is_err());
            let mut cert = scheme().map_err(std::io::Error::other)?;
            cert.pop();
            assert!(compile_gpu(&z, &n, a, t, false, path, || Ok(cert)).is_err());
            assert_eq!(fs::read(path)?, b"prior artifact");
        }
        z.nodes
            .get_mut(zed_zir::NodeId(0))
            .ok_or("missing node")?
            .kind = zed_zir::NodeKind::PortCall {
            port: n.get("entry").ok_or("sym")?,
            op: zed_zir::PortOp::Read,
        };
        assert!(lower_mlir(&z, false).is_err());
        assert!(lower_gpu(&z, &n, a, GpuTarget::Cuda, false, scheme).is_err());
        z.entry = None;
        assert!(lower_mlir(&z, false).is_err());
        Ok(())
    })
}

#[test]
fn carrier_operations_and_sqrt_provenance() -> Res {
    use zed_num::{CanonF32, CanonF64};
    use zed_zir::{ApplyTarget, IntrinsicId, ParamSpec, PrimOp as P, ZirType as T};
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let span = Span::synthetic();
    let f64_fact = EdgeFact::typed(T::F64);
    let (sqrt, body, _) = b.begin_function(
        names.intern("root"),
        &[ParamSpec::new(f64_fact.clone())],
        false,
        span,
    )?;
    let (_, param) = b.emit_load_param(body, 0, f64_fact.clone(), span)?;
    b.emit_return(body, &[param], span)?;
    b.set_region_results(body, &[param])?;
    b.record_intrinsic(sqrt, IntrinsicId::MathSqrt);
    let (fid, body, _) = b.begin_function(names.intern("main"), &[], true, span)?;
    b.set_entry(fid);
    let field = names.intern("x");
    let idx = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(T::Int),
            span,
        )?
        .1;
    let f = b
        .emit_const(
            body,
            ConstVal::F32(CanonF32::new(1.25)),
            EdgeFact::typed(T::F32),
            span,
        )?
        .1;
    let minus = b
        .emit_const(
            body,
            ConstVal::F64(CanonF64::new(-1.0)),
            f64_fact.clone(),
            span,
        )?
        .1;
    let (nid, nan) = b.emit_apply(body, ApplyTarget::Direct(sqrt), &[minus], &[f64_fact], span)?;
    let unit = b
        .emit_const(body, ConstVal::Unit, EdgeFact::typed(T::Unit), span)?
        .1;
    let key = b
        .emit_const(
            body,
            ConstVal::Atom(field),
            EdgeFact::typed(T::Atom(Some(field))),
            span,
        )?
        .1;
    let record = EdgeFact::typed(T::Record(vec![(field, T::F32)]));
    let rec = b
        .emit_prim(body, P::RecordMake, &[key, f], record.clone(), span)?
        .1;
    let rec = b
        .emit_prim(body, P::RecordWith(field), &[rec, f], record, span)?
        .1;
    let fieldval = b
        .emit_prim(
            body,
            P::RecordGet(field),
            &[rec],
            EdgeFact::typed(T::F32),
            span,
        )?
        .1;
    let arr = EdgeFact::typed(T::Array(Box::new(T::F32)));
    let singleton = b.emit_prim(body, P::ArrayMake, &[f], arr.clone(), span)?.1;
    let pair = b
        .emit_prim(
            body,
            P::ArrayPush,
            &[singleton, fieldval],
            arr.clone(),
            span,
        )?
        .1;
    let triple = b
        .emit_prim(body, P::ArrayConcat, &[pair, singleton], arr.clone(), span)?
        .1;
    let edited = b
        .emit_prim(body, P::ArraySet, &[triple, idx, f], arr, span)?
        .1;
    let equal = b
        .emit_prim(
            body,
            P::Eq,
            &[triple, edited],
            EdgeFact::typed(T::Bool),
            span,
        )?
        .1;
    let got = b
        .emit_prim(
            body,
            P::ArrayGet,
            &[edited, idx],
            EdgeFact::typed(T::F32),
            span,
        )?
        .1;
    let out = b
        .emit_prim(
            body,
            P::TupleMake,
            &[equal, got, unit, nan[0]],
            EdgeFact::typed(T::Tuple(vec![T::Bool, T::F32, T::Unit, T::F64])),
            span,
        )?
        .1;
    b.set_region_results(body, &[out])?;
    let z = b.finish();
    let mlir = lower_mlir(&z, true)?;
    assert!(!mlir.is_empty());
    for t in [GpuTarget::Spirv, GpuTarget::Cuda] {
        let gpu_ir = lower_gpu(&z, &names, atoms, t, true, scheme)?;
        assert!(!gpu_ir.is_empty());
    }
    with_temporary_artifact(|path| {
        for target in [Some(GpuTarget::Spirv), Some(GpuTarget::Cuda), None] {
            if let Some(target) = target {
                if !has_gpu_toolchain(target) {
                    continue;
                }
                compile_gpu(&z, &names, atoms, target, true, path, scheme)?;
            } else {
                if !has_mlir_toolchain() {
                    continue;
                }
                compile_mlir(&z, &names, atoms, true, path)?;
            }
            if target != Some(GpuTarget::Spirv) {
                let out = Command::new(path).output()?;
                assert!(out.status.success());
                assert_eq!(
                    String::from_utf8(out.stdout)?.trim(),
                    "(true, 1.25, (), NaN)"
                );
                let trace = String::from_utf8(out.stderr)?;
                assert!(
                    trace.contains(&format!("function=main NodeId={} operation=Sqrt", nid.0)),
                    "{trace}"
                );
            }
        }
        Ok(())
    })
}

#[test]
fn invalid_carriers_and_interfaces_are_rejected() -> Res {
    let (mut z, names, atoms) = fork(ForkMode::Inline, 1)?;
    let original = z.clone();
    let entry = z.entry.ok_or("entry")?;
    z.cryptosafe_funcs.push(entry);
    assert!(lower_mlir(&z, false).is_err());
    z = original.clone();
    z.node_spans.pop();
    assert!(lower_mlir(&z, false).is_err());
    // GPU compute strictly rejects string literals while host MLIR accepts them.
    {
        let mut zg = original.clone();
        let idx = zg.consts.iter_enumerated().next().ok_or("const")?.0;
        *zg.consts.get_mut(idx).ok_or("const")? = ConstVal::Str("abc".into());
        assert!(lower_gpu(&zg, &names, atoms, GpuTarget::Cuda, false, scheme).is_err());
        assert!(lower_mlir(&zg, false).is_ok());
    }
    for bad in [
        ConstVal::Rat(zed_num::Rat::from_int(Int::from(1))),
        ConstVal::Int(Int::from(i128::MAX)),
    ] {
        let mut z = original.clone();
        let idx = z.consts.iter_enumerated().next().ok_or("const")?.0;
        *z.consts.get_mut(idx).ok_or("const")? = bad;
        assert!(lower_mlir(&z, true).is_err());
    }
    Ok(())
}

#[test]
fn handlers_and_scalar_operations_execute_on_both_targets() -> Res {
    use zed_zir::{ElseArm, ParamSpec, PrimOp as P};
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let span = Span::synthetic();
    let (id, root, _) = b.begin_function(names.intern("main"), &[], true, span)?;
    b.set_entry(id);
    let int = EdgeFact::typed(ZirType::Int);
    let boolean = EdgeFact::typed(ZirType::Bool);
    let atom = names.intern("missing");
    let (body, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let value = b
        .emit_const(
            body,
            ConstVal::Atom(atom),
            EdgeFact::typed(ZirType::Atom(Some(atom))),
            span,
        )?
        .1;
    b.set_region_results(body, &[value])?;
    let mut regions = Vec::new();
    for val in [7, 42] {
        let (r, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
        )?;
        let v = b
            .emit_const(r, ConstVal::Int(Int::from(val)), int.clone(), span)?
            .1;
        b.set_region_results(r, &[v])?;
        regions.push(r);
    }
    let arms = [ElseArm {
        atom: names.intern("other"),
        handler: regions[0],
    }];
    let (_, result) = b.emit_else_handle(
        root,
        body,
        &arms,
        Some(regions[1]),
        &[],
        std::slice::from_ref(&int),
        span,
    )?;
    let x = result[0];
    let y = b
        .emit_const(root, ConstVal::Int(Int::from(5)), int.clone(), span)?
        .1;
    let mut values = Vec::new();
    for op in [P::Lt, P::Le, P::Ge, P::Gt, P::Ne] {
        values.push(b.emit_prim(root, op, &[x, y], boolean.clone(), span)?.1);
    }
    for op in [P::Xor, P::Or, P::And] {
        values.push(
            b.emit_prim(root, op, &[values[0], values[2]], boolean.clone(), span)?
                .1,
        );
    }
    values.push(b.emit_prim(root, P::Not, &[values[0]], boolean, span)?.1);
    let mut tys = vec![ZirType::Bool; values.len()];
    for (op, ins, t) in [
        (P::Mod, vec![x, y], ZirType::Int),
        (P::Neg, vec![y], ZirType::Int),
        (P::Abs, vec![y], ZirType::Int),
        (P::CastToF32, vec![x], ZirType::F32),
        (P::CastToF64, vec![y], ZirType::F64),
    ] {
        values.push(
            b.emit_prim(root, op, &ins, EdgeFact::typed(t.clone()), span)?
                .1,
        );
        tys.push(t);
    }
    let k = b
        .emit_const(
            root,
            ConstVal::Atom(atom),
            EdgeFact::typed(ZirType::Atom(None)),
            span,
        )?
        .1;
    let pair = b
        .emit_prim(
            root,
            P::TupleMake,
            &[k],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Atom(None)])),
            span,
        )?
        .1;
    let item = b
        .emit_prim(
            root,
            P::TupleGet(0),
            &[pair],
            EdgeFact::typed(ZirType::Atom(None)),
            span,
        )?
        .1;
    for op in [P::IsAnyAtom, P::AtomIs(atom)] {
        values.push(
            b.emit_prim(root, op, &[item], EdgeFact::typed(ZirType::Bool), span)?
                .1,
        );
        tys.push(ZirType::Bool);
    }
    let tuple = b
        .emit_prim(
            root,
            P::TupleMake,
            &values,
            EdgeFact::typed(ZirType::Tuple(tys)),
            span,
        )?
        .1;
    b.set_region_results(root, &[tuple])?;
    let z = b.finish();
    let mlir = lower_mlir(&z, true)?;
    assert!(!mlir.is_empty());
    for t in [GpuTarget::Cuda, GpuTarget::Spirv] {
        let gpu_ir = lower_gpu(&z, &names, atoms, t, true, scheme)?;
        assert!(!gpu_ir.is_empty());
    }
    with_temporary_artifact(|path| {
        for target in [None, Some(GpuTarget::Cuda), Some(GpuTarget::Spirv)] {
            if let Some(t) = target {
                if !has_gpu_toolchain(t) {
                    continue;
                }
                compile_gpu(&z, &names, atoms, t, true, path, scheme)?;
            } else {
                if !has_mlir_toolchain() {
                    continue;
                }
                compile_mlir(&z, &names, atoms, true, path)?;
            }
            if target != Some(GpuTarget::Spirv) {
                let output = Command::new(path).output()?;
                assert!(output.status.success());
                assert_eq!(
                    String::from_utf8(output.stdout)?.trim(),
                    "(false, false, true, true, true, true, true, false, true, 2, -5, 5, 42, 5, true, true)"
                );
            }
        }
        Ok(())
    })
}

#[test]
fn only_nullary_single_result_entry_points_are_executable() -> Res {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let ty = EdgeFact::typed(ZirType::Int);
    let (fid, r, inputs) = b.begin_function(
        names.intern("entry"),
        &[zed_zir::ParamSpec::new(ty)],
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    b.set_region_results(r, &inputs)?;
    let mut z = b.finish();
    assert!(
        lower_mlir(&z, false)
            .unwrap_err()
            .to_string()
            .contains("entry requires")
    );
    z.regions.get_mut(r).ok_or("region")?.results.clear();
    assert!(
        lower_mlir(&z, false)
            .unwrap_err()
            .to_string()
            .contains("one function result")
    );
    Ok(())
}

#[test]
fn invalid_intrinsic_signatures_and_multi_result_calls_are_rejected() -> Res {
    use zed_zir::{ApplyTarget, IntrinsicId};
    for outputs in [1, 2] {
        let mut names = Interner::new();
        let mut b = ModuleBuilder::new();
        let span = Span::synthetic();
        let ty = EdgeFact::typed(ZirType::Int);
        let (id, r, _) = b.begin_function(names.intern("main"), &[], true, span)?;
        b.set_entry(id);
        let (callee, body, _) = b.begin_function(names.intern("callee"), &[], false, span)?;
        let value = b
            .emit_const(body, ConstVal::Int(Int::from(2)), ty.clone(), span)?
            .1;
        b.set_region_results(body, &vec![value; outputs])?;
        if outputs == 1 {
            b.record_intrinsic(callee, IntrinsicId::MathSqrt);
        }
        let (_, values) = b.emit_apply(
            r,
            ApplyTarget::Direct(callee),
            &[],
            &vec![ty; outputs],
            span,
        )?;
        b.set_region_results(r, &values[..1])?;
        let err = lower_mlir(&b.finish(), true).unwrap_err().to_string();
        assert!(
            err.contains(if outputs == 1 {
                "invalid sqrt signature"
            } else {
                "expected one call result"
            }),
            "{err}"
        );
    }
    Ok(())
}

#[test]
fn device_frame_limit_is_checked_before_source_emission() -> Res {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let ty = EdgeFact::typed(ZirType::Int);
    let sp = Span::synthetic();
    let (entry, r, _) = b.begin_function(names.intern("main"), &[], true, sp)?;
    b.set_entry(entry);
    let (_, v) = b.emit_const(r, ConstVal::Int(Int::from(1)), ty.clone(), sp)?;
    b.set_region_results(r, &[v])?;
    // A long tensor constructor uses one independent result per element store.
    let (_, arr) = b.emit_prim(
        r,
        zed_zir::PrimOp::ArrayMake,
        &vec![v; 65537],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
        sp,
    )?;
    b.set_region_results(r, &[arr])?;
    let err = lower_gpu(&b.finish(), &names, atoms, GpuTarget::Cuda, false, scheme).unwrap_err();
    assert!(
        err.to_string().contains("device register frame limit"),
        "{err}"
    );
    Ok(())
}

#[test]
fn utf8_strings_bytes_ranges_and_cli_ports_execute_in_mlir() -> Res {
    use zed_num::{CanonF32, CanonF64};
    use zed_zir::{IntrinsicId, ParamSpec, PortOp, PrimOp as P, ZirType as T};

    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let sp = Span::synthetic();
    let t_int = EdgeFact::typed(T::Int);
    let t_str = EdgeFact::typed(T::Str);
    let t_bytes = EdgeFact::typed(T::Bytes);
    let t_bool = EdgeFact::typed(T::Bool);
    let t_unit = EdgeFact::typed(T::Unit);

    // Build a MainArgs entry exercising all bounded UTF-8 string, Bytes, Range,
    // bitwise, cast, AtomWrap/Tag/Payload, TargetHasIntrinsic, and stdout push paths.
    let s_args = names.intern("args");
    let s_stdout = names.intern("stdout");
    let s_tag = names.intern("wrap");
    let ma_ty = EdgeFact::typed(T::Record(vec![(s_args, T::Array(Box::new(T::Str)))]));
    let (fid, root, params) =
        b.begin_function(names.intern("main"), &[ParamSpec::new(ma_ty)], true, sp)?;
    b.set_entry(fid);
    let m = params[0];
    let c0 = b
        .emit_const(root, ConstVal::Int(Int::from(0)), t_int.clone(), sp)?
        .1;
    let c1 = b
        .emit_const(root, ConstVal::Int(Int::from(1)), t_int.clone(), sp)?
        .1;
    let c2 = b
        .emit_const(root, ConstVal::Int(Int::from(2)), t_int.clone(), sp)?
        .1;
    let c3 = b
        .emit_const(root, ConstVal::Int(Int::from(3)), t_int.clone(), sp)?
        .1;
    let c65 = b
        .emit_const(root, ConstVal::Int(Int::from(65)), t_int.clone(), sp)?
        .1;
    let c_rocket = b
        .emit_const(root, ConstVal::Int(Int::from(0x1F680)), t_int.clone(), sp)?
        .1;
    let c_bad_cp = b
        .emit_const(root, ConstVal::Int(Int::from(0xD800)), t_int.clone(), sp)?
        .1;
    let s_hi = b
        .emit_const(root, ConstVal::Str("  Ab,é🚀  ".into()), t_str.clone(), sp)?
        .1;
    let s_dup = b
        .emit_const(root, ConstVal::Str("  Ab,é🚀  ".into()), t_str.clone(), sp)?
        .1;
    let s_comma = b
        .emit_const(root, ConstVal::Str(",".into()), t_str.clone(), sp)?
        .1;
    let raw_bytes = b
        .emit_const(root, ConstVal::Bytes(vec![65, 66]), t_bytes.clone(), sp)?
        .1;
    let f64_v = b
        .emit_const(
            root,
            ConstVal::F64(CanonF64::new(3.75)),
            EdgeFact::typed(T::F64),
            sp,
        )?
        .1;
    let f32_v = b
        .emit_const(
            root,
            ConstVal::F32(CanonF32::new(1.5)),
            EdgeFact::typed(T::F32),
            sp,
        )?
        .1;

    let cp_a = b
        .emit_prim(root, P::StrFromCodepoint, &[c65], t_str.clone(), sp)?
        .1;
    let cp_r = b
        .emit_prim(root, P::StrFromCodepoint, &[c_rocket], t_str.clone(), sp)?
        .1;
    let bad_cp = b
        .emit_prim(root, P::StrFromCodepoint, &[c_bad_cp], t_str.clone(), sp)?
        .1;
    let bad_is_atom = b
        .emit_prim(root, P::IsAnyAtom, &[bad_cp], t_bool.clone(), sp)?
        .1;
    let trimmed = b.emit_prim(root, P::StrTrim, &[s_hi], t_str.clone(), sp)?.1;
    let _eq_dup = b
        .emit_prim(root, P::Eq, &[s_hi, s_dup], t_bool.clone(), sp)?
        .1;
    let lowered = b
        .emit_prim(root, P::StrLower, &[trimmed], t_str.clone(), sp)?
        .1;
    let uppered = b
        .emit_prim(root, P::StrUpper, &[lowered], t_str.clone(), sp)?
        .1;
    let ch = b
        .emit_prim(root, P::StrCharAt, &[uppered, c3], t_str.clone(), sp)?
        .1;
    let sl = b
        .emit_prim(root, P::StrSlice, &[uppered, c0, c2], t_str.clone(), sp)?
        .1;
    let b0 = b
        .emit_prim(root, P::StrByteAt, &[sl, c0], t_int.clone(), sp)?
        .1;
    let clen = b
        .emit_prim(root, P::StrLen, &[trimmed], t_int.clone(), sp)?
        .1;
    let blen = b
        .emit_prim(root, P::StrByteLen, &[trimmed], t_int.clone(), sp)?
        .1;
    let as_bytes = b
        .emit_prim(root, P::StrBytes, &[sl], t_bytes.clone(), sp)?
        .1;
    let rt_str = b
        .emit_prim(root, P::StrFromBytes, &[as_bytes], t_str.clone(), sp)?
        .1;
    let cps = b
        .emit_prim(
            root,
            P::StrCodepoints,
            &[sl],
            EdgeFact::typed(T::Array(Box::new(T::Int))),
            sp,
        )?
        .1;
    let cps_sl = b
        .emit_prim(
            root,
            P::ArraySlice,
            &[cps, c0, c1],
            EdgeFact::typed(T::Array(Box::new(T::Int))),
            sp,
        )?
        .1;
    let _cps_len = b
        .emit_prim(root, P::ArrayLen, &[cps_sl], t_int.clone(), sp)?
        .1;
    let parts = b
        .emit_prim(
            root,
            P::StrSplit,
            &[trimmed, s_comma],
            EdgeFact::typed(T::Array(Box::new(T::Str))),
            sp,
        )?
        .1;
    let p0 = b
        .emit_prim(root, P::ArrayGet, &[parts, c0], t_str.clone(), sp)?
        .1;

    let bmk = b
        .emit_prim(root, P::BytesMake, &[c65, b0], t_bytes.clone(), sp)?
        .1;
    let bcat = b
        .emit_prim(root, P::BytesConcat, &[bmk, raw_bytes], t_bytes.clone(), sp)?
        .1;
    let bsl = b
        .emit_prim(root, P::BytesSlice, &[bcat, c0, c2], t_bytes.clone(), sp)?
        .1;
    let _b_len = b.emit_prim(root, P::BytesLen, &[bsl], t_int.clone(), sp)?.1;
    let _b_get = b
        .emit_prim(root, P::BytesGet, &[bsl, c1], t_int.clone(), sp)?
        .1;

    let _ba = b
        .emit_prim(root, P::BitAnd, &[c65, c3], t_int.clone(), sp)?
        .1;
    let _bo = b
        .emit_prim(root, P::BitOr, &[c65, c2], t_int.clone(), sp)?
        .1;
    let _bx = b
        .emit_prim(root, P::BitXor, &[c65, c1], t_int.clone(), sp)?
        .1;
    let _bn = b.emit_prim(root, P::BitNot, &[c0], t_int.clone(), sp)?.1;
    let _bsl = b.emit_prim(root, P::Shl, &[c1, c3], t_int.clone(), sp)?.1;
    let _bsr = b.emit_prim(root, P::Shr, &[c65, c1], t_int.clone(), sp)?.1;

    let r_ex = b
        .emit_prim(
            root,
            P::RangeMake { inclusive: false },
            &[c0, c3],
            t_int.clone(),
            sp,
        )?
        .1;
    let r_in = b
        .emit_prim(
            root,
            P::RangeMake { inclusive: true },
            &[c0, c2],
            t_int.clone(),
            sp,
        )?
        .1;
    let r_op = b
        .emit_prim(root, P::RangeMakeOpen, &[c1], t_int.clone(), sp)?
        .1;
    let _r_l = b
        .emit_prim(root, P::RangeLen, &[r_ex], t_int.clone(), sp)?
        .1;
    let _r_g = b
        .emit_prim(root, P::RangeGet, &[r_in, c1], t_int.clone(), sp)?
        .1;
    let _r_c = b
        .emit_prim(root, P::RangeContains, &[r_op, c2], t_bool.clone(), sp)?
        .1;
    let _r_s = b
        .emit_prim(root, P::RangeSlice, &[r_ex, c0, c2], t_int.clone(), sp)?
        .1;

    let ci = b
        .emit_prim(root, P::CastToInt, &[f64_v], t_int.clone(), sp)?
        .1;
    let cs_i = b.emit_prim(root, P::CastToStr, &[ci], t_str.clone(), sp)?.1;
    let cs_f32 = b
        .emit_prim(root, P::CastF32ToStr, &[f32_v], t_str.clone(), sp)?
        .1;
    let cs_b = b
        .emit_prim(root, P::CastToStr, &[bad_is_atom], t_str.clone(), sp)?
        .1;
    let _has_sq = b
        .emit_prim(
            root,
            P::TargetHasIntrinsic(IntrinsicId::MathSqrt),
            &[],
            t_bool.clone(),
            sp,
        )?
        .1;

    let w1 = b
        .emit_prim(root, P::AtomWrap(s_tag), &[clen], t_int.clone(), sp)?
        .1;
    let w2 = b
        .emit_prim(root, P::AtomWrap(s_tag), &[clen, blen], t_int.clone(), sp)?
        .1;
    let _wt = b.emit_prim(root, P::AtomTag, &[w1], t_int.clone(), sp)?.1;
    let _wp = b
        .emit_prim(root, P::AtomPayload, &[w2], t_int.clone(), sp)?
        .1;

    let args_arr = b
        .emit_prim(
            root,
            P::RecordGet(s_args),
            &[m],
            EdgeFact::typed(T::Array(Box::new(T::Str))),
            sp,
        )?
        .1;
    let arg1 = b
        .emit_prim(root, P::ArrayGet, &[args_arr, c1], t_str.clone(), sp)?
        .1;
    let mut out = b
        .emit_prim(root, P::Add, &[cp_a, cp_r], t_str.clone(), sp)?
        .1;
    for piece in [ch, rt_str, p0, cs_i, cs_f32, cs_b, arg1] {
        out = b
            .emit_prim(root, P::Add, &[out, piece], t_str.clone(), sp)?
            .1;
    }
    let u0 = b.emit_const(root, ConstVal::Unit, t_unit.clone(), sp)?.1;
    let _st = b.emit_port_call(
        root,
        s_stdout,
        PortOp::Push,
        &[u0, out],
        &[EdgeFact::typed(T::State(s_stdout))],
        sp,
    )?;
    b.set_region_results(root, &[u0])?;

    let z = b.finish();
    let mlir = lower_mlir(&z, false)?;
    assert!(!mlir.is_empty());
    if !has_mlir_toolchain() {
        return Ok(());
    }
    with_temporary_artifact(|path| {
        compile_mlir(&z, &names, atoms, false, path)?;
        let res = Command::new(path).arg("OK").output()?;
        assert!(
            res.status.success(),
            "{}",
            String::from_utf8_lossy(&res.stderr)
        );
        assert_eq!(String::from_utf8(res.stdout)?, "A🚀éABAb31.5trueOK");
        Ok(())
    })
}
