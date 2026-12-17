//! Deep soundness, regression, and coverage audit suite for `zed-codegen` Slice A.

#![forbid(unsafe_code)]

use std::error::Error;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs};

use zed_codegen::c_abi::{AbiStandard, CAbiTarget, CPrim, CTypeArena};
use zed_codegen::ffi_export::{self as fe, c_lib_build as clb};
use zed_codegen::gpu::{self, GpuPlacementMetadata, GpuTarget, dlpack, vulkan_exec as vk};
use zed_codegen::mlir::{self, MlirCompileConfig as MCfg};
use zed_codegen::par_fork::count_admitted_par_forks;
use zed_codegen::strategy::TargetSpec;
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, wasm};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir as z;

type Res<T = ()> = Result<T, Box<dyn Error>>;
type CertFn = fn() -> Result<Vec<u8>, String>;
const CERT: &[u8] = include_bytes!("../src/gpu/ozaki2.cert");
const SP: Span = Span::synthetic();

fn eval(m: &z::ZirModule, atoms: AtomTable) -> Res<OwnedWord> {
    let (rc, mut rt) = (z::plan_module_rc(m)?, RtContext::default());
    let mut cfg = JitConfig::default();
    (cfg.opt_level, cfg.atoms) = (OptLevel::Fast, atoms);
    Ok(JitModule::compile(m, &rc, cfg)?.call_entry_owned(&mut rt)?)
}
fn ef(t: z::ZirType) -> z::EdgeFact {
    z::EdgeFact::typed(t)
}
fn ic(b: &mut z::ModuleBuilder, r: z::RegionId, v: i64) -> Res<z::ValueId> {
    Ok(
        b.emit_const(r, z::ConstVal::Int(Int::from(v)), ef(z::ZirType::Int), SP)?
            .1,
    )
}
fn bc(b: &mut z::ModuleBuilder, r: z::RegionId, v: bool) -> Res<z::ValueId> {
    Ok(
        b.emit_const(r, z::ConstVal::Bool(v), ef(z::ZirType::Bool), SP)?
            .1,
    )
}
fn add(b: &mut z::ModuleBuilder, r: z::RegionId, x: z::ValueId, y: z::ValueId) -> Res<z::ValueId> {
    Ok(
        b.emit_prim(r, z::PrimOp::Add, &[x, y], ef(z::ZirType::Int), SP)?
            .1,
    )
}
fn entry() -> Res<(z::ModuleBuilder, Interner, z::RegionId)> {
    let (mut b, mut ns) = (z::ModuleBuilder::new(), Interner::new());
    let (fid, root, _) = b.begin_function(ns.intern("entry"), &[], true, SP)?;
    b.set_entry(fid);
    Ok((b, ns, root))
}
fn rkc(
    b: &mut z::ModuleBuilder,
    k: z::RegionKind,
    ps: &[z::ParamSpec],
    c: z::ConstVal,
    t: z::ZirType,
) -> Res<z::RegionId> {
    let (r, _) = b.create_region(k, ps)?;
    let v = b.emit_const(r, c, ef(t), SP)?.1;
    b.set_region_results(r, &[v])?;
    Ok(r)
}

fn build_dag(mode: z::ForkMode, gv: bool, big: bool) -> Res<(z::ZirModule, AtomTable)> {
    let (mut b, mut ns, root) = entry()?;
    let (atoms, ty) = (AtomTable::from_interner(&mut ns), ef(z::ZirType::Int));
    let (base, ok) = (ic(&mut b, root, 10)?, ic(&mut b, root, 5)?);
    let guard = (mode == z::ForkMode::Guarded)
        .then(|| bc(&mut b, root, gv))
        .transpose()?;
    let q = z::WorkQuantum::constant(if big { 40 } else { 1 }, if big { 60 } else { 2 }, 0);
    let ps = [z::ParamSpec::new(ty.clone())];
    let (c0, p0) = b.create_region(z::RegionKind::DagChunk, &ps)?;
    let r0 = add(&mut b, c0, p0[0], ok)?;
    b.set_region_results(c0, &[r0])?;
    let (c1, p1) = b.create_region(z::RegionKind::DagChunk, &ps)?;
    let k2 = ic(&mut b, c1, 7)?;
    let r1 = add(&mut b, c1, p1[0], k2)?;
    b.set_region_results(c1, &[r1])?;
    let mk = |region, rk, input_sources| z::DagChunkMeta {
        region,
        quantum: q,
        heft_rank: rk,
        lpt_rank: rk,
        heft_lane: 0,
        input_sources,
        result_count: 1,
    };
    let c1i = vec![z::DagInputSource::ChunkOutput {
        chunk: 0,
        result_idx: 0,
    }];
    let spec = z::DagScheduleEmitSpec {
        fork_mode: mode,
        guard,
        outer_inputs: &[base],
        chunks: vec![
            mk(c0, 2, vec![z::DagInputSource::OuterInput(0)]),
            mk(c1, 1, c1i),
        ],
        edges: vec![z::DagChunkEdge {
            from_chunk: 0,
            to_chunk: 1,
        }],
        output_sources: vec![(1, 0)],
        out_facts: &[ty],
    };
    let outs = b.emit_dag_schedule(root, spec, SP)?.1;
    b.set_region_results(root, &outs)?;
    Ok((b.finish(), atoms))
}

#[test]
fn dag_schedule_modes() -> Res {
    use z::ForkMode as FM;
    for (m, gv, big) in [
        (FM::Always, true, true),
        (FM::Guarded, true, true),
        (FM::Guarded, false, true),
        (FM::Inline, false, false),
    ] {
        let (zm, atoms) = build_dag(m, gv, big)?;
        assert_eq!(eval(&zm, atoms)?.as_int(), Some(22));
    }
    Ok(())
}

fn build_pf(
    jm: z::JoinMode,
    fm: z::ForkMode,
    gv: bool,
    cs: bool,
    fail: bool,
) -> Res<(z::ZirModule, AtomTable)> {
    use z::{ConstVal as CV, ForkMode as FM, JoinMode as JM, RegionKind as RK, ZirType as ZT};
    let (mut b, mut ns, root) = entry()?;
    let (err, atoms) = (ns.intern("branchErr"), AtomTable::from_interner(&mut ns));
    let (it, bty, unk) = (ef(ZT::Int), ef(ZT::Bool), ef(ZT::Unknown));
    let (fwd, outer) = (ic(&mut b, root, 2)?, ic(&mut b, root, 10)?);
    let guard = (fm == FM::Guarded)
        .then(|| bc(&mut b, root, gv))
        .transpose()?;
    let (q, ps) = (
        z::WorkQuantum::constant(40, 60, 0),
        [z::ParamSpec::new(it.clone())],
    );
    let mut brs = Vec::new();
    let out_facts = match jm {
        JM::All => {
            for (i, k) in [3, 4].into_iter().enumerate() {
                if fail && i == 1 {
                    brs.push(rkc(
                        &mut b,
                        RK::ParForkBranch,
                        &ps,
                        CV::Atom(err),
                        ZT::Unknown,
                    )?);
                } else {
                    let (br, p) = b.create_region(RK::ParForkBranch, &ps)?;
                    let ov = if fm == FM::Always {
                        outer
                    } else {
                        ic(&mut b, br, 10)?
                    };
                    let s = add(&mut b, br, p[0], ov)?;
                    let kv = ic(&mut b, br, k)?;
                    let r = add(&mut b, br, s, kv)?;
                    b.set_region_results(br, &[r])?;
                    brs.push(br);
                }
            }
            if fail {
                vec![unk.clone(), unk]
            } else {
                vec![it.clone(), it.clone()]
            }
        }
        JM::CancelOnFalse => {
            for (i, bv) in [true, false].into_iter().enumerate() {
                let (c, t) = if fail && i == 0 {
                    (CV::Atom(err), ZT::Unknown)
                } else {
                    (CV::Bool(bv), ZT::Bool)
                };
                brs.push(rkc(&mut b, RK::ParForkBranch, &ps, c, t)?);
            }
            vec![if fail { unk } else { bty }]
        }
        _ => {
            brs.push(rkc(
                &mut b,
                RK::ParForkBranch,
                &ps,
                CV::Bool(!fail),
                ZT::Bool,
            )?);
            for k in [11, 22] {
                let (arm, p) = b.create_region(RK::ParForkBranch, &ps)?;
                let kv = ic(&mut b, arm, k)?;
                let s = add(&mut b, arm, p[0], kv)?;
                b.set_region_results(arm, &[s])?;
                brs.push(arm);
            }
            vec![it.clone()]
        }
    };
    let spec = z::ParForkEmitSpec {
        join_mode: jm,
        fork_mode: fm,
        spec_arm_mask: u32::from(jm == JM::SpeculativeSelect) * 3,
        guard,
        forwarded_inputs: &[fwd],
        branches: &brs,
        branch_quanta: vec![q; brs.len()],
        out_facts: &out_facts,
        spec_mem_headroom_pct: 10,
        cryptosafe: cs,
    };
    let outs = b.emit_par_fork(root, spec, SP)?.1;
    let r = if jm == JM::All && !fail {
        add(&mut b, root, outs[0], outs[1])?
    } else {
        outs[0]
    };
    b.set_region_results(root, &[r])?;
    Ok((b.finish(), atoms))
}

#[test]
fn par_fork_modes_and_regressions() -> Res {
    use z::{ForkMode as FM, JoinMode as JM};
    let (all, cf, ss) = (JM::All, JM::CancelOnFalse, JM::SpeculativeSelect);
    let (a, g, i, t, f) = (FM::Always, FM::Guarded, FM::Inline, true, false);
    for (jm, fm, gv, cs, fl, want) in [
        (all, a, t, f, f, 31),
        (all, g, t, f, f, 31),
        (all, g, f, f, f, 31),
        (all, i, f, f, t, -3),
        (cf, a, t, f, f, -1),
        (cf, i, f, f, t, -3),
        (ss, a, t, f, f, 13),
        (ss, i, f, f, t, 24),
        (all, a, t, t, f, 31),
    ] {
        let (m, atoms) = build_pf(jm, fm, gv, cs, fl)?;
        if jm == all && !fl && fm == g {
            assert!(!mlir::lower_mlir(&m, false)?.is_empty());
        }
        let w = eval(&m, atoms)?;
        match want {
            -1 => assert_eq!(w.as_bool(), Some(false)),
            -3 => assert!(w.as_atom().is_some()),
            v => assert_eq!(w.as_int(), Some(v)),
        }
    }
    let ((pm, pa), (dm, da)) = (build_pf(all, g, t, f, f)?, build_dag(g, t, t)?);
    for (mut m, atoms, pf) in [(pm, pa, true), (dm, da, false)] {
        let rc = z::plan_module_rc(&m)?;
        for (_, n) in m.nodes.iter_enumerated_mut() {
            if matches!(
                n.kind,
                z::NodeKind::ParFork { .. } | z::NodeKind::DagSchedule { .. }
            ) {
                n.inputs = z::IdSpan::EMPTY;
            }
        }
        let cfg = JitConfig {
            atoms,
            ..JitConfig::default()
        };
        assert!(JitModule::compile(&m, &rc, cfg).is_err());
        if pf {
            assert!(mlir::lower_mlir(&m, false).is_err());
        }
    }
    assert!(
        !dlpack::is_c_contiguous(&[-1, 4], &[4, 1]) && !dlpack::is_f_contiguous(&[-1, 4], &[1, 4])
    );
    assert!(
        !dlpack::is_c_contiguous(&[1, 4], &[-1, 1]) && !dlpack::is_f_contiguous(&[1, 4], &[1, -1])
    );
    let (mut zs, e) = (z::ZirModule::new(), z::IdSpan::EMPTY);
    let kind = z::NodeKind::ParFork {
        join_mode: all,
        fork_mode: a,
        spec_arm_mask: 0,
        branches: e,
    };
    let nid = zs.nodes.push(z::Node {
        kind,
        inputs: e,
        outputs: e,
        region: z::RegionId(0),
    });
    zs.par_fork_plans.push(z::ParForkPlan {
        node: nid,
        branch_quanta: vec![z::WorkQuantum::constant(u32::MAX, u32::MAX, 0); 4],
        guard: None,
        spec_mem_headroom_pct: 0,
        cryptosafe: false,
    });
    assert_eq!(
        count_admitted_par_forks(&zs, &TargetSpec::default()),
        (1, 1)
    );
    Ok(())
}

fn check_c_abi_wasm_and_gpu_edges() -> Res {
    use z::{ParamSpec as PS, ZirType as ZT};
    let mut ar = CTypeArena::new();
    let (i64_id, u8_id, b_id) = (
        ar.prim(CPrim::I64),
        ar.prim(CPrim::U8),
        ar.prim(CPrim::Bool),
    );
    let s_id = ar.ptr(u8_id, true, false);
    assert!(
        zed_codegen::c_abi::emit_c_declarator(&ar, b_id, "ok", AbiStandard::Cpp11).contains("bool")
    );
    let (mut b, mut ns) = (z::ModuleBuilder::new(), Interner::new());
    let _ = ns.intern("badInput");
    let (st, it) = (ef(ZT::Str), ef(ZT::Int));
    let (_, r, p) = b.begin_function(ns.intern("mk"), &[PS::new(st), PS::new(it)], true, SP)?;
    b.set_region_results(r, &[p[0]])?;
    let zm = b.finish();
    let rc = z::plan_module_rc(&zm)?;
    let tmp_a = env::temp_dir().join(format!("zed-audit-clib-{}.a", std::process::id()));
    let mut opt_p = fe::ExportParam::plain("flag", i64_id);
    opt_p.has_default = true;
    let mut spec = fe::ExportModuleSpec {
        prefix: "aud".into(),
        version: "0.1.0".into(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: vec![],
        functions: vec![fe::ExportFnSpec {
            c_symbol: "aud_mk".into(),
            zed_name: "mk".into(),
            kind: fe::ExportKind::C,
            params: vec![fe::ExportParam::plain("msg", s_id), opt_p],
            ret_c_ty: s_id,
            ret_mode: fe::ExportReturnMode::ContiguousDagArena,
            monomorph_args: vec![],
            failure_atoms: vec!["badInput".into()],
        }],
    };
    let mut cfg = clb::CLibraryConfig::new(&tmp_a);
    cfg.archive.workspace_root = Some(env::temp_dir().join("zed-audit-missing-ws"));
    let _ = clb::build_c_library(&zm, &rc, &spec, &ar, Some(&ns), &cfg);
    spec.functions[0].zed_name = "missing_fn".into();
    assert!(clb::build_c_library(&zm, &rc, &spec, &ar, Some(&ns), &cfg).is_err());
    let _ = fs::remove_file(&tmp_a);

    let (mut wb, mut wns, mr) = entry()?;
    let bt = ef(ZT::Bytes);
    let (wf, wr, wp) = wb.begin_function(
        wns.intern("swz"),
        &[PS::new(bt.clone()), PS::new(bt)],
        true,
        SP,
    )?;
    wb.record_intrinsic(wf, z::IntrinsicId::SimdSwizzleU8x16);
    wb.set_region_results(wr, &[wp[0]])?;
    let m0 = ic(&mut wb, mr, 0)?;
    wb.set_region_results(mr, &[m0])?;
    let (wm, wat_at) = (wb.finish(), AtomTable::from_interner(&mut wns));
    assert!(wasm::lower_wat(&wm, &wns, wat_at, wasm::WasmHost::Wasi)?.contains("$swizzle16"));
    Ok(())
}

#[test]
fn c_lib_bridge_and_stub_pipeline() -> Res {
    if env::var_os("ZED_AUDIT_STUB_CHILD").is_none() {
        check_c_abi_wasm_and_gpu_edges()?;
        let tmp = env::temp_dir().join(format!("zed-audit-stubs-{}", std::process::id()));
        let bin = tmp.join("bin");
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&bin)?;
        let stub = "#!/bin/sh\n[ -f \"$(dirname \"$0\")/FAIL\" ] && exit 1\nout=\"\"; p=\"\"\nfor a in \"$@\"; do [ \"$p\" = \"-o\" ] && out=\"$a\"; p=\"$a\"; done\n[ -n \"$out\" ] && printf '\\x03\\x02\\x23\\x07\\x00\\x00\\x01\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00' > \"$out\"\nexit 0\n";
        for t in
            "mlir-opt mlir-translate clang++ llvm-as llvm-link opt llc nvcc glslc spirv-val c++ cc"
                .split_whitespace()
        {
            fs::write(bin.join(t), stub)?;
            fs::set_permissions(bin.join(t), fs::Permissions::from_mode(0o755))?;
        }
        let path = format!("{}:{}", bin.display(), env::var("PATH").unwrap_or_default());
        let st = Command::new(env::current_exe()?)
            .current_dir(&tmp)
            .env("PATH", path)
            .env("ZED_AUDIT_STUB_CHILD", tmp.to_string_lossy().as_ref())
            .args(["--exact", "c_lib_bridge_and_stub_pipeline", "--nocapture"])
            .status()?;
        let _ = fs::remove_dir_all(&tmp);
        assert!(st.success());
        return Ok(());
    }
    let out = PathBuf::from(env::var("ZED_AUDIT_STUB_CHILD")?);
    let j = |s: &str| out.join(s);
    let (mut b, mut ns, root) = entry()?;
    let at = AtomTable::from_interner(&mut ns);
    let c1 = ic(&mut b, root, 7)?;
    b.set_region_results(root, &[c1])?;
    let mut zm = b.finish();
    let pm = GpuPlacementMetadata {
        gpu_offloaded_values: 2,
        ..GpuPlacementMetadata::default()
    };
    let (ok, bad): (CertFn, CertFn) = (|| Ok(CERT.to_vec()), || Ok(vec![0; 4]));
    let (cu, sv) = (GpuTarget::Cuda, GpuTarget::Spirv);
    assert!(
        gpu::lower_gpu_with_placement(&zm, &ns, at, cu, false, &pm, ok)?
            .contains("zed-gpu-placement")
    );
    assert!(
        gpu::lower_gpu_with_placement(&zm, &ns, at, sv, false, &pm, ok)?
            .contains("zed-gpu-placement")
    );
    assert!(gpu::lower_gpu(&zm, &ns, at, cu, false, bad).is_err());
    zm.cryptosafe_funcs.push(z::FuncId(0));
    assert!(gpu::lower_gpu_with_placement(&zm, &ns, at, cu, false, &pm, ok).is_err());
    zm.cryptosafe_funcs.clear();
    mlir::with_temporary_artifact(|p| mlir::compile_mlir(&zm, &ns, at, false, p))?;
    let rm = |c: &MCfg, p: &Path| mlir::compile_mlir_with_config(&zm, &ns, at, c, p);
    rm(&MCfg::speed(), Path::new("m_bare"))?;
    rm(
        &MCfg::pgo_generate(Some(PathBuf::from("rel_pgo"))),
        &j("m3"),
    )?;
    let pu = MCfg::pgo_use(PathBuf::from("rel.profdata"));
    assert!(rm(&pu, &j("m4")).is_err());
    fs::write(j("rel.profdata"), b"pgo")?;
    rm(&pu, &j("m4"))?;
    assert!(mlir::compile_mlir(&z::ZirModule::new(), &ns, at, false, &j("mb")).is_err());
    assert!(mlir::compile_mlir(&zm, &ns, at, false, &j("no/x")).is_err());
    let cg = |t, s: &str| gpu::compile_gpu(&zm, &ns, at, t, false, &j(s), ok);
    cg(cu, "g1")?;
    cg(sv, "g2")?;
    gpu::tiled::compile_cuda_tiled_executable("int main(){return 0;}", &j("tc"))?;
    gpu::tiled::compile_spirv_glsl_validated("void main(){}", &j("ts"))?;
    let spv = [vk::SPIRV_MAGIC.as_slice(), &[0u8; 32]].concat();
    vk::validate_spirv_bytes(&spv)?;
    let vr = |s: &str, f: CertFn| vk::compile_zir_vulkan_runner(&zm, &ns, at, false, &j(s), f);
    let vs = |s: &str, f: CertFn| vk::compile_spirv_with_launcher(&zm, &ns, at, false, &j(s), f);
    vr("vr", ok)?;
    vs("vs", ok)?;
    vk::compile_multiblock_vulkan_runner("void main() {}", &j("vm"))?;
    assert!(
        vr("no/x", ok).is_err()
            && vs("no/x", ok).is_err()
            && vr("vrb", bad).is_err()
            && vs("vsb", bad).is_err()
    );
    fs::write(j("bin/FAIL"), b"1")?;
    assert!(mlir::compile_mlir(&zm, &ns, at, false, &j("mf")).is_err());
    assert!(
        (Path::new("/opt/cuda-13.5/bin/nvcc").is_file() || cg(cu, "gf").is_err())
            && cg(cu, "no/x").is_err()
            && cg(sv, "g2f").is_err()
            && vk::validate_spirv_bytes(&spv).is_err()
    );
    assert!(vr("vrf", ok).is_err() && vs("vsf", ok).is_err());
    assert!(vk::compile_multiblock_vulkan_runner("void main() {}", &j("vmf")).is_err());
    Ok(())
}
