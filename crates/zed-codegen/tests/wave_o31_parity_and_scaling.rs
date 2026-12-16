//! Wave O31 regression, 4-way differential parity, and `1x -> 8x` scaling tests:
//! 1. Boxed `PrimOp::Shl` inline checked `i64` fast path + overflow/OOB BigInt fallback.
//! 2. Thread-local non-atomic fast path vs promoted atomic path in `dec_rc_atomic`.
//! 3. 4-way differential parity (`zed-kernel == Pre-opt JIT == Post-opt JIT == stripped AOT ELF < 1 MB`),
//!    zero compiler symbol leakage, and `live_objects() == 0` Perceus RC leak freedom.
//! 4. `1x -> 8x` scaling with `BytesExpectation::{MustAllocate, ExpectZero}` and negative control.

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation,
    check_scaling, check_scaling_allocating,
};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitConfig, JitModule, LinkConfig, OptLevel,
    analyze_module_opts, emit_module_object, link_executable, rt_cmp,
};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{MainLimits, PortCaps, RtContext, Word};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp,
    ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;

const MAX_AOT_ELF_BYTES: u64 = 1_048_576;
const STACK_LIMIT: u32 = 4_096;
const SCALE_SMALL_NODES: usize = 256;
const SCALE_SMALL_DROPS: usize = 4_000;
const NEG_CTRL_SMALL: usize = 256;
const SCALE_REPS: usize = 3;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("zed-o31-{tag}-{}-{id}", std::process::id()));
        fs::create_dir_all(&p)?;
        Ok(Self(p))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Exercises one-sided `bitAnd`/`mod` on negative integers plus boxed `shl` inline
/// fast path, `i64::MIN` boundary, BigInt overflow (`1 << 63`, `1 << 70`), and `shl(1, -1)`.
const WAVE_O31_SRC: &str = r#"
shl_case(x: int, k: int[0..]) -> int {
  v = shl(x, k);
  if v > 1000000 then bitAnd(v, 4095) else bitAnd(v, 255)
}

main() -> int {
  lp = loop i {
    initial .acc = 0;
    while i < 16;
    neg = 0 - (i * 1000 + 37);
    a = bitAnd(neg, 255);
    b = neg mod 97;
    s0 = shl_case(i + 1, 3);
    acc' = acc + a + b + s0;
  };
  ov1 = shl_case(1, 63);
  ov2 = shl_case(-1, 63);
  ov3 = shl_case(-2, 63);
  ov4 = shl_case(1, 70);
  lp.acc + ov1 + ov2 + ov3 + ov4
}
"#;

#[expect(unsafe_code, reason = "test exercises raw-Word RtHeap/JIT APIs")]
fn run_jit_canon(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    main_sym: SymId,
    atoms: AtomTable,
    opt_level: OptLevel,
    enable_proof_opts: bool,
) -> Result<String, Box<dyn Error>> {
    let jit = JitModule::compile(
        zir,
        rc,
        JitConfig {
            opt_level,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut ctx = RtContext::new(STACK_LIMIT);
    // SAFETY: `call_by_name`, `format_word_canonical`, and `dec_rc` operate on live `ctx.heap`.
    let canon = unsafe {
        let w = jit.call_by_name(main_sym, &mut ctx, &[])?;
        let c = rt_cmp::format_word_canonical(&ctx, w);
        ctx.heap.dec_rc(w)?;
        c
    };
    assert_eq!(ctx.heap.live_objects(), 0, "JIT leaked RC heap objects");
    Ok(canon)
}

#[test]
fn wave_o31_four_way_differential_parity_and_elf_budget() -> Res {
    let mut sources = SourceMap::new();
    let fid = sources.add_file("wave_o31.zed".to_owned(), WAVE_O31_SRC.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, WAVE_O31_SRC, &mut interner);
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
    let main_sym: SymId = interner.intern("main");

    // 1. Reference interpreter (`zed-kernel`).
    let k_val = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    let k_int = match k_val {
        zed_kernel::Value::Int(ref n) => n.to_i64().ok_or("kernel int did not fit i64")?,
        other => return Err(format!("unexpected kernel value: {other:?}").into()),
    };
    let expected = format!("int:{k_int}");

    // 2. Pre-opt JIT (`enable_proof_opts: false`).
    let pre_jit = run_jit_canon(
        &elab.module,
        &elab.rc_plan,
        main_sym,
        atoms,
        OptLevel::Speed,
        false,
    )?;
    assert_eq!(pre_jit, expected, "Pre-opt JIT != zed-kernel");

    // 3. Post-opt JIT (`OptLevel::Speed`, `enable_proof_opts: true`).
    let post_jit = run_jit_canon(
        &elab.module,
        &elab.rc_plan,
        main_sym,
        atoms,
        OptLevel::Speed,
        true,
    )?;
    assert_eq!(post_jit, expected, "Post-opt JIT != zed-kernel");

    // 4. Stripped standalone AOT ELF < 1 MB with 0 compiler symbols leaked.
    let tmp = TempDir::new("aot")?;
    let exe_path = tmp.0.join("wave_o31");
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit: STACK_LIMIT,
        port_caps: PortCaps::default(),
        main_limits: MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: "/workspace".to_owned(),
        module_name: "wave_o31".to_owned(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &aot_cfg,
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let _linked = link_executable(&obj, &link_cfg)?;
    let elf_size = fs::metadata(&exe_path)?.len();
    assert!(
        elf_size < MAX_AOT_ELF_BYTES,
        "stripped AOT ELF {elf_size} >= {MAX_AOT_ELF_BYTES}"
    );
    let out = Command::new(&exe_path).output()?;
    assert!(out.status.success(), "AOT binary failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);

    let elf_bytes = fs::read(&exe_path)?;
    for forbidden in [b"cranelift_codegen".as_slice(), b"zed_opt".as_slice()] {
        assert!(
            !elf_bytes.windows(forbidden.len()).any(|w| w == forbidden),
            "compiler symbol leaked into stripped ELF"
        );
    }
    Ok(())
}

#[test]
fn wave_o31_dec_rc_atomic_nonatomic_and_promoted_leak_free() -> Res {
    let mut ctx = RtContext::new(STACK_LIMIT);
    // SAFETY: All Words below are freshly allocated in `ctx.heap` and uniquely released.
    #[expect(unsafe_code, reason = "exercising RtHeap atomic/non-atomic RC paths")]
    unsafe {
        // Thread-local (non-atomic) object released via `dec_rc_atomic` (rc 2 -> 1 -> 0).
        let local_arr = ctx.heap.alloc_tuple(&[Word::int(10), Word::int(20)])?;
        ctx.heap.inc_rc(local_arr)?;
        ctx.heap.dec_rc_atomic(local_arr)?;
        assert_eq!(ctx.heap.live_objects(), 1);
        ctx.heap.dec_rc_atomic(local_arr)?;
        assert_eq!(ctx.heap.live_objects(), 0);

        // Promoted atomic object released via `dec_rc_atomic` (rc 2 -> 1 -> 0).
        let shared = ctx.heap.alloc_tuple(&[Word::int(30), Word::int(40)])?;
        ctx.heap.promote_rc_atomic(shared)?;
        ctx.heap.inc_rc_atomic(shared)?;
        ctx.heap.dec_rc_atomic(shared)?;
        assert_eq!(ctx.heap.live_objects(), 1);
        ctx.heap.dec_rc_atomic(shared)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

fn build_shl_chain(n: usize) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let unb = EdgeFact::typed(ZirType::Int);
    let sh_iv = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(1), Int::from(1)),
    ));
    let (fid, root, ps) = b.begin_function(
        interner.intern("o31_shl_scale"),
        &[ParamSpec::new(unb.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), sh_iv, sp)?;
    let mut cur = ps[0];
    for _ in 0..n {
        let (_, out) = b.emit_prim(root, PrimOp::Shl, &[cur, c1], unb.clone(), sp)?;
        cur = out;
    }
    b.set_region_results(root, &[cur])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}

#[test]
fn wave_o31_scaling_1x_to_8x_and_negative_control() -> Res {
    // 1. Allocating 1x -> 8x scaling for `analyze_module_opts` on `PrimOp::Shl` chains.
    let rep_opt = check_scaling_allocating(
        "o31_shl_analyze_opts_1x_8x",
        SCALE_SMALL_NODES,
        SCALE_REPS,
        |n| build_shl_chain(n).expect("build shl chain"),
        |(m, rc)| black_box(analyze_module_opts(m, rc, true)),
    )?;
    assert!(
        rep_opt
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "o31 analyze_opts scaling failed linear check: {rep_opt:?}"
    );
    assert!(
        rep_opt.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "o31 analyze_opts scaling failed MustAllocate: {rep_opt:?}"
    );
    assert!(
        rep_opt.work_ratio <= PREFERRED_RATIO,
        "o31 analyze_opts work ratio {:.2}x > {PREFERRED_RATIO}",
        rep_opt.work_ratio
    );

    // 2. Zero-allocation 1x -> 8x scaling for thread-local `dec_rc_atomic` (inc/dec pairs).
    let mut ctx = RtContext::new(STACK_LIMIT);
    // SAFETY: Allocates a fresh tuple in `ctx.heap` for balanced inc/dec scaling.
    #[expect(unsafe_code, reason = "allocating benchmark tuple in RtHeap")]
    let tup = unsafe { ctx.heap.alloc_tuple(&[Word::int(1), Word::int(2)])? };
    let rep_rc = check_scaling(
        "o31_dec_rc_atomic_nonatomic_1x_8x",
        SCALE_SMALL_DROPS,
        SCALE_REPS,
        |n| n,
        |&n| {
            for _ in 0..n {
                // SAFETY: `tup` stays live (rc >= 1) across balanced inc/dec pairs.
                #[expect(unsafe_code, reason = "benchmarking balanced RC inc/dec")]
                unsafe {
                    let _ = ctx.heap.inc_rc(tup);
                    let _ = ctx.heap.dec_rc_atomic(tup);
                }
            }
            black_box(n)
        },
    )?;
    // SAFETY: Final release of `tup`.
    #[expect(unsafe_code, reason = "releasing benchmark tuple")]
    unsafe {
        ctx.heap.dec_rc(tup)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    assert!(
        rep_rc.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "o31 RC scaling allocated unexpectedly: {rep_rc:?}"
    );
    assert!(
        rep_rc.work_ratio <= PREFERRED_RATIO,
        "o31 RC work ratio {:.2}x > {PREFERRED_RATIO}",
        rep_rc.work_ratio
    );

    // 3. Negative control: quadratic O(n^2) loop MUST be rejected by `check_scaling`.
    let neg = check_scaling(
        "o31_quadratic_negative_control",
        NEG_CTRL_SMALL,
        SCALE_REPS,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add(black_box(x ^ y));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "negative control failed to reject quadratic growth: {neg:?}"
    );
    Ok(())
}
