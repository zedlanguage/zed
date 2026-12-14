//! Unit tests for `ScalarRing1D` planning and lowering ([`super`]): positive
//! lag-2 / lag-3 / empty-range families collapse to register rings in one
//! `Theta` with zero array or map traffic, while non-final reads and lag 9 fall
//! back to the dense flat-array (`W5`) lowering unchanged.

use zed_intern::Interner;
use zed_span::FileId;
use zed_zir::{NodeKind, PrimOp, RegionId, ThetaRetentionSpec, ZirModule};

use crate::elab::ElaboratedUnit;
use crate::elaborate_module_source;

#[derive(Default, Debug)]
struct FnShape {
    thetas: usize,
    gammas: usize,
    array_ops: usize,
    map_ops: usize,
    eq_ops: usize,
}

fn elaborate(src: &str) -> (Interner, ElaboratedUnit) {
    let mut interner = Interner::new();
    let (_, _, _, elab) =
        elaborate_module_source(FileId(0), src, &mut interner).expect("elaborate source");
    (interner, elab)
}

fn collect_func_regions(zir: &ZirModule, interner: &Interner, fn_name: &str) -> Vec<RegionId> {
    let Some((_, fdef)) = zir
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(fn_name))
    else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut stack = vec![fdef.body];
    while let Some(rid) = stack.pop() {
        out.push(rid);
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. } => {
                    if let Some(brs) = zir.gamma_branches(branches) {
                        stack.extend(brs.iter().copied());
                    }
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    if let Some(al) = zir.else_arms(arms) {
                        stack.extend(al.iter().map(|a| a.handler));
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

fn shape(u: &ElaboratedUnit, interner: &Interner, fn_name: &str) -> FnShape {
    let zir = &u.module;
    let regions = collect_func_regions(zir, interner, fn_name);
    assert!(!regions.is_empty(), "missing function {fn_name}");
    let mut s = FnShape::default();
    for rid in regions {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            match zir.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Theta { .. }) => s.thetas += 1,
                Some(NodeKind::Gamma { .. }) => s.gammas += 1,
                Some(NodeKind::Prim(
                    PrimOp::ArrayMake | PrimOp::ArraySet | PrimOp::ArrayPush | PrimOp::ArrayGet,
                )) => s.array_ops += 1,
                Some(NodeKind::Prim(
                    PrimOp::MapMake | PrimOp::MapSet | PrimOp::MapGet | PrimOp::MapContains,
                )) => s.map_ops += 1,
                Some(NodeKind::Prim(PrimOp::Eq)) => s.eq_ops += 1,
                _ => {}
            }
        }
    }
    s
}

fn has_fixed_ring(u: &ElaboratedUnit, k: u32) -> bool {
    u.module.theta_plans.iter().any(|p| {
        p.gen_vars
            .first()
            .is_some_and(|g| g.retention == ThetaRetentionSpec::FixedRing(k) && g.max_lookback == k)
    })
}

fn has_any_fixed_ring(u: &ElaboratedUnit) -> bool {
    u.module.theta_plans.iter().any(|p| {
        p.gen_vars
            .iter()
            .any(|g| matches!(g.retention, ThetaRetentionSpec::FixedRing(_)))
    })
}

fn assert_scalar_ring(u: &ElaboratedUnit, interner: &Interner, fn_name: &str, k: u32) -> FnShape {
    let s = shape(u, interner, fn_name);
    assert!(s.thetas >= 1, "{fn_name}: expected a Theta, got {s:?}");
    assert_eq!(
        s.array_ops, 0,
        "{fn_name}: ScalarRing1D must not touch arrays: {s:?}"
    );
    assert_eq!(
        s.map_ops, 0,
        "{fn_name}: ScalarRing1D must not touch maps: {s:?}"
    );
    assert!(
        has_fixed_ring(u, k),
        "{fn_name}: expected FixedRing({k}) theta plan"
    );
    s
}

#[test]
fn fib_lag2_family_lowers_to_scalar_ring() {
    let src = "
local fib_family(n: int[0..=90]) -> int {
  f[i in 2..=n] = f[i - 1] + f[i - 2] with f[0] = 0, f[1] = 1;
  f[n] else #notFound -> -1
}

main() -> int = fib_family(0) + fib_family(1) + fib_family(10);
";
    let (interner, u) = elaborate(src);
    assert_scalar_ring(&u, &interner, "fib_family", 2);
}

#[test]
fn trib_lag3_family_lowers_to_scalar_ring() {
    let src = "
local trib(n: int[3..=60]) -> int {
  t[i in 3..=n] = t[i - 1] + t[i - 2] + t[i - 3] with t[0] = 0, t[1] = 0, t[2] = 1;
  t[n] else #notFound -> -1
}

main() -> int = trib(12);
";
    let (interner, u) = elaborate(src);
    assert_scalar_ring(&u, &interner, "trib", 3);
}

#[test]
fn empty_range_family_keeps_base_and_not_found_reads() {
    // `n` may sit below `main_lo - 1` (base `g[0]` answers `n == 0`) or below
    // every defined index (`#notFound`), so the post read emits the `Ge` check,
    // one `Eq` base selector, and the `#notFound` fallback around the loop gamma.
    let src = "
local empty_ok(n: int[-3..=5]) -> int {
  g[i in 2..=n] = g[i - 1] * 2 + g[i - 2] with g[0] = 1, g[1] = 3;
  g[n] else #notFound -> -7
}

main() -> int = empty_ok(-3) + empty_ok(0) + empty_ok(1) + empty_ok(5);
";
    let (interner, u) = elaborate(src);
    let s = assert_scalar_ring(&u, &interner, "empty_ok", 2);
    assert!(
        s.eq_ops >= 1,
        "empty_ok: expected base selector Eq, got {s:?}"
    );
    assert!(
        s.gammas >= 3,
        "empty_ok: expected loop + read gammas, got {s:?}"
    );
}

#[test]
fn non_final_read_falls_back_to_dense() {
    let src = "
local mid_read(n: int[1..=40]) -> int {
  a[i in 2..=n] = a[i - 1] + a[i - 2] with a[0] = 0, a[1] = 1;
  m = a[n div 2] else #notFound -> -1;
  z = a[n] else #notFound -> -1;
  m + z
}

main() -> int = mid_read(10);
";
    let (interner, u) = elaborate(src);
    let s = shape(&u, &interner, "mid_read");
    assert!(
        s.array_ops > 0,
        "mid_read: expected dense flat array, got {s:?}"
    );
    assert_eq!(
        s.map_ops, 0,
        "mid_read: dense path must not touch maps: {s:?}"
    );
    assert!(
        !has_any_fixed_ring(&u),
        "mid_read must not attach a FixedRing plan"
    );
}

#[test]
fn lag9_family_falls_back_to_dense() {
    let src = "
local lag9(n: int[8..=40]) -> int {
  h[i in 9..=n] = h[i - 9] + 1
    with h[0] = 0, h[1] = 1, h[2] = 2, h[3] = 3, h[4] = 4,
    h[5] = 5, h[6] = 6, h[7] = 7, h[8] = 8;
  h[n] else #notFound -> -1
}

main() -> int = lag9(20);
";
    let (interner, u) = elaborate(src);
    let s = shape(&u, &interner, "lag9");
    assert!(
        s.array_ops > 0,
        "lag9: expected dense flat array, got {s:?}"
    );
    assert!(
        !has_any_fixed_ring(&u),
        "lag9 must not attach a FixedRing plan"
    );
}

#[test]
fn const_hi_below_bool_and_f64_families_lower_to_scalar_ring() {
    assert_eq!(
        super::peel_map_elem_ty(&zed_zir::ZirType::Int, 1),
        zed_zir::ZirType::Unknown
    );
    let src = "
local const_hi() -> int {
  f[i in 2..=12] = f[i - 1] + f[i - 2] with f[0] = 0, f[1] = 1;
  f[12] else #notFound -> -1
}

local half_open(n: int[2..=40]) -> int {
  f[i in 2..<n] = f[i - 1] + f[i - 2] with f[0] = 0, f[1] = 1;
  f[n - 1] else #notFound -> -1
}

local parity_ring(n: int[0..=30]) -> bool {
  b[i in 1..=n] = !b[i - 1] with b[0] = true;
  b[n] else #notFound -> false
}

local float_ring(n: int[0..=30]) -> f64 {
  x[i in 1..=n] = x[i - 1] + 0.5 with x[0] = 1.0;
  x[n] else #notFound -> 0.0
}

main() -> int = {
  p = if parity_ring(5) then 1 else 0;
  f = int(float_ring(4)) else #notFinite -> 0;
  const_hi() + half_open(10) + p + f
};
";
    let (interner, u) = elaborate(src);
    assert_scalar_ring(&u, &interner, "const_hi", 2);
    assert_scalar_ring(&u, &interner, "half_open", 2);
    assert_scalar_ring(&u, &interner, "parity_ring", 1);
    assert_scalar_ring(&u, &interner, "float_ring", 1);
}

#[test]
fn malformed_base_and_lookback_shapes_fall_back_cleanly() {
    let src = "
local non_scalar(n: int[1..=10]) -> Utf8String {
  s[i in 1..=n] = \"x\" with s[0] = \"y\";
  s[n] else #notFound -> \"\"
}

local fixed_self_read(n: int[2..=20]) -> int {
  f[i in 2..=n] = f[i - 1] + f[0] with f[0] = 1, f[1] = 2;
  f[n] else #notFound -> -1
}

local range_base(n: int[2..=20]) -> int {
  f[i in 2..=n] = f[i - 1] + f[i - 2] with f[j in 0..=1] = j;
  f[n] else #notFound -> -1
}

local gapped_base(n: int[2..=20]) -> int {
  f[i in 2..=n] = f[i - 1] with f[-1] = 0, f[1] = 1;
  f[n] else #notFound -> -1
}

main() -> int = non_scalar(3).byte_len + fixed_self_read(6) + range_base(6) + gapped_base(6);
";
    let (_, u) = elaborate(src);
    assert!(
        !has_any_fixed_ring(&u),
        "fallback cases must not attach a FixedRing plan"
    );
}
