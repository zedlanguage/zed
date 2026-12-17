//! Soundness, regression, and ZIR lowering coverage audit for `crates/zed-check`
//! Slice D1 (`elab/lower_*`).
#![forbid(unsafe_code)]

use zed_check::check_module_source;
use zed_check::elab::elaborate_module_source;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_zir::validate_module;

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn elab_check_eval(src: &str) -> Result<Option<Value>, Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let (_, _, _, unit) = elaborate_module_source(FileId(0), src, &mut interner).map_err(|e| {
        let mut i2 = Interner::new();
        let (p, r, u) = check_module_source(FileId(0), src, &mut i2);
        let ds: Vec<_> = u
            .diags
            .as_slice()
            .iter()
            .map(|d| format!("{}: {}", d.code.0, d.headline))
            .collect();
        format!(
            "elaborate failed: {e}\nparse_errs: {:?}\nres_errs: {:?}\ndiags: {ds:?}\nsource:\n{src}",
            p.errors, r.errors
        )
    })?;
    validate_module(&unit.module)
        .map_err(|e| format!("ZIR validation failed: {e}\nsource:\n{src}"))?;
    let val = unit.kernel.eval_entry(&mut interner)?;
    Ok(val)
}

fn elab_only(src: &str) -> TestRes {
    let mut interner = Interner::new();
    let (_, _, _, unit) = elaborate_module_source(FileId(0), src, &mut interner).map_err(|e| {
        let mut i2 = Interner::new();
        let (p, r, u) = check_module_source(FileId(0), src, &mut i2);
        let ds: Vec<_> = u
            .diags
            .as_slice()
            .iter()
            .map(|d| format!("{}: {}", d.code.0, d.headline))
            .collect();
        format!(
            "elaborate failed: {e}\nparse_errs: {:?}\nres_errs: {:?}\ndiags: {ds:?}\nsource:\n{src}",
            p.errors, r.errors
        )
    })?;
    validate_module(&unit.module)
        .map_err(|e| format!("ZIR validation failed: {e}\nsource:\n{src}"))?;
    Ok(())
}

#[test]
fn audit_shadowing_local_method_mutual_rec_lambda_else_and_primed_batch() -> TestRes {
    let src = r#"
may_fail(k: int) -> int | #errA(int) | #errB(int) =
    if k == 1 then #errA(7) else if k == 2 then #errB(9) else k;

main() -> int = {
    x = 100;
    y = 5;
    int.add_shadow(x: int) -> int = this + x + y;
    r_meth = 10.add_shadow(3);

    even(n: int) -> int = if n <= 0 then y else odd(n - 1);
    odd(x: int) -> int = if x <= 0 then 0 else even(x - 1) + 1;
    r_mut = even(4);

    f_lam = (x: int) -> x + y;
    r_lam = f_lam(2);

    r_else1 = may_fail(1) else { #errA(x) -> x + y, #errB(x) -> x + y };
    r_else2 = may_fail(2) else { #errA(x) -> x + y, #errB(x) -> x + y };

    sim = loop t {
        initial .a = 0;
        initial .b = 0;
        initial .c = 0;
        while t < 4;
        if t < 2 {
            a' = a + 1;
            b' = b + 2;
            c' = c + 3;
        } else {
            a' = a + 10;
            b' = b + 20;
            c' = c + 30;
        };
    };
    r_meth + r_mut + r_lam + r_else1 + r_else2 + sim.a + sim.b + sim.c + (x - 100)
};
"#;
    let val = elab_check_eval(src)?;
    assert_eq!(val, Some(Value::Int(Int::from(190))));
    Ok(())
}

#[test]
fn audit_coll_corpus_search_extrema_topk_reducers_and_cryptosafe() -> TestRes {
    let src = r#"
@cryptosafe
ct_find(xs: [int], target: int) -> int =
    xs.find(x -> x == target) else #none -> -1;

@cryptosafe
ct_find_last(xs: [int], target: int) -> int =
    xs.findLast(x -> x == target) else #none -> -1;

@cryptosafe
ct_only(xs: [int], target: int) -> int =
    xs.only(x -> x == target) else #none -> -1, #multiple -> -2;

@cryptosafe
ct_find_map(xs: [int], target: int) -> int =
    xs.findMap(x -> if x == target then x + 1 else #none) else #none -> -1;

main() -> int = {
    xs = [30, 10, 50, 20, 40];
    f1 = xs.find(x -> x > 20) else #none -> -1;
    f2 = xs.find((i, x) -> i >= 2 && x > 10) else #none -> -1;
    fl = xs.findLast(x -> x < 45) else #none -> -1;
    fa = xs.findAny(x -> x == 20) else #none -> -1;
    fk = xs.findKey(x -> x == 50) else #none -> -1;
    fe = match xs.findEntry(x -> x == 10) {
        #none -> -1,
        (k, v) -> k * 10 + v,
    };
    fm = xs.findMap(x -> if x > 40 then x + 1 else #none) else #none -> -1;
    o1 = [42].only;
    emp: [int] = [];
    o2 = emp.only else #empty -> 1, #multiple -> 2;
    op = xs.only(x -> x == 30) else #none -> -1, #multiple -> -2;

    r_hit = (1..=8).find(x -> x * x == 36) else #none -> -1;
    s_hit = Set(3, 7, 11).find(x -> x > 5) else #none -> -1;
    m = Map((1, 100), (2, 200));
    m_hit = m.find((k, v) -> k == 2 && v == 200) else #none -> -1;
    m_k = m.findKey(v -> v == 100) else #none -> -1;
    m_e = match m.findEntry(v -> v == 200) { #none -> -1, (k, v) -> k + v };
    bs = Bytes(65, 66, 67);
    b_hit = bs.find(b -> b == 66) else #none -> -1;

    lo = xs.min;
    hi = xs.max;
    (mm_lo, mm_hi) = xs.minMax;
    fst = xs.first;
    lst = xs.last;
    emin = emp.min else #empty -> -3;
    emax = emp.max else #empty -> -4;
    emm = match emp.minMax { #empty -> -5, (a, b) -> a + b };
    amin = xs.argMin(x -> x);
    amax = xs.argMax(x -> x);
    mby = xs.minBy(x -> 100 - x);
    xby = xs.maxBy(x -> 100 - x);
    m_amin = m.argMin(v -> v);
    m_amax = m.argMax(v -> v);

    t2 = xs.topK(2, by: x -> x);
    b2 = xs.bottomK(2, by: x -> x);
    t_def = xs.topK(2);
    b_def = xs.bottomK(2);
    t0 = xs.topK(0);

    fl_sum = xs.fold(0, (a, x) -> a + x);
    fr_sum = xs.foldr(0, (x, a) -> x - a);
    rd2 = xs.reduce((a, b) -> a + b, 10);
    rd1 = xs.reduce((a, b) -> a + b);
    rd_e = emp.reduce((a, b) -> a + b) else #empty -> -6;
    arr = (1..=3).toArray;

    si = xs.sum;
    sf = [1.0, 2.5].sum;
    sj = ["a", "b"].concat(",");
    fm2 = xs.flatMap(x -> [x, x + 1]);
    d_arr = xs::domain;
    d_map = m::domain;
    d_set = Set(1, 2)::domain;

    c1 = ct_find(xs, 50);
    c2 = ct_find_last(xs, 20);
    c3 = ct_only(xs, 30);
    c4 = ct_find_map(xs, 40);

    f1 + f2 + fl + fa + fk + fe + fm + o1 + o2 + op
        + r_hit + s_hit + m_hit + m_k + m_e + b_hit
        + lo + hi + mm_lo + mm_hi + fst + lst + emin + emax + emm
        + amin + amax + mby + xby + m_amin + m_amax
        + t2.len + b2.len + t_def.len + b_def.len + t0.len
        + fl_sum + fr_sum + rd2 + rd1 + rd_e + arr.len
        + si + (if sf > 0.0 then 1 else 0) + sj.len + fm2.len
        + d_arr.len + d_map.len + d_set.len
        + c1 + c2 + c3 + c4
};
"#;
    elab_only(src)
}

#[test]
fn audit_loop_lookback_frames_faceted_and_multigen_for() -> TestRes {
    let src = r#"
top_walk = loop t {
    while t < 6;
    initial .a = 1;
    initial .b = 10;
    initial top_walk::frames[-2].a = 0;
    initial top_walk::frames[-2].b = 5;
    prev = top_walk::frames[t - 2];
    c0 = top_walk::frames[-2].a;
    a' = prev.a + 1;
    b' = prev.b + 2 + c0;
    until a > 500;
};

make_walk(n: int) = {
    w = loop t {
        while t < n;
        initial .x = 1;
        prev = w::frames[t - 1];
        x' = prev.x + 1;
    };
    w
};

probe_loops(k0: int, k2: int) -> int = {
    unb = top_walk::frames[k0] else #notFound -> ({ a: -1, b: -1 });
    bnd = (top_walk::frames with bound(3))[k2] else #notFound -> ({ a: -2, b: -2 });
    len_s = top_walk::len;

    hist = loop t {
        while t < 5;
        initial .p = 1;
        prev = hist::frames[t - 1];
        p' = prev.p + 1;
    };
    hf = hist::frames[k0] else #outOfBounds -> ({ p: -1 });

    mg = for i in 0..<3, j in 0..<3 where i + j > 1 {
        if i == 2 && j == 2 { break; };
        i * 10 + j
    };

    mw = make_walk(4);
    unb.a + bnd.b + len_s + hf.p + mg.len + mw.x
};

main() -> int = probe_loops(0, 2);
"#;
    elab_only(src)
}

#[test]
fn audit_r7_wire_units_keypaths_and_linalg() -> TestRes {
    // 1. R7 rt_compile + store wiring
    let r7_src = r#"
scale(k: int, x: int) -> int = x * k + 1;
main() -> int = {
    f = compile(scale, 3);
    g = compile((y: int) -> y * 2 + 5);
    h = compile(scale, 3, workLimit: 100000, memLimit: 1048576);
    s = store_open("v1:ledger:file:transactional:id=i64!pk,bal=i32", ":memory:") else _ -> -1;
    tx0 = store_begin(s) else _ -> -1;
    tx1 = store_put(tx0, "a1", { id: 1, bal: 25 }) else _ -> -1;
    _g1 = store_commit(tx1) else _ -> -1;
    f(10) + g(4) + h(2)
};
"#;
    elab_only(r7_src)?;

    // 2. Unit rewrites (integer bit/B + affine C/F)
    let unit_src = r#"
f(x: int with units("bit")) -> int with units("bit") = x;
g(y: int with units("B")) -> int with units("bit") = f(y);
h(y: int with units("bit"), z: int with units("B")) -> bool = y < z;
k(y: int with units("bit")) -> int with units("B") = y.to("B");
temp_f(c: f64 with units("degC")) -> f64 with units("K") = c.to("K");
main() -> int = {
    t = temp_f(100.0 with units("degC")) without units("K");
    if h(7 with units("bit"), 1 with units("B")) && t > 200.0 {
        (g(3 with units("B")) without units("bit")) + (k(16 with units("bit")) without units("B"))
    } else { 0 }
};
"#;
    elab_only(unit_src)?;

    // 3. Keypaths, origin, keypath_shard, and ::names
    let kp_src = r#"
struct Cell { x: int }
main() -> int = {
    m = Map((1, Map((10, Cell(x: 7)))), (2, Map()));
    flat = Map((2, 20), (1, 10));
    arr = [100, 200];
    s = Set(3, 1);
    kp1 = arr::keypath;
    kp2 = flat[2]::keypath;
    kp3 = m[1][10].x::keypath;
    ori = arr[1]::origin;
    kps1 = m::keypaths;
    kps2 = keypaths(s);
    sh1 = keypath_shard((1, "a"), 1, 16);
    sh2 = keypath_shard(42, 1, 8);
    kp1.len + kp2.len + kp3.len + ori.keypath.len + kps1.len + kps2.len + sh1 + sh2
};
"#;
    elab_only(kp_src)?;

    // 4. Linalg specialization & structured matrix kinds
    let la_src = r#"
matmul(a: [[f64]], b: [[f64]]) -> [[f64]] = a;
batched_matmul(a: [[[f64]]], b: [[[f64]]]) -> [[[f64]]] = a;
matvec(a: [[f64]], v: [f64]) -> [f64] = v;
dot(a: [f64], b: [f64]) -> f64 = 0.0;
outer(a: [f64], b: [f64]) -> [[f64]] = [a];
cross3(a: [f64], b: [f64]) -> [f64] = a;
cross7(a: [f64], b: [f64]) -> [f64] = a;
solve(a: [[f64]], b: [f64]) -> [f64] = b;
inv(a: [[f64]]) -> [[f64]] = a;
struct DiagM { alg_tag: #diagonal, d: [f64] }
struct UpperM { alg_tag: #upperTriangular, d: [f64] }
struct LowerM { alg_tag: #lowerTriangular, d: [f64] }
struct SymM { alg_tag: #symmetric, d: [f64] }
smm(a: DiagM, b: [[f64]]) -> [[f64]] = b;
main() -> int = {
    a = [[1.0, 2.0], [3.0, 4.0]];
    v = [1.0, 2.0];
    ba = [a];
    r1 = matmul(a, a);
    r2 = batched_matmul(ba, ba);
    r3 = matvec(a, v);
    r4 = dot(v, v);
    r5 = outer(v, v);
    r6 = cross3([1.0, 0.0, 0.0], [0.0, 1.0, 0.0]);
    r7 = cross7([1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0]);
    r8 = solve(a, v);
    r9 = inv(a);
    d = DiagM(alg_tag: #diagonal, d: v);
    u = UpperM(alg_tag: #upperTriangular, d: v);
    l = LowerM(alg_tag: #lowerTriangular, d: v);
    s = SymM(alg_tag: #symmetric, d: v);
    _sm = smm(d, a);
    r1.len + r2.len + r3.len + (if r4 >= 0.0 then 1 else 0)
        + r5.len + r6.len + r7.len + r8.len + r9.len
        + u.d.len + l.d.len + s.d.len
};
"#;
    elab_only(la_src)
}

#[test]
fn audit_reduce_and_ad_lowering() -> TestRes {
    // 1. Reduce with bool short-circuit, seq concat, fallible lhs/rhs, and annotated op
    let red_src = r#"
may_xs(ok: bool) -> [int] | #bad = if ok then [1, 2, 3] else #bad;
may_fn(ok: bool) -> ((int, int) -> int) | #badFn = if ok then ((a: int, b: int) -> a + b) else #badFn;
main() -> int = {
    s1 = [1, 2, 3] >< (+) else #empty -> 0;
    s2 = [true, false, true] >< (&&) else #empty -> false;
    s3 = [false, true] >< (||) else #empty -> false;
    s4 = [[1], [2, 3]] >< (++) else #empty -> [];
    s5 = (may_xs(true) >< (+)) else #empty -> 0, #bad -> -1;
    s6 = ([1, 2, 3] >< may_fn(true)) else #empty -> 0, #badFn -> -2;
    s1 + (if s2 then 1 else 0) + (if s3 then 2 else 0) + s4.len + s5 + s6
};
"#;
    elab_only(red_src)?;

    // 2. AD: grad value & call, jvp, 2-stage vjp pullback pair, 3-arg vjp, array primal
    let ad_src = r#"
cubic(x: f64) -> f64 = x * x * x + 2.0 * x;
vec_fn(x: f64) -> [f64] = [x * x, x + 1.0];
main() -> f64 = {
    d1 = grad(cubic, 2.0);
    gf = grad(cubic);
    d2 = gf(3.0);
    (_, dj) = jvp(cubic, 2.0, 1.0);
    (y0, pb) = vjp(cubic, 2.0);
    dv1 = pb(1.0);
    (_, dv2) = vjp(cubic, 2.0, 1.0);
    (vy, _) = jvp(vec_fn, 2.0, 1.0);
    d1 + d2 + dj + y0 + dv1 + dv2 + (if vy.len > 0 then 1.0 else 0.0)
};
"#;
    elab_only(ad_src)
}

#[test]
fn audit_faceted_loop_inline_mut_places_pat_and_reduce_params() -> TestRes {
    // 1. Direct loop method inline, ranged neg lookback, whole-frame local exclusion, opaque fallback
    let loop_src = r#"
top_sim = loop t { while t < 3; initial .a = 1; a' = a + 2; };
top_blk = { step = 2; loop t { while t < 2; initial .a = 1; a' = a + step; } };
struct Stepper { lim: int }
Stepper.make_m(step: int) = loop t { while t < this.lim; initial .x = 0; x' = x + step; };
choose_loop(flag: bool) = if flag {
    loop t { while t < 2; initial .x = 1; x' = x + 1; }
} else {
    loop t { while t < 3; initial .x = 10; x' = x + 2; }
};
run_all(d_ok: int, d_zero: int) -> int = {
    top_f0 = top_sim::frames[0] else #notFound -> ({ a: -1 });
    top_blk_f0 = top_blk::frames[0] is #notFound;
    pat_fr = match choose_loop(true) { s -> s::frames[0] is #notFound };
    if_fr = (if true { top_sim } else { top_sim })::frames[0] is #notFound;
    dir_len = (loop t { while t < 2; initial .x = 0; x' = x + 1; })::len;
    dir_fr = (loop t { while t < 2; initial .x = 5; x' = x + 1; })::frames[0] else #notFound -> ({ x: -1 });
    chosen = choose_loop(true);
    chosen_len = chosen::len;
    chosen_fr = chosen::frames[0] is #notFound;
    st = Stepper(lim: 3);
    m_ok = st.make_m(4 div d_ok);
    m_ok_len = m_ok::len;
    m_fr = st.make_m(4 div d_ok);
    m_fr0 = m_fr::frames[0] is #notFound;
    m_err = st.make_m(4 div d_zero);
    m_err_is = m_err is #divByZero;
    dyn_walk = loop t {
        while t < 4;
        initial .p = 1;
        initial dyn_walk::frames[i in -3..<-1].p = -i * 10;
        type LoopT = int;
        @doc("s") .step_v: LoopT = t + 1;
        prev_neg = dyn_walk::frames[-2].p;
        p' = p + prev_neg + step_v - step_v;
    };
    dyn_f0 = dyn_walk::frames[0] else #notFound -> ({ p: -1, step_v: 0 });
    uf_walk = loop t {
        while t < 3;
        initial .p = 1;
        initial h = 10;
        u = t + 1;
        prev_f = uf_walk::frames[t - 1];
        p' = prev_f.p + u;
        h' = h + 1;
        until h' < 0;
    };
    top_f0.a + dir_len + dir_fr.x + chosen_len + m_ok_len + dyn_f0.p + uf_walk.p
        + (if top_blk_f0 || pat_fr || if_fr || chosen_fr || m_fr0 || m_err_is { 1 } else { 0 })
};
main() -> int = run_all(2, 0);
"#;
    elab_only(loop_src)?;

    // 2. Nested mutating method places (struct field -> array/map index), atom slot pats, param reduce
    let misc_src = r#"
int.bump(n: int) -> int = this + n;
struct Holder { arr: [int], mp: Map(int, int) }
mk_atom(k: int) -> #pair(a: int, b: int) | #e1(int) | #e2(int) =
    if k == 0 then #pair(a: 1, b: 20) else if k == 1 then #e1(7) else #e2(9);
reduce_params(xs: [int], bs: [bool], xss: [[int]]) -> int = {
    a = xs >< (+) else #empty -> 0;
    b = bs >< (&&) else #empty -> false;
    c = bs >< (||) else #empty -> false;
    d = xss >< (++) else #empty -> [];
    e = xs >< ((x: int, y: int) -> x + y) else #empty -> 0;
    a + (if b then 1 else 0) + (if c then 2 else 0) + d.len + e
};
main() -> int = {
    h = Holder(arr: [10, 20], mp: Map((0, 5)));
    r1 = h.arr[0]*.bump(3) else #outOfBounds -> 0;
    r2 = h.mp[0]*.bump(4) else #notFound -> 0;
    p1 = match mk_atom(0) { #pair(a: 1, b: b) -> b, #pair(a: _, b: b) -> b, #e1(v) -> v, #e2(v) -> v };
    p2 = match mk_atom(1) { #pair(a: _, b: b) -> b, #e1(v) -> v, #e2(v) -> v };
    rp = reduce_params([1, 2], [true, false], [[1], [2]]);
    r1 + r2 + p1 + p2 + rp + (h.arr[0] else #outOfBounds -> 0)
};
"#;
    elab_only(misc_src)?;

    // 3. Final Slice D1 lowering edges
    let final_src = r#"
poly(x: f64) -> f64 = x * x * x;
d2_ad(x: f64) -> f64 = grad((t: f64) -> grad(poly, t), x);
str_interp_pass(s: Utf8String, k: int) -> Utf8String = { ov(x: int) -> int = x + k; ov(x: f64) -> f64 = x; f = (n: int) -> "${s}:${ov(n)}:${ov(1.0)}"; f(1) };
int.inc_m(d: int) -> int = this + d;
loop_branch_edges(n: int) = loop t {
    while t < n;
    initial .x = 0; initial .y = 0; initial .z = 0;
    if t < 2 { a = if t == 0 { x' = x + 1; 10 } else { x' = x + 2; 20 }; z' = z + a; _ = if t == 0 { y' = y + 3; 1 } else { y' = y + 4; 2 }; } else { k = match t { v where v > 2 -> { x' = x + v; v }, _ -> { x' = x + 1; 0 } }; y' = y + 1; z' = z + k; };
};
loop_mut_and_bare(n: int) = loop t {
    while t < n;
    initial acc = 0; initial p = 0; initial q = 0; initial a2 = 0; initial a3 = 0;
    _ = if t == 0 { 0 } else { @inline { acc*.inc_m(1); 0 } };
    if t == 1 { (p', _) = ({ q' = q + 1; p + 1 }, 0); r = p' + 1; _ = r; };
    _ = if t == 2 then a2*.inc_m(1) else 0;
    _ = match t { 3 -> a3*.inc_m(1), _ -> 0 };
    stdout <- "s"; acc + p + q + a2 + a3
};
push_decl_block(k: int) -> int = { @inline stdout <- "hi"; g = ((a, b): (int, int)) -> a + b + k; g((1, 2)) };
"#;
    elab_only(final_src)
}
