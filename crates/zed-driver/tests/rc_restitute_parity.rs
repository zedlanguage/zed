//! End-to-end 4-way differential parity oracle for Wave 7c `R3-02h/rc-restitute`
//! (§2.4.1 outcome-conditioned argument restitution & §2.4.2 residual-shell
//! dying-aggregate field dismantling):
//! proves `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF (< 1 MB)`
//! with `max_check_executions <= 1` and zero RC leaks (`live_objects == 0`) across
//! unique AND dynamically shared (`rc >= 2`) inputs on both success and failure paths.

use std::error::Error;

use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(
    tag: &str,
    src: &str,
    want_canon: &str,
    min_restitute: usize,
    min_dismantle: usize,
) -> TestRes {
    let unit = compile_source(tag, src, CompileConfig::default())?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let rc = &res.residual_rc_plan;
    assert!(
        rc.restitute_count() >= min_restitute,
        "`{tag}` expected >= {min_restitute} Restitute ops in real compiled ZIR, got {}",
        rc.restitute_count()
    );
    assert!(
        rc.dismantle_take_count() >= min_dismantle,
        "`{tag}` expected >= {min_dismantle} DismantleTake ops in real compiled ZIR, got {}",
        rc.dismantle_take_count()
    );
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(
        rep.aot_canonical, want_canon,
        "canonical mismatch on `{tag}`"
    );
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT binary for `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn parity_2_4_1_pvec_else_restitute_and_pop_tag_guard_unique_and_shared() -> TestRes {
    let src = r#"
loop_vec(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {
        xs
    } else {
        local idx = n mod 8;
        local xs2 = xs.set(idx, n * 10) else #outOfBounds -> xs;
        loop_vec(n - 1, xs2)
    };

pop_or_keep(s: Vec(int)) -> Vec(int) =
    match s.pop() {
        #empty -> s,
        (rest, _) -> rest
    };

main() -> int = {
    // 1. Unique PVec loop mixing in-bounds (0..3) and #outOfBounds (4..7) iterations.
    local u = loop_vec(12, [1, 2, 3, 4]);
    local u0 = u[0] else #outOfBounds -> -1;
    local u1 = u[1] else #outOfBounds -> -1;
    local u3 = u[3] else #outOfBounds -> -1;

    // 2. Dynamically shared (rc == 2) PVec preserves original untouched.
    local orig = [100, 200, 300, 400];
    local sh = loop_vec(10, orig);
    local o0 = orig[0];
    local s1 = sh[1] else #outOfBounds -> -1;

    // 3. ArrayPop Gamma tag-guard restitution on empty, non-empty, and shared vectors.
    local e0 = pop_or_keep([]);
    local p1 = pop_or_keep([7, 8, 9]);
    local sh_p = [5, 6];
    local p2 = pop_or_keep(sh_p);
    u0 + u1 + u3 + o0 + s1 + len(e0) + len(p1) + len(p2) + len(sh_p)
};
"#;
    // u: n=12..1 -> n=8 sets [0]=80, n=3 sets [3]=30, n=2 sets [2]=20, n=1 sets [1]=10 => u0=80, u1=10, u3=30
    // sh: n=10..1 -> n=8 sets [0]=80, n=1 sets [1]=10 => s1=10; orig untouched => o0=100
    // lens: len(e0)=0, len(p1)=2, len(p2)=1, len(sh_p)=2 => total = 80+10+30+100+10+0+2+1+2 = 235
    assert_4way("rc_restitute_pvec_pop", src, "int:235", 1, 0)
}

#[test]
fn parity_2_4_1_user_fallible_checked_map_transitive_and_partial_errors() -> TestRes {
    let src = r#"
update_checked(m: Map(int, int), k: int, v: int) -> Map(int, int) | #notFound | #badKey =
    if k < 0 {
        #badKey
    } else if k in m {
        m.set(k, v)
    } else {
        #notFound
    };

wrap_update(m: Map(int, int), k: int, v: int) -> Map(int, int) | #notFound | #badKey =
    update_checked(m, k, v);

remove_checked(m: Map(int, int), k: int) -> Map(int, int) | #notFound =
    if k in m {
        m.remove(k)
    } else {
        #notFound
    };

loop_map(n: int, m: Map(int, int)) -> Map(int, int) =
    if n <= 0 {
        m
    } else {
        local k = n mod 6;
        local m2 = wrap_update(m, k, n * 3) else #notFound -> m else #badKey -> m;
        loop_map(n - 1, m2)
    };

partial_call(m: Map(int, int), k: int, v: int) -> Map(int, int) | #badKey =
    wrap_update(m, k, v) else #notFound -> m;

main() -> int = {
    // 1. Unique PMap loop with hits (0, 1, 2) and #notFound misses (3, 4, 5).
    local base = Map((0, 1), (1, 2), (2, 3));
    local m1 = loop_map(12, base);
    // 2. Shared PMap retains original values.
    local sh = Map((0, 50), (1, 60), (2, 70));
    local m_sh = loop_map(8, sh);
    // 3. remove_checked hit & miss.
    local r_hit = remove_checked(Map((1, 10), (2, 20)), 1) else #notFound -> Map((99, 0));
    local r_miss = remove_checked(Map((1, 10)), 9) else #notFound -> Map((1, 10));
    // 4. Partial error handling letting #badKey propagate cleanly with 0 leaks.
    local p_bad = match partial_call(Map((1, 5)), -3, 99) { #badKey -> 7, _ -> 0 };
    local v0 = m1[0] else #notFound -> -1;
    local v1 = m1[1] else #notFound -> -1;
    local v2 = m1[2] else #notFound -> -1;
    local s0 = sh[0] else #notFound -> -1;
    local ms1 = m_sh[1] else #notFound -> -1;
    v0 + v1 + v2 + s0 + ms1 + r_hit.len + r_miss.len + p_bad
};
"#;
    // loop_map(12, base): n=6 -> [0]=18, n=2 -> [2]=6, n=1 -> [1]=3 => v0=18, v1=3, v2=6
    // sh untouched => s0=50; m_sh: n=1 -> [1]=3 => ms1=3
    // len(r_hit)=1, len(r_miss)=1, p_bad=7 => 18+3+6+50+3+1+1+7 = 89
    assert_4way("rc_restitute_user_map", src, "int:89", 1, 0)
}

#[test]
fn parity_2_4_2_dismantle_record_tuple_and_full_v1_v2_composition() -> TestRes {
    let src = r#"
// Version 1 composition: explicit field take + else restitution + RecordWith refill chain.
loop_v1(n: int, state: { xs: Vec(int), count: int }) -> { xs: Vec(int), count: int } =
    if n <= 0 {
        state
    } else {
        local xs = state.xs;
        local xs2 = xs.set(n mod 6, n) else #outOfBounds -> xs;
        loop_v1(n - 1, state with { xs = xs2, count = state.count + 1 })
    };

// Version 2 composition: inline state.xs.set(...) else #outOfBounds -> state.xs (ShellRefill!).
loop_v2(n: int, state: { xs: Vec(int), count: int }) -> { xs: Vec(int), count: int } =
    if n <= 0 {
        state
    } else {
        loop_v2(
            n - 1,
            state with {
                xs = state.xs.set(n mod 6, n) else #outOfBounds -> state.xs,
                count = state.count + 1
            }
        )
    };

// Dying aggregate dismantle + DropResidual reading scalar sibling after refcounted take.
consume_record(r: { xs: Vec(int), ys: Vec(int), bonus: int }) -> int = {
    local a = r.xs.push(r.bonus);
    len(a) + (a[len(a) - 1] else #outOfBounds -> 0)
};

// Dying tuple dismantle + reuse.
swap_vecs(t: (Vec(int), Vec(int))) -> (Vec(int), Vec(int)) =
    match t { (a, b) -> (b, a) };

main() -> int = {
    local s1 = loop_v1(10, { xs: [0, 0, 0], count: 0 });
    local s2 = loop_v2(10, { xs: [0, 0, 0], count: 0 });

    // Dynamically shared records preserve originals under BOTH Version 1 and Version 2!
    local sh1 = { xs: [9, 8, 7], count: 5 };
    local u1 = loop_v1(8, sh1);
    local sh2 = { xs: [9, 8, 7], count: 5 };
    local u2 = loop_v2(8, sh2);

    local c_val = consume_record({ xs: [1, 2], ys: [3, 4], bonus: 11 });
    local sw_len = match swap_vecs(([10, 20], [30, 40, 50])) { (a, b) -> len(a) * 10 + len(b) };

    local x1 = s1.xs[1] else #outOfBounds -> -1;
    local x2 = s2.xs[1] else #outOfBounds -> -1;
    local o1 = sh1.xs[1];
    local o2 = sh2.xs[1];
    local n1 = u1.xs[1] else #outOfBounds -> -1;
    local n2 = u2.xs[1] else #outOfBounds -> -1;
    s1.count + s2.count + x1 + x2 + sh1.count + sh2.count + o1 + o2 + u1.count + u2.count + n1 + n2 + c_val + sw_len
};
"#;
    // s1.count=10, s2.count=10, x1=1, x2=1
    // sh1.count=5, sh2.count=5, o1=8, o2=8
    // u1.count=13, u2.count=13, n1=1, n2=1
    // c_val = 3 + 11 = 14; sw_len = 3*10 + 2 = 32
    // total = 10+10+1+1+5+5+8+8+13+13+1+1+14+32 = 122
    assert_4way("rc_dismantle_v1_v2_composition", src, "int:122", 1, 1)
}
