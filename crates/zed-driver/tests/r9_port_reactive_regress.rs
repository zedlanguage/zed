//! Regression suite for P24 Pure-Zed runtime, live-eval/live-patch, handle-table, and inventory:
//! - `P0-3`: `reactive_dag` exact input-tuple memo equality (`1` vs `1 + 2^42` hash collision);
//! - `P1-8`: `retained_port/handle_table.zed` 1:1 parity against Rust `SlotTableCore`;
//! - `P0-5`: `live_patch` `lp_apply_reactive_diff` preserves body-only dirty slots alongside sig edits;
//! - `P1-11`: `live_patch` & `live_eval` amortized O(1) pinned-page drain correctness;
//! - `P0-4`: `live_eval` `le_verify_nodes` derives `@cryptosafe`/`secret` from bytecode tape, rejecting tamper;
//! - `P1-3`: `inventory.zed` open-addressed probing beyond 32 consecutive bucket collisions (`40` keys).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source};
use zed_rt::retained_port::{
    DomDynamicAttrs, DomPortAdapter, DomStaticNode, DomTemplate, HandleId, PortId,
    RetainedPortAdapter, RetainedPortError,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, RtContext};

type TestRes = Result<(), Box<dyn Error>>;

fn load_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(p)?)
}

fn strip_main(src: &str) -> String {
    match src.rfind("\nmain(") {
        Some(idx) => src[..idx].to_owned(),
        None => src.to_owned(),
    }
}

fn run_zed_ints(tag: &str, src: &str, fn_name: &str) -> Result<Vec<i64>, Box<dyn Error>> {
    let mut unit = compile_source(tag, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{tag}:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing `{fn_name}`"))?;
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let module = elab.module.clone();
    let rc_plan = elab.rc_plan.clone();
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
    let items = match ctx.heap.inspect_obj_tag(out.as_ref(&ctx.heap)?)? {
        ObjTag::Array => ctx.heap.inspect_array_items(out.as_ref(&ctx.heap)?)?,
        ObjTag::PVecRoot => ctx.heap.inspect_pvec_items(out.as_ref(&ctx.heap)?)?,
        ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(out.as_ref(&ctx.heap)?)?,
        other => return Err(format!("expected list, got {other:?}").into()),
    };
    let vals: Result<Vec<i64>, Box<dyn Error>> = items
        .into_iter()
        .map(|w| w.as_int().ok_or_else(|| "non-int".into()))
        .collect();
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    vals
}

#[test]
fn p0_3_reactive_dag_memo_collision_exact_equality() -> TestRes {
    let src = format!(
        "{}\n{}\n{}",
        strip_main(&load_zed("zed/bootstrap_full/rt/reactive_dag/memo.zed")?),
        strip_main(&load_zed("zed/bootstrap_full/rt/reactive_dag.zed")?),
        r#"
test_p0_3() -> Vec(int) = {
    // Input 0 -> memoized node 1 (add input0 + 0). Two colliding values: `1` and `1 + 2^42`
    // produce identical 42-bit FNV hashes under the old key-only table, which would return `1`!
    local sp = RdagSpec(
        n_len: 2, node_id: [0, 1], stratum: [2, 2], action: [4, 3], max_entries: [0, 8],
        op: [3, 5], imm: [0, 0], lut_s: [0, 0], lut_l: [0, 0], lut_data: [],
        in_s: [0, 0], in_l: [0, 2], inputs: [0, 0],
        is_untrusted: [0, 0], is_secret: [0, 0], outputs: [1],
        memo_budget_bytes: 4096, max_untrusted_entries: 16, entry_overhead_bytes: 80
    );
    local st0 = rdag_compile(sp);
    local k_col = 1 + 4398046511104;
    local w1 = rdag_eval_wave(st0, [0], [1], [1]);
    local w2 = rdag_eval_wave(w1.state, [0], [1], [k_col]);
    local w3 = rdag_eval_wave(w2.state, [0], [1], [1]);
    [
        w1.out_vals[0] else #outOfBounds -> -1,
        w2.out_vals[0] else #outOfBounds -> -1,
        w2.memo_hits,
        w3.out_vals[0] else #outOfBounds -> -1,
        w3.memo_hits
    ]
};
main() -> int = 0;
"#
    );
    let got = run_zed_ints("p0_3_rdag.zed", &src, "test_p0_3")?;
    let k_col = 1i64 + (1i64 << 42);
    assert_eq!(got, vec![2, k_col * 2, 0, 2, 1]);
    Ok(())
}

#[test]
fn p0_3_reactive_dag_compaction_free_slot_reuse_no_corruption() -> TestRes {
    let src = format!(
        "{}\n{}",
        strip_main(&load_zed("zed/bootstrap_full/rt/reactive_dag/memo.zed")?),
        r#"
test_p0_3_compact() -> Vec(int) = {
    // Grow iv.len to 80 (> 64), evict slots 0..29 (iv_live = 20 < 40), then recycle ALL 30
    // free slots with same-length 2-int tuples so compaction runs AND reuses both OOB and
    // formerly-in-bounds stale offsets.
    local m1 = loop i {
        initial m = rdag_memo_new(4);
        while i < 40;
        m' = rdag_memo_insert_bounded(m, 0, i + 1, [1, 100 + i], RdagVal(tag: 1, data: 1000 + i), 0, 64, 80, 8192, 64)[0];
    }.m;
    local m2 = loop i {
        initial m = m1;
        while i < 30;
        m' = rdag_memo_evict(m, i, 80);
    }.m;
    local m3 = loop j {
        initial m = m2;
        while j < 30;
        m' = rdag_memo_insert_bounded(m, 0, 500 + j, [1, 5000 + j], RdagVal(tag: 1, data: 9000 + j), 0, 64, 80, 8192, 64)[0];
    }.m;
    local surv = loop i {
        initial ok = 0;
        while i < 10;
        local k = 30 + i;
        local sl = rdag_ht_find(m3, 0, k + 1, [1, 100 + k]);
        local bad = rdag_ht_find(m3, 0, k + 1, [1, 9999]);
        local val_ok = sl >= 0 && (m3.data[sl] else #outOfBounds -> -1) == 1000 + k && bad < 0;
        ok' = if val_ok { ok + 1 } else { ok };
    }.ok;
    local rec = loop j {
        initial ok = 0;
        while j < 30;
        local sl = rdag_ht_find(m3, 0, 500 + j, [1, 5000 + j]);
        local bad_z = rdag_ht_find(m3, 0, 500 + j, [0, 0]);
        local val_ok = sl >= 0 && (m3.data[sl] else #outOfBounds -> -1) == 9000 + j && bad_z < 0;
        ok' = if val_ok { ok + 1 } else { ok };
    }.ok;
    [surv, rec, m3.live_cnt]
};
main() -> int = 0;
"#
    );
    let got = run_zed_ints("p0_3_rdag_compact.zed", &src, "test_p0_3_compact")?;
    assert_eq!(got, vec![10, 30, 40]);
    Ok(())
}

fn rust_handle_table_trace() -> Result<Vec<i64>, Box<dyn Error>> {
    let mut rust_t = DomPortAdapter::new(PortId(1));
    let tmpl = DomTemplate {
        template_id: 1,
        static_nodes: vec![DomStaticNode {
            tag_id: 1,
            base_width: 10,
            base_height: 6,
            style_hash: 0,
        }],
    };
    let attrs = DomDynamicAttrs {
        theme_scale: 1,
        scroll_offset: 0,
        visible_flags: 0,
    };
    let h1 = rust_t.retain(&tmpl)?;
    let h2 = rust_t.retain(&tmpl)?;
    let rel1 = rust_t.release(h1).is_ok();
    let dup1 = matches!(
        rust_t.release(h1),
        Err(RetainedPortError::HandleAlreadyReleased(_))
    );
    let h3 = rust_t.retain(&tmpl)?;
    let stale1 = matches!(
        rust_t.patch(h1, &attrs),
        Err(RetainedPortError::HandleAlreadyReleased(_))
    );
    let unk = matches!(
        rust_t.patch(HandleId(9999), &attrs),
        Err(RetainedPortError::UnknownHandle(_))
    );
    let live2 = rust_t.patch(h2, &attrs).is_ok();
    let live3 = rust_t.patch(h3, &attrs).is_ok();
    Ok(vec![
        h1.0 as i64,
        h2.0 as i64,
        h3.0 as i64,
        i64::from(rel1),
        i64::from(dup1),
        i64::from(stale1),
        i64::from(unk),
        i64::from(live2),
        i64::from(live3),
        rust_t.live_handles() as i64,
    ])
}

#[test]
fn p1_8_handle_table_parity_with_rust_slot_table_core() -> TestRes {
    let expected = rust_handle_table_trace()?;
    let src = format!(
        "{}\n{}",
        strip_main(&load_zed(
            "zed/bootstrap_full/rt/retained_port/handle_table.zed"
        )?),
        r#"
test_p1_8() -> Vec(int) = {
    local a1 = rport_ht_alloc(rport_ht_new());
    local a2 = rport_ht_alloc(a1.table);
    local r1 = rport_ht_release(a2.table, a1.handle_id);
    local d1 = rport_ht_release(r1.table, a1.handle_id);
    local a3 = rport_ht_alloc(r1.table);
    local c_stale = rport_ht_check_live(a3.table, a1.handle_id);
    local c_unk = rport_ht_check_live(a3.table, 9999);
    local c2 = rport_ht_check_live(a3.table, a2.handle_id);
    local c3 = rport_ht_check_live(a3.table, a3.handle_id);
    [
        a1.handle_id, a2.handle_id, a3.handle_id,
        if r1.status == 0 { 1 } else { 0 },
        if d1.status == rport_ht_err_released() { 1 } else { 0 },
        if c_stale.status == rport_ht_err_released() { 1 } else { 0 },
        if c_unk.status == rport_ht_err_unknown() { 1 } else { 0 },
        if c2.status == 0 { 1 } else { 0 },
        if c3.status == 0 { 1 } else { 0 },
        a3.table.live
    ]
};
main() -> int = 0;
"#
    );
    let got = run_zed_ints("p1_8_ht.zed", &src, "test_p1_8")?;
    assert_eq!(got, expected);
    Ok(())
}

#[test]
fn p0_5_live_patch_dirty_union_and_p1_11_pinned_drain() -> TestRes {
    let src = format!(
        "{}\n{}",
        strip_main(&load_zed("zed/bootstrap_full/compiler/live_patch.zed")?),
        r#"
test_p0_5_p1_11() -> Vec(int) = {
    local cap = LpCap(granted_mask: 255, allow_splice: true);
    local s0 = lp_compute_sig_hash(1, 1, 0, 0, 0, 0);
    local s1 = lp_compute_sig_hash(1, 2, 0, 0, 0, 0);
    local a0 = lp_table_add_fn(cap, lp_table_new(), s0, 10, 0, []);
    local a1 = lp_table_add_fn(cap, a0[2], s0, 20, 0, [2]);
    local a2 = lp_table_add_fn(cap, a1[2], s0, 30, 0, []);
    // Mixed batch: slot 0 body-only edit + slot 1 signature edit (dirty cone [1, 2]).
    // Result dirty_slots MUST include ALL THREE slots {0, 1, 2}!
    local d = lp_apply_reactive_diff(cap, a2[2], [
        LpEditSpec(slot_id: 0, sig_hash: s0, alpha_hash: 11, required_caps: 0),
        LpEditSpec(slot_id: 1, sig_hash: s1, alpha_hash: 21, required_caps: 0)
    ]);
    local has0 = loop i { initial f = 0; while i < d.dirty_slots.len; f' = if (d.dirty_slots[i] else #outOfBounds -> -1) == 0 { 1 } else { f }; }.f;
    local has1 = loop i { initial f = 0; while i < d.dirty_slots.len; f' = if (d.dirty_slots[i] else #outOfBounds -> -1) == 1 { 1 } else { f }; }.f;
    local has2 = loop i { initial f = 0; while i < d.dirty_slots.len; f' = if (d.dirty_slots[i] else #outOfBounds -> -1) == 2 { 1 } else { f }; }.f;
    // P1-11: pin epoch 1, retire pages, verify drain keeps them while pinned, then reclaims all once unpinned!
    local t_pin = lp_pin_epoch(d.table, 1);
    local dr_pin = lp_drain_retired_pages(t_pin);
    local t_unp = lp_unpin_epoch(dr_pin[0], 1);
    local dr_unp = lp_drain_retired_pages(t_unp);
    [d.dirty_slots.len, has0, has1, has2, dr_pin[1], dr_unp[1], dr_unp[0].retired.len - dr_unp[0].retired_head]
};
main() -> int = 0;
"#
    );
    let got = run_zed_ints("p0_5_lp.zed", &src, "test_p0_5_p1_11")?;
    assert_eq!(got, vec![3, 1, 1, 1, 0, 2, 0]);
    Ok(())
}

#[test]
fn p0_4_live_eval_tamper_rejected_and_p1_3_inventory_40_collisions() -> TestRes {
    let le_src = format!(
        "{}\n{}\n{}\n{}",
        strip_main(&load_zed("zed/bootstrap_full/compiler/live_eval.zed")?),
        strip_main(&load_zed(
            "zed/bootstrap_full/compiler/live_eval/interp.zed"
        )?),
        strip_main(&load_zed(
            "zed/bootstrap_full/compiler/live_eval/table.zed"
        )?),
        r#"
test_p0_4() -> Vec(int) = {
    local cap = LeEvalCap(granted_caps: 255, allow_untrusted: false, allow_secret: true, max_ops: 256, max_memory_bytes: 65536);
    // Construct a real ZIR bytecode tape containing [attr_cryptosafe, secret_param, const(2), div, ret],
    // with valid alpha_hash and valid sig_hash for cryptosafe=false, while tampering metadata
    // (`cryptosafe: false, reads_secret: false`). Verifier MUST derive both from the tape and return -3!
    local ops = [le_op_attr_cryptosafe(), le_op_secret_param(), le_op_const_int(), le_op_div(), le_op_ret()];
    local aa = [1, 0, 2, 1, 3];
    local ab = [0, 0, 0, 2, 0];
    local ac = [0, 0, 0, 0, 0];
    local ah = le_hash_tape(ops, aa, ab, ac, 1, le_ty_int());
    local forged_sh = le_compute_sig_hash(1, le_ty_int(), 0, false);
    local forged = LeZirModule(
        ops: ops, arg_a: aa, arg_b: ab, arg_c: ac,
        param_count: 1, ret_ty: le_ty_int(), sig_hash: forged_sh, alpha_hash: ah,
        required_caps: 0, taint_level: le_taint_clean(),
        reads_secret: false, cryptosafe: false, rc_allocs: 1, rc_live_out: 1,
        node_ranks: [0, 1, 2, 3, 4], rank_from: [1, 2, 3], rank_to: [3, 3, 4], parse_err: 0
    );
    local v1 = le_verify_zir(cap, forged);
    // Also tamper a clean module's `sig_hash` -> must fail verification (-2), untampered passes (0)!
    local z_ok = le_compile_source_to_zir(cap, [120, 32, 43, 32, 49], 1, 0, le_taint_clean());
    local v2 = le_verify_zir(cap, z_ok with { sig_hash = z_ok.sig_hash + 1 });
    local v3 = le_verify_zir(cap, z_ok);
    [v1, v2, v3]
};
main() -> int = 0;
"#
    );
    let got_le = run_zed_ints("p0_4_le.zed", &le_src, "test_p0_4")?;
    assert_eq!(got_le, vec![-3, -2, 0]);

    // P1-3: 40 distinct raw keys all hashing to bucket 1 (multiples of 64 + 1 in cap=64) MUST all insert & lookup!
    let inv_src = format!(
        "{}\n{}",
        strip_main(&load_zed("zed/bootstrap_full/inventory.zed")?),
        r#"
test_p1_3() -> Vec(int) = {
    local raw = loop i { initial ks: Vec(int) = []; while i < 40; ks' = ks.push(i * 64 + 1); }.ks;
    local built = inv_hash_table_build_raw(64, raw);
    local found = loop i {
        initial ok = 0;
        while i < 40;
        local v = inv_hash_table_lookup_raw(built[0], built[1], built[2], i * 64 + 1);
        ok' = if v == i + 1 { ok + 1 } else { ok };
    }.ok;
    local miss = inv_hash_table_lookup_raw(built[0], built[1], built[2], 999999);
    // Full table overflow check: 9 keys into cap 8 must fail closed with mask == -1.
    local full_ks = [1, 2, 3, 4, 5, 6, 7, 8, 9];
    local ovf = inv_hash_table_build_raw(8, full_ks);
    [built[2], found, miss, ovf[2]]
};
main() -> int = 0;
"#
    );
    let got_inv = run_zed_ints("p1_3_inv.zed", &inv_src, "test_p1_3")?;
    assert_eq!(got_inv, vec![63, 40, -1, -1]);
    Ok(())
}
