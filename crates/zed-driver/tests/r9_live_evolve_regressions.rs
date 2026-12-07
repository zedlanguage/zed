//! Pure-Zed `live_evolve.zed` + `live_evolve/recovery.zed` 4-tier recovery,
//! strict RFC-8259 JSON, P16 regression, and mutation-control tests.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, RunConfig, compile_source, run_jit};

type TestRes = Result<(), Box<dyn Error>>;

const COORD_BUNDLE: &[&str] = &[
    "zed/tooling/repl/futamura_zir.zed",
    "zed/tooling/live_evolve/recovery.zed",
    "zed/tooling/live_evolve.zed",
];

fn skip_ws(b: &[u8], p: &mut usize) {
    while matches!(b.get(*p), Some(b' ' | b'\t' | b'\r' | b'\n')) {
        *p += 1;
    }
}

fn json_str(b: &[u8], p: &mut usize) -> Result<(), String> {
    if b.get(*p) != Some(&b'"') {
        return Err(format!("expected quote at {}", *p));
    }
    *p += 1;
    while let Some(&c) = b.get(*p) {
        *p += 1;
        if c == b'"' {
            return Ok(());
        }
        if c == b'\\' {
            let e = *b.get(*p).ok_or("dangling escape")?;
            *p += 1;
            if e == b'u' {
                let sl = b.get(*p..*p + 4).ok_or("short \\u")?;
                if !sl.iter().all(u8::is_ascii_hexdigit) {
                    return Err("bad \\u hex".to_owned());
                }
                *p += 4;
            } else if !matches!(e, b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't') {
                return Err(format!("bad escape {e}"));
            }
        } else if c < 0x20 {
            return Err(format!("control byte {c}"));
        }
    }
    Err("unterminated string".to_owned())
}

fn json_val(b: &[u8], p: &mut usize, d: usize) -> Result<(), String> {
    if d > 64 {
        return Err("depth exceeded".to_owned());
    }
    skip_ws(b, p);
    for kw in [&b"true"[..], b"false", b"null"] {
        if b[*p..].starts_with(kw) {
            *p += kw.len();
            return Ok(());
        }
    }
    let ch = *b.get(*p).ok_or("eof")?;
    if ch == b'"' {
        return json_str(b, p);
    }
    if ch == b'{' || ch == b'[' {
        let (obj, close) = (ch == b'{', if ch == b'{' { b'}' } else { b']' });
        *p += 1;
        skip_ws(b, p);
        if b.get(*p) == Some(&close) {
            *p += 1;
            return Ok(());
        }
        loop {
            if obj {
                skip_ws(b, p);
                json_str(b, p)?;
                skip_ws(b, p);
                if b.get(*p) != Some(&b':') {
                    return Err("expected ':'".to_owned());
                }
                *p += 1;
            }
            json_val(b, p, d + 1)?;
            skip_ws(b, p);
            match b.get(*p) {
                Some(&b',') => *p += 1,
                Some(&c) if c == close => {
                    *p += 1;
                    return Ok(());
                }
                _ => return Err("bad delimiter".to_owned()),
            }
        }
    }
    if ch == b'-' {
        *p += 1;
    }
    match b.get(*p) {
        Some(&b'0') => *p += 1,
        Some(b'1'..=b'9') => {
            *p += 1;
            while matches!(b.get(*p), Some(b'0'..=b'9')) {
                *p += 1;
            }
        }
        _ => return Err(format!("bad token at {}", *p)),
    }
    Ok(())
}

fn validate_rfc8259_json(s: &str) -> Result<(), String> {
    let mut p = 0;
    json_val(s.as_bytes(), &mut p, 0)?;
    skip_ws(s.as_bytes(), &mut p);
    if p == s.len() {
        Ok(())
    } else {
        Err(format!("trailing bytes at {p}"))
    }
}

fn unescape_surface_string(surf: &str) -> Result<String, String> {
    let inner = surf
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .ok_or("unquoted")?;
    let (mut out, mut it) = (String::with_capacity(inner.len()), inner.chars());
    while let Some(c) = it.next() {
        if c == '\\' {
            let e = it.next().ok_or("dangling escape")?;
            out.push(match e {
                '"' => '"',
                '\\' => '\\',
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                o => o,
            });
        } else {
            out.push(c);
        }
    }
    Ok(out)
}

fn assemble(paths: &[&str]) -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for &p in paths {
        out.push_str(&fs::read_to_string(format!(
            "{}/../../{p}",
            env!("CARGO_MANIFEST_DIR")
        ))?);
        out.push('\n');
    }
    Ok(out)
}

fn compile_checked(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let u = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !u.has_errors(),
        "[{name}] {}",
        u.render_diagnostics(DiagFormat::Plain)
    );
    Ok(u)
}

fn run_jit_canonical(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let out = run_jit(
        &compile_checked(&format!("{tag}.zed"), src)?,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.live_objects, 0, "[{tag}] leaked objects");
    Ok(out.canonical)
}

const FOUR_TIER_JSON_DRIVER: &str = r#"
mk_snap(sb: bool, osr: int, wc: int, idemp: int, pres: int) -> LevStackSnap = LevStackSnap(
    depth: 2, sandbox_mode: sb, wave_checkpoint_depth: 0, frame_slot: [0, 1], frame_local_rcs: [1, 2],
    frame_must_consume: [0, 1], frame_uncommitted_txn: [0, 1], frame_port_log_cursor: [0, 1],
    frame_osr_ready: [1, osr], frame_schema_compat: [0, 0], frame_stale_closure: [0, 0],
    frame_port_reads_logged: [1, 1], frame_ext_write_count: [0, wc], frame_ext_write_idemp: [0, idemp], frame_ext_write_preserved: [0, pres],
);
main() -> Utf8String = {
    local caps = lev_cap_eval() + lev_cap_live_patch() + lev_cap_sandbox_replay();
    local dep = [0, 2, 0, 0]; local tomb = [0, 0, 0, 0];
    local gz = fzir_build_affine_fn(3, 4, lev_cap_live_patch());
    local s0 = lev_decide_stack_recovery(mk_snap(false, 0, 0, 0, 0), [0, 0, 0, 0], tomb, 2, caps);
    local s1 = lev_decide_stack_recovery(mk_snap(false, 1, 0, 0, 0), dep, tomb, 2, caps);
    local s2 = lev_decide_stack_recovery(mk_snap(false, 0, 1, 1, 1), dep, tomb, 2, caps);
    local s3d = lev_decide_stack_recovery(mk_snap(false, 0, 1, 1, 0), dep, tomb, 2, caps);
    local s3n = lev_decide_stack_recovery(mk_snap(false, 0, 1, 0, 1), dep, tomb, 2, caps);
    local s3b = lev_decide_stack_recovery(mk_snap(true, 0, 1, 0, 0), dep, tomb, 2, caps);
    local s3x = lev_decide_stack_recovery(mk_snap(true, 0, 1, 0, 0), dep, tomb, 2, lev_cap_eval());
    local sc1 = lev_check_security(caps, lev_cap_live_patch(), 3, 4, gz, true, false, false);
    local sc2 = lev_check_security(caps + lev_cap_secret(), lev_cap_live_patch(), 3, 4, gz, true, true, false);
    local sc3 = lev_check_security(caps, lev_cap_live_patch(), 3, 4, gz, false, true, true);
    local eg = lev_verify_envelope(lev_env_magic(), 1, 1, 0, 99, 1001, 64, lev_expected_env_digest(1, 99, 1001, 64));
    local eb = lev_verify_envelope(lev_env_magic(), 1, 1, 0, 99, 1001, 64, 12345);
    local po = lev_patch_wave(lev_build_coord(4, caps, 2), LevPatchReq(
        slot_id: 1, new_alpha: 9001, new_sig: 1001, new_mul: 3, new_add: 4, req_caps: lev_cap_live_patch(),
        zir: gz, uses_secret: false, is_untrusted: false, writes_ext: false, force_native: true, dirty_roots: [1], new_root_hash: 8888, capture_changed: false,
    ), mk_snap(false, 0, 1, 1, 1));
    local ok = s0.recovery_tier == lev_rec_tier0() && s1.recovery_tier == lev_rec_tier1_osr()
        && s2.recovery_tier == lev_rec_tier2_rewind() && s2.idempotent_tier2_promotions == 1
        && s3d.recovery_tier == lev_rec_tier3_defer() && s3d.idempotent_tier2_promotions == 0
        && s3n.recovery_tier == lev_rec_tier3_defer() && s3b.recovery_tier == lev_rec_tier3_checkpoint()
        && s3x.recovery_tier == lev_rec_tier3_defer() && sc1 == lev_err_cap_denied()
        && sc2 == lev_err_cap_denied() && sc3 == lev_err_cap_denied() && eg == lev_ok() && eb == lev_err_envelope()
        && po.ok && po.recovery_tier == lev_rec_tier2_rewind() && po.idempotent_tier2_promotions == 1
        && lev_int_str(-9223372036854775807 - 1) == "-9223372036854775808";
    if !ok { "{\"ok\":false}" } else { lev_format_verify_report_json(po.coord, po.checkpoint, po.tier, po.recovery_tier, po.duplicated_external_writes) }
};
"#;

#[test]
fn r9_live_evolve_4tier_and_rfc8259_json_zed() -> TestRes {
    let src = format!("{}\n{FOUR_TIER_JSON_DRIVER}", assemble(COORD_BUNDLE)?);
    let jit_out = run_jit(
        &compile_checked("r9_live_evolve_4tier.zed", &src)?,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit_out.live_objects, 0);
    let raw_json = unescape_surface_string(&jit_out.surface)?;
    validate_rfc8259_json(&raw_json).map_err(|e| format!("bad JSON: {e}: {raw_json}"))?;
    assert!(
        validate_rfc8259_json("{\"bad\":}").is_err()
            && validate_rfc8259_json("{\"a\":1} junk").is_err()
    );
    assert!(!raw_json.contains("four_mode_agreed") && !raw_json.contains("aot_verified"));
    for needle in [
        "\"schema\":\"zed.live_evolve.verify.v1\"",
        "\"ok\":true",
        "\"recovery_tier\":\"Tier2PureRewindReplay\"",
        "\"idempotent_tier2_promotions\":1",
        "\"retired_code_pages\":0",
        "\"leaked_objects\":0",
        "\"duplicated_external_writes\":0",
    ] {
        assert!(raw_json.contains(needle), "missing {needle}: {raw_json}");
    }
    Ok(())
}

const P16_WPB_REGRESSIONS_DRIVER: &str = r#"
mk_req_b(sid: int, a: int, s: int, m: int, d: int, z: FzirModule) -> LevPatchReq = LevPatchReq(
    slot_id: sid, new_alpha: a, new_sig: s, new_mul: m, new_add: d, req_caps: lev_cap_live_patch(),
    zir: z, uses_secret: false, is_untrusted: false, writes_ext: false, force_native: true,
    dirty_roots: [], new_root_hash: 5000, capture_changed: false,
);
main() -> (bool, int, int, int, int) = {
    local caps = lev_cap_eval() + lev_cap_live_patch();
    local c4 = lev_build_coord(4, caps, 3);
    local p01_bad = lev_patch_wave(c4, mk_req_b(0, 7777, 1000, 5, 7, fzir_build_affine_fn(5, 8, 512)), lev_idle_stack());
    local p01_ok = lev_patch_wave(c4, mk_req_b(0, 7777, 1000, 5, 7, fzir_build_affine_fn(5, 7, 512)), lev_idle_stack());
    local p02 = lev_patch_wave(c4, mk_req_b(0, 7778, 6100, 5, 7, fzir_build_affine_fn(5, 7, 512)), lev_idle_stack());
    local bad_cons = p02.coord with {
        root_sig = lev_set(p02.coord.root_sig, 4, 1000), root_active = lev_set(p02.coord.root_active, 4, 1),
        root_rc = lev_set(p02.coord.root_rc, 4, 1), active_root_count = p02.coord.active_root_count + 1,
        live_objects_total = p02.coord.live_objects_total + 1,
    };
    local c8 = lev_build_coord(8, caps, 3);
    local p14a = lev_patch_wave(c8, mk_req_b(0, 7779, 6101, 5, 7, fzir_build_affine_fn(5, 7, 512)), lev_idle_stack());
    local c_fan = c4 with { caller_off = [0, 2, 2, 2, 2], caller_ids = [1, 2] };
    local p14b = lev_patch_wave(c_fan, mk_req_b(0, 7780, 6102, 5, 7, fzir_build_affine_fn(5, 7, 512)), lev_idle_stack());
    local k1 = lev_invoke_slot(c4, 0, 1); local k2 = lev_invoke_slot(k1.coord, 0, 1); local k3 = lev_invoke_slot(k2.coord, 0, 1);
    local act_snap = LevStackSnap(depth: 1, sandbox_mode: false, wave_checkpoint_depth: 0, frame_slot: [0], frame_local_rcs: [0], frame_must_consume: [0], frame_uncommitted_txn: [0], frame_port_log_cursor: [0], frame_osr_ready: [0], frame_schema_compat: [0], frame_stale_closure: [0], frame_port_reads_logged: [1], frame_ext_write_count: [0], frame_ext_write_idemp: [0], frame_ext_write_preserved: [0]);
    local r_def = lev_remove_fn(k3.coord, 0, act_snap);
    local r_unp = lev_unpin_epoch(r_def.coord);
    local p17 = lev_add_fn(c4, 9991, 9992, 3, 2, 512, fzir_build_affine_fn(3, 2, 512), false, true, true, false);
    local s_ni = act_snap with { frame_ext_write_count = [1] };
    local st_ni = lev_decide_stack_recovery(s_ni, [2, 0, 0, 0], [0, 0, 0, 0], 2, caps);
    local ok = !p01_bad.ok && p01_bad.err_code == lev_err_invalid_zir() && p01_ok.ok
        && p02.ok && lev_get(p02.coord.root_active, 4, 9) == 0 && lev_get(p02.coord.root_rc, 4, 9) == 0
        && lev_verify_conservation(p02.coord) == 0 && lev_verify_conservation(bad_cons) > 0
        && p14a.ok && p14a.recompiled_count == 2 && p14a.callers_recompiled == 1
        && lev_get(p14a.coord.slot_ver, 1, 0) == 2 && lev_get(p14a.coord.slot_ver, 2, 0) == 1
        && p14b.ok && p14b.recompiled_count == 3
        && r_def.ok && r_def.recovery_tier == lev_rec_tier3_defer() && r_def.coord.retired_code_pages == 1 && r_def.coord.pinned_epoch_refs == 1
        && r_unp.retired_code_pages == 0 && r_unp.pinned_epoch_refs == 0
        && !p17.ok && p17.err_code == lev_err_cap_denied()
        && st_ni.ok && st_ni.recovery_tier == lev_rec_tier3_defer() && st_ni.duplicated_external_writes == 0;
    (ok, p14a.recompiled_count, p14b.recompiled_count, r_def.coord.retired_code_pages, st_ni.duplicated_external_writes)
};
"#;

#[test]
fn r9_live_evolve_p16_regressions_and_mutation_control() -> TestRes {
    let coord_src = assemble(COORD_BUNDLE)?;
    assert_eq!(
        run_jit_canonical(
            "r9_le_p16_regs",
            &format!("{coord_src}\n{P16_WPB_REGRESSIONS_DRIVER}")
        )?,
        "tuple:(bool:true,int:2,int:3,int:1,int:0)"
    );
    assert!(
        coord_src.contains("sc.t2_ok && "),
        "missing recovery.zed t2_ok guard"
    );
    let mut_src = coord_src.replacen("sc.t2_ok && ", "", 1);
    let drv = "main() -> int = { local s = LevStackSnap(depth: 1, sandbox_mode: false, wave_checkpoint_depth: 0, frame_slot: [0], frame_local_rcs: [0], frame_must_consume: [0], frame_uncommitted_txn: [0], frame_port_log_cursor: [0], frame_osr_ready: [0], frame_schema_compat: [0], frame_stale_closure: [0], frame_port_reads_logged: [1], frame_ext_write_count: [1], frame_ext_write_idemp: [0], frame_ext_write_preserved: [0]); lev_decide_stack_recovery(s, [2], [0], 2, lev_cap_eval() + lev_cap_live_patch()).duplicated_external_writes };\n";
    assert_eq!(
        run_jit_canonical("r9_le_mut_dup", &format!("{mut_src}\n{drv}"))?,
        "int:1"
    );
    Ok(())
}
