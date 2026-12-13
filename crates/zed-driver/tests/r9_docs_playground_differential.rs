//! 64-DAG differential parity suite bridging pure-Zed `zed/tooling/reactive_playground.zed`
//! and browser JS `docs/site/runtime/reactive_runner.js` (`P19` W5 / P1-9).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

const ACTIONS: [&str; 6] = [
    "FoldStatic",
    "EmitStaticLut",
    "HoistInitOnce",
    "HoistLoopInvariant",
    "MemoCheckpoint",
    "InlineRecompute",
];

struct Lcg(u64);
impl Lcg {
    fn next_u64(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0
    }
    fn range(&mut self, lo: i64, hi_incl: i64) -> i64 {
        let span = (hi_incl - lo + 1) as u64;
        lo + (self.next_u64() % span) as i64
    }
}

struct DagSpec {
    profile_id: i64,
    profile_name: &'static str,
    ops: Vec<i64>,
    a0: Vec<i64>,
    a1: Vec<i64>,
    imm: Vec<i64>,
    flags: Vec<i64>,
    c_eval: Vec<i64>,
    s_val: Vec<i64>,
    dom_k: Vec<i64>,
    min_trips: Vec<i64>,
    wave_root: usize,
    waves: [i64; 3],
}

fn gen_mul_chain_dag() -> DagSpec {
    // Explicit > 2^53 Mul chain (fits in signed i64, loses low bits in f64) to catch P0-1 regressions.
    // n0 = 10000003, n1 = 10000019, n2 = @reactive r = 101, n3 = n0 * n1, n4 = n3 * n2 -> > 10^16 > 2^53.
    DagSpec {
        profile_id: 3,
        profile_name: "#playground",
        ops: vec![0, 0, 3, 6, 6],
        a0: vec![0, 0, 0, 0, 3],
        a1: vec![0, 0, 0, 1, 2],
        imm: vec![10_000_003, 10_000_019, 101, 0, 0],
        flags: vec![0, 0, 0, 0, 0],
        c_eval: vec![10, 10, 10, 80, 90],
        s_val: vec![8, 8, 8, 8, 8],
        dom_k: vec![0, 0, 0, 0, 0],
        min_trips: vec![8, 8, 8, 8, 8],
        wave_root: 2,
        waves: [103, 107, 109],
    }
}

struct DagBufs {
    ops: Vec<i64>,
    a0: Vec<i64>,
    a1: Vec<i64>,
    imm: Vec<i64>,
    c_eval: Vec<i64>,
    dom_k: Vec<i64>,
    min_trips: Vec<i64>,
    has_mod_wave: bool,
}

fn populate_computed_node(rng: &mut Lcg, idx: usize, i: usize, wave_root: usize, b: &mut DagBufs) {
    let n = b.ops.len();
    let op_pool = [4i64, 5, 6, 7, 8, 9, 10, 11];
    let op = op_pool[(rng.next_u64() as usize) % op_pool.len()];
    b.ops[i] = op;
    let u0 = if i == n - 1 {
        wave_root as i64
    } else {
        rng.range(0, (i - 1) as i64)
    };
    let u1 = if op == 8 {
        if idx % 7 == 0 && i == n - 1 {
            b.has_mod_wave = true;
            wave_root as i64
        } else {
            0
        }
    } else {
        rng.range(0, (i - 1) as i64)
    };
    b.a0[i] = u0;
    b.a1[i] = if matches!(op, 4..=8) { u1 } else { 0 };
    if op == 6 && i > 6 {
        // Keep Mul magnitudes bounded inside signed i64 unless idx == 0.
        b.ops[i] = 4;
    }
    match b.ops[i] {
        9 => {
            b.imm[i] = rng.range(-10, 20);
            b.c_eval[i] = 160;
        }
        10 => {
            b.imm[i] = rng.range(2, 12);
            b.c_eval[i] = 160;
        }
        11 => {
            b.imm[i] = rng.range(1, 15);
            b.dom_k[i] = 16;
            b.c_eval[i] = 180;
        }
        7 | 8 => {
            b.c_eval[i] = 90;
            b.min_trips[i] = if rng.next_u64() % 2 == 0 { 0 } else { 4 };
        }
        _ => {
            b.c_eval[i] = [40, 80, 120, 180][(rng.next_u64() as usize) % 4];
        }
    }
}

fn gen_dag(rng: &mut Lcg, idx: usize) -> DagSpec {
    if idx == 0 {
        return gen_mul_chain_dag();
    }
    let profiles = ["#tiny", "#balanced", "#throughput", "#playground"];
    let profile_id = (idx % 4) as i64;
    let n = rng.range(4, 24) as usize;
    let wave_root = rng.range(1, (n / 2).max(1) as i64) as usize;
    let mut b = DagBufs {
        ops: vec![0; n],
        a0: vec![0; n],
        a1: vec![0; n],
        imm: vec![0; n],
        c_eval: vec![64; n],
        dom_k: vec![0; n],
        min_trips: vec![8; n],
        has_mod_wave: false,
    };
    for i in 0..n {
        if i == wave_root {
            b.ops[i] = 3;
            b.imm[i] = rng.range(1, 25);
            b.c_eval[i] = 10;
        } else if i < wave_root {
            b.ops[i] = if i == 0 || rng.next_u64() % 2 == 0 {
                0
            } else {
                1
            };
            let v = rng.range(1, 30);
            b.imm[i] = if i > 0 && rng.next_u64() % 3 == 0 {
                -v
            } else {
                v
            };
            b.c_eval[i] = if b.ops[i] == 0 { 10 } else { 80 };
        } else {
            populate_computed_node(rng, idx, i, wave_root, &mut b);
        }
    }
    let lo_w = if b.has_mod_wave { 1 } else { -50 };
    let mut waves = [
        rng.range(lo_w, 50),
        rng.range(lo_w, 50),
        rng.range(lo_w, 50),
    ];
    if idx % 7 == 0 {
        waves[1] = 0;
    }
    DagSpec {
        profile_id,
        profile_name: profiles[profile_id as usize],
        ops: b.ops,
        a0: b.a0,
        a1: b.a1,
        imm: b.imm,
        flags: vec![0; n],
        c_eval: b.c_eval,
        s_val: vec![8; n],
        dom_k: b.dom_k,
        min_trips: b.min_trips,
        wave_root,
        waves,
    }
}

fn emit_js_program(d: &DagSpec) -> String {
    let mut lines = Vec::with_capacity(d.ops.len() + 1);
    for i in 0..d.ops.len() {
        let mut prefix = String::new();
        match d.ops[i] {
            0 => prefix.push_str("@static "),
            1 => prefix.push_str("@initOnce "),
            3 => prefix.push_str("@reactive "),
            _ => {}
        }
        if d.dom_k[i] > 0 {
            prefix.push_str(&format!("@lut({}) ", d.dom_k[i]));
        }
        prefix.push_str(&format!(
            "@cost({}) @bytes({}) @trips({}) ",
            d.c_eval[i], d.s_val[i], d.min_trips[i]
        ));
        let rhs = match d.ops[i] {
            0 | 1 | 3 => format!("{}", d.imm[i]),
            4 => format!("n{} + n{}", d.a0[i], d.a1[i]),
            5 => format!("n{} - n{}", d.a0[i], d.a1[i]),
            6 => format!("n{} * n{}", d.a0[i], d.a1[i]),
            7 => format!("n{} div n{}", d.a0[i], d.a1[i]),
            8 => format!("n{} mod n{}", d.a0[i], d.a1[i]),
            9 => format!("threshold(n{}, {})", d.a0[i], d.imm[i]),
            10 => format!("bucket(n{}, {})", d.a0[i], d.imm[i]),
            11 => format!("lut_mix(n{}, {})", d.a0[i], d.imm[i]),
            _ => "0".to_owned(),
        };
        lines.push(format!("{prefix}n{i} = {rhs};"));
    }
    lines.push(format!("n{}", d.ops.len() - 1));
    lines.join("\n")
}

fn strip_main(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn compile_pg_harness() -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let prof = strip_main(&fs::read_to_string(
        root.join("zed/tooling/reactive_playground/profiles.zed"),
    )?);
    let pg = strip_main(&fs::read_to_string(
        root.join("zed/tooling/reactive_playground.zed"),
    )?);
    let driver = r#"
diff_run_dag(
    prof: int, ops: Vec(int), a0: Vec(int), a1: Vec(int), imm: Vec(int),
    flags: Vec(int), ce: Vec(int), sv: Vec(int), dk: Vec(int), mt: Vec(int),
    wroot: int, w0: int, w1: int, w2: int,
) -> Vec(int) {
    s0 = pg_init_state(prof, true, ops, a0, a1, imm, flags, ce, sv, dk, mt);
    init_err = loop i { while i < s0.n; initial .e = 0; e' = if e != 0 || pg_get(s0.errs, i, 0) != 0 { 1 } else { 0 }; }.e;
    if s0.status != 0 || init_err != 0 {
        [-1]
    } else {
        ws = [w0, w1, w2];
        run = loop k {
            while k < 3;
            initial cur = s0;
            initial .out: Vec(int) = [];
            nxt = pg_eval_wave(cur, wroot, pg_get(ws, k, 0));
            has_e = loop j { while j < nxt.n; initial .e = 0; e' = if e != 0 || pg_get(nxt.errs, j, 0) != 0 { 1 } else { 0 }; }.e;
            out' = out.push(has_e).push(pg_get(nxt.values, nxt.n - 1, 0)).push(nxt.last_eval_count).push(nxt.last_cutoff_hits);
            // Roll back on #divByZero to stay aligned with JS atomic rollback for the next wave.
            cur' = if has_e != 0 { cur } else { nxt };
        };
        base = [0, pg_get(s0.values, s0.n - 1, 0), s0.n];
        with_acts = loop i { while i < s0.n; initial .b = base; b' = b.push(pg_get(s0.actions, i, -1)); }.b;
        loop i { while i < run.out.len; initial .b = with_acts; b' = b.push(pg_get(run.out, i, 0)); }.b
    }
}
main() -> int = 0;
"#;
    let src = format!("{prof}\n{pg}\n{driver}");
    let unit = compile_source_with_mode(
        "r9_docs_pg_diff.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit))
}

fn alloc_vec(ctx: &mut RtContext, xs: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let ws: Vec<OwnedWord> = xs.iter().map(|&v| OwnedWord::int(v)).collect();
    let refs: Vec<&OwnedWord> = ws.iter().collect();
    Ok(ctx.heap.alloc_array_owned(&refs)?)
}

fn run_zed_dag(
    unit: &CompiledUnit,
    jit: &JitModule,
    ctx: &mut RtContext,
    d: &DagSpec,
) -> Result<Vec<i64>, Box<dyn Error>> {
    let sym = unit
        .interner
        .get("diff_run_dag")
        .ok_or("missing diff_run_dag")?;
    let args = vec![
        OwnedWord::int(d.profile_id),
        alloc_vec(ctx, &d.ops)?,
        alloc_vec(ctx, &d.a0)?,
        alloc_vec(ctx, &d.a1)?,
        alloc_vec(ctx, &d.imm)?,
        alloc_vec(ctx, &d.flags)?,
        alloc_vec(ctx, &d.c_eval)?,
        alloc_vec(ctx, &d.s_val)?,
        alloc_vec(ctx, &d.dom_k)?,
        alloc_vec(ctx, &d.min_trips)?,
        OwnedWord::int(d.wave_root as i64),
        OwnedWord::int(d.waves[0]),
        OwnedWord::int(d.waves[1]),
        OwnedWord::int(d.waves[2]),
    ];
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_by_name_owned(sym, ctx, &refs)?;
    let vals = {
        let wref = out.as_ref(&ctx.heap)?;
        let items = match ctx.heap.inspect_obj_tag(wref)? {
            ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                ctx.heap.inspect_pvec_items(wref)?
            }
            ObjTag::Array => ctx.heap.inspect_array_items(wref)?,
            ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(wref)?,
            other => return Err(format!("unexpected tag {other:?}").into()),
        };
        let mut buf = Vec::with_capacity(items.len());
        for it in items {
            buf.push(it.as_word().as_int().ok_or("non-int element")?);
        }
        buf
    };
    ctx.heap.release(out)?;
    for a in args {
        ctx.heap.release(a)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "RtHeap leak in diff_run_dag");
    Ok(vals)
}

#[derive(Clone)]
enum JVal {
    Null,
    Bool(bool),
    Num(i64),
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}
enum JFrame {
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>, String),
}
fn json_skip_ws(b: &[u8], p: &mut usize) {
    while matches!(b.get(*p), Some(b' ' | b'\n' | b'\r' | b'\t')) {
        *p += 1;
    }
}

fn json_read_str(b: &[u8], p: &mut usize) -> Result<String, String> {
    if b.get(*p) != Some(&b'"') {
        return Err("expected quote".to_owned());
    }
    *p += 1;
    let mut s = String::new();
    while let Some(&c) = b.get(*p) {
        *p += 1;
        if c == b'"' {
            return Ok(s);
        }
        if c == b'\\' {
            let e = *b.get(*p).ok_or("eof esc")?;
            *p += 1;
            s.push(match e {
                b'"' => '"',
                b'\\' => '\\',
                b'n' => '\n',
                b'r' => '\r',
                b't' => '\t',
                _ => e as char,
            });
        } else {
            s.push(c as char);
        }
    }
    Err("unterminated str".to_owned())
}

fn json_unwind_stack(
    b: &[u8],
    p: &mut usize,
    stack: &mut Vec<JFrame>,
    mut cur: JVal,
) -> Result<Option<JVal>, String> {
    loop {
        match stack.pop() {
            None => return Ok(Some(cur)),
            Some(JFrame::Arr(mut xs)) => {
                xs.push(cur);
                json_skip_ws(b, p);
                if b.get(*p) == Some(&b',') {
                    *p += 1;
                    stack.push(JFrame::Arr(xs));
                    return Ok(None);
                }
                *p += 1;
                cur = JVal::Arr(xs);
            }
            Some(JFrame::Obj(mut mp, k)) => {
                mp.insert(k, cur);
                json_skip_ws(b, p);
                if b.get(*p) == Some(&b',') {
                    *p += 1;
                    json_skip_ws(b, p);
                    let nk = json_read_str(b, p)?;
                    json_skip_ws(b, p);
                    *p += 1;
                    stack.push(JFrame::Obj(mp, nk));
                    return Ok(None);
                }
                *p += 1;
                cur = JVal::Obj(mp);
            }
        }
    }
}

fn parse_json(src: &str) -> Result<JVal, String> {
    let b = src.as_bytes();
    let (mut p, mut stack) = (0usize, Vec::new());
    loop {
        json_skip_ws(b, &mut p);
        let cur = match b.get(p) {
            Some(&b'[') => {
                p += 1;
                json_skip_ws(b, &mut p);
                if b.get(p) == Some(&b']') {
                    p += 1;
                    JVal::Arr(vec![])
                } else {
                    stack.push(JFrame::Arr(vec![]));
                    continue;
                }
            }
            Some(&b'{') => {
                p += 1;
                json_skip_ws(b, &mut p);
                if b.get(p) == Some(&b'}') {
                    p += 1;
                    JVal::Obj(BTreeMap::new())
                } else {
                    let k = json_read_str(b, &mut p)?;
                    json_skip_ws(b, &mut p);
                    p += 1;
                    stack.push(JFrame::Obj(BTreeMap::new(), k));
                    continue;
                }
            }
            Some(&b'"') => JVal::Str(json_read_str(b, &mut p)?),
            Some(&b't') => {
                p += 4;
                JVal::Bool(true)
            }
            Some(&b'f') => {
                p += 5;
                JVal::Bool(false)
            }
            Some(&b'n') => {
                p += 4;
                JVal::Null
            }
            Some(b'-' | b'0'..=b'9') => {
                let st = p;
                while matches!(b.get(p), Some(b'-' | b'0'..=b'9')) {
                    p += 1;
                }
                let s = std::str::from_utf8(&b[st..p]).map_err(|e| e.to_string())?;
                JVal::Num(s.parse::<i64>().map_err(|e| e.to_string())?)
            }
            _ => return Err(format!("bad json at {p}")),
        };
        if let Some(done) = json_unwind_stack(b, &mut p, &mut stack, cur)? {
            return Ok(done);
        }
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn run_node_diff_driver(specs: &[DagSpec]) -> Result<Vec<JVal>, Box<dyn Error>> {
    let mut payload = String::from("[");
    for (idx, d) in specs.iter().enumerate() {
        if idx > 0 {
            payload.push(',');
        }
        payload.push_str(&format!(
            "{{\"program\":{},\"waveRoot\":\"n{}\",\"profile\":{},\"waves\":[{},{},{}]}}",
            json_escape(&emit_js_program(d)),
            d.wave_root,
            json_escape(d.profile_name),
            d.waves[0],
            d.waves[1],
            d.waves[2]
        ));
    }
    payload.push(']');

    let driver =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/site/runtime/diff_driver.mjs");
    let mut child = Command::new("node")
        .arg(&driver)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(payload.as_bytes())?;
    }
    let output = child.wait_with_output()?;
    assert!(
        output.status.success(),
        "diff_driver.mjs failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let JVal::Arr(js_runs) = parse_json(&String::from_utf8(output.stdout)?)? else {
        return Err("expected JSON array".into());
    };
    Ok(js_runs)
}

fn verify_wave_parity(
    i: usize,
    w: usize,
    z_slice: (i64, i64, i64, i64),
    jw: &JVal,
    div0_waves: &mut usize,
) -> TestRes {
    let (z_err, z_val, z_ev, z_cut) = z_slice;
    let JVal::Obj(wo) = jw else {
        return Err("wave obj".into());
    };
    if z_err != 0 {
        *div0_waves += 1;
        assert!(
            matches!(wo.get("ok"), Some(JVal::Bool(false))),
            "DAG {i} wave {w}: expected JS #divByZero"
        );
        let err_s = match wo.get("error") {
            Some(JVal::Str(s)) => s.as_str(),
            _ => "",
        };
        assert!(
            err_s.contains("#divByZero"),
            "DAG {i} wave {w}: expected #divByZero, got `{err_s}`"
        );
    } else {
        assert!(
            matches!(wo.get("ok"), Some(JVal::Bool(true))),
            "DAG {i} wave {w}: unexpected JS error"
        );
        let j_out = match wo.get("output") {
            Some(JVal::Str(s)) => s.as_str(),
            _ => "",
        };
        assert_eq!(
            j_out,
            format!("int:{z_val}"),
            "DAG {i} wave {w} output mismatch"
        );
        let j_ev = match wo.get("evalCount") {
            Some(JVal::Num(v)) => *v,
            _ => -1,
        };
        let j_cut = match wo.get("earlyCutoffHits") {
            Some(JVal::Num(v)) => *v,
            _ => -1,
        };
        assert_eq!(
            (j_ev, j_cut),
            (z_ev, z_cut),
            "DAG {i} wave {w} eval/cutoff mismatch"
        );
    }
    Ok(())
}

fn verify_dag_parity(
    i: usize,
    d: &DagSpec,
    z: &[i64],
    jv: &JVal,
    div0_waves: &mut usize,
) -> TestRes {
    let JVal::Obj(obj) = jv else {
        return Err("expected obj".into());
    };
    let n = d.ops.len();
    assert!(
        matches!(obj.get("ok"), Some(JVal::Bool(true))),
        "DAG {i} init failed in JS"
    );
    assert_eq!(
        obj.get("initOutput").and_then(|v| match v {
            JVal::Str(s) => Some(s.as_str()),
            _ => None,
        }),
        Some(format!("int:{}", z[1]).as_str()),
        "DAG {i} init output mismatch"
    );
    let Some(JVal::Arr(js_acts)) = obj.get("actions") else {
        return Err("missing actions".into());
    };
    assert_eq!(js_acts.len(), n);
    for k in 0..n {
        let z_act = ACTIONS[z[3 + k] as usize];
        let j_act = match &js_acts[k] {
            JVal::Str(s) => s.as_str(),
            _ => "",
        };
        assert_eq!(j_act, z_act, "DAG {i} node {k} action mismatch");
    }
    let Some(JVal::Arr(js_waves)) = obj.get("waves") else {
        return Err("missing waves".into());
    };
    for (w, jw) in js_waves.iter().enumerate().take(3) {
        let base = 3 + n + w * 4;
        verify_wave_parity(
            i,
            w,
            (z[base], z[base + 1], z[base + 2], z[base + 3]),
            jw,
            div0_waves,
        )?;
    }
    Ok(())
}

#[test]
fn docs_playground_64_dag_differential_parity() -> TestRes {
    let (unit, jit) = compile_pg_harness()?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut rng = Lcg(0x5A19);
    let mut specs = Vec::with_capacity(64);
    let mut zed_runs = Vec::with_capacity(64);
    while specs.len() < 64 {
        let d = gen_dag(&mut rng, specs.len());
        let z = run_zed_dag(&unit, &jit, &mut ctx, &d)?;
        if z.first() == Some(&0) {
            specs.push(d);
            zed_runs.push(z);
        }
    }
    let js_runs = run_node_diff_driver(&specs)?;
    assert_eq!(js_runs.len(), 64);

    let mut div0_waves = 0usize;
    for (i, ((d, z), jv)) in specs
        .iter()
        .zip(zed_runs.iter())
        .zip(js_runs.iter())
        .enumerate()
    {
        verify_dag_parity(i, d, z, jv, &mut div0_waves)?;
    }
    eprintln!("[r9_docs_playground_differential] 64 DAGs x 3 waves PASS (div0_waves={div0_waves})");
    Ok(())
}
