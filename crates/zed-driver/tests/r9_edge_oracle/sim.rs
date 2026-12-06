//! Bit-accurate RV32IM, ARM Cortex-M Thumb-16/Thumb-2, and parsed-AST
//! SystemVerilog-2012 / Verilog-2001 reference simulators for `r9_edge_oracle`.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;

fn sext12(raw: u32) -> i32 {
    ((raw as i32) << 20) >> 20
}

pub(crate) fn exec_rv32im(
    words: &[u32],
    init_regs: [i32; 32],
) -> Result<[i32; 32], Box<dyn Error>> {
    let mut regs = init_regs;
    regs[0] = 0;
    let init_sp = regs[2];
    let mut mem: BTreeMap<i32, i32> = BTreeMap::new();
    for &w in words {
        let op = w & 0x7f;
        if matches!(op, 0x07 | 0x27 | 0x43 | 0x47 | 0x4b | 0x4f | 0x53) {
            return Err(format!("RV32IM FPU opcode forbidden: 0x{w:08x}").into());
        }
        let rd = ((w >> 7) & 0x1f) as usize;
        let f3 = (w >> 12) & 0x7;
        let rs1 = ((w >> 15) & 0x1f) as usize;
        let rs2 = ((w >> 20) & 0x1f) as usize;
        let f7 = (w >> 25) & 0x7f;
        match op {
            0x13 => match f3 {
                0 => regs[rd] = regs[rs1].wrapping_add(sext12((w >> 20) & 0xfff)),
                1 if f7 == 0 => regs[rd] = regs[rs1].wrapping_shl(rs2 as u32),
                5 if f7 == 0x20 => regs[rd] = regs[rs1].wrapping_shr(rs2 as u32),
                _ => return Err(format!("unsupported RV32I-imm 0x{w:08x}").into()),
            },
            0x33 => match (f3, f7) {
                (0, 0x00) => regs[rd] = regs[rs1].wrapping_add(regs[rs2]),
                (0, 0x20) => regs[rd] = regs[rs1].wrapping_sub(regs[rs2]),
                (0, 0x01) => regs[rd] = regs[rs1].wrapping_mul(regs[rs2]),
                (1, 0x01) => {
                    let p = i64::from(regs[rs1]) * i64::from(regs[rs2]);
                    regs[rd] = (p >> 32) as i32;
                }
                _ => return Err(format!("unsupported RV32M R-type 0x{w:08x}").into()),
            },
            0x03 if f3 == 2 => {
                let addr = regs[rs1].wrapping_add(sext12((w >> 20) & 0xfff));
                regs[rd] = *mem.get(&addr).ok_or_else(|| format!("uninit LW @{addr}"))?;
            }
            0x23 if f3 == 2 => {
                let imm = (((w >> 25) & 0x7f) << 5) | ((w >> 7) & 0x1f);
                let addr = regs[rs1].wrapping_add(sext12(imm));
                mem.insert(addr, regs[rs2]);
            }
            0x67 if w == 0x0000_8067 => {
                if regs[2] != init_sp {
                    return Err(format!("RV32IM unbalanced sp {} != {init_sp}", regs[2]).into());
                }
                return Ok(regs);
            }
            _ => return Err(format!("unknown RV32IM word 0x{w:08x}").into()),
        }
        regs[0] = 0;
    }
    Err("RV32IM stream missing RET".into())
}

pub(crate) fn exec_thumb(
    words: &[u32],
    init_regs: [i32; 16],
    is_m0: bool,
) -> Result<[i32; 16], Box<dyn Error>> {
    let mut regs = init_regs;
    let init_sp = regs[13];
    let mut mem: BTreeMap<i32, i32> = BTreeMap::new();
    for &w in words {
        if w > 0xffff {
            if is_m0 {
                return Err(format!("Thumb-2 0x{w:08x} forbidden on Cortex-M0").into());
            }
            let (hw1, hw2) = ((w >> 16) & 0xffff, w & 0xffff);
            if (hw1 & 0xec00) == 0xec00 {
                return Err(format!("VFP/FP opcode 0x{w:08x} forbidden on no-FPU MCU").into());
            }
            let rn = (hw1 & 0xf) as usize;
            let rm = (hw2 & 0xf) as usize;
            let rd = ((hw2 >> 8) & 0xf) as usize;
            if (hw1 & 0xfff0) == 0xfb00 && (hw2 & 0xf0f0) == 0xf000 {
                regs[rd] = regs[rn].wrapping_mul(regs[rm]);
            } else if (hw1 & 0xfff0) == 0xfb80 && (hw2 & 0x00f0) == 0x0000 {
                let rdlo = ((hw2 >> 12) & 0xf) as usize;
                let p = i64::from(regs[rn]) * i64::from(regs[rm]);
                regs[rdlo] = p as i32;
                regs[rd] = (p >> 32) as i32;
            } else if (hw1 & 0xfff0) == 0xeb00 && (hw2 & 0xf0f0) == 0x0000 {
                regs[rd] = regs[rn].wrapping_add(regs[rm]);
            } else {
                return Err(format!("unsupported Thumb-2 word 0x{w:08x}").into());
            }
        } else {
            let hw = w as u16;
            if hw == 0x4770 {
                if regs[13] != init_sp {
                    return Err(format!("Thumb unbalanced SP {} != {init_sp}", regs[13]).into());
                }
                return Ok(regs);
            } else if (hw & 0xff80) == 0xb080 {
                regs[13] = regs[13].wrapping_sub(i32::from(hw & 0x7f) * 4);
            } else if (hw & 0xff80) == 0xb000 {
                regs[13] = regs[13].wrapping_add(i32::from(hw & 0x7f) * 4);
            } else if (hw & 0xf800) == 0x9000 {
                let (rt, off) = (((hw >> 8) & 7) as usize, i32::from(hw & 0xff) * 4);
                mem.insert(regs[13].wrapping_add(off), regs[rt]);
            } else if (hw & 0xf800) == 0x9800 {
                let (rt, off) = (((hw >> 8) & 7) as usize, i32::from(hw & 0xff) * 4);
                let addr = regs[13].wrapping_add(off);
                regs[rt] = *mem
                    .get(&addr)
                    .ok_or_else(|| format!("uninit LDR @{addr}"))?;
            } else if (hw & 0xffc0) == 0x4340 {
                let (rdm, rn) = ((hw & 7) as usize, ((hw >> 3) & 7) as usize);
                regs[rdm] = regs[rdm].wrapping_mul(regs[rn]);
            } else if (hw & 0xfe00) == 0x1800 {
                let (rd, rn, rm) = (
                    (hw & 7) as usize,
                    ((hw >> 3) & 7) as usize,
                    ((hw >> 6) & 7) as usize,
                );
                regs[rd] = regs[rn].wrapping_add(regs[rm]);
            } else if (hw & 0xfe00) == 0x1a00 {
                let (rd, rn, rm) = (
                    (hw & 7) as usize,
                    ((hw >> 3) & 7) as usize,
                    ((hw >> 6) & 7) as usize,
                );
                regs[rd] = regs[rn].wrapping_sub(regs[rm]);
            } else if (hw & 0xf800) == 0x0000 {
                let (rd, rm, imm5) = (
                    (hw & 7) as usize,
                    ((hw >> 3) & 7) as usize,
                    u32::from((hw >> 6) & 0x1f),
                );
                regs[rd] = regs[rm].wrapping_shl(imm5);
            } else if (hw & 0xf800) == 0x1000 {
                let (rd, rm, imm5) = (
                    (hw & 7) as usize,
                    ((hw >> 3) & 7) as usize,
                    u32::from((hw >> 6) & 0x1f),
                );
                regs[rd] = if imm5 == 0 {
                    regs[rm] >> 31
                } else {
                    regs[rm].wrapping_shr(imm5)
                };
            } else {
                return Err(format!("unsupported Thumb-16 word 0x{hw:04x}").into());
            }
        }
    }
    Err("Thumb stream missing BX LR".into())
}

#[derive(Clone, Debug)]
enum VExpr {
    Ident(String),
    Lit(u64),
    Bin(&'static str, String, String),
    Shift(bool, String, u32),
    Mux(String, String, String),
    CmpLt(String, String),
}

pub(crate) struct ParsedRtl {
    inputs: BTreeMap<String, u32>,
    outputs: BTreeMap<String, u32>,
    signals: BTreeMap<String, u32>,
    comb_assigns: Vec<(String, VExpr)>,
    reset_assigns: Vec<(String, u64)>,
    clk_assigns: Vec<(String, String)>,
}

fn mask_u64(val: u64, w: u32) -> u64 {
    if w == 0 {
        0
    } else if w >= 64 {
        val
    } else {
        val & ((1_u64 << w) - 1)
    }
}

fn parse_width(tok: &str) -> Result<u32, Box<dyn Error>> {
    let inner = tok
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(":0]"))
        .ok_or("bad width")?;
    Ok(inner.parse::<u32>()? + 1)
}

fn parse_lit(tok: &str) -> Result<u64, Box<dyn Error>> {
    let (_, v) = tok.split_once("'d").ok_or("bad lit")?;
    Ok(v.parse()?)
}

fn parse_vexpr(rhs: &str) -> Result<VExpr, Box<dyn Error>> {
    let s = rhs.trim();
    if let Some((cond, rest)) = s.split_once(" ? ") {
        let (tv, fv) = rest.split_once(" : ").ok_or("bad ternary")?;
        if let Some(inner) = cond.strip_prefix('(').and_then(|x| x.strip_suffix(')'))
            && let Some((a, b)) = inner.split_once(" < ")
        {
            return Ok(VExpr::CmpLt(a.trim().into(), b.trim().into()));
        }
        return Ok(VExpr::Mux(
            cond.trim().into(),
            tv.trim().into(),
            fv.trim().into(),
        ));
    }
    if let Some((a, b)) = s.split_once(" << ") {
        return Ok(VExpr::Shift(true, a.trim().into(), b.trim().parse()?));
    }
    if let Some((a, b)) = s.split_once(" >> ") {
        return Ok(VExpr::Shift(false, a.trim().into(), b.trim().parse()?));
    }
    for op in [" + ", " - ", " * ", " & ", " | ", " ^ "] {
        if let Some((a, b)) = s.split_once(op) {
            return Ok(VExpr::Bin(op.trim(), a.trim().into(), b.trim().into()));
        }
    }
    if s.contains("'d") {
        return Ok(VExpr::Lit(parse_lit(s)?));
    }
    Ok(VExpr::Ident(s.into()))
}

fn split_assign<'a>(line: &'a str, sep: &str) -> Result<(&'a str, &'a str), Box<dyn Error>> {
    let (l, r) = line
        .strip_suffix(';')
        .ok_or("missing `;`")?
        .split_once(sep)
        .ok_or("missing sep")?;
    Ok((l.trim(), r.trim()))
}

pub(crate) fn parse_and_audit_rtl(rtl: &str, sv: bool) -> Result<ParsedRtl, Box<dyn Error>> {
    if rtl.contains('#') {
        return Err("synthesis hazard: `#delay` in RTL".into());
    }
    if !rtl.starts_with("`timescale 1ns/1ps\nmodule zed_hdl_top (") || !rtl.ends_with("endmodule\n")
    {
        return Err("missing module header or endmodule".into());
    }
    let need_comb = if sv {
        "always_comb begin"
    } else {
        "always @(*) begin"
    };
    if !rtl.contains(need_comb) {
        return Err(format!("missing `{need_comb}`").into());
    }
    let mut inputs: BTreeMap<String, u32> = BTreeMap::new();
    let mut outputs: BTreeMap<String, u32> = BTreeMap::new();
    let mut signals: BTreeMap<String, u32> = BTreeMap::new();
    let mut comb: Vec<(String, VExpr)> = Vec::new();
    let mut rst: Vec<(String, u64)> = Vec::new();
    let mut clk: Vec<(String, String)> = Vec::new();
    #[derive(Clone, Copy)]
    enum Sec {
        Hdr,
        Body,
        Comb,
        Rst,
        Clk,
        End,
    }
    let mut sec = Sec::Hdr;
    for raw in rtl.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('`') || line.starts_with("module ") {
            continue;
        }
        if line == ");" {
            sec = Sec::Body;
            continue;
        }
        if line == "endmodule" {
            break;
        }
        match sec {
            Sec::Hdr => {
                let toks: Vec<&str> = line.trim_end_matches(',').split_whitespace().collect();
                if toks.len() == 3 && (toks[2] == "clk" || toks[2] == "rst_n") {
                    continue;
                }
                let (kw, map) = match toks.first().copied() {
                    Some("input") => (if sv { "logic" } else { "wire" }, &mut inputs),
                    Some("output") => (if sv { "logic" } else { "reg" }, &mut outputs),
                    _ => return Err(format!("bad port `{line}`").into()),
                };
                if toks.len() != 4 || toks[1] != kw {
                    return Err(format!("port kw `{line}`").into());
                }
                map.insert(toks[3].into(), parse_width(toks[2])?);
            }
            Sec::Body => {
                if line == "always_comb begin" || line == "always @(*) begin" {
                    sec = Sec::Comb;
                } else if line == "always_ff @(posedge clk or negedge rst_n) begin"
                    || line == "always @(posedge clk or negedge rst_n) begin"
                {
                    if sv != line.starts_with("always_ff") {
                        return Err("seq dialect mismatch".into());
                    }
                    sec = Sec::Rst;
                } else {
                    let toks: Vec<&str> = line
                        .strip_suffix(';')
                        .ok_or("decl `;`")?
                        .split_whitespace()
                        .collect();
                    let kw = if sv { "logic" } else { "reg" };
                    if toks.len() != 3 || toks[0] != kw {
                        return Err(format!("bad decl `{line}`").into());
                    }
                    signals.insert(toks[2].into(), parse_width(toks[1])?);
                }
            }
            Sec::Comb => {
                if line == "end" {
                    sec = Sec::Body;
                    continue;
                }
                if line.contains("<=") {
                    return Err("NBA in always_comb".into());
                }
                let (l, r) = split_assign(line, " = ")?;
                comb.push((l.into(), parse_vexpr(r)?));
            }
            Sec::Rst => {
                if line == "if (!rst_n) begin" {
                    continue;
                }
                if line == "end else begin" {
                    sec = Sec::Clk;
                    continue;
                }
                let (l, r) = split_assign(line, " <= ")?;
                rst.push((l.into(), parse_lit(r)?));
            }
            Sec::Clk => {
                if line == "end" {
                    sec = Sec::End;
                    continue;
                }
                let (l, r) = split_assign(line, " <= ")?;
                clk.push((l.into(), r.into()));
            }
            Sec::End => {
                if line != "end" {
                    return Err("expected outer `end`".into());
                }
                sec = Sec::Body;
            }
        }
    }
    let c_set: BTreeSet<&str> = comb.iter().map(|(l, _)| l.as_str()).collect();
    let s_set: BTreeSet<&str> = clk.iter().map(|(l, _)| l.as_str()).collect();
    let r_set: BTreeSet<&str> = rst.iter().map(|(l, _)| l.as_str()).collect();
    if s_set != r_set || c_set.intersection(&s_set).next().is_some() {
        return Err("seq/comb driver mismatch".into());
    }
    if signals
        .keys()
        .any(|k| !c_set.contains(k.as_str()) && !s_set.contains(k.as_str()))
        || outputs.keys().any(|k| !c_set.contains(k.as_str()))
    {
        return Err("undriven signal or inferred latch".into());
    }
    Ok(ParsedRtl {
        inputs,
        outputs,
        signals,
        comb_assigns: comb,
        reset_assigns: rst,
        clk_assigns: clk,
    })
}

pub(crate) fn simulate_parsed_rtl(
    rtl: &ParsedRtl,
    ni: usize,
    no: usize,
    trace: &[u64],
) -> Result<Vec<u64>, Box<dyn Error>> {
    let cycles = trace.len().checked_div(ni).unwrap_or(0);
    let mut st: BTreeMap<String, u64> = rtl.signals.keys().map(|k| (k.clone(), 0)).collect();
    for (s, v) in &rtl.reset_assigns {
        let w = *rtl.signals.get(s).ok_or("unknown reg")?;
        st.insert(s.clone(), mask_u64(*v, w));
    }
    let w_of = |k: &str| {
        rtl.signals
            .get(k)
            .or_else(|| rtl.outputs.get(k))
            .or_else(|| rtl.inputs.get(k))
            .copied()
            .unwrap_or(32)
    };
    let get = |m: &BTreeMap<String, u64>, k: &str| -> Result<u64, Box<dyn Error>> {
        m.get(k)
            .copied()
            .ok_or_else(|| format!("missing `{k}`").into())
    };
    let mut out = Vec::with_capacity(cycles * no);
    for c in 0..cycles {
        for i in 0..ni {
            let k = format!("in_{i}");
            st.insert(k.clone(), mask_u64(trace[c * ni + i], w_of(&k)));
        }
        for (lhs, expr) in &rtl.comb_assigns {
            let w = w_of(lhs);
            let raw = match expr {
                VExpr::Ident(n) => get(&st, n)?,
                VExpr::Lit(v) => *v,
                VExpr::Bin(op, a, b) => {
                    let (av, bv) = (get(&st, a)?, get(&st, b)?);
                    match *op {
                        "+" => av.wrapping_add(bv),
                        "-" => av.wrapping_sub(bv),
                        "*" => av.wrapping_mul(bv),
                        "&" => av & bv,
                        "|" => av | bv,
                        "^" => av ^ bv,
                        _ => return Err("unknown binop".into()),
                    }
                }
                VExpr::Shift(l, a, sh) => {
                    let av = get(&st, a)?;
                    if *sh >= w {
                        0
                    } else if *l {
                        av.wrapping_shl(*sh)
                    } else {
                        av.wrapping_shr(*sh)
                    }
                }
                VExpr::Mux(sel, tv, fv) => {
                    if get(&st, sel)? != 0 {
                        get(&st, tv)?
                    } else {
                        get(&st, fv)?
                    }
                }
                VExpr::CmpLt(a, b) => u64::from(get(&st, a)? < get(&st, b)?),
            };
            st.insert(lhs.clone(), mask_u64(raw, w));
        }
        for o in 0..no {
            out.push(get(&st, &format!("out_{o}"))?);
        }
        let nxt: Vec<(String, u64)> = rtl
            .clk_assigns
            .iter()
            .map(|(l, r)| Ok((l.clone(), mask_u64(get(&st, r)?, w_of(l)))))
            .collect::<Result<_, Box<dyn Error>>>()?;
        for (l, v) in nxt {
            st.insert(l, v);
        }
    }
    Ok(out)
}
