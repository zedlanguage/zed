//! Cooperative workgroup scheduling with explicit bounded device call frames.
#![forbid(unsafe_code)]
use crate::mlir::graph::{Arg, Function, Inst, Program};
use std::{
    collections::{HashMap, HashSet},
    fmt::Write as _,
};

pub(super) fn unfold(f: &mut Function) {
    let mut out = Vec::new();
    for op in f.ops.drain(..) {
        if let Inst::Fork(dst, targets, args, _) = op {
            let count = targets.len();
            out.push(Inst::Eval(dst, "alloc", vec![Arg::Word(7, count as i64)]));
            for (i, target) in targets.into_iter().enumerate() {
                let tmp = f.slots;
                f.slots += 1;
                out.push(Inst::Call(tmp, target, args.clone()));
                out.push(Inst::Eval(
                    dst,
                    "join",
                    vec![dst.into(), Arg::Word(0, i as i64), tmp.into()],
                ));
            }
        } else {
            out.push(op)
        }
    }
    f.ops = out;
}
fn expr(a: Arg) -> String {
    match a {
        Arg::Word(t, n) => format!("word({t},I(0x{:016x}UL))", n as u64),
        Arg::Reg(r) => format!("regs[base+{r}]"),
    }
}
fn assignment(op: &Inst) -> Option<(usize, &[Arg])> {
    match op {
        Inst::Copy(dst, a) => Some((*dst, std::slice::from_ref(a))),
        Inst::Eval(dst, _, a) => Some((*dst, a)),
        _ => None,
    }
}
fn store_slot(op: &Inst) -> Option<(usize, i64)> {
    if let Inst::Eval(_, "store", args) = op
        && let [Arg::Reg(base), Arg::Word(0, index), _] = args[..]
    {
        Some((base, index))
    } else {
        None
    }
}
fn batches(f: &Function) -> Vec<(usize, usize)> {
    let mut pc = 0;
    let mut groups = Vec::new();
    while pc < f.ops.len() {
        let start = pc;
        let mut reads = HashSet::new();
        let mut writes = HashSet::new();
        // Constructor stores to disjoint slots of a fresh aggregate may share a warp.
        let store = store_slot(&f.ops[start]);
        while pc < f.ops.len() && pc - start < 32 {
            let op = &f.ops[pc];
            let Some((dst, args)) = assignment(op) else {
                break;
            };
            if writes.contains(&dst)
                || reads.contains(&dst)
                || args
                    .iter()
                    .any(|v| matches!(v,Arg::Reg(r) if writes.contains(r)))
            {
                break;
            }
            let slot = store_slot(op);
            if slot != store.map(|(base, index)| (base, index + (pc - start) as i64)) {
                break;
            }
            let allocation = matches!(
                op,
                Inst::Eval(
                    _,
                    "alloc" | "join" | "push" | "set" | "concat" | "withfield",
                    _
                )
            );
            if allocation && pc != start {
                break;
            }
            writes.insert(dst);
            reads.extend(
                args.iter()
                    .filter_map(|v| if let Arg::Reg(r) = v { Some(*r) } else { None }),
            );
            pc += 1;
            if allocation {
                break;
            }
        }
        pc = pc.max(start + 1);
        groups.push((start, pc));
    }
    groups
}
fn emit_assignment(s: &mut String, lane: usize, op: &Inst) {
    if let Inst::Eval(dst, name @ ("push" | "concat" | "set"), args) = op {
        let op = match *name {
            "push" => 0,
            "concat" => 1,
            _ => 2,
        };
        let third = args.get(2).copied().unwrap_or(Arg::Word(5, 0));
        let _ = writeln!(
            s,
            "copy_array(lane,base+{dst},{op},{},{},{});",
            expr(args[0]),
            expr(args[1]),
            expr(third)
        );
        return;
    }
    let (dst, rhs) = match op {
        Inst::Copy(dst, a) => (*dst, expr(*a)),
        Inst::Eval(dst, name, args) => {
            let operands = args.iter().map(|v| expr(*v)).collect::<Vec<_>>().join(",");
            (*dst, format!("z_{name}({operands})"))
        }
        _ => return,
    };
    let _ = writeln!(s, "if(lane=={lane}) regs[base+{dst}]={rhs};");
}
pub(super) fn device(p: &Program) -> String {
    let mut s = String::new();
    let offsets: Vec<_> = p
        .functions
        .iter()
        .scan(0, |offset, f| {
            let old = *offset;
            *offset += f.ops.len();
            Some(old)
        })
        .collect();
    let entry = offsets[p.entry];
    let _ = writeln!(
        s,
        "KERNEL {{int lane=LANE; int pc={entry};int depth=0;int base=0; while(pc>=0){{switch(pc){{"
    );
    for (i, f) in p.functions.iter().enumerate() {
        let start = offsets[i];
        let labels: HashMap<_, _> = f
            .ops
            .iter()
            .enumerate()
            .filter_map(|(i, op)| {
                if let Inst::Label(l) = op {
                    Some((*l, i + start))
                } else {
                    None
                }
            })
            .collect();
        for (a, b) in batches(f) {
            let _ = writeln!(s, "case {}: {{", start + a);
            if assignment(&f.ops[a]).is_some() {
                for (lane, op) in f.ops[a..b].iter().enumerate() {
                    emit_assignment(&mut s, lane, op);
                }
                let _ = writeln!(s, "pc={};", start + b);
            } else {
                control(&mut s, &f.ops[a], start + b, &labels, p, &offsets);
            }
            s.push_str("break;}\n");
        }
    }
    s.push_str("default: if(lane==0)fault();pc=-1;break;} SYNC; } }\n");
    s
}
fn control(
    s: &mut String,
    op: &Inst,
    next: usize,
    labels: &HashMap<usize, usize>,
    p: &Program,
    offsets: &[usize],
) {
    match op {
        Inst::Label(_) => {
            let _ = writeln!(s, "pc={next};");
        }
        Inst::Jump(l) => {
            let _ = writeln!(s, "pc={};", labels[l]);
        }
        Inst::Branch(r, y, n) => {
            let _ = writeln!(s, "pc=regs[base+{r}].y!=0 ? {} : {};", labels[y], labels[n]);
        }
        Inst::Call(dst, f, args) => {
            s.push_str("if(depth+1>=FRAMES){if(lane==0)fault();pc=-1;break;}\nif(lane==0){\n");
            for (src, d) in args.iter().zip(&p.functions[*f].params) {
                let _ = writeln!(s, "regs[base+STRIDE+{d}]=regs[base+{src}];");
            }
            let _ = writeln!(
                s,
                "retpc[depth]={next}; dest[depth]=base+{dst};}} depth++;base+=STRIDE;pc={};",
                offsets[*f]
            );
        }
        Inst::Return(r) => {
            let _ = writeln!(
                s,
                "if(depth==0){{if(lane==0)answer=regs[base+{r}];pc=-1;}}else{{depth--;if(lane==0)regs[dest[depth]]=regs[base+{r}];base-=STRIDE;pc=retpc[depth];}}"
            );
        }
        Inst::Trace(r, id) => {
            let _ = writeln!(
                s,
                "if(lane==0 && nanword(regs[base+{r}]))TRACE({});pc={next};",
                id.0
            );
        }
        _ => unreachable!("only control instructions reach the dispatcher"),
    }
}
