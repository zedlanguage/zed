//! Cooperative workgroup scheduling with explicit bounded device call frames.
#![forbid(unsafe_code)]
use crate::mlir::MlirLowerError;
use crate::mlir::graph::{Arg, Function, Inst, Program};
use std::fmt::Write as _;
use zed_hash::{FastHashMap, FastHashSet};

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
        let mut reads = FastHashSet::default();
        let mut writes = FastHashSet::default();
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
fn emit_assignment(s: &mut String, lane: usize, op: &Inst) -> Result<(), MlirLowerError> {
    if let Inst::Eval(dst, name @ ("push" | "concat" | "set"), args) = op {
        let op_code = match *name {
            "push" => 0,
            "concat" => 1,
            _ => 2,
        };
        let a0 = *args
            .first()
            .ok_or(MlirLowerError::Invalid("missing array operand 0"))?;
        let a1 = *args
            .get(1)
            .ok_or(MlirLowerError::Invalid("missing array operand 1"))?;
        let third = args.get(2).copied().unwrap_or(Arg::Word(5, 0));
        let _ = writeln!(
            s,
            "copy_array(lane,base+{dst},{op_code},{},{},{});",
            expr(a0),
            expr(a1),
            expr(third)
        );
        return Ok(());
    }
    let (dst, rhs) = match op {
        Inst::Copy(dst, a) => (*dst, expr(*a)),
        Inst::Eval(dst, name, args) => {
            let operands = args.iter().map(|v| expr(*v)).collect::<Vec<_>>().join(",");
            (*dst, format!("z_{name}({operands})"))
        }
        Inst::Call(..)
        | Inst::Fork(..)
        | Inst::Label(_)
        | Inst::Jump(_)
        | Inst::Branch(..)
        | Inst::Trace(..)
        | Inst::Return(_) => {
            return Err(MlirLowerError::Invalid(
                "non-assignment instruction in assignment batch",
            ));
        }
    };
    let _ = writeln!(s, "if(lane=={lane}) regs[base+{dst}]={rhs};");
    Ok(())
}
pub(super) fn device(p: &Program) -> Result<String, MlirLowerError> {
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
    let entry = *offsets.get(p.entry).ok_or(MlirLowerError::Invalid(
        "entry function index out of bounds",
    ))?;
    let _ = writeln!(
        s,
        "KERNEL {{int lane=LANE; int pc={entry};int depth=0;int base=0; while(pc>=0){{switch(pc){{"
    );
    for (i, f) in p.functions.iter().enumerate() {
        let start = offsets[i];
        let labels: FastHashMap<usize, usize> = f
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
                    emit_assignment(&mut s, lane, op)?;
                }
                let _ = writeln!(s, "pc={};", start + b);
            } else {
                control(&mut s, &f.ops[a], start + b, &labels, p, &offsets)?;
            }
            s.push_str("break;}\n");
        }
    }
    s.push_str("default: if(lane==0)fault();pc=-1;break;} SYNC; } }\n");
    Ok(s)
}
fn control(
    s: &mut String,
    op: &Inst,
    next: usize,
    labels: &FastHashMap<usize, usize>,
    p: &Program,
    offsets: &[usize],
) -> Result<(), MlirLowerError> {
    match op {
        Inst::Label(_) => {
            let _ = writeln!(s, "pc={next};");
        }
        Inst::Jump(l) => {
            let target = *labels
                .get(l)
                .ok_or(MlirLowerError::Invalid("jump target label out of bounds"))?;
            let _ = writeln!(s, "pc={target};");
        }
        Inst::Branch(r, y, n) => {
            let ty = *labels
                .get(y)
                .ok_or(MlirLowerError::Invalid("branch true label out of bounds"))?;
            let tn = *labels
                .get(n)
                .ok_or(MlirLowerError::Invalid("branch false label out of bounds"))?;
            let _ = writeln!(s, "pc=regs[base+{r}].y!=0 ? {ty} : {tn};");
        }
        Inst::Call(dst, f, args) => {
            let callee = p.functions.get(*f).ok_or(MlirLowerError::Invalid(
                "call target function out of bounds",
            ))?;
            let off = *offsets
                .get(*f)
                .ok_or(MlirLowerError::Invalid("call target offset out of bounds"))?;
            s.push_str("if(depth+1>=FRAMES){if(lane==0)fault();pc=-1;break;}\nif(lane==0){\n");
            for (src, d) in args.iter().zip(&callee.params) {
                let _ = writeln!(s, "regs[base+STRIDE+{d}]=regs[base+{src}];");
            }
            let _ = writeln!(
                s,
                "retpc[depth]={next}; dest[depth]=base+{dst};}} depth++;base+=STRIDE;pc={off};",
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
        Inst::Copy(..) | Inst::Eval(..) | Inst::Fork(..) => {
            return Err(MlirLowerError::Invalid(
                "non-control instruction reached GPU control dispatcher",
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_prog(ops: Vec<Inst>, entry: usize) -> Program {
        Program {
            functions: vec![Function {
                params: Vec::new(),
                slots: 4,
                ops,
            }],
            entry,
            str_pool: Vec::new(),
            cli_entry: false,
        }
    }

    #[test]
    fn schedule_device_fails_closed_on_malformed_ir_instead_of_panicking() {
        let empty = Program {
            functions: Vec::new(),
            entry: 0,
            str_pool: Vec::new(),
            cli_entry: false,
        };
        assert!(device(&empty).is_err());
        assert!(device(&mk_prog(vec![Inst::Jump(99)], 0)).is_err());
        assert!(device(&mk_prog(vec![Inst::Branch(0, 99, 1)], 0)).is_err());
        assert!(device(&mk_prog(vec![Inst::Label(1), Inst::Branch(0, 1, 99)], 0)).is_err());
        assert!(device(&mk_prog(vec![Inst::Call(0, 9, vec![])], 0)).is_err());
        assert!(device(&mk_prog(vec![Inst::Eval(0, "push", vec![])], 0)).is_err());
        assert!(
            device(&mk_prog(
                vec![Inst::Eval(0, "concat", vec![Arg::Word(0, 1)])],
                0
            ))
            .is_err()
        );
        let mut s = String::new();
        assert!(emit_assignment(&mut s, 0, &Inst::Return(0)).is_err());
        let p = mk_prog(vec![Inst::Return(0)], 0);
        let labels = FastHashMap::default();
        assert!(
            control(
                &mut s,
                &Inst::Copy(0, Arg::Word(0, 1)),
                1,
                &labels,
                &p,
                &[0]
            )
            .is_err()
        );
        assert!(control(&mut s, &Inst::Call(0, 0, vec![]), 1, &labels, &p, &[]).is_err());
    }

    #[test]
    fn schedule_unfold_batches_and_control_cover_all_ops() {
        let mut f0 = Function {
            params: vec![0],
            slots: 4,
            ops: vec![
                Inst::Fork(1, vec![1], vec![0], None),
                Inst::Eval(
                    2,
                    "store",
                    vec![Arg::Reg(1), Arg::Word(0, 0), Arg::Word(0, 10)],
                ),
                Inst::Eval(
                    3,
                    "store",
                    vec![Arg::Reg(1), Arg::Word(0, 2), Arg::Word(0, 20)],
                ),
                Inst::Eval(2, "push", vec![Arg::Reg(1), Arg::Word(0, 3)]),
                Inst::Eval(2, "concat", vec![Arg::Reg(1), Arg::Reg(2)]),
                Inst::Eval(
                    2,
                    "set",
                    vec![Arg::Reg(1), Arg::Word(0, 0), Arg::Word(0, 9)],
                ),
                Inst::Copy(3, Arg::Word(0, 1)),
                Inst::Eval(2, "alloc", vec![Arg::Word(7, 2)]),
                Inst::Label(10),
                Inst::Branch(3, 10, 11),
                Inst::Label(11),
                Inst::Jump(12),
                Inst::Label(12),
                Inst::Trace(3, zed_zir::NodeId(1)),
                Inst::Return(2),
            ],
        };
        unfold(&mut f0);
        let f1 = Function {
            params: vec![0],
            slots: 2,
            ops: vec![Inst::Return(0)],
        };
        let prog = Program {
            functions: vec![f0, f1],
            entry: 0,
            str_pool: Vec::new(),
            cli_entry: false,
        };
        let src = device(&prog).expect("device");
        assert!(src.contains("copy_array(lane,base+2,0,"));
        assert!(src.contains("copy_array(lane,base+2,1,"));
        assert!(src.contains("copy_array(lane,base+2,2,"));
        assert!(src.contains("TRACE(1)"));
    }
}
