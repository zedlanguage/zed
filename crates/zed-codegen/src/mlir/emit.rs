//! Native structured control and vector-valued register lowering.
#![forbid(unsafe_code)]
use super::graph::{Arg, Function, Inst, Program, Reg};
use std::{collections::BTreeMap, fmt::Write as _};
const W: &str = "vector<2xi64>";
fn types(n: usize) -> String {
    vec![W; n].join(", ")
}
fn arg(out: &mut String, n: &mut usize, a: Arg) -> String {
    let v = format!("%t{n}");
    *n += 1;
    match a {
        Arg::Reg(i) => {
            let _ = writeln!(out, "{v} = memref.load %s{i}[] : memref<{W}>");
        }
        Arg::Word(tag, bits) => {
            let _ = writeln!(out, "{v} = arith.constant dense<[{tag}, {bits}]> : {W}");
        }
    }
    v
}
fn save(out: &mut String, i: Reg, v: &str) {
    let _ = writeln!(out, "memref.store {v}, %s{i}[] : memref<{W}>");
}
struct Emitter {
    out: String,
    decl: BTreeMap<String, usize>,
    n: usize,
}
impl Emitter {
    fn call(&mut self, d: Reg, name: String, a: &[Arg], external: bool) {
        if external {
            self.decl.insert(name.clone(), a.len());
        }
        let args = a
            .iter()
            .map(|v| arg(&mut self.out, &mut self.n, *v))
            .collect::<Vec<_>>()
            .join(", ");
        let v = format!("%t{}", self.n);
        self.n += 1;
        let _ = writeln!(
            self.out,
            "{v} = func.call @{name}({args}) : ({}) -> {W}",
            types(a.len())
        );
        save(&mut self.out, d, &v);
    }
    fn function(&mut self, f: &Function, i: usize) {
        let pars = f
            .params
            .iter()
            .map(|r| format!("%p{r}: {W}"))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(self.out, "func.func @zir{i}({pars}) -> {W} {{");
        for r in 0..f.slots {
            let _ = writeln!(self.out, "%s{r} = memref.alloca() : memref<{W}>");
        }
        for r in &f.params {
            save(&mut self.out, *r, &format!("%p{r}"));
        }
        for (offset, op) in f.ops.iter().enumerate() {
            match op {
                Inst::Copy(r, a) => {
                    let v = arg(&mut self.out, &mut self.n, *a);
                    save(&mut self.out, *r, &v);
                }
                Inst::Eval(r, name, args) => self.call(*r, format!("z_{name}"), args, true),
                Inst::Call(r, f, args) => self.call(*r, format!("zir{f}"), &regs(args), false),
                Inst::Fork(r, _, args, guard) => {
                    let mut args = regs(args);
                    args.push(guard.map_or(Arg::Word(1, 1), Arg::Reg));
                    self.call(*r, format!("fork{i}_{offset}"), &args, true);
                }
                Inst::Trace(r, id) => self.call(
                    *r,
                    "z_trace".into(),
                    &[(*r).into(), Arg::Word(0, id.0.into())],
                    true,
                ),
                Inst::Jump(l) => {
                    let _ = writeln!(self.out, "cf.br ^b{l}");
                }
                Inst::Label(l) => {
                    let _ = writeln!(self.out, "^b{l}:");
                }
                Inst::Branch(r, y, n) => {
                    let v = arg(&mut self.out, &mut self.n, (*r).into());
                    let _ = writeln!(
                        self.out,
                        "%x{offset} = vector.extract {v}[1] : i64 from {W}\n%zero{offset} = arith.constant 0 : i64\n%c{offset} = arith.cmpi ne, %x{offset}, %zero{offset} : i64\ncf.cond_br %c{offset}, ^b{y}, ^b{n}"
                    );
                }
                Inst::Return(r) => {
                    let v = arg(&mut self.out, &mut self.n, (*r).into());
                    let _ = writeln!(self.out, "func.return {v} : {W}");
                }
            }
        }
        self.out.push_str("}\n");
    }
}
fn regs(a: &[Reg]) -> Vec<Arg> {
    a.iter().copied().map(Arg::Reg).collect()
}
pub(super) fn module(p: &Program) -> String {
    let mut e = Emitter {
        out: String::from("module {\n"),
        decl: BTreeMap::new(),
        n: 0,
    };
    for (i, f) in p.functions.iter().enumerate() {
        e.function(f, i);
    }
    for (n, arity) in e.decl {
        let _ = writeln!(e.out, "func.func private @{n}({}) -> {W}", types(arity));
    }
    e.out.push_str("}\n");
    e.out
}
pub(super) fn forks(p: &Program) -> String {
    let mut s = String::new();
    for (i, f) in p.functions.iter().enumerate() {
        for (j, op) in f.ops.iter().enumerate() {
            if let Inst::Fork(_, children, args, _) = op {
                fork(&mut s, &format!("fork{i}_{j}"), children, args.len());
            }
        }
    }
    s
}
fn fork(s: &mut String, name: &str, children: &[usize], n: usize) {
    let params = (0..n).map(|i| format!("W a{i}")).collect::<Vec<_>>();
    let values = (0..n)
        .map(|i| format!("a{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let fields = (0..n)
        .map(|i| format!("j->a[{i}]"))
        .collect::<Vec<_>>()
        .join(",");
    let _ = writeln!(
        s,
        "struct {name}_job {{ W a[{}]; W out; int branch; }};",
        n.max(1)
    );
    for child in children {
        let _ = writeln!(s, "FN W zir{child}({});", params.join(","));
    }
    let _ = writeln!(
        s,
        "static void* {name}_run(void* raw){{auto j=({name}_job*)raw;switch(j->branch){{"
    );
    for (k, child) in children.iter().enumerate() {
        let _ = writeln!(s, "case {k}:j->out=zir{child}({fields});break;");
    }
    let mut pars = params;
    pars.push("W guard".into());
    let k = children.len();
    let _ = writeln!(
        s,
        "}}return nullptr;}}\nFN W {name}({}){{ {name}_job jobs[{k}];pthread_t threads[{k}];W args[{}]={{{values}}};",
        pars.join(","),
        n.max(1)
    );
    let _ = writeln!(
        s,
        "for(int i=0;i<{k};i++){{memcpy(jobs[i].a,args,sizeof(args));jobs[i].branch=i;if(guard.y){{if(pthread_create(&threads[i],nullptr,{name}_run,&jobs[i]))return fault();}}else {name}_run(&jobs[i]);}}"
    );
    let _ = writeln!(
        s,
        "if(guard.y)for(int i=0;i<{k};i++)if(pthread_join(threads[i],nullptr))return fault(); W tuple=z_alloc(word(7,{k})); for(int i=0;i<{k};i++){{if(jobs[i].out.x==4)return jobs[i].out;z_store(tuple,integer(i),jobs[i].out);}}return tuple;}}"
    );
}
