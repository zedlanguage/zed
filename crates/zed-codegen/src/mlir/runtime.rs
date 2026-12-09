//! Shared tagged scalar operations for the native and compute runtimes.
#![forbid(unsafe_code)]
use crate::AtomTable;
use std::fmt::Write as _;
use zed_intern::Interner;
use zed_zir::{ApplyTarget, FuncId, NodeKind, RegionId, ZirModule};

pub(crate) fn operations(atoms: AtomTable) -> String {
    let mut s = format!(
        "#define BOUNDS {}\n#define ZERO {}\n",
        atoms.out_of_bounds, atoms.div_by_zero
    );
    s.push_str(include_str!("word.inc"));
    for (name, op) in [("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/")] {
        let _ = writeln!(
            s,
            "FN W z_{name}(W a,W b) {{\n if(a.x==4)return a; if(b.x==4)return b;\n if(a.x==2 && b.x==2)return fp64(D64(a.y) {op} D64(b.y));\n if(a.x==3 && b.x==3)return fp32(D32(a.y) {op} D32(b.y));\n if(a.x!=0 || b.x!=0)return fault(); return i_{name}(a.y,b.y);\n}}"
        );
    }
    for (name, op) in [("lt", "<"), ("le", "<="), ("gt", ">"), ("ge", ">=")] {
        let _ = writeln!(
            s,
            "FN W z_{name}(W a,W b) {{ if(a.x==4)return a; if(b.x==4)return b; if(a.x!=b.x)return fault(); return flag(a.x==2 ? D64(a.y){op}D64(b.y) : a.x==3 ? D32(a.y){op}D32(b.y) : a.y{op}b.y); }}"
        );
    }
    s.push_str("FN W z_neg(W a){ if(a.x==2)return fp64(-D64(a.y)); if(a.x==3)return fp32(-D32(a.y)); return z_sub(word(0,0),a); }\nFN W z_abs(W a){ if(a.x==2)return fp64(ABS(D64(a.y))); if(a.x==3)return fp32(ABS(D32(a.y))); return a.y<0 ? z_neg(a):a; }\n");
    s
}
fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for b in s.bytes() {
        let _ = write!(out, "\\{b:03o}");
    }
    out.push('"');
    out
}
pub(crate) fn host(z: &ZirModule, names: &Interner, debug: bool) -> String {
    let mut s = String::from("static const char* atom_name(long long n){switch(n){\n");
    for (id, name) in names {
        let _ = writeln!(s, "case {}: return {};", id.0, quote(name));
    }
    s.push_str("default:return \"?\";}}\nstatic void origin(int n){\n");
    if debug {
        s.push_str("switch(n){\n");
        let owners = region_owners(z);
        for (id, n) in z.nodes.iter_enumerated() {
            let span = z.node_spans[id.0 as usize];
            let f = owners[n.region.0 as usize].and_then(|f| z.funcs.get(f));
            let name = f.and_then(|f| names.resolve(f.name)).unwrap_or("?");
            let op = match n.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(f),
                } if z.intrinsic_of(f) == Some(zed_zir::IntrinsicId::MathSqrt) => "Sqrt".into(),
                k => format!("{k:?}"),
            };
            let msg = format!(
                "function={name} NodeId={} operation={op} file={} span={}..{}",
                id.0, span.file.0, span.start.0, span.end.0
            );
            let _ = writeln!(
                s,
                "case {}: fprintf(stderr,\"nan-origin: %s\\n\",{});break;",
                id.0,
                quote(&msg)
            );
        }
        s.push_str("default: fputs(\"nan-origins=0\\n\",stderr);break;}\n");
    }
    s.push_str("}\n");
    s.push_str(include_str!("print.inc"));
    s
}

fn region_owners(z: &ZirModule) -> Vec<Option<FuncId>> {
    let mut owners = vec![None; z.regions.len()];
    for (fid, f) in z.funcs.iter_enumerated() {
        let mut stack = vec![f.body];
        while let Some(RegionId(i)) = stack.pop() {
            owners[i as usize] = Some(fid);
            for id in &z.regions.as_slice()[i as usize].nodes {
                match z.nodes.as_slice()[id.0 as usize].kind {
                    NodeKind::Gamma { branches }
                    | NodeKind::ParFork { branches, .. }
                    | NodeKind::ParBool { branches, .. } => stack.extend_from_slice(
                        &z.region_pool[branches.start as usize..][..branches.len()],
                    ),
                    NodeKind::Theta { body } => stack.push(body),
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        stack.push(body);
                        stack.extend(default_arm);
                        stack.extend(
                            z.else_arm_pool[arms.start as usize..][..arms.len()]
                                .iter()
                                .map(|a| a.handler),
                        );
                    }
                    _ => (),
                }
            }
        }
    }
    owners
}
