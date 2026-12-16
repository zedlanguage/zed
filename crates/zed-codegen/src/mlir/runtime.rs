//! Shared tagged scalar operations for the native and compute runtimes.
#![forbid(unsafe_code)]
use crate::AtomTable;
use std::fmt::Write as _;
use zed_intern::Interner;
use zed_zir::{ApplyTarget, FuncId, NodeKind, RegionId, ZirModule};

pub(crate) fn operations(atoms: AtomTable) -> String {
    let mut s = format!(
        "#define BOUNDS {}\n#define ZERO {}\n#define INVALID {}\n",
        atoms.out_of_bounds, atoms.div_by_zero, atoms.invalid
    );
    s.push_str(include_str!("word.inc"));
    s.push_str(include_str!("low_float.inc"));
    push_arith_and_cmp(&mut s, false);
    s
}

pub(crate) fn native_operations(atoms: AtomTable, str_pool: &[Vec<u8>]) -> String {
    let mut s = format!(
        "#define BOUNDS {}\n#define ZERO {}\n#define INVALID {}\n#define BAD_ENCODING {}\n\
         #define NOT_FINITE {}\n#define TYPE_MISMATCH {}\n#define STDOUT_PORT {}\n\
         #define STDERR_PORT {}\n#define LIT_COUNT {}\n",
        atoms.out_of_bounds,
        atoms.div_by_zero,
        atoms.invalid,
        atoms.bad_encoding,
        atoms.not_finite,
        atoms.type_mismatch,
        atoms.stdout_port,
        atoms.stderr_port,
        str_pool.len(),
    );
    s.push_str("static const char* lit_data[] = {");
    if str_pool.is_empty() {
        s.push_str("\"\"");
    } else {
        for (i, bytes) in str_pool.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            s.push_str(&quote_bytes(bytes));
        }
    }
    s.push_str("};\nstatic const size_t lit_len[] = {");
    if str_pool.is_empty() {
        s.push('0');
    } else {
        for (i, bytes) in str_pool.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            let _ = write!(s, "{}", bytes.len());
        }
    }
    s.push_str("};\n");
    s.push_str(include_str!("host_str.inc"));
    s.push_str(include_str!("host_str_ext.inc"));
    s.push_str(include_str!("word.inc"));
    s.push_str(include_str!("low_float.inc"));
    push_arith_and_cmp(&mut s, true);
    s
}

fn push_arith_and_cmp(s: &mut String, host: bool) {
    for (name, op) in [("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/")] {
        let str_hook = if host && name == "add" {
            "\n if(a.x==9 && b.x==9)return z_str_concat(a,b);"
        } else {
            ""
        };
        let _ = writeln!(
            s,
            "FN W z_{name}(W a,W b) {{\n if(a.x==4)return a; if(b.x==4)return b;{str_hook}\n if(a.x==2 && b.x==2)return fp64(D64(a.y) {op} D64(b.y));\n if(a.x==3 && b.x==3)return fp32(D32(a.y) {op} D32(b.y));\n if(a.x!=0 || b.x!=0)return fault(); return i_{name}(a.y,b.y);\n}}"
        );
    }
    for (name, op) in [("lt", "<"), ("le", "<="), ("gt", ">"), ("ge", ">=")] {
        let str_hook = if host {
            format!(" if((a.x==9&&b.x==9)||(a.x==10&&b.x==10))return flag(z_slice_cmp(a,b){op}0);")
        } else {
            String::new()
        };
        let _ = writeln!(
            s,
            "FN W z_{name}(W a,W b) {{ if(a.x==4)return a; if(b.x==4)return b;{str_hook} if(a.x!=b.x)return fault(); return flag(a.x==2 ? D64(a.y){op}D64(b.y) : a.x==3 ? D32(a.y){op}D32(b.y) : a.y{op}b.y); }}"
        );
    }
    s.push_str("FN W z_neg(W a){ if(a.x==2)return fp64(-D64(a.y)); if(a.x==3)return fp32(-D32(a.y)); return z_sub(word(0,0),a); }\nFN W z_abs(W a){ if(a.x==2)return fp64(ABS(D64(a.y))); if(a.x==3)return fp32(ABS(D32(a.y))); return a.y<0 ? z_neg(a):a; }\n");
}

pub(crate) fn native_entry(names: &Interner, entry: usize, cli_entry: bool) -> String {
    if !cli_entry {
        return format!(
            "FN W zir{entry}();\nint main(){{W v=zir{entry}();origin(first_nan.load());if(!render(v,heap,0))return 2;puts(\"\");return 0;}}\n"
        );
    }
    let fields: Vec<(&str, u32)> = ["args", "env", "stderr", "stdin", "stdout"]
        .into_iter()
        .filter_map(|k| names.get(k).map(|sym| (k, sym.0)))
        .collect();
    let mut s = format!("FN W zir{entry}(W);\nint main(int argc, char** argv){{\n");
    s.push_str("W arr = z_alloc(word(6, argc));\n");
    s.push_str("for(int i=0;i<argc;i++){const char* c=argv[i]?argv[i]:\"\";W st=slice_alloc(9,reinterpret_cast<const uint8_t*>(c),strlen(c));z_store(arr,integer(i),st);}\n");
    let _ = writeln!(s, "W rec = z_alloc(word(8, {}));", fields.len() * 2);
    for (idx, (k, sym)) in fields.iter().enumerate() {
        let val = if *k == "args" {
            "arr"
        } else {
            "z_alloc(word(6, 0))"
        };
        let _ = writeln!(
            s,
            "z_store(rec, integer({}), word(4, {})); z_store(rec, integer({}), {val});",
            idx * 2,
            sym,
            idx * 2 + 1
        );
    }
    let _ = writeln!(
        s,
        "W v = zir{entry}(rec);\norigin(first_nan.load());\nif(v.x==5)return 0;\nif(v.x==0)return int(v.y);\nif(v.x==4||v.x==11)return 1;\nif(!render(v,heap,0))return 2;\nputs(\"\");return 0;\n}}"
    );
    s
}

fn quote_bytes(bytes: &[u8]) -> String {
    let mut out = String::from("\"");
    for &b in bytes {
        let _ = write!(out, "\\{b:03o}");
    }
    out.push('"');
    out
}
fn quote(s: &str) -> String {
    quote_bytes(s.as_bytes())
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

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ElseArm, IntrinsicId, ModuleBuilder, RegionKind, ZirType};

    #[test]
    fn native_operations_entry_and_host_cover_all_runtime_builders() {
        let atoms = AtomTable::default();
        let ops_empty = native_operations(atoms, &[]);
        assert!(ops_empty.contains("z_cast_float_fmt"));
        assert!(ops_empty.contains("lit_data[] = {\"\"}"));
        let ops_pool = native_operations(atoms, &[b"hi".to_vec(), b"ok".to_vec()]);
        assert!(ops_pool.contains("LIT_COUNT 2") && ops_pool.contains("lit_len[] = {2,2}"));

        let mut names = Interner::new();
        let _ = names.intern("args");
        let _ = names.intern("stdout");
        let main0 = native_entry(&names, 0, false);
        assert!(main0.contains("int main()"));
        let main_cli = native_entry(&names, 0, true);
        assert!(main_cli.contains("int main(int argc, char** argv)"));

        let sp = Span::synthetic();
        let mut mb = ModuleBuilder::new();
        let (sq_r, _) = mb.create_region(RegionKind::Function, &[]).expect("sq_r");
        let (_, sq_c) = mb
            .emit_const(
                sq_r,
                ConstVal::F64(zed_num::CanonF64::new(2.0)),
                EdgeFact::typed(ZirType::F64),
                sp,
            )
            .expect("sq_c");
        mb.set_region_results(sq_r, &[sq_c]).expect("sq_r res");
        let sqrt_fid = mb
            .add_function(names.intern("sqrt"), sq_r, false, sp)
            .expect("sqrt_fid");
        mb.record_intrinsic(sqrt_fid, IntrinsicId::MathSqrt);

        let (rid, _) = mb.create_region(RegionKind::Function, &[]).expect("region");
        let (b_r, _) = mb
            .create_region(RegionKind::GammaBranch, &[])
            .expect("branch");
        let (_, c1) = mb
            .emit_const(
                b_r,
                ConstVal::Bool(true),
                EdgeFact::typed(ZirType::Bool),
                sp,
            )
            .expect("c1");
        mb.set_region_results(b_r, &[c1]).expect("b_r res");
        let (t_r, _) = mb.create_region(RegionKind::ThetaBody, &[]).expect("theta");
        let (_, c2) = mb
            .emit_const(
                t_r,
                ConstVal::Bool(false),
                EdgeFact::typed(ZirType::Bool),
                sp,
            )
            .expect("c2");
        mb.set_region_results(t_r, &[c2]).expect("t_r res");
        let (eb_r, _) = mb
            .create_region(RegionKind::ElseBody, &[])
            .expect("else body");
        let (_, e_in) = mb
            .emit_const(
                eb_r,
                ConstVal::F64(zed_num::CanonF64::new(4.0)),
                EdgeFact::typed(ZirType::F64),
                sp,
            )
            .expect("e_in");
        let (_, e_sq) = mb
            .emit_apply(
                eb_r,
                ApplyTarget::Direct(sqrt_fid),
                &[e_in],
                &[EdgeFact::typed(ZirType::F64)],
                sp,
            )
            .expect("sqrt");
        mb.set_region_results(eb_r, &[e_sq[0]]).expect("eb_r res");
        let (eh_r, _) = mb
            .create_region(RegionKind::ElseHandler, &[])
            .expect("handler");
        let (_, eh_c) = mb
            .emit_const(
                eh_r,
                ConstVal::F64(zed_num::CanonF64::new(0.0)),
                EdgeFact::typed(ZirType::F64),
                sp,
            )
            .expect("eh_c");
        mb.set_region_results(eh_r, &[eh_c]).expect("eh_r res");
        let (ed_r, _) = mb
            .create_region(RegionKind::ElseHandler, &[])
            .expect("def handler");
        let (_, ed_c) = mb
            .emit_const(
                ed_r,
                ConstVal::F64(zed_num::CanonF64::new(1.0)),
                EdgeFact::typed(ZirType::F64),
                sp,
            )
            .expect("ed_c");
        mb.set_region_results(ed_r, &[ed_c]).expect("ed_r res");
        let (_, cond) = mb
            .emit_const(
                rid,
                ConstVal::Bool(true),
                EdgeFact::typed(ZirType::Bool),
                sp,
            )
            .expect("cond");
        let _ = mb.emit_gamma(
            rid,
            cond,
            &[],
            &[b_r, b_r],
            &[EdgeFact::typed(ZirType::Bool)],
            sp,
        );
        let _ = mb.emit_theta(rid, t_r, &[], &[EdgeFact::typed(ZirType::Bool)], sp);
        let (_, out) = mb
            .emit_else_handle(
                rid,
                eb_r,
                &[ElseArm {
                    atom: names.intern("err"),
                    handler: eh_r,
                }],
                Some(ed_r),
                &[],
                &[EdgeFact::typed(ZirType::F64)],
                sp,
            )
            .expect("else");
        mb.set_region_results(rid, &[out[0]]).expect("rid res");
        let fid = mb
            .add_function(names.intern("entry"), rid, true, sp)
            .expect("fn");
        mb.set_entry(fid);
        let z = mb.finish();

        let h0 = host(&z, &names, false);
        assert!(h0.contains("atom_name") && !h0.contains("nan-origin:"));
        let h1 = host(&z, &names, true);
        assert!(h1.contains("nan-origin: %s") && h1.contains("nan-origins=0"));
    }
}
