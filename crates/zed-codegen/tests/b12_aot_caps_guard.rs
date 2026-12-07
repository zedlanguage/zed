//! Regression tests verifying AOT `emit_main_shim` fails closed with
//! `CodegenError::UnencodableCaps` whenever `PortCaps` contains grants outside
//! the 4-bit C-ABI mask (`stdin`, `stdout`, `stderr`, `clock`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;

use zed_codegen::{AotConfig, AotObject, AtomTable, CodegenError, OptLevel, emit_module_object};
use zed_intern::Interner;
use zed_rt::PortCaps;
use zed_span::SourceMap;

type TestRes = Result<(), Box<dyn Error>>;

fn stdio_caps() -> PortCaps {
    PortCaps {
        stdin: true,
        stdout: true,
        stderr: true,
        ..PortCaps::default()
    }
}

fn emit_with_caps(
    elab: &zed_check::ElaboratedUnit,
    sources: &SourceMap,
    interner: &Interner,
    atoms: AtomTable,
    port_caps: PortCaps,
) -> Result<AotObject, CodegenError> {
    emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(sources),
        Some(interner),
        &AotConfig {
            opt_level: OptLevel::Fast,
            atoms,
            port_caps,
            ..AotConfig::default()
        },
    )
}

#[test]
fn aot_rejects_unencodable_port_caps_and_accepts_four_bit_caps() -> TestRes {
    let src = "main() -> int = 42;\n";
    let mut sources = SourceMap::new();
    let fid = sources.add_file("caps_guard.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;

    let rejected = [
        PortCaps {
            read_paths: BTreeSet::from(["/data".to_owned()]),
            ..stdio_caps()
        },
        PortCaps {
            log: true,
            ..stdio_caps()
        },
        PortCaps {
            env_vars: BTreeSet::from(["HOME".to_owned()]),
            ..stdio_caps()
        },
    ];
    for caps in rejected {
        let res = emit_with_caps(&elab, &sources, &interner, atoms, caps);
        assert_eq!(res.err(), Some(CodegenError::UnencodableCaps));
    }

    let ok_caps = PortCaps {
        clock: true,
        ..stdio_caps()
    };
    let ok_obj = emit_with_caps(&elab, &sources, &interner, atoms, ok_caps)?;
    assert!(!ok_obj.bytes.is_empty());
    Ok(())
}
