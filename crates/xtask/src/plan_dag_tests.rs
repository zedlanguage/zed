//! Unit tests for `plan_dag` parsing, ring checking, and sub-DAG validation.

use crate::plan_dag::{
    PlanRow, PlanStatus, SubPlanRow, parse_plan_dag, parse_plan_status, parse_rings,
    parse_sub_plan_dag, summarize_plan_rows,
};
use crate::plan_dag_validate::{validate_plan_rows, validate_rings, validate_sub_plan_rows};

fn sub(parent: &str, id: &str, title: &str, needs: &[&str]) -> SubPlanRow {
    SubPlanRow {
        parent: parent.to_owned(),
        id: id.to_owned(),
        title: title.to_owned(),
        needs: needs.iter().map(|s| (*s).to_owned()).collect(),
    }
}

#[test]
fn parses_and_validates_module_sub_dags_and_rejects_invalid_cases() {
    let md = "# Plan
## Items by level
| Level | Id | Title | Size | Hard | Needs | Files |
|---|---|---|---|---|---|---|
| 0 | R0-01 | Done: root | S | no | none | `a` |
| 1 | R0-02 | Active [w]: child | M | no | R0-01 | `b` |

## Module sub-DAGs
| Parent | Id | Title | Needs | Files |
|---|---|---|---|---|
| R0-01 | id | Done: Copy \\| u32 handle | none | `id.rs` |
| R0-01 | arena | Done: Owning arena | id | `arena.rs` |
| R0-02 | base | Done: Base types | none | `base.rs` |
| R0-02 | mid | Active [w]: Mid pass | base | `mid.rs` |
| R0-02 | top | Top facade | mid | `lib.rs` |
";
    let rows = parse_plan_dag(md).unwrap();
    let subs = parse_sub_plan_dag(md).unwrap();
    assert_eq!(rows.len(), 2);
    assert_eq!(subs.len(), 5);
    assert_eq!(subs[0].title, "Done: Copy | u32 handle");
    assert!(validate_plan_rows(&rows).is_ok());
    assert!(validate_sub_plan_rows(&rows, &subs).is_ok());
    let sum = summarize_plan_rows(&rows, &subs);
    assert_eq!((sum.sub_parents, sum.sub_total, sum.sub_done), (2, 5, 3));

    // Unknown parent, duplicate id, unknown need, self-loop, cycle, redundant edge.
    assert!(validate_sub_plan_rows(&rows, &[sub("R9-99", "x", "orphan", &[])]).is_err());
    assert!(
        validate_sub_plan_rows(
            &rows,
            &[sub("R0-02", "dup", "a", &[]), sub("R0-02", "dup", "b", &[])]
        )
        .is_err()
    );
    assert!(validate_sub_plan_rows(&rows, &[sub("R0-02", "a", "bad", &["missing"])]).is_err());
    assert!(validate_sub_plan_rows(&rows, &[sub("R0-02", "a", "self", &["a"])]).is_err());
    assert!(
        validate_sub_plan_rows(
            &rows,
            &[
                sub("R0-02", "a", "a", &["b"]),
                sub("R0-02", "b", "b", &["a"])
            ]
        )
        .is_err()
    );
    assert!(
        validate_sub_plan_rows(
            &rows,
            &[
                sub("R0-02", "a", "Done: a", &[]),
                sub("R0-02", "b", "Done: b", &["a"]),
                sub("R0-02", "c", "c", &["a", "b"]),
            ]
        )
        .is_err()
    );

    // Done ordering & parent consistency.
    assert!(
        validate_sub_plan_rows(
            &rows,
            &[
                sub("R0-02", "a", "Active [w]: a", &[]),
                sub("R0-02", "b", "Done: b", &["a"]),
            ]
        )
        .is_err()
    );
    assert!(validate_sub_plan_rows(&rows, &[sub("R0-01", "a", "Active [w]: open", &[])]).is_err());

    // Verified status parsing, summary count, and prerequisite checks.
    assert_eq!(parse_plan_status("Verified: queued"), PlanStatus::Verified);
    assert_eq!(parse_plan_status("Done (legacy)"), PlanStatus::Done);
    let ver_rows = vec![
        PlanRow {
            level: 0,
            id: "R0-01".to_owned(),
            title: "Done: root".to_owned(),
            needs: vec![],
        },
        PlanRow {
            level: 1,
            id: "R0-02".to_owned(),
            title: "Verified: queued to land".to_owned(),
            needs: vec!["R0-01".to_owned()],
        },
    ];
    assert!(validate_plan_rows(&ver_rows).is_ok());
    assert_eq!(summarize_plan_rows(&ver_rows, &[]).verified, 1);
    assert!(
        validate_sub_plan_rows(
            &ver_rows,
            &[
                sub("R0-02", "a", "Done: ok", &[]),
                sub("R0-02", "b", "Verified: ok", &["a"]),
            ]
        )
        .is_ok()
    );
    assert!(
        validate_sub_plan_rows(
            &ver_rows,
            &[
                sub("R0-02", "a", "Active [w]: open", &[]),
                sub("R0-02", "b", "Verified: bad", &["a"]),
            ]
        )
        .is_err()
    );

    // Verified row with non-Done/non-Verified prerequisite fails validation.
    let bad_ver_rows = vec![
        PlanRow {
            level: 0,
            id: "R0-01".to_owned(),
            title: "Active [w]: open".to_owned(),
            needs: vec![],
        },
        PlanRow {
            level: 1,
            id: "R0-02".to_owned(),
            title: "Verified: bad".to_owned(),
            needs: vec!["R0-01".to_owned()],
        },
    ];
    assert!(validate_plan_rows(&bad_ver_rows).is_err());

    // Rings table parsing and validation.
    let rings =
        parse_rings("## Rings\n| Ring | Title |\n|---|---|\n| R0 | Base |\n| R1 | Core |\n");
    assert_eq!(rings.len(), 2);
    assert!(validate_rings(&rings, &ver_rows).is_ok());
    assert!(validate_rings(&[rings[0].clone(), rings[0].clone()], &ver_rows).is_err());
    assert!(
        validate_rings(
            &rings[..1],
            &[PlanRow {
                level: 0,
                id: "R9-01".to_owned(),
                title: "undeclared".to_owned(),
                needs: vec![],
            }]
        )
        .is_err()
    );
    assert!(parse_rings("# No rings section").is_empty());
    assert!(parse_sub_plan_dag("# No sub-dags").unwrap().is_empty());

    // Short / non-data lines in rings, plan, and sub-DAG tables are skipped cleanly.
    let noisy = "## Rings\n| short |\n| R0 | Base |\n## Items by level\n| short |\n| 0 | R0-01 | Waiting: hold | S | no | none | `a` |\n## Module sub-DAGs\n| short |\n| R0-01 | a | Done: ok | none | `a.rs` |\n";
    let r_noisy = parse_rings(noisy);
    assert_eq!(r_noisy.len(), 1);
    let p_noisy = parse_plan_dag(noisy).unwrap();
    assert_eq!(p_noisy.len(), 1);
    let s_noisy = parse_sub_plan_dag(noisy).unwrap();
    assert_eq!(s_noisy.len(), 1);
    let sum_wait = summarize_plan_rows(&p_noisy, &s_noisy);
    assert_eq!(sum_wait.total, 1);
    assert_eq!(sum_wait.ready, 0);

    // `check_plan_dag` fails cleanly on missing file and 0-row `plan_dag.md`.
    let tmp = std::env::temp_dir().join(format!("xtask_plan_dag_err_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    assert!(crate::plan_dag::check_plan_dag(&tmp).is_err());
    std::fs::create_dir_all(tmp.join("docs")).unwrap();
    std::fs::write(tmp.join("docs/plan_dag.md"), "## Items by level\n").unwrap();
    assert!(crate::plan_dag::check_plan_dag(&tmp).is_err());
    let _ = std::fs::remove_dir_all(&tmp);
}
