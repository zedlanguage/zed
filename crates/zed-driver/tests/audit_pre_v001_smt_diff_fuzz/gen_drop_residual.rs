//! Family D (24 seeded programs): Deeply nested tuples/records with mixed scalar + heap
//! (`[int]`, `Utf8String`, `Bytes`) + union (`#ok(...) | #empty`) fields exercising
//! `DismantleTake` + `DropResidual` (`direct_field_drop_mask`) across `--opt off` and
//! `--opt release` under `ZED_RT_ASSERT_UNIQUE=1` (`live_objects() == 0`, zero double-free).

use super::prng::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

fn drop_branch_expr(take_nested: bool) -> &'static str {
    if take_nested {
        r#"match box_u {
    #ok(inner) -> {
      (tag_i, arr, txt) = inner;
      a0 = arr[0] else #outOfBounds -> 0;
      tag_i + a0 + txt.len
    },
    #empty -> 17
  }"#
    } else {
        r#"match box_u {
    #ok(inner) -> {
      (tag_i, _arr, _txt) = inner;
      tag_i + 3
    },
    #empty -> 29
  }"#
    }
}

fn generate_drop_residual_case(idx: usize, rng: &mut SeededRng) -> String {
    let take_ok = !idx.is_multiple_of(3);
    let n_iters = 4 + (idx % 7);
    let seed_k = (rng.gen_range(97) as i64) + 1;
    let payload_str = if idx.is_multiple_of(2) {
        "heap_allocated_string_payload_over_15_bytes"
    } else {
        "short_str"
    };
    let branch_expr = drop_branch_expr(idx.is_multiple_of(2));
    let make_union = if take_ok {
        format!(r#"#ok((i + {seed_k}, [i, i + 1, i + 2, i + 3], "{payload_str}" ++ "_{idx}"))"#)
    } else {
        format!(
            r#"if (i mod 2) == 0 {{ #ok((i + {seed_k}, [i, i + 7], "{payload_str}")) }} else {{ #empty }}"#
        )
    };

    format!(
        r#"
type OptPack = #ok((int, [int], Utf8String)) | #empty;

local build_nested(i: int) -> {{
  a: int,
  pair: ([int], Bytes),
  u: OptPack,
  meta: {{ tag: int, label: Utf8String, extra: [int] }}
}} {{
  u_val: OptPack = {make_union};
  {{
    .a = i * 3 + {seed_k};
    .pair = ([i, i + 10, i + 20], "0123456789abcdef_bytes".bytes());
    .u = u_val;
    .meta = {{ .tag = i mod 7; .label = "{payload_str}"; .extra = [i + 1, i + 2]; }};
  }}
}}

local consume_partial(
  rec: {{
    a: int,
    pair: ([int], Bytes),
    u: OptPack,
    meta: {{ tag: int, label: Utf8String, extra: [int] }}
  }}
) -> int {{
  box_u = rec.u;
  u_score = {branch_expr};
  rec.a + rec.meta.tag + u_score
}}

main() -> int {{
  loop i {{
    initial .acc = 0;
    while i < {n_iters};
    r = build_nested(i);
    (_pa, pb) = r.pair;
    bonus = if (i mod 2) == 0 {{ r.meta.tag + pb.len }} else {{ 0 }};
    acc' = acc + consume_partial(r) + bonus;
  }}.acc
}}
"#
    )
}

pub fn run_family_d() -> Result<FamilySummary, Box<dyn std::error::Error>> {
    let mut rng = SeededRng::new(0xD44F_8004_5EED_0004);
    let mut summary = FamilySummary::default();
    for i in 0..24 {
        let tag = format!("fam_d_drop_residual_{i:02}");
        let src = generate_drop_residual_case(i, &mut rng);
        let rep = assert_4way_program(&tag, &src)?;
        if i == 0 || i == 11 || i == 23 {
            let bytes = assert_elf_and_zero_leaks(&tag, &src)?;
            summary.record(bytes);
        } else {
            summary.record(rep.aot_size_bytes);
        }
    }
    Ok(summary)
}
