#![forbid(unsafe_code)]
//! Dedicated Round-7 (`R7-CONV-DRV`) regression suite covering:
//! - `R7-A02` + `R7-O-N1`: per-path oracle exactness for `(Any, #errs(Map(#e, #e)))`
//!   and all composite carriers + lossless multi-byte UTF-8 canonical normalization.
//! - `R7-04` (Carbon): parenthesized `({ local Utf8String... })` multi-unit
//!   interpolation shims inside `if` heads, `match` scrutinees, `match` arm
//!   binary expressions, and nested interpolations (4-way differential parity).
//! - `R7-A05` / `R7-O1`: cached punned call-arg & record-field cross-unit linking
//!   with wide top-level overload chains (4-way differential parity).

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::oracle::{
    normalize_any_canon, normalize_errs_set_canonical, verify_kernel_wire_parity_typed,
};
use zed_driver::{
    DriverError, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    compile_workspace_file, run_workspace_jit, verify_differential,
};
use zed_intern::Interner;
use zed_types::TypeArena;

type TestRes = Result<(), Box<dyn Error>>;

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "zed_r7_drv_{tag}_{}_{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn r7_a02_per_path_oracle_exactness_and_utf8_normalization() -> TestRes {
    let mut interner = Interner::new();
    let errs_sym = interner.intern("errs");
    let e_sym = interner.intern("e");
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let ok_sym = interner.intern("ok");

    let mut arena = TypeArena::new();
    let e_atom = arena.atom(e_sym);
    let exact_map = arena.map(e_atom, e_atom);
    let exact_set = arena.set(e_atom);
    let errs_map = arena.atom_payload(errs_sym, exact_map);
    let errs_set = arena.atom_payload(errs_sym, exact_set);
    let errs_any = arena.atom_payload(errs_sym, arena.any);
    let pair_any_errs_map = arena.tuple([arena.any, errs_map]);
    let pair_any_errs_set = arena.tuple([arena.any, errs_set]);
    let pair_any_errs_any = arena.tuple([arena.any, errs_any]);
    let arr_int = arena.array(arena.int_ty);
    let pair_any_arr = arena.tuple([arena.any, arr_int]);

    // 1. `(Any, #errs(Map(#e, #e)))`: accepts array<->tuple normalization in slot 0,
    //    while REJECTING a forged `set:{...}` wire tag in exact slot 1!
    let k_good = format!(
        "tuple:(tuple:(int:1),atom:{}(map:{{atom:{}=>atom:{}}}))",
        errs_sym.0, e_sym.0, e_sym.0
    );
    let p_good = format!(
        "tuple:(array:[int:1],atom:{}(map:{{atom:{}=>atom:{}}}))",
        errs_sym.0, e_sym.0, e_sym.0
    );
    let p_forged_set = format!(
        "tuple:(array:[int:1],atom:{}(set:{{atom:{}}}))",
        errs_sym.0, e_sym.0
    );
    assert_eq!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &k_good,
            &p_good,
            false,
            Some(pair_any_errs_map),
            &arena,
        )?,
        p_good
    );
    assert!(matches!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &k_good,
            &p_forged_set,
            false,
            Some(pair_any_errs_map),
            &arena,
        ),
        Err(DriverError::OracleMismatch { .. })
    ));

    // 2. `(Any, #errs(Set(#e)))`: rejects forged `map:{...}` in exact slot 1.
    let k_set = format!(
        "tuple:(tuple:(int:1),atom:{}(set:{{atom:{}}}))",
        errs_sym.0, e_sym.0
    );
    let p_set_ok = format!(
        "tuple:(array:[int:1],atom:{}(set:{{atom:{}}}))",
        errs_sym.0, e_sym.0
    );
    let p_set_forged_map = format!(
        "tuple:(array:[int:1],atom:{}(map:{{atom:{}=>atom:{}}}))",
        errs_sym.0, e_sym.0, e_sym.0
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &k_set,
            &p_set_ok,
            false,
            Some(pair_any_errs_set),
            &arena,
        )
        .is_ok()
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &k_set,
            &p_set_forged_map,
            false,
            Some(pair_any_errs_set),
            &arena,
        )
        .is_err()
    );

    // 3. `(Any, [int])`: rejects forged `tuple:(...)` in exact `[int]` slot 1.
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            "tuple:(tuple:(int:1),array:[int:2,int:3])",
            "tuple:(array:[int:1],array:[int:2,int:3])",
            false,
            Some(pair_any_arr),
            &arena,
        )
        .is_ok()
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            "tuple:(tuple:(int:1),array:[int:2,int:3])",
            "tuple:(array:[int:1],tuple:(int:2,int:3))",
            false,
            Some(pair_any_arr),
            &arena,
        )
        .is_err()
    );

    // 4. `(Any, #errs(Any))`: both slots ambiguous -> accepts map<->set in slot 1,
    //    still rejects non-identity map vs set.
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &k_good,
            &p_forged_set,
            false,
            Some(pair_any_errs_any),
            &arena,
        )
        .is_ok()
    );
    let k_non_id = format!(
        "tuple:(tuple:(int:1),atom:{}(map:{{atom:{}=>int:99}}))",
        errs_sym.0, e_sym.0
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &k_non_id,
            &p_forged_set,
            false,
            Some(pair_any_errs_any),
            &arena,
        )
        .is_err()
    );

    // 5. Record, Map, Set, Array, multi-arg & single-arg AtomPayload, empty containers,
    //    mixed-length tuple unions, and `Mu` recursive types.
    let rec_ty = arena.closed_record([(a_sym, arena.any), (b_sym, errs_map)]);
    let errs_map_s = format!(
        "atom:{}(map:{{atom:{}=>atom:{}}})",
        errs_sym.0, e_sym.0, e_sym.0
    );
    let errs_set_s = format!("atom:{}(set:{{atom:{}}})", errs_sym.0, e_sym.0);
    let rk = format!(
        "record:{{{}={},{}={errs_map_s}}}",
        a_sym.0, "tuple:(int:1)", b_sym.0
    );
    let rp_ok = format!(
        "record:{{{}={},{}={errs_map_s}}}",
        a_sym.0, "array:[int:1]", b_sym.0
    );
    let rp_bad = format!(
        "record:{{{}={},{}={errs_set_s}}}",
        a_sym.0, "array:[int:1]", b_sym.0
    );
    assert!(
        verify_kernel_wire_parity_typed(errs_sym.0, &rk, &rp_ok, false, Some(rec_ty), &arena)
            .is_ok()
    );
    assert!(
        verify_kernel_wire_parity_typed(errs_sym.0, &rk, &rp_bad, false, Some(rec_ty), &arena)
            .is_err()
    );

    // Exact outer Map(int, (Any, #errs(Map(#e,#e)))) with 2 entries:
    let map_mixed = arena.map(arena.int_ty, pair_any_errs_map);
    let mk = format!("map:{{int:1=>{k_good},int:2=>{k_good}}}");
    let mp_ok = format!("map:{{int:1=>{p_good},int:2=>{p_good}}}");
    let mp_bad = format!("map:{{int:1=>{p_good},int:2=>{p_forged_set}}}");
    assert!(
        verify_kernel_wire_parity_typed(errs_sym.0, &mk, &mp_ok, false, Some(map_mixed), &arena)
            .is_ok()
    );
    assert!(
        verify_kernel_wire_parity_typed(errs_sym.0, &mk, &mp_bad, false, Some(map_mixed), &arena)
            .is_err()
    );

    // Exact outer Set(Any) & Array(Any) + empty containers:
    let set_any = arena.set(arena.any);
    let arr_any = arena.array(arena.any);
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            "set:{tuple:(int:1),tuple:(int:2)}",
            "set:{array:[int:1],array:[int:2]}",
            false,
            Some(set_any),
            &arena,
        )
        .is_ok()
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            "set:{tuple:(int:1)}",
            "map:{array:[int:1]=>array:[int:1]}",
            false,
            Some(set_any),
            &arena,
        )
        .is_err()
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            "array:[tuple:(int:1),set:{}]",
            "array:[array:[int:1],map:{}]",
            false,
            Some(arr_any),
            &arena,
        )
        .is_ok()
    );
    let zero_tup = arena.tuple([]);
    let empty_tup_ty = arena.tuple([
        arena.any, arr_int, zero_tup, exact_set, exact_map, rec_ty, errs_any,
    ]);
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!(
                "tuple:(tuple:(int:1),array:[],tuple:(),set:{{}},map:{{}},record:{{}},atom:{}())",
                errs_sym.0
            ),
            &format!(
                "tuple:(array:[int:1],array:[],tuple:(),set:{{}},map:{{}},record:{{}},atom:{}())",
                errs_sym.0
            ),
            false,
            Some(empty_tup_ty),
            &arena,
        )
        .is_ok()
    );
    // Exercise genuine recursive `Mu` (`mu_var(0)`) unfolding through `visit_type_nodes`.
    let mv = arena.mu_var(0);
    let mu_tup_body = arena.tuple([arena.any, errs_map, mv]);
    let real_mu = arena.mu(None, mu_tup_body)?;
    let mu_k = format!(
        "tuple:(tuple:(int:1),atom:{}(map:{{atom:{}=>atom:{}}}),unit)",
        errs_sym.0, e_sym.0, e_sym.0
    );
    let mu_p = format!(
        "tuple:(array:[int:1],atom:{}(map:{{atom:{}=>atom:{}}}),unit)",
        errs_sym.0, e_sym.0, e_sym.0
    );
    let mu_bad = format!(
        "tuple:(array:[int:1],atom:{}(set:{{atom:{}}}),unit)",
        errs_sym.0, e_sym.0
    );
    assert!(
        verify_kernel_wire_parity_typed(errs_sym.0, &mu_k, &mu_p, false, Some(real_mu), &arena)
            .is_ok()
    );
    assert!(
        verify_kernel_wire_parity_typed(errs_sym.0, &mu_k, &mu_bad, false, Some(real_mu), &arena)
            .is_err()
    );

    // Multi-arg atom `#ok(Any, #errs(Map(#e, #e)))` (both non-tuple and tuple arg 0!)
    // AND single-arg `#ok((Any, #errs(Map(#e, #e))))`:
    let atom_pair = arena.atom_payload(ok_sym, pair_any_errs_map);
    let ak_multi = format!(
        "atom:{}(tuple:(int:1),atom:{}(map:{{atom:{}=>atom:{}}}))",
        ok_sym.0, errs_sym.0, e_sym.0, e_sym.0
    );
    let ap_multi_ok = format!(
        "atom:{}(array:[int:1],atom:{}(map:{{atom:{}=>atom:{}}}))",
        ok_sym.0, errs_sym.0, e_sym.0, e_sym.0
    );
    let ap_multi_bad = format!(
        "atom:{}(array:[int:1],atom:{}(set:{{atom:{}}}))",
        ok_sym.0, errs_sym.0, e_sym.0
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &ak_multi,
            &ap_multi_ok,
            false,
            Some(atom_pair),
            &arena,
        )
        .is_ok()
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &ak_multi,
            &ap_multi_bad,
            false,
            Some(atom_pair),
            &arena,
        )
        .is_err()
    );
    let ak_single = format!("atom:{}({k_good})", ok_sym.0);
    let ap_single_ok = format!("atom:{}({p_good})", ok_sym.0);
    let ap_single_bad = format!("atom:{}({p_forged_set})", ok_sym.0);
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &ak_single,
            &ap_single_ok,
            false,
            Some(atom_pair),
            &arena,
        )
        .is_ok()
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &ak_single,
            &ap_single_bad,
            false,
            Some(atom_pair),
            &arena,
        )
        .is_err()
    );

    // Mixed `Array | Tuple` and `Set | Map` union ambiguity inside exact outer tuple:
    let single_tup = arena.tuple([arena.int_ty]);
    let arr_or_tup = arena.union([arr_int, single_tup]);
    let set_or_map = arena.union([exact_set, exact_map]);
    let mixed_u = arena.tuple([arr_or_tup, set_or_map, errs_map]);
    let muk = format!(
        "tuple:(tuple:(int:1),map:{{atom:{}=>atom:{}}},atom:{}(map:{{atom:{}=>atom:{}}}))",
        e_sym.0, e_sym.0, errs_sym.0, e_sym.0, e_sym.0
    );
    let mup_ok = format!(
        "tuple:(array:[int:1],set:{{atom:{}}},atom:{}(map:{{atom:{}=>atom:{}}}))",
        e_sym.0, errs_sym.0, e_sym.0, e_sym.0
    );
    let mup_bad = format!(
        "tuple:(array:[int:1],set:{{atom:{}}},atom:{}(set:{{atom:{}}}))",
        e_sym.0, errs_sym.0, e_sym.0
    );
    assert!(
        verify_kernel_wire_parity_typed(errs_sym.0, &muk, &mup_ok, false, Some(mixed_u), &arena)
            .is_ok()
    );
    assert!(
        verify_kernel_wire_parity_typed(errs_sym.0, &muk, &mup_bad, false, Some(mixed_u), &arena)
            .is_err()
    );

    // Mixed-length tuple union `(int) | (Utf8String, #errs(Map(#e, #e)))` + malformed wire tail fallback:
    let t1 = arena.tuple([arena.int_ty]);
    let t2 = arena.tuple([arena.str_ty, errs_map]);
    let u_tups = arena.union([t1, t2]);
    let mu_tups = arena.mu(None, u_tups)?;
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!(
                "tuple:(str:\"ok\",atom:{}(map:{{atom:{}=>atom:{}}}))",
                errs_sym.0, e_sym.0, e_sym.0
            ),
            &format!(
                "tuple:(str:\"ok\",atom:{}(set:{{atom:{}}}))",
                errs_sym.0, e_sym.0
            ),
            false,
            Some(mu_tups),
            &arena,
        )
        .is_err()
    );
    // Malformed trailing inputs never panic and preserve raw difference:
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            "tuple:(int:1;bad",
            "tuple:(int:2;bad",
            false,
            Some(pair_any_errs_map),
            &arena,
        )
        .is_err()
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            "array:[int:1;bad",
            "array:[int:2;bad",
            false,
            Some(arr_any),
            &arena,
        )
        .is_err()
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            "map:{int:1;bad",
            "map:{int:2;bad",
            false,
            Some(map_mixed),
            &arena,
        )
        .is_err()
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!("record:{{{}=int:1;bad", a_sym.0),
            &format!("record:{{{}=int:2;bad", a_sym.0),
            false,
            Some(rec_ty),
            &arena,
        )
        .is_err()
    );
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!("atom:{}(tuple:(int:1);bad", ok_sym.0),
            &format!("atom:{}(tuple:(int:2);bad", ok_sym.0),
            false,
            Some(atom_pair),
            &arena,
        )
        .is_err()
    );

    // 6. `R7-O-N1`: Multi-byte UTF-8 inside `normalize_any_canon` & `normalize_errs_set_canonical`
    //    (both inside and outside string literals) preserves UTF-8 losslessly with zero mojibake.
    let utf8_wire = "array:[str:\"café 日本語 🚀 \\\"quoted\\\"\",set:{str:\"αβγ\",str:\"δ\"}]";
    let utf8_norm = normalize_any_canon(utf8_wire);
    assert_eq!(
        utf8_norm,
        "tuple:(str:\"café 日本語 🚀 \\\"quoted\\\"\",map:{str:\"αβγ\"=>str:\"αβγ\",str:\"δ\"=>str:\"δ\"})"
    );
    let utf8_errs = "atom:9(map:{atom:1(str:\"café\")=>atom:1(str:\"café\")})";
    assert_eq!(
        normalize_errs_set_canonical(utf8_errs, 9),
        "atom:9(set:{atom:1(str:\"café\")})"
    );

    // 7. Mixed-arity tuple union `(#errs(Map(#e, #e)), Any) | (int,)` & `[#errs(Map)] | (int, int)`:
    //    arity filtering keeps slot 0 exact despite colliding with 1-tuple `(int,)`.
    let exact_pair = arena.tuple([errs_map, arena.any]);
    let mixed_arity = arena.union([exact_pair, t1]);
    let ma_k = format!(
        "tuple:(atom:{}(map:{{atom:{}=>atom:{}}}),tuple:(int:1))",
        errs_sym.0, e_sym.0, e_sym.0
    );
    let ma_p_ok = format!(
        "tuple:(atom:{}(map:{{atom:{}=>atom:{}}}),array:[int:1])",
        errs_sym.0, e_sym.0, e_sym.0
    );
    let ma_p_forged = format!(
        "tuple:(atom:{}(set:{{atom:{}}}),array:[int:1])",
        errs_sym.0, e_sym.0
    );
    assert_eq!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &ma_k,
            &ma_p_ok,
            false,
            Some(mixed_arity),
            &arena,
        )?,
        ma_p_ok
    );
    assert!(matches!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &ma_k,
            &ma_p_forged,
            false,
            Some(mixed_arity),
            &arena,
        ),
        Err(DriverError::OracleMismatch { .. })
    ));
    // Forged `array:[int:1]` at pure-tuple union exercises `NormFrame::Tuple { close: b']' }`:
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            "tuple:(int:1)",
            "array:[int:1]",
            false,
            Some(mixed_arity),
            &arena,
        )
        .is_err()
    );
    // Exact 1-element `[#errs(Map(#e, #e))] | (int, int)` rejects forged set in length-1 array:
    let arr_errs = arena.array(errs_map);
    let int_pair = arena.tuple([arena.int_ty, arena.int_ty]);
    let arr_errs_or_pair = arena.union([arr_errs, int_pair]);
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!("array:[{errs_map_s}]"),
            &format!("array:[{errs_set_s}]"),
            false,
            Some(arr_errs_or_pair),
            &arena,
        )
        .is_err()
    );
    // Quoted/escaped delimiters inside `compute_seq_arities` never skew tuple arity:
    let quoted_pair = arena.tuple([arena.str_ty, errs_map]);
    let q_k = format!("tuple:(str:\"a,b(\\\"c\\\")\\\\\",{errs_map_s})");
    let q_bad = format!("tuple:(str:\"a,b(\\\"c\\\")\\\\\",{errs_set_s})");
    assert!(
        verify_kernel_wire_parity_typed(errs_sym.0, &q_k, &q_bad, false, Some(quoted_pair), &arena)
            .is_err()
    );

    // 8. Wildcard `AnyAtom`, open/closed `Record` unions, boolean connectives (`Neg`/`Inter`/`Diff`),
    //    and multi-arg non-tuple atom payload fallback:
    let closed_a = arena.closed_record([(a_sym, errs_map)]);
    let closed_b = arena.closed_record([(b_sym, arena.int_ty)]);
    let closed_a2 = arena.closed_record([(a_sym, errs_map), (b_sym, arena.int_ty)]);
    let closed_union = arena.union([closed_a, closed_b, closed_a2]);
    let rec_a_k = format!("record:{{{a_id}={errs_map_s}}}", a_id = a_sym.0);
    let rec_a_bad = format!("record:{{{a_id}={errs_set_s}}}", a_id = a_sym.0);
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &rec_a_k,
            &rec_a_bad,
            false,
            Some(closed_union),
            &arena,
        )
        .is_err()
    );
    let closed_a_set = arena.closed_record([(a_sym, errs_set)]);
    let rec_conflict = arena.union([closed_a, closed_a_set]);
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &rec_a_k,
            &rec_a_bad,
            false,
            Some(rec_conflict),
            &arena,
        )
        .is_ok()
    );
    let neg_int = arena.neg(arena.int_ty);
    let rec_with_neg = arena.union([closed_a, neg_int]);
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &rec_a_k,
            &rec_a_bad,
            false,
            Some(rec_with_neg),
            &arena,
        )
        .is_ok()
    );
    let ok_set = arena.atom_payload(ok_sym, exact_set);
    let atom_with_any_atom = arena.union([ok_set, arena.any_atom]);
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!("atom:{}(tuple:(int:1),set:{{atom:{}}})", ok_sym.0, e_sym.0),
            &format!(
                "atom:{}(array:[int:1],map:{{atom:{}=>atom:{}}})",
                ok_sym.0, e_sym.0, e_sym.0
            ),
            false,
            Some(atom_with_any_atom),
            &arena,
        )
        .is_ok()
    );
    let atom_with_neg = arena.union([ok_set, neg_int]);
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!("atom:{}(set:{{atom:{}}})", ok_sym.0, e_sym.0),
            &format!(
                "atom:{}(map:{{atom:{}=>atom:{}}})",
                ok_sym.0, e_sym.0, e_sym.0
            ),
            false,
            Some(atom_with_neg),
            &arena,
        )
        .is_ok()
    );

    // 9. Independent `Map` key/val merging & `MuVar(0)` union ambiguity:
    let map_val_shared_scalar = {
        let m1 = arena.map(arena.int_ty, errs_map);
        let m2 = arena.map(arena.str_ty, errs_map);
        arena.union([m1, m2])
    };
    assert!(matches!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!("map:{{int:1=>{errs_map_s}}}"),
            &format!("map:{{int:1=>{errs_set_s}}}"),
            false,
            Some(map_val_shared_scalar),
            &arena,
        ),
        Err(DriverError::OracleMismatch { .. })
    ));
    let map_val_shared_seq = {
        let m1 = arena.map(arr_int, errs_map);
        let m2 = arena.map(single_tup, errs_map);
        arena.union([m1, m2])
    };
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!("map:{{tuple:(int:1)=>{errs_map_s}}}"),
            &format!("map:{{array:[int:1]=>{errs_map_s}}}"),
            false,
            Some(map_val_shared_seq),
            &arena,
        )
        .is_ok()
    );
    assert!(matches!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!("map:{{tuple:(int:1)=>{errs_map_s}}}"),
            &format!("map:{{array:[int:1]=>{errs_set_s}}}"),
            false,
            Some(map_val_shared_seq),
            &arena,
        ),
        Err(DriverError::OracleMismatch { .. })
    ));
    let map_key_shared_seq = {
        let m1 = arena.map(errs_map, arr_int);
        let m2 = arena.map(errs_map, single_tup);
        arena.union([m1, m2])
    };
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!("map:{{{errs_map_s}=>tuple:(int:1)}}"),
            &format!("map:{{{errs_map_s}=>array:[int:1]}}"),
            false,
            Some(map_key_shared_seq),
            &arena,
        )
        .is_ok()
    );
    assert!(matches!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!("map:{{{errs_map_s}=>tuple:(int:1)}}"),
            &format!("map:{{{errs_set_s}=>array:[int:1]}}"),
            false,
            Some(map_key_shared_seq),
            &arena,
        ),
        Err(DriverError::OracleMismatch { .. })
    ));
    let mu_set_or_var = {
        let elem = arena.union([exact_set, mv]);
        let arr_elem = arena.array(elem);
        let body = arena.union([exact_map, arr_elem]);
        arena.mu(None, body)?
    };
    assert!(
        verify_kernel_wire_parity_typed(
            errs_sym.0,
            &format!("array:[map:{{atom:{}=>atom:{}}}]", e_sym.0, e_sym.0),
            &format!("array:[set:{{atom:{}}}]", e_sym.0),
            false,
            Some(mu_set_or_var),
            &arena,
        )
        .is_ok()
    );

    // 10. Full end-to-end 4-way differential parity on `(Any, #errs(Map(#e, #e)))` + UTF-8,
    //     `#ok(Set(#e)) | #_`, `{ a: Set(#e) } | { b: int }`, and 3-branch Array/Set unions:
    let src = concat!(
        "make_any(flag: bool) -> Any = if flag { [1, 2] } else { \"café 日本語\" };\n",
        "main() -> (Any, Any, #errs(Map(#e, #e))) = (\n",
        "    make_any(true),\n",
        "    make_any(false),\n",
        "    #errs(Map((#e, #e))),\n",
        ");\n",
    );
    let rep = verify_differential(
        "r7_a02_any_and_exact_errs_map",
        src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_canonical.contains("café 日本語"));

    for (tag, prog) in [
        (
            "r7_wildcard_any_atom_map",
            "main() -> #ok(Set(#e)) | #_ = #ok(Map((#e, #e)));\n",
        ),
        (
            "r7_wildcard_any_atom_set",
            "main() -> #ok(Set(#e)) | #_ = #ok(Set(#e));\n",
        ),
        (
            "r7_wildcard_open_record_map",
            "main() -> { a: Set(#e) } | { b: int } = { a: Map((#e, #e)), b: 1 };\n",
        ),
        (
            "r7_wildcard_open_record_set",
            "main() -> { a: Set(#e) } | { b: int } = { a: Set(#e), b: 1 };\n",
        ),
        (
            "r7_three_branch_array_union",
            "main() -> [Set(#e)] | [Map(#e, #e)] | [int] = [Map((#e, #e))];\n",
        ),
        (
            "r7_three_branch_set_union",
            "main() -> Set(Set(#e)) | Set(Map(#e, #e)) | Set(int) = Set(Map((#e, #e)));\n",
        ),
    ] {
        let wrep = verify_differential(tag, prog, &OracleConfig::default())?;
        assert_eq!(wrep.max_check_executions, 1);
        assert!(wrep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
        assert_eq!(wrep.jit_pre_pe_canonical, wrep.jit_post_pe_canonical);
        assert_eq!(wrep.jit_post_pe_canonical, wrep.aot_canonical);
    }
    Ok(())
}

#[test]
fn r7_04_multi_unit_parenthesized_interp_shim_in_if_match_and_binop_4way_parity() -> TestRes {
    let tmp = TmpDir::new("r7_04_interp_parens")?;
    let dir = &tmp.0;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.join("helper.zed"),
        concat!(
            "in_if_head(s: Utf8String) -> int = if \"hi ${s}\" == \"hi zed\" { 10 } else { 0 };\n",
            "in_match_head(s: Utf8String) -> int = match \"hi ${s}\" {\n",
            "    \"hi zed\" -> 20,\n",
            "    _ -> 0,\n",
            "};\n",
            "in_match_arm_binop(flag: bool, s: Utf8String) -> Utf8String = match flag {\n",
            "    true -> \"a ${s}\" ++ \"!\",\n",
            "    false -> \"b ${s}\" ++ \"?\",\n",
            "};\n",
            "nested_interp(s: Utf8String) -> Utf8String = \"out[${\"in ${s}\"}]\";\n",
        ),
    )?;
    let main_p = dir.join("main.zed");
    fs::write(
        &main_p,
        concat!(
            "import helper.{in_if_head, in_match_head, in_match_arm_binop, nested_interp};\n",
            "Utf8String(x: int) -> Utf8String = if x == 1 { \"one\" } else { \"other\" };\n",
            "main() -> (int, int, Utf8String, Utf8String, Utf8String) = (\n",
            "    in_if_head(\"zed\"),\n",
            "    in_match_head(\"zed\"),\n",
            "    in_match_arm_binop(true, \"zed\"),\n",
            "    nested_interp(\"zed\"),\n",
            "    \"entry=${1}\",\n",
            ");\n",
        ),
    )?;

    let ws = compile_workspace_file(&main_p, PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "multi-unit parenthesized interp shim failed:\n{}",
        ws.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let expected = "tuple:(int:10,int:20,str:\"a zed!\",str:\"out[in zed]\",str:\"entry=one\")";
    let jit = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit.live_objects, 0);
    assert_eq!(jit.canonical, expected);

    let linked = ws
        .linked_source
        .as_deref()
        .ok_or("expected linked source")?;
    assert!(linked.contains("({ local Utf8String("));
    let rep = verify_differential(
        "r7_04_interp_parens_linked",
        linked,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    Ok(())
}

#[test]
fn r7_a05_multi_unit_punned_call_and_record_overloads_4way_parity() -> TestRes {
    let tmp = TmpDir::new("r7_a05_pun_parity")?;
    let dir = &tmp.0;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.join("lib.zed"),
        concat!(
            "m(x: int) -> int = x + 1;\n",
            "m(s: Utf8String) -> int = 100;\n",
            "apply_int(m: (int) -> int, v: int) -> int = m(v);\n",
            "wrap_rec() -> { m: (int) -> int } = { m: };\n",
            "run() -> int = {\n",
            "    local r = wrap_rec();\n",
            "    apply_int(m:, 41) + (r.m)(9)\n",
            "};\n",
        ),
    )?;
    let main_p = dir.join("main.zed");
    fs::write(&main_p, "import lib.{run};\nmain() -> int = run();\n")?;
    let ws = compile_workspace_file(&main_p, PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "punned overload workspace failed:\n{}",
        ws.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let linked = ws
        .linked_source
        .as_deref()
        .ok_or("expected linked source")?;
    let rep = verify_differential("r7_a05_pun_parity", linked, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, "int:52");
    assert_eq!(rep.jit_pre_pe_canonical, "int:52");
    assert_eq!(rep.jit_post_pe_canonical, "int:52");
    assert_eq!(rep.aot_canonical, "int:52");
    Ok(())
}
