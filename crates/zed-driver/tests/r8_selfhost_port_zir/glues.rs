//! Shared Zed test glue strings for `r8_selfhost_port_zir_plans` and
//! `r8_selfhost_port_zir_runtime_ir`, split out so every integration test file stays under 1,000 LOC.

pub const PATCH_PRES_DEFS: &str = r#"
/// Renders a [PatchEvalVal].
pval_s(v: PatchEvalVal) -> Utf8String = match v { #intVal(x) -> "i" ++ int_dec_str(x), #atomVal(a) -> "a" ++ int_dec_str(a) };

/// Renders a [PatchEvalResult].
pres_s(r: PatchEvalResult) -> Utf8String = match r {
  #map(es) -> "M:" ++ loop i {
    initial .out = "";
    while i < es.len;
    e = es[i] else #outOfBounds -> EvalMapEntry(key: 0, val: #intVal(0));
    out' = out ++ int_dec_str(e.key) ++ "=" ++ pval_s(e.val) ++ ";";
  }.out,
  #rankArray(xs) -> "R:" ++ loop i {
    initial .out = "";
    while i < xs.len;
    out' = out ++ pval_s(xs[i] else #outOfBounds -> #intVal(0)) ++ ",";
  }.out,
  #seq(xs) -> "S:" ++ loop i {
    initial .out = "";
    while i < xs.len;
    e = xs[i] else #outOfBounds -> EvalSeqEntry(origin_key: 0, val: #intVal(0));
    out' = out ++ int_dec_str(e.origin_key) ++ ":" ++ pval_s(e.val) ++ ";";
  }.out,
  #functionOverlay(fo) -> {
    ks = [1, 50, 99];
    "F:" ++ loop i {
      initial .out = "";
      while i < ks.len;
      k = ks[i] else #outOfBounds -> 0;
      v = match eval_fn_overlay_eval_at(fo, k) {
        #err(_) -> "err",
        #ok(#none) -> "none",
        #ok(#some(pv)) -> pval_s(pv),
      };
      out' = out ++ int_dec_str(k) ++ "=" ++ v ++ ";";
    }.out
  },
  #outOfBounds(a) -> "OOB:" ++ int_dec_str(a),
  #missingOrigin(a) -> "MISS:" ++ int_dec_str(a),
};

/// Builds one of the 4 static patch inputs.
mk_pinp(kind: int) -> PatchEvalInput = match kind {
  0 -> #map([EvalMapEntry(key: 1, val: #intVal(10)), EvalMapEntry(key: 2, val: #intVal(20))]),
  1 -> #rankArray([#intVal(10), #intVal(20), #intVal(30)]),
  2 -> #seq([EvalSeqEntry(origin_key: 10, val: #intVal(1)), EvalSeqEntry(origin_key: 20, val: #intVal(2))]),
  _ -> #functionOverride(PatchEvalFnInput(base: [EvalMapEntry(key: 1, val: #intVal(5))], divergent_keys: [99])),
};
"#;

pub const PATCH_REF_IMPORTS: &str = r#"
import hash.error.{hash_byte_to_hex};
import intern.interner.{interner_new};
import num.error.{int_dec_str};
import zir.patch_codec.{decode_patch_plan, decode_splice_plan, encode_patch_plan, encode_splice_plan};
import zir.patch_eval.{PatchEvalFnInput, PatchEvalInput, PatchEvalResult, eval_patch_plan, eval_splice_plan};
import zir.patch_eval.fn_overlay.{eval_fn_overlay_eval_at};
import zir.patch_eval.val.{EvalMapEntry, EvalSeqEntry, PatchEvalVal, patch_eval_atoms_canonical};
"#;

pub const PATCH_REF_DEFS: &str = r#"
/// Lowercase hex of [bs].
bhex(bs: [int]) -> Utf8String = loop i {
  initial .out = "";
  while i < bs.len;
  out' = out ++ hash_byte_to_hex(bs[i] else #outOfBounds -> 0);
}.out;

/// Decodes a static patch/splice plan, checks codec round-trip and reference evaluation.
probe_patch_ref(wire: [int], is_splice: bool, kind: int) -> Utf8String = {
  atoms = patch_eval_atoms_canonical();
  inp = mk_pinp(kind);
  if is_splice {
    match decode_splice_plan(wire, interner_new()) {
      #err(_) -> "dec_err",
      #ok((it, sp)) -> {
        rt = bhex(encode_splice_plan(sp, it));
        ev = match eval_splice_plan(sp, inp, atoms) { #err(_) -> "ev_err", #ok(r) -> pres_s(r) };
        rt ++ "|" ++ ev
      },
    }
  } else {
    match decode_patch_plan(wire, interner_new()) {
      #err(_) -> "dec_err",
      #ok((it, pl)) -> {
        rt = bhex(encode_patch_plan(pl, it));
        ev = match eval_patch_plan(pl, inp, atoms) { #err(_) -> "ev_err", #ok(r) -> pres_s(r) };
        rt ++ "|" ++ ev
      },
    }
  }
};
"#;

pub const PATCH_LOWER_IMPORTS: &str = r#"
import intern.interner.{interner_new};
import num.error.{int_dec_str};
import span.types.{span_synthetic};
import zir.ir.{zir_module_new};
import zir.patch.{PatchDomainPrune, patch_edit_insert, patch_edit_set, patch_edit_update};
import zir.patch_dynamic.{dynamic_patch_spec_new};
import zir.patch_hash.{patch_plan_new, patch_plan_with_dynamic_delta};
import zir.patch_lower.{lower_patch_plan_to_zir};
"#;

pub const PATCH_LOWER_DEFS: &str = r#"
/// Builds case `kind` (`0=map`, `1=fn_ov`, `2=dyn`) directly and lowers it to RVSDG.
probe_patch_lower(kind: int) -> Utf8String = {
  it = interner_new();
  sp = span_synthetic();
  dp = PatchDomainPrune(may_emit_exists: true, may_emit_missing: true, may_emit_oob: false);
  pl = if kind == 0 {
    patch_plan_new(
      #patch,
      #map,
      #int,
      #int,
      #none,
      dp,
      [
        patch_edit_insert(0, 1, 0, 99, #dynamic),
        patch_edit_update(1, 2, 0, #addConst(5), #dynamic),
        patch_edit_set(2, 3, 0, 30, #dynamic),
      ],
      #none,
      sp,
      it,
    )
  } else if kind == 1 {
    patch_plan_new(
      #patch,
      #functionOverride,
      #int,
      #int,
      #none,
      dp,
      [
        patch_edit_update(0, 1, 0, #addConst(4), #dynamic),
        patch_edit_set(1, 99, 0, 77, #dynamic),
      ],
      #none,
      sp,
      it,
    )
  } else {
    base = patch_plan_new(#patch, #map, #int, #int, #none, dp, [], #none, sp, it);
    spec = dynamic_patch_spec_new(0) with { max_dynamic_edits = #some(2), may_contain_insert = true };
    patch_plan_with_dynamic_delta(base, spec, it)
  };
  match lower_patch_plan_to_zir(zir_module_new(), pl, it) {
    #err(_) -> "lo_err",
    #ok((m, _, b)) -> b.digest.to_hex ++ "|" ++ int_dec_str(m.funcs.len) ++ "|" ++ int_dec_str(m.nodes.len),
  }
};
"#;

pub const SPLICE_LOWER_IMPORTS: &str = r#"
import intern.interner.{interner_new};
import num.error.{int_dec_str};
import span.types.{span_synthetic};
import zir.ir.{zir_module_new};
import zir.patch.{
  PatchDomainPrune,
  patch_edit_delete,
  patch_edit_insert,
  patch_edit_seq_insert,
  patch_edit_set,
  patch_edit_update,
};
import zir.patch_hash.{splice_plan_new};
import zir.patch_lower.{lower_splice_plan_to_zir};
"#;

pub const SPLICE_LOWER_DEFS: &str = r#"
/// Builds splice case `kind` (`0=rank_splice`, `1=seq_splice`) directly and lowers it to RVSDG.
probe_splice_lower(kind: int) -> Utf8String = {
  it = interner_new();
  sp = span_synthetic();
  spl = if kind == 0 {
    dp = PatchDomainPrune(may_emit_exists: false, may_emit_missing: false, may_emit_oob: true);
    splice_plan_new(
      #rankArray,
      #int,
      #int,
      #none,
      dp,
      [
        patch_edit_set(0, 0, 0, 11, #dynamic),
        patch_edit_insert(1, 1, 1, 15, #dynamic),
        patch_edit_delete(2, 2, 2, #dynamic),
      ],
      #none,
      sp,
      it,
    )
  } else {
    dp = PatchDomainPrune(may_emit_exists: false, may_emit_missing: true, may_emit_oob: false);
    splice_plan_new(
      #seq,
      #int,
      #int,
      #none,
      dp,
      [
        patch_edit_seq_insert(0, 10, 0, 9, 15, #dynamic),
        patch_edit_update(1, 20, 0, #addConst(3), #dynamic),
      ],
      #none,
      sp,
      it,
    )
  };
  match lower_splice_plan_to_zir(zir_module_new(), spl, it) {
    #err(_) -> "lo_err",
    #ok((m, _, b)) -> b.digest.to_hex ++ "|" ++ int_dec_str(m.funcs.len) ++ "|" ++ int_dec_str(m.nodes.len),
  }
};
"#;

pub const PATCH_DYN_REF_IMPORTS: &str = r#"
import intern.interner.{interner_new};
import num.error.{int_dec_str};
import zir.patch_codec.{decode_patch_plan};
import zir.patch_dynamic.{DynamicDeltaEntry};
import zir.patch_dynamic_eval.{eval_dynamic_patch_plan};
import zir.patch_eval.{PatchEvalFnInput, PatchEvalInput, PatchEvalResult};
import zir.patch_eval.fn_overlay.{eval_fn_overlay_eval_at};
import zir.patch_eval.val.{EvalMapEntry, EvalSeqEntry, PatchEvalVal, patch_eval_atoms_canonical};
import zir.patch_validate.{validate_patch_plan};
"#;

pub const PATCH_DYN_REF_DEFS: &str = r#"
/// Decodes a dynamic patch plan and checks Wave-2A validation and reference evaluation.
probe_dyn_ref(wire: [int], n_edits: int) -> Utf8String = match decode_patch_plan(wire, interner_new()) {
  #err(_) -> "dec_err",
  #ok((_, pl)) -> match validate_patch_plan(pl) {
    #err(_) -> "val_err",
    #ok(_) -> {
      atoms = patch_eval_atoms_canonical();
      d0: [DynamicDeltaEntry] = [
        DynamicDeltaEntry(key: 1, kind: #insert, value: 99),
        DynamicDeltaEntry(key: 0, kind: #set, value: 42),
        DynamicDeltaEntry(key: 10, kind: #set, value: 7),
      ];
      delta = loop i {
        initial .acc: [DynamicDeltaEntry] = [];
        while i < n_edits;
        acc' = acc.push(d0[i] else #outOfBounds -> DynamicDeltaEntry(key: 0, kind: #set, value: 0));
      }.acc;
      inp: PatchEvalInput = #map([EvalMapEntry(key: 1, val: #intVal(5))]);
      upd = (old: int, pay: int) -> #intVal(old + pay);
      match eval_dynamic_patch_plan(pl, inp, delta, upd, atoms) { #err(_) -> "ev_err", #ok(r) -> pres_s(r) }
    },
  },
};
"#;

pub const PATCH_INTERP_IMPORTS: &str = r#"
import hash.digest.{digest_zero};
import intern.interner.{interner_intern, interner_new};
import num.error.{int_dec_str};
import zir.codec_bin_dec.{decode_binary_impl};
import zir.patch_codec.{decode_patch_plan, decode_splice_plan};
import zir.patch_dynamic.{DynamicDeltaEntry};
import zir.patch_eval.{PatchEvalFnInput, PatchEvalInput, PatchEvalResult};
import zir.patch_eval.fn_overlay.{eval_fn_overlay_eval_at};
import zir.patch_eval.val.{EvalMapEntry, EvalSeqEntry, PatchEvalVal, patch_eval_atoms_canonical};
import zir.patch_interp.{eval_lowered_dynamic_patch_zir, eval_lowered_patch_zir};
import zir.patch_lower.types.{PatchLoweredIr};
import zir.rc_model.{module_rc_plan_empty};
"#;

pub const PATCH_INTERP_DEFS: &str = r#"
/// Runs `eval_lowered_patch_zir` or `eval_lowered_dynamic_patch_zir` on a decoded lowered module.
probe_patch_interp(p_wire: [int], m_wire: [int], is_splice: bool, dfn: int, kind: int, n_dyn: int) -> Utf8String =
  match decode_binary_impl(m_wire, interner_new()) {
    #err(_) -> "m_err",
    (it0, m) -> {
      (it1, ex) = interner_intern(it0, "exists");
      (it2, ms) = interner_intern(it1, "missing");
      (_, ob) = interner_intern(it2, "outOfBounds");
      pl_res = if is_splice {
        match decode_splice_plan(p_wire, interner_new()) { #err(_) -> #none, #ok((_, sp)) -> #some(sp.inner) }
      } else {
        match decode_patch_plan(p_wire, interner_new()) { #err(_) -> #none, #ok((_, pl)) -> #some(pl) }
      };
      match pl_res {
        #none -> "p_err",
        #some(pl) -> {
          b = PatchLoweredIr(
            plan: pl,
            driver_fn: dfn,
            exists_atom: ex,
            missing_atom: ms,
            oob_atom: ob,
            custom_atoms: [],
            rc_plan: module_rc_plan_empty(),
            digest: digest_zero(),
          );
          atoms = patch_eval_atoms_canonical();
          if n_dyn > 0 {
            d0: [DynamicDeltaEntry] = [
              DynamicDeltaEntry(key: 1, kind: #insert, value: 99),
              DynamicDeltaEntry(key: 0, kind: #set, value: 42),
              DynamicDeltaEntry(key: 10, kind: #set, value: 7),
            ];
            delta = loop i {
              initial .acc: [DynamicDeltaEntry] = [];
              while i < n_dyn;
              acc' = acc.push(d0[i] else #outOfBounds -> DynamicDeltaEntry(key: 0, kind: #set, value: 0));
            }.acc;
            inp: PatchEvalInput = #map([EvalMapEntry(key: 1, val: #intVal(5))]);
            match eval_lowered_dynamic_patch_zir(m, b, inp, delta, atoms) { #err(_) -> "vm_err", #ok(r) -> pres_s(r) }
          } else {
            match eval_lowered_patch_zir(m, b, mk_pinp(kind), atoms) { #err(_) -> "vm_err", #ok(r) -> pres_s(r) }
          }
        },
      }
    },
  };
"#;

pub const FRAMES_REF_IMPORTS: &str = r#"
import hash.error.{hash_byte_to_hex};
import intern.interner.{interner_new};
import num.error.{int_dec_str};
import zir.frames_codec.{decode_frame_window_plan, encode_frame_window_plan};
import zir.frames_eval.{FrameEvalInput, FrameEvalResult, FrameEvalVal, eval_frame_plan_ref};
import zir.frames_plan.{frame_window_plan_verify_digest};
"#;

pub const FRAMES_FMT_DEFS: &str = r#"
fval_s(v: FrameEvalVal) -> Utf8String = match v {
  #int(x) -> "i" ++ int_dec_str(x),
  #slice(xs) -> "s" ++ int_dec_str(xs.len),
  #outOfBounds -> "oob",
};

fres_s(r: FrameEvalResult) -> Utf8String = {
  ls = loop i {
    initial .out = "";
    while i < r.latest.len;
    out' = out ++ int_dec_str(r.latest[i] else #outOfBounds -> 0) ++ ",";
  }.out;
  ac = loop i {
    initial .out = "";
    while i < r.access_results.len;
    out' = out ++ fval_s(r.access_results[i] else #outOfBounds -> #outOfBounds) ++ ",";
  }.out;
  int_dec_str(r.total_committed) ++ ":" ++ int_dec_str(r.frames_len) ++ ":" ++ ls ++ ":" ++ ac
};
"#;

pub const FRAMES_REF_DEFS: &str = r#"
bhex(bs: [int]) -> Utf8String = loop i {
  initial .out = "";
  while i < bs.len;
  out' = out ++ hash_byte_to_hex(bs[i] else #outOfBounds -> 0);
}.out;

/// Decodes a `FrameWindowPlan` and compares codec, digest verification, and ref evaluation.
probe_frames_ref(wire: [int]) -> Utf8String = match decode_frame_window_plan(wire, interner_new()) {
  #err(_) -> "dec_err",
  (it, plan) -> {
    rt = bhex(encode_frame_window_plan(plan, it));
    v_ok = if frame_window_plan_verify_digest(plan, it) then "1" else "0";
    inp = FrameEvalInput(n_steps: 4, init_seed: 1, break_at: #none, sentinels: [[], [100]], slice_k: 2);
    ev = match eval_frame_plan_ref(plan, inp) { #err(_) -> "ev_err", r -> fres_s(r) };
    rt ++ "|" ++ v_ok ++ "|" ++ ev
  },
};
"#;

pub const FRAMES_LOWER_IMPORTS: &str = r#"
import intern.interner.{interner_new};
import num.error.{int_dec_str};
import zir.frames_codec.{decode_frame_window_plan};
import zir.frames_lower.{frame_lowered_verify_digest, lower_frame_window_to_zir};
"#;

pub const FRAMES_LOWER_DEFS: &str = r#"
/// Decodes a `FrameWindowPlan`, lowers it to ZIR, and verifies digest and module sizes.
probe_frames_lower(wire: [int]) -> Utf8String = match decode_frame_window_plan(wire, interner_new()) {
  #err(_) -> "dec_err",
  (it, plan) -> match lower_frame_window_to_zir(plan, it) {
    #err(_) -> "lo_err",
    (m, it2, bundle) -> {
      d_ok = if frame_lowered_verify_digest(bundle, m, it2) then "1" else "0";
      d_ok ++ "|" ++ bundle.digest.to_hex ++ "|" ++ int_dec_str(m.funcs.len) ++ "|" ++ int_dec_str(m.nodes.len)
    },
  },
};
"#;

pub const FRAMES_INTERP_IMPORTS: &str = r#"
import hash.digest.{digest_zero};
import intern.interner.{interner_intern, interner_new};
import num.error.{int_dec_str};
import zir.codec_bin_dec.{decode_binary_impl};
import zir.frames_codec.{decode_frame_window_plan};
import zir.frames_eval.{FrameEvalInput, FrameEvalResult, FrameEvalVal};
import zir.frames_eval_lowered.{eval_lowered_frame_zir};
import zir.frames_lower.{FrameLoweredIr};
import zir.rc_model.{module_rc_plan_empty};
"#;

pub const FRAMES_INTERP_DEFS: &str = r#"
/// Decodes a Rust-lowered frame module and executes `eval_lowered_frame_zir`.
probe_frames_interp(p_wire: [int], m_wire: [int], sfn: int, afns: [int], snap: int) -> Utf8String =
  match decode_binary_impl(m_wire, interner_new()) {
    #err(_) -> "m_err",
    (it_m, m) -> match decode_frame_window_plan(p_wire, interner_new()) {
      #err(_) -> "p_err",
      (_, plan) -> {
        (_, oob) = interner_intern(it_m, "outOfBounds");
        bundle = FrameLoweredIr(
          plan:,
          step_fn: sfn,
          access_fns: afns,
          snapshot_fn: snap,
          oob_atom: oob,
          rc_plan: module_rc_plan_empty(),
          module_digest: digest_zero(),
          digest: digest_zero(),
        );
        inp = FrameEvalInput(n_steps: 4, init_seed: 1, break_at: #none, sentinels: [[], [100]], slice_k: 2);
        match eval_lowered_frame_zir(m, bundle, plan, inp) { #err(_) -> "vm_err", r -> fres_s(r) }
      },
    },
  };
"#;

pub const REUSE_LOOP_PLAN_IMPORTS: &str = r#"
import intern.interner.{interner_intern, interner_new};
import span.types.{span_synthetic};
import zir.builder.{
  builder_begin_function,
  builder_create_region,
  builder_finish,
  builder_new,
  builder_set_entry,
  builder_set_region_results,
  param_spec_new,
};
import zir.builder_emit.{builder_emit_const, builder_emit_prim, builder_emit_theta};
import zir.facts.{edge_fact_typed};
import zir.reuse_loop_plan.{plan_reuse_loop};
import zir.reuse_loop_verify.{verify_reuse_loop_plan};
"#;

pub const REUSE_LOOP_PLAN_DEFS: &str = r#"
/// Builds the 12-node `tloop` module via `zir.builder`, runs `plan_reuse_loop` and `verify_reuse_loop_plan`.
probe_reuse_loop_plan() -> Utf8String = {
  (it, nm) = interner_intern(interner_new(), "tloop");
  sp = span_synthetic();
  fi = edge_fact_typed(#int);
  fb = edge_fact_typed(#bool);
  ft = edge_fact_typed(#tuple([#int, #int]));
  match builder_begin_function(builder_new(), nm, [param_spec_new(fi)], true, sp) {
    #err(_) -> "bf",
    (b0, fid, rid, ps) -> {
      b1 = builder_set_entry(b0, fid);
      p0 = ps[0] else #outOfBounds -> 0;
      match builder_emit_const(b1, rid, #int(0), fi, sp) {
        #err(_) -> "c0",
        (b2, _, c0) -> match builder_emit_const(b2, rid, #int(1), fi, sp) {
          #err(_) -> "c1",
          (b3, _, c1) -> match builder_emit_prim(b3, rid, #tupleMake, [c0, c1], ft, sp) {
            #err(_) -> "tm0",
            (b4, _, init_t) -> match builder_create_region(b4, #thetaBody, [param_spec_new(ft), param_spec_new(fi)]) {
              #err(_) -> "cr",
              (b5, tb, tp) -> {
                tp0 = tp[0] else #outOfBounds -> 0;
                tp1 = tp[1] else #outOfBounds -> 0;
                match builder_emit_prim(b5, tb, #tupleGet(0), [tp0], fi, sp) {
                  #err(_) -> "g0",
                  (b6, _, a) -> match builder_emit_prim(b6, tb, #tupleGet(1), [tp0], fi, sp) {
                    #err(_) -> "g1",
                    (b7, _, d) -> match builder_emit_const(b7, tb, #int(1), fi, sp) {
                      #err(_) -> "o1",
                      (b8, _, one) -> match builder_emit_prim(b8, tb, #add, [a, one], fi, sp) {
                        #err(_) -> "ad",
                        (b9, _, a2) -> match builder_emit_prim(b9, tb, #tupleMake, [a2, d], ft, sp) {
                          #err(_) -> "tm1",
                          (b10, _, nt) -> match builder_emit_prim(b10, tb, #sub, [tp1, one], fi, sp) {
                            #err(_) -> "sb",
                            (b11, _, rem) -> match builder_emit_const(b11, tb, #int(0), fi, sp) {
                              #err(_) -> "z0",
                              (b12, _, z) -> match builder_emit_prim(b12, tb, #gt, [rem, z], fb, sp) {
                                #err(_) -> "gt",
                                (b13, _, cont) -> match builder_set_region_results(b13, tb, [cont, nt, rem]) {
                                  #err(_) -> "srt",
                                  b14 -> match builder_emit_theta(b14, rid, tb, [init_t, p0], [ft, fi], sp) {
                                    #err(_) -> "th",
                                    (b15, _, outs) -> {
                                      o0 = outs[0] else #outOfBounds -> 0;
                                      match builder_set_region_results(b15, rid, [o0]) {
                                        #err(_) -> "sr",
                                        b16 -> {
                                          m = builder_finish(b16);
                                          match plan_reuse_loop(m, it) {
                                            #err(_) -> "plan_err",
                                            (plan, rc_plan) -> {
                                              v = match verify_reuse_loop_plan(m, rc_plan, plan, it) {
                                                #ok -> "ok",
                                                #err(_) -> "verr",
                                              };
                                              v ++ "|" ++ plan.digest.to_hex
                                            },
                                          }
                                        },
                                      }
                                    },
                                  },
                                },
                              },
                            },
                          },
                        },
                      },
                    },
                  },
                }
              },
            },
          },
        },
      }
    },
  }
};
"#;

pub const REUSE_LOOP_CODEC_IMPORTS: &str = r#"
import hash.error.{hash_byte_to_hex};
import zir.reuse_loop_codec.{encode_reuse_loop_plan};
import zir.reuse_loop_codec_decode.{decode_reuse_loop_plan};
"#;

pub const REUSE_LOOP_CODEC_DEFS: &str = r#"
bhex(bs: [int]) -> Utf8String = loop i {
  initial .out = "";
  while i < bs.len;
  out' = out ++ hash_byte_to_hex(bs[i] else #outOfBounds -> 0);
}.out;

/// Decodes a `ReuseLoopPlan` wire image, checks its digest, and re-encodes it canonically.
probe_reuse_loop_codec(wire: [int]) -> Utf8String = match decode_reuse_loop_plan(wire) {
  #err(_) -> "derr",
  plan -> plan.digest.to_hex ++ "|" ++ bhex(encode_reuse_loop_plan(plan)),
};
"#;
