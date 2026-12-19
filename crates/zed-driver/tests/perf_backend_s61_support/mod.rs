//! Zed test and benchmark driver sources for the DOCS/TODO §6.1 pure-Zed backend suite.

#![forbid(unsafe_code)]

pub const ABI_PARITY_DRIVER: &str = r#"
import consts.{NO_REG};
import reg_model.{OP_CLASS, arch_reg_model_from_abi};
import regalloc.{RaProgram, verify_ra_result, wimmer_franz_alloc_weighted_remat};
import regalloc_coalesce.{RaMoveHints};
import regalloc_opt.{verify_ra_opt_result, wimmer_franz_alloc_opt};
import regalloc_split.{REMAT_KIND, RaSpillPolicy};
import spec.{TARGET_ID, abi_spec_for_target};
import util.{fill_i, gi};

main() -> int {
  ok = match abi_spec_for_target(TARGET_ID[#x86_64Linux]) {
    #invalidTarget -> false,
    abi -> {
      model = arch_reg_model_from_abi(abi);
      n = 20;
      prog = RaProgram(
        num_vregs: n,
        start_pos: fill_i(n, 0),
        end_pos: fill_i(n, 40),
        is_vec: fill_i(n, 0),
        fixed_reg: fill_i(n, NO_REG),
        op_class: fill_i(n, OP_CLASS[#alu]),
        src0_vreg: fill_i(n, NO_REG),
        src1_vreg: fill_i(n, NO_REG),
        call_positions: [20],
        clobber_pos: [],
        clobber_mask: [],
        out_arg_bytes: 0,
      );
      ld = loop i {
        initial .out: [int] = [];
        while i < n;
        out' = out.push(if i >= 16 then 3 else 0);
      }.out;
      rm = loop i {
        initial .out: [int] = [];
        while i < n;
        rk = if i == 0 then REMAT_KIND[#const]
          else if i == 1 then REMAT_KIND[#addr]
          else 0;
        out' = out.push(rk);
      }.out;
      w_ok = match wimmer_franz_alloc_weighted_remat(model, prog, ld, rm) {
        #reservedRegViolation -> false,
        res -> verify_ra_result(model, prog, res)
          && gi(res.vreg_phys, 16, NO_REG) >= 0
          && gi(res.vreg_phys, 17, NO_REG) >= 0
          && gi(res.vreg_phys, 18, NO_REG) >= 0
          && gi(res.vreg_phys, 19, NO_REG) >= 0,
      };
      pol = RaSpillPolicy(
        loop_depth: ld,
        is_remat: rm,
        enable_call_split: true,
      );
      hints = RaMoveHints(
        copy_dst: [],
        copy_src: [],
        pref_reg: fill_i(n, NO_REG),
      );
      opt_ok = match wimmer_franz_alloc_opt(model, prog, hints, pol) {
        #reservedRegViolation -> false,
        opt -> verify_ra_opt_result(model, pol, opt)
          && opt.remat_count >= 2
          && opt.split_count > 0
          && gi(opt.res.vreg_phys, 19, NO_REG) >= 0,
      };
      w_ok && opt_ok
    },
  };
  if ok then 1 else 0
}
"#;

pub const X64_PARITY_DRIVER: &str = r#"
import branch_relax.{
  test_x64_branch_relax_cascading_chain,
  test_x64_branch_relax_exact_boundaries,
  test_x64_branch_relax_hot_loop_savings,
  test_x64_branch_relax_missing_label_fail_closed,
};
import decode.{decode_stream};
import mach_relax.{mach_relax_fixups};

main() -> int {
  br_ok = test_x64_branch_relax_exact_boundaries()
    && test_x64_branch_relax_cascading_chain()
    && test_x64_branch_relax_hot_loop_savings()
    && test_x64_branch_relax_missing_label_fail_closed();
  // Block 0 @0: jne rel32 (6B -> 2B) to blk 1 @11; jmp rel32 (5B -> 2B) to blk 1 @11; blk 1 @11: ret (1B)
  raw = [15, 133, 0, 0, 0, 0, 233, 0, 0, 0, 0, 195];
  mr_ok = match mach_relax_fixups(raw, [0, 11], [2, 7], [1, 1], []) {
    #invalidIr -> false,
    out -> match decode_stream(out.code) {
      #decodeError -> false,
      _ -> out.short_count == 2
        && out.long_count == 0
        && out.bytes_saved == 7
        && out.code.len == 5,
    },
  };
  if br_ok && mr_ok then 1 else 0
}
"#;

pub const X64_LOWER_DRIVER: &str = r#"
import decode.{decode_stream};
import ir.{IrFunc};
import ir_validate.{ir_build_block_map};
import lower.{lower_plan, lower_plan_unopt};
import mop_verify.{verify_machine_code};
import regalloc.{regalloc_fn};
import suite_ir.{ir_collatz, ir_fact};

local check_fn_shrinks(fn: IrFunc) -> bool {
  match ir_build_block_map(fn) {
    #invalidIr -> false,
    vblk -> {
      ra = regalloc_fn(fn, vblk, 5, 8, 14);
      match lower_plan_unopt(fn, vblk, ra) {
        #invalidIr -> false,
        unopt -> match lower_plan(fn, vblk, ra) {
          #invalidIr -> false,
          opt -> match decode_stream(opt.code) {
            #decodeError -> false,
            _ -> match verify_machine_code(
              opt.code,
              opt.reloc_offs,
              opt.host_features,
              opt.cryptosafe,
              0,
              0,
            ) {
              #decodeError -> false,
              #isaViolation -> false,
              #meetsViolation -> false,
              #ctViolation -> false,
              _ -> opt.code.len < unopt.code.len,
            },
          },
        },
      }
    },
  }
}

main() -> int = if check_fn_shrinks(ir_fact()) && check_fn_shrinks(ir_collatz()) then 1 else 0;
"#;

pub const LINK_PARITY_DRIVER: &str = r#"
import icf.{ui_merge_functions};
import unit_image.{UI_SEC, ui_add_atom, ui_set_entry, unit_image_new};

main() -> int {
  b0 = [184, 42, 0, 0, 0, 195];
  b1 = [184, 7, 0, 0, 0, 195];
  i0 = ui_add_atom(unit_image_new(#x86_64), "_start", UI_SEC[#text], b0, 16, 0);
  i1 = ui_add_atom(i0, "f1", UI_SEC[#text], b1, 16, 0);
  i2 = ui_add_atom(i1, "f2", UI_SEC[#text], b1, 16, 0);
  i3 = ui_add_atom(i2, "f3", UI_SEC[#text], b1, 16, 0);
  img = ui_set_entry(i3, 0);
  r_all = ui_merge_functions(img, []);
  r_keep = ui_merge_functions(img, [2]);
  ok = r_all.folded_count == 2
    && r_all.bytes_saved == 12
    && r_keep.folded_count == 1
    && r_keep.bytes_saved == 6;
  if ok then 1 else 0
}
"#;

pub const ABI_PMU_DRIVER: &str = r#"
import consts.{NO_REG};
import reg_model.{OP_CLASS, arch_reg_model_from_abi};
import regalloc.{RaProgram};
import regalloc_coalesce.{RaMoveHints};
import regalloc_opt.{wimmer_franz_alloc_opt};
import regalloc_split.{REMAT_KIND, RaSpillPolicy};
import spec.{TARGET_ID, abi_spec_for_target};
import util.{fill_i};

bench_regalloc_opt(n: int) -> int =
  match abi_spec_for_target(TARGET_ID[#x86_64Linux]) {
    #invalidTarget -> -1,
    abi -> {
      model = arch_reg_model_from_abi(abi);
      built = loop i {
        initial .sp: [int] = [];
        initial .ep: [int] = [];
        initial .ld: [int] = [];
        initial .rm: [int] = [];
        initial .cd: [int] = [];
        initial .cs: [int] = [];
        while i < n;
        base = i * 4;
        sp' = sp.push(base);
        ep' = ep.push(base + 14);
        ld' = ld.push(bitAnd(i, 3));
        rk = if bitAnd(i, 7) == 0 then REMAT_KIND[#const]
          else if bitAnd(i, 7) == 4 then REMAT_KIND[#addr]
          else 0;
        rm' = rm.push(rk);
        cd' = if i > 0 && bitAnd(i, 3) == 1 then cd.push(i) else cd;
        cs' = if i > 0 && bitAnd(i, 3) == 1 then cs.push(i - 1) else cs;
      };
      calls = loop k {
        initial .out: [int] = [];
        while k * 32 + 7 < n * 4;
        out' = out.push(k * 32 + 7);
      }.out;
      prog = RaProgram(
        num_vregs: n,
        start_pos: built.sp,
        end_pos: built.ep,
        is_vec: fill_i(n, 0),
        fixed_reg: fill_i(n, NO_REG),
        op_class: fill_i(n, OP_CLASS[#alu]),
        src0_vreg: fill_i(n, NO_REG),
        src1_vreg: fill_i(n, NO_REG),
        call_positions: calls,
        clobber_pos: [],
        clobber_mask: [],
        out_arg_bytes: 0,
      );
      hints = RaMoveHints(
        copy_dst: built.cd,
        copy_src: built.cs,
        pref_reg: fill_i(n, NO_REG),
      );
      pol = RaSpillPolicy(
        loop_depth: built.ld,
        is_remat: built.rm,
        enable_call_split: true,
      );
      match wimmer_franz_alloc_opt(model, prog, hints, pol) {
        #reservedRegViolation -> -2,
        opt -> opt.res.sorted_order.len + opt.remat_count + opt.split_count,
      }
    },
  };

main() -> int = bench_regalloc_opt(32);
"#;

pub const X64_PMU_DRIVER: &str = r#"
import branch_relax.{
  x64_bbuf_jcc,
  x64_bbuf_jmp,
  x64_bbuf_label,
  x64_bbuf_new,
  x64_bbuf_push_bytes,
  x64_relax_and_emit,
};
import inst.{CC};

bench_mach_relax(n: int) -> int {
  bb = loop i {
    initial .b = x64_bbuf_new(n + 1);
    while i < n;
    b1 = x64_bbuf_label(b, i);
    b2 = x64_bbuf_push_bytes(b1, [72, 131, 192, 1]);
    b' = if bitAnd(i, 1) == 0
      then x64_bbuf_jcc(b2, CC[#ne], i + 1)
      else x64_bbuf_jmp(b2, i + 1);
  }.b;
  bb_end = x64_bbuf_label(bb, n);
  match x64_relax_and_emit(bb_end) {
    #invalidBranch -> -1,
    res -> res.bytes.len + res.bytes_saved,
  }
}

main() -> int = bench_mach_relax(32);
"#;

pub const LINK_PMU_DRIVER: &str = r#"
import icf.{ui_merge_functions};
import unit_image.{UI_SEC, ui_add_atom, ui_set_entry, unit_image_new};

bench_icf_merge(n: int) -> int {
  img0 = loop i {
    initial .im = unit_image_new(#x86_64);
    while i < n;
    tag = bitAnd(i, 7);
    im' = ui_add_atom(im, "f", UI_SEC[#text], [184, tag, 0, 0, 0, 195], 16, 0);
  }.im;
  res = ui_merge_functions(ui_set_entry(img0, 0), []);
  res.folded_count + res.bytes_saved
}

main() -> int = bench_icf_merge(32);
"#;
