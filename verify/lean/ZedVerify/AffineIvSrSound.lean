/-
  Affine IV Strength Reduction & 2D Row-Major Contiguous SLP Pack Soundness
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 14 (#137).
-/
namespace ZedVerify.AffineIvSrSound

def addrRowMajor (row cols col : Nat) : Nat :=
  row * cols + col

def rowBaseIter (cols : Nat) : Nat → Nat
  | 0     => 0
  | r + 1 => rowBaseIter cols r + cols

def addrStrengthReduced (row cols col : Nat) : Nat :=
  rowBaseIter cols row + col

def slpPack4 (base : Nat) : List Nat :=
  [base, base + 1, base + 2, base + 3]

def scalarLoad4Addrs (row cols col : Nat) : List Nat :=
  [addrRowMajor row cols col,
   addrRowMajor row cols (col + 1),
   addrRowMajor row cols (col + 2),
   addrRowMajor row cols (col + 3)]

def isContiguous4 (addrs : List Nat) : Bool :=
  match addrs with
  | [a0, a1, a2, a3] => a1 == a0 + 1 && a2 == a0 + 2 && a3 == a0 + 3
  | _                => false

def addrColMajor (row rows col : Nat) : Nat :=
  col * rows + row

/-- Theorem 1: Strength-reduced `rowBaseIter cols r` equals `r * cols` for all rows `r`. -/
theorem row_base_iter_exact (cols r : Nat) :
    rowBaseIter cols r = r * cols := by
  induction r with
  | zero => simp [rowBaseIter]
  | succ k ih =>
    simp only [rowBaseIter, ih, Nat.succ_mul]

/--
info: 'ZedVerify.AffineIvSrSound.row_base_iter_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AffineIvSrSound.row_base_iter_exact

/-- Theorem 2: Strength-reduced 2D address equals `row * cols + col` identically. -/
theorem addr_sr_equiv_row_major (row cols col : Nat) :
    addrStrengthReduced row cols col = addrRowMajor row cols col := by
  simp [addrStrengthReduced, addrRowMajor, row_base_iter_exact]

/--
info: 'ZedVerify.AffineIvSrSound.addr_sr_equiv_row_major' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AffineIvSrSound.addr_sr_equiv_row_major

/-- Theorem 3: Advancing `col` by `1` in row-major order increments address by exactly `1`. -/
theorem row_major_col_unit_stride (row cols col : Nat) :
    addrRowMajor row cols (col + 1) = addrRowMajor row cols col + 1 := by
  simp [addrRowMajor]
  omega

/--
info: 'ZedVerify.AffineIvSrSound.row_major_col_unit_stride' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineIvSrSound.row_major_col_unit_stride

/-- Theorem 4: Advancing `row` by `1` in row-major order increments address by exactly `cols`. -/
theorem row_major_row_stride_cols (row cols col : Nat) :
    addrRowMajor (row + 1) cols col = addrRowMajor row cols col + cols := by
  simp [addrRowMajor, Nat.succ_mul]
  omega

/--
info: 'ZedVerify.AffineIvSrSound.row_major_row_stride_cols' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineIvSrSound.row_major_row_stride_cols

/-- Theorem 5: 4-lane contiguous SLP pack equals 4 consecutive row-major scalar addresses. -/
theorem slp_pack4_equiv_scalar_loads (row cols col : Nat) :
    slpPack4 (addrStrengthReduced row cols col) = scalarLoad4Addrs row cols col := by
  simp [slpPack4, scalarLoad4Addrs, addr_sr_equiv_row_major, addrRowMajor]
  omega

/--
info: 'ZedVerify.AffineIvSrSound.slp_pack4_equiv_scalar_loads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineIvSrSound.slp_pack4_equiv_scalar_loads

/-- Theorem 6: Every 4-lane SLP pack satisfies the unit-stride contiguity predicate. -/
theorem slp_pack4_is_contiguous (base : Nat) :
    isContiguous4 (slpPack4 base) = true := by
  simp [slpPack4, isContiguous4]

/--
info: 'ZedVerify.AffineIvSrSound.slp_pack4_is_contiguous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineIvSrSound.slp_pack4_is_contiguous

/-- Theorem 7: When `row < rows` and `col + 4 <= cols`, all 4 SLP lanes stay in `rows * cols`. -/
theorem slp_pack4_in_bounds (row rows col cols : Nat)
    (hr : row < rows) (hc : col + 4 <= cols) :
    addrRowMajor row cols (col + 3) < rows * cols := by
  unfold addrRowMajor
  have h1 : (row + 1) * cols <= rows * cols := Nat.mul_le_mul_right cols hr
  have h2 : row * cols + cols = (row + 1) * cols := by rw [Nat.succ_mul]
  omega

/--
info: 'ZedVerify.AffineIvSrSound.slp_pack4_in_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineIvSrSound.slp_pack4_in_bounds

/-- Theorem 8: Row-major addressing is injective on valid `(row, col)` pairs (`col < cols`). -/
theorem row_major_injective (r1 r2 c1 c2 cols : Nat)
    (hc1 : c1 < cols) (hc2 : c2 < cols)
    (heq : addrRowMajor r1 cols c1 = addrRowMajor r2 cols c2) :
    r1 = r2 ∧ c1 = c2 := by
  unfold addrRowMajor at heq
  have hcol : c1 = c2 := by
    have hmod1 : (r1 * cols + c1) % cols = c1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1]
    have hmod2 : (r2 * cols + c2) % cols = c2 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2]
    rw [← hmod1, heq, hmod2]
  subst hcol
  have hmul : r1 * cols = r2 * cols := by omega
  have hpos : cols > 0 := by omega
  have hrow : r1 = r2 := Nat.eq_of_mul_eq_mul_right hpos hmul
  exact ⟨hrow, rfl⟩

/--
info: 'ZedVerify.AffineIvSrSound.row_major_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineIvSrSound.row_major_injective

/-- Theorem 9: `rowBaseIter` step recurrence adds `cols` without multiplication. -/
theorem row_base_step_add (cols r : Nat) :
    rowBaseIter cols (r + 1) = rowBaseIter cols r + cols := by
  rfl

/--
info: 'ZedVerify.AffineIvSrSound.row_base_step_add' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.AffineIvSrSound.row_base_step_add

/-- Theorem 10: Row `0` base offset is always `0` for any column width. -/
theorem row_base_zero (cols : Nat) :
    rowBaseIter cols 0 = 0 := by
  rfl

/--
info: 'ZedVerify.AffineIvSrSound.row_base_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.AffineIvSrSound.row_base_zero

/-- Theorem 11 (Negative Control 1): Column-major `rows = 4` fails 4-lane unit-stride contiguity. -/
theorem neg_col_major_not_contiguous :
    let addrs := [addrColMajor 0 4 0, addrColMajor 0 4 1, addrColMajor 0 4 2, addrColMajor 0 4 3]
    isContiguous4 addrs = false := by
  decide

/--
info: 'ZedVerify.AffineIvSrSound.neg_col_major_not_contiguous' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AffineIvSrSound.neg_col_major_not_contiguous

/-- Theorem 12 (Negative Control 2): Overrunning `col + 4 > cols` spills into the next row. -/
theorem neg_slp_col_overrun_crosses_row :
    addrRowMajor 0 4 4 = addrRowMajor 1 4 0 := by
  decide

/--
info: 'ZedVerify.AffineIvSrSound.neg_slp_col_overrun_crosses_row' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.AffineIvSrSound.neg_slp_col_overrun_crosses_row

end ZedVerify.AffineIvSrSound
