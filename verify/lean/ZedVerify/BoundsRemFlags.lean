namespace ZedVerify.BoundsRemFlags

/-!
## §6.2 & §10.5 Bounds Guard, Power-of-2 Remainder Fast-Path & `RFLAGS`/`NZCV` Condition-Flag Semantics
1. Single-compare signed bounds guard (`0 ≤s ea ∧ ea ≤s len - 8`) and unsigned guard (`ea ≤u len - 8`)
   over `BitVec 64`, proving exact equivalence to `[ea, ea + 8) ⊆ [0, len)` with zero wrap-around.
2. Runtime power-of-2 unsigned remainder fast-path: `d ≠ 0 ∧ (d &&& (d - 1)) = 0 → a % d = a &&& (d - 1)`.
3. Exact 64-bit `RFLAGS`/`NZCV` flag semantics (`cmpFlags`, `cmnFlags`), all 10 comparison condition
   codes (`EQ`, `NE`, `LT`, `LE`, `GT`, `GE`, `LO`, `LS`, `HI`, `HS`), `CMOV`/`CSEL` if-conversion
   equivalence, AArch64 `cmp; ccmp` disjunction/conjunction chains, and the 4-instruction signed
   `div_s` overflow guard (`cbz; cmn #1; ccmp #1, #0, eq; b.vs`).
-/

/-! ### 1. Single-Compare Signed & Unsigned Bounds Guard Equivalence (`ea ≤s len - 8`) -/

theorem bv64_toInt_eq_toNat_of_lt (x : BitVec 64) (h : x.toNat < 2 ^ 63) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
/-- info: 'ZedVerify.BoundsRemFlags.bv64_toInt_eq_toNat_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.bv64_toInt_eq_toNat_of_lt

theorem bv64_nonneg_iff (x : BitVec 64) :
    (BitVec.sle 0#64 x = true) ↔ x.toNat < 2 ^ 63 := by
  rw [BitVec.sle_eq_decide]
  have hz : (0#64).toInt = 0 := by decide
  rw [hz, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
  have hx := x.isLt
  split <;> omega
/-- info: 'ZedVerify.BoundsRemFlags.bv64_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.bv64_nonneg_iff

theorem signed_bounds_guard_8_equiv (ea len : BitVec 64)
    (hlen_lo : 8 ≤ len.toInt) (hlen_hi : len.toInt < (2 ^ 63 : Nat)) :
    (BitVec.sle 0#64 ea = true ∧ BitVec.sle ea (len - 8#64) = true) ↔
      (0 ≤ ea.toInt ∧ ea.toInt + 8 ≤ len.toInt) := by
  have hlen_nat_lt : len.toNat < 2 ^ 63 := by
    rw [BitVec.toInt_eq_toNat_cond] at hlen_lo
    have hl := len.isLt; split at hlen_lo <;> omega
  have hlen_int : len.toInt = (len.toNat : Int) := bv64_toInt_eq_toNat_of_lt len hlen_nat_lt
  have hlen_ge8 : 8 ≤ len.toNat := by omega
  have hsub_nat : (len - 8#64).toNat = len.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le]
    · simp
    · change (8#64).toNat ≤ len.toNat; simp [hlen_ge8]
  have hsub_int : (len - 8#64).toInt = len.toInt - 8 := by
    have hlt : (len - 8#64).toNat < 2 ^ 63 := by omega
    rw [bv64_toInt_eq_toNat_of_lt (len - 8#64) hlt, hsub_nat, hlen_int]; omega
  rw [BitVec.sle_eq_decide, BitVec.sle_eq_decide]
  have hz : (0#64).toInt = 0 := by decide
  simp only [hz, hsub_int, decide_eq_true_eq]; omega
/-- info: 'ZedVerify.BoundsRemFlags.signed_bounds_guard_8_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.signed_bounds_guard_8_equiv

theorem signed_bounds_guard_8_no_wrap (ea len : BitVec 64)
    (hlen_lo : 8 ≤ len.toInt) (hlen_hi : len.toInt < (2 ^ 63 : Nat))
    (hguard : BitVec.sle 0#64 ea = true ∧ BitVec.sle ea (len - 8#64) = true) :
    (ea + 8#64).toNat = ea.toNat + 8 ∧ (ea + 8#64).toNat ≤ len.toNat := by
  have heq := (signed_bounds_guard_8_equiv ea len hlen_lo hlen_hi).mp hguard
  have hea_lt : ea.toNat < 2 ^ 63 := (bv64_nonneg_iff ea).mp hguard.1
  have hlen_lt : len.toNat < 2 ^ 63 := by
    rw [BitVec.toInt_eq_toNat_cond] at hlen_lo
    have hl := len.isLt; split at hlen_lo <;> omega
  have hea_int := bv64_toInt_eq_toNat_of_lt ea hea_lt
  have hlen_int := bv64_toInt_eq_toNat_of_lt len hlen_lt
  have hadd : (ea + 8#64).toNat = ea.toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  omega
/-- info: 'ZedVerify.BoundsRemFlags.signed_bounds_guard_8_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.signed_bounds_guard_8_no_wrap

theorem unsigned_bounds_guard_8_equiv (ea len : BitVec 64) (hlen : 8 ≤ len.toNat) :
    (BitVec.ule ea (len - 8#64) = true) ↔
      ((ea + 8#64).toNat = ea.toNat + 8 ∧ (ea + 8#64).toNat ≤ len.toNat) := by
  have hsub : (len - 8#64).toNat = len.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le]
    · simp
    · change (8#64).toNat ≤ len.toNat; simp [hlen]
  rw [BitVec.ule_eq_decide, decide_eq_true_eq, hsub]
  have hlen_lt := len.isLt
  constructor
  · intro hle
    have hadd : (ea + 8#64).toNat = ea.toNat + 8 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    omega
  · intro ⟨hadd, hle⟩; omega
/-- info: 'ZedVerify.BoundsRemFlags.unsigned_bounds_guard_8_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.unsigned_bounds_guard_8_equiv

theorem signed_vs_unsigned_bounds_guard_8 (ea len : BitVec 64)
    (hlen_lo : 8 ≤ len.toNat) (hlen_hi : len.toNat < 2 ^ 63) :
    (BitVec.sle 0#64 ea = true ∧ BitVec.sle ea (len - 8#64) = true) ↔
      (BitVec.ule ea (len - 8#64) = true) := by
  have hli : len.toInt = (len.toNat : Int) := bv64_toInt_eq_toNat_of_lt len hlen_hi
  rw [signed_bounds_guard_8_equiv ea len (by omega) (by omega),
      unsigned_bounds_guard_8_equiv ea len hlen_lo]
  have hea_lt := ea.isLt
  constructor
  · intro ⟨h0, hle⟩
    have hlt63 : ea.toNat < 2 ^ 63 := by
      rw [BitVec.toInt_eq_toNat_cond] at h0; split at h0 <;> omega
    have hei := bv64_toInt_eq_toNat_of_lt ea hlt63
    have hadd : (ea + 8#64).toNat = ea.toNat + 8 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    omega
  · intro ⟨hadd, hle⟩
    have hlt63 : ea.toNat < 2 ^ 63 := by omega
    have hei := bv64_toInt_eq_toNat_of_lt ea hlt63
    omega
/-- info: 'ZedVerify.BoundsRemFlags.signed_vs_unsigned_bounds_guard_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.signed_vs_unsigned_bounds_guard_8

/-! ### 2. Runtime Power-of-2 Unsigned Remainder Fast-Path Equivalence (`BitVec 64`) -/

theorem nat_exists_testBit_of_pos : ∀ (m : Nat), 0 < m → ∃ j, m.testBit j = true := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hpos
      by_cases hodd : m % 2 = 1
      · refine ⟨0, ?_⟩
        rw [Nat.testBit_zero]; simp [hodd]
      · have hhalf : 0 < m / 2 := by omega
        rcases ih (m / 2) (by omega) hhalf with ⟨j, hj⟩
        exact ⟨j + 1, by rw [Nat.testBit_succ]; exact hj⟩
/-- info: 'ZedVerify.BoundsRemFlags.nat_exists_testBit_of_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.nat_exists_testBit_of_pos

theorem nat_and_sub_one_eq_zero_pow2 : ∀ (n : Nat), 0 < n → (n &&& (n - 1)) = 0 →
    ∃ k : Nat, n = 2 ^ k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hpos hand
      by_cases h1 : n = 1
      · exact ⟨0, by simp [h1]⟩
      · have hodd_or_even : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases hodd_or_even with heven | hodd
        · have hdiv_pos : 0 < n / 2 := by omega
          have hbit_and : ∀ i, ((n / 2) &&& (n / 2 - 1)).testBit i = false := by
            intro i
            have h0 : (n &&& (n - 1)).testBit (i + 1) = false := by rw [hand]; simp
            rw [Nat.testBit_and] at h0 ⊢
            have hn_tb : n.testBit (i + 1) = (n / 2).testBit i := Nat.testBit_succ n i
            have hsub_tb : (n - 1).testBit (i + 1) = (n / 2 - 1).testBit i := by
              rw [Nat.testBit_succ]; congr 1; omega
            rw [hn_tb, hsub_tb] at h0; exact h0
          have hand_half : (n / 2) &&& (n / 2 - 1) = 0 := by
            apply Nat.eq_of_testBit_eq; intro i; simp [hbit_and i]
          rcases ih (n / 2) (by omega) hdiv_pos hand_half with ⟨k, hk⟩
          exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩
        · have hsub_div : (n - 1) / 2 = n / 2 := by omega
          have hpos_half : 0 < n / 2 := by omega
          rcases nat_exists_testBit_of_pos (n / 2) hpos_half with ⟨j, hj⟩
          have h0 : (n &&& (n - 1)).testBit (j + 1) = false := by rw [hand]; simp
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, hsub_div, hj] at h0
          simp at h0
/-- info: 'ZedVerify.BoundsRemFlags.nat_and_sub_one_eq_zero_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.nat_and_sub_one_eq_zero_pow2

theorem urem_pow2_fast_path (a d : BitVec 64)
    (hne : d ≠ 0#64) (hpow2 : (d &&& (d - 1#64)) = 0#64) :
    a % d = a &&& (d - 1#64) := by
  have hd_pos : 0 < d.toNat :=
    match Nat.eq_zero_or_pos d.toNat with
    | .inr hp => hp
    | .inl h0 => False.elim (hne (BitVec.eq_of_toNat_eq (by simpa using h0)))
  have hsub_nat : (d - 1#64).toNat = d.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le]
    · simp
    · change (1#64).toNat ≤ d.toNat; simp; omega
  have hand_nat : d.toNat &&& (d.toNat - 1) = 0 := by
    have h := congrArg BitVec.toNat hpow2
    rw [BitVec.toNat_and, hsub_nat] at h
    simpa using h
  rcases nat_and_sub_one_eq_zero_pow2 d.toNat hd_pos hand_nat with ⟨k, hk⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and, hsub_nat, hk, Nat.and_two_pow_sub_one_eq_mod]
/-- info: 'ZedVerify.BoundsRemFlags.urem_pow2_fast_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.urem_pow2_fast_path

def dynUremFast (a d : BitVec 64) : BitVec 64 :=
  if (d &&& (d - 1#64)) == 0#64 then a &&& (d - 1#64) else a % d

theorem dynUremFast_equiv (a d : BitVec 64) (hne : d ≠ 0#64) :
    dynUremFast a d = a % d := by
  unfold dynUremFast
  cases h : ((d &&& (d - 1#64)) == 0#64) with
  | false => simp
  | true =>
      simp only [↓reduceIte]
      exact (urem_pow2_fast_path a d hne (eq_of_beq h)).symm
/-- info: 'ZedVerify.BoundsRemFlags.dynUremFast_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.dynUremFast_equiv

/-! ### 3. `RFLAGS`/`NZCV` Condition-Flag Semantics, `CMOV`/`CSEL` & AArch64 `CCMP` Chains -/

structure NZCV where
  N : Bool
  Z : Bool
  C : Bool
  V : Bool
  deriving DecidableEq

inductive CondCode where
  | EQ | NE | LT | LE | GT | GE | LO | LS | HI | HS | VS | VC
  deriving DecidableEq

def evalCond (c : CondCode) (f : NZCV) : Bool :=
  match c with
  | .EQ => f.Z
  | .NE => !f.Z
  | .LT => f.N != f.V
  | .LE => f.Z || (f.N != f.V)
  | .GT => !f.Z && (f.N == f.V)
  | .GE => f.N == f.V
  | .LO => !f.C
  | .LS => !f.C || f.Z
  | .HI => f.C && !f.Z
  | .HS => f.C
  | .VS => f.V
  | .VC => !f.V

def cmpFlags (a b : BitVec 64) : NZCV :=
  let diff := a - b
  { N := diff.msb
    Z := a == b
    C := decide (b.toNat ≤ a.toNat)
    V := (a.msb != b.msb) && (diff.msb != a.msb) }

def cmnFlags (a b : BitVec 64) : NZCV :=
  let sum := a + b
  { N := sum.msb
    Z := sum == 0#64
    C := decide (2 ^ 64 ≤ a.toNat + b.toNat)
    V := (a.msb == b.msb) && (sum.msb != a.msb) }

theorem bv64_msb_iff (x : BitVec 64) : x.msb = true ↔ 2 ^ 63 ≤ x.toNat := by
  rw [BitVec.msb_eq_decide, decide_eq_true_eq]
/-- info: 'ZedVerify.BoundsRemFlags.bv64_msb_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.bv64_msb_iff

theorem cmpFlags_slt_iff (a b : BitVec 64) :
    ((cmpFlags a b).N != (cmpFlags a b).V) = true ↔ a.toInt < b.toInt := by
  unfold cmpFlags; dsimp only
  have ha := a.isLt; have hb := b.isLt
  have hdiff : (a - b).toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have ha_b := bv64_msb_iff a
  have hb_b := bv64_msb_iff b
  have hd_b := bv64_msb_iff (a - b)
  cases ham : a.msb <;> cases hbm : b.msb <;> cases hdm : (a - b).msb
  all_goals
    simp only [ham, hbm, hdm, Bool.false_eq_true, true_iff, false_iff, Nat.not_le] at ha_b hb_b hd_b
    simp only [bne_self_eq_false, Bool.and_false, Bool.and_true,
      Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.false_eq_true, true_iff, false_iff]
    split <;> split <;> omega
/-- info: 'ZedVerify.BoundsRemFlags.cmpFlags_slt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.cmpFlags_slt_iff

theorem cmpFlags_eq_iff (a b : BitVec 64) : evalCond .EQ (cmpFlags a b) = true ↔ a = b := by
  simp [evalCond, cmpFlags]
/-- info: 'ZedVerify.BoundsRemFlags.cmpFlags_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.cmpFlags_eq_iff

theorem cmpFlags_ne_iff (a b : BitVec 64) : evalCond .NE (cmpFlags a b) = true ↔ a ≠ b := by
  simp [evalCond, cmpFlags]
/-- info: 'ZedVerify.BoundsRemFlags.cmpFlags_ne_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.cmpFlags_ne_iff

theorem cmpFlags_signed_iff (a b : BitVec 64) :
    (evalCond .LT (cmpFlags a b) = true ↔ a.toInt < b.toInt) ∧
    (evalCond .LE (cmpFlags a b) = true ↔ a.toInt ≤ b.toInt) ∧
    (evalCond .GT (cmpFlags a b) = true ↔ b.toInt < a.toInt) ∧
    (evalCond .GE (cmpFlags a b) = true ↔ b.toInt ≤ a.toInt) := by
  have hlt := cmpFlags_slt_iff a b
  have heq : (cmpFlags a b).Z = true ↔ a.toInt = b.toInt := by
    simp only [cmpFlags, beq_iff_eq]
    exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toInt_eq h⟩
  refine ⟨hlt, ?_, ?_, ?_⟩
  · simp only [evalCond, Bool.or_eq_true, heq, hlt]; omega
  · simp only [evalCond, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    cases hz : (cmpFlags a b).Z <;> cases hn : (cmpFlags a b).N <;> cases hv : (cmpFlags a b).V
    all_goals simp_all <;> omega
  · simp only [evalCond, beq_iff_eq]
    cases hn : (cmpFlags a b).N <;> cases hv : (cmpFlags a b).V
    all_goals simp_all <;> omega
/-- info: 'ZedVerify.BoundsRemFlags.cmpFlags_signed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.cmpFlags_signed_iff

theorem cmpFlags_unsigned_iff (a b : BitVec 64) :
    (evalCond .LO (cmpFlags a b) = true ↔ a.toNat < b.toNat) ∧
    (evalCond .LS (cmpFlags a b) = true ↔ a.toNat ≤ b.toNat) ∧
    (evalCond .HI (cmpFlags a b) = true ↔ b.toNat < a.toNat) ∧
    (evalCond .HS (cmpFlags a b) = true ↔ b.toNat ≤ a.toNat) := by
  have heq : (a == b) = true ↔ a.toNat = b.toNat := by
    rw [beq_iff_eq]; exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩
  have hne : (a == b) = false ↔ a.toNat ≠ b.toNat := by
    rw [beq_eq_false_iff_ne]
    exact ⟨fun h hnat => h (BitVec.eq_of_toNat_eq hnat), fun h he => h (congrArg BitVec.toNat he)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [evalCond, cmpFlags]
  · simp only [evalCond, cmpFlags, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, heq]
    omega
  · simp only [evalCond, cmpFlags, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, hne]
    omega
  · simp [evalCond, cmpFlags]
/-- info: 'ZedVerify.BoundsRemFlags.cmpFlags_unsigned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.cmpFlags_unsigned_iff

def execCsel (c : CondCode) (f : NZCV) (a b : BitVec 64) : BitVec 64 :=
  if evalCond c f then a else b

def execCmov (c : CondCode) (f : NZCV) (dst src : BitVec 64) : BitVec 64 :=
  if evalCond c f then src else dst

theorem cmov_csel_if_conversion_equiv (c : CondCode) (f : NZCV) (tVal fVal : BitVec 64) :
    execCsel c f tVal fVal = (if evalCond c f then tVal else fVal) ∧
    execCmov c f fVal tVal = execCsel c f tVal fVal := by
  exact ⟨rfl, rfl⟩
/-- info: 'ZedVerify.BoundsRemFlags.cmov_csel_if_conversion_equiv' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.cmov_csel_if_conversion_equiv

theorem cmp_csel_slt_equiv (x y tVal fVal : BitVec 64) :
    execCsel .LT (cmpFlags x y) tVal fVal = (if x.toInt < y.toInt then tVal else fVal) := by
  unfold execCsel
  by_cases h : x.toInt < y.toInt
  · have ht := (cmpFlags_slt_iff x y).mpr h; simp [evalCond, ht, h]
  · have hf : evalCond .LT (cmpFlags x y) = false := by
      cases hb : evalCond .LT (cmpFlags x y) with
      | false => rfl
      | true => exact False.elim (h ((cmpFlags_slt_iff x y).mp hb))
    simp [hf, h]
/-- info: 'ZedVerify.BoundsRemFlags.cmp_csel_slt_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.cmp_csel_slt_equiv

def nzcvZSet : NZCV := { N := false, Z := true, C := false, V := false }
def nzcvClear : NZCV := { N := false, Z := false, C := false, V := false }

def ccmpStep (f : NZCV) (c : CondCode) (a b : BitVec 64) (nzcvImm : NZCV) : NZCV :=
  if evalCond c f then cmpFlags a b else nzcvImm

theorem ccmp_or_chain_equiv (x c1 c2 : BitVec 64) :
    evalCond .EQ (ccmpStep (cmpFlags x c1) .NE x c2 nzcvZSet) = ((x == c1) || (x == c2)) := by
  unfold ccmpStep evalCond cmpFlags nzcvZSet
  cases h1 : (x == c1) <;> simp
/-- info: 'ZedVerify.BoundsRemFlags.ccmp_or_chain_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.ccmp_or_chain_equiv

theorem ccmp_and_eq_chain_equiv (r1 r2 c1 c2 : BitVec 64) :
    evalCond .EQ (ccmpStep (cmpFlags r1 c1) .EQ r2 c2 nzcvClear) = ((r1 == c1) && (r2 == c2)) := by
  unfold ccmpStep evalCond cmpFlags nzcvClear
  cases h1 : (r1 == c1) <;> simp
/-- info: 'ZedVerify.BoundsRemFlags.ccmp_and_eq_chain_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.ccmp_and_eq_chain_equiv

theorem cmn_one_z_iff (rb : BitVec 64) :
    (cmnFlags rb 1#64).Z = true ↔ rb = BitVec.ofInt 64 (-1) := by
  unfold cmnFlags; simp only [beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add] at h1
    have hrb := rb.isLt
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt] at h1 ⊢
    omega
  · intro h; subst h; decide
/-- info: 'ZedVerify.BoundsRemFlags.cmn_one_z_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.cmn_one_z_iff

theorem cmp_one_v_iff (ra : BitVec 64) :
    (cmpFlags ra 1#64).V = true ↔ ra = BitVec.intMin 64 := by
  unfold cmpFlags
  have h1m : (1#64).msb = false := by decide
  have hra := ra.isLt
  have hdiff : (ra - 1#64).toNat = (ra.toNat + (2 ^ 64 - 1)) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; simp; omega
  have hmin_nat : (BitVec.intMin 64).toNat = 2 ^ 63 := by decide
  constructor
  · intro hv
    simp only [h1m, Bool.and_eq_true, Bool.bne_false] at hv
    have ham : ra.msb = true := hv.1
    have hdm : (ra - 1#64).msb = false := by
      cases hd : (ra - 1#64).msb with | false => rfl | true => simp [ham, hd] at hv
    have ha_ge : 2 ^ 63 ≤ ra.toNat := (bv64_msb_iff ra).mp ham
    have hd_lt : (ra - 1#64).toNat < 2 ^ 63 := by
      by_cases hge : 2 ^ 63 ≤ (ra - 1#64).toNat
      · have := (bv64_msb_iff (ra - 1#64)).mpr hge; simp [hdm] at this
      · omega
    apply BitVec.eq_of_toNat_eq; omega
  · intro h; subst h; decide
/-- info: 'ZedVerify.BoundsRemFlags.cmp_one_v_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.cmp_one_v_iff

inductive DivSGuardOutcome where | trapZero | trapOverflow | ok deriving DecidableEq

/-- Exact 4-instruction AArch64 `div_s` guard:
    `cbz rb, trapZero; cmn rb, #1; ccmp ra, #1, #0, eq; b.vs trapOverflow`. -/
def execDivSGuard4Insn (ra rb : BitVec 64) : DivSGuardOutcome :=
  if rb == 0#64 then .trapZero
  else
    let f1 := cmnFlags rb 1#64
    let f2 := ccmpStep f1 .EQ ra 1#64 nzcvClear
    if evalCond .VS f2 then .trapOverflow else .ok

theorem div_s_guard_4insn_equiv (ra rb : BitVec 64) :
    (execDivSGuard4Insn ra rb = .trapZero ↔ rb = 0#64) ∧
    (execDivSGuard4Insn ra rb = .trapOverflow ↔
      (ra = BitVec.intMin 64 ∧ rb = BitVec.ofInt 64 (-1))) ∧
    (execDivSGuard4Insn ra rb = .ok ↔
      (rb ≠ 0#64 ∧ ¬(ra = BitVec.intMin 64 ∧ rb = BitVec.ofInt 64 (-1)))) := by
  unfold execDivSGuard4Insn ccmpStep evalCond nzcvClear
  by_cases hzb : rb = 0#64
  · subst hzb; simp
  · have hbeq : (rb == 0#64) = false := beq_false_of_ne hzb
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hneg1 : rb = BitVec.ofInt 64 (-1)
    · have hz1 : (cmnFlags rb 1#64).Z = true := (cmn_one_z_iff rb).mpr hneg1
      simp only [hz1, ↓reduceIte]
      by_cases hmin : ra = BitVec.intMin 64
      · subst hmin; subst hneg1; decide
      · have hv0 : (cmpFlags ra 1#64).V = false := by
          cases hv : (cmpFlags ra 1#64).V with
          | false => rfl
          | true => exact False.elim (hmin ((cmp_one_v_iff ra).mp hv))
        rw [hv0]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨(fun h => nomatch h), fun h => False.elim (hzb h)⟩,
          ⟨(fun h => nomatch h), fun h => False.elim (hmin h.1)⟩,
          ⟨fun _ => ⟨hzb, fun h => hmin h.1⟩, fun _ => trivial⟩⟩
    · have hz0 : (cmnFlags rb 1#64).Z = false := by
        cases hz : (cmnFlags rb 1#64).Z with
        | false => rfl
        | true => exact False.elim (hneg1 ((cmn_one_z_iff rb).mp hz))
      rw [hz0]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨(fun h => nomatch h), fun h => False.elim (hzb h)⟩,
        ⟨(fun h => nomatch h), fun h => False.elim (hneg1 h.2)⟩,
        ⟨fun _ => ⟨hzb, fun h => hneg1 h.2⟩, fun _ => trivial⟩⟩
/-- info: 'ZedVerify.BoundsRemFlags.div_s_guard_4insn_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundsRemFlags.div_s_guard_4insn_equiv

end ZedVerify.BoundsRemFlags
