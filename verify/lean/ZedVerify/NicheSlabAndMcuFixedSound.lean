/-
  Wave 20D: Zero-Trust Soundness Proofs for Niche-Tagged Slab Allocation & MCU `Fixed(m, n)`
  Saturating/Wrapping Shift-Add CORDIC Invariants.
  Covers 32 theorems (including 8 fail-closed negative controls) with 1:1 axiom guards:
  1. Niche-tagged 8-byte aligned slab pointers & inline 3-bit tag round-trip exactness
     (`crates/zed-codegen/src/abi_dual/niche.rs`, `crates/zed-rt/src/flat_slab.rs`).
  2. MCU `Fixed(m, n)` saturating/wrapping bounds, checked overflow guards, exact rescaling,
     and monotonic shift-add CORDIC angular error decay (`crates/zed-driver/tests/r9_mcu_fixed.rs`).
-/

namespace ZedVerify.NicheSlabAndMcuFixedSound

/-! ## Section 1: Niche-Tagged Slab Allocation & Inline Tag-Bit Exactness -/

/-- Mandatory 8-byte slab alignment (`HEADER_ALIGN = 8`) yielding 3 low inline tag bits. -/
def slabAlign : Nat := 8

/-- Fail-closed niche-tagged pointer encoder: rejects null, misaligned, or `tag >= 8`. -/
def encodeNichePtr (ptr tag : Nat) : Option Nat :=
  if ptr > 0 ∧ ptr % 8 = 0 ∧ tag < 8 then some (ptr + tag) else none

/-- Clears low 3 inline tag bits to recover the 8-byte aligned slab base pointer. -/
def decodePtr (word : Nat) : Nat := (word / 8) * 8

/-- Extracts low 3 inline tag bits (`0` = live pointer, `1..=7` = inline niche sentinel). -/
def decodeTag (word : Nat) : Nat := word % 8

/-- Non-zero low 3 bits identify an inline niche sentinel rather than a raw aligned pointer. -/
def isSentinelWord (word : Nat) : Bool := decide (word % 8 ≠ 0)

/-- Address of slot `idx` in a slab with aligned `base` and 8-byte-multiple `stride`. -/
def slabSlotAddr (base stride idx : Nat) : Nat := base + idx * stride

theorem encode_niche_aligned_some (ptr tag : Nat)
    (hp : ptr > 0) (ha : ptr % 8 = 0) (ht : tag < 8) :
    encodeNichePtr ptr tag = some (ptr + tag) := by
  unfold encodeNichePtr
  have h : ptr > 0 ∧ ptr % 8 = 0 ∧ tag < 8 := ⟨hp, ha, ht⟩
  simp [h]

theorem decode_ptr_roundtrip (ptr tag : Nat) (ha : ptr % 8 = 0) (ht : tag < 8) :
    decodePtr (ptr + tag) = ptr := by
  unfold decodePtr
  have hdm := Nat.div_add_mod ptr 8
  rw [ha] at hdm
  have hq : (ptr + tag) / 8 = ptr / 8 := by omega
  rw [hq]
  omega

theorem decode_tag_roundtrip (ptr tag : Nat) (ha : ptr % 8 = 0) (ht : tag < 8) :
    decodeTag (ptr + tag) = tag := by
  unfold decodeTag
  omega

theorem encode_decode_roundtrip (ptr tag w : Nat) (h : encodeNichePtr ptr tag = some w) :
    decodePtr w = ptr ∧ decodeTag w = tag := by
  unfold encodeNichePtr at h
  refine Decidable.byCases (p := ptr > 0 ∧ ptr % 8 = 0 ∧ tag < 8) (fun hc => ?_) (fun hc => ?_)
  · rw [ite_eq_left hc] at h
    injection h with hw
    subst hw
    exact ⟨decode_ptr_roundtrip ptr tag hc.2.1 hc.2.2, decode_tag_roundtrip ptr tag hc.2.1 hc.2.2⟩
  · rw [ite_eq_right hc] at h
    contradiction

theorem zero_tag_pointer_aliasing (p1 p2 t1 t2 : Nat)
    (ha1 : p1 % 8 = 0) (ha2 : p2 % 8 = 0) (ht1 : t1 < 8) (ht2 : t2 < 8)
    (heq : p1 + t1 = p2 + t2) : p1 = p2 ∧ t1 = t2 := by
  have hp : decodePtr (p1 + t1) = decodePtr (p2 + t2) := congrArg decodePtr heq
  have ht : decodeTag (p1 + t1) = decodeTag (p2 + t2) := congrArg decodeTag heq
  rw [decode_ptr_roundtrip p1 t1 ha1 ht1, decode_ptr_roundtrip p2 t2 ha2 ht2] at hp
  rw [decode_tag_roundtrip p1 t1 ha1 ht1, decode_tag_roundtrip p2 t2 ha2 ht2] at ht
  exact ⟨hp, ht⟩

theorem aligned_ptr_ne_sentinel (ptr s : Nat)
    (ha : ptr % 8 = 0) (hs1 : 1 ≤ s) (hs2 : s < 8) : ptr ≠ s := by
  intro heq
  subst heq
  omega

theorem live_ptr_tag0_not_sentinel (ptr : Nat) (ha : ptr % 8 = 0) :
    isSentinelWord ptr = false := by
  unfold isSentinelWord
  simp [ha]

theorem niche_nonzero_is_sentinel (ptr tag : Nat)
    (ha : ptr % 8 = 0) (ht1 : 1 ≤ tag) (ht2 : tag < 8) :
    isSentinelWord (ptr + tag) = true := by
  unfold isSentinelWord
  have hmod : (ptr + tag) % 8 = tag := decode_tag_roundtrip ptr tag ha ht2
  rw [hmod]
  simp [Nat.ne_of_gt ht1]

theorem slab_slot_aligned (base stride idx : Nat)
    (hb0 : base > 0) (hba : base % 8 = 0) (hsa : stride % 8 = 0) :
    slabSlotAddr base stride idx % 8 = 0 ∧ slabSlotAddr base stride idx > 0 := by
  unfold slabSlotAddr
  refine ⟨?_, by omega⟩
  rw [Nat.add_mod, hba, Nat.mul_mod, hsa]
  simp

theorem slab_slot_injective (base stride i j : Nat) (hs : stride > 0)
    (heq : slabSlotAddr base stride i = slabSlotAddr base stride j) : i = j := by
  unfold slabSlotAddr at heq
  have hmul : i * stride = j * stride := Nat.add_left_cancel heq
  exact Nat.eq_of_mul_eq_mul_right hs hmul

theorem slab_slot_niche_disjoint (base stride i j t1 t2 : Nat)
    (hb0 : base > 0) (hba : base % 8 = 0) (hs : stride > 0) (hsa : stride % 8 = 0)
    (ht1 : t1 < 8) (ht2 : t2 < 8)
    (heq : slabSlotAddr base stride i + t1 = slabSlotAddr base stride j + t2) :
    i = j ∧ t1 = t2 := by
  have ha1 := (slab_slot_aligned base stride i hb0 hba hsa).1
  have ha2 := (slab_slot_aligned base stride j hb0 hba hsa).1
  have ⟨haddr, ht⟩ := zero_tag_pointer_aliasing _ _ t1 t2 ha1 ha2 ht1 ht2 heq
  exact ⟨slab_slot_injective base stride i j hs haddr, ht⟩

theorem decode_ptr_always_aligned (w : Nat) : decodePtr w % 8 = 0 := by
  unfold decodePtr
  exact Nat.mul_mod_left (w / 8) 8

/-- Negative control: misaligned pointer `10` is rejected fail-closed. -/
theorem neg_misaligned_ptr_rejected : encodeNichePtr 10 1 = none := by decide

/-- Negative control: null pointer `0` is rejected fail-closed. -/
theorem neg_null_ptr_rejected : encodeNichePtr 0 0 = none := by decide

/-- Negative control: out-of-range 3-bit tag `8` is rejected fail-closed. -/
theorem neg_tag_overflow_rejected : encodeNichePtr 16 8 = none := by decide

/-- Negative control: misaligned pointer `10` corrupts both decoded pointer and tag. -/
theorem neg_misaligned_corrupts_roundtrip :
    decodePtr (10 + 1) ≠ 10 ∧ decodeTag (10 + 1) ≠ 1 := by decide

/-! ## Section 2: MCU `Fixed(m, n)` Saturating/Wrapping & Shift-Add CORDIC Invariants -/

/-- Minimum signed integer representable in `w = m + n` two's-complement bits (`-2^(w-1)`). -/
def fixedMin (w : Nat) : Int := -((2 ^ (w - 1) : Nat) : Int)

/-- Maximum signed integer representable in `w = m + n` two's-complement bits (`2^(w-1) - 1`). -/
def fixedMax (w : Nat) : Int := ((2 ^ (w - 1) : Nat) : Int) - 1

/-- Representable signed range predicate for `Fixed(m, n)` with total width `w`. -/
def inFixedRange (w : Nat) (x : Int) : Prop := fixedMin w ≤ x ∧ x ≤ fixedMax w

/-- Saturating clamp for `Fixed(m, n)` (`Saturating` mode). -/
def satClamp (w : Nat) (x : Int) : Int := max (fixedMin w) (min (fixedMax w) x)

/-- Two's-complement wrapping reduction into `[fixedMin w, fixedMax w]` (`Wrapping` mode). -/
def wrapMod (w : Nat) (x : Int) : Int :=
  (x - fixedMin w) % ((2 ^ w : Nat) : Int) + fixedMin w

/-- Fail-closed checked addition (`Checked` mode): `none` on signed overflow/underflow. -/
def checkedAdd (w : Nat) (a b : Int) : Option Int :=
  if fixedMin w ≤ a + b ∧ a + b ≤ fixedMax w then some (a + b) else none

/-- Exact fractional-bit widening by `dn` bits (`Fixed(m, n) → Fixed(m, n + dn)`). -/
def rescaleUp (x : Int) (dn : Nat) : Int := x * ((2 ^ dn : Nat) : Int)

/-- Monotonic shift-add CORDIC residual angular error bound after `k` halving iterations. -/
def cordicErrBound (initErr k : Nat) : Nat := initErr / (2 ^ k)

theorem fixed_min_le_max (w : Nat) : fixedMin w ≤ fixedMax w := by
  unfold fixedMin fixedMax
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  omega

theorem sat_clamp_in_range (w : Nat) (x : Int) : inFixedRange w (satClamp w x) := by
  unfold inFixedRange satClamp
  have hle := fixed_min_le_max w
  refine ⟨Int.le_max_left _ _, ?_⟩
  exact Int.max_le.mpr ⟨hle, Int.min_le_left _ _⟩

theorem sat_clamp_id_when_in_range (w : Nat) (x : Int) (hr : inFixedRange w x) :
    satClamp w x = x := by
  unfold inFixedRange at hr
  unfold satClamp
  rw [Int.min_eq_right hr.2, Int.max_eq_right hr.1]

theorem sat_clamp_idem (w : Nat) (x : Int) :
    satClamp w (satClamp w x) = satClamp w x :=
  sat_clamp_id_when_in_range w (satClamp w x) (sat_clamp_in_range w x)

theorem sat_clamp_monotone (w : Nat) (x y : Int) (hxy : x ≤ y) :
    satClamp w x ≤ satClamp w y := by
  unfold satClamp
  have hm : min (fixedMax w) x ≤ min (fixedMax w) y :=
    Int.le_min.mpr ⟨Int.min_le_left _ _, Int.le_trans (Int.min_le_right _ _) hxy⟩
  exact Int.max_le.mpr ⟨Int.le_max_left _ _, Int.le_trans hm (Int.le_max_right _ _)⟩

theorem wrap_mod_in_range (w : Nat) (hw : 1 ≤ w) (x : Int) : inFixedRange w (wrapMod w x) := by
  unfold inFixedRange wrapMod fixedMin fixedMax
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have heq : w = (w - 1) + 1 := by omega
    conv => lhs; rw [heq]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : (0 : Int) < ((2 ^ w : Nat) : Int) := by
    have : 0 < 2 ^ w := Nat.two_pow_pos w
    omega
  have hlo : 0 ≤ (x - -((2 ^ (w - 1) : Nat) : Int)) % ((2 ^ w : Nat) : Int) :=
    Int.emod_nonneg _ (Int.ne_of_gt hpos)
  have hhi : (x - -((2 ^ (w - 1) : Nat) : Int)) % ((2 ^ w : Nat) : Int) < ((2 ^ w : Nat) : Int) :=
    Int.emod_lt_of_pos _ hpos
  have h2 : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hpow]; simp [Int.natCast_mul]
  generalize (x - -((2 ^ (w - 1) : Nat) : Int)) % ((2 ^ w : Nat) : Int) = r at hlo hhi ⊢
  refine ⟨by omega, by omega⟩

theorem wrap_mod_id_when_in_range (w : Nat) (hw : 1 ≤ w) (x : Int) (hr : inFixedRange w x) :
    wrapMod w x = x := by
  unfold inFixedRange fixedMin fixedMax at hr
  unfold wrapMod fixedMin
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have heq : w = (w - 1) + 1 := by omega
    conv => lhs; rw [heq]
    rw [Nat.pow_succ, Nat.mul_comm]
  have h0 : 0 ≤ x - -((2 ^ (w - 1) : Nat) : Int) := by omega
  have hlt : x - -((2 ^ (w - 1) : Nat) : Int) < ((2 ^ w : Nat) : Int) := by omega
  rw [Int.emod_eq_of_lt h0 hlt]
  omega

theorem checked_add_sound (w : Nat) (a b s : Int) (h : checkedAdd w a b = some s) :
    s = a + b ∧ inFixedRange w s := by
  unfold checkedAdd at h
  refine Decidable.byCases (p := fixedMin w ≤ a + b ∧ a + b ≤ fixedMax w)
    (fun hc => ?_) (fun hc => ?_)
  · rw [ite_eq_left hc] at h
    injection h with hs
    subst hs
    exact ⟨rfl, hc⟩
  · rw [ite_eq_right hc] at h
    contradiction

theorem rescale_up_exact_value (x : Int) (dn : Nat) :
    rescaleUp x dn / ((2 ^ dn : Nat) : Int) = x := by
  unfold rescaleUp
  have hpos : (((2 ^ dn : Nat) : Int)) ≠ 0 := by
    have : 0 < 2 ^ dn := Nat.two_pow_pos dn
    omega
  exact Int.mul_ediv_cancel x hpos

theorem rescale_up_add_hom (a b : Int) (dn : Nat) :
    rescaleUp (a + b) dn = rescaleUp a dn + rescaleUp b dn := by
  unfold rescaleUp
  exact Int.add_mul a b ((2 ^ dn : Nat) : Int)

theorem cordic_err_bound_monotone (initErr k : Nat) :
    cordicErrBound initErr (k + 1) ≤ cordicErrBound initErr k := by
  unfold cordicErrBound
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_self _ 2

theorem cordic_err_bound_le_init (initErr k : Nat) :
    cordicErrBound initErr k ≤ initErr := by
  unfold cordicErrBound
  exact Nat.div_le_self initErr (2 ^ k)

/-- Negative control: signed 8-bit `checkedAdd` fails closed on overflow (`100 + 50 > 127`). -/
theorem neg_checked_add_overflow : checkedAdd 8 100 50 = none := by decide

/-- Negative control: signed 8-bit `checkedAdd` fails closed on underflow (`-100 - 50 < -128`). -/
theorem neg_checked_add_underflow : checkedAdd 8 (-100) (-50) = none := by decide

/-- Negative control: saturating (`127`) and wrapping (`-126`) diverge on overflow `130`. -/
theorem neg_sat_ne_wrap_overflow : satClamp 8 130 ≠ wrapMod 8 130 := by decide

/-- Negative control: unguarded addition `100 + 50` exits signed 8-bit `Fixed` range. -/
theorem neg_add_exits_range : ¬ inFixedRange 8 (100 + 50) := by
  unfold inFixedRange fixedMin fixedMax
  omega

/-! ## 1:1 Zero-Trust Axiom Guards (32 Theorems) -/

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.encode_niche_aligned_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.encode_niche_aligned_some

/--
info: 'ZedVerify.NicheSlabAndMcuFixedSound.decode_ptr_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.decode_ptr_roundtrip

/--
info: 'ZedVerify.NicheSlabAndMcuFixedSound.decode_tag_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.decode_tag_roundtrip

/--
info: 'ZedVerify.NicheSlabAndMcuFixedSound.encode_decode_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.encode_decode_roundtrip

/--
info: 'ZedVerify.NicheSlabAndMcuFixedSound.zero_tag_pointer_aliasing' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.zero_tag_pointer_aliasing

/--
info: 'ZedVerify.NicheSlabAndMcuFixedSound.aligned_ptr_ne_sentinel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.aligned_ptr_ne_sentinel

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.live_ptr_tag0_not_sentinel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.live_ptr_tag0_not_sentinel

/--
info: 'ZedVerify.NicheSlabAndMcuFixedSound.niche_nonzero_is_sentinel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.niche_nonzero_is_sentinel

/--
info: 'ZedVerify.NicheSlabAndMcuFixedSound.slab_slot_aligned' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.slab_slot_aligned

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.slab_slot_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.slab_slot_injective

/--
info: 'ZedVerify.NicheSlabAndMcuFixedSound.slab_slot_niche_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.slab_slot_niche_disjoint

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.decode_ptr_always_aligned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.decode_ptr_always_aligned

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.neg_misaligned_ptr_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.neg_misaligned_ptr_rejected

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.neg_null_ptr_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.neg_null_ptr_rejected

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.neg_tag_overflow_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.neg_tag_overflow_rejected

/--
info: 'ZedVerify.NicheSlabAndMcuFixedSound.neg_misaligned_corrupts_roundtrip' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.neg_misaligned_corrupts_roundtrip

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.fixed_min_le_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.fixed_min_le_max

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.sat_clamp_in_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.sat_clamp_in_range

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.sat_clamp_id_when_in_range' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.sat_clamp_id_when_in_range

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.sat_clamp_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.sat_clamp_idem

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.sat_clamp_monotone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.sat_clamp_monotone

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.wrap_mod_in_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.wrap_mod_in_range

/--
info: 'ZedVerify.NicheSlabAndMcuFixedSound.wrap_mod_id_when_in_range' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.wrap_mod_id_when_in_range

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.checked_add_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.checked_add_sound

/--
info: 'ZedVerify.NicheSlabAndMcuFixedSound.rescale_up_exact_value' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.rescale_up_exact_value

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.rescale_up_add_hom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.rescale_up_add_hom

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.cordic_err_bound_monotone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.cordic_err_bound_monotone

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.cordic_err_bound_le_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.cordic_err_bound_le_init

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.neg_checked_add_overflow' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.neg_checked_add_overflow

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.neg_checked_add_underflow' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.neg_checked_add_underflow

/-- info: 'ZedVerify.NicheSlabAndMcuFixedSound.neg_sat_ne_wrap_overflow' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.neg_sat_ne_wrap_overflow

/--
info: 'ZedVerify.NicheSlabAndMcuFixedSound.neg_add_exits_range' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NicheSlabAndMcuFixedSound.neg_add_exits_range

end ZedVerify.NicheSlabAndMcuFixedSound
