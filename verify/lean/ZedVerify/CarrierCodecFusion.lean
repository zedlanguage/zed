/-
  ZedVerify.CarrierCodecFusion — Machine-checked Lean 4 soundness proofs for
  UMP-8 Universal Multi-Carrier Fusion (Law M5) and Multi-Stage Push-Automaton
  Codec Composition (Law M6), mirroring `crates/zed-verify/src/carrier_codec_cert.rs`:
  * Law M5 (`carrier_fuse`): single-pass fused consumer fold over
    `Array`/`Seq`/`Bytes`/`Utf8String`/`Stream`/`Map`/`Set` with `0` intermediate
    materialization (`law_m5_carrier_fusion_sound`, `law_m5_map_fusion_corollary`),
  * Law M6 (`codec_fuse`): multi-stage fallible push-automaton composition
    `Stage_1 ▷ Stage_2 ▷ Sink` (`law_m6_codec_push_automaton_compose_sound`,
    `law_m6_fused_sink_sound`, `codec_stage_associativity`),
  * Strict left-to-right failure-atom (`#badEncoding`/`#truncated`/`#outOfBounds`)
    short-circuiting (`codec_early_exit_error_order_preserved`),
  * Canonical BLAKE3 discriminant tag injectivity & fail-closed certificate
    rejection on escaping/aliasing/`@cryptosafe`/`@fuel`/cycle violations.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.CarrierCodecFusion

/-- Carrier family mirroring `zed_verify::CarrierKind`. -/
inductive CarrierKind where
  | array
  | seq
  | bytes
  | utf8Str
  | stream
  | map
  | set
  deriving Repr, DecidableEq

/-- Canonical single-byte BLAKE3 tag matching `CarrierKind::tag`. -/
def CarrierKind.tag : CarrierKind → Nat
  | .array => 1
  | .seq => 2
  | .bytes => 3
  | .utf8Str => 4
  | .stream => 5
  | .map => 6
  | .set => 7

/-- Push-automaton element-rate classification mirroring `zed_verify::StageRateKind`. -/
inductive StageRateKind where
  | oneToOne
  | oneToMany
  | manyToOne
  | filterMap
  | terminalSink
  deriving Repr, DecidableEq

/-- Canonical single-byte BLAKE3 tag matching `StageRateKind::tag`. -/
def StageRateKind.tag : StageRateKind → Nat
  | .oneToOne => 1
  | .oneToMany => 2
  | .manyToOne => 3
  | .filterMap => 4
  | .terminalSink => 5

/-- Law M5 fused single-pass consumer fold (zero intermediate container materialization). -/
def fusedCarrierFold {α β γ : Type} (step : γ → β → γ) (init : γ)
    (f : α → Option β) : List α → γ
  | [] => init
  | x :: xs =>
      match f x with
      | none => fusedCarrierFold step init f xs
      | some y => fusedCarrierFold step (step init y) f xs

/-- **Law M5 Soundness (`carrier_fuse`).** Single-pass fused folding over any
    carrier stream produces the exact same result as materializing the
    intermediate `filterMap` buffer and folding it afterwards. -/
theorem law_m5_carrier_fusion_sound {α β γ : Type}
    (step : γ → β → γ) (f : α → Option β) (xs : List α) (init : γ) :
    fusedCarrierFold step init f xs = List.foldl step init (xs.filterMap f) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
      simp only [fusedCarrierFold, List.filterMap_cons]
      cases hfx : f x with
      | none => exact ih init
      | some y =>
          simp only [List.foldl_cons]
          exact ih (step init y)
/--
info: 'ZedVerify.CarrierCodecFusion.law_m5_carrier_fusion_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CarrierCodecFusion.law_m5_carrier_fusion_sound

/-- Law M5 total `map` fusion corollary: `map |> fold` equals zero-allocation
    single-pass `fusedCarrierFold`. -/
theorem law_m5_map_fusion_corollary {α β γ : Type}
    (step : γ → β → γ) (g : α → β) (xs : List α) (init : γ) :
    fusedCarrierFold step init (fun a => some (g a)) xs =
      List.foldl step init (xs.map g) := by
  rw [law_m5_carrier_fusion_sound]
  have hfm : xs.filterMap (fun a => some (g a)) = xs.map g := by
    induction xs with
    | nil => rfl
    | cons x rest ih => simp [ih]
  rw [hfm]
/--
info: 'ZedVerify.CarrierCodecFusion.law_m5_map_fusion_corollary' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CarrierCodecFusion.law_m5_map_fusion_corollary

/-- Fallible push-automaton stage emitting `0..k` outputs per input or short-circuiting
    with a canonical error atom ID (e.g. `#badEncoding`, `#truncated`, `#outOfBounds`). -/
structure CodecStage (α β : Type) where
  emit : α → Except Nat (List β)

/-- A push stage is infallible when every input element produces `.ok`. -/
def CodecStage.Infallible {α β : Type} (s : CodecStage α β) : Prop :=
  ∀ a : α, ∃ bs : List β, s.emit a = .ok bs

/-- Executes a push-automaton stage left-to-right over an input sequence, stopping at
    the first failure atom. -/
def runStage {α β : Type} (s : CodecStage α β) : List α → Except Nat (List β)
  | [] => .ok []
  | x :: xs =>
      match s.emit x with
      | .error e => .error e
      | .ok ys =>
          match runStage s xs with
          | .error e => .error e
          | .ok rest => .ok (ys ++ rest)

/-- Fused push-automaton stage composition `Stage_1 ▷ Stage_2` (Law M6). -/
def composeStage {α β γ : Type} (s1 : CodecStage α β) (s2 : CodecStage β γ) :
    CodecStage α γ where
  emit a :=
    match s1.emit a with
    | .error e => .error e
    | .ok bs => runStage s2 bs

/-- Fused terminal pipeline `Stage ▷ Sink` folding emitted elements directly without
    materializing an intermediate output buffer. -/
def runFusedSink {α β γ : Type} (s : CodecStage α β) (step : γ → β → γ)
    (init : γ) : List α → Except Nat γ
  | [] => .ok init
  | x :: xs =>
      match s.emit x with
      | .error e => .error e
      | .ok ys => runFusedSink s step (List.foldl step init ys) xs

/-- Homomorphism of `runStage` over list concatenation `xs ++ ys`. -/
theorem runStage_append {α β : Type} (s : CodecStage α β) (xs ys : List α) :
    runStage s (xs ++ ys) =
      match runStage s xs with
      | .error e => .error e
      | .ok out1 =>
          match runStage s ys with
          | .error e => .error e
          | .ok out2 => .ok (out1 ++ out2) := by
  induction xs with
  | nil =>
      simp only [List.nil_append, runStage]
      cases runStage s ys <;> rfl
  | cons x rest ih =>
      simp only [List.cons_append, runStage]
      cases h : s.emit x with
      | error e => rfl
      | ok bs =>
          rw [ih]
          cases h1 : runStage s rest with
          | error e => rfl
          | ok out1 =>
              cases h2 : runStage s ys with
              | error e => rfl
              | ok out2 => simp [List.append_assoc]
/--
info: 'ZedVerify.CarrierCodecFusion.runStage_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CarrierCodecFusion.runStage_append

/-- An infallible stage always succeeds on every input list. -/
theorem runStage_infallible_ok {α β : Type} (s : CodecStage α β)
    (hinf : s.Infallible) (xs : List α) :
    ∃ out : List β, runStage s xs = .ok out := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
      obtain ⟨ys, hys⟩ := hinf x
      obtain ⟨out, hout⟩ := ih
      exact ⟨ys ++ out, by simp [runStage, hys, hout]⟩
/--
info: 'ZedVerify.CarrierCodecFusion.runStage_infallible_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CarrierCodecFusion.runStage_infallible_ok

/-- **Law M6 Soundness (`codec_fuse`).** Whenever error-order isolation holds
    (`s1.Infallible ∨ s2.Infallible`, ensuring no cross-stage error reordering),
    running the fused push-automaton `composeStage s1 s2` (`Stage_1 ▷ Stage_2`)
    produces the exact same output sequence or first failure atom as running
    `s1`, materializing its output buffer, and running `s2`. -/
theorem law_m6_codec_push_automaton_compose_sound {α β γ : Type}
    (s1 : CodecStage α β) (s2 : CodecStage β γ) (xs : List α)
    (hord : s1.Infallible ∨ s2.Infallible) :
    runStage (composeStage s1 s2) xs =
      match runStage s1 xs with
      | .error e => .error e
      | .ok mid => runStage s2 mid := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [runStage, runStage]
      have hcomp : (composeStage s1 s2).emit x =
          match s1.emit x with
          | .error e => .error e
          | .ok bs => runStage s2 bs := rfl
      rw [hcomp]
      cases h1 : s1.emit x with
      | error e => rfl
      | ok bs =>
          simp only
          rw [ih]
          cases h2 : runStage s2 bs with
          | error e =>
              rcases hord with h1inf | h2inf
              · obtain ⟨mid, hmid⟩ := runStage_infallible_ok s1 h1inf rest
                rw [hmid]
                simp only
                rw [runStage_append, h2]
              · obtain ⟨cs, hcs⟩ := runStage_infallible_ok s2 h2inf bs
                rw [hcs] at h2
                cases h2
          | ok cs =>
              cases hr : runStage s1 rest with
              | error e => rfl
              | ok mid =>
                  simp only
                  rw [runStage_append, h2]
/--
info: 'ZedVerify.CarrierCodecFusion.law_m6_codec_push_automaton_compose_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CarrierCodecFusion.law_m6_codec_push_automaton_compose_sound

/-- **Law M6 Terminal Sink Soundness (`Stage ▷ Sink`).** Folding emitted outputs
    directly in `runFusedSink` yields the exact same result or failure atom as
    materializing `runStage s xs` and folding afterwards. -/
theorem law_m6_fused_sink_sound {α β γ : Type} (s : CodecStage α β)
    (step : γ → β → γ) (xs : List α) (init : γ) :
    runFusedSink s step init xs =
      match runStage s xs with
      | .error e => .error e
      | .ok out => .ok (List.foldl step init out) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
      rw [runFusedSink, runStage]
      cases h : s.emit x with
      | error e => rfl
      | ok ys =>
          simp only
          rw [ih (List.foldl step init ys)]
          cases runStage s rest with
          | error e => rfl
          | ok out => simp [List.foldl_append]
/--
info: 'ZedVerify.CarrierCodecFusion.law_m6_fused_sink_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CarrierCodecFusion.law_m6_fused_sink_sound

/-- Associativity of Law M6 push-automaton composition `(s1 ▷ s2) ▷ s3 = s1 ▷ (s2 ▷ s3)`
    under error-order isolation. -/
theorem codec_stage_associativity {α β γ δ : Type}
    (s1 : CodecStage α β) (s2 : CodecStage β γ) (s3 : CodecStage γ δ)
    (h23 : s2.Infallible ∨ s3.Infallible) (a : α) :
    (composeStage (composeStage s1 s2) s3).emit a =
      (composeStage s1 (composeStage s2 s3)).emit a := by
  have hl : (composeStage (composeStage s1 s2) s3).emit a =
      match (composeStage s1 s2).emit a with
      | .error e => .error e
      | .ok cs => runStage s3 cs := rfl
  have hr : (composeStage s1 (composeStage s2 s3)).emit a =
      match s1.emit a with
      | .error e => .error e
      | .ok bs => runStage (composeStage s2 s3) bs := rfl
  have hm : (composeStage s1 s2).emit a =
      match s1.emit a with
      | .error e => .error e
      | .ok bs => runStage s2 bs := rfl
  rw [hl, hr, hm]
  cases h1 : s1.emit a with
  | error e => rfl
  | ok bs =>
      simp only
      exact (law_m6_codec_push_automaton_compose_sound s2 s3 bs h23).symm
/--
info: 'ZedVerify.CarrierCodecFusion.codec_stage_associativity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CarrierCodecFusion.codec_stage_associativity

/-- Left-to-right early-exit error-atom preservation: if `s1` fails on the head
    element `x` with error atom `e`, `composeStage s1 s2` immediately returns
    `.error e` without evaluating `s2` or trailing elements `xs`. -/
theorem codec_early_exit_error_order_preserved {α β γ : Type}
    (s1 : CodecStage α β) (s2 : CodecStage β γ) (x : α) (xs : List α) (e : Nat)
    (herr : s1.emit x = .error e) :
    runStage (composeStage s1 s2) (x :: xs) = .error e := by
  simp [runStage, composeStage, herr]
/--
info: 'ZedVerify.CarrierCodecFusion.codec_early_exit_error_order_preserved' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CarrierCodecFusion.codec_early_exit_error_order_preserved

/-- Canonical BLAKE3 `CarrierKind::tag` discriminant injectivity across all 7 carriers. -/
theorem carrier_kind_tag_injective (a b : CarrierKind) (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp [CarrierKind.tag] at h ⊢
/--
info: 'ZedVerify.CarrierCodecFusion.carrier_kind_tag_injective' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CarrierCodecFusion.carrier_kind_tag_injective

/-- Canonical BLAKE3 `StageRateKind::tag` discriminant injectivity across all 5 rates. -/
theorem stage_rate_tag_injective (a b : StageRateKind) (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp [StageRateKind.tag] at h ⊢
/--
info: 'ZedVerify.CarrierCodecFusion.stage_rate_tag_injective' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CarrierCodecFusion.stage_rate_tag_injective

/-- Layer-1 certificate invariant bundle mirroring `CarrierCodecFuseCert` checks. -/
structure CarrierCert where
  nonEmptyChain : Bool
  nonEscaping : Bool
  cryptosafeExcluded : Bool
  fuelInvariant : Bool
  acyclic : Bool
  errorOrderPreserved : Bool
  statelessNoAlias : Bool
  deriving Repr, DecidableEq

/-- Executable fail-closed Layer-1 verifier for `CarrierCert`. -/
def verifyCarrierCert (c : CarrierCert) : Bool :=
  c.nonEmptyChain && c.nonEscaping && c.cryptosafeExcluded && c.fuelInvariant
    && c.acyclic && c.errorOrderPreserved && c.statelessNoAlias

/-- Fail-closed certificate rejection: any escaping intermediate, stateful/aliasing
    violation, `@cryptosafe` violation, `@fuel` violation, or cycle rejects. -/
theorem verifyCarrierCert_rejects_violations (c : CarrierCert)
    (hbad : c.nonEscaping = false ∨ c.statelessNoAlias = false ∨ c.cryptosafeExcluded = false
      ∨ c.fuelInvariant = false ∨ c.acyclic = false) :
    verifyCarrierCert c = false := by
  unfold verifyCarrierCert
  rcases hbad with h | h | h | h | h <;> simp [h]
/--
info: 'ZedVerify.CarrierCodecFusion.verifyCarrierCert_rejects_violations' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CarrierCodecFusion.verifyCarrierCert_rejects_violations

/-- Concrete 2-stage byte-codec pipeline witness (`Stage_1` validates ASCII <= 127
    with `#badEncoding = 1`; `Stage_2` doubles each byte) + terminal sum sink. -/
def stageAsciiCheck : CodecStage Nat Nat where
  emit b := if b ≤ 127 then .ok [b] else .error 1

def stageDoubleByte : CodecStage Nat Nat where
  emit b := .ok [b, b]

theorem carrier_codec_witness_neg_controls :
    (runFusedSink (composeStage stageAsciiCheck stageDoubleByte) (· + ·) 0 [10, 20] = .ok 60) ∧
    (runFusedSink (composeStage stageAsciiCheck stageDoubleByte) (· + ·) 0 [10, 200, 5] = .error 1) ∧
    (verifyCarrierCert ⟨true, true, true, true, true, true, true⟩ = true) ∧
    (verifyCarrierCert ⟨true, false, true, true, true, true, true⟩ = false) ∧
    (verifyCarrierCert ⟨true, true, false, true, true, true, true⟩ = false) ∧
    (verifyCarrierCert ⟨true, true, true, true, true, true, false⟩ = false) := by
  refine ⟨by rfl, by rfl, by decide, by decide, by decide, by decide⟩
/--
info: 'ZedVerify.CarrierCodecFusion.carrier_codec_witness_neg_controls' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CarrierCodecFusion.carrier_codec_witness_neg_controls

end ZedVerify.CarrierCodecFusion
