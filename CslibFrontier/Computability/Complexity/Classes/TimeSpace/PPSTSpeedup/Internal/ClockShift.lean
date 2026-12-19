/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Nepomnjascii
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IntervalCount
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Tactic.EncLen

/-!
# Honest-time `Σ₄TIME` clocking and shifted input-window simulation

Internal foundation module for the PPST (1983) `Σ₄TIME` speedup:

* `Cslib.Complexity.PPST.SigmaFourWitness`, `Cslib.Complexity.PPST.encSigmaFourWitness`:
  four-block witness record and standard framed encoding.
* `Cslib.Complexity.PPST.mem_SigmaFourTIME_of_honest_time_le`: honest-time `Σ₄TIME` clocking
  instantiating `Cslib.Complexity.mem_SigmaKTIME_of_honest_time_le` at `k = 4`.
* `Cslib.Complexity.PPST.localIntervalStepData_shift_iff`: equivalence between a full-input
  `b`-step `LocalIntervalStepData` check and the shifted `3 * b`-bit input-window check.
* Shared linear-time `BigO` helpers for the PPST internal submodules.
-/

@[expose] public section

namespace Cslib.Complexity.PPST

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open Cslib.Complexity

/-! ### Part 1: Shared linear-time `BigO` helpers -/

/-- Weaken matching time and space bounds to input encoding length. -/
lemma inO_mono_len {α β : Type} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {T : α → ℕ} (hf : ComputableInOWithOutput f encIn encOut T T) (c : ℕ)
    (hT : ∀ x, T x ≤ c * ((encIn x).length + 1)) :
    ComputableInOWithOutput f encIn encOut
      (fun x => (encIn x).length) (fun x => (encIn x).length) :=
  hf.mono c hT hT

/-- Pair two linear-time/space `ComputableInOWithOutput` functions into a linear-time/space pair. -/
lemma inO_prod_linear {α β γ : Type} {f : α → β} {g : α → γ}
    {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (hf : ComputableInOWithOutput f encIn encB
      (fun x => (encIn x).length) (fun x => (encIn x).length))
    (hg : ComputableInOWithOutput g encIn encC
      (fun x => (encIn x).length) (fun x => (encIn x).length)) :
    ComputableInOWithOutput (fun x => (f x, g x)) encIn (encProd encB encC)
      (fun x => (encIn x).length) (fun x => (encIn x).length) :=
  inO_mono_len (hf.prod hg) 2 fun _ => by omega

/-! ### Part 2: Honest-time `Σ₄TIME` clocking -/

/-- The four alternating blocks `(u₁, w₂, u₃, w₄)` passed to a `Σ₄TIME` verifier. -/
structure SigmaFourWitness where
  /-- First existential witness block (`∃₁`). -/
  u₁ : List Bool
  /-- First universal challenge block (`∀₂`). -/
  w₂ : List Bool
  /-- Second existential witness block (`∃₃`). -/
  u₃ : List Bool
  /-- Second universal challenge block (`∀₄`). -/
  w₄ : List Bool

/-- Standard framed encoding of a four-block `Σ₄TIME` witness. -/
enc_structure encSigmaFourWitness : SigmaFourWitness where
  u₁ : encBits,
  w₂ : encBits,
  u₃ : encBits,
  w₄ : encBits

/-- Exact bit-length of `encSigmaFourWitness`. -/
lemma length_encSigmaFourWitness (w : SigmaFourWitness) :
    (encSigmaFourWitness w).length =
      2 * w.u₁.length + 1 + (2 * w.w₂.length + 1 + (2 * w.u₃.length + 1 + w.w₄.length)) := by
  simp only [encSigmaFourWitness_apply, length_encProd, encBits_apply]

private def unpackSigmaFour (w : List Bool) : SigmaFourWitness :=
  let L := w.length / 4
  let r₁ := w.drop L
  let r₂ := r₁.drop L
  ⟨undelimit (w.take L), r₁.take L, undelimit (r₂.take L), r₂.drop L⟩

private lemma unpackSigmaFour_blocks {b₁ b₂ b₃ b₄ : List Bool} {L : ℕ}
    (h₁ : b₁.length = L) (h₂ : b₂.length = L) (h₃ : b₃.length = L) (h₄ : b₄.length = L) :
    unpackSigmaFour (b₁ ++ (b₂ ++ (b₃ ++ b₄))) = ⟨undelimit b₁, b₂, undelimit b₃, b₄⟩ := by
  have hlen : (b₁ ++ (b₂ ++ (b₃ ++ b₄))).length / 4 = L := by
    simp only [List.length_append, h₁, h₂, h₃, h₄]
    omega
  simp only [unpackSigmaFour, hlen, List.take_left' h₁, List.drop_left' h₁,
    List.take_left' h₂, List.drop_left' h₂, List.take_left' h₃, List.drop_left' h₃]

private lemma unpackSigmaFour_inO {α : Type} (enc : α ↪ List Bool) :
    ComputableInOWithOutput (fun x : α × List Bool => (x.1, unpackSigmaFour x.2))
      (encProd enc encBits) (encProd enc encSigmaFourWitness)
      (fun x => (encProd enc encBits x).length) (fun x => (encProd enc encBits x).length) := by
  have hw := ComputableInOWithOutput.snd enc encBits
  have hL := (ComputableInOWithOutput.bitsLengthDivConst (by decide : 0 < 4)).comp_linear hw
  have hr₁ := inO_mono_len (hw.bitsDrop' hL) 2 fun _ => by omega
  have hr₂ := inO_mono_len (hr₁.bitsDrop' hL) 2 fun _ => by omega
  have hwit := (inO_mono_len ((hw.bitsTake' hL).undelimit'.prod
      ((hr₁.bitsTake' hL).prod (((hr₂.bitsTake' hL).undelimit').prod (hr₂.bitsDrop' hL)))) 8
    fun _ => by omega).of_enc_eq
      (g := fun x => unpackSigmaFour x.2) (encC := encSigmaFourWitness) fun _ => by
        simp only [encSigmaFourWitness_apply, encSigmaFourWitnessFields, unpackSigmaFour,
          Function.comp_apply]
  exact inO_prod_linear (ComputableInOWithOutput.fst enc encBits) hwit

private lemma framePad_of_le (u : List Bool) {K t L : ℕ}
    (hu : u.length ≤ K * t + K) (hL : (2 * K + 3) * t + (2 * K + 3) ≤ L) :
    let b := delimit u ++ List.replicate (L - (delimit u).length) false
    b.length = L ∧ undelimit b = u := by
  have h2u : 2 * u.length + 1 ≤ L := by nlinarith
  have hdel : (delimit u).length ≤ L := by enc_len
  exact ⟨by rw [List.length_append, List.length_replicate, Nat.add_sub_cancel' hdel],
    undelimit_delimit_append u _⟩

/-- Membership in `SigmaKTIME 4 enc t` from a deterministic verifier `V` whose runtime is bounded
only on *honest* existential witnesses `(u₁, u₃)`. The existential blocks are framed inside their
length-`L` slots while the universal blocks are raw length-`L` words. Instantiates
`Cslib.Complexity.mem_SigmaKTIME_of_honest_time_le` at `k = 4`. -/
theorem mem_SigmaFourTIME_of_honest_time_le {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {t : ℕ → ℕ}
    {V : α × SigmaFourWitness → Bool} {T S : α × SigmaFourWitness → ℕ} {K : ℕ}
    (hV : ComputableInOWithOutput V (encProd enc encSigmaFourWitness) encBool T S)
    (hcomplete : ∀ a ∈ A, ∃ u₁ : List Bool,
      u₁.length ≤ K * t (enc a).length + K ∧
      ∀ w₂ : List Bool, ∃ u₃ : List Bool,
        u₃.length ≤ K * t (enc a).length + K ∧
        (∀ w₄ : List Bool, V (a, ⟨u₁, w₂, u₃, w₄⟩) = true) ∧
        ∀ w₄ : List Bool,
          T (a, ⟨u₁, w₂, u₃, w₄⟩) ≤
            K * ((enc a).length + t (enc a).length + w₂.length + w₄.length + 1))
    (hsound : ∀ a L (u₁ : List Bool),
      K * t (enc a).length + K + 1 ≤ L → u₁.length ≤ L →
      (∀ w₂ : List Bool, w₂.length = L →
        ∃ u₃ : List Bool, u₃.length ≤ L ∧
          ∀ w₄ : List Bool, w₄.length = L → V (a, ⟨u₁, w₂, u₃, w₄⟩) = true) →
      a ∈ A) :
    A ∈ SigmaKTIME 4 enc t := by
  refine mem_SigmaKTIME_of_honest_time_le (k := 4) (by decide) (c := 2 * K + 3) (K := K + 1)
    (hV.comp (unpackSigmaFour_inO enc)) (fun a haA L hL => ?_) (fun a L hL hAlt => ?_)
  · simp only [show List.replicate 4 L = [L, L, L, L] from rfl,
      alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil]
    obtain ⟨u₁, hu₁_len, hu₁_ok⟩ := hcomplete a haA
    obtain ⟨hb₁_len, hb₁_unf⟩ := framePad_of_le u₁ hu₁_len hL
    refine ⟨_, hb₁_len, fun b₂ hb₂_len => ?_⟩
    obtain ⟨u₃, hu₃_len, hu₃_ok, hu₃_time⟩ := hu₁_ok b₂
    obtain ⟨hb₃_len, hb₃_unf⟩ := framePad_of_le u₃ hu₃_len hL
    refine ⟨_, hb₃_len, fun b₄ hb₄_len => ?_⟩
    set b₁ := delimit u₁ ++ List.replicate (L - (delimit u₁).length) false
    set b₃ := delimit u₃ ++ List.replicate (L - (delimit u₃).length) false
    set w := b₁ ++ (b₂ ++ (b₃ ++ b₄))
    have hunp : unpackSigmaFour w = ⟨u₁, b₂, u₃, b₄⟩ := by
      rw [unpackSigmaFour_blocks hb₁_len hb₂_len hb₃_len hb₄_len, hb₁_unf, hb₃_unf]
    simp only [Function.comp_apply, hunp]
    refine ⟨hu₃_ok b₄, ?_⟩
    have heRaw_len : (encProd enc encBits (a, w)).length = 2 * (enc a).length + 1 + 4 * L := by
      enc_len [w, hb₁_len, hb₂_len, hb₃_len, hb₄_len]
    have := hu₃_time b₄
    nlinarith
  · simp only [show List.replicate 4 L = [L, L, L, L] from rfl,
      alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil] at hAlt
    obtain ⟨b₁, hb₁_len, hall₂⟩ := hAlt
    refine hsound a L (undelimit b₁) (by nlinarith)
      ((length_undelimit_le b₁).trans_eq hb₁_len) fun b₂ hb₂_len => ?_
    obtain ⟨b₃, hb₃_len, hall₄⟩ := hall₂ b₂ hb₂_len
    refine ⟨undelimit b₃, (length_undelimit_le b₃).trans_eq hb₃_len, fun b₄ hb₄_len => ?_⟩
    simpa only [Function.comp_apply,
      unpackSigmaFour_blocks hb₁_len hb₂_len hb₃_len hb₄_len] using hall₄ b₄ hb₄_len

/-! ### Part 3: Shifted `3 * b`-bit input window -/

private theorem inputAt_drop_take {x : List Bool} {base m p : ℕ}
    (h1 : 0 < base → 1 ≤ p) (h2 : base + m < x.length → p ≤ m) :
    inputAt ((x.drop base).take m) p = inputAt x (p + base) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hb0 : base = 0 := by_contra fun h => absurd (h1 (Nat.pos_of_ne_zero h)) (by omega)
    subst hb0
    rfl
  · simp only [inputAt, Nat.ne_of_gt hp, ↓reduceIte, show p + base ≠ 0 by omega,
      show p + base - 1 = base + (p - 1) by omega]
    by_cases hlt : p - 1 < m
    · rw [List.getElem?_take_of_lt hlt, List.getElem?_drop]
    · have hge : x.length ≤ base + m :=
        by_contra fun hc => absurd (h2 (Nat.lt_of_not_ge hc)) (by omega)
      rw [List.getElem?_eq_none (by simp only [List.length_take, List.length_drop]
                                    omega),
        List.getElem?_eq_none (by omega)]

private theorem moveInputPosNat_shift {x : List Bool} {base m p : ℕ} (dir : SignType)
    (hbase_le : base ≤ x.length) (hp_le : p ≤ ((x.drop base).take m).length + 1)
    (h1 : 0 < base → 1 ≤ p) (h2 : base + m < x.length → p ≤ m) :
    moveInputPosNat ((x.drop base).take m).length p dir + base =
      moveInputPosNat x.length (p + base) dir := by
  simp only [List.length_take, List.length_drop] at hp_le ⊢
  cases dir <;> simp only [moveInputPosNat,
    show ((SignType.zero : SignType) : ℤ) = 0 from rfl,
    show ((SignType.neg : SignType) : ℤ) = -1 from rfl,
    show ((SignType.pos : SignType) : ℤ) = 1 from rfl]
  · omega
  · rcases Nat.eq_zero_or_pos base with rfl | hbpos
    · omega
    · have := h1 hbpos
      omega
  · by_cases hbm : base + m < x.length
    · have := h2 hbm
      omega
    · omega

private lemma moveInputPosNat_bounds (n p : ℕ) (hp : p ≤ n + 1) (d : SignType) :
    moveInputPosNat n p d ≤ n + 1 ∧ p - 1 ≤ moveInputPosNat n p d ∧
      moveInputPosNat n p d ≤ p + 1 := by
  cases d <;> simp only [moveInputPosNat,
    show ((SignType.zero : SignType) : ℤ) = 0 from rfl,
    show ((SignType.neg : SignType) : ℤ) = -1 from rfl,
    show ((SignType.pos : SignType) : ℤ) = 1 from rfl] <;> omega

private theorem localRun_shift {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (x : List Bool) (base m : ℕ)
    (hbase_le : base ≤ x.length) (coins : List Bool) (lW lO : LocalCfg k State)
    (hst : lW.state = lO.state) (hpos : lW.inputPos + base = lO.inputPos)
    (hwt : lW.workTapes = lO.workTapes) (hwp : lW.workTapePos = lO.workTapePos)
    (htr : lW.track = lO.track)
    (hple : lW.inputPos ≤ ((x.drop base).take m).length + 1)
    (hleft : 0 < base → coins.length ≤ lW.inputPos)
    (hright : base + m < x.length → lW.inputPos + coins.length ≤ m + 1) :
    let rW := machine.localRun ((x.drop base).take m) coins lW
    let rO := machine.localRun x coins lO
    rW.state = rO.state ∧ rW.inputPos + base = rO.inputPos ∧
      rW.workTapes = rO.workTapes ∧ rW.workTapePos = rO.workTapePos ∧ rW.track = rO.track := by
  induction coins generalizing lW lO with
  | nil => exact ⟨hst, hpos, hwt, hwp, htr⟩
  | cons bit rest ih =>
    simp only [List.length_cons] at hleft hright
    have h1 (hb : 0 < base) : 1 ≤ lW.inputPos :=
      (Nat.succ_le_succ (Nat.zero_le _)).trans (hleft hb)
    have h2 (hbm : base + m < x.length) : lW.inputPos ≤ m := by
      have := hright hbm
      omega
    have hsym : inputAt ((x.drop base).take m) lW.inputPos = inputAt x lO.inputPos :=
      hpos ▸ inputAt_drop_take h1 h2
    have hbd := moveInputPosNat_bounds ((x.drop base).take m).length lW.inputPos hple
      (machine.coinAction lW.state (inputAt ((x.drop base).take m) lW.inputPos)
        (fun h => (lW.workTapes h).head) bit).inputTape
    refine ih _ _ (by simp only [localCoinStep, hst, hsym, hwt])
      (by
        simp only [localCoinStep, hst, hsym, hwt, ← hpos]
        exact moveInputPosNat_shift _ hbase_le hple h1 h2)
      (funext fun h => by simp only [localCoinStep, hst, hsym, hwt])
      (funext fun h => by simp only [localCoinStep, hst, hsym, hwt, hwp])
      (by simp only [localCoinStep, hst, hsym, hwt, htr])
      hbd.1
      (fun hb => by
        have := hleft hb
        change rest.length ≤ moveInputPosNat _ _ _
        omega)
      (fun hbm => by
        have := hright hbm
        change moveInputPosNat _ _ _ + rest.length ≤ m + 1
        omega)

private lemma shift_base_spec {b xlen off : ℕ} {J₀ : ℤ}
    (hb : 0 < b) (hoff : off < b) (hlo : -1 ≤ (b : ℤ) * J₀ + off)
    (hhi : (b : ℤ) * J₀ + off ≤ xlen) :
    let base : ℕ := ((b : ℤ) * (J₀ - 1)).toNat
    let J' : ℤ := min J₀ 1
    (b : ℤ) * J' + (base : ℤ) = (b : ℤ) * J₀ ∧ base ≤ xlen ∧
      -1 ≤ (b : ℤ) * J' + off ∧ (b : ℤ) * J' + off ≤ min (3 * b) (xlen - base) ∧
      (0 < base → J' = 1) := by
  intro base J'
  rcases le_or_gt J₀ 1 with hJ | hJ
  · have hb0 : base = 0 := Int.toNat_of_nonpos (by nlinarith)
    have hJ' : J' = J₀ := min_eq_left hJ
    have hmul : (b : ℤ) * J₀ ≤ b := by nlinarith
    rw [hJ', hb0]
    exact ⟨by simp, by omega, hlo, by omega, fun _ => by omega⟩
  · have hb_eq : (base : ℤ) = (b : ℤ) * (J₀ - 1) := Int.toNat_of_nonneg (by nlinarith)
    have hJ' : J' = 1 := min_eq_right (by omega)
    have hsub : (base : ℤ) = (b : ℤ) * J₀ - b := by nlinarith
    rw [hJ']
    exact ⟨by omega, by omega, by omega, by omega, fun _ => rfl⟩

/-- **Shifted input-window equivalence:** restricting a `≤ b`-step `LocalIntervalStepData` to the
`3 * b`-bit input window `(x.drop base).take (3 * b)` (with `base = (b * (J none - 1)).toNat` and
`J_shift = Function.update J none (min (J none) 1)`) is equivalent to the full-input interval
condition whenever the entering input head lies on `x` (or its boundary markers). -/
theorem localIntervalStepData_shift_iff {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) {b : ℕ} (hb : 0 < b) (x : List Bool)
    (J : Option (Fin k) → ℤ) (δ : Option (Fin k) → SignType)
    (cIn : ControlData k State) (wIn : Fin k → List (Option Bool))
    (cOut : ControlData k State) (wOut : Fin k → List (Option Bool))
    {coins : List Bool} (hcoins : coins.length ≤ b) (hoff : cIn.offsets none < b)
    (hin_lo : -1 ≤ (b : ℤ) * J none + cIn.offsets none)
    (hin_hi : (b : ℤ) * J none + cIn.offsets none ≤ x.length) :
    let base : ℕ := ((b : ℤ) * (J none - 1)).toNat
    let x_win : List Bool := (x.drop base).take (3 * b)
    let J_shift : Option (Fin k) → ℤ := Function.update J none (min (J none) 1)
    machine.LocalIntervalStepData b x_win J_shift δ cIn wIn cOut wOut coins ↔
      machine.LocalIntervalStepData b x J δ cIn wIn cOut wOut coins := by
  intro base x_win J_shift
  obtain ⟨hbase_add', hbase_le, hcoordW_lo', hcoordW_hi', hpos_J'⟩ :=
    shift_base_spec hb hoff hin_lo hin_hi
  have hJs_none : J_shift none = min (J none) 1 := Function.update_self none _ J
  have hbase_add : (b : ℤ) * J_shift none + (base : ℤ) = (b : ℤ) * J none := hJs_none ▸ hbase_add'
  have hcoordW_lo : -1 ≤ (b : ℤ) * J_shift none + cIn.offsets none := hJs_none ▸ hcoordW_lo'
  have hcoordW_hi : (b : ℤ) * J_shift none + cIn.offsets none ≤ x_win.length := by
    simpa only [x_win, List.length_take, List.length_drop, hJs_none] using hcoordW_hi'
  have hcoordW_le : (b : ℤ) * J_shift none + cIn.offsets none ≤ 2 * b - 1 := by
    have : J_shift none ≤ 1 := hJs_none ▸ min_le_right _ _
    nlinarith
  let lW := localStartData b x_win J_shift cIn wIn
  let lO := localStartData b x J cIn wIn
  have hposOf (y : List Bool) (J' : Option (Fin k) → ℤ)
      (hlo : -1 ≤ (b : ℤ) * J' none + cIn.offsets none)
      (hhi : (b : ℤ) * J' none + cIn.offsets none ≤ y.length) :
      (localStartData b y J' cIn wIn).inputPos =
        ((b : ℤ) * J' none + cIn.offsets none + 1).toNat := by
    simp only [localStartData, inputPosOfCoord]
    rw [dite_eq_left (by omega)]
  have hlW_pos : lW.inputPos = _ := hposOf x_win J_shift hcoordW_lo hcoordW_hi
  have hlO_pos : lO.inputPos = _ := hposOf x J hin_lo hin_hi
  have hwp : lW.workTapePos = lO.workTapePos := funext fun h => by
    simp only [lW, lO, localStartData, J_shift, Function.update_of_ne (Option.some_ne_none h)]
  obtain ⟨hst, hpos, hwt', hwp', htr⟩ :=
    localRun_shift machine x base (3 * b) hbase_le coins lW lO rfl (by omega) rfl hwp rfl
      (by
        dsimp only [x_win] at hcoordW_hi
        omega)
      (fun hbpos => by
        rw [hlW_pos, hJs_none, hpos_J' hbpos]
        omega)
      (fun _ => by omega)
  have hcoord_eq (head : Option (Fin k)) :
      ((machine.localRun ((x.drop base).take (3 * b)) coins lW).headCoord head =
        (b : ℤ) * (J_shift head + δ head) + cOut.offsets head) ↔
      ((machine.localRun x coins lO).headCoord head =
        (b : ℤ) * (J head + δ head) + cOut.offsets head) := by
    cases head with
    | none =>
      simp only [LocalCfg.headCoord]
      have hpos_z : ((machine.localRun x coins lO).inputPos : ℤ) =
          ((machine.localRun ((x.drop base).take (3 * b)) coins lW).inputPos : ℤ) + (base : ℤ) := by
        exact_mod_cast hpos.symm
      rw [hpos_z, mul_add, mul_add]
      constructor <;> intro h <;> omega
    | some h =>
      simp only [LocalCfg.headCoord, hwp', J_shift, Function.update_of_ne (Option.some_ne_none h)]
  simp only [LocalIntervalStepData, x_win, lW, lO] at hst htr hwt' hwp' hcoord_eq ⊢
  rw [hst, htr]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr (forall_congr' fun head => and_congr_right fun _ => hcoord_eq head)
      (forall_congr' fun h => by
        simp only [LocalCfg.windowCellsAt, hwt', hwp', J_shift,
          Function.update_of_ne (Option.some_ne_none h)])

end Cslib.Complexity.PPST
