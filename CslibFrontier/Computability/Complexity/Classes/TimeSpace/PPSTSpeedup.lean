/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Nepomnjascii
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSegregator
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Tape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Window
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ChoiceTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.BlockNetwork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IntervalCount.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# The PPST (1983) `Σ₄TIME` speedup for deterministic multitape Turing machines

Formalizes the `Σ₄TIME` deterministic speedup theorem of
[Paul, Pippenger, Szemerédi, and Trotter, FOCS 1983][PaulPippengerSzemerediTrotter1983]:
every deterministic multitape Turing machine running in time `t(n)` can be simulated in
four-quantifier alternating time `O(n + t(n) / (Nat.logStar (t n) + 1))`:

* `Cslib.Complexity.PPST.DTIME_subset_SigmaFourTIME_div_logStar`:
  `DTIME encBits t ⊆ SigmaKTIME 4 encBits (fun n => n + t n / (Nat.logStar (t n) + 1))`.
* `Cslib.Complexity.PPST.DTIME_mul_logStar_subset_SigmaFourTIME_id`:
  `DTIME encBits (fun n => n * (Nat.logStar n + 1)) ⊆ SigmaKTIME 4 encBits id`.

## Architecture

1. **Honest-time `Σ₄TIME` clocking (`mem_SigmaFourTIME_of_honest_time_le`):** splits the four
   alternating blocks of length `L` via
   `Turing.MultiTapeTM.ComputableInOWithOutput.bitsLengthDivConst`,
   unframes the two existential blocks `u₁, u₃`, and instantiates
   `Cslib.Complexity.mem_SigmaKTIME_of_honest_time_le` at `k = 4`, so dishonest witnesses
   exceeding the linear clock are truncated while preserving soundness.
2. **Shifted input-window simulation (`localIntervalStepData_shift_iff`):** restricts a `b`-step
   HPV interval replay (`Turing.MultiTapePTM.LocalIntervalStepData`) to the `3 * b`-bit slice
   `(x.drop base).take (3 * b)` of the input tape around `b * J none`, allowing
   `computableInPolyTime_localIntervalStepData` to run in time
   `poly(b + log q)` independent of `|x|`.
3. **`∃₁ ∀₂ ∃₃ ∀₄` segregator verifier (`ppstVerifier`):**
   - `∃₁` (`u₁`): guesses `(b, σ, J_idx, J_views)` with `b = (Nat.size T + 1) ^ D_b`,
     `q = ⌈T / b⌉`, and a segregator `J` of `scheduleMultiPushdownGraph σ` (`#J = O(q / log* q)`).
   - `∀₂` (`w₂`): picks an index `idx_J` selecting an epoch `v = J_idx[idx_J]`.
   - `∃₃` (`u₃`): guesses `(A_idx, A_views)` for the `J`-avoiding ancestor cone
     `ancestorsAvoiding (scheduleMultiPushdownGraph σ) J v` (`#A = O(q / log* q)`).
   - `∀₄` (`w₄`): picks an index `idx_A` selecting an epoch `u = A_idx[idx_A] ≤ v`, scans `σ` in
     `O(|σ| + q · polylog q)` time via `ComputableInOWithOutput.streamFold_pair_final` to compute
     `scheduleBlock σ u`,
     `σ u`, and all `3 * k` providers `prevSlot σ u h d`, fetches the `O_k(1)` provider views in
     linear time via `dropUnary` + `headD'`, extracts the `3 * b`-bit input slice in linear time,
     and verifies the single `b`-step interval via `computableInPolyTime_localIntervalStepData`.

## References

* [W. J. Paul, N. Pippenger, E. Szemerédi, W. T. Trotter, *On Determinism Versus Non-Determinism
  and Related Problems*, FOCS 1983][PaulPippengerSzemerediTrotter1983]
* [J. Hopcroft, W. Paul, L. Valiant, *On Time Versus Space*][HopcroftPaulValiant1977]
-/

public section

namespace Cslib.Complexity.PPST

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open _root_.Turing.MultiTapeNTM.ChoiceTable
open Finset Cslib.Complexity Cslib.Complexity.HPV Cslib.Turing

/-! ### Part 1: Honest-time `Σ₄TIME` clocking -/

/-- The four alternating blocks `(u₁, w₂, u₃, w₄)` passed to a `Σ₄TIME` verifier. -/
private structure SigmaFourWitness where
  /-- First existential witness block (`∃₁`). -/
  u₁ : List Bool
  /-- First universal challenge block (`∀₂`). -/
  w₂ : List Bool
  /-- Second existential witness block (`∃₃`). -/
  u₃ : List Bool
  /-- Second universal challenge block (`∀₄`). -/
  w₄ : List Bool

/-- Standard framed encoding of a four-block `Σ₄TIME` witness. -/
private enc_structure encSigmaFourWitness : SigmaFourWitness where
  u₁ : encBits,
  w₂ : encBits,
  u₃ : encBits,
  w₄ : encBits

private lemma length_encSigmaFourWitness (w : SigmaFourWitness) :
    (encSigmaFourWitness w).length =
      2 * w.u₁.length + 1 + (2 * w.w₂.length + 1 + (2 * w.u₃.length + 1 + w.w₄.length)) := by
  simp only [encSigmaFourWitness_apply, length_encProd, encBits_apply]

private theorem ofBits_append_replicate_false (n m : ℕ) :
    ofBits (encNat n ++ List.replicate m false) = n := by
  have hrep : (List.replicate m false).foldr Nat.bit 0 = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  rw [ofBits, List.foldr_append, hrep]
  exact Nat.foldr_bit_bits n

private lemma framePad_spec (u : List Bool) {L : ℕ} (h : (delimit u).length ≤ L) :
    let b := delimit u ++ List.replicate (L - (delimit u).length) false
    b.length = L ∧ undelimit b = u :=
  ⟨by rw [List.length_append, List.length_replicate, Nat.add_sub_cancel' h],
   undelimit_delimit_append u _⟩

/-- Membership in `SigmaKTIME 4 enc t` from a deterministic verifier `V` whose runtime is bounded
only on *honest* existential witnesses `(u₁, u₃)`. The existential blocks are framed inside their
length-`L` slots while the universal blocks are raw length-`L` words; instantiates
`Cslib.Complexity.mem_SigmaKTIME_of_honest_time_le` at `k = 4`. -/
private theorem mem_SigmaFourTIME_of_honest_time_le {α : Type} {enc : α ↪ List Bool}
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
  have hw := ComputableInOWithOutput.snd enc encBits
  have hL := (ComputableInOWithOutput.bitsLengthDivConst (by decide : 0 < 4)).comp_linear hw
  have hr₁ := (hw.bitsDrop' hL).mono (T' := fun x => (encProd enc encBits x).length)
    (S' := fun x => (encProd enc encBits x).length) 2 (fun _ => by omega) (fun _ => by omega)
  have hr₂ := (hr₁.bitsDrop' hL).mono (T' := fun x => (encProd enc encBits x).length)
    (S' := fun x => (encProd enc encBits x).length) 2 (fun _ => by omega) (fun _ => by omega)
  let unpack (w : List Bool) : SigmaFourWitness :=
    let L := w.length / 4
    let r₁ := w.drop L
    let r₂ := r₁.drop L
    ⟨undelimit (w.take L), r₁.take L, undelimit (r₂.take L), r₂.drop L⟩
  have hwitRaw := (((hw.bitsTake' hL).undelimit'.prod
      ((hr₁.bitsTake' hL).prod (((hr₂.bitsTake' hL).undelimit').prod (hr₂.bitsDrop' hL)))).mono
    (T' := fun x => (encProd enc encBits x).length)
    (S' := fun x => (encProd enc encBits x).length) 8
    (fun _ => by omega) (fun _ => by omega))
  have hwit := hwitRaw.of_enc_eq (g := fun x => unpack x.2) (encC := encSigmaFourWitness)
    fun _ => by
      simp only [encSigmaFourWitness_apply, encSigmaFourWitnessFields, unpack, Function.comp_apply]
  have hparse :
    ComputableInOWithOutput (fun x : α × List Bool => (x.1, unpack x.2)) (encProd enc encBits)
      (encProd enc encSigmaFourWitness) (fun x => (encProd enc encBits x).length)
      (fun x => (encProd enc encBits x).length) :=
    ((ComputableInOWithOutput.fst enc encBits).prod hwit).mono 2
      (fun _ => by omega) (fun _ => by omega)
  have hunpack_blocks (b₁ b₂ b₃ b₄ : List Bool) (L : ℕ)
      (h₁ : b₁.length = L) (h₂ : b₂.length = L) (h₃ : b₃.length = L) (h₄ : b₄.length = L) :
      unpack (b₁ ++ (b₂ ++ (b₃ ++ b₄))) = ⟨undelimit b₁, b₂, undelimit b₃, b₄⟩ := by
    have hlen : (b₁ ++ (b₂ ++ (b₃ ++ b₄))).length / 4 = L := by
      simp only [List.length_append, h₁, h₂, h₃, h₄]
      omega
    simp only [unpack, hlen, List.take_left' h₁, List.drop_left' h₁,
      List.take_left' h₂, List.drop_left' h₂, List.take_left' h₃, List.drop_left' h₃]
  refine mem_SigmaKTIME_of_honest_time_le (k := 4) (by decide) (c := 2 * K + 3) (K := K + 1)
    (hV.comp hparse) (fun a haA L hL => ?_) (fun a L hL hAlt => ?_)
  · simp only [show List.replicate 4 L = [L, L, L, L] from rfl,
      alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil]
    obtain ⟨u₁, hu₁_len, hu₁_ok⟩ := hcomplete a haA
    have hLexp : (2 * K + 3) * t (enc a).length =
        2 * (K * t (enc a).length) + 3 * t (enc a).length := by ring
    have hdel₁ : (delimit u₁).length ≤ L := by
      rw [length_delimit]
      omega
    obtain ⟨hb₁_len, hb₁_unf⟩ := framePad_spec u₁ hdel₁
    refine ⟨_, hb₁_len, fun b₂ hb₂_len => ?_⟩
    obtain ⟨u₃, hu₃_len, hu₃_ok, hu₃_time⟩ := hu₁_ok b₂
    have hdel₃ : (delimit u₃).length ≤ L := by
      rw [length_delimit]
      omega
    obtain ⟨hb₃_len, hb₃_unf⟩ := framePad_spec u₃ hdel₃
    refine ⟨_, hb₃_len, fun b₄ hb₄_len => ?_⟩
    set b₁ := delimit u₁ ++ List.replicate (L - (delimit u₁).length) false
    set b₃ := delimit u₃ ++ List.replicate (L - (delimit u₃).length) false
    set w := b₁ ++ (b₂ ++ (b₃ ++ b₄))
    have hunp : unpack w = ⟨u₁, b₂, u₃, b₄⟩ := by
      rw [hunpack_blocks b₁ b₂ b₃ b₄ L hb₁_len hb₂_len hb₃_len hb₄_len, hb₁_unf, hb₃_unf]
    simp only [Function.comp_apply, hunp]
    refine ⟨hu₃_ok b₄, ?_⟩
    have heRaw_len : (encProd enc encBits (a, w)).length = 2 * (enc a).length + 1 + 4 * L := by
      enc_len [w, hb₁_len, hb₂_len, hb₃_len, hb₄_len]
    have ht_le : t (enc a).length ≤ L :=
      (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * K + 3)).trans hL)
    have hT_le : T (a, ⟨u₁, b₂, u₃, b₄⟩) ≤ K * ((encProd enc encBits (a, w)).length + 1) :=
      (hu₃_time b₄).trans (Nat.mul_le_mul_left K (by omega))
    have hgoal : (K + 1) * (encProd enc encBits (a, w)).length + (K + 1) =
        K * ((encProd enc encBits (a, w)).length + 1) +
          ((encProd enc encBits (a, w)).length + 1) := by
      ring
    omega
  · simp only [show List.replicate 4 L = [L, L, L, L] from rfl,
      alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil] at hAlt
    obtain ⟨b₁, hb₁_len, hall₂⟩ := hAlt
    have hKt_le : K * t (enc a).length + K + 1 ≤ L := by
      have hexp : (2 * K + 3) * t (enc a).length =
          2 * (K * t (enc a).length) + 3 * t (enc a).length := by ring
      omega
    refine hsound a L (undelimit b₁) hKt_le
      ((length_undelimit_le b₁).trans_eq hb₁_len) fun b₂ hb₂_len => ?_
    obtain ⟨b₃, hb₃_len, hall₄⟩ := hall₂ b₂ hb₂_len
    refine ⟨undelimit b₃, (length_undelimit_le b₃).trans_eq hb₃_len, fun b₄ hb₄_len => ?_⟩
    simpa only [Function.comp_apply,
      hunpack_blocks b₁ b₂ b₃ b₄ L hb₁_len hb₂_len hb₃_len hb₄_len] using hall₄ b₄ hb₄_len

/-! ### Part 2: Shifted `3 * b`-bit input window -/

private theorem inputAt_drop_take {x : List Bool} {base m p : ℕ}
    (h1 : 0 < base → 1 ≤ p)
    (h2 : base + m < x.length → p ≤ m) :
    inputAt ((x.drop base).take m) p = inputAt x (p + base) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hb0 : base = 0 := by by_contra h; have := h1 (Nat.pos_of_ne_zero h); omega
    subst hb0
    rfl
  · simp only [inputAt, Nat.ne_of_gt hp, ↓reduceIte, show p + base ≠ 0 by omega,
      show p + base - 1 = base + (p - 1) by omega]
    by_cases hlt : p - 1 < m
    · rw [List.getElem?_take_of_lt hlt, List.getElem?_drop]
    · have hge : x.length ≤ base + m := by
        by_contra hc; push Not at hc; have := h2 hc; omega
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

private theorem moveInputPosNat_shift {x : List Bool} {base m p : ℕ} (dir : SignType)
    (hbase_le : base ≤ x.length)
    (hp_le : p ≤ ((x.drop base).take m).length + 1)
    (h1 : 0 < base → 1 ≤ p)
    (h2 : base + m < x.length → p ≤ m) :
    moveInputPosNat ((x.drop base).take m).length p dir + base =
      moveInputPosNat x.length (p + base) dir := by
  have hlen : ((x.drop base).take m).length = min m (x.length - base) := by
    simp only [List.length_take, List.length_drop]
  have hp_le' : p ≤ min m (x.length - base) + 1 := hlen ▸ hp_le
  cases dir
  · -- `SignType.zero`
    simp only [moveInputPosNat, hlen, show ((SignType.zero : SignType) : ℤ) = 0 from rfl]
    omega
  · -- `SignType.neg`
    simp only [moveInputPosNat, hlen, show ((SignType.neg : SignType) : ℤ) = -1 from rfl]
    rcases Nat.eq_zero_or_pos base with rfl | hbpos
    · omega
    · have := h1 hbpos; omega
  · -- `SignType.pos`
    simp only [moveInputPosNat, hlen, show ((SignType.pos : SignType) : ℤ) = 1 from rfl]
    by_cases hbm : base + m < x.length
    · have hp_m := h2 hbm
      rw [Nat.min_eq_left (by omega)] at hp_le' ⊢
      omega
    · rw [Nat.min_eq_right (by omega)] at hp_le' ⊢
      omega

private lemma moveInputPosNat_bounds (n p : ℕ) (hp : p ≤ n + 1) (d : SignType) :
    moveInputPosNat n p d ≤ n + 1 ∧ p - 1 ≤ moveInputPosNat n p d ∧
      moveInputPosNat n p d ≤ p + 1 := by
  cases d <;> simp only [moveInputPosNat,
    show ((SignType.zero : SignType) : ℤ) = 0 from rfl,
    show ((SignType.neg : SignType) : ℤ) = -1 from rfl,
    show ((SignType.pos : SignType) : ℤ) = 1 from rfl] <;> omega

private theorem localRun_shift {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (x : List Bool) (base m : ℕ)
    (hbase_le : base ≤ x.length) (coins : List Bool)
    (lW lO : LocalCfg k State)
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
    have h1 : 0 < base → 1 ≤ lW.inputPos := fun hb =>
      Nat.succ_le_of_lt ((Nat.succ_pos rest.length).trans_le (hleft hb))
    have h2 : base + m < x.length → lW.inputPos ≤ m := fun hbm => by
      have := hright hbm
      simp only [List.length_cons] at this
      omega
    have hsym : inputAt ((x.drop base).take m) lW.inputPos = inputAt x lO.inputPos :=
      hpos ▸ inputAt_drop_take h1 h2
    have hact : machine.coinAction lW.state (inputAt ((x.drop base).take m) lW.inputPos)
          (fun h => (lW.workTapes h).head) bit =
        machine.coinAction lO.state (inputAt x lO.inputPos)
          (fun h => (lO.workTapes h).head) bit := by
      rw [hst, hsym, hwt]
    set a := machine.coinAction lW.state (inputAt ((x.drop base).take m) lW.inputPos)
      (fun h => (lW.workTapes h).head) bit
    have hbd := moveInputPosNat_bounds ((x.drop base).take m).length lW.inputPos hple a.inputTape
    have hstep_pos : (machine.localCoinStep ((x.drop base).take m) lW bit).inputPos =
        moveInputPosNat ((x.drop base).take m).length lW.inputPos a.inputTape := rfl
    refine ih _ _ (by simp only [localCoinStep, hst, hsym, hwt]) ?_
      (by funext h; simp only [localCoinStep, hst, hsym, hwt])
      (by funext h; simp only [localCoinStep, hst, hsym, hwt, hwp])
      (by simp only [localCoinStep, hst, hsym, hwt, htr])
      (hstep_pos ▸ hbd.1) (fun hb => ?_) (fun hbm => ?_)
    · simp only [localCoinStep, ← hact]
      rw [← hpos]
      exact moveInputPosNat_shift a.inputTape hbase_le hple h1 h2
    · have hl := hleft hb
      simp only [List.length_cons] at hl
      rw [hstep_pos]
      omega
    · have hr := hright hbm
      simp only [List.length_cons] at hr
      rw [hstep_pos]
      omega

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
  · have hnp : (b : ℤ) * (J₀ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have hb0 : base = 0 := Int.toNat_of_nonpos hnp
    have hJ' : J' = J₀ := min_eq_left hJ
    have hmul : (b : ℤ) * J₀ ≤ b := mul_le_of_le_one_right (Int.natCast_nonneg b) hJ
    refine ⟨by rw [hJ', hb0]; simp, by omega, hJ' ▸ hlo, ?_, fun h => by omega⟩
    rw [hJ', hb0]
    omega
  · have hnn : 0 ≤ (b : ℤ) * (J₀ - 1) := mul_nonneg (by omega) (by omega)
    have hb_eq : (base : ℤ) = (b : ℤ) * (J₀ - 1) := Int.toNat_of_nonneg hnn
    have hJ' : J' = 1 := min_eq_right (by omega)
    have hsub : (b : ℤ) * (J₀ - 1) = (b : ℤ) * J₀ - b := by ring
    have hmul : (b : ℤ) * (J₀ - 1) ≤ (b : ℤ) * J₀ + off := by omega
    refine ⟨by rw [hJ', hb_eq]; ring, by omega, by rw [hJ']; omega, ?_, fun _ => hJ'⟩
    rw [hJ']
    omega

/-- **Shifted input-window equivalence:** restricting a `≤ b`-step `LocalIntervalStepData` to the
`3 * b`-bit input window `(x.drop base).take (3 * b)` (with `base = (b * (J none - 1)).toNat` and
`J_shift = Function.update J none (min (J none) 1)`) is equivalent to the full-input interval
condition whenever the entering input head lies on `x` (or its boundary markers). -/
private theorem localIntervalStepData_shift_iff {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) {b : ℕ} (hb : 0 < b) (x : List Bool)
    (J : Option (Fin k) → ℤ) (δ : Option (Fin k) → SignType)
    (cIn : ControlData k State) (wIn : Fin k → List (Option Bool))
    (cOut : ControlData k State) (wOut : Fin k → List (Option Bool))
    {coins : List Bool} (hcoins : coins.length ≤ b)
    (hoff : cIn.offsets none < b)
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
  have hwin_len : x_win.length = min (3 * b) (x.length - base) := by
    simp only [x_win, List.length_take, List.length_drop]
  have hcoordW_lo : -1 ≤ (b : ℤ) * J_shift none + cIn.offsets none := hJs_none ▸ hcoordW_lo'
  have hcoordW_hi : (b : ℤ) * J_shift none + cIn.offsets none ≤ x_win.length :=
    hwin_len.symm ▸ hJs_none ▸ hcoordW_hi'
  have hcoordW_le : (b : ℤ) * J_shift none + cIn.offsets none ≤ 2 * b - 1 := by
    have hmul : (b : ℤ) * J_shift none ≤ b :=
      mul_le_of_le_one_right (Int.natCast_nonneg b) (hJs_none ▸ min_le_right _ _)
    omega
  set lW := localStartData b x_win J_shift cIn wIn
  set lO := localStartData b x J cIn wIn
  have hlW_pos : lW.inputPos = ((b : ℤ) * J_shift none + cIn.offsets none + 1).toNat := by
    simp only [lW, localStartData, inputPosOfCoord]
    rw [dite_eq_left (by omega)]
  have hlO_pos : lO.inputPos = ((b : ℤ) * J none + cIn.offsets none + 1).toNat := by
    simp only [lO, localStartData, inputPosOfCoord]
    rw [dite_eq_left (by omega)]
  have hpos_eq : lW.inputPos + base = lO.inputPos := by
    rw [hlW_pos, hlO_pos]
    omega
  have hwp : lW.workTapePos = lO.workTapePos := funext fun h => by
    simp only [lW, lO, localStartData, J_shift, Function.update_of_ne (Option.some_ne_none h)]
  obtain ⟨hst, hpos, hwt', hwp', htr⟩ :=
    localRun_shift machine x base (3 * b) hbase_le coins lW lO rfl hpos_eq rfl hwp rfl
      (by dsimp only [x_win] at hcoordW_hi; rw [hlW_pos]; omega)
      (fun hbpos => by rw [hlW_pos, hJs_none, hpos_J' hbpos]; omega)
      (fun _ => by rw [hlW_pos]; omega)
  set rW := machine.localRun x_win coins lW
  set rO := machine.localRun x coins lO
  have hcoord_eq (head : Option (Fin k)) :
      (rW.headCoord head = (b : ℤ) * (J_shift head + δ head) + cOut.offsets head) ↔
        (rO.headCoord head = (b : ℤ) * (J head + δ head) + cOut.offsets head) := by
    cases head with
    | none =>
      simp only [LocalCfg.headCoord]
      have hpos_z : (rO.inputPos : ℤ) = (rW.inputPos : ℤ) + (base : ℤ) := by
        exact_mod_cast hpos.symm
      rw [hpos_z, mul_add, mul_add]
      constructor <;> intro h <;> omega
    | some h =>
      simp only [LocalCfg.headCoord, hwp', J_shift,
        Function.update_of_ne (Option.some_ne_none h)]
  have hwin_eq (h : Fin k) :
      rW.windowCellsAt b (J_shift (some h)) h = rO.windowCellsAt b (J (some h)) h := by
    simp only [LocalCfg.windowCellsAt, hwt', hwp', J_shift,
      Function.update_of_ne (Option.some_ne_none h)]
  simp only [LocalIntervalStepData]
  change (rW.state = cOut.state ∧ rW.track = cOut.track ∧
      (∀ head, cOut.offsets head < b ∧
        rW.headCoord head = (b : ℤ) * (J_shift head + δ head) + cOut.offsets head) ∧
      ∀ h, rW.windowCellsAt b (J_shift (some h)) h = wOut h) ↔
    (rO.state = cOut.state ∧ rO.track = cOut.track ∧
      (∀ head, cOut.offsets head < b ∧
        rO.headCoord head = (b : ℤ) * (J head + δ head) + cOut.offsets head) ∧
      ∀ h, rO.windowCellsAt b (J (some h)) h = wOut h)
  rw [hst, htr]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr (forall_congr' fun head => and_congr_right fun _ => hcoord_eq head)
      (forall_congr' fun h => by rw [hwin_eq h])

/-! ### Part 3: Decoders, structured epoch views, and streaming scans -/

private instance : Nonempty OutputSummary := ⟨.empty⟩

/-- Leaving view of a single HPV epoch: its control record and its `k` 3-block work-tape
windows (each a list of `3 * b` optional Boolean cells). -/
private structure EpochView (k : ℕ) (State : Type) where
  ctrl : ControlData k State
  win : Fin k → List (Option Bool)

section
variable {k : ℕ} {State : Type} [Finite State]

noncomputable section

private enc_structure encEpochView : EpochView k State where
  ctrl : (encControlData (k := k) (State := State)),
  win : (encPi (Index := Fin k) (encList (encOption encBool)))

end
end

private noncomputable def decoderEpochView (k : ℕ) (State : Type) [Finite State] :
    Decoder (encEpochView (k := k) (State := State)) :=
  let Dctrl : Decoder (encControlData (k := k) (State := State)) :=
    Decoder.map
      (Decoder.pair (Decoder.finite (Option State))
        (Decoder.pair (Decoder.pi Decoder.unary) (Decoder.finite OutputSummary)))
      (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun c => (c.state, (c.offsets, c.track)))
      (fun _ => rfl) (fun _ => rfl)
  let Dwin : Decoder (encPi (Index := Fin k) (encList (encOption encBool))) :=
    Decoder.pi (Decoder.list (Decoder.option Decoder.bool))
  Decoder.map (Decoder.pair Dctrl Dwin) (fun p => ⟨p.1, p.2⟩) (fun v => (v.ctrl, v.win))
    (fun _ => rfl) (fun _ => rfl)

private lemma length_encEpochView_le {k : ℕ} {State : Type} [Finite State]
    (b : ℕ) (v : EpochView k State)
    (hoff : ∀ head, v.ctrl.offsets head ≤ b)
    (hwin : ∀ h, (v.win h).length ≤ 3 * b) :
    (encEpochView v).length ≤
      (4 * Nat.card (Option State) + 40 * (k + 1) + 20) * (b + 1) := by
  have hst : (encFinite (Option State) v.ctrl.state).length < Nat.card (Option State) :=
    length_encFinite_lt _
  have htr : (encFinite OutputSummary v.ctrl.track).length < Nat.card OutputSummary :=
    length_encFinite_lt _
  have hcard_tr : Nat.card OutputSummary = 3 := by rw [Nat.card_eq_fintype_card]; rfl
  have hoff_len : (encPi encUnary v.ctrl.offsets).length ≤ (k + 1) * (2 * b + 1) := by
    have h := length_encPi_le encUnary v.ctrl.offsets (bound := b) fun head => by
      simpa only [encUnary_apply, List.length_replicate] using hoff head
    simpa only [Fintype.card_option, Fintype.card_fin] using h
  have hctrl_len : (encControlData v.ctrl).length ≤
      2 * Nat.card (Option State) + 2 * ((k + 1) * (2 * b + 1)) + 8 := by
    enc_len [encControlData_apply]
  have hwin_entry (h : Fin k) : (encList (encOption encBool) (v.win h)).length ≤ 15 * b := by
    have hle := length_encList_le (encOption encBool) (v.win h) (b := 2) fun o _ => by
      cases o <;> simp
    have := hwin h
    omega
  have hwin_len : (encPi (encList (encOption encBool)) v.win).length ≤ k * (30 * b + 1) := by
    have h := length_encPi_le (encList (encOption encBool)) v.win (bound := 15 * b) hwin_entry
    simpa only [Fintype.card_fin, show 2 * (15 * b) + 1 = 30 * b + 1 by ring] using h
  simp only [encEpochView_apply, encEpochViewFields, length_encProd]
  have hcard : 4 * Nat.card (Option State) ≤ 4 * Nat.card (Option State) * (b + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos b)
  have hexp1 : 2 * ((k + 1) * (2 * b + 1)) = 4 * (k * b) + 4 * b + 2 * k + 2 := by ring
  have hexp2 : k * (30 * b + 1) = 30 * (k * b) + k := by ring
  have hexp3 : (4 * Nat.card (Option State) + 40 * (k + 1) + 20) * (b + 1) =
      4 * Nat.card (Option State) * (b + 1) + 40 * (k * b) + 40 * k + 60 * b + 60 := by ring
  omega

/-- Extract block slot `d : Fin 3` (`b` cells) from a `3 * b`-cell window list. -/
private def extractSlot (b : ℕ) (cells : List (Option Bool)) (d : Fin 3) : List (Option Bool) :=
  (cells.drop (d.val * b)).take b

private lemma getElem_map_range_zmod {b : ℕ} (f : ZMod b → Option Bool) {r : ℕ} (hr : r < b) :
    ((List.range b).map fun i : ℕ => f (i : ZMod b))[r]'(by simp [hr]) = f (r : ZMod b) := by
  simp

private lemma extractSlot_windowCells {b : ℕ} (hb : 0 < b) (w : Fin 3 → ZMod b → Option Bool)
    (d : Fin 3) :
    extractSlot b (windowCells b w) d =
      (List.range b).map fun r : ℕ => w d (r : ZMod b) := by
  have : NeZero b := ⟨Nat.ne_of_gt hb⟩
  have hlenR : ((List.range b).map fun r : ℕ => w d (r : ZMod b)).length = b := by simp
  refine List.ext_getElem ?_ fun r h₁ h₂ => ?_
  · unfold extractSlot windowCells
    rw [hlenR, List.length_take, List.length_drop, List.length_map, List.length_range]
    have hmul : d.val * b + b ≤ 3 * b :=
      (Nat.succ_mul d.val b).symm.trans_le (Nat.mul_le_mul_right b d.isLt)
    exact Nat.min_eq_left (by omega)
  · have hr_lt : r < b := hlenR ▸ h₂
    have hdiv : (d.val * b + r) / b = d.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr_lt, zero_add]
    have hcast : ((d.val * b + r : ℕ) : ZMod b) = (r : ZMod b) := by
      push_cast; simp
    have hlt3 : (d.val * b + r) / b < 3 := hdiv.symm ▸ d.isLt
    have hfin : (⟨(d.val * b + r) / b, hlt3⟩ : Fin 3) = d := Fin.ext hdiv
    rw [getElem_map_range_zmod (w d) hr_lt]
    simp only [extractSlot, windowCells, List.getElem_take, List.getElem_drop,
      List.getElem_map, List.getElem_range]
    rw [dite_eq_left hlt3, hcast, hfin]

private lemma windowCells_eq_append_slots {b : ℕ} (hb : 0 < b)
    (w : Fin 3 → ZMod b → Option Bool) :
    windowCells b w =
      (List.range b).map (fun r : ℕ => w 0 (r : ZMod b)) ++
      (List.range b).map (fun r : ℕ => w 1 (r : ZMod b)) ++
      (List.range b).map (fun r : ℕ => w 2 (r : ZMod b)) := by
  rw [← extractSlot_windowCells hb w 0, ← extractSlot_windowCells hb w 1,
    ← extractSlot_windowCells hb w 2]
  set l := windowCells b w
  have hl : l.length = 3 * b := by simp [l, windowCells]
  simp only [extractSlot, Fin.val_zero, zero_mul, List.drop_zero, Fin.val_one, one_mul,
    Fin.val_two]
  have h2 : (l.drop (2 * b)).take b = l.drop (2 * b) := List.take_of_length_le (by simp [hl]; omega)
  rw [h2, List.append_assoc, show (2 * b) = b + b by omega, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

private lemma replicate_none_eq_map_range (b : ℕ) :
    List.replicate b (none : Option Bool) = (List.range b).map (fun _ => none) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => by simp

/-! #### Index-table lookup (`findPosByVal`) via `ComputableInOWithOutput.streamFold_pair_final` -/

private structure FindIdxState where
  cur : ℕ
  target : ℕ
  found : Option ℕ

private enc_structure encFindIdxState : FindIdxState where
  cur : encNat,
  target : encNat,
  found : (encOption encNat)

private def findIdxStep (p : FindIdxState × List Bool) : FindIdxState :=
  ⟨p.1.cur + 1, p.1.target,
    match p.1.found with
    | some pos => some pos
    | none => if ofBits p.2 = p.1.target then some p.1.cur else none⟩

private def findPosByVal (target : ℕ) (xs : List (List Bool)) : Option ℕ :=
  (xs.foldl (fun s a => findIdxStep (s, a)) ⟨0, target, none⟩).found

private lemma findIdx_foldl_inv (xs : List (List Bool)) (st : FindIdxState) :
    let res := xs.foldl (fun s a => findIdxStep (s, a)) st
    res.cur = st.cur + xs.length ∧ res.target = st.target ∧
      (∀ p, res.found = some p → (st.found = some p ∨ p < st.cur + xs.length)) ∧
      (st.found = none →
        (∀ p, res.found = some p ↔
          ∃ (j : ℕ) (hj : j < xs.length), p = st.cur + j ∧ ofBits xs[j] = st.target ∧
            ∀ (j' : ℕ) (hj' : j' < j), ofBits xs[j'] ≠ st.target)) := by
  induction xs generalizing st with
  | nil =>
    refine ⟨by simp, rfl, fun p hp => Or.inl hp, fun hnone p => ?_⟩
    simp [hnone]
  | cons w xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hcur, htgt, hbound, hspec⟩ := ih (findIdxStep (st, w))
    have hstep_cur : (findIdxStep (st, w)).cur = st.cur + 1 := rfl
    refine ⟨by omega, htgt, fun p hp => ?_, fun hnone p => ?_⟩
    · rcases hbound p hp with hst' | hlt
      · cases hf : st.found with
        | some q =>
          have hsf : (findIdxStep (st, w)).found = some q := by simp [findIdxStep, hf]
          rw [hsf] at hst'
          exact Or.inl hst'
        | none =>
          have hsf : (findIdxStep (st, w)).found =
              if ofBits w = st.target then some st.cur else none := by simp [findIdxStep, hf]
          rw [hsf] at hst'
          split_ifs at hst' with heq
          · injection hst' with hpeq
            exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · by_cases hw : ofBits w = st.target
      · have hst' : (findIdxStep (st, w)).found = some st.cur := by
          simp [findIdxStep, hnone, hw]
        have hkeep : ∀ (ys : List (List Bool)) (s : FindIdxState) (q : ℕ),
            s.found = some q → (ys.foldl (fun s a => findIdxStep (s, a)) s).found = some q := by
          intro ys
          induction ys with
          | nil => exact fun _ _ h => h
          | cons _ ys ihy =>
            exact fun s q h => ihy (findIdxStep (s, _)) q (by simp [findIdxStep, h])
        rw [hkeep xs (findIdxStep (st, w)) st.cur hst']
        constructor
        · intro heq
          injection heq with hpeq
          exact ⟨0, Nat.succ_pos _, by omega, hw, fun _ hj' => absurd hj' (Nat.not_lt_zero _)⟩
        · rintro ⟨j, _, rfl, hj, hmin⟩
          cases j with
          | zero => rfl
          | succ j => exact absurd hw (hmin 0 (Nat.succ_pos j))
      · have hst' : (findIdxStep (st, w)).found = none := by
          simp [findIdxStep, hnone, hw]
        rw [hspec hst' p]
        dsimp only [findIdxStep]
        constructor
        · rintro ⟨j, hj, rfl, heq, hmin⟩
          refine ⟨j + 1, Nat.succ_lt_succ hj, by omega, heq, fun j' hj' => ?_⟩
          cases j' with
          | zero => exact hw
          | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj')
        · rintro ⟨j, hj, rfl, heq, hmin⟩
          cases j with
          | zero => exact absurd heq hw
          | succ j =>
            exact ⟨j, Nat.lt_of_succ_lt_succ hj, by omega, heq,
              fun j' hj' => hmin (j' + 1) (Nat.succ_lt_succ hj')⟩

private lemma findPosByVal_eq_some_iff {target : ℕ} {xs : List (List Bool)} {p : ℕ} :
    findPosByVal target xs = some p ↔
      ∃ hp : p < xs.length, ofBits xs[p] = target ∧
        ∀ j (hj : j < p), ofBits xs[j] ≠ target := by
  have h := (findIdx_foldl_inv xs ⟨0, target, none⟩).2.2.2 rfl p
  rw [findPosByVal, h]
  constructor
  · rintro ⟨j, hj, rfl, heq, hmin⟩
    simp only [zero_add] at heq ⊢
    exact ⟨hj, heq, hmin⟩
  · rintro ⟨hp, heq, hmin⟩
    exact ⟨p, hp, (zero_add p).symm, heq, hmin⟩

private lemma findPosByVal_eq_some_of_mem {target : ℕ} {xs : List (List Bool)}
    (h : ∃ j : Fin xs.length, ofBits xs[j.val] = target) :
    ∃ p, findPosByVal target xs = some p := by
  classical
  have hex : ∃ j, ∃ hj : j < xs.length, ofBits xs[j] = target :=
    let ⟨j, hj⟩ := h; ⟨j.val, j.isLt, hj⟩
  let p := Nat.find hex
  obtain ⟨hp, heq⟩ := Nat.find_spec hex
  refine ⟨p, findPosByVal_eq_some_iff.mpr ⟨hp, heq, fun j hj hjeq => ?_⟩⟩
  exact Nat.find_min hex hj ⟨hj.trans hp, hjeq⟩

/-- Shared `ComputableInOWithOutput` driver around `ComputableInOWithOutput.streamFold_pair_final`
for single-pass
bitstring-frame scans whose initial state and stream are extracted in linear time and whose
intermediate state size stays within `C * (|stream|.size + |encS init| + maxFrameLen + 4)`. -/
private lemma streamFold_linear_inO {ι σ ω : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encOut : ω ↪ List Bool}
    {g : ι → ω} {init : ι → σ} {elems : ι → List (List Bool)}
    {next : σ × List Bool → σ} {finish : σ → ω}
    {B : ι → ℕ} {C K : ℕ}
    (hinit :
      ComputableInOWithOutput (fun p => (init p, elems p)) encIn (encProd encS (encList encBits))
      (fun p => (encIn p).length) (fun p => (encIn p).length))
    (hstep : ComputableInPolyTime next (encProd encS encBits) encS)
    (hfinish : ComputableInPolyTime finish encS encOut)
    (hg : ∀ p, g p = finish ((elems p).foldl (fun s a => next (s, a)) (init p)))
    (hC : 1 ≤ C)
    (hS : ∀ (q : σ × List (List Bool)) j, j ≤ q.2.length →
      (encS (streamState q.1 next q.2 j)).length ≤
        C * (q.2.length.size + (encS q.1).length + listMax List.length q.2 + 4))
    (hB : ∀ p, (elems p).length.size + listMax List.length (elems p) + 1 ≤ B p)
    (hinit_len : ∀ p, (encS (init p)).length ≤ K * B p) :
    ∃ d : ℕ, ComputableInOWithOutput g encIn encOut
      (fun p => (encIn p).length + ((elems p).length + 1) * (B p) ^ d)
      (fun p => (encIn p).length + (B p) ^ d) := by
  let lMax (q : σ × List (List Bool)) : ℕ :=
    C * (q.2.length.size + (encS q.1).length + listMax List.length q.2 + 4)
  obtain ⟨d, hfold⟩ := ComputableInOWithOutput.streamFold_pair_final hstep hfinish hS fun q j hj =>
    by
    have hmem := le_listMax (f := List.length) (List.getElem_mem hj)
    simp only [encBits_apply]
    exact (hmem.trans (by omega)).trans (Nat.le_mul_of_pos_left _ hC)
  let M := C * (K + 4) + 1
  have hMd : 1 ≤ M ^ d := Nat.one_le_pow _ _ (by dsimp only [M]; omega)
  have hpow (p : ι) : (lMax (init p, elems p) + 1) ^ d ≤ M ^ d * (B p) ^ d := by
    have hBp := hB p
    have harg : (elems p).length.size + (encS (init p)).length +
        listMax List.length (elems p) + 4 ≤ (K + 4) * B p := by
      have hi := hinit_len p
      rw [Nat.add_mul]
      omega
    have hL : lMax (init p, elems p) + 1 ≤ M * B p := by
      have hm := Nat.mul_le_mul_left C harg
      rw [← Nat.mul_assoc] at hm
      dsimp only [lMax, M]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact (Nat.pow_le_pow_left hL d).trans_eq (mul_pow M (B p) d)
  refine ⟨d, ((hfold.comp hinit).of_enc_eq fun p => congrArg encOut (hg p)).mono (M ^ d + 1)
    (fun p => ?_) (fun p => ?_)⟩
  · have h1 : ((elems p).length + 1) * (lMax (init p, elems p) + 1) ^ d ≤
        M ^ d * (((elems p).length + 1) * (B p) ^ d) :=
      (Nat.mul_le_mul_left _ (hpow p)).trans_eq (by ring)
    have hN : (encIn p).length ≤ M ^ d * (encIn p).length := Nat.le_mul_of_pos_left _ hMd
    have hE : (M ^ d + 1) * ((encIn p).length + ((elems p).length + 1) * (B p) ^ d + 1) =
        M ^ d * (encIn p).length + M ^ d * (((elems p).length + 1) * (B p) ^ d) + M ^ d +
          (encIn p).length + ((elems p).length + 1) * (B p) ^ d + 1 := by ring
    dsimp only [lMax] at h1 ⊢
    omega
  · have h1 := hpow p
    have hN : (encIn p).length ≤ M ^ d * (encIn p).length := Nat.le_mul_of_pos_left _ hMd
    have hE : (M ^ d + 1) * ((encIn p).length + (B p) ^ d + 1) =
        M ^ d * (encIn p).length + M ^ d * (B p) ^ d + M ^ d +
          (encIn p).length + (B p) ^ d + 1 := by ring
    dsimp only [lMax] at h1 ⊢
    omega

private lemma findPosByVal_inO :
    ∃ d : ℕ, ComputableInOWithOutput (fun p : ℕ × List (List Bool) => findPosByVal p.1 p.2)
      (encProd encNat (encList encBits)) (encOption encNat)
      (fun p => (encProd encNat (encList encBits) p).length +
        (p.2.length + 1) * (p.2.length.size + p.1.size + listMax List.length p.2 + 1) ^ d)
      (fun p => (encProd encNat (encList encBits) p).length +
        (p.2.length.size + p.1.size + listMax List.length p.2 + 1) ^ d) := by
  have hstep : ComputableInPolyTime findIdxStep
      (encProd encFindIdxState encBits) encFindIdxState := by
    have hnone : ComputableInPolyTime
        (fun p : FindIdxState × List Bool =>
          if ofBits p.2 = p.1.target then some p.1.cur else none)
        (encProd encFindIdxState encBits) (encOption encNat) := by polytime
    have hfound :=
      ((encFindIdxState_found_polyTime (ComputableInPolyTime.fst _ _)).optionElimWithInput
        (body := fun _ pos => some pos) hnone
        ((ComputableInPolyTime.optionSome encNat).comp (ComputableInPolyTime.snd _ _))).of_enc_eq
      (g := fun p : FindIdxState × List Bool =>
        match p.1.found with
        | some pos => some pos
        | none => if ofBits p.2 = p.1.target then some p.1.cur else none)
      fun p => by cases p.1.found <;> rfl
    exact encFindIdxState_mk_polyTime (by polytime)
      (encFindIdxState_target_polyTime (ComputableInPolyTime.fst _ _)) hfound
  have hinit : ComputableInOWithOutput (fun p : ℕ × List (List Bool) => (⟨0, p.1, none⟩, p.2))
      (encProd encNat (encList encBits)) (encProd encFindIdxState (encList encBits))
      (fun p => (encProd encNat (encList encBits) p).length)
      (fun p => (encProd encNat (encList encBits) p).length) :=
    ((encFindIdxState_mk_inO (ComputableInOWithOutput.const 0)
      (ComputableInOWithOutput.fst encNat (encList encBits))
        (ComputableInOWithOutput.const (encMid := encOption encNat) none)).prod
      (ComputableInOWithOutput.snd encNat (encList encBits))).mono 8
      (fun _ => by omega) (fun _ => by omega)
  exact streamFold_linear_inO (encIn := encProd encNat (encList encBits))
    (encS := encFindIdxState) (encOut := encOption encNat) (C := 8) (K := 4)
    (g := fun p : ℕ × List (List Bool) => findPosByVal p.1 p.2)
    (init := fun p : ℕ × List (List Bool) => ⟨0, p.1, none⟩)
    (elems := fun p : ℕ × List (List Bool) => p.2)
    (B := fun p => p.2.length.size + p.1.size + listMax List.length p.2 + 1)
    hinit hstep (encFindIdxState_found_polyTime ComputableInPolyTime.id') (fun _ => rfl)
    (by decide) (fun q j hj => by
      obtain ⟨hcur, htgt, hbound, -⟩ := findIdx_foldl_inv (q.2.take j) q.1
      have hlen_tk : (q.2.take j).length = j := by rw [List.length_take, Nat.min_eq_left hj]
      set s := streamState q.1 findIdxStep q.2 j
      have hq_cur : q.1.cur.size ≤ (encFindIdxState q.1).length := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using encFindIdxState_cur_length_le q.1
      have hq_tgt : (encNat s.target).length ≤ (encFindIdxState q.1).length :=
        htgt ▸ encFindIdxState_target_length_le q.1
      have hcur_le : (encNat s.cur).length ≤
          (encFindIdxState q.1).length + q.2.length.size + 1 := by
        rw [encNat_apply, Nat.size_eq_bits_len, show s.cur = q.1.cur + j from hlen_tk ▸ hcur]
        exact ((Nat.size_le_size (by omega : q.1.cur + j ≤ q.1.cur + q.2.length)).trans
          (Nat.size_add_le _ _)).trans (by omega)
      have hfnd_le : (encOption encNat s.found).length ≤
          (encFindIdxState q.1).length + q.2.length.size + 2 := by
        cases hf : s.found with
        | none => simp
        | some pos =>
          rcases hbound pos hf with hq | hlt
          · have := encFindIdxState_found_length_le q.1
            rw [hq] at this
            omega
          · rw [hlen_tk] at hlt
            have := (Nat.size_le_size (by omega : pos ≤ q.1.cur + q.2.length)).trans
              (Nat.size_add_le _ _)
            enc_len [encOption_some, encNat_apply, Nat.size_eq_bits_len]
      enc_len [encFindIdxState_apply, encFindIdxStateFields] at hq_tgt hcur_le hfnd_le ⊢)
    (fun _ => by omega)
    (fun p => by
      enc_len [encFindIdxState_apply, encFindIdxStateFields, encNat_apply, Nat.zero_bits,
        Nat.size_eq_bits_len])

/-! #### Schedule scans (`scanPosAt` and `scanPrevAt`) via
`ComputableInOWithOutput.streamFold_pair_final` -/

private abbrev MoveVec (k : ℕ) := Option (Fin k) → SignType

private def MoveVec.zero (k : ℕ) : MoveVec k := fun _ => 0

private instance (k : ℕ) : Nonempty (MoveVec k) := ⟨MoveVec.zero k⟩

private noncomputable def decodeMoveVec (k : ℕ) : List Bool → MoveVec k :=
  (Decoder.finite (MoveVec k)).decode

private lemma decodeMoveVec_enc (k : ℕ) (m : MoveVec k) :
    decodeMoveVec k (encFinite (MoveVec k) m) = m :=
  (Decoder.finite (MoveVec k)).decode_enc m

private structure ScanPosState (k : ℕ) where
  cur : ℕ
  target : ℕ
  pos : Option (Fin k) → ℤ
  savedPos : Option (Fin k) → ℤ
  savedMove : MoveVec k

noncomputable section

private enc_structure encScanPosState (k : ℕ) : ScanPosState k where
  cur : encNat,
  target : encNat,
  pos : (encPi (Index := Option (Fin k)) encIntBin),
  savedPos : (encPi (Index := Option (Fin k)) encIntBin),
  savedMove : (encFinite (MoveVec k))

end

private noncomputable def scanPosStep (k : ℕ) (p : ScanPosState k × List Bool) : ScanPosState k :=
  let m := decodeMoveVec k p.2
  ⟨p.1.cur + 1, p.1.target,
    fun head => p.1.pos head + (m head : ℤ),
    if p.1.cur = p.1.target then p.1.pos else p.1.savedPos,
    if p.1.cur = p.1.target then m else p.1.savedMove⟩

private noncomputable def scanPosAt (k : ℕ) (target : ℕ) (σ_frames : List (List Bool)) :
    ScanPosState k :=
  σ_frames.foldl (fun s a => scanPosStep k (s, a))
    ⟨0, target, fun _ => 0, fun _ => 0, MoveVec.zero k⟩

private noncomputable def scheduleOfFrames (k : ℕ) (σ_frames : List (List Bool)) :
    Schedule k σ_frames.length :=
  fun i => decodeMoveVec k σ_frames[i.val]

private lemma scanPos_foldl_inv (k : ℕ) (σ_frames : List (List Bool)) (target : ℕ)
    (j : ℕ) (hj : j ≤ σ_frames.length) :
    let st := (σ_frames.take j).foldl (fun s a => scanPosStep k (s, a))
      ⟨0, target, fun _ => 0, fun _ => 0, MoveVec.zero k⟩
    st.cur = j ∧ st.target = target ∧
      st.pos = scheduleBlock (scheduleOfFrames k σ_frames) j ∧
      (∀ head, (st.pos head).natAbs ≤ j) ∧
      (∀ head, (st.savedPos head).natAbs ≤ j) ∧
      (∀ ht : target < j, st.savedPos = scheduleBlock (scheduleOfFrames k σ_frames) target ∧
        st.savedMove = scheduleOfFrames k σ_frames ⟨target, by omega⟩) := by
  induction j with
  | zero =>
    refine ⟨rfl, rfl, rfl, fun _ => by simp, fun _ => by simp,
      fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ j ih =>
    have hj' : j < σ_frames.length := by omega
    obtain ⟨hcur, htgt, hpos, hpos_abs, hsp_abs, hsaved⟩ := ih (by omega)
    rw [List.take_succ_eq_append_getElem hj', List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (σ_frames.take j).foldl (fun s a => scanPosStep k (s, a))
      ⟨0, target, fun _ => 0, fun _ => 0, MoveVec.zero k⟩
    dsimp only [scanPosStep]
    refine ⟨by omega, htgt, ?_, ?_, ?_, ?_⟩
    · funext head
      rw [hpos, scheduleBlock_succ _ hj' head, scheduleOfFrames]
    · intro head
      have hm : ((decodeMoveVec k σ_frames[j] head : SignType) : ℤ).natAbs ≤ 1 := by
        cases decodeMoveVec k σ_frames[j] head <;> decide
      have h1 := Int.natAbs_add_le (st.pos head) (decodeMoveVec k σ_frames[j] head : ℤ)
      have h2 := hpos_abs head
      omega
    · intro head
      split_ifs
      · exact (hpos_abs head).trans (Nat.le_succ j)
      · exact (hsp_abs head).trans (Nat.le_succ j)
    · intro hlt
      by_cases heq : j = target
      · subst heq
        rw [hcur, htgt, ite_eq_left rfl, ite_eq_left rfl]
        exact ⟨hpos, rfl⟩
      · rw [hcur, htgt, ite_eq_right heq, ite_eq_right heq]
        exact hsaved (by omega)

private lemma scanPos_foldl_abs_bound (k : ℕ) (ys : List (List Bool)) (s : ScanPosState k) :
    let r := ys.foldl (fun s a => scanPosStep k (s, a)) s
    r.cur = s.cur + ys.length ∧ r.target = s.target ∧
      (∀ head, (r.pos head).natAbs ≤ (s.pos head).natAbs + ys.length) ∧
      (∀ head, (r.savedPos head).natAbs ≤
        max (s.savedPos head).natAbs ((s.pos head).natAbs + ys.length)) := by
  induction ys generalizing s with
  | nil => exact ⟨by simp, rfl, fun _ => by simp, fun _ => by simp⟩
  | cons w ys ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2, h3, h4⟩ := ih (scanPosStep k (s, w))
    have hscur : (scanPosStep k (s, w)).cur = s.cur + 1 := rfl
    have hspos (head : Option (Fin k)) :
        (scanPosStep k (s, w)).pos head = s.pos head + (decodeMoveVec k w head : ℤ) := rfl
    have hm (head : Option (Fin k)) : ((decodeMoveVec k w head : SignType) : ℤ).natAbs ≤ 1 := by
      cases decodeMoveVec k w head <;> decide
    refine ⟨by omega, h2, fun head => ?_, fun head => ?_⟩
    · have h3' := h3 head
      rw [hspos head] at h3'
      have hadd := Int.natAbs_add_le (s.pos head) (decodeMoveVec k w head : ℤ)
      have := hm head
      omega
    · have h4' := h4 head
      rw [hspos head] at h4'
      have hsp : (scanPosStep k (s, w)).savedPos head =
          if s.cur = s.target then s.pos head else s.savedPos head := by
        dsimp only [scanPosStep]
        split_ifs <;> rfl
      rw [hsp] at h4'
      have hadd := Int.natAbs_add_le (s.pos head) (decodeMoveVec k w head : ℤ)
      have := hm head
      split_ifs at h4' <;> omega

private lemma length_encPi_intBin_le_of_size {ι : Type} [Fintype ι]
    {f : ι → ℤ} {B : ℕ} (h : ∀ i, (f i).natAbs.size ≤ B) :
    (encPi encIntBin f).length ≤ Fintype.card ι * (2 * (B + 1) + 1) :=
  length_encPi_le encIntBin f (bound := B + 1) fun i => by
    rw [length_encIntBin]
    have := h i
    omega

private lemma length_encPi_intBin_le_of_step {ι : Type} [Fintype ι] {f₀ f₁ f : ι → ℤ} {L n : ℕ}
    (h₀ : (encPi encIntBin f₀).length ≤ L) (h₁ : (encPi encIntBin f₁).length ≤ L)
    (hf : ∀ i, (f i).natAbs ≤ max (f₁ i).natAbs ((f₀ i).natAbs + n)) :
    (encPi encIntBin f).length ≤ Fintype.card ι * (2 * (L + n.size + 2) + 1) :=
  length_encPi_intBin_le_of_size fun i => by
    have hle₀ : (f₀ i).natAbs.size ≤ L := by
      have := (length_le_encPi encIntBin f₀ i).trans h₀
      rw [length_encIntBin] at this
      omega
    have hle₁ : (f₁ i).natAbs.size ≤ L := by
      have := (length_le_encPi encIntBin f₁ i).trans h₁
      rw [length_encIntBin] at this
      omega
    have hadd := Nat.size_add_le (f₀ i).natAbs n
    have hsz := Nat.size_le_size (hf i)
    rcases le_total (f₁ i).natAbs ((f₀ i).natAbs + n) with h | h
    · rw [max_eq_right h] at hsz
      omega
    · rw [max_eq_left h] at hsz
      omega

private lemma scanPos_streamState_len_le (k : ℕ) (q : ScanPosState k × List (List Bool))
    {j : ℕ} (hj : j ≤ q.2.length) :
    (encScanPosState k (streamState q.1 (scanPosStep k) q.2 j)).length ≤
      (16 * (k + 1) + 2 * Nat.card (MoveVec k) + 16) *
        (q.2.length.size + (encScanPosState k q.1).length + listMax List.length q.2 + 4) := by
  obtain ⟨hcur, htgt, hpos_abs, hsp_abs⟩ := scanPos_foldl_abs_bound k (q.2.take j) q.1
  have htk : (q.2.take j).length = j := by rw [List.length_take, Nat.min_eq_left hj]
  set s := streamState q.1 (scanPosStep k) q.2 j
  change ∀ head, (s.pos head).natAbs ≤ (q.1.pos head).natAbs + (q.2.take j).length at hpos_abs
  change ∀ head, (s.savedPos head).natAbs ≤
    max (q.1.savedPos head).natAbs ((q.1.pos head).natAbs + (q.2.take j).length) at hsp_abs
  have hinit_cur : q.1.cur.size ≤ (encScanPosState k q.1).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using encScanPosState_cur_length_le k q.1
  have hs_cur : (encNat s.cur).length ≤ (encScanPosState k q.1).length + q.2.length.size + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, show s.cur = q.1.cur + j from htk ▸ hcur]
    exact ((Nat.size_le_size (by omega : q.1.cur + j ≤ q.1.cur + q.2.length)).trans
      (Nat.size_add_le _ _)).trans (by omega)
  have hs_tgt : (encNat s.target).length ≤ (encScanPosState k q.1).length :=
    htgt ▸ encScanPosState_target_length_le k q.1
  have hpi_le {f₁ f : Option (Fin k) → ℤ}
      (h₁ : (encPi encIntBin f₁).length ≤ (encScanPosState k q.1).length)
      (hf : ∀ head, (f head).natAbs ≤ max (f₁ head).natAbs ((q.1.pos head).natAbs + q.2.length)) :
      (encPi encIntBin f).length ≤
        (k + 1) * (2 * ((encScanPosState k q.1).length + q.2.length.size + 2) + 1) := by
    simpa only [Fintype.card_option, Fintype.card_fin] using
      length_encPi_intBin_le_of_step (encScanPosState_pos_length_le k q.1) h₁ hf
  have hs_pos := hpi_le (encScanPosState_pos_length_le k q.1) fun head =>
    ((hpos_abs head).trans (Nat.add_le_add_left (by omega) _)).trans (le_max_right _ _)
  have hs_sp := hpi_le (encScanPosState_savedPos_length_le k q.1) fun head =>
    (hsp_abs head).trans (max_le_max le_rfl (Nat.add_le_add_left (by omega) _))
  have hs_sm : (encFinite (MoveVec k) s.savedMove).length < Nat.card (MoveVec k) :=
    length_encFinite_lt _
  set A := q.2.length.size + (encScanPosState k q.1).length + listMax List.length q.2 + 4
  have hmul_k : (k + 1) * (2 * ((encScanPosState k q.1).length + q.2.length.size + 2) + 1) ≤
      3 * ((k + 1) * A) :=
    (Nat.mul_le_mul_left (k + 1) (by dsimp only [A]; omega :
      2 * ((encScanPosState k q.1).length + q.2.length.size + 2) + 1 ≤ 3 * A)).trans_eq (by ring)
  have hcard : Nat.card (MoveVec k) ≤ 2 * Nat.card (MoveVec k) * A :=
    (by omega : Nat.card (MoveVec k) ≤ 2 * Nat.card (MoveVec k)).trans
      (Nat.le_mul_of_pos_right _ (by dsimp only [A]; omega))
  have hA_exp : (16 * (k + 1) + 2 * Nat.card (MoveVec k) + 16) * A =
      16 * ((k + 1) * A) + 2 * Nat.card (MoveVec k) * A + 16 * A := by ring
  enc_len [encScanPosState_apply, encScanPosStateFields, hA_exp]

private lemma scanPosAt_inO (k : ℕ) :
    ∃ d : ℕ, ComputableInOWithOutput (fun p : ℕ × List (List Bool) => scanPosAt k p.1 p.2)
      (encProd encNat (encList encBits)) (encScanPosState k)
      (fun p => (encProd encNat (encList encBits) p).length +
        (p.2.length + 1) * (p.2.length.size + p.1.size + listMax List.length p.2 + 1) ^ d)
      (fun p => (encProd encNat (encList encBits) p).length +
        (p.2.length.size + p.1.size + listMax List.length p.2 + 1) ^ d) := by
  have hstep : ComputableInPolyTime (scanPosStep k)
      (encProd (encScanPosState k) encBits) (encScanPosState k) := by
    have hfst := ComputableInPolyTime.fst (encScanPosState k) encBits
    have hcur := encScanPosState_cur_polyTime k hfst
    have htgt := encScanPosState_target_polyTime k hfst
    have hpos := encScanPosState_pos_polyTime k hfst
    have hsp := encScanPosState_savedPos_polyTime k hfst
    have hsm := encScanPosState_savedMove_polyTime k hfst
    have hm : ComputableInPolyTime (fun p : ScanPosState k × List Bool => decodeMoveVec k p.2)
        (encProd (encScanPosState k) encBits) (encFinite (MoveVec k)) :=
      (Decoder.finite (MoveVec k)).computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
    have heq := ComputableInPolyTime.decide_eq' hcur htgt
    exact encScanPosState_mk_polyTime k (by polytime) htgt
      (ComputableInPolyTime.pi fun head =>
        ComputableInPolyTime.intBin_add'
          ((ComputableInPolyTime.pi_apply encIntBin head).comp hpos)
          ((ComputableInPolyTime.of_finite (encIn := encFinite (MoveVec k))
            (encOut := encIntBin) fun m : MoveVec k => (m head : ℤ)).comp hm))
      (ComputableInPolyTime.ite_decide heq hpos hsp) (ComputableInPolyTime.ite_decide heq hm hsm)
  have hinit : ComputableInOWithOutput
      (fun p : ℕ × List (List Bool) => (⟨0, p.1, fun _ => 0, fun _ => 0, MoveVec.zero k⟩, p.2))
      (encProd encNat (encList encBits)) (encProd (encScanPosState k) (encList encBits))
      (fun p => (encProd encNat (encList encBits) p).length)
      (fun p => (encProd encNat (encList encBits) p).length) :=
    ((encScanPosState_mk_inO k (ComputableInOWithOutput.const 0)
        (ComputableInOWithOutput.fst encNat (encList encBits))
        (ComputableInOWithOutput.const (encMid := encPi encIntBin) (fun _ => 0))
        (ComputableInOWithOutput.const (encMid := encPi encIntBin) (fun _ => 0))
        (ComputableInOWithOutput.const (encMid := encFinite (MoveVec k)) (MoveVec.zero k))).prod
      (ComputableInOWithOutput.snd encNat (encList encBits))).mono 16
      (fun _ => by omega) (fun _ => by omega)
  let cInitLen : ℕ := 2 * (encPi encIntBin (fun _ : Option (Fin k) => (0 : ℤ))).length +
    2 * (encPi encIntBin (fun _ : Option (Fin k) => (0 : ℤ))).length +
    (encFinite (MoveVec k) (MoveVec.zero k)).length + 16
  exact streamFold_linear_inO (encIn := encProd encNat (encList encBits))
    (encS := encScanPosState k) (encOut := encScanPosState k)
    (C := 16 * (k + 1) + 2 * Nat.card (MoveVec k) + 16)
    (K := cInitLen + 4) (g := fun p : ℕ × List (List Bool) => scanPosAt k p.1 p.2)
    (init := fun p : ℕ × List (List Bool) => ⟨0, p.1, fun _ => 0, fun _ => 0, MoveVec.zero k⟩)
    (elems := fun p : ℕ × List (List Bool) => p.2) (finish := id)
    (B := fun p => p.2.length.size + p.1.size + listMax List.length p.2 + 1)
    hinit hstep ComputableInPolyTime.id' (fun _ => rfl) (by omega)
    (fun q _ hj => scanPos_streamState_len_le k q hj) (fun _ => by omega) fun p => by
      have hst : (encScanPosState k ⟨0, p.1, fun _ => 0, fun _ => 0, MoveVec.zero k⟩).length ≤
          4 * p.1.size + cInitLen := by
        enc_len [cInitLen, encScanPosState_apply, encScanPosStateFields, encNat_apply,
          Nat.zero_bits, Nat.size_eq_bits_len]
      have h1 : cInitLen ≤ cInitLen * (p.2.length.size + p.1.size + listMax List.length p.2 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      rw [Nat.add_mul]
      omega

/-! #### Work-tape provider scan (`scanPrevAt`) via `ComputableInOWithOutput.streamFold_pair_final`
-/

private structure ScanPrevState (k : ℕ) where
  cur : ℕ
  target : ℕ
  targetPos : Fin k → ℤ
  pos : Fin k → ℤ
  prev : Fin k × Fin 3 → Option (ℕ × Fin 3)

private noncomputable def encPrevEntry : Option (ℕ × Fin 3) ↪ List Bool :=
  encOption (encProd encNat (encFinite (Fin 3)))

noncomputable section

private enc_structure encScanPrevState (k : ℕ) : ScanPrevState k where
  cur : encNat,
  target : encNat,
  targetPos : (encPi (Index := Fin k) encIntBin),
  pos : (encPi (Index := Fin k) encIntBin),
  prev : (encPi (Index := Fin k × Fin 3) encPrevEntry)

end

private def portOfDiff (z : ℤ) : Fin 3 :=
  if z = -1 then 0 else if z = 0 then 1 else 2

private lemma portOfDiff_eq_portOf {k q : ℕ} (σ : Schedule k q) (i u : Fin q) (h : Fin k)
    (d : Fin 3) (hin : InWindow σ h (portBlock σ u h d) i) :
    portOfDiff (portBlock σ u h d - scheduleBlock σ i (some h)) =
      portOf σ i h (portBlock σ u h d) := by
  simp only [InWindow, abs_le] at hin
  simp only [portOfDiff, portOf]
  split_ifs with h1 h2
  · apply Fin.ext; dsimp only; omega
  · apply Fin.ext; dsimp only; omega
  · apply Fin.ext; dsimp only; omega

private noncomputable def scanPrevStep (k : ℕ) (p : ScanPrevState k × List Bool) :
    ScanPrevState k :=
  let m := decodeMoveVec k p.2
  ⟨p.1.cur + 1, p.1.target, p.1.targetPos,
    fun h => p.1.pos h + (m (some h) : ℤ),
    fun hd =>
      let blk := p.1.targetPos hd.1 + (hd.2.val : ℤ) - 1
      let diff := blk - p.1.pos hd.1
      if p.1.cur < p.1.target ∧ -1 ≤ diff ∧ diff ≤ 1 then
        some (p.1.cur, portOfDiff diff)
      else p.1.prev hd⟩

private noncomputable def scanPrevAt (k : ℕ) (target : ℕ) (targetPos : Fin k → ℤ)
    (σ_frames : List (List Bool)) : Fin k × Fin 3 → Option (ℕ × Fin 3) :=
  (σ_frames.foldl (fun s a => scanPrevStep k (s, a))
    ⟨0, target, targetPos, fun _ => 0, fun _ => none⟩).prev

private lemma scanPrev_foldl_targetPos (k : ℕ) (ys : List (List Bool)) (s : ScanPrevState k) :
    (ys.foldl (fun s a => scanPrevStep k (s, a)) s).targetPos = s.targetPos := by
  induction ys generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private lemma scanPrev_foldl_spec (k : ℕ) (σ_frames : List (List Bool))
    (u : Fin σ_frames.length) (j : ℕ) (hj : j ≤ σ_frames.length) :
    let σ := scheduleOfFrames k σ_frames
    let st := (σ_frames.take j).foldl (fun s a => scanPrevStep k (s, a))
      ⟨0, u.val, fun h => scheduleBlock σ u.val (some h), fun _ => 0, fun _ => none⟩
    st.cur = j ∧ st.target = u.val ∧
      st.pos = (fun h => scheduleBlock σ j (some h)) ∧
      ∀ h d,
        (st.prev (h, d) = none ↔
          ∀ i : Fin σ_frames.length, i.val < min j u.val → ¬ InWindow σ h (portBlock σ u h d) i) ∧
        (∀ i' d', st.prev (h, d) = some (i', d') ↔
          ∃ hi' : i' < σ_frames.length, i' < min j u.val ∧
            portBlock σ ⟨i', hi'⟩ h d' = portBlock σ u h d ∧
            ∀ m : Fin σ_frames.length, i' < m.val → m.val < min j u.val →
              ¬ InWindow σ h (portBlock σ u h d) m) := by
  intro σ
  induction j with
  | zero =>
    exact ⟨rfl, rfl, rfl, fun _ _ => ⟨by simp, fun _ _ => by simp⟩⟩
  | succ j ih =>
    have hj' : j < σ_frames.length := by omega
    obtain ⟨hcur, htgt, hpos, hprev⟩ := ih (by omega)
    rw [List.take_succ_eq_append_getElem hj', List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (σ_frames.take j).foldl (fun s a => scanPrevStep k (s, a))
      ⟨0, u.val, fun h => scheduleBlock σ u.val (some h), fun _ => 0, fun _ => none⟩
    have htpos : st.targetPos = fun h => scheduleBlock σ u.val (some h) :=
      scanPrev_foldl_targetPos k (σ_frames.take j) _
    dsimp only [scanPrevStep]
    refine ⟨by omega, htgt, funext fun h => by
      rw [hpos, scheduleBlock_succ _ hj' (some h)]
      rfl, fun h d => ?_⟩
    have hdiff : st.targetPos h + (d.val : ℤ) - 1 - st.pos h =
        portBlock σ u h d - scheduleBlock σ j (some h) := by
      rw [htpos, hpos]
      rfl
    have hin_iff : (-1 ≤ portBlock σ u h d - scheduleBlock σ j (some h) ∧
        portBlock σ u h d - scheduleBlock σ j (some h) ≤ 1) ↔
        InWindow σ h (portBlock σ u h d) ⟨j, hj'⟩ := by
      simp only [InWindow, abs_le]
      omega
    rw [hcur, htgt, hdiff]
    by_cases hju : j < u.val
    · have hmin_succ : min (j + 1) u.val = j + 1 := by omega
      have hmin_j : min j u.val = j := by omega
      by_cases hin : InWindow σ h (portBlock σ u h d) ⟨j, hj'⟩
      · rw [ite_eq_left ⟨hju, hin_iff.mpr hin⟩, hmin_succ]
        refine ⟨⟨(fun h => nomatch h),
          fun hall => absurd hin (hall ⟨j, hj'⟩ (Nat.lt_succ_self j))⟩, fun i' d' => ?_⟩
        rw [Option.some.injEq, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨hj', Nat.lt_succ_self j, ?_, fun m hm1 hm2 => by omega⟩
          rw [portOfDiff_eq_portOf σ ⟨j, hj'⟩ u h d hin, portBlock_portOf hin]
        · rintro ⟨hi', hi'lt, hpb, hbet⟩
          have hi_eq : i' = j := by
            by_contra hne
            exact hbet ⟨j, hj'⟩ (by dsimp only; omega) (Nat.lt_succ_self j) hin
          subst hi_eq
          refine ⟨rfl, ?_⟩
          rw [portOfDiff_eq_portOf σ ⟨i', hj'⟩ u h d hin]
          have hport := congrArg (portOf σ ⟨i', hj'⟩ h) hpb
          have hpo : portOf σ ⟨i', hi'⟩ h (portBlock σ ⟨i', hi'⟩ h d') = d' := by
            refine Fin.ext ?_
            have := d'.isLt
            simp only [portOf, portBlock]
            omega
          rw [hpo] at hport
          exact hport.symm
      · rw [ite_eq_right (fun hc => hin (hin_iff.mp hc.2)), hmin_succ]
        obtain ⟨hnone, hsome⟩ := hprev h d
        rw [hmin_j] at hnone hsome
        refine ⟨hnone.trans ⟨fun hall i hi => ?_, fun hall i hi => hall i (by omega)⟩,
          fun i' d' => (hsome i' d').trans ⟨fun ⟨hi', hi'lt, hpb, hbet⟩ =>
            ⟨hi', by omega, hpb, fun m hm1 hm2 => ?_⟩, fun ⟨hi', hi'lt, hpb, hbet⟩ => ?_⟩⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact hall i hlt
          · exact (Fin.ext heq : i = ⟨j, hj'⟩) ▸ hin
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt | heq
          · exact hbet m hm1 hlt
          · exact (Fin.ext heq : m = ⟨j, hj'⟩) ▸ hin
        · have hlt : i' < j := by
            by_contra hge
            have heq : i' = j := by omega
            subst heq
            exact hin (hpb ▸ inWindow_portBlock σ ⟨i', hj'⟩ h d')
          exact ⟨hi', hlt, hpb, fun m hm1 hm2 => hbet m hm1 (by omega)⟩
    · rw [ite_eq_right (fun hc => hju hc.1), show min (j + 1) u.val = min j u.val by omega]
      exact hprev h d

private lemma scanPrevAt_eq_prevSlot (k : ℕ) (σ_frames : List (List Bool))
    (u : Fin σ_frames.length) (h : Fin k) (d : Fin 3) :
    let σ := scheduleOfFrames k σ_frames
    scanPrevAt k u.val (fun h' => scheduleBlock σ u.val (some h')) σ_frames (h, d) =
      (prevSlot σ u h d).map fun p => (p.1.val, p.2) := by
  intro σ
  obtain ⟨-, -, -, hprev⟩ := scanPrev_foldl_spec k σ_frames u σ_frames.length le_rfl
  obtain ⟨hnone, hsome⟩ := hprev h d
  have hmin : min σ_frames.length u.val = u.val := Nat.min_eq_right u.isLt.le
  rw [hmin] at hnone hsome
  have htake : σ_frames.take σ_frames.length = σ_frames := List.take_length
  rw [htake] at hnone hsome
  unfold scanPrevAt
  cases hres : (σ_frames.foldl (fun s a => scanPrevStep k (s, a))
      ⟨0, u.val, fun h' => scheduleBlock σ u.val (some h'), fun _ => 0, fun _ => none⟩).prev (h,
          d) with
  | none =>
    symm
    rw [Option.map_eq_none_iff, prevSlot_eq_none_iff]
    exact fun i hi => hnone.mp hres i hi
  | some p =>
    obtain ⟨i', d'⟩ := p
    obtain ⟨hi', hi'lt, hpb, hbet⟩ := (hsome i' d').mp hres
    have hp : prevSlot σ u h d = some (⟨i', hi'⟩, d') :=
      prevSlot_eq_some_iff.mpr ⟨Fin.lt_def.mpr hi'lt, hpb, fun m hm1 hm2 => hbet m hm1 hm2⟩
    rw [hp, Option.map_some]

private lemma length_encFinite_fin3_lt (d : Fin 3) : (encFinite (Fin 3) d).length < 3 := by
  have := length_encFinite_lt d
  have hc : Nat.card (Fin 3) = 3 := by simp
  omega

private lemma scanPrev_foldl_len_bound (k : ℕ) (ys : List (List Bool)) (s : ScanPrevState k) :
    let r := ys.foldl (fun s a => scanPrevStep k (s, a)) s
    r.cur = s.cur + ys.length ∧ r.target = s.target ∧ r.targetPos = s.targetPos ∧
      (∀ h, (r.pos h).natAbs ≤ (s.pos h).natAbs + ys.length) ∧
      (∀ hd, (encPrevEntry (r.prev hd)).length ≤
        max (encPrevEntry (s.prev hd)).length (2 * (s.cur + ys.length).size + 8)) := by
  induction ys generalizing s with
  | nil => exact ⟨by simp, rfl, rfl, fun _ => by simp, fun _ => le_max_left _ _⟩
  | cons w ys ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (scanPrevStep k (s, w))
    have hscur : (scanPrevStep k (s, w)).cur = s.cur + 1 := rfl
    have hspos (h : Fin k) :
        (scanPrevStep k (s, w)).pos h = s.pos h + (decodeMoveVec k w (some h) : ℤ) := rfl
    have hm (h : Fin k) : ((decodeMoveVec k w (some h) : SignType) : ℤ).natAbs ≤ 1 := by
      cases decodeMoveVec k w (some h) <;> decide
    refine ⟨by omega, h2, h3, fun h => ?_, fun hd => ?_⟩
    · have h4' := h4 h
      rw [hspos h] at h4'
      have hadd := Int.natAbs_add_le (s.pos h) (decodeMoveVec k w (some h) : ℤ)
      have := hm h
      omega
    · have h5' := h5 hd
      have hsprev : (scanPrevStep k (s, w)).prev hd =
          if s.cur < s.target ∧
              -1 ≤ s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1 ∧
              s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1 ≤ 1 then
            some (s.cur, portOfDiff (s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1))
          else s.prev hd := rfl
      rw [hscur, hsprev, show s.cur + 1 + ys.length = s.cur + (ys.length + 1) by omega] at h5'
      split_ifs at h5'
      · have hfin := length_encFinite_fin3_lt
          (portOfDiff (s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1))
        have hnew : (encPrevEntry (some (s.cur,
            portOfDiff (s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1)))).length ≤
            2 * (s.cur + (ys.length + 1)).size + 8 := by
          have := Nat.size_le_size (by omega : s.cur ≤ s.cur + (ys.length + 1))
          enc_len [encPrevEntry, encOption_some, encNat_apply, Nat.size_eq_bits_len]
        exact h5'.trans (max_le (hnew.trans (le_max_right _ _)) (le_max_right _ _))
      · exact h5'

private lemma scanPrev_streamState_len_le (k : ℕ) (q : ScanPrevState k × List (List Bool))
    {j : ℕ} (hj : j ≤ q.2.length) :
    (encScanPrevState k (streamState q.1 (scanPrevStep k) q.2 j)).length ≤
      (64 * (k + 1) + 32) *
        (q.2.length.size + (encScanPrevState k q.1).length + listMax List.length q.2 + 4) := by
  obtain ⟨hcur, htgt, htp, hpos_abs, hprev_len⟩ := scanPrev_foldl_len_bound k (q.2.take j) q.1
  have htk : (q.2.take j).length = j := by rw [List.length_take, Nat.min_eq_left hj]
  set s := streamState q.1 (scanPrevStep k) q.2 j
  change ∀ h, (s.pos h).natAbs ≤ (q.1.pos h).natAbs + (q.2.take j).length at hpos_abs
  change ∀ hd, (encPrevEntry (s.prev hd)).length ≤
    max (encPrevEntry (q.1.prev hd)).length
      (2 * (q.1.cur + (q.2.take j).length).size + 8) at hprev_len
  have hinit_cur : q.1.cur.size ≤ (encScanPrevState k q.1).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using encScanPrevState_cur_length_le k q.1
  have hinit_tp : (encPi encIntBin s.targetPos).length ≤ (encScanPrevState k q.1).length :=
    htp ▸ encScanPrevState_targetPos_length_le k q.1
  have hs_tgt : (encNat s.target).length ≤ (encScanPrevState k q.1).length :=
    htgt ▸ encScanPrevState_target_length_le k q.1
  have hcur_sz : (q.1.cur + j).size ≤ (encScanPrevState k q.1).length + q.2.length.size + 1 :=
    ((Nat.size_le_size (by omega : q.1.cur + j ≤ q.1.cur + q.2.length)).trans
      (Nat.size_add_le _ _)).trans (by omega)
  have hs_cur : (encNat s.cur).length ≤ (encScanPrevState k q.1).length + q.2.length.size + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, show s.cur = q.1.cur + j from htk ▸ hcur]
    exact hcur_sz
  have hs_pos : (encPi encIntBin s.pos).length ≤
      k * (2 * ((encScanPrevState k q.1).length + q.2.length.size + 2) + 1) := by
    simpa only [Fintype.card_fin] using
      length_encPi_intBin_le_of_step (encScanPrevState_pos_length_le k q.1)
        (encScanPrevState_pos_length_le k q.1) fun h =>
          ((hpos_abs h).trans (Nat.add_le_add_left (by omega) _)).trans (le_max_right _ _)
  have hs_prev : (encPi encPrevEntry s.prev).length ≤
      (3 * k) * (2 * (2 * ((encScanPrevState k q.1).length + q.2.length.size) + 10) + 1) := by
    have h := length_encPi_le encPrevEntry s.prev
      (bound := 2 * ((encScanPrevState k q.1).length + q.2.length.size) + 10) fun hd => by
        have ha := hprev_len hd
        rw [htk] at ha
        have := (length_le_encPi encPrevEntry q.1.prev hd).trans
          (encScanPrevState_prev_length_le k q.1)
        omega
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm k 3] using h
  set A := q.2.length.size + (encScanPrevState k q.1).length + listMax List.length q.2 + 4
  have hmul_k1 : k * (2 * ((encScanPrevState k q.1).length + q.2.length.size + 2) + 1) ≤
      3 * ((k + 1) * A) :=
    (Nat.mul_le_mul (by omega : k ≤ k + 1) (by dsimp only [A]; omega :
      2 * ((encScanPrevState k q.1).length + q.2.length.size + 2) + 1 ≤ 3 * A)).trans_eq (by ring)
  have hmul_k2 :
      (3 * k) * (2 * (2 * ((encScanPrevState k q.1).length + q.2.length.size) + 10) + 1) ≤
      24 * ((k + 1) * A) :=
    (Nat.mul_le_mul (by omega : 3 * k ≤ 3 * (k + 1)) (by dsimp only [A]; omega :
      2 * (2 * ((encScanPrevState k q.1).length + q.2.length.size) + 10) + 1 ≤ 8 * A)).trans_eq
      (by ring)
  have hA_exp : (64 * (k + 1) + 32) * A = 64 * ((k + 1) * A) + 32 * A := by ring
  enc_len [encScanPrevState_apply, encScanPrevStateFields, hA_exp]

private lemma scanPrevStep_polyTime (k : ℕ) :
    ComputableInPolyTime (scanPrevStep k)
      (encProd (encScanPrevState k) encBits) (encScanPrevState k) := by
  have hfst := ComputableInPolyTime.fst (encScanPrevState k) encBits
  have hcur := encScanPrevState_cur_polyTime k hfst
  have htgt := encScanPrevState_target_polyTime k hfst
  have htp := encScanPrevState_targetPos_polyTime k hfst
  have hpos := encScanPrevState_pos_polyTime k hfst
  have hprev := encScanPrevState_prev_polyTime k hfst
  have hm : ComputableInPolyTime (fun p : ScanPrevState k × List Bool => decodeMoveVec k p.2)
      (encProd (encScanPrevState k) encBits) (encFinite (MoveVec k)) :=
    (Decoder.finite (MoveVec k)).computableInPolyTime.comp (by polytime)
  have hport_fn : ComputableInPolyTime portOfDiff encIntBin (encFinite (Fin 3)) := by
    polytime [portOfDiff]
  have _ := ComputableInPolyTime.binary_lt' hcur htgt
  refine encScanPrevState_mk_polyTime k (by polytime) htgt htp
    (ComputableInPolyTime.pi fun h => by
      have _ : ComputableInPolyTime
          (fun p : ScanPrevState k × List Bool => (decodeMoveVec k p.2 (some h) : ℤ))
          (encProd (encScanPrevState k) encBits) encIntBin :=
        (ComputableInPolyTime.of_finite (encIn := encFinite (MoveVec k))
          (encOut := encIntBin) fun m : MoveVec k => (m (some h) : ℤ)).comp hm
      have _ := (ComputableInPolyTime.pi_apply encIntBin h).comp hpos
      polytime)
    (ComputableInPolyTime.pi fun hd => by
      have htp_i := (ComputableInPolyTime.pi_apply encIntBin hd.1).comp htp
      have hpos_i := (ComputableInPolyTime.pi_apply encIntBin hd.1).comp hpos
      have hdiff : ComputableInPolyTime
          (fun p : ScanPrevState k × List Bool =>
            p.1.targetPos hd.1 + (hd.2.val : ℤ) - 1 - p.1.pos hd.1)
          (encProd (encScanPrevState k) encBits) encIntBin :=
        ComputableInPolyTime.intBin_sub'
          (ComputableInPolyTime.intBin_sub'
            (ComputableInPolyTime.intBin_add' htp_i (.const (hd.2.val : ℤ))) (.const 1)) hpos_i
      exact ComputableInPolyTime.ite_decide (by polytime)
        ((ComputableInPolyTime.optionSome (encProd encNat (encFinite (Fin 3)))).comp
          (hcur.prod (hport_fn.comp hdiff)))
        ((ComputableInPolyTime.pi_apply encPrevEntry hd).comp hprev))

/-- Private query record `(target, base, stream)` for `scanPrevAt_inO`. -/
private structure ScanPrevQuery (k : ℕ) where
  /-- Target epoch index `u`. -/
  target : ℕ
  /-- Work-head base positions `Fin k → ℤ`. -/
  base : Fin k → ℤ
  /-- Encoded frame stream `σFrames`. -/
  stream : List (List Bool)

noncomputable section

/-- Right-nested `encProd` layout for `ScanPrevQuery k`:
`encProd encNat (encProd (encPi (Index := Fin k) encIntBin) (encList encBits))` in field order
`(target, base, stream)`, with `target` in binary (`encNat`) and `base` using signed binary
integers (`encIntBin`). Purely private flattened helper layout; no public encoded words change. -/
private enc_structure encScanPrevQuery (k : ℕ) : ScanPrevQuery k where
  target : encNat,
  base : (encPi (Index := Fin k) encIntBin),
  stream : (encList encBits)

end

private lemma scanPrevAt_inO (k : ℕ) :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun p : ScanPrevQuery k => scanPrevAt k p.target p.base p.stream)
      (encScanPrevQuery k)
      (encPi encPrevEntry)
      (fun p => (encScanPrevQuery k p).length +
        (p.stream.length + 1) *
          (p.stream.length.size + p.target.size + (encPi encIntBin p.base).length +
            listMax List.length p.stream + 1) ^ d)
      (fun p => (encScanPrevQuery k p).length +
        (p.stream.length.size + p.target.size + (encPi encIntBin p.base).length +
          listMax List.length p.stream + 1) ^ d) := by
  have hinit : ComputableInOWithOutput
      (fun p : ScanPrevQuery k => (⟨0, p.target, p.base, fun _ => 0, fun _ => none⟩, p.stream))
      (encScanPrevQuery k) (encProd (encScanPrevState k) (encList encBits))
      (fun p => (encScanPrevQuery k p).length) (fun p => (encScanPrevQuery k p).length) :=
    ((encScanPrevState_mk_inO k (ComputableInOWithOutput.const 0)
        (encScanPrevQuery_target_inO k) (encScanPrevQuery_base_inO k)
        (ComputableInOWithOutput.const (encMid := encPi encIntBin) (fun _ => 0))
        (ComputableInOWithOutput.const (encMid := encPi encPrevEntry) (fun _ => none))).prod
      (encScanPrevQuery_stream_inO k)).mono 16
      (fun _ => by omega) (fun _ => by omega)
  let cInitLen : ℕ := 2 * (encPi encIntBin (fun _ : Fin k => (0 : ℤ))).length +
    (encPi encPrevEntry (fun _ : Fin k × Fin 3 => none)).length + 16
  refine streamFold_linear_inO (encIn := encScanPrevQuery k) (encS := encScanPrevState k)
    (encOut := encPi encPrevEntry) (C := 64 * (k + 1) + 32) (K := cInitLen + 4)
    (init := fun p => ⟨0, p.target, p.base, fun _ => 0, fun _ => none⟩)
    (elems := ScanPrevQuery.stream) (finish := ScanPrevState.prev)
    (B := fun p => p.stream.length.size + p.target.size + (encPi encIntBin p.base).length +
      listMax List.length p.stream + 1)
    hinit (scanPrevStep_polyTime k) (encScanPrevState_prev_polyTime k ComputableInPolyTime.id')
    (fun _ => rfl) (by omega) (fun q _ hj => scanPrev_streamState_len_le k q hj)
    (fun _ => by omega) fun p => ?_
  have hst : (encScanPrevState k ⟨0, p.target, p.base, fun _ => 0, fun _ => none⟩).length ≤
      4 * p.target.size + 4 * (encPi encIntBin p.base).length + cInitLen := by
    enc_len [cInitLen, encScanPrevState_apply, encScanPrevStateFields, encNat_apply,
      Nat.zero_bits, Nat.size_eq_bits_len]
  have h1 : cInitLen ≤ cInitLen * (p.stream.length.size + p.target.size +
      (encPi encIntBin p.base).length + listMax List.length p.stream + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [Nat.add_mul]
  omega

/-! #### Linear-time table lookup (`lookupRaw`) in `(J_idx, J_views)` or `(A_idx, A_views)` -/

/-- Fetch `views[pos]` (`headD []` of `views.drop pos`) when `pos < idx.length`. -/
private def fetchAt (views : List (List Bool)) (pos : ℕ) : List Bool :=
  (views.drop pos).headD []

private lemma fetchAt_inO :
    ComputableInOWithOutput (fun p : List (List Bool) × ℕ => fetchAt p.1 p.2)
      (encProd (encList encBits) encNat) encBits
      (fun p => (encProd (encList encBits) encNat p).length + p.2)
      (fun p => (encProd (encList encBits) encNat p).length + p.2) := by
  have hv := ComputableInOWithOutput.fst (encList encBits) encNat
  have hp :=
    ComputableInOWithOutput.natToUnary.comp (ComputableInOWithOutput.snd (encList encBits) encNat)
  have hdrop := ComputableInOWithOutput.drop' hv hp
  refine ((ComputableInOWithOutput.headD' (enc := encBits) []).comp_linear hdrop).mono 8
    (fun p => ?_) (fun p => ?_)
  all_goals
    enc_len [Function.comp_apply]

/-- Look up `target` in `(idx, views)`, returning `some (views[pos])` if
`findPosByVal target idx = some pos`. -/
private def lookupInTable (target : ℕ) (idx views : List (List Bool)) : Option (List Bool) :=
  (findPosByVal target idx).map (fetchAt views)

/-- Private input record `(target, idx, views)` for `lookupInTable_inO`, agreeing bit-for-bit
with `encProd encNat (encProd (encList encBits) (encList encBits))`. -/
private structure TableLookupIn where
  /-- Target epoch index to find. -/
  target : ℕ
  /-- Table index list. -/
  idx : List (List Bool)
  /-- Table view list. -/
  views : List (List Bool)

/-- Private right-nested encoding of `TableLookupIn`, agreeing bit-for-bit with
`encProd encNat (encProd (encList encBits) (encList encBits))`. -/
private enc_structure encTableLookupIn : TableLookupIn where
  target : encNat,
  idx : (encList encBits),
  views : (encList encBits)

private lemma lookupInTable_inO :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun p : TableLookupIn => lookupInTable p.target p.idx p.views)
      encTableLookupIn (encOption encBits)
      (fun p => (encTableLookupIn p).length +
        (p.idx.length + 1) *
          (p.idx.length.size + p.target.size + listMax List.length p.idx + 1) ^ d)
      (fun p => (encTableLookupIn p).length +
        (p.idx.length.size + p.target.size + listMax List.length p.idx + 1) ^ d) := by
  obtain ⟨d, hfind⟩ := findPosByVal_inO
  let eP := encTableLookupIn
  have hf := hfind.comp
    ((encTableLookupIn_target_inO.prod encTableLookupIn_idx_inO).mono
      (T' := fun p => (eP p).length) (S' := fun p => (eP p).length) 2
      (fun _ => by dsimp only [eP]; omega) (fun _ => by dsimp only [eP]; omega))
  have hbody : ComputableInOWithOutput (fun q : TableLookupIn × ℕ => some (fetchAt q.1.views q.2))
      (encProd eP encNat) (encOption encBits)
      (fun q => (encProd eP encNat q).length + q.2)
      (fun q => (encProd eP encNat q).length + q.2) :=
    (ComputableInOWithOutput.some'.comp_linear (fetchAt_inO.comp
      (((encTableLookupIn_views_inO.comp_linear (ComputableInOWithOutput.fst eP encNat)).prod
        (ComputableInOWithOutput.snd eP encNat)).mono
        (T' := fun q => (encProd eP encNat q).length) (S' := fun q => (encProd eP encNat q).length)
        2 (fun _ => by omega) (fun _ => by omega)))).mono 4
      (fun _ => by
        enc_len [Function.comp_apply, eP, encTableLookupIn_apply, encTableLookupInFields])
      (fun _ => by
        enc_len [Function.comp_apply, eP, encTableLookupIn_apply, encTableLookupInFields])
  have helim := ComputableInOWithOutput.optionElimWithInput
    (body := fun p pos => some (fetchAt p.views pos)) hf
    (ComputableInOWithOutput.const (encIn := eP) (encMid := encOption encBits) none) hbody
  refine ⟨d, (helim.of_enc_eq (g := fun p => lookupInTable p.target p.idx p.views) fun p => by
    cases h : findPosByVal p.target p.idx <;> simp [lookupInTable, h]).mono 16
    (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have hqlen : (encProd encNat (encList encBits) (p.target, p.idx)).length ≤ (eP p).length := by
      enc_len [eP, encTableLookupIn_apply, encTableLookupInFields]
    cases hfv : findPosByVal p.target p.idx with
    | none =>
      simp only [Function.comp_apply, hfv, Option.elim_none]
      dsimp only [eP] at hqlen ⊢
      omega
    | some pos =>
      simp only [Function.comp_apply, hfv, Option.elim_some]
      have hpos_le : pos ≤ (eP p).length :=
        (findPosByVal_eq_some_iff.mp hfv).1.le.trans ((length_le_length_encList encBits p.idx).trans
          (by enc_len [eP, encTableLookupIn_apply, encTableLookupInFields]))
      have hpos_enc : (encNat pos).length ≤ (eP p).length :=
        (length_encNat_le_self pos).trans hpos_le
      enc_len [eP] at hqlen hpos_le hpos_enc ⊢

/-- Look up `target` first in `(J_idx, J_views)`, falling back to `(A_idx, A_views)`. -/
private def lookupProvider (target : ℕ) (J_idx J_views A_idx A_views : List (List Bool)) :
    Option (List Bool) :=
  match lookupInTable target J_idx J_views with
  | some raw => some raw
  | none => lookupInTable target A_idx A_views

/-! ### Part 4: Local epoch verification and full PPST verifier -/

/-- Bundled local arguments for checking a single `b`-step epoch in polynomial time in
`(b + log q)` (independent of `|x|`, `q`, `|J|`, and `|A|`). -/
private structure LocalEpochBundle (k : ℕ) where
  b : ℕ
  J : Option (Fin k) → ℤ
  δ : Option (Fin k) → SignType
  u : ℕ
  prev : Fin k × Fin 3 → Option (ℕ × Fin 3)
  xWin : List Bool
  uRaw : List Bool
  ctrlPredOpt : Option (List Bool)
  workPredOpt : Fin k × Fin 3 → Option (List Bool)

noncomputable section

private enc_structure encLocalEpochBundle (k : ℕ) : LocalEpochBundle k where
  b : encUnary,
  J : (encPi (Index := Option (Fin k)) encIntBin),
  δ : (encFinite (MoveVec k)),
  u : encNat,
  prev : (encPi (Index := Fin k × Fin 3) encPrevEntry),
  xWin : encBits,
  uRaw : encBits,
  ctrlPredOpt : (encOption encBits),
  workPredOpt : (encPi (Index := Fin k × Fin 3) (encOption encBits))

end

private noncomputable def checkAcceptRaw (k : ℕ) (State : Type) [Finite State]
    (raw : List Bool) : Bool :=
  decide (((decoderEpochView k State).decode raw).ctrl.track = OutputSummary.accept)

private lemma computableInPolyTime_checkAcceptRaw (k : ℕ) (State : Type) [Finite State] :
    ComputableInPolyTime (checkAcceptRaw k State) encBits encBool :=
  ComputableInPolyTime.decide_eq'
    (encControlData_track_polyTime
      (encEpochView_ctrl_polyTime (decoderEpochView k State).computableInPolyTime))
    (.const OutputSummary.accept)

private noncomputable def checkLocalEpoch {k : ℕ} {State : Type} [Finite State]
    [DecidableEq State] (M : MultiTapeTM k Bool State) (B : LocalEpochBundle k) : Bool :=
  if B.b = 0 then false
  else if !B.ctrlPredOpt.isSome then false
  else if !((List.finRange k).all fun h =>
      (List.finRange 3).all fun d => (B.workPredOpt (h, d)).isSome) then false
  else
    let D := decoderEpochView k State
    let uView := D.decode B.uRaw
    let cIn : ControlData k State :=
      if B.u = 0 then ⟨some M.q₀, fun _ => 0, .empty⟩
      else (D.decode (B.ctrlPredOpt.getD [])).ctrl
    let slot (h : Fin k) (d : Fin 3) : List (Option Bool) :=
      match B.prev (h, d) with
      | none => List.replicate B.b none
      | some (_, d') => extractSlot B.b ((D.decode ((B.workPredOpt (h, d)).getD [])).win h) d'
    let wIn (h : Fin k) : List (Option Bool) := slot h 0 ++ slot h 1 ++ slot h 2
    let J_shift : Option (Fin k) → ℤ := Function.update B.J none (min (B.J none) 1)
    decide ((MultiTapePTM.ofDeterministic M).LocalIntervalStepData
      B.b B.xWin J_shift B.δ cIn wIn uView.ctrl uView.win (List.replicate B.b false))

private lemma computableInPolyTime_checkLocalEpoch {k : ℕ} {State : Type} [Finite State]
    [DecidableEq State] (M : MultiTapeTM k Bool State) :
    ComputableInPolyTime (checkLocalEpoch M) (encLocalEpochBundle k) encBool := by
  let eB := encLocalEpochBundle k
  have hid : ComputableInPolyTime (fun B : LocalEpochBundle k => B) eB eB :=
    ComputableInPolyTime.id'
  have hb := encLocalEpochBundle_b_polyTime k hid
  have hJ := encLocalEpochBundle_J_polyTime k hid
  have hδ := encLocalEpochBundle_δ_polyTime k hid
  have _ := encLocalEpochBundle_u_polyTime k hid
  have _ := encLocalEpochBundle_prev_polyTime k hid
  have hxWin := encLocalEpochBundle_xWin_polyTime k hid
  have huRaw := encLocalEpochBundle_uRaw_polyTime k hid
  have _ := encLocalEpochBundle_ctrlPredOpt_polyTime k hid
  have _ := encLocalEpochBundle_workPredOpt_polyTime k hid
  have hdec := (decoderEpochView k State).computableInPolyTime
  have hslot (h : Fin k) (d : Fin 3) : ComputableInPolyTime
      (fun B : LocalEpochBundle k =>
        match B.prev (h, d) with
        | none => List.replicate B.b none
        | some (_, d') =>
          extractSlot B.b
            (((decoderEpochView k State).decode ((B.workPredOpt (h, d)).getD [])).win h) d')
      eB (encList (encOption encBool)) := by
    have _ : ComputableInPolyTime (Fin.val : Fin 3 → ℕ) (encFinite (Fin 3)) encUnary :=
      .of_finite _
    have _ := encEpochView_win_polyTime
      (hdec.comp (by polytime : ComputableInPolyTime
        (fun p : LocalEpochBundle k × (ℕ × Fin 3) => (p.1.workPredOpt (h, d)).getD [])
        (encProd eB (encProd encNat (encFinite (Fin 3)))) encBits))
    exact ((by polytime : ComputableInPolyTime (fun B : LocalEpochBundle k => B.prev (h, d))
        eB encPrevEntry).optionElimWithInput
      (body := fun (B : LocalEpochBundle k) (p : ℕ × Fin 3) =>
        extractSlot B.b
          (((decoderEpochView k State).decode ((B.workPredOpt (h, d)).getD [])).win h) p.2)
      (ComputableInPolyTime.replicate hb (.const none)) (by polytime [extractSlot])).of_enc_eq
      fun B => by cases B.prev (h, d) <;> rfl
  have hJshift : ComputableInPolyTime
      (fun B : LocalEpochBundle k => Function.update B.J none (min (B.J none) 1))
      eB (encPi encIntBin) :=
    ComputableInPolyTime.pi_update hJ
      ((by polytime : ComputableInPolyTime
        (fun B : LocalEpochBundle k => if B.J none ≤ 1 then B.J none else 1)
        eB encIntBin).of_enc_eq fun B => by simp [min_def]) none
  have hcIn : ComputableInPolyTime
      (fun B : LocalEpochBundle k =>
        if B.u = 0 then (⟨some M.q₀, fun _ => 0, .empty⟩ : ControlData k State)
        else ((decoderEpochView k State).decode (B.ctrlPredOpt.getD [])).ctrl)
      eB encControlData := by
    have _ := encEpochView_ctrl_polyTime (hdec.comp (by polytime : ComputableInPolyTime
      (fun B : LocalEpochBundle k => B.ctrlPredOpt.getD []) eB encBits))
    polytime
  have hID := encIntervalData_mk_polyTime hxWin hb hJshift hδ hcIn
    (ComputableInPolyTime.pi fun h =>
      ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' (hslot h 0) (hslot h 1)) (hslot h 2))
    (encEpochView_ctrl_polyTime (hdec.comp huRaw))
    (encEpochView_win_polyTime (hdec.comp huRaw))
  have hstep := MultiTapePTM.computableInPolyTime_localIntervalStepData
    (MultiTapePTM.ofDeterministic M) hID ((ComputableInPolyTime.bitsReplicate false).comp hb)
  have hallW : ComputableInPolyTime
      (fun B : LocalEpochBundle k => (List.finRange k).all fun h =>
        (List.finRange 3).all fun d => (B.workPredOpt (h, d)).isSome) eB encBool :=
    ComputableInPolyTime.allConst _ fun h _ =>
      ComputableInPolyTime.allConst _ fun d _ => by polytime
  exact (ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hb (.const 0)) (.const false)
    ((ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome
      (encLocalEpochBundle_ctrlPredOpt_polyTime k hid))).ite (.const false)
      ((ComputableInPolyTime.bool_not.comp hallW).ite (.const false) hstep))).of_enc_eq
    fun _ => rfl

/-- Unpacked top-level components of `(x, ⟨u₁, w₂, u₃, w₄⟩)` (extracted in strictly linear time). -/
private structure PPSTUnpacked where
  x : List Bool
  b : ℕ
  σFrames : List (List Bool)
  JIdx : List (List Bool)
  JViews : List (List Bool)
  AIdx : List (List Bool)
  AViews : List (List Bool)
  idxJ : ℕ
  idxA : ℕ

private enc_structure encPPSTUnpacked : PPSTUnpacked where
  x : encBits,
  b : encNat,
  σFrames : (encList encBits),
  JIdx : (encList encBits),
  JViews : (encList encBits),
  AIdx : (encList encBits),
  AViews : (encList encBits),
  idxJ : encNat,
  idxA : encNat

private def extractXWin (p : List Bool × ℕ × ℤ) : List Bool :=
  let base := ((p.2.1 : ℤ) * (p.2.2 - 1)).toNat
  let lo := min base (p.1.length + 1)
  (p.1.drop lo).take (3 * p.2.1)

private def unpackPPST (q : List Bool × SigmaFourWitness) : PPSTUnpacked :=
  let u₁ := q.2.u₁
  let b := ofBits (undelimit u₁)
  let r₁ := dropDelimited u₁
  let σRaw := undelimit r₁
  let r₂ := dropDelimited r₁
  let JIdxRaw := undelimit r₂
  let JViewsRaw := dropDelimited r₂
  let u₃ := q.2.u₃
  let AIdxRaw := undelimit u₃
  let AViewsRaw := dropDelimited u₃
  ⟨q.1, b, frames σRaw, frames JIdxRaw, frames JViewsRaw, frames AIdxRaw, frames AViewsRaw,
    ofBits q.2.w₂, ofBits q.2.w₄⟩

private lemma unpackPPST_inO :
    ComputableInOWithOutput unpackPPST (encProd encBits encSigmaFourWitness) encPPSTUnpacked
      (fun q => (encProd encBits encSigmaFourWitness q).length)
      (fun q => (encProd encBits encSigmaFourWitness q).length) := by
  have hx := ComputableInOWithOutput.fst encBits encSigmaFourWitness
  have hw := ComputableInOWithOutput.snd encBits encSigmaFourWitness
  have hu₁ := encSigmaFourWitness_u₁_inO.comp_linear hw
  have hw₂ := encSigmaFourWitness_w₂_inO.comp_linear hw
  have hu₃ := encSigmaFourWitness_u₃_inO.comp_linear hw
  have hw₄ := encSigmaFourWitness_w₄_inO.comp_linear hw
  have hunf : ComputableInOWithOutput undelimit encBits encBits List.length List.length :=
    ComputableInOWithOutput.of_linear (.of_undelimit fun _ => rfl)
  have hdrp : ComputableInOWithOutput dropDelimited encBits encBits List.length List.length :=
    ComputableInOWithOutput.of_linear (.of_dropDelimited fun _ => rfl)
  have hfr : ComputableInOWithOutput frames encBits (encList encBits) List.length List.length :=
    computableInDegree_frames.inO_one
  have hb := ComputableInOWithOutput.bitsToNat.comp_linear (hunf.comp_linear hu₁)
  have hr₁ := hdrp.comp_linear hu₁
  have hσ := hfr.comp_linear (hunf.comp_linear hr₁)
  have hr₂ := hdrp.comp_linear hr₁
  have hJi := hfr.comp_linear (hunf.comp_linear hr₂)
  have hJv := hfr.comp_linear (hdrp.comp_linear hr₂)
  have hAi := hfr.comp_linear (hunf.comp_linear hu₃)
  have hAv := hfr.comp_linear (hdrp.comp_linear hu₃)
  have hiJ := ComputableInOWithOutput.bitsToNat.comp_linear hw₂
  have hiA := ComputableInOWithOutput.bitsToNat.comp_linear hw₄
  exact ((hx.prod (hb.prod (hσ.prod (hJi.prod (hJv.prod (hAi.prod (hAv.prod
    (hiJ.prod hiA)))))))).of_enc_eq (g := unpackPPST) (encC := encPPSTUnpacked)
    fun _ => rfl).mono 16
    (fun _ => by omega) (fun _ => by omega)

/-- Core PPST verifier on unpacked inputs. -/
private noncomputable def ppstCore {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) : Bool :=
  let q := U.σFrames.length
  if U.b = 0 then false
  else if q = 0 then false
  else
    match lookupInTable (q - 1) U.JIdx U.JViews with
    | none => false
    | some lastRaw =>
      if !checkAcceptRaw k State lastRaw then false
      else if !(U.idxJ < U.JIdx.length) then true
      else
        let v := ofBits (fetchAt U.JIdx U.idxJ)
        let vJRaw := fetchAt U.JViews U.idxJ
        if !(v < q) then false
        else
          match lookupInTable v U.AIdx U.AViews with
          | none => false
          | some vARaw =>
            if !(vARaw = vJRaw) then false
            else if !(U.idxA < U.AIdx.length) then true
            else
              let u := ofBits (fetchAt U.AIdx U.idxA)
              if !(u ≤ v) then false
              else
                let sp := scanPosAt k u U.σFrames
                let J_u := sp.savedPos
                let δ_u := sp.savedMove
                let prev_u := scanPrevAt k u (fun h => J_u (some h)) U.σFrames
                let uRaw := fetchAt U.AViews U.idxA
                let ctrlOpt : Option (List Bool) :=
                  if u = 0 then some []
                  else lookupProvider (u - 1) U.JIdx U.JViews U.AIdx U.AViews
                let workOpts : Fin k × Fin 3 → Option (List Bool) := fun hd =>
                  match prev_u hd with
                  | none => some []
                  | some (u', _) => lookupProvider u' U.JIdx U.JViews U.AIdx U.AViews
                let xWin := extractXWin (U.x, U.b, J_u none)
                checkLocalEpoch M ⟨U.b, J_u, δ_u, u, prev_u, xWin, uRaw, ctrlOpt, workOpts⟩

/-- Full PPST verifier on `(x, ⟨u₁, w₂, u₃, w₄⟩)`. -/
private noncomputable def ppstVerifier {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (q : List Bool × SigmaFourWitness) : Bool :=
  ppstCore M (unpackPPST q)

/-- Well-formedness conditions satisfied by honest unpacked PPST witnesses. -/
private def PPSTUnpacked.Honest (k : ℕ) (Cv : ℕ) (U : PPSTUnpacked) : Prop :=
  U.JIdx.length ≤ U.σFrames.length ∧
  U.AIdx.length ≤ U.σFrames.length ∧
  listMax List.length U.JIdx ≤ U.σFrames.length.size ∧
  listMax List.length U.AIdx ≤ U.σFrames.length.size ∧
  listMax List.length U.σFrames ≤ Nat.card (MoveVec k) ∧
  (∀ w ∈ U.JViews, w.length ≤ Cv * (U.b + 1)) ∧
  (∀ w ∈ U.AViews, w.length ≤ Cv * (U.b + 1)) ∧
  (∀ w ∈ U.JIdx, ofBits w < U.σFrames.length) ∧
  (∀ w ∈ U.AIdx, ofBits w < U.σFrames.length)

private lemma fetchAt_mem_or_nil (xs : List (List Bool)) (pos : ℕ) :
    fetchAt xs pos = [] ∨ fetchAt xs pos ∈ xs := by
  unfold fetchAt
  by_cases h : pos < xs.length
  · right
    have heq : (xs.drop pos).headD [] = xs[pos] := by
      rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem h, Option.getD_some]
    rw [heq]
    exact List.getElem_mem h
  · left
    rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt h)]
    rfl

private lemma fetchAt_eq_getElem {xs : List (List Bool)} {pos : ℕ} (h : pos < xs.length) :
    fetchAt xs pos = xs[pos] := by
  unfold fetchAt
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem h, Option.getD_some]

private lemma lookupInTable_mem_or_nil {target : ℕ} {idx views : List (List Bool)} {raw : List Bool}
    (h : lookupInTable target idx views = some raw) :
    raw = [] ∨ raw ∈ views := by
  unfold lookupInTable at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨pos, -, rfl⟩ := h
  exact fetchAt_mem_or_nil views pos

private lemma lookupProvider_mem_or_nil {target : ℕ} {Ji Jv Ai Av : List (List Bool)}
    {raw : List Bool} (h : lookupProvider target Ji Jv Ai Av = some raw) :
    raw = [] ∨ raw ∈ Jv ∨ raw ∈ Av := by
  unfold lookupProvider at h
  cases h1 : lookupInTable target Ji Jv with
  | some r =>
    rw [h1] at h
    injection h with hr
    subst hr
    rcases lookupInTable_mem_or_nil h1 with h0 | hm
    · exact Or.inl h0
    · exact Or.inr (Or.inl hm)
  | none =>
    rw [h1] at h
    rcases lookupInTable_mem_or_nil h with h0 | hm
    · exact Or.inl h0
    · exact Or.inr (Or.inr hm)

/-- Private 5-field input record `(target, jIdx, jViews, aIdx, aViews)` for `lookupProvider_inO`. -/
private structure ProviderLookupIn where
  /-- Target epoch index to look up. -/
  target : ℕ
  /-- `J`-table indices. -/
  jIdx : List (List Bool)
  /-- `J`-table views. -/
  jViews : List (List Bool)
  /-- `A`-table indices. -/
  aIdx : List (List Bool)
  /-- `A`-table views. -/
  aViews : List (List Bool)

/-- Private flattened right-nested `encProd` encoding of `ProviderLookupIn` (`target` in binary
`encNat`, `jIdx`, `jViews`, `aIdx`, `aViews` via `encList encBits`); purely private helper layout
(no public encoded words change). -/
private enc_structure encProviderLookupIn : ProviderLookupIn where
  target : encNat,
  jIdx : (encList encBits),
  jViews : (encList encBits),
  aIdx : (encList encBits),
  aViews : (encList encBits)

private lemma lookupProvider_inO :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun p : ProviderLookupIn => lookupProvider p.target p.jIdx p.jViews p.aIdx p.aViews)
      encProviderLookupIn
      (encOption encBits)
      (fun p =>
        (encProviderLookupIn p).length +
          (p.jIdx.length + p.aIdx.length + 1) *
            (p.jIdx.length.size + p.aIdx.length.size + p.target.size +
              listMax List.length p.jIdx + listMax List.length p.aIdx + 1) ^ d)
      (fun p =>
        (encProviderLookupIn p).length +
          (p.jIdx.length.size + p.aIdx.length.size + p.target.size +
            listMax List.length p.jIdx + listMax List.length p.aIdx + 1) ^ d) := by
  obtain ⟨d, hLk⟩ := lookupInTable_inO
  let eP := encProviderLookupIn
  have hJ := hLk.comp ((encTableLookupIn_mk_inO encProviderLookupIn_target_inO
      encProviderLookupIn_jIdx_inO encProviderLookupIn_jViews_inO).mono
    (T' := fun p => (eP p).length) (S' := fun p => (eP p).length) 4
    (fun _ => by dsimp only [eP]; omega) (fun _ => by dsimp only [eP]; omega))
  have hA := hLk.comp ((encTableLookupIn_mk_inO encProviderLookupIn_target_inO
      encProviderLookupIn_aIdx_inO encProviderLookupIn_aViews_inO).mono
    (T' := fun p => (eP p).length) (S' := fun p => (eP p).length) 4
    (fun _ => by dsimp only [eP]; omega) (fun _ => by dsimp only [eP]; omega))
  have helim := ComputableInOWithOutput.optionElimWithInput (body := fun _ raw => some raw) hJ hA
    (ComputableInOWithOutput.some'.comp_linear (ComputableInOWithOutput.snd eP encBits))
  refine ⟨d, (helim.of_enc_eq
    (g := fun p => lookupProvider p.target p.jIdx p.jViews p.aIdx p.aViews)
    fun p => by cases h : lookupInTable p.target p.jIdx p.jViews <;> simp [lookupProvider, h]).mono
    16 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have hlenJ : (encTableLookupIn ⟨p.target, p.jIdx, p.jViews⟩).length ≤ (eP p).length := by
      enc_len [eP, encTableLookupIn_apply, encTableLookupInFields,
        encProviderLookupIn_apply, encProviderLookupInFields]
    have hlenA : (encTableLookupIn ⟨p.target, p.aIdx, p.aViews⟩).length ≤ (eP p).length := by
      enc_len [eP, encTableLookupIn_apply, encTableLookupInFields,
        encProviderLookupIn_apply, encProviderLookupInFields]
    set M := p.jIdx.length.size + p.aIdx.length.size + p.target.size +
      listMax List.length p.jIdx + listMax List.length p.aIdx + 1
    have hpJ : (p.jIdx.length.size + p.target.size + listMax List.length p.jIdx + 1) ^ d ≤ M ^ d :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) d
    have hpA : (p.aIdx.length.size + p.target.size + listMax List.length p.aIdx + 1) ^ d ≤ M ^ d :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) d
    have h1 := Nat.mul_le_mul (by omega : p.jIdx.length + 1 ≤ p.jIdx.length + p.aIdx.length + 1) hpJ
    cases hJval : lookupInTable p.target p.jIdx p.jViews with
    | none =>
      simp only [Function.comp_apply, hJval, Option.elim_none]
      have h2 := Nat.mul_le_mul
        (by omega : p.aIdx.length + 1 ≤ p.jIdx.length + p.aIdx.length + 1) hpA
      dsimp only [eP, M] at hlenJ hlenA hpJ hpA h1 h2 ⊢
      omega
    | some raw =>
      simp only [Function.comp_apply, hJval, Option.elim_some]
      have hraw_le : raw.length ≤ (eP p).length :=
        (lookupInTable_mem_or_nil hJval).elim (fun h => by simp [h]) fun hmem =>
          (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
            p.jViews raw hmem).trans
            (by enc_len [eP, encProviderLookupIn_apply, encProviderLookupInFields])
      enc_len [eP, M] at hlenJ hlenA hpJ h1 hraw_le ⊢

/-- Private structured view of `List Bool × ℕ × ℤ` (`raw`, `blockWidth`, `blockIdx`) used inside
`extractXWin_inO`, agreeing bit-for-bit with `encProd encBits (encProd encNat encIntBin)`. -/
private structure ExtractXWinIn where
  /-- Input tape bitstring `x`. -/
  raw : List Bool
  /-- Block width `b`. -/
  blockWidth : ℕ
  /-- Signed head block index `j`. -/
  blockIdx : ℤ

/-- Private right-nested encoding of `ExtractXWinIn`, agreeing bit-for-bit with
`encProd encBits (encProd encNat encIntBin)`. -/
private enc_structure encExtractXWinIn : ExtractXWinIn where
  raw : encBits,
  blockWidth : encNat,
  blockIdx : encIntBin

private lemma extractXWin_inO :
    ∃ d : ℕ,
      ComputableInOWithOutput extractXWin (encProd encBits (encProd encNat encIntBin)) encBits
      (fun p => (encProd encBits (encProd encNat encIntBin) p).length + p.2.1 +
        (p.2.1.size + p.2.2.natAbs.size + 1) ^ d)
      (fun p => (encProd encBits (encProd encNat encIntBin) p).length + p.2.1 +
        (p.2.1.size + p.2.2.natAbs.size + 1) ^ d) := by
  have hx := encExtractXWinIn_raw_inO
  have hb := encExtractXWinIn_blockWidth_inO
  have hj := encExtractXWinIn_blockIdx_inO
  obtain ⟨Tbs, Sbs, hTbs, hSbs, hBs⟩ :=
    (show ComputableInPolyTime (fun p : ℕ × ℤ => ((p.1 : ℤ) * (p.2 - 1)).toNat)
      (encProd encNat encIntBin) encNat by polytime).exists_computableInO
  obtain ⟨c1, d1, hTbs_le⟩ := hTbs.exists_le
  obtain ⟨c2, d2, hSbs_le⟩ := hSbs.exists_le
  let d := max d1 d2 + 1
  let P (p : ExtractXWinIn) := (p.blockWidth.size + p.blockIdx.natAbs.size + 1) ^ d
  have hbd (p : ExtractXWinIn) {f : ℕ × ℤ → ℕ} {c e : ℕ} (hc : c ≤ c1 + c2 + 1) (he : e ≤ d)
      (hf : f (p.blockWidth, p.blockIdx) ≤
        c * ((encProd encNat encIntBin (p.blockWidth, p.blockIdx)).length + 1) ^ e) :
      (encExtractXWinIn p).length + (encExtractXWinIn p).length + f (p.blockWidth, p.blockIdx) ≤
        ((c1 + c2 + 1) * 4 ^ d + 2) * ((encExtractXWinIn p).length + P p + 1) := by
    have hlen : (encProd encNat encIntBin (p.blockWidth, p.blockIdx)).length + 1 ≤
        4 * (p.blockWidth.size + p.blockIdx.natAbs.size + 1) := by
      enc_len [encNat_apply, Nat.size_eq_bits_len, length_encIntBin]
    have h1 : f (p.blockWidth, p.blockIdx) ≤ ((c1 + c2 + 1) * 4 ^ d) * P p :=
      calc _ ≤ c * ((encProd encNat encIntBin (p.blockWidth, p.blockIdx)).length + 1) ^ d :=
            hf.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos _) he))
        _ ≤ c * (4 * (p.blockWidth.size + p.blockIdx.natAbs.size + 1)) ^ d :=
            Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
        _ = (c * 4 ^ d) * P p := by rw [mul_pow, Nat.mul_assoc]
        _ ≤ ((c1 + c2 + 1) * 4 ^ d) * P p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    set L := (encExtractXWinIn p).length
    set C := (c1 + c2 + 1) * 4 ^ d
    have hexp : (C + 2) * (L + P p + 1) = C * L + C * P p + C + 2 * L + 2 * P p + 2 := by ring
    omega
  have hbase : ComputableInOWithOutput
      (fun p : ExtractXWinIn => ((p.blockWidth : ℤ) * (p.blockIdx - 1)).toNat)
      encExtractXWinIn encNat
      (fun p => (encExtractXWinIn p).length + P p) (fun p => (encExtractXWinIn p).length + P p) :=
    (hBs.comp (hb.prod hj)).mono ((c1 + c2 + 1) * 4 ^ d + 2)
      (fun p => hbd p (by omega) (by omega) (hTbs_le _))
      (fun p => hbd p (by omega) (by omega) (hSbs_le _))
  have hxlen1 := (ComputableInOWithOutput.of_linear ComputableInDegree.natSucc).comp_linear
    (ComputableInOWithOutput.lengthNat.comp_linear hx)
  have hminNat :
    ComputableInOWithOutput (fun q : ℕ × ℕ => min q.1 q.2) (encProd encNat encNat) encNat
      (fun q => (encProd encNat encNat q).length) (fun q => (encProd encNat encNat q).length) :=
    (((ComputableInOWithOutput.of_linear ComputableInDegree.natLe).ite
        (ComputableInOWithOutput.fst encNat encNat)
          (ComputableInOWithOutput.snd encNat encNat)).of_enc_eq fun q => by
      simp [min_def]).mono 4 (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)
  have hloU : ComputableInOWithOutput (fun p : ExtractXWinIn =>
      min ((p.blockWidth : ℤ) * (p.blockIdx - 1)).toNat (p.raw.length + 1))
      encExtractXWinIn encUnary
      (fun p => (encExtractXWinIn p).length + P p)
      (fun p => (encExtractXWinIn p).length + P p) := by
    refine
      (ComputableInOWithOutput.natToUnary.comp (hminNat.comp_linear (hbase.prod hxlen1))).mono 8
      (fun p => ?_) (fun p => ?_)
    all_goals
      have h1 : min ((p.blockWidth : ℤ) * (p.blockIdx - 1)).toNat (p.raw.length + 1) ≤
          p.raw.length + 1 := Nat.min_le_right _ _
      enc_len [Function.comp_apply, encExtractXWinIn_apply, encExtractXWinInFields]
  have hbU := ComputableInOWithOutput.natToUnary.comp hb
  have hrep (m n : ℕ) : encUnary (m + n) = encUnary m ++ encUnary n := by
    simp only [encUnary_apply, List.replicate_add]
  have h3bU :
    ComputableInOWithOutput (fun p : ExtractXWinIn => 3 * p.blockWidth) encExtractXWinIn encUnary
      (fun p => (encExtractXWinIn p).length + p.blockWidth)
      (fun p => (encExtractXWinIn p).length + p.blockWidth) :=
    (hbU.append (hbU.append hbU (encOut := encUnary) (g := fun p => 2 * p.blockWidth) fun p =>
      (congrArg encUnary (by ring : 2 * p.blockWidth = p.blockWidth + p.blockWidth)).trans
        (hrep p.blockWidth p.blockWidth))
      (encOut := encUnary) (g := fun p => 3 * p.blockWidth) fun p =>
        (congrArg encUnary (by ring : 3 * p.blockWidth = p.blockWidth + 2 * p.blockWidth)).trans
          (hrep p.blockWidth (2 * p.blockWidth))).mono 4
      (fun _ => by omega) (fun _ => by omega)
  refine ⟨d, (((hx.bitsDrop' hloU).bitsTake' h3bU).of_encIn_eq
    (fun p : List Bool × ℕ × ℤ => ⟨p.1, p.2.1, p.2.2⟩) fun _ => rfl).mono 8
    (fun ⟨_, _, _⟩ => ?_) (fun ⟨_, _, _⟩ => ?_)⟩
  all_goals
    simp only [Function.comp_apply, encExtractXWinIn_apply, encExtractXWinInFields, P]
    omega

/-- Local epoch bundle extracted from a `PPSTUnpacked` input. -/
private noncomputable def ppstLocalBundle (k : ℕ) (U : PPSTUnpacked) : LocalEpochBundle k :=
  ⟨U.b, (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos,
    (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedMove,
    ofBits (fetchAt U.AIdx U.idxA),
    scanPrevAt k (ofBits (fetchAt U.AIdx U.idxA))
      (fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h))
      U.σFrames,
    extractXWin (U.x, U.b,
      (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos none),
    fetchAt U.AViews U.idxA,
    if ofBits (fetchAt U.AIdx U.idxA) = 0 then some []
    else lookupProvider (ofBits (fetchAt U.AIdx U.idxA) - 1) U.JIdx U.JViews U.AIdx U.AViews,
    fun hd => match scanPrevAt k (ofBits (fetchAt U.AIdx U.idxA))
        (fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h))
        U.σFrames hd with
      | none => some []
      | some (u', _) => lookupProvider u' U.JIdx U.JViews U.AIdx U.AViews⟩

private abbrev ppstBudget (dScan dLoc : ℕ) (U : PPSTUnpacked) : ℕ :=
  (encPPSTUnpacked U).length +
    (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
    (U.b + U.σFrames.length.size + 1) ^ dLoc

private lemma ppstBudget_mono {dS₁ dS₂ dL₁ dL₂ : ℕ} (hS : dS₁ ≤ dS₂) (hL : dL₁ ≤ dL₂)
    (U : PPSTUnpacked) : ppstBudget dS₁ dL₁ U ≤ ppstBudget dS₂ dL₂ U :=
  Nat.add_le_add
    (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hS)) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) hL)

private lemma one_le_ppstBudget (dS dL : ℕ) (U : PPSTUnpacked) : 1 ≤ ppstBudget dS dL U :=
  (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)

/-- A function `f` is `ComputableInOWithOutput` within a constant multiple of
`ppstBudget dScan dLoc`
on inputs satisfying `P`. -/
private def HasPPSTBudget {α β : Type} (encIn : α ↪ List Bool) (toU : α → PPSTUnpacked)
    (P : α → Prop) (encOut : β ↪ List Bool) (f : α → β) : Prop :=
  ∃ (T S : α → ℕ), ComputableInOWithOutput f encIn encOut T S ∧
    ∃ (C dScan dLoc : ℕ), ∀ a, P a → T a ≤ C * ppstBudget dScan dLoc (toU a)

private abbrev HasPPSTBudgetU {β : Type} (P : PPSTUnpacked → Prop)
    (encOut : β ↪ List Bool) (f : PPSTUnpacked → β) : Prop :=
  HasPPSTBudget encPPSTUnpacked (fun U => U) P encOut f

private lemma HasPPSTBudget.mono_pred {α β : Type} {encIn : α ↪ List Bool}
    {toU : α → PPSTUnpacked} {P Q : α → Prop} {encOut : β ↪ List Bool} {f : α → β}
    (hf : HasPPSTBudget encIn toU P encOut f) (hQP : ∀ a, Q a → P a) :
    HasPPSTBudget encIn toU Q encOut f :=
  let ⟨T, S, hfO, C, dS, dL, hT⟩ := hf
  ⟨T, S, hfO, C, dS, dL, fun a ha => hT a (hQP a ha)⟩

private lemma HasPPSTBudget.of_enc_eq {α β γ : Type} {encIn : α ↪ List Bool}
    {toU : α → PPSTUnpacked} {P : α → Prop} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β} {g : α → γ}
    (hf : HasPPSTBudget encIn toU P encB f) (heq : ∀ a, encC (g a) = encB (f a)) :
    HasPPSTBudget encIn toU P encC g :=
  let ⟨T, S, hfO, hB⟩ := hf
  ⟨T, S, hfO.of_enc_eq heq, hB⟩

private lemma HasPPSTBudget.of_linear {α β : Type} {encIn : α ↪ List Bool}
    {toU : α → PPSTUnpacked} {P : α → Prop} {encOut : β ↪ List Bool} {f : α → β}
    (hf :
      ComputableInOWithOutput f encIn encOut (fun a => (encIn a).length)
      (fun a => (encIn a).length))
    {K : ℕ} (hK : ∀ a, P a → (encIn a).length ≤ K * (encPPSTUnpacked (toU a)).length + K) :
    HasPPSTBudget encIn toU P encOut f :=
  ⟨_, _, hf, 2 * K, 0, 0, fun a ha => by
    have h1 := hK a ha
    have hN : (encPPSTUnpacked (toU a)).length ≤ ppstBudget 0 0 (toU a) :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have h1b := one_le_ppstBudget 0 0 (toU a)
    have hKM := Nat.mul_le_mul_left K hN
    have hK1 := Nat.mul_le_mul_left K h1b
    have hexp : 2 * K * ppstBudget 0 0 (toU a) =
        K * ppstBudget 0 0 (toU a) + K * ppstBudget 0 0 (toU a) := by ring
    omega⟩

private lemma HasPPSTBudget.of_linearU {β : Type} {P : PPSTUnpacked → Prop}
    {encOut : β ↪ List Bool} {f : PPSTUnpacked → β}
    (hf : ComputableInOWithOutput f encPPSTUnpacked encOut
      (fun U => (encPPSTUnpacked U).length) (fun U => (encPPSTUnpacked U).length)) :
    HasPPSTBudgetU P encOut f :=
  .of_linear hf (K := 1) fun _ _ => by omega

private lemma HasPPSTBudget.comp_linear {α β γ : Type} {encIn : α ↪ List Bool}
    {toU : α → PPSTUnpacked} {P : α → Prop} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {g : β → γ} {f : α → β}
    (hf : HasPPSTBudget encIn toU P encMid f)
    (hg :
      ComputableInOWithOutput g encMid encOut (fun b => (encMid b).length)
      (fun b => (encMid b).length)) :
    HasPPSTBudget encIn toU P encOut (fun a => g (f a)) :=
  let ⟨T, S, hfO, hB⟩ := hf
  ⟨T, S, hg.comp_linear hfO, hB⟩

private lemma HasPPSTBudget.not' {α : Type} {encIn : α ↪ List Bool}
    {toU : α → PPSTUnpacked} {P : α → Prop} {f : α → Bool}
    (hf : HasPPSTBudget encIn toU P encBool f) :
    HasPPSTBudget encIn toU P encBool (fun a => !f a) :=
  let ⟨T, S, hfO, hB⟩ := hf
  ⟨T, S, hfO.not', hB⟩

private lemma HasPPSTBudget.prod {α β γ : Type} {encIn : α ↪ List Bool}
    {toU : α → PPSTUnpacked} {P : α → Prop} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β} {g : α → γ}
    (hf : HasPPSTBudget encIn toU P encB f) (hg : HasPPSTBudget encIn toU P encC g) :
    HasPPSTBudget encIn toU P (encProd encB encC) (fun a => (f a, g a)) := by
  obtain ⟨T₁, S₁, hfO, C₁, dS₁, dL₁, h₁⟩ := hf
  obtain ⟨T₂, S₂, hgO, C₂, dS₂, dL₂, h₂⟩ := hg
  refine ⟨_, _, hfO.prod hgO, C₁ + C₂, max dS₁ dS₂, max dL₁ dL₂, fun a ha => ?_⟩
  have hb₁ := (h₁ a ha).trans (Nat.mul_le_mul_left C₁
    (ppstBudget_mono (le_max_left dS₁ dS₂) (le_max_left dL₁ dL₂) (toU a)))
  have hb₂ := (h₂ a ha).trans (Nat.mul_le_mul_left C₂
    (ppstBudget_mono (le_max_right dS₁ dS₂) (le_max_right dL₁ dL₂) (toU a)))
  rw [Nat.add_mul]
  exact Nat.add_le_add hb₁ hb₂

private lemma HasPPSTBudget.comp {α β γ : Type} {encIn : α ↪ List Bool}
    {toU : α → PPSTUnpacked} {P : α → Prop} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {g : β → γ} {Tg Sg : β → ℕ} {f : α → β}
    (hf : HasPPSTBudget encIn toU P encMid f)
    (hg : ComputableInOWithOutput g encMid encOut Tg Sg)
    {Cg dSg dLg : ℕ} (hTg : ∀ a, P a → Tg (f a) ≤ Cg * ppstBudget dSg dLg (toU a)) :
    HasPPSTBudget encIn toU P encOut (fun a => g (f a)) := by
  obtain ⟨Tf, Sf, hfO, Cf, dSf, dLf, hTf⟩ := hf
  refine ⟨_, _, hg.comp hfO, Cf + Cg, max dSf dSg, max dLf dLg, fun a ha => ?_⟩
  have h1 := (hTf a ha).trans (Nat.mul_le_mul_left Cf
    (ppstBudget_mono (le_max_left dSf dSg) (le_max_left dLf dLg) (toU a)))
  have h2 := (hTg a ha).trans (Nat.mul_le_mul_left Cg
    (ppstBudget_mono (le_max_right dSf dSg) (le_max_right dLf dLg) (toU a)))
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

private lemma HasPPSTBudget.comp_poly {α β γ : Type} {encIn : α ↪ List Bool}
    {toU : α → PPSTUnpacked} {P : α → Prop} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {g : β → γ} {f : α → β}
    (hf : HasPPSTBudget encIn toU P encMid f)
    (hg : ComputableInPolyTime g encMid encOut)
    {M : ℕ} (hlen : ∀ a, P a →
      (encMid (f a)).length + 1 ≤ M * ((toU a).b + (toU a).σFrames.length.size + 1)) :
    HasPPSTBudget encIn toU P encOut (fun a => g (f a)) := by
  obtain ⟨Tg, Sg, hTg, -, hgO⟩ := hg.exists_computableInO
  obtain ⟨c, d, hc⟩ := hTg.exists_le
  refine hf.comp hgO (Cg := c * M ^ d) (dSg := 0) (dLg := d) fun a ha => ?_
  calc Tg (f a)
      ≤ c * ((encMid (f a)).length + 1) ^ d := hc (f a)
    _ ≤ c * (M * ((toU a).b + (toU a).σFrames.length.size + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (hlen a ha) d)
    _ = (c * M ^ d) * ((toU a).b + (toU a).σFrames.length.size + 1) ^ d := by
        rw [mul_pow, Nat.mul_assoc]
    _ ≤ (c * M ^ d) * ppstBudget 0 d (toU a) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

private lemma HasPPSTBudget.comp_fst {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {P : PPSTUnpacked × β → Prop} {Q : PPSTUnpacked → Prop} {f : PPSTUnpacked → γ}
    (hf : HasPPSTBudgetU Q encC f)
    (hQ : ∀ q, P q → Q q.1)
    {K : ℕ} (hK : ∀ q, P q →
      (encProd encPPSTUnpacked encB q).length ≤ K * (encPPSTUnpacked q.1).length + K) :
    HasPPSTBudget (encProd encPPSTUnpacked encB) Prod.fst P encC (fun q => f q.1) := by
  obtain ⟨Tf, Sf, hfO, Cf, dS, dL, hTf⟩ := hf
  exact (HasPPSTBudget.of_linear (ComputableInOWithOutput.fst encPPSTUnpacked encB) hK).comp hfO
    (Cg := Cf) (dSg := dS) (dLg := dL) fun q hq => hTf q.1 (hQ q hq)

private lemma HasPPSTBudget.ite {α β : Type} {encIn : α ↪ List Bool}
    {toU : α → PPSTUnpacked} {P : α → Prop} {encOut : β ↪ List Bool}
    {c : α → Bool} {t e : α → β}
    (hc : HasPPSTBudget encIn toU P encBool c)
    (ht : HasPPSTBudget encIn toU (fun a => P a ∧ c a = true) encOut t)
    (he : HasPPSTBudget encIn toU (fun a => P a ∧ c a = false) encOut e) :
    HasPPSTBudget encIn toU P encOut (fun a => if c a then t a else e a) := by
  obtain ⟨Tc, Sc, hcO, Cc, dSc, dLc, hTc⟩ := hc
  obtain ⟨Tt, St, htO, Ct, dSt, dLt, hTt⟩ := ht
  obtain ⟨Te, Se, heO, Ce, dSe, dLe, hTe⟩ := he
  let dS := max dSc (max dSt dSe)
  let dL := max dLc (max dLt dLe)
  refine ⟨_, _, hcO.ite htO heO, Cc + max Ct Ce, dS, dL, fun a ha => ?_⟩
  have h1 := (hTc a ha).trans (Nat.mul_le_mul_left Cc
    (ppstBudget_mono (le_max_left dSc (max dSt dSe)) (le_max_left dLc (max dLt dLe)) (toU a)))
  have hbr : (if c a = true then Tt a else Te a) ≤ max Ct Ce * ppstBudget dS dL (toU a) := by
    cases hca : c a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ((hTe a ⟨ha, hca⟩).trans (Nat.mul_le_mul_right _ (le_max_right Ct Ce))).trans
        (Nat.mul_le_mul_left _ (ppstBudget_mono
          ((le_max_right dSt dSe).trans (le_max_right dSc _))
          ((le_max_right dLt dLe).trans (le_max_right dLc _)) (toU a)))
    · simp only [↓reduceIte]
      exact ((hTt a ⟨ha, hca⟩).trans (Nat.mul_le_mul_right _ (le_max_left Ct Ce))).trans
        (Nat.mul_le_mul_left _ (ppstBudget_mono
          ((le_max_left dSt dSe).trans (le_max_right dSc _))
          ((le_max_left dLt dLe).trans (le_max_right dLc _)) (toU a)))
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 hbr

private lemma HasPPSTBudget.optionElim {β γ : Type} {P : PPSTUnpacked → Prop}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {value : PPSTUnpacked → Option β} {fallback : PPSTUnpacked → γ}
    {body : PPSTUnpacked → β → γ}
    (hval : HasPPSTBudgetU P (encSilentOption encB) value)
    (hfb : HasPPSTBudgetU (fun U => P U ∧ value U = none) encC fallback)
    (hbody : HasPPSTBudget (encProd encPPSTUnpacked encB) Prod.fst
      (fun q => P q.1 ∧ value q.1 = some q.2) encC (fun q => body q.1 q.2)) :
    HasPPSTBudgetU P encC (fun U => (value U).elim (fallback U) (body U)) := by
  obtain ⟨Tv, Sv, hvO, Cv, dSv, dLv, hTv⟩ := hval
  obtain ⟨Tf, Sf, hfO, Cf, dSf, dLf, hTf⟩ := hfb
  obtain ⟨Tb, Sb, hbO, Cb, dSb, dLb, hTb⟩ := hbody
  let dS := max dSv (max dSf dSb)
  let dL := max dLv (max dLf dLb)
  refine
    ⟨_, _, ComputableInOWithOutput.optionElimWithInput hvO hfO hbO, 2 * Cv + 1 + max Cf Cb, dS, dL,
    fun U hU => ?_⟩
  have h1 : Tv U ≤ Cv * ppstBudget dS dL U := (hTv U hU).trans (Nat.mul_le_mul_left Cv
    (ppstBudget_mono (le_max_left dSv (max dSf dSb)) (le_max_left dLv (max dLf dLb)) U))
  have hN : (encPPSTUnpacked U).length ≤ ppstBudget dS dL U :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hbr : (value U).elim (Tf U) (fun b => Tb (U, b)) ≤ max Cf Cb * ppstBudget dS dL U := by
    cases hvu : value U with
    | none =>
      simp only [Option.elim_none]
      exact ((hTf U ⟨hU, hvu⟩).trans (Nat.mul_le_mul_right _ (le_max_left Cf Cb))).trans
        (Nat.mul_le_mul_left _ (ppstBudget_mono
          ((le_max_left dSf dSb).trans (le_max_right dSv _))
          ((le_max_left dLf dLb).trans (le_max_right dLv _)) U))
    | some b =>
      simp only [Option.elim_some]
      exact ((hTb (U, b) ⟨hU, hvu⟩).trans (Nat.mul_le_mul_right _ (le_max_right Cf Cb))).trans
        (Nat.mul_le_mul_left _ (ppstBudget_mono
          ((le_max_right dSf dSb).trans (le_max_right dSv _))
          ((le_max_right dLf dLb).trans (le_max_right dLv _)) U))
  have hexp : (2 * Cv + 1 + max Cf Cb) * ppstBudget dS dL U =
      2 * (Cv * ppstBudget dS dL U) + ppstBudget dS dL U + max Cf Cb * ppstBudget dS dL U := by
    ring
  dsimp only
  omega

private lemma ppst_scan_step_le {U : PPSTUnpacked} {len m a B d M K : ℕ}
    (hlen : len ≤ K * (encPPSTUnpacked U).length + K)
    (hm : m ≤ M * (U.σFrames.length + 1))
    (ha : a ≤ B * (U.σFrames.length.size + 1)) :
    len + m * a ^ d ≤ (M * B ^ d + 2 * K) * ppstBudget d 0 U := by
  have h1 := one_le_ppstBudget d 0 U
  have hN : (encPPSTUnpacked U).length ≤ ppstBudget d 0 U :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hS : (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ d ≤ ppstBudget d 0 U :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hpow : m * a ^ d ≤ M * B ^ d * ppstBudget d 0 U :=
    calc m * a ^ d ≤ (M * (U.σFrames.length + 1)) * (B * (U.σFrames.length.size + 1)) ^ d :=
          Nat.mul_le_mul hm (Nat.pow_le_pow_left ha d)
      _ = M * B ^ d * ((U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ d) := by
          rw [mul_pow]
          ring
      _ ≤ M * B ^ d * ppstBudget d 0 U := Nat.mul_le_mul_left _ hS
  have hlenB : len ≤ 2 * K * ppstBudget d 0 U := by
    have hKN := Nat.mul_le_mul_left K hN
    have hK1 := Nat.mul_le_mul_left K h1
    have hexp : 2 * K * ppstBudget d 0 U = K * ppstBudget d 0 U + K * ppstBudget d 0 U := by ring
    omega
  rw [Nat.add_mul]
  exact (Nat.add_le_add hlenB hpow).trans_eq (Nat.add_comm _ _)

private lemma PPSTUnpacked.Honest.idxA_setup {k Cv : ℕ} {U : PPSTUnpacked}
    (hU : U.Honest k Cv) (hiA : U.idxA < U.AIdx.length) :
    U.idxA ≤ (encPPSTUnpacked U).length ∧
    ofBits (fetchAt U.AIdx U.idxA) < U.σFrames.length ∧
    ∀ head, ((scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos head).natAbs ≤
      U.σFrames.length := by
  have hqN : U.σFrames.length ≤ (encPPSTUnpacked U).length :=
    (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)
  have hsp := scanPos_foldl_inv k U.σFrames (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames.length le_rfl
  rw [List.take_length] at hsp
  exact ⟨hiA.le.trans (hU.2.1.trans hqN),
    hU.2.2.2.2.2.2.2.2 _ (fetchAt_eq_getElem hiA ▸ List.getElem_mem hiA), hsp.2.2.2.2.1⟩

private lemma PPSTUnpacked.Honest.idxJ_setup {k Cv : ℕ} {U : PPSTUnpacked}
    (hU : U.Honest k Cv) (hiJ : U.idxJ < U.JIdx.length) :
    U.idxJ ≤ (encPPSTUnpacked U).length ∧
    ofBits (fetchAt U.JIdx U.idxJ) < U.σFrames.length := by
  have hqN : U.σFrames.length ≤ (encPPSTUnpacked U).length :=
    (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)
  exact ⟨hiJ.le.trans (hU.1.trans hqN),
    hU.2.2.2.2.2.2.2.1 _ (fetchAt_eq_getElem hiJ ▸ List.getElem_mem hiJ)⟩

private lemma HasPPSTBudget.fetchAt {P : PPSTUnpacked → Prop}
    {xs : PPSTUnpacked → List (List Bool)} {idx : PPSTUnpacked → ℕ}
    (hxs : ComputableInOWithOutput xs encPPSTUnpacked (encList encBits)
      (fun U => (encPPSTUnpacked U).length) (fun U => (encPPSTUnpacked U).length))
    (hidx : ComputableInOWithOutput idx encPPSTUnpacked encNat
      (fun U => (encPPSTUnpacked U).length) (fun U => (encPPSTUnpacked U).length))
    (hxsN : ∀ U, P U → (encList encBits (xs U)).length ≤ (encPPSTUnpacked U).length)
    (hidxN : ∀ U, P U → idx U ≤ (encPPSTUnpacked U).length) :
    HasPPSTBudgetU P encBits (fun U => fetchAt (xs U) (idx U)) :=
  ((HasPPSTBudget.of_linearU hxs).prod (.of_linearU hidx)).comp fetchAt_inO (Cg := 6) (dSg := 0)
    (dLg := 0) fun U hU => by
      have h1 : (encNat (idx U)).length ≤ (encPPSTUnpacked U).length :=
        (length_encNat_le_self _).trans (hidxN U hU)
      have hxsL := hxsN U hU
      have hidxL := hidxN U hU
      have hpair : (encProd (encList encBits) encNat (xs U, idx U)).length ≤
          4 * (encPPSTUnpacked U).length + 1 := by enc_len
      have h1b := one_le_ppstBudget 0 0 U
      dsimp only [ppstBudget] at h1b ⊢
      omega

private lemma ppstIdxA_u_budget (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      encNat (fun U => ofBits (fetchAt U.AIdx U.idxA)) :=
  (HasPPSTBudget.fetchAt encPPSTUnpacked_AIdx_inO encPPSTUnpacked_idxA_inO
    (fun U _ => encPPSTUnpacked_AIdx_length_le U)
    fun _ ⟨hU, hiA⟩ => (hU.idxA_setup hiA).1).comp_linear ComputableInOWithOutput.bitsToNat

private lemma ppstIdxJ_v_budget (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxJ < U.JIdx.length)
      encNat (fun U => ofBits (fetchAt U.JIdx U.idxJ)) :=
  (HasPPSTBudget.fetchAt encPPSTUnpacked_JIdx_inO encPPSTUnpacked_idxJ_inO
    (fun U _ => encPPSTUnpacked_JIdx_length_le U)
    fun _ ⟨hU, hiJ⟩ => (hU.idxJ_setup hiJ).1).comp_linear ComputableInOWithOutput.bitsToNat

private lemma ppstScanPos_budget (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      (encScanPosState k)
      (fun U => scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames) := by
  obtain ⟨dPos, hPos⟩ := scanPosAt_inO k
  let Cmv := Nat.card (MoveVec k) + 8
  refine ((ppstIdxA_u_budget k Cv).prod (.of_linearU encPPSTUnpacked_σFrames_inO)).comp hPos
    (Cg := 1 * (Cmv + 2) ^ dPos + 2 * 4) (dSg := dPos) (dLg := 0) fun U ⟨hU, hiA⟩ => ?_
  have hu_lt := (hU.idxA_setup hiA).2.1
  have hσ_len := encPPSTUnpacked_σFrames_length_le U
  have hqN : U.σFrames.length ≤ (encPPSTUnpacked U).length :=
    (length_le_length_encList encBits U.σFrames).trans hσ_len
  have h1 : (encNat (ofBits (fetchAt U.AIdx U.idxA))).length ≤ U.σFrames.length :=
    (length_encNat_le_self _).trans hu_lt.le
  have hlen : (encProd encNat (encList encBits)
      (ofBits (fetchAt U.AIdx U.idxA), U.σFrames)).length ≤
      4 * (encPPSTUnpacked U).length + 4 := by enc_len
  have ha : U.σFrames.length.size + (ofBits (fetchAt U.AIdx U.idxA)).size +
      listMax List.length U.σFrames + 1 ≤ (Cmv + 2) * (U.σFrames.length.size + 1) := by
    have := Nat.size_le_size hu_lt.le
    have hσm : listMax List.length U.σFrames ≤ Cmv := hU.2.2.2.2.1.trans (Nat.le_add_right _ _)
    have hcmv : Cmv ≤ Cmv * (U.σFrames.length.size + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hdist : (Cmv + 2) * (U.σFrames.length.size + 1) =
        Cmv * (U.σFrames.length.size + 1) + 2 * (U.σFrames.length.size + 1) := by ring
    omega
  exact ppst_scan_step_le hlen (by rw [one_mul]) ha

private lemma HasPPSTBudget.lookupInTable {P : PPSTUnpacked → Prop}
    {key : PPSTUnpacked → ℕ} {idx views : PPSTUnpacked → List (List Bool)}
    (hkey : HasPPSTBudgetU P encNat key)
    (hidx : HasPPSTBudgetU P (encList encBits) idx)
    (hviews : HasPPSTBudgetU P (encList encBits) views)
    (hbound : ∀ U, P U →
      (idx U).length ≤ U.σFrames.length ∧
      key U ≤ U.σFrames.length ∧
      listMax List.length (idx U) ≤ U.σFrames.length.size ∧
      (encList encBits (idx U)).length ≤ (encPPSTUnpacked U).length ∧
      (encList encBits (views U)).length ≤ (encPPSTUnpacked U).length) :
    HasPPSTBudgetU P (encSilentOption encBits)
      (fun U => lookupInTable (key U) (idx U) (views U)) := by
  obtain ⟨dLk, hLk⟩ := lookupInTable_inO
  refine ((hkey.prod (hidx.prod hviews)).of_enc_eq
      (encC := encTableLookupIn) (g := fun U => ⟨key U, idx U, views U⟩) fun _ => rfl).comp
    hLk (Cg := 1 * 3 ^ dLk + 2 * 8) (dSg := dLk) (dLg := 0) fun U hU => ?_
  obtain ⟨hidx_len, hkey_le, hmax, hidxN, hviewsN⟩ := hbound U hU
  have hqN : U.σFrames.length ≤ (encPPSTUnpacked U).length :=
    (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)
  have h1 : (encNat (key U)).length ≤ U.σFrames.length :=
    (length_encNat_le_self _).trans hkey_le
  have hlen : (encTableLookupIn ⟨key U, idx U, views U⟩).length ≤
      8 * (encPPSTUnpacked U).length + 8 := by
    enc_len [encTableLookupIn_apply, encTableLookupInFields]
  have ha : (idx U).length.size + (key U).size + listMax List.length (idx U) + 1 ≤
      3 * (U.σFrames.length.size + 1) := by
    have := Nat.size_le_size hidx_len
    have := Nat.size_le_size hkey_le
    omega
  exact ppst_scan_step_le hlen (by dsimp only; rw [one_mul]; omega) ha

private lemma HasPPSTBudget.lookupProvider {α : Type} {k Cv : ℕ} {encIn : α ↪ List Bool}
    {toU : α → PPSTUnpacked} {P : α → Prop} {key : α → ℕ}
    (hU_in : HasPPSTBudget encIn toU P encPPSTUnpacked toU)
    (hkey : HasPPSTBudget encIn toU P encNat key)
    (hbound : ∀ a, P a → (toU a).Honest k Cv ∧ key a ≤ (toU a).σFrames.length) :
    HasPPSTBudget encIn toU P (encOption encBits)
      (fun a => lookupProvider (key a) (toU a).JIdx (toU a).JViews
        (toU a).AIdx (toU a).AViews) := by
  obtain ⟨dPr, hPr⟩ := lookupProvider_inO
  have hargs := hkey.prod ((hU_in.comp_linear encPPSTUnpacked_JIdx_inO).prod
    ((hU_in.comp_linear encPPSTUnpacked_JViews_inO).prod
      ((hU_in.comp_linear encPPSTUnpacked_AIdx_inO).prod
        (hU_in.comp_linear encPPSTUnpacked_AViews_inO))))
  refine (hargs.of_enc_eq (encC := encProviderLookupIn)
      (g := fun a => ⟨key a, (toU a).JIdx, (toU a).JViews, (toU a).AIdx, (toU a).AViews⟩)
      fun _ => rfl).comp hPr
    (Cg := 2 * 5 ^ dPr + 2 * 16) (dSg := dPr) (dLg := 0) fun a ha => ?_
  obtain ⟨hU, ht⟩ := hbound a ha
  set U := toU a
  have ⟨hJl, hAl, hJm, hAm, _, _, _, _, _⟩ := hU
  have hqN : U.σFrames.length ≤ (encPPSTUnpacked U).length :=
    (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)
  have h1 : (encNat (key a)).length ≤ U.σFrames.length := (length_encNat_le_self _).trans ht
  have hlen : (encProviderLookupIn ⟨key a, U.JIdx, U.JViews, U.AIdx, U.AViews⟩).length ≤
      16 * (encPPSTUnpacked U).length + 16 := by
    enc_len [encPPSTUnpacked_apply, encProviderLookupIn_apply, encProviderLookupInFields] at hqN ⊢
  have ha' : U.JIdx.length.size + U.AIdx.length.size + (key a).size +
      listMax List.length U.JIdx + listMax List.length U.AIdx + 1 ≤
      5 * (U.σFrames.length.size + 1) := by
    have := Nat.size_le_size hJl
    have := Nat.size_le_size hAl
    have := Nat.size_le_size ht
    omega
  exact ppst_scan_step_le hlen (by dsimp only; omega) ha'

private lemma ppstScanPrev_inO (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      (encPi encPrevEntry)
      (fun U => scanPrevAt k (ofBits (fetchAt U.AIdx U.idxA))
        (fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h))
        U.σFrames) := by
  obtain ⟨dPrv, hPrv⟩ := scanPrevAt_inO k
  let Cmv := Nat.card (MoveVec k) + 8
  let B := Cmv + 3 * (k + 1) + 2
  have hJuWork :=
    ((ppstScanPos_budget k Cv).comp_linear (encScanPosState_savedPos_inO k)).comp_linear
      (ComputableInOWithOutput.pi_gather encIntBin (fun h : Fin k => some h))
  have hQuery := ((ppstIdxA_u_budget k Cv).prod
      (hJuWork.prod (.of_linearU encPPSTUnpacked_σFrames_inO))).of_enc_eq
      (encC := encScanPrevQuery k)
      (g := fun U => ⟨ofBits (fetchAt U.AIdx U.idxA),
        fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h),
        U.σFrames⟩) fun _ => by
        simp only [encScanPrevQuery_apply, encScanPrevQueryFields]
        rfl
  refine hQuery.comp hPrv
    (Cg := 1 * B ^ dPrv + 2 * (8 * (k + 1) + 8)) (dSg := dPrv) (dLg := 0) fun U ⟨hU, hiA⟩ => ?_
  obtain ⟨_, hu_lt, hsp_abs⟩ := hU.idxA_setup hiA
  set q := U.σFrames.length
  set u := ofBits (fetchAt U.AIdx U.idxA)
  set sp := scanPosAt k u U.σFrames
  have hσ_len := encPPSTUnpacked_σFrames_length_le U
  have hqN : q ≤ (encPPSTUnpacked U).length :=
    (length_le_length_encList encBits U.σFrames).trans hσ_len
  have hQS_le_N : q.size ≤ (encPPSTUnpacked U).length :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hqN
  have hJuWork_len : (encPi encIntBin (fun h : Fin k => sp.savedPos (some h))).length ≤
      3 * ((k + 1) * (q.size + 1)) := by
    have h := length_encPi_intBin_le_of_size (f := fun h : Fin k => sp.savedPos (some h))
      (B := q.size) fun h => Nat.size_le_size (hsp_abs (some h))
    rw [Fintype.card_fin] at h
    calc _ ≤ (k + 1) * (3 * (q.size + 1)) := h.trans (Nat.mul_le_mul (Nat.le_succ k) (by omega))
      _ = 3 * ((k + 1) * (q.size + 1)) := by ring
  have h1 : (encNat u).length ≤ q := (length_encNat_le_self u).trans hu_lt.le
  have hlen : (encScanPrevQuery k ⟨u, fun h => sp.savedPos (some h), U.σFrames⟩).length ≤
      (8 * (k + 1) + 8) * (encPPSTUnpacked U).length + (8 * (k + 1) + 8) := by
    have hraw : (encScanPrevQuery k ⟨u, fun h => sp.savedPos (some h), U.σFrames⟩).length ≤
        8 * (encPPSTUnpacked U).length + 8 + 8 * ((k + 1) * (q.size + 1)) := by
      enc_len [encScanPrevQuery_apply, encScanPrevQueryFields]
    have hmul := Nat.mul_le_mul_left (8 * (k + 1)) (Nat.add_le_add_right hQS_le_N 1)
    have hexp : 8 * (k + 1) * ((encPPSTUnpacked U).length + 1) =
        8 * (k + 1) * (encPPSTUnpacked U).length + 8 * (k + 1) := Nat.mul_succ _ _
    have hexp2 : (8 * (k + 1) + 8) * (encPPSTUnpacked U).length + (8 * (k + 1) + 8) =
        8 * (k + 1) * (encPPSTUnpacked U).length + 8 * (encPPSTUnpacked U).length +
          8 * (k + 1) + 8 := by ring
    have hexp3 : 8 * ((k + 1) * (q.size + 1)) = 8 * (k + 1) * (q.size + 1) :=
      (Nat.mul_assoc _ _ _).symm
    omega
  have ha : q.size + u.size + (encPi encIntBin (fun h => sp.savedPos (some h))).length +
      listMax List.length U.σFrames + 1 ≤ B * (q.size + 1) := by
    have husz := Nat.size_le_size hu_lt.le
    have hσm : listMax List.length U.σFrames ≤ Cmv := hU.2.2.2.2.1.trans (Nat.le_add_right _ _)
    have hcmv : Cmv ≤ Cmv * (q.size + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hexp : B * (q.size + 1) =
        Cmv * (q.size + 1) + 3 * ((k + 1) * (q.size + 1)) + 2 * (q.size + 1) := by
      dsimp only [B]
      ring
    omega
  exact ppst_scan_step_le hlen (by rw [one_mul]) ha

private lemma scanPrevAt_lt_length {k : ℕ} (σFrames : List (List Bool)) {u : ℕ}
    (hu : u < σFrames.length) (hd : Fin k × Fin 3) {u' : ℕ} {d' : Fin 3}
    (hpr : scanPrevAt k u (fun h => (scanPosAt k u σFrames).savedPos (some h))
      σFrames hd = some (u', d')) : u' < σFrames.length := by
  have hsp_inv := scanPos_foldl_inv k σFrames u σFrames.length le_rfl
  rw [List.take_length] at hsp_inv
  have hfun : (fun h => (scanPosAt k u σFrames).savedPos (some h)) =
      fun h => scheduleBlock (scheduleOfFrames k σFrames) u (some h) :=
    funext fun h => congrFun (hsp_inv.2.2.2.2.2 hu).1 (some h)
  rw [hfun, scanPrevAt_eq_prevSlot k σFrames ⟨u, hu⟩ hd.1 hd.2, Option.map_eq_some_iff] at hpr
  obtain ⟨⟨i', hi'⟩, -, heq⟩ := hpr
  have := (Prod.mk.inj heq).1
  omega

private lemma fetchAt_length_le {B : ℕ} {xs : List (List Bool)} {pos : ℕ}
    (hxs : ∀ w ∈ xs, w.length ≤ B) : (fetchAt xs pos).length ≤ B := by
  rcases fetchAt_mem_or_nil xs pos with h0 | hm
  · rw [h0]
    simp
  · exact hxs _ hm

private lemma length_encLocalEpochBundle_le {k Cv : ℕ} (U : PPSTUnpacked)
    (hU : U.Honest k Cv) (hiA_lt : U.idxA < U.AIdx.length) :
    (encLocalEpochBundle k (ppstLocalBundle k U)).length + 1 ≤
      (64 * (k + 1) * (Cv + 4) + 64 * (Nat.card (MoveVec k) + 8) + 64) *
        (U.b + U.σFrames.length.size + 1) := by
  have ⟨_, _, _, _, _, hJv_len, hAv_len, _, _⟩ := hU
  obtain ⟨_, hu_lt_q, hsp_abs⟩ := hU.idxA_setup hiA_lt
  set QS := U.σFrames.length.size
  set S := U.b + QS + 1
  set Cmv := Nat.card (MoveVec k) + 8
  set KS := (k + 1) * S
  set KCS := (k + 1) * (Cv + 4) * S
  set u := ofBits (fetchAt U.AIdx U.idxA)
  set sp := scanPosAt k u U.σFrames
  set prev_u := scanPrevAt k u (fun h => sp.savedPos (some h)) U.σFrames
  have hcvS : Cv * (U.b + 1) ≤ (Cv + 4) * S := Nat.mul_le_mul (by omega) (by dsimp only [S]; omega)
  have hcvK : Cv * (U.b + 1) ≤ KCS :=
    hcvS.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < k + 1)).trans_eq
      (by dsimp only [KCS]; ring))
  have h4S : 4 ≤ (Cv + 4) * S :=
    (by omega : 4 ≤ Cv + 4).trans (Nat.le_mul_of_pos_right _ (by dsimp only [S]; omega))
  have hKS_le : 4 * KS ≤ KCS :=
    (Nat.mul_le_mul_right KS (by omega : 4 ≤ Cv + 4)).trans_eq (by dsimp only [KS, KCS]; ring)
  have hprov_opt_len (t : ℕ) :
      (encOption encBits (lookupProvider t U.JIdx U.JViews U.AIdx U.AViews)).length ≤
        Cv * (U.b + 1) + 2 := by
    cases hc : lookupProvider t U.JIdx U.JViews U.AIdx U.AViews with
    | none => simp
    | some r =>
      have hr : r.length ≤ Cv * (U.b + 1) :=
        (lookupProvider_mem_or_nil hc).elim (fun h => by simp [h])
          (fun h => h.elim (hJv_len _) (hAv_len _))
      enc_len [encOption_some]
  have hJuPi_len : (encPi encIntBin (ppstLocalBundle k U).J).length ≤ 3 * KS := by
    have h := length_encPi_intBin_le_of_size (f := sp.savedPos) (B := QS) fun head =>
      Nat.size_le_size (hsp_abs head)
    rw [Fintype.card_option, Fintype.card_fin] at h
    exact (h.trans (Nat.mul_le_mul_left (k + 1)
      (by dsimp only [S]; omega : 2 * (QS + 1) + 1 ≤ 3 * S))).trans_eq (by dsimp only [KS]; ring)
  have hδ_len : (encFinite (MoveVec k) (ppstLocalBundle k U).δ).length ≤ Cmv * S :=
    ((length_encFinite_lt sp.savedMove).le.trans (Nat.le_add_right _ _)).trans
      (Nat.le_mul_of_pos_right _ (by dsimp only [S]; omega))
  have hu_len : (encNat (ppstLocalBundle k U).u).length ≤ S := by
    change (encNat u).length ≤ S
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le_size hu_lt_q.le).trans (by dsimp only [S]; omega)
  have hprev_len : (encPi encPrevEntry (ppstLocalBundle k U).prev).length ≤ 51 * KS := by
    have h := length_encPi_le encPrevEntry prev_u (bound := 2 * QS + 8) fun hd => by
      cases hpv : prev_u hd with
      | none => simp [encPrevEntry]
      | some p' =>
        have hsz : p'.1.size ≤ QS :=
          Nat.size_le_size (scanPrevAt_lt_length U.σFrames hu_lt_q hd hpv).le
        have hf3 := length_encFinite_fin3_lt p'.2
        enc_len [encPrevEntry, encOption_some, encNat_apply, Nat.size_eq_bits_len]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm k 3] at h
    exact (h.trans (Nat.mul_le_mul (by omega : 3 * k ≤ 3 * (k + 1))
      (by dsimp only [S]; omega : 2 * (2 * QS + 8) + 1 ≤ 17 * S))).trans_eq
      (by dsimp only [KS]; ring)
  have hxW_len : (ppstLocalBundle k U).xWin.length ≤ 3 * U.b := List.length_take_le _ _
  have huRaw_len : (ppstLocalBundle k U).uRaw.length ≤ KCS := (fetchAt_length_le hAv_len).trans hcvK
  have hctrl_len : (encOption encBits (ppstLocalBundle k U).ctrlPredOpt).length ≤ KCS + 2 := by
    change (encOption encBits (if u = 0 then some []
      else lookupProvider (u - 1) U.JIdx U.JViews U.AIdx U.AViews)).length ≤ _
    split_ifs
    · simp
    · exact (hprov_opt_len (u - 1)).trans (Nat.add_le_add_right hcvK 2)
  have hwork_len : (encPi (encOption encBits) (ppstLocalBundle k U).workPredOpt).length ≤
      15 * KCS := by
    have h := length_encPi_le (encOption encBits) (ppstLocalBundle k U).workPredOpt
      (bound := Cv * (U.b + 1) + 2) fun hd => by
        change (encOption encBits (match prev_u hd with
          | none => some []
          | some (u', _) => lookupProvider u' U.JIdx U.JViews U.AIdx U.AViews)).length ≤ _
        cases prev_u hd with
        | none => simp
        | some p' => exact hprov_opt_len p'.1
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm k 3] at h
    exact (h.trans (Nat.mul_le_mul (by omega : 3 * k ≤ 3 * (k + 1))
      (by omega : 2 * (Cv * (U.b + 1) + 2) + 1 ≤ 5 * ((Cv + 4) * S)))).trans_eq
      (by dsimp only [KCS]; ring)
  have hexp : (64 * (k + 1) * (Cv + 4) + 64 * Cmv + 64) * S =
      64 * KCS + 64 * (Cmv * S) + 64 * S := by dsimp only [KCS]; ring
  have hb_eq : (ppstLocalBundle k U).b = U.b := rfl
  change (encLocalEpochBundle k (ppstLocalBundle k U)).length + 1 ≤
    (64 * (k + 1) * (Cv + 4) + 64 * Cmv + 64) * S
  enc_len [encLocalEpochBundle_apply, encLocalEpochBundleFields, encUnary_apply,
    List.length_replicate, hb_eq, hexp, show U.b + QS + 1 = S from rfl]

private lemma ppstWorkOpts_inO (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      (encPi (encOption encBits)) (fun U => (ppstLocalBundle k U).workPredOpt) := by
  have hcoord (hd : Fin k × Fin 3) :
      HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
        (encOption encBits) (fun U => (ppstLocalBundle k U).workPredOpt hd) := by
    have hpair_len (q : PPSTUnpacked × (ℕ × Fin 3))
        (hq : (q.1.Honest k Cv ∧ q.1.idxA < q.1.AIdx.length) ∧
          scanPrevAt k (ofBits (fetchAt q.1.AIdx q.1.idxA))
            (fun h => (scanPosAt k (ofBits (fetchAt q.1.AIdx q.1.idxA))
              q.1.σFrames).savedPos (some h))
            q.1.σFrames hd = some q.2) :
        (encProd encPPSTUnpacked (encProd encNat (encFinite (Fin 3))) q).length ≤
          16 * (encPPSTUnpacked q.1).length + 16 := by
      have hlt : q.2.1 < q.1.σFrames.length :=
        scanPrevAt_lt_length q.1.σFrames (hq.1.1.idxA_setup hq.1.2).2.1 hd hq.2
      have hqN : q.1.σFrames.length ≤ (encPPSTUnpacked q.1).length :=
        (length_le_length_encList encBits q.1.σFrames).trans
          (encPPSTUnpacked_σFrames_length_le q.1)
      have hsz : (encNat q.2.1).length ≤ (encPPSTUnpacked q.1).length :=
        (length_encNat_le_self _).trans (hlt.le.trans hqN)
      have hf3 := length_encFinite_fin3_lt q.2.2
      enc_len
    have hbody := HasPPSTBudget.lookupProvider (k := k) (Cv := Cv)
      (.of_linear (ComputableInOWithOutput.fst encPPSTUnpacked (encProd encNat (encFinite (Fin 3))))
        hpair_len)
      ((HasPPSTBudget.of_linear
        (ComputableInOWithOutput.snd encPPSTUnpacked (encProd encNat (encFinite (Fin 3))))
        hpair_len).comp_linear (ComputableInOWithOutput.fst encNat (encFinite (Fin 3))))
      fun q hq => ⟨hq.1.1,
        (scanPrevAt_lt_length q.1.σFrames (hq.1.1.idxA_setup hq.1.2).2.1 hd hq.2).le⟩
    exact
      (((ppstScanPrev_inO k Cv).comp_linear
      (ComputableInOWithOutput.pi_apply encPrevEntry hd)).optionElim
      (body := fun U p' => lookupProvider p'.1 U.JIdx U.JViews U.AIdx U.AViews)
      (.of_linearU (ComputableInOWithOutput.const (some []))) hbody).of_enc_eq fun U => by
        dsimp only [ppstLocalBundle]
        cases scanPrevAt k (ofBits (fetchAt U.AIdx U.idxA))
          (fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h))
          U.σFrames hd <;> rfl
  choose T S hO C dS dL hT using hcoord
  let dSmax := Finset.univ.sup dS
  let dLmax := Finset.univ.sup dL
  refine ⟨_, _, ComputableInOWithOutput.pi hO, 1 + ∑ hd, C hd, dSmax, dLmax, fun U hU => ?_⟩
  have hN : (encPPSTUnpacked U).length ≤ ppstBudget dSmax dLmax U :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hsum : ∑ hd : Fin k × Fin 3, T hd U ≤ (∑ hd, C hd) * ppstBudget dSmax dLmax U := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun hd _ => (hT hd U hU).trans (Nat.mul_le_mul_left (C hd)
      (ppstBudget_mono (Finset.le_sup (Finset.mem_univ hd))
        (Finset.le_sup (Finset.mem_univ hd)) U))
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add hN hsum

private def ppstCtrlOpt (U : PPSTUnpacked) : Option (List Bool) :=
  if ofBits (fetchAt U.AIdx U.idxA) = 0 then some []
  else lookupProvider (ofBits (fetchAt U.AIdx U.idxA) - 1) U.JIdx U.JViews U.AIdx U.AViews

private lemma ppstCtrlOpt_inO (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      (encOption encBits) ppstCtrlOpt := by
  have hu := ppstIdxA_u_budget k Cv
  have hzero := hu.comp_linear
    (ComputableInOWithOutput.natIsZero'
      (ComputableInOWithOutput.of_eq (encIn := encNat) fun _ => rfl))
  have hsub := hu.comp_poly
    (show ComputableInPolyTime (fun n : ℕ => n - 1) encNat encNat by polytime) (M := 1)
    fun U ⟨hU, hiA⟩ => by
      rw [encNat_apply, Nat.size_eq_bits_len, one_mul]
      have := Nat.size_le_size (hU.idxA_setup hiA).2.1.le
      omega
  have hprov := HasPPSTBudget.lookupProvider (k := k) (Cv := Cv)
    (.of_linearU (ComputableInOWithOutput.id' (encMid := encPPSTUnpacked))) hsub
    fun U ⟨hU, hiA⟩ => ⟨hU, (Nat.sub_le _ 1).trans (hU.idxA_setup hiA).2.1.le⟩
  exact (hzero.ite (.of_linearU (ComputableInOWithOutput.const (some [])))
    (hprov.mono_pred fun _ h => h.1)).of_enc_eq fun U => by
      simp only [ppstCtrlOpt]
      by_cases h0 : ofBits (fetchAt U.AIdx U.idxA) = 0 <;> simp [h0]

private lemma ppstLocalBundle_inO (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      (encLocalEpochBundle k) (ppstLocalBundle k) := by
  obtain ⟨dXw, hXw⟩ := extractXWin_inO
  have hb_un : HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      encUnary (fun U => U.b) :=
    (HasPPSTBudget.of_linearU encPPSTUnpacked_b_inO).comp ComputableInOWithOutput.natToUnary
      (Cg := 1) (dSg := 0) (dLg := 1) fun U _ => by
        dsimp only [ppstBudget]
        rw [one_mul, pow_one]
        omega
  have hsp := ppstScanPos_budget k Cv
  have hJu := hsp.comp_linear (encScanPosState_savedPos_inO k)
  have hδu := hsp.comp_linear (encScanPosState_savedMove_inO k)
  have hxWin := ((HasPPSTBudget.of_linearU encPPSTUnpacked_x_inO).prod
    ((HasPPSTBudget.of_linearU encPPSTUnpacked_b_inO).prod
      (hJu.comp_linear (ComputableInOWithOutput.pi_apply encIntBin none)))).comp hXw
    (Cg := 18) (dSg := 0) (dLg := max dXw 1) fun U ⟨hU, hiA⟩ => by
      have hz := (hU.idxA_setup hiA).2.2 none
      have h1 : U.b.size ≤ U.b := Nat.size_le.mpr Nat.lt_two_pow_self
      have h2 : ((scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos
          none).natAbs.size ≤ U.σFrames.length.size := Nat.size_le_size hz
      have hlen : (encProd encBits (encProd encNat encIntBin) (U.x, U.b,
          (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos none)).length ≤
          8 * (encPPSTUnpacked U).length + 8 * U.σFrames.length.size + 16 := by
        enc_len [length_encIntBin, encPPSTUnpacked_apply]
      have hpow : (U.b.size + ((scanPosAt k (ofBits (fetchAt U.AIdx U.idxA))
            U.σFrames).savedPos none).natAbs.size + 1) ^ dXw ≤
          (U.b + U.σFrames.length.size + 1) ^ max dXw 1 :=
        (Nat.pow_le_pow_left (by omega) dXw).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
      have hlin : U.b + U.σFrames.length.size + 1 ≤
          (U.b + U.σFrames.length.size + 1) ^ max dXw 1 :=
        Nat.le_self_pow (by omega) _
      dsimp only [ppstBudget]
      omega
  have huRaw : HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length) encBits
      (fun U => fetchAt U.AViews U.idxA) :=
    HasPPSTBudget.fetchAt encPPSTUnpacked_AViews_inO encPPSTUnpacked_idxA_inO
      (fun U _ => encPPSTUnpacked_AViews_length_le U) fun _ ⟨hU, hiA⟩ => (hU.idxA_setup hiA).1
  exact (hb_un.prod (hJu.prod (hδu.prod ((ppstIdxA_u_budget k Cv).prod
    ((ppstScanPrev_inO k Cv).prod (hxWin.prod (huRaw.prod
      ((ppstCtrlOpt_inO k Cv).prod (ppstWorkOpts_inO k Cv))))))))).of_enc_eq
    (encC := encLocalEpochBundle k) (g := ppstLocalBundle k) fun _ => by
      simp only [encLocalEpochBundle_apply, encLocalEpochBundleFields, ppstLocalBundle, ppstCtrlOpt]

private lemma ppstLocal_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      encBool (fun U => checkLocalEpoch M (ppstLocalBundle k U)) :=
  (ppstLocalBundle_inO k Cv).comp_poly (computableInPolyTime_checkLocalEpoch M)
    fun U ⟨hU, hiA⟩ => length_encLocalEpochBundle_le U hU hiA

private noncomputable def ppstStep5 {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) : Bool :=
  if !(U.idxA < U.AIdx.length) then true
  else if !(ofBits (fetchAt U.AIdx U.idxA) ≤ ofBits (fetchAt U.JIdx U.idxJ)) then false
  else checkLocalEpoch M (ppstLocalBundle k U)

private lemma ppstStep5_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxJ < U.JIdx.length) encBool (ppstStep5 M) := by
  have hg1 : HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxJ < U.JIdx.length) encBool
      (fun U => decide (U.idxA < U.AIdx.length)) :=
    ((HasPPSTBudget.of_linearU encPPSTUnpacked_idxA_inO).prod
      ((HasPPSTBudget.of_linearU encPPSTUnpacked_AIdx_inO).comp_linear
        (ComputableInOWithOutput.listLengthBin encBits))).comp_linear
      (ComputableInOWithOutput.of_linear ComputableInDegree.natLt)
  have hg2 := (((ppstIdxA_u_budget k Cv).mono_pred
      (Q := fun U => (U.Honest k Cv ∧ U.idxJ < U.JIdx.length) ∧
        (!decide (U.idxA < U.AIdx.length)) = false) fun _ h =>
      ⟨h.1.1, of_decide_eq_true (by simpa using h.2)⟩).prod
    ((ppstIdxJ_v_budget k Cv).mono_pred fun _ h => h.1)).comp_linear
      (ComputableInOWithOutput.of_linear ComputableInDegree.natLe)
  exact (hg1.not'.ite (.of_linearU (ComputableInOWithOutput.const true))
    (hg2.not'.ite (.of_linearU (ComputableInOWithOutput.const false))
      ((ppstLocal_inO M Cv).mono_pred fun _ h =>
        ⟨h.1.1.1, of_decide_eq_true (by simpa using h.1.2)⟩))).of_enc_eq fun _ => rfl

private noncomputable def ppstStep4 {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) : Bool :=
  (lookupInTable (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx U.AViews).elim false fun vARaw =>
    if !(vARaw = fetchAt U.JViews U.idxJ) then false else ppstStep5 M U

private lemma lookupInTable_entry_bounds {target B : ℕ} {idx views : List (List Bool)}
    {U : PPSTUnpacked} {raw : List Bool}
    (h : lookupInTable target idx views = some raw)
    (hviews_len : (encList encBits views).length ≤ (encPPSTUnpacked U).length)
    (hviews_B : ∀ w ∈ views, w.length ≤ B) :
    raw.length ≤ B ∧ (encProd encPPSTUnpacked encBits (U, raw)).length ≤
      3 * (encPPSTUnpacked U).length + 1 := by
  have hN : raw.length ≤ (encPPSTUnpacked U).length := by
    rcases lookupInTable_mem_or_nil h with rfl | hmem
    · simp
    · exact (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
        views raw hmem).trans hviews_len
  refine ⟨?_, ?_⟩
  · rcases lookupInTable_mem_or_nil h with rfl | hmem
    · simp
    · exact hviews_B raw hmem
  · enc_len

private lemma ppstStep4_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxJ < U.JIdx.length) encBool (ppstStep4 M) := by
  have hLkA := HasPPSTBudget.lookupInTable (ppstIdxJ_v_budget k Cv)
    (.of_linearU encPPSTUnpacked_AIdx_inO) (.of_linearU encPPSTUnpacked_AViews_inO)
    fun U ⟨hU, hiJ⟩ => ⟨hU.2.1, (hU.idxJ_setup hiJ).2.le, hU.2.2.2.1,
      encPPSTUnpacked_AIdx_length_le U, encPPSTUnpacked_AViews_length_le U⟩
  have hpair_len (q : PPSTUnpacked × List Bool)
      (hq : (q.1.Honest k Cv ∧ q.1.idxJ < q.1.JIdx.length) ∧
        lookupInTable (ofBits (fetchAt q.1.JIdx q.1.idxJ)) q.1.AIdx q.1.AViews = some q.2) :
      (encProd encPPSTUnpacked encBits q).length ≤ 3 * (encPPSTUnpacked q.1).length + 3 :=
    (lookupInTable_entry_bounds hq.2 (encPPSTUnpacked_AViews_length_le q.1)
      hq.1.1.2.2.2.2.2.2.1).2.trans (by omega)
  have hvJ := (HasPPSTBudget.fetchAt (P := fun U => U.Honest k Cv ∧ U.idxJ < U.JIdx.length)
      encPPSTUnpacked_JViews_inO encPPSTUnpacked_idxJ_inO
      (fun U _ => encPPSTUnpacked_JViews_length_le U)
      fun _ ⟨hU, hiJ⟩ => (hU.idxJ_setup hiJ).1).comp_fst (fun _ h => h.1) hpair_len
  have heqRaw := ((HasPPSTBudget.of_linear
      (ComputableInOWithOutput.snd encPPSTUnpacked encBits) hpair_len).prod
    hvJ).comp ComputableInOWithOutput.eqWords (Cg := 2 * (Cv + 1) ^ 2) (dSg := 0) (dLg := 2)
      fun q hq => by
      have hvA_len := (lookupInTable_entry_bounds hq.2 (encPPSTUnpacked_AViews_length_le q.1)
        hq.1.1.2.2.2.2.2.2.1).1
      have hvJ_len : (fetchAt q.1.JViews q.1.idxJ).length ≤ Cv * (q.1.b + 1) :=
        fetchAt_length_le hq.1.1.2.2.2.2.2.1
      set S := q.1.b + q.1.σFrames.length.size + 1
      have hCvS : Cv * (q.1.b + 1) ≤ Cv * S := Nat.mul_le_mul_left Cv (by
        dsimp only [S]
        omega)
      have h1 : q.2.length + 1 ≤ (Cv + 1) * S := by
        rw [Nat.add_mul, Nat.one_mul]
        dsimp only [S] at hCvS ⊢
        omega
      have h2 : q.2.length + (fetchAt q.1.JViews q.1.idxJ).length + 1 ≤ 2 * (Cv + 1) * S := by
        have : 2 * (Cv + 1) * S = 2 * (Cv * S) + 2 * S := by ring
        dsimp only [S] at hCvS this ⊢
        omega
      exact ((Nat.mul_le_mul h1 h2).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hbody :=
    (heqRaw.not'.ite (.of_linear (ComputableInOWithOutput.const false) fun q h => hpair_len q h.1)
    ((ppstStep5_inO M Cv).comp_fst (fun _ h => h.1.1) fun q h => hpair_len q h.1)).of_enc_eq
      fun _ => rfl
  exact (hLkA.optionElim
    (body := fun U vARaw => if !(vARaw = fetchAt U.JViews U.idxJ) then false else ppstStep5 M U)
    (.of_linearU (ComputableInOWithOutput.const false)) hbody).of_enc_eq fun _ => rfl

private noncomputable def ppstChallenge {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) : Bool :=
  if !(U.idxJ < U.JIdx.length) then true
  else if !(ofBits (fetchAt U.JIdx U.idxJ) < U.σFrames.length) then false
  else ppstStep4 M U

private lemma ppstChallenge_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv) encBool (ppstChallenge M) := by
  have hg1 : HasPPSTBudgetU (fun U => U.Honest k Cv) encBool
      (fun U => decide (U.idxJ < U.JIdx.length)) :=
    ((HasPPSTBudget.of_linearU encPPSTUnpacked_idxJ_inO).prod
      ((HasPPSTBudget.of_linearU encPPSTUnpacked_JIdx_inO).comp_linear
        (ComputableInOWithOutput.listLengthBin encBits))).comp_linear
      (ComputableInOWithOutput.of_linear ComputableInDegree.natLt)
  have hg2 := (((ppstIdxJ_v_budget k Cv).mono_pred
      (Q := fun U => U.Honest k Cv ∧ (!decide (U.idxJ < U.JIdx.length)) = false) fun _ h =>
      ⟨h.1, of_decide_eq_true (by simpa using h.2)⟩).prod
    ((HasPPSTBudget.of_linearU encPPSTUnpacked_σFrames_inO).comp_linear
      (ComputableInOWithOutput.listLengthBin encBits))).comp_linear
    (ComputableInOWithOutput.of_linear ComputableInDegree.natLt)
  exact (hg1.not'.ite (.of_linearU (ComputableInOWithOutput.const true))
    (hg2.not'.ite (.of_linearU (ComputableInOWithOutput.const false))
      ((ppstStep4_inO M Cv).mono_pred fun _ h =>
        ⟨h.1.1, of_decide_eq_true (by simpa using h.1.2)⟩))).of_enc_eq fun _ => rfl

private lemma ppstCore_eq_challenge {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) :
    ppstCore M U =
      if U.b = 0 then false
      else if U.σFrames.length = 0 then false
      else (lookupInTable (U.σFrames.length - 1) U.JIdx U.JViews).elim false fun lastRaw =>
        if !checkAcceptRaw k State lastRaw then false else ppstChallenge M U := by
  dsimp only [ppstCore, ppstChallenge, ppstStep4, ppstStep5]
  cases lookupInTable (U.σFrames.length - 1) U.JIdx U.JViews
  · rfl
  · cases lookupInTable (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx U.AViews
    · rfl
    · rfl

/-- `ComputableInOWithOutput` certificate for `ppstCore M`, with an explicit honest-witness time
bound that
depends on `U.idxJ` and `U.idxA` only linearly through `(encPPSTUnpacked U).length`. -/
private lemma ppstCore_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv) encBool (ppstCore M) := by
  have hzero :=
    ComputableInOWithOutput.natIsZero'
    (ComputableInOWithOutput.of_eq (encIn := encNat) fun _ => rfl)
  have hq : HasPPSTBudgetU (fun U => U.Honest k Cv) encNat (fun U => U.σFrames.length) :=
    (HasPPSTBudget.of_linearU encPPSTUnpacked_σFrames_inO).comp_linear
      (ComputableInOWithOutput.listLengthBin encBits)
  have hsub := (hq.mono_pred
      (Q := fun U => (U.Honest k Cv ∧ decide (U.b = 0) = false) ∧
        decide (U.σFrames.length = 0) = false) fun _ h => h.1.1).comp_poly
    (show ComputableInPolyTime (fun n : ℕ => n - 1) encNat encNat by polytime) (M := 1)
    fun _ _ => by rw [encNat_apply, Nat.size_eq_bits_len, one_mul]; omega
  have hLkLast := HasPPSTBudget.lookupInTable hsub (.of_linearU encPPSTUnpacked_JIdx_inO)
    (.of_linearU encPPSTUnpacked_JViews_inO) fun U h =>
      ⟨h.1.1.1, Nat.sub_le _ 1, h.1.1.2.2.1,
        encPPSTUnpacked_JIdx_length_le U, encPPSTUnpacked_JViews_length_le U⟩
  have hpair_len (q : PPSTUnpacked × List Bool)
      (hq : ((q.1.Honest k Cv ∧ decide (q.1.b = 0) = false) ∧
          decide (q.1.σFrames.length = 0) = false) ∧
        lookupInTable (q.1.σFrames.length - 1) q.1.JIdx q.1.JViews = some q.2) :
      (encProd encPPSTUnpacked encBits q).length ≤ 3 * (encPPSTUnpacked q.1).length + 3 :=
    (lookupInTable_entry_bounds hq.2 (encPPSTUnpacked_JViews_length_le q.1)
      hq.1.1.1.2.2.2.2.2.1).2.trans (by omega)
  have hAcc := (HasPPSTBudget.of_linear (ComputableInOWithOutput.snd encPPSTUnpacked encBits)
    hpair_len).comp_poly (computableInPolyTime_checkAcceptRaw k State) (M := Cv + 1) fun q hq => by
      have hlen := (lookupInTable_entry_bounds hq.2 (encPPSTUnpacked_JViews_length_le q.1)
        hq.1.1.1.2.2.2.2.2.1).1
      dsimp only [encBits_apply]
      have hCvS : Cv * (q.1.b + 1) ≤ Cv * (q.1.b + q.1.σFrames.length.size + 1) :=
        Nat.mul_le_mul_left Cv (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
  have hbody :=
    (hAcc.not'.ite (.of_linear (ComputableInOWithOutput.const false) fun q h => hpair_len q h.1)
    ((ppstChallenge_inO M Cv).comp_fst (fun _ h => h.1.1.1.1) fun q h => hpair_len q h.1)).of_enc_eq
      fun _ => rfl
  have hstep1 := hLkLast.optionElim
    (body := fun U lastRaw => if !checkAcceptRaw k State lastRaw then false else ppstChallenge M U)
    (.of_linearU (ComputableInOWithOutput.const false)) hbody
  exact (((HasPPSTBudget.of_linearU encPPSTUnpacked_b_inO).comp_linear hzero).ite
    (.of_linearU (ComputableInOWithOutput.const false))
    (((hq.mono_pred fun _ h => h.1).comp_linear hzero).ite
      (.of_linearU (ComputableInOWithOutput.const false)) hstep1)).of_enc_eq fun U => by
        rw [ppstCore_eq_challenge M U]
        simp only [decide_eq_true_eq]

/-! ### Part 5: Soundness, completeness, and PPST speedup -/

private lemma exists_padded_encNat {pos L : ℕ} (h : pos < L) :
    ∃ w : List Bool, w.length = L ∧ ofBits w = pos := by
  have hsz : pos.size ≤ L := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h.le
  refine ⟨encNat pos ++ List.replicate (L - pos.size) false, ?_,
    ofBits_append_replicate_false pos _⟩
  simp only [List.length_append, List.length_replicate, encNat_apply, Nat.size_eq_bits_len]
  omega

private lemma signType_eq_of_block_eq {b : ℕ} {J : ℤ} {s₁ s₂ : SignType} {o₁ o₂ : ℕ}
    (h₁ : o₁ < b) (h₂ : o₂ < b)
    (heq : (b : ℤ) * (J + (s₁ : ℤ)) + (o₁ : ℤ) = (b : ℤ) * (J + (s₂ : ℤ)) + (o₂ : ℤ)) :
    s₂ = s₁ ∧ o₁ = o₂ := by
  rw [mul_add, mul_add] at heq
  have hs : s₂ = s₁ := by
    cases s₁ <;> cases s₂ <;>
      simp only [show ((SignType.zero : SignType) : ℤ) = 0 from rfl,
        show ((SignType.neg : SignType) : ℤ) = -1 from rfl,
        show ((SignType.pos : SignType) : ℤ) = 1 from rfl, mul_zero, mul_one, mul_neg] at heq <;>
      first | rfl | omega
  refine ⟨hs, ?_⟩
  subst hs
  omega

private lemma workWindow_eq_of_prevProviders {k b q : ℕ} {State : Type}
    [Finite State] [NeZero b] (M : MultiTapeTM k Bool State)
    (hb_pos : 0 < b) (x : List Bool) (σ : Schedule k q) (u : Fin q)
    (prev_u : Fin k × Fin 3 → Option (ℕ × Fin 3))
    (workOpts : Fin k × Fin 3 → Option (List Bool))
    (hblk_eq : ∀ i' ≤ u.val,
      ((MultiTapePTM.ofDeterministic M).intervalStart b (List.replicate (q * b) false)
        (Cfg.init M.q₀ x) i').blockIndex b = scheduleBlock σ i')
    (hprev_eq : ∀ h d, prev_u (h, d) = (prevSlot σ u h d).map fun p => (p.1.val, p.2))
    (hprov_win : ∀ h d u' d', prevSlot σ u h d = some (u', d') →
      ∃ raw, workOpts (h, d) = some raw ∧
        ((decoderEpochView k State).decode raw).win h =
          windowCells b (((MultiTapePTM.ofDeterministic M).intervalStart b
            (List.replicate (q * b) false) (Cfg.init M.q₀ x) (u'.val + 1)).windowContents b
            (scheduleBlock σ u'.val) h))
    (h : Fin k) :
    (match prev_u (h, 0) with
      | none => List.replicate b none
      | some (_, d') =>
        extractSlot b (((decoderEpochView k State).decode ((workOpts (h, 0)).getD [])).win h) d') ++
    (match prev_u (h, 1) with
      | none => List.replicate b none
      | some (_, d') =>
        extractSlot b (((decoderEpochView k State).decode ((workOpts (h, 1)).getD [])).win h) d') ++
    (match prev_u (h, 2) with
      | none => List.replicate b none
      | some (_, d') =>
        extractSlot b (((decoderEpochView k State).decode ((workOpts (h, 2)).getD [])).win h) d') =
    windowCells b (((MultiTapePTM.ofDeterministic M).intervalStart b
      (List.replicate (q * b) false) (Cfg.init M.q₀ x) u.val).windowContents b
      (scheduleBlock σ u.val) h) := by
  let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
  let coinsAll := List.replicate (q * b) false
  let trueRun (i : ℕ) := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
  rw [windowCells_eq_append_slots hb_pos]
  have hslot (d : Fin 3) :
      (match prev_u (h, d) with
        | none => List.replicate b none
        | some (_, d') =>
          extractSlot b
            (((decoderEpochView k State).decode ((workOpts (h, d)).getD [])).win h) d') =
      (List.range b).map fun r : ℕ =>
        (trueRun u.val).windowContents b (scheduleBlock σ u.val) h d (r : ZMod b) := by
    have huntouched (i₁ : ℕ) (hi₁ : i₁ ≤ u.val)
        (hnot : ∀ i'' : Fin q, i₁ ≤ i''.val → i''.val < u.val →
          ¬ InWindow σ h (portBlock σ u h d) i'') (r : ZMod b) :
        (trueRun u.val).workTapes h (b * portBlock σ u h d + r.val) =
          (trueRun i₁).workTapes h (b * portBlock σ u h d + r.val) := by
      refine P.workTapes_intervalStart_eq_of_notMem_blockWindow hb_pos coinsAll
        (Cfg.init M.q₀ x) hi₁ fun i'' hi'' hi''u => MultiTapePTM.notMem_blockWindow ?_ r
      rw [hblk_eq i'' hi''u.le]
      exact hnot ⟨i'', hi''u.trans u.isLt⟩ hi'' hi''u
    rw [hprev_eq h d]
    cases hpv : prevSlot σ u h d with
    | none =>
      rw [Option.map_none, replicate_none_eq_map_range]
      refine List.map_congr_left fun r _ => ?_
      have hnone := prevSlot_eq_none_iff.mp hpv
      change none = (trueRun u.val).workTapes h (b * portBlock σ u h d + ((r : ZMod b).val : ℤ))
      rw [huntouched 0 (Nat.zero_le _) (fun i'' _ hi'' => hnone i'' hi'') (r : ZMod b)]
      simp [trueRun, MultiTapePTM.intervalStart_zero, Cfg.init]
    | some p' =>
      obtain ⟨u', d'⟩ := p'
      obtain ⟨hu'u, hpb, hbet⟩ := prevSlot_eq_some_iff.mp hpv
      obtain ⟨raw, hraw, hwin⟩ := hprov_win h d u' d' hpv
      rw [Option.map_some, hraw, Option.getD_some, hwin]
      dsimp only
      rw [extractSlot_windowCells hb_pos]
      refine List.map_congr_left fun r _ => ?_
      change (trueRun (u'.val + 1)).workTapes h (b * portBlock σ u' h d' + ((r : ZMod b).val : ℤ)) =
        (trueRun u.val).workTapes h (b * portBlock σ u h d + ((r : ZMod b).val : ℤ))
      rw [hpb, huntouched (u'.val + 1) hu'u
        (fun i'' h1 h2 => hbet i'' (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr h2)) (r : ZMod b)]
  rw [hslot 0, hslot 1, hslot 2]

private lemma inputHead_shift_bounds {k b : ℕ} {State : Type} [NeZero b]
    (hb_pos : 0 < b) {x : List Bool} (cfg : Cfg k Bool State x) :
    (-1 : ℤ) ≤ (b : ℤ) * cfg.blockIndex b none + (controlData (cfg.blockControl b)).offsets none ∧
    (b : ℤ) * cfg.blockIndex b none + (controlData (cfg.blockControl b)).offsets none ≤ x.length ∧
    extractXWin (x, b, cfg.blockIndex b none) =
      (x.drop ((b : ℤ) * (cfg.blockIndex b none - 1)).toNat).take (3 * b) := by
  have hcoord : (b : ℤ) * cfg.blockIndex b none + ((cfg.blockControl b).offsets none).val =
      cfg.headPos none := by
    simp only [Cfg.blockIndex, Cfg.blockControl, ZMod.val_intCast]
    exact Int.mul_ediv_add_emod _ _
  have hlo : (-1 : ℤ) ≤ (b : ℤ) * cfg.blockIndex b none +
      (controlData (cfg.blockControl b)).offsets none := by
    change (-1 : ℤ) ≤ (b : ℤ) * cfg.blockIndex b none + ((cfg.blockControl b).offsets none).val
    rw [hcoord, Cfg.headPos_none]
    omega
  have hhi : (b : ℤ) * cfg.blockIndex b none +
      (controlData (cfg.blockControl b)).offsets none ≤ x.length := by
    change (b : ℤ) * cfg.blockIndex b none + ((cfg.blockControl b).offsets none).val ≤ x.length
    rw [hcoord, Cfg.headPos_none]
    have := cfg.inputPos.isLt
    omega
  refine ⟨hlo, hhi, ?_⟩
  have hbase : ((b : ℤ) * (cfg.blockIndex b none - 1)).toNat ≤ x.length := by
    by_cases hJ : cfg.blockIndex b none ≤ 1
    · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))]
      exact Nat.zero_le _
    · have hmul : (b : ℤ) * (cfg.blockIndex b none - 1) ≤
          (b : ℤ) * cfg.blockIndex b none + (controlData (cfg.blockControl b)).offsets none := by
        rw [mul_sub, mul_one]
        omega
      omega
  simp only [extractXWin, Nat.min_eq_left (by omega :
    ((b : ℤ) * (cfg.blockIndex b none - 1)).toNat ≤ x.length + 1)]

private lemma trueRun_localIntervalStepData {k b q : ℕ} {State : Type} [NeZero b]
    (M : MultiTapeTM k Bool State) (hb_pos : 0 < b) (x : List Bool) (u : Fin q) :
    let P := MultiTapePTM.ofDeterministic M
    let coinsAll := List.replicate (q * b) false
    let trueRun (i : ℕ) := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
    P.LocalIntervalStepData b x ((trueRun u.val).blockIndex b)
      (P.schedule b q coinsAll (Cfg.init M.q₀ x) u)
      (controlData ((trueRun u.val).blockControl b))
      (fun h => windowCells b ((trueRun u.val).windowContents b ((trueRun u.val).blockIndex b) h))
      (controlData ((trueRun (u.val + 1)).blockControl b))
      (fun h => windowCells b
        ((trueRun (u.val + 1)).windowContents b ((trueRun u.val).blockIndex b) h))
      (List.replicate b false) := by
  intro P coinsAll trueRun
  have hcoins : (coinsAll.drop (u.val * b)).take b = List.replicate b false := by
    have hle : u.val * b + b ≤ q * b := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right b u.isLt
    simp only [coinsAll, List.drop_replicate, List.take_replicate,
      Nat.min_eq_left (by omega : b ≤ q * b - u.val * b)]
  have hsucc : trueRun (u.val + 1) = P.stepCoins (List.replicate b false) (trueRun u.val) := by
    change P.intervalStart b coinsAll (Cfg.init M.q₀ x) (u.val + 1) = _
    rw [P.intervalStart_succ, hcoins]
  rw [P.localIntervalStepData_iff, ← P.intervalStep_iff_localIntervalStep,
    P.intervalStep_view_iff b _ (by simp), ← hsucc]
  refine ⟨rfl, rfl, fun head => ?_⟩
  have hsc := P.coe_schedule hb_pos q coinsAll (Cfg.init M.q₀ x) u head
  simp only [Cfg.blockIndex, trueRun] at hsc ⊢
  omega

private lemma checkLocalEpoch_sound {k b q : ℕ} {State : Type}
    [Finite State] [DecidableEq State] [NeZero b] (M : MultiTapeTM k Bool State)
    (hb_pos : 0 < b) (x : List Bool) (σ : Schedule k q) (u : Fin q)
    (prev_u : Fin k × Fin 3 → Option (ℕ × Fin 3))
    (outRaw : List Bool) (ctrlOpt : Option (List Bool))
    (workOpts : Fin k × Fin 3 → Option (List Bool))
    (hcheck : checkLocalEpoch M ⟨b, scheduleBlock σ u.val, σ u, u.val, prev_u,
      extractXWin (x, b, scheduleBlock σ u.val none), outRaw, ctrlOpt, workOpts⟩ = true)
    (hprev_eq : ∀ h d, prev_u (h, d) = (prevSlot σ u h d).map fun p => (p.1.val, p.2))
    (hctrl_prov : u.val ≠ 0 → ∀ raw, ctrlOpt = some raw →
      (∀ j : Fin q, j.val < u.val →
        (MultiTapePTM.ofDeterministic M).schedule b q (List.replicate (q * b) false)
          (Cfg.init M.q₀ x) j = σ j) ∧
      ((decoderEpochView k State).decode raw).ctrl =
        controlData (((MultiTapePTM.ofDeterministic M).intervalStart b
          (List.replicate (q * b) false) (Cfg.init M.q₀ x) u.val).blockControl b))
    (hwork_prov : ∀ h d u' d', prevSlot σ u h d = some (u', d') →
      ∀ raw, workOpts (h, d) = some raw →
        ((decoderEpochView k State).decode raw).win h =
          windowCells b (((MultiTapePTM.ofDeterministic M).intervalStart b
            (List.replicate (q * b) false) (Cfg.init M.q₀ x) (u'.val + 1)).windowContents b
            (scheduleBlock σ u'.val) h)) :
    let P := MultiTapePTM.ofDeterministic M
    let coinsAll := List.replicate (q * b) false
    let trueRun (i : ℕ) := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
    (∀ j : Fin q, j.val ≤ u.val → P.schedule b q coinsAll (Cfg.init M.q₀ x) j = σ j) ∧
    (decoderEpochView k State).decode outRaw =
      ⟨controlData ((trueRun (u.val + 1)).blockControl b),
       fun h => windowCells b
         ((trueRun (u.val + 1)).windowContents b (scheduleBlock σ u.val) h)⟩ := by
  intro P coinsAll trueRun
  let D := decoderEpochView k State
  unfold checkLocalEpoch at hcheck
  simp only [hb_pos.ne', ↓reduceIte] at hcheck
  split at hcheck
  · cases hcheck
  split at hcheck
  · cases hcheck
  rename_i hctrl_none hwork_none
  have hctrl_isSome : ctrlOpt.isSome = true := by
    simpa only [Bool.not_eq_true', Bool.eq_false_iff, not_not] using hctrl_none
  have hwork_isSome (h : Fin k) (d : Fin 3) : (workOpts (h, d)).isSome = true := by
    simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not, List.all_eq_true, List.mem_finRange,
      true_implies] at hwork_none
    exact hwork_none h d
  rw [decide_eq_true_eq] at hcheck
  obtain ⟨hsched_lt, hcIn_eq⟩ :
      (∀ j : Fin q, j.val < u.val → P.schedule b q coinsAll (Cfg.init M.q₀ x) j = σ j) ∧
      (if u.val = 0 then (⟨some M.q₀, fun _ => 0, .empty⟩ : ControlData k State)
        else (D.decode (ctrlOpt.getD [])).ctrl) = controlData ((trueRun u.val).blockControl b) := by
    by_cases hu0 : u.val = 0
    · refine ⟨fun j hj => by omega, ?_⟩
      simp only [hu0, ↓reduceIte, trueRun, intervalStart_zero, Cfg.blockControl, controlData,
        Cfg.headPos_init, Int.cast_zero, ZMod.val_zero]
      rfl
    · obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp hctrl_isSome
      simp only [hu0, ↓reduceIte, hraw, Option.getD_some]
      exact hctrl_prov hu0 raw hraw
  have hblk_eq (i' : ℕ) (hi' : i' ≤ u.val) : (trueRun i').blockIndex b = scheduleBlock σ i' :=
    P.blockIndex_intervalStart_eq_scheduleBlock b coinsAll σ (hi'.trans u.isLt.le)
      fun j hj => hsched_lt j (hj.trans_le hi')
  have hJ_true : scheduleBlock σ u.val = (trueRun u.val).blockIndex b := (hblk_eq u.val le_rfl).symm
  have hwIn_eq (h : Fin k) := workWindow_eq_of_prevProviders M hb_pos x σ u prev_u workOpts
    hblk_eq hprev_eq (fun h' d' u' d'' hpv => by
      obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp (hwork_isSome h' d')
      exact ⟨raw, hraw, hwork_prov h' d' u' d'' hpv raw hraw⟩) h
  obtain ⟨hin_lo, hin_hi, hxwin_eq⟩ := inputHead_shift_bounds hb_pos (trueRun u.val)
  rw [← hJ_true] at hin_lo hin_hi hxwin_eq
  have hstep_full : P.LocalIntervalStepData b x (scheduleBlock σ u.val) (σ u)
      (controlData ((trueRun u.val).blockControl b))
      (fun h => windowCells b ((trueRun u.val).windowContents b (scheduleBlock σ u.val) h))
      (D.decode outRaw).ctrl (D.decode outRaw).win (List.replicate b false) := by
    refine (localIntervalStepData_shift_iff P hb_pos x (scheduleBlock σ u.val) (σ u)
      _ _ _ _ (by simp) (ZMod.val_lt _) hin_lo hin_hi).mp ?_
    convert hcheck using 2
    · exact hxwin_eq.symm
    · exact hcIn_eq.symm
    · exact (hwIn_eq _).symm
  have htrue_local := trueRun_localIntervalStepData M hb_pos x u
  dsimp only at htrue_local
  rw [LocalIntervalStepData] at hstep_full htrue_local
  rw [hJ_true] at hstep_full
  have hhead_eq (head : Option (Fin k)) :
      P.schedule b q coinsAll (Cfg.init M.q₀ x) u head = σ u head ∧
      (D.decode outRaw).ctrl.offsets head =
        (controlData ((trueRun (u.val + 1)).blockControl b)).offsets head := by
    obtain ⟨h1_lt, h1_eq⟩ := hstep_full.2.2.1 head
    obtain ⟨h2_lt, h2_eq⟩ := htrue_local.2.2.1 head
    exact signType_eq_of_block_eq h1_lt h2_lt (h1_eq.symm.trans h2_eq)
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · exact hsched_lt j hlt
    · exact (Fin.ext heq : j = u) ▸ funext fun head => (hhead_eq head).1
  · exact congrArg₂ EpochView.mk
      (ControlData.ext (hstep_full.1.symm.trans htrue_local.1)
        (funext fun head => (hhead_eq head).2)
        (hstep_full.2.1.symm.trans htrue_local.2.1))
      (funext fun h => hJ_true ▸ (hstep_full.2.2.2 h).symm.trans (htrue_local.2.2.2 h))

private lemma checkLocalEpoch_complete {k b q : ℕ} {State : Type}
    [Finite State] [DecidableEq State] [NeZero b] (M : MultiTapeTM k Bool State)
    (hb_pos : 0 < b) (x : List Bool) (u : Fin q)
    (prev_u : Fin k × Fin 3 → Option (ℕ × Fin 3))
    (ctrlOpt : Option (List Bool)) (workOpts : Fin k × Fin 3 → Option (List Bool)) :
    let P := MultiTapePTM.ofDeterministic M
    let coinsAll := List.replicate (q * b) false
    let σ := P.schedule b q coinsAll (Cfg.init M.q₀ x)
    let trueRun (i : ℕ) := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
    let trueView (i : Fin q) : EpochView k State :=
      ⟨controlData ((trueRun (i.val + 1)).blockControl b),
       fun h => windowCells b ((trueRun (i.val + 1)).windowContents b (scheduleBlock σ i.val) h)⟩
    (∀ h d, prev_u (h, d) = (prevSlot σ u h d).map fun p => (p.1.val, p.2)) →
    ctrlOpt = (if u.val = 0 then some []
      else some (encEpochView (trueView ⟨u.val - 1, by omega⟩))) →
    (∀ h d u' d', prevSlot σ u h d = some (u', d') →
      workOpts (h, d) = some (encEpochView (trueView u'))) →
    (∀ h d, prevSlot σ u h d = none → workOpts (h, d) = some []) →
    checkLocalEpoch M ⟨b, scheduleBlock σ u.val, σ u, u.val, prev_u,
      extractXWin (x, b, scheduleBlock σ u.val none), encEpochView (trueView u),
      ctrlOpt, workOpts⟩ = true := by
  intro P coinsAll σ trueRun trueView hprev_eq hctrl_eq hwork_some_eq hwork_none_eq
  let D := decoderEpochView k State
  have hctrl_some : ctrlOpt.isSome = true := by rw [hctrl_eq]; split_ifs <;> rfl
  have hwork_some (h : Fin k) (d : Fin 3) : (workOpts (h, d)).isSome = true := by
    cases hpv : prevSlot σ u h d with
    | none => rw [hwork_none_eq h d hpv]; rfl
    | some p' => rw [hwork_some_eq h d p'.1 p'.2 hpv]; rfl
  have hallW : ((List.finRange k).all fun h =>
      (List.finRange 3).all fun d => (workOpts (h, d)).isSome) = true := by
    rw [List.all_eq_true]
    intro h _
    rw [List.all_eq_true]
    intro d _
    exact hwork_some h d
  unfold checkLocalEpoch
  simp only [show b ≠ 0 from Nat.ne_of_gt hb_pos, ↓reduceIte, hctrl_some, hallW,
    Bool.not_true, Bool.false_eq_true, decide_eq_true_eq]
  have hcIn_eq : (if u.val = 0 then (⟨some M.q₀, fun _ => 0, .empty⟩ : ControlData k State)
      else (D.decode (ctrlOpt.getD [])).ctrl) = controlData ((trueRun u.val).blockControl b) := by
    rw [hctrl_eq]
    by_cases hu0 : u.val = 0
    · simp only [hu0, ↓reduceIte, trueRun, intervalStart_zero, Cfg.blockControl, controlData,
        Cfg.headPos_init, Int.cast_zero, ZMod.val_zero]
      rfl
    · simp only [hu0, ↓reduceIte, Option.getD_some, D.decode_enc, trueView,
        show u.val - 1 + 1 = u.val by omega]
  have hblk_eq (i' : ℕ) (hi' : i' ≤ u.val) : (trueRun i').blockIndex b = scheduleBlock σ i' :=
    P.blockIndex_intervalStart_eq_scheduleBlock b coinsAll σ (hi'.trans u.isLt.le) fun _ _ => rfl
  have hwIn_eq (h : Fin k) := workWindow_eq_of_prevProviders M hb_pos x σ u prev_u workOpts
    hblk_eq hprev_eq (fun h' d' u' d'' hpv =>
      ⟨encEpochView (trueView u'), hwork_some_eq h' d' u' d'' hpv, by
        rw [(decoderEpochView k State).decode_enc]⟩) h
  obtain ⟨hin_lo, hin_hi, hxwin_eq⟩ := inputHead_shift_bounds hb_pos (trueRun u.val)
  rw [hblk_eq u.val le_rfl] at hin_lo hin_hi hxwin_eq
  have hstep_true := trueRun_localIntervalStepData M hb_pos x u
  dsimp only at hstep_true
  rw [hblk_eq u.val le_rfl] at hstep_true
  rw [hxwin_eq, hcIn_eq, funext hwIn_eq, D.decode_enc]
  exact (localIntervalStepData_shift_iff P hb_pos x (scheduleBlock σ u.val) (σ u)
    (controlData ((trueRun u.val).blockControl b))
    (fun h => windowCells b ((trueRun u.val).windowContents b (scheduleBlock σ u.val) h))
    (trueView u).ctrl (trueView u).win (by simp) (ZMod.val_lt _) hin_lo hin_hi).mpr hstep_true

private lemma ppstCore_header_of_true {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) {U : PPSTUnpacked} (h : ppstCore M U = true) :
    0 < U.b ∧ 0 < U.σFrames.length ∧
    ∃ posLast, findPosByVal (U.σFrames.length - 1) U.JIdx = some posLast ∧
      checkAcceptRaw k State (fetchAt U.JViews posLast) = true := by
  unfold ppstCore at h
  have hb_pos : 0 < U.b := by
    by_contra hc
    have hb0 : U.b = 0 := by omega
    simp only [hb0, ↓reduceIte] at h
    exact Bool.noConfusion h
  have hq_pos : 0 < U.σFrames.length := by
    by_contra hc
    have hq0 : U.σFrames.length = 0 := by omega
    simp only [Nat.ne_of_gt hb_pos, hq0, ↓reduceIte] at h
    exact Bool.noConfusion h
  refine ⟨hb_pos, hq_pos, ?_⟩
  simp only [Nat.ne_of_gt hb_pos, Nat.ne_of_gt hq_pos, ↓reduceIte] at h
  cases hlk : lookupInTable (U.σFrames.length - 1) U.JIdx U.JViews with
  | none =>
    rw [hlk] at h
    exact Bool.noConfusion h
  | some lastRaw =>
    rw [hlk] at h
    have hacc : checkAcceptRaw k State lastRaw = true := by
      by_contra hc
      simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h
      exact Bool.noConfusion h
    unfold lookupInTable at hlk
    rw [Option.map_eq_some_iff] at hlk
    obtain ⟨posLast, hfind, rfl⟩ := hlk
    exact ⟨posLast, hfind, hacc⟩

private lemma ppstCore_v_in_A_of_true {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) {U : PPSTUnpacked} (h : ppstCore M U = true)
    (hidxJ : U.idxJ < U.JIdx.length)
    (hv : ofBits (fetchAt U.JIdx U.idxJ) < U.σFrames.length) :
    ∃ posAv, findPosByVal (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx = some posAv ∧
      fetchAt U.AViews posAv = fetchAt U.JViews U.idxJ := by
  obtain ⟨hb_pos, hq_pos, posLast, hfl, haccl⟩ := ppstCore_header_of_true M h
  unfold ppstCore at h
  have hlkLast : lookupInTable (U.σFrames.length - 1) U.JIdx U.JViews =
      some (fetchAt U.JViews posLast) := by simp [lookupInTable, hfl]
  simp only [Nat.ne_of_gt hb_pos, Nat.ne_of_gt hq_pos, ↓reduceIte, hlkLast, haccl,
    Bool.not_true, Bool.false_eq_true, hidxJ, decide_true, hv] at h
  cases hlkA : lookupInTable (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx U.AViews with
  | none =>
    rw [hlkA] at h
    exact Bool.noConfusion h
  | some vARaw =>
    rw [hlkA] at h
    have heq : vARaw = fetchAt U.JViews U.idxJ := by
      by_contra hne
      simp only [hne, decide_false, Bool.not_false, ↓reduceIte] at h
      exact Bool.noConfusion h
    unfold lookupInTable at hlkA
    rw [Option.map_eq_some_iff] at hlkA
    obtain ⟨posAv, hfa, rfl⟩ := hlkA
    exact ⟨posAv, hfa, heq⟩

private lemma ppstCore_checkLocalEpoch_of_true {k : ℕ} {State : Type} [Finite State]
    [DecidableEq State] (M : MultiTapeTM k Bool State) {U : PPSTUnpacked}
    (h : ppstCore M U = true) (hidxJ : U.idxJ < U.JIdx.length)
    (hv : ofBits (fetchAt U.JIdx U.idxJ) < U.σFrames.length)
    (hidxA : U.idxA < U.AIdx.length)
    (huv : ofBits (fetchAt U.AIdx U.idxA) ≤ ofBits (fetchAt U.JIdx U.idxJ)) :
    checkLocalEpoch M (ppstLocalBundle k U) = true := by
  obtain ⟨hb_pos, hq_pos, posLast, hfl, haccl⟩ := ppstCore_header_of_true M h
  obtain ⟨posAv, hfav, heqv⟩ := ppstCore_v_in_A_of_true M h hidxJ hv
  unfold ppstCore at h
  have hlkLast : lookupInTable (U.σFrames.length - 1) U.JIdx U.JViews =
      some (fetchAt U.JViews posLast) := by simp [lookupInTable, hfl]
  have hlkAv : lookupInTable (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx U.AViews =
      some (fetchAt U.AViews posAv) := by simp [lookupInTable, hfav]
  simp only [Nat.ne_of_gt hb_pos, Nat.ne_of_gt hq_pos, ↓reduceIte, hlkLast, haccl,
    Bool.not_true, Bool.false_eq_true, hidxJ, decide_true, hv, hlkAv, heqv, hidxA, huv] at h
  exact h

private lemma ppstVerifier_sound_inner {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (x u₁ w₂ u₃ : List Bool) (L : ℕ) (hu₃_len : u₃.length ≤ L)
    (v posJ : ℕ)
    (hb_pos : 0 < ofBits (undelimit u₁))
    (hposJ_lt : posJ < (frames (undelimit (dropDelimited (dropDelimited u₁)))).length)
    (hvalJ : ofBits (frames (undelimit (dropDelimited (dropDelimited u₁))))[posJ] = v)
    (hw₂_bits : ofBits w₂ = posJ)
    (hv : v < (frames (undelimit (dropDelimited u₁))).length)
    (hu₃_all : ∀ w₄ : List Bool, w₄.length = L → ppstVerifier M (x, ⟨u₁, w₂, u₃, w₄⟩) = true) :
    let b := ofBits (undelimit u₁)
    let r₁ := dropDelimited u₁
    let σFrames := frames (undelimit r₁)
    let r₂ := dropDelimited r₁
    let JIdx := frames (undelimit r₂)
    let JViews := frames (dropDelimited r₂)
    let AIdx := frames (undelimit u₃)
    let AViews := frames (dropDelimited u₃)
    let q := σFrames.length
    let σ := scheduleOfFrames k σFrames
    let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
    let coinsAll := List.replicate (q * b) false
    let trueRun (i : ℕ) := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
    let trueSched := P.schedule b q coinsAll (Cfg.init M.q₀ x)
    let trueView (i : Fin q) : EpochView k State :=
      ⟨controlData ((trueRun (i.val + 1)).blockControl b),
       fun h => windowCells b ((trueRun (i.val + 1)).windowContents b (scheduleBlock σ i.val) h)⟩
    (∀ w < v, ∀ hw : w < q, ∀ pJ, findPosByVal w JIdx = some pJ →
      (∀ j : Fin q, j.val ≤ w → trueSched j = σ j) ∧
      (decoderEpochView k State).decode (fetchAt JViews pJ) = trueView ⟨w, hw⟩) →
    ∀ u, ∀ huv : u ≤ v, ∀ posA, findPosByVal u AIdx = some posA →
      (∀ j : Fin q, j.val ≤ u → trueSched j = σ j) ∧
      (decoderEpochView k State).decode (fetchAt AViews posA) =
        trueView ⟨u, Nat.lt_of_le_of_lt huv hv⟩ := by
  intro b r₁ σFrames r₂ JIdx JViews AIdx AViews q σ P coinsAll trueRun trueSched trueView ihJ
  change 0 < b at hb_pos
  change posJ < JIdx.length at hposJ_lt
  change ofBits JIdx[posJ] = v at hvalJ
  change v < q at hv
  have : NeZero b := ⟨Nat.ne_of_gt hb_pos⟩
  have hAIdx_le_L : AIdx.length ≤ L :=
    (length_frames_le (undelimit u₃)).trans ((length_undelimit_le u₃).trans hu₃_len)
  have hunp (w₄ : List Bool) : unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩) =
      ⟨x, b, σFrames, JIdx, JViews, AIdx, AViews, posJ, ofBits w₄⟩ := by
    simp only [unpackPPST, hw₂_bits, b, r₁, σFrames, r₂, JIdx, JViews, AIdx, AViews]
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ihA =>
    intro huv posA hfindA
    have hu_lt_q : u < q := Nat.lt_of_le_of_lt huv hv
    obtain ⟨hposA_lt, hvalA, -⟩ := findPosByVal_eq_some_iff.mp hfindA
    obtain ⟨w₄, hw₄_len, hw₄_bits⟩ := exists_padded_encNat (hposA_lt.trans_le hAIdx_le_L)
    have hcore := hu₃_all w₄ hw₄_len
    rw [ppstVerifier, hunp w₄, hw₄_bits] at hcore
    have hcheck := ppstCore_checkLocalEpoch_of_true M hcore hposJ_lt
      (by rwa [fetchAt_eq_getElem hposJ_lt, hvalJ]) hposA_lt
      (by rwa [fetchAt_eq_getElem hposJ_lt, fetchAt_eq_getElem hposA_lt, hvalJ, hvalA])
    have hsp_inv := scanPos_foldl_inv k σFrames u q le_rfl
    rw [List.take_length] at hsp_inv
    obtain ⟨hJu_eq, hδu_eq⟩ := hsp_inv.2.2.2.2.2 hu_lt_q
    have hprev_eq (h : Fin k) (d : Fin 3) :
        scanPrevAt k u (fun h' => scheduleBlock σ u (some h')) σFrames (h, d) =
          (prevSlot σ ⟨u, hu_lt_q⟩ h d).map fun p => (p.1.val, p.2) :=
      scanPrevAt_eq_prevSlot k σFrames ⟨u, hu_lt_q⟩ h d
    have hprov (w : ℕ) (hwu : w < u) (raw : List Bool)
        (hraw : lookupProvider w JIdx JViews AIdx AViews = some raw) :
        (∀ j : Fin q, j.val ≤ w → trueSched j = σ j) ∧
        (decoderEpochView k State).decode raw = trueView ⟨w, by omega⟩ := by
      unfold lookupProvider lookupInTable at hraw
      cases hJ : findPosByVal w JIdx with
      | some pJ =>
        simp only [hJ, Option.map_some, Option.some.injEq] at hraw
        subst hraw
        exact ihJ w (by omega) (by omega) pJ hJ
      | none =>
        simp only [hJ, Option.map_none, Option.map_eq_some_iff] at hraw
        obtain ⟨pA, hfpA, rfl⟩ := hraw
        exact ihA w hwu (by omega) pA hfpA
    have hcheck' : checkLocalEpoch M ⟨b, scheduleBlock σ u, σ ⟨u, hu_lt_q⟩, u,
        scanPrevAt k u (fun h' => scheduleBlock σ u (some h')) σFrames,
        extractXWin (x, b, scheduleBlock σ u none), fetchAt AViews posA,
        if u = 0 then some [] else lookupProvider (u - 1) JIdx JViews AIdx AViews,
        fun hd => match scanPrevAt k u (fun h' => scheduleBlock σ u (some h')) σFrames hd with
          | none => some []
          | some (u', _) => lookupProvider u' JIdx JViews AIdx AViews⟩ = true := by
      simpa only [ppstLocalBundle, fetchAt_eq_getElem hposA_lt, hvalA,
        show (scanPosAt k u σFrames).savedPos = scheduleBlock σ u from hJu_eq,
        show (scanPosAt k u σFrames).savedMove = σ ⟨u, hu_lt_q⟩ from hδu_eq] using hcheck
    refine checkLocalEpoch_sound M hb_pos x σ ⟨u, hu_lt_q⟩ _ _ _ _ hcheck' hprev_eq
      (fun hu0 raw hraw => ?_) (fun h d u' d' hpv raw hraw => ?_)
    · dsimp only at hu0
      simp only [hu0, ↓reduceIte] at hraw
      obtain ⟨hsch, hvw⟩ := hprov (u - 1) (by omega) raw hraw
      refine ⟨fun j hj => hsch j (by dsimp only at hj; omega), ?_⟩
      change ((decoderEpochView k State).decode raw).ctrl =
        controlData ((trueRun u).blockControl b)
      rw [hvw]
      simp only [trueView, show u - 1 + 1 = u by omega]
    · have hpv' : scanPrevAt k u (fun h' => scheduleBlock σ u (some h')) σFrames (h, d) =
          some (u'.val, d') := by
        rw [hprev_eq h d, hpv]
        rfl
      simp only [hpv'] at hraw
      obtain ⟨hu'u, -, -⟩ := prevSlot_eq_some_iff.mp hpv
      exact congrFun (congrArg EpochView.win (hprov u'.val hu'u raw hraw).2) h

/-- Soundness of `ppstVerifier M`: whenever `u₁` (`|u₁| ≤ L`) withstands all universal challenges
`w₂, w₄` of length `L`, `M` emits `[true]` after `q * b` steps, hence `x ∈ A`. -/
private theorem ppstVerifier_sound {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    {A : Set (List Bool)} (M : MultiTapeTM k Bool State) {T_M : List Bool → ℕ}
    (hM : ∀ x, M.ComputesInTimeAndSpace x (encBool (indicator A x)) (T_M x) (T_M x))
    (x : List Bool) (L : ℕ) (u₁ : List Bool) (hu₁_len : u₁.length ≤ L)
    (hall : ∀ w₂ : List Bool, w₂.length = L →
      ∃ u₃ : List Bool, u₃.length ≤ L ∧
        ∀ w₄ : List Bool, w₄.length = L → ppstVerifier M (x, ⟨u₁, w₂, u₃, w₄⟩) = true) :
    x ∈ A := by
  let b := ofBits (undelimit u₁)
  let r₁ := dropDelimited u₁
  let σFrames := frames (undelimit r₁)
  let r₂ := dropDelimited r₁
  let JIdx := frames (undelimit r₂)
  let JViews := frames (dropDelimited r₂)
  let q := σFrames.length
  let σ := scheduleOfFrames k σFrames
  let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
  let D := decoderEpochView k State
  obtain ⟨u₃_0, -, hu₃_0⟩ := hall (List.replicate L false) List.length_replicate
  obtain ⟨hb_pos, hq_pos, posLast, hfl, haccl⟩ :=
    ppstCore_header_of_true M (hu₃_0 (List.replicate L false) List.length_replicate)
  change 0 < b at hb_pos
  change 0 < q at hq_pos
  change findPosByVal (q - 1) JIdx = some posLast at hfl
  change checkAcceptRaw k State (fetchAt JViews posLast) = true at haccl
  have : NeZero b := ⟨Nat.ne_of_gt hb_pos⟩
  have hJIdx_le_L : JIdx.length ≤ L :=
    (length_frames_le _).trans ((length_undelimit_le _).trans
      ((length_dropDelimited_le _).trans ((length_dropDelimited_le _).trans hu₁_len)))
  let coinsAll := List.replicate (q * b) false
  let trueRun (i : ℕ) : Cfg k Bool State x := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
  let trueSched : Schedule k q := P.schedule b q coinsAll (Cfg.init M.q₀ x)
  let trueView (i : Fin q) : EpochView k State :=
    ⟨controlData ((trueRun (i.val + 1)).blockControl b),
     fun h => windowCells b ((trueRun (i.val + 1)).windowContents b (scheduleBlock σ i.val) h)⟩
  have hOuter : ∀ v : ℕ, ∀ hv : v < q, ∀ posJ, findPosByVal v JIdx = some posJ →
      (∀ j : Fin q, j.val ≤ v → trueSched j = σ j) ∧
      D.decode (fetchAt JViews posJ) = trueView ⟨v, hv⟩ := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ihJ =>
      intro hv posJ hfindJ
      obtain ⟨hposJ_lt, hvalJ, -⟩ := findPosByVal_eq_some_iff.mp hfindJ
      obtain ⟨w₂, hw₂_len, hw₂_bits⟩ := exists_padded_encNat (hposJ_lt.trans_le hJIdx_le_L)
      obtain ⟨u₃, hu₃_len, hu₃_all⟩ := hall w₂ hw₂_len
      let AIdx := frames (undelimit u₃)
      let AViews := frames (dropDelimited u₃)
      have htest := hu₃_all (List.replicate L false) List.length_replicate
      rw [ppstVerifier, show unpackPPST (x, ⟨u₁, w₂, u₃, List.replicate L false⟩) =
        ⟨x, b, σFrames, JIdx, JViews, AIdx, AViews, posJ, ofBits (List.replicate L false)⟩ by
          simp only [unpackPPST, hw₂_bits, b, r₁, σFrames, r₂, JIdx, JViews, AIdx, AViews]] at htest
      have hv_in_A := ppstCore_v_in_A_of_true M htest hposJ_lt
        (by rwa [fetchAt_eq_getElem hposJ_lt, hvalJ])
      rw [fetchAt_eq_getElem hposJ_lt, hvalJ] at hv_in_A
      obtain ⟨posAv, hfav, heqv⟩ := hv_in_A
      have hres := ppstVerifier_sound_inner M x u₁ w₂ u₃ L hu₃_len v posJ hb_pos hposJ_lt hvalJ
        hw₂_bits hv hu₃_all ihJ v le_rfl posAv hfav
      change (∀ j : Fin q, j.val ≤ v → trueSched j = σ j) ∧
        D.decode (fetchAt AViews posAv) = trueView ⟨v, hv⟩ at hres
      rwa [heqv] at hres
  obtain ⟨-, hviewLast⟩ := hOuter (q - 1) (by omega) posLast hfl
  have htrack : OutputSummary.ofList (trueRun q).output = OutputSummary.accept := by
    rw [checkAcceptRaw, decide_eq_true_eq] at haccl
    change (D.decode (fetchAt JViews posLast)).ctrl.track = OutputSummary.accept at haccl
    rw [hviewLast] at haccl
    simpa only [trueView, controlData, Cfg.blockControl, show q - 1 + 1 = q by omega] using haccl
  have hout_true : (trueRun q).output = [true] := OutputSummary.ofList_eq_accept_iff.mp htrack
  have hrun_eq : trueRun q = M.runFrom (Cfg.init M.q₀ x) (q * b) :=
    BlockComputation.boundary_ofDeterministic (input := x) (b := b) (q := q) M le_rfl
  rw [hrun_eq] at hout_true
  have hpre := (hM x).output_runFrom_prefix (q * b)
  rw [show M.initCfg x = Cfg.init M.q₀ x from rfl, hout_true, encBool_apply] at hpre
  obtain ⟨_, hsuf⟩ := hpre
  have hind : indicator A x = true := (List.cons.inj hsuf).1.symm
  by_contra hxA
  simp [indicator, hxA] at hind

/-! ### Parameter selection and PPST (1983) speedup -/

private theorem logStar_two_pow_le (m : ℕ) : Nat.logStar (2 ^ m) ≤ Nat.logStar m + 1 :=
  Nat.logStar_le_iff.2 <| by
    rw [Nat.twoTower_succ]
    exact Nat.pow_le_pow_right Nat.two_pos (Nat.le_twoTower_logStar m)

private theorem exists_logStar_div_size_pow (D : ℕ) :
    ∃ N₀ : ℕ, ∀ T, N₀ ≤ T → Nat.logStar T ≤ Nat.logStar (T / (T.size + 1) ^ D) + 1 := by
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le (D + 2)
  refine ⟨max (2 ^ (2 * C + 2)) 2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hTpow : 2 ^ (2 * C + 2) ≤ T := (le_max_left _ _).trans hT
  have hsz_gt : 2 * C + 2 < T.size := Nat.lt_size.mpr hTpow
  have hCT := hC T
  rw [encNat_apply, Nat.size_eq_bits_len] at hCT
  have hCpos : 0 < C :=
    Nat.pos_of_mul_pos_right ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans hCT)
  have hmul_le : T.size * (T.size + 1) ^ D ≤ T := by
    have h1 : (2 * C) * (T.size * (T.size + 1) ^ D) ≤ (T.size + 1) ^ (D + 2) := by
      calc (2 * C) * (T.size * (T.size + 1) ^ D)
          = ((2 * C) * T.size) * (T.size + 1) ^ D := by ring
        _ ≤ ((T.size + 1) * (T.size + 1)) * (T.size + 1) ^ D :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
        _ = (T.size + 1) ^ (D + 2) := by rw [pow_add, pow_two]; ring
    have h2 : C * (T + 1) ≤ (2 * C) * T :=
      (Nat.mul_le_mul_left C (by omega : T + 1 ≤ 2 * T)).trans_eq (by ring)
    exact Nat.le_of_mul_le_mul_left (h1.trans (hCT.trans h2)) (by omega)
  have hsz_le_div : T.size ≤ T / (T.size + 1) ^ D :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos _))).mpr hmul_le
  have hT_le_pow : T ≤ 2 ^ (T / (T.size + 1) ^ D) :=
    (Nat.lt_size_self T).le.trans (Nat.pow_le_pow_right Nat.two_pos hsz_le_div)
  exact (Nat.logStar_mono hT_le_pow).trans (logStar_two_pow_le _)

private lemma choose_ppst_params_loc_bound {dScan dLoc C_sz_loc T q : ℕ}
    (hC_sz_loc : ((encNat T).length + 1) ^ ((dScan + 2) * dLoc + dLoc + 2) ≤ C_sz_loc * (T + 1))
    (hqsz_le : q.size ≤ T.size) (hls_le_sz1 : Nat.logStar T + 1 ≤ T.size + 2) :
    let b := (T.size + 1) ^ (dScan + 2)
    (b + q.size + 1) ^ dLoc ≤
      (2 ^ (dLoc + 2) * C_sz_loc + 8) * (T / (Nat.logStar T + 1) + 1) := by
  intro b
  have hsz_le_b : T.size + 1 ≤ b := Nat.le_self_pow (by omega) (T.size + 1)
  have hpow_l : (b + q.size + 1) ^ dLoc ≤ 2 ^ dLoc * (T.size + 1) ^ ((dScan + 2) * dLoc) :=
    ((Nat.pow_le_pow_left (by omega : b + q.size + 1 ≤ 2 * b) dLoc).trans_eq
      (mul_pow _ _ _)).trans_eq (by rw [← pow_mul])
  rw [encNat_apply, Nat.size_eq_bits_len] at hC_sz_loc
  have hmul_ls : (b + q.size + 1) ^ dLoc * (Nat.logStar T + 1) ≤
      2 ^ (dLoc + 1) * C_sz_loc * (T + 1) :=
    calc (b + q.size + 1) ^ dLoc * (Nat.logStar T + 1)
        ≤ (2 ^ dLoc * (T.size + 1) ^ ((dScan + 2) * dLoc)) * (2 * (T.size + 1)) :=
          Nat.mul_le_mul hpow_l (by omega)
      _ = 2 ^ (dLoc + 1) * (T.size + 1) ^ ((dScan + 2) * dLoc + 1) := by
          rw [pow_succ, pow_succ]
          ring
      _ ≤ 2 ^ (dLoc + 1) * (C_sz_loc * (T + 1)) := Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans hC_sz_loc)
      _ = 2 ^ (dLoc + 1) * C_sz_loc * (T + 1) := by ring
  have hdm := Nat.div_add_mod T (Nat.logStar T + 1)
  have hml := Nat.mod_lt T (Nat.add_pos_right (Nat.logStar T) Nat.one_pos)
  have hT1 : T + 1 ≤ 2 * ((T / (Nat.logStar T + 1) + 1) * (Nat.logStar T + 1)) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (T / _)]
    omega
  have hdiv2 : (2 ^ (dLoc + 1) * C_sz_loc * (T + 1)) / (Nat.logStar T + 1) ≤
      2 ^ (dLoc + 2) * C_sz_loc * (T / (Nat.logStar T + 1) + 1) :=
    Nat.div_le_of_le_mul <|
      (Nat.mul_le_mul_left (2 ^ (dLoc + 1) * C_sz_loc) hT1).trans_eq (by rw [pow_succ]; ring)
  exact ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hmul_ls).trans
    (hdiv2.trans (Nat.mul_le_mul_right _ (by omega)))

/-- Arithmetic bounds for the asymptotic PPST parameter choice `b = (T.size + 1) ^ (dScan + 2)`
and `q = ⌈T / b⌉` when `T` exceeds the threshold `T₀`. -/
private lemma choose_ppst_params_arith {dScan dLoc N₀_seg N₀_ls C_sz_loc C_sz_b T : ℕ}
    (hN₀_pos : 1 ≤ N₀_seg)
    (hls_div : ∀ n, N₀_ls ≤ n → Nat.logStar n ≤ Nat.logStar (n / (n.size + 1) ^ (dScan + 2)) + 1)
    (hC_sz_loc : ∀ n, ((encNat n).length + 1) ^ ((dScan + 2) * dLoc + dLoc + 2) ≤
      C_sz_loc * (n + 1))
    (hC_sz_b : ∀ n, ((encNat n).length + 1) ^ (dScan + 4) ≤ C_sz_b * (n + 1))
    (hT_ge_ls : N₀_ls ≤ T)
    (hT_ge_pow : 2 ^ (2 * C_sz_b * (N₀_seg + 4) + 4) ≤ T)
    (hT_ge16 : 16 ≤ T) :
    let b := (T.size + 1) ^ (dScan + 2)
    let q := (T + b - 1) / b
    1 ≤ b ∧ N₀_seg ≤ q ∧ 1 ≤ q ∧ T ≤ q * b ∧ q * b ≤ 2 * T ∧
    q ≤ 2 * (T / (Nat.logStar T + 1)) ∧
    (q + 1) * (q.size + 1) ^ dScan ≤ 8 * (T / (Nat.logStar T + 1)) ∧
    (b + q.size + 1) ^ dLoc ≤ (2 ^ (dLoc + 2) * C_sz_loc + 8) * (T / (Nat.logStar T + 1) + 1) ∧
    q.size + 1 ≤ b ∧ Nat.logStar T + 1 ≤ 2 * (Nat.logStar q + 1) := by
  intro b q
  have hTsz_gt : 2 * C_sz_b * (N₀_seg + 4) + 4 < T.size := Nat.lt_size.mpr hT_ge_pow
  have hb_pos : 1 ≤ b := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hsz_b := hC_sz_b T
  rw [encNat_apply, Nat.size_eq_bits_len] at hsz_b
  have hNb_le_T : (N₀_seg + 4) * b ≤ T := by
    have h1 : (2 * C_sz_b) * ((N₀_seg + 4) * b) ≤ (T.size + 1) ^ (dScan + 3) :=
      ((Nat.mul_le_mul_right b (by omega : 2 * C_sz_b * (N₀_seg + 4) ≤ T.size + 1)).trans_eq
        (pow_succ' (T.size + 1) (dScan + 2)).symm).trans_eq' (by ring)
    have h2 : (T.size + 1) ^ (dScan + 3) ≤ (2 * C_sz_b) * T :=
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans hsz_b).trans
        ((Nat.mul_le_mul_left C_sz_b (by omega : T + 1 ≤ 2 * T)).trans_eq (by ring))
    have hCpos : 0 < 2 * C_sz_b :=
      Nat.mul_pos (by decide)
        (Nat.pos_of_mul_pos_right ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans hsz_b))
    exact Nat.le_of_mul_le_mul_left (h1.trans h2) hCpos
  have hb_le_T : b ≤ T := (Nat.le_mul_of_pos_left b (by omega : 0 < N₀_seg + 4)).trans hNb_le_T
  have hTb_ge : N₀_seg + 4 ≤ T / b := (Nat.le_div_iff_mul_le hb_pos).mpr hNb_le_T
  have hTb_le_q : T / b ≤ q := Nat.div_le_div_right (by omega)
  have hq_ge : N₀_seg ≤ q := (by omega : N₀_seg ≤ N₀_seg + 4).trans (hTb_ge.trans hTb_le_q)
  have hq_le_Tb1 : q ≤ T / b + 1 :=
    (Nat.div_le_div_right (by omega : T + b - 1 ≤ T + b)).trans (by rw [Nat.add_div_right T hb_pos])
  have hT_le_qb : T ≤ q * b := by
    have hdm := Nat.div_add_mod (T + b - 1) b
    have hml := Nat.mod_lt (T + b - 1) hb_pos
    have hmul : b * ((T + b - 1) / b) = q * b := Nat.mul_comm b q
    omega
  have hqb_le_2T : q * b ≤ 2 * T := by
    have h1 := Nat.mul_le_mul_right b hq_le_Tb1
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 := Nat.div_mul_le_self T b
    omega
  have hq_le_T : q ≤ T := by
    have h1 : T + b - 1 ≤ b * T + (b - 1) := by
      have := Nat.le_mul_of_pos_left T hb_pos
      omega
    exact (Nat.div_le_div_right h1).trans_eq
      (by rw [Nat.mul_add_div hb_pos, Nat.div_eq_of_lt (by omega), add_zero])
  have hqsz_le : q.size ≤ T.size := Nat.size_le_size hq_le_T
  have hls_le_sz1 : Nat.logStar T + 1 ≤ T.size + 2 := by
    have := (Nat.logStar_mono (Nat.lt_size_self T).le).trans (logStar_two_pow_le T.size)
    have := Nat.logStar_le_self T.size
    omega
  have hls_le_sq : Nat.logStar T + 1 ≤ (T.size + 1) ^ 2 := by
    rw [sq]
    have h2 : 2 * (T.size + 1) ≤ (T.size + 1) * (T.size + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hTb_div_ls : (T / b) * (T.size + 1) ^ dScan ≤ T / (Nat.logStar T + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr <|
      (((Nat.mul_le_mul_left _ hls_le_sq).trans_eq (Nat.mul_assoc _ _ _)).trans_eq
        (congrArg (T / b * ·) (pow_add (T.size + 1) dScan 2).symm)).trans
          (Nat.div_mul_le_self T b)
  refine ⟨hb_pos, hq_ge, hN₀_pos.trans hq_ge, hT_le_qb, hqb_le_2T, ?_, ?_,
    choose_ppst_params_loc_bound (hC_sz_loc T) hqsz_le hls_le_sz1, ?_, ?_⟩
  · have hmul_ls : T / b ≤ T / (Nat.logStar T + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr <|
        (Nat.mul_le_mul_left _ (hls_le_sq.trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))).trans (Nat.div_mul_le_self T b)
    omega
  · exact (((Nat.mul_le_mul (by omega : q + 1 ≤ 2 * (T / b))
      (Nat.pow_le_pow_left (by omega : q.size + 1 ≤ T.size + 1) dScan)).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left 2 hTb_div_ls)).trans (by omega)
  · exact (by omega : q.size + 1 ≤ T.size + 1).trans (Nat.le_self_pow (by omega) _)
  · have h1 : Nat.logStar T ≤ Nat.logStar (T / b) + 1 := hls_div T hT_ge_ls
    have := Nat.logStar_mono hTb_le_q
    omega

/-- Uniform PPST parameter choice `(b, q, J)` for any step bound `T ≥ 1`, separating the small
regime `T < T₀` (`b = 1, q = T, J = univ`) from the asymptotic regime `T ≥ T₀`
(`b = (T.size + 1) ^ (dScan + 2)`, `q = ⌈T / b⌉`, segregator `J` from
`exists_segregator_multiPushdown_logStar`). -/
private lemma choose_ppst_params {k : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) (dScan dLoc : ℕ) (hdLoc : 1 ≤ dLoc) :
    ∃ (C_loc_fac C_small : ℕ), 1 ≤ C_loc_fac ∧
      ∀ (x : List Bool) (T : ℕ), 1 ≤ T →
        ∃ (b q : ℕ), 1 ≤ b ∧ ∃ hq : 1 ≤ q, T ≤ q * b ∧
          q ≤ 2 * (T / (Nat.logStar T + 1)) + C_small ∧
          (q + 1) * (q.size + 1) ^ dScan ≤ 8 * (T / (Nat.logStar T + 1)) + C_small ∧
          (b + q.size + 1) ^ dLoc ≤ C_loc_fac * (T / (Nat.logStar T + 1) + 1) + C_small ∧
          ∃ (J : Finset (Fin q)),
            ⟨q - 1, by omega⟩ ∈ J ∧
            (#J) * (b + q.size + 1) ≤
              256 * (k + 2) * C_loc_fac * (T / (Nat.logStar T + 1) + 1) + C_small ∧
            ∀ v : Fin q,
              #(ancestorsAvoiding (scheduleMultiPushdownGraph
                ((MultiTapePTM.ofDeterministic M).schedule b q (List.replicate (q * b) false)
                  (Cfg.init M.q₀ x))) J v) * (b + q.size + 1) ≤
                512 * (k + 2) * C_loc_fac * (T / (Nat.logStar T + 1) + 1) + C_small := by
  obtain ⟨N₀_seg, hN₀_pos, hSeg⟩ :=
    exists_segregator_multiPushdown_logStar (r := 2 * k + 1)
  obtain ⟨N₀_ls, hls_div⟩ := exists_logStar_div_size_pow (dScan + 2)
  obtain ⟨C_sz_loc, hC_sz_loc⟩ := exists_pow_length_encNat_le ((dScan + 2) * dLoc + dLoc + 2)
  obtain ⟨C_sz_b, hC_sz_b⟩ := exists_pow_length_encNat_le (dScan + 4)
  let T₀ : ℕ := max N₀_ls (max (2 ^ (2 * C_sz_b * (N₀_seg + 4) + 4)) 16)
  let C_loc_fac : ℕ := 2 ^ (dLoc + 2) * C_sz_loc + 8
  let C_small : ℕ := (T₀ + 2) * (T₀ + 2) ^ dScan + (T₀ + 4) ^ dLoc +
    256 * (k + 2) * (T₀ + 2) ^ 2 + 64
  refine ⟨C_loc_fac, C_small, by dsimp only [C_loc_fac]; omega, fun x T hT_pos => ?_⟩
  let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
  by_cases hsmall : T < T₀
  · have hsz : T.size ≤ T := Nat.size_le.mpr Nat.lt_two_pow_self
    have hsq_le : (T₀ + 2) ^ 2 ≤ C_small :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < 256 * (k + 2))).trans
        (by dsimp only [C_small]; omega)
    have hfin_le (S : Finset (Fin T)) : #S * (1 + T.size + 1) ≤ C_small := by
      have hc : #S ≤ T := (Finset.card_le_univ S).trans_eq (Fintype.card_fin T)
      exact ((Nat.mul_le_mul (by omega) (by omega) : _ ≤ (T₀ + 2) * (T₀ + 2)).trans_eq
        (sq _).symm).trans hsq_le
    refine ⟨1, T, le_rfl, hT_pos, by rw [mul_one],
      ((by omega : T ≤ T₀ + 2).trans (Nat.le_self_pow (by decide) _)).trans
        (hsq_le.trans (Nat.le_add_left _ _)),
      (Nat.mul_le_mul (by omega : T + 1 ≤ T₀ + 2)
        (Nat.pow_le_pow_left (by omega : T.size + 1 ≤ T₀ + 2) dScan)).trans
        (by dsimp only [C_small]; omega),
      (Nat.pow_le_pow_left (by omega : 1 + T.size + 1 ≤ T₀ + 4) dLoc).trans
        (by dsimp only [C_small]; omega),
      Finset.univ, Finset.mem_univ _, (hfin_le _).trans (Nat.le_add_left _ _),
      fun _ => (hfin_le _).trans (Nat.le_add_left _ _)⟩
  · have hT_ge₀ : T₀ ≤ T := Nat.le_of_not_lt hsmall
    obtain ⟨hb_pos, hq_ge, hq_pos, hT_le_qb, hqb_le_2T, hq_b, hscan_b, hloc_b, hsz_le_b, hls_q⟩ :=
      choose_ppst_params_arith hN₀_pos hls_div hC_sz_loc hC_sz_b
        ((le_max_left _ _).trans hT_ge₀)
        (((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge₀)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hT_ge₀)
    set b := (T.size + 1) ^ (dScan + 2)
    set q := (T + b - 1) / b
    set Q := T / (Nat.logStar T + 1) + 1
    have hb_le_Tls : b ≤ C_loc_fac * Q :=
      ((by omega : b ≤ b + q.size + 1).trans (Nat.le_self_pow (by omega) _)).trans hloc_b
    obtain ⟨J, hlast, hJ_card, hanc_card⟩ := hSeg q hq_ge (scheduleMultiPushdownGraph
      (P.schedule b q (List.replicate (q * b) false) (Cfg.init M.q₀ x)))
    have hq_div_b (c : ℕ) : (c * q / (Nat.logStar q + 1)) * (2 * b) ≤ 8 * c * Q := by
      have h1 : (c * q / (Nat.logStar q + 1)) * (2 * b) * (Nat.logStar T + 1) ≤ 8 * c * T :=
        calc _ ≤ (c * q / (Nat.logStar q + 1)) * (2 * b) * (2 * (Nat.logStar q + 1)) :=
              Nat.mul_le_mul_left _ hls_q
          _ = 4 * ((c * q / (Nat.logStar q + 1)) * (Nat.logStar q + 1)) * b := by ring
          _ ≤ 4 * (c * q) * b :=
              Nat.mul_le_mul_right b (Nat.mul_le_mul_left 4 (Nat.div_mul_le_self _ _))
          _ = 4 * c * (q * b) := by ring
          _ ≤ 4 * c * (2 * T) := Nat.mul_le_mul_left _ hqb_le_2T
          _ = 8 * c * T := by ring
      have hdm := Nat.div_add_mod T (Nat.logStar T + 1)
      have hml := Nat.mod_lt T (Nat.add_pos_right (Nat.logStar T) Nat.one_pos)
      have hTle : T ≤ (Nat.logStar T + 1) * Q := by
        dsimp only [Q]
        rw [Nat.mul_succ]
        omega
      exact ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr h1).trans
        (Nat.div_le_of_le_mul ((Nat.mul_le_mul_left (8 * c) hTle).trans_eq
          (by rw [Nat.succ_eq_add_one]; ring)))
    have hCf_pos : 1 ≤ C_loc_fac := by dsimp only [C_loc_fac]; omega
    have hseg_bound (x c1 c2 m : ℕ) (hx : x ≤ c1 * q / (Nat.logStar q + 1) + c2)
        (hc1 : 8 * c1 ≤ m * (k + 2)) (hc2 : 2 * c2 ≤ m * (k + 2)) :
        x * (b + q.size + 1) ≤ (2 * m) * (k + 2) * C_loc_fac * Q + C_small := by
      have h1 := Nat.mul_le_mul hx (by omega : b + q.size + 1 ≤ 2 * b)
      rw [Nat.add_mul] at h1
      have h2 := hq_div_b c1
      have hA : 8 * c1 * Q ≤ m * (k + 2) * C_loc_fac * Q :=
        Nat.mul_le_mul_right Q (hc1.trans (Nat.le_mul_of_pos_right _ hCf_pos))
      have hB : c2 * (2 * b) ≤ m * (k + 2) * C_loc_fac * Q :=
        ((Nat.mul_le_mul_left (2 * c2) hb_le_Tls).trans
          (Nat.mul_le_mul_right _ hc2)).trans_eq' (by ring) |>.trans_eq (by ring)
      have h2m : (2 * m) * (k + 2) * C_loc_fac * Q =
          m * (k + 2) * C_loc_fac * Q + m * (k + 2) * C_loc_fac * Q := by ring
      omega
    change (b + q.size + 1) ^ dLoc ≤ C_loc_fac * Q at hloc_b
    refine ⟨b, q, hb_pos, hq_pos, hT_le_qb, by omega, by omega, by omega, J, hlast,
      hseg_bound _ (8 * (2 * k + 1 + 1)) 2 128 hJ_card (by omega) (by omega),
      fun v => hseg_bound _ (16 * (2 * k + 1)) 1 256
        (by simpa only [Nat.add_comm 1] using hanc_card v) (by omega) (by omega)⟩

private lemma ppst_table_len_bound {m k Cv Cmv C_loc_fac C_small b qSize card Q : ℕ}
    (hm : 1 ≤ m) (hQ1 : 1 ≤ Q)
    (hcard : card * (b + qSize + 1) ≤ m * (k + 2) * C_loc_fac * Q + C_small) :
    2 * (card * (2 * qSize + 1)) + card * (2 * (Cv * (b + 1)) + 1) ≤
      2 * m * ((k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)) * Q := by
  have hQ : card * (b + qSize + 1) ≤ (m * (k + 2) * C_loc_fac + C_small) * Q :=
    hcard.trans ((Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hQ1) _).trans_eq
      (Nat.add_mul _ _ _).symm)
  have h1 : 2 * (card * (2 * qSize + 1)) + card * (2 * (Cv * (b + 1)) + 1) ≤
      (2 * Cv + 6) * (card * (b + qSize + 1)) := by
    have ha : card * (2 * qSize + 1) ≤ 2 * (card * (b + qSize + 1)) :=
      (Nat.mul_le_mul_left _ (by omega : 2 * qSize + 1 ≤ 2 * (b + qSize + 1))).trans_eq (by ring)
    have hb : card * (2 * (Cv * (b + 1)) + 1) ≤ (2 * Cv + 2) * (card * (b + qSize + 1)) :=
      (Nat.mul_le_mul_left _ (by
        have hcb : 2 * (Cv * (b + 1)) ≤ 2 * Cv * (b + qSize + 1) :=
          (Nat.mul_assoc 2 Cv (b + 1)).symm.trans_le (Nat.mul_le_mul_left (2 * Cv) (by omega))
        rw [Nat.add_mul]
        omega : 2 * (Cv * (b + 1)) + 1 ≤ (2 * Cv + 2) * (b + qSize + 1))).trans_eq (by ring)
    have hexp : 2 * (2 * (card * (b + qSize + 1))) + (2 * Cv + 2) * (card * (b + qSize + 1)) =
        (2 * Cv + 6) * (card * (b + qSize + 1)) := by ring
    omega
  have h2 : m * (k + 2) * C_loc_fac + C_small ≤ m * (k + 2) * (C_loc_fac + C_small + 64) := by
    have : C_small ≤ m * (k + 2) * C_small :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos hm (by omega))
    have : m * (k + 2) * (C_loc_fac + C_small + 64) =
        m * (k + 2) * C_loc_fac + m * (k + 2) * C_small + m * (k + 2) * 64 := by ring
    omega
  calc 2 * (card * (2 * qSize + 1)) + card * (2 * (Cv * (b + 1)) + 1)
      ≤ (2 * Cv + 6) * (card * (b + qSize + 1)) := h1
    _ ≤ (2 * Cv + 6) * ((m * (k + 2) * C_loc_fac + C_small) * Q) := Nat.mul_le_mul_left _ hQ
    _ = ((2 * Cv + 6) * (m * (k + 2) * C_loc_fac + C_small)) * Q := by ring
    _ ≤ ((2 * (Cv + Cmv + 16)) * (m * (k + 2) * (C_loc_fac + C_small + 64))) * Q :=
        Nat.mul_le_mul_right Q (Nat.mul_le_mul (by omega) h2)
    _ = 2 * m * ((k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)) * Q := by ring

private lemma ppst_wit_len_le_K {Ccore C_loc_fac C_small cM' C_wit K n t_div T_div len : ℕ}
    (hK : K = (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
      (3 * cM' + 4) + 256)
    (hT_div_le : T_div ≤ cM' * t_div + 2 * cM')
    (hcore : len ≤ C_wit * (T_div + 1)) :
    len ≤ K * (n + t_div) + K := by
  have h1 : T_div + 1 ≤ (3 * cM' + 4) * (n + t_div + 1) := by
    have hmul : cM' * t_div + 2 * cM' + 1 ≤ (3 * cM' + 4) * (t_div + 1) := by
      have hexp : (3 * cM' + 4) * (t_div + 1) =
          3 * (cM' * t_div) + 3 * cM' + 4 * t_div + 4 := by ring
      omega
    exact (Nat.add_le_add_right hT_div_le 1).trans
      (hmul.trans (Nat.mul_le_mul_left _ (by omega)))
  have hCK : C_wit * (3 * cM' + 4) ≤ K := by
    rw [hK]
    exact (Nat.mul_le_mul_right _ ((by omega :
      C_wit ≤ 64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256).trans
      (Nat.le_mul_of_pos_left _ (by omega)))).trans (Nat.le_add_right _ _)
  calc len ≤ C_wit * ((3 * cM' + 4) * (n + t_div + 1)) := hcore.trans (Nat.mul_le_mul_left _ h1)
    _ = (C_wit * (3 * cM' + 4)) * (n + t_div + 1) := by ring
    _ ≤ K * (n + t_div + 1) := Nat.mul_le_mul_right _ hCK
    _ = K * (n + t_div) + K := by ring

private lemma ppst_u1_len_bound {k Cv Cmv Ccore dLoc C_loc_fac C_small cM' C_wit K : ℕ}
    {n t_div T_div b q cardJ lenB lenS lenJI lenJV u1Len : ℕ}
    (hdLoc : 1 ≤ dLoc)
    (hC_wit : C_wit = 4096 * (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64))
    (hK : K = (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
      (3 * cM' + 4) + 256)
    (hT_div_le : T_div ≤ cM' * t_div + 2 * cM')
    (hq_b : q ≤ 2 * T_div + C_small)
    (hloc_b : (b + q.size + 1) ^ dLoc ≤ C_loc_fac * (T_div + 1) + C_small)
    (hJ_b : cardJ * (b + q.size + 1) ≤ 256 * (k + 2) * C_loc_fac * (T_div + 1) + C_small)
    (hlenB : lenB ≤ b) (hlenS : lenS ≤ q * (2 * Cmv + 1))
    (hlenJI : lenJI ≤ cardJ * (2 * q.size + 1))
    (hlenJV : lenJV ≤ cardJ * (2 * (Cv * (b + 1)) + 1))
    (hu1_eq : u1Len = 2 * lenB + 1 + (2 * lenS + 1 + (2 * lenJI + 1 + lenJV))) :
    u1Len ≤ C_wit * (T_div + 1) ∧ u1Len ≤ K * (n + t_div) + K := by
  set Q := T_div + 1
  set B := (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)
  have hQ1 : 1 ≤ Q := Nat.succ_pos _
  have hb_Q : lenB ≤ B * Q := by
    have h1 : b ≤ (C_loc_fac + C_small) * Q :=
      (((by omega : b ≤ b + q.size + 1).trans (Nat.le_self_pow (by omega) _)).trans hloc_b).trans
        ((Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hQ1) _).trans_eq (Nat.add_mul _ _ _).symm)
    have h2 : C_loc_fac + C_small ≤ B :=
      (by omega : C_loc_fac + C_small ≤ C_loc_fac + C_small + 64).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
    exact (hlenB.trans h1).trans (Nat.mul_le_mul_right Q h2)
  have hσ_Q : lenS ≤ 2 * B * Q := by
    have hq_Q : q ≤ (2 + C_small) * Q := hq_b.trans
      ((Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_succ _))
        (Nat.le_mul_of_pos_right _ hQ1)).trans_eq (Nat.add_mul _ _ _).symm)
    have h2 : (2 + C_small) * (2 * Cmv + 1) ≤ 2 * B :=
      ((Nat.mul_le_mul (by omega : 2 + C_small ≤ C_loc_fac + C_small + 64)
        (by omega : 2 * Cmv + 1 ≤ 2 * (Cv + Cmv + 16))).trans
        (Nat.le_mul_of_pos_left _ (by omega : 0 < k + 2))).trans_eq (by dsimp only [B]; ring)
    exact (hlenS.trans ((Nat.mul_le_mul_right _ hq_Q).trans_eq (by ring))).trans
      (Nat.mul_le_mul_right Q h2)
  have hJtot : 2 * (cardJ * (2 * q.size + 1)) + cardJ * (2 * (Cv * (b + 1)) + 1) ≤ 512 * (B * Q) :=
    (ppst_table_len_bound (m := 256) (Cv := Cv) (Cmv := Cmv) (by decide) hQ1 hJ_b).trans_eq
      (by dsimp only [B]; ring)
  have hB1 : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hQ_le_BQ : Q ≤ B * Q := Nat.le_mul_of_pos_left Q hB1
  have hCwB : C_wit * Q = 4096 * (B * Q) := by rw [hC_wit]; dsimp only [B]; ring
  have hcore : u1Len ≤ C_wit * Q := by
    rw [hu1_eq, hCwB]
    have h2B : 2 * B * Q = 2 * (B * Q) := by ring
    omega
  exact ⟨hcore, ppst_wit_len_le_K hK hT_div_le hcore⟩

private lemma ppst_u3_len_bound {k Cv Cmv Ccore C_loc_fac C_small cM' C_wit K : ℕ}
    {n t_div T_div b q cardA lenAI lenAV u3Len : ℕ}
    (hC_wit : C_wit = 4096 * (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64))
    (hK : K = (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
      (3 * cM' + 4) + 256)
    (hT_div_le : T_div ≤ cM' * t_div + 2 * cM')
    (hA_b : cardA * (b + q.size + 1) ≤ 512 * (k + 2) * C_loc_fac * (T_div + 1) + C_small)
    (hlenAI : lenAI ≤ cardA * (2 * q.size + 1))
    (hlenAV : lenAV ≤ cardA * (2 * (Cv * (b + 1)) + 1))
    (hu3_eq : u3Len = 2 * lenAI + 1 + lenAV) :
    u3Len ≤ C_wit * (T_div + 1) ∧ u3Len ≤ K * (n + t_div) + K := by
  set Q := T_div + 1
  set B := (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)
  have hQ1 : 1 ≤ Q := Nat.succ_pos _
  have hAtot : 2 * (cardA * (2 * q.size + 1)) + cardA * (2 * (Cv * (b + 1)) + 1) ≤
      1024 * (B * Q) :=
    (ppst_table_len_bound (m := 512) (Cv := Cv) (Cmv := Cmv) (by decide) hQ1 hA_b).trans_eq
      (by dsimp only [B]; ring)
  have hB1 : 1 ≤ B * Q :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hQ1
  have hCwB : C_wit * Q = 4096 * (B * Q) := by rw [hC_wit]; dsimp only [B]; ring
  have hcore : u3Len ≤ C_wit * Q := by omega
  exact ⟨hcore, ppst_wit_len_le_K hK hT_div_le hcore⟩

private lemma ppst_runtime_bound {Ccore C_loc_fac C_small cM' C_wit K : ℕ}
    {n t_div T_div lenU1 lenU3 lenW2 lenW4 lenU lenIn scan loc tcore : ℕ}
    (hK : K = (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
      (3 * cM' + 4) + 256)
    (hT_div_le : T_div ≤ cM' * t_div + 2 * cM')
    (hu1 : lenU1 ≤ C_wit * (T_div + 1)) (hu3 : lenU3 ≤ C_wit * (T_div + 1))
    (hscan : scan ≤ 8 * T_div + C_small) (hloc : loc ≤ C_loc_fac * (T_div + 1) + C_small)
    (hlenU : lenU ≤ 32 * (n + lenU1 + lenU3 + lenW2 + lenW4 + 1))
    (hlenIn : lenIn ≤ 4 * (n + lenU1 + lenU3 + lenW2 + lenW4 + 1))
    (hcore : tcore ≤ Ccore * (lenU + scan + loc)) :
    lenIn + tcore ≤ K * (n + (n + t_div) + lenW2 + lenW4 + 1) := by
  set Z := n + (n + t_div) + lenW2 + lenW4 + 1
  set M := (3 * cM' + 4) * Z
  set B := (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) * M
  have hZM : Z ≤ M := Nat.le_mul_of_pos_left Z (by omega)
  have hQM : T_div + 1 ≤ M := by
    have h1 : T_div + 1 ≤ (3 * cM' + 4) * (t_div + 1) := by
      have hexp : (3 * cM' + 4) * (t_div + 1) =
          3 * (cM' * t_div) + 3 * cM' + 4 * t_div + 4 := by ring
      omega
    exact h1.trans (Nat.mul_le_mul_left _ (by
      dsimp only [Z]
      omega))
  have h1M : 1 ≤ M := (by dsimp only [Z]; omega : 1 ≤ Z).trans hZM
  have hall : n + lenU1 + lenU3 + lenW2 + lenW4 + 1 ≤ (2 * C_wit + 1) * M := by
    have h13 : lenU1 + lenU3 ≤ 2 * C_wit * M := by
      have hmul := Nat.mul_le_mul_left (2 * C_wit) hQM
      have hexp : 2 * C_wit * (T_div + 1) = C_wit * (T_div + 1) + C_wit * (T_div + 1) := by ring
      omega
    rw [Nat.add_mul, Nat.one_mul]
    dsimp only [Z] at hZM
    omega
  have hlenU_M : lenU ≤ (64 * C_wit + 32) * M :=
    (hlenU.trans (Nat.mul_le_mul_left 32 hall)).trans_eq (by ring)
  have hlenIn_B : lenIn ≤ B :=
    ((hlenIn.trans (Nat.mul_le_mul_left 4 hall)).trans_eq
      (by ring : 4 * ((2 * C_wit + 1) * M) = (8 * C_wit + 4) * M)).trans
      (Nat.mul_le_mul_right M (by omega))
  have hsum_B : lenU + scan + loc ≤ B := by
    have hCs : C_small ≤ C_small * M := Nat.le_mul_of_pos_right _ h1M
    have hsc : scan ≤ (8 + C_small) * M := by
      rw [Nat.add_mul]
      omega
    have hlc : loc ≤ (C_loc_fac + C_small) * M := by
      have hm := Nat.mul_le_mul_left C_loc_fac hQM
      rw [Nat.add_mul]
      omega
    have hexp : (64 * C_wit + C_loc_fac + 2 * C_small + 40) * M =
        (64 * C_wit + 32) * M + (8 + C_small) * M + (C_loc_fac + C_small) * M := by ring
    exact (by omega :
      lenU + scan + loc ≤ (64 * C_wit + C_loc_fac + 2 * C_small + 40) * M).trans
        (Nat.mul_le_mul_right M (by omega))
  have hcore_B : tcore ≤ Ccore * B := hcore.trans (Nat.mul_le_mul_left Ccore hsum_B)
  have htot : (Ccore + 1) * B ≤ K * Z := by
    have h2 : (Ccore + 16) * B =
        (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) * (3 * cM' + 4) * Z := by
      dsimp only [B, M]
      ring
    exact ((Nat.mul_le_mul_right B (by omega : Ccore + 1 ≤ Ccore + 16)).trans_eq h2).trans
      (Nat.mul_le_mul_right Z (by omega))
  rw [Nat.add_mul, Nat.one_mul] at htot
  omega

private lemma scan_encSchedule_eq {k q : ℕ} (σ : Schedule k q) (u : Fin q) :
    let σFrames := (List.ofFn σ).map (encFinite (MoveVec k))
    (scanPosAt k u.val σFrames).savedPos = scheduleBlock σ u.val ∧
    (scanPosAt k u.val σFrames).savedMove = σ u ∧
    ∀ h d, scanPrevAt k u.val (fun h' => scheduleBlock σ u.val (some h')) σFrames (h, d) =
      (prevSlot σ u h d).map fun p => (p.1.val, p.2) := by
  intro σFrames
  have hσ_len : σFrames.length = q := by simp [σFrames]
  have hsched_eq (i : Fin q) :
      scheduleOfFrames k σFrames (i.cast hσ_len.symm) = σ i := by
    simp only [scheduleOfFrames, σFrames, Fin.val_cast, List.getElem_map, List.getElem_ofFn,
      decodeMoveVec_enc]
  have hblk_sched (j : ℕ) (hj : j ≤ q) :
      scheduleBlock (scheduleOfFrames k σFrames) j = scheduleBlock σ j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext head
      rw [scheduleBlock_succ _ (by rw [hσ_len]; omega), scheduleBlock_succ _ (by omega),
        ih (by omega), show scheduleOfFrames k σFrames ⟨j, by rw [hσ_len]; omega⟩ =
          σ ⟨j, by omega⟩ from hsched_eq ⟨j, by omega⟩]
  have hsp_inv := scanPos_foldl_inv k σFrames u.val q (by rw [hσ_len])
  have htake : σFrames.take q = σFrames := by
    rw [← hσ_len, List.take_length]
  rw [htake] at hsp_inv
  obtain ⟨hJu', hδu'⟩ := hsp_inv.2.2.2.2.2 u.isLt
  refine ⟨hJu'.trans (hblk_sched u.val u.isLt.le), hδu'.trans (hsched_eq u), fun h d => ?_⟩
  have h1 := scanPrevAt_eq_prevSlot k σFrames (u.cast hσ_len.symm) h d
  have hfun : (fun h' => scheduleBlock (scheduleOfFrames k σFrames) u.val (some h')) =
      fun h' => scheduleBlock σ u.val (some h') :=
    funext fun h' => congrFun (hblk_sched u.val u.isLt.le) (some h')
  dsimp only [Fin.val_cast] at h1
  rw [hfun] at h1
  rw [h1]
  have hpb_eq (i : Fin q) (d' : Fin 3) :
      portBlock (scheduleOfFrames k σFrames) (i.cast hσ_len.symm) h d' = portBlock σ i h d' := by
    simp only [portBlock, Fin.val_cast, congrFun (hblk_sched i.val i.isLt.le) (some h)]
  have hin_eq (i j : Fin q) (d' : Fin 3) :
      InWindow (scheduleOfFrames k σFrames) h
        (portBlock (scheduleOfFrames k σFrames) (i.cast hσ_len.symm) h d') (j.cast hσ_len.symm) ↔
      InWindow σ h (portBlock σ i h d') j := by
    simp only [InWindow, hpb_eq, Fin.val_cast, congrFun (hblk_sched j.val j.isLt.le) (some h)]
  cases hleft : prevSlot σ u h d with
  | none =>
    rw [Option.map_none, Option.map_eq_none_iff, prevSlot_eq_none_iff]
    intro j hj
    have hj_cast : (j.cast hσ_len).cast hσ_len.symm = j := Fin.ext rfl
    rw [← hj_cast]
    exact (hin_eq u (j.cast hσ_len) d).not.mpr (prevSlot_eq_none_iff.mp hleft (j.cast hσ_len) hj)
  | some p' =>
    obtain ⟨u', d'⟩ := p'
    obtain ⟨hu'u, hpb', hbet'⟩ := prevSlot_eq_some_iff.mp hleft
    have hres : prevSlot (scheduleOfFrames k σFrames) (u.cast hσ_len.symm) h d =
        some (u'.cast hσ_len.symm, d') := by
      refine prevSlot_eq_some_iff.mpr ⟨Fin.lt_def.mpr hu'u, ?_, fun m hm1 hm2 => ?_⟩
      · rw [hpb_eq u' d', hpb_eq u d, hpb']
      · have hm_cast : (m.cast hσ_len).cast hσ_len.symm = m := Fin.ext rfl
        rw [← hm_cast]
        exact (hin_eq u (m.cast hσ_len) d).not.mpr (hbet' (m.cast hσ_len) hm1 hm2)
    rw [hres, Option.map_some, Option.map_some]
    rfl

private lemma lookupInTable_finset_mem {k q : ℕ} {State : Type} [Finite State]
    (S : Finset (Fin q)) (f : Fin q → EpochView k State) {w : Fin q} (hw : w ∈ S) :
    lookupInTable w.val ((S.toList.map Fin.val).map encNat)
      ((S.toList.map f).map encEpochView) = some (encEpochView (f w)) := by
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hw)
  have hex : ∃ p, findPosByVal w.val ((S.toList.map Fin.val).map encNat) = some p := by
    refine findPosByVal_eq_some_of_mem ⟨⟨j, by simpa only [List.length_map] using hj⟩, ?_⟩
    simp only [List.getElem_map, hjeq]
    exact Decoder.nat.decode_enc w.val
  obtain ⟨p, hp⟩ := hex
  obtain ⟨hplt, hval, -⟩ := findPosByVal_eq_some_iff.mp hp
  simp only [List.length_map, List.getElem_map] at hplt hval
  rw [show ofBits (encNat (S.toList[p]).val) = (S.toList[p]).val from
    Decoder.nat.decode_enc _] at hval
  have hplt' : p < ((S.toList.map f).map encEpochView).length := by
    simpa only [List.length_map] using hplt
  rw [lookupInTable, hp, Option.map_some, fetchAt_eq_getElem hplt', List.getElem_map,
    List.getElem_map, Fin.ext hval]

private lemma lookupInTable_finset_notMem {k q : ℕ} {State : Type} [Finite State]
    (S : Finset (Fin q)) (f : Fin q → EpochView k State) {w : Fin q} (hw : w ∉ S) :
    lookupInTable w.val ((S.toList.map Fin.val).map encNat)
      ((S.toList.map f).map encEpochView) = none := by
  cases hJ : lookupInTable w.val ((S.toList.map Fin.val).map encNat)
      ((S.toList.map f).map encEpochView) with
  | none => rfl
  | some _ =>
    exfalso
    unfold lookupInTable at hJ
    rw [Option.map_eq_some_iff] at hJ
    obtain ⟨p, hp, -⟩ := hJ
    obtain ⟨hplt, hval, -⟩ := findPosByVal_eq_some_iff.mp hp
    simp only [List.length_map, List.getElem_map] at hplt hval
    rw [show ofBits (encNat (S.toList[p]).val) = (S.toList[p]).val from
      Decoder.nat.decode_enc _] at hval
    exact hw (Finset.mem_toList.mp (Fin.ext hval ▸ List.getElem_mem hplt))

private lemma ppst_complete_honest_and_len {k b q Cv : ℕ} {State : Type} [Finite State]
    (x : List Bool) (σ : Schedule k q) (J ASet : Finset (Fin q))
    (trueView : Fin q → EpochView k State)
    (hview_len : ∀ i : Fin q, (encEpochView (trueView i)).length ≤ Cv * (b + 1))
    (w₂ w₄ : List Bool) :
    let σList := List.ofFn σ
    let JIdxList := J.toList.map Fin.val
    let JViewList := J.toList.map trueView
    let AIdxList := ASet.toList.map Fin.val
    let AViewList := ASet.toList.map trueView
    let u₁ := encProd encNat (encProd encBits (encProd encBits encBits))
      (b, encList (encFinite (MoveVec k)) σList, encList encNat JIdxList,
        encList encEpochView JViewList)
    let u₃ := encProd encBits encBits (encList encNat AIdxList, encList encEpochView AViewList)
    let U := unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)
    U = ⟨x, b, σList.map (encFinite (MoveVec k)), JIdxList.map encNat,
        JViewList.map encEpochView, AIdxList.map encNat, AViewList.map encEpochView,
        ofBits w₂, ofBits w₄⟩ ∧
    U.Honest k Cv ∧
    (encPPSTUnpacked U).length ≤
      32 * (x.length + u₁.length + u₃.length + w₂.length + w₄.length + 1) := by
  intro σList JIdxList JViewList AIdxList AViewList u₁ u₃ U
  have hunpack : U = ⟨x, b, σList.map (encFinite (MoveVec k)), JIdxList.map encNat,
      JViewList.map encEpochView, AIdxList.map encNat, AViewList.map encEpochView,
      ofBits w₂, ofBits w₄⟩ := by
    simp only [U, unpackPPST, u₁, u₃, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, frames_encList,
      show ofBits (encNat b) = b from Decoder.nat.decode_enc b]
  have hσ_len : (σList.map (encFinite (MoveVec k))).length = q := by simp [σList]
  have hidx_max (S : Finset (Fin q)) :
      listMax List.length ((S.toList.map Fin.val).map encNat) ≤ q.size := by
    refine listMax_le fun w hw => ?_
    simp only [List.mem_map] at hw
    rcases hw with ⟨_, ⟨i, -, rfl⟩, rfl⟩
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size i.isLt.le
  have hview_all (S : Finset (Fin q)) :
      ∀ w ∈ (S.toList.map trueView).map encEpochView, w.length ≤ Cv * (b + 1) := by
    intro w hw
    simp only [List.mem_map] at hw
    rcases hw with ⟨_, ⟨i, -, rfl⟩, rfl⟩
    exact hview_len i
  have hidx_lt (S : Finset (Fin q)) :
      ∀ w ∈ (S.toList.map Fin.val).map encNat, ofBits w < q := by
    intro w hw
    simp only [List.mem_map] at hw
    rcases hw with ⟨_, ⟨i, -, rfl⟩, rfl⟩
    rw [show ofBits (encNat i.val) = i.val from Decoder.nat.decode_enc i.val]
    exact i.isLt
  refine ⟨hunpack, ?_, ?_⟩
  · rw [hunpack]
    refine ⟨?_, ?_, hσ_len.symm ▸ hidx_max J, hσ_len.symm ▸ hidx_max ASet, ?_,
      hview_all J, hview_all ASet, hσ_len.symm ▸ hidx_lt J, hσ_len.symm ▸ hidx_lt ASet⟩
    · rw [hσ_len, List.length_map, List.length_map, Finset.length_toList]
      exact (Finset.card_le_univ J).trans_eq (Fintype.card_fin q)
    · rw [hσ_len, List.length_map, List.length_map, Finset.length_toList]
      exact (Finset.card_le_univ ASet).trans_eq (Fintype.card_fin q)
    · refine listMax_le fun w hw => ?_
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hw
      exact (length_encFinite_lt m).le
  · rw [hunpack]
    have hw₂_sz := length_encNat_ofBits_le w₂
    have hw₄_sz := length_encNat_ofBits_le w₄
    enc_len [encPPSTUnpacked_apply, u₁, u₃, ← encList_eq_encList_bits_map]

private lemma ppstVerifier_complete_eval {k b q T : ℕ} {State : Type}
    [Finite State] [DecidableEq State] (M : MultiTapeTM k Bool State) (x : List Bool)
    (hb_pos : 1 ≤ b) (hq_pos : 1 ≤ q) (hT_le_qb : T ≤ q * b)
    (hM_x : M.ComputesInTimeAndSpace x (encBool true) T T)
    (J : Finset (Fin q)) (hlast_mem : ⟨q - 1, by omega⟩ ∈ J) (w₂ w₄ : List Bool) :
    let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
    let coinsAll := List.replicate (q * b) false
    let σ : Schedule k q := P.schedule b q coinsAll (Cfg.init M.q₀ x)
    let G := scheduleMultiPushdownGraph σ
    let trueRun (i : ℕ) := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
    let trueView (i : Fin q) : EpochView k State :=
      ⟨controlData ((trueRun (i.val + 1)).blockControl b),
       fun h => windowCells b ((trueRun (i.val + 1)).windowContents b (scheduleBlock σ i.val) h)⟩
    let JList := J.toList
    let v_fin : Fin q :=
      if h : ofBits w₂ < JList.length then JList[ofBits w₂] else ⟨q - 1, by omega⟩
    let ASet : Finset (Fin q) := ancestorsAvoiding G J v_fin
    let u₁ := encProd encNat (encProd encBits (encProd encBits encBits))
      (b, encList (encFinite (MoveVec k)) (List.ofFn σ), encList encNat (JList.map Fin.val),
        encList encEpochView (JList.map trueView))
    let u₃ := encProd encBits encBits
      (encList encNat (ASet.toList.map Fin.val), encList encEpochView (ASet.toList.map trueView))
    ppstVerifier M (x, ⟨u₁, w₂, u₃, w₄⟩) = true := by
  intro P coinsAll σ G trueRun trueView JList v_fin ASet u₁ u₃
  have : NeZero b := ⟨Nat.ne_of_gt hb_pos⟩
  let σList := List.ofFn σ
  let JIdxList := JList.map Fin.val
  let JViewList := JList.map trueView
  let AList := ASet.toList
  let AIdxList := AList.map Fin.val
  let AViewList := AList.map trueView
  have hunpack : unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩) =
      ⟨x, b, σList.map (encFinite (MoveVec k)), JIdxList.map encNat,
        JViewList.map encEpochView, AIdxList.map encNat, AViewList.map encEpochView,
        ofBits w₂, ofBits w₄⟩ := by
    simp only [unpackPPST, u₁, u₃, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, frames_encList,
      show ofBits (encNat b) = b from Decoder.nat.decode_enc b]
    rfl
  have hlookup_prov (w : Fin q) (hw : w ∈ J ∨ w ∈ ASet) :
      lookupProvider w.val (JIdxList.map encNat) (JViewList.map encEpochView)
        (AIdxList.map encNat) (AViewList.map encEpochView) = some (encEpochView (trueView w)) := by
    unfold lookupProvider
    by_cases hwJ : w ∈ J
    · rw [lookupInTable_finset_mem J trueView hwJ]
    · rw [lookupInTable_finset_notMem J trueView hwJ,
        lookupInTable_finset_mem ASet trueView (hw.resolve_left hwJ)]
  rw [ppstVerifier, hunpack]
  dsimp only [ppstCore]
  have hσ_len : (σList.map (encFinite (MoveVec k))).length = q := by simp [σList]
  have hacc_last : checkAcceptRaw k State (encEpochView (trueView ⟨q - 1, by omega⟩)) = true := by
    rw [checkAcceptRaw, decide_eq_true_eq, (decoderEpochView k State).decode_enc]
    simp only [trueView, controlData, Cfg.blockControl, show q - 1 + 1 = q by omega]
    have hrun : trueRun q = M.runFrom (Cfg.init M.q₀ x) (q * b) :=
      BlockComputation.boundary_ofDeterministic (input := x) (b := b) (q := q) M le_rfl
    rw [OutputSummary.ofList_eq_accept_iff, hrun]
    exact (hM_x.runFrom_of_le hT_le_qb).2
  rw [hσ_len, ite_eq_right (Nat.ne_of_gt hb_pos), ite_eq_right (Nat.ne_of_gt hq_pos),
    lookupInTable_finset_mem J trueView hlast_mem]
  simp only [hacc_last, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hiJ : ofBits w₂ < (JIdxList.map encNat).length
  · have hiJ_lt : ofBits w₂ < JList.length := by simpa only [JIdxList, List.length_map] using hiJ
    have hv_eq : ofBits (fetchAt (JIdxList.map encNat) (ofBits w₂)) = v_fin.val := by
      rw [fetchAt_eq_getElem hiJ]
      simp only [JIdxList, List.getElem_map, v_fin, dite_eq_left hiJ_lt]
      exact Decoder.nat.decode_enc _
    have hvJ_eq : fetchAt (JViewList.map encEpochView) (ofBits w₂) =
        encEpochView (trueView v_fin) := by
      rw [fetchAt_eq_getElem (by simpa only [JViewList, JIdxList, List.length_map] using hiJ)]
      simp only [JViewList, List.getElem_map, v_fin, dite_eq_left hiJ_lt]
    simp only [hiJ, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv_eq, hvJ_eq,
      v_fin.isLt]
    rw [lookupInTable_finset_mem ASet trueView (self_mem_ancestorsAvoiding G J v_fin)]
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hiA : ofBits w₄ < (AIdxList.map encNat).length
    · have hiA_lt : ofBits w₄ < AList.length := by simpa only [AIdxList, List.length_map] using hiA
      let u_fin : Fin q := AList[ofBits w₄]
      have hu_mem : u_fin ∈ ASet := Finset.mem_toList.mp (List.getElem_mem hiA_lt)
      have hu_eq : ofBits (fetchAt (AIdxList.map encNat) (ofBits w₄)) = u_fin.val := by
        rw [fetchAt_eq_getElem hiA]
        simp only [AIdxList, List.getElem_map, u_fin]
        exact Decoder.nat.decode_enc _
      have huRaw_eq : fetchAt (AViewList.map encEpochView) (ofBits w₄) =
          encEpochView (trueView u_fin) := by
        rw [fetchAt_eq_getElem (by simpa only [AViewList, AIdxList, List.length_map] using hiA)]
        simp only [AViewList, List.getElem_map, u_fin]
      have hle_uv : u_fin.val ≤ v_fin.val := le_of_mem_ancestorsAvoiding G J hu_mem
      simp only [hiA, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hu_eq, huRaw_eq,
        hle_uv]
      obtain ⟨hJu_eq, hδu_eq, hprev_eq⟩ := scan_encSchedule_eq σ u_fin
      rw [hJu_eq, hδu_eq]
      refine checkLocalEpoch_complete M hb_pos x u_fin _ _ _ hprev_eq ?_
        (fun h d u' d' hpv => ?_) (fun h d hpv => ?_)
      · split_ifs with hu0
        · rfl
        · exact hlookup_prov ⟨u_fin.val - 1, by omega⟩
            (mem_or_mem_ancestorsAvoiding_of_adj G J hu_mem
              (scheduleMultiPushdownGraph_adj_of_succ σ (by dsimp only; omega)))
      · rw [hprev_eq h d, hpv, Option.map_some]
        exact hlookup_prov u' (mem_or_mem_ancestorsAvoiding_of_adj G J hu_mem
          (scheduleMultiPushdownGraph_adj_of_prevSlot σ hpv))
      · rw [hprev_eq h d, hpv, Option.map_none]
    · simp only [hiA, decide_false, Bool.not_false, ↓reduceIte]
  · simp only [hiJ, decide_false, Bool.not_false, ↓reduceIte]

/-- Completeness of `ppstVerifier M` for an accepting input `x ∈ A`, parameterized over abstract
constants so arithmetic tactics stay lightweight and fast. -/
private theorem ppstVerifier_complete {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    {t : ℕ → ℕ} (M : MultiTapeTM k Bool State)
    {Tcore : PPSTUnpacked → ℕ}
    {Cv Cmv Ccore dScan dLoc C_loc_fac C_small cM' C_wit K : ℕ}
    (hCv : Cv = 4 * Nat.card (Option State) + 40 * (k + 1) + 20)
    (hCmv : Cmv = Nat.card (MoveVec k) + 8)
    (hdLoc : 1 ≤ dLoc)
    (hcM' : 1 ≤ cM')
    (hC_wit : C_wit = 4096 * (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64))
    (hK : K = (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
      (3 * cM' + 4) + 256)
    (hCore_honest' : ∀ U : PPSTUnpacked, U.Honest k Cv →
      Tcore U ≤ Ccore * ((encPPSTUnpacked U).length +
        (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
        (U.b + U.σFrames.length.size + 1) ^ dLoc))
    (x : List Bool)
    (hM_x : M.ComputesInTimeAndSpace x (encBool true) (cM' * (t x.length + 1))
      (cM' * (t x.length + 1)))
    (b q : ℕ) (hb_pos : 1 ≤ b) (hq_pos : 1 ≤ q)
    (hT_le_qb : cM' * (t x.length + 1) ≤ q * b)
    (hq_b : q ≤ 2 * (cM' * (t x.length + 1) / (Nat.logStar (cM' * (t x.length + 1)) + 1)) + C_small)
    (hscan_b : (q + 1) * (q.size + 1) ^ dScan ≤
      8 * (cM' * (t x.length + 1) / (Nat.logStar (cM' * (t x.length + 1)) + 1)) + C_small)
    (hloc_b : (b + q.size + 1) ^ dLoc ≤
      C_loc_fac * (cM' * (t x.length + 1) / (Nat.logStar (cM' * (t x.length + 1)) + 1) + 1) +
        C_small)
    (J : Finset (Fin q)) (hlast_mem : ⟨q - 1, by omega⟩ ∈ J)
    (hJ_b : #J * (b + q.size + 1) ≤
      256 * (k + 2) * C_loc_fac *
        (cM' * (t x.length + 1) / (Nat.logStar (cM' * (t x.length + 1)) + 1) + 1) + C_small)
    (hanc_b : ∀ v : Fin q,
      #(ancestorsAvoiding (scheduleMultiPushdownGraph
        ((MultiTapePTM.ofDeterministic M).schedule b q (List.replicate (q * b) false)
          (Cfg.init M.q₀ x))) J v) * (b + q.size + 1) ≤
        512 * (k + 2) * C_loc_fac *
          (cM' * (t x.length + 1) / (Nat.logStar (cM' * (t x.length + 1)) + 1) + 1) + C_small) :
    ∃ u₁ : List Bool,
      u₁.length ≤ K * ((encBits x).length + t (encBits x).length /
          (Nat.logStar (t (encBits x).length) + 1)) + K ∧
      ∀ w₂ : List Bool, ∃ u₃ : List Bool,
        u₃.length ≤ K * ((encBits x).length + t (encBits x).length /
            (Nat.logStar (t (encBits x).length) + 1)) + K ∧
        (∀ w₄ : List Bool, ppstVerifier M (x, ⟨u₁, w₂, u₃, w₄⟩) = true) ∧
        ∀ w₄ : List Bool,
          (encProd encBits encSigmaFourWitness (x, ⟨u₁, w₂, u₃, w₄⟩)).length +
              Tcore (unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)) ≤
            K * ((encBits x).length + ((encBits x).length + t (encBits x).length /
                (Nat.logStar (t (encBits x).length) + 1)) + w₂.length + w₄.length + 1) := by
  set n := x.length
  set T := cM' * (t n + 1)
  let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
  have : NeZero b := ⟨Nat.ne_of_gt hb_pos⟩
  let coinsAll := List.replicate (q * b) false
  let σ : Schedule k q := P.schedule b q coinsAll (Cfg.init M.q₀ x)
  let G := scheduleMultiPushdownGraph σ
  let trueRun (i : ℕ) : Cfg k Bool State x := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
  let trueView (i : Fin q) : EpochView k State :=
    ⟨controlData ((trueRun (i.val + 1)).blockControl b),
     fun h => windowCells b ((trueRun (i.val + 1)).windowContents b (scheduleBlock σ i.val) h)⟩
  have hview_len (i : Fin q) : (encEpochView (trueView i)).length ≤ Cv * (b + 1) := by
    rw [hCv]
    exact length_encEpochView_le b (trueView i) (fun _ => (ZMod.val_lt _).le)
      (fun h => by simp [trueView, windowCells])
  let σList := List.ofFn σ
  let JList := J.toList
  let JIdxList := JList.map Fin.val
  let JViewList := JList.map trueView
  let u₁ := encProd encNat (encProd encBits (encProd encBits encBits))
    (b, encList (encFinite (MoveVec k)) σList, encList encNat JIdxList,
      encList encEpochView JViewList)
  have hT_div_le : T / (Nat.logStar T + 1) ≤ cM' * (t n / (Nat.logStar (t n) + 1)) + 2 * cM' := by
    have htn_le : t n ≤ T := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hcM')
    have h1 := Nat.div_le_div_left (a := T)
      (Nat.add_le_add_right (Nat.logStar_mono htn_le) 1) (Nat.succ_pos _)
    have hdm := Nat.div_add_mod (t n) (Nat.logStar (t n) + 1)
    have hml := Nat.mod_lt (t n) (Nat.add_pos_right (Nat.logStar (t n)) Nat.one_pos)
    have h2 : T ≤ (cM' * (t n / (Nat.logStar (t n) + 1)) + 2 * cM') * (Nat.logStar (t n) + 1) := by
      dsimp only [T]
      have ht_le : t n + 1 ≤ (t n / (Nat.logStar (t n) + 1) + 2) * (Nat.logStar (t n) + 1) := by
        rw [Nat.add_mul, Nat.mul_comm (t n / _)]
        omega
      exact (Nat.mul_le_mul_left cM' ht_le).trans_eq (by ring)
    exact h1.trans (Nat.div_le_of_le_mul (by rw [mul_comm]; exact h2))
  have hidx_enc_len (S : Finset (Fin q)) :
      (encList encNat (S.toList.map Fin.val)).length ≤ #S * (2 * q.size + 1) := by
    have h := length_encList_le encNat (S.toList.map Fin.val) (b := q.size) fun m hm => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size i.isLt.le
    simpa only [List.length_map, Finset.length_toList] using h
  have hview_enc_len (S : Finset (Fin q)) :
      (encList encEpochView (S.toList.map trueView)).length ≤ #S * (2 * (Cv * (b + 1)) + 1) := by
    have h := length_encList_le encEpochView (S.toList.map trueView) (b := Cv * (b + 1))
      fun v hv => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      exact hview_len i
    simpa only [List.length_map, Finset.length_toList] using h
  have hσ_enc_len : (encList (encFinite (MoveVec k)) σList).length ≤ q * (2 * Cmv + 1) := by
    have h := length_encList_le (encFinite (MoveVec k)) σList (b := Cmv) fun m _ =>
      (length_encFinite_lt m).le.trans (by omega)
    simpa only [σList, List.length_ofFn] using h
  obtain ⟨hu₁_len_core, hu₁_len_n⟩ := ppst_u1_len_bound (u1Len := u₁.length) hdLoc hC_wit hK
    hT_div_le hq_b hloc_b hJ_b (length_encNat_le_self b) hσ_enc_len (hidx_enc_len J)
    (hview_enc_len J) (by simp only [u₁, JIdxList, JViewList, JList, length_encProd, encBits_apply])
  refine ⟨u₁, by simpa only [encBits_apply] using hu₁_len_n, fun w₂ => ?_⟩
  let v_fin : Fin q := if h : ofBits w₂ < JList.length then JList[ofBits w₂] else ⟨q - 1, by omega⟩
  let ASet : Finset (Fin q) := ancestorsAvoiding G J v_fin
  let u₃ := encProd encBits encBits
    (encList encNat (ASet.toList.map Fin.val), encList encEpochView (ASet.toList.map trueView))
  obtain ⟨hu₃_len_core, hu₃_len_n⟩ := ppst_u3_len_bound (u3Len := u₃.length) hC_wit hK hT_div_le
    (hanc_b v_fin) (hidx_enc_len ASet) (hview_enc_len ASet)
    (by simp only [u₃, length_encProd, encBits_apply])
  refine ⟨u₃, by simpa only [encBits_apply] using hu₃_len_n,
    fun w₄ => ppstVerifier_complete_eval M x hb_pos hq_pos hT_le_qb hM_x J hlast_mem w₂ w₄,
    fun w₄ => ?_⟩
  obtain ⟨hunpack, hHonest, hlen_U⟩ :=
    ppst_complete_honest_and_len x σ J ASet trueView hview_len w₂ w₄
  have hcore := hCore_honest' (unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)) hHonest
  rw [show (unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)).σFrames.length = q by rw [hunpack]; simp,
    show (unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)).b = b by rw [hunpack]] at hcore
  have hlen_in : (encProd encBits encSigmaFourWitness (x, ⟨u₁, w₂, u₃, w₄⟩)).length ≤
      4 * (n + u₁.length + u₃.length + w₂.length + w₄.length + 1) := by
    enc_len [length_encSigmaFourWitness]
  simpa only [encBits_apply] using ppst_runtime_bound hK hT_div_le hu₁_len_core hu₃_len_core
    hscan_b hloc_b hlen_U hlen_in hcore

/-- **PPST (1983) `Σ₄TIME` speedup:** every language decided by a deterministic multitape Turing
machine in time `t(n)` belongs to `SigmaKTIME 4` in time
`O(n + t(n) / (Nat.logStar (t n) + 1))`
[Paul, Pippenger, Szemerédi, and Trotter, FOCS 1983][PaulPippengerSzemerediTrotter1983].

Compared with the paper's `DTIME(t(n) log* t(n)) ⊆ Σ₄TIME(t(n))` (equivalently
`DTIME(t(n)) ⊆ Σ₄TIME(t(n) / log* t(n))`) for time-constructible `t(n) ≥ n`, this statement
requires no time-constructibility hypothesis on `t` (the existential witness supplies the block
parameters `b` and `q` directly and the verifier is clocked linearly on the encoded input via
`mem_SigmaKTIME_of_honest_time_le`), and includes the explicit `n +` term so the bound holds without
assuming `t(n) ≥ n` (absorbing linear input-reading time). -/
theorem DTIME_subset_SigmaFourTIME_div_logStar {t : ℕ → ℕ} :
    DTIME encBits t ⊆ SigmaKTIME 4 encBits (fun n => n + t n / (Nat.logStar (t n) + 1)) := by
  intro A hA
  obtain ⟨cM, ⟨k, State, hfin, M, hM⟩, -⟩ := computableInO_indicator_of_mem_DTIME hA
  let _ : Finite State := hfin
  let _ : DecidableEq State := Classical.decEq State
  let Cv : ℕ := 4 * Nat.card (Option State) + 40 * (k + 1) + 20
  obtain ⟨Tcore, Score, hCore, Ccore, dScan, dLoc0, hCore_honest⟩ := ppstCore_inO M Cv
  let dLoc := max dLoc0 1
  have hCore_honest' : ∀ U : PPSTUnpacked, U.Honest k Cv →
      Tcore U ≤ Ccore * ((encPPSTUnpacked U).length +
        (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
        (U.b + U.σFrames.length.size + 1) ^ dLoc) := fun U hU =>
    (hCore_honest U hU).trans (Nat.mul_le_mul_left Ccore (Nat.add_le_add_left
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dLoc0 1)) _))
  have hVer : ComputableInOWithOutput (ppstVerifier M) (encProd encBits encSigmaFourWitness) encBool
      (fun q => (encProd encBits encSigmaFourWitness q).length + Tcore (unpackPPST q))
      (fun q => (encProd encBits encSigmaFourWitness q).length + Score (unpackPPST q)) :=
    hCore.comp unpackPPST_inO
  obtain ⟨C_loc_fac, C_small, -, hchoose_all⟩ :=
    choose_ppst_params M dScan dLoc (le_max_right dLoc0 1)
  let cM' : ℕ := max cM 1
  let Cmv := Nat.card (MoveVec k) + 8
  let C_wit : ℕ := 4096 * (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)
  let K : ℕ := (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
    (3 * cM' + 4) + 256
  refine mem_SigmaFourTIME_of_honest_time_le (K := K) hVer (fun x hxA => ?_)
    (fun x L u₁ _ hu₁ hall => ppstVerifier_sound M hM x L u₁ hu₁ hall)
  have hT_ge : cM * (t x.length + 1) ≤ cM' * (t x.length + 1) :=
    Nat.mul_le_mul_right _ (le_max_left cM 1)
  have hT_pos : 1 ≤ cM' * (t x.length + 1) :=
    Nat.mul_pos (le_max_right cM 1) (Nat.succ_pos _)
  have hM_x : M.ComputesInTimeAndSpace x (encBool true) (cM' * (t x.length + 1))
      (cM' * (t x.length + 1)) := by
    have hind : indicator A x = true := by simp [indicator, hxA]
    have h := hM x
    rw [hind] at h
    exact ⟨h.1, h.2.1.mono hT_ge, h.2.2.mono hT_ge⟩
  obtain ⟨b, q, hb_pos, hq_pos, hT_le_qb, hq_b, hscan_b, hloc_b, J, hlast_mem, hJ_b, hanc_b⟩ :=
    hchoose_all x (cM' * (t x.length + 1)) hT_pos
  exact ppstVerifier_complete M rfl rfl (le_max_right dLoc0 1) (le_max_right cM 1) rfl rfl
    hCore_honest' x hM_x b q hb_pos hq_pos hT_le_qb hq_b hscan_b hloc_b J hlast_mem hJ_b hanc_b

/-- **PPST (1983) linear-log-star corollary:** `DTIME(n · (Nat.logStar n + 1)) ⊆ Σ₄TIME(n)`. -/
theorem DTIME_mul_logStar_subset_SigmaFourTIME_id :
    DTIME encBits (fun n => n * (Nat.logStar n + 1)) ⊆ SigmaKTIME 4 encBits id := by
  refine (DTIME_subset_SigmaFourTIME_div_logStar).trans ?_
  refine SigmaKTIME_mono_of_le_mul_add (C := 2) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.logStar_of_le_one]
  · have hle : n ≤ n * (Nat.logStar n + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos _)
    have hls : Nat.logStar n + 1 ≤ Nat.logStar (n * (Nat.logStar n + 1)) + 1 :=
      Nat.add_le_add_right (Nat.logStar_mono hle) 1
    have hdiv : n * (Nat.logStar n + 1) / (Nat.logStar (n * (Nat.logStar n + 1)) + 1) ≤ n := by
      have h1 := Nat.div_le_div_left (a := n * (Nat.logStar n + 1)) hls (Nat.succ_pos _)
      rw [Nat.mul_div_cancel _ (Nat.succ_pos _)] at h1
      exact h1
    simp only [id_eq]
    omega

end Cslib.Complexity.PPST


