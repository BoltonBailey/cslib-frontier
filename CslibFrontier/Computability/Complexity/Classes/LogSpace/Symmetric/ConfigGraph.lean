/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Symmetric
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Tactic.LogSpace
import Mathlib.Tactic.IntervalCases

/-!
# Configuration-graph encoding for symmetric logspace Turing machines

Base-4 fixed-window encoding of `Turing.PeekingMultiTapeNTM` / `Turing.MultiTapeSTM`
configurations within a space bound `c * (Nat.log2 n + 1)`, together with logspace-computable edge
predicates and equivalence between configuration-graph reachability and machine acceptance,
credited to [LewisPapadimitriou1982].

## Main definitions

* `Cslib.Complexity.SymCfgGraph.sBound`, `Cslib.Complexity.SymCfgGraph.vBound`: space window and
  configuration-code vertex count.
* `Cslib.Complexity.SymCfgGraph.encodeCfg`: base-4 configuration encoder.
* `Cslib.Complexity.SymCfgGraph.cfgEdgeBool`: logspace-decidable directed configuration-graph edge
  predicate with a sink acceptance vertex `vBound`.

## Main results

* `Cslib.Complexity.SymCfgGraph.encodeCfg_lt`: bounded configurations encode strictly below
  `vBound`.
* `Cslib.Complexity.SymCfgGraph.computableInLogSpace_vBound`,
  `Cslib.Complexity.SymCfgGraph.computableInLogSpace_startCfg`,
  `Cslib.Complexity.SymCfgGraph.computableInLogSpace_cfgEdgeBool`: logspace computability of the
  vertex bound, start vertex, and edge predicate.
* `Cslib.Complexity.SymCfgGraph.cfgGraph_eqvGen_of_accepts`,
  `Cslib.Complexity.SymCfgGraph.cfgGraph_accepts_of_eqvGen`: equivalence between machine acceptance
  and undirected reachability to the sink vertex in the configuration graph.

## References

* [H. R. Lewis, C. H. Papadimitriou, *Symmetric space-bounded computation*, Theoretical Computer
  Science 19(2):161–187, 1982][LewisPapadimitriou1982]
-/

public section

namespace Cslib.Complexity.SymCfgGraph

open Relation Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInLogSpace

/-! ### Base-4 work-tape encoding and logspace predicates -/

section Base4Tape

private def encodeSym : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

private def decodeSym : ℕ → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

private theorem decodeSym_encodeSym (x : Option Bool) : decodeSym (encodeSym x) = x := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

private def cellCode (t j : ℕ) : ℕ :=
  (if t.testBit (2 * j) then 1 else 0) + (if t.testBit (2 * j + 1) then 2 else 0)

private def validTape (W t : ℕ) : Bool :=
  decide (t.size ≤ 2 * W) &&
    (List.range W).all fun j => !(t.testBit (2 * j) && t.testBit (2 * j + 1))

private def encodeTape (S : ℕ) (tape : ℤ → Option Bool) : ℕ :=
  Nat.ofDigits 4 (List.ofFn fun j : Fin (2 * S + 1) =>
    encodeSym (tape ((j.val : ℤ) - (S : ℤ))))

private def decodeTape (S t : ℕ) (z : ℤ) : Option Bool :=
  if -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ) then decodeSym (cellCode t (z + (S : ℤ)).toNat) else none

private theorem cellCode_eq_div_mod (t j : ℕ) : cellCode t j = t / 4 ^ j % 4 := by
  have h0 : t.testBit (2 * j) = decide (t / 4 ^ j % 4 % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
    exact congrArg (fun x => decide (x = 1)) (by omega)
  have h1 : t.testBit (2 * j + 1) = decide (t / 4 ^ j % 4 / 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl,
      ← Nat.div_div_eq_div_mul]
    exact congrArg (fun x => decide (x = 1)) (by omega)
  simp only [cellCode, h0, h1]
  have hlt : t / 4 ^ j % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases (t / 4 ^ j % 4) <;> decide

private theorem encodeSym_lt_three (x : Option Bool) : encodeSym x < 3 := by
  cases x with
  | none => decide
  | some b => cases b <;> decide

private theorem encodeTape_lt (S : ℕ) (tape : ℤ → Option Bool) :
    encodeTape S tape < 4 ^ (2 * S + 1) :=
  Nat.ofDigits_ofFn_lt _ fun _ => (encodeSym_lt_three _).trans (by omega)

private theorem cellCode_encodeTape (S : ℕ) (tape : ℤ → Option Bool) {j : ℕ} (hj : j < 2 * S + 1) :
    cellCode (encodeTape S tape) j = encodeSym (tape ((j : ℤ) - (S : ℤ))) := by
  rw [cellCode_eq_div_mod]
  exact Nat.ofDigits_ofFn_div_mod _ (fun _ => (encodeSym_lt_three _).trans (by omega)) ⟨j, hj⟩

private theorem validTape_encodeTape (S : ℕ) (tape : ℤ → Option Bool) :
    validTape (2 * S + 1) (encodeTape S tape) = true := by
  have hlt : encodeTape S tape < 2 ^ (2 * (2 * S + 1)) := by
    calc encodeTape S tape < 4 ^ (2 * S + 1) := encodeTape_lt S tape
      _ = 2 ^ (2 * (2 * S + 1)) := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
  simp only [validTape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_false_iff]
  refine ⟨Nat.size_le.mpr hlt, fun j hj => ?_⟩
  have hcc := cellCode_encodeTape S tape hj
  have h3 := encodeSym_lt_three (tape ((j : ℤ) - (S : ℤ)))
  unfold cellCode at hcc
  cases h1 : (encodeTape S tape).testBit (2 * j) <;>
    cases h2 : (encodeTape S tape).testBit (2 * j + 1) <;>
    simp_all

private theorem decodeTape_encodeTape (S : ℕ) (tape : ℤ → Option Bool)
    (hsupp : ∀ z : ℤ, S < z.natAbs → tape z = none) :
    decodeTape S (encodeTape S tape) = tape := by
  funext z
  unfold decodeTape
  split_ifs with hz
  · have hlt : (z + (S : ℤ)).toNat < 2 * S + 1 := by omega
    rw [cellCode_encodeTape S tape hlt, show ((z + (S : ℤ)).toNat : ℤ) - (S : ℤ) = z by omega,
      decodeSym_encodeSym]
  · exact (hsupp z (by omega)).symm

private theorem cellCode_lt_three_of_validTape {W t j : ℕ} (hv : validTape W t = true)
    (hj : j < W) : cellCode t j < 3 := by
  simp only [validTape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_false_iff] at hv
  have hnot := hv.2 j hj
  unfold cellCode
  cases h1 : t.testBit (2 * j) <;> cases h2 : t.testBit (2 * j + 1) <;> simp_all

private theorem encodeSym_decodeSym_of_lt_three {v : ℕ} (hv : v < 3) :
    encodeSym (decodeSym v) = v := by
  interval_cases v <;> rfl

private theorem decodeSym_inj_of_lt_three {u v : ℕ} (hu : u < 3) (hv : v < 3)
    (h : decodeSym u = decodeSym v) : u = v := by
  rw [← encodeSym_decodeSym_of_lt_three hu, ← encodeSym_decodeSym_of_lt_three hv, h]

private def twoCellWorkCheck (W : ℕ) (a b c d : Option Bool) (h₁ t₁ h₂ t₂ : ℕ) : Bool :=
  decide (cellCode t₁ h₁ = encodeSym a) && decide (cellCode t₁ h₂ = encodeSym b) &&
    decide (cellCode t₂ h₁ = encodeSym c) && decide (cellCode t₂ h₂ = encodeSym d) &&
    (List.range W).all fun j =>
      decide (j = h₁) || decide (j = h₂) || decide (cellCode t₂ j = cellCode t₁ j)

private def workMoveCheck (W : ℕ) (m : WorkMove Bool) (h₁ t₁ h₂ t₂ : ℕ) : Bool :=
  m.casesOn
    (fun a b => decide (h₂ = h₁) && twoCellWorkCheck W a a b b h₁ t₁ h₁ t₂)
    (fun a b c d => decide (h₂ = h₁ + 1) && twoCellWorkCheck W a b c d h₁ t₁ h₂ t₂)
    (fun a b c d => decide (h₁ = h₂ + 1) && twoCellWorkCheck W a b c d h₁ t₁ h₂ t₂)

private theorem decodeTape_cell {S t j : ℕ} (hj : j < 2 * S + 1) :
    decodeTape S t ((j : ℤ) - S) = decodeSym (cellCode t j) := by
  unfold decodeTape
  rw [ite_eq_left (by omega), show ((j : ℤ) - S + S).toNat = j by omega]

private theorem cellCode_eq_encodeSym_iff {S t j : ℕ} (hv : validTape (2 * S + 1) t = true)
    (hj : j < 2 * S + 1) (x : Option Bool) :
    cellCode t j = encodeSym x ↔ decodeTape S t ((j : ℤ) - S) = x := by
  rw [decodeTape_cell hj]
  exact ⟨fun h => by rw [h, decodeSym_encodeSym],
    fun h => decodeSym_inj_of_lt_three (cellCode_lt_three_of_validTape hv hj)
      (encodeSym_lt_three x) (h.trans (decodeSym_encodeSym x).symm)⟩

private theorem decodeTape_frame_iff {S h₁ t₁ h₂ t₂ : ℕ}
    (hv₁ : validTape (2 * S + 1) t₁ = true) (hv₂ : validTape (2 * S + 1) t₂ = true) :
    (∀ j < 2 * S + 1, j ≠ h₁ → j ≠ h₂ → cellCode t₂ j = cellCode t₁ j) ↔
      ∀ z : ℤ, z ≠ (h₁ : ℤ) - S → z ≠ (h₂ : ℤ) - S → decodeTape S t₂ z = decodeTape S t₁ z := by
  constructor
  · intro hall z hz1 hz2
    unfold decodeTape
    split_ifs with hz
    · have hj : (z + S).toNat < 2 * S + 1 := by omega
      rw [hall (z + S).toNat hj (by omega) (by omega)]
    · rfl
  · intro hall j hj hj1 hj2
    have heq := hall ((j : ℤ) - S) (by omega) (by omega)
    rw [decodeTape_cell hj, decodeTape_cell hj] at heq
    exact decodeSym_inj_of_lt_three (cellCode_lt_three_of_validTape hv₂ hj)
      (cellCode_lt_three_of_validTape hv₁ hj) heq

private theorem twoCellWorkCheck_iff {S h₁ t₁ h₂ t₂ : ℕ} (a b c d : Option Bool)
    (hh₁ : h₁ < 2 * S + 1) (hh₂ : h₂ < 2 * S + 1)
    (hv₁ : validTape (2 * S + 1) t₁ = true) (hv₂ : validTape (2 * S + 1) t₂ = true) :
    twoCellWorkCheck (2 * S + 1) a b c d h₁ t₁ h₂ t₂ = true ↔
      decodeTape S t₁ ((h₁ : ℤ) - S) = a ∧ decodeTape S t₁ ((h₂ : ℤ) - S) = b ∧
        decodeTape S t₂ ((h₁ : ℤ) - S) = c ∧ decodeTape S t₂ ((h₂ : ℤ) - S) = d ∧
        ∀ z : ℤ, z ≠ (h₁ : ℤ) - S → z ≠ (h₂ : ℤ) - S → decodeTape S t₂ z = decodeTape S t₁ z := by
  have hfr := decodeTape_frame_iff (S := S) (h₁ := h₁) (h₂ := h₂) hv₁ hv₂
  simp only [twoCellWorkCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, cellCode_eq_encodeSym_iff hv₁ hh₁,
    cellCode_eq_encodeSym_iff hv₁ hh₂, cellCode_eq_encodeSym_iff hv₂ hh₁,
    cellCode_eq_encodeSym_iff hv₂ hh₂]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hall⟩
    exact ⟨h1, h2, h3, h4,
      hfr.mp fun j hj hj1 hj2 => (hall j hj).resolve_left (by simp [hj1, hj2])⟩
  · rintro ⟨h1, h2, h3, h4, hall⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun j hj => ?_⟩
    by_cases hj1 : j = h₁
    · exact Or.inl (Or.inl hj1)
    · by_cases hj2 : j = h₂
      · exact Or.inl (Or.inr hj2)
      · exact Or.inr (hfr.mpr hall j hj hj1 hj2)

private theorem workMoveCheck_iff {S h₁ t₁ h₂ t₂ : ℕ} (m : WorkMove Bool)
    (hh₁ : h₁ < 2 * S + 1) (hh₂ : h₂ < 2 * S + 1)
    (hv₁ : validTape (2 * S + 1) t₁ = true) (hv₂ : validTape (2 * S + 1) t₂ = true) :
    workMoveCheck (2 * S + 1) m h₁ t₁ h₂ t₂ = true ↔
      m.Applies (decodeTape S t₁) ((h₁ : ℤ) - S) (decodeTape S t₂) ((h₂ : ℤ) - S) := by
  cases m with
  | stay a b =>
    simp only [workMoveCheck, WorkMove.Applies, Bool.and_eq_true, decide_eq_true_eq,
      twoCellWorkCheck_iff _ _ _ _ hh₁ hh₁ hv₁ hv₂]
    exact ⟨fun ⟨hh, h1, _, h2, _, hf⟩ => ⟨by omega, h1, h2, fun z hz => hf z hz hz⟩,
      fun ⟨hh, h1, h2, hf⟩ => ⟨by omega, h1, h1, h2, h2, fun z hz _ => hf z hz⟩⟩
  | right a b c d | left a b c d =>
    simp only [workMoveCheck, WorkMove.Applies, Bool.and_eq_true, decide_eq_true_eq,
      twoCellWorkCheck_iff _ _ _ _ hh₁ hh₂ hv₁ hv₂]
    exact and_congr_left fun _ => by omega

private def inputSymAtNat (w : List Bool) (p : ℕ) : InputSym Bool :=
  if p = 0 then .leftEnd
  else match w[p - 1]? with
    | some b => .sym b
    | none => .rightEnd

private theorem inputSymAtNat_eq (w : List Bool) (p : Fin (w.length + 2)) :
    inputSymAtNat w p.val = inputSymAt w p := by
  unfold inputSymAtNat inputSymAt
  split_ifs with h0 hle
  · rfl
  · rw [List.getElem?_eq_getElem (by omega)]
  · rw [List.getElem?_eq_none (by omega)]

private def inputMoveCheck (w : List Bool) (m : InputMove Bool) (p₁ p₂ : ℕ) : Bool :=
  m.casesOn
    (fun a => decide (p₂ = p₁) && decide (inputSymAtNat w p₁ = a))
    (fun a b =>
      decide (p₂ = p₁ + 1) && decide (inputSymAtNat w p₁ = a) && decide (inputSymAtNat w p₂ = b))
    (fun a b =>
      decide (p₁ = p₂ + 1) && decide (inputSymAtNat w p₁ = a) && decide (inputSymAtNat w p₂ = b))

private theorem inputMoveCheck_iff (w : List Bool) (m : InputMove Bool)
    (p₁ p₂ : Fin (w.length + 2)) :
    inputMoveCheck w m p₁.val p₂.val = true ↔ m.Applies w p₁ p₂ := by
  cases m <;>
    simp only [inputMoveCheck, InputMove.Applies, Bool.and_eq_true, decide_eq_true_eq,
      inputSymAtNat_eq, Fin.ext_iff, and_assoc]

/-! ### Logspace computability of base-4 tape and move predicates -/

private theorem computableInLogSpace_cellCode_eq {γ : Type} {enc : γ ↪ List Bool}
    {t j : γ → ℕ} (v : ℕ)
    (ht : ComputableInLogSpace t enc encUnary) (hj : ComputableInLogSpace j enc encUnary) :
    ComputableInLogSpace (fun x => decide (cellCode (t x) (j x) = v)) enc encBool := by
  have hb0 : ComputableInLogSpace (fun x => (t x).testBit (2 * j x)) enc encBool := by logspace
  have hb1 : ComputableInLogSpace (fun x => (t x).testBit (2 * j x + 1)) enc encBool := by logspace
  exact ((of_finite (encIn := encProd encBool encBool) fun p : Bool × Bool =>
    decide ((if p.1 then 1 else 0) + (if p.2 then 2 else 0) = v)).comp
    (pair hb0 hb1)).congr_fun fun _ => rfl

private theorem computableInLogSpace_cellCode_eq_cellCode {γ : Type} {enc : γ ↪ List Bool}
    {t₁ t₂ j : γ → ℕ}
    (ht₁ : ComputableInLogSpace t₁ enc encUnary) (ht₂ : ComputableInLogSpace t₂ enc encUnary)
    (hj : ComputableInLogSpace j enc encUnary) :
    ComputableInLogSpace (fun x => decide (cellCode (t₂ x) (j x) = cellCode (t₁ x) (j x)))
      enc encBool := by
  have hb0 : ComputableInLogSpace (fun x => (t₁ x).testBit (2 * j x)) enc encBool := by logspace
  have hb1 : ComputableInLogSpace (fun x => (t₁ x).testBit (2 * j x + 1)) enc encBool := by logspace
  have hc0 : ComputableInLogSpace (fun x => (t₂ x).testBit (2 * j x)) enc encBool := by logspace
  have hc1 : ComputableInLogSpace (fun x => (t₂ x).testBit (2 * j x + 1)) enc encBool := by logspace
  exact ((of_finite (encIn := encProd (encProd encBool encBool) (encProd encBool encBool))
    fun p : (Bool × Bool) × (Bool × Bool) =>
      decide ((if p.2.1 then 1 else 0) + (if p.2.2 then 2 else 0) =
        (if p.1.1 then 1 else 0) + (if p.1.2 then 2 else 0))).comp
    (pair (pair hb0 hb1) (pair hc0 hc1))).congr_fun fun _ => rfl

private theorem computableInLogSpace_validTape {γ : Type} {enc : γ ↪ List Bool}
    {W t : γ → ℕ}
    (hW : ComputableInLogSpace W enc encUnary) (ht : ComputableInLogSpace t enc encUnary) :
    ComputableInLogSpace (fun x => validTape (W x) (t x)) enc encBool := by
  have hcell : ComputableInLogSpace (fun p : γ × ℕ =>
      !((t p.1).testBit (2 * p.2) && (t p.1).testBit (2 * p.2 + 1)))
      (encProd enc encUnary) encBool := by logspace
  have hall : ComputableInLogSpace (fun x => (List.range (W x)).all fun j =>
      !((t x).testBit (2 * j) && (t x).testBit (2 * j + 1))) enc encBool :=
    ((bitsAll id).comp' (hW.mapToBits_range hcell)).congr_fun fun x => by simp [List.all_map]
  logspace [validTape]

private theorem computableInLogSpace_twoCellWorkCheck {γ : Type} {enc : γ ↪ List Bool}
    {W h₁ t₁ h₂ t₂ : γ → ℕ} (a b c d : Option Bool)
    (hW : ComputableInLogSpace W enc encUnary)
    (hh₁ : ComputableInLogSpace h₁ enc encUnary) (ht₁ : ComputableInLogSpace t₁ enc encUnary)
    (hh₂ : ComputableInLogSpace h₂ enc encUnary) (ht₂ : ComputableInLogSpace t₂ enc encUnary) :
    ComputableInLogSpace (fun x => twoCellWorkCheck (W x) a b c d (h₁ x) (t₁ x) (h₂ x) (t₂ x))
      enc encBool := by
  have heqCell := computableInLogSpace_cellCode_eq_cellCode
    (ht₁.comp' (fst enc encUnary)) (ht₂.comp' (fst enc encUnary)) (snd enc encUnary)
  have hc1 := computableInLogSpace_cellCode_eq (encodeSym a) ht₁ hh₁
  have hc2 := computableInLogSpace_cellCode_eq (encodeSym b) ht₁ hh₂
  have hc3 := computableInLogSpace_cellCode_eq (encodeSym c) ht₂ hh₁
  have hc4 := computableInLogSpace_cellCode_eq (encodeSym d) ht₂ hh₂
  have hbody : ComputableInLogSpace (fun p : γ × ℕ =>
      decide (p.2 = h₁ p.1) || decide (p.2 = h₂ p.1) ||
        decide (cellCode (t₂ p.1) p.2 = cellCode (t₁ p.1) p.2))
      (encProd enc encUnary) encBool := by logspace
  have hall : ComputableInLogSpace (fun x => (List.range (W x)).all fun j =>
      decide (j = h₁ x) || decide (j = h₂ x) ||
        decide (cellCode (t₂ x) j = cellCode (t₁ x) j)) enc encBool :=
    ((bitsAll id).comp' (hW.mapToBits_range hbody)).congr_fun fun x => by simp [List.all_map]
  logspace [twoCellWorkCheck]

private theorem computableInLogSpace_workMoveCheck {γ : Type} {enc : γ ↪ List Bool}
    {W h₁ t₁ h₂ t₂ : γ → ℕ} (m : WorkMove Bool)
    (hW : ComputableInLogSpace W enc encUnary)
    (hh₁ : ComputableInLogSpace h₁ enc encUnary) (ht₁ : ComputableInLogSpace t₁ enc encUnary)
    (hh₂ : ComputableInLogSpace h₂ enc encUnary) (ht₂ : ComputableInLogSpace t₂ enc encUnary) :
    ComputableInLogSpace (fun x => workMoveCheck (W x) m (h₁ x) (t₁ x) (h₂ x) (t₂ x))
      enc encBool := by
  cases m with
  | stay a b =>
    have htc := computableInLogSpace_twoCellWorkCheck a a b b hW hh₁ ht₁ hh₁ ht₂
    logspace [workMoveCheck]
  | right a b c d =>
    have htc := computableInLogSpace_twoCellWorkCheck a b c d hW hh₁ ht₁ hh₂ ht₂
    logspace [workMoveCheck]
  | left a b c d =>
    have htc := computableInLogSpace_twoCellWorkCheck a b c d hW hh₁ ht₁ hh₂ ht₂
    logspace [workMoveCheck]

private theorem computableInLogSpace_inputSymAtNat_eq {γ : Type} {enc : γ ↪ List Bool}
    {w : γ → List Bool} {p : γ → ℕ} (s : InputSym Bool)
    (hw : ComputableInLogSpace w enc encBits)
    (hp : ComputableInLogSpace p enc encUnary) :
    ComputableInLogSpace (fun x => decide (inputSymAtNat (w x) (p x) = s)) enc encBool := by
  have hp0 : ComputableInLogSpace (fun x => decide (p x = 0)) enc encBool := by logspace
  have hsub : ComputableInLogSpace (fun x => p x - 1) enc encUnary := by logspace
  have hget : ComputableInLogSpace (fun x => (w x)[p x - 1]?) enc (encSilentOption encBool) :=
    computableInLogSpace_bitsGetElem?.comp (pair hw (unaryToBinary hsub))
  have hdec : ComputableInLogSpace (fun z : Bool × Option Bool =>
      decide ((if z.1 then InputSym.leftEnd
        else match z.2 with | some b => .sym b | none => .rightEnd) = s))
      (encProd encBool (encSilentOption encBool)) encBool := of_finite _
  refine (hdec.comp (pair hp0 hget)).congr_fun fun x => ?_
  simp only [Function.comp_apply, inputSymAtNat, decide_eq_true_eq]
  rfl

private theorem computableInLogSpace_inputMoveCheck {γ : Type} {enc : γ ↪ List Bool}
    {w : γ → List Bool} {p₁ p₂ : γ → ℕ} (m : InputMove Bool)
    (hw : ComputableInLogSpace w enc encBits)
    (hp₁ : ComputableInLogSpace p₁ enc encUnary)
    (hp₂ : ComputableInLogSpace p₂ enc encUnary) :
    ComputableInLogSpace (fun x => inputMoveCheck (w x) m (p₁ x) (p₂ x)) enc encBool := by
  cases m with
  | stay a =>
    have ha := computableInLogSpace_inputSymAtNat_eq a hw hp₁
    logspace [inputMoveCheck]
  | right a b =>
    have ha := computableInLogSpace_inputSymAtNat_eq a hw hp₁
    have hb := computableInLogSpace_inputSymAtNat_eq b hw hp₂
    logspace [inputMoveCheck]
  | left a b =>
    have ha := computableInLogSpace_inputSymAtNat_eq a hw hp₁
    have hb := computableInLogSpace_inputSymAtNat_eq b hw hp₂
    logspace [inputMoveCheck]

end Base4Tape

/-! ### Configuration codes, edge predicate, and reachability equivalence -/

section ConfigGraph

variable {k : ℕ} {State : Type} [Fintype State]

/-- Work-tape radius bound `c * (Nat.log2 n + 1)`. -/
@[expose] def sBound (c n : ℕ) : ℕ := c * (Nat.log2 n + 1)

private def wBound (c n : ℕ) : ℕ := 2 * sBound c n + 1
private def tBound (c n : ℕ) : ℕ := (2 * (n + 2)) ^ (4 * c + 2)
private def cellBound (c n : ℕ) : ℕ := wBound c n * tBound c n

/-- Total number of configuration-code vertices (excluding the sink vertex `vBound`). -/
def vBound (k qCard c n : ℕ) : ℕ := qCard * (n + 2) * cellBound c n ^ k

private theorem four_pow_wBound_le_tBound (c n : ℕ) : 4 ^ wBound c n ≤ tBound c n := by
  have hlog : 2 ^ (Nat.log2 n + 1) ≤ 2 * (n + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · decide
    · have h1 := Nat.log2_self_le hpos.ne'
      rw [pow_succ]; omega
  have hbase : 2 ^ (Nat.log2 n + 1) ≤ 2 * (n + 2) := hlog.trans (by omega)
  calc 4 ^ wBound c n = 4 ^ (2 * (c * (Nat.log2 n + 1)) + 1) := rfl
    _ = 4 * (2 ^ (Nat.log2 n + 1)) ^ (4 * c) := by
      rw [pow_succ, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul,
        show 2 * (2 * (c * (Nat.log2 n + 1))) = (Nat.log2 n + 1) * (4 * c) by ring]
      ring
    _ ≤ (2 * (n + 2)) ^ 2 * (2 * (n + 2)) ^ (4 * c) := by
      refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left hbase (4 * c))
      have : 2 ≤ 2 * (n + 2) := by omega
      nlinarith
    _ = tBound c n := by
      unfold tBound
      rw [← pow_add, show 2 + 4 * c = 4 * c + 2 by omega]

private def stateIdx (qCard u : ℕ) : ℕ := u % qCard

private def inpIdx (qCard n u : ℕ) : ℕ := (u / qCard) % (n + 2)
private def tapePack (qCard c n u : ℕ) (i : Fin k) : ℕ :=
  (u / (qCard * (n + 2) * cellBound c n ^ i.val)) % cellBound c n
private def headIdx (qCard c n u : ℕ) (i : Fin k) : ℕ :=
  tapePack qCard c n u i % wBound c n
private def tapeVal (qCard c n u : ℕ) (i : Fin k) : ℕ :=
  tapePack qCard c n u i / wBound c n

private def encodeWorkTapes (c n : ℕ) (tapes : Fin k → ℤ → Option Bool) (pos : Fin k → ℤ) : ℕ :=
  Nat.ofDigits (cellBound c n) (List.ofFn fun i : Fin k =>
    (pos i + sBound c n).toNat + wBound c n * encodeTape (sBound c n) (tapes i))

/-- Base-4 fixed-window configuration code for a `SymCfg`. -/
def encodeCfg (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ) {w : List Bool}
    (cfg : SymCfg k Bool State w) : ℕ :=
  (eQ cfg.state).val + Fintype.card State * (cfg.inputPos.val + (w.length + 2) *
    encodeWorkTapes c w.length cfg.workTapes cfg.workTapePos)

private theorem packedCell_lt_cellBound (c n : ℕ) {pos : ℤ}
    (hpos : -(sBound c n : ℤ) ≤ pos ∧ pos ≤ sBound c n) (tape : ℤ → Option Bool) :
    (pos + sBound c n).toNat + wBound c n * encodeTape (sBound c n) tape < cellBound c n := by
  have hh : (pos + sBound c n).toNat < wBound c n := by unfold wBound; omega
  have ht : encodeTape (sBound c n) tape < tBound c n :=
    (encodeTape_lt _ _).trans_le (four_pow_wBound_le_tBound c n)
  unfold cellBound
  nlinarith

/-- Every configuration whose heads stay in `[-sBound, sBound]` encodes strictly below `vBound`. -/
theorem encodeCfg_lt (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ) {w : List Bool}
    (cfg : SymCfg k Bool State w)
    (hhead : ∀ i, -(sBound c w.length : ℤ) ≤ cfg.workTapePos i ∧
      cfg.workTapePos i ≤ sBound c w.length) :
    encodeCfg eQ c cfg < vBound k (Fintype.card State) c w.length := by
  set Ssum := encodeWorkTapes c w.length cfg.workTapes cfg.workTapePos
  have hsum : Ssum < cellBound c w.length ^ k :=
    Nat.ofDigits_ofFn_lt _ fun i =>
      packedCell_lt_cellBound c w.length (hhead i) (cfg.workTapes i)
  have hq : (eQ cfg.state).val < Fintype.card State := (eQ cfg.state).isLt
  have hp : cfg.inputPos.val < w.length + 2 := cfg.inputPos.isLt
  have hmid : cfg.inputPos.val + (w.length + 2) * Ssum <
      (w.length + 2) * cellBound c w.length ^ k := by nlinarith
  unfold encodeCfg vBound
  change (eQ cfg.state).val + Fintype.card State * (cfg.inputPos.val + (w.length + 2) * Ssum) <
    Fintype.card State * (w.length + 2) * cellBound c w.length ^ k
  calc (eQ cfg.state).val + Fintype.card State * (cfg.inputPos.val + (w.length + 2) * Ssum)
      < Fintype.card State * ((cfg.inputPos.val + (w.length + 2) * Ssum) + 1) := by nlinarith
    _ ≤ Fintype.card State * ((w.length + 2) * cellBound c w.length ^ k) :=
        Nat.mul_le_mul_left _ hmid
    _ = Fintype.card State * (w.length + 2) * cellBound c w.length ^ k := by ring

private theorem decode_encodeCfg (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ) {w : List Bool}
    (cfg : SymCfg k Bool State w)
    (hhead : ∀ i, -(sBound c w.length : ℤ) ≤ cfg.workTapePos i ∧
      cfg.workTapePos i ≤ sBound c w.length) :
    stateIdx (Fintype.card State) (encodeCfg eQ c cfg) = (eQ cfg.state).val ∧
    inpIdx (Fintype.card State) w.length (encodeCfg eQ c cfg) = cfg.inputPos.val ∧
    ∀ i : Fin k,
      headIdx (Fintype.card State) c w.length (encodeCfg eQ c cfg) i =
        (cfg.workTapePos i + sBound c w.length).toNat ∧
      tapeVal (Fintype.card State) c w.length (encodeCfg eQ c cfg) i =
        encodeTape (sBound c w.length) (cfg.workTapes i) := by
  have hqC : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨cfg.state⟩
  have hW : 0 < wBound c w.length := by unfold wBound; omega
  have hq : (eQ cfg.state).val < Fintype.card State := (eQ cfg.state).isLt
  have hp : cfg.inputPos.val < w.length + 2 := cfg.inputPos.isLt
  have hst : stateIdx (Fintype.card State) (encodeCfg eQ c cfg) = (eQ cfg.state).val := by
    simp [stateIdx, encodeCfg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  have hinp : inpIdx (Fintype.card State) w.length (encodeCfg eQ c cfg) = cfg.inputPos.val := by
    simp only [inpIdx, encodeCfg]
    rw [Nat.add_mul_div_left _ _ hqC, Nat.div_eq_of_lt hq, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  refine ⟨hst, hinp, fun i => ?_⟩
  have htp : tapePack (Fintype.card State) c w.length (encodeCfg eQ c cfg) i =
      (cfg.workTapePos i + sBound c w.length).toNat +
        wBound c w.length * encodeTape (sBound c w.length) (cfg.workTapes i) := by
    simp only [tapePack, encodeCfg, encodeWorkTapes]
    rw [Nat.mul_assoc, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hqC,
      Nat.div_eq_of_lt hq, Nat.zero_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by omega : 0 < w.length + 2), Nat.div_eq_of_lt hp, Nat.zero_add]
    exact Nat.ofDigits_ofFn_div_mod _
      (fun j => packedCell_lt_cellBound c w.length (hhead j) (cfg.workTapes j)) i
  have hh : (cfg.workTapePos i + sBound c w.length).toNat < wBound c w.length := by
    have := hhead i; unfold wBound; omega
  exact ⟨by simp [headIdx, htp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh],
    by simp [tapeVal, htp, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hh]⟩

private def validCfg (qCard c n u : ℕ) : Bool :=
  decide (u < vBound k qCard c n) &&
    (List.finRange k).all fun i => validTape (wBound c n) (tapeVal qCard c n u i)

private def decodeCfg (eQ : State ≃ Fin (Fintype.card State)) (hq : 0 < Fintype.card State)
    (c : ℕ) (w : List Bool) (u : ℕ) : SymCfg k Bool State w where
  state := eQ.symm ⟨stateIdx (Fintype.card State) u, Nat.mod_lt _ hq⟩
  inputPos := ⟨inpIdx (Fintype.card State) w.length u, Nat.mod_lt _ (by omega)⟩
  workTapes i := decodeTape (sBound c w.length) (tapeVal (Fintype.card State) c w.length u i)
  workTapePos i := (headIdx (Fintype.card State) c w.length u i : ℤ) - sBound c w.length

private theorem decodeCfg_encodeCfg (eQ : State ≃ Fin (Fintype.card State))
    (hq : 0 < Fintype.card State) (c : ℕ) {w : List Bool} (cfg : SymCfg k Bool State w)
    (hhead : ∀ i, -(sBound c w.length : ℤ) ≤ cfg.workTapePos i ∧
      cfg.workTapePos i ≤ sBound c w.length)
    (hsupp : ∀ i (z : ℤ), sBound c w.length < z.natAbs → cfg.workTapes i z = none) :
    decodeCfg eQ hq c w (encodeCfg eQ c cfg) = cfg := by
  obtain ⟨hst, hinp, hwk⟩ := decode_encodeCfg eQ c cfg hhead
  refine SymCfg.ext ?_ (Fin.ext hinp) (funext fun i => ?_) (funext fun i => ?_)
  · simp [decodeCfg, hst]
  · simp only [decodeCfg, (hwk i).2]
    exact decodeTape_encodeTape _ _ (hsupp i)
  · simp only [decodeCfg, (hwk i).1]
    have := hhead i; omega

private theorem validCfg_encodeCfg (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ) {w : List Bool}
    (cfg : SymCfg k Bool State w)
    (hhead : ∀ i, -(sBound c w.length : ℤ) ≤ cfg.workTapePos i ∧
      cfg.workTapePos i ≤ sBound c w.length) :
    validCfg (k := k) (Fintype.card State) c w.length (encodeCfg eQ c cfg) = true := by
  obtain ⟨_, _, hwk⟩ := decode_encodeCfg eQ c cfg hhead
  simp only [validCfg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const]
  refine ⟨encodeCfg_lt eQ c cfg hhead, fun i => ?_⟩
  rw [(hwk i).2]
  exact validTape_encodeTape _ _

private def transCheck (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ) (w : List Bool)
    (t : SymTransition k Bool State) (u v : ℕ) : Bool :=
  decide (stateIdx (Fintype.card State) u = (eQ t.fromState).val) &&
    decide (stateIdx (Fintype.card State) v = (eQ t.toState).val) &&
    inputMoveCheck w t.inputMove (inpIdx (Fintype.card State) w.length u)
      (inpIdx (Fintype.card State) w.length v) &&
    (List.finRange k).all fun i =>
      workMoveCheck (wBound c w.length) (t.workMove i)
        (headIdx (Fintype.card State) c w.length u i)
        (tapeVal (Fintype.card State) c w.length u i)
        (headIdx (Fintype.card State) c w.length v i)
        (tapeVal (Fintype.card State) c w.length v i)

private theorem transCheck_iff (eQ : State ≃ Fin (Fintype.card State)) (hq : 0 < Fintype.card State)
    (c : ℕ) (w : List Bool) (t : SymTransition k Bool State) {u v : ℕ}
    (hu : validCfg (k := k) (Fintype.card State) c w.length u = true)
    (hv : validCfg (k := k) (Fintype.card State) c w.length v = true) :
    transCheck eQ c w t u v = true ↔ t.Step (decodeCfg eQ hq c w u) (decodeCfg eQ hq c w v) := by
  simp only [validCfg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at hu hv
  have hW : 0 < wBound c w.length := by unfold wBound; omega
  have hst (x : ℕ) (q : State) :
      stateIdx (Fintype.card State) x = (eQ q).val ↔
        eQ.symm ⟨stateIdx (Fintype.card State) x, Nat.mod_lt _ hq⟩ = q :=
    ⟨fun h => eQ.injective (Fin.ext (by simpa using h)),
      fun h => congrArg Fin.val (by simpa using congrArg eQ h)⟩
  simp only [transCheck, SymTransition.Step, decodeCfg, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, forall_const, hst, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine and_congr (inputMoveCheck_iff w t.inputMove
    ⟨inpIdx (Fintype.card State) w.length u, Nat.mod_lt _ (by omega)⟩
    ⟨inpIdx (Fintype.card State) w.length v, Nat.mod_lt _ (by omega)⟩) (forall_congr' fun i => ?_)
  exact workMoveCheck_iff (t.workMove i) (Nat.mod_lt _ hW) (Nat.mod_lt _ hW) (hu.2 i) (hv.2 i)

private theorem computableInLogSpace_validCfg {γ : Type} {enc : γ ↪ List Bool}
    {n u : γ → ℕ} (qCard c : ℕ)
    (hn : ComputableInLogSpace n enc encUnary)
    (hu : ComputableInLogSpace u enc encUnary) :
    ComputableInLogSpace (fun x => validCfg (k := k) qCard c (n x) (u x)) enc encBool := by
  have hW : ComputableInLogSpace (fun x => wBound c (n x)) enc encUnary := by
    logspace [wBound, sBound]
  have hCB : ComputableInLogSpace (fun x => cellBound c (n x)) enc encUnary := by
    logspace [cellBound, wBound, sBound, tBound]
  have hV : ComputableInLogSpace (fun x => vBound k qCard c (n x)) enc encUnary := by
    logspace [vBound]
  have hall : ComputableInLogSpace (fun x =>
      (List.finRange k).all fun i => validTape (wBound c (n x)) (tapeVal qCard c (n x) (u x) i))
      enc encBool :=
    listAll_const (List.finRange k) fun i _ =>
      computableInLogSpace_validTape hW (by logspace [tapeVal, tapePack])
  logspace [validCfg]

private theorem computableInLogSpace_transCheck {γ : Type} {enc : γ ↪ List Bool}
    (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ)
    {w : γ → List Bool} {u v : γ → ℕ} (t : SymTransition k Bool State)
    (hw : ComputableInLogSpace w enc encBits)
    (hu : ComputableInLogSpace u enc encUnary)
    (hv : ComputableInLogSpace v enc encUnary) :
    ComputableInLogSpace (fun x => transCheck eQ c (w x) t (u x) (v x)) enc encBool := by
  have hn : ComputableInLogSpace (fun x => (w x).length) enc encUnary := bitsLength.comp hw
  have hW : ComputableInLogSpace (fun x => wBound c (w x).length) enc encUnary := by
    logspace [wBound, sBound]
  have hCB : ComputableInLogSpace (fun x => cellBound c (w x).length) enc encUnary := by
    logspace [cellBound, wBound, sBound, tBound]
  have hiu : ComputableInLogSpace (fun x => inpIdx (Fintype.card State) (w x).length (u x))
      enc encUnary := by logspace [inpIdx]
  have hiv : ComputableInLogSpace (fun x => inpIdx (Fintype.card State) (w x).length (v x))
      enc encUnary := by logspace [inpIdx]
  have him := computableInLogSpace_inputMoveCheck t.inputMove hw hiu hiv
  have hall : ComputableInLogSpace (fun x => (List.finRange k).all fun i =>
      workMoveCheck (wBound c (w x).length) (t.workMove i)
        (headIdx (Fintype.card State) c (w x).length (u x) i)
        (tapeVal (Fintype.card State) c (w x).length (u x) i)
        (headIdx (Fintype.card State) c (w x).length (v x) i)
        (tapeVal (Fintype.card State) c (w x).length (v x) i)) enc encBool :=
    listAll_const (List.finRange k) fun i _ =>
      computableInLogSpace_workMoveCheck (t.workMove i) hW
        (h₁ := fun x => headIdx (Fintype.card State) c (w x).length (u x) i)
        (t₁ := fun x => tapeVal (Fintype.card State) c (w x).length (u x) i)
        (h₂ := fun x => headIdx (Fintype.card State) c (w x).length (v x) i)
        (t₂ := fun x => tapeVal (Fintype.card State) c (w x).length (v x) i)
        (by logspace [headIdx, tapePack]) (by logspace [tapeVal, tapePack])
        (by logspace [headIdx, tapePack]) (by logspace [tapeVal, tapePack])
  logspace [transCheck, stateIdx]

/-- Directed configuration-graph edge predicate: `u → v` for valid configuration transitions when
`v < vBound`, and `u → vBound` when `u` is a valid accepting configuration. -/
def cfgEdgeBool (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ)
    (trList : List (SymTransition k Bool State)) (accList : List ℕ)
    (w : List Bool) (u v : ℕ) : Bool :=
  let V := vBound k (Fintype.card State) c w.length
  if decide (v < V) then
    validCfg (k := k) (Fintype.card State) c w.length u &&
      validCfg (k := k) (Fintype.card State) c w.length v &&
      trList.any fun t => transCheck eQ c w t u v
  else
    decide (v = V) && validCfg (k := k) (Fintype.card State) c w.length u &&
      accList.any fun q => decide (stateIdx (Fintype.card State) u = q)

/-- The configuration-graph vertex bound `vBound` is computable in logspace. -/
theorem computableInLogSpace_vBound {α : Type} {enc : α ↪ List Bool} (k qCard c : ℕ) :
    ComputableInLogSpace (fun a : α => vBound k qCard c (enc a).length) enc encUnary := by
  have hw : ComputableInLogSpace (fun a : α => enc a) enc encBits :=
    of_eq (f := enc) (encIn := enc) (encMid := encBits) fun _ => rfl
  have hn : ComputableInLogSpace (fun a : α => (enc a).length) enc encUnary := bitsLength.comp hw
  logspace [vBound, cellBound, wBound, sBound, tBound]

/-- The encoded initial configuration of any peeking multi-tape NTM is computable in logspace. -/
theorem computableInLogSpace_startCfg {α : Type} {enc : α ↪ List Bool}
    (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ) (M : PeekingMultiTapeNTM k Bool State) :
    ComputableInLogSpace (fun a => encodeCfg eQ c (M.initCfg (enc a))) enc encUnary := by
  have hw : ComputableInLogSpace (fun a : α => enc a) enc encBits :=
    of_eq (f := enc) (encIn := enc) (encMid := encBits) fun _ => rfl
  have hn : ComputableInLogSpace (fun a : α => (enc a).length) enc encUnary := bitsLength.comp hw
  have hS : ComputableInLogSpace (fun a : α => sBound c (enc a).length) enc encUnary := by
    logspace [sBound]
  have hCB : ComputableInLogSpace (fun a : α => cellBound c (enc a).length) enc encUnary := by
    logspace [cellBound, wBound, sBound, tBound]
  have hdig (m : ℕ) : ComputableInLogSpace (fun a : α =>
      Nat.ofDigits (cellBound c (enc a).length) (List.replicate m (sBound c (enc a).length)))
      enc encUnary := by
    induction m with
    | zero => exact const 0
    | succ m ih =>
      simp only [List.replicate_succ, Nat.ofDigits_cons]
      logspace
  have hsum := hdig k
  have hfn : ComputableInLogSpace (fun a : α => (eQ M.q₀).val + Fintype.card State *
      (1 + ((enc a).length + 2) *
        Nat.ofDigits (cellBound c (enc a).length) (List.replicate k (sBound c (enc a).length))))
      enc encUnary := by logspace
  refine hfn.congr_fun fun a => ?_
  have hzero : encodeTape (sBound c (enc a).length) (fun _ => none) = 0 := by
    simp only [encodeTape, encodeSym, List.ofFn_const]
    exact Nat.ofDigits_replicate_zero
  simp [encodeCfg, encodeWorkTapes, hzero, List.ofFn_const]

/-- The configuration-graph edge predicate `cfgEdgeBool` is computable in logspace. -/
theorem computableInLogSpace_cfgEdgeBool {α : Type} {enc : α ↪ List Bool}
    (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ)
    (trList : List (SymTransition k Bool State)) (accList : List ℕ) :
    ComputableInLogSpace
      (fun z : α × ℕ × ℕ => cfgEdgeBool eQ c trList accList (enc z.1) z.2.1 z.2.2)
      (encProd enc (encProd encUnary encUnary)) encBool := by
  let encZ := encProd enc (encProd encUnary encUnary)
  have hza : ComputableInLogSpace (fun z : α × ℕ × ℕ => z.1) encZ enc := fst _ _
  have hzu : ComputableInLogSpace (fun z : α × ℕ × ℕ => z.2.1) encZ encUnary :=
    (fst encUnary encUnary).comp' (snd _ _)
  have hzv : ComputableInLogSpace (fun z : α × ℕ × ℕ => z.2.2) encZ encUnary :=
    (snd encUnary encUnary).comp' (snd _ _)
  have hw : ComputableInLogSpace (fun a : α => enc a) enc encBits :=
    of_eq (f := enc) (encIn := enc) (encMid := encBits) fun _ => rfl
  have hzw : ComputableInLogSpace (fun z : α × ℕ × ℕ => enc z.1) encZ encBits := hw.comp' hza
  have hzn : ComputableInLogSpace (fun z : α × ℕ × ℕ => (enc z.1).length) encZ encUnary :=
    (bitsLength.comp hw).comp' hza
  have hzV : ComputableInLogSpace (fun z : α × ℕ × ℕ => vBound k (Fintype.card State) c
      (enc z.1).length) encZ encUnary := (computableInLogSpace_vBound k _ c).comp' hza
  have hvu := computableInLogSpace_validCfg (k := k) (Fintype.card State) c hzn hzu
  have hvv := computableInLogSpace_validCfg (k := k) (Fintype.card State) c hzn hzv
  have htr : ComputableInLogSpace (fun z : α × ℕ × ℕ =>
      trList.any fun t => transCheck eQ c (enc z.1) t z.2.1 z.2.2) encZ encBool :=
    listAny_const trList fun t _ =>
      computableInLogSpace_transCheck eQ c t hzw hzu hzv
  have hacc : ComputableInLogSpace (fun z : α × ℕ × ℕ =>
      accList.any fun q => decide (stateIdx (Fintype.card State) z.2.1 = q)) encZ encBool :=
    listAny_const accList fun q _ => by logspace [stateIdx]
  exact (ComputableInLogSpace.ite (by logspace) (by logspace) (by logspace)).congr_fun fun _ => rfl

omit [Fintype State] in
private theorem computationPath_fit {c : ℕ} {M : PeekingMultiTapeNTM k Bool State} {w : List Bool}
    (hsp_all : M.RunsInSpace w (sBound c w.length)) (p : M.ComputationPath w)
    (j : Fin (p.toRunPath.length + 1)) :
    (∀ i : Fin k, -(sBound c w.length : ℤ) ≤ (p.toRunPath j).workTapePos i ∧
      (p.toRunPath j).workTapePos i ≤ sBound c w.length) ∧
    (∀ i : Fin k, ∀ z : ℤ, sBound c w.length < z.natAbs →
      (p.toRunPath j).workTapes i z = none) := by
  let pj : M.ComputationPath w :=
    ⟨p.toRunPath.take j, by rw [RelSeries.head_take]; exact p.head_eq⟩
  have hlast : pj.toRunPath.last = p.toRunPath j := RelSeries.last_take _ _
  have hle (i : Fin k) : PeekingMultiTapeNTM.RunPath.workTapeSpace pj.toRunPath i ≤
      sBound c w.length :=
    (Finset.single_le_sum (f := fun t => PeekingMultiTapeNTM.RunPath.workTapeSpace pj.toRunPath t)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hsp_all pj)
  have hbd (i : Fin k) := PeekingMultiTapeNTM.RunPath.natAbs_lt_workTapeSpace pj.toRunPath i
    (fun _ => by rw [pj.head_eq]; rfl) (by rw [pj.head_eq]; rfl)
  exact ⟨fun i => by have := (hbd i).1.trans_le (hle i); rw [hlast] at this; omega,
    fun i z hz => by_contra fun hne => by
      have := (hbd i).2 z (hlast.symm ▸ hne); have := hle i; omega⟩

private theorem any_accList_eq_accept (eQ : State ≃ Fin (Fintype.card State))
    (hqPos : 0 < Fintype.card State) {accept : State → Bool} {accList : List ℕ}
    (haccMem : ∀ q : State, (eQ q).val ∈ accList ↔ accept q = true) (u : ℕ) :
    (accList.any fun q => decide (stateIdx (Fintype.card State) u = q)) =
      accept (eQ.symm ⟨stateIdx (Fintype.card State) u, Nat.mod_lt _ hqPos⟩) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, ← haccMem, Equiv.apply_symm_apply]
  exact ⟨fun ⟨q, hq, heq⟩ => heq ▸ hq, fun h => ⟨_, h, rfl⟩⟩

/-- Any single peeking transition `t ∈ trList` between two bounded-window, bounded-support
configurations induces an edge in `cfgEdgeBool`. -/
private theorem cfgEdgeBool_encodeCfg_eq_true (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ)
    {trList : List (SymTransition k Bool State)} {accList : List ℕ} {w : List Bool}
    {c₁ c₂ : SymCfg k Bool State w} {t : SymTransition k Bool State}
    (ht : t ∈ trList) (hts : t.Step c₁ c₂)
    (h1h : ∀ i, -(sBound c w.length : ℤ) ≤ c₁.workTapePos i ∧
      c₁.workTapePos i ≤ sBound c w.length)
    (h1s : ∀ i (z : ℤ), sBound c w.length < z.natAbs → c₁.workTapes i z = none)
    (h2h : ∀ i, -(sBound c w.length : ℤ) ≤ c₂.workTapePos i ∧
      c₂.workTapePos i ≤ sBound c w.length)
    (h2s : ∀ i (z : ℤ), sBound c w.length < z.natAbs → c₂.workTapes i z = none) :
    cfgEdgeBool eQ c trList accList w (encodeCfg eQ c c₁) (encodeCfg eQ c c₂) = true := by
  have hqPos : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨c₁.state⟩
  have hv1 := validCfg_encodeCfg eQ c c₁ h1h
  have hv2 := validCfg_encodeCfg eQ c c₂ h2h
  have hlt2 := encodeCfg_lt eQ c c₂ h2h
  have htc : transCheck eQ c w t (encodeCfg eQ c c₁) (encodeCfg eQ c c₂) = true := by
    rw [transCheck_iff eQ hqPos c w t hv1 hv2,
      decodeCfg_encodeCfg eQ hqPos c c₁ h1h h1s, decodeCfg_encodeCfg eQ hqPos c c₂ h2h h2s]
    exact hts
  simp only [cfgEdgeBool, hlt2, decide_true, ↓reduceIte, Bool.and_eq_true, List.any_eq_true]
  exact ⟨⟨hv1, hv2⟩, t, ht, htc⟩

/-- Any bounded-window configuration whose state index lies in `accList` has an edge to the sink
vertex `vBound`. -/
private theorem cfgEdgeBool_sink_eq_true (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ)
    {trList : List (SymTransition k Bool State)} {accList : List ℕ} {w : List Bool}
    {cfg : SymCfg k Bool State w}
    (hhead : ∀ i, -(sBound c w.length : ℤ) ≤ cfg.workTapePos i ∧
      cfg.workTapePos i ≤ sBound c w.length)
    (hacc : (eQ cfg.state).val ∈ accList) :
    cfgEdgeBool eQ c trList accList w (encodeCfg eQ c cfg)
      (vBound k (Fintype.card State) c w.length) = true := by
  have hu_val := validCfg_encodeCfg eQ c cfg hhead
  have hu_st := (decode_encodeCfg eQ c cfg hhead).1
  simp only [cfgEdgeBool, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
    hu_val, Bool.true_and, List.any_eq_true, decide_eq_true_eq]
  exact ⟨(eQ cfg.state).val, hacc, hu_st⟩

/-- Reserved base-4 digit (`3`) rejection: any in-range configuration code `u < vBound` whose
work-tape code has base-4 digit `3` at some window cell is isolated in `cfgEdgeBool` (no outgoing
or incoming edges, even when its state index is accepting). -/
private theorem cfgEdgeBool_eq_false_of_reservedDigit (eQ : State ≃ Fin (Fintype.card State))
    (c : ℕ)
    (trList : List (SymTransition k Bool State)) (accList : List ℕ) (w : List Bool) {u : ℕ}
    (hu : u < vBound k (Fintype.card State) c w.length) (i : Fin k) {j : ℕ}
    (hj : j < 2 * sBound c w.length + 1)
    (h3 : tapeVal (Fintype.card State) c w.length u i / 4 ^ j % 4 = 3) (v : ℕ) :
    cfgEdgeBool eQ c trList accList w u v = false ∧
      cfgEdgeBool eQ c trList accList w v u = false := by
  have hnotValid : validCfg (k := k) (Fintype.card State) c w.length u = false := by
    by_contra h
    have hv : validCfg (k := k) (Fintype.card State) c w.length u = true := by
      cases hval : validCfg (k := k) (Fintype.card State) c w.length u <;> simp_all
    simp only [validCfg, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at hv
    have hlt := cellCode_lt_three_of_validTape (hv.2 i) hj
    rw [cellCode_eq_div_mod, h3] at hlt
    omega
  constructor
  · simp only [cfgEdgeBool]
    split_ifs <;> simp [hnotValid]
  · simp [cfgEdgeBool, hu, hnotValid]

/-- Forward completeness (requiring only a peeking NTM, not symmetry): accepting computation paths
induce equivalence-closure paths to `vBound`. -/
theorem cfgGraph_eqvGen_of_accepts (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ)
    (M : PeekingMultiTapeNTM k Bool State)
    {trList : List (SymTransition k Bool State)} (htrMem : ∀ t, t ∈ trList ↔ M.Tr t)
    {accList : List ℕ} (haccMem : ∀ q : State, (eQ q).val ∈ accList ↔ M.accept q = true)
    {w : List Bool} (hsp_all : M.RunsInSpace w (sBound c w.length)) (hacc_w : M.Accepts w) :
    let V := vBound k (Fintype.card State) c w.length
    EqvGen (fun x y => x < V + 1 ∧ y < V + 1 ∧ cfgEdgeBool eQ c trList accList w x y = true)
      (encodeCfg eQ c (M.initCfg w)) V := by
  intro V
  obtain ⟨cAcc, hreach, hacc⟩ := hacc_w
  obtain ⟨p, hp⟩ := PeekingMultiTapeNTM.exists_computationPath_of_reflTransGen hreach
  have hfit := computationPath_fit hsp_all p
  have hpath : ∀ m (hm : m < p.toRunPath.length + 1),
      EqvGen (fun x y => x < V + 1 ∧ y < V + 1 ∧ cfgEdgeBool eQ c trList accList w x y = true)
        (encodeCfg eQ c (M.initCfg w)) (encodeCfg eQ c (p.toRunPath ⟨m, hm⟩)) := by
    intro m
    induction m with
    | zero => intro hm; rw [show p.toRunPath ⟨0, hm⟩ = M.initCfg w from p.head_eq]; exact .refl _
    | succ m ih =>
      intro hm
      have hm' : m < p.toRunPath.length + 1 := by omega
      obtain ⟨h1h, h1s⟩ := hfit ⟨m, hm'⟩
      obtain ⟨h2h, h2s⟩ := hfit ⟨m + 1, hm⟩
      obtain ⟨t, ht, hts⟩ := p.toRunPath.step ⟨m, by omega⟩
      exact (ih hm').trans _ _ _ (.rel _ _
        ⟨(encodeCfg_lt eQ c _ h1h).trans (Nat.lt_succ_self _),
          (encodeCfg_lt eQ c _ h2h).trans (Nat.lt_succ_self _),
          cfgEdgeBool_encodeCfg_eq_true eQ c ((htrMem t).mpr ht) hts h1h h1s h2h h2s⟩)
  have h1h : ∀ i, -(sBound c w.length : ℤ) ≤ cAcc.workTapePos i ∧
      cAcc.workTapePos i ≤ sBound c w.length := hp ▸ (hfit (Fin.last p.toRunPath.length)).1
  have hreach_acc := (congrArg (encodeCfg eQ c) hp) ▸
    hpath p.toRunPath.length (Nat.lt_succ_self _)
  exact hreach_acc.trans _ _ _ (.rel _ _
    ⟨(encodeCfg_lt eQ c cAcc h1h).trans (Nat.lt_succ_self _), Nat.lt_succ_self _,
      cfgEdgeBool_sink_eq_true eQ c h1h ((haccMem cAcc.state).mpr hacc)⟩)

/-- Soundness: undirected reachability to `vBound` in the configuration graph implies acceptance,
using syntactic symmetry of `stm` to orient reversed edges. -/
theorem cfgGraph_accepts_of_eqvGen (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ)
    (stm : MultiTapeSTM k Bool State)
    {trList : List (SymTransition k Bool State)} (htrMem : ∀ t, t ∈ trList ↔ stm.Tr t)
    {accList : List ℕ} (haccMem : ∀ q : State, (eQ q).val ∈ accList ↔ stm.accept q = true)
    {w : List Bool}
    (heqv : EqvGen (fun x y => x < vBound k (Fintype.card State) c w.length + 1 ∧
        y < vBound k (Fintype.card State) c w.length + 1 ∧
        cfgEdgeBool eQ c trList accList w x y = true)
      (encodeCfg eQ c (stm.initCfg w)) (vBound k (Fintype.card State) c w.length)) :
    stm.Accepts w := by
  have hqPos : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨stm.q₀⟩
  set V := vBound k (Fintype.card State) c w.length
  have hstart_head : ∀ i : Fin k, -(sBound c w.length : ℤ) ≤ (stm.initCfg w).workTapePos i ∧
      (stm.initCfg w).workTapePos i ≤ sBound c w.length := fun _ => ⟨by simp, by simp⟩
  have hedge : ∀ u v, cfgEdgeBool eQ c trList accList w u v = true →
      (v < V ∧ validCfg (k := k) (Fintype.card State) c w.length u = true ∧
        validCfg (k := k) (Fintype.card State) c w.length v = true ∧
        stm.Step (decodeCfg eQ hqPos c w u) (decodeCfg eQ hqPos c w v)) ∨
      (v = V ∧ validCfg (k := k) (Fintype.card State) c w.length u = true ∧
        stm.accept (decodeCfg (k := k) eQ hqPos c w u).state = true) := by
    intro u v huv
    by_cases hlt : v < V
    · simp only [cfgEdgeBool, V, hlt, decide_true, ↓reduceIte, Bool.and_eq_true,
        List.any_eq_true] at huv
      obtain ⟨⟨hvu, hvv⟩, t, ht, htc⟩ := huv
      exact Or.inl ⟨hlt, hvu, hvv, t, (htrMem t).mp ht,
        (transCheck_iff eQ hqPos c w t hvu hvv).mp htc⟩
    · simp only [cfgEdgeBool, V, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq, any_accList_eq_accept eQ hqPos haccMem] at huv
      exact Or.inr ⟨huv.1.1, huv.1.2, huv.2⟩
  rw [← reflTransGen_symmGen] at heqv
  have hinv : ∀ x, ReflTransGen (SymmGen (fun x y => x < V + 1 ∧ y < V + 1 ∧
      cfgEdgeBool eQ c trList accList w x y = true)) (encodeCfg eQ c (stm.initCfg w)) x →
      stm.Accepts w ∨ (x < V ∧ validCfg (k := k) (Fintype.card State) c w.length x = true ∧
        ReflTransGen stm.Step (stm.initCfg w) (decodeCfg eQ hqPos c w x)) := by
    intro x hx
    induction hx with
    | refl =>
      refine Or.inr ⟨encodeCfg_lt eQ c _ hstart_head, validCfg_encodeCfg eQ c _ hstart_head, ?_⟩
      rw [decodeCfg_encodeCfg eQ hqPos c _ hstart_head fun _ _ _ => rfl]
    | @tail y z _ hyz ih =>
      rcases ih with hAcc | ⟨hy_lt, _, hy_reach⟩
      · exact Or.inl hAcc
      · rcases hyz with ⟨_, _, hyzE⟩ | ⟨_, _, hzyE⟩
        · rcases hedge y z hyzE with ⟨hz_lt, _, hz_val, hstep⟩ | ⟨_, _, hacc⟩
          · exact Or.inr ⟨hz_lt, hz_val, hy_reach.tail hstep⟩
          · exact Or.inl ⟨decodeCfg eQ hqPos c w y, hy_reach, hacc⟩
        · rcases hedge z y hzyE with ⟨_, hz_val, _, hstep⟩ | ⟨hyV, _, _⟩
          · have hz_lt : z < V := by
              simp only [validCfg, Bool.and_eq_true, decide_eq_true_eq] at hz_val
              exact hz_val.1
            exact Or.inr ⟨hz_lt, hz_val, hy_reach.tail (stm.symmetric.step_symm hstep)⟩
          · exact absurd hyV (Nat.ne_of_lt hy_lt)
  rcases hinv V heqv with hAcc | ⟨hVlt, _, _⟩
  · exact hAcc
  · exact absurd hVlt (lt_irrefl _)

end ConfigGraph

-- Concrete 1-work-tape `SymCfgGraph` witness covering both a nonzero work-head move (`0 → 1`
-- writing two adjacent cells and stepping forward/backward and to the sink vertex `vBound`) and
-- isolation of an in-range accepting-state code (`uBad = 71`) carrying the reserved base-4 digit
-- `3`.
private example :
    let eQ : Bool ≃ Fin 2 :=
      { toFun := fun b => if b then 1 else 0
        invFun := fun i => i.val == 1
        left_inv := fun b => by cases b <;> rfl
        right_inv := fun i => by rcases i with ⟨i, hi⟩; interval_cases i <;> rfl }
    let t : SymTransition 1 Bool Bool :=
      ⟨false, true, .stay .rightEnd, fun _ => .right none none (some true) (some false)⟩
    let trList : List (SymTransition 1 Bool Bool) := [t, t.inv]
    let accList : List ℕ := [1]
    let c₀ : SymCfg 1 Bool Bool [] := SymCfg.init false []
    let c₁ : SymCfg 1 Bool Bool [] :=
      ⟨true, 1, fun _ z => if z = 0 then some true else if z = 1 then some false else none,
        fun _ => 1⟩
    let V := vBound 1 2 2 0
    let uBad := 71
    c₀.workTapePos 0 = 0 ∧ c₁.workTapePos 0 = 1 ∧
      cfgEdgeBool eQ 2 trList accList [] (encodeCfg eQ 2 c₀) (encodeCfg eQ 2 c₁) = true ∧
      cfgEdgeBool eQ 2 trList accList [] (encodeCfg eQ 2 c₁) (encodeCfg eQ 2 c₀) = true ∧
      cfgEdgeBool eQ 2 trList accList [] (encodeCfg eQ 2 c₁) V = true ∧
      uBad < V ∧ stateIdx 2 uBad = 1 ∧
      tapeVal 2 2 0 uBad (0 : Fin 1) / 4 ^ 0 % 4 = 3 ∧
      ∀ v, cfgEdgeBool eQ 2 trList accList [] uBad v = false ∧
        cfgEdgeBool eQ 2 trList accList [] v uBad = false := by
  intro eQ t trList accList c₀ c₁ V uBad
  have hstep : t.Step c₀ c₁ := by
    refine ⟨rfl, rfl, ⟨rfl, rfl⟩, fun _ => ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun z hz0 hz1 => ?_⟩
    simp only [c₀, c₁, SymCfg.init] at hz0 hz1 ⊢
    simp [hz0, hz1]
  have h0h : ∀ i : Fin 1, -(sBound 2 ([] : List Bool).length : ℤ) ≤ c₀.workTapePos i ∧
      c₀.workTapePos i ≤ sBound 2 ([] : List Bool).length := fun _ => by
    simp [c₀, sBound]
  have h1h : ∀ i : Fin 1, -(sBound 2 ([] : List Bool).length : ℤ) ≤ c₁.workTapePos i ∧
      c₁.workTapePos i ≤ sBound 2 ([] : List Bool).length := fun _ => by
    simp [c₁, sBound]
  have h0s : ∀ i : Fin 1, ∀ z : ℤ, sBound 2 ([] : List Bool).length < z.natAbs →
      c₀.workTapes i z = none := fun _ _ _ => rfl
  have h1s : ∀ i : Fin 1, ∀ z : ℤ, sBound 2 ([] : List Bool).length < z.natAbs →
      c₁.workTapes i z = none := fun _ z hz => by
    simp only [sBound, List.length_nil, Nat.log2_zero, Nat.zero_add, mul_one] at hz
    have hz0 : z ≠ 0 := by omega
    have hz1 : z ≠ 1 := by omega
    simp [c₁, hz0, hz1]
  have huBad_lt : uBad < V := by decide
  have huBad_digit : tapeVal 2 2 0 uBad (0 : Fin 1) / 4 ^ 0 % 4 = 3 := by decide
  refine ⟨rfl, rfl,
    cfgEdgeBool_encodeCfg_eq_true eQ 2 (by simp [trList]) hstep h0h h0s h1h h1s,
    cfgEdgeBool_encodeCfg_eq_true eQ 2 (by simp [trList])
      ((t.step_inv_iff c₀ c₁).mpr hstep) h1h h1s h0h h0s,
    cfgEdgeBool_sink_eq_true eQ 2 h1h (List.mem_singleton.mpr rfl),
    huBad_lt, by decide, huBad_digit,
    cfgEdgeBool_eq_false_of_reservedDigit eQ 2 trList accList [] huBad_lt 0
      (by decide) huBad_digit⟩

end Cslib.Complexity.SymCfgGraph
