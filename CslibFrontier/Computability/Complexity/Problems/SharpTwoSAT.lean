/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
public import CslibFrontier.Computability.Complexity.Problems.TwoSAT
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Computability.Complexity.Classes.Ladner
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Polynomial.FiniteDifference
import CslibFrontier.Logics.Propositional.CNF.UnsatVal
import CslibFrontier.Tactic.PolyTime

/-!
# `#2SAT` on general `2-CNF` formulas is `#P`-complete under counting Turing reductions

Counting the satisfying assignments of a `2-CNF` formula whose literals may have either sign
(`SharpTwoSAT`) belongs to `#P` and is `#P`-hard under polynomial-time counting Turing reductions
(`CountingTuringComplete encCNF SharpTwoSAT`).

This is not Valiant's theorem. [Valiant 1979][Valiant1979Enumeration] (§4, problem 7 and
Theorem 1, p. 414, with reductions 6–7 on p. 415) proves that counting is `#P`-complete already for
*monotone* `2-CNF` formulas, those in which no variable is negated (p. 413), for an oracle that
returns the function value (§2, p. 411). Hardness for general `2-CNF` follows from the monotone
case and not conversely. The reduction below queries formulas with literals of both signs
(`clauseWeightVarTauts`, `clauseWeightGadget`), so it cannot call a monotone-only oracle. The
monotone theorem is not proved in this library and remains open in
[#3672](https://github.com/cslib-community/cslib-frontier/issues/3672).

The construction and proof are original and do not follow the paper's route through matchings.
For a CNF `φ` with `m` clauses, `clauseWeightTwoSAT φ r` is a `2-CNF` formula with
`∑ σ, (r + 1) ^ φ.countUnsat σ` models, the sum being over assignments to the variables of `φ`.
This is the value at `r + 1` of a polynomial of degree at most `m` whose value at `0` is the model
count of `φ`, and a division-free finite difference recovers that value from the counts for
`r = 0, …, m`. Oracle answers are read through the library's bit-graph convention (`AnswersBits`).

## Main definitions

* `Cslib.Complexity.SharpTwoSAT`: the number of satisfying assignments on occurring variables when
  every clause has length at most `2`, and `0` otherwise.
* `Cslib.Complexity.clauseWeightTwoSAT`: the `2-CNF` clause-weight formula.

## Main results

* `Cslib.Complexity.SharpTwoSAT.mem_SharpP`: `SharpTwoSAT ∈ SharpP encCNF`.
* `Cslib.Complexity.modelCount_clauseWeightTwoSAT`: the model count
  `∑ σ, (r + 1) ^ φ.countUnsat σ` of the clause-weight formula.
* `Cslib.Complexity.countingTuringReducible_SharpSAT_SharpTwoSAT`: `#SAT ≤_T^#P #2SAT`.
* `Cslib.Complexity.SharpTwoSAT_countingTuringComplete`: `#2SAT` on general `2-CNF` formulas is
  `#P`-complete under counting Turing reductions.
* `Cslib.Complexity.SharpTwoSAT_polyTime_implies_P_eq_NP`: if `SharpTwoSAT ∈ FP`, then `P = NP`.

## References

* [L. G. Valiant, *The complexity of enumeration and reliability problems*][Valiant1979Enumeration]
  (the monotone theorem, not formalized here).
* [L. G. Valiant, *The complexity of computing the permanent*][Valiant1979].
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09].
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- Number of satisfying assignments of `φ` on its occurring variables when every clause has length
at most `2`, and `0` otherwise (`#2SAT`). Literals of both signs are allowed: this is not the
monotone problem of [Valiant 1979][Valiant1979Enumeration]. -/
@[expose] def SharpTwoSAT (φ : CNF ℕ) : ℕ :=
  if φ.all (fun c => decide (c.length ≤ 2)) then φ.modelCount else 0

/-- `#2SAT` belongs to `#P`. -/
theorem SharpTwoSAT.mem_SharpP : SharpTwoSAT ∈ SharpP encCNF :=
  (parsimoniousReducible_guard (computableInPolyTime_all_length_le 2)).mem_SharpP
    SharpSAT.mem_SharpP

/-! ### The `2-CNF` clause-weight gadget (original construction) -/

/-- Auxiliary clause-indicator variable index for clause `i` at weight parameter `r`. -/
@[expose] def zVar (r i : ℕ) : ℕ :=
  2 * (i * (r + 1)) + 1

/-- Auxiliary chain variable index `(i, j)` (`j < r - 1`) at weight parameter `r`. -/
@[expose] def uVar (r i j : ℕ) : ℕ :=
  2 * (i * (r + 1) + j + 1) + 1

/-- Width-`2` tautology clauses ensuring every occurring variable `v` of `φ` appears at `2 * v`. -/
@[expose] def clauseWeightVarTauts (φ : CNF ℕ) : CNF ℕ :=
  φ.distinctVars.map fun v => [(2 * v, true), (2 * v, false)]

/-- Weight gadget for clause `(c, i)` at parameter `r`: forces `zVar r i = false` if `c` holds,
and otherwise permits `r + 1` extensions of `(zVar r i, uVar r i 0, …, uVar r i (r - 2))`. -/
@[expose] def clauseWeightGadget (r : ℕ) (ci : Clause ℕ × ℕ) : CNF ℕ :=
  let c := ci.1
  let i := ci.2
  let litClauses : CNF ℕ := c.map fun l => [(zVar r i, false), (2 * l.1, !l.2)]
  let auxClauses : CNF ℕ :=
    if r = 0 then [[(zVar r i, false)]]
    else if r = 1 then [[(zVar r i, true), (zVar r i, false)]]
    else
      [[(zVar r i, true), (zVar r i, false)], [(zVar r i, true), (uVar r i 0, false)]] ++
        (List.range (r - 2)).map fun j => [(uVar r i j, true), (uVar r i (j + 1), false)]
  litClauses ++ auxClauses

/-- The clause-weight `2-CNF` formula at interpolation parameter `r : ℕ`. -/
@[expose] def clauseWeightTwoSAT (φ : CNF ℕ) (r : ℕ) : CNF ℕ :=
  clauseWeightVarTauts φ ++ (φ.zipIdx.flatMap (clauseWeightGadget r))

/-- Every clause of `clauseWeightTwoSAT φ r` has length at most `2`. -/
theorem length_clause_clauseWeightTwoSAT_le (φ : CNF ℕ) (r : ℕ) {c : Clause ℕ}
    (hc : c ∈ clauseWeightTwoSAT φ r) : c.length ≤ 2 := by
  simp only [clauseWeightTwoSAT, clauseWeightVarTauts, clauseWeightGadget, List.mem_append,
    List.mem_flatMap, List.mem_map] at hc
  rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, ⟨_, _, rfl⟩ | hc⟩ <;> try exact le_rfl
  split_ifs at hc <;>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc
  · simp [hc]
  · simp [hc]
  · rcases hc with (rfl | rfl) | ⟨_, _, rfl⟩ <;> exact le_rfl

/-- `SharpTwoSAT` agrees with `CNF.modelCount` on `clauseWeightTwoSAT φ r`, whose clauses all have
length at most `2`. -/
theorem SharpTwoSAT_clauseWeightTwoSAT (φ : CNF ℕ) (r : ℕ) :
    SharpTwoSAT (clauseWeightTwoSAT φ r) = (clauseWeightTwoSAT φ r).modelCount := by
  rw [SharpTwoSAT, ite_eq_left (List.all_eq_true.mpr fun _ hc =>
    decide_eq_true (length_clause_clauseWeightTwoSAT_le φ r hc))]

/-- Decoding of an odd auxiliary index `2 * (i * (r + 1) + k) + 1` with `k ≤ r`. -/
private theorem auxVar_decode {r i k w : ℕ} (hk : k < r + 1)
    (hw : w = 2 * (i * (r + 1) + k) + 1) :
    w % 2 ≠ 0 ∧ (w - 1) / 2 / (r + 1) = i ∧ (w - 1) / 2 % (r + 1) = k :=
  ⟨by omega, (Nat.div_mod_unique (by omega)).mpr ⟨by rw [Nat.mul_comm]; omega, hk⟩⟩

private theorem mem_vars_clauseWeightTwoSAT (φ : CNF ℕ) (r w : ℕ) :
    w ∈ (clauseWeightTwoSAT φ r).vars ↔
      (∃ v ∈ φ.vars, w = 2 * v) ∨
        ∃ i < φ.length, ∃ k < r - 1 + 1, w = 2 * (i * (r + 1) + k) + 1 := by
  simp only [clauseWeightTwoSAT, clauseWeightVarTauts, clauseWeightGadget, CNF.vars,
    List.mem_map, List.mem_flatten, List.mem_append, List.mem_flatMap, CNF.mem_distinctVars]
  constructor
  · rintro ⟨l, ⟨c, ⟨v, hv, rfl⟩ | ⟨⟨cl, i⟩, hci, hc⟩, hl⟩, rfl⟩
    · rcases (by simpa using hl : l = _ ∨ l = _) with rfl | rfl <;> exact .inl ⟨v, hv, rfl⟩
    · have hget := List.mem_zipIdx_iff_getElem?.mp hci
      have hi : i < φ.length := (List.getElem?_eq_some_iff.mp hget).1
      rcases hc with ⟨lit, hlit, rfl⟩ | hc
      · rcases (by simpa using hl : l = _ ∨ l = _) with rfl | rfl
        · exact .inr ⟨i, hi, 0, Nat.succ_pos _, rfl⟩
        · exact .inl ⟨lit.1, ⟨lit, ⟨cl, List.mem_of_getElem? hget, hlit⟩, rfl⟩, rfl⟩
      · refine .inr ⟨i, hi, ?_⟩
        split_ifs at hc <;>
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range] at hc
        · exact ⟨0, Nat.succ_pos _, by rw [hc, List.mem_singleton] at hl; simp [hl, zVar]⟩
        · rcases (by simpa [hc] using hl : l = _ ∨ l = _) with rfl | rfl <;>
            exact ⟨0, Nat.succ_pos _, rfl⟩
        · rcases hc with (rfl | rfl) | ⟨j, hj, rfl⟩ <;>
            rcases (by simpa using hl : l = _ ∨ l = _) with rfl | rfl
          all_goals first | exact ⟨0, Nat.succ_pos _, rfl⟩ | exact ⟨1, by omega, rfl⟩ |
            exact ⟨j + 1, by omega, rfl⟩ | exact ⟨j + 2, by omega, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨i, hi, k, hk, rfl⟩)
    · exact ⟨(2 * v, true), ⟨_, .inl ⟨v, hv, rfl⟩, by simp⟩, rfl⟩
    · have hzi : (φ[i], i) ∈ φ.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩)
      rcases k with _ | _ | j
      · by_cases hr0 : r = 0
        · exact ⟨(zVar r i, false), ⟨[(zVar r i, false)],
            .inr ⟨(φ[i], i), hzi, .inr (by simp [hr0])⟩, by simp⟩, by simp [zVar]⟩
        · exact ⟨(zVar r i, false), ⟨[(zVar r i, true), (zVar r i, false)],
            .inr ⟨(φ[i], i), hzi, .inr (by split_ifs <;> simp)⟩, by simp⟩, by simp [zVar]⟩
      · exact ⟨(uVar r i 0, false), ⟨[(zVar r i, true), (uVar r i 0, false)],
          .inr ⟨(φ[i], i), hzi, .inr (by simp [show r ≠ 0 by omega, show r ≠ 1 by omega])⟩,
          by simp⟩, by simp [uVar]⟩
      · exact ⟨(uVar r i (j + 1), false), ⟨[(uVar r i j, true), (uVar r i (j + 1), false)],
          .inr ⟨(φ[i], i), hzi, .inr (by
            simp only [show r ≠ 0 by omega, ↓reduceIte, show r ≠ 1 by omega, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range]
            exact .inr ⟨j, by omega, rfl⟩)⟩,
          by simp⟩, by simp [uVar, Nat.add_assoc]⟩

/-- Number of occurring variables of `clauseWeightTwoSAT φ r` is at most
`φ.vars.length + φ.length * (r + 1)`. -/
theorem numVars_clauseWeightTwoSAT_le (φ : CNF ℕ) (r : ℕ) :
    (clauseWeightTwoSAT φ r).numVars ≤ φ.vars.length + φ.length * (r + 1) := by
  calc (clauseWeightTwoSAT φ r).numVars
      ≤ (φ.vars.toFinset.image (2 * ·)).card +
        ∑ i ∈ Finset.range φ.length,
          ((Finset.range (r - 1 + 1)).image fun k => 2 * (i * (r + 1) + k) + 1).card :=
        (Finset.card_le_card fun w hw => by
          simp only [List.mem_toFinset, mem_vars_clauseWeightTwoSAT, Finset.mem_union,
            Finset.mem_image, Finset.mem_biUnion, Finset.mem_range] at hw ⊢
          exact hw.imp (fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩)
            fun ⟨i, hi, k, hk, h⟩ => ⟨i, hi, k, hk, h.symm⟩).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    _ ≤ φ.vars.length + ∑ _ ∈ Finset.range φ.length, (r + 1) :=
        Nat.add_le_add (Finset.card_image_le.trans (List.toFinset_card_le _))
          (Finset.sum_le_sum fun _ _ =>
            Finset.card_image_le.trans (by rw [Finset.card_range]; omega))
    _ = φ.vars.length + φ.length * (r + 1) := by simp

/-- Binary size bound for `SharpTwoSAT (clauseWeightTwoSAT φ r)` whenever `r ≤ φ.length`. -/
theorem size_SharpTwoSAT_clauseWeightTwoSAT_le {φ : CNF ℕ} {r : ℕ} (hr : r ≤ φ.length) :
    (SharpTwoSAT (clauseWeightTwoSAT φ r)).size ≤
      φ.vars.length + φ.length * (φ.length + 1) + 1 := by
  refine Nat.size_le.mpr ?_
  rw [SharpTwoSAT_clauseWeightTwoSAT]
  refine (CNF.modelCount_le_two_pow_numVars _).trans_lt (Nat.pow_lt_pow_right (by omega) ?_)
  have := numVars_clauseWeightTwoSAT_le φ r
  have := Nat.mul_le_mul_left φ.length (show r + 1 ≤ φ.length + 1 by omega)
  omega

/-! ### Exact fibre counting and monotone Boolean chain cardinality -/

private def clauseAuxPred (r : ℕ) (sat : Bool) (a : Fin (r - 1 + 1) → Bool) : Prop :=
  (a 0 = true → r ≠ 0 ∧ sat = false) ∧ Antitone a

private noncomputable instance (r : ℕ) (sat : Bool) : DecidablePred (clauseAuxPred r sat) := by
  classical
  exact Classical.decPred _

private def clauseAuxTopIndex {r : ℕ} (hr0 : r ≠ 0) : {k : Fin (r + 1) // k.val = r} :=
  ⟨Fin.succ ⟨r - 1, by omega⟩, by simp [Fin.succ]; omega⟩

private theorem card_clauseAuxPred (r : ℕ) (sat : Bool) :
    Fintype.card {a : Fin (r - 1 + 1) → Bool // clauseAuxPred r sat a} =
      if sat then 1 else r + 1 := by
  classical
  by_cases huniq : sat = true ∨ r = 0
  · have h1 : Fintype.card {a : Fin (r - 1 + 1) → Bool // clauseAuxPred r sat a} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => false, ⟨by simp, fun _ _ _ => le_rfl⟩⟩,
        fun ⟨a, ha0, hant⟩ => Subtype.ext (funext fun i => le_antisymm
          ((hant (Fin.zero_le i)).trans_eq (by cases h : a 0 <;> simp_all)) (Bool.false_le _))⟩
    rcases huniq with rfl | rfl <;> simp [h1]
  · obtain ⟨hsat, hr0⟩ := not_or.mp huniq
    have hsatf : sat = false := Bool.eq_false_iff.mpr hsat
    let f : Fin (r + 1) → {a : Fin (r - 1 + 1) → Bool // clauseAuxPred r sat a} := fun k =>
      ⟨fun i => decide (i.val < k.val), ⟨fun _ => ⟨hr0, hsatf⟩, fun _ j hij => by
        by_cases hj : j.val < k.val <;> simp [hj, Nat.lt_of_le_of_lt hij]⟩⟩
    have hf : Function.Bijective f := ⟨fun k₁ k₂ h => by
        by_contra hne
        have hlt : ∀ a b : Fin (r + 1), a.val < b.val → f a ≠ f b := fun a b hab heq => by
          simpa [f, hab] using congrFun (congrArg Subtype.val heq) ⟨a.val, by omega⟩
        exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (fun h1 => hlt _ _ h1 h)
          (fun h2 => hlt _ _ h2 h.symm),
      fun ⟨a, _, hant⟩ => by
        by_cases hex : ∃ j, ∃ hj : j < r - 1 + 1, a ⟨j, hj⟩ = false
        · let m := Nat.find hex
          obtain ⟨hm, ham⟩ := Nat.find_spec hex
          refine ⟨⟨m, by omega⟩, Subtype.ext (funext fun i => ?_)⟩
          by_cases him : i.val < m
          · simp [f, him, Bool.eq_true_of_not_eq_false fun h => Nat.find_min hex him ⟨i.isLt, h⟩]
          · have hai : a i = false := le_antisymm
              ((hant (show (⟨m, hm⟩ : Fin _) ≤ i from Fin.mk_le_mk.mpr (by omega))).trans_eq ham)
              (Bool.false_le _)
            simp [f, him, hai]
        · push Not at hex
          exact ⟨(clauseAuxTopIndex hr0).val, Subtype.ext (funext fun i => by
            simp [f, (clauseAuxTopIndex hr0).property, show i.val < r by omega,
              Bool.eq_true_of_not_eq_false (hex i.val i.isLt)])⟩⟩
    rw [← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_fin, hsatf]
    rfl

private theorem clauseWeightVarEquiv_even_mem {φ : CNF ℕ} {r : ℕ}
    {w : (clauseWeightTwoSAT φ r).vars.toFinset} (hev : w.val % 2 = 0) :
    w.val / 2 ∈ φ.vars.toFinset := by
  rcases (mem_vars_clauseWeightTwoSAT φ r w.val).mp (List.mem_toFinset.mp w.property) with
    ⟨v, hv, hw⟩ | ⟨_, _, _, _, hw⟩
  · exact (show w.val / 2 = v by omega) ▸ List.mem_toFinset.mpr hv
  · omega

private theorem clauseWeightVarEquiv_odd_idx {φ : CNF ℕ} {r : ℕ}
    {w : (clauseWeightTwoSAT φ r).vars.toFinset} (hodd : ¬ w.val % 2 = 0) :
    (w.val - 1) / 2 / (r + 1) < φ.length ∧ (w.val - 1) / 2 % (r + 1) < r - 1 + 1 := by
  rcases (mem_vars_clauseWeightTwoSAT φ r w.val).mp (List.mem_toFinset.mp w.property) with
    ⟨_, _, hw⟩ | ⟨i, hi, k, hk, hw⟩
  · omega
  · obtain ⟨_, hdiv, hmod⟩ := auxVar_decode (by omega) hw
    exact ⟨hdiv ▸ hi, hmod ▸ hk⟩

private abbrev clauseWeightVarToFun (φ : CNF ℕ) (r : ℕ)
    (τ : (clauseWeightTwoSAT φ r).vars.toFinset → Bool) :
    (φ.vars.toFinset → Bool) × (Fin φ.length → Fin (r - 1 + 1) → Bool) :=
  (fun v => τ ⟨2 * v.val, List.mem_toFinset.mpr
      ((mem_vars_clauseWeightTwoSAT φ r _).mpr
        (Or.inl ⟨v.val, List.mem_toFinset.mp v.property, rfl⟩))⟩,
    fun i k => τ ⟨2 * (i.val * (r + 1) + k.val) + 1, List.mem_toFinset.mpr
      ((mem_vars_clauseWeightTwoSAT φ r _).mpr
        (Or.inr ⟨i.val, i.isLt, k.val, k.isLt, rfl⟩))⟩)

private abbrev clauseWeightVarInvFun (φ : CNF ℕ) (r : ℕ)
    (p : (φ.vars.toFinset → Bool) × (Fin φ.length → Fin (r - 1 + 1) → Bool))
    (w : (clauseWeightTwoSAT φ r).vars.toFinset) : Bool :=
  if hev : w.val % 2 = 0 then
    p.1 ⟨w.val / 2, clauseWeightVarEquiv_even_mem hev⟩
  else
    let h := clauseWeightVarEquiv_odd_idx hev
    p.2 ⟨(w.val - 1) / 2 / (r + 1), h.1⟩ ⟨(w.val - 1) / 2 % (r + 1), h.2⟩

private theorem clauseWeightVarEquiv_left_inv (φ : CNF ℕ) (r : ℕ)
    (τ : (clauseWeightTwoSAT φ r).vars.toFinset → Bool) :
    clauseWeightVarInvFun φ r (clauseWeightVarToFun φ r τ) = τ := by
  ext w
  dsimp only [clauseWeightVarInvFun, clauseWeightVarToFun]
  rcases (mem_vars_clauseWeightTwoSAT φ r w.val).mp (List.mem_toFinset.mp w.property) with
    ⟨v, _, hw⟩ | ⟨i, _, k, hk, hw⟩
  · simp only [show w.val % 2 = 0 by omega, ↓reduceDIte]
    exact congrArg τ (Subtype.ext (by dsimp only; omega))
  · obtain ⟨hodd, hdiv, hmod⟩ := auxVar_decode (by omega) hw
    simp only [hodd, ↓reduceDIte]
    exact congrArg τ (Subtype.ext (by simpa [hdiv, hmod] using hw.symm))

private theorem clauseWeightVarEquiv_right_inv (φ : CNF ℕ) (r : ℕ)
    (p : (φ.vars.toFinset → Bool) × (Fin φ.length → Fin (r - 1 + 1) → Bool)) :
    clauseWeightVarToFun φ r (clauseWeightVarInvFun φ r p) = p := by
  refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun k => ?_)
  · dsimp only [clauseWeightVarToFun, clauseWeightVarInvFun]
    simp only [show (2 * x.val) % 2 = 0 by omega, ↓reduceDIte]
    exact congrArg p.1 (Subtype.ext (by dsimp only; omega))
  · dsimp only [clauseWeightVarToFun, clauseWeightVarInvFun]
    obtain ⟨hodd, hdiv, hmod⟩ := auxVar_decode (r := r) (i := i.val) (k := k.val) (by omega) rfl
    simp only [hodd, ↓reduceDIte]
    exact congr (congrArg p.2 (Fin.ext hdiv)) (Fin.ext hmod)

private def clauseWeightVarEquiv (φ : CNF ℕ) (r : ℕ) :
    ((clauseWeightTwoSAT φ r).vars.toFinset → Bool) ≃
      (φ.vars.toFinset → Bool) × (Fin φ.length → Fin (r - 1 + 1) → Bool) where
  toFun := clauseWeightVarToFun φ r
  invFun := clauseWeightVarInvFun φ r
  left_inv := clauseWeightVarEquiv_left_inv φ r
  right_inv := clauseWeightVarEquiv_right_inv φ r

private theorem eval_clauseWeightTwoSAT_iff (φ : CNF ℕ) (r : ℕ)
    (τ : (clauseWeightTwoSAT φ r).vars.toFinset → Bool) :
    (clauseWeightTwoSAT φ r).eval
        (fun w => if hw : w ∈ (clauseWeightTwoSAT φ r).vars.toFinset then τ ⟨w, hw⟩ else false) =
        true ↔
      ∀ i : Fin φ.length, clauseAuxPred r
        (φ[i].eval fun v => if hv : v ∈ φ.vars.toFinset then
          (clauseWeightVarEquiv φ r τ).1 ⟨v, hv⟩ else false)
        ((clauseWeightVarEquiv φ r τ).2 i) := by
  let τExt (w : ℕ) : Bool :=
    if hw : w ∈ (clauseWeightTwoSAT φ r).vars.toFinset then τ ⟨w, hw⟩ else false
  let p := clauseWeightVarEquiv φ r τ
  let σExt (v : ℕ) : Bool := if hv : v ∈ φ.vars.toFinset then p.1 ⟨v, hv⟩ else false
  change (clauseWeightTwoSAT φ r).eval τExt = true ↔
    ∀ i : Fin φ.length, clauseAuxPred r (φ[i].eval σExt) (p.2 i)
  have hσEq : ∀ v ∈ φ.vars, τExt (2 * v) = σExt v := fun v hv => by
    simp only [τExt, σExt, List.mem_toFinset.mpr hv, List.mem_toFinset.mpr
      ((mem_vars_clauseWeightTwoSAT φ r _).mpr (.inl ⟨v, hv, rfl⟩)), ↓reduceDIte,
      p, clauseWeightVarEquiv, Equiv.coe_fn_mk]
  have hauxEq (i : Fin φ.length) (k : Fin (r - 1 + 1)) :
      τExt (2 * (i.val * (r + 1) + k.val) + 1) = p.2 i k := by
    simp only [τExt, List.mem_toFinset.mpr ((mem_vars_clauseWeightTwoSAT φ r _).mpr
      (.inr ⟨i.val, i.isLt, k.val, k.isLt, rfl⟩)), ↓reduceDIte,
      p, clauseWeightVarEquiv, Equiv.coe_fn_mk]
  have htaut : (clauseWeightVarTauts φ).eval τExt = true :=
    (CNF.eval_eq_true_iff ..).mpr fun _ hc => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      cases τExt (2 * v) <;> simp [Clause.eval, Literal.eval]
  rw [clauseWeightTwoSAT, CNF.eval_append, Bool.and_eq_true, iff_true_intro htaut, true_and,
    CNF.eval_flatMap_eq_true_iff]
  have hzip : (∀ ci ∈ φ.zipIdx, (clauseWeightGadget r ci).eval τExt = true) ↔
      ∀ i : Fin φ.length, (clauseWeightGadget r (φ[i], i.val)).eval τExt = true :=
    ⟨fun h i =>
      h _ (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨i.isLt, rfl⟩)),
     fun h ci hci =>
      let ⟨hi, hce⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hci)
      (show (φ[ci.2], ci.2) = ci from Prod.ext hce rfl) ▸ h ⟨ci.2, hi⟩⟩
  rw [hzip]
  refine forall_congr' fun i => ?_
  have hz : τExt (zVar r i.val) = p.2 i 0 := hauxEq i 0
  have hu : ∀ j (hj : j < r - 1), τExt (uVar r i.val j) = p.2 i ⟨j + 1, by omega⟩ :=
    fun j hj => hauxEq i ⟨j + 1, by omega⟩
  have hlit : CNF.eval τExt (φ[i].map fun l => [(zVar r i.val, false), (2 * l.1, !l.2)]) = true ↔
      (p.2 i 0 = true → φ[i].eval σExt = false) := by
    simp only [CNF.eval_eq_true_iff, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
      Bool.or_eq_true, Literal.eval, beq_iff_eq, hz, Clause.eval_eq_false_iff]
    have hmem : ∀ l ∈ φ[i], τExt (2 * l.1) = σExt l.1 := fun l hl =>
      hσEq l.1 (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨φ[i], List.getElem_mem .., hl⟩, rfl⟩)
    cases p.2 i 0 <;> simp +contextual [hmem]
  have hant : Antitone (p.2 i) ↔ ∀ j (hj : j + 1 < r - 1 + 1),
      p.2 i ⟨j + 1, hj⟩ ≤ p.2 i ⟨j, by omega⟩ :=
    ⟨fun h _ _ => h (Fin.mk_le_mk.mpr (Nat.le_succ _)), fun h ⟨x, hx⟩ ⟨y, hy⟩ hxy =>
      Nat.le_induction (motive := fun y _ => ∀ hy : y < r - 1 + 1, p.2 i ⟨y, hy⟩ ≤ p.2 i ⟨x, hx⟩)
        (fun _ => le_rfl) (fun y _ ih hy' => (h y hy').trans (ih (by omega))) y hxy hy⟩
  rw [clauseWeightGadget, CNF.eval_append, Bool.and_eq_true, hlit, clauseAuxPred, hant]
  dsimp only
  split_ifs with hr0 hr1
  · subst hr0
    cases h0 : p.2 i 0 <;> simp [Clause.eval, Literal.eval, hz, h0]
  · subst hr1
    cases h0 : p.2 i 0 <;> simp [Clause.eval, Literal.eval, hz, h0]
  · have himp : ∀ a b : Bool, (a = true ∨ b = false) ↔ b ≤ a := by decide
    have ht : ∀ b : Bool, b = true ∨ b = false := by decide
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
      CNF.eval_eq_true_iff, List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_true,
      Literal.eval, beq_iff_eq, hz, hr0, ne_eq, not_false_eq_true, true_and, ht, himp]
    refine and_congr_right fun _ => ⟨fun ⟨h0, hst⟩ j hj => ?_, fun h => ⟨?_, fun j hj => ?_⟩⟩
    · rcases j with _ | j
      · simpa [hu 0 (by omega)] using h0
      · simpa [hu j (by omega), hu (j + 1) (by omega)] using hst j (by omega)
    · simpa [hu 0 (by omega)] using h 0 (by omega)
    · simpa [hu j (by omega), hu (j + 1) (by omega)] using h (j + 1) (by omega)

/-- **Exact model count of the clause-weight `2-CNF` formula**: `clauseWeightTwoSAT φ r` has
`∑ σ : φ.vars.toFinset → Bool, (r + 1) ^ φ.countUnsat ext(σ)` models, where `ext(σ)` extends `σ` by
`false` outside the variables of `φ`. -/
theorem modelCount_clauseWeightTwoSAT (φ : CNF ℕ) (r : ℕ) :
    (clauseWeightTwoSAT φ r).modelCount =
      ∑ σ : φ.vars.toFinset → Bool,
        (r + 1) ^ (φ.countUnsat
          fun v => if hv : v ∈ φ.vars.toFinset then σ ⟨v, hv⟩ else false) := by
  classical
  rw [← CNF.modelCountOn_vars, CNF.modelCountOn, ← Fintype.card_coe,
    Fintype.card_congr ((Equiv.subtypeEquivRight fun _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]).trans <|
      (Equiv.subtypeEquiv (clauseWeightVarEquiv φ r) (eval_clauseWeightTwoSAT_iff φ r)).trans <|
      (Equiv.subtypeProdEquivSigmaSubtype fun σ aux => ∀ i : Fin φ.length, clauseAuxPred r
        (φ[i].eval fun v => if hv : v ∈ φ.vars.toFinset then σ ⟨v, hv⟩ else false) (aux i)).trans <|
      Equiv.sigmaCongrRight fun _ => Equiv.subtypePiEquivPi), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.card_pi, Finset.prod_congr rfl fun i _ => by convert card_clauseAuxPred r _,
    Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, CNF.countUnsat_eq_card]
  exact congrArg ((r + 1) ^ ·) (congrArg Finset.card
    (Finset.filter_congr fun _ _ => eq_iff_iff.mp (Bool.not_eq_true _)))

/-! ### Binomial finite-difference interpolation over `ℤ` and `ℕ` -/

/-- Exact integer finite-difference identity recovering `SharpSAT φ` from the `2-CNF` counts
`SharpTwoSAT (clauseWeightTwoSAT φ r)` for `r = 0, …, φ.length`. -/
theorem SharpSAT_eq_clauseWeight_sum_int (φ : CNF ℕ) :
    (SharpSAT φ : ℤ) =
      ∑ r ∈ Finset.range (φ.length + 1),
        (-1 : ℤ) ^ r * ((φ.length + 1).choose (r + 1) : ℤ) *
          (SharpTwoSAT (clauseWeightTwoSAT φ r) : ℤ) := by
  classical
  let P : Polynomial ℤ :=
    ∑ σ : φ.vars.toFinset → Bool,
      Polynomial.X ^ (φ.countUnsat fun v => if hv : v ∈ φ.vars.toFinset then σ ⟨v, hv⟩ else false)
  have hevalP (x : ℤ) : P.eval x = ∑ σ : φ.vars.toFinset → Bool,
      x ^ (φ.countUnsat fun v => if hv : v ∈ φ.vars.toFinset then σ ⟨v, hv⟩ else false) := by
    rw [show P = _ from rfl, ← Polynomial.coe_evalRingHom, map_sum]
    simp [Polynomial.eval_pow, Polynomial.eval_X]
  have hP0 : P.eval 0 = (SharpSAT φ : ℤ) := by
    rw [SharpSAT, ← CNF.modelCountOn_vars, CNF.modelCountOn, hevalP 0, Finset.card_filter,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [← CNF.countUnsat_eq_zero_iff]
    cases φ.countUnsat _ <;> simp
  rw [← hP0, Polynomial.eval_zero_eq_sum_neg_one_pow_choose_eval_succ
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ =>
      (Polynomial.natDegree_X_pow_le _).trans (CNF.countUnsat_le_length _ _))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [SharpTwoSAT_clauseWeightTwoSAT, modelCount_clauseWeightTwoSAT, hevalP ((r : ℤ) + 1)]
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

/-- Pure nonnegative combination recovering `SharpSAT φ` from the list of `r = 0..φ.length`
answers `[SharpTwoSAT (clauseWeightTwoSAT φ 0), …, SharpTwoSAT (clauseWeightTwoSAT φ φ.length)]`. -/
@[expose] def clauseWeightCombine (p : CNF ℕ × List ℕ) : ℕ :=
  let m := p.1.length
  let posSum := ((p.2.zipIdx).map fun x =>
    if !x.2.testBit 0 then (m + 1).choose (x.2 + 1) * x.1 else 0).sum
  let negSum := ((p.2.zipIdx).map fun x =>
    if x.2.testBit 0 then (m + 1).choose (x.2 + 1) * x.1 else 0).sum
  posSum - negSum

theorem clauseWeightCombine_spec (φ : CNF ℕ) :
    clauseWeightCombine (φ, (List.range (φ.length + 1)).map fun r =>
        SharpTwoSAT (clauseWeightTwoSAT φ r)) = SharpSAT φ := by
  let vals := (List.range (φ.length + 1)).map fun r => SharpTwoSAT (clauseWeightTwoSAT φ r)
  let term (p : ℕ → Bool) : ℕ :=
    (vals.zipIdx.map fun x => if p x.2 then (φ.length + 1).choose (x.2 + 1) * x.1 else 0).sum
  have hzip : vals.zipIdx =
      (List.range (φ.length + 1)).map fun r => (SharpTwoSAT (clauseWeightTwoSAT φ r), r) :=
    List.ext_getElem (by simp [vals]) fun _ _ _ => by simp [vals]
  have hsum (p : ℕ → Bool) : (term p : ℤ) = ∑ r ∈ Finset.range (φ.length + 1),
      if p r then ((φ.length + 1).choose (r + 1) * SharpTwoSAT (clauseWeightTwoSAT φ r) : ℤ)
      else 0 := by
    dsimp only [term]
    rw [hzip, List.map_map, List.sum_map_range, Fin.sum_univ_eq_sum_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [Function.comp_apply]
    split_ifs <;> simp
  have hdiff : (term (!·.testBit 0) : ℤ) - (term (·.testBit 0) : ℤ) = (SharpSAT φ : ℤ) := by
    rw [hsum (!·.testBit 0), hsum (·.testBit 0), ← Finset.sum_sub_distrib,
      SharpSAT_eq_clauseWeight_sum_int]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
      simp [Nat.testBit_zero, hr, Odd.neg_one_pow, Nat.even_iff, Nat.odd_iff]
  change term (!·.testBit 0) - term (·.testBit 0) = SharpSAT φ
  omega

/-! ### Polynomial-time certificates and `#P`-completeness of `#2SAT` -/

@[local fun_prop]
private theorem computableInPolyTime_zVar {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a => zVar (f a) (g a)) enc encNat := by polytime [zVar]

@[local fun_prop]
private theorem computableInPolyTime_uVar {α : Type} {enc : α ↪ List Bool} {f g h : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun a => uVar (f a) (g a) (h a)) enc encNat := by polytime [uVar]

private theorem computableInPolyTime_clauseWeightTwoSAT :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => clauseWeightTwoSAT p.1 p.2)
      (encProd encCNF encUnary) encCNF := by
  have hd := SAT.computableInPolyTime_distinctVars
  have hgadget : ComputableInPolyTime (fun p : ℕ × (Clause ℕ × ℕ) => clauseWeightGadget p.1 p.2)
      (encProd encUnary (encProd (encClause encNat) encUnary)) encCNF := by
    polytime [clauseWeightGadget]
  polytime [clauseWeightTwoSAT, clauseWeightVarTauts]

/-- **`#SAT` reduces to `#2SAT` on general `2-CNF` formulas by a polynomial-time counting Turing
reduction.** The reduction queries `clauseWeightTwoSAT φ r` for `r = 0, …, φ.length`; these
formulas contain negated literals. -/
theorem countingTuringReducible_SharpSAT_SharpTwoSAT :
    CountingTuringReducible encCNF encCNF SharpSAT SharpTwoSAT := by
  have := computableInPolyTime_clauseWeightTwoSAT
  refine PolyTimeOracleProgram.of_batchNatBits
    (fun φ => (List.range (φ.length + 1)).map (clauseWeightTwoSAT φ))
    (fun φ => φ.vars.length + φ.length * (φ.length + 1) + 1) clauseWeightCombine
    (by polytime) (by polytime) (by polytime [clauseWeightCombine])
    (fun φ _ hψ => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hψ
      exact size_SharpTwoSAT_clauseWeightTwoSAT_le (by simp at hr; omega))
    (fun φ => by simpa only [List.map_map, Function.comp_def] using clauseWeightCombine_spec φ)

/-- **`#2SAT` on general `2-CNF` formulas is `#P`-complete under polynomial-time counting Turing
reductions.** This is weaker than Theorem 1 of [Valiant 1979][Valiant1979Enumeration], which
proves completeness for monotone `2-CNF` formulas: the hardness reduction used here queries
formulas with negated literals. -/
theorem SharpTwoSAT_countingTuringComplete :
    CountingTuringComplete encCNF SharpTwoSAT :=
  And.intro SharpTwoSAT.mem_SharpP
    (CookLevin.SharpSAT_sharpPHard.trans_countingTuring
      countingTuringReducible_SharpSAT_SharpTwoSAT)

/-- If `#2SAT` is computable in polynomial time (`FP`), then `SAT ∈ P`. -/
theorem SharpTwoSAT_polyTime_implies_SAT_mem_P
    (h : ComputableInPolyTime SharpTwoSAT encCNF encNat) :
    SAT ∈ P encCNF := by
  have hSS : ComputableInPolyTime SharpSAT encCNF encNat :=
    countingTuringReducible_SharpSAT_SharpTwoSAT.computableInPolyTime_of_decoder cnfDecoder h
  refine ⟨fun φ => decide (0 < SharpSAT φ), by polytime, fun φ => ?_⟩
  rw [decide_eq_true_eq, SharpSAT, CNF.modelCount_pos_iff]
  rfl

/-- If `#2SAT` is computable in polynomial time (`FP`), then `P = NP`. -/
theorem SharpTwoSAT_polyTime_implies_P_eq_NP
    (h : ComputableInPolyTime SharpTwoSAT encCNF encNat)
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  Ladner.P_eq_NP_of_SAT_mem_P (SharpTwoSAT_polyTime_implies_SAT_mem_P h) enc

end Cslib.Complexity
