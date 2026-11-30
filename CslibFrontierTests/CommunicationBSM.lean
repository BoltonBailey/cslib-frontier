/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Communication.BSM.Computability
import CslibFrontier.Computability.Communication.BSM.PolynomialDegree
import Mathlib.Data.ZMod.Basic

/-!
# Ordinary-import client and boundary tests for Bounded Simultaneous Messages (BSM)

Exercises the public API of `Cslib.Communication.BSM` under ordinary module imports (no
`import all`), including:
* positive witnesses for `BSMComputable` (equality in RE) and `PolyBSMProtocol` (`AND_n` over
  `ZMod 2` with `m = 1`, `d = 2`, from Section 4 of [BogdanovEtAl2023]);
* negative/boundary checks (`¬ BSMComputable (fun _ => 0)` for equality; emptiness of
  `PolyBSMProtocol F 0 d equality` for `n = 1` and the resulting `polyBSMDeg = 0` fallback);
* client checks of `BSMComputable.compl`, `bsmComputable_of_re`, `bsmComputable_of_coRE`,
  `polyBSMDeg_le_maxPolyBSMDeg` (including over `ℕ` and at `m < n`),
  `maxPolyBSMDeg_le_twelve_mul_div_logb`, `two_pow_le_of_polyBSMProtocol_equality`,
  `div_logb_le_polyBSMDeg_equality`, and `maxPolyBSMDeg_poly_isTheta`.
-/

namespace CslibFrontierTests.CommunicationBSM

open Cslib.Communication Cslib.Communication.BSM Cslib.BitString

/-- Positive witness: the equality language `{(x, x)}` is recursively enumerable and hence
BSM-computable with message size `2 * n + 1`. -/
example : BSMComputable (fun n => 2 * n + 1) {p : List Bool × List Bool | p.fst = p.snd} := by
  refine bsmComputable_of_re ?_
  have hprim : PrimrecPred (fun p : List Bool × List Bool => p.fst = p.snd) :=
    Primrec.eq.comp Primrec.fst Primrec.snd
  exact hprim.computablePred.to_re

/-- Complement and co-RE client checks: the disequality language `{(x, y) | x ≠ y}` is
BSM-computable with message size `2 * n + 1`, via both `BSMComputable.compl` and
`bsmComputable_of_coRE`. -/
example : BSMComputable (fun n => 2 * n + 1) {p : List Bool × List Bool | p.fst ≠ p.snd} := by
  have heq : BSMComputable (fun n => 2 * n + 1) {p : List Bool × List Bool | p.fst = p.snd} :=
    bsmComputable_of_re (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred.to_re
  exact heq.compl

example : BSMComputable (fun n => 2 * n + 1) {p : List Bool × List Bool | p.fst ≠ p.snd} := by
  refine bsmComputable_of_coRE ?_
  have hprim : PrimrecPred (fun p : List Bool × List Bool => p.fst = p.snd) :=
    Primrec.eq.comp Primrec.fst Primrec.snd
  simpa [Set.compl_ofPred] using hprim.computablePred.to_re

/-- Negative boundary check: equality is not BSM-computable with `0`-bit messages, since Alice and
Bob must send `[]` on every input. -/
example : ¬ BSMComputable (fun _ => 0) {p : List Bool × List Bool | p.fst = p.snd} := by
  rintro ⟨alice, bob, carol, ha, hb, _, hcorr⟩
  have ha0 : alice [false] = [] := List.eq_nil_of_length_eq_zero (ha [false])
  have hb0 : bob [false] = [] := List.eq_nil_of_length_eq_zero (hb [false])
  have hb1 : bob [true] = [] := List.eq_nil_of_length_eq_zero (hb [true])
  obtain ⟨b0, hb0_mem, hb0_iff⟩ := hcorr [false] [false]
  obtain ⟨b1, hb1_mem, hb1_iff⟩ := hcorr [false] [true]
  rw [ha0, hb0] at hb0_mem
  rw [ha0, hb1] at hb1_mem
  have hbeq : b0 = b1 := Part.mem_unique hb0_mem hb1_mem
  have ht : b0 = true := hb0_iff.mpr rfl
  have hf : b1 ≠ true := fun h => by
    have hEq : ([false] : List Bool) = [true] := hb1_iff.mp h
    cases hEq
  exact hf (hbeq ▸ ht)

/-- Positive witness ([BogdanovEtAl2023], §4): over `ZMod 2`, `AND_n`
(`x_1 · ... · x_n · y_1 · ... · y_n`) has a `1`-bit polynomial BSM protocol of degree `2`. -/
example (n : ℕ) :
    Nonempty (PolyBSMProtocol (ZMod 2) 1 2
      (fun x y : Fin n → Bool =>
        decide (∀ i, x i = true) && decide (∀ j, y j = true))) := by
  refine ⟨⟨fun x _ => decide (∀ i, x i = true), fun y _ => decide (∀ j, y j = true),
    MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0), ?_, ?_⟩⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  · intro x y
    simp only [map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    cases decide (∀ i, x i = true) <;> cases decide (∀ j, y j = true) <;> simp [bitVal]

/-- Negative boundary check: over any field `F`, no `0`-bit polynomial BSM protocol of any degree
`d` computes `1`-bit equality, and `polyBSMDeg` falls back to `0` (`Nat.sInf_empty`). -/
example (F : Type*) [Field F] (d : ℕ) :
    IsEmpty (PolyBSMProtocol F 0 d (equality (X := Fin 1 → Bool))) :=
  ⟨fun P => by
    have h := two_pow_le_of_polyBSMProtocol_equality P
    simp at h⟩

example (F : Type*) [Field F] :
    polyBSMDeg F 0 (equality (X := Fin 1 → Bool)) = 0 := by
  have hempty : {d : ℕ | Nonempty (PolyBSMProtocol F 0 d (equality (X := Fin 1 → Bool)))} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_nonempty_iff]
    exact ⟨fun P => by
      have h := two_pow_le_of_polyBSMProtocol_equality P
      simp at h⟩
  simp [polyBSMDeg, hempty]

/-- Ordinary-import client checks of the generalized `polyBSMDeg_le_maxPolyBSMDeg` (over a
commutative semiring `ℕ` and without `n ≤ m`) and the main polynomial-degree bounds. -/
example (f : (Fin 3 → Bool) → (Fin 3 → Bool) → Bool) :
    polyBSMDeg ℕ 1 f ≤ maxPolyBSMDeg ℕ 3 1 :=
  polyBSMDeg_le_maxPolyBSMDeg ℕ f

example : (maxPolyBSMDeg (ZMod 2) 3 5 : ℝ) ≤ 12 * (3 : ℝ) / Real.logb 2 ((5 : ℝ) / (3 : ℝ)) := by
  simpa using maxPolyBSMDeg_le_twelve_mul_div_logb (ZMod 2) (n := 3) (m := 5)
    (by decide) (by decide) (by decide)

example (F : Type*) [Field F] : (3 : ℝ) / Real.logb 2 ((5 : ℝ) + 1) ≤
    (polyBSMDeg F 5 (equality (X := Fin 3 → Bool)) : ℝ) := by
  simpa using div_logb_le_polyBSMDeg_equality F (n := 3) (m := 5) (by decide) (by decide)

example (F : Type*) [Field F] :
    (fun n : ℕ => (maxPolyBSMDeg F n ⌊(n : ℝ) ^ (2 : ℝ)⌋₊ : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) / Real.logb 2 (n : ℝ)) :=
  maxPolyBSMDeg_poly_isTheta F (by norm_num)

end CslibFrontierTests.CommunicationBSM
