/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.TagEnergy
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Lifting.Representatives
import CslibFrontier.Computability.Communication.Lifting.PromiseSeeds
import CslibFrontier.Computability.Communication.Lifting.PromiseBudget
import CslibFrontier.Foundations.Data.Finset.Expect.Bounds
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Encoding three bits in four while preserving the outside rows

A selector leaves one free bit per chosen coordinate. The other three bits
encode the address after an XOR shift. The same seed controls both the density
on long paths and the smoothed influences at stopping nodes. At a stopping
node, every outside row of positive weight extends to a representative with
the required three bits at every chosen coordinate.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

private abbrev TripleRows (ι : Type*) (j : ℕ) := Finset ((ι × Fin 4 → Bool) × Fin (2 ^ j))

private def combine (I : Finset ι) (a x : ι × Fin 4 → Bool) (p : ι × Fin 4) : Bool :=
  if p.1 ∈ I then a p else x p

private theorem expect_combine (I : Finset ι) (f : (ι × Fin 4 → Bool) → ℝ) :
    (𝔼 a, 𝔼 x, f (combine I a x)) = 𝔼 y, f y := by
  let J : Finset (ι × Fin 4) := univ.filter fun p => p.1 ∈ I
  have heq (a x : ι × Fin 4 → Bool) : J.piecewise a x = combine I a x := by
    funext p
    simp [combine, piecewise, J]
  simpa only [heq] using Fintype.expect_expect_piecewise J f

private def pinnedTriple (I : Finset ι) (s : ι → Fin 4) : Finset (ι × Fin 4) :=
  {p | p.1 ∈ I ∧ p.2 ≠ s p.1}

private def sampleTriple (I : Finset ι) (s : ι → Fin 4) (v z : ι × Fin 4 → Bool) :=
  combine I ((tripleSelected s).piecewise v z)

private theorem sampleTriple_density (I : Finset ι) (s : ι → Fin 4) (v : ι × Fin 4 → Bool)
    (T : TripleRows ι j) :
    (𝔼 z, 𝔼 x, copyFraction T (sampleTriple I s v z x)) =
      (#(fixedRows (pinnedTriple I s) v j ∩ T) : ℝ) / #(fixedRows (pinnedTriple I s) v j) := by
  rw [← copyFraction_eq_density, ← expect_combine I
    (fun y => copyFraction T ((pinnedTriple I s).piecewise v y))]
  refine expect_congr rfl fun z _ => expect_congr rfl fun x _ => congrArg _ ?_
  funext p
  by_cases hi : p.1 ∈ I <;> by_cases hs : p.2 = s p.1 <;>
    simp [sampleTriple, pinnedTriple, piecewise, tripleSelected, combine, hi, hs]

private noncomputable def tripleMask (I : Finset ι) (b : I × Fin 3 → Bool) (s : ι → Fin 4)
    (p : ι × Fin 4) : Bool :=
  if h : p.1 ∈ I then b (⟨p.1, h⟩, Function.invFun (s p.1).succAbove p.2) else false

private theorem sampleTriple_support (I : Finset ι) (s : ι → Fin 4) (w : ι × Fin 4 → Bool)
    (b : I × Fin 3 → Bool) (T : TripleRows ι j) (x : ι × Fin 4 → Bool)
    (h : 0 < 𝔼 z, copyFraction T (sampleTriple I s (fun p => w p ^^ tripleMask I b s p) z x)) :
    ∃ a ∈ T, (∀ (i : I) (d : Fin 3), a.1 (i.val, (s i.val).succAbove d) =
        (w (i.val, (s i.val).succAbove d) ^^ b (i, d))) ∧
      ∀ i ∉ I, ∀ d, a.1 (i, d) = x (i, d) := by
  obtain ⟨z, _, hz⟩ := exists_lt_of_lt_expect univ_nonempty h
  obtain ⟨r, hr⟩ := mem_of_copyFraction_pos _ _ hz
  refine ⟨(_, r), hr, fun i d => ?_, fun i hi d => ?_⟩
  · have hinv := Function.leftInverse_invFun (Fin.succAbove_right_injective (p := s i.val)) d
    simp [sampleTriple, combine, tripleSelected, piecewise, tripleMask, hinv, Fin.succAbove_ne]
  · simp [sampleTriple, combine, hi]

/-- A common seed list represents all three-bit inputs on the chosen coordinates.
No long path captures a fraction `u` of the representatives. Each stopping set
capturing that fraction admits a low-influence weight on the outside rows, and
every row of positive weight has a compatible representative in the stopping set. -/
theorem exists_triple_rows {c : ℕ} (hc : 1 ≤ c) (hj : j = 336 * c)
    (L H : Finset (Finset ((ι × Fin 4 → Bool) × Fin (2 ^ j))))
    (hl : (L.card : ℝ) ≤ (33 / 16 : ℝ) ^ j * 32 ^ c)
    (hL : ∀ T ∈ L, T.card * 2 ^ j = Fintype.card ((ι × Fin 4 → Bool) × Fin (2 ^ j)))
    (hH : H.card ≤ 4 ^ j) :
    let u := (127 / 128 : ℝ) ^ j * (1 / 128 : ℝ) ^ c
    ∃ (I : Finset ι) (s : Fin (I.card * 3 + 1) → ι → Fin 4)
        (w : Fin (I.card * 3 + 1) → ι × Fin 4 → Bool),
      Nat.clog 2 (I.card * 3 + 1) ≤ 50000 * c ∧
      ∀ b : I × Fin 3 → Bool, ∃ k, ∃ S : Finset ((ι × Fin 4 → Bool) × Fin (2 ^ j)),
        0 < S.card ∧ (∀ T ∈ L, ((S ∩ T).card : ℝ) < u * S.card) ∧
        ∀ T ∈ H, u * S.card ≤ ((S ∩ T).card : ℝ) →
          ∃ f : (ι × Fin 4 → Bool) → ℝ, (∀ x, f x ∈ Set.Icc 0 1) ∧
            (2 : ℝ) ^ 256 * ∑ i, blockInf Prod.fst ((99 / 100 : ℝ) ^ 2) f i ^ 2 <
              (𝔼 x, f x) ^ 4 * (((2 : ℝ) ^ c)⁻¹) ^ 4 ∧
            ∀ x, 0 < f x → ∃ a ∈ T,
              (∀ (i : I) (d : Fin 3), a.1 (i.val, (s k i.val).succAbove d) =
                (w k (i.val, (s k i.val).succAbove d) ^^ b (i, d))) ∧
              ∀ i ∉ I, ∀ d, a.1 (i, d) = x (i, d) := by
  subst j
  let j := 336 * c
  let ξ := (((2 : ℝ) ^ (7000 * c))⁻¹) ^ 7
  have hξ : 0 < ξ := by
    unfold ξ
    positivity
  have hθ : (99 / 100 : ℝ) ^ 2 ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc]
  obtain ⟨I, hI, hreg⟩ := exists_small_blockInf Prod.fst hθ (C := 64)
    (by norm_num) H copyFraction (fun T _ => copyFraction_mem T) hξ.le
  let F (T : TripleRows ι j) (a x : ι × Fin 4 → Bool) := copyFraction T (combine I a x)
  have hF (T : TripleRows ι j) (a x : ι × Fin 4 → Bool) :
      F T a x ∈ Set.Icc 0 1 := copyFraction_mem _ _
  have hm : Fintype.card (I × Fin 3 → Bool) < 2 ^ (I.card * 3 + 1) := by
    simpa using Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self (I.card * 3))
  obtain ⟨s, w, hseed⟩ := exists_triple_seeds L H
    (fun T a => 𝔼 x, F T a x)
    (fun T i a => blockInf Prod.fst ((99 / 100 : ℝ) ^ 2) (F T a) i)
    (tripleMask I) (u := (127 / 128 : ℝ) ^ j * (1 / 128 : ℝ) ^ c)
    (K := (2 : ℝ) ^ (3000 * c)) (by positivity) hξ (by positivity)
    (triple_long_budget hc hl) (by
      simpa only [Nat.cast_ofNat] using influence_budget (n := 7) (A := 4096)
        (t := 127 / 128) (u := 1 / 128) hc (by omega) hH (by decide)
        le_rfl (by norm_num) (by norm_num))
    (fun T _ a => ForMathlib.Fintype.expect_mem_Icc (hF T a))
    (fun T hT => (expect_combine I (copyFraction T)).trans_le
      (expect_copyFraction T (hL T hT)).le)
    (fun T _ i a =>
      ⟨blockInf_nonneg _ hθ.1 _ _, blockInf_le_one _ hθ _ (hF T a) i⟩) hreg
    (fun T _ a =>
      sum_blockInf_le _ hθ (by norm_num) _ (hF T a)) hm
  refine ⟨I, s, w, selector_budget hc (by omega) hH hI le_rfl (by decide), fun b => ?_⟩
  obtain ⟨k, hlong, hstop⟩ := hseed b
  let v (p : ι × Fin 4) := w k p ^^ tripleMask I b (s k) p
  let S := fixedRows (pinnedTriple I (s k)) v j
  have hS : 0 < S.card := card_fixedRows_pos _ _ _
  refine ⟨k, S, hS, fun T hT => ?_, fun T hT hd => ?_⟩
  · rw [← div_lt_iff₀ (by positivity), show S = fixedRows (pinnedTriple I (s k)) v j from rfl,
      ← sampleTriple_density]
    exact hlong T hT
  · let f (x : ι × Fin 4 → Bool) := 𝔼 z, copyFraction T (sampleTriple I (s k) v z x)
    refine ⟨f, fun x => ForMathlib.Fintype.expect_mem_Icc fun z => copyFraction_mem _ _, ?_,
      sampleTriple_support I (s k) (w k) b T⟩
    refine blockInf_hit_budget Prod.fst hθ.1
      (fun z x => copyFraction T (sampleTriple I (s k) v z x))
      (u := (127 / 128 : ℝ) ^ j * (1 / 128 : ℝ) ^ c) (by positivity)
      (hstop T hT) ?_
      (reveal_budget (j := 336 * c) (t := 127 / 128) (u := 1 / 128) hc (by omega)
        (by norm_num) (by norm_num))
    rw [sampleTriple_density]
    exact (le_div_iff₀ (by positivity : 0 < (S.card : ℝ))).mpr hd

end Cslib.Communication.Lifting
