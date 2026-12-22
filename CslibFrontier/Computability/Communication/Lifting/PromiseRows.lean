/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.PromiseRestriction
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Lifting.Representatives
import CslibFrontier.Computability.Communication.Lifting.PromiseBudget
import CslibFrontier.Computability.Communication.Lifting.PromiseSeeds
import CslibFrontier.Foundations.Data.Finset.Expect.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Representatives that leave all other coordinates available

The public comparison tree specifies two families of row sets. A long path must
capture very few representatives. At a stopping node, averaging the representatives
over their free bits on the chosen coordinates must leave a function with small
smoothed influences on the other coordinates. Both tests use the same seed.

The length of the seed list depends only on the size of the chosen coordinate set.
The support guarantee in `exists_promise_rows` lets the protocol use any outside
row of positive weight, with no further communication.
-/

public section

namespace Cslib.Communication.Lifting

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

private abbrev Rows (ι : Type*) (j : ℕ) := Finset ((RowBit ι → Bool) × Fin (2 ^ j))

private def pinned (I : Finset ι) (s : ι × Fin 4 → Bool) : Finset (RowBit ι) :=
  {p | p.coord ∈ I ∧ p.group = s (p.coord, p.position)}

private def sample (I : Finset ι) (s : ι × Fin 4 → Bool) (v z : PairedRow ι) :=
  interleave I ((selected s).piecewise v z)

private def candidates (I : Finset ι) (s : ι × Fin 4 → Bool) (v : PairedRow ι) (j : ℕ) :
    Rows ι j :=
  fixedRows (pinned I s) (fun p => v ((p.coord, p.position), p.group)) j

private theorem sample_density (I : Finset ι) (s : ι × Fin 4 → Bool) (v : PairedRow ι)
    (T : Rows ι j) :
    (𝔼 z, 𝔼 x, copyFraction T (sample I s v z x)) =
      (#(candidates I s v j ∩ T) : ℝ) / #(candidates I s v j) := by
  let w (p : RowBit ι) := v ((p.coord, p.position), p.group)
  unfold candidates
  rw [← copyFraction_eq_density, ← expect_interleave I
    (fun y => copyFraction T ((pinned I s).piecewise w y))]
  refine expect_congr rfl fun z _ => expect_congr rfl fun x _ => congrArg _ ?_
  funext p
  by_cases hi : p.coord ∈ I <;> by_cases hs : p.group = s (p.coord, p.position) <;>
    simp [sample, pinned, piecewise, selected, interleave, w, hi, hs]

private def extendBits (I : Finset ι) (b : I × Fin 4 → Bool) (p : ι × Fin 4) : Bool :=
  if h : p.1 ∈ I then b (⟨p.1, h⟩, p.2) else false

private theorem sample_support (I : Finset ι) (s : ι × Fin 4 → Bool) (w : PairedRow ι)
    (b : I × Fin 4 → Bool) (T : Rows ι j) (x : RowBit ι → Bool)
    (h : 0 < 𝔼 z, copyFraction T (sample I s (fun p => w p ^^ extendBits I b p.1) z x)) :
    ∃ a ∈ T, (∀ (i : I) d, a.1 ⟨i.val, s (i.val, d), d⟩ =
        (w ((i.val, d), s (i.val, d)) ^^ b (i, d))) ∧
      ∀ i ∉ I, ∀ e d, a.1 ⟨i, e, d⟩ = x ⟨i, e, d⟩ := by
  obtain ⟨z, _, hz⟩ := exists_lt_of_lt_expect univ_nonempty h
  obtain ⟨r, hr⟩ := mem_of_copyFraction_pos _ _ hz
  refine ⟨(_, r), hr, fun i d => ?_, fun i hi e d => ?_⟩
  · simp [sample, interleave, selected, piecewise, extendBits]
  · simp [sample, interleave, hi]


/-- A common list for the long paths `L` and the possible stopping sets `H`.
The set `I` is fixed before the inputs. Given only the smaller addresses on `I`,
Alice can select a list index and a nonempty set `S` of representatives. Every
stopping set retaining density `u` in `S` admits a low-influence weight
function on outside rows. Each row of positive weight extends to a representative there. -/
theorem exists_promise_rows {c : ℕ} (hc : 1 ≤ c) (hj : j = 384 * c)
    (L H : Finset (Finset ((RowBit ι → Bool) × Fin (2 ^ j))))
    (hl : (L.card : ℝ) ≤ (9 / 4 : ℝ) ^ j * 16 ^ c)
    (hL : ∀ T ∈ L, T.card * 2 ^ j = Fintype.card ((RowBit ι → Bool) × Fin (2 ^ j)))
    (hH : H.card ≤ 4 ^ j) :
    let u := (31 / 32 : ℝ) ^ j * (1 / 32 : ℝ) ^ c
    ∃ (I : Finset ι) (s : Fin (I.card * 4 + 1) → ι × Fin 4 → Bool)
        (w : Fin (I.card * 4 + 1) → PairedRow ι),
      Nat.clog 2 (I.card * 4 + 1) ≤ 22000 * c ∧
      ∀ b : I × Fin 4 → Bool, ∃ k, ∃ S : Finset ((RowBit ι → Bool) × Fin (2 ^ j)),
        0 < S.card ∧ (∀ T ∈ L, ((S ∩ T).card : ℝ) < u * S.card) ∧
        ∀ T ∈ H, u * S.card ≤ ((S ∩ T).card : ℝ) →
          ∃ f : (RowBit ι → Bool) → ℝ, (∀ x, f x ∈ Set.Icc 0 1) ∧
            (2 : ℝ) ^ 256 * ∑ i, tagInf f i ^ 2 < (𝔼 x, f x) ^ 4 * (((2 : ℝ) ^ c)⁻¹) ^ 4 ∧
            ∀ x, 0 < f x → ∃ a ∈ T,
              (∀ (i : I) d, a.1 ⟨i.val, s k (i.val, d), d⟩ =
                (w k ((i.val, d), s k (i.val, d)) ^^ b (i, d))) ∧
              ∀ i ∉ I, ∀ e d, a.1 ⟨i, e, d⟩ = x ⟨i, e, d⟩ := by
  subst j
  let j := 384 * c
  let ξ := (((2 : ℝ) ^ (7000 * c))⁻¹) ^ 3
  have hξ : 0 < ξ := by
    unfold ξ
    positivity
  have hθ : (3 / 4 : ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc]
  obtain ⟨I, hI, hreg⟩ := exists_interleave H copyFraction
    (fun T _ => copyFraction_mem T) hξ
  let F (T : Rows ι j) (a : PairedRow ι) (x : RowBit ι → Bool) :=
    copyFraction T (interleave I a x)
  have hF (T : Rows ι j) (a : PairedRow ι) (x : RowBit ι → Bool) :
      F T a x ∈ Set.Icc 0 1 := copyFraction_mem _ _
  have hm : Fintype.card (I × Fin 4 → Bool) < 2 ^ (I.card * 4 + 1) := by
    simpa using Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self (I.card * 4))
  obtain ⟨s, w, hseed⟩ := exists_promise_seeds L H
    (fun T a => 𝔼 x, F T a x)
    (fun T i a => tagInf (F T a) i) (extendBits I) (u := (31 / 32 : ℝ) ^ j * (1 / 32 : ℝ) ^ c)
    (K := (2 : ℝ) ^ (3000 * c)) (by positivity) hξ (by positivity)
    (seed_budget hc hl) (by
      simpa only [Nat.cast_ofNat] using influence_budget (n := 3) (A := 16)
        (t := 31 / 32) (u := 1 / 32) hc le_rfl hH (by decide)
        (by norm_num) (by norm_num) (by norm_num))
    (fun T _ a => ForMathlib.Fintype.expect_mem_Icc (hF T a))
    (fun T hT => (expect_interleave I (copyFraction T)).trans_le
      (expect_copyFraction T (hL T hT)).le)
    (fun T _ i a =>
      ⟨blockInf_nonneg RowBit.coord hθ.1 _ _, blockInf_le_one RowBit.coord hθ _ (hF T a) i⟩) hreg
    (fun T _ a =>
      sum_blockInf_le RowBit.coord hθ (by norm_num) _ (hF T a)) hm
  refine ⟨I, s, w, selector_budget hc le_rfl hH hI (by norm_num) le_rfl, fun b => ?_⟩
  obtain ⟨k, hlong, hstop⟩ := hseed b
  let v (p : (ι × Fin 4) × Bool) := w k p ^^ extendBits I b p.1
  let S := candidates I (s k) v j
  have hS : 0 < S.card := card_fixedRows_pos _ _ _
  refine ⟨k, S, hS, fun T hT => ?_, fun T hT hd => ?_⟩
  · rw [← div_lt_iff₀ (by positivity), show S = candidates I (s k) v j from rfl,
      ← sample_density]
    exact hlong T hT
  · let f (x : RowBit ι → Bool) := 𝔼 z, copyFraction T (sample I (s k) v z x)
    refine ⟨f, fun x => ForMathlib.Fintype.expect_mem_Icc fun z => copyFraction_mem _ _, ?_,
      sample_support I (s k) (w k) b T⟩
    refine blockInf_hit_budget RowBit.coord hθ.1
      (fun z x => copyFraction T (sample I (s k) v z x))
      (u := (31 / 32 : ℝ) ^ j * (1 / 32 : ℝ) ^ c) (by positivity)
      (hstop T hT) ?_
      (reveal_budget (j := 384 * c) (t := 31 / 32) (u := 1 / 32) hc le_rfl
        (by norm_num) (by norm_num))
    rw [sample_density]
    exact (le_div_iff₀ (by positivity : 0 < (S.card : ℝ))).mpr hd

end Cslib.Communication.Lifting
