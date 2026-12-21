/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpExpect
import CslibFrontier.Foundations.Data.BitString.Agree
import CslibFrontier.Foundations.GroupTheory.Perm.Last
import CslibFrontier.Tactic.RealLog

/-!
# `k`-limits of sets of bitstrings

A bitstring `y` is a `k`-limit of a set `S ⊆ {0, 1}^n` (`IsKLimit k S y`) if every set of at most
`k` positions admits a member of `S` agreeing with `y` on those positions, after
[Håstad, Jukna, and Pudlák, Section 2][HastadJuknaPudlak1995] and
[Jukna, Sections 1.3 and 11.1][Jukna2012] (who additionally require the witness `x ∈ S` to differ
from `y`, a condition that is automatic whenever `y ∉ S`).

For `x ∈ S` and a coordinate `i`, the neighbor `Function.update x i (!x i)` fails to be a `k`-limit
of `S` (for `k = q + 1`) precisely when some set `Q ⊆ univ.erase i` of at most `q` coordinates
certifies the value `x i` among all members of `S` (so `insert i Q` has size at most `k`). In a
uniformly random order `σ` of `Fin n`, a witness set of size at most `k` containing `i` places `i`
last with probability at least `1 / k`, forcing `i` from the earlier positions
(`Cslib.ForMathlib.Equiv.Perm.card_mul_card_filter_forall_le_eq_factorial`). For each fixed order
`σ`, the subcubes
agreeing with distinct members of `S` outside their forced coordinates are pairwise disjoint, giving
`∑ x ∈ S, 2 ^ |forced| ≤ 2 ^ n`, and Jensen's inequality (`Cslib.ForMathlib.Real.exp_expect_le`)
yields at most `k · |S| · (n - log₂ |S|)` non-`k`-limit pairs `(x, i)`
(`card_not_kLimit_neighbors_le`). This is the deterministic (`ε = 1`), uniform-distribution special
case of [Smal and Talebanfard, Theorem 2][SmalTalebanfard2018] (with witness length `q = k - 1`),
refining the certificate bound of [Meir and Wigderson, Corollary 1.6][MeirWigderson2019] for uniform
`X`.

## Main definitions

* `Cslib.BitString.IsKLimit`: `y` agrees with some member of `S` on every set of at most `k`
  coordinates.

## Main results

* `Cslib.BitString.card_not_kLimit_neighbors_le`: for nonempty `S ⊆ {0, 1}^n`, at most
  `k · |S| · (n - log₂ |S|)` pairs `(x, i) ∈ S × Fin n` fail to have `Function.update x i (!x i)`
  as a `k`-limit of `S`.

## References

* [J. Håstad, S. Jukna, P. Pudlák, *Top-down lower bounds for depth-three
  circuits*][HastadJuknaPudlak1995]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [O. Meir, A. Wigderson, *Prediction from Partial Information and Hindsight, with Application to
  Circuit Lower Bounds*][MeirWigderson2019]
* [A. V. Smal, N. Talebanfard, *Prediction from partial information and hindsight, an alternative
  proof*][SmalTalebanfard2018]
-/

public section

namespace Cslib.BitString

open Finset
open Cslib.ForMathlib.Real (exp_expect_le)
open Cslib.ForMathlib.Equiv.Perm (card_mul_card_filter_forall_le_eq_factorial)
open scoped BigOperators

variable {n : ℕ}

/-- A bitstring `y` is a `k`-limit of `S` if for every subset `Q` of at most `k` coordinates, some
member of `S` agrees with `y` on `Q`, after [Håstad, Jukna, and Pudlák,
Section 2][HastadJuknaPudlak1995] and [Jukna, Sections 1.3 and 11.1][Jukna2012] (omitting the
side condition `x ≠ y`, which holds automatically when `y ∉ S`). -/
@[expose]
def IsKLimit (k : ℕ) (S : Finset (BitString n)) (y : BitString n) : Prop :=
  ∀ Q : Finset (Fin n), #Q ≤ k → ∃ x ∈ S, ∀ j ∈ Q, x j = y j

/-- Decidability of `IsKLimit`. -/
instance instDecidableIsKLimit (k : ℕ) (S : Finset (BitString n)) (y : BitString n) :
    Decidable (IsKLimit k S y) :=
  inferInstanceAs (Decidable (∀ Q : Finset (Fin n), #Q ≤ k → ∃ x ∈ S, ∀ j ∈ Q, x j = y j))

/-- The coordinates of `x` determined within `S` by the coordinates placed earlier under `σ`. -/
private def forcedCoords (S : Finset (BitString n)) (σ : Equiv.Perm (Fin n))
    (x : BitString n) : Finset (Fin n) :=
  {i | ∀ y ∈ S, (∀ j, σ j < σ i → y j = x j) → y i = x i}

/-- For every coordinate order `σ`, `∑ x ∈ S, 2 ^ #(forcedCoords S σ x) ≤ 2 ^ n`: at the
`σ`-earliest coordinate where two distinct members of `S` differ, neither is forced, so the
subcubes free on their forced coordinates are disjoint. -/
private theorem sum_two_pow_card_forcedCoords_le (S : Finset (BitString n))
    (σ : Equiv.Perm (Fin n)) :
    ∑ x ∈ S, 2 ^ #(forcedCoords S σ x) ≤ 2 ^ n := by
  let cube (x : BitString n) : Finset (BitString n) :=
    {y | ∀ i ∉ forcedCoords S σ x, y i = x i}
  have hdisj : (S : Set (BitString n)).PairwiseDisjoint cube := fun x hx x' hx' hne =>
    disjoint_left.mpr fun y hy hy' => by
      have : Nonempty {v : Fin n // x v ≠ x' v} := nonempty_subtype.mpr (Function.ne_iff.mp hne)
      obtain ⟨⟨v, hxv⟩, hmin⟩ := Finite.exists_min fun v : {v : Fin n // x v ≠ x' v} => σ v.val
      have hagree (j : Fin n) (hj : σ j < σ v) : x j = x' j :=
        by_contra fun h => hj.not_ge (hmin ⟨j, h⟩)
      have hnx : v ∉ forcedCoords S σ x := fun hv =>
        hxv ((mem_filter.mp hv).2 x' hx' fun j hj => (hagree j hj).symm).symm
      have hnx' : v ∉ forcedCoords S σ x' := fun hv =>
        hxv ((mem_filter.mp hv).2 x hx hagree)
      exact hxv (((mem_filter.mp hy).2 v hnx).symm.trans ((mem_filter.mp hy').2 v hnx'))
  calc ∑ x ∈ S, 2 ^ #(forcedCoords S σ x)
      = ∑ x ∈ S, #(cube x) := sum_congr rfl fun x _ => (card_filter_forall_notMem_eq _ x).symm
    _ = #(S.biUnion cube) := (card_biUnion hdisj).symm
    _ ≤ #(univ : Finset (BitString n)) := card_le_univ _
    _ = 2 ^ n := by simp

/-- **Counting non-`k`-limit neighbors** (the deterministic `ε = 1`, uniform-distribution special
case of [Smal and Talebanfard, Theorem 2, pp. 102–104][SmalTalebanfard2018], with witness length
`q = k - 1`; not the full general-distribution `ε`-prediction theorem; see also
[Meir and Wigderson, Corollary 1.6][MeirWigderson2019]): for every nonempty `S ⊆ {0, 1}^n` and
`k : ℕ`, at most `k · |S| · (n - log₂ |S|)` pairs `(x, i) ∈ S × Fin n` fail to have the neighbor
`Function.update x i (!x i)` as a `k`-limit of `S`. -/
theorem card_not_kLimit_neighbors_le {k : ℕ} (S : Finset (BitString n)) (hS : S.Nonempty) :
    (#{p ∈ S ×ˢ (univ : Finset (Fin n)) |
        ¬ IsKLimit k S (Function.update p.1 p.2 (!p.1 p.2))} : ℝ) ≤
      k * #S * (n - Real.logb 2 #S) := by
  set B := {p ∈ S ×ˢ (univ : Finset (Fin n)) |
    ¬ IsKLimit k S (Function.update p.1 p.2 (!p.1 p.2))}
  have hSpos : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  -- each bad pair `(x, i)` has a witness `Q` with `i ∈ Q` and `#Q ≤ k`, forcing `i` in `≥ n! / k`
  -- permutations
  have hforce : ∀ p ∈ B, n.factorial ≤
      k * #{σ : Equiv.Perm (Fin n) | p.2 ∈ forcedCoords S σ p.1} := by
    rintro ⟨x, i⟩ hp
    obtain ⟨hpS, hnot⟩ := mem_filter.mp hp
    have hxS : x ∈ S := (mem_product.mp hpS).1
    simp only [IsKLimit, not_forall, not_exists, not_and] at hnot
    obtain ⟨Q, hQle, hQ⟩ := hnot
    have hiQ : i ∈ Q := by_contra fun hni => by
      obtain ⟨j, hjQ, hjne⟩ := hQ x hxS
      exact hjne (Function.update_of_ne (fun h : j = i => hni (h ▸ hjQ)) _ x).symm
    have hsub : (univ.filter fun σ : Equiv.Perm (Fin n) => ∀ u ∈ Q, σ u ≤ σ i) ⊆
        univ.filter fun σ : Equiv.Perm (Fin n) => i ∈ forcedCoords S σ x := fun σ hσ => by
      have hlast := (mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
        fun y hy hpre => by_contra fun hyne => ?_⟩⟩
      obtain ⟨j, hjQ, hjne⟩ := hQ y hy
      rcases eq_or_ne j i with rfl | hji
      · exact hjne (by rw [Function.update_self]; exact Bool.eq_not_of_ne hyne)
      · exact hjne (by
          rw [Function.update_of_ne hji]
          exact hpre j (lt_of_le_of_ne (hlast j hjQ) (σ.injective.ne hji)))
    have hlast_eq : #Q * #(univ.filter fun σ : Equiv.Perm (Fin n) => ∀ u ∈ Q, σ u ≤ σ i) =
        n.factorial := by
      convert card_mul_card_filter_forall_le_eq_factorial hiQ
      exact (Fintype.card_fin n).symm
    exact hlast_eq ▸ Nat.mul_le_mul hQle (card_le_card hsub)
  -- for each order `σ`, Jensen on `exp` bounds `∑ x ∈ S, |forced|` by `|S| (n - log₂ |S|)`
  have hjensen (σ : Equiv.Perm (Fin n)) :
      ∑ x ∈ S, (#(forcedCoords S σ x) : ℝ) ≤ #S * (n - Real.logb 2 #S) := by
    have : Nonempty S := hS.to_subtype
    have hmap := exp_expect_le fun x : S => (#(forcedCoords S σ x.val) : ℝ) * Real.log 2
    have hexp : (𝔼 x : S, Real.exp ((#(forcedCoords S σ x.val) : ℝ) * Real.log 2)) ≤
        (2 : ℝ) ^ n / #S := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe]
      refine div_le_div_of_nonneg_right ?_ hSpos.le
      rw [sum_coe_sort S fun x => Real.exp ((#(forcedCoords S σ x) : ℝ) * Real.log 2)]
      refine (sum_congr rfl (g := fun x => (2 : ℝ) ^ #(forcedCoords S σ x)) fun x _ => ?_).trans_le
        (by exact_mod_cast sum_two_pow_card_forcedCoords_le S σ)
      real_log
    have hle := hmap.trans hexp
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, ← sum_mul,
      sum_coe_sort S fun x => (#(forcedCoords S σ x) : ℝ)] at hle
    real_log [Real.logb, hle]
  -- double-count triples `(x, i, σ)` with `i ∈ forcedCoords S σ x`
  have hcount : #B * n.factorial ≤
      k * ∑ σ : Equiv.Perm (Fin n), ∑ x ∈ S, #(forcedCoords S σ x) := by
    calc #B * n.factorial
        = ∑ _p ∈ B, n.factorial := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ B, k * #{σ : Equiv.Perm (Fin n) | p.2 ∈ forcedCoords S σ p.1} := sum_le_sum hforce
      _ = k * ∑ p ∈ B, #{σ : Equiv.Perm (Fin n) | p.2 ∈ forcedCoords S σ p.1} := (mul_sum ..).symm
      _ ≤ k * ∑ p ∈ S ×ˢ (univ : Finset (Fin n)),
            #{σ : Equiv.Perm (Fin n) | p.2 ∈ forcedCoords S σ p.1} :=
          Nat.mul_le_mul_left k (sum_le_sum_of_subset (filter_subset _ _))
      _ = k * ∑ σ : Equiv.Perm (Fin n), ∑ x ∈ S, #(forcedCoords S σ x) := by
          congr 1
          simp only [sum_product, card_filter]
          rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
          simp
  have hcountR : (#B : ℝ) * n.factorial ≤
      k * ∑ σ : Equiv.Perm (Fin n), ∑ x ∈ S, (#(forcedCoords S σ x) : ℝ) := by
    exact_mod_cast hcount
  have htot : ∑ σ : Equiv.Perm (Fin n), ∑ x ∈ S, (#(forcedCoords S σ x) : ℝ) ≤
      n.factorial * (#S * (n - Real.logb 2 #S)) := by
    refine (sum_le_card_nsmul univ _ _ fun σ _ => hjensen σ).trans_eq ?_
    rw [card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < n.factorial)
  calc (#B : ℝ) * n.factorial
      ≤ k * (n.factorial * (#S * (n - Real.logb 2 #S))) :=
        hcountR.trans (mul_le_mul_of_nonneg_left htot k.cast_nonneg)
    _ = k * #S * (n - Real.logb 2 #S) * n.factorial := by ring

end Cslib.BitString
