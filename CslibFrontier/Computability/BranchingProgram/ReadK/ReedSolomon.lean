/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ReadK.RectangleCover
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.FieldTheory.Finiteness

/-!
# Explicit Reed–Solomon code lower bounds for syntactic read-`k` branching programs

Applies the balanced rectangle cover (`NBP.exists_balancedRectangle_cover_of_isReadK`) to the
Reed–Solomon code `reedSolomonCode p m (m - s)` over `ZMod p` for prime `p ≥ m` and
`s = m / (16 * 4 ^ k)` [Borodin, Razborov and Smolensky][BorodinRazborovSmolensky1993]. Every
balanced `s`-rectangle inside the code has cardinality at most `p ^ (m - 2 * s)`, whereas the
code has `p ^ (m - s)` codewords, yielding unconditional exponential lower bounds for both
nondeterministic and deterministic syntactic read-`k`-times branching programs.

## Main definitions

* `Cslib.BranchingPrograms.reedSolomonPoints`: canonical evaluation points `i ↦ (i : ZMod p)`.
* `Cslib.BranchingPrograms.reedSolomonCode`: Reed–Solomon code of degree `< K` over `ZMod p`.

## Main results

* `Cslib.BranchingPrograms.card_reedSolomonCode`: cardinality `p ^ K` of `reedSolomonCode p m K`.
* `Cslib.BranchingPrograms.BalancedRectangle.card_le_of_subset_reedSolomonCode`: every balanced
  `s`-rectangle inside `reedSolomonCode p m (m - s)` has at most `p ^ (m - 2 * s)` elements.
* `Cslib.BranchingPrograms.reedSolomonCode_readK_nbp_lower_bound`,
  `Cslib.BranchingPrograms.reedSolomonCode_readK_bp_lower_bound`: unconditional
  `p ^ Ω(m / (k ^ 2 * 4 ^ k))` read-`k` `NBP` and `BranchingProgram` lower bounds.

## References

* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Explicit Reed–Solomon code lower bound over `ZMod p` -/

/-- Canonical evaluation map `i ↦ (i : ZMod p)` on `Fin m` for Reed–Solomon codes. -/
@[expose]
def reedSolomonPoints (p m : ℕ) (i : Fin m) : ZMod p := i.val

private theorem reedSolomonPoints_injective {p m : ℕ} (hmp : m ≤ p) :
    Function.Injective (reedSolomonPoints p m) := fun i j hij => by
  have hi : i.val < p := lt_of_lt_of_le i.isLt hmp
  have hj : j.val < p := lt_of_lt_of_le j.isLt hmp
  have := congrArg ZMod.val hij
  rw [reedSolomonPoints, reedSolomonPoints, ZMod.val_natCast_of_lt hi,
    ZMod.val_natCast_of_lt hj] at this
  exact Fin.ext this

/-- The *Reed–Solomon code* of length `m` and dimension `K` over `ZMod p`: carrier set of
canonical `Cslib.Code.reedSolomon (reedSolomonPoints p m) K`, consisting of evaluations of all
polynomials of degree `< K` at `0, 1, ..., m - 1`. -/
@[expose]
noncomputable def reedSolomonCode (p m K : ℕ) [Fact p.Prime] : Set (Fin m → ZMod p) :=
  (Cslib.Code.reedSolomon (reedSolomonPoints p m) K : Set (Fin m → ZMod p))

theorem mem_reedSolomonCode_iff {p m K : ℕ} [Fact p.Prime] {x : Fin m → ZMod p} :
    x ∈ reedSolomonCode p m K ↔
      ∃ f : Polynomial (ZMod p), f.degree < (K : WithBot ℕ) ∧
        ∀ i : Fin m, x i = f.eval (i.val : ZMod p) := by
  rw [reedSolomonCode, SetLike.mem_coe, Cslib.Code.mem_reedSolomon]
  exact ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, fun i => h ▸ rfl⟩,
    fun ⟨f, hf, hx⟩ => ⟨f, hf, funext fun i => (hx i).symm⟩⟩

/-- The Reed–Solomon code `reedSolomonCode p m K` has exactly `p ^ K` codewords for `K ≤ m ≤ p`,
derived from `Cslib.Code.finrank_reedSolomon`. -/
theorem card_reedSolomonCode {p m K : ℕ} [Fact p.Prime] (hK : K ≤ m) (hmp : m ≤ p) :
    (reedSolomonCode p m K).ncard = p ^ K := by
  classical
  have hfin : Module.finrank (ZMod p) (Cslib.Code.reedSolomon (reedSolomonPoints p m) K) = K :=
    Cslib.Code.finrank_reedSolomon (reedSolomonPoints_injective hmp)
      (by simpa [Fintype.card_fin] using hK)
  rw [reedSolomonCode, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  change Fintype.card (Cslib.Code.reedSolomon (reedSolomonPoints p m) K) = p ^ K
  rw [Module.card_eq_pow_finrank (K := ZMod p), hfin, ZMod.card]

/-- Every balanced `s`-rectangle contained in `reedSolomonCode p m (m - s)` has cardinality at
most `p ^ (m - 2 * s)`, derived via `Cslib.Code.le_hammingNorm_of_mem_reedSolomon`. -/
theorem BalancedRectangle.card_le_of_subset_reedSolomonCode
    {p m s : ℕ} [Fact p.Prime] (R : BalancedRectangle m (ZMod p) s)
    (h2s : 2 * s ≤ m) (hmp : m ≤ p)
    (hsub : R.toSet ⊆ reedSolomonCode p m (m - s)) :
    R.toSet.ncard ≤ p ^ (m - 2 * s) := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq R.card_left
  obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq R.card_right
  have hAB' : Disjoint A' B' := Disjoint.mono hA'sub hB'sub R.disjoint
  let C' : Finset (Fin m) := (A' ∪ B')ᶜ
  have hC'card : #C' = m - 2 * s := by
    rw [card_compl, card_union_of_disjoint hAB', hA'card, hB'card, Fintype.card_fin, two_mul]
  have hinj_pts := reedSolomonPoints_injective hmp
  let proj : (Fin m → ZMod p) → (C' → ZMod p) := fun x i => x i.val
  have hinj : Set.InjOn proj ↑R.toSet.toFinset := by
    intro x hx y hy hEq
    have hxR : x ∈ R.toSet := Set.mem_toFinset.mp (Finset.mem_coe.mp hx)
    have hyR : y ∈ R.toSet := Set.mem_toFinset.mp (Finset.mem_coe.mp hy)
    let h : Fin m → ZMod p := fun i => if i ∈ B' then y i else x i
    have hhL : R.predLeft h := (R.indepLeft x h fun i hi => by
      have hiB' : i ∉ B' := fun h' => hi (hB'sub h')
      simp [h, hiB']).mp hxR.1
    have hhR : R.predRight h := (R.indepRight y h fun i hi => by
      have hiA' : i ∉ A' := fun h' => hi (hA'sub h')
      by_cases hiB' : i ∈ B'
      · simp [h, hiB']
      · have hiC' : i ∈ C' := mem_compl.mpr (by simp [hiA', hiB'])
        simpa [h, hiB'] using (congrFun hEq ⟨i, hiC'⟩).symm).mp hyR.2
    have hhRS : h ∈ Cslib.Code.reedSolomon (reedSolomonPoints p m) (m - s) := hsub ⟨hhL, hhR⟩
    have hdist_eq (w : Fin m → ZMod p)
        (hw : w ∈ Cslib.Code.reedSolomon (reedSolomonPoints p m) (m - s))
        (S : Finset (Fin m)) (hS : #S = s) (hagree : ∀ i ∉ S, h i = w i) : h = w := by
      by_contra hne
      have hdist := Cslib.Code.le_hammingNorm_of_mem_reedSolomon hinj_pts
        (Submodule.sub_mem _ hhRS hw) (sub_ne_zero.mpr hne)
      rw [Fintype.card_fin] at hdist
      have hle : hammingNorm (h - w) ≤ #S := card_le_card fun i hi => by
        by_contra hiS
        exact (mem_filter.mp hi).2 (by simp [Pi.sub_apply, hagree i hiS])
      omega
    have hhx : h = x := hdist_eq x (hsub hxR) B' hB'card fun i hiB' => by simp [h, hiB']
    have hhy : h = y := hdist_eq y (hsub hyR) A' hA'card fun i hiA' => by
      by_cases hiB' : i ∈ B'
      · simp [h, hiB']
      · simpa [h, hiB'] using congrFun hEq ⟨i, mem_compl.mpr (by simp [hiA', hiB'])⟩
    exact hhx.symm.trans hhy
  calc #R.toSet.toFinset = #(R.toSet.toFinset.image proj) := (card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (C' → ZMod p) := card_le_univ _
    _ = p ^ (m - 2 * s) := by rw [Fintype.card_fun, Fintype.card_coe, hC'card, ZMod.card]

/-- **Unconditional read-`k` NBP lower bound for Reed–Solomon codes**
[Borodin, Razborov and Smolensky][BorodinRazborovSmolensky1993]: every syntactic read-`k`-times
nondeterministic branching program over `ZMod p` (`p` prime, `m ≤ p`, `m ≥ 64 * k ^ 2 * 4 ^ k`)
recognizing `reedSolomonCode p m (m - m / (16 * 4 ^ k))` satisfies
`p ^ (m / (16 * 4 ^ k)) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)`. -/
theorem reedSolomonCode_readK_nbp_lower_bound
    {p m n k : ℕ} [Fact p.Prime] (P : NBP (Fin m) (ZMod p) n)
    (hk : 1 ≤ k) (hread : P.IsReadK k)
    (hm : 64 * k ^ 2 * 4 ^ k ≤ m) (hmp : m ≤ p)
    (hcomp : ∀ x, P.Accepts x ↔ x ∈ reedSolomonCode p m (m - m / (16 * 4 ^ k))) :
    p ^ (m / (16 * 4 ^ k)) ≤ (P.wireCount + 1) ^ (4 * k ^ 2) := by
  set s := m / (16 * 4 ^ k)
  have h2s : 2 * s ≤ m :=
    (Nat.mul_le_mul_right s (le_trans (by decide : 2 ≤ 16)
      (Nat.le_mul_of_pos_right 16 (by positivity)))).trans (Nat.mul_div_le m _)
  obtain ⟨cover, hlen, hsub, hcov⟩ := P.exists_balancedRectangle_cover_of_isReadK hk hread hm
  have hbound : (reedSolomonCode p m (m - s)).ncard ≤ cover.length * p ^ (m - 2 * s) := by
    rw [← show ({x : Fin m → ZMod p | P.Accepts x} : Set _) = reedSolomonCode p m (m - s) from
      Set.ext hcomp]
    simpa only [mul_one] using BalancedRectangle.ncard_mul_le_of_cover {x | P.Accepts x} cover
      1 (p ^ (m - 2 * s)) hcov fun R hR => by
        simpa only [mul_one] using R.card_le_of_subset_reedSolomonCode h2s hmp
          fun x hx => (hcomp x).mp (hsub R hR hx)
  rw [card_reedSolomonCode (Nat.sub_le m s) hmp] at hbound
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (Fact.out : p.Prime).pos (m - 2 * s))
  calc p ^ s * p ^ (m - 2 * s) = p ^ (m - s) := by
        rw [show m - s = (m - 2 * s) + s by omega, pow_add, mul_comm]
    _ ≤ cover.length * p ^ (m - 2 * s) := hbound
    _ ≤ (P.wireCount + 1) ^ (4 * k ^ 2) * p ^ (m - 2 * s) := Nat.mul_le_mul_right _ hlen

/-- **Unconditional read-`k` deterministic branching program lower bound for Reed–Solomon codes**:
every syntactic read-`k`-times deterministic `BranchingProgram` recognizing
`reedSolomonCode p m (m - m / (16 * 4 ^ k))` satisfies
`p ^ (m / (16 * 4 ^ k)) ≤ ((p + 1) * P.size + 2) ^ (4 * k ^ 2)`. -/
theorem reedSolomonCode_readK_bp_lower_bound
    {p m k : ℕ} [Fact p.Prime] (P : BranchingProgram (Fin m) (ZMod p))
    (hk : 1 ≤ k) (hread : P.IsReadK k)
    (hm : 64 * k ^ 2 * 4 ^ k ≤ m) (hmp : m ≤ p)
    (hcomp : ∀ x, P.eval x = true ↔ x ∈ reedSolomonCode p m (m - m / (16 * 4 ^ k))) :
    p ^ (m / (16 * 4 ^ k)) ≤ ((p + 1) * P.size + 2) ^ (4 * k ^ 2) := by
  have hlb := reedSolomonCode_readK_nbp_lower_bound P.toNBP hk hread.toNBP hm hmp
    fun x => (P.accepts_toNBP_iff x).trans (hcomp x)
  have hwc : P.toNBP.wireCount + 1 ≤ (p + 1) * P.size + 2 := by
    have := P.wireCount_toNBP_le_card_add_one
    rw [ZMod.card] at this
    omega
  exact hlb.trans (Nat.pow_le_pow_left hwc _)

end Cslib.BranchingPrograms
