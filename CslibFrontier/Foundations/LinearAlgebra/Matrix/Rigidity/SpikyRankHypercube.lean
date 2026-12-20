/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyRank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# All-Field `Ω(n)` Spiky-Rank Lower Bound for the Hypercube Adjacency Matrix

This module defines the adjacency matrix `Cslib.ForMathlib.Matrix.hypercubeAdj K n` of the
`n`-dimensional hypercube on `Cslib.BitString n` over any ring-like type `K` with `0` and `1`, and
proves an unconditional `Ω(n)` lower bound on its spiky rank (`Cslib.ForMathlib.Matrix.spikyRank`)
over **every** field `K` (including finite fields such as `ZMod 2`, as well as `ℚ`, `ℝ`, and `ℂ`):

* `n * 2 ^ n ≤ 2 * ∑ g ∈ I, (|supp(U g)| + |supp(V g)| - 1)` for every finite rank-1
  decomposition `hypercubeAdj K n = ∑ g ∈ I, U g ⊗ V g`
  (`Cslib.ForMathlib.Matrix.hypercubeAdj_rankOne_potential_bound`),
* `n ≤ 4 * spikyRank (Cslib.ForMathlib.Matrix.hypercubeAdj K n)` for all `n : ℕ` and every field
  `K` (`Cslib.ForMathlib.Matrix.hypercubeAdj_spikyRank_ge`), and
* `∃ c > 0, ∃ N, ∀ n ≥ N, c * n ≤ spikyRank (Cslib.ForMathlib.Matrix.hypercubeAdj ℝ n)`
  (`Cslib.ForMathlib.Matrix.hypercubeAdj_spikyRank_real_linear`).

The proof uses an elementary binary-trie induction on `n` splitting `BitString (n + 1)` along
coordinate `0`: the diagonal submatrices are two copies of `hypercubeAdj K n`, the off-diagonal
block `(false, true)` is the `2 ^ n × 2 ^ n` identity matrix (which forces at least `2 ^ n`
crossing rank-1 terms by linear-algebraic rank over `K`), and the per-term potential
`φ(u, v) = |supp(u)| + |supp(v)| - 1` increases by at least `1` on every crossing term.

## Main definitions

* `Cslib.ForMathlib.Matrix.hypercubeAdj`: adjacency matrix of the `n`-dimensional hypercube on
  `Cslib.BitString n`.

## Main results

* `Cslib.ForMathlib.Matrix.hypercubeAdj_rankOne_potential_bound`: binary-trie potential lower bound
  `n * 2 ^ n ≤ 2 * ∑ g ∈ I, (|supp(U g)| + |supp(V g)| - 1)` for any rank-1 decomposition over
  any field `K`.
* `Cslib.ForMathlib.Matrix.hypercubeAdj_spikyRank_ge`: all-field lower bound
  `n ≤ 4 * spikyRank (Cslib.ForMathlib.Matrix.hypercubeAdj K n)`.
* `Cslib.ForMathlib.Matrix.hypercubeAdj_spikyRank_real_linear`: asymptotic linear lower bound over
  `ℝ`.

## References

* [L. Hambardzumyan, K. Myasnikov, A. Riazanov, M. Shirley, and A. Shraibman,
  *Spiky Rank and Its Applications to Rigidity and Circuits*]
  [HambardzumyanMyasnikovRiazanovShirleyShraibman2026]
-/

public section

open Matrix Finset

namespace Cslib.ForMathlib.Matrix

/-- The adjacency matrix of the `n`-dimensional hypercube on `Cslib.BitString n`: entry `(x, y)`
is `1` if `x` and `y` differ in exactly one coordinate (Hamming distance `1`), and `0` otherwise. -/
@[expose] def hypercubeAdj (K : Type*) [Zero K] [One K] (n : ℕ) :
    Matrix (Cslib.BitString n) (Cslib.BitString n) K :=
  Matrix.of fun x y => if (Finset.univ.filter fun i : Fin n => x i ≠ y i).card = 1 then 1 else 0

@[simp]
theorem hypercubeAdj_apply (K : Type*) [Zero K] [One K] (n : ℕ) (x y : Cslib.BitString n) :
    hypercubeAdj K n x y =
      if (Finset.univ.filter fun i : Fin n => x i ≠ y i).card = 1 then 1 else 0 :=
  rfl

private def consBitEquiv (n : ℕ) : Bool × Cslib.BitString n ≃ Cslib.BitString (n + 1) where
  toFun p := Fin.cons (α := fun _ => Bool) p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv p := by
    cases p with
    | mk b x =>
      refine Prod.ext ?_ ?_
      · simp
      · funext i
        simp
  right_inv x := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp

open Classical in
private noncomputable def suppCard {K : Type*} [Zero K] {n : ℕ}
    (u : Cslib.BitString n → K) : ℕ :=
  (Finset.univ.filter fun x => u x ≠ 0).card

private noncomputable def triePhi {K : Type*} [Zero K] {n : ℕ}
    (u v : Cslib.BitString n → K) : ℕ :=
  suppCard u + suppCard v - 1

private theorem suppCard_split {K : Type*} [Zero K] {n : ℕ}
    (u : Cslib.BitString (n + 1) → K) :
    suppCard u =
      suppCard (fun x => u (Fin.cons (α := fun _ => Bool) false x)) +
      suppCard (fun x => u (Fin.cons (α := fun _ => Bool) true x)) := by
  classical
  simp only [suppCard, Finset.card_filter]
  rw [← (consBitEquiv n).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private theorem triePhi_split {K : Type*} [Zero K] {n : ℕ}
    (u v : Cslib.BitString (n + 1) → K) :
    let u₀ : Cslib.BitString n → K := fun x => u (Fin.cons (α := fun _ => Bool) false x)
    let u₁ : Cslib.BitString n → K := fun x => u (Fin.cons (α := fun _ => Bool) true x)
    let v₀ : Cslib.BitString n → K := fun y => v (Fin.cons (α := fun _ => Bool) false y)
    let v₁ : Cslib.BitString n → K := fun y => v (Fin.cons (α := fun _ => Bool) true y)
    triePhi u v = triePhi u₀ v₀ + triePhi u₁ v₁ +
      if 0 < suppCard u₀ + suppCard v₀ ∧ 0 < suppCard u₁ + suppCard v₁ then 1 else 0 := by
  dsimp only [triePhi]
  rw [suppCard_split u, suppCard_split v]
  split_ifs <;> omega

private theorem hamming_cons {n : ℕ} (b₁ b₂ : Bool) (x y : Cslib.BitString n) :
    (Finset.univ.filter fun i : Fin (n + 1) =>
      Fin.cons (α := fun _ => Bool) b₁ x i ≠ Fin.cons (α := fun _ => Bool) b₂ y i).card =
      (if b₁ ≠ b₂ then 1 else 0) + (Finset.univ.filter fun i : Fin n => x i ≠ y i).card := by
  simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem hypercubeAdj_cons_same {K : Type*} [Zero K] [One K] {n : ℕ}
    (b : Bool) (x y : Cslib.BitString n) :
    hypercubeAdj K (n + 1)
      (Fin.cons (α := fun _ => Bool) b x) (Fin.cons (α := fun _ => Bool) b y) =
      hypercubeAdj K n x y := by
  simp [hypercubeAdj_apply, hamming_cons]

private theorem hypercubeAdj_cons_false_true {K : Type*} [Zero K] [One K] {n : ℕ}
    (x y : Cslib.BitString n) :
    hypercubeAdj K (n + 1)
      (Fin.cons (α := fun _ => Bool) false x) (Fin.cons (α := fun _ => Bool) true y) =
      if x = y then 1 else 0 := by
  simp only [hypercubeAdj_apply, hamming_cons]
  have h1 : (if (false : Bool) ≠ true then 1 else 0) = 1 := by decide
  rw [h1]
  have hiff : 1 + (Finset.univ.filter fun i : Fin n => x i ≠ y i).card = 1 ↔ x = y := by
    rw [Nat.add_eq_left, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h
      funext i
      by_contra hne
      exact h (Finset.mem_univ i) hne
    · intro h i _
      simp [h]
  simp only [hiff]

open Classical in
private theorem identity_rankOne_card_bound {K ι : Type*} [Field K] {n : ℕ} (I : Finset ι)
    (a b : ι → Cslib.BitString n → K)
    (hid : ∀ x y : Cslib.BitString n, (if x = y then (1 : K) else 0) = ∑ g ∈ I, a g x * b g y) :
    2 ^ n ≤ (I.filter fun g => suppCard (a g) ≠ 0 ∧ suppCard (b g) ≠ 0).card := by
  set I_cross : Finset ι := I.filter fun g => suppCard (a g) ≠ 0 ∧ suppCard (b g) ≠ 0
  have hzero_of_supp : ∀ {u : Cslib.BitString n → K}, suppCard u = 0 → ∀ x, u x = 0 := by
    intro u hu x
    have hfilt : (Finset.univ.filter fun z : Cslib.BitString n => u z ≠ 0) = ∅ := by
      simpa [suppCard] using Finset.card_eq_zero.mp hu
    by_contra hne
    have hmem : x ∈ (Finset.univ.filter fun z : Cslib.BitString n => u z ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
    rw [hfilt] at hmem
    exact Finset.notMem_empty x hmem
  have hcross : ∀ x y : Cslib.BitString n,
      (if x = y then (1 : K) else 0) = ∑ g ∈ I_cross, a g x * b g y := by
    intro x y
    rw [hid x y]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ I) ?_
    intro g hg hnot
    have hcond : suppCard (a g) = 0 ∨ suppCard (b g) = 0 := by
      simp only [I_cross, Finset.mem_filter, hg, true_and, not_and_or, not_not] at hnot
      exact hnot
    rcases hcond with ha | hb
    · simp [hzero_of_supp ha x]
    · simp [hzero_of_supp hb y]
  have hsingle : ∀ y : Cslib.BitString n,
      Pi.single (M := fun _ : Cslib.BitString n => K) y (1 : K) ∈
        Submodule.span K (↑(I_cross.image a) : Set (Cslib.BitString n → K)) := by
    intro y
    have heq : Pi.single (M := fun _ : Cslib.BitString n => K) y (1 : K) =
        ∑ g ∈ I_cross, b g y • a g := by
      funext x
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm (b _ y)]
      rw [← hcross x y]
      by_cases hxy : x = y <;> simp [hxy]
    rw [heq]
    exact Submodule.sum_mem _ fun g hg =>
      Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem a hg)))
  have hspan : Submodule.span K (↑(I_cross.image a) : Set (Cslib.BitString n → K)) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f = ∑ y : Cslib.BitString n,
        f y • Pi.single (M := fun _ : Cslib.BitString n => K) y (1 : K) := by
      funext x
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        simp [Ne.symm hyx]
      · intro hx
        exact (hx (Finset.mem_univ x)).elim
    rw [hf]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hsingle y)
  have hfin : Fintype.card (Cslib.BitString n) ≤ (I_cross.image a).card := by
    calc Fintype.card (Cslib.BitString n)
        = Module.finrank K (Cslib.BitString n → K) :=
            (Module.finrank_fintype_fun_eq_card K).symm
      _ = Module.finrank K (⊤ : Submodule K (Cslib.BitString n → K)) :=
            (finrank_top K (Cslib.BitString n → K)).symm
      _ = Module.finrank K
            (Submodule.span K (↑(I_cross.image a) : Set (Cslib.BitString n → K))) := by
            rw [hspan]
      _ ≤ (I_cross.image a).card := finrank_span_finset_le_card (R := K) (I_cross.image a)
  calc 2 ^ n = Fintype.card (Cslib.BitString n) := Cslib.BitString.card.symm
    _ ≤ (I_cross.image a).card := hfin
    _ ≤ I_cross.card := Finset.card_image_le

private theorem hypercubeAdj_triePhi_bound {K ι : Type*} [Field K] (I : Finset ι) :
    ∀ (n : ℕ) (U V : ι → Cslib.BitString n → K),
      (∀ x y : Cslib.BitString n, hypercubeAdj K n x y = ∑ g ∈ I, U g x * V g y) →
      n * 2 ^ n ≤ 2 * ∑ g ∈ I, triePhi (U g) (V g) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _
    exact Nat.zero_le _
  | succ n ih =>
    intro U V hsum
    classical
    let U₀ : ι → Cslib.BitString n → K := fun g x => U g (Fin.cons (α := fun _ => Bool) false x)
    let U₁ : ι → Cslib.BitString n → K := fun g x => U g (Fin.cons (α := fun _ => Bool) true x)
    let V₀ : ι → Cslib.BitString n → K := fun g y => V g (Fin.cons (α := fun _ => Bool) false y)
    let V₁ : ι → Cslib.BitString n → K := fun g y => V g (Fin.cons (α := fun _ => Bool) true y)
    have h0 : n * 2 ^ n ≤ 2 * ∑ g ∈ I, triePhi (U₀ g) (V₀ g) := by
      apply ih U₀ V₀
      intro x y
      rw [← hypercubeAdj_cons_same false x y]
      exact hsum (Fin.cons (α := fun _ => Bool) false x) (Fin.cons (α := fun _ => Bool) false y)
    have h1 : n * 2 ^ n ≤ 2 * ∑ g ∈ I, triePhi (U₁ g) (V₁ g) := by
      apply ih U₁ V₁
      intro x y
      rw [← hypercubeAdj_cons_same true x y]
      exact hsum (Fin.cons (α := fun _ => Bool) true x) (Fin.cons (α := fun _ => Bool) true y)
    have hid : ∀ x y : Cslib.BitString n,
        (if x = y then (1 : K) else 0) = ∑ g ∈ I, U₀ g x * V₁ g y := by
      intro x y
      rw [← hypercubeAdj_cons_false_true x y]
      exact hsum (Fin.cons (α := fun _ => Bool) false x) (Fin.cons (α := fun _ => Bool) true y)
    have hcross_card :
        2 ^ n ≤ (I.filter fun g => suppCard (U₀ g) ≠ 0 ∧ suppCard (V₁ g) ≠ 0).card :=
      identity_rankOne_card_bound I U₀ V₁ hid
    have hcross_sum :
        2 ^ n ≤ ∑ g ∈ I,
          if 0 < suppCard (U₀ g) + suppCard (V₀ g) ∧ 0 < suppCard (U₁ g) + suppCard (V₁ g)
          then 1 else 0 := by
      calc 2 ^ n
          ≤ (I.filter fun g => suppCard (U₀ g) ≠ 0 ∧ suppCard (V₁ g) ≠ 0).card := hcross_card
        _ = ∑ g ∈ I, if suppCard (U₀ g) ≠ 0 ∧ suppCard (V₁ g) ≠ 0 then 1 else 0 := by
            rw [Finset.card_filter]
        _ ≤ ∑ g ∈ I,
              if 0 < suppCard (U₀ g) + suppCard (V₀ g) ∧ 0 < suppCard (U₁ g) + suppCard (V₁ g)
              then 1 else 0 := by
            refine Finset.sum_le_sum fun g _ => ?_
            split_ifs <;> omega
    have hphi_sum :
        ∑ g ∈ I, triePhi (U g) (V g) =
          (∑ g ∈ I, triePhi (U₀ g) (V₀ g)) + (∑ g ∈ I, triePhi (U₁ g) (V₁ g)) +
          ∑ g ∈ I,
            if 0 < suppCard (U₀ g) + suppCard (V₀ g) ∧ 0 < suppCard (U₁ g) + suppCard (V₁ g)
            then 1 else 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => triePhi_split (U g) (V g)
    have hstep : (n + 1) * 2 ^ (n + 1) = n * 2 ^ n + n * 2 ^ n + 2 * 2 ^ n := by ring
    omega

/-- **Binary-trie potential lower bound for rank-1 decompositions of `hypercubeAdj K n`:**
any finite rank-1 decomposition `hypercubeAdj K n x y = ∑ g ∈ I, U g x * V g y` over any field `K`
satisfies `n * 2 ^ n ≤ 2 * ∑ g ∈ I, (#{x | U g x ≠ 0} + #{y | V g y ≠ 0} - 1)`. -/
theorem hypercubeAdj_rankOne_potential_bound {K ι : Type*} [Field K] [DecidableEq K]
    (I : Finset ι) (n : ℕ) (U V : ι → Cslib.BitString n → K)
    (hsum : ∀ x y : Cslib.BitString n, hypercubeAdj K n x y = ∑ g ∈ I, U g x * V g y) :
    n * 2 ^ n ≤
      2 * ∑ g ∈ I,
        ((Finset.univ.filter fun x => U g x ≠ 0).card +
          (Finset.univ.filter fun y => V g y ≠ 0).card - 1) := by
  have h := hypercubeAdj_triePhi_bound I n U V hsum
  refine h.trans_eq (congrArg (2 * ·) (Finset.sum_congr rfl fun g _ => ?_))
  dsimp only [triePhi, suppCard]
  congr 2 <;> exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

private theorem sum_sigma_suppCard_block_le {K : Type*} [Zero K] {k n : ℕ}
    (B : Fin k → Finset ℕ) (c : Fin k → Cslib.BitString n → ℕ) (w : Fin k → Cslib.BitString n → K) :
    ∑ g ∈ Finset.univ.sigma B,
      suppCard (fun x => if c g.1 x = g.2 then w g.1 x else 0) ≤ k * 2 ^ n := by
  classical
  rw [Finset.sum_sigma]
  calc ∑ t : Fin k, ∑ b ∈ B t, suppCard (fun x => if c t x = b then w t x else 0)
      ≤ ∑ _t : Fin k, 2 ^ n := by
        refine Finset.sum_le_sum fun t _ => ?_
        simp only [suppCard, Finset.card_filter]
        rw [Finset.sum_comm]
        calc ∑ x : Cslib.BitString n,
              ∑ b ∈ B t, (if (if c t x = b then w t x else 0) ≠ 0 then 1 else 0)
            ≤ ∑ _x : Cslib.BitString n, 1 := by
              refine Finset.sum_le_sum fun x _ => ?_
              calc ∑ b ∈ B t, (if (if c t x = b then w t x else 0) ≠ 0 then 1 else 0)
                  ≤ ∑ b ∈ B t, (if b = c t x then 1 else 0) := by
                    refine Finset.sum_le_sum fun b _ => ?_
                    by_cases h : c t x = b
                    · subst h; split_ifs <;> omega
                    · have h' : b ≠ c t x := Ne.symm h
                      simp [h, h']
                _ ≤ 1 := by
                    rw [Finset.sum_ite_eq']
                    split_ifs <;> omega
          _ = 2 ^ n := by simp
    _ = k * 2 ^ n := by simp

/-- **All-field `Ω(n)` spiky-rank lower bound for the `n`-cube adjacency matrix:** over any field
`K` and for every `n : ℕ`, `n ≤ 4 * spikyRank (hypercubeAdj K n)`. -/
theorem hypercubeAdj_spikyRank_ge (K : Type*) [Field K] (n : ℕ) :
    n ≤ 4 * spikyRank (hypercubeAdj K n) := by
  classical
  set k := spikyRank (hypercubeAdj K n)
  obtain ⟨S, hS⟩ : ∃ S : Fin k → SpikyMatrix (Cslib.BitString n) (Cslib.BitString n) K,
      (∑ t, (S t).toMatrix) = hypercubeAdj K n :=
    exists_spikyDecomp_of_spikyRank_eq (hypercubeAdj K n)
  let cR : Fin k → Cslib.BitString n → ℕ := fun t => (S t).rowBlock
  let cC : Fin k → Cslib.BitString n → ℕ := fun t => (S t).colBlock
  let u : Fin k → Cslib.BitString n → K := fun t => (S t).rowScale
  let v : Fin k → Cslib.BitString n → K := fun t => (S t).colScale
  have hsum : ∀ x y : Cslib.BitString n,
      hypercubeAdj K n x y =
        ∑ t : Fin k, if cR t x = cC t y then u t x * v t y else 0 := by
    intro x y
    have hxy := congrFun (congrFun hS.symm x) y
    rw [Matrix.sum_apply] at hxy
    simpa only [SpikyMatrix.toMatrix_apply] using hxy
  let I : Finset (Σ _ : Fin k, ℕ) :=
    Finset.univ.sigma fun t : Fin k => Finset.univ.image (cR t)
  let U : (Σ _ : Fin k, ℕ) → Cslib.BitString n → K :=
    fun g x => if cR g.1 x = g.2 then u g.1 x else 0
  let V : (Σ _ : Fin k, ℕ) → Cslib.BitString n → K :=
    fun g y => if cC g.1 y = g.2 then v g.1 y else 0
  have hrep : ∀ x y : Cslib.BitString n,
      hypercubeAdj K n x y = ∑ g ∈ I, U g x * V g y := by
    intro x y
    rw [hsum x y, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (cR t x)]
    · dsimp only [U, V]
      by_cases h : cR t x = cC t y
      · simp [h]
      · have h' : cC t y ≠ cR t x := Ne.symm h
        simp [h, h']
    · intro b _ hb
      dsimp only [U, V]
      have hne : cR t x ≠ b := Ne.symm hb
      simp [hne]
    · intro hnot
      exact (hnot (Finset.mem_image_of_mem (cR t) (Finset.mem_univ x))).elim
  have hpot : n * 2 ^ n ≤ 2 * ∑ g ∈ I, triePhi (U g) (V g) :=
    hypercubeAdj_triePhi_bound I n U V hrep
  have hphi_le : ∑ g ∈ I, triePhi (U g) (V g) ≤
      (∑ g ∈ I, suppCard (U g)) + (∑ g ∈ I, suppCard (V g)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun g _ => Nat.sub_le _ 1
  have hrow : ∑ g ∈ I, suppCard (U g) ≤ k * 2 ^ n :=
    sum_sigma_suppCard_block_le (fun t => Finset.univ.image (cR t)) cR u
  have hcol : ∑ g ∈ I, suppCard (V g) ≤ k * 2 ^ n :=
    sum_sigma_suppCard_block_le (fun t => Finset.univ.image (cR t)) cC v
  have hmul : n * 2 ^ n ≤ (4 * k) * 2 ^ n := by
    have htot : n * 2 ^ n ≤ 2 * (k * 2 ^ n + k * 2 ^ n) := by omega
    linarith
  exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos n)

/-- **Linear real spiky-rank lower bound for the `n`-cube adjacency matrix:** there exist
`c > 0` and `N : ℕ` (explicitly `c = 1 / 4`, `N = 0`) such that for all `n ≥ N`,
`c * n ≤ spikyRank (hypercubeAdj ℝ n)`. -/
theorem hypercubeAdj_spikyRank_real_linear :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧
      ∀ n ≥ N, c * (n : ℝ) ≤ (spikyRank (hypercubeAdj ℝ n) : ℝ) := by
  refine ⟨1 / 4, 0, by norm_num, fun n _ => ?_⟩
  have hR : (n : ℝ) ≤ 4 * (spikyRank (hypercubeAdj ℝ n) : ℝ) := by
    exact_mod_cast hypercubeAdj_spikyRank_ge ℝ n
  linarith

end Cslib.ForMathlib.Matrix

end
