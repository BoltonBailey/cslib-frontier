/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.SubspaceRankEntropy
import CslibFrontier.Tactic.SumRing
import Mathlib.FieldTheory.Finite.Basic

/-!
# Kinser's Infinite Family of Subspace-Rank Inequalities

This module extends `CslibFrontier/Probability/SubspaceRankEntropy.lean` in namespace
`Cslib.Probability.PMF` with Kinser's infinite family of $n$-subspace rank inequalities $I_n$ for
all $n \ge 4$ and their independence from all inequalities on fewer than $n$ subspaces
([Kinser2011], `arXiv:0905.1519v3`):

1. **Kinser's $n$-subspace inequality $I_n$ over any division ring** ([Kinser2011], Theorem 1,
   eq. (2), p. 2, and §3.1, pp. 4–5):
   - `kinserExpr`: the linear functional $I_n(h)$ on `Finset (Fin n) → ℝ` for all $n \ge 4$,
     recovering Ingleton's inequality at $n = 4$ (`kinserExpr_four_eq_ingleton`).
   - `kinser_ineq_of_subspace_rank`: $0 \le I_n(\mathrm{subspaceRankVec}\, W)$ for every arrangement
     of $n \ge 4$ subspaces of a finite-dimensional vector space over any division ring $F$.
   - `kinser_ineq_subspaceRankCone`: $0 \le I_n(h)$ for all $h \in \mathrm{SubspaceRankCone}\, n$.

2. **Almost-realizable polymatroid $T_n$ and Ingleton cone separation** ([Kinser2011], §3.2,
   Proposition 3, pp. 5–6):
   - `kinserWitness n` ($T_n$): Kinser's polymatroid satisfying `kinserWitness_isPolymatroid`,
     `kinserExpr_kinserWitness` ($I_n(T_n) = -1$), and `kinserWitness_not_mem_subspaceRankCone`.
   - `ingleton_ineq_kinserWitness` and `subspaceRankCone_ssubset_ingletonCone`: for every $n \ge 5$,
     $T_n \in \mathrm{IngletonCone}\, n \setminus \mathrm{SubspaceRankCone}\, n$ (with
     `IngletonCone` and `subspaceRankCone_subset_ingletonCone` in `SubspaceRankEntropy.lean`),
     proving strict inclusion $L_n \subsetneq \mathrm{IngletonCone}\, n$.

3. **Independence from all inequalities on fewer than $n$ subspaces** ([Kinser2011], §3.2,
   Proposition 3, pp. 5–6):
   - `kinserWitness_pullback_mem_subspaceRankCone_of_lt`: for every $n \ge 5$, $k < n$, and
     arbitrary map $f : \mathrm{Fin}\, k \to \mathrm{Finset}\,(\mathrm{Fin}\, n)$, the pullback
     $S \mapsto T_n(S.\mathrm{biUnion}\, f)$ lies in `SubspaceRankCone k` (realized explicitly
     over $\mathbb{F}_2$).
   - `kinserExpr_not_conical_comb_of_lt`: for every $n \ge 5$, $I_n$ is not equal to (and cannot
     even be bounded below on `IsPolymatroid` by) any finite nonnegative combination of pullbacks
     of linear inequalities valid on `SubspaceRankCone k` for $k < n$.
   - `kinserExpr_not_pullback_of_lt`: single-pullback specialization of
     `kinserExpr_not_conical_comb_of_lt`.

## References

- [Kinser2011] R. Kinser, *New inequalities for subspace arrangements*, J. Combin. Theory Ser. A
  118(1):152–161, 2011 (`arXiv:0905.1519v3`, Theorem 1 eq. (2) p. 2, §3.1 pp. 4–5, and §3.2
  Proposition 3 pp. 5–6).
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators

/-! ### Section 1: Kinser's $n$-Subspace Inequality $I_n$ ($n \ge 4$) -/

section KinserValidity

/-- **Kinser's $n$-subspace inequality expression** ([Kinser2011], `arXiv:0905.1519v3`, Theorem 1,
eq. (2), p. 2, written as `RHS - LHS ≥ 0` on 0-indexed `Fin n` for `n ≥ 4`):
`h{0,2} + h{0,n-1} + h{1,2} + ∑_{j=0}^{n-4} (h{1,j+3} + h{j+2,j+3})`
`- (h{0,1} + h{0,2,n-1} + h{2} + ∑_{j=0}^{n-4} (h{j+3} + h{1,j+2,j+3}))`. -/
@[expose] def kinserExpr {n : ℕ} (hn : 4 ≤ n) (h : Finset (Fin n) → ℝ) : ℝ :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let rhs :=
    h {i0, i2} + h {i0, iLast} + h {i1, i2} +
      ∑ j : Fin (n - 3),
        (h {i1, ⟨j.val + 3, by omega⟩} + h {⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩})
  let lhs :=
    h {i0, i1} + h {i0, i2, iLast} + h {i2} +
      ∑ j : Fin (n - 3),
        (h {⟨j.val + 3, by omega⟩} + h {i1, ⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩})
  rhs - lhs

/-- At `n = 4`, `kinserExpr` coincides with `ingletonExpr h {2} {3} {0} {1}` ([Kinser2011],
`arXiv:0905.1519v3`, §1.2, eqs. (1)–(2), p. 2). -/
theorem kinserExpr_four_eq_ingleton (h : Finset (Fin 4) → ℝ) :
    kinserExpr (le_refl 4) h = ingletonExpr h {2} {3} {0} {1} := by
  dsimp only [kinserExpr, ingletonExpr, vecCondMutualInfo, vecMutualInfo]
  simp only [Nat.reduceSub, Fin.sum_univ_one, Fin.val_zero, Nat.zero_add,
    show ({2} ∪ {0} : Finset (Fin 4)) = {0, 2} by decide,
    show ({3} ∪ {0} : Finset (Fin 4)) = {0, 3} by decide,
    show ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} by decide,
    show ({3} ∪ {1} : Finset (Fin 4)) = {1, 3} by decide,
    show ({2} ∪ {3} : Finset (Fin 4)) = {2, 3} by decide,
    show ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} by decide,
    show ({2, 3} ∪ {0} : Finset (Fin 4)) = {0, 2, 3} by decide,
    show ({2, 3} ∪ {1} : Finset (Fin 4)) = {1, 2, 3} by decide]
  change h {0, 2} + h {0, 3} + h {1, 2} + (h {1, 3} + h {2, 3}) -
      (h {0, 1} + h {0, 2, 3} + h {2} + (h {3} + h {1, 2, 3})) = _
  ring

private theorem kinser_chain_step {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {V₁ A B C : Submodule F V} (hAV₁ : A ≤ V₁) (hAB : A ≤ B) :
    Module.finrank F ↥A + Module.finrank F ↥C + Module.finrank F ↥(V₁ ⊔ B ⊔ C) ≤
      Module.finrank F ↥(A ⊓ C) + Module.finrank F ↥(V₁ ⊔ C) + Module.finrank F ↥(B ⊔ C) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A C
  have h2 := (show (V₁ ⊔ C) ⊔ (B ⊔ C) = V₁ ⊔ B ⊔ C by ac_nf) ▸
    finrank_le_of_le_inf (le_inf (sup_le_sup_right hAV₁ C) (sup_le_sup_right hAB C))
  omega

private def kinserChain {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (W : Fin n → Submodule F V) : ℕ → Submodule F V
  | 0 => W ⟨1, by omega⟩
  | k + 1 =>
      if h : k + 2 < n then kinserChain hn W k ⊓ W ⟨k + 2, h⟩
      else kinserChain hn W k

private theorem kinserChain_le_one {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (W : Fin n → Submodule F V) (k : ℕ) :
    kinserChain hn W k ≤ W ⟨1, by omega⟩ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      unfold kinserChain
      split_ifs <;> [exact inf_le_left.trans ih; exact ih]

private theorem kinserChain_le_at {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (W : Fin n → Submodule F V) {k : ℕ} (hk : k + 2 < n) :
    kinserChain hn W (k + 1) ≤ W ⟨k + 2, hk⟩ := by
  simp only [kinserChain, hk, ↓reduceDIte, inf_le_right]

private theorem kinserChain_tail_eq {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (W : Fin n → Submodule F V) (k : ℕ) (hk : k + 1 < n) :
    kinserChain hn W k = W ⟨1, by omega⟩ ⊓ ⨅ (i : Fin n) (_ : 2 ≤ i.val ∧ i.val < k + 2), W i := by
  induction k with
  | zero =>
      simp only [kinserChain, show (⨅ (i : Fin n) (_ : 2 ≤ i.val ∧ i.val < 2), W i) = ⊤ from
        iInf_eq_top.mpr fun _ => iInf_eq_top.mpr fun h => by omega, inf_top_eq]
  | succ k ih =>
      simp only [kinserChain, hk, ↓reduceDIte, ih (by omega), inf_assoc]
      congr 1
      refine le_antisymm
        (le_iInf fun i => le_iInf fun ⟨hi1, hi2⟩ => by
          by_cases hlt : i.val < k + 2
          · exact inf_le_left.trans (iInf₂_le i ⟨hi1, hlt⟩)
          · exact (Fin.ext (by dsimp; omega) : i = ⟨k + 2, hk⟩) ▸ inf_le_right)
        (le_inf (le_iInf fun i => le_iInf fun ⟨hi1, hi2⟩ => iInf₂_le i ⟨hi1, by omega⟩)
          (iInf₂_le (⟨k + 2, hk⟩ : Fin n) ⟨by dsimp; omega, by dsimp; omega⟩))

private theorem kinser_sum_telescope {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V) :
    (Module.finrank F ↥(kinserChain hn W 1) : ℝ) -
      (Module.finrank F ↥(kinserChain hn W (n - 2)) : ℝ) ≤
      ∑ j : Fin (n - 3),
        ((Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨j.val + 3, by omega⟩) : ℝ) +
          (Module.finrank F ↥(W ⟨j.val + 2, by omega⟩ ⊔ W ⟨j.val + 3, by omega⟩) : ℝ) -
          (Module.finrank F ↥(W ⟨j.val + 3, by omega⟩) : ℝ) -
          (Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨j.val + 2, by omega⟩ ⊔
            W ⟨j.val + 3, by omega⟩) : ℝ)) := by
  have htel := Finset.sum_range_sub'
    (fun k => (Module.finrank F ↥(kinserChain hn W (k + 1)) : ℝ)) (n - 3)
  rw [show n - 3 + 1 = n - 2 by omega, ← Fin.sum_univ_eq_sum_range] at htel
  rw [← htel]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : j.val + 3 < n := by omega
  have hnat := kinser_chain_step (kinserChain_le_one hn W (j.val + 1))
    (kinserChain_le_at hn W (k := j.val) (by omega)) (C := W ⟨j.val + 3, hj⟩)
  rw [show kinserChain hn W (j.val + 1) ⊓ W ⟨j.val + 3, hj⟩ =
    kinserChain hn W (j.val + 2) by simp only [kinserChain, hj, ↓reduceDIte]] at hnat
  have hR := Nat.cast_le (α := ℝ).mpr hnat
  push_cast at hR
  linarith

private theorem kinser_base_ineq {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V) :
    Module.finrank F ↥(W ⟨0, by omega⟩ ⊔ W ⟨1, by omega⟩) +
      Module.finrank F ↥(W ⟨0, by omega⟩ ⊔ W ⟨2, by omega⟩ ⊔ W ⟨n - 1, by omega⟩) +
      Module.finrank F ↥(W ⟨2, by omega⟩) +
      Module.finrank F ↥(kinserChain hn W (n - 2)) ≤
    Module.finrank F ↥(W ⟨0, by omega⟩ ⊔ W ⟨2, by omega⟩) +
      Module.finrank F ↥(W ⟨0, by omega⟩ ⊔ W ⟨n - 1, by omega⟩) +
      Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨2, by omega⟩) +
      Module.finrank F ↥(kinserChain hn W 1) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let M : Submodule F V := ⨅ (i : Fin n) (_ : 2 ≤ i.val ∧ i.val < n), W i
  have hsubmod := (show (M ⊔ W i0) ⊔ (M ⊔ W i1) = M ⊔ W i0 ⊔ W i1 by ac_nf) ▸
    finrank_le_of_le_inf (le_inf (le_sup_left : M ≤ M ⊔ W i0) (le_sup_left : M ≤ M ⊔ W i1))
  have hMV1 := inf_comm (W i1) M ▸ Submodule.finrank_sup_add_finrank_inf_eq M (W i1)
  have h01_le := Submodule.finrank_mono
    (sup_le (le_sup_right.trans le_sup_left) le_sup_right : W i0 ⊔ W i1 ≤ M ⊔ W i0 ⊔ W i1)
  have hM2 : M ≤ W i2 := iInf₂_le i2 ⟨by dsimp [i2]; omega, by dsimp [i2]; omega⟩
  have hML : M ≤ W iLast := iInf₂_le iLast ⟨by dsimp [iLast]; omega, by dsimp [iLast]; omega⟩
  have hM0_ub := (show (W i0 ⊔ W i2) ⊔ (W i0 ⊔ W iLast) = W i0 ⊔ W i2 ⊔ W iLast by ac_nf) ▸
    finrank_le_of_le_inf (le_inf (sup_le (hM2.trans le_sup_right) le_sup_left)
      (sup_le (hML.trans le_sup_right) le_sup_left))
  have hstep0 : Module.finrank F ↥(W i1 ⊔ W i2) + Module.finrank F ↥(kinserChain hn W 1) =
      Module.finrank F ↥(W i1) + Module.finrank F ↥(W i2) := by
    rw [show kinserChain hn W 1 = W i1 ⊓ W i2 by simp [kinserChain, show 2 < n by omega, i1, i2]]
    exact Submodule.finrank_sup_add_finrank_inf_eq (W i1) (W i2)
  have htail := kinserChain_tail_eq hn W (n - 2) (by omega)
  rw [show n - 2 + 2 = n by omega] at htail
  rw [htail]
  dsimp only [i0, i1, i2, iLast, M] at hsubmod hMV1 h01_le hM0_ub hstep0 ⊢
  omega

/-- **Kinser's $n$-subspace inequality over any division ring** ([Kinser2011], `arXiv:0905.1519v3`,
Theorem 1, eq. (2), p. 2, and §3.1, pp. 4–5): every `subspaceRankVec W` for `n ≥ 4` subspaces of a
finite-dimensional vector space over any division ring `F` satisfies `0 ≤ kinserExpr hn`. -/
theorem kinser_ineq_of_subspace_rank {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V) :
    0 ≤ kinserExpr hn (subspaceRankVec W) := by
  have hbaseR := Nat.cast_le (α := ℝ).mpr (kinser_base_ineq hn W)
  push_cast at hbaseR
  have htel := kinser_sum_telescope hn W
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at htel
  unfold kinserExpr
  simp only [subspaceRankVec_pair, subspaceRankVec_triple, subspaceRankVec_singleton,
    Finset.sum_add_distrib]
  linarith

/-- Every vector in `SubspaceRankCone n` (`L_n`) satisfies Kinser's $n$-subspace inequality
`0 ≤ kinserExpr hn h` for all `n ≥ 4`. -/
theorem kinser_ineq_subspaceRankCone {n : ℕ} (hn : 4 ≤ n) {h : Finset (Fin n) → ℝ}
    (hh : h ∈ SubspaceRankCone n) : 0 ≤ kinserExpr hn h := by
  induction hh with
  | zero => simp [kinserExpr]
  | of_subspace hsub =>
      rcases hsub with ⟨F, _, _, m, W, rfl⟩
      exact kinser_ineq_of_subspace_rank hn W
  | @smul c h' hc _ ih =>
      rw [show kinserExpr hn (c • h') = c * kinserExpr hn h' by
        sum_ring [kinserExpr, Pi.smul_apply, smul_eq_mul]]
      exact mul_nonneg hc ih
  | @add h₁ h₂ _ _ ih₁ ih₂ =>
      linarith [show kinserExpr hn (h₁ + h₂) = kinserExpr hn h₁ + kinserExpr hn h₂ by
        sum_ring [kinserExpr, Pi.add_apply]]

end KinserValidity

/-! ### Section 2: Kinser's Polymatroid $T_n$ and Ingleton Separation -/

section KinserPolymatroid

/-- Edge predicate for the special pairs where Kinser's polymatroid `T_n` takes value `n - 1`
([Kinser2011], `arXiv:0905.1519v3`, §3.2, Proposition 3, p. 5, on 0-indexed `Fin n`):
pairs `{1, i}` (`i ≥ 2`), `{i - 1, i}` (`i ≥ 3`), `{0, 2}`, and `{0, n - 1}`. -/
@[expose] def kinserSpecialPair {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∃ a b : Fin n, a.val < b.val ∧ S = {a, b} ∧
    ((a.val = 1 ∧ 2 ≤ b.val) ∨
     (2 ≤ a.val ∧ b.val = a.val + 1) ∨
     (a.val = 0 ∧ b.val = 2) ∨
     (a.val = 0 ∧ b.val = n - 1))

open Classical in
/-- Kinser's almost-realizable polymatroid `T_n : Finset (Fin n) → ℝ` ([Kinser2011],
`arXiv:0905.1519v3`, §3.2, Proposition 3, p. 5):
- `T_n(∅) = 0`,
- `T_n({1}) = 2`, `T_n({i}) = n - 2` for `i ≠ 1`,
- `T_n(S) = n - 1` for `kinserSpecialPair S`,
- `T_n(S) = n` otherwise. -/
@[expose] noncomputable def kinserWitness (n : ℕ) (S : Finset (Fin n)) : ℝ :=
  if S = ∅ then 0
  else if ∃ h : 1 < n, S = {⟨1, h⟩} then 2
  else if S.card = 1 then (n - 2 : ℕ)
  else if kinserSpecialPair S then (n - 1 : ℕ)
  else (n : ℕ)

private lemma pair_eq_pair_of_ne {α : Type*} [DecidableEq α] {x y a b : α}
    (heq : ({x, y} : Finset α) = {a, b}) (hxy : x ≠ y) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hx : x ∈ ({a, b} : Finset α) := heq ▸ Finset.mem_insert_self x {y}
  have hy : y ∈ ({a, b} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  grind

private lemma kinserWitness_empty (n : ℕ) : kinserWitness n ∅ = 0 := by
  simp [kinserWitness]

private lemma kinserWitness_singleton_one {n : ℕ} (hn : 4 ≤ n) :
    kinserWitness n {⟨1, by omega⟩} = 2 := by
  simp [kinserWitness, show 1 < n by omega]

private lemma kinserWitness_singleton_ne_one {n : ℕ} {a : Fin n} (ha : a.val ≠ 1) :
    kinserWitness n {a} = (n - 2 : ℕ) := by
  have hnot1 : ¬ ∃ h : 1 < n, ({a} : Finset (Fin n)) = {⟨1, h⟩} := by
    rintro ⟨h, heq⟩
    exact ha (congrArg Fin.val (Finset.singleton_injective heq))
  simp only [kinserWitness, (Finset.singleton_nonempty a).ne_empty, hnot1, Finset.card_singleton,
    ↓reduceIte]

private lemma kinserWitness_specialPair {n : ℕ} {S : Finset (Fin n)}
    (hsp : kinserSpecialPair S) : kinserWitness n S = (n - 1 : ℕ) := by
  rcases hsp with ⟨a, b, hab, rfl, hcond⟩
  have hcard : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair fun heq => by omega
  have hnot1 : ¬ ∃ h : 1 < n, ({a, b} : Finset (Fin n)) = {⟨1, h⟩} := by
    rintro ⟨h, heq⟩
    have := congrArg Finset.card heq
    simp [hcard] at this
  simp [kinserWitness, hnot1, hcard, show kinserSpecialPair {a, b} from ⟨a, b, hab, rfl, hcond⟩]

private lemma kinserWitness_other {n : ℕ} {S : Finset (Fin n)} (hS : S ≠ ∅) (hc : S.card ≠ 1)
    (hsp : ¬ kinserSpecialPair S) : kinserWitness n S = (n : ℕ) := by
  have hnot1 : ¬ ∃ h : 1 < n, S = {⟨1, h⟩} := by
    rintro ⟨h, rfl⟩
    exact hc (Finset.card_singleton _)
  simp [kinserWitness, hS, hnot1, hc, hsp]

private lemma kinserWitness_pair_zero_one {n : ℕ} (hn : 4 ≤ n) :
    kinserWitness n {⟨0, by omega⟩, ⟨1, by omega⟩} = (n : ℝ) := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine kinserWitness_other (by simp) (by rw [Finset.card_pair hne]; omega) ?_
  rintro ⟨a, b, hab, heq, hcond⟩
  rcases pair_eq_pair_of_ne heq hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only at hab hcond <;>
    omega

private lemma kinserWitness_le_n {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) :
    kinserWitness n S ≤ (n : ℝ) := by
  unfold kinserWitness
  split_ifs <;> [exact Nat.cast_nonneg n; exact_mod_cast (by omega : 2 ≤ n);
    exact_mod_cast (by omega : n - 2 ≤ n); exact_mod_cast (by omega : n - 1 ≤ n); exact le_rfl]

private lemma kinserWitness_le_n_sub_two_of_card_one {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n)}
    (h1 : S.card = 1) : kinserWitness n S ≤ ((n - 2 : ℕ) : ℝ) := by
  simp only [kinserWitness, h1, ↓reduceIte]
  split_ifs <;> [exact Nat.cast_nonneg _; exact_mod_cast (by omega : 2 ≤ n - 2); exact le_rfl]

private lemma kinserWitness_ge_n_sub_two {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n)}
    (hS : S ≠ ∅) (hnot1 : ¬ ∃ h : 1 < n, S = {⟨1, h⟩}) :
    ((n - 2 : ℕ) : ℝ) ≤ kinserWitness n S := by
  unfold kinserWitness
  simp only [hS, ↓reduceIte, hnot1]
  split_ifs <;> [exact le_rfl; exact_mod_cast (by omega : n - 2 ≤ n - 1);
    exact_mod_cast (by omega : n - 2 ≤ n)]

private lemma kinserWitness_ge_n_sub_one {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n)}
    (hcard : 2 ≤ S.card) : ((n - 1 : ℕ) : ℝ) ≤ kinserWitness n S := by
  have hS : S ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
  have hnot1 : ¬ ∃ h : 1 < n, S = {⟨1, h⟩} := by
    rintro ⟨h, rfl⟩
    simp at hcard
  unfold kinserWitness
  simp only [hS, ↓reduceIte, hnot1, show S.card ≠ 1 by omega]
  split_ifs <;> [exact le_rfl; exact_mod_cast (by omega : n - 1 ≤ n)]

private lemma kinserWitness_eq_n_of_card_ge_three {n : ℕ} {S : Finset (Fin n)}
    (hcard : 3 ≤ S.card) : kinserWitness n S = (n : ℝ) := by
  refine kinserWitness_other (Finset.card_pos.mp (by omega)).ne_empty (by omega) ?_
  rintro ⟨a, b, _, rfl, _⟩
  linarith [Finset.card_le_two (a := a) (b := b)]

private lemma kinserWitness_ge_two {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n)} (hS : S ≠ ∅) :
    (2 : ℝ) ≤ kinserWitness n S := by
  unfold kinserWitness
  simp only [hS, ↓reduceIte]
  split_ifs <;> first | exact le_rfl | exact_mod_cast (by omega : 2 ≤ n - 2) |
    exact_mod_cast (by omega : 2 ≤ n - 1) | exact_mod_cast (by omega : 2 ≤ n)

private lemma kinserWitness_submod_disjoint {n : ℕ} (hn : 4 ≤ n) {S T : Finset (Fin n)}
    (hSne : S ≠ ∅) (hTne : T ≠ ∅) (hI : S ∩ T = ∅) :
    kinserWitness n (S ∪ T) + kinserWitness n (S ∩ T) ≤
      kinserWitness n S + kinserWitness n T := by
  rw [hI, kinserWitness_empty, add_zero]
  have hUle := kinserWitness_le_n hn (S ∪ T)
  have hn2 : (2 : ℝ) + ((n - 2 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (by omega : 2 + (n - 2) = n)
  by_cases hS1 : ∃ h : 1 < n, S = ({⟨1, h⟩} : Finset (Fin n))
  · have hTnot1 : ¬ ∃ h : 1 < n, T = ({⟨1, h⟩} : Finset (Fin n)) := by
      rintro ⟨h', rfl⟩
      rcases hS1 with ⟨h, rfl⟩
      exact Finset.notMem_empty (⟨1, h⟩ : Fin n)
        (hI ▸ (by simp : (⟨1, h⟩ : Fin n) ∈ ({⟨1, h⟩} : Finset (Fin n)) ∩ {⟨1, h'⟩}))
    linarith [kinserWitness_ge_two hn hSne, kinserWitness_ge_n_sub_two hn hTne hTnot1]
  · linarith [kinserWitness_ge_n_sub_two hn hSne hS1, kinserWitness_ge_two hn hTne]

private lemma kinserWitness_submod_nonempty_inter {n : ℕ} (hn : 4 ≤ n) {S T : Finset (Fin n)}
    (hST : ¬ S ⊆ T) (hTS : ¬ T ⊆ S) (hInon : (S ∩ T).Nonempty) :
    kinserWitness n (S ∪ T) + kinserWitness n (S ∩ T) ≤
      kinserWitness n S + kinserWitness n T := by
  have hlt : ∀ {A B : Finset (Fin n)}, ¬ A ⊆ B → (A ∩ B).card < A.card := fun hAB =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left, fun h => hAB (h ▸ Finset.inter_subset_right)⟩)
  have hSlt := hlt hST
  have hTlt : (S ∩ T).card < T.card := Finset.inter_comm S T ▸ hlt hTS
  have hIpos : 1 ≤ (S ∩ T).card := Finset.one_le_card.mpr hInon
  have hUle := kinserWitness_le_n hn (S ∪ T)
  by_cases hI1 : (S ∩ T).card = 1
  · have hnar : (n : ℝ) + ((n - 2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + (n - 2) = (n - 1) + (n - 1))
    linarith [kinserWitness_le_n_sub_two_of_card_one hn hI1,
      kinserWitness_ge_n_sub_one hn (by omega : 2 ≤ S.card),
      kinserWitness_ge_n_sub_one hn (by omega : 2 ≤ T.card)]
  · rw [kinserWitness_eq_n_of_card_ge_three (by omega : 3 ≤ S.card),
      kinserWitness_eq_n_of_card_ge_three (by omega : 3 ≤ T.card)]
    linarith [kinserWitness_le_n hn (S ∩ T)]

/-- `kinserWitness n` is a Shannon polymatroid for every `n ≥ 4` ([Kinser2011],
`arXiv:0905.1519v3`, §3.2, p. 5). -/
theorem kinserWitness_isPolymatroid {n : ℕ} (hn : 4 ≤ n) :
    IsPolymatroid (kinserWitness n) where
  empty_eq := kinserWitness_empty n
  mono {S T} hST := by
    by_cases hEq : S = T
    · rw [hEq]
    · by_cases hS : S = ∅
      · rw [hS, kinserWitness_empty]
        exact (by norm_num : (0 : ℝ) ≤ 2).trans (kinserWitness_ge_two hn (hS ▸ Ne.symm hEq))
      · have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS)
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hEq⟩)
        by_cases hT3 : 3 ≤ T.card
        · exact kinserWitness_eq_n_of_card_ge_three hT3 ▸ kinserWitness_le_n hn S
        · exact (kinserWitness_le_n_sub_two_of_card_one hn (by omega)).trans <|
            (Nat.cast_le.mpr (by omega : n - 2 ≤ n - 1)).trans
              (kinserWitness_ge_n_sub_one hn (by omega))
  submod S T := by
    by_cases hST : S ⊆ T
    · rw [Finset.union_eq_right.mpr hST, Finset.inter_eq_left.mpr hST, add_comm]
    · by_cases hTS : T ⊆ S
      · rw [Finset.union_eq_left.mpr hTS, Finset.inter_eq_right.mpr hTS]
      · by_cases hI : S ∩ T = ∅
        · exact kinserWitness_submod_disjoint hn (fun h => hST (h ▸ Finset.empty_subset T))
            (fun h => hTS (h ▸ Finset.empty_subset S)) hI
        · exact kinserWitness_submod_nonempty_inter hn hST hTS
            (Finset.ne_empty_iff_nonempty.mp hI)

private lemma kinserWitness_triple_of_ne {n : ℕ} {a b c : Fin n}
    (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (hbc : b.val ≠ c.val) :
    kinserWitness n {a, b, c} = (n : ℝ) := by
  apply kinserWitness_eq_n_of_card_ge_three
  have h1 : a ≠ b := fun h => hab (congrArg Fin.val h)
  have h2 : a ≠ c := fun h => hac (congrArg Fin.val h)
  have h3 : b ≠ c := fun h => hbc (congrArg Fin.val h)
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

/-- Kinser's polymatroid `T_n` violates `kinserExpr hn` by exact `-1` for every `n ≥ 4`
([Kinser2011], `arXiv:0905.1519v3`, §3.2, p. 5). -/
theorem kinserExpr_kinserWitness {n : ℕ} (hn : 4 ≤ n) :
    kinserExpr hn (kinserWitness n) = -1 := by
  dsimp only [kinserExpr]
  have hsp {a b : Fin n} (hab : a.val < b.val)
      (hc : (a.val = 1 ∧ 2 ≤ b.val) ∨ (2 ≤ a.val ∧ b.val = a.val + 1) ∨
        (a.val = 0 ∧ b.val = 2) ∨ (a.val = 0 ∧ b.val = n - 1)) :
      kinserWitness n {a, b} = (n - 1 : ℕ) := kinserWitness_specialPair ⟨a, b, hab, rfl, hc⟩
  rw [hsp (by dsimp; omega) (by dsimp; omega), hsp (by dsimp; omega) (by dsimp; omega),
    hsp (by dsimp; omega) (by dsimp; omega), kinserWitness_pair_zero_one hn,
    kinserWitness_triple_of_ne (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
    kinserWitness_singleton_ne_one (by dsimp; omega),
    Finset.sum_congr rfl (g := fun _ => ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ)) fun j _ => by
      rw [hsp (by dsimp; omega) (by dsimp; omega), hsp (by dsimp; omega) (by dsimp; omega)],
    Finset.sum_const,
    Finset.sum_congr rfl (g := fun _ => ((n - 2 : ℕ) : ℝ) + (n : ℝ)) fun j _ => by
      rw [kinserWitness_singleton_ne_one (by dsimp; omega),
        kinserWitness_triple_of_ne (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)],
    Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Kinser's polymatroid `T_n` does not lie in `SubspaceRankCone n` for any `n ≥ 4`. -/
theorem kinserWitness_not_mem_subspaceRankCone {n : ℕ} (hn : 4 ≤ n) :
    kinserWitness n ∉ SubspaceRankCone n := fun hh => by
  linarith [kinser_ineq_subspaceRankCone hn hh, kinserExpr_kinserWitness hn]

end KinserPolymatroid

/-! ### Section 3: Full `< n`-Subspace Realizability and Conical Independence (Proposition 3) -/

section KinserProp3

private def cycleCoord {n : ℕ} (hn : 5 ≤ n) (k : ℕ) : Fin n :=
  ⟨k % (n - 1), by have := Nat.mod_lt k (by omega : 0 < n - 1); omega⟩

private def kinserCycleIdx {n : ℕ} (x : Fin n) : ℕ :=
  if x.val = 0 then n - 2 else x.val - 2

private def kinserCycleSub {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {v | v (cycleCoord hn k) = 0 ∧ v (cycleCoord hn (k + 1)) = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ hv := ⟨by simp [hv.1], by simp [hv.2]⟩

private def kinserConstVec {n : ℕ} : Fin n → ZMod 2 :=
  fun i => if i.val < n - 1 then 1 else 0

private def kinserDiagSub {n : ℕ} (hn : 5 ≤ n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {kinserConstVec, Pi.single ⟨n - 1, by omega⟩ (1 : ZMod 2)}

private def kinserLeftVec {n : ℕ} (m : Fin n) : Fin n → ZMod 2 :=
  fun i => if i.val ≤ m.val - 2 then 1 else 0

private def kinserRightVec {n : ℕ} (m : Fin n) : Fin n → ZMod 2 :=
  fun i => if m.val - 1 ≤ i.val ∧ i.val < n - 1 then 1 else 0

private def kinserSplitDiagSub {n : ℕ} (m : Fin n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {kinserLeftVec m, kinserRightVec m}

private def kinserSub {n : ℕ} (hn : 5 ≤ n) (D : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  if x.val = 1 then D else kinserCycleSub hn (kinserCycleIdx x)

private lemma kinserConstVec_mem_kinserDiagSub {n : ℕ} (hn : 5 ≤ n) :
    kinserConstVec ∈ kinserDiagSub hn :=
  Submodule.subset_span (Set.mem_insert _ _)

private lemma kinserConstVec_mem_kinserSplitDiagSub {n : ℕ} {m : Fin n} (hm : 2 ≤ m.val) :
    kinserConstVec ∈ kinserSplitDiagSub m := by
  have hadd : kinserLeftVec m + kinserRightVec m = kinserConstVec := funext fun i => by
    simp only [Pi.add_apply, kinserLeftVec, kinserRightVec, kinserConstVec]
    split_ifs <;> first | omega | simp
  exact hadd ▸ Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma finrank_span_pair_of_coords {n : ℕ} {v₁ v₂ : Fin n → ZMod 2} {i₁ i₂ : Fin n}
    (h11 : v₁ i₁ = 1) (h21 : v₂ i₁ = 0) (h12 : v₁ i₂ = 0) (h22 : v₂ i₂ = 1) :
    Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) ({v₁, v₂} : Set (Fin n → ZMod 2))) = 2 := by
  have hli : LinearIndependent (ZMod 2) ![v₁, v₂] :=
    Fintype.linearIndependent_iff.mpr fun g hg i => by
      have e1 := congrFun hg i₁
      have e2 := congrFun hg i₂
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Pi.zero_apply, h11, h21, h12, h22, mul_one, mul_zero,
        add_zero, zero_add] at e1 e2
      fin_cases i <;> assumption
  rw [show ({v₁, v₂} : Set _) = Set.range ![v₁, v₂] by ext; simp [or_comm],
    finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_ker_dual_eq {n : ℕ} (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    {v : Fin n → ZMod 2} (hv : φ v ≠ 0) :
    Module.finrank (ZMod 2) ↥(LinearMap.ker φ) = n - 1 :=
  Nat.eq_sub_of_add_eq <| (Module.Dual.finrank_ker_add_one_of_ne_zero fun h0 =>
    hv (by simp [h0])).trans (Module.finrank_fin_fun (ZMod 2))

private lemma finrank_kinserSplitDiagSub {n : ℕ} (hn : 5 ≤ n) {m : Fin n} (hm : 2 ≤ m.val) :
    Module.finrank (ZMod 2) ↥(kinserSplitDiagSub m) = 2 :=
  finrank_span_pair_of_coords (i₁ := ⟨0, by omega⟩) (i₂ := ⟨n - 2, by omega⟩)
    (by simp [kinserLeftVec]) (by simp [kinserRightVec, show ¬ (m.val - 1 ≤ 0) by omega])
    (by simp [kinserLeftVec, show ¬ (n - 2 ≤ m.val - 2) by omega])
    (by simp [kinserRightVec, show m.val - 1 ≤ n - 2 by omega, show n - 2 < n - 1 by omega])

private lemma finrank_kinserDiagSub {n : ℕ} (hn : 5 ≤ n) :
    Module.finrank (ZMod 2) ↥(kinserDiagSub hn) = 2 :=
  finrank_span_pair_of_coords (i₁ := ⟨0, by omega⟩) (i₂ := ⟨n - 1, by omega⟩)
    (by simp [kinserConstVec, show 0 < n - 1 by omega])
    (by simp [Pi.single_eq_of_ne (show (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ by
      simp [Fin.ext_iff]; omega)])
    (by simp [kinserConstVec]) (Pi.single_eq_same ..)

private lemma kinserSplitDiagSub_sup_cycleSub_zero_eq_top {n : ℕ} (hn : 5 ≤ n) {m : Fin n}
    (hm : 2 ≤ m.val) :
    kinserSplitDiagSub m ⊔ kinserCycleSub hn (n - 2) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  let w : Fin n → ZMod 2 :=
    v ⟨0, by omega⟩ • kinserLeftVec m + v ⟨n - 2, by omega⟩ • kinserRightVec m
  have hw : w ∈ kinserSplitDiagSub m := Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hvw : v - w ∈ kinserCycleSub hn (n - 2) :=
    ⟨by rw [show cycleCoord hn (n - 2) = ⟨n - 2, by omega⟩ from
          Fin.ext (Nat.mod_eq_of_lt (by omega))]
        simp [w, kinserLeftVec, kinserRightVec, show ¬ (n - 2 ≤ m.val - 2) by omega,
          show m.val - 1 ≤ n - 2 by omega, show n - 2 < n - 1 by omega],
     by rw [show cycleCoord hn (n - 2 + 1) = ⟨0, by omega⟩ from
          Fin.ext (by dsimp only [cycleCoord]; rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_self])]
        simp [w, kinserLeftVec, kinserRightVec, show ¬ (m.val - 1 ≤ 0) by omega]⟩
  exact (show v = w + (v - w) by abel) ▸ Submodule.add_mem_sup hw hvw

private lemma cycleCoord_ne_add {n : ℕ} (hn : 5 ≤ n) (k d : ℕ) (hd1 : 1 ≤ d) (hd2 : d < n - 1) :
    cycleCoord hn k ≠ cycleCoord hn (k + d) := by
  intro h
  have hval := congrArg Fin.val h
  dsimp only [cycleCoord] at hval
  rw [Nat.add_mod, Nat.mod_eq_of_lt hd2] at hval
  have hlt := Nat.mod_lt k (by omega : 0 < n - 1)
  by_cases htop : k % (n - 1) + d < n - 1
  · rw [Nat.mod_eq_of_lt htop] at hval
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n - 1 ≤ k % (n - 1) + d),
      Nat.mod_eq_of_lt (by omega : k % (n - 1) + d - (n - 1) < n - 1)] at hval
    omega

private lemma cycleCoord_ne_succ {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    cycleCoord hn k ≠ cycleCoord hn (k + 1) :=
  cycleCoord_ne_add hn k 1 le_rfl (by omega)

private lemma finrank_kinserCycleSub {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    Module.finrank (ZMod 2) ↥(kinserCycleSub hn k) = n - 2 := by
  let c₀ := cycleCoord hn k
  let c₁ := cycleCoord hn (k + 1)
  have hne : c₀ ≠ c₁ := cycleCoord_ne_succ hn k
  let f : (Fin n → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun v => (v c₀, v c₁), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker f = kinserCycleSub hn k := by
    ext v
    simp [LinearMap.mem_ker, f, kinserCycleSub, Prod.ext_iff, c₀, c₁]
  have hsurj : LinearMap.range f = ⊤ := eq_top_iff.mpr fun ⟨a, b⟩ _ =>
    ⟨a • Pi.single c₀ 1 + b • Pi.single c₁ 1, by
      simp [f, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, hker, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun] at hrn
  omega

private lemma finrank_sup_kinserCycleSub_eq {n : ℕ} (hn : 5 ≤ n) (k : ℕ)
    {s : Set (Fin n → ZMod 2)} (hconst : kinserConstVec ∈ Submodule.span (ZMod 2) s)
    (hker : ∀ v ∈ s, v (cycleCoord hn k) = v (cycleCoord hn (k + 1))) :
    Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) s ⊔ kinserCycleSub hn k) = n - 1 := by
  let c₀ := cycleCoord hn k
  let c₁ := cycleCoord hn (k + 1)
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => v c₀ - v c₁
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have heq : Submodule.span (ZMod 2) s ⊔ kinserCycleSub hn k = LinearMap.ker φ := le_antisymm
    (sup_le (Submodule.span_le.mpr fun v hv => sub_eq_zero.mpr (hker v hv))
      (fun _ hv => by simp [φ, c₀, c₁, hv.1, hv.2]))
    fun v hv => by
      have hv2 : v - v c₀ • kinserConstVec ∈ kinserCycleSub hn k :=
        ⟨by simp [kinserConstVec, c₀, cycleCoord, Nat.mod_lt k (by omega : 0 < n - 1)],
         by simp [kinserConstVec, c₁, cycleCoord, Nat.mod_lt (k + 1) (by omega : 0 < n - 1),
           sub_eq_zero.mp hv]⟩
      exact (show v = v c₀ • kinserConstVec + (v - v c₀ • kinserConstVec) by abel) ▸
        Submodule.add_mem_sup (Submodule.smul_mem _ _ hconst) hv2
  rw [heq]
  exact finrank_ker_dual_eq φ (v := Pi.single c₀ 1) <| by
    simp [φ, c₀, c₁, Pi.single_eq_same, Pi.single_eq_of_ne (cycleCoord_ne_succ hn k).symm]

private lemma kinserCycleSub_sup_adj_eq_ker {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    kinserCycleSub hn k ⊔ kinserCycleSub hn (k + 1) =
      LinearMap.ker
        ({ toFun := fun v : Fin n → ZMod 2 => v (cycleCoord hn (k + 1))
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
  let c₀ := cycleCoord hn k
  let c₁ := cycleCoord hn (k + 1)
  let c₂ := cycleCoord hn (k + 2)
  have h01 : c₀ ≠ c₁ := cycleCoord_ne_succ hn k
  have h02 : c₀ ≠ c₂ := cycleCoord_ne_add hn k 2 (by omega) (by omega)
  refine le_antisymm (sup_le (fun _ hv => hv.2) (fun _ hv => hv.1)) fun v hv => ?_
  have hv1 : v c₀ • Pi.single c₀ 1 ∈ kinserCycleSub hn (k + 1) :=
    ⟨by simp [c₁, Pi.single_eq_of_ne h01.symm], by simp [c₂, Pi.single_eq_of_ne h02.symm]⟩
  have hv2 : v - v c₀ • Pi.single c₀ 1 ∈ kinserCycleSub hn k :=
    ⟨by simp [c₀, Pi.single_eq_same],
     by simp [c₁, show v c₁ = 0 from hv, Pi.single_eq_of_ne h01.symm]⟩
  exact (show v = (v - v c₀ • Pi.single c₀ 1) + v c₀ • Pi.single c₀ 1 by abel) ▸
    Submodule.add_mem_sup hv2 hv1

private lemma kinserCycleSub_sup_nonadj_eq_top {n : ℕ} (hn : 5 ≤ n) {k l : ℕ}
    (h0 : cycleCoord hn k ≠ cycleCoord hn l) (h1 : cycleCoord hn k ≠ cycleCoord hn (l + 1))
    (h2 : cycleCoord hn (k + 1) ≠ cycleCoord hn l)
    (h3 : cycleCoord hn (k + 1) ≠ cycleCoord hn (l + 1)) :
    kinserCycleSub hn k ⊔ kinserCycleSub hn l = ⊤ := by
  rw [eq_top_iff]
  intro v _
  let c₀ := cycleCoord hn k
  let c₁ := cycleCoord hn (k + 1)
  have hne : c₀ ≠ c₁ := cycleCoord_ne_succ hn k
  let w : Fin n → ZMod 2 := v c₀ • Pi.single c₀ 1 + v c₁ • Pi.single c₁ 1
  have hw : w ∈ kinserCycleSub hn l :=
    ⟨by simp [w, c₀, c₁, Pi.single_eq_of_ne h0.symm, Pi.single_eq_of_ne h2.symm],
     by simp [w, c₀, c₁, Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne h3.symm]⟩
  have hvw : v - w ∈ kinserCycleSub hn k :=
    ⟨by simp [w, c₀, c₁, Pi.single_eq_same, Pi.single_eq_of_ne hne],
     by simp [w, c₀, c₁, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]⟩
  exact (show v = (v - w) + w by abel) ▸ Submodule.add_mem_sup hvw hw

private lemma kinserSub_sup_cycleAdj_eq_top {n : ℕ} (hn : 5 ≤ n)
    {D : Submodule (ZMod 2) (Fin n → ZMod 2)} (hD : kinserConstVec ∈ D) (k : ℕ) :
    D ⊔ (kinserCycleSub hn k ⊔ kinserCycleSub hn (k + 1)) = ⊤ := by
  rw [kinserCycleSub_sup_adj_eq_ker hn k, eq_top_iff]
  intro v _
  let c₁ := cycleCoord hn (k + 1)
  have hv2 : (v - v c₁ • kinserConstVec : Fin n → ZMod 2) c₁ = 0 := by
    simp [kinserConstVec, c₁, cycleCoord, Nat.mod_lt (k + 1) (by omega : 0 < n - 1)]
  exact (show v = v c₁ • kinserConstVec + (v - v c₁ • kinserConstVec) by abel) ▸
    Submodule.add_mem_sup (D.smul_mem _ hD) hv2

private lemma kinserCycleSub_mod_eq {n : ℕ} (hn : 5 ≤ n) {k l : ℕ}
    (h : k % (n - 1) = l % (n - 1)) : kinserCycleSub hn k = kinserCycleSub hn l := by
  have hc0 : cycleCoord hn k = cycleCoord hn l := Fin.ext h
  have hc1 : cycleCoord hn (k + 1) = cycleCoord hn (l + 1) :=
    Fin.ext (by dsimp only [cycleCoord]; rw [Nat.add_mod k 1, Nat.add_mod l 1, h])
  ext v
  simp [kinserCycleSub, hc0, hc1]

private lemma succ_mod_eq_iff {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + 1) % m = b ↔ a + 1 = b ∨ (a + 1 = m ∧ b = 0) := by
  by_cases h : a + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show a + 1 = m by omega, Nat.mod_self]
    omega

private lemma kinserCycleIdx_lt {n : ℕ} (hn : 5 ≤ n) (x : Fin n) :
    kinserCycleIdx x < n - 1 := by
  unfold kinserCycleIdx
  split_ifs <;> omega

private lemma kinserCycleIdx_ne_of_ne {n : ℕ} (hn : 5 ≤ n) {x y : Fin n}
    (hx : x.val ≠ 1) (hy : y.val ≠ 1) (hxy : x ≠ y) :
    kinserCycleIdx x ≠ kinserCycleIdx y := by
  unfold kinserCycleIdx
  split_ifs <;> intro h <;> exact hxy (Fin.ext (by omega))

private lemma kinserSpecialPair_iff_cycleAdj {n : ℕ} (hn : 5 ≤ n) {x y : Fin n}
    (hx : x.val ≠ 1) (hy : y.val ≠ 1) (hxy : x ≠ y) :
    kinserSpecialPair ({x, y} : Finset (Fin n)) ↔
      (kinserCycleIdx x + 1) % (n - 1) = kinserCycleIdx y ∨
      (kinserCycleIdx y + 1) % (n - 1) = kinserCycleIdx x := by
  rw [succ_mod_eq_iff (kinserCycleIdx_lt hn x) (kinserCycleIdx_lt hn y),
    succ_mod_eq_iff (kinserCycleIdx_lt hn y) (kinserCycleIdx_lt hn x)]
  constructor
  · rintro ⟨a, b, hab, heq, hcond⟩
    unfold kinserCycleIdx
    rcases pair_eq_pair_of_ne heq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega
  · suffices ∀ {u v : Fin n}, u.val ≠ 1 → v.val ≠ 1 → u.val < v.val →
        (kinserCycleIdx u + 1 = kinserCycleIdx v ∨
          (kinserCycleIdx u + 1 = n - 1 ∧ kinserCycleIdx v = 0) ∨
         kinserCycleIdx v + 1 = kinserCycleIdx u ∨
          (kinserCycleIdx v + 1 = n - 1 ∧ kinserCycleIdx u = 0)) →
        kinserSpecialPair ({u, v} : Finset (Fin n)) by
      intro hadj
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact this hx hy hlt (by tauto)
      · exact Finset.pair_comm y x ▸ this hy hx hgt (by tauto)
    intro u v hu hv hlt h
    unfold kinserCycleIdx at h
    exact ⟨u, v, hlt, rfl, by split_ifs at h <;> omega⟩

private lemma kinserSpecialPair_no_triangle {n : ℕ} (hn : 5 ≤ n) {x y z : Fin n}
    (hx : x.val ≠ 1) (hy : y.val ≠ 1) (hz : z.val ≠ 1) (hxy' : x ≠ y) (hyz' : y ≠ z) (hxz' : x ≠ z)
    (hxy : kinserSpecialPair ({x, y} : Finset (Fin n)))
    (hyz : kinserSpecialPair ({y, z} : Finset (Fin n)))
    (hxz : kinserSpecialPair ({x, z} : Finset (Fin n))) : False := by
  simp only [kinserSpecialPair_iff_cycleAdj hn hx hy hxy',
    kinserSpecialPair_iff_cycleAdj hn hy hz hyz', kinserSpecialPair_iff_cycleAdj hn hx hz hxz',
    succ_mod_eq_iff (kinserCycleIdx_lt hn _) (kinserCycleIdx_lt hn _)] at hxy hyz hxz
  omega

private lemma kinserElem_pair_eq_top_or_adj {n : ℕ} (hn : 5 ≤ n)
    (D : Submodule (ZMod 2) (Fin n → ZMod 2)) {x y : Fin n}
    (hx : x.val ≠ 1) (hy : y.val ≠ 1) (hxy : x ≠ y) :
    (kinserSpecialPair ({x, y} : Finset (Fin n)) ∧
      ∃ k : ℕ, kinserSub hn D x ⊔ kinserSub hn D y =
        kinserCycleSub hn k ⊔ kinserCycleSub hn (k + 1)) ∨
    (¬ kinserSpecialPair ({x, y} : Finset (Fin n)) ∧
      kinserSub hn D x ⊔ kinserSub hn D y = ⊤) := by
  have heq_sub : kinserSub hn D x ⊔ kinserSub hn D y =
      kinserCycleSub hn (kinserCycleIdx x) ⊔ kinserCycleSub hn (kinserCycleIdx y) := by
    simp [kinserSub, hx, hy]
  have hkx := kinserCycleIdx_lt hn x
  have hky := kinserCycleIdx_lt hn y
  by_cases hadj : (kinserCycleIdx x + 1) % (n - 1) = kinserCycleIdx y ∨
      (kinserCycleIdx y + 1) % (n - 1) = kinserCycleIdx x
  · refine Or.inl ⟨(kinserSpecialPair_iff_cycleAdj hn hx hy hxy).mpr hadj, ?_⟩
    rw [heq_sub]
    rcases hadj with h1 | h2
    · exact ⟨kinserCycleIdx x, by
        rw [kinserCycleSub_mod_eq hn (k := kinserCycleIdx y) (l := kinserCycleIdx x + 1)
          (by rw [h1, Nat.mod_eq_of_lt hky])]⟩
    · exact ⟨kinserCycleIdx y, by
        rw [sup_comm, kinserCycleSub_mod_eq hn (k := kinserCycleIdx x) (l := kinserCycleIdx y + 1)
          (by rw [h2, Nat.mod_eq_of_lt hkx])]⟩
  · refine Or.inr ⟨mt (kinserSpecialPair_iff_cycleAdj hn hx hy hxy).mp hadj, ?_⟩
    push Not at hadj
    have hkne := kinserCycleIdx_ne_of_ne hn hx hy hxy
    rw [heq_sub]
    refine kinserCycleSub_sup_nonadj_eq_top hn ?_ ?_ ?_ ?_
    · simp [cycleCoord, Fin.ext_iff, Nat.mod_eq_of_lt hkx, Nat.mod_eq_of_lt hky, hkne]
    · simp [cycleCoord, Fin.ext_iff, Nat.mod_eq_of_lt hkx, Ne.symm hadj.2]
    · simp [cycleCoord, Fin.ext_iff, Nat.mod_eq_of_lt hky, hadj.1]
    · intro h
      have hm := Nat.mod_lt (kinserCycleIdx y + 1) (by omega : 0 < n - 1)
      have h1 := (succ_mod_eq_iff hkx hm).mp (congrArg Fin.val h)
      have h2 := (succ_mod_eq_iff hky hm).mp rfl
      exact hkne (by omega)

private lemma biSup_kinserSub_eq_top_of_card_ge_three {n : ℕ} (hn : 5 ≤ n)
    {D : Submodule (ZMod 2) (Fin n → ZMod 2)} (hD : kinserConstVec ∈ D)
    {S : Finset (Fin n)} (hcard : 3 ≤ S.card) :
    (⨆ x ∈ S, kinserSub hn D x) = ⊤ := by
  have hsub : 1 < (S.erase ⟨1, by omega⟩).card := by
    have := Finset.card_sub_one_le_card_erase (s := S) (a := ⟨1, by omega⟩)
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hsub
  have hxS := Finset.mem_of_mem_erase hx
  have hyS := Finset.mem_of_mem_erase hy
  have hx1 : x.val ≠ 1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hx)
  have hy1 : y.val ≠ 1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hy)
  have hxy_le : kinserSub hn D x ⊔ kinserSub hn D y ≤ ⨆ z ∈ S, kinserSub hn D z :=
    sup_le (le_biSup (kinserSub hn D) hxS) (le_biSup (kinserSub hn D) hyS)
  rcases kinserElem_pair_eq_top_or_adj hn D hx1 hy1 hxy with ⟨hsp_xy, k, hk⟩ | ⟨_, htop⟩
  · obtain ⟨z, hzS, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      ((Finset.card_le_two (a := x) (b := y)).trans_lt (by omega : 2 < S.card))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
    by_cases hz1 : z.val = 1
    · rw [eq_top_iff, ← kinserSub_sup_cycleAdj_eq_top hn hD k, ← hk]
      exact sup_le ((by simp [kinserSub, hz1] : D ≤ kinserSub hn D z).trans
        (le_biSup (kinserSub hn D) hzS)) hxy_le
    · rcases kinserElem_pair_eq_top_or_adj hn D hx1 hz1 (Ne.symm hz_not.1) with
        ⟨hsp_xz, _, _⟩ | ⟨_, htop⟩
      · rcases kinserElem_pair_eq_top_or_adj hn D hy1 hz1 (Ne.symm hz_not.2) with
          ⟨hsp_yz, _, _⟩ | ⟨_, htop⟩
        · exact (kinserSpecialPair_no_triangle hn hx1 hy1 hz1 hxy (Ne.symm hz_not.2)
            (Ne.symm hz_not.1) hsp_xy hsp_yz hsp_xz).elim
        · exact eq_top_iff.mpr (htop ▸ sup_le (le_biSup _ hyS) (le_biSup _ hzS))
      · exact eq_top_iff.mpr (htop ▸ sup_le (le_biSup _ hxS) (le_biSup _ hzS))
  · exact eq_top_iff.mpr (htop ▸ hxy_le)

private lemma finrank_biSup_kinserSub {n : ℕ} (hn : 5 ≤ n)
    {D : Submodule (ZMod 2) (Fin n → ZMod 2)} (hD_const : kinserConstVec ∈ D)
    (hD_rank : Module.finrank (ZMod 2) ↥D = 2) {badPair : Finset (Fin n)}
    (hD_pair : ∀ y : Fin n, y.val ≠ 1 → ({⟨1, by omega⟩, y} : Finset (Fin n)) ≠ badPair →
      (Module.finrank (ZMod 2) ↥(D ⊔ kinserCycleSub hn (kinserCycleIdx y)) : ℝ) =
        kinserWitness n {⟨1, by omega⟩, y})
    {S : Finset (Fin n)} (hne : S ≠ badPair) :
    (Module.finrank (ZMod 2) ↥(⨆ x ∈ S, kinserSub hn D x) : ℝ) = kinserWitness n S := by
  by_cases hS : S = ∅
  · subst hS
    simp [kinserWitness_empty]
  · by_cases hS1 : S.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1
      rw [Finset.iSup_singleton]
      by_cases hx1 : x.val = 1
      · rw [show kinserSub hn D x = D by simp [kinserSub, hx1], hD_rank,
          show x = ⟨1, by omega⟩ from Fin.ext hx1, kinserWitness_singleton_one (by omega),
          Nat.cast_ofNat]
      · rw [show kinserSub hn D x = kinserCycleSub hn (kinserCycleIdx x) by simp [kinserSub, hx1],
          finrank_kinserCycleSub hn, kinserWitness_singleton_ne_one hx1]
    · by_cases hS3 : 3 ≤ S.card
      · rw [biSup_kinserSub_eq_top_of_card_ge_three hn hD_const hS3, finrank_top,
          Module.finrank_fin_fun, kinserWitness_eq_n_of_card_ge_three hS3]
      · obtain ⟨x, y, hxy, rfl⟩ := (Finset.card_eq_two (s := S)).mp (by
          have := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS)
          omega)
        rw [Finset.iSup_insert, Finset.iSup_singleton]
        have h1 {a b : Fin n} (ha : a.val = 1) (hb : b.val ≠ 1)
            (hne' : ({a, b} : Finset (Fin n)) ≠ badPair) :
            (Module.finrank (ZMod 2) ↥(kinserSub hn D a ⊔ kinserSub hn D b) : ℝ) =
              kinserWitness n {a, b} := by
          have h1n : 1 < n := by omega
          obtain rfl : a = ⟨1, h1n⟩ := Fin.ext ha
          rw [show kinserSub hn D ⟨1, h1n⟩ = D by simp [kinserSub],
            show kinserSub hn D b = kinserCycleSub hn (kinserCycleIdx b) by simp [kinserSub, hb]]
          exact hD_pair b hb hne'
        by_cases hx1 : x.val = 1
        · exact h1 hx1 (fun h => hxy (Fin.ext (hx1.trans h.symm))) hne
        · by_cases hy1 : y.val = 1
          · rw [sup_comm, Finset.pair_comm]
            exact h1 hy1 hx1 (Finset.pair_comm x y ▸ hne)
          · rcases kinserElem_pair_eq_top_or_adj hn D hx1 hy1 hxy with ⟨hsp, k, hk⟩ | ⟨hnsp, htop⟩
            · rw [hk, kinserCycleSub_sup_adj_eq_ker hn k, kinserWitness_specialPair hsp,
                finrank_ker_dual_eq _ (v := Pi.single (cycleCoord hn (k + 1)) 1) (by simp)]
            · rw [htop, finrank_top, Module.finrank_fin_fun,
                kinserWitness_other (by simp) (by rw [Finset.card_pair hxy]; omega) hnsp]

private lemma finrank_biSup_kinserElemSub {n : ℕ} (hn : 5 ≤ n) {S : Finset (Fin n)}
    (hne01 : S ≠ {⟨0, by omega⟩, ⟨1, by omega⟩}) :
    (Module.finrank (ZMod 2) ↥(⨆ x ∈ S, kinserSub hn (kinserDiagSub hn) x) : ℝ) =
      kinserWitness n S := by
  refine finrank_biSup_kinserSub hn (kinserConstVec_mem_kinserDiagSub hn)
    (finrank_kinserDiagSub hn) (fun y hy1 hy_ne => ?_) hne01
  have hy0 : y.val ≠ 0 := fun h =>
    hy_ne (by rw [show y = ⟨0, by omega⟩ from Fin.ext h, Finset.pair_comm])
  have hneL (j : ℕ) : cycleCoord hn j ≠ ⟨n - 1, by omega⟩ :=
    Fin.ne_of_val_ne (Nat.mod_lt j (by omega : 0 < n - 1)).ne
  rw [kinserDiagSub, finrank_sup_kinserCycleSub_eq hn _ (kinserConstVec_mem_kinserDiagSub hn) (by
      rintro _ (rfl | rfl)
      · simp [kinserConstVec, cycleCoord, Nat.mod_lt _ (by omega : 0 < n - 1)]
      · simp [Pi.single_eq_of_ne (hneL _)]),
    kinserWitness_specialPair ⟨⟨1, by omega⟩, y, by dsimp; omega, rfl, Or.inl ⟨rfl, by omega⟩⟩]

private lemma finrank_biSup_kinserSplitElemSub {n : ℕ} (hn : 5 ≤ n) {m : Fin n} (hm : 2 ≤ m.val)
    {S : Finset (Fin n)} (hnem : S ≠ {⟨1, by omega⟩, m}) :
    (Module.finrank (ZMod 2) ↥(⨆ x ∈ S, kinserSub hn (kinserSplitDiagSub m) x) : ℝ) =
      kinserWitness n S := by
  refine finrank_biSup_kinserSub hn (kinserConstVec_mem_kinserSplitDiagSub hm)
    (finrank_kinserSplitDiagSub hn hm) (fun y hy1 hy_ne => ?_) hnem
  by_cases hy0 : y.val = 0
  · rw [show kinserCycleIdx y = n - 2 by simp [kinserCycleIdx, hy0],
      kinserSplitDiagSub_sup_cycleSub_zero_eq_top hn hm, finrank_top, Module.finrank_fin_fun,
      show y = ⟨0, by omega⟩ from Fin.ext hy0, Finset.pair_comm,
      kinserWitness_pair_zero_one (by omega)]
  · have hym : y.val ≠ m.val := fun h => hy_ne (by rw [Fin.ext h])
    have hc0 : (cycleCoord hn (y.val - 2)).val = y.val - 2 := Nat.mod_eq_of_lt (by omega)
    have hc1 : (cycleCoord hn (y.val - 2 + 1)).val = y.val - 1 := by
      dsimp only [cycleCoord]
      rw [show y.val - 2 + 1 = y.val - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [show kinserCycleIdx y = y.val - 2 by simp [kinserCycleIdx, hy0], kinserSplitDiagSub,
      finrank_sup_kinserCycleSub_eq hn _ (kinserConstVec_mem_kinserSplitDiagSub hm) (by
        rintro _ (rfl | rfl) <;>
          (simp only [kinserLeftVec, kinserRightVec, hc0, hc1]
           split_ifs <;> first | omega | rfl)),
      kinserWitness_specialPair ⟨⟨1, by omega⟩, y, by dsimp; omega, rfl, Or.inl ⟨rfl, by omega⟩⟩]

private lemma subspaceRankCone_of_finrank_eq_except {n k : ℕ} (hn : 5 ≤ n)
    {D : Submodule (ZMod 2) (Fin n → ZMod 2)} {badPair : Finset (Fin n)}
    (hfin : ∀ S : Finset (Fin n), S ≠ badPair →
      (Module.finrank (ZMod 2) ↥(⨆ x ∈ S, kinserSub hn D x) : ℝ) = kinserWitness n S)
    {f : Fin k → Finset (Fin n)}
    (havoid : ∀ S : Finset (Fin k),
      (∀ j ∈ S, kinserWitness n (f j) ≠ (n : ℝ)) → S.biUnion f ≠ badPair) :
    (fun S : Finset (Fin k) => kinserWitness n (S.biUnion f)) ∈ SubspaceRankCone k := by
  classical
  let W : Fin k → Submodule (ZMod 2) (Fin n → ZMod 2) := fun j =>
    if kinserWitness n (f j) = (n : ℝ) then ⊤ else ⨆ x ∈ f j, kinserSub hn D x
  refine IsSubspaceRankCone.of_subspace
    ⟨ZMod 2, inferInstance, inferInstance, n, W, funext fun S => ?_⟩
  unfold subspaceRankVec
  by_cases htop : ∃ j ∈ S, kinserWitness n (f j) = (n : ℝ)
  · rcases htop with ⟨j, hjS, hfj⟩
    rw [eq_top_iff.mpr (by simpa [W, hfj] using le_biSup W hjS : ⊤ ≤ ⨆ i ∈ S, W i), finrank_top,
      Module.finrank_fin_fun, le_antisymm (kinserWitness_le_n (by omega) _)
        (hfj ▸ (kinserWitness_isPolymatroid (by omega)).mono (Finset.subset_biUnion_of_mem f hjS))]
  · push Not at htop
    have hsup_eq : (⨆ i ∈ S, W i) = ⨆ x ∈ S.biUnion f, kinserSub hn D x := le_antisymm
      (iSup₂_le fun j hjS => (by simp [W, htop j hjS] : W j = _).le.trans <|
        iSup₂_le fun _ hxf => le_biSup _ (Finset.mem_biUnion.mpr ⟨j, hjS, hxf⟩))
      (iSup₂_le fun _ hx => let ⟨j, hjS, hxf⟩ := Finset.mem_biUnion.mp hx
        ((by simp [W, htop j hjS] : (⨆ x ∈ f j, kinserSub hn D x) = W j) ▸
          le_biSup _ hxf).trans (le_biSup W hjS))
    rw [hsup_eq, hfin (S.biUnion f) (havoid S htop)]

/-- **Full `< n`-subspace realizability of `kinserWitness n`** ([Kinser2011], `arXiv:0905.1519v3`,
§3.2, Proposition 3, pp. 5–6): for every `n ≥ 5`, `k < n`, and arbitrary map
`f : Fin k → Finset (Fin n)`, the pullback `S ↦ kinserWitness n (S.biUnion f)` lies in
`SubspaceRankCone k` (realized explicitly over `ZMod 2`). -/
theorem kinserWitness_pullback_mem_subspaceRankCone_of_lt {n k : ℕ} (hn : 5 ≤ n) (hk : k < n)
    (f : Fin k → Finset (Fin n)) :
    (fun S : Finset (Fin k) => kinserWitness n (S.biUnion f)) ∈ SubspaceRankCone k := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hsub_pair {A : Finset (Fin n)} {a b : Fin n} (ha : a ∈ A) (hsub : A ⊆ {a, b})
      (hne : A ≠ {a, b}) : A = {a} := by
    have hb : b ∉ A := fun hb =>
      hne (Finset.Subset.antisymm hsub
        (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)))
    ext x
    have := @hsub x
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    grind
  by_cases h01 : (∃ j₀ : Fin k, f j₀ = {i0}) ∧ (∃ j₁ : Fin k, f j₁ = {i1})
  · rcases h01 with ⟨⟨j₀, hj₀⟩, ⟨j₁, hj₁⟩⟩
    have hj01 : j₀ ≠ j₁ := fun h =>
      absurd (hj₀.symm.trans (h ▸ hj₁)) (by simp [i0, i1, Fin.ext_iff])
    have hcard_e2 {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
        ((Finset.univ.erase a).erase b).card = m - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let T : Finset (Fin n) := (Finset.univ.erase i0).erase i1
    let s : Finset (Fin k) := (Finset.univ.erase j₀).erase j₁
    obtain ⟨_, hA, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := s.image fun j => (f j).erase i1) (t := T.image fun m => ({m} : Finset (Fin n))) (by
        rw [Finset.card_image_of_injective _ Finset.singleton_injective,
          hcard_e2 (by simp [i0, i1, Fin.ext_iff] : i0 ≠ i1)]
        exact (Finset.card_image_le.trans_eq (hcard_e2 hj01)).trans_lt (by omega))
    obtain ⟨m, hmT, rfl⟩ := Finset.mem_image.mp hA
    have ⟨hm1, hm0⟩ : m ≠ i1 ∧ m ≠ i0 :=
      ⟨(Finset.mem_erase.mp hmT).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hmT).2).1⟩
    have hm : 2 ≤ m.val := by
      simp only [ne_eq, i0, i1, Fin.ext_iff] at hm0 hm1
      omega
    refine subspaceRankCone_of_finrank_eq_except hn
      (fun S hS => finrank_biSup_kinserSplitElemSub hn hm hS) fun S _ heq => ?_
    obtain ⟨j, hjS, hmj⟩ := Finset.mem_biUnion.mp
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m))
    have hsub : f j ⊆ {m, i1} :=
      Finset.pair_comm i1 m ▸ heq ▸ Finset.subset_biUnion_of_mem f hjS
    refine hm_not (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr
      ⟨fun h => hm1 (Finset.mem_singleton.mp (hj₁ ▸ h ▸ hmj)), Finset.mem_erase.mpr
        ⟨fun h => hm0 (Finset.mem_singleton.mp (hj₀ ▸ h ▸ hmj)), Finset.mem_univ _⟩⟩,
      Finset.ext fun x => by
        have := @hsub x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at this ⊢
        grind⟩)
  · refine subspaceRankCone_of_finrank_eq_except hn
      (fun S hS => finrank_biSup_kinserElemSub hn hS) fun S htop heq => ?_
    obtain ⟨j₀, hj₀S, h0f⟩ := Finset.mem_biUnion.mp (heq ▸ Finset.mem_insert_self _ _)
    obtain ⟨j₁, hj₁S, h1f⟩ := Finset.mem_biUnion.mp
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact h01
      ⟨⟨j₀, hsub_pair h0f (heq ▸ Finset.subset_biUnion_of_mem f hj₀S) fun h =>
        htop j₀ hj₀S (h ▸ kinserWitness_pair_zero_one (n := n) (by omega))⟩,
       ⟨j₁, hsub_pair h1f (Finset.pair_comm i0 i1 ▸ heq ▸ Finset.subset_biUnion_of_mem f hj₁S)
        fun h => htop j₁ hj₁S <|
          (congrArg (kinserWitness n) (h.trans (Finset.pair_comm i1 i0))).trans
            (kinserWitness_pair_zero_one (n := n) (by omega))⟩⟩

/-- For every `n ≥ 5`, Kinser's polymatroid `kinserWitness n` satisfies Ingleton's inequality on
every four subsets `A, B, C, D : Finset (Fin n)`. -/
theorem ingleton_ineq_kinserWitness {n : ℕ} (hn : 5 ≤ n) (A B C D : Finset (Fin n)) :
    0 ≤ ingletonExpr (kinserWitness n) C D A B := by
  let f : Fin 4 → Finset (Fin n) := ![C, D, A, B]
  have hing := ingleton_ineq_subspaceRankCone
    (kinserWitness_pullback_mem_subspaceRankCone_of_lt hn (by omega : 4 < n) f) {2} {3} {0} {1}
  simpa only [ingletonExpr, vecCondMutualInfo, vecMutualInfo, Finset.union_biUnion,
    Finset.singleton_biUnion, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    using hing

/-- For every `n ≥ 5`, `kinserWitness n` lies in `IngletonCone n`. -/
theorem kinserWitness_mem_ingletonCone {n : ℕ} (hn : 5 ≤ n) :
    kinserWitness n ∈ IngletonCone n :=
  ⟨kinserWitness_isPolymatroid (by omega), ingleton_ineq_kinserWitness hn⟩

/-- Strict inclusion `SubspaceRankCone n ⊂ IngletonCone n` for all `n ≥ 5` ([Kinser2011],
`arXiv:0905.1519v3`, Theorem 1 and §3.2, Proposition 3, pp. 2, 5–6). -/
theorem subspaceRankCone_ssubset_ingletonCone {n : ℕ} (hn : 5 ≤ n) :
    SubspaceRankCone n ⊂ IngletonCone n :=
  ⟨subspaceRankCone_subset_ingletonCone n, fun hsub =>
    kinserWitness_not_mem_subspaceRankCone (by omega) (hsub (kinserWitness_mem_ingletonCone hn))⟩

/-- **Kinser's Conical Independence Theorem** ([Kinser2011], `arXiv:0905.1519v3`, §3.2,
Proposition 3, pp. 5–6): for every `n ≥ 5`, Kinser's inequality `kinserExpr (by omega)` does not
lie in the nonnegative cone generated by all pullbacks of linear inequalities valid on
`SubspaceRankCone k` for `k < n` — in fact, no finite nonnegative combination of such pullbacks
can even bound `kinserExpr (by omega)` from below on all Shannon polymatroids `IsPolymatroid`
(ruling out both exact conical combinations and combinations modulo arbitrary Shannon inequalities),
because `kinserWitness n` is a polymatroid whose pullback along every `f : Fin k → Finset (Fin n)`
with `k < n` lies in `SubspaceRankCone k`, yet `kinserExpr (by omega) (kinserWitness n) = -1`. -/
theorem kinserExpr_not_conical_comb_of_lt {n : ℕ} (hn : 5 ≤ n) {ι : Type*} (s : Finset ι)
    (k : ι → ℕ) (hk : ∀ j ∈ s, k j < n)
    (f : ∀ j : ι, Fin (k j) → Finset (Fin n))
    (w : ∀ j : ι, Finset (Fin (k j)) → ℝ)
    (hw : ∀ j ∈ s, ∀ g ∈ SubspaceRankCone (k j),
      0 ≤ ∑ S : Finset (Fin (k j)), w j S * g S)
    (c : ι → ℝ) (hc : ∀ j ∈ s, 0 ≤ c j) :
    ¬ (∀ h : Finset (Fin n) → ℝ, IsPolymatroid h →
        ∑ j ∈ s, c j * ∑ S : Finset (Fin (k j)), w j S * h (S.biUnion (f j)) ≤
          kinserExpr (by omega : 4 ≤ n) h) := by
  intro hle
  have hnonneg : 0 ≤ ∑ j ∈ s, c j * ∑ S : Finset (Fin (k j)),
      w j S * kinserWitness n (S.biUnion (f j)) :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hc j hj)
      (hw j hj _ (kinserWitness_pullback_mem_subspaceRankCone_of_lt hn (hk j hj) (f j)))
  have hbound := hle (kinserWitness n) (kinserWitness_isPolymatroid (by omega))
  rw [kinserExpr_kinserWitness (by omega)] at hbound
  linarith

/-- **Single-pullback specialization of `kinserExpr_not_conical_comb_of_lt`** ([Kinser2011],
`arXiv:0905.1519v3`, §3.2, Proposition 3, pp. 5–6): for every `n ≥ 5` and `k < n`, Kinser's
inequality `kinserExpr (by omega)` does not equal the pullback along any union-preserving map
`S ↦ S.biUnion f` of any linear inequality valid on `SubspaceRankCone k`. -/
theorem kinserExpr_not_pullback_of_lt {n k : ℕ} (hn : 5 ≤ n) (hk : k < n)
    (f : Fin k → Finset (Fin n)) (w : Finset (Fin k) → ℝ)
    (hw : ∀ g ∈ SubspaceRankCone k, 0 ≤ ∑ S : Finset (Fin k), w S * g S) :
    ¬ (∀ h : Finset (Fin n) → ℝ, h ∅ = 0 →
        ∑ S : Finset (Fin k), w S * h (S.biUnion f) = kinserExpr (by omega : 4 ≤ n) h) := by
  intro heq
  refine kinserExpr_not_conical_comb_of_lt hn ({()} : Finset Unit) (fun _ => k)
    (fun _ _ => hk) (fun _ => f) (fun _ => w) (fun _ _ => hw) (fun _ => 1)
    (fun _ _ => zero_le_one) (fun h hp => ?_)
  simpa using (heq h hp.empty_eq).le

end KinserProp3

end Cslib.Probability.PMF
