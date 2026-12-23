/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Topology.Basic
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Copy Lemma and non-Shannon information inequalities

Shannon-type information inequalities are the nonnegative linear combinations of monotonicity
and submodularity of finite Shannon entropy; their feasible region on `n` random variables is the
polymatroid cone `Γ_n` (`IsPolymatroid`). The region of entropy vectors realized by finite-alphabet
random variables is `EntropicRegion n` (`Γ*_n`), and its topological closure is
`AlmostEntropicCone n` (`closure (Γ*_n)`).

For `n ≥ 4`, the inclusion `closure (Γ*_n) ⊆ Γ_n` is strict. Starting from the **Copy Lemma**
(`condCopy`, lifted to finite tuples as `copyTuple`; Lemma 2 of [DoughertyFreilingZeger2011],
p. 3), which adjoins an independent conditional copy of a random variable given a conditioning
variable, this file proves:

* **Zhang–Yeung non-Shannon inequality** (`zhangYeung_ineq_entropic`,
  `zhangYeung_ineq_almostEntropic`, `zhangYeung_ineq_pmf`, and `zhangYeungExpr_eq_classic`):
  Theorem 3, eqs. (20)–(21) (p. 1442) of [ZhangYeung1998], under the variable map
  `(X, Y, Z, U) = (A, B, C, D)`, for finite-alphabet `PMF`s (the paper states "discrete" random
  variables).
* **Matúš's first infinite non-Shannon family** (`matusFirst_ineq_entropic`,
  `matusFirst_ineq_almostEntropic`): Section IX, eq. (80) (p. 20) of
  [DoughertyFreilingZeger2011] (quoting [Matus2007], Corollary 3, formula (4)), under
  `(A, B, C, D)_DFZ = (C, D, A, B)`. At `s = 0` this reduces to `0 ≤ I(A; D | C)`; at `s = 1` it
  gives Zhang–Yeung; at `s = 2` it matches eq. (37) (Section V, p. 8) / eq. (82) (Section IX,
  p. 21) of [DoughertyFreilingZeger2011] (from [DoughertyFreilingZeger2006]).
* **Matúš's five-variable infinite non-Shannon family and second four-variable infinite family**
  (`matusFiveExpr`, `matusFiveAltExpr`, `matusFive_ineq_entropic`, `matusFiveAlt_ineq_entropic`,
  `matusFive_ineq_almostEntropic`, `matusFiveAlt_ineq_almostEntropic`, `matusSecondExpr`,
  `matusSecondExpr_eq_classic`, `matusSecond_ineq_entropic`, `matusSecond_ineq_almostEntropic`):
  Section 9, Theorem 22, eq. (29) (p. 34) of [CsirmazCsirmaz2025] (crediting [Matus2007]), whose
  specializations `Z = A` and `Z = B` under `(A, B, C, D)_DFZ = (C, D, A, B)` recover
  `matusFirstExpr` (eq. (80), p. 20) and Matúš's second infinite list `matusSecondExpr`
  (Section IX, eq. (81), p. 21 of [DoughertyFreilingZeger2011], matching Theorem 5 eq. (38) on
  p. 9 at `s = 2` and Theorem 6 eq. (48) on p. 10 at `s = 3` after swapping `C` and `D`).
* **Dougherty–Freiling–Zeger Rule [2] infinite non-Shannon family** (`dfzRule2_ineq_entropic`,
  `dfzRule2_ineq_almostEntropic`): Section XI (p. 36) of [DoughertyFreilingZeger2011] (iterating
  Rule [2] from `0 ≤ I(A; B | C)`), under `(A, B, C, D)_DFZ = (C, D, A, B)`. At `s = 1` this
  coincides with Zhang–Yeung (`dfzRule2Expr_one_eq_zhangYeung`); at `s = 2` it matches eq. (40)
  (Section V, p. 8) of [DoughertyFreilingZeger2011].
* **Strict separation `closure (Γ*_n) ≠ Γ_n` for all `n ≥ 4`** (`vamos4Vec`,
  `vamos4Vec_isPolymatroid`, `zhangYeungExpr_vamos4Vec`, `matusFirstExpr_vamos4Vec`,
  `matusSecondExpr_vamos4Vec`, `vamos4Vec_not_mem_almostEntropic`, and
  `almostEntropicCone_ne_polymatroids`): Theorem 4,
  eq. (26) (p. 1443) of [ZhangYeung1998], using the 4-variable witness with scale `a = 1` and
  `(X, Y, Z, U) = (0, 1, 2, 3)`, lifted to `n ≥ 4`.

The closed convex cone structure and non-polyhedrality of `AlmostEntropicCone n` (`n ≥ 4`) are
formalized in `CslibFrontier.Probability.AlmostEntropicCone`.

## Main definitions

* `Cslib.Probability.PMF.condCopy`: conditional copy of the middle variable given the first.
* `Cslib.Probability.PMF.copyTuple`: tuple-level Copy Lemma adjoining a conditional copy of `U`
  given `C`.
* `Cslib.Probability.PMF.entVec`: entropy vector `S ↦ H(X_S)` of a finite tuple of random
  variables.
* `Cslib.Probability.PMF.IsPolymatroid`: Shannon polymatroid cone `Γ_n`.
* `Cslib.Probability.PMF.EntropicRegion`, `Cslib.Probability.PMF.AlmostEntropicCone`: `Γ*_n` and
  `closure (Γ*_n)`.
* `Cslib.Probability.PMF.ingletonExpr`, `Cslib.Probability.PMF.zhangYeungExpr`,
  `Cslib.Probability.PMF.dfzRule2Expr`, `Cslib.Probability.PMF.matusFirstExpr`,
  `Cslib.Probability.PMF.matusSecondExpr`, `Cslib.Probability.PMF.matusFiveExpr`,
  `Cslib.Probability.PMF.matusFiveAltExpr`: linear information expressions on entropy vectors.
* `Cslib.Probability.PMF.vamos4Vec`, `Cslib.Probability.PMF.vamosVec`: separating polymatroids in
  `Γ_n \ closure (Γ*_n)` for `n = 4` and `n ≥ 4`.
* `Cslib.Probability.PMF.PairCoord`, `Cslib.Probability.PMF.pairProj`,
  `Cslib.Probability.PMF.vamos5PairVec`, `Cslib.Probability.PMF.pairSepExpr`:
  singleton-and-pair projection and five-variable separating witness.

## Main results

* `Cslib.Probability.PMF.condCopy_map_orig`, `.condCopy_map_copy`,
  `.condMutualInfo_condCopy_eq_zero`: the Copy Lemma.
* `Cslib.Probability.PMF.entVec_isPolymatroid`: every finite tuple's entropy vector is a
  polymatroid.
* `Cslib.Probability.PMF.dfzRule2_ineq_entropic`, `.dfzRule2_ineq_almostEntropic`: DFZ Rule [2]
  infinite non-Shannon family.
* `Cslib.Probability.PMF.matusFirst_ineq_entropic`, `.matusFirst_ineq_almostEntropic`: Matúš's
  first infinite non-Shannon family.
* `Cslib.Probability.PMF.matusFive_ineq_entropic`, `.matusFiveAlt_ineq_entropic`,
  `.matusFive_ineq_almostEntropic`, `.matusFiveAlt_ineq_almostEntropic`: Matúš's five-variable
  infinite non-Shannon family.
* `Cslib.Probability.PMF.matusSecond_ineq_entropic`, `.matusSecond_ineq_almostEntropic`: Matúš's
  second infinite non-Shannon family.
* `Cslib.Probability.PMF.zhangYeung_ineq_entropic`, `.zhangYeung_ineq_almostEntropic`,
  `.zhangYeung_ineq_pmf`: the Zhang–Yeung non-Shannon inequality.
* `Cslib.Probability.PMF.vamos4Vec_not_mem_almostEntropic`,
  `Cslib.Probability.PMF.almostEntropicCone_ne_polymatroids`: strict separation
  `closure (Γ*_n) ≠ Γ_n` for all `n ≥ 4`.
* `Cslib.Probability.PMF.isClosed_isPolymatroid`: the Shannon polymatroid cone `Γ_n` is closed.
* `Cslib.Probability.PMF.pairSepExpr_le_zero_of_mem_closure`: `pairSepExpr ≤ 0` on
  `closure (pairProj '' EntropicRegion 5)`.
* `Cslib.Probability.PMF.closure_pairProj_entropicRegion_subset_polymatroids`,
  `Cslib.Probability.PMF.closure_pairProj_entropicRegion_ssubset_polymatroids_five`:
  every limit of singleton-and-pair entropic vectors extends to a Shannon polymatroid, and on five
  variables the inclusion is strict.

## References

* [Z. Zhang and R. W. Yeung, *On characterization of entropy function via information
  inequalities*][ZhangYeung1998], Section II, Theorem 3 (eqs. (20)–(21), p. 1442) and Theorem 4
  (eq. (26), p. 1443).
* [R. Dougherty, C. Freiling, and K. Zeger, *Non-Shannon Information Inequalities in Four Random
  Variables*][DoughertyFreilingZeger2011], arXiv:1104.3602v1, Section II Lemma 2 (p. 3),
  Section V eqs. (37)–(38) and (40) (pp. 8–9), Section VI eq. (48) (p. 10), Section IX
  eqs. (80)–(82) (pp. 20–21), and Section XI (p. 36).
* [E. P. Csirmaz and L. Csirmaz, *Information Inequalities for Five Random
  Variables*][CsirmazCsirmaz2025], arXiv:2512.23316v2, Section 9, Theorem 22, eq. (29) (p. 34).
* [R. Dougherty, C. Freiling, and K. Zeger, *Six New Non-Shannon Information
  Inequalities*][DoughertyFreilingZeger2006] (consulted via [DoughertyFreilingZeger2011]).
* [F. Matúš, *Infinitely Many Information Inequalities*][Matus2007] (consulted via
  [DoughertyFreilingZeger2011], Section IX, eqs. (80)–(81), and [CsirmazCsirmaz2025], Section 9,
  Theorem 22).
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-! ### Section 1: The Copy Lemma -/

section CopyLemma

variable {α β γ : Type*}

/-- Given a joint law `P` of `(C, A, B)`, `condCopy P` samples `(c, a, b) ∼ P` and then draws an
independent copy `a'` of `A` from the conditional distribution of `A` given `C = c`
([DoughertyFreilingZeger2011], Section II, Lemma 2, p. 3, with
`(C, A, B, A')_Lean = ((A, B), C, D, R)_DFZ`). -/
@[expose] noncomputable def condCopy (P : PMF (α × β × γ)) : PMF (α × β × γ × β) :=
  P.bind fun ⟨c, a, b⟩ =>
    (conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) c).map fun a' => (c, a, b, a')

/-- Pointwise mass formula for the conditional copy: `(c, a, b, a')` receives mass
`P (c, a, b) * P(A = a' | C = c)`. -/
theorem condCopy_apply (P : PMF (α × β × γ)) (c : α) (a : β) (b : γ) (a' : β) :
    condCopy P (c, a, b, a') =
      P (c, a, b) * conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) c a' := by
  let e : ((α × β × γ) × β) ≃ (α × β × γ × β) :=
    ⟨fun ⟨⟨c, a, b⟩, a'⟩ => (c, a, b, a'), fun ⟨c, a, b, a'⟩ => ((c, a, b), a'),
      fun _ => rfl, fun _ => rfl⟩
  have hlaw : condCopy P =
      (P.bind fun t =>
        (conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) t.1).map (t, ·)).map e := by
    simp only [condCopy, PMF.map_bind, PMF.map_comp, Function.comp_def, e]
    rfl
  rw [hlaw, map_equiv_apply, bind_map_prodMk_apply]
  rfl

/-- Projecting `condCopy P` onto the original coordinates `(C, A, B)` recovers `P`. -/
theorem condCopy_map_orig (P : PMF (α × β × γ)) :
    (condCopy P).map (fun ⟨c, a, b, _⟩ => (c, a, b)) = P := by
  dsimp only [condCopy]
  pmf_swap

/-- Projecting `condCopy P` onto `(C, A')` recovers the `(C, A)` marginal of `P`
([DoughertyFreilingZeger2011], Lemma 2, property C1, p. 3). -/
theorem condCopy_map_copy (P : PMF (α × β × γ)) :
    (condCopy P).map (fun ⟨c, _, _, a'⟩ => (c, a')) = P.map (fun ⟨c, a, _⟩ => (c, a)) := by
  rw [← bind_conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a'))]
  dsimp only [condCopy]
  pmf_swap

/-- In `condCopy P`, the copy `A'` is conditionally independent of `(A, B)` given `C`:
`I((A, B); A' | C) = 0` ([DoughertyFreilingZeger2011], Lemma 2, property C2, p. 3). -/
theorem condMutualInfo_condCopy_eq_zero [Finite α] [Finite β] [Finite γ]
    (P : PMF (α × β × γ)) :
    condMutualInfo ((condCopy P).map fun ⟨c, a, b, a'⟩ => (c, (a, b), a')) = 0 := by
  refine condMutualInfo_eq_zero_of_apply_eq_mul _ (fun c ab => P (c, ab.1, ab.2))
    (fun c a' => conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) c a') fun c ⟨a, b⟩ a' => ?_
  let e : (α × β × γ × β) ≃ (α × (β × γ) × β) :=
    ⟨fun ⟨c, a, b, a'⟩ => (c, (a, b), a'), fun ⟨c, ⟨a, b⟩, a'⟩ => (c, a, b, a'),
      fun _ => rfl, fun _ => rfl⟩
  exact (map_equiv_apply (condCopy P) e (c, (a, b), a')).trans (condCopy_apply P c a b a')

private theorem condCopy_support_orig {P : PMF (α × β × γ)} {t : α × β × γ × β}
    (ht : t ∈ (condCopy P).support) : (t.1, t.2.1, t.2.2.1) ∈ P.support :=
  (_root_.PMF.mem_support_iff P _).mpr fun h =>
    (_root_.PMF.mem_support_iff (condCopy P) t).mp ht (by rw [condCopy_apply, h, zero_mul])

end CopyLemma

/-! ### Section 2: Polymatroids, Entropy Vectors, and Information Expressions -/

section Polymatroids

/-- Shannon polymatroid cone `Γ_n`: normalized, monotone, submodular real functions on
`Finset (Fin n)`. -/
structure IsPolymatroid {n : ℕ} (h : Finset (Fin n) → ℝ) : Prop where
  /-- Empty set has zero entropy. -/
  empty_eq : h ∅ = 0
  /-- Monotonicity: `S ⊆ T → h S ≤ h T`. -/
  mono : ∀ {S T : Finset (Fin n)}, S ⊆ T → h S ≤ h T
  /-- Submodularity: `h (S ∪ T) + h (S ∩ T) ≤ h S + h T`. -/
  submod : ∀ S T : Finset (Fin n), h (S ∪ T) + h (S ∩ T) ≤ h S + h T

/-- Mutual information `I_h(A; B) = h(A) + h(B) - h(A ∪ B)` of two coordinate sets under an
entropy vector `h`. -/
@[expose] def vecMutualInfo {n : ℕ} (h : Finset (Fin n) → ℝ) (A B : Finset (Fin n)) : ℝ :=
  h A + h B - h (A ∪ B)

/-- Conditional mutual information `I_h(A; B | C) = h(A ∪ C) + h(B ∪ C) - h(C) - h(A ∪ B ∪ C)`
under an entropy vector `h`. -/
@[expose] def vecCondMutualInfo {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C : Finset (Fin n)) : ℝ :=
  h (A ∪ C) + h (B ∪ C) - h C - h (A ∪ B ∪ C)

private theorem vecCondMutualInfo_comm {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C : Finset (Fin n)) :
    vecCondMutualInfo h A B C = vecCondMutualInfo h B A C := by
  simp only [vecCondMutualInfo, Finset.union_comm A B]
  ring

namespace IsPolymatroid

variable {n : ℕ} {h : Finset (Fin n) → ℝ}

theorem nonneg (hh : IsPolymatroid h) (S : Finset (Fin n)) : 0 ≤ h S := by
  have := hh.mono (Finset.empty_subset S)
  rwa [hh.empty_eq] at this

theorem add {h₁ h₂ : Finset (Fin n) → ℝ} (h1 : IsPolymatroid h₁) (h2 : IsPolymatroid h₂) :
    IsPolymatroid (fun S => h₁ S + h₂ S) where
  empty_eq := by simp [h1.empty_eq, h2.empty_eq]
  mono hST := add_le_add (h1.mono hST) (h2.mono hST)
  submod S T := by linarith [h1.submod S T, h2.submod S T]

theorem smul {c : ℝ} (hc : 0 ≤ c) (hh : IsPolymatroid h) :
    IsPolymatroid (fun S => c * h S) where
  empty_eq := by simp [hh.empty_eq]
  mono hST := mul_le_mul_of_nonneg_left (hh.mono hST) hc
  submod S T := by nlinarith [hh.submod S T]

/-- `IsPolymatroid` is closed under union-preserving subset-block pullbacks
`S ↦ h (S.biUnion f)`. -/
theorem comp_biUnion {m : ℕ} (hh : IsPolymatroid h) (f : Fin m → Finset (Fin n)) :
    IsPolymatroid (fun S : Finset (Fin m) => h (S.biUnion f)) where
  empty_eq := by simpa using hh.empty_eq
  mono hST := hh.mono (Finset.biUnion_subset_biUnion_of_subset_left f hST)
  submod S T := by
    rw [Finset.union_biUnion]
    linarith [hh.mono (Finset.subset_inter
        (Finset.biUnion_subset_biUnion_of_subset_left f
          (Finset.inter_subset_left (s₁ := S) (s₂ := T)))
        (Finset.biUnion_subset_biUnion_of_subset_left f
          (Finset.inter_subset_right (s₁ := S) (s₂ := T)))),
      hh.submod (S.biUnion f) (T.biUnion f)]

theorem vecCondMutualInfo_nonneg (hh : IsPolymatroid h) (A B C : Finset (Fin n)) :
    0 ≤ vecCondMutualInfo h A B C := by
  have hsub := hh.submod (A ∪ C) (B ∪ C)
  rw [← Finset.union_union_distrib_right] at hsub
  unfold vecCondMutualInfo
  linarith [hh.mono (Finset.subset_inter (Finset.subset_union_right (s₁ := A) (s₂ := C))
    (Finset.subset_union_right (s₁ := B) (s₂ := C)))]

private theorem vecCondMutualInfo_mono_left (hh : IsPolymatroid h) {X X' Y Z : Finset (Fin n)}
    (hX : X ⊆ X') :
    vecCondMutualInfo h X Y Z ≤ vecCondMutualInfo h X' Y Z := by
  have hsub := hh.submod (X' ∪ Z) (X ∪ Y ∪ Z)
  rw [← Finset.union_union_distrib_right, ← Finset.union_assoc,
    Finset.union_eq_left.mpr hX] at hsub
  have hle : h (X ∪ Z) ≤ h ((X' ∪ Z) ∩ (X ∪ Y ∪ Z)) := hh.mono (Finset.subset_inter
    (Finset.union_subset_union_left hX) (Finset.union_subset_union_left Finset.subset_union_left))
  unfold vecCondMutualInfo
  linarith

private theorem vecCondMutualInfo_mono_subset (hh : IsPolymatroid h)
    {X X' Y Y' Z : Finset (Fin n)} (hX : X ⊆ X') (hY : Y ⊆ Y') :
    vecCondMutualInfo h X Y Z ≤ vecCondMutualInfo h X' Y' Z := by
  have h2 := hh.vecCondMutualInfo_mono_left (Y := X') (Z := Z) hY
  rw [vecCondMutualInfo_comm h Y X' Z, vecCondMutualInfo_comm h Y' X' Z] at h2
  linarith [hh.vecCondMutualInfo_mono_left (Y := Y) (Z := Z) hX]

private theorem vecCondMutualInfo_zero_of_subset (hh : IsPolymatroid h)
    {X X' Y Y' Z : Finset (Fin n)} (h0 : vecCondMutualInfo h X' Y' Z = 0)
    (hX : X ⊆ X') (hY : Y ⊆ Y') :
    vecCondMutualInfo h X Y Z = 0 :=
  le_antisymm ((hh.vecCondMutualInfo_mono_subset hX hY).trans_eq h0)
    (hh.vecCondMutualInfo_nonneg X Y Z)

private theorem vecCondMutualInfo_zero_split (hh : IsPolymatroid h) {X Y₁ Y₂ Z : Finset (Fin n)}
    (h0 : vecCondMutualInfo h X (Y₁ ∪ Y₂) Z = 0) :
    vecCondMutualInfo h X Y₁ Z = 0 ∧ vecCondMutualInfo h X Y₂ Z = 0 :=
  ⟨hh.vecCondMutualInfo_zero_of_subset h0 Finset.Subset.rfl Finset.subset_union_left,
   hh.vecCondMutualInfo_zero_of_subset h0 Finset.Subset.rfl Finset.subset_union_right⟩

end IsPolymatroid

/-- Entropy vector `S ↦ H(X_S)` of a finite tuple of random variables `P : PMF (∀ i : Fin n, α i)`.
-/
@[expose] noncomputable def entVec {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) : Finset (Fin n) → ℝ :=
  fun S => entropy (P.map S.restrict)

/-- The entropic region `Γ*_n`: entropy vectors realized by finite tuples of finite-alphabet
random variables. -/
@[expose] def EntropicRegion (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {h | ∃ (α : Fin n → Type) (_ : ∀ i, Finite (α i)) (P : PMF (∀ i, α i)), entVec P = h}

/-- The almost-entropic cone `closure (Γ*_n)`. -/
@[expose] def AlmostEntropicCone (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  closure (EntropicRegion n)

/-- Evaluating `entVec P` on a singleton `{i}` gives the entropy of coordinate `i`. -/
theorem entVec_singleton {n : ℕ} {α : Fin n → Type*} [∀ r, Finite (α r)]
    (P : PMF (∀ r, α r)) (i : Fin n) :
    entVec P {i} = entropy (P.map fun x => x i) :=
  (entropy_map_of_injective (P.map ({i} : Finset (Fin n)).restrict)
    (f := fun y => y ⟨i, by simp⟩) fun _ _ h => funext fun ⟨_, hr⟩ => by
      obtain rfl := Finset.mem_singleton.mp hr
      exact h).symm.trans (congrArg entropy (PMF.map_comp _ _ _))

/-- Evaluating `entVec P` on a pair `{i, j}` gives the joint entropy of coordinates `i` and `j`. -/
theorem entVec_pair {n : ℕ} {α : Fin n → Type*} [∀ r, Finite (α r)]
    (P : PMF (∀ r, α r)) (i j : Fin n) :
    entVec P {i, j} = entropy (P.map fun x => (x i, x j)) :=
  (entropy_map_of_injective (P.map ({i, j} : Finset (Fin n)).restrict)
    (f := fun y => (y ⟨i, by simp⟩, y ⟨j, by simp⟩)) fun _ _ h => funext fun ⟨_, hr⟩ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      simp only [Prod.mk.injEq] at h
      rcases hr with rfl | rfl <;> tauto).symm.trans (congrArg entropy (PMF.map_comp _ _ _))

/-- Evaluating `entVec P` on a triple `{i, j, k}` gives the joint entropy of coordinates
`i`, `j`, and `k`. -/
theorem entVec_triple {n : ℕ} {α : Fin n → Type*} [∀ r, Finite (α r)]
    (P : PMF (∀ r, α r)) (i j k : Fin n) :
    entVec P {i, j, k} = entropy (P.map fun x => (x i, x j, x k)) :=
  (entropy_map_of_injective (P.map ({i, j, k} : Finset (Fin n)).restrict)
    (f := fun y => (y ⟨i, by simp⟩, y ⟨j, by simp⟩, y ⟨k, by simp⟩)) fun _ _ h =>
      funext fun ⟨_, hr⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        simp only [Prod.mk.injEq] at h
        rcases hr with rfl | rfl | rfl <;> tauto).symm.trans
    (congrArg entropy (PMF.map_comp _ _ _))

/-- Any universe-polymorphic finite tuple of random variables has its entropy vector in
`EntropicRegion n`. -/
theorem entVec_mem_entropicRegion {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) : entVec P ∈ EntropicRegion n := by
  let e : ∀ i, α i ≃ Fin (Nat.card (α i)) := fun i => Finite.equivFin (α i)
  refine ⟨fun i => Fin (Nat.card (α i)), inferInstance,
    P.map fun x i => e i (x i), funext fun S => ?_⟩
  simp only [entVec, PMF.map_comp]
  exact entropy_map_eq_of_comp P (F := S.restrict)
    (e := fun y i => e i (y i)) (fun _ _ h => funext fun i => (e i).injective (congrFun h i))
    fun _ _ => rfl

/-- Restricting a tuple to `S ∪ T` has the same entropy as the pair of restrictions to `S` and `T`.
-/
private theorem entropy_map_restrict_union {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (S T : Finset (Fin n)) :
    entropy (P.map fun x => (S.restrict x, T.restrict x)) = entVec P (S ∪ T) :=
  entropy_map_eq_of_comp P (F := (S ∪ T).restrict)
    (e := fun y => (Finset.restrict₂ Finset.subset_union_left y,
      Finset.restrict₂ Finset.subset_union_right y))
    (fun _ _ hyz => funext fun ⟨i, hi⟩ => (Finset.mem_union.mp hi).elim
      (fun h => congrFun (congrArg Prod.fst hyz) ⟨i, h⟩)
      (fun h => congrFun (congrArg Prod.snd hyz) ⟨i, h⟩))
    fun _ _ => rfl

/-- Every finite tuple's entropy vector is a Shannon polymatroid. -/
theorem entVec_isPolymatroid {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) : IsPolymatroid (entVec P) where
  empty_eq :=
    entropy_eq_zero_of_subsingleton_support _ fun _ _ _ _ =>
      funext fun i => absurd i.property (Finset.notMem_empty _)
  mono {S T} hST := by
    rw [entVec, entVec, show P.map S.restrict = (P.map T.restrict).map (Finset.restrict₂ hST) by
      rw [PMF.map_comp]
      rfl]
    exact entropy_map_le _ _
  submod S T := by
    have hnn := condMutualInfo_nonneg
      (P.map fun x => ((S ∩ T).restrict x, S.restrict x, T.restrict x))
    rw [condMutualInfo_map] at hnn
    have hpair (A : Finset (Fin n)) (hA : S ∩ T ⊆ A) :
        entropy (P.map fun x => ((S ∩ T).restrict x, A.restrict x)) = entVec P A :=
      entropy_map_eq_of_comp P (F := A.restrict)
        (e := fun y => (Finset.restrict₂ hA y, y)) (fun _ _ h => congrArg Prod.snd h)
        fun _ _ => rfl
    have hST :
        entropy (P.map fun x => ((S ∩ T).restrict x, S.restrict x, T.restrict x)) =
          entVec P (S ∪ T) :=
      (entropy_map_eq_of_comp P (F := fun x => (S.restrict x, T.restrict x))
        (e := fun p => (Finset.restrict₂ Finset.inter_subset_left p.1, p.1, p.2))
        (fun _ _ h => congrArg Prod.snd h) fun _ _ => rfl).trans
        (entropy_map_restrict_union P S T)
    rw [hpair S Finset.inter_subset_left, hpair T Finset.inter_subset_right, hST] at hnn
    unfold entVec at hnn ⊢
    linarith

/-- Ingleton expression
`□(A, B; C, D) = I(A; B | C) + I(A; B | D) + I(C; D) - I(A; B)`. -/
@[expose] def ingletonExpr {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) : ℝ :=
  vecCondMutualInfo h A B C + vecCondMutualInfo h A B D +
    vecMutualInfo h C D - vecMutualInfo h A B

/-- Zhang–Yeung expression
`ZY(A, B; C, D) = □(C, D; A, B) + I(C; D | A) + I(A; C | D) + I(A; D | C)`. -/
@[expose] def zhangYeungExpr {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) : ℝ :=
  ingletonExpr h C D A B + vecCondMutualInfo h C D A +
    vecCondMutualInfo h A C D + vecCondMutualInfo h A D C

/-- Equivalence of `zhangYeungExpr` with the form in [ZhangYeung1998], Section II, Theorem 3,
eqs. (20)–(21) (p. 1442), under `(X, Y, Z, U) = (A, B, C, D)` after multiplying eq. (21) by `2`:
`I(A; B) + I(A; C ∪ D) + 3 I(C; D | A) + I(C; D | B) - 2 I(C; D)`. -/
theorem zhangYeungExpr_eq_classic {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) :
    zhangYeungExpr h A B C D =
      vecMutualInfo h A B + vecMutualInfo h A (C ∪ D) +
        3 * vecCondMutualInfo h C D A + vecCondMutualInfo h C D B -
        2 * vecMutualInfo h C D := by
  unfold zhangYeungExpr ingletonExpr vecCondMutualInfo vecMutualInfo
  simp only [Finset.union_left_comm, Finset.union_comm]
  ring

/-- Dougherty–Freiling–Zeger Rule [2] infinite non-Shannon family ([DoughertyFreilingZeger2011],
Section XI, p. 36, under `(A, B, C, D)_DFZ = (C, D, A, B)`):
`s · □(C, D; A, B) + I(C; D | A) + (s(s+1)/2) · (I(A; C | D) + I(A; D | C))`.
At `s = 1` this coincides with `zhangYeungExpr`; at `s = 2` it matches Section V, eq. (40)
(p. 8) of [DoughertyFreilingZeger2011]. -/
@[expose] noncomputable def dfzRule2Expr (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) : ℝ :=
  (s : ℝ) * ingletonExpr h C D A B + vecCondMutualInfo h C D A +
    (((s * (s + 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h A C D + vecCondMutualInfo h A D C)

/-- `dfzRule2Expr 1` coincides identically with `zhangYeungExpr`. -/
theorem dfzRule2Expr_one_eq_zhangYeung {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    dfzRule2Expr 1 h A B C D = zhangYeungExpr h A B C D := by
  unfold dfzRule2Expr zhangYeungExpr
  norm_num
  ring

/-- Matúš's first infinite non-Shannon family ([DoughertyFreilingZeger2011], Section IX, eq. (80),
p. 20, quoting [Matus2007], Corollary 3, formula (4), under `(A, B, C, D)_DFZ = (C, D, A, B)`):
`s · □(C, D; A, B) + I(A; D | C) + (s(s+1)/2) · (I(C; D | A) + I(A; C | D))`.
At `s = 0` this reduces to `I(A; D | C)`; at `s = 1` it gives Zhang–Yeung; at `s = 2` it matches
eq. (37) (Section V, p. 8) and eq. (82) (Section IX, p. 21) of [DoughertyFreilingZeger2011]. -/
@[expose] noncomputable def matusFirstExpr (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) : ℝ :=
  (s : ℝ) * ingletonExpr h C D A B + vecCondMutualInfo h A D C +
    (((s * (s + 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h C D A + vecCondMutualInfo h A C D)

/-- Matúš's second infinite non-Shannon family ([DoughertyFreilingZeger2011], Section IX, eq. (81),
p. 21, quoting [Matus2007], under `(A, B, C, D)_DFZ = (C, D, A, B)`):
`s · □(C, D; A, B) + (s(s-1)/2) · (I(C; D | A) + I(C; A | D))`
`+ s · (I(C; D | B) + I(C; B | D)) + I(D; B | C)`.
At `s = 0` this reduces to `I(D; B | C)`; at `s = 1` it gives `zhangYeungExpr h B A C D`; at `s = 2`
it matches Section V, Theorem 5, eq. (38) (p. 9) and at `s = 3` Section VI, Theorem 6, eq. (48)
(p. 10) of [DoughertyFreilingZeger2011] (after swapping `C` and `D`). -/
@[expose] noncomputable def matusSecondExpr (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) : ℝ :=
  (s : ℝ) * ingletonExpr h C D A B +
    (((s * (s - 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h C D A + vecCondMutualInfo h C A D) +
    (s : ℝ) * (vecCondMutualInfo h C D B + vecCondMutualInfo h C B D) +
    vecCondMutualInfo h D B C

private theorem tri_add_eq (s : ℕ) :
    (((s * (s + 1) : ℕ) : ℝ) / 2) = (((s * (s - 1) : ℕ) : ℝ) / 2) + (s : ℝ) := by
  cases s with
  | zero => norm_num
  | succ k =>
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- Equivalence of `matusSecondExpr` with the expanded form in [DoughertyFreilingZeger2011],
Section IX, eq. (81) (p. 21), under `(A, B, C, D)_DFZ = (C, D, A, B)`:
`(s(s+1)/2) I(C; D | A) + (s(s-1)/2) I(C; A | D) + 2s I(C; D | B) + s I(C; B | D)`
`+ I(D; B | C) + s I(A; B) - s I(C; D)`. -/
theorem matusSecondExpr_eq_classic (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    matusSecondExpr s h A B C D =
      (((s * (s + 1) : ℕ) : ℝ) / 2) * vecCondMutualInfo h C D A +
        (((s * (s - 1) : ℕ) : ℝ) / 2) * vecCondMutualInfo h C A D +
        (2 * (s : ℝ)) * vecCondMutualInfo h C D B +
        (s : ℝ) * vecCondMutualInfo h C B D +
        vecCondMutualInfo h D B C +
        (s : ℝ) * vecMutualInfo h A B -
        (s : ℝ) * vecMutualInfo h C D := by
  unfold matusSecondExpr ingletonExpr
  rw [tri_add_eq s]
  ring

/-- At `s = 0`, `matusSecondExpr` reduces to `I(D; B | C)`. -/
theorem matusSecondExpr_zero {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) :
    matusSecondExpr 0 h A B C D = vecCondMutualInfo h D B C := by
  unfold matusSecondExpr
  norm_num

/-- At `s = 1`, `matusSecondExpr` coincides with `zhangYeungExpr` with the first two coordinates
swapped. -/
theorem matusSecondExpr_one_eq_zhangYeung {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    matusSecondExpr 1 h A B C D = zhangYeungExpr h B A C D := by
  unfold matusSecondExpr zhangYeungExpr ingletonExpr vecCondMutualInfo vecMutualInfo
  simp only [Finset.union_left_comm, Finset.union_comm]
  norm_num
  ring

/-- Matúš's five-variable infinite non-Shannon expression with `□(A, B; C, D)`
([CsirmazCsirmaz2025], Section 9, Theorem 22, eq. (29), p. 34, crediting [Matus2007]):
`I(B; Z | A) + s · (□(A, B; C, D) + I(A; Z | B) + I(A; B | Z))`
`+ (s(s-1)/2) · (I(A; C | B) + I(A; B | C))`.
Specializing `Z = C` recovers `matusFirstExpr` (`matusFiveExpr_eq_matusFirst`) and specializing
`Z = D` recovers `matusSecondExpr` (`matusFiveExpr_eq_matusSecond`). -/
@[expose] noncomputable def matusFiveExpr (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D Z : Finset (Fin n)) : ℝ :=
  vecCondMutualInfo h B Z A +
    (s : ℝ) * (ingletonExpr h A B C D + vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z) +
    (((s * (s - 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h A C B + vecCondMutualInfo h A B C)

/-- Companion five-variable Matúš expression with `□(A, C; B, D)` ([CsirmazCsirmaz2025],
Section 9, Theorem 22, eq. (29), p. 34): obtained alongside `matusFiveExpr` in the mutual induction
that swaps `B` and `C` at each step. -/
@[expose] noncomputable def matusFiveAltExpr (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D Z : Finset (Fin n)) : ℝ :=
  vecCondMutualInfo h B Z A +
    (s : ℝ) * (ingletonExpr h A C B D + vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z) +
    (((s * (s - 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h A C B + vecCondMutualInfo h A B C)

/-- Specializing `Z = A` in `matusFiveExpr s h C D A B Z` recovers `matusFirstExpr s h A B C D`. -/
theorem matusFiveExpr_eq_matusFirst (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    matusFiveExpr s h C D A B A = matusFirstExpr s h A B C D := by
  unfold matusFiveExpr matusFirstExpr
  rw [tri_add_eq s, vecCondMutualInfo_comm h D A C, vecCondMutualInfo_comm h C A D]
  ring

/-- Specializing `Z = B` in `matusFiveExpr s h C D A B Z` recovers `matusSecondExpr s h A B C D`. -/
theorem matusFiveExpr_eq_matusSecond (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    matusFiveExpr s h C D A B B = matusSecondExpr s h A B C D := by
  unfold matusFiveExpr matusSecondExpr
  ring

end Polymatroids

/-! ### Section 3: Tuple-Level Copy Lemma -/

section CopyTuple

universe u

/-- Alphabet obtained by adjoining a new last coordinate carrying `∀ j : ↥U, α j`. -/
@[expose] def copyAlphabet {n : ℕ} (α : Fin n → Type u) (U : Finset (Fin n))
    (i : Fin (n + 1)) : Type u :=
  if h : i.val < n then α ⟨i.val, h⟩ else ∀ j : ↥U, α j

instance instFiniteCopyAlphabet {n : ℕ} {α : Fin n → Type u} [∀ i, Finite (α i)]
    (U : Finset (Fin n)) (i : Fin (n + 1)) : Finite (copyAlphabet α U i) := by
  dsimp only [copyAlphabet]
  split_ifs <;> infer_instance

/-- Assemble an original tuple `x` and a copy `u'` into a tuple over `copyAlphabet α U`. -/
private def copyVec {n : ℕ} {α : Fin n → Type u} {U : Finset (Fin n)}
    (u' : ∀ j : ↥U, α j) (x : ∀ i, α i) (i : Fin (n + 1)) : copyAlphabet α U i :=
  if h : i.val < n then cast (by simp [copyAlphabet, h]) (x ⟨i.val, h⟩)
  else cast (by simp [copyAlphabet, h]) u'

/-- Tuple-level Copy Lemma ([DoughertyFreilingZeger2011], Section II, Lemma 2, p. 3): given
`P : PMF (∀ i : Fin n, α i)` and coordinate sets `C, U`, adjoin a new last coordinate `R` that is
an independent copy of `X_U` conditioned on `X_C`. -/
noncomputable def copyTuple {n : ℕ} {α : Fin n → Type u} (P : PMF (∀ i, α i))
    (C U : Finset (Fin n)) : PMF (∀ i, copyAlphabet α U i) :=
  (condCopy (P.map fun x => (C.restrict x, U.restrict x, x))).map fun ⟨_, _, x, u'⟩ =>
    copyVec u' x

/-- On the support of `condCopy (P.map fun x => (C.restrict x, U.restrict x, x))`, the first two
components equal `C.restrict` and `U.restrict` of the third. -/
private theorem copyTuple_support_eq {n : ℕ} {α : Fin n → Type u} (P : PMF (∀ i, α i))
    (C U : Finset (Fin n)) {t}
    (ht : t ∈ (condCopy (P.map fun x => (C.restrict x, U.restrict x, x))).support) :
    t.1 = C.restrict t.2.2.1 ∧ t.2.1 = U.restrict t.2.2.1 := by
  rcases (PMF.mem_support_map_iff _ _ _).mp (condCopy_support_orig ht) with ⟨x, _, hx⟩
  simp only [Prod.mk.injEq] at hx
  rcases hx with ⟨h1, h2, rfl⟩
  exact ⟨h1.symm, h2.symm⟩

private theorem cast_injective {β₁ β₂ : Type u} (h : β₁ = β₂) : Function.Injective (cast h) := by
  subst h
  exact fun _ _ hab => hab

private def castCopyCoord {n : ℕ} {α : Fin n → Type u} {U : Finset (Fin n)} {k : Fin n}
    (v : copyAlphabet α U k.castSucc) : α k :=
  cast (by simp [copyAlphabet, k.isLt]) v

private def castCopyLast {n : ℕ} {α : Fin n → Type u} {U : Finset (Fin n)}
    (v : copyAlphabet α U (Fin.last n)) : ∀ j : ↥U, α j :=
  cast (by simp [copyAlphabet]) v

private theorem castCopyCoord_copyVec {n : ℕ} {α : Fin n → Type u} {U : Finset (Fin n)}
    (u' : ∀ j : ↥U, α j) (x : ∀ i, α i) (k : Fin n) :
    castCopyCoord (copyVec u' x k.castSucc) = x k := by
  simp [castCopyCoord, copyVec, k.isLt]

private theorem castCopyLast_copyVec {n : ℕ} {α : Fin n → Type u} {U : Finset (Fin n)}
    (u' : ∀ j : ↥U, α j) (x : ∀ i, α i) :
    castCopyLast (copyVec u' x (Fin.last n)) = u' := by
  simp [castCopyLast, copyVec]

private theorem copyTuple_raw_map_orig {n : ℕ} {α : Fin n → Type u}
    (P : PMF (∀ i, α i)) (C U : Finset (Fin n)) :
    (condCopy (P.map fun x => (C.restrict x, U.restrict x, x))).map (fun t => t.2.2.1) = P := by
  have h := congrArg (PMF.map fun t => t.2.2)
    (condCopy_map_orig (P.map fun x => (C.restrict x, U.restrict x, x)))
  rw [PMF.map_comp, PMF.map_comp] at h
  exact h.trans (PMF.map_id P)

/-- `copyTuple P C U` preserves the entropy of every subset of the original coordinates. -/
theorem entVec_copyTuple_map {n : ℕ} {α : Fin n → Type u} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (C U S : Finset (Fin n)) :
    entVec (copyTuple P C U) (S.map Fin.castSuccEmb) = entVec P S := by
  let g : (∀ i : ↥(S.map Fin.castSuccEmb), copyAlphabet α U i) → (∀ i : ↥S, α i) :=
    fun y ⟨k, hk⟩ => castCopyCoord (y ⟨k.castSucc, Finset.mem_map_of_mem _ hk⟩)
  have hg : Function.Injective g := fun _ _ h => funext fun ⟨_, hj⟩ => by
    rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
    exact cast_injective _ (congrFun h ⟨k, hk⟩)
  have hlaw : ((copyTuple P C U).map (S.map Fin.castSuccEmb).restrict).map g =
      P.map S.restrict := by
    rw [copyTuple, PMF.map_comp, PMF.map_comp]
    conv_rhs => rw [← copyTuple_raw_map_orig P C U, PMF.map_comp]
    refine congrArg (PMF.map · _) ?_
    exact funext fun t => funext fun ⟨k, _⟩ => castCopyCoord_copyVec t.2.2.2 t.2.2.1 k
  rw [entVec, entVec, ← hlaw]
  exact (entropy_map_of_injective _ hg).symm

/-- For every `S ⊆ C`, adjoining the copy coordinate `Fin.last n` to `S` has entropy `H(X_{U ∪ S})`.
-/
theorem entVec_copyTuple_insert_last {n : ℕ} {α : Fin n → Type u} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (C U : Finset (Fin n)) {S : Finset (Fin n)} (hS : S ⊆ C) :
    entVec (copyTuple P C U) (insert (Fin.last n) (S.map Fin.castSuccEmb)) =
      entVec P (U ∪ S) := by
  let T := insert (Fin.last n) (S.map Fin.castSuccEmb)
  let g : (∀ i : ↥T, copyAlphabet α U i) → (∀ j : ↥U, α j) × (∀ i : ↥S, α i) :=
    fun y => (castCopyLast (y ⟨Fin.last n, Finset.mem_insert_self _ _⟩),
      fun ⟨k, hk⟩ => castCopyCoord (y ⟨k.castSucc, Finset.mem_insert_of_mem
        (Finset.mem_map_of_mem _ hk)⟩))
  have hg : Function.Injective g := fun _ _ h => funext fun ⟨_, hj⟩ => by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact cast_injective _ (congrArg Prod.fst h)
    · rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
      exact cast_injective _ (congrFun (congrArg Prod.snd h) ⟨k, hk⟩)
  let Q := condCopy (P.map fun x => (C.restrict x, U.restrict x, x))
  have hlaw : ((copyTuple P C U).map T.restrict).map g =
      P.map fun x => (U.restrict x, S.restrict x) := by
    have h1 : ((copyTuple P C U).map T.restrict).map g =
        Q.map fun t => (t.2.2.2, S.restrict t.2.2.1) := by
      rw [copyTuple, PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · Q) (funext fun t => Prod.ext (castCopyLast_copyVec _ _)
        (funext fun ⟨k, _⟩ => castCopyCoord_copyVec _ _ k))
    rw [h1, map_congr_on_support Q (fun t => (t.2.2.2, S.restrict t.2.2.1))
        (fun t => (t.2.2.2, Finset.restrict₂ hS t.1))
        fun t ht => Prod.ext rfl ((copyTuple_support_eq P C U ht).1 ▸ rfl),
      show Q.map (fun t => (t.2.2.2, Finset.restrict₂ hS t.1)) =
          (Q.map fun ⟨c, _, _, u'⟩ => (c, u')).map (fun p => (p.2, Finset.restrict₂ hS p.1)) by
        rw [PMF.map_comp]
        rfl,
      condCopy_map_copy, PMF.map_comp, PMF.map_comp]
    rfl
  rw [entVec, ← entropy_map_restrict_union P U S, ← hlaw]
  exact (entropy_map_of_injective _ hg).symm

/-- In `copyTuple P C U`, the copy coordinate `{Fin.last n}` is conditionally independent of all
original coordinates given `C`. -/
theorem vecCondMutualInfo_copyTuple_eq_zero {n : ℕ} {α : Fin n → Type u} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (C U : Finset (Fin n)) :
    vecCondMutualInfo (entVec (copyTuple P C U))
      {Fin.last n} (Finset.univ.map Fin.castSuccEmb) (C.map Fin.castSuccEmb) = 0 := by
  let Q := condCopy (P.map fun x => (C.restrict x, U.restrict x, x))
  have hzero := condMutualInfo_condCopy_eq_zero (P.map fun x => (C.restrict x, U.restrict x, x))
  rw [condMutualInfo_map] at hzero
  have hC : entropy (Q.map fun t => t.1) = entVec (copyTuple P C U) (C.map Fin.castSuccEmb) := by
    rw [entVec_copyTuple_map, entVec, map_congr_on_support Q _ (fun t => C.restrict t.2.2.1)
        fun t ht => (copyTuple_support_eq P C U ht).1, ← copyTuple_raw_map_orig P C U, PMF.map_comp]
    rfl
  have hCU : entropy (Q.map fun t => (t.1, (t.2.1, t.2.2.1))) =
      entVec (copyTuple P C U) (Finset.univ.map Fin.castSuccEmb ∪ C.map Fin.castSuccEmb) := by
    rw [Finset.union_eq_left.mpr (Finset.map_subset_map.mpr (Finset.subset_univ C)),
      entVec_copyTuple_map, entVec,
      entropy_map_eq_of_comp Q (F := fun t => t.2.2.1)
        (e := fun x => (C.restrict x, (U.restrict x, x))) (fun _ _ h => congrArg (·.2.2) h)
        fun t ht => by rw [(copyTuple_support_eq P C U ht).1, (copyTuple_support_eq P C U ht).2],
      copyTuple_raw_map_orig P C U]
    exact (entropy_map_of_injective P
      fun _ _ h => funext fun i => congrFun h ⟨i, Finset.mem_univ i⟩).symm
  have hCR : entropy (Q.map fun t => (t.1, t.2.2.2)) =
      entVec (copyTuple P C U) ({Fin.last n} ∪ C.map Fin.castSuccEmb) := by
    rw [Finset.singleton_union, entVec_copyTuple_insert_last P C U Finset.Subset.rfl,
      ← entropy_map_restrict_union P U C,
      show Q.map (fun t => (t.1, t.2.2.2)) = P.map fun x => (C.restrict x, U.restrict x) by
        change Q.map (fun ⟨c, _, _, u'⟩ => (c, u')) = _
        rw [condCopy_map_copy, PMF.map_comp]
        rfl]
    exact entropy_map_eq_of_comp P (F := fun x => (U.restrict x, C.restrict x))
      (e := Prod.swap) Prod.swap_injective fun _ _ => rfl
  have hCUR : entropy (Q.map fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2)) =
      entVec (copyTuple P C U)
        ({Fin.last n} ∪ Finset.univ.map Fin.castSuccEmb ∪ C.map Fin.castSuccEmb) := by
    rw [show ({Fin.last n} ∪ Finset.univ.map Fin.castSuccEmb ∪ C.map Fin.castSuccEmb :
          Finset (Fin (n + 1))) = Finset.univ from
        Finset.ext (Fin.lastCases (by simp) fun _ => by simp),
      entVec, entropy_map_of_injective (copyTuple P C U)
        fun _ _ h => funext fun i => congrFun h ⟨i, Finset.mem_univ i⟩,
      entropy_map_eq_of_comp Q (F := fun t => (t.2.2.1, t.2.2.2))
        (e := fun p => (C.restrict p.1, (U.restrict p.1, p.1), p.2))
        (fun _ _ h => Prod.ext (congrArg (·.2.1.2) h) (congrArg (·.2.2) h))
        fun t ht => by rw [(copyTuple_support_eq P C U ht).1, (copyTuple_support_eq P C U ht).2],
      copyTuple]
    exact (entropy_map_eq_of_comp Q (F := fun t => (t.2.2.1, t.2.2.2))
      (e := fun p => copyVec p.2 p.1) (fun _ _ h => Prod.ext
        (funext fun k => by
          simpa only [castCopyCoord_copyVec] using
            congrArg (fun f => castCopyCoord (f k.castSucc)) h)
        (by
          simpa only [castCopyLast_copyVec] using
            congrArg (fun f => castCopyLast (f (Fin.last n))) h))
      fun _ _ => rfl).symm
  unfold vecCondMutualInfo
  linarith [hzero, hC, hCU, hCR, hCUR]

/-- Shared one-step preservation summary for `copyTuple P C U`. -/
private theorem copyTuple_step_info {n : ℕ} {α : Fin n → Type u} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (C U : Finset (Fin n)) :
    let Q := copyTuple P C U
    let f := Fin.castSuccEmb (n := n)
    let R : Finset (Fin (n + 1)) := {Fin.last n}
    (∀ X Y : Finset (Fin n),
      vecMutualInfo (entVec Q) (X.map f) (Y.map f) = vecMutualInfo (entVec P) X Y) ∧
    (∀ X Y Z : Finset (Fin n),
      vecCondMutualInfo (entVec Q) (X.map f) (Y.map f) (Z.map f) =
        vecCondMutualInfo (entVec P) X Y Z) ∧
    (∀ X Y : Finset (Fin n), X ⊆ C → Y ⊆ C →
      vecCondMutualInfo (entVec Q) (X.map f) (Y.map f) R = vecCondMutualInfo (entVec P) X Y U) ∧
    (∀ X Y : Finset (Fin n), X ⊆ C → Y ⊆ C →
      vecCondMutualInfo (entVec Q) R (X.map f) (Y.map f) = vecCondMutualInfo (entVec P) U X Y) ∧
    (∀ X : Finset (Fin n), vecCondMutualInfo (entVec Q) R (X.map f) (C.map f) = 0) := by
  intro Q f R
  have hR (S : Finset (Fin n)) (hS : S ⊆ C) : entVec Q (R ∪ S.map f) = entVec P (U ∪ S) := by
    rw [Finset.singleton_union]
    exact entVec_copyTuple_insert_last P C U hS
  refine ⟨fun X Y => ?_, fun X Y Z => ?_, fun X Y hX hY => ?_, fun X Y hX hY => ?_, fun X => ?_⟩
  · simp only [vecMutualInfo, ← Finset.map_union, Q, f, entVec_copyTuple_map]
  · simp only [vecCondMutualInfo, ← Finset.map_union, Q, f, entVec_copyTuple_map]
  · simp only [vecCondMutualInfo, Finset.union_comm _ R, ← Finset.map_union,
      hR X hX, hR Y hY, hR (X ∪ Y) (Finset.union_subset hX hY),
      show entVec Q R = entVec P U by simpa using hR ∅ (Finset.empty_subset _),
      Finset.union_comm U]
  · simp only [vecCondMutualInfo, Finset.union_assoc R, ← Finset.map_union,
      hR Y hY, hR (X ∪ Y) (Finset.union_subset hX hY), Q, f, entVec_copyTuple_map,
      Finset.union_assoc U]
  · exact (entVec_isPolymatroid Q).vecCondMutualInfo_zero_of_subset
      (vecCondMutualInfo_copyTuple_eq_zero P C U) Finset.Subset.rfl
      (Finset.map_subset_map.mpr (Finset.subset_univ X))

end CopyTuple

/-! ### Section 4: Zhang–Yeung, Matúš First Family, and DFZ Rule [2] Family -/

section NonShannonInequalities

private theorem cmi_union_step {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A R C D : Finset (Fin n)}
    (h0 : vecCondMutualInfo h R A (C ∪ D) = 0) :
    vecCondMutualInfo h (A ∪ R) C D ≤ vecCondMutualInfo h A C D + vecCondMutualInfo h R C D := by
  have := hh.vecCondMutualInfo_nonneg A R D
  simp only [vecCondMutualInfo, Finset.union_left_comm, Finset.union_comm] at *
  linarith

private theorem ingletonExpr_copyTuple {m : ℕ} {β : Fin m → Type} [∀ i, Finite (β i)]
    (Q : PMF (∀ i, β i)) (C U A B C' D' : Finset (Fin m)) :
    let f := Fin.castSuccEmb (n := m)
    ingletonExpr (entVec (copyTuple Q C U)) (A.map f) (B.map f) (C'.map f) (D'.map f) =
      ingletonExpr (entVec Q) A B C' D' := by
  obtain ⟨hmi, hcmi, _, _, _⟩ := copyTuple_step_info Q C U
  simp only [ingletonExpr, hcmi, hmi]

private theorem dfzRule2_one_step_identity {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A B C D R : Finset (Fin n)}
    (hci : vecCondMutualInfo h R (A ∪ B) (C ∪ D) = 0) :
    vecCondMutualInfo h C D (A ∪ R) ≤
      ingletonExpr h C D A B + vecCondMutualInfo h C D R +
        vecCondMutualInfo h R C D + vecCondMutualInfo h R D C := by
  have ⟨_, _⟩ := hh.vecCondMutualInfo_zero_split hci
  have := hh.vecCondMutualInfo_nonneg A R C
  have := hh.vecCondMutualInfo_nonneg A R D
  have := hh.vecCondMutualInfo_nonneg B R C
  have := hh.vecCondMutualInfo_nonneg B R D
  have := hh.vecCondMutualInfo_nonneg C D (B ∪ R)
  have := hh.vecCondMutualInfo_nonneg A B R
  have := hh.vecCondMutualInfo_nonneg R (C ∪ D) (A ∪ B)
  simp only [ingletonExpr, vecCondMutualInfo, vecMutualInfo,
    Finset.union_left_comm, Finset.union_comm] at *
  linarith

/-- `k`-step Copy Lemma induction underlying `dfzRule2Expr`: iterating conditional copies across
`C ∪ D` produces the quadratic `s(s+1)/2` inequality on `EntropicRegion n`. -/
private theorem dfzRule2_copy_recursion
    {n : ℕ} {α : Fin n → Type} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (A B C D : Finset (Fin n)) :
    ∀ k : ℕ, ∃ (m : ℕ) (β : Fin m → Type) (_ : ∀ i, Finite (β i)) (Q : PMF (∀ i, β i))
        (A' B' C' D' U : Finset (Fin m)),
      ingletonExpr (entVec Q) C' D' A' B' = ingletonExpr (entVec P) C D A B ∧
      vecCondMutualInfo (entVec Q) C' D' A' = vecCondMutualInfo (entVec P) C D A ∧
      vecCondMutualInfo (entVec Q) A' C' D' = vecCondMutualInfo (entVec P) A C D ∧
      vecCondMutualInfo (entVec Q) A' D' C' = vecCondMutualInfo (entVec P) A D C ∧
      vecCondMutualInfo (entVec Q) U C' D' ≤
        ((k + 1 : ℕ) : ℝ) * vecCondMutualInfo (entVec P) A C D ∧
      vecCondMutualInfo (entVec Q) U D' C' ≤
        ((k + 1 : ℕ) : ℝ) * vecCondMutualInfo (entVec P) A D C ∧
      vecCondMutualInfo (entVec Q) C' D' U ≤
        (k : ℝ) * ingletonExpr (entVec P) C D A B + vecCondMutualInfo (entVec P) C D A +
          (((k * (k + 1) : ℕ) : ℝ) / 2) *
            (vecCondMutualInfo (entVec P) A C D + vecCondMutualInfo (entVec P) A D C)
  | 0 => ⟨n, α, inferInstance, P, A, B, C, D, A, rfl, rfl, rfl, rfl,
      by norm_num, by norm_num, by norm_num⟩
  | k + 1 => by
      obtain ⟨m, β, _, Q, A', B', C', D', U, hbox, hcda, hacd, hadc, hUC, hUD, hCDU⟩ :=
        dfzRule2_copy_recursion P A B C D k
      let Q' := copyTuple Q (C' ∪ D') U
      let f := Fin.castSuccEmb (n := m)
      obtain ⟨_, hcmi, hR3, hR1, hci⟩ := copyTuple_step_info Q (C' ∪ D') U
      have hbox'' := (ingletonExpr_copyTuple Q (C' ∪ D') U C' D' A' B').trans hbox
      have hacd'' := (hcmi A' C' D').trans hacd
      have hadc'' := (hcmi A' D' C').trans hadc
      have hR_CD := hR1 C' D' Finset.subset_union_left Finset.subset_union_right
      have hR_DC := hR1 D' C' Finset.subset_union_right Finset.subset_union_left
      have hpm := entVec_isPolymatroid Q'
      have hci_AB : vecCondMutualInfo (entVec Q') {Fin.last m} (A'.map f ∪ B'.map f)
          (C'.map f ∪ D'.map f) = 0 := by
        simpa only [Finset.map_union] using hci (A' ∪ B')
      refine ⟨m + 1, copyAlphabet β U, inferInstance, Q', A'.map f, B'.map f, C'.map f, D'.map f,
        A'.map f ∪ {Fin.last m}, hbox'', (hcmi C' D' A').trans hcda, hacd'', hadc'', ?_, ?_, ?_⟩
      · cast_linarith [cmi_union_step hpm (hpm.vecCondMutualInfo_zero_split hci_AB).1,
          hacd'', hR_CD]
      · cast_linarith [cmi_union_step hpm
          (Finset.union_comm (C'.map f) (D'.map f) ▸ (hpm.vecCondMutualInfo_zero_split hci_AB).1),
          hadc'', hR_DC]
      · have htri := tri_add_eq (k + 1)
        simp only [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k] at htri
        cast_linarith [dfzRule2_one_step_identity hpm hci_AB, hbox'',
          hR3 C' D' Finset.subset_union_left Finset.subset_union_right, hR_CD, hR_DC, htri]

@[fun_prop]
private theorem continuous_vecMutualInfo {n : ℕ} (A B : Finset (Fin n)) :
    Continuous fun h : Finset (Fin n) → ℝ => vecMutualInfo h A B := by
  unfold vecMutualInfo
  fun_prop

@[fun_prop]
private theorem continuous_vecCondMutualInfo {n : ℕ} (A B C : Finset (Fin n)) :
    Continuous fun h : Finset (Fin n) → ℝ => vecCondMutualInfo h A B C := by
  unfold vecCondMutualInfo
  fun_prop

@[fun_prop]
private theorem continuous_ingletonExpr {n : ℕ} (A B C D : Finset (Fin n)) :
    Continuous fun h : Finset (Fin n) → ℝ => ingletonExpr h A B C D := by
  unfold ingletonExpr
  fun_prop

private theorem almostEntropic_nonneg_of_continuous {n : ℕ}
    {f : (Finset (Fin n) → ℝ) → ℝ} (hf : Continuous f)
    (hEnt : ∀ h ∈ EntropicRegion n, 0 ≤ f h) {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) : 0 ≤ f h :=
  closure_minimal (s := EntropicRegion n) (t := {v | 0 ≤ f v}) hEnt
    (isClosed_le continuous_const hf) hh

/-- **Dougherty–Freiling–Zeger Rule [2] infinite non-Shannon family on `Γ*_n`**
([DoughertyFreilingZeger2011], Section XI, p. 36, under `(A, B, C, D)_DFZ = (C, D, A, B)`): for
every `s : ℕ`, every `h ∈ EntropicRegion n`, and any four subsets `A, B, C, D`,
`0 ≤ dfzRule2Expr s h A B C D`. -/
theorem dfzRule2_ineq_entropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ dfzRule2Expr s h A B C D := by
  rcases hh with ⟨_, _, P, rfl⟩
  obtain ⟨_, _, _, Q, _, _, C', D', U, _, _, _, _, _, _, hCDU⟩ :=
    dfzRule2_copy_recursion P A B C D s
  unfold dfzRule2Expr
  linarith [(entVec_isPolymatroid Q).vecCondMutualInfo_nonneg C' D' U]

/-- **Dougherty–Freiling–Zeger Rule [2] infinite non-Shannon family on `closure (Γ*_n)`**
([DoughertyFreilingZeger2011], Section XI, p. 36): every `h ∈ AlmostEntropicCone n` satisfies
`0 ≤ dfzRule2Expr s h A B C D` for all `s : ℕ`. -/
theorem dfzRule2_ineq_almostEntropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ dfzRule2Expr s h A B C D :=
  almostEntropic_nonneg_of_continuous (by unfold dfzRule2Expr; fun_prop)
    (fun _ hh' => dfzRule2_ineq_entropic s hh' A B C D) hh

/-- **Zhang–Yeung non-Shannon inequality on `Γ*_n`** ([ZhangYeung1998], Section II, Theorem 3,
eqs. (20)–(21), p. 1442, under `(X, Y, Z, U) = (A, B, C, D)`): for every `h ∈ EntropicRegion n`
and any four subsets `A, B, C, D`, `0 ≤ zhangYeungExpr h A B C D`. -/
theorem zhangYeung_ineq_entropic {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ zhangYeungExpr h A B C D := by
  rw [← dfzRule2Expr_one_eq_zhangYeung]
  exact dfzRule2_ineq_entropic 1 hh A B C D

/-- **Zhang–Yeung non-Shannon inequality on `closure (Γ*_n)`** ([ZhangYeung1998], Section II,
Theorem 3, eqs. (20)–(21), p. 1442): every `h ∈ AlmostEntropicCone n` satisfies
`0 ≤ zhangYeungExpr h A B C D`. -/
theorem zhangYeung_ineq_almostEntropic {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ zhangYeungExpr h A B C D := by
  rw [← dfzRule2Expr_one_eq_zhangYeung]
  exact dfzRule2_ineq_almostEntropic 1 hh A B C D

private theorem matusFive_step_cmi {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A B C Z : Finset (Fin n)}
    (hZC : vecCondMutualInfo h Z C (A ∪ B) = 0) :
    vecCondMutualInfo h A Z C ≤ vecCondMutualInfo h A Z B + vecCondMutualInfo h A B C ∧
    vecCondMutualInfo h A C Z ≤ vecCondMutualInfo h A B Z + vecCondMutualInfo h A C B := by
  have := hh.vecCondMutualInfo_nonneg A B (C ∪ Z)
  have := hh.vecCondMutualInfo_nonneg C Z B
  simp only [vecCondMutualInfo, Finset.union_left_comm, Finset.union_comm] at *
  exact ⟨by linarith, by linarith⟩

private theorem matusFive_step_box {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A B C D Z : Finset (Fin n)}
    (hci : vecCondMutualInfo h Z (C ∪ D) (A ∪ B) = 0) :
    vecCondMutualInfo h C Z A ≤
      vecCondMutualInfo h B Z A + ingletonExpr h A B C D +
        vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z := by
  have ⟨_, _⟩ := hh.vecCondMutualInfo_zero_split hci
  have := hh.vecCondMutualInfo_nonneg A B (D ∪ Z)
  have := hh.vecCondMutualInfo_nonneg A B (C ∪ Z)
  have := hh.vecCondMutualInfo_nonneg A Z (C ∪ D)
  have := hh.vecCondMutualInfo_nonneg B Z (A ∪ C ∪ D)
  have := hh.vecCondMutualInfo_nonneg C D Z
  have := hh.vecCondMutualInfo_nonneg C Z B
  have := hh.vecCondMutualInfo_nonneg D Z B
  have := hh.vecCondMutualInfo_nonneg D Z A
  simp only [ingletonExpr, vecCondMutualInfo, vecMutualInfo,
    Finset.union_left_comm, Finset.union_comm] at *
  linarith

private theorem matusFive_step_boxAlt {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A B C D Z : Finset (Fin n)}
    (hci : vecCondMutualInfo h Z (C ∪ D) (A ∪ B) = 0) :
    vecCondMutualInfo h C Z A ≤
      vecCondMutualInfo h B Z A + ingletonExpr h A C B D +
        vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z := by
  have ⟨_, _⟩ := hh.vecCondMutualInfo_zero_split hci
  have := hh.vecCondMutualInfo_nonneg A B (C ∪ Z)
  have := hh.vecCondMutualInfo_nonneg A C (D ∪ Z)
  have := hh.vecCondMutualInfo_nonneg A Z (B ∪ D)
  have := hh.vecCondMutualInfo_nonneg B D Z
  have := hh.vecCondMutualInfo_nonneg B Z (A ∪ C ∪ D)
  have := hh.vecCondMutualInfo_nonneg C Z B
  have := hh.vecCondMutualInfo_nonneg D Z C
  have := hh.vecCondMutualInfo_nonneg D Z A
  simp only [ingletonExpr, vecCondMutualInfo, vecMutualInfo,
    Finset.union_left_comm, Finset.union_comm] at *
  linarith

private theorem matusFive_step_algebra {k : ℕ} {n : ℕ} {h : Finset (Fin n) → ℝ}
    {A B C Z : Finset (Fin n)} {box : ℝ}
    (hb : vecCondMutualInfo h C Z A ≤
      vecCondMutualInfo h B Z A + box + vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z)
    (hc1 : vecCondMutualInfo h A Z C ≤ vecCondMutualInfo h A Z B + vecCondMutualInfo h A B C)
    (hc2 : vecCondMutualInfo h A C Z ≤ vecCondMutualInfo h A B Z + vecCondMutualInfo h A C B)
    (ih : 0 ≤ vecCondMutualInfo h C Z A +
      (k : ℝ) * (box + vecCondMutualInfo h A Z C + vecCondMutualInfo h A C Z) +
      (((k * (k - 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h A B C + vecCondMutualInfo h A C B)) :
    0 ≤ vecCondMutualInfo h B Z A +
      ((k + 1 : ℕ) : ℝ) * (box + vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z) +
      ((((k + 1) * ((k + 1) - 1) : ℕ) : ℝ) / 2) *
        (vecCondMutualInfo h A C B + vecCondMutualInfo h A B C) := by
  rw [Nat.add_sub_cancel, Nat.mul_comm, tri_add_eq k]
  push_cast at ih ⊢
  linarith [mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg k)]

private theorem matusFive_step_combine {k : ℕ} {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A B C D Z : Finset (Fin n)}
    (hci : vecCondMutualInfo h Z (C ∪ D) (A ∪ B) = 0)
    (ih1 : 0 ≤ matusFiveExpr k h A C B D Z) (ih2 : 0 ≤ matusFiveAltExpr k h A C B D Z) :
    0 ≤ matusFiveExpr (k + 1) h A B C D Z ∧ 0 ≤ matusFiveAltExpr (k + 1) h A B C D Z := by
  have ⟨hc1, hc2⟩ := matusFive_step_cmi hh (hh.vecCondMutualInfo_zero_split hci).1
  exact ⟨matusFive_step_algebra (matusFive_step_box hh hci) hc1 hc2 ih2,
    matusFive_step_algebra (matusFive_step_boxAlt hh hci) hc1 hc2 ih1⟩

private theorem matusFive_ineq_entropic_both :
    ∀ (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ},
      h ∈ EntropicRegion n → ∀ (A B C D Z : Finset (Fin n)),
        0 ≤ matusFiveExpr s h A B C D Z ∧ 0 ≤ matusFiveAltExpr s h A B C D Z
  | 0, _, _, hh, A, B, C, D, Z => by
      rcases hh with ⟨_, _, P, rfl⟩
      simp [matusFiveExpr, matusFiveAltExpr,
        (entVec_isPolymatroid P).vecCondMutualInfo_nonneg B Z A]
  | k + 1, n, _, hh, A, B, C, D, Z => by
      rcases hh with ⟨α, _, P, rfl⟩
      let Q := copyTuple P (A ∪ B) Z
      let f := Fin.castSuccEmb (n := n)
      obtain ⟨_, hcmi, hR3, hR1, hci⟩ := copyTuple_step_info P (A ∪ B) Z
      have ⟨ih1, ih2⟩ := matusFive_ineq_entropic_both k
        ⟨copyAlphabet α Z, inferInstance, Q, rfl⟩ (A.map f) (C.map f) (B.map f) (D.map f)
        {Fin.last n}
      have ⟨h1, h2⟩ := matusFive_step_combine (entVec_isPolymatroid Q)
        (by simpa only [Finset.map_union] using hci (C ∪ D)) ih1 ih2
      unfold matusFiveExpr at h1 ⊢
      unfold matusFiveAltExpr at h2 ⊢
      rw [vecCondMutualInfo_comm _ (B.map f), vecCondMutualInfo_comm _ (A.map f),
        hR1 B A Finset.subset_union_right Finset.subset_union_left,
        hR1 A B Finset.subset_union_left Finset.subset_union_right,
        vecCondMutualInfo_comm _ Z B, vecCondMutualInfo_comm _ Z A,
        hR3 A B Finset.subset_union_left Finset.subset_union_right,
        hcmi A C B, hcmi A B C] at h1 h2
      exact ⟨ingletonExpr_copyTuple P (A ∪ B) Z A B C D ▸ h1,
        ingletonExpr_copyTuple P (A ∪ B) Z A C B D ▸ h2⟩

/-- **Matúš's five-variable infinite non-Shannon family on `Γ*_n`** ([CsirmazCsirmaz2025],
Section 9, Theorem 22, eq. (29), p. 34, crediting [Matus2007]): for every `s : ℕ`, every
`h ∈ EntropicRegion n`, and any five subsets `A, B, C, D, Z`,
`0 ≤ matusFiveExpr s h A B C D Z`. -/
theorem matusFive_ineq_entropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D Z : Finset (Fin n)) :
    0 ≤ matusFiveExpr s h A B C D Z :=
  (matusFive_ineq_entropic_both s hh A B C D Z).1

/-- **Matúš's five-variable infinite non-Shannon family (companion Ingleton variant) on `Γ*_n`**
([CsirmazCsirmaz2025], Section 9, Theorem 22, eq. (29), p. 34): for every `s : ℕ`, every
`h ∈ EntropicRegion n`, and any five subsets `A, B, C, D, Z`,
`0 ≤ matusFiveAltExpr s h A B C D Z`. -/
theorem matusFiveAlt_ineq_entropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D Z : Finset (Fin n)) :
    0 ≤ matusFiveAltExpr s h A B C D Z :=
  (matusFive_ineq_entropic_both s hh A B C D Z).2

/-- **Matúš's five-variable infinite non-Shannon family on `closure (Γ*_n)`**
([CsirmazCsirmaz2025], Section 9, Theorem 22, eq. (29), p. 34): every `h ∈ AlmostEntropicCone n`
satisfies `0 ≤ matusFiveExpr s h A B C D Z` for all `s : ℕ`. -/
theorem matusFive_ineq_almostEntropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D Z : Finset (Fin n)) :
    0 ≤ matusFiveExpr s h A B C D Z :=
  almostEntropic_nonneg_of_continuous (by unfold matusFiveExpr; fun_prop)
    (fun _ hh' => matusFive_ineq_entropic s hh' A B C D Z) hh

/-- **Matúš's five-variable infinite non-Shannon family (companion variant) on `closure (Γ*_n)`**
([CsirmazCsirmaz2025], Section 9, Theorem 22, eq. (29), p. 34): every `h ∈ AlmostEntropicCone n`
satisfies `0 ≤ matusFiveAltExpr s h A B C D Z` for all `s : ℕ`. -/
theorem matusFiveAlt_ineq_almostEntropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D Z : Finset (Fin n)) :
    0 ≤ matusFiveAltExpr s h A B C D Z :=
  almostEntropic_nonneg_of_continuous (by unfold matusFiveAltExpr; fun_prop)
    (fun _ hh' => matusFiveAlt_ineq_entropic s hh' A B C D Z) hh

/-- **Matúš's first infinite non-Shannon family on `Γ*_n`** ([DoughertyFreilingZeger2011],
Section IX, eq. (80), p. 20, quoting [Matus2007], Corollary 3, formula (4), under
`(A, B, C, D)_DFZ = (C, D, A, B)`): for every `s : ℕ`, every `h ∈ EntropicRegion n`, and any four
subsets `A, B, C, D`, `0 ≤ matusFirstExpr s h A B C D`. Obtained as the `Z = A` specialization of
`matusFive_ineq_entropic`. At `s = 2` this matches eq. (37) (Section V, p. 8) and eq. (82)
(Section IX, p. 21) of [DoughertyFreilingZeger2011]. -/
theorem matusFirst_ineq_entropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ matusFirstExpr s h A B C D := by
  rw [← matusFiveExpr_eq_matusFirst]
  exact matusFive_ineq_entropic s hh C D A B A

/-- **Matúš's first infinite non-Shannon family on `closure (Γ*_n)`**
([DoughertyFreilingZeger2011], Section IX, eq. (80), p. 20): every `h ∈ AlmostEntropicCone n`
satisfies `0 ≤ matusFirstExpr s h A B C D` for all `s : ℕ`. -/
theorem matusFirst_ineq_almostEntropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ matusFirstExpr s h A B C D := by
  rw [← matusFiveExpr_eq_matusFirst]
  exact matusFive_ineq_almostEntropic s hh C D A B A

/-- **Matúš's second infinite non-Shannon family on `Γ*_n`** ([DoughertyFreilingZeger2011],
Section IX, eq. (81), p. 21, quoting [Matus2007], under `(A, B, C, D)_DFZ = (C, D, A, B)`): for
every `s : ℕ`, every `h ∈ EntropicRegion n`, and any four subsets `A, B, C, D`,
`0 ≤ matusSecondExpr s h A B C D`. Obtained as the `Z = B` specialization of
`matusFive_ineq_entropic`. -/
theorem matusSecond_ineq_entropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ matusSecondExpr s h A B C D := by
  rw [← matusFiveExpr_eq_matusSecond]
  exact matusFive_ineq_entropic s hh C D A B B

/-- **Matúš's second infinite non-Shannon family on `closure (Γ*_n)`**
([DoughertyFreilingZeger2011], Section IX, eq. (81), p. 21): every `h ∈ AlmostEntropicCone n`
satisfies `0 ≤ matusSecondExpr s h A B C D` for all `s : ℕ`. -/
theorem matusSecond_ineq_almostEntropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ matusSecondExpr s h A B C D := by
  rw [← matusFiveExpr_eq_matusSecond]
  exact matusFive_ineq_almostEntropic s hh C D A B B

/-- **Direct PMF form of the Zhang–Yeung inequality** ([ZhangYeung1998], Section II, Theorem 3,
eqs. (20)–(21), p. 1442, under `(X, Y, Z, U) = (A, B, C, D)`, for finite-alphabet `PMF`s):
for any joint law `ν : PMF Ω` and any four finite-valued random variables `A, B, C, D`,
`2 I(C; D) ≤ I(A; B) + I(A; (C, D)) + 3 I(C; D | A) + I(C; D | B)`. -/
theorem zhangYeung_ineq_pmf {Ω α β γ δ : Type*} [Finite α] [Finite β] [Finite γ] [Finite δ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    2 * mutualInfo (ν.map fun ω => (C ω, D ω)) ≤
      mutualInfo (ν.map fun ω => (A ω, B ω)) +
        mutualInfo (ν.map fun ω => (A ω, (C ω, D ω))) +
        3 * condMutualInfo (ν.map fun ω => (A ω, C ω, D ω)) +
        condMutualInfo (ν.map fun ω => (B ω, C ω, D ω)) := by
  let eA := Finite.equivFin α
  let eB := Finite.equivFin β
  let eC := Finite.equivFin γ
  let eD := Finite.equivFin δ
  let T : Fin 4 → Type
    | 0 => Fin (Nat.card α) | 1 => Fin (Nat.card β)
    | 2 => Fin (Nat.card γ) | 3 => Fin (Nat.card δ)
  let tuple (ω : Ω) : ∀ i : Fin 4, T i
    | 0 => eA (A ω) | 1 => eB (B ω) | 2 => eC (C ω) | 3 => eD (D ω)
  have hzy := zhangYeung_ineq_entropic
    ⟨T, fun i => by fin_cases i <;> exact inferInstance, ν.map tuple, rfl⟩ {0} {1} {2} {3}
  rw [zhangYeungExpr_eq_classic] at hzy
  unfold vecMutualInfo vecCondMutualInfo at hzy
  simp only [Finset.union_comm ({2} : Finset (Fin 4)) {0},
    Finset.union_comm ({3} : Finset (Fin 4)) {0}, Finset.union_comm ({2} : Finset (Fin 4)) {1},
    Finset.union_comm ({3} : Finset (Fin 4)) {1},
    Finset.union_comm ({2} ∪ {3} : Finset (Fin 4)) {0},
    Finset.union_comm ({2} ∪ {3} : Finset (Fin 4)) {1}] at hzy
  simp only [Finset.singleton_union, entVec_singleton, entVec_pair, entVec_triple,
    PMF.map_comp, Function.comp_def, tuple] at hzy
  rw [entropy_map_eq_of_comp ν (F := A) eA.injective fun _ _ => rfl,
    entropy_map_eq_of_comp ν (F := B) eB.injective fun _ _ => rfl,
    entropy_map_eq_of_comp ν (F := C) eC.injective fun _ _ => rfl,
    entropy_map_eq_of_comp ν (F := D) eD.injective fun _ _ => rfl,
    entropy_map_eq_of_comp ν (G := fun ω => (eA (A ω), eB (B ω))) (F := fun ω => (A ω, B ω))
      (eA.prodCongr eB).injective fun _ _ => rfl,
    entropy_map_eq_of_comp ν (G := fun ω => (eC (C ω), eD (D ω))) (F := fun ω => (C ω, D ω))
      (eC.prodCongr eD).injective fun _ _ => rfl,
    entropy_map_eq_of_comp ν (G := fun ω => (eA (A ω), eC (C ω))) (F := fun ω => (A ω, C ω))
      (eA.prodCongr eC).injective fun _ _ => rfl,
    entropy_map_eq_of_comp ν (G := fun ω => (eA (A ω), eD (D ω))) (F := fun ω => (A ω, D ω))
      (eA.prodCongr eD).injective fun _ _ => rfl,
    entropy_map_eq_of_comp ν (G := fun ω => (eB (B ω), eC (C ω))) (F := fun ω => (B ω, C ω))
      (eB.prodCongr eC).injective fun _ _ => rfl,
    entropy_map_eq_of_comp ν (G := fun ω => (eB (B ω), eD (D ω))) (F := fun ω => (B ω, D ω))
      (eB.prodCongr eD).injective fun _ _ => rfl,
    entropy_map_eq_of_comp ν (G := fun ω => (eA (A ω), eC (C ω), eD (D ω)))
      (F := fun ω => (A ω, C ω, D ω)) (eA.prodCongr (eC.prodCongr eD)).injective fun _ _ => rfl,
    entropy_map_eq_of_comp ν (G := fun ω => (eB (B ω), eC (C ω), eD (D ω)))
      (F := fun ω => (B ω, C ω, D ω)) (eB.prodCongr (eC.prodCongr eD)).injective fun _ _ => rfl]
    at hzy
  rw [mutualInfo_map, mutualInfo_map, mutualInfo_map, condMutualInfo_map, condMutualInfo_map]
  linarith

end NonShannonInequalities

/-! ### Section 5: Strict Separation `closure (Γ*_n) ≠ Γ_n` for `n ≥ 4` -/

section Separation

/-- The 4-variable witness polymatroid of [ZhangYeung1998], Section II, Theorem 4 (p. 1443),
with scale `a = 1` and `(X, Y, Z, U) = (0, 1, 2, 3)`: `∅ ↦ 0`, singletons `↦ 2`, `{0, 1} ↦ 4`,
the other five pairs `↦ 3`, and subsets of size `≥ 3 ↦ 4`. -/
@[expose] def vamos4Vec (S : Finset (Fin 4)) : ℝ :=
  if S = ∅ then 0
  else if S.card = 1 then 2
  else if S = ({0, 1} : Finset (Fin 4)) then 4
  else if S.card = 2 then 3
  else 4

/-- Natural-number form of `vamos4Vec`, for decidable evaluation on `Finset (Fin 4)`. -/
@[expose] def vamos4Nat (S : Finset (Fin 4)) : ℕ :=
  if S = ∅ then 0
  else if S.card = 1 then 2
  else if S = ({0, 1} : Finset (Fin 4)) then 4
  else if S.card = 2 then 3
  else 4

/-- `vamos4Vec` is the real cast of `vamos4Nat`. -/
theorem vamos4Vec_eq_nat (S : Finset (Fin 4)) : vamos4Vec S = (vamos4Nat S : ℝ) := by
  unfold vamos4Vec vamos4Nat
  split_ifs <;> norm_num

private theorem vamos4Nat_mono_submod_decide :
    (∀ S T : Finset (Fin 4), S ⊆ T → vamos4Nat S ≤ vamos4Nat T) ∧
    (∀ S T : Finset (Fin 4),
      vamos4Nat (S ∪ T) + vamos4Nat (S ∩ T) ≤ vamos4Nat S + vamos4Nat T) := by
  decide

/-- `vamos4Vec` is a Shannon polymatroid (`vamos4Vec ∈ Γ_4`). -/
theorem vamos4Vec_isPolymatroid : IsPolymatroid vamos4Vec where
  empty_eq := by simp [vamos4Vec]
  mono hST := by
    simp only [vamos4Vec_eq_nat]
    exact_mod_cast vamos4Nat_mono_submod_decide.1 _ _ hST
  submod S T := by
    simp only [vamos4Vec_eq_nat]
    exact_mod_cast vamos4Nat_mono_submod_decide.2 S T

private theorem vamos4Vec_cmi_zero {X Y Z : Finset (Fin 4)}
    (h : (vamos4Nat (X ∪ Z) : ℤ) + vamos4Nat (Y ∪ Z) - vamos4Nat Z - vamos4Nat (X ∪ Y ∪ Z) = 0) :
    vecCondMutualInfo vamos4Vec X Y Z = 0 := by
  simp only [vecCondMutualInfo, vamos4Vec_eq_nat]
  cast_linarith [h]

private theorem ingletonExpr_vamos4Vec : ingletonExpr vamos4Vec {2} {3} {0} {1} = -1 := by
  have hmi : ((vamos4Nat {0} : ℤ) + vamos4Nat {1} - vamos4Nat ({0} ∪ {1}) -
      (vamos4Nat {2} + vamos4Nat {3} - vamos4Nat ({2} ∪ {3})) = -1) := by
    decide
  unfold ingletonExpr
  rw [vamos4Vec_cmi_zero (X := {2}) (Y := {3}) (Z := {0}) (by decide),
    vamos4Vec_cmi_zero (X := {2}) (Y := {3}) (Z := {1}) (by decide)]
  simp only [vecMutualInfo, vamos4Vec_eq_nat]
  cast_linarith [hmi]

/-- Every member of Matúš's first infinite family evaluates to `-s` on `vamos4Vec`. -/
theorem matusFirstExpr_vamos4Vec (s : ℕ) :
    matusFirstExpr s vamos4Vec {0} {1} {2} {3} = -(s : ℝ) := by
  unfold matusFirstExpr
  rw [ingletonExpr_vamos4Vec,
    vamos4Vec_cmi_zero (X := {0}) (Y := {3}) (Z := {2}) (by decide),
    vamos4Vec_cmi_zero (X := {2}) (Y := {3}) (Z := {0}) (by decide),
    vamos4Vec_cmi_zero (X := {0}) (Y := {2}) (Z := {3}) (by decide)]
  ring

/-- The 4-variable Zhang–Yeung witness violates `zhangYeungExpr` by `-1`. -/
theorem zhangYeungExpr_vamos4Vec : zhangYeungExpr vamos4Vec {0} {1} {2} {3} = -1 := by
  have h := matusFirstExpr_vamos4Vec 1
  unfold matusFirstExpr at h
  unfold zhangYeungExpr
  norm_num at h
  linarith

/-- Every member of Matúš's second infinite family evaluates to `-s` on `vamos4Vec`, so every
`s ≥ 1` member separates `vamos4Vec` from `AlmostEntropicCone 4`. -/
theorem matusSecondExpr_vamos4Vec (s : ℕ) :
    matusSecondExpr s vamos4Vec {0} {1} {2} {3} = -(s : ℝ) := by
  unfold matusSecondExpr
  rw [ingletonExpr_vamos4Vec,
    vamos4Vec_cmi_zero (X := {2}) (Y := {3}) (Z := {0}) (by decide),
    vamos4Vec_cmi_zero (X := {2}) (Y := {0}) (Z := {3}) (by decide),
    vamos4Vec_cmi_zero (X := {2}) (Y := {3}) (Z := {1}) (by decide),
    vamos4Vec_cmi_zero (X := {2}) (Y := {1}) (Z := {3}) (by decide),
    vamos4Vec_cmi_zero (X := {3}) (Y := {1}) (Z := {2}) (by decide)]
  ring

/-- Strict separation `closure (Γ*_4) ⊊ Γ_4` ([ZhangYeung1998], Section II, Theorem 4, p. 1443):
`vamos4Vec` is a Shannon polymatroid that does not lie in `AlmostEntropicCone 4`. -/
theorem vamos4Vec_not_mem_almostEntropic : vamos4Vec ∉ AlmostEntropicCone 4 := fun hmem => by
  linarith [zhangYeung_ineq_almostEntropic hmem {0} {1} {2} {3}, zhangYeungExpr_vamos4Vec]

/-- Lifting `vamos4Vec` to `n ≥ 4` variables by restricting to the first four coordinates. -/
@[expose] def vamosVec {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) : ℝ :=
  vamos4Vec (Finset.univ.filter fun i : Fin 4 => (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin n) ∈ S)

/-- `vamosVec hn` is a Shannon polymatroid for every `n ≥ 4`. -/
theorem vamosVec_isPolymatroid {n : ℕ} (hn : 4 ≤ n) : IsPolymatroid (vamosVec hn) := by
  let f : Fin n → Finset (Fin 4) := fun i => if h : i.val < 4 then {⟨i.val, h⟩} else ∅
  have heq : vamosVec hn = fun S => vamos4Vec (S.biUnion f) := funext fun S =>
    congrArg vamos4Vec (by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, f]
      exact ⟨fun hj => ⟨⟨j.val, lt_of_lt_of_le j.isLt hn⟩, hj, by simp [j.isLt]⟩,
        fun ⟨i, hi, hji⟩ => by split_ifs at hji with h <;> simp_all [Fin.ext_iff]⟩)
  exact heq ▸ vamos4Vec_isPolymatroid.comp_biUnion f

/-- **Zhang–Yeung separation for all `n ≥ 4`** ([ZhangYeung1998], Section II, Theorem 4,
eq. (26), p. 1443): for every `n ≥ 4`, `AlmostEntropicCone n ≠ {h | IsPolymatroid h}`. -/
theorem almostEntropicCone_ne_polymatroids {n : ℕ} (hn : 4 ≤ n) :
    AlmostEntropicCone n ≠ {h | IsPolymatroid h} := by
  let emb : Fin 4 ↪ Fin n :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hmap (A : Finset (Fin 4)) : vamosVec hn (A.map emb) = vamos4Vec A := by
    refine congrArg vamos4Vec (Finset.ext fun i => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun ⟨a, ha, h⟩ => emb.injective h ▸ ha, fun h => ⟨i, h, rfl⟩⟩
  intro heq
  have hmem : vamosVec hn ∈ AlmostEntropicCone n := by
    rw [heq]
    exact vamosVec_isPolymatroid hn
  have hge := zhangYeung_ineq_almostEntropic hmem
    (({0} : Finset (Fin 4)).map emb) (({1} : Finset (Fin 4)).map emb)
    (({2} : Finset (Fin 4)).map emb) (({3} : Finset (Fin 4)).map emb)
  have hval : zhangYeungExpr (vamosVec hn) (({0} : Finset (Fin 4)).map emb)
      (({1} : Finset (Fin 4)).map emb) (({2} : Finset (Fin 4)).map emb)
      (({3} : Finset (Fin 4)).map emb) = zhangYeungExpr vamos4Vec {0} {1} {2} {3} := by
    unfold zhangYeungExpr ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [← Finset.map_union, hmap]
  linarith [zhangYeungExpr_vamos4Vec]

end Separation

/-! ### Section 6: Separating the Entropy and Polymatroid Cones from Singletons and Pairs -/

section PairProjection

/-- Singleton and unordered-pair coordinates of subsets of `Fin n`. -/
abbrev PairCoord (n : ℕ) := {S : Finset (Fin n) // S.card = 1 ∨ S.card = 2}

/-- Projection of an entropy vector onto singleton and unordered-pair coordinates. -/
@[expose] def pairProj {n : ℕ} (h : Finset (Fin n) → ℝ) : PairCoord n → ℝ :=
  fun S => h S.val

private theorem isPolymatroid_le_sum_singletons {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) (S : Finset (Fin n)) :
    h S ≤ ∑ v ∈ S, h {v} := by
  induction S using Finset.induction_on with
  | empty => simp [hh.empty_eq]
  | @insert a S ha ih =>
    have hsub := hh.submod {a} S
    rw [Finset.singleton_union] at hsub
    rw [Finset.sum_insert ha]
    linarith [hh.nonneg ({a} ∩ S)]

/-- The Shannon polymatroid cone `{h : Finset (Fin n) → ℝ | IsPolymatroid h}` is closed as an
intersection of one hyperplane (`h ∅ = 0`) and finitely many closed half-spaces. -/
theorem isClosed_isPolymatroid (n : ℕ) :
    IsClosed {h : Finset (Fin n) → ℝ | IsPolymatroid h} := by
  have heq : {h : Finset (Fin n) → ℝ | IsPolymatroid h} =
      {h | h ∅ = 0} ∩
      (⋂ (S : Finset (Fin n)) (T : Finset (Fin n)) (_ : S ⊆ T), {h | h S ≤ h T}) ∩
      (⋂ (S : Finset (Fin n)) (T : Finset (Fin n)),
        {h | h (S ∪ T) + h (S ∩ T) ≤ h S + h T}) := by
    ext h
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun hp => ⟨⟨hp.empty_eq, fun _ _ hST => hp.mono hST⟩, fun S T => hp.submod S T⟩,
      fun ⟨⟨he, hm⟩, hs⟩ => ⟨he, fun hST => hm _ _ hST, hs⟩⟩
  rw [heq]
  refine ((isClosed_eq (continuous_apply ∅) continuous_const).inter ?_).inter ?_
  · exact isClosed_iInter fun S => isClosed_iInter fun T => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply S) (continuous_apply T)
  · exact isClosed_iInter fun S => isClosed_iInter fun T =>
      isClosed_le ((continuous_apply (S ∪ T)).add (continuous_apply (S ∩ T)))
        ((continuous_apply S).add (continuous_apply T))

/-- Every point in the closure of `pairProj '' EntropicRegion n` extends to a Shannon
polymatroid on `Fin n`: singleton bounds confine preimages to a compact box in `Γ_n`. -/
theorem closure_pairProj_entropicRegion_subset_polymatroids (n : ℕ) :
    closure (pairProj '' EntropicRegion n) ⊆ pairProj '' {h | IsPolymatroid h} := by
  intro y hy
  let sing (v : Fin n) : PairCoord n := ⟨{v}, Or.inl (Finset.card_singleton v)⟩
  let B : ℝ := ∑ v : Fin n, (|y (sing v)| + 1)
  let K : Set (Finset (Fin n) → ℝ) :=
    Set.pi Set.univ (fun _ : Finset (Fin n) => Set.Icc (0 : ℝ) B) ∩ {h | IsPolymatroid h}
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right (isClosed_isPolymatroid n)
  have hcont : Continuous (pairProj (n := n)) := continuous_pi fun S => continuous_apply S.val
  have hPK_closed : IsClosed (pairProj '' K) := (hK_compact.image hcont).isClosed
  let U : Set (PairCoord n → ℝ) :=
    ⋂ v : Fin n, {z | |z (sing v) - y (sing v)| < 1}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun v =>
      isOpen_lt ((continuous_apply (sing v)).sub continuous_const).abs continuous_const
  have hyU : y ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
    exact fun _ => zero_lt_one
  have hsub : pairProj '' EntropicRegion n ∩ U ⊆ pairProj '' K := by
    rintro z ⟨⟨h, hh, rfl⟩, hzU⟩
    rcases hh with ⟨α, hfin, P, rfl⟩
    let _ := hfin
    have hpoly : IsPolymatroid (entVec P) := entVec_isPolymatroid P
    refine ⟨entVec P, ⟨?_, hpoly⟩, rfl⟩
    intro S _
    refine ⟨hpoly.nonneg S, ?_⟩
    calc entVec P S ≤ ∑ v ∈ S, entVec P {v} := isPolymatroid_le_sum_singletons hpoly S
      _ ≤ ∑ v ∈ S, (|y (sing v)| + 1) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hv : |entVec P {v} - y (sing v)| < 1 := Set.mem_iInter.mp hzU v
          have hlt := (abs_lt.mp hv).2
          have habs := le_abs_self (y (sing v))
          linarith
      _ ≤ B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun v _ _ => by
          linarith [abs_nonneg (y (sing v))]
  have hy_cl : y ∈ closure (pairProj '' EntropicRegion n ∩ U) := by
    rw [mem_closure_iff] at hy ⊢
    intro V hV hyV
    obtain ⟨w, hwVU, hwE⟩ := hy (V ∩ U) (hV.inter hU_open) ⟨hyV, hyU⟩
    exact ⟨w, hwVU.1, hwE, hwVU.2⟩
  exact (closure_minimal hsub hPK_closed hy_cl).imp fun h ⟨hh, heq⟩ => ⟨hh.2, heq⟩

/-- Five-variable Shannon polymatroid lifted from `vamos4Vec` via `IsPolymatroid.comp_biUnion`
along the blocks `{0}, {1}, {2}, {3}, {2, 3}`. -/
@[expose] def vamos5PairVec (S : Finset (Fin 5)) : ℝ :=
  vamos4Vec (S.biUnion fun
    | 0 => {0}
    | 1 => {1}
    | 2 => {2}
    | 3 => {3}
    | 4 => {2, 3})

/-- `vamos5PairVec` is a Shannon polymatroid (`vamos5PairVec ∈ Γ_5`). -/
theorem vamos5PairVec_isPolymatroid : IsPolymatroid vamos5PairVec :=
  vamos4Vec_isPolymatroid.comp_biUnion _

/-- Linear functional on singleton and pair coordinates of five variables obtained from
`-zhangYeungExpr h {0} {1} {2} {3}` by replacing `h {x, 2, 3}` with the Shannon lower bound
`h {x, 4} + h {4} + h {2, 3} - h {2, 4} - h {3, 4}` for `x ∈ {0, 1}`. -/
@[expose] def pairSepExpr (y : PairCoord 5 → ℝ) : ℝ :=
  let s (x : Fin 5) : ℝ := y ⟨{x}, Or.inl (Finset.card_singleton x)⟩
  let p (x z : Fin 5) (h : x ≠ z) : ℝ := y ⟨{x, z}, Or.inr (Finset.card_pair h)⟩
  let L0 := p 0 4 (by decide) + s 4 + p 2 3 (by decide) - p 2 4 (by decide) - p 3 4 (by decide)
  let L1 := p 1 4 (by decide) + s 4 + p 2 3 (by decide) - p 2 4 (by decide) - p 3 4 (by decide)
  s 0 + 2 * s 2 + 2 * s 3 - 3 * p 2 3 (by decide) + p 0 1 (by decide) +
    4 * L0 + L1 - 3 * p 0 2 (by decide) - 3 * p 0 3 (by decide) -
    p 1 2 (by decide) - p 1 3 (by decide)

private theorem pairSepExpr_le_neg_zhangYeung {h : Finset (Fin 5) → ℝ} (hh : IsPolymatroid h) :
    pairSepExpr (pairProj h) ≤ -zhangYeungExpr h {0} {1} {2} {3} := by
  have hL (x : Fin 5) :
      h {x, 4} + h {4} + h {2, 3} - h {2, 4} - h {3, 4} ≤ h {x, 2, 3} := by
    have h1 := hh.submod {x, 2, 3} {4, 2, 3}
    have hsub1 : ({x, 4} : Finset (Fin 5)) ⊆ {x, 2, 3} ∪ {4, 2, 3} := by
      intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    have hsub2 : ({2, 3} : Finset (Fin 5)) ⊆ {x, 2, 3} ∩ {4, 2, 3} := by
      intro z hz; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    have h2 := hh.submod {2, 4} {3, 4}
    have hu2 : ({2, 4} : Finset (Fin 5)) ∪ {3, 4} = {4, 2, 3} := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hsub3 : ({4} : Finset (Fin 5)) ⊆ {2, 4} ∩ {3, 4} := by
      intro z hz; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    rw [hu2] at h2
    linarith [hh.mono hsub1, hh.mono hsub2, hh.mono hsub3]
  have hL0 := hL 0
  have hL1 := hL 1
  rw [zhangYeungExpr_eq_classic]
  unfold pairSepExpr pairProj vecMutualInfo vecCondMutualInfo
  have hu01 : ({0} : Finset (Fin 5)) ∪ {1} = {0, 1} := rfl
  have hu23 : ({2} : Finset (Fin 5)) ∪ {3} = {2, 3} := rfl
  have hu0 : ({0} : Finset (Fin 5)) ∪ {2, 3} = {0, 2, 3} := rfl
  have hu0' : ({2, 3} : Finset (Fin 5)) ∪ {0} = {0, 2, 3} := by decide
  have hu1' : ({2, 3} : Finset (Fin 5)) ∪ {1} = {1, 2, 3} := by decide
  have hu20 : ({2} : Finset (Fin 5)) ∪ {0} = {0, 2} := by decide
  have hu30 : ({3} : Finset (Fin 5)) ∪ {0} = {0, 3} := by decide
  have hu21 : ({2} : Finset (Fin 5)) ∪ {1} = {1, 2} := by decide
  have hu31 : ({3} : Finset (Fin 5)) ∪ {1} = {1, 3} := by decide
  simp only [hu01, hu23, hu0, hu0', hu1', hu20, hu30, hu21, hu31]
  linarith

/-- On `vamos5PairVec`, the observed singleton-and-pair functional evaluates to `1`. -/
theorem pairSepExpr_vamos5PairVec : pairSepExpr (pairProj vamos5PairVec) = 1 := by
  have eval (S : Finset (Fin 5)) (k : ℕ)
      (hk : vamos4Nat (S.biUnion fun
        | 0 => {0} | 1 => {1} | 2 => {2} | 3 => {3} | 4 => {2, 3}) = k) :
      vamos5PairVec S = (k : ℝ) := by
    rw [vamos5PairVec, vamos4Vec_eq_nat, hk]
  unfold pairSepExpr pairProj
  dsimp only
  rw [eval {0} 2 (by decide), eval {2} 2 (by decide), eval {3} 2 (by decide),
    eval {4} 3 (by decide), eval {0, 1} 4 (by decide), eval {0, 2} 3 (by decide),
    eval {0, 3} 3 (by decide), eval {1, 2} 3 (by decide), eval {1, 3} 3 (by decide),
    eval {2, 3} 3 (by decide), eval {0, 4} 4 (by decide), eval {1, 4} 4 (by decide),
    eval {2, 4} 3 (by decide), eval {3, 4} 3 (by decide)]
  norm_num

/-- Every point in `closure (pairProj '' EntropicRegion 5)` satisfies `pairSepExpr y ≤ 0`. -/
theorem pairSepExpr_le_zero_of_mem_closure {y : PairCoord 5 → ℝ}
    (hy : y ∈ closure (pairProj '' EntropicRegion 5)) :
    pairSepExpr y ≤ 0 := by
  have hcont : Continuous pairSepExpr := by
    have ca (c : PairCoord 5) : Continuous (fun y : PairCoord 5 → ℝ => y c) := continuous_apply c
    unfold pairSepExpr
    dsimp only
    exact ((((((((((ca _).add (continuous_const.mul (ca _))).add
      (continuous_const.mul (ca _))).sub (continuous_const.mul (ca _))).add (ca _)).add
      (continuous_const.mul (((((ca _).add (ca _)).add (ca _)).sub (ca _)).sub (ca _)))).add
      (((((ca _).add (ca _)).add (ca _)).sub (ca _)).sub (ca _))).sub
      (continuous_const.mul (ca _))).sub (continuous_const.mul (ca _))).sub (ca _)).sub (ca _)
  have hclosed : IsClosed {y : PairCoord 5 → ℝ | pairSepExpr y ≤ 0} :=
    isClosed_le hcont continuous_const
  have hsub : pairProj '' EntropicRegion 5 ⊆ {y : PairCoord 5 → ℝ | pairSepExpr y ≤ 0} := by
    rintro _ ⟨h, hh, rfl⟩
    have hzy := zhangYeung_ineq_entropic hh {0} {1} {2} {3}
    rcases hh with ⟨α, hfin, P, rfl⟩
    let _ := hfin
    change pairSepExpr (pairProj (entVec P)) ≤ 0
    linarith [pairSepExpr_le_neg_zhangYeung (entVec_isPolymatroid P)]
  exact closure_minimal hsub hclosed hy

/-- `pairProj vamos5PairVec` does not lie in the closure of `pairProj '' EntropicRegion 5`. -/
theorem vamos5PairVec_not_mem_closure_pairProj :
    pairProj vamos5PairVec ∉ closure (pairProj '' EntropicRegion 5) := fun hmem => by
  linarith [pairSepExpr_le_zero_of_mem_closure hmem, pairSepExpr_vamos5PairVec]

/-- **Strict separation from singletons and pairs on five variables (finite-alphabet scope):**
the closure of the singleton-and-pair projection of `EntropicRegion 5` (finite-alphabet random
variables) is strictly contained in the singleton-and-pair projection of the five-variable Shannon
polymatroid cone.

This gives the finite-alphabet version of the complete-graph case of Fritz and Chaves,
*Entropic Inequalities and Marginal Problems* (arXiv:1112.4788v2, §II p. 4 and §8 Question 3, p. 23)
at five variables. Note that Fritz and Chaves allow discrete random variables with convergent
Shannon entropy (both measured in bits); by coarsening each alphabet to growing finite subsets plus
a single tail symbol, each singleton and pair entropy is bounded below by the retained atoms
(tending to the original entropy) and above by the original entropy (by coarsening), so discrete
projected vectors lie in the same closure (this discrete-to-finite step is not formalized here). -/
theorem closure_pairProj_entropicRegion_ssubset_polymatroids_five :
    closure (pairProj '' EntropicRegion 5) ⊂ pairProj '' {h | IsPolymatroid h} :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨closure_pairProj_entropicRegion_subset_polymatroids 5, fun heq =>
      vamos5PairVec_not_mem_closure_pairProj
        (heq.symm ▸ ⟨vamos5PairVec, vamos5PairVec_isPolymatroid, rfl⟩)⟩

end PairProjection

end Cslib.Probability.PMF
