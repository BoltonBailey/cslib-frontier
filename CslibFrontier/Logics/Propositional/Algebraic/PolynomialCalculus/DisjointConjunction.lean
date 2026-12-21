/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.ENat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Disjoint-Conjunction Degree Preservation for `PC` and `PCR`

Over any field `K`, given polynomial systems on disjoint variable sets `V₁` and `V₂` (or a finite
indexed family `F j` over `j : Fin k` on disjoint sets `V j`), the union `⋃ j, F j` has a
degree-`≤ d` Polynomial Calculus (`PC` or twin-variable `PCR`) refutation if and only if *some*
individual component `F j` has a degree-`≤ d` refutation:
`deg_{PC, K}(⋃ j, F j) = min_j deg_{PC, K}(F j)` (in `ℕ∞`)
[AlekhnovichBenSassonRazborovWigderson2002], [DeRezendeEtAl2021].

The proof uses the bilinear dual-functional pairing on `MvPolynomial (V₁ ⊕ V₂) K`: two
non-refutable components admit linear functionals annihilating their degree-`≤ d` derivable
subspaces (`Cslib.Logic.PL.PC.derivable`) and evaluating to `1` at `1`, and their bilinear pairing
annihilates every degree-`≤ d` derivable polynomial in the disjoint union while sending `1` to
`1 ≠ 0`.

## Main definitions

* `Cslib.Logic.PL.PC.minRefutationDegree`: exact minimal `PC` refutation degree in `ℕ∞`.
* `Cslib.Logic.PL.PC.disjointUnionSigma`: disjoint union of `k` polynomial systems over `Σ j, V j`.
* `Cslib.Logic.PL.PC.pcrLiftLeft`, `Cslib.Logic.PL.PC.pcrLiftRight`: twin-variable embeddings for
  `PCR`.

## Main results

* `Cslib.Logic.PL.PC.one_mem_derivable_iff`: exact equivalence between `1 ∈ PC.derivable F d` and
  `RefutableInDegree F d` over any nontrivial commutative ring.
* `Cslib.Logic.PL.PC.refutableInDegree_disjoint_iff`,
  `Cslib.Logic.PL.PC.minRefutationDegree_disjoint`: binary disjoint-conjunction degree preservation
  for `PC`.
* `Cslib.Logic.PL.PC.refutableInDegree_disjointUnionSigma_iff`,
  `Cslib.Logic.PL.PC.minRefutationDegree_disjointUnionSigma`: `k`-fold
  `deg(⋃ F j) = ⨅ j, deg(F j)` for `PC`.
* `Cslib.Logic.PL.PC.refutableInDegree_pcr_disjoint_iff`,
  `Cslib.Logic.PL.PC.minRefutationDegree_pcr_disjoint`: disjoint-conjunction degree preservation
  for `PCR` over `Literal (V₁ ⊕ V₂)`.

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space Complexity in Propositional
  Calculus*][AlekhnovichBenSassonRazborovWigderson2002]
* [S. F. de Rezende, M. Göös, J. Nordström, T. Pitassi, R. Robere, D. Sokolov,
  *Automating Algebraic Proof Systems Is NP-Hard*, STOC 2021][DeRezendeEtAl2021]
-/

public section

namespace Cslib.Logic.PL.PC

open MvPolynomial Finset

/-! ### Minimal refutation degree and renaming -/

/-- The minimum `PC` refutation degree of `F`, taking value `⊤` when `F` is unrefutable. -/
@[expose] noncomputable def minRefutationDegree {V R : Type*} [CommSemiring R]
    (F : List (MvPolynomial V R)) : ℕ∞ :=
  ⨅ d : ℕ, ⨅ (_ : RefutableInDegree F d), (d : ℕ∞)

/-- `minRefutationDegree F ≤ d` if and only if `F` is `PC`-refutable in degree at most `d`. -/
theorem minRefutationDegree_le_iff {V R : Type*} [CommSemiring R]
    {F : List (MvPolynomial V R)} {d : ℕ} :
    minRefutationDegree F ≤ d ↔ RefutableInDegree F d :=
  ⟨fun h => by_contra fun hnot => Nat.not_succ_le_self d <| ENat.natCast_le_natCast.mp <|
    (le_iInf₂ fun _ he => Nat.cast_le.mpr <| lt_of_not_ge fun hle =>
      hnot (he.mono (List.Subset.refl _) hle)).trans h,
   fun hd => iInf₂_le d hd⟩

/-- Over any nontrivial commutative ring, `1 ∈ derivable F d` iff `F` is `PC`-refutable in degree
at most `d`. -/
theorem one_mem_derivable_iff {V R : Type*} [CommRing R] [Nontrivial R]
    {F : List (MvPolynomial V R)} {d : ℕ} :
    (1 : MvPolynomial V R) ∈ derivable F d ↔ RefutableInDegree F d :=
  mem_derivable.trans ⟨fun h => h.resolve_left one_ne_zero, Or.inr⟩

/-- Lifting an `IsProof` along a variable renaming preserves proof validity. -/
theorem IsProof.map_rename {V W R : Type*} [CommSemiring R] (f : V → W)
    {F ls : List (MvPolynomial V R)} (h : IsProof F ls) :
    IsProof (F.map (MvPolynomial.rename f)) (ls.map (MvPolynomial.rename f)) := by
  induction h with
  | nil => exact .nil
  | mem _ hp ih => exact ih.mem (List.mem_map_of_mem hp)
  | linear a b _ hp hq ih =>
    simpa [map_add, map_mul, rename_C] using
      ih.linear a b (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
  | mulVar v _ hp ih =>
    simpa [map_mul, rename_X] using ih.mulVar (f v) (List.mem_map_of_mem hp)

private theorem totalDegree_rename_eq {V W R : Type*} [CommSemiring R] {f : V → W}
    (hf : Function.Injective f) (p : MvPolynomial V R) :
    (MvPolynomial.rename f p).totalDegree = p.totalDegree :=
  le_antisymm (totalDegree_rename_le f p) (Finset.sup_le fun m hm =>
    (Finsupp.sum_mapDomain_index (f := f) (s := m) (h := fun _ e => e)
      (fun _ => rfl) (fun _ _ _ => rfl)) ▸ MvPolynomial.le_totalDegree
      (mem_support_iff.mpr ((coeff_rename_mapDomain f hf p m).symm ▸ mem_support_iff.mp hm)))

/-- Renaming variables preserves `PC`-refutability within a given degree bound. -/
theorem RefutableInDegree.map_rename {V W R : Type*} [CommSemiring R] (f : V → W)
    {F : List (MvPolynomial V R)} {d : ℕ} (h : RefutableInDegree F d) :
    RefutableInDegree (F.map (MvPolynomial.rename f)) d :=
  let ⟨_, hls, h1, hd⟩ := h
  ⟨_, hls.map_rename f, by simpa using List.mem_map_of_mem (f := MvPolynomial.rename f) h1,
    degree_le_iff.mpr fun _ hq => let ⟨p, hp, h⟩ := List.mem_map.mp hq
      h ▸ (totalDegree_rename_le f p).trans (degree_le_iff.mp hd p hp)⟩

/-! ### Bilinear pairing & disjoint-conjunction degree preservation for `PC` -/

section DisjointPC

variable {V₁ V₂ K : Type*} [Field K]

private noncomputable def splitLeft (m : (V₁ ⊕ V₂) →₀ ℕ) : V₁ →₀ ℕ :=
  m.comapDomain Sum.inl Sum.inl_injective.injOn

private noncomputable def splitRight (m : (V₁ ⊕ V₂) →₀ ℕ) : V₂ →₀ ℕ :=
  m.comapDomain Sum.inr Sum.inr_injective.injOn

private noncomputable def sliceLeft (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) :
    MvPolynomial (V₁ ⊕ V₂) K →ₗ[K] MvPolynomial V₁ K :=
  (basisMonomials (V₁ ⊕ V₂) K).constr K fun m =>
    monomial (splitLeft m) (ℓ₂ (monomial (splitRight m) 1))

private theorem sliceLeft_monomial (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K)
    (m : (V₁ ⊕ V₂) →₀ ℕ) (c : K) :
    sliceLeft ℓ₂ (monomial m c) =
      monomial (splitLeft m) (c * ℓ₂ (monomial (splitRight m) 1)) := by
  rw [show monomial m c = c • basisMonomials (V₁ ⊕ V₂) K m by simp [smul_monomial],
    map_smul, sliceLeft, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

private theorem sliceLeft_rename_inl (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) (f : MvPolynomial V₁ K) :
    sliceLeft ℓ₂ (MvPolynomial.rename Sum.inl f) = ℓ₂ 1 • f := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    have hR : splitRight (m.mapDomain (Sum.inl : V₁ → V₁ ⊕ V₂)) = 0 :=
      Finsupp.ext fun w => Finsupp.mapDomain_of_notMem_range m (Sum.inr w) (by simp)
    rw [rename_monomial, sliceLeft_monomial, splitLeft,
      Finsupp.comapDomain_mapDomain Sum.inl Sum.inl_injective, hR,
      show monomial (0 : V₂ →₀ ℕ) (1 : K) = 1 from rfl, smul_monomial, smul_eq_mul, mul_comm]
  | add p q ihp ihq => simp [map_add, ihp, ihq, smul_add]

private theorem apply_sliceLeft_rename_swap (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K)
    (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) (P : MvPolynomial (V₁ ⊕ V₂) K) :
    ℓ₂ (sliceLeft ℓ₁ (MvPolynomial.rename Sum.swap P)) = ℓ₁ (sliceLeft ℓ₂ P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    have hL : splitLeft (m.mapDomain Sum.swap) = splitRight m := Finsupp.ext fun w =>
      Finsupp.mapDomain_apply_of_injective Sum.swap_injective m (Sum.inr w)
    have hR : splitRight (m.mapDomain Sum.swap) = splitLeft m := Finsupp.ext fun v =>
      Finsupp.mapDomain_apply_of_injective Sum.swap_injective m (Sum.inl v)
    rw [rename_monomial, sliceLeft_monomial, sliceLeft_monomial, hL, hR,
      ← mul_one (c * ℓ₁ _), ← smul_eq_mul (c * ℓ₁ _), ← smul_monomial,
      ← mul_one (c * ℓ₂ _), ← smul_eq_mul (c * ℓ₂ _), ← smul_monomial]
    simp [mul_right_comm]
  | add p q ihp ihq => simp [map_add, ihp, ihq]

private theorem sliceLeft_mul_X_inl (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) (v : V₁)
    (P : MvPolynomial (V₁ ⊕ V₂) K) :
    sliceLeft ℓ₂ (X (Sum.inl v) * P) = X v * sliceLeft ℓ₂ P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [X, monomial_mul_monomial, one_mul, sliceLeft_monomial, sliceLeft_monomial,
      show splitLeft (Finsupp.single (Sum.inl v : V₁ ⊕ V₂) 1 + m) =
        Finsupp.single v 1 + splitLeft m from
          Finsupp.ext fun _ => by simp [splitLeft, Finsupp.single_apply],
      show splitRight (Finsupp.single (Sum.inl v : V₁ ⊕ V₂) 1 + m) = splitRight m from
        Finsupp.ext fun _ => by simp [splitRight],
      X, monomial_mul_monomial, one_mul]
  | add p q ihp ihq => simp [mul_add, map_add, ihp, ihq]

private theorem totalDegree_sliceLeft_le (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K)
    (P : MvPolynomial (V₁ ⊕ V₂) K) :
    (sliceLeft ℓ₂ P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm =>
    (sliceLeft_monomial ℓ₂ m _ ▸ totalDegree_monomial_le _ _).trans <|
      le_trans ?_ (le_totalDegree hm)
  change ∑ v ∈ (splitLeft m).support, m (Sum.inl v) ≤ ∑ x ∈ m.support, m x
  rw [← Finset.sum_image (f := m) (g := Sum.inl) fun _ _ _ _ h => Sum.inl_injective h]
  exact Finset.sum_le_sum_of_subset fun _ hx =>
    let ⟨_, hv, h⟩ := Finset.mem_image.mp hx
    h ▸ Finsupp.mem_support_iff.mpr ((Finsupp.mem_support_iff (f := splitLeft m)).mp hv)

private def bilinKernel (F₁ : List (MvPolynomial V₁ K)) (F₂ : List (MvPolynomial V₂ K))
    (d : ℕ) : Submodule K (MvPolynomial (V₁ ⊕ V₂) K) where
  carrier := {P | ∀ (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K) (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K),
    (∀ p ∈ derivable F₁ d, ℓ₁ p = 0) → (∀ q ∈ derivable F₂ d, ℓ₂ q = 0) →
    ℓ₁ (sliceLeft ℓ₂ P) = 0}
  zero_mem' _ _ _ _ := by simp
  add_mem' hP hQ ℓ₁ ℓ₂ h₁ h₂ := by simp [hP ℓ₁ ℓ₂ h₁ h₂, hQ ℓ₁ ℓ₂ h₁ h₂]
  smul_mem' c _ hP ℓ₁ ℓ₂ h₁ h₂ := by simp [hP ℓ₁ ℓ₂ h₁ h₂]

private theorem bilinKernel_swap {F₁ : List (MvPolynomial V₁ K)} {F₂ : List (MvPolynomial V₂ K)}
    {d : ℕ} {P : MvPolynomial (V₁ ⊕ V₂) K} :
    MvPolynomial.rename Sum.swap P ∈ bilinKernel F₂ F₁ d ↔ P ∈ bilinKernel F₁ F₂ d :=
  ⟨fun h ℓ₁ ℓ₂ h₁ h₂ => (apply_sliceLeft_rename_swap ℓ₁ ℓ₂ P).symm.trans (h ℓ₂ ℓ₁ h₂ h₁),
   fun h ℓ₂ ℓ₁ h₂ h₁ => (apply_sliceLeft_rename_swap ℓ₁ ℓ₂ P).trans (h ℓ₁ ℓ₂ h₁ h₂)⟩

private theorem bilinKernel_rename_inl {F₁ : List (MvPolynomial V₁ K)}
    {F₂ : List (MvPolynomial V₂ K)} {d : ℕ} {p : MvPolynomial V₁ K}
    (hp : p ∈ F₁) (hpd : (MvPolynomial.rename (Sum.inl : V₁ → V₁ ⊕ V₂) p).totalDegree ≤ d) :
    MvPolynomial.rename Sum.inl p ∈ bilinKernel F₁ F₂ d := fun _ _ h₁ _ => by
  rw [sliceLeft_rename_inl, map_smul,
    h₁ p (mem_derivable_of_mem hp (totalDegree_rename_eq Sum.inl_injective p ▸ hpd)), smul_zero]

private theorem bilinKernel_mul_X_inl {F₁ : List (MvPolynomial V₁ K)}
    {F₂ : List (MvPolynomial V₂ K)} {d : ℕ} {v : V₁} {P : MvPolynomial (V₁ ⊕ V₂) K}
    (hP : P ∈ bilinKernel F₁ F₂ d) (hxd : (X (Sum.inl v) * P).totalDegree ≤ d) :
    X (Sum.inl v) * P ∈ bilinKernel F₁ F₂ d := fun ℓ₁ ℓ₂ h₁ h₂ => by
  have hsL : sliceLeft ℓ₂ P ∈ derivable F₁ d := by_contra fun hnm => by
    obtain ⟨ℓ₁', hne, hker⟩ := (derivable F₁ d).exists_le_ker_of_notMem hnm
    exact hne (hP ℓ₁' ℓ₂ (fun s hs => hker hs) h₂)
  rw [sliceLeft_mul_X_inl]
  exact h₁ _ (X_mul_mem_derivable hsL
    (sliceLeft_mul_X_inl ℓ₂ v P ▸ (totalDegree_sliceLeft_le ℓ₂ _).trans hxd))

/-- **Disjoint-conjunction degree preservation for `PC` (binary):** over any field `K`,
the union of two polynomial systems on disjoint variable sets `V₁` and `V₂` admits a
`PC` refutation of degree at most `d` if and only if at least one of the two systems does. -/
theorem refutableInDegree_disjoint_iff {F₁ : List (MvPolynomial V₁ K)}
    {F₂ : List (MvPolynomial V₂ K)} {d : ℕ} :
    RefutableInDegree
        (F₁.map (MvPolynomial.rename Sum.inl) ++ F₂.map (MvPolynomial.rename Sum.inr)) d ↔
      RefutableInDegree F₁ d ∨ RefutableInDegree F₂ d := by
  refine ⟨fun ⟨ls, hls, h1, hdeg⟩ => by_contra fun hnot => ?_, fun h => h.elim
    (fun h₁ => (h₁.map_rename Sum.inl).mono (List.subset_append_left _ _) le_rfl)
    (fun h₂ => (h₂.map_rename Sum.inr).mono (List.subset_append_right _ _) le_rfl)⟩
  obtain ⟨ℓ₁, hℓ₁_ne, hℓ₁⟩ := (derivable F₁ d).exists_le_ker_of_notMem
    fun hm => hnot (.inl (one_mem_derivable_iff.mp hm))
  obtain ⟨ℓ₂, hℓ₂_ne, hℓ₂⟩ := (derivable F₂ d).exists_le_ker_of_notMem
    fun hm => hnot (.inr (one_mem_derivable_iff.mp hm))
  have h0 := (hls.mem_of_degree_le hdeg (bilinKernel F₁ F₂ d)
      (fun _ hf hfd => (List.mem_append.mp hf).elim
        (fun hf₁ => let ⟨_, hp, h⟩ := List.mem_map.mp hf₁
          h ▸ bilinKernel_rename_inl hp (h ▸ hfd))
        fun hf₂ => let ⟨q, hq, h⟩ := List.mem_map.mp hf₂
          h ▸ (bilinKernel_swap.mp <| by
            rw [MvPolynomial.rename_rename]
            exact bilinKernel_rename_inl hq
              ((totalDegree_rename_le Sum.inl q).trans
                (totalDegree_rename_eq Sum.inr_injective q ▸ h ▸ hfd))))
      (fun x _ hP hxd => match x with
        | .inl _ => bilinKernel_mul_X_inl hP hxd
        | .inr _ => bilinKernel_swap.mp <| by
          rw [map_mul, rename_X]
          exact bilinKernel_mul_X_inl (bilinKernel_swap.mpr hP)
            (by simpa [map_mul, rename_X] using (totalDegree_rename_le Sum.swap _).trans hxd))
      1 h1) ℓ₁ ℓ₂ (fun _ hs => hℓ₁ hs) (fun _ hs => hℓ₂ hs)
  rw [show (1 : MvPolynomial (V₁ ⊕ V₂) K) = MvPolynomial.rename Sum.inl 1 from (map_one _).symm,
    sliceLeft_rename_inl, map_smul, smul_eq_mul] at h0
  exact mul_ne_zero hℓ₂_ne hℓ₁_ne h0

/-- Exact minimum degree equation for a binary disjoint conjunction in `PC`. -/
theorem minRefutationDegree_disjoint {F₁ : List (MvPolynomial V₁ K)}
    {F₂ : List (MvPolynomial V₂ K)} :
    minRefutationDegree
        (F₁.map (MvPolynomial.rename Sum.inl) ++ F₂.map (MvPolynomial.rename Sum.inr)) =
      min (minRefutationDegree F₁) (minRefutationDegree F₂) := by
  simp only [minRefutationDegree, refutableInDegree_disjoint_iff, iInf_or, iInf_inf_eq]

/-- Disjoint union of a finite `k`-tuple of polynomial systems embedded into `Σ j : Fin k, V j`. -/
@[expose] noncomputable def disjointUnionSigma {k : ℕ} {V : Fin k → Type*} {R : Type*}
    [CommSemiring R] (F : ∀ j : Fin k, List (MvPolynomial (V j) R)) :
    List (MvPolynomial (Σ j : Fin k, V j) R) :=
  (List.finRange k).flatMap fun j => (F j).map (MvPolynomial.rename (Sigma.mk j))

private def sigmaSuccEquiv {k : ℕ} (V : Fin (k + 1) → Type*) :
    V 0 ⊕ (Σ j : Fin k, V j.succ) ≃ Σ j : Fin (k + 1), V j where
  toFun := Sum.elim (Sigma.mk 0) (fun p => ⟨p.1.succ, p.2⟩)
  invFun := fun ⟨i, v⟩ =>
    Fin.cases (motive := fun j => V j → V 0 ⊕ (Σ j : Fin k, V j.succ))
      Sum.inl (fun j v => Sum.inr ⟨j, v⟩) i v
  left_inv := by rintro (v | ⟨j, v⟩) <;> rfl
  right_inv := by rintro ⟨i, v⟩; cases i using Fin.cases with | zero => rfl | succ j => rfl

private theorem rename_equiv_refutable_iff {V W R : Type*} [CommSemiring R] (e : V ≃ W)
    {F : List (MvPolynomial V R)} {d : ℕ} :
    RefutableInDegree (F.map (MvPolynomial.rename e)) d ↔ RefutableInDegree F d :=
  ⟨fun h => (show (F.map (MvPolynomial.rename e)).map (MvPolynomial.rename e.symm) = F by
      simp [List.map_map, Function.comp_def, MvPolynomial.rename_rename,
        show (fun x : V => x) = id from rfl, MvPolynomial.rename_id]) ▸ h.map_rename e.symm,
   fun h => h.map_rename e⟩

/-- **Disjoint-conjunction degree preservation for `PC` (`k`-fold):** for any `k : ℕ` and
polynomial systems `F j` on disjoint variable types `V j`, `⋃ j, F j` is `PC`-refutable in degree
`≤ d` iff some `F j` is `PC`-refutable in degree `≤ d`. -/
theorem refutableInDegree_disjointUnionSigma_iff {k : ℕ} {V : Fin k → Type*}
    {F : ∀ j : Fin k, List (MvPolynomial (V j) K)} {d : ℕ} :
    RefutableInDegree (disjointUnionSigma F) d ↔ ∃ j : Fin k, RefutableInDegree (F j) d := by
  induction k with
  | zero =>
    exact ⟨fun ⟨_, hls, h1, _⟩ => by simpa [disjointUnionSigma] using hls.exists_eval_ne_zero h1 0,
      fun ⟨j, _⟩ => Fin.elim0 j⟩
  | succ k ih =>
    rw [show disjointUnionSigma F = ((F 0).map (MvPolynomial.rename Sum.inl) ++
        (disjointUnionSigma fun j : Fin k => F j.succ).map (MvPolynomial.rename Sum.inr)).map
        (MvPolynomial.rename (sigmaSuccEquiv V)) by
      simp only [disjointUnionSigma, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
        List.map_append, List.map_flatMap, List.map_map]
      refine congrArg₂ (· ++ ·)
        (List.map_congr_left fun p _ =>
          (MvPolynomial.rename_rename Sum.inl (sigmaSuccEquiv V) p).symm)
        (List.flatMap_congr fun j _ => List.map_congr_left fun p _ => by
          simp only [Function.comp_apply, MvPolynomial.rename_rename]
          rfl),
      rename_equiv_refutable_iff, refutableInDegree_disjoint_iff, ih, Fin.exists_fin_succ]

/-- Exact `k`-fold minimum `PC` refutation degree identity over `ENat`:
`minRefutationDegree (⋃ j, F j) = ⨅ j, minRefutationDegree (F j)`. -/
theorem minRefutationDegree_disjointUnionSigma {k : ℕ} {V : Fin k → Type*}
    (F : ∀ j : Fin k, List (MvPolynomial (V j) K)) :
    minRefutationDegree (disjointUnionSigma F) = ⨅ j : Fin k, minRefutationDegree (F j) := by
  simp only [minRefutationDegree, refutableInDegree_disjointUnionSigma_iff, iInf_exists]
  exact iInf_comm

private def literalSumEquiv (V₁ V₂ : Type*) : Literal (V₁ ⊕ V₂) ≃ Literal V₁ ⊕ Literal V₂ where
  toFun | (Sum.inl v, b) => Sum.inl (v, b) | (Sum.inr w, b) => Sum.inr (w, b)
  invFun | Sum.inl (v, b) => (Sum.inl v, b) | Sum.inr (w, b) => (Sum.inr w, b)
  left_inv | (Sum.inl _, _) => rfl | (Sum.inr _, _) => rfl
  right_inv | Sum.inl (_, _) => rfl | Sum.inr (_, _) => rfl

/-- Embed `MvPolynomial (Literal V₁) R` into `MvPolynomial (Literal (V₁ ⊕ V₂)) R`. -/
@[expose] noncomputable def pcrLiftLeft {V₁ V₂ R : Type*} [CommSemiring R] :
    MvPolynomial (Literal V₁) R →ₐ[R] MvPolynomial (Literal (V₁ ⊕ V₂)) R :=
  MvPolynomial.rename fun l => (Sum.inl l.1, l.2)

/-- Embed `MvPolynomial (Literal V₂) R` into `MvPolynomial (Literal (V₁ ⊕ V₂)) R`. -/
@[expose] noncomputable def pcrLiftRight {V₁ V₂ R : Type*} [CommSemiring R] :
    MvPolynomial (Literal V₂) R →ₐ[R] MvPolynomial (Literal (V₁ ⊕ V₂)) R :=
  MvPolynomial.rename fun l => (Sum.inr l.1, l.2)

/-- **Disjoint-conjunction degree preservation for `PCR`:** twin-variable polynomial systems
over `Literal V₁` and `Literal V₂` preserve exact refutation degree under disjoint conjunction
in `MvPolynomial (Literal (V₁ ⊕ V₂)) K`. -/
theorem refutableInDegree_pcr_disjoint_iff {F₁ : List (MvPolynomial (Literal V₁) K)}
    {F₂ : List (MvPolynomial (Literal V₂) K)} {d : ℕ} :
    RefutableInDegree (F₁.map pcrLiftLeft ++ F₂.map pcrLiftRight) d ↔
      RefutableInDegree F₁ d ∨ RefutableInDegree F₂ d := by
  rw [← rename_equiv_refutable_iff (literalSumEquiv V₁ V₂)]
  convert refutableInDegree_disjoint_iff (F₁ := F₁) (F₂ := F₂)
  simp only [List.map_append, List.map_map, pcrLiftLeft, pcrLiftRight]
  congr 1 <;> exact List.map_congr_left fun p _ => MvPolynomial.rename_rename _ _ p

/-- Exact `PCR` minimum refutation degree of a binary disjoint conjunction. -/
theorem minRefutationDegree_pcr_disjoint {F₁ : List (MvPolynomial (Literal V₁) K)}
    {F₂ : List (MvPolynomial (Literal V₂) K)} :
    minRefutationDegree (F₁.map pcrLiftLeft ++ F₂.map pcrLiftRight) =
      min (minRefutationDegree F₁) (minRefutationDegree F₂) := by
  simp only [minRefutationDegree, refutableInDegree_pcr_disjoint_iff, iInf_or, iInf_inf_eq]

end DisjointPC

end Cslib.Logic.PL.PC
