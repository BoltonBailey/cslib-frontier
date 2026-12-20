/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.LanguageHom
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Set.Finite.Basic

import CslibFrontier.Computability.Languages.LanguageHom
import CslibFrontier.Foundations.Data.List.UnaryCode
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Finite test sets for morphism equality (Ehrenfeucht's Conjecture)

Ehrenfeucht's Conjecture — proved independently by Albert and Lawrence [AlbertLawrence1985] and
Guba [Guba1986], and presented in Harju and Karhumäki [HarjuKarhumaki1997, Chapter 7, Section 6.2,
Theorem 6.1] — states that every language `L` over a finite alphabet `α` possesses a finite subset
`F ⊆ L` (a *test set* for `L`) such that any two free-monoid morphisms `g, h : FreeMonoid α →*
FreeMonoid β` agree on all of `L` if and only if they agree on `F`.

We establish this theorem via the algebraic compactness proof:
1. Embed `FreeMonoid Bool` injectively into `Matrix (Fin 2) (Fin 2) ℤ` using the elementary
   `SL₂(ℕ)` generators `!![1, 1; 0, 1]` and `!![1, 0; 1, 1]`, whose row sums strictly distinguish
   empty words, words starting with `false`, and words starting with `true`.
2. Combine this with the prefix-free unary code `List.unaryCode`
   (`List.flatMap_unaryCode_injective`) to separate any two distinct words over an arbitrary target
   alphabet `β` by a monoid homomorphism `FreeMonoid β →* Matrix (Fin 2) (Fin 2) ℤ`.
3. Apply Hilbert's Basis Theorem (`MvPolynomial.isNoetherianRing`) in the Noetherian polynomial
   ring `ℤ[x_{a, i, j}]` (with finitely many variables indexed by `α × Fin 2 × Fin 2`) to reduce
   any system of word equations `E ⊆ FreeMonoid α × FreeMonoid α` to an equivalent finite subsystem
   `F ⊆ E` (`exists_finite_equivalent_subsystem`).
4. Reduce morphism equality on `L ⊆ FreeMonoid α` to a system of equations on the doubled alphabet
   `α ⊕ α` (`exists_finite_testSet`), and bridge to CSLib's `Language` and `Language.Hom` API
   (`exists_finite_testSet_language`).

The proof is inherently non-constructive (via Hilbert's Basis Theorem) and makes no claim of an
effective test-set construction for general languages. Finiteness of the domain alphabet `α` is
sharp (`not_exists_finite_testSet_of_infinite`), while the target alphabet `β` is completely
arbitrary (and `F` is chosen independently of `β`).

## Main results

* `Cslib.Language.exists_finite_equivalent_subsystem`: every system of word equations over a finite
  alphabet has an equivalent finite subsystem across all target alphabets.
* `Cslib.Language.exists_finite_testSet`: **Ehrenfeucht's Conjecture** — every language over a
  finite alphabet has a finite test set for equality of `FreeMonoid` morphisms.
* `Cslib.Language.exists_finite_testSet_language`: the finite test-set theorem for CSLib's
  `Language` and `Language.Hom`.
* `Cslib.Language.not_exists_finite_testSet_of_infinite`: over any infinite alphabet, the
  single-letter language has no finite test set (even into a unary target alphabet).

## References

* [M. H. Albert and J. Lawrence, *A Proof of Ehrenfeucht's Conjecture*][AlbertLawrence1985]
* [V. S. Guba, *Equivalence of Infinite Systems of Equations in Free Groups and Semigroups to
  Finite Subsystems*][Guba1986]
* [T. Harju and J. Karhumäki, *Morphisms*, Handbook of Formal Languages, Vol. 1, Chapter 7,
  Section 6.2, Theorem 6.1][HarjuKarhumaki1997]
-/

public section

namespace Cslib.Language

universe u v

/-! ### Injective embedding of `FreeMonoid Bool` into `M₂(ℤ)` -/

private def sl2Gen (b : Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => if b then 0 else 1
    | 1, 0 => if b then 1 else 0
    | 1, 1 => 1

private def sl2GenInv (b : Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => if b then 0 else -1
    | 1, 0 => if b then -1 else 0
    | 1, 1 => 1

private theorem sl2Gen_mul_left_cancel (b : Bool) {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h : sl2Gen b * A = sl2Gen b * B) : A = B := by
  have hinv : sl2GenInv b * sl2Gen b = 1 := by
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [sl2GenInv, sl2Gen, Matrix.mul_apply, Fin.sum_univ_two]
  simpa only [← Matrix.mul_assoc, hinv, Matrix.one_mul] using congrArg (sl2GenInv b * ·) h

private def sl2Hom : FreeMonoid Bool →* Matrix (Fin 2) (Fin 2) ℤ :=
  FreeMonoid.lift sl2Gen

private theorem sl2Hom_ofList_cons (b : Bool) (w : List Bool) :
    sl2Hom (FreeMonoid.ofList (b :: w)) = sl2Gen b * sl2Hom (FreeMonoid.ofList w) := by
  change sl2Hom (FreeMonoid.of b * FreeMonoid.ofList w) = _
  simp [sl2Hom]

private theorem sl2Hom_rows (w : List Bool) :
    0 < sl2Hom (FreeMonoid.ofList w) 0 0 + sl2Hom (FreeMonoid.ofList w) 0 1 ∧
    0 < sl2Hom (FreeMonoid.ofList w) 1 0 + sl2Hom (FreeMonoid.ofList w) 1 1 ∧
    match w with
    | [] => sl2Hom (FreeMonoid.ofList w) 0 0 + sl2Hom (FreeMonoid.ofList w) 0 1 =
        sl2Hom (FreeMonoid.ofList w) 1 0 + sl2Hom (FreeMonoid.ofList w) 1 1
    | false :: _ => sl2Hom (FreeMonoid.ofList w) 1 0 + sl2Hom (FreeMonoid.ofList w) 1 1 <
        sl2Hom (FreeMonoid.ofList w) 0 0 + sl2Hom (FreeMonoid.ofList w) 0 1
    | true :: _ => sl2Hom (FreeMonoid.ofList w) 0 0 + sl2Hom (FreeMonoid.ofList w) 0 1 <
        sl2Hom (FreeMonoid.ofList w) 1 0 + sl2Hom (FreeMonoid.ofList w) 1 1 := by
  induction w with
  | nil =>
    change 0 < (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ∧
      0 < (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 + (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 =
        (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 + (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1
    simp
  | cons b w ih =>
    rw [sl2Hom_ofList_cons]
    cases b <;> simp [sl2Gen, Matrix.mul_apply, Fin.sum_univ_two] <;> omega

private theorem sl2Hom_ofList_injective :
    ∀ u v : List Bool, sl2Hom (FreeMonoid.ofList u) = sl2Hom (FreeMonoid.ofList v) → u = v
  | [], [], _ => rfl
  | b :: u, b' :: v, h => by
    have hu := (sl2Hom_rows (b :: u)).2.2
    have hv := (sl2Hom_rows (b' :: v)).2.2
    obtain rfl : b = b' := by cases b <;> cases b' <;> simp_all <;> omega
    rw [sl2Hom_ofList_cons, sl2Hom_ofList_cons] at h
    exact congrArg (b :: ·) (sl2Hom_ofList_injective u v (sl2Gen_mul_left_cancel b h))
  | [], b :: v, h => by
    have hu := (sl2Hom_rows []).2.2
    have hv := (sl2Hom_rows (b :: v)).2.2
    rw [h] at hu
    cases b <;> omega
  | b :: u, [], h => (sl2Hom_ofList_injective [] (b :: u) h.symm).symm

private theorem sl2Hom_injective : Function.Injective sl2Hom :=
  fun u v h => FreeMonoid.ext_iff.mpr (sl2Hom_ofList_injective u.toList v.toList h)

/-! ### Separating distinct words over any alphabet via `M₂(ℤ)` -/

private def unaryHom : FreeMonoid ℕ →* FreeMonoid Bool :=
  (_root_.Language.Hom.lift List.unaryCode).equivFreeMonoidHom

private theorem unaryHom_injective : Function.Injective unaryHom := fun _ _ h =>
  FreeMonoid.ext_iff.mpr (List.flatMap_unaryCode_injective (congrArg FreeMonoid.toList h))

private theorem exists_hom_matrix_ne_of_ne {β : Type v} {u v : FreeMonoid β} (huv : u ≠ v) :
    ∃ ψ : FreeMonoid β →* Matrix (Fin 2) (Fin 2) ℤ, ψ u ≠ ψ v := by
  classical
  let s : Finset β := u.toList.toFinset ∪ v.toList.toFinset
  let e : β → ℕ := fun b => if hb : b ∈ s then (Fintype.equivFin s ⟨b, hb⟩ : ℕ) else 0
  have he : Set.InjOn e (s : Set β) := fun a ha b hb hab => by
    have ha' : a ∈ s := ha
    have hb' : b ∈ s := hb
    simp only [e, ha', hb', ↓reduceDIte, Fin.val_inj] at hab
    exact congrArg Subtype.val ((Fintype.equivFin s).injective hab)
  refine ⟨sl2Hom.comp (unaryHom.comp (FreeMonoid.map e)), fun h => huv ?_⟩
  have hlist : u.toList.map e = v.toList.map e := by
    simpa only [FreeMonoid.toList_map] using
      congrArg FreeMonoid.toList (unaryHom_injective (sl2Hom_injective h))
  refine FreeMonoid.ext_iff.mpr
    (List.ext_getElem (by simpa using congrArg List.length hlist) fun i h₁ h₂ => he ?_ ?_ ?_)
  · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem h₁)))
  · exact Finset.mem_coe.mpr
      (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem h₂)))
  · simpa [List.getElem?_eq_getElem, h₁, h₂] using congrArg (·[i]?) hlist

/-! ### Hilbert Basis compactness for matrix equations -/

private noncomputable def genericMat (α : Type u) :
    FreeMonoid α →* Matrix (Fin 2) (Fin 2) (MvPolynomial (α × Fin 2 × Fin 2) ℤ) :=
  FreeMonoid.lift fun a => Matrix.of fun i j => MvPolynomial.X (a, i, j)

private noncomputable def evalMat {α : Type u}
    (ρ : FreeMonoid α →* Matrix (Fin 2) (Fin 2) ℤ) :
    MvPolynomial (α × Fin 2 × Fin 2) ℤ →+* ℤ :=
  MvPolynomial.eval fun v => ρ (FreeMonoid.of v.1) v.2.1 v.2.2

private theorem evalMat_genericMat {α : Type u}
    (ρ : FreeMonoid α →* Matrix (Fin 2) (Fin 2) ℤ) (w : FreeMonoid α) (i j : Fin 2) :
    evalMat ρ (genericMat α w i j) = ρ w i j := by
  have h : (evalMat ρ).mapMatrix.toMonoidHom.comp (genericMat α) = ρ :=
    FreeMonoid.hom_eq fun _ => Matrix.ext fun _ _ => by simp [genericMat, evalMat]
  simpa [RingHom.mapMatrix_apply] using congrFun (congrFun (DFunLike.congr_fun h w) i) j

private noncomputable def eqPolys {α : Type u} (A : Set (FreeMonoid α × FreeMonoid α)) :
    Set (MvPolynomial (α × Fin 2 × Fin 2) ℤ) :=
  {f | ∃ p ∈ A, ∃ i j : Fin 2, f = genericMat α p.1 i j - genericMat α p.2 i j}

private theorem exists_finite_equivalent_matrix_equations {α : Type u} [Finite α]
    (E : Set (FreeMonoid α × FreeMonoid α)) :
    ∃ F ⊆ E, F.Finite ∧
      ∀ ρ : FreeMonoid α →* Matrix (Fin 2) (Fin 2) ℤ,
        (∀ p ∈ E, ρ p.1 = ρ p.2) ↔ (∀ p ∈ F, ρ p.1 = ρ p.2) := by
  obtain ⟨s, hs_sub, hs_span⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (eqPolys E)).mp
      (IsNoetherian.noetherian (Ideal.span (eqPolys E)))
  let F := Set.range fun f : s => (hs_sub f.property).choose
  have hFE : F ⊆ E := Set.range_subset_iff.mpr fun f => (hs_sub f.property).choose_spec.1
  have hspan : Ideal.span (eqPolys E) ≤ Ideal.span (eqPolys F) := by
    change Submodule.span _ (eqPolys E) ≤ Submodule.span _ (eqPolys F)
    rw [hs_span]
    exact Submodule.span_mono fun f hf => ⟨_, ⟨⟨f, hf⟩, rfl⟩, (hs_sub hf).choose_spec.2⟩
  refine ⟨F, hFE, Set.finite_range _, fun ρ => ⟨fun h p hp => h p (hFE hp), fun hF p hp => ?_⟩⟩
  have hkerE : Ideal.span (eqPolys E) ≤ RingHom.ker (evalMat ρ) :=
    hspan.trans (Ideal.span_le.mpr fun _ ⟨q, hq, i, j, h⟩ => by
      simp [h, evalMat_genericMat, hF q hq])
  ext i j
  simpa [evalMat_genericMat, sub_eq_zero] using hkerE (Ideal.subset_span ⟨p, hp, i, j, rfl⟩)

/-! ### Main results: compactness of word equations and Ehrenfeucht's Conjecture -/

/-- **Compactness of systems of word equations** ([AlbertLawrence1985]; [Guba1986];
[HarjuKarhumaki1997, Section 6.2]): for every finite alphabet `α` and every system of word
equations `E ⊆ FreeMonoid α × FreeMonoid α`, there exists a finite subsystem `F ⊆ E` having the
same solutions `σ : FreeMonoid α →* FreeMonoid β` over every target alphabet `β`. -/
theorem exists_finite_equivalent_subsystem {α : Type u} [Finite α]
    (E : Set (FreeMonoid α × FreeMonoid α)) :
    ∃ F ⊆ E, F.Finite ∧
      ∀ {β : Type v} (σ : FreeMonoid α →* FreeMonoid β),
        (∀ p ∈ E, σ p.1 = σ p.2) ↔ (∀ p ∈ F, σ p.1 = σ p.2) := by
  obtain ⟨F, hFE, hFfin, hmat⟩ := exists_finite_equivalent_matrix_equations E
  refine ⟨F, hFE, hFfin, fun σ =>
    ⟨fun h p hp => h p (hFE hp), fun hF p hp => by_contra fun hne => ?_⟩⟩
  obtain ⟨ψ, hψ⟩ := exists_hom_matrix_ne_of_ne hne
  exact hψ ((hmat (ψ.comp σ)).mpr (fun q hq => by simp [hF q hq]) p hp)

/-- **Ehrenfeucht's Conjecture (Finite Test-Set Theorem)** ([HarjuKarhumaki1997, Chapter 7,
Section 6.2, Theorem 6.1]; [AlbertLawrence1985]; [Guba1986]): every language `L ⊆ FreeMonoid α`
over a finite alphabet `α` has a finite subset `F ⊆ L` (a *test set*) such that for every target
alphabet `β` and any two morphisms `g, h : FreeMonoid α →* FreeMonoid β`, `g` and `h` agree on
`L` if and only if they agree on `F`. -/
theorem exists_finite_testSet {α : Type u} [Finite α] (L : Set (FreeMonoid α)) :
    ∃ F ⊆ L, F.Finite ∧
      ∀ {β : Type v} (g h : FreeMonoid α →* FreeMonoid β),
        (∀ w ∈ L, g w = h w) ↔ (∀ w ∈ F, g w = h w) := by
  let embed (w : FreeMonoid α) : FreeMonoid (α ⊕ α) × FreeMonoid (α ⊕ α) :=
    (FreeMonoid.map Sum.inl w, FreeMonoid.map Sum.inr w)
  have hembed_inj : Function.Injective embed := fun u v h => FreeMonoid.ext_iff.mpr
    ((List.map_injective_iff.mpr Sum.inl_injective) (by
      simpa [embed, FreeMonoid.toList_map] using congrArg (FreeMonoid.toList ∘ Prod.fst) h))
  obtain ⟨FE, hFE_sub, hFE_fin, hFE_eq⟩ := exists_finite_equivalent_subsystem (embed '' L)
  let F := embed ⁻¹' FE
  have hFL : F ⊆ L := hembed_inj.preimage_image L ▸ Set.preimage_mono hFE_sub
  have hF_img : embed '' F = FE :=
    Set.image_preimage_eq_iff.mpr (hFE_sub.trans (Set.image_subset_range _ _))
  refine ⟨F, hFL, hFE_fin.preimage hembed_inj.injOn, fun g h => ?_⟩
  let σ : FreeMonoid (α ⊕ α) →* FreeMonoid _ :=
    FreeMonoid.lift (Sum.elim (fun a => g (FreeMonoid.of a)) (fun a => h (FreeMonoid.of a)))
  have hσ_inl (w) : σ (FreeMonoid.map Sum.inl w) = g w :=
    DFunLike.congr_fun (FreeMonoid.hom_eq (f := σ.comp (FreeMonoid.map Sum.inl)) fun a => by
      simp [σ]) w
  have hσ_inr (w) : σ (FreeMonoid.map Sum.inr w) = h w :=
    DFunLike.congr_fun (FreeMonoid.hom_eq (f := σ.comp (FreeMonoid.map Sum.inr)) fun a => by
      simp [σ]) w
  simpa only [← hF_img, Set.forall_mem_image, embed, hσ_inl, hσ_inr] using hFE_eq σ

/-- **Finite Test-Set Theorem for CSLib `Language` and `Language.Hom`** ([HarjuKarhumaki1997,
Chapter 7, Section 6.2, Theorem 6.1]): every language `L : Language α` over a finite alphabet `α`
has a finite subset `F ≤ L` on which agreement of any two language homomorphisms
`g, h : Language.Hom α β` is equivalent to agreement on `L`. -/
theorem exists_finite_testSet_language {α : Type u} [Finite α] (L : _root_.Language α) :
    ∃ F : _root_.Language α, F ≤ L ∧ Set.Finite (F : Set (List α)) ∧
      ∀ {β : Type v} (g h : _root_.Language.Hom α β),
        (∀ w ∈ L, g w = h w) ↔ (∀ w ∈ F, g w = h w) := by
  let S : Set (List α) := L
  obtain ⟨F, hFL, hFfin, hFeq⟩ := exists_finite_testSet (FreeMonoid.ofList '' S)
  refine ⟨FreeMonoid.toList '' F, ?_, hFfin.image _, fun g h => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, hvu⟩ := hFL hu
    simpa [← hvu] using hv
  · have hiff := hFeq g.equivFreeMonoidHom h.equivFreeMonoidHom
    simp only [Set.forall_mem_image, Language.Hom.equivFreeMonoidHom_apply,
      FreeMonoid.ext_iff] at hiff
    change (∀ w ∈ S, g w = h w) ↔ (∀ w ∈ FreeMonoid.toList '' F, g w = h w)
    simpa only [Set.forall_mem_image] using hiff

/-- Finiteness of the domain alphabet in `exists_finite_testSet` is necessary: over any infinite
alphabet `α` and any nonempty target alphabet `β`, the single-letter language
`Set.range FreeMonoid.of` has no finite test set. -/
theorem not_exists_finite_testSet_of_infinite {α : Type u} [Infinite α] {β : Type v}
    [Nonempty β] :
    ¬ ∃ F ⊆ Set.range (FreeMonoid.of : α → FreeMonoid α), F.Finite ∧
      ∀ (g h : FreeMonoid α →* FreeMonoid β),
        (∀ w ∈ Set.range (FreeMonoid.of : α → FreeMonoid α), g w = h w) ↔
          (∀ w ∈ F, g w = h w) := by
  classical
  rintro ⟨F, hFsub, hFfin, hFeq⟩
  obtain ⟨b₀⟩ := ‹Nonempty β›
  obtain ⟨a₀, ha₀⟩ :=
    (Set.infinite_univ.sdiff (hFfin.preimage FreeMonoid.of_injective.injOn)).nonempty
  let g : FreeMonoid α →* FreeMonoid β := FreeMonoid.lift fun _ => 1
  let h : FreeMonoid α →* FreeMonoid β :=
    FreeMonoid.lift fun a => if a = a₀ then FreeMonoid.of b₀ else 1
  have hagree : ∀ w ∈ F, g w = h w := fun w hw => by
    obtain ⟨a, rfl⟩ := hFsub hw
    have ha : a ≠ a₀ := fun heq => ha₀.2 (heq ▸ hw)
    simp [g, h, ha]
  simpa [g, h] using congrArg (fun w => w.toList.length)
    ((hFeq g h).mpr hagree (FreeMonoid.of a₀) ⟨a₀, rfl⟩)

/-! ### Boundary checks -/

private example :
    ∃ F ⊆ (Set.univ : Set (FreeMonoid Bool)), F.Finite ∧
      ∀ (g h : FreeMonoid Bool →* FreeMonoid Bool),
        (∀ w ∈ (Set.univ : Set (FreeMonoid Bool)), g w = h w) ↔ (∀ w ∈ F, g w = h w) := by
  obtain ⟨F, hFL, hFfin, hFeq⟩ := exists_finite_testSet (Set.univ : Set (FreeMonoid Bool))
  exact ⟨F, hFL, hFfin, fun g h => hFeq g h⟩

private example :
    ¬ ∀ (g h : FreeMonoid Bool →* FreeMonoid Bool),
        (∀ w ∈ (Set.univ : Set (FreeMonoid Bool)), g w = h w) ↔
          (∀ w ∈ ({1} : Set (FreeMonoid Bool)), g w = h w) := fun h => by
  simpa using congrArg (fun w => w.toList.length)
    ((h (FreeMonoid.lift fun _ => 1) (FreeMonoid.lift fun _ => FreeMonoid.of true)).mpr
      (by simp) (FreeMonoid.of false) trivial)

end Cslib.Language
