/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.ABP
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# The Nisan ranks of the non-commutative permanent and determinant

The non-commutative permanent `Cslib.Circuits.Arithmetic.noncommPermanent K n` and determinant
`Cslib.Circuits.Arithmetic.cayleyDeterminant K n` are the sums over the permutations `σ` of
`Fin n` of the products `x_{0,σ 0} x_{1,σ 1} ⋯ x_{n-1,σ(n-1)}` in row order, the second weighted
by `sign σ` ([Nisan1991NonCommutative], Definition 3, p. 5), in the free algebra on `Fin (n * n)`,
the variable `n * i + j` standing for the entry in row `i` and column `j`. Each monomial is the
word of a permutation (`permWord`), and a word determines the permutation.

Two polynomials are *weakly equivalent* when every word with a nonzero coefficient in one has a
rearrangement with a nonzero coefficient in the other, and vice versa
(`Cslib.Circuits.Arithmetic.WeaklyEquivalent`, [Nisan1991NonCommutative], Definition 3, p. 5). The
permanent and the determinant are weakly equivalent to each other.

The Nisan matrix `M_{k,n-k}` of the permanent and of the determinant has rank at most `n.choose k`:
two rows with the same set of columns are proportional, since permuting the first `k` positions of
a permutation rescales its monomial by the character (`1` or the sign). It has rank at least
`n.choose k`, and so does the Nisan matrix of every polynomial weakly equivalent to them
([Nisan1991NonCommutative], Lemma 3, p. 6): the rows split into blocks by the rows and columns of
the variables of a word, a word of a polynomial weakly equivalent to the permanent splits into two
halves with complementary blocks, and each block can carry at most `k! (n - k)!` of the `n!`
permutations. So the rank is exactly `n.choose k` for the permanent and the determinant
([Nisan1991NonCommutative], Lemma 2, p. 5).

## Main definitions

* `Cslib.Circuits.Arithmetic.WeaklyEquivalent`: weak equivalence of non-commutative polynomials.

## Main results

* `Cslib.Circuits.Arithmetic.coeff_noncommPermanent_permWord`,
  `Cslib.Circuits.Arithmetic.coeff_cayleyDeterminant_permWord`: the coefficient of the word of
  `σ` is `1`, respectively `sign σ`; the other words have coefficient `0`.
* `Cslib.Circuits.Arithmetic.isHomogeneous_noncommPermanent`,
  `Cslib.Circuits.Arithmetic.isHomogeneous_cayleyDeterminant`: both are homogeneous of degree `n`.
* `Cslib.Circuits.Arithmetic.weaklyEquivalent_cayleyDeterminant_noncommPermanent`: the determinant
  and the permanent are weakly equivalent.
* `Cslib.Circuits.Arithmetic.choose_le_rank_nisanMatrix_of_weaklyEquivalent`: Lemma 3 of
  [Nisan1991NonCommutative]: `n.choose k ≤ rank M_k(f)` for `f` weakly equivalent to the
  permanent.
* `Cslib.Circuits.Arithmetic.rank_nisanMatrix_noncommPermanent`,
  `Cslib.Circuits.Arithmetic.rank_nisanMatrix_cayleyDeterminant`: Lemma 2 of
  [Nisan1991NonCommutative]: `rank M_k = n.choose k` for the permanent and the determinant.

## References

* [N. Nisan, *Lower bounds for non-commutative computation*][Nisan1991NonCommutative], §4.1.
-/

public section

namespace Cslib.Circuits.Arithmetic

open FreeAlgebra Equiv

section WeaklyEquivalent

variable {K : Type*} [CommSemiring K] {X : Type*}

/-- **Weak equivalence** ([Nisan1991NonCommutative], Definition 3, p. 5): every word with a nonzero
coefficient in `f` has a rearrangement (a word with the same letters in another order) with a
nonzero coefficient in `g`, and vice versa. -/
@[expose] def WeaklyEquivalent (f g : FreeAlgebra K X) : Prop :=
  (∀ w, coeff w f ≠ 0 → ∃ w', w.toList.Perm w'.toList ∧ coeff w' g ≠ 0) ∧
    ∀ w, coeff w g ≠ 0 → ∃ w', w.toList.Perm w'.toList ∧ coeff w' f ≠ 0

theorem WeaklyEquivalent.refl (f : FreeAlgebra K X) : WeaklyEquivalent f f :=
  ⟨fun w hw => ⟨w, List.Perm.refl _, hw⟩, fun w hw => ⟨w, List.Perm.refl _, hw⟩⟩

theorem WeaklyEquivalent.symm {f g : FreeAlgebra K X} (h : WeaklyEquivalent f g) :
    WeaklyEquivalent g f :=
  ⟨h.2, h.1⟩

theorem WeaklyEquivalent.trans {f g h : FreeAlgebra K X} (h₁ : WeaklyEquivalent f g)
    (h₂ : WeaklyEquivalent g h) : WeaklyEquivalent f h :=
  ⟨fun w hw => (h₁.1 w hw).elim fun _ ⟨hp, hc⟩ =>
    (h₂.1 _ hc).elim fun w'' ⟨hp', hc'⟩ => ⟨w'', hp.trans hp', hc'⟩,
   fun w hw => (h₂.2 w hw).elim fun _ ⟨hp, hc⟩ =>
    (h₁.2 _ hc).elim fun w'' ⟨hp', hc'⟩ => ⟨w'', hp.trans hp', hc'⟩⟩

end WeaklyEquivalent

section Pair

/-! ### The development on the entries `Fin n × Fin n`

The proofs of the two ranks work with the free algebra on the pairs `(i, j)` of a row and a
column, and the results are transported to `Fin (n * n)` below. Everything in this section is
private. -/

variable {K : Type*} {n : ℕ}

/-- The word of a permutation `σ` on the entries `Fin n × Fin n`: `(0, σ 0) (1, σ 1) ⋯`. -/
private def pairWord (σ : Perm (Fin n)) : Fin n → Fin n × Fin n := fun i => (i, σ i)

@[simp] private theorem pairWord_apply (σ : Perm (Fin n)) (i : Fin n) :
    pairWord σ i = (i, σ i) := rfl

private theorem pairWord_injective : Function.Injective (pairWord (n := n)) := fun _ _ h =>
  Equiv.ext fun i => congrArg Prod.snd (congrFun h i)

section Defs

variable [CommRing K]

/-- The monomial `x_{0,σ 0} x_{1,σ 1} ⋯ x_{n-1,σ(n-1)}` of a permutation, factors in row order. -/
private noncomputable def rowMonomial (K : Type*) [CommRing K] (σ : Perm (Fin n)) :
    FreeAlgebra K (Fin n × Fin n) :=
  (List.ofFn fun i => ι K (pairWord σ i)).prod

/-- A sum of the row monomials over all permutations, weighted by a character of the symmetric
group. The permanent is the trivial character and the determinant the sign. -/
private noncomputable def charPoly (K : Type*) [CommRing K] (χ : Perm (Fin n) →* Kˣ) :
    FreeAlgebra K (Fin n × Fin n) :=
  ∑ σ, (χ σ : K) • rowMonomial K σ


/-- The sign as a character of the symmetric group with values in the units of `K`. -/
private noncomputable def signChar (K : Type*) [CommRing K] (n : ℕ) : Perm (Fin n) →* Kˣ :=
  (Units.map (Int.castRingHom K).toMonoidHom).comp Perm.sign

private theorem rowMonomial_eq_lift (σ : Perm (Fin n)) :
    rowMonomial K σ = FreeMonoid.lift (ι K) (FreeMonoid.ofFn (pairWord σ)) := by
  simp [rowMonomial, FreeMonoid.ofFn, List.map_ofFn, Function.comp_def]

private theorem coeff_charPoly (χ : Perm (Fin n) →* Kˣ) (w : FreeMonoid (Fin n × Fin n)) :
    coeff w (charPoly K χ) =
      ∑ σ, (χ σ : K) * Finsupp.single (FreeMonoid.ofFn (pairWord σ)) (1 : K) w := by
  simp [charPoly, rowMonomial_eq_lift, coeff_lift_ι]

private theorem ofFn_pairWord_injective :
    Function.Injective fun σ : Perm (Fin n) => FreeMonoid.ofFn (pairWord σ) := fun _ _ h =>
  pairWord_injective (List.ofFn_injective (congrArg FreeMonoid.toList h))

private theorem coeff_charPoly_pairWord (χ : Perm (Fin n) →* Kˣ) (σ : Perm (Fin n)) :
    coeff (FreeMonoid.ofFn (pairWord σ)) (charPoly K χ) = χ σ := by
  classical
  simp [coeff_charPoly, Finsupp.single_apply, ofFn_pairWord_injective.eq_iff]

private theorem coeff_charPoly_of_forall_ne (χ : Perm (Fin n) →* Kˣ)
    {w : FreeMonoid (Fin n × Fin n)} (hw : ∀ σ, FreeMonoid.ofFn (pairWord σ) ≠ w) :
    coeff w (charPoly K χ) = 0 := by
  simp [coeff_charPoly, hw]


private theorem isHomogeneous_charPoly (χ : Perm (Fin n) →* Kˣ) :
    (charPoly K χ).IsHomogeneous n :=
  IsHomogeneous.sum _ _ fun σ _ => IsHomogeneous.smul _ <| by
    simpa [rowMonomial_eq_lift] using
      isHomogeneous_lift_ι (R := K) (FreeMonoid.ofFn (pairWord σ))


end Defs

section Rank

variable [Field K]

/-- A word of the form `a b` is the word of `σ` when `a` and `b` agree with it. -/
private theorem append_eq_pairWord_iff {k m : ℕ} (a : Fin k → Fin (k + m) × Fin (k + m))
    (b : Fin m → Fin (k + m) × Fin (k + m)) (σ : Perm (Fin (k + m))) :
    Fin.append a b = pairWord σ ↔
      (∀ i, a i = (Fin.castAdd m i, σ (Fin.castAdd m i))) ∧
        ∀ j, b j = (Fin.natAdd k j, σ (Fin.natAdd k j)) :=
  ⟨fun h => ⟨fun i => by simpa using congrFun h (Fin.castAdd m i),
    fun j => by simpa using congrFun h (Fin.natAdd k j)⟩,
   fun ⟨ha, hb⟩ => funext fun x => Fin.addCases (fun i => by simp [ha]) (fun j => by simp [hb]) x⟩

open scoped Classical in
private theorem nisanMatrix_charPoly_apply {k m : ℕ} (χ : Perm (Fin (k + m)) →* Kˣ)
    (a : Fin k → Fin (k + m) × Fin (k + m)) (b : Fin m → Fin (k + m) × Fin (k + m)) :
    nisanMatrix k m (charPoly K χ) a b =
      ∑ σ : Perm (Fin (k + m)), if Fin.append a b = pairWord σ then (χ σ : K) else 0 := by
  rw [nisanMatrix_apply, coeff_charPoly, FreeMonoid.ofFn_mul_ofFn]
  simp [Finsupp.single_apply, FreeMonoid.ofFn_inj]

/-- The permutation of `Fin (k + m)` that permutes the first `k` positions by `θ`. -/
private def extPerm {k : ℕ} (m : ℕ) (θ : Perm (Fin k)) : Perm (Fin (k + m)) :=
  finSumFinEquiv.permCongr (Perm.sumCongr θ (1 : Perm (Fin m)))

open scoped Classical in
/-- Two rows whose columns differ by a permutation `θ` of the `k` positions are proportional, with
factor the character at the corresponding permutation of the positions. -/
private theorem nisanMatrix_charPoly_row_perm {k m : ℕ} (χ : Perm (Fin (k + m)) →* Kˣ)
    {α : Fin k → Fin (k + m)} (θ : Perm (Fin k)) {a a' : Fin k → Fin (k + m) × Fin (k + m)}
    (ha : ∀ i, a i = (Fin.castAdd m i, α i)) (ha' : ∀ i, a' i = (Fin.castAdd m i, α (θ i)))
    (b : Fin m → Fin (k + m) × Fin (k + m)) :
    nisanMatrix k m (charPoly K χ) a' b =
      (χ (extPerm m θ) : K) * nisanMatrix k m (charPoly K χ) a b := by
  rw [nisanMatrix_charPoly_apply, nisanMatrix_charPoly_apply, Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.mulRight (extPerm m θ))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have key : Fin.append a' b = pairWord (τ * extPerm m θ) ↔ Fin.append a b = pairWord τ := by
    have hca (i : Fin k) : extPerm m θ (Fin.castAdd m i) = Fin.castAdd m (θ i) := by simp [extPerm]
    have hna (j : Fin m) : extPerm m θ (Fin.natAdd k j) = Fin.natAdd k j := by simp [extPerm]
    simp only [append_eq_pairWord_iff, Perm.mul_apply, hca, hna, ha, ha', Prod.mk.injEq, true_and]
    exact and_congr_left' (θ.surjective.forall (p := fun i => α i = τ (Fin.castAdd m i))).symm
  simp [key, mul_comm]

/-- **Upper bound on the Nisan ranks of the permutation polynomials.** The Nisan matrix `M_{k,m}` of
`∑_σ χ σ · x_{0,σ 0} ⋯ x_{n-1,σ(n-1)}`, `n = k + m`, for a character `χ` of the symmetric group,
has rank at most `n.choose k`: its rows are proportional when the first `k` letters use the same
columns. -/
private theorem rank_nisanMatrix_charPoly_le {k m : ℕ} (χ : Perm (Fin (k + m)) →* Kˣ) :
    (nisanMatrix k m (charPoly K χ)).rank ≤ (k + m).choose k := by
  classical
  set M := nisanMatrix k m (charPoly K χ)
  let ρ (a : Fin k → Fin (k + m) × Fin (k + m)) := Finset.univ.image fun i => (a i).2
  let P (a : Fin k → Fin (k + m) × Fin (k + m)) :=
    (∀ i, (a i).1 = Fin.castAdd m i) ∧ Function.Injective fun i => (a i).2
  let rep (A : Finset.powersetCard k (Finset.univ : Finset (Fin (k + m)))) :=
    if h : ∃ a, P a ∧ ρ a = A.val then M.row h.choose else 0
  have hsub : Set.range M.row ⊆ (Submodule.span K (Set.range rep) : Set _) := by
    rintro _ ⟨a, rfl⟩
    by_cases hP : P a
    · have h : ∃ a', P a' ∧ ρ a' = ρ a := ⟨a, hP, rfl⟩
      have hcard : ρ a ∈ Finset.powersetCard k Finset.univ :=
        Finset.mem_powersetCard.2
          ⟨Finset.subset_univ _, by simp [ρ, Finset.card_image_of_injective _ hP.2]⟩
      obtain ⟨hP0, hρ⟩ := h.choose_spec
      obtain ⟨θ, hθ⟩ :=
        Perm.exists_comp_eq_of_range_subset (f := fun i => (h.choose i).2) hP.2 <| by
        simpa only [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image] using
          Finset.coe_subset.2 hρ.symm.subset
      refine (funext fun b => by
        simpa [M, rep, h, -nisanMatrix_apply] using nisanMatrix_charPoly_row_perm χ θ
          (α := fun i => (h.choose i).2) (fun i => Prod.ext (hP0.1 i) rfl)
          (fun i => Prod.ext (hP.1 i) (congrFun hθ i).symm) b :
        M.row a = (χ (extPerm m θ) : K) • rep ⟨ρ a, hcard⟩) ▸
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · refine (funext fun b => ?_ : M.row a = 0) ▸ Submodule.zero_mem _
      dsimp only [M, Matrix.row_apply]
      rw [nisanMatrix_charPoly_apply]
      exact Finset.sum_eq_zero fun σ _ => ite_eq_right fun h => hP <|
        let h1 := ((append_eq_pairWord_iff a b σ).1 h).1
        ⟨fun i => by simp [h1], fun i j hij =>
          Fin.castAdd_injective _ _ (σ.injective (by simpa [h1] using hij))⟩
  rw [← Matrix.finrank_span_range_row]
  exact (Submodule.finrank_mono (Submodule.span_le.2 hsub)).trans <|
    (finrank_range_le_card rep).trans_eq (by simp)


end Rank

section Lemma3

variable {K : Type*} {k m : ℕ}

/-- The rows used by the variables of a tuple. -/
private def rowSet {ι : Type*} [Fintype ι] {N : ℕ} (u : ι → Fin N × Fin N) : Finset (Fin N) :=
  Finset.univ.image fun i => (u i).1

/-- The columns used by the variables of a tuple. -/
private def colSet {ι : Type*} [Fintype ι] {N : ℕ} (u : ι → Fin N × Fin N) : Finset (Fin N) :=
  Finset.univ.image fun i => (u i).2

/-- A tuple of variables that is a rearrangement of the word of `σ` has distinct rows, and the
column of each variable is the image of its row under `σ`. -/
private theorem bijective_fst_of_perm {N : ℕ} {g : Fin N → Fin N × Fin N} {σ : Perm (Fin N)}
    (h : (List.ofFn g).Perm (List.ofFn (pairWord σ))) :
    Function.Bijective (fun x => (g x).1) ∧ ∀ x, (g x).2 = σ (g x).1 := by
  have hnd : ((List.ofFn (pairWord σ)).map Prod.fst).Nodup := by
    simpa [List.map_ofFn, Function.comp_def] using List.nodup_ofFn.2 fun (_ _ : Fin N) h => h
  refine ⟨Finite.injective_iff_bijective.1 <| List.nodup_ofFn.1 <| by
      simpa [List.map_ofFn, Function.comp_def] using (h.map Prod.fst).nodup_iff.2 hnd, fun x => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 (h.subset (List.mem_ofFn.2 ⟨x, rfl⟩))
  simp [← hi]

private theorem image_natAdd_eq_compl {h : Fin (k + m) → Fin (k + m)} (hb : Function.Bijective h) :
    Finset.univ.image (fun j : Fin m => h (Fin.natAdd k j)) =
      (Finset.univ.image fun i : Fin k => h (Fin.castAdd m i))ᶜ := by
  ext x
  obtain ⟨y, rfl⟩ := hb.2 x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl, hb.1.eq_iff]
  refine y.addCases (fun i => ?_) (fun j => ?_) <;> simp [Fin.ext_iff] <;> omega

/-- A tuple of `k + m` variables that is a rearrangement of the word of a permutation splits into
two halves whose rows, and whose columns, are complementary. -/
private theorem split_of_perm {g : Fin (k + m) → Fin (k + m) × Fin (k + m)}
    {σ : Perm (Fin (k + m))} (h : (List.ofFn g).Perm (List.ofFn (pairWord σ))) :
    rowSet (fun j : Fin m => g (Fin.natAdd k j)) = (rowSet fun i : Fin k => g (Fin.castAdd m i))ᶜ ∧
    colSet (fun j : Fin m => g (Fin.natAdd k j)) = (colSet fun i : Fin k => g (Fin.castAdd m i))ᶜ ∧
    (rowSet fun i : Fin k => g (Fin.castAdd m i)).card = k ∧
    colSet (fun i : Fin k => g (Fin.castAdd m i)) =
      (rowSet fun i : Fin k => g (Fin.castAdd m i)).image σ := by
  obtain ⟨hb, hs⟩ := bijective_fst_of_perm h
  exact ⟨image_natAdd_eq_compl hb,
    image_natAdd_eq_compl (h := fun x => (g x).2)
      (by simpa [Function.comp_def, hs] using σ.bijective.comp hb),
    by simpa [rowSet, Function.comp_def] using Finset.card_image_of_injective Finset.univ
        (hb.1.comp (Fin.castAdd_injective k m)),
    by simp [rowSet, colSet, Finset.image_image, Function.comp_def, hs]⟩

/-- The entry of a Nisan matrix of a polynomial supported on rearrangements of permutation words
vanishes unless the two halves have complementary rows and columns. -/
private theorem compl_of_entry [CommSemiring K] {f : FreeAlgebra K (Fin (k + m) × Fin (k + m))}
    (h1 : ∀ w, coeff w f ≠ 0 → ∃ σ, w.toList.Perm (List.ofFn (pairWord σ)))
    {u : Fin k → Fin (k + m) × Fin (k + m)} {v : Fin m → Fin (k + m) × Fin (k + m)}
    (h : coeff (FreeMonoid.ofFn u * FreeMonoid.ofFn v) f ≠ 0) :
    rowSet v = (rowSet u)ᶜ ∧ colSet v = (colSet u)ᶜ := by
  obtain ⟨σ, hσ⟩ := h1 _ (FreeMonoid.ofFn_mul_ofFn u v ▸ h)
  have := split_of_perm (g := Fin.append u v) (σ := σ) hσ
  simpa only [Fin.append_left, Fin.append_right] using And.intro this.1 this.2.1

open scoped Classical in
/-- **The rank bound from the support**: if every word of `f` is a rearrangement of the word of a
permutation and every permutation has a rearrangement of its word in the support of `f`, then the
Nisan matrix `M_{k,m}` of `f` has rank at least `(k + m).choose k`. -/
private theorem choose_le_rank_of_support [Field K] {f : FreeAlgebra K (Fin (k + m) × Fin (k + m))}
    (h1 : ∀ w, coeff w f ≠ 0 → ∃ σ, w.toList.Perm (List.ofFn (pairWord σ)))
    (h2 : ∀ σ : Perm (Fin (k + m)),
      ∃ w, w.toList.Perm (List.ofFn (pairWord σ)) ∧ coeff w f ≠ 0) :
    (k + m).choose k ≤ (nisanMatrix k m f).rank := by
  have h2' : ∀ σ : Perm (Fin (k + m)), ∃ g : Fin (k + m) → Fin (k + m) × Fin (k + m),
      (List.ofFn g).Perm (List.ofFn (pairWord σ)) ∧ coeff (FreeMonoid.ofFn g) f ≠ 0 := fun σ => by
    obtain ⟨w, hw, hc⟩ := h2 σ
    obtain ⟨g, rfl⟩ := FreeMonoid.exists_ofFn_eq (k := k + m) w (hw.length_eq.trans (by simp))
    exact ⟨g, hw, hc⟩
  choose g hg hgc using h2'
  let κ : Perm (Fin (k + m)) → Finset (Fin (k + m)) × Finset (Fin (k + m)) := fun σ =>
    (rowSet (g σ ∘ Fin.castAdd m), colSet (g σ ∘ Fin.castAdd m))
  let T := Finset.univ.image κ
  choose s hs using fun b : T =>
    show ∃ σ, κ σ = b.val by
      simpa only [T, Finset.mem_image, Finset.mem_univ, true_and] using b.property
  set M := nisanMatrix k m f
  let r : T → Fin k → Fin (k + m) × Fin (k + m) := fun b => g (s b) ∘ Fin.castAdd m
  let c : T → Fin m → Fin (k + m) × Fin (k + m) := fun b => g (s b) ∘ Fin.natAdd k
  have hdiag (b : T) : M (r b) (c b) ≠ 0 := by
    simpa [M, r, c, Function.comp_def, FreeMonoid.ofFn_mul_ofFn, Fin.append_castAdd_natAdd] using
      hgc (s b)
  have hrank : T.card ≤ M.rank := by
    simpa using Matrix.card_le_rank_of_submatrix_eq_diagonal M r c hdiag
      (Matrix.IsDiag.diagonal_diag (A := M.submatrix r c) fun b b' h => by_contra fun hne => h <| by
        have e1 := compl_of_entry h1 (by simpa [M] using hne)
        have e2 := compl_of_entry h1 (by simpa [M] using hdiag b')
        exact Subtype.ext <| (hs b).symm.trans <|
          (Prod.ext (compl_injective (e1.1.symm.trans e2.1))
            (compl_injective (e1.2.symm.trans e2.2))).trans (hs b')).symm
  have hcount :
      (Finset.univ : Finset (Perm (Fin (k + m)))).card ≤ k.factorial * m.factorial * T.card :=
    Finset.card_le_mul_card_image Finset.univ (k.factorial * m.factorial) fun b hb => by
      obtain ⟨σ₁, -, rfl⟩ := Finset.mem_image.1 hb
      refine (Finset.card_le_card (t := Finset.univ.filter fun σ : Perm (Fin (k + m)) =>
          (κ σ₁).1.image σ = (κ σ₁).2) fun σ hσ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact hσ ▸ (split_of_perm (hg σ)).2.2.2.symm).trans ?_
      rw [Perm.card_filter_image_eq, Fintype.card_fin,
        show (κ σ₁).1.card = k from (split_of_perm (hg σ₁)).2.2.1, Nat.add_sub_cancel_left]
      split_ifs <;> simp
  refine (Nat.le_of_mul_le_mul_right (c := k.factorial * m.factorial) ?_
    (by positivity)).trans hrank
  rw [show (k + m).choose k * (k.factorial * m.factorial) = (k + m).factorial by
    simpa [Nat.add_sub_cancel_left, mul_assoc] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m), mul_comm]
  simpa [Fintype.card_perm] using hcount

end Lemma3

end Pair

/-! ### The permanent and determinant on `Fin (n * n)` -/

section Public

variable {K : Type*} {n : ℕ}

section Transport

variable [CommRing K]

/-- Rename the variables `n * i + j` of the free algebra on `Fin (n * n)` to the entries
`(i, j)`. -/
private noncomputable abbrev toPair (K : Type*) [CommRing K] (n : ℕ) :
    FreeAlgebra K (Fin (n * n)) →ₐ[K] FreeAlgebra K (Fin n × Fin n) :=
  FreeAlgebra.lift K fun x => ι K (finProdFinEquiv.symm x)

private theorem coeff_toPair (w : FreeMonoid (Fin (n * n))) (a : FreeAlgebra K (Fin (n * n))) :
    coeff (FreeMonoid.map finProdFinEquiv.symm w) (toPair K n a) = coeff w a :=
  coeff_lift_ι_equiv finProdFinEquiv.symm w a

private theorem map_permWord (σ : Perm (Fin n)) :
    FreeMonoid.map finProdFinEquiv.symm (FreeMonoid.ofFn (permWord σ)) =
      FreeMonoid.ofFn (pairWord σ) :=
  (FreeMonoid.map_ofFn _ _).trans <| congrArg FreeMonoid.ofFn <| funext fun i => by simp [permWord]

private theorem toPair_monomial (σ : Perm (Fin n)) :
    toPair K n (FreeMonoid.lift (ι K) (FreeMonoid.ofFn (permWord σ))) = rowMonomial K σ :=
  (lift_map_monomial _ _).trans (by rw [map_permWord, rowMonomial_eq_lift])

private theorem toPair_noncommPermanent :
    toPair K n (noncommPermanent K n) = charPoly K (1 : Perm (Fin n) →* Kˣ) := by
  simpa [noncommPermanent, charPoly] using
    Finset.sum_congr rfl fun σ _ => toPair_monomial (K := K) σ

private theorem toPair_cayleyDeterminant :
    toPair K n (cayleyDeterminant K n) = charPoly K (signChar K n) := by
  simp [cayleyDeterminant, charPoly, signChar, toPair_monomial, ← Int.cast_smul_eq_zsmul K]

private theorem coeff_permWord_of_toPair {Q : FreeAlgebra K (Fin (n * n))}
    {χ : Perm (Fin n) →* Kˣ} (h : toPair K n Q = charPoly K χ) (σ : Perm (Fin n)) :
    coeff (FreeMonoid.ofFn (permWord σ)) Q = χ σ := by
  rw [← coeff_toPair, h, map_permWord, coeff_charPoly_pairWord]

private theorem coeff_eq_zero_of_toPair {Q : FreeAlgebra K (Fin (n * n))}
    {χ : Perm (Fin n) →* Kˣ} (h : toPair K n Q = charPoly K χ) {w : FreeMonoid (Fin (n * n))}
    (hw : ∀ σ, FreeMonoid.ofFn (permWord σ) ≠ w) : coeff w Q = 0 :=
  (coeff_toPair w Q).symm.trans <| h ▸ coeff_charPoly_of_forall_ne χ fun σ hσ =>
    hw σ (by simpa [← map_permWord] using congrArg (FreeMonoid.map finProdFinEquiv) hσ)

private theorem isHomogeneous_of_toPair {Q : FreeAlgebra K (Fin (n * n))}
    {χ : Perm (Fin n) →* Kˣ} (h : toPair K n Q = charPoly K χ) : Q.IsHomogeneous n :=
  (isHomogeneous_lift_ι_equiv finProdFinEquiv.symm).1 (h ▸ isHomogeneous_charPoly χ)

private theorem coeff_ne_zero_iff_of_toPair [Nontrivial K] {Q : FreeAlgebra K (Fin (n * n))}
    {χ : Perm (Fin n) →* Kˣ} (h : toPair K n Q = charPoly K χ) {w : FreeMonoid (Fin (n * n))} :
    coeff w Q ≠ 0 ↔ ∃ σ, FreeMonoid.ofFn (permWord σ) = w :=
  ⟨fun hne => by_contra fun hne' => hne (coeff_eq_zero_of_toPair h (not_exists.1 hne')),
   fun ⟨σ, hw⟩ => hw ▸ (coeff_permWord_of_toPair h σ).symm ▸ (χ σ).ne_zero⟩

/-- The coefficient of the word of `σ` in the non-commutative permanent is `1`. -/
theorem coeff_noncommPermanent_permWord (σ : Perm (Fin n)) :
    coeff (FreeMonoid.ofFn (permWord σ)) (noncommPermanent K n) = 1 := by
  simpa using coeff_permWord_of_toPair toPair_noncommPermanent σ

/-- A word that is not the word of a permutation has coefficient `0` in the non-commutative
permanent. -/
theorem coeff_noncommPermanent_of_forall_ne {w : FreeMonoid (Fin (n * n))}
    (hw : ∀ σ, FreeMonoid.ofFn (permWord σ) ≠ w) : coeff w (noncommPermanent K n) = 0 :=
  coeff_eq_zero_of_toPair toPair_noncommPermanent hw

/-- The coefficient of the word of `σ` in the non-commutative determinant is `sign σ`. -/
theorem coeff_cayleyDeterminant_permWord (σ : Perm (Fin n)) :
    coeff (FreeMonoid.ofFn (permWord σ)) (cayleyDeterminant K n) =
      (((Perm.sign σ : ℤˣ) : ℤ) : K) := by
  simpa [signChar] using coeff_permWord_of_toPair toPair_cayleyDeterminant σ

/-- A word that is not the word of a permutation has coefficient `0` in the non-commutative
determinant. -/
theorem coeff_cayleyDeterminant_of_forall_ne {w : FreeMonoid (Fin (n * n))}
    (hw : ∀ σ, FreeMonoid.ofFn (permWord σ) ≠ w) : coeff w (cayleyDeterminant K n) = 0 :=
  coeff_eq_zero_of_toPair toPair_cayleyDeterminant hw

/-- The non-commutative permanent is homogeneous of degree `n`. -/
theorem isHomogeneous_noncommPermanent : (noncommPermanent K n).IsHomogeneous n :=
  isHomogeneous_of_toPair toPair_noncommPermanent

/-- The non-commutative determinant is homogeneous of degree `n`. -/
theorem isHomogeneous_cayleyDeterminant : (cayleyDeterminant K n).IsHomogeneous n :=
  isHomogeneous_of_toPair toPair_cayleyDeterminant

/-- The non-commutative permanent is nonzero. -/
theorem noncommPermanent_ne_zero [Nontrivial K] : noncommPermanent K n ≠ 0 :=
  fun h => (coeff_ne_zero_iff_of_toPair toPair_noncommPermanent).2 ⟨1, rfl⟩ (by rw [h, map_zero])

/-- The non-commutative determinant is nonzero. -/
theorem cayleyDeterminant_ne_zero [Nontrivial K] : cayleyDeterminant K n ≠ 0 :=
  fun h => (coeff_ne_zero_iff_of_toPair toPair_cayleyDeterminant).2 ⟨1, rfl⟩ (by rw [h, map_zero])

/-- The non-commutative determinant and permanent are weakly equivalent: the same words have a
nonzero coefficient in both. -/
theorem weaklyEquivalent_cayleyDeterminant_noncommPermanent [Nontrivial K] :
    WeaklyEquivalent (cayleyDeterminant K n) (noncommPermanent K n) :=
  ⟨fun w hw => ⟨w, List.Perm.refl _, (coeff_ne_zero_iff_of_toPair toPair_noncommPermanent).2
      ((coeff_ne_zero_iff_of_toPair toPair_cayleyDeterminant).1 hw)⟩,
    fun w hw => ⟨w, List.Perm.refl _, (coeff_ne_zero_iff_of_toPair toPair_cayleyDeterminant).2
      ((coeff_ne_zero_iff_of_toPair toPair_noncommPermanent).1 hw)⟩⟩

/-- A polynomial weakly equivalent to the permanent is homogeneous of degree `n`. -/
theorem isHomogeneous_of_weaklyEquivalent [Nontrivial K] {f : FreeAlgebra K (Fin (n * n))}
    (hf : WeaklyEquivalent f (noncommPermanent K n)) : f.IsHomogeneous n := fun w hw => by
  obtain ⟨w', hp, hc⟩ := hf.1 w hw
  obtain ⟨σ, rfl⟩ := (coeff_ne_zero_iff_of_toPair toPair_noncommPermanent).1 hc
  simpa using hp.length_eq

/-- A polynomial weakly equivalent to the permanent is nonzero. -/
theorem ne_zero_of_weaklyEquivalent [Nontrivial K] {f : FreeAlgebra K (Fin (n * n))}
    (hf : WeaklyEquivalent f (noncommPermanent K n)) : f ≠ 0 := fun h0 => by
  obtain ⟨w, -, hc⟩ := hf.2 _ ((coeff_ne_zero_iff_of_toPair toPair_noncommPermanent).2 ⟨1, rfl⟩)
  simp [h0] at hc

end Transport

section Ranks

variable [Field K]

private theorem rank_le_of_toPair {k m : ℕ} {Q : FreeAlgebra K (Fin ((k + m) * (k + m)))}
    {χ : Perm (Fin (k + m)) →* Kˣ} (h : toPair K (k + m) Q = charPoly K χ) :
    (nisanMatrix k m Q).rank ≤ (k + m).choose k := by
  rw [← rank_nisanMatrix_lift_ι_equiv finProdFinEquiv.symm, h]
  exact rank_nisanMatrix_charPoly_le χ

/-- The Nisan matrix `M_{k,m}` of the non-commutative permanent has rank at most
`(k + m).choose k`: the upper half of [Nisan1991NonCommutative], Lemma 2, p. 5. -/
theorem rank_nisanMatrix_noncommPermanent_le (k m : ℕ) :
    (nisanMatrix k m (noncommPermanent K (k + m))).rank ≤ (k + m).choose k :=
  rank_le_of_toPair toPair_noncommPermanent

/-- The Nisan matrix `M_{k,m}` of the non-commutative determinant has rank at most
`(k + m).choose k`: the upper half of [Nisan1991NonCommutative], Lemma 2, p. 5. -/
theorem rank_nisanMatrix_cayleyDeterminant_le (k m : ℕ) :
    (nisanMatrix k m (cayleyDeterminant K (k + m))).rank ≤ (k + m).choose k :=
  rank_le_of_toPair toPair_cayleyDeterminant

/-- **Lemma 3** of [Nisan1991NonCommutative] (p. 6): if `f` is weakly equivalent to the
non-commutative permanent, then `M_{k,n-k}(f)` has rank at least `n.choose k`. -/
theorem choose_le_rank_nisanMatrix_of_weaklyEquivalent {f : FreeAlgebra K (Fin (n * n))}
    (hf : WeaklyEquivalent f (noncommPermanent K n)) {k : ℕ} (hk : k ≤ n) :
    n.choose k ≤ (nisanMatrix k (n - k) f).rank := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, ← rank_nisanMatrix_lift_ι_equiv finProdFinEquiv.symm k m f]
  have hpm (σ : Perm (Fin (k + m))) :
      (FreeMonoid.ofFn (permWord σ)).toList.map finProdFinEquiv.symm = List.ofFn (pairWord σ) :=
    (FreeMonoid.toList_map _ _).symm.trans (congrArg FreeMonoid.toList (map_permWord σ))
  refine choose_le_rank_of_support (f := toPair K (k + m) f) (fun w' hw' => ?_) fun σ => ?_
  · obtain ⟨w'', hp, hc⟩ := hf.1 (FreeMonoid.map finProdFinEquiv w')
      (by
        rwa [← coeff_toPair (K := K), FreeMonoid.map_map, Equiv.symm_comp_self, FreeMonoid.map_id])
    obtain ⟨σ, rfl⟩ := (coeff_ne_zero_iff_of_toPair toPair_noncommPermanent).1 hc
    exact ⟨σ, by simpa [hpm] using hp.map finProdFinEquiv.symm⟩
  · obtain ⟨w, hp, hc⟩ := hf.2 _ ((coeff_ne_zero_iff_of_toPair toPair_noncommPermanent).2 ⟨σ, rfl⟩)
    exact ⟨FreeMonoid.map finProdFinEquiv.symm w,
      by simpa [FreeMonoid.toList_map, hpm] using hp.symm.map finProdFinEquiv.symm,
      by rwa [coeff_toPair]⟩

/-- **Lemma 2** of [Nisan1991NonCommutative] (p. 5) for the permanent: the Nisan matrix
`M_{k,n-k}` of the non-commutative permanent has rank exactly `n.choose k`. -/
theorem rank_nisanMatrix_noncommPermanent {k : ℕ} (hk : k ≤ n) :
    (nisanMatrix k (n - k) (noncommPermanent K n)).rank = n.choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := choose_le_rank_nisanMatrix_of_weaklyEquivalent
    (WeaklyEquivalent.refl (noncommPermanent K (k + m))) hk
  rw [Nat.add_sub_cancel_left] at h ⊢
  exact le_antisymm (rank_nisanMatrix_noncommPermanent_le k m) h

/-- **Lemma 2** of [Nisan1991NonCommutative] (p. 5) for the determinant: the Nisan matrix
`M_{k,n-k}` of the non-commutative determinant has rank exactly `n.choose k`. -/
theorem rank_nisanMatrix_cayleyDeterminant {k : ℕ} (hk : k ≤ n) :
    (nisanMatrix k (n - k) (cayleyDeterminant K n)).rank = n.choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := choose_le_rank_nisanMatrix_of_weaklyEquivalent
    (weaklyEquivalent_cayleyDeterminant_noncommPermanent (K := K) (n := k + m)) hk
  rw [Nat.add_sub_cancel_left] at h ⊢
  exact le_antisymm (rank_nisanMatrix_cayleyDeterminant_le k m) h

end Ranks

end Public

end Cslib.Circuits.Arithmetic
