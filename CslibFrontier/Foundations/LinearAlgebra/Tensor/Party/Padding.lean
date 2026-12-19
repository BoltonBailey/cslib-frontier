/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Padding
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.AdditiveSpectrum

/-!
# Extending additive spectral points to new parties

A tensor `s` over the parties `I` sits among the tensors over `I ⊕ U` as `push Sum.inl s`, with
trivial legs at the new parties `U`. A restriction of a tensor `A` over `I ⊕ U` to `push Sum.inl s`
closes each new leg of `A` with a covector: `push Sum.inl s ≤ A` exactly when `s` is a restriction
of the *closure* `A.close v` for some covectors `v` (`Cslib.PartyTensor.push_inl_le_iff`). On
classes under mutual restriction, `push Sum.inl` is therefore a padding in the sense of
`Cslib.SemiringSpectrum.Padding` (`Cslib.PartyTensor.padding_pushInl`), and the abstract price
extension theorem applies.

Let `F` be an additive spectral point over `I`, over a field. Then an additive spectral point `G`
over `I ⊕ U` with `G (push Sum.inl s) = F s` for every `s` and with prescribed bounds
`G (X i) ≤ p i` exists if and only if the bounds pass the *product tests*: `F s ≤ ∏ k, p (w k)`
whenever `push Sum.inl s` is a restriction of `∏ k, X (w k)`
(`Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_iff`). The *assisted cost*
`F.assisted A` is the supremum of `F s ^ (1 / m)` over `m > 0` and the restrictions
`push Sum.inl s ≤ A ^ m`; it is the least value at `A` of an extension of `F`
(`Cslib.PartyTensor.AdditiveSpectralPoint.isLeast_assisted`), so the product tests can be run on
assisted costs (`Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_iff_assisted`).

`Cslib.PartyTensor.SpectralPoint.exists_extend` and
`Cslib.PartyTensor.SpectralPoint.exists_extend_keep` extend (not necessarily additive) spectral
points along `push Sum.inl`, preserving every value on the old parties under a geometric
mean bound. Here the extension is additive and the feasible bounds are characterized exactly.

## Main definitions

* `Cslib.PartyTensor.close`: the closure of the new legs by covectors.
* `Cslib.PartyTensor.pushInl`: `push Sum.inl` on classes under mutual restriction.
* `Cslib.PartyTensor.AdditiveSpectralPoint.assisted`: the assisted cost.

## Main results

* `Cslib.PartyTensor.push_inl_le_iff`: restrictions to tensors with trivial new legs.
* `Cslib.PartyTensor.padding_pushInl`: `push Sum.inl` is a padding.
* `Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_iff`: the extension test by products.
* `Cslib.PartyTensor.AdditiveSpectralPoint.isLeast_assisted`,
  `Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_iff_assisted`: assisted costs.
* `Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_of_slack`: finite tests with slack
  suffice.

## References

* [OpenAI2026MatrixExponentNineFourths], §5.2, Equation (5.3) and Theorem 5.1, p. 16 (the
  ordinary case, in exponentiated form)
* [OpenAI2026EuclideanSpectrum], §3.1, p. 11 (extensions keeping the values on tensors with
  trivial legs at the new party)
* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, modules
  `OAI.LinearAlgebra.MatrixExponent.Spectral.Rank` (padding and closing, with another
  representation of tensors) and `OAI.LinearAlgebra.MatrixExponent.Prices.Tensor`
-/

public section

namespace Cslib.PartyTensor

open scoped NNReal

section Closure

variable {K : Type*} [CommSemiring K] {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
  [DecidableEq U]

/-! ### Closing the new legs -/

/-- The *closure* of a tensor `A` over `I ⊕ U` by covectors `v u` on the legs of the new parties
`u : U`: the tensor over `I` with the legs of `A` at `I` whose entry at `x` is the sum, over the
index tuples `y` of the new parties, of `∏ u, v u (y u)` times the entry of `A` at `x` and `y`. -/
@[expose] def close (A : PartyTensor K (I ⊕ U)) (v : ∀ u, A.Index (.inr u) → K) :
    PartyTensor K I where
  Index i := A.Index (.inl i)
  entry x := ∑ y : ∀ u, A.Index (.inr u),
    (∏ u, v u (y u)) * A.entry ((Equiv.sumPiEquivProdPi A.Index).symm (x, y))

omit [Fintype I] [DecidableEq I] in
theorem close_entry (A : PartyTensor K (I ⊕ U)) (v : ∀ u, A.Index (.inr u) → K)
    (x : ∀ i, (A.close v).Index i) :
    (A.close v).entry x = ∑ y : ∀ u, A.Index (.inr u),
      (∏ u, v u (y u)) * A.entry ((Equiv.sumPiEquivProdPi A.Index).symm (x, y)) :=
  rfl

/-- Local maps on the legs of `I ⊕ U` act first on the legs of `U`, then on those of `I`. -/
theorem LocalMap.eval_sum_type {α β : I ⊕ U → Type} [∀ q, Fintype (β q)]
    (L : LocalMap K β α) (f : (∀ q, β q) → K) (x : ∀ q, α q) :
    L.eval f x = LocalMap.eval (X := fun i => β (.inl i)) (Y := fun i => α (.inl i))
      ⟨fun i => L.matrix (.inl i)⟩
      (fun y => LocalMap.eval (X := fun u => β (.inr u)) (Y := fun u => α (.inr u))
        ⟨fun u => L.matrix (.inr u)⟩
        (fun z => f ((Equiv.sumPiEquivProdPi β).symm (y, z))) fun u => x (.inr u))
      fun i => x (.inl i) := by
  simp only [LocalMap.eval, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumPiEquivProdPi β) _ _ fun y => ?_
  rw [Prod.mk.eta, Equiv.symm_apply_apply, Fintype.prod_sum_type, mul_assoc]
  rfl

/-- Restrictions to `push Sum.inl s` close the new legs with covectors: `push Sum.inl s ≤ A`
exactly when `s` is a restriction of a closure of `A`. -/
theorem push_inl_le_iff {s : PartyTensor K I} {A : PartyTensor K (I ⊕ U)} :
    push Sum.inl s ≤ A ↔ ∃ v, s ≤ A.close v := by
  constructor
  · rintro ⟨L, hL⟩
    let old (i : I) (a : s.Index i) : (push Sum.inl s).Index (.inl (β := U) i) :=
      fun j => (Sum.inl_injective j.property).symm ▸ a
    let new (u : U) : (push Sum.inl s).Index (.inr u) :=
      fun j => (Sum.inl_ne_inr j.property).elim
    refine ⟨fun u => L.matrix (.inr u) (new u),
      ⟨fun i => (L.matrix (.inl i)).submatrix (old i) id⟩, funext fun x => ?_⟩
    let y := (Equiv.sumPiEquivProdPi (push Sum.inl s).Index).symm (fun i => old i (x i), new)
    exact (LocalMap.eval_sum_type L A.entry y).symm.trans (congrFun hL y)
  · rintro ⟨v, L, hL⟩
    refine ⟨⟨fun q => match q with
      | .inl i => (L.matrix i).submatrix (fun b => b ⟨i, rfl⟩) id
      | .inr u => Matrix.of fun _ => v u⟩, funext fun x => ?_⟩
    rw [LocalMap.eval_sum_type]
    exact congrFun hL (fun i => x (.inl i) ⟨i, rfl⟩)

/-- Entrywise identity for closing a product with a padded factor `push Sum.inl a`. -/
theorem close_push_inl_mul_entry (a : PartyTensor K I) (x : PartyTensor K (I ⊕ U))
    (v : ∀ u, (push Sum.inl a * x).Index (.inr u) → K)
    (y : ∀ i, ((push Sum.inl a * x).close v).Index i) :
    ((push Sum.inl a * x).close v).entry y =
      (a * x.close fun u b => v u (fun j => (Sum.inl_ne_inr j.property).elim, b)).entry
        (fun i => ((y i).1 ⟨i, rfl⟩, (y i).2)) := by
  let _ (u : U) : Unique ((push Sum.inl a).Index (.inr u)) :=
    @Pi.uniqueOfIsEmpty {i : I // Sum.inl i = Sum.inr u} ⟨fun j => Sum.inl_ne_inr j.property⟩ _
  change ∑ z, _ = a.entry (fun i => (y i).1 ⟨i, rfl⟩) * ∑ z, _
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => (Equiv.uniqueProd _ _).symm) _ _
    fun z => ?_
  let t : ∀ u, (push Sum.inl a * x).Index (.inr u) := fun u => (default, z u)
  have hx : (fun q => ((Equiv.sumPiEquivProdPi (push Sum.inl a * x).Index).symm (y, t) q).2) =
      (Equiv.sumPiEquivProdPi x.Index).symm (fun i => (y i).2, z) :=
    funext fun q => by cases q <;> rfl
  change _ = (∏ u, v u (t u)) * (a.entry (fun i => (y i).1 ⟨i, rfl⟩) *
    x.entry (fun q => ((Equiv.sumPiEquivProdPi (push Sum.inl a * x).Index).symm (y, t) q).2))
  rw [hx, mul_left_comm]
  rfl

/-- Closing a product with a padded factor only needs covectors on the other factor. -/
private theorem close_push_inl_mul_le (a : PartyTensor K I) (x : PartyTensor K (I ⊕ U))
    (v : ∀ u, (push Sum.inl a * x).Index (.inr u) → K) :
    ∃ w, (push Sum.inl a * x).close v ≤ a * x.close w :=
  ⟨fun u b => v u (fun j => (Sum.inl_ne_inr j.property).elim, b),
    le_of_entry_eq (fun i c => (c.1 ⟨i, rfl⟩, c.2)) (close_push_inl_mul_entry a x v)⟩

/-! ### The padding on classes -/

/-- `push Sum.inl` on classes of tensors under mutual restriction: the class of a tensor over
`I` among the classes over `I ⊕ U`. -/
@[expose] def pushInl (U : Type) [Fintype U] [DecidableEq U] :
    Antisymmetrization (PartyTensor K I) (· ≤ ·) →
      Antisymmetrization (PartyTensor K (I ⊕ U)) (· ≤ ·) :=
  Quotient.map (push Sum.inl) fun _ _ h => ⟨push_le_push _ h.1, push_le_push _ h.2⟩

theorem pushInl_toAntisymmetrization (t : PartyTensor K I) :
    pushInl U (toAntisymmetrization (· ≤ ·) t) = toAntisymmetrization (· ≤ ·) (push Sum.inl t) :=
  rfl

variable [Nonempty I]

/-- `push Sum.inl` is a padding of the restriction semirings: on classes it preserves `0`, `1`,
products and the order in both directions, and it is subadditive. If a padded class is a
restriction of a sum or of a product with a padded factor, the restriction splits. -/
theorem padding_pushInl : SemiringSpectrum.Padding (pushInl (K := K) (I := I) U) where
  apply_zero := by
    rw [← toAntisymmetrization_zero, pushInl_toAntisymmetrization]
    exact toAntisymmetrization_eq_zero.2 fun _ => rfl
  apply_one := by
    rw [← toAntisymmetrization_one, pushInl_toAntisymmetrization]
    exact (toAntisymmetrization_eq _ _ _).2 (antisymmRel_push_one Sum.inl)
  le_iff s t := by
    induction s using Antisymmetrization.ind
    induction t using Antisymmetrization.ind
    let π : I ⊕ U → I := Sum.elim id fun _ => Classical.arbitrary I
    have retract (a : PartyTensor K I) : AntisymmRel (· ≤ ·) (push π (push Sum.inl a)) a :=
      (antisymmRel_push_push π Sum.inl a).trans (antisymmRel_push_id a)
    exact ⟨fun h => (retract _).ge.trans ((push_le_push π h).trans (retract _).le),
      push_le_push Sum.inl⟩
  apply_mul s t := by
    induction s using Antisymmetrization.ind
    induction t using Antisymmetrization.ind
    exact (toAntisymmetrization_eq _ _ _).2 (antisymmRel_push_mul Sum.inl _ _)
  apply_add_le s t := by
    induction s using Antisymmetrization.ind
    induction t using Antisymmetrization.ind
    exact toAntisymmetrization_le_toAntisymmetrization_iff.2 (push_directSum_le Sum.inl _ _)
  exists_of_le_add {s x y} h := by
    induction s using Antisymmetrization.ind
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    rw [pushInl_toAntisymmetrization, ← toAntisymmetrization_directSum,
      toAntisymmetrization_le_toAntisymmetrization_iff, le_directSum_iff, push_coveredBy_iff] at h
    obtain ⟨c, hc, hr⟩ := h
    refine ⟨toAntisymmetrization (· ≤ ·) (c 0), toAntisymmetrization (· ≤ ·) (c 1),
      hr 0, hr 1, ?_⟩
    simpa only [Fin.sum_univ_two] using toAntisymmetrization_le_sum_iff.mpr hc
  exists_of_le_mul {s a x} h := by
    induction s using Antisymmetrization.ind
    induction a using Antisymmetrization.ind
    induction x using Antisymmetrization.ind with | _ x
    rw [pushInl_toAntisymmetrization, pushInl_toAntisymmetrization, ← toAntisymmetrization_mul,
      toAntisymmetrization_le_toAntisymmetrization_iff, push_inl_le_iff] at h
    obtain ⟨v, hv⟩ := h
    obtain ⟨w, hw⟩ := close_push_inl_mul_le _ _ v
    exact ⟨toAntisymmetrization (· ≤ ·) (x.close w), push_inl_le_iff.2 ⟨w, le_rfl⟩, hv.trans hw⟩

end Closure

/-! ### Extending additive spectral points -/

namespace AdditiveSpectralPoint

variable {K : Type*} [Field K] {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
  [DecidableEq U] [Nonempty I]

/-- The extensions of `F` along `push Sum.inl`, as ring homomorphisms on classes. -/
private theorem extends_iff (G : AdditiveSpectralPoint K (I ⊕ U)) (F : AdditiveSpectralPoint K I) :
    (∀ s, G (push Sum.inl s) = F s) ↔ ∀ s, G.toRingHom (pushInl U s) = F.toRingHom s :=
  ⟨fun h s => by
    induction s using Antisymmetrization.ind
    exact h _, fun h s => h (toAntisymmetrization (· ≤ ·) s)⟩

private theorem apply_prod {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (G : AdditiveSpectralPoint K J) {n : ℕ} (b : Fin n → PartyTensor K J) :
    G (prod b) = ∏ k, G (b k) := by
  rw [apply_eq, toAntisymmetrization_prod, _root_.map_prod]

/-- The product tests by lists of classes are the product tests by finite families of tensors. -/
private theorem tests_iff (F : AdditiveSpectralPoint K I) {ι : Type*}
    (X : ι → PartyTensor K (I ⊕ U)) (p : ι → ℝ≥0) :
    (∀ w : List ι, ∀ s, pushInl U s ≤ (w.map fun i => toAntisymmetrization (· ≤ ·) (X i)).prod →
      F.toRingHom s ≤ (w.map p).prod) ↔
    ∀ (n : ℕ) (w : Fin n → ι) (s : PartyTensor K I),
      push Sum.inl s ≤ prod (fun k => X (w k)) → F s ≤ ∏ k, p (w k) := by
  have key (n : ℕ) (w : Fin n → ι) :
      ((List.ofFn w).map fun i => toAntisymmetrization (· ≤ ·) (X i)).prod =
        toAntisymmetrization (· ≤ ·) (prod fun k => X (w k)) := by
    rw [List.map_ofFn, List.prod_ofFn, toAntisymmetrization_prod]
    rfl
  have keyp (n : ℕ) (w : Fin n → ι) : ((List.ofFn w).map p).prod = ∏ k, p (w k) := by
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  constructor
  · intro h n w s hs
    have hl := h (List.ofFn w) (toAntisymmetrization (· ≤ ·) s) (by
      rw [key]
      exact toAntisymmetrization_le_toAntisymmetrization_iff.2 hs)
    rwa [keyp] at hl
  · intro h l s hs
    induction s using Antisymmetrization.ind with | _ s
    obtain ⟨n, w, rfl⟩ : ∃ (n : ℕ) (w : Fin n → ι), List.ofFn w = l := ⟨_, _, List.ofFn_get l⟩
    rw [key] at hs
    rw [keyp]
    exact h n w s (toAntisymmetrization_le_toAntisymmetrization_iff.1 hs)

/-- **The price extension test** [OpenAI2026MatrixExponentNineFourths, §5.2, Theorem 5.1, p. 16,
the ordinary case in exponentiated form].
Let `F` be an additive spectral point over the parties `I`, over a field. An additive spectral
point `G` over `I ⊕ U` with `G (push Sum.inl s) = F s` for every tensor `s` over `I` and with
`G (X i) ≤ p i` for every `i` exists if and only if `F s ≤ ∏ k, p (w k)` whenever
`push Sum.inl s` is a restriction of a product `∏ k, X (w k)` of finitely many of the `X i`,
repetitions allowed. -/
theorem exists_extension_iff (F : AdditiveSpectralPoint K I) {ι : Type*}
    (X : ι → PartyTensor K (I ⊕ U)) (p : ι → ℝ≥0) :
    (∃ G : AdditiveSpectralPoint K (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      ∀ i, G (X i) ≤ p i) ↔
    ∀ (n : ℕ) (w : Fin n → ι) (s : PartyTensor K I),
      push Sum.inl s ≤ prod (fun k => X (w k)) → F s ≤ ∏ k, p (w k) := by
  rw [← tests_iff, ← (padding_pushInl (U := U)).extension_iff zero_le_antisymmetrization
    (fun _ => one_le_antisymmetrization) exists_antisymmetrization_le_natCast F.toRingHom
    F.monotone']
  exact ⟨fun ⟨G, he, hb⟩ => ⟨G.toRingHom, G.monotone', (extends_iff G F).1 he, hb⟩,
    fun ⟨g, hg, he, hb⟩ => ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he, hb⟩⟩

variable (U) in
/-- Every additive spectral point extends to new parties
[OpenAI2026MatrixExponentNineFourths, §5.2, Theorem 5.1, p. 16, with no bounds]. -/
theorem exists_extension (F : AdditiveSpectralPoint K I) :
    ∃ G : AdditiveSpectralPoint K (I ⊕ U), ∀ s, G (push Sum.inl s) = F s := by
  obtain ⟨g, hg, he⟩ := (padding_pushInl (K := K) (I := I) (U := U)).exists_extension
    zero_le_antisymmetrization (fun _ => one_le_antisymmetrization)
    exists_antisymmetrization_le_natCast F.toRingHom F.monotone'
  exact ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he⟩

/-- **Finite tests with slack suffice.** If for every finite set `L` of indices and every
`ε > 0` some extension of `F` has `G (X i) ≤ p i + ε` for `i ∈ L`, then some extension of `F` has
`G (X i) ≤ p i` for every `i`. -/
theorem exists_extension_of_slack (F : AdditiveSpectralPoint K I) {ι : Type*}
    (X : ι → PartyTensor K (I ⊕ U)) (p : ι → ℝ≥0)
    (h : ∀ (L : Finset ι) (ε : ℝ≥0), 0 < ε → ∃ G : AdditiveSpectralPoint K (I ⊕ U),
      (∀ s, G (push Sum.inl s) = F s) ∧ ∀ i ∈ L, G (X i) ≤ p i + ε) :
    ∃ G : AdditiveSpectralPoint K (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      ∀ i, G (X i) ≤ p i := by
  obtain ⟨g, hg, he, hb⟩ := (padding_pushInl (U := U)).exists_extension_of_slack
    zero_le_antisymmetrization
    (fun _ => one_le_antisymmetrization) exists_antisymmetrization_le_natCast F.toRingHom
    F.monotone' (fun i => toAntisymmetrization (· ≤ ·) (X i)) p fun L ε hε => by
      obtain ⟨G, he, hb⟩ := h L ε hε
      exact ⟨G.toRingHom, G.monotone', (extends_iff G F).1 he, hb⟩
  exact ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he, hb⟩

/-! ### Assisted costs -/

/-- The *assisted cost* of a tensor `A` over `I ⊕ U` relative to `F`: the supremum of
`F s ^ (1 / m)` over `m > 0` and the tensors `s` over `I` with `push Sum.inl s ≤ A ^ m`
[OpenAI2026MatrixExponentNineFourths, §5.2, Equation (5.3), p. 16]. -/
noncomputable def assisted (F : AdditiveSpectralPoint K I) (A : PartyTensor K (I ⊕ U)) : ℝ≥0 :=
  sSup {r | ∃ (m : ℕ) (s : PartyTensor K I), 0 < m ∧ push Sum.inl s ≤ A ^ m ∧
    r = F s ^ (m : ℝ)⁻¹}

private theorem assisted_eq (F : AdditiveSpectralPoint K I) (A : PartyTensor K (I ⊕ U)) :
    F.assisted A =
      SemiringSpectrum.assisted (pushInl U) F.toRingHom (toAntisymmetrization (· ≤ ·) A) := by
  unfold assisted SemiringSpectrum.assisted
  congr 1
  ext r
  constructor
  · rintro ⟨m, s, hm, hs, rfl⟩
    refine ⟨m, toAntisymmetrization (· ≤ ·) s, hm, ?_, rfl⟩
    rw [pushInl_toAntisymmetrization, ← toAntisymmetrization_pow]
    exact toAntisymmetrization_le_toAntisymmetrization_iff.2 hs
  · rintro ⟨m, s, hm, hs, rfl⟩
    induction s using Antisymmetrization.ind with | _ s
    rw [pushInl_toAntisymmetrization, ← toAntisymmetrization_pow,
      toAntisymmetrization_le_toAntisymmetrization_iff] at hs
    exact ⟨m, s, hm, hs, rfl⟩

/-- The assisted cost of `A` is the least value at `A` of an extension of `F` to new parties
[OpenAI2026MatrixExponentNineFourths, §5.2, Theorem 5.1, p. 16]. -/
theorem isLeast_assisted (F : AdditiveSpectralPoint K I) (A : PartyTensor K (I ⊕ U)) :
    IsLeast {r | ∃ G : AdditiveSpectralPoint K (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      G A = r} (F.assisted A) := by
  have hset : {r | ∃ G : AdditiveSpectralPoint K (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      G A = r} = {r | ∃ g : Antisymmetrization (PartyTensor K (I ⊕ U)) (· ≤ ·) →+* ℝ≥0,
        Monotone g ∧ (∀ s, g (pushInl U s) = F.toRingHom s) ∧
        g (toAntisymmetrization (· ≤ ·) A) = r} := by
    ext r
    exact ⟨fun ⟨G, he, hA⟩ => ⟨G.toRingHom, G.monotone', (extends_iff G F).1 he, hA⟩,
      fun ⟨g, hg, he, hA⟩ => ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he, hA⟩⟩
  rw [hset, assisted_eq]
  exact (padding_pushInl (U := U)).isLeast_assisted zero_le_antisymmetrization
    (fun _ => one_le_antisymmetrization) exists_antisymmetrization_le_natCast F.toRingHom
    F.monotone' _

/-- The assisted cost of a tensor with trivial new legs is the value of `F`. -/
theorem assisted_push_inl (F : AdditiveSpectralPoint K I) (s : PartyTensor K I) :
    F.assisted (push Sum.inl s : PartyTensor K (I ⊕ U)) = F s := by
  rw [assisted_eq, ← pushInl_toAntisymmetrization]
  exact (padding_pushInl (U := U)).assisted_apply zero_le_antisymmetrization
    (fun _ => one_le_antisymmetrization) exists_antisymmetrization_le_natCast F.toRingHom
    F.monotone' _

/-- **The price extension test by assisted costs** [OpenAI2026MatrixExponentNineFourths, §5.2,
Theorem 5.1, p. 16]: the bounds `G (X i) ≤ p i` are attained by one extension of `F` if and only
if the assisted cost of every finite product of the `X i` is at most the product of the bounds. -/
theorem exists_extension_iff_assisted (F : AdditiveSpectralPoint K I) {ι : Type*}
    (X : ι → PartyTensor K (I ⊕ U)) (p : ι → ℝ≥0) :
    (∃ G : AdditiveSpectralPoint K (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      ∀ i, G (X i) ≤ p i) ↔
    ∀ (n : ℕ) (w : Fin n → ι), F.assisted (prod fun k => X (w k)) ≤ ∏ k, p (w k) := by
  constructor
  · rintro ⟨G, he, hb⟩ n w
    refine ((F.isLeast_assisted _).2 ⟨G, he, rfl⟩).trans ?_
    rw [apply_prod]
    exact Finset.prod_le_prod fun k _ => hb (w k)
  · intro h
    refine (F.exists_extension_iff X p).2 fun n w s hs => ?_
    obtain ⟨G, he, hA⟩ := (F.isLeast_assisted (prod fun k => X (w k))).1
    rw [← he]
    exact (G.monotone hs).trans (hA.trans_le (h n w))

end AdditiveSpectralPoint

end Cslib.PartyTensor
