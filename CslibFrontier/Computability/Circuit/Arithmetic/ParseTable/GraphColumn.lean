/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphJacobian
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PlaceColumn

/-!
# A signed binary column from graph cut rows over an advice field

Cut rows over a finite advice field `F` give a square system of cuts of a graph chart. Suppose
that, mapped to an extension field `L`, the cuts vanish at a point `P` of the chart and have a
finite quotient, and that `P` takes the signed table outputs to the universal counts. The linear
deformation of the cuts then has a component through `(P, 0)` that is a curve dominating the
time line (`hasDominantCurve_of_finite_graph_cuts`), and a displacement over `F` makes the
cleared row equations nonsingular at the points of the deformed cuts with transcendental time
(`exists_graph_advice_displacement_nonsingular_of_card`). The generic point of the curve is
such a point. Every polynomial relation over `L` among time and the signed table entries at
that point also holds at `(P, 0)`, that is, at time zero and the universal counts. The criterion
`exists_binary_column_of_curve_center`, applied over `F`, then gives a signed binary column.
Only the row equations need to be over `F`; the curve and its center may lie over `L`.

## Main results

* `exists_binary_column_of_advice_rows`: cut rows over a finite field of size at least the
  displacement budget, through a marked graph point with a finite cut quotient, admit a
  displacement whose row equations give a signed binary column.

## References

This joins the last step of the proof of Proposition 17.2 (Section 17.2, pp. 70–71: a component
through `(P, 0)` that dominates the time line, and a place above `(P, 0)` at which the outputs
take the values `c`) to the column construction of Sections 18–19.

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 17–19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Turing.MultiTapeTM.Universal.Signed

universe u

variable {Q β : Type*} [Fintype Q] {n s h b : ℕ}

/-- `exists_binary_column_of_curve_center` for equations over `F` given by their images under
`ιF : F →+* L`: the point `(t, x)` lies in a field `K` over `L`, and the center relations range
over polynomials with coefficients in `L`. -/
private theorem exists_binary_column_of_map_curve_center
    {F L K : Type*} [Field F] [Finite F] [Field L] [Field K] [Algebra L K]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (ιF : F →+* L) (B : Module.Basis β (ZMod p) F) (eParam : Param (n * 2) s n ≃ Fin h)
    (basisIndex : β ≃ Fin b)
    (g : Param (n * 2) s n → MvPolynomial (Option (Param (n * 2) s n)) F) {d : ℕ}
    (hd : ∀ i, (g i).totalDegree ≤ d)
    (t : K) (ht : t ≠ 0) (x : Param (n * 2) s n → K)
    (hz : ∀ i, aeval (Option.elim' t x) (map ιF (g i)) = 0)
    (hJ : (Matrix.of fun i j => aeval (Option.elim' t x) (pderiv (some j) (map ιF (g i)))).det ≠ 0)
    (hcenter : ∀ P : MvPolynomial (Option (Fin n → Bool)) L,
      aeval (Option.elim' t (fun v => spec x (coord (n * 2) s n (parseExponent v)))) P = 0 →
        eval (Option.elim' 0 (fun v => (universalCount (List.ofFn v) : L))) P = 0) :
    HasSignedBinaryColumn Q B eParam basisIndex g d := by
  let : Algebra F K := ((algebraMap L K).comp ιF).toAlgebra
  have hmap {σ : Type} (y : σ → K) (f : MvPolynomial σ F) : aeval y (map ιF f) = aeval y f := by
    change eval₂Hom (algebraMap L K) y (map ιF f) = _
    rw [eval₂Hom_map_hom]
    rfl
  refine exists_binary_column_of_curve_center (Q := Q) B eParam basisIndex g hd t ht x
    (fun i => (hmap _ _).symm.trans (hz i)) (fun h0 => hJ ?_) fun f hf => ?_
  · rw [AlgHom.map_det] at h0
    convert h0 using 2
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, pderiv_map, hmap]
  · apply ιF.injective
    rw [map_zero, ← hcenter _ ((hmap _ f).trans hf), eval_map, eval, coe_eval₂Hom, hom_eval₂,
      RingHom.comp_id]
    congr 1
    funext v
    cases v <;> simp

/-- If the displacement `w` makes the images of the equations `g` nonsingular on the displaced
cuts `D`, and the deformed cuts have a component through `(P, 0)` that dominates the time line,
where `P` takes the signed table outputs to the universal counts, then `g` has a signed binary
column. -/
private theorem exists_binary_column_of_dominant_curve
    {F : Type*} {L : Type u} [Field F] [Finite F] [Field L] {p : ℕ} [Fact p.Prime]
    [CharP F p] [Algebra (ZMod p) F]
    (ιF : F →+* L) (B : Module.Basis β (ZMod p) F) (eParam : Param (n * 2) s n ≃ Fin h)
    (basisIndex : β ≃ Fin b) (j : Option (Param (n * 2) s n))
    (P : (graphChartEval L (n * 2) s n j).range →ₐ[L] L)
    (hP : ∀ v : Fin n → Bool,
      P (graphChartOutput L (n * 2) s n j ⟨parseExponent v, degree_parseExponent v⟩) =
        (universalCount (List.ofFn v) : L))
    (D : Param (n * 2) s n → (graphChartEval L (n * 2) s n j).range)
    (w : Param (n * 2) s n → L)
    (g : Param (n * 2) s n → MvPolynomial (Option (Param (n * 2) s n)) F) {d : ℕ}
    (hd : ∀ i, (g i).totalDegree ≤ d)
    (hw : HasNonsingularGraphDisplacement.{u, u} j D (fun i => map ιF (g i)) w)
    (hcurve : Polynomial.HasDominantCurve L
      (fun i => Polynomial.C (D i) + Polynomial.X *
        Polynomial.C (graphChartCoord L (n * 2) s n j i - algebraMap L _ (w i)))
      (RingHom.ker P.toRingHom)) :
    HasSignedBinaryColumn Q B eParam basisIndex g d := by
  obtain ⟨q, hq, hqm, ht, -⟩ := hcurve
  have : q.IsPrime := hq.isPrime
  let R := (graphChartEval L (n * 2) s n j).range
  let A := Polynomial R ⧸ q
  let K := FractionRing A
  let ρ := (IsScalarTower.toAlgHom L A K).comp (Ideal.Quotient.mkₐ L q)
  have hρ (f : Polynomial R) (hf : ρ f = 0) : f ∈ q :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((IsFractionRing.injective A K) (hf.trans (map_zero _).symm))
  have ht' : Transcendental L (ρ Polynomial.X) := fun ha => ht
    ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom L A K) (IsFractionRing.injective A K)).mp ha)
  obtain ⟨x, hz, hJ, hout⟩ := hw K ρ ht' fun i => by
    change IsScalarTower.toAlgHom L A K (Ideal.Quotient.mk q _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hq.1.2 (Ideal.subset_span ⟨i, rfl⟩)), map_zero]
  have helim : (fun o => o.elim (ρ Polynomial.X) x) = Option.elim' (ρ Polynomial.X) x :=
    funext fun o => (Option.elim'_eq_elim _ _ o).symm
  rw [helim] at hz hJ
  refine exists_binary_column_of_map_curve_center ιF B eParam basisIndex g hd _ ht'.ne_zero x hz hJ
    fun f hf => ?_
  -- The relation holds on the component, so at its point `(P, 0)` above time zero.
  let Y (v : Fin n → Bool) :=
    graphChartOutput L (n * 2) s n j ⟨parseExponent v, degree_parseExponent v⟩
  let y : Option (Fin n → Bool) → Polynomial R := Option.elim' Polynomial.X (Polynomial.C ∘ Y)
  let c₀ := P.comp ((Polynomial.aeval (R := R) (0 : R)).restrictScalars L)
  have hy : (fun o => ρ (y o)) =
      Option.elim' (ρ Polynomial.X) (fun v => spec x (coord (n * 2) s n (parseExponent v))) := by
    funext o
    cases o with
    | none => rfl
    | some v =>
      refine (hout ⟨parseExponent v, degree_parseExponent v⟩).symm.trans ?_
      simp only [spec, aeval_def, eval₂_map, coe_eval₂Hom]
      congr 1
      exact Subsingleton.elim _ _
  have hc : (fun o => c₀ (y o)) =
      Option.elim' 0 (fun v => (universalCount (List.ofFn v) : L)) := by
    funext o
    cases o with
    | none => simp [c₀, y]
    | some v =>
      change P (Polynomial.aeval (0 : R) (Polynomial.C (Y v))) = _
      rw [Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hP]
      rfl
  rw [← hy, ← comp_aeval_apply] at hf
  have h0 : c₀ (aeval y f) = 0 := by
    simpa [c₀, Polynomial.coeff_zero_eq_eval_zero] using hqm.le (hρ _ hf)
  rw [comp_aeval_apply, hc] at h0
  exact h0

/-- Let cut rows `r` over a finite field `F` with at least `graphDisplacementFieldBudget`
elements, mapped to an extension `L`, vanish at a point `P` of the graph chart that takes the
signed table outputs to the universal counts, and let their cuts have a finite quotient. Then
for some displacement `v` over `F`, the cleared row equations, of degree at most `2 * n`, have
a signed binary column. -/
theorem exists_binary_column_of_advice_rows
    {F : Type*} {L : Type u} [Field F] [Finite F] [Field L]
    [Fintype (DegreeIndex (n * 2) n)] {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (ιF : F →+* L) (B : Module.Basis β (ZMod p) F) (eParam : Param (n * 2) s n ≃ Fin h)
    (basisIndex : β ≃ Fin b) (hn : 1 ≤ n) (j : Option (Param (n * 2) s n))
    (P : (graphChartEval L (n * 2) s n j).range →ₐ[L] L)
    (hP : ∀ v : Fin n → Bool,
      P (graphChartOutput L (n * 2) s n j ⟨parseExponent v, degree_parseExponent v⟩) =
        (universalCount (List.ofFn v) : L))
    (r : Param (n * 2) s n → GraphCutAdvice (Param (n * 2) s n) F)
    (hcard : graphDisplacementFieldBudget (n * 2) s n ≤ Nat.card F)
    (hvanish : ∀ i, P (((r i).map ιF).graphCut j) = 0)
    (hfin : Module.Finite L ((graphChartEval L (n * 2) s n j).range ⧸
      Ideal.span (Set.range (fun i => ((r i).map ιF).graphCut j)))) :
    ∃ v : Param (n * 2) s n → F,
      HasSignedBinaryColumn Q B eParam basisIndex
        (fun i => (r i).equation j i (v i)) (2 * n) := by
  obtain ⟨v, hv⟩ := exists_graph_advice_displacement_nonsingular_of_card ιF hn j r hcard
  refine ⟨v, exists_binary_column_of_dominant_curve ιF B eParam basisIndex j P hP _ (ιF ∘ v) _
    (fun i => (r i).totalDegree_equation_le hn j i (v i)) ?_
    (hasDominantCurve_of_finite_graph_cuts j P _ _ hvanish hfin)⟩
  simpa only [GraphCutAdvice.map_equation] using hv

end Cslib.Circuits.Arithmetic.ParseTable
