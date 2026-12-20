/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearLowerBound
import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinearProjection

/-!
# Semantic set-multilinearity and normalization over arbitrary fields

Limaye, Srinivasan and Tavenas [LimayeSrinivasanTavenas2021] define a set-multilinear circuit
*semantically*: every internal gate computes a set-multilinear polynomial on some subset of the
variable blocks. The lower bound `SPFormula.IsSetMultilinear.two_rpow_le_nodeCount_of_imm` in
`CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearLowerBound` is stated for the
stricter syntactic predicate `SPFormula.IsSetMultilinear`, where the children of a sum gate share
one block set and the children of a product gate partition it.

This module defines semantic set-multilinearity for formulas (`SPFormula.IsSemSetMultilinear`) and
unbounded fan-in circuits (`SPCircuit.IsSemSetMultilinear`), and proves a characteristic-free
normalization theorem (`SPFormula.IsSemSetMultilinear.exists_isSetMultilinear`): over any
commutative semiring `K`, every semantically set-multilinear formula computing a polynomial
set-multilinear on `S` normalizes to a syntactically set-multilinear formula on `S` computing the
same polynomial with no larger `nodeCount` and no larger `productDepth`.

The normalization works by structural induction on the formula:
* zero subformulas are replaced by `SPFormula.zero` (one node, product-depth zero, syntactically
  set-multilinear on every block set);
* at a sum gate computing a set-multilinear polynomial on `S`, applying `MvPolynomial.smProj blk S`
  annihilates every child whose block set differs from `S` (replacing it by `SPFormula.zero`) and
  recursively normalizes the children on `S`;
* at a product gate computing a nonzero set-multilinear polynomial on `S`, the block-degree
  characterization `MvPolynomial.sum_mem_range_blockMonomial_iff` forces the children's block sets
  to form a pairwise disjoint partition of `S`
  (`Cslib.ForMathlib.MvPolynomial.IsSetMultilinear.blockSplits_of_prod`).

Sum flattening (`SPFormula.flatten`) preserves semantic set-multilinearity
(`SPFormula.IsSemSetMultilinear.flatten`), so unfolding a semantically set-multilinear simple
circuit yields a semantically set-multilinear formula and hence the semantic set-multilinear lower
bound for `IMM_{n,d}` over every field `K`
(`SPFormula.IsSemSetMultilinear.two_rpow_le_nodeCount_of_imm`,
`SPCircuit.IsSemSetMultilinear.two_rpow_le_of_imm`).

## Main definitions

* `Cslib.Circuits.Arithmetic.SPFormula.IsSemSetMultilinear`: gate-wise semantic set-multilinearity
  for unbounded fan-in formulas.
* `Cslib.Circuits.Arithmetic.SPCircuit.IsSemSetMultilinear`: gate-wise semantic set-multilinearity
  for unbounded fan-in circuits.

## Main results

* `Cslib.ForMathlib.MvPolynomial.IsSetMultilinear.blockSplits_of_prod`: if a product of
  set-multilinear polynomials is nonzero and set-multilinear on `S`, their block sets partition `S`.
* `Cslib.Circuits.Arithmetic.SPFormula.IsSetMultilinear.toSemSetMultilinear`: syntactic
  set-multilinearity implies semantic set-multilinearity.
* `Cslib.Circuits.Arithmetic.SPFormula.IsSemSetMultilinear.exists_isSetMultilinear`:
  characteristic-free semantic-to-syntactic normalization preserving polynomial, `nodeCount`, and
  `productDepth`.
* `Cslib.Circuits.Arithmetic.SPFormula.IsSemSetMultilinear.flatten`,
  `Cslib.Circuits.Arithmetic.SPCircuit.IsSemSetMultilinear.toSPFormula`: sum flattening and
  circuit unfolding preserve semantic set-multilinearity.
* `Cslib.Circuits.Arithmetic.SPFormula.IsSemSetMultilinear.two_rpow_le_nodeCount_of_imm`,
  `Cslib.Circuits.Arithmetic.SPCircuit.IsSemSetMultilinear.two_rpow_le_of_imm`: explicit lower
  bounds for semantically set-multilinear formulas and simple circuits computing `IMM_{n,d}` over
  every field.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021]
-/

public section

open MvPolynomial

/-! ### Support splitting for products of set-multilinear polynomials -/

namespace Cslib.ForMathlib.MvPolynomial

variable {σ K : Type*} {d : ℕ} [CommSemiring K]

/-- Every monomial in the support of a finite product of polynomials is a sum of monomials from
the supports of the factors. -/
private theorem exists_sum_of_mem_support_prod {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial σ K) {m : σ →₀ ℕ} (hm : m ∈ (∏ j ∈ s, g j).support) :
    ∃ y : ι → σ →₀ ℕ, (∀ j ∈ s, y j ∈ (g j).support) ∧ ∑ j ∈ s, y j = m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty] at hm
    have hm0 : m = 0 := by
      rw [mem_support_iff, coeff_one] at hm
      by_contra h
      exact hm (ite_eq_right h)
    exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), hm0.symm⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
    obtain ⟨y, hy, rfl⟩ := ih hm₂
    refine ⟨Function.update y a m₁, fun j hj => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjs
      · simpa only [Function.update_self] using hm₁
      · have hja : j ≠ a := fun h => ha (h ▸ hjs)
        simpa only [Function.update_of_ne hja] using hy j hjs
    · rw [Finset.sum_insert ha, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hjs => ?_
      have hja : j ≠ a := fun h => ha (h ▸ hjs)
      exact Function.update_of_ne hja _ _

/-- **Block-set partitioning for nonzero products.** Over any commutative semiring `K`, if a finite
product `∏ j, g j` is nonzero and set-multilinear on `S`, and each factor `g j` is set-multilinear
on `T j`, then the sets `T j` are pairwise disjoint and their union is `S`. -/
theorem IsSetMultilinear.blockSplits_of_prod {blk : σ → Fin d} {ι : Type*} [Fintype ι]
    {S : Finset (Fin d)} {T : ι → Finset (Fin d)} {g : ι → MvPolynomial σ K}
    (hprod : IsSetMultilinear blk S (∏ j, g j)) (hne : ∏ j, g j ≠ 0)
    (hg : ∀ j, IsSetMultilinear blk (T j) (g j)) :
    Pairwise (Function.onFun Disjoint T) ∧ Finset.univ.biUnion T = S := by
  classical
  obtain ⟨m, hm⟩ := support_nonempty.mpr hne
  obtain ⟨y, hy, hsum⟩ := exists_sum_of_mem_support_prod Finset.univ g hm
  have hmS : ∑ j, y j ∈ Set.range (blockMonomial blk S) := by
    rw [hsum]
    exact hprod m hm
  obtain ⟨T', hT', hy'⟩ := (sum_mem_range_blockMonomial_iff y).mp hmS
  have hTeq : T = T' := funext fun j =>
    eq_of_mem_range_blockMonomial (hg j (y j) (hy j (Finset.mem_univ j))) (hy' j)
  rw [hTeq]
  exact mem_blockSplits.mp hT'

end Cslib.ForMathlib.MvPolynomial

namespace Cslib.Circuits.Arithmetic

/-! ### Semantic set-multilinearity for formulas -/

namespace SPFormula

variable {K : Type*} {n d : ℕ}

/-- A formula is **semantically set-multilinear** with respect to the variable block map
`blk : Fin n → Fin d` when every subformula computes a set-multilinear polynomial on some subset
of blocks [LimayeSrinivasanTavenas2021]. -/
@[expose] def IsSemSetMultilinear [CommSemiring K] (blk : Fin n → Fin d) :
    SPFormula K n → Prop
  | .input _ => True
  | .gate op args =>
    (∃ S : Finset (Fin d),
      MvPolynomial.IsSetMultilinear blk S (SPFormula.polynomial (Formula.gate op args))) ∧
      ∀ j, IsSemSetMultilinear blk (args j)

variable [CommSemiring K] {blk : Fin n → Fin d}

/-- Every semantically set-multilinear formula computes a set-multilinear polynomial on some set
of blocks. -/
theorem IsSemSetMultilinear.exists_isSetMultilinear_polynomial {F : SPFormula K n}
    (hF : F.IsSemSetMultilinear blk) :
    ∃ S : Finset (Fin d), MvPolynomial.IsSetMultilinear blk S F.polynomial := by
  cases F with
  | input i => exact ⟨{blk i}, isSetMultilinear_X blk i⟩
  | gate op args => exact hF.1

/-- Every syntactically set-multilinear formula is semantically set-multilinear. -/
theorem IsSetMultilinear.toSemSetMultilinear {F : SPFormula K n} {S : Finset (Fin d)}
    (hF : F.IsSetMultilinear blk S) : F.IsSemSetMultilinear blk := by
  induction hF with
  | input i => exact trivial
  | const a => exact ⟨⟨∅, isSetMultilinear_C blk a⟩, fun j => j.elim0⟩
  | add c F S hF ih =>
    exact ⟨⟨S, (IsSetMultilinear.add c F S hF).isSetMultilinear_polynomial⟩, ih⟩
  | mul F T hT hF ih =>
    exact ⟨⟨Finset.univ.biUnion T,
      (IsSetMultilinear.mul F T hT hF).isSetMultilinear_polynomial⟩, ih⟩

private theorem exists_isSetMultilinear_add {m : ℕ} (c : Fin m → K) (args : Fin m → SPFormula K n)
    {S : Finset (Fin d)} (hargs : ∀ j, (args j).IsSemSetMultilinear blk)
    (hpoly : MvPolynomial.IsSetMultilinear blk S (add c args).polynomial)
    (ih : ∀ j {T : Finset (Fin d)}, (args j).IsSemSetMultilinear blk →
      MvPolynomial.IsSetMultilinear blk T (args j).polynomial →
      ∃ G : SPFormula K n, G.IsSetMultilinear blk T ∧ G.polynomial = (args j).polynomial ∧
        G.nodeCount ≤ (args j).nodeCount ∧ G.productDepth ≤ (args j).productDepth) :
    ∃ G : SPFormula K n, G.IsSetMultilinear blk S ∧ G.polynomial = (add c args).polynomial ∧
      G.nodeCount ≤ (add c args).nodeCount ∧ G.productDepth ≤ (add c args).productDepth := by
  classical
  have hchild : ∀ j : Fin m, ∃ G : SPFormula K n,
      G.IsSetMultilinear blk S ∧
        G.polynomial = smProj blk S (args j).polynomial ∧
        G.nodeCount ≤ (args j).nodeCount ∧
        G.productDepth ≤ (args j).productDepth := by
    intro j
    obtain ⟨Tj, hTj⟩ := (hargs j).exists_isSetMultilinear_polynomial
    by_cases hEq : Tj = S
    · subst hEq
      obtain ⟨G, hGsm, hGp, hGn, hGd⟩ := ih j (hargs j) hTj
      exact ⟨G, hGsm, hGp.trans hTj.smProj_eq_self.symm, hGn, hGd⟩
    · refine ⟨zero, isSetMultilinear_zero S, ?_, ?_, ?_⟩
      · rw [polynomial_zero, hTj.smProj_eq_zero (Ne.symm hEq)]
      · rw [nodeCount_zero]
        exact Formula.nodeCount_pos _
      · rw [productDepth_zero]
        exact Nat.zero_le _
  choose G hGsm hGp hGn hGd using hchild
  refine ⟨add c G, .add c G S hGsm, ?_, ?_, ?_⟩
  · rw [polynomial_add]
    have hsum : ∑ j, C (c j) * (G j).polynomial = smProj blk S (add c args).polynomial := by
      rw [polynomial_add, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smProj_C_mul, hGp j]
    exact hsum.trans hpoly.smProj_eq_self
  · rw [add, Formula.nodeCount_gate, Formula.nodeCount_gate]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ => hGn j) 1
  · rw [productDepth_add, productDepth_add]
    exact Finset.sup_mono_fun fun j _ => hGd j

private theorem exists_isSetMultilinear_mul {m : ℕ} (args : Fin m → SPFormula K n)
    {S : Finset (Fin d)} (hargs : ∀ j, (args j).IsSemSetMultilinear blk)
    (hpoly : MvPolynomial.IsSetMultilinear blk S (mul args).polynomial)
    (hne : (mul args).polynomial ≠ 0)
    (ih : ∀ j {T : Finset (Fin d)}, (args j).IsSemSetMultilinear blk →
      MvPolynomial.IsSetMultilinear blk T (args j).polynomial →
      ∃ G : SPFormula K n, G.IsSetMultilinear blk T ∧ G.polynomial = (args j).polynomial ∧
        G.nodeCount ≤ (args j).nodeCount ∧ G.productDepth ≤ (args j).productDepth) :
    ∃ G : SPFormula K n, G.IsSetMultilinear blk S ∧ G.polynomial = (mul args).polynomial ∧
      G.nodeCount ≤ (mul args).nodeCount ∧ G.productDepth ≤ (mul args).productDepth := by
  have hchildSem : ∀ j : Fin m, ∃ Tj : Finset (Fin d),
      MvPolynomial.IsSetMultilinear blk Tj (args j).polynomial :=
    fun j => (hargs j).exists_isSetMultilinear_polynomial
  choose T hT using hchildSem
  have hsplit := Cslib.ForMathlib.MvPolynomial.IsSetMultilinear.blockSplits_of_prod
    (by simpa only [polynomial_mul] using hpoly)
    (by simpa only [polynomial_mul] using hne) hT
  have hchild : ∀ j : Fin m, ∃ G : SPFormula K n,
      G.IsSetMultilinear blk (T j) ∧ G.polynomial = (args j).polynomial ∧
        G.nodeCount ≤ (args j).nodeCount ∧ G.productDepth ≤ (args j).productDepth :=
    fun j => ih j (hargs j) (hT j)
  choose G hGsm hGp hGn hGd using hchild
  refine ⟨mul G, hsplit.2 ▸ .mul G T hsplit.1 hGsm, ?_, ?_, ?_⟩
  · rw [polynomial_mul, polynomial_mul]
    exact Finset.prod_congr rfl fun j _ => hGp j
  · rw [mul, Formula.nodeCount_gate, Formula.nodeCount_gate]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ => hGn j) 1
  · rw [productDepth_mul, productDepth_mul]
    exact Nat.add_le_add_right (Finset.sup_mono_fun fun j _ => hGd j) 1

/-- **Characteristic-free semantic-to-syntactic normalization.** Over any commutative semiring `K`,
if `F` is semantically set-multilinear and computes a polynomial that is set-multilinear on `S`,
then there exists a syntactically set-multilinear formula `G` on `S` computing the same polynomial
with `G.nodeCount ≤ F.nodeCount` and `G.productDepth ≤ F.productDepth`. -/
theorem IsSemSetMultilinear.exists_isSetMultilinear {F : SPFormula K n} {S : Finset (Fin d)}
    (hF : F.IsSemSetMultilinear blk) (hpoly : MvPolynomial.IsSetMultilinear blk S F.polynomial) :
    ∃ G : SPFormula K n, G.IsSetMultilinear blk S ∧ G.polynomial = F.polynomial ∧
      G.nodeCount ≤ F.nodeCount ∧ G.productDepth ≤ F.productDepth := by
  classical
  induction F generalizing S with
  | input i =>
    by_cases h0 : (X i : MvPolynomial (Fin n) K) = 0
    · refine ⟨zero, isSetMultilinear_zero S, ?_, ?_, ?_⟩
      · rw [polynomial_zero, polynomial_input, h0]
      · rw [nodeCount_zero, Formula.nodeCount_input]
      · rw [productDepth_zero, productDepth_input]
    · obtain ⟨m, hm⟩ := support_nonempty.mpr h0
      have hS : S = {blk i} :=
        eq_of_mem_range_blockMonomial (hpoly m hm) (isSetMultilinear_X blk i m hm)
      subst hS
      exact ⟨.input i, .input i, rfl, le_rfl, le_rfl⟩
  | gate op args ih =>
    by_cases h0 : SPFormula.polynomial (Formula.gate op args) = 0
    · refine ⟨zero, isSetMultilinear_zero S, ?_, ?_, ?_⟩
      · rw [polynomial_zero, h0]
      · rw [nodeCount_zero]
        exact Formula.nodeCount_pos _
      · rw [productDepth_zero]
        exact Nat.zero_le _
    cases op with
    | const a =>
      obtain ⟨m, hm⟩ := support_nonempty.mpr h0
      have hS : S = ∅ :=
        eq_of_mem_range_blockMonomial (hpoly m hm) (isSetMultilinear_C blk a m hm)
      subst hS
      have hconst : Formula.gate (SigmaPiOp.const a) args = const a := by
        congr 1
        exact funext fun j => j.elim0
      rw [hconst]
      exact ⟨const a, .const a, rfl, le_rfl, le_rfl⟩
    | add _ c =>
      exact exists_isSetMultilinear_add c args hF.2 hpoly fun j => ih j
    | mul _ =>
      exact exists_isSetMultilinear_mul args hF.2 hpoly h0 fun j => ih j

/-- Every formula in the support of `linComb F` is semantically set-multilinear when `F` is. -/
private theorem isSemSetMultilinear_of_mem_support_linComb {F : SPFormula K n}
    (hF : F.IsSemSetMultilinear blk) :
    ∀ H ∈ (linComb F).support, H.IsSemSetMultilinear blk := by
  classical
  induction F with
  | input i =>
    intro H hH
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hH)]
    exact trivial
  | gate op args ih =>
    intro H hH
    cases op with
    | add m c =>
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hH)
      exact ih j (hF.2 j) H (Finsupp.support_smul hj)
    | mul m =>
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hH)]
      refine ⟨?_, fun j => ?_⟩
      · obtain ⟨S, hS⟩ := hF.1
        refine ⟨S, ?_⟩
        have hpeq : (mul fun j => flatten (args j)).polynomial = (mul args).polynomial := by
          rw [polynomial_mul, polynomial_mul]
          exact Finset.prod_congr rfl fun j _ => polynomial_flatten (args j)
        exact hpeq ▸ hS
      · change (ofFinsupp (linComb (args j))).IsSemSetMultilinear blk
        refine ⟨?_, fun k => ih j (hF.2 j) _ ((linComb (args j)).support.equivFin.symm k).property⟩
        obtain ⟨Sj, hSj⟩ := (hF.2 j).exists_isSetMultilinear_polynomial
        exact ⟨Sj, (polynomial_flatten (args j)).symm ▸ hSj⟩
    | const a =>
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hH)]
      exact ⟨⟨∅, isSetMultilinear_C blk a⟩, fun j => j.elim0⟩

/-- **Sum flattening preserves semantic set-multilinearity.** -/
theorem IsSemSetMultilinear.flatten {F : SPFormula K n} (hF : F.IsSemSetMultilinear blk) :
    F.flatten.IsSemSetMultilinear blk := by
  change (ofFinsupp (linComb F)).IsSemSetMultilinear blk
  refine ⟨?_, fun k =>
    isSemSetMultilinear_of_mem_support_linComb hF _ ((linComb F).support.equivFin.symm k).property⟩
  obtain ⟨S, hS⟩ := hF.exists_isSetMultilinear_polynomial
  exact ⟨S, (polynomial_flatten F).symm ▸ hS⟩

/-- Over any nontrivial commutative semiring, `imm K n d` is nonzero: setting each generic matrix
to the identity matrix evaluates `imm K n d` to `1`. -/
private theorem imm_ne_zero [Nontrivial K] [NeZero n] : imm K n d ≠ 0 := by
  classical
  intro h0
  let ev : MvPolynomial (Fin d × Fin n × Fin n) K →ₐ[K] K :=
    aeval fun v => if v.2.1 = v.2.2 then (1 : K) else 0
  have hev : ev (imm K n d) = 0 := by rw [h0, map_zero]
  have h1 : ev (imm K n d) = 1 := by
    change (ev.mapMatrix (List.ofFn (immMatrix K n d)).prod) 0 0 = 1
    rw [map_list_prod, List.map_ofFn]
    have hmat : (ev.mapMatrix ∘ immMatrix K n d) =
        fun _ : Fin d => (1 : Matrix (Fin n) (Fin n) K) := by
      funext i
      ext a c
      simp only [Function.comp_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, immMatrix,
        Matrix.of_apply, ev, aeval_X, Matrix.one_apply]
    rw [hmat, List.ofFn_const, List.prod_replicate, one_pow, Matrix.one_apply_eq]
  exact one_ne_zero (h1.symm.trans hev)

/-- If a semantically set-multilinear formula computes `IMM_{n,d}` under a renaming `e`, then its
polynomial is set-multilinear on all `d` matrix blocks. -/
theorem IsSemSetMultilinear.isSetMultilinear_univ_of_rename_eq_imm [Nontrivial K] {N : ℕ}
    [NeZero n] {e : Fin N → Fin d × Fin n × Fin n} {F : SPFormula K N}
    (hF : F.IsSemSetMultilinear (fun v => (e v).1)) (hFP : rename e F.polynomial = imm K n d) :
    MvPolynomial.IsSetMultilinear (fun v => (e v).1) Finset.univ F.polynomial := by
  obtain ⟨S, hS⟩ := hF.exists_isSetMultilinear_polynomial
  have hsm : MvPolynomial.IsSetMultilinear Prod.fst Finset.univ (imm K n d) := by
    rw [← rename_polynomial_immFormula n, ← smProj_eq_self_iff,
      ← rename_smProj (blk := fun v => (immVarEquiv n d v).1) (blk' := Prod.fst) _ (fun _ => rfl),
      (isSetMultilinear_immFormula (K := K) n (d := d)).isSetMultilinear_polynomial.smProj_eq_self]
  have hS_eq : S = Finset.univ := by
    by_contra hneS
    have h0 : smProj (fun v => (e v).1) Finset.univ F.polynomial = 0 :=
      hS.smProj_eq_zero (Ne.symm hneS)
    have h1 : imm K n d = 0 := by
      rw [← hsm.smProj_eq_self, ← hFP,
        ← rename_smProj (blk := fun v => (e v).1) (blk' := Prod.fst) e (fun _ => rfl),
        h0, map_zero]
    exact imm_ne_zero h1
  exact hS_eq ▸ hS

/-- **Set-multilinear formula lower bound for `IMM_{n,d}` under semantic set-multilinearity**
[LimayeSrinivasanTavenas2021]: let `10 * d ≤ k`, `2 ^ k ≤ n`, and `1 ≤ Δ`. If `F` is semantically
set-multilinear (`SPFormula.IsSemSetMultilinear`) on the `d` matrix blocks of `IMM_{n,d}`, has
product-depth at most `Δ`, and computes `IMM_{n,d}` under renaming `e`, then `F` has at least
`2 ^ (k (d ^ (1 / (2 ^ Δ - 1)) / 20 - 1 / 2))` nodes. -/
theorem IsSemSetMultilinear.two_rpow_le_nodeCount_of_imm {K : Type*} [Field K] {n d N : ℕ}
    [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) {k Δ : ℕ} (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n)
    (hΔ : 1 ≤ Δ) {F : SPFormula K N} (hF : F.IsSemSetMultilinear (fun v => (e v).1))
    (hFΔ : F.productDepth ≤ Δ) (hFP : rename e F.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (2 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤ F.nodeCount := by
  obtain ⟨G, hGsm, hGp, hGn, hGd⟩ :=
    hF.exists_isSetMultilinear (hF.isSetMultilinear_univ_of_rename_eq_imm hFP)
  exact (hGsm.two_rpow_le_nodeCount_of_imm e hk hn hΔ (hGd.trans hFΔ) (hGp.symm ▸ hFP)).trans
    (by exact_mod_cast hGn)

end SPFormula

/-! ### Semantic set-multilinearity for circuits -/

namespace SPCircuit

variable {K : Type*} {N d : ℕ}

/-- A circuit `C : SPCircuit K N` is **semantically set-multilinear** with respect to `blk` when
every gate wire computes a set-multilinear polynomial on some subset of blocks
[LimayeSrinivasanTavenas2021]. -/
@[expose] def IsSemSetMultilinear [CommSemiring K] (blk : Fin N → Fin d) (C : SPCircuit K N) :
    Prop :=
  ∀ w : Wire N C.size,
    ∃ S : Finset (Fin d),
      MvPolynomial.IsSetMultilinear blk S (SPFormula.polynomial (C.program.wireFormula w))

variable [CommSemiring K] {blk : Fin N → Fin d}

/-- Every wire formula of a semantically set-multilinear circuit is semantically
set-multilinear. -/
private theorem isSemSetMultilinear_wireFormula {C : SPCircuit K N}
    (hC : C.IsSemSetMultilinear blk) :
    ∀ w : Wire N C.size, SPFormula.IsSemSetMultilinear blk (C.program.wireFormula w) := by
  intro w
  induction w using C.program.wire_induction with
  | input i =>
    rw [Program.wireFormula_input]
    exact trivial
  | gate k ih =>
    rw [Program.wireFormula_gate, C.program.gateFormula_eq_gate]
    refine ⟨?_, fun j => ih j⟩
    have hw := hC (.gate k)
    rwa [Program.wireFormula_gate, C.program.gateFormula_eq_gate] at hw

/-- Unfolding and sum-flattening a semantically set-multilinear circuit produces a semantically
set-multilinear formula. -/
theorem IsSemSetMultilinear.toSPFormula {C : SPCircuit K N} (hC : C.IsSemSetMultilinear blk) :
    C.toSPFormula.IsSemSetMultilinear blk :=
  (isSemSetMultilinear_wireFormula hC (C.outputs 0)).flatten

/-- **Set-multilinear simple-circuit lower bound for `IMM_{n,d}` over any field**
[LimayeSrinivasanTavenas2021]: let `10 * d ≤ k`, `2 ^ k ≤ n`, and `1 ≤ Δ`. Every semantically
set-multilinear simple circuit `C` of product-depth at most `Δ` computing `IMM_{n,d}` under
renaming `e` satisfies
`2 ^ (k (d ^ (1 / (2 ^ Δ - 1)) / 20 - 1 / 2)) ≤ (C.size + N + 1) ^ (2 * Δ + 1)`. -/
theorem IsSemSetMultilinear.two_rpow_le_of_imm {K : Type*} [Field K] {n d N : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) {k Δ : ℕ} (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n)
    (hΔ : 1 ≤ Δ) {C : SPCircuit K N} (hC : C.IsSimple)
    (hCsm : C.IsSemSetMultilinear (fun v => (e v).1)) (hCΔ : C.productDepth ≤ Δ)
    (hCP : rename e C.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (2 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
      (C.size + N + 1 : ℕ) ^ (2 * Δ + 1) := by
  refine (hCsm.toSPFormula.two_rpow_le_nodeCount_of_imm e hk hn hΔ
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rw [polynomial_toSPFormula, hCP])).trans ?_
  exact_mod_cast (nodeCount_toSPFormula_le hC).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

end SPCircuit

end Cslib.Circuits.Arithmetic
