/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
import CslibFrontier.Foundations.Data.MvPolynomial.PartialEval
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Tactic.TotalDegree

/-!
# The Nisan–Wigderson generator for formulas

For a polynomial `f` in `m` variables and `n` embeddings `S i : Fin m ↪ L` of its variables into
a set `L` of seed variables, the *Nisan–Wigderson generator* `nwGenerator f S` is the tuple of
polynomials `f(z|S i)`, `i < n`: `f` on the seed variables of block `i`.

**Hybrid argument.** If `f` is multilinear, any two blocks share at most `a` seed variables, and
a nonzero polynomial `C` computed by a formula of product-depth at most `Δ` vanishes at the
generator, then some nonzero polynomial `P` in `m + 1` variables, computed by a formula of
product-depth at most `Δ + 1` and with at most `C.nodeCount * (2 ^ a * (a + 1) + 2)` nodes, has
`f` as a root in its last variable (`exists_root_formula_of_generator_vanishing`). The hybrids
`H k` replace the first `k` inputs of `C` by the generator; `H 0 ≠ 0` and `H n = 0`, so
`H i ≠ 0 = H (i + 1)` for some `i`. Assigning constants to the seed variables outside block `i`
and to the inputs after `i` keeps `H i` nonzero
(`Cslib.ForMathlib.MvPolynomial.exists_aeval_sumElim_ne_zero`);
each generator polynomial `j < i` becomes a multilinear polynomial in the at most `a` variables
block `j` shares with block `i`, so a sum of at most `2 ^ a` monomials (`SPFormula.ofSparse`).
Substituting `f` for the input `i` gives `H (i + 1)` with the same constants, which is zero.

**Hitting set.** If instead `C` does not vanish at the generator, the composition has total
degree at most `C.nodeCount * d` for `f` of total degree at most `d`, so it is nonzero at a point
of the grid `{0, …, C.nodeCount * d} ^ L` (`exists_eval_nwGenerator_ne_zero`). The images of the
grid points form `generatorHittingSet`, of at most `(D + 1) ^ |L|` points.

The root of `P` is turned into a formula for `f` by a separate theorem on low-degree roots, which
this module does not use.

## Main definitions

* `Cslib.Circuits.Arithmetic.nwGenerator`: the Nisan–Wigderson generator.
* `Cslib.Circuits.Arithmetic.generatorHittingSet`: its values on a grid.

## Main results

* `Cslib.Circuits.Arithmetic.exists_hybrid_of_generator_vanishing`: the polynomial hybrid step.
* `Cslib.Circuits.Arithmetic.exists_root_formula_of_generator_vanishing`: the hybrid argument for
  constant-depth formulas.
* `Cslib.Circuits.Arithmetic.exists_mem_generatorHittingSet_of_aeval_ne_zero`,
  `Cslib.Circuits.Arithmetic.exists_eval_nwGenerator_ne_zero`,
  `Cslib.Circuits.Arithmetic.exists_mem_generatorHittingSet_eval_ne_zero`: a composition with the
  generator that is nonzero is nonzero on the grid.
* `Cslib.Circuits.Arithmetic.card_generatorHittingSet_le`: the size of the hitting set.

## References

* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]: the generator.
* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]: the hybrid argument for arithmetic circuits.
* [Z. Dvir, A. Shpilka, A. Yehudayoff, *Hardness-randomness tradeoffs for bounded depth
  arithmetic circuits*][DvirShpilkaYehudayoff2009]: the hybrid argument at bounded depth.
* [C.-N. Chou, M. Kumar, N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019], arXiv:1803.05933v1, proof of Lemma 7.1 for the hybrid step
  in the timed PIT of Theorem 2.3. Writing the restricted generator polynomials as sums of
  monomials adds one to their product-depth.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.ForMathlib.MvPolynomial

variable {K L : Type*} {m n : ℕ}

/-- The **Nisan–Wigderson generator**: the polynomial `f` on the seed variables `S i` of block
`i`, for every `i`. -/
noncomputable def nwGenerator [CommSemiring K] (f : MvPolynomial (Fin m) K)
    (S : Fin n → (Fin m ↪ L)) : Fin n → MvPolynomial L K :=
  fun i => rename (S i) f

/-- The generator polynomial of block `i` is `f` renamed along `S i`. -/
@[simp] theorem nwGenerator_apply [CommSemiring K] (f : MvPolynomial (Fin m) K)
    (S : Fin n → (Fin m ↪ L)) (i : Fin n) : nwGenerator f S i = rename (S i) f :=
  rfl

/-! ### The hybrid argument -/

section Hybrid

/-- The input `j` of the hybrid `k`: the generator polynomial of block `j` if `j < k`, the
variable `x_j` otherwise. -/
private noncomputable def hybridInput [CommSemiring K] (f : MvPolynomial (Fin m) K)
    (S : Fin n → (Fin m ↪ L)) (k : ℕ) (j : Fin n) : MvPolynomial (L ⊕ Fin n) K :=
  if (j : ℕ) < k then rename Sum.inl (nwGenerator f S j) else X (Sum.inr j)

/-- The variables kept at the hybrid step `i`: the seed variable `S i k` goes to the variable
`k`, the input `x_i` to the last variable, and every other variable to itself in the left
summand, where it receives a constant. -/
private noncomputable def freeVar (S : Fin n → (Fin m ↪ L)) (i : Fin n) :
    L ⊕ Fin n → (L ⊕ Fin n) ⊕ Fin (m + 1)
  | .inl l => Function.extend (S i) (fun k => .inr k.castSucc) (fun l => .inl (.inl l)) l
  | .inr j => if j = i then .inr (Fin.last m) else .inl (.inr j)

private theorem injective_freeVar (S : Fin n → (Fin m ↪ L)) (i : Fin n) :
    Function.Injective (freeVar S i) := by
  refine Function.LeftInverse.injective
    (g := Sum.elim id (Fin.lastCases (.inr i) fun k => .inl (S i k))) ?_
  rintro (l | j)
  · rcases Classical.em (∃ k, S i k = l) with ⟨k, rfl⟩ | hl
    · simp [freeVar, (S i).injective.extend_apply]
    · simp [freeVar, Function.extend_apply' _ _ _ hl]
  · by_cases hj : j = i <;> simp [freeVar, hj]

/-- The specialization at the hybrid step `i` with the constants `v`. -/
private noncomputable def specialize [CommSemiring K] (S : Fin n → (Fin m ↪ L)) (i : Fin n)
    (v : L ⊕ Fin n → K) : L ⊕ Fin n → MvPolynomial (Fin (m + 1)) K :=
  Sum.elim (fun a => C (v a)) X ∘ freeVar S i

section

variable [CommSemiring K] {S : Fin n → (Fin m ↪ L)} {i : Fin n} {v : L ⊕ Fin n → K}

end

/-- A polynomial that is a variable or a constant has a sum of monomials of at most three
nodes. -/
private theorem nodeCount_ofSparse_X_or_C_le [CommSemiring K] [Nontrivial K]
    {q : MvPolynomial (Fin (m + 1)) K} (hq : (∃ x, q = X x) ∨ ∃ c, q = C c) :
    (SPFormula.ofSparse q).nodeCount ≤ 3 := by
  refine (SPFormula.nodeCount_ofSparse_le q).trans ?_
  rcases hq with ⟨x, rfl⟩ | ⟨c, rfl⟩
  · simp [support_X, totalDegree_X]
  · have := (card_le_card
      (support_monomial_subset (s := (0 : Fin (m + 1) →₀ ℕ)) (a := c))).trans_eq (card_singleton _)
    rw [totalDegree_C, C_apply]; omega

private theorem hybrid_input_spec [CommSemiring K] [DecidableEq L]
    {f : MvPolynomial (Fin m) K} (hmul : ∀ k, f.degreeOf k ≤ 1)
    {S : Fin n → (Fin m ↪ L)} {a : ℕ}
    (hS : ∀ i j, i ≠ j → #(univ.map (S i) ∩ univ.map (S j)) ≤ a)
    (i' : Fin n) (v : L ⊕ Fin n → K) (j : Fin n) :
    let G := aeval (specialize S i' v) (hybridInput f S i' j)
    G.totalDegree ≤ f.totalDegree + 1 ∧
      ((#G.support ≤ 2 ^ a ∧ G.totalDegree ≤ a) ∨ (∃ x, G = X x) ∨ ∃ c, G = C c) := by
  classical
  set ψ := specialize S i' v with hψ
  intro G
  by_cases hj : (j : ℕ) < i'
  · have hji : j ≠ i' := fun h => by simp [h] at hj
    set A : Finset (Fin m) := univ.filter fun k => ∃ k', S i' k' = S j k with hA
    have hcard : #A ≤ a := by
      rw [← card_map (S j)]
      refine (card_le_card fun l hl => ?_).trans (hS i' j hji.symm)
      obtain ⟨k, hk, rfl⟩ := mem_map.1 hl
      obtain ⟨k', hk'⟩ := (mem_filter.1 hk).2
      exact mem_inter.2 ⟨mem_map.2 ⟨k', mem_univ _, hk'⟩, mem_map_of_mem _ (mem_univ _)⟩
    have hAX : ∀ k ∈ A, ∃ x, ψ (.inl (S j k)) = X x := fun k hk => by
      obtain ⟨k', hk'⟩ := (mem_filter.1 hk).2
      exact ⟨k'.castSucc, by simp [← hk', hψ, specialize, freeVar, (S i').injective.extend_apply]⟩
    have hAC : ∀ k ∉ A, ∃ c, ψ (.inl (S j k)) = MvPolynomial.C c := fun k hk =>
      ⟨v (.inl (S j k)), by
        simp [hψ, specialize, freeVar, Function.extend_apply' _ _ _ (by simpa [hA] using hk)]⟩
    have hg : G = aeval (fun k => ψ (.inl (S j k))) f := by
      simp [G, hybridInput, hj, aeval_rename, Function.comp_def, hψ]
    have hdeg1 : G.totalDegree ≤ f.totalDegree + 1 := by
      have hψk (k : Fin m) : (ψ (.inl (S j k))).totalDegree ≤ 1 := by
        by_cases hk : k ∈ A
        · obtain ⟨x, hx⟩ := hAX k hk
          total_degree [hx]
        · obtain ⟨c, hc⟩ := hAC k hk
          total_degree [hc]
      total_degree [hg]
    refine ⟨hdeg1, .inl ?_⟩
    rw [hg]
    exact ⟨(card_support_aeval_le_of_degreeOf_le_one hmul hAX hAC).trans
      (Nat.pow_le_pow_right two_pos hcard),
      (totalDegree_aeval_le_card_of_degreeOf_le_one hmul hAX hAC).trans hcard⟩
  · have hg : G = ψ (.inr j) := by simp [G, hybridInput, hj, hψ]
    by_cases hji : j = i'
    · have hx : G = X (Fin.last m) := by simp [hg, hji, hψ, specialize, freeVar]
      exact ⟨hx ▸ (totalDegree_X_le _).trans (Nat.le_add_left 1 _), .inr (.inl ⟨Fin.last m, hx⟩)⟩
    · have hc : G = C (v (.inr j)) := by simp [hg, hψ, specialize, freeVar, hji]
      exact ⟨by rw [hc, totalDegree_C]; exact Nat.zero_le _, .inr (.inr ⟨v (.inr j), hc⟩)⟩

/-- **The Nisan–Wigderson hybrid step for multivariate polynomials**
([KabanetsImpagliazzo2004]; [ChouKumarSolomon2019]). If `f` is multilinear, any two blocks share at
most `a` seed variables, and a nonzero polynomial `P` in `n` variables vanishes at the generator,
then there are `n` polynomials `G j` in `m + 1` variables such that `aeval G P` is nonzero,
vanishes when `f` is substituted for its last variable, and every `G j` has total degree at most
`f.totalDegree + 1` and either has at most `2 ^ a` monomials of total degree at most `a`, or is a
single variable or constant. -/
theorem exists_hybrid_of_generator_vanishing [Field K] [Infinite K] [DecidableEq L]
    {f : MvPolynomial (Fin m) K} (hmul : ∀ i, f.degreeOf i ≤ 1)
    {S : Fin n → (Fin m ↪ L)} {a : ℕ}
    (hS : ∀ i j, i ≠ j → #(univ.map (S i) ∩ univ.map (S j)) ≤ a)
    {P : MvPolynomial (Fin n) K} (hP : P ≠ 0)
    (hvan : aeval (nwGenerator f S) P = 0) :
    ∃ G : Fin n → MvPolynomial (Fin (m + 1)) K,
      aeval G P ≠ 0 ∧
      aeval (Fin.lastCases f X) (aeval G P) = 0 ∧
      ∀ j : Fin n, (G j).totalDegree ≤ f.totalDegree + 1 ∧
        ((#(G j).support ≤ 2 ^ a ∧ (G j).totalDegree ≤ a) ∨
          (∃ x, G j = X x) ∨ ∃ c, G j = C c) := by
  classical
  set H : ℕ → MvPolynomial (L ⊕ Fin n) K := fun k => aeval (hybridInput f S k) P with hH
  have H0 : H 0 ≠ 0 := by
    have h0 : hybridInput f S 0 = X ∘ Sum.inr := funext fun j => by simp [hybridInput]
    simpa only [hH, h0, ← rename_eq_aeval] using
      (map_ne_zero_iff _ (rename_injective _ Sum.inr_injective)).2 hP
  have Hn : H n = 0 := by
    have hn : hybridInput f S n = fun j => rename Sum.inl (nwGenerator f S j) :=
      funext fun j => by simp [hybridInput]
    simp only [hH, hn, ← comp_aeval_apply, hvan, map_zero]
  obtain ⟨i, -, hi, hHi, hHi1⟩ :=
    Nat.exists_and_not_succ (P := fun k => H k ≠ 0) (Nat.zero_le n) H0 (not_not.mpr Hn)
  set i' : Fin n := ⟨i, hi⟩ with hi'
  obtain ⟨v, hv⟩ := exists_aeval_sumElim_ne_zero
    ((map_ne_zero_iff _ (rename_injective _ (injective_freeVar S i'))).2 hHi)
  rw [aeval_rename] at hv
  change aeval (specialize S i' v) (H i) ≠ 0 at hv
  set ψ := specialize S i' v with hψ
  set G : Fin n → MvPolynomial (Fin (m + 1)) K :=
    fun j => aeval ψ (hybridInput f S i j) with hG
  have hQ : aeval G P = aeval ψ (H i) := by
    simp only [hG, hH, comp_aeval_apply]
  refine ⟨G, hQ ▸ hv, ?_, fun j => hybrid_input_spec hmul hS i' v j⟩
  have key (j : Fin n) : aeval (Fin.lastCases f X) (aeval ψ (hybridInput f S i j)) =
      aeval (Fin.lastCases f X) (aeval ψ (hybridInput f S (i + 1) j)) := by
    by_cases hji : j = i'
    · rw [hji]
      simp [hybridInput, hi', aeval_rename, Function.comp_def, hψ, specialize, freeVar,
        (S ⟨i, hi⟩).injective.extend_apply, comp_aeval_apply, aeval_X_left_apply]
    · have hne : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
      simp only [hybridInput, show (j : ℕ) < i ↔ (j : ℕ) < i + 1 by omega]
  have hsub (k : ℕ) : aeval (Fin.lastCases f X) (aeval ψ (H k)) = aeval
      (fun j => aeval (Fin.lastCases f X) (aeval ψ (hybridInput f S k j))) P := by
    simp only [hH, comp_aeval_apply]
  rw [hQ, hsub, funext key, ← hsub, not_not.mp hHi1, map_zero, map_zero]

/-- The root-producing step of the hybrid argument in the proof of
[ChouKumarSolomon2019, Lemma 7.1], using [KabanetsImpagliazzo2004]. If
`f` is multilinear, any two blocks share at most `a` seed variables, and a nonzero polynomial
computed by a formula `C` of product-depth at most `Δ` vanishes at the generator, then a nonzero
polynomial in `m + 1` variables, computed by a formula of product-depth at most `Δ + 1` and with
at most `C.nodeCount * (2 ^ a * (a + 1) + 2)` nodes, vanishes when `f` is substituted for its
last variable. -/
theorem exists_root_formula_of_generator_vanishing [Field K] [Infinite K] [DecidableEq L]
    {f : MvPolynomial (Fin m) K} (hmul : ∀ i, f.degreeOf i ≤ 1)
    {S : Fin n → (Fin m ↪ L)} {a : ℕ}
    (hS : ∀ i j, i ≠ j → #(univ.map (S i) ∩ univ.map (S j)) ≤ a)
    {C : SPFormula K n} {Δ : ℕ} (hΔ : C.productDepth ≤ Δ) (hC : C.polynomial ≠ 0)
    (hvan : aeval (nwGenerator f S) C.polynomial = 0) :
    ∃ F : SPFormula K (m + 1), F.productDepth ≤ Δ + 1 ∧
      F.nodeCount ≤ C.nodeCount * (2 ^ a * (a + 1) + 2) ∧
      F.polynomial ≠ 0 ∧ aeval (Fin.lastCases f X) F.polynomial = 0 := by
  classical
  obtain ⟨G, hne, hroot, hG⟩ := exists_hybrid_of_generator_vanishing hmul hS hC hvan
  set F : Fin n → SPFormula K (m + 1) := fun j => SPFormula.ofSparse (G j) with hF
  have hpoly : (SPFormula.substFormula F C).polynomial = aeval G C.polynomial := by
    simp [SPFormula.polynomial_substFormula, hF]
  refine ⟨SPFormula.substFormula F C, ?_, ?_, hpoly ▸ hne, hpoly ▸ hroot⟩
  · exact (SPFormula.productDepth_substFormula_le
      (fun j => SPFormula.productDepth_ofSparse_le _) C).trans (Nat.add_le_add_right hΔ 1)
  · refine SPFormula.nodeCount_substFormula_le (fun j => ?_) (by omega) C
    rcases (hG j).2 with ⟨h1, h2⟩ | hXC
    · have := Nat.mul_le_mul h1 (Nat.add_le_add_right h2 1)
      exact (SPFormula.nodeCount_ofSparse_le (G j)).trans (by omega)
    · have : 1 ≤ 2 ^ a * (a + 1) := Nat.mul_pos (Nat.two_pow_pos a) (Nat.succ_pos a)
      exact (nodeCount_ofSparse_X_or_C_le hXC).trans (by omega)

end Hybrid

/-! ### The hitting set -/

section Grid

/-- **A polynomial composition with the generator that is nonzero is nonzero on a grid.** If `f`
has total degree at most `e`, `P` has total degree at most `d`, and `P` composed with the
generator is nonzero, it is nonzero at a point of `{0, …, d * e} ^ L`. -/
theorem exists_eval_nwGenerator_ne_zero_of_totalDegree_le [Field K] [CharZero K] [Finite L]
    {f : MvPolynomial (Fin m) K} {S : Fin n → (Fin m ↪ L)} {d e : ℕ} (he : f.totalDegree ≤ e)
    {P : MvPolynomial (Fin n) K} (hd : P.totalDegree ≤ d) (hP : aeval (nwGenerator f S) P ≠ 0) :
    ∃ z : L → K, (∀ l, ∃ k ≤ d * e, z l = k) ∧
      eval (fun i => eval z (nwGenerator f S i)) P ≠ 0 := by
  classical
  set grid := (range (d * e + 1)).image (Nat.cast : ℕ → K)
  have hdeg : (aeval (nwGenerator f S) P).totalDegree < #grid := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range, Nat.lt_succ_iff]
    total_degree [show nwGenerator f S = fun i => rename (S i) f from rfl]
  obtain ⟨z, hz, hne⟩ :=
    Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hP hdeg
  refine ⟨z, fun l => ?_, ?_⟩
  · obtain ⟨k, hk, hzk⟩ := mem_image.1 (hz l)
    exact ⟨k, Nat.lt_succ_iff.1 (mem_range.1 hk), hzk.symm⟩
  · rwa [← aeval_eq_eval, comp_aeval_apply] at hne

/-- **A composition with the generator that is nonzero is nonzero on a grid.** If `f` has total
degree at most `d` and the composition of the polynomial of `C` with the generator is nonzero,
it is nonzero at a point of `{0, …, C.nodeCount * d} ^ L`. -/
theorem exists_eval_nwGenerator_ne_zero [Field K] [CharZero K] [Finite L]
    {f : MvPolynomial (Fin m) K} {S : Fin n → (Fin m ↪ L)} {d : ℕ} (hd : f.totalDegree ≤ d)
    {C : SPFormula K n} (hC : aeval (nwGenerator f S) C.polynomial ≠ 0) :
    ∃ z : L → K, (∀ l, ∃ k ≤ C.nodeCount * d, z l = k) ∧
      eval (fun i => eval z (nwGenerator f S i)) C.polynomial ≠ 0 :=
  exists_eval_nwGenerator_ne_zero_of_totalDegree_le hd C.totalDegree_polynomial_le_nodeCount hC

open Classical in
/-- The **hitting set of the generator**: its values at the points of the grid `{0, …, D} ^ L`. -/
noncomputable def generatorHittingSet [CommRing K] [Fintype L] [DecidableEq L]
    (f : MvPolynomial (Fin m) K) (S : Fin n → (Fin m ↪ L)) (D : ℕ) : Finset (Fin n → K) :=
  (Fintype.piFinset fun _ : L => (range (D + 1)).image (Nat.cast : ℕ → K)).image
    fun z i => eval z (nwGenerator f S i)

/-- The hitting set of the generator has at most `(D + 1) ^ |L|` points. -/
theorem card_generatorHittingSet_le [CommRing K] [Fintype L] [DecidableEq L]
    (f : MvPolynomial (Fin m) K) (S : Fin n → (Fin m ↪ L)) (D : ℕ) :
    #(generatorHittingSet f S D) ≤ (D + 1) ^ Fintype.card L := by
  classical
  refine card_image_le.trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ]
  exact Nat.pow_le_pow_left (card_image_le.trans (card_range _).le) _

/-- **The generator hits nonvanishing polynomial compositions.** If `f` has total degree at most
`e`, `P` has total degree at most `d`, and `P` composed with the generator is nonzero, then `P`
is nonzero at a point of `generatorHittingSet f S (d * e)`. -/
theorem exists_mem_generatorHittingSet_of_aeval_ne_zero [Field K] [CharZero K] [Fintype L]
    [DecidableEq L] {f : MvPolynomial (Fin m) K} {S : Fin n → (Fin m ↪ L)} {d e : ℕ}
    (he : f.totalDegree ≤ e) {P : MvPolynomial (Fin n) K} (hd : P.totalDegree ≤ d)
    (hP : aeval (nwGenerator f S) P ≠ 0) :
    ∃ x ∈ generatorHittingSet f S (d * e), eval x P ≠ 0 := by
  classical
  obtain ⟨z, hz, hne⟩ := exists_eval_nwGenerator_ne_zero_of_totalDegree_le he hd hP
  refine ⟨_, mem_image.2 ⟨z, Fintype.mem_piFinset.2 fun l => ?_, rfl⟩, hne⟩
  obtain ⟨k, hk, hzk⟩ := hz l
  exact mem_image.2 ⟨k, mem_range.2 (Nat.lt_succ_of_le hk), hzk.symm⟩

/-- **The generator hits nonvanishing compositions.** If `f` has total degree at most `d` and
the composition of the polynomial of `C` with the generator is nonzero, the polynomial of `C` is
nonzero at a point of `generatorHittingSet f S (C.nodeCount * d)`. -/
theorem exists_mem_generatorHittingSet_eval_ne_zero [Field K] [CharZero K] [Fintype L]
    [DecidableEq L] {f : MvPolynomial (Fin m) K} {S : Fin n → (Fin m ↪ L)} {d : ℕ}
    (hd : f.totalDegree ≤ d) {C : SPFormula K n}
    (hC : aeval (nwGenerator f S) C.polynomial ≠ 0) :
    ∃ x ∈ generatorHittingSet f S (C.nodeCount * d), eval x C.polynomial ≠ 0 :=
  exists_mem_generatorHittingSet_of_aeval_ne_zero hd C.totalDegree_polynomial_le_nodeCount hC

end Grid

end Cslib.Circuits.Arithmetic
