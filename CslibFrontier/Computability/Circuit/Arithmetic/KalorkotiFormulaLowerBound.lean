/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Kalorkoti's `Ω(n³)` arithmetic formula lower bound for determinant and permanent

This module proves Kalorkoti's unconditional `Ω(n³)` variable-leaf lower bound for division-free
arithmetic formulas computing the `n × n` determinant `(genericMatrix K n).det` or permanent
`(genericMatrix K n).permanent` over **every field `K`** (of arbitrary characteristic, including
characteristic `2`) [Kalorkoti][Kalorkoti1985]:

* `Cslib.Circuits.Arithmetic.kalorkoti_det_leafSize_ge`:
  `n * (n - 1) ^ 2 ≤ 2 * F.leafSize` for every arithmetic formula `F` computing `det_n`.
* `Cslib.Circuits.Arithmetic.kalorkoti_perm_leafSize_ge`:
  `n * (n - 1) ^ 2 ≤ 2 * F.leafSize` for every arithmetic formula `F` computing `perm_n`.

## Proof

1. **Formula-contraction generator bound (`kalorkoti_exists_generators`):** Given any variable
   subset `V : Finset (Fin m)` and any `K`-algebra evaluation of the remaining variables into a
   field `E`, structural induction on an arithmetic formula `F` with `k = F.leafSizeIn V ≥ 1`
   produces `a, b ∈ E`, a finite set `S ⊆ E` of size at most `2 * k - 2`, and a polynomial `P` in
   the `V`-variables with all coefficients in `IntermediateField.adjoin K S` such that the
   partially evaluated formula equals `C a * P + C b`. Thus every coefficient of the formula in
   the `V`-variables lies in a subfield of `E` generated over `K` by at most `2 * k` elements.
2. **All-characteristic quadratic algebraicity on the main diagonal:** Specializing the `n - 1`
   first-row off-diagonal variables `X_{0, j} ↦ 1` (`j ≠ 0`) works inside
   `E = FractionRing (MvPolynomial Y K)` over the `(n - 1)²` remaining off-diagonal indeterminates
   `Y = {(i, j) | i ≠ j ∧ i ≠ 0}` (with no denominator-vanishing issues). The `2`-cycle minors give
   `± X_{j, 0}` and `± X_{i, j} X_{j, i}`, and the `3`-cycle minors (which are even permutations in
   both `det` and `perm`) give `X_{i, j} X_{j, 0} + X_{j, i} X_{i, 0}`. Hence
   `u = X_{i, j} X_{j, 0}` and `v = X_{j, i} X_{i, 0}` satisfy the monic degree-`2` equation
   `T² - q_{i, j} T + p_{i, j} p_{0, i} p_{0, j} = 0` over the coefficient subfield in **every
   characteristic** (zero Jacobian criterion needed). Thus `E` is algebraic over the
   `≤ 2 * F.leafSizeIn V₀`-generated subfield, yielding `(n - 1)² ≤ 2 * F.leafSizeIn V₀`.
3. **Cyclic diagonal partition:** Renaming columns by `j ↦ j + c` transfers the main-diagonal
   lower bound to all `n` pairwise disjoint cyclic diagonals `V_c = {(r, r + c)}`, and
   `Formula.sum_leafSizeIn_le_leafSize` yields `n * (n - 1)² ≤ 2 * F.leafSize`.

## Scope

This module proves Kalorkoti's `Ω(n³)` lower bound for division-free arithmetic formulas over
`Cslib.Circuits.arithSignature K` (binary `+`, `*`, and field constants in `K`) measured by
`Cslib.Circuits.Formula.leafSize` over every field `K`. Rational formulas with division gates (the
full model of [Kalorkoti][Kalorkoti1985], which incurs a constant factor `3` per edge instead of
`2`) are outside `arithSignature K` and left to future work.

## Main results

* `Cslib.Circuits.Arithmetic.kalorkoti_exists_generators`: formula-contraction subfield generator
  bound (`≤ 2 * F.leafSizeIn V` generators for all coefficients in a variable block `V`).
* `Cslib.Circuits.Arithmetic.kalorkoti_weightedMatrixPoly_leafSize_ge`: unified `Ω(n³)` lower bound
  for any multiplicative character-weighted matrix polynomial `∑ σ, χ(σ) ∏ r, X_{r, σ r}`.
* `Cslib.Circuits.Arithmetic.kalorkoti_det_leafSize_ge`:
  `n * (n - 1) ^ 2 ≤ 2 * F.leafSize` for `(genericMatrix K n).det` over every field `K`.
* `Cslib.Circuits.Arithmetic.kalorkoti_perm_leafSize_ge`:
  `n * (n - 1) ^ 2 ≤ 2 * F.leafSize` for `(genericMatrix K n).permanent` over every field `K`.

## References

* [K. A. Kalorkoti, *A Lower Bound for the Formula Size of Rational Functions*][Kalorkoti1985]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset

universe u

section FormulaContraction

variable {K : Type u} [Field K] {E : Type*} [Field E] [Algebra K E] {m : ℕ}

/-- Partially evaluate a variable into `MvPolynomial {i : Fin m // i ∈ V} E`: variables in `V`
stay formal indeterminates, while variables outside `V` are evaluated by `env : Fin m → E`. -/
private noncomputable def splitAssign (V : Finset (Fin m)) (env : Fin m → E) (i : Fin m) :
    MvPolynomial {j : Fin m // j ∈ V} E :=
  if hi : i ∈ V then X ⟨i, hi⟩ else C (env i)

/-- Applying a `K`-algebra homomorphism `φ` commutes with evaluating an arithmetic formula. -/
private theorem map_eval_arithFormula {R : Type*} [CommRing R] [Algebra K R]
    (φ : MvPolynomial (Fin m) K →ₐ[K] R) (F : Formula (arithSignature K) m) :
    φ (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)) X) =
      F.eval (arithInterpretationWith K (algebraMap K R)) (fun i => φ (X i)) :=
  F.map_eval ⟨φ, fun op _ => by
    cases op <;> simp [arithInterpretationWith, -algebraMap_eq, C_eq_algebraMap]⟩ X

private theorem eval_splitAssign_eq_aeval (V : Finset (Fin m)) (env : Fin m → E)
    (F : Formula (arithSignature K) m) :
    aeval (splitAssign V env)
        (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)) X) =
      F.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) := by
  have halg : (algebraMap K (MvPolynomial {j : Fin m // j ∈ V} E) : K → _) =
      C ∘ algebraMap K E := funext fun c => by
    simp [IsScalarTower.algebraMap_apply K E (MvPolynomial {j : Fin m // j ∈ V} E)]
  simpa only [aeval_X, halg] using
    map_eval_arithFormula (R := MvPolynomial {j : Fin m // j ∈ V} E) (aeval (splitAssign V env)) F

/-- Subring of `MvPolynomial {j : Fin m // j ∈ V} E` whose coefficients lie in `adjoin K S`. -/
private noncomputable abbrev genSubring (V : Finset (Fin m)) (S : Finset E) :
    Subring (MvPolynomial {j : Fin m // j ∈ V} E) :=
  (map (algebraMap (IntermediateField.adjoin K (S : Set E)) E)).range

/-- Affine generator representation of a partially evaluated formula on `V` with leaf count `k`:
`P = C a * Q + C b` with `Q` having coefficients in `adjoin K S` for `S.card ≤ 2 * k - 2`, and
`a = 0` when `k = 0`. -/
private def HasAffRep (V : Finset (Fin m)) (k : ℕ)
    (P : MvPolynomial {j : Fin m // j ∈ V} E) : Prop :=
  ∃ (a b : E) (S : Finset E) (Q : MvPolynomial {j : Fin m // j ∈ V} E),
    (k = 0 → a = 0) ∧ S.card ≤ 2 * k - 2 ∧ Q ∈ genSubring (K := K) V S ∧ P = C a * Q + C b

/-- Structural-induction core of Kalorkoti's formula-contraction lemma: every formula evaluates
under `splitAssign V env` to `C a * P + C b` where `P` has all coefficients in
`IntermediateField.adjoin K S` for a finite set `S` of size `≤ 2 * F.leafSizeIn V - 2`, and
`a = 0` when `F.leafSizeIn V = 0`. -/
private theorem kalorkoti_rep (V : Finset (Fin m)) (env : Fin m → E)
    (F : Formula (arithSignature K) m) :
    HasAffRep (K := K) V (F.leafSizeIn V)
      (F.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env)) := by
  classical
  have hmono {S T : Finset E} (h : S ⊆ T) {Q} (hQ : Q ∈ genSubring (K := K) V S) :
      Q ∈ genSubring (K := K) V T :=
    let ⟨Q₀, hQ₀⟩ := hQ
    ⟨map (IntermediateField.inclusion (IntermediateField.adjoin.mono K _ _
      (Finset.coe_subset.mpr h))).toRingHom Q₀, (MvPolynomial.map_map ..).trans hQ₀⟩
  have hC {S : Finset E} {c : E} (hc : c ∈ S) :
      (C c : MvPolynomial _ E) ∈ genSubring (K := K) V S :=
    ⟨C ⟨c, IntermediateField.subset_adjoin K (S : Set E) (Finset.mem_coe.mpr hc)⟩, map_C _ _⟩
  induction F with
  | input i =>
    by_cases hi : i ∈ V
    · exact ⟨1, 0, ∅, X ⟨i, hi⟩, by simp [hi], by simp, ⟨X ⟨i, hi⟩, map_X _ _⟩,
        by simp [splitAssign, hi]⟩
    · exact ⟨0, env i, ∅, 0, fun _ => rfl, by simp, zero_mem _, by simp [splitAssign, hi]⟩
  | gate op args ih =>
    cases op with
    | const c =>
      exact ⟨0, algebraMap K E c, ∅, 0, fun _ => rfl, by simp, zero_mem _,
        by simp [arithInterpretationWith]⟩
    | add =>
      obtain ⟨a₀, b₀, S₀, P₀, hz₀, hS₀, hP₀, hE₀⟩ := ih 0
      obtain ⟨a₁, b₁, S₁, P₁, hz₁, hS₁, hP₁, hE₁⟩ := ih 1
      simp only [Formula.leafSizeIn_gate, Fin.sum_univ_two, Formula.eval_gate,
        arithInterpretationWith, hE₀, hE₁]
      rcases eq_or_ne a₀ 0 with rfl | ha₀
      · exact ⟨a₁, b₀ + b₁, S₁, P₁, fun _ => hz₁ (by omega), by omega, hP₁,
          by simp [add_left_comm]⟩
      · rcases eq_or_ne a₁ 0 with rfl | ha₁
        · exact ⟨a₀, b₀ + b₁, S₀, P₀, fun _ => hz₀ (by omega), by omega, hP₀, by simp [add_assoc]⟩
        · have ⟨_, _⟩ : 0 < (args 0).leafSizeIn V ∧ 0 < (args 1).leafSizeIn V :=
            ⟨Nat.pos_of_ne_zero (mt hz₀ ha₀), Nat.pos_of_ne_zero (mt hz₁ ha₁)⟩
          set S := insert (a₁ / a₀) (S₀ ∪ S₁)
          refine ⟨a₀, b₀ + b₁, S, P₀ + C (a₁ / a₀) * P₁, fun _ => by omega, by finset_card,
            add_mem (hmono (fun _ h => by simp [S, h]) hP₀)
              (mul_mem (hC (by simp [S])) (hmono (fun _ h => by simp [S, h]) hP₁)), ?_⟩
          rw [mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ ha₀, map_add, add_add_add_comm]
    | mul =>
      obtain ⟨a₀, b₀, S₀, P₀, hz₀, hS₀, hP₀, hE₀⟩ := ih 0
      obtain ⟨a₁, b₁, S₁, P₁, hz₁, hS₁, hP₁, hE₁⟩ := ih 1
      simp only [Formula.leafSizeIn_gate, Fin.sum_univ_two, Formula.eval_gate,
        arithInterpretationWith, hE₀, hE₁]
      rcases eq_or_ne a₀ 0 with rfl | ha₀
      · exact ⟨b₀ * a₁, b₀ * b₁, S₁, P₁, fun _ => by simp [hz₁ (by omega)], by omega, hP₁,
          by rw [map_zero, zero_mul, zero_add, mul_add, ← mul_assoc, ← map_mul, ← map_mul]⟩
      · rcases eq_or_ne a₁ 0 with rfl | ha₁
        · exact ⟨a₀ * b₁, b₀ * b₁, S₀, P₀, fun _ => by simp [hz₀ (by omega)], by omega, hP₀,
            by rw [map_zero, zero_mul, zero_add, add_mul, mul_right_comm, ← map_mul, ← map_mul]⟩
        · have ⟨_, _⟩ : 0 < (args 0).leafSizeIn V ∧ 0 < (args 1).leafSizeIn V :=
            ⟨Nat.pos_of_ne_zero (mt hz₀ ha₀), Nat.pos_of_ne_zero (mt hz₁ ha₁)⟩
          set S := insert (b₀ / a₀) (insert (b₁ / a₁) (S₀ ∪ S₁))
          refine ⟨a₀ * a₁, 0, S, (P₀ + C (b₀ / a₀)) * (P₁ + C (b₁ / a₁)),
            fun _ => by omega, by finset_card,
            mul_mem (add_mem (hmono (fun _ h => by simp [S, h]) hP₀) (hC (by simp [S])))
              (add_mem (hmono (fun _ h => by simp [S, h]) hP₁) (hC (by simp [S]))), ?_⟩
          conv_rhs => rw [map_zero, add_zero, map_mul, mul_mul_mul_comm, mul_add, mul_add,
            ← map_mul, ← map_mul, mul_div_cancel₀ _ ha₀, mul_div_cancel₀ _ ha₁]

/-- **Kalorkoti's formula-contraction generator bound** [Kalorkoti][Kalorkoti1985]:
given any arithmetic formula `F` over a field `K` computing a polynomial `f`, any variable block
`V : Finset (Fin m)` with `0 < F.leafSizeIn V`, and any evaluation `env : Fin m → E` of the
variables outside `V` into an extension field `E / K`, there exists a finite set `G ⊆ E` of at
most `2 * F.leafSizeIn V` generators such that every coefficient of the partially evaluated
polynomial lies in `IntermediateField.adjoin K G`. -/
theorem kalorkoti_exists_generators (V : Finset (Fin m)) (env : Fin m → E)
    {F : Formula (arithSignature K) m} (hpos : 0 < F.leafSizeIn V) :
    ∃ G : Finset E, G.card ≤ 2 * F.leafSizeIn V ∧
      ∀ d : {j : Fin m // j ∈ V} →₀ ℕ,
        (aeval (fun i => if hi : i ∈ V then (X ⟨i, hi⟩ : MvPolynomial {j : Fin m // j ∈ V} E)
            else C (env i))
          (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)) X)).coeff d ∈
          IntermediateField.adjoin K (G : Set E) := by
  classical
  obtain ⟨a, b, S, _, -, hS, ⟨P₀, rfl⟩, hE⟩ := kalorkoti_rep V env F
  set G := insert a (insert b S)
  refine ⟨G, by finset_card, fun d => ?_⟩
  change (aeval (splitAssign V env) _).coeff d ∈ _
  rw [eval_splitAssign_eq_aeval, hE, AddMonoidAlgebra.coeff_add, add_apply, coeff_C_mul,
    coeff_map, coeff_C]
  refine add_mem (mul_mem (IntermediateField.subset_adjoin K _ (by simp [G]))
    (IntermediateField.adjoin.mono K _ _ (fun _ h => by simp [G, h]) (P₀.coeff d).property)) ?_
  split_ifs
  · exact IntermediateField.subset_adjoin K _ (by simp [G])
  · exact zero_mem _

end FormulaContraction

section MatrixLowerBounds

variable {K : Type u} [Field K]

/-- Multiplicative character-weighted matrix polynomial `∑ σ, χ(σ) * ∏ r, X_{r, σ r}` over `K`.
Specializing `χ = Equiv.Perm.sign` gives `(genericMatrix K n).det`; specializing `χ = 1` gives
`(genericMatrix K n).permanent`. -/
private noncomputable def weightedMatrixPoly (K : Type u) [CommRing K] (n : ℕ)
    (χ : Equiv.Perm (Fin n) →* K) : MvPolynomial (Fin (n * n)) K :=
  ∑ σ : Equiv.Perm (Fin n), C (χ σ) * ∏ r : Fin n, X (finProdFinEquiv (r, σ r))

/-- Cyclic diagonal `c` of the `n × n` matrix: `{(r, r + c) | r : Fin n}`. -/
private def cyclicDiag (n : ℕ) (c : Fin n) : Finset (Fin (n * n)) :=
  Finset.univ.image fun r : Fin n => finProdFinEquiv (r, r + c)

private theorem mem_cyclicDiag_iff {n : ℕ} {c r j : Fin n} :
    finProdFinEquiv (r, j) ∈ cyclicDiag n c ↔ j = r + c := by
  simp [cyclicDiag, eq_comm]

private theorem pairwiseDisjoint_cyclicDiag (n : ℕ) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (cyclicDiag n) :=
  fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => by
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1
    exact hne (add_left_cancel (mem_cyclicDiag_iff.mp h2))

/-- Column-shift renaming on `Fin (n * n)` sending `(r, j)` to `(r, j + c)`. -/
private def colShiftEquiv (n : ℕ) [NeZero n] (c : Fin n) : Fin (n * n) ≃ Fin (n * n) :=
  (finProdFinEquiv.symm.trans ((Equiv.refl (Fin n)).prodCongr (Equiv.addRight c))).trans
    finProdFinEquiv

private theorem colShiftEquiv_apply (n : ℕ) [NeZero n] (c r j : Fin n) :
    colShiftEquiv n c (finProdFinEquiv (r, j)) = finProdFinEquiv (r, j + c) := by
  simp [colShiftEquiv]

private theorem rename_weightedMatrixPoly_colShift (n : ℕ) [NeZero n]
    (χ : Equiv.Perm (Fin n) →* K) (c : Fin n) :
    rename (colShiftEquiv n (-c)) (weightedMatrixPoly K n χ) =
      C (χ (Equiv.addRight c)) * weightedMatrixPoly K n χ := by
  rw [weightedMatrixPoly, map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.addRight (-c))) _ _ fun σ => ?_
  rw [map_mul, rename_C, map_prod]
  simp only [rename_X, colShiftEquiv_apply, ← mul_assoc, ← map_mul]
  congr 2
  rw [show Equiv.addRight c * (Equiv.mulLeft (Equiv.addRight (-c))) σ = σ from
    Equiv.ext fun _ => by simp]

omit [Field K] in
private theorem leafSizeIn_rename_colShift (n : ℕ) [NeZero n] (c : Fin n)
    (F : Formula (arithSignature K) (n * n)) :
    (F.rename (colShiftEquiv n (-c))).leafSizeIn (cyclicDiag n 0) =
      F.leafSizeIn (cyclicDiag n c) := by
  induction F with
  | input i =>
    obtain ⟨⟨r, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp [Formula.rename, colShiftEquiv_apply, mem_cyclicDiag_iff, add_neg_eq_iff_eq_add]
  | gate _ _ ih =>
    simp only [Formula.rename, Formula.gate_bind, Formula.leafSizeIn_gate] at ih ⊢
    simp [ih]

/-- The `(n - 1)²` free off-diagonal coordinates `Y = {(i, j) | i ≠ j ∧ i ≠ 0}` for `[NeZero n]`. -/
private abbrev FreeOffDiag (n : ℕ) [NeZero n] := {e : Fin n × Fin n // e.1 ≠ e.2 ∧ e.1 ≠ 0}

private theorem card_freeOffDiag (n : ℕ) [NeZero n] :
    Fintype.card (FreeOffDiag n) = (n - 1) ^ 2 := by
  classical
  let e : FreeOffDiag n ≃ Σ i : {i : Fin n // i ≠ 0}, {j : Fin n // j ≠ i.val} :=
    ⟨fun ⟨⟨i, j⟩, h1, h0⟩ => ⟨⟨i, h0⟩, ⟨j, h1.symm⟩⟩,
     fun ⟨⟨i, h0⟩, ⟨j, h1⟩⟩ => ⟨(i, j), h1.symm, h0⟩, fun _ => rfl, fun _ => rfl⟩
  simp [Fintype.card_congr e, Fintype.card_subtype_compl, sq]

/-- Specialized off-diagonal assignment into `E = FractionRing (MvPolynomial (FreeOffDiag n) K)`:
row `0` off-diagonal entries map to `1`, and all other off-diagonal entries map to their formal
indeterminates in `FreeOffDiag n`. -/
private noncomputable def specOffDiagEnv (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (idx : Fin (n * n)) : FractionRing (MvPolynomial (FreeOffDiag n) K) :=
  let e := finProdFinEquiv.symm idx
  if h1 : e.1 ≠ e.2 then
    if h0 : e.1 ≠ 0 then
      algebraMap (MvPolynomial (FreeOffDiag n) K) _ (X ⟨e, h1, h0⟩)
    else
      1
  else
    0

private theorem specOffDiagEnv_free (K : Type u) [Field K] (n : ℕ) [NeZero n]
    {i j : Fin n} (hij : i ≠ j) (hi0 : i ≠ 0) :
    specOffDiagEnv K n (finProdFinEquiv (i, j)) =
      algebraMap (MvPolynomial (FreeOffDiag n) K) _ (X ⟨(i, j), hij, hi0⟩) := by
  simp [specOffDiagEnv, hij, hi0]

private theorem specOffDiagEnv_row0 (K : Type u) [Field K] (n : ℕ) [NeZero n]
    {j : Fin n} (hj : j ≠ 0) :
    specOffDiagEnv K n (finProdFinEquiv (0, j)) = 1 := by
  simp [specOffDiagEnv, hj.symm]

/-- Main-diagonal coordinate `(r, r)` as a subtype of `cyclicDiag n 0`. -/
private def diagEntry (n : ℕ) [NeZero n] (r : Fin n) :
    {j : Fin (n * n) // j ∈ cyclicDiag n 0} :=
  ⟨finProdFinEquiv (r, r), Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩

private theorem diagEntry_injective (n : ℕ) [NeZero n] : Function.Injective (diagEntry n) :=
  fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective (congrArg Subtype.val h))

/-- Auxiliary multidegree picking the product of all diagonal variables outside a set `T`. -/
private noncomputable def diagComplMon (n : ℕ) [NeZero n] (T : Finset (Fin n)) :
    {j : Fin (n * n) // j ∈ cyclicDiag n 0} →₀ ℕ :=
  Finsupp.indicator (Tᶜ.image (diagEntry n)) fun _ _ => 1

/-- Exact coefficient of `diagComplMon n T` in the main-diagonal partial evaluation of
`weightedMatrixPoly K n χ`: it sums over permutations whose support is `T`. -/
private theorem coeff_diagComplMon_weightedMatrixPoly (n : ℕ) [NeZero n]
    (χ : Equiv.Perm (Fin n) →* K) (T : Finset (Fin n)) :
    (aeval (splitAssign (cyclicDiag n 0) (specOffDiagEnv K n)) (weightedMatrixPoly K n χ)).coeff
        (diagComplMon n T) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.supportFinset = T),
        algebraMap K _ (χ σ) * ∏ r ∈ T, specOffDiagEnv K n (finProdFinEquiv (r, σ r)) := by
  classical
  rw [weightedMatrixPoly, map_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hdeg : diagComplMon n T = diagComplMon n σ.supportFinset ↔ σ.supportFinset = T :=
    ⟨fun h => (compl_injective (Finset.ext fun r => by
      simpa [diagComplMon, (diagEntry_injective n).eq_iff] using
        congrArg (fun f => f (diagEntry n r) = 1) h)).symm, fun h => h ▸ rfl⟩
  rw [map_mul, aeval_C, map_prod, Finset.prod_congr rfl (fun _ _ => aeval_X _ _),
    ← Finset.prod_mul_prod_compl σ.supportFinset,
    show ∏ r ∈ σ.supportFinset, splitAssign (cyclicDiag n 0) (specOffDiagEnv K n)
        (finProdFinEquiv (r, σ r)) =
        C (∏ r ∈ σ.supportFinset, specOffDiagEnv K n (finProdFinEquiv (r, σ r))) by
      rw [map_prod]
      exact Finset.prod_congr rfl fun r hr => by
        simp [splitAssign, mem_cyclicDiag_iff, Equiv.Perm.mem_supportFinset_iff.mp hr],
    show ∏ r ∈ σ.supportFinsetᶜ, splitAssign (cyclicDiag n 0) (specOffDiagEnv K n)
        (finProdFinEquiv (r, σ r)) = monomial (diagComplMon n σ.supportFinset) 1 by
      rw [diagComplMon, ← MvPolynomial.prod_X_pow,
        Finset.prod_image fun _ _ _ _ h => diagEntry_injective n h]
      exact Finset.prod_congr rfl fun r hr => by
        simp [splitAssign, Equiv.Perm.notMem_supportFinset_iff.mp (Finset.mem_compl.mp hr),
          diagEntry, mem_cyclicDiag_iff],
    IsScalarTower.algebraMap_apply K (FractionRing (MvPolynomial (FreeOffDiag n) K)),
    MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one, coeff_monomial]
  simp only [hdeg]
  split_ifs with h <;> simp [h]

/-- The unique permutation with support `{a, b}` (`a ≠ b`) is `Equiv.swap a b`. -/
private theorem filter_perm_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.supportFinset = {a, b}) =
      {Equiv.swap a b} := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun h => Equiv.ext fun r => ?_, fun h => h ▸ Equiv.Perm.supportFinset_swap hab⟩
  have hiff : ∀ x, σ x ≠ x ↔ x = a ∨ x = b := by simpa [Finset.ext_iff] using h
  have := (hiff (σ a)).mp (σ.injective.ne ((hiff a).mpr (.inl rfl)))
  have := (hiff (σ b)).mp (σ.injective.ne ((hiff b).mpr (.inr rfl)))
  grind

/-- Permutations with support `{a, b, c}` are precisely the two `3`-cycles `(a b c)` and
`(a c b)`. -/
private theorem filter_perm_triple {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.supportFinset = {a, b, c}) =
      {Equiv.swap a b * Equiv.swap b c, Equiv.swap a c * Equiv.swap c b} := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hiff : ∀ x, σ x ≠ x ↔ x = a ∨ x = b ∨ x = c := by simpa [Finset.ext_iff] using h
    have := (hiff (σ a)).mp (σ.injective.ne ((hiff a).mpr (.inl rfl)))
    have := (hiff (σ b)).mp (σ.injective.ne ((hiff b).mpr (.inr (.inl rfl))))
    have := (hiff (σ c)).mp (σ.injective.ne ((hiff c).mpr (.inr (.inr rfl))))
    have : σ a ≠ σ b ∧ σ a ≠ σ c ∧ σ b ≠ σ c :=
      ⟨σ.injective.ne hab, σ.injective.ne hac, σ.injective.ne hbc⟩
    by_cases ha : σ a = b
    · exact Or.inl (Equiv.ext fun r => by grind [Equiv.Perm.mul_apply])
    · exact Or.inr (Equiv.ext fun r => by grind [Equiv.Perm.mul_apply])
  · rcases h with rfl | rfl <;> ext r <;>
      simp only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_insert, Finset.mem_singleton,
        Equiv.Perm.mul_apply] <;> grind

/-- Core main-diagonal lower bound: `(n - 1)² ≤ 2 * F.leafSizeIn (cyclicDiag n 0)`. -/
private theorem kalorkoti_mainDiag_ge {n : ℕ} [NeZero n]
    (χ : Equiv.Perm (Fin n) →* K) (hχ_ne : ∀ σ, χ σ ≠ 0)
    (hχ_three : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      χ (Equiv.swap a b * Equiv.swap b c) = 1)
    {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      weightedMatrixPoly K n χ) :
    (n - 1) ^ 2 ≤ 2 * F.leafSizeIn (cyclicDiag n 0) := by
  classical
  set V₀ := cyclicDiag n 0
  set E := FractionRing (MvPolynomial (FreeOffDiag n) K)
  set env := specOffDiagEnv K n
  have hpos : 0 < F.leafSizeIn V₀ := Nat.pos_of_ne_zero fun h0 => by
    obtain ⟨_, b, _, _, ha, _, _, hb⟩ := kalorkoti_rep V₀ env F
    have hc := coeff_diagComplMon_weightedMatrixPoly (K := K) n χ ∅
    rw [← hF, eval_splitAssign_eq_aeval, hb, ha h0] at hc
    simp [show diagComplMon n ∅ ≠ 0 from fun h => by
      simpa [diagComplMon] using congrArg (· (diagEntry n 0)) h, Finset.filter_eq'] at hc
  obtain ⟨G, hGcard, hGmem⟩ := kalorkoti_exists_generators (E := E) V₀ env hpos
  set F₀ : IntermediateField K E := IntermediateField.adjoin K (G : Set E)
  let x (i j : Fin n) : E := env (finProdFinEquiv (i, j))
  have hcoeff_mem (T : Finset (Fin n)) :=
    coeff_diagComplMon_weightedMatrixPoly (K := K) n χ T ▸ hF ▸ hGmem (diagComplMon n T)
  have hpair_mem {a b : Fin n} (hab : a ≠ b) : x a b * x b a ∈ F₀ := by
    simpa [E, x, env, filter_perm_pair hab, Finset.prod_pair hab, mul_assoc,
      inv_mul_cancel_left₀ (show algebraMap K E (χ (Equiv.swap a b)) ≠ 0 by simp [hχ_ne])] using
      mul_mem (inv_mem (F₀.algebraMap_mem (χ (Equiv.swap a b)))) (hcoeff_mem {a, b})
  have hcol0 {r : Fin n} (hr0 : r ≠ 0) : x r 0 ∈ F₀ := by
    simpa only [x, env, specOffDiagEnv_row0 K n hr0, one_mul] using hpair_mem hr0.symm
  have htriple_mem {i j : Fin n} (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j) :
      x i j * x j 0 + x j i * x i 0 ∈ F₀ := by
    have hne12 : Equiv.swap 0 i * Equiv.swap i j ≠ Equiv.swap 0 j * Equiv.swap j i := fun h =>
      hij (by simpa [Equiv.swap_apply_of_ne_of_ne, hi0.symm, hj0.symm] using
        congrArg (· (0 : Fin n)) h)
    simpa [filter_perm_triple hi0.symm hj0.symm hij, Finset.sum_pair hne12,
      hχ_three 0 i j hi0.symm hj0.symm hij, hχ_three 0 j i hj0.symm hi0.symm hij.symm,
      hi0, hi0.symm, hj0, hj0.symm, hij, hij.symm, Equiv.swap_apply_of_ne_of_ne,
      x, env, specOffDiagEnv_row0, mul_comm] using hcoeff_mem {0, i, j}
  have hX_alg : ∀ y : FreeOffDiag n,
      IsAlgebraic F₀ (algebraMap (MvPolynomial (FreeOffDiag n) K) E (X y)) := by
    rintro ⟨⟨i, j⟩, hij, hi0⟩
    by_cases hj0 : j = 0
    · subst hj0
      exact specOffDiagEnv_free K n hij hi0 ▸ isAlgebraic_algebraMap (⟨_, hcol0 hi0⟩ : F₀)
    · have hu_alg : IsAlgebraic F₀ (x i j * x j 0) :=
        ⟨Polynomial.X ^ 2 -
            Polynomial.C ⟨x i j * x j 0 + x j i * x i 0, htriple_mem hi0 hj0 hij⟩ * Polynomial.X +
            Polynomial.C ⟨(x i j * x j 0) * (x j i * x i 0), by
              convert mul_mem (hpair_mem hij) (mul_mem (hcol0 hi0) (hcol0 hj0)) using 1
              ring⟩,
          fun h => by simpa [Polynomial.coeff_X_pow] using congrArg (·.coeff 2) h,
          by
            simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
              IntermediateField.algebraMap_apply]
            ring⟩
      have hxj0_ne : x j 0 ≠ 0 := by simp [x, env, E, specOffDiagEnv_free K n hj0 hj0]
      simpa [x, env, mul_assoc, mul_inv_cancel₀ hxj0_ne, specOffDiagEnv_free K n hij hi0] using
        hu_alg.mul (isAlgebraic_algebraMap (⟨_, inv_mem (hcol0 hj0)⟩ : F₀))
  have := IsLocalization.isAlgebraic E (nonZeroDivisors (MvPolynomial (FreeOffDiag n) K))
  have hv := (IsTranscendenceBasis.mvPolynomial (FreeOffDiag n) K).algebraMap_comp (A := E)
  have : Algebra.IsAlgebraic F₀ E := hv.isAlgebraic_iff.mpr hX_alg
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have : Algebra.IsAlgebraic (Algebra.adjoin K (G : Set E)) E := .trans _ F₀ E
  exact (Nat.cast_le (α := Cardinal).mp (by
    simpa [Cardinal.mk_fintype, card_freeOffDiag, Cardinal.mk_coe_finset] using
      hv.lift_cardinalMk_eq_trdeg.le.trans
        (Cardinal.lift_le.mpr (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (G : Set E))))).trans
    hGcard

/-- **Unified Kalorkoti `Ω(n³)` arithmetic formula lower bound** [Kalorkoti][Kalorkoti1985]:
for every field `K`, every `n : ℕ`, and every multiplicative character
`χ : Equiv.Perm (Fin n) →* K`, every division-free arithmetic formula `F` computing
`∑ σ, χ(σ) ∏ r, X_{r, σ r}` satisfies `n * (n - 1) ^ 2 ≤ 2 * F.leafSize`. -/
theorem kalorkoti_weightedMatrixPoly_leafSize_ge {n : ℕ}
    (χ : Equiv.Perm (Fin n) →* K) {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      ∑ σ : Equiv.Perm (Fin n), C (χ σ) * ∏ r : Fin n, X (finProdFinEquiv (r, σ r))) :
    n * (n - 1) ^ 2 ≤ 2 * F.leafSize := by
  cases n with
  | zero => simp
  | succ n =>
    have hχ_ne (σ : Equiv.Perm (Fin (n + 1))) : χ σ ≠ 0 :=
      left_ne_zero_of_mul_eq_one (by rw [← map_mul, mul_inv_cancel, map_one])
    have hχ_three (a b c : Fin (n + 1)) (hab : a ≠ b) (_hac : a ≠ c) (hbc : b ≠ c) :
        χ (Equiv.swap a b * Equiv.swap b c) = 1 := by
      rw [← Equiv.swap_mul_swap_mul_swap hbc hab.symm, map_mul, map_mul, map_mul,
        mul_right_comm (χ (Equiv.swap c a)), ← map_mul, Equiv.swap_mul_self, map_one, one_mul,
        ← map_mul, Equiv.swap_mul_self, map_one]
    have hdiag (c : Fin (n + 1)) : n ^ 2 ≤ 2 * F.leafSizeIn (cyclicDiag (n + 1) c) := by
      let F' : Formula (arithSignature K) _ := Formula.gate₂ .mul rfl
        (Formula.gate (.const (χ (Equiv.addRight (-c)))) Fin.elim0)
        (F.rename (colShiftEquiv (n + 1) (-c)))
      have hren := (map_eval_arithFormula (rename (colShiftEquiv (n + 1) (-c))) F).symm
      simp only [rename_X, MvPolynomial.algebraMap_eq, hF] at hren
      simpa [F', Formula.gate₂, Fin.sum_univ_two, leafSizeIn_rename_colShift] using
        kalorkoti_mainDiag_ge (F := F') χ hχ_ne hχ_three (by
          change C (χ (Equiv.addRight (-c))) * (F.rename (colShiftEquiv (n + 1) (-c))).eval
            (arithInterpretationWith K (C : K → MvPolynomial _ K)) X = _
          rw [Formula.eval_rename, Function.comp_def, hren, ← weightedMatrixPoly,
            rename_weightedMatrixPoly_colShift, ← mul_assoc, ← map_mul, ← map_mul,
            show Equiv.addRight (-c) * Equiv.addRight c = 1 from Equiv.ext fun _ => by simp,
            map_one, map_one, one_mul])
    have hsum : (n + 1) * n ^ 2 ≤ 2 * ∑ c : Fin (n + 1), F.leafSizeIn (cyclicDiag (n + 1) c) := by
      simpa [Finset.mul_sum] using Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hdiag c
    exact hsum.trans
      (Nat.mul_le_mul_left 2 (F.sum_leafSizeIn_le_leafSize (pairwiseDisjoint_cyclicDiag _)))

/-- **Kalorkoti's `Ω(n³)` arithmetic formula lower bound for the determinant**
[Kalorkoti][Kalorkoti1985]: over **every field `K`** (of any characteristic, including
characteristic `2`), every division-free arithmetic formula `F` computing `(genericMatrix K n).det`
satisfies `n * (n - 1) ^ 2 ≤ 2 * F.leafSize`. -/
theorem kalorkoti_det_leafSize_ge {n : ℕ} {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      (genericMatrix K n).det) :
    n * (n - 1) ^ 2 ≤ 2 * F.leafSize :=
  kalorkoti_weightedMatrixPoly_leafSize_ge
    ((Int.castRingHom K).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign)) <|
    hF.trans <|
      Matrix.det_apply' (genericMatrix K n) ▸ Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => by
      rw [Fintype.prod_equiv σ _ (fun r => X (finProdFinEquiv (r, σ⁻¹ r))) fun _ => by
        simp [genericMatrix]]
      simp

/-- **Kalorkoti's `Ω(n³)` arithmetic formula lower bound for the permanent**
[Kalorkoti][Kalorkoti1985]: over **every field `K`** (of any characteristic, including
characteristic `2`), every division-free arithmetic formula `F` computing
`(genericMatrix K n).permanent` satisfies `n * (n - 1) ^ 2 ≤ 2 * F.leafSize`. -/
theorem kalorkoti_perm_leafSize_ge {n : ℕ} {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      (genericMatrix K n).permanent) :
    n * (n - 1) ^ 2 ≤ 2 * F.leafSize :=
  kalorkoti_weightedMatrixPoly_leafSize_ge 1 <| hF.trans <|
    Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => by
      simpa using Fintype.prod_equiv σ _ (fun r => X (finProdFinEquiv (r, σ⁻¹ r))) fun _ => by
        simp [genericMatrix]

end MatrixLowerBounds

end Cslib.Circuits.Arithmetic
