/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NoncommABPGenerator
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.GeneralABP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Nisan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Matrix hitting sets for general non-commutative ABPs and formulas

The finite set `noncommABPHittingSet F n d W` of tuples of `(d + 1) × (d + 1)` matrices and its
computable generator `genNoncommABPHittingSet n d W` hit, over a field of characteristic zero,
every nonzero polynomial computed by a homogeneous layered non-commutative ABP of degree `d` and
width at most `W` (`exists_mem_noncommABPHittingSet_lift_ne_zero`,
`exists_mem_genNoncommABPHittingSet_lift_ne_zero`). This file shows that the same tuples, with no
new generator, also hit every polynomial `f` that has a nonzero coefficient at a word `w` of
length at most `d` and whose Nisan matrices `M_{i,j}(f)` with `i + j = |w|` have rank at most `W`
(`exists_mem_noncommABPHittingSet_lift_ne_zero_of_rank_le`). Such polynomials need not be
homogeneous. In particular:

* a nonzero polynomial computed by a general non-commutative ABP with `s` vertices
  (`Cslib.BranchingPrograms.LabelledBP` with labels `NoncommAffineForm`) is hit by the tuples for
  degree `s - 1` and width `s` (`exists_mem_noncommABPHittingSet_lift_value_ne_zero`);
* the nonzero polynomial of an arithmetic formula with `ℓ` leaves, `ℓ'` of them input leaves, is
  hit by the tuples for degree `ℓ'` and width `2 ℓ`
  (`exists_mem_noncommABPHittingSet_lift_noncommPolynomial_ne_zero`).

For general ABPs the generator for `(n, s - 1, s)` runs in native multi-tape time
`(n + s + 2) ^ O(⌈lg s⌉ + 1)` (`exists_computableInO_genNoncommABPHittingSet_sub_one`).

## Proof

A tuple `superdiagPoint a` is supported on the superdiagonal, so a word `w` contributes to the
entry `(i, j)` of the image of a polynomial only if `j = i + |w|` (`lift_apply_eq_zero`). Let `w`
be a word of length `k ≤ d` with nonzero coefficient in `f`, and `g` the homogeneous component of
degree `k` of `f`.

* If `k = 0`, every diagonal entry of the image of `f` at `superdiagPoint a` is the constant term
  of `f` (`lift_superdiagPoint_apply_self`, with `noncommABPHittingSet_nonempty`).
* If `k ≥ 1`, then `n ≥ 1`, and the variable `x₀` is sent to the matrix with `1` on the
  superdiagonal, as `a i ^ 0 = 1`. Hence `G = x₀ ^ (d - k) * g` is sent to a matrix whose entry
  `(0, d)` is the entry `(d - k, d)` of the image of `g`, which is that of `f`. The polynomial `G`
  is nonzero and homogeneous of degree `d`, and each row of a Nisan matrix of `G` is a multiple of
  a row of a Nisan matrix of `g`, which is one of `f`, or of one fixed row
  (`rank_nisanMatrix_ι_pow_mul_le`). So its Nisan ranks are at most `W`, and Nisan's construction
  (`NoncommABP.exists_width_eq_rank`) gives a homogeneous layered ABP of width at most `W`
  computing `G`. Some tuple sends `G` to a nonzero matrix, whose only possibly nonzero entry is
  `(0, d)`, so it sends `f` to a nonzero matrix.

For a general ABP the words have length at most `s - 1` since the vertices are in topological
order, and the Nisan ranks are at most `s` (`LabelledBP.rank_nisanMatrix_value_le`). For a formula
the words have length at most the number of input leaves, and the Nisan ranks are at most twice
the number of leaves (`Formula.rank_nisanMatrix_le_two_mul_leafCount`).

## Comparison with the sources

[ForbesShpilka2013] reduce general ABPs to homogeneous layered ABPs. Here the homogeneous
components are not computed by programs: the reduction is on the polynomial, through its Nisan
ranks, and a single family of `(d + 1) × (d + 1)` tuples serves every degree `k ≤ d`. The field is
of characteristic zero, inherited from `exists_mem_noncommABPHittingSet_lift_ne_zero` and the
ROABP hitting set after [AgrawalGurjarKorwarSaxena2015]; sufficiently large positive
characteristic, which [ForbesShpilka2013] also allows, is not treated, and neither is the
constant in the exponent of the running time.

## Main results

* `Cslib.Circuits.Arithmetic.exists_mem_noncommABPHittingSet_lift_ne_zero_of_rank_le`,
  `Cslib.Circuits.Arithmetic.exists_mem_genNoncommABPHittingSet_lift_ne_zero_of_rank_le`:
  polynomials with a word of length at most `d` and Nisan ranks at most `W`.
* `Cslib.Circuits.Arithmetic.exists_mem_noncommABPHittingSet_lift_value_ne_zero`,
  `Cslib.Circuits.Arithmetic.exists_mem_genNoncommABPHittingSet_lift_value_ne_zero`: general
  non-commutative ABPs.
* `Cslib.Circuits.Arithmetic.exists_mem_noncommABPHittingSet_lift_noncommPolynomial_ne_zero`,
  `Cslib.Circuits.Arithmetic.exists_mem_genNoncommABPHittingSet_lift_noncommPolynomial_ne_zero`:
  non-commutative formulas.
* `Cslib.Circuits.Arithmetic.exists_computableInO_genNoncommABPHittingSet_sub_one`: the running
  time of the generator for general ABPs with `s` vertices.

## References

* [M. A. Forbes, A. Shpilka, *Quasipolynomial-time identity testing of non-commutative and
  read-once oblivious algebraic branching programs*][ForbesShpilka2013]
* [M. Agrawal, R. Gurjar, A. Korwar, N. Saxena, *Hitting-sets for ROABP and sum of
  set-multilinear circuits*][AgrawalGurjarKorwarSaxena2015]
-/

public section

namespace Cslib.Circuits.Arithmetic

open FreeAlgebra Cslib.ForMathlib.FreeAlgebra Cslib.BranchingPrograms

variable {F : Type*} [Field F] {n : ℕ}

/-! ### Entries of the images under superdiagonal tuples -/

/-- A tuple supported on the superdiagonal sends the word `w` to a matrix supported on the entries
`(i, i + |w|)`. -/
private theorem lift_lift_ι_apply_eq_zero {d : ℕ}
    {M : Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    (hM : ∀ x i j, M x i j ≠ 0 → (j : ℕ) = i + 1) (w : FreeMonoid (Fin n)) :
    ∀ {i j : Fin (d + 1)}, (i : ℕ) + w.toList.length ≠ j →
      lift F M (FreeMonoid.lift (ι F) w) i j = 0 := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    intro i j h
    rw [map_one, map_one, Matrix.one_apply_ne fun h' => h (by simp [h'])]
  | of_mul x w ih =>
    intro i j h
    rw [map_mul, FreeMonoid.lift_eval_of, map_mul, lift_ι_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : (l : ℕ) = i + 1
    · have h' : (l : ℕ) + w.toList.length ≠ j := by
        simp at h
        omega
      rw [ih h', mul_zero]
    · rw [not_imp_comm.1 (hM x i l) hl, zero_mul]

/-- For a tuple supported on the superdiagonal, a polynomial whose words `w` all have
`i + |w| ≠ j` has a zero entry `(i, j)`. -/
private theorem lift_apply_eq_zero {d : ℕ} {M : Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    (hM : ∀ x i j, M x i j ≠ 0 → (j : ℕ) = i + 1) {f : FreeAlgebra F (Fin n)}
    {i j : Fin (d + 1)} (hf : ∀ w, coeff w f ≠ 0 → (i : ℕ) + w.toList.length ≠ j) :
    lift F M f i j = 0 := by
  let p : FreeMonoid (Fin n) → Prop := fun w => (i : ℕ) + w.toList.length ≠ j
  have hf' : f = wordFilter p f := ext_coeff fun w => by
    rw [coeff_wordFilter]
    split_ifs with h
    · rfl
    · exact not_not.1 (mt (hf w) h)
  have hΦ : Matrix.entryLinearMap F F i j ∘ₗ (lift F M).toLinearMap ∘ₗ wordFilter p = 0 :=
    (basisFreeMonoid F (Fin n)).ext fun w => by
      simp only [LinearMap.comp_apply]
      rw [wordFilter_basisFreeMonoid]
      by_cases hw : p w
      · simp [hw, basisFreeMonoid_apply, lift_lift_ι_apply_eq_zero hM w (i := i) (j := j) hw]
      · simp [hw]
  rw [hf']
  exact LinearMap.congr_fun hΦ f

private theorem superdiagPoint_ne_zero {d : ℕ} (a : Fin d → F) (x : Fin n) (i j : Fin (d + 1))
    (h : superdiagPoint a x i j ≠ 0) : (j : ℕ) = i + 1 := by
  by_contra hj
  exact h (by simp [hj])

/-- The variable `0` is sent to the matrix with `1` on the superdiagonal. -/
private theorem superdiagPoint_pow_apply {d : ℕ} (a : Fin d → F) (hn : 0 < n) (m : ℕ)
    (i j : Fin (d + 1)) :
    (superdiagPoint a (⟨0, hn⟩ : Fin n) ^ m) i j = if (j : ℕ) = i + m then 1 else 0 := by
  induction m generalizing i with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [superdiagPoint_apply, pow_zero, ih, dite_eq_ite, ite_mul, one_mul, zero_mul]
    have hj := j.isLt
    by_cases hi : (i : ℕ) + 1 ≤ d
    · rw [Finset.sum_eq_single ⟨i + 1, by omega⟩
        (fun l _ hl => ite_eq_right fun h => hl (Fin.ext h)) (by simp), ite_eq_left rfl]
      exact if_congr (show (j : ℕ) = i + 1 + m ↔ (j : ℕ) = i + (m + 1) by omega) rfl rfl
    · rw [Finset.sum_eq_zero fun l _ => ite_eq_right fun h => absurd l.isLt (by omega),
        ite_eq_right (by omega)]

/-! ### The hitting theorem for general polynomials -/

/-- The degree-`k` case for `1 ≤ k ≤ d`: if the tuple `superdiagPoint a` sends
`x₀ ^ (d - k) * g` to a nonzero matrix, where `g` is homogeneous of degree `k` and has the
coefficients of `f` at the words of length `k`, then it sends `f` to a nonzero matrix. -/
private theorem lift_ne_zero_of_lift_pow_mul_ne_zero {d k : ℕ} (hkd : k ≤ d) (hn : 0 < n)
    (a : Fin d → F) {f g : FreeAlgebra F (Fin n)}
    (hfg : ∀ w : FreeMonoid (Fin n), w.toList.length = k → coeff w g = coeff w f)
    (hG : (ι F (⟨0, hn⟩ : Fin n) ^ (d - k) * g).IsHomogeneous d)
    (hne : lift F (superdiagPoint a) (ι F (⟨0, hn⟩ : Fin n) ^ (d - k) * g) ≠ 0) :
    lift F (superdiagPoint a) f ≠ 0 := by
  intro h
  refine hne (Matrix.ext fun i j => ?_)
  rw [Matrix.zero_apply]
  by_cases hij : (i : ℕ) + d = j
  · have hj := j.isLt
    obtain rfl : i = 0 := Fin.ext (by simpa using (by omega : (i : ℕ) = 0))
    obtain rfl : j = Fin.last d := Fin.ext (by simpa using (by omega : (j : ℕ) = d))
    have hgf := lift_apply_eq_zero (superdiagPoint_ne_zero a) (f := f - g)
      (i := ⟨d - k, by omega⟩) (j := Fin.last d) fun v hv hvk => by
        simp only [Fin.val_last] at hvk
        refine hv ?_
        rw [map_sub, hfg v (by omega), sub_self]
    rw [map_sub, Matrix.sub_apply, h, Matrix.zero_apply, zero_sub, neg_eq_zero] at hgf
    rw [map_mul, map_pow, lift_ι_apply, Matrix.mul_apply,
      Finset.sum_eq_single ⟨d - k, by omega⟩, superdiagPoint_pow_apply, ite_eq_left (by simp),
      one_mul, hgf]
    · intro l _ hl
      have hl' : ¬(l : ℕ) = ((0 : Fin (d + 1)) : ℕ) + (d - k) := fun h' => hl (Fin.ext (by
        simp only [Fin.val_zero, Nat.zero_add] at h'
        exact h'))
      rw [superdiagPoint_pow_apply, ite_eq_right hl', zero_mul]
    · simp
  · exact lift_apply_eq_zero (superdiagPoint_ne_zero a) fun v hv => by rwa [hG v hv]

/-- **Matrix hitting sets for polynomials of bounded Nisan rank.** Over a field of characteristic
zero, let `w` be a word of length at most `d` with nonzero coefficient in `f`, and let every Nisan
matrix `M_{i,j}(f)` with `i + j = |w|` have rank at most `W`. Then some tuple of
`noncommABPHittingSet F n d W` sends `f` to a nonzero matrix. -/
theorem exists_mem_noncommABPHittingSet_lift_ne_zero_of_rank_le [CharZero F] {d W : ℕ}
    {f : FreeAlgebra F (Fin n)} (w : FreeMonoid (Fin n)) (hw : coeff w f ≠ 0)
    (hwd : w.toList.length ≤ d)
    (hW : ∀ i j, i + j = w.toList.length → (nisanMatrix i j f).rank ≤ W) :
    ∃ P ∈ noncommABPHittingSet F n d W, lift F P f ≠ 0 := by
  rcases Nat.eq_zero_or_pos w.toList.length with hk0 | hk0
  · obtain rfl : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.1 hk0)
    obtain ⟨P, hP⟩ := noncommABPHittingSet_nonempty (F := F) n d W
    obtain ⟨a, -, rfl⟩ := mem_noncommABPHittingSet.1 hP
    exact ⟨_, hP, fun h => hw (by simpa [h] using (lift_superdiagPoint_apply_self a f 0).symm)⟩
  have hn : 0 < n := (List.exists_mem_of_length_pos hk0).elim fun x _ => x.pos
  set k := w.toList.length
  set g := homComponent (R := F) k f
  have hg : g.IsHomogeneous k := isHomogeneous_homComponent k f
  have hgw : coeff w g = coeff w f := by rw [coeff_homComponent, ite_eq_left rfl]
  have hfg (i j : ℕ) (hij : i + j = k) : nisanMatrix i j g = nisanMatrix i j f := by
    ext u v
    rw [nisanMatrix_apply, nisanMatrix_apply, coeff_homComponent, ite_eq_left (by simp [hij])]
  set G := ι F (⟨0, hn⟩ : Fin n) ^ (d - k) * g
  have hG : G.IsHomogeneous d := by
    simpa [Nat.sub_add_cancel hwd] using (isHomogeneous_ι_pow (⟨0, hn⟩ : Fin n) (d - k)).mul hg
  have hG0 : G ≠ 0 := fun h0 => hw (by
    have h1 := congrArg (coeff (FreeMonoid.of (⟨0, hn⟩ : Fin n) ^ (d - k) * w)) h0
    rwa [coeff_mul_mul_of_isHomogeneous _ _ _ (by
      simpa using isHomogeneous_ι_pow (R := F) (⟨0, hn⟩ : Fin n) (d - k)),
      coeff_of_pow_ι_pow, one_mul, hgw, map_zero] at h1)
  have hW1 : 1 ≤ W := (one_le_rank_nisanMatrix (k := 0) (m := k) (by simpa using hg)
    (fun h0 => hw (by rw [← hgw, h0, map_zero]))).trans
      ((hfg 0 k (Nat.zero_add k)).symm ▸ hW 0 k (Nat.zero_add k))
  obtain ⟨A, hA, hAw⟩ := NoncommABP.exists_width_eq_rank hG hG0 (by omega)
  obtain ⟨P, hP, hne⟩ := exists_mem_noncommABPHittingSet_lift_ne_zero A (W := W) (fun i hi => by
    refine (hAw i (d - i) (by omega)).trans_le
      ((rank_nisanMatrix_ι_pow_mul_le (⟨0, hn⟩ : Fin n) (d - k) i (d - i) g).trans ?_)
    split_ifs with him
    · exact hW1
    · rw [hfg (i - (d - k)) (d - i) (by omega)]
      exact hW (i - (d - k)) (d - i) (by omega)) (hA ▸ hG0)
  rw [hA] at hne
  obtain ⟨a, -, rfl⟩ := mem_noncommABPHittingSet.1 hP
  exact ⟨_, hP, lift_ne_zero_of_lift_pow_mul_ne_zero hwd hn a
    (fun v hv => by rw [coeff_homComponent, ite_eq_left hv]) hG hne⟩

/-- The same for the generator: some tuple emitted by `genNoncommABPHittingSet n d W` sends `f`
to a nonzero matrix. -/
theorem exists_mem_genNoncommABPHittingSet_lift_ne_zero_of_rank_le [CharZero F] {d W : ℕ}
    {f : FreeAlgebra F (Fin n)} (w : FreeMonoid (Fin n)) (hw : coeff w f ≠ 0)
    (hwd : w.toList.length ≤ d)
    (hW : ∀ i j, i + j = w.toList.length → (nisanMatrix i j f).rank ≤ W) :
    ∃ T ∈ genNoncommABPHittingSet n d W, lift F (tupleToMatrices F n d T) f ≠ 0 := by
  obtain ⟨P, hP, hne⟩ := exists_mem_noncommABPHittingSet_lift_ne_zero_of_rank_le w hw hwd hW
  obtain ⟨T, hT, rfl⟩ := mem_noncommABPHittingSet_iff_exists_mem_genNoncommABPHittingSet.1 hP
  exact ⟨T, hT, hne⟩

/-! ### Degree bounds -/

/-- The words of an affine form have length at most `1`. -/
private theorem length_le_of_coeff_value_ne_zero {X : Type*} [Fintype X]
    (l : NoncommAffineForm F X) {w : FreeMonoid X} (hw : coeff w l.value ≠ 0) :
    w.toList.length ≤ 1 := by
  rw [NoncommAffineForm.value, map_add, map_sum] at hw
  by_cases h1 : coeff w (algebraMap F (FreeAlgebra F X) l.const) = 0
  · rw [h1, zero_add] at hw
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [map_smul] at hx
    simp [eq_of_coeff_ι_ne_zero (right_ne_zero_of_smul hx)]
  · simp [eq_one_of_coeff_algebraMap_ne_zero h1]

/-- In a general ABP the words of the polynomial computed from vertex `v` have length at most
`v`: the vertices are listed in topological order from the sink. -/
private theorem length_le_of_coeff_sums_ne_zero {X : Type*} [Fintype X] {s : ℕ}
    (P : LabelledBP (NoncommAffineForm F X) s) :
    ∀ (v : Fin s) (w : FreeMonoid X), coeff w (P.sums NoncommAffineForm.value v) ≠ 0 →
      w.toList.length ≤ v := by
  induction P with
  | target =>
    intro v w hw
    rw [LabelledBP.sums_target, ← map_one (algebraMap F (FreeAlgebra F X))] at hw
    simp [eq_one_of_coeff_algebraMap_ne_zero hw]
  | node P edges ih =>
    intro v w hw
    induction v using Fin.lastCases with
    | last =>
      rw [LabelledBP.sums_node_last, map_list_sum, List.map_map] at hw
      obtain ⟨e, he, hne⟩ : ∃ e ∈ edges,
          coeff w (e.1.value * P.sums NoncommAffineForm.value e.2) ≠ 0 := by
        by_contra! h
        exact hw (List.sum_eq_zero fun y hy => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
          exact h e he)
      have := length_le_of_coeff_mul_ne_zero (fun _ => length_le_of_coeff_value_ne_zero e.1)
        (ih e.2) hne
      simp only [Fin.val_last]
      omega
    | cast v =>
      rw [LabelledBP.sums_node_castSucc] at hw
      simpa using ih v w hw

/-- The words of the polynomial of a formula have length at most its number of input leaves. -/
private theorem length_le_leafSize_of_coeff_ne_zero (φ : Formula (arithSignature F) n) :
    ∀ w : FreeMonoid (Fin n), coeff w φ.noncommPolynomial ≠ 0 → w.toList.length ≤ φ.leafSize := by
  induction φ with
  | input i =>
    intro w hw
    rw [Formula.noncommPolynomial_input] at hw
    simp [eq_of_coeff_ι_ne_zero hw]
  | gate op args ih =>
    cases op with
    | add =>
      intro w hw
      rw [Formula.noncommPolynomial_add, map_add] at hw
      simp only [Formula.leafSize_gate, Fin.sum_univ_two]
      by_cases h0 : coeff w (args 0).noncommPolynomial = 0
      · rw [h0, zero_add] at hw
        have := ih 1 w hw
        omega
      · have := ih 0 w h0
        omega
    | mul =>
      intro w hw
      rw [Formula.noncommPolynomial_mul] at hw
      simpa [Fin.sum_univ_two] using length_le_of_coeff_mul_ne_zero (ih 0) (ih 1) hw
    | const c =>
      intro w hw
      rw [Formula.noncommPolynomial_const] at hw
      simp [eq_one_of_coeff_algebraMap_ne_zero hw]

/-! ### General non-commutative ABPs and formulas -/

/-- **Matrix hitting sets for general non-commutative ABPs.** Over a field of characteristic zero,
a nonzero polynomial computed by a general non-commutative ABP with `s` vertices is sent to a
nonzero matrix by some tuple of `(s - 1 + 1) × (s - 1 + 1)` matrices of
`noncommABPHittingSet F n (s - 1) s`. -/
theorem exists_mem_noncommABPHittingSet_lift_value_ne_zero [CharZero F] {s : ℕ}
    (P : LabelledBP (NoncommAffineForm F (Fin n)) s)
    (hP : P.value NoncommAffineForm.value ≠ 0) :
    ∃ M ∈ noncommABPHittingSet F n (s - 1) s, lift F M (P.value NoncommAffineForm.value) ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_coeff_ne_zero hP
  exact exists_mem_noncommABPHittingSet_lift_ne_zero_of_rank_le w hw
    ((length_le_of_coeff_sums_ne_zero P P.source w hw).trans (Nat.le_sub_one_of_lt P.source.isLt))
    fun i j _ => P.rank_nisanMatrix_value_le i j

/-- The same for the generator `genNoncommABPHittingSet n (s - 1) s`. -/
theorem exists_mem_genNoncommABPHittingSet_lift_value_ne_zero [CharZero F] {s : ℕ}
    (P : LabelledBP (NoncommAffineForm F (Fin n)) s)
    (hP : P.value NoncommAffineForm.value ≠ 0) :
    ∃ T ∈ genNoncommABPHittingSet n (s - 1) s,
      lift F (tupleToMatrices F n (s - 1) T) (P.value NoncommAffineForm.value) ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_coeff_ne_zero hP
  exact exists_mem_genNoncommABPHittingSet_lift_ne_zero_of_rank_le w hw
    ((length_le_of_coeff_sums_ne_zero P P.source w hw).trans (Nat.le_sub_one_of_lt P.source.isLt))
    fun i j _ => P.rank_nisanMatrix_value_le i j

/-- **Matrix hitting sets for non-commutative formulas.** Over a field of characteristic zero, the
nonzero polynomial of a formula with `ℓ` leaves, `ℓ'` of them input leaves, is sent to a nonzero
matrix by some tuple of `noncommABPHittingSet F n ℓ' (2 * ℓ)`. -/
theorem exists_mem_noncommABPHittingSet_lift_noncommPolynomial_ne_zero [CharZero F]
    (φ : Formula (arithSignature F) n) (hφ : φ.noncommPolynomial ≠ 0) :
    ∃ M ∈ noncommABPHittingSet F n φ.leafSize (2 * φ.leafCount),
      lift F M φ.noncommPolynomial ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_coeff_ne_zero hφ
  exact exists_mem_noncommABPHittingSet_lift_ne_zero_of_rank_le w hw
    (length_le_leafSize_of_coeff_ne_zero φ w hw)
    fun i j _ => Formula.rank_nisanMatrix_le_two_mul_leafCount φ i j

/-- The same for the generator `genNoncommABPHittingSet n ℓ' (2 * ℓ)`. -/
theorem exists_mem_genNoncommABPHittingSet_lift_noncommPolynomial_ne_zero [CharZero F]
    (φ : Formula (arithSignature F) n) (hφ : φ.noncommPolynomial ≠ 0) :
    ∃ T ∈ genNoncommABPHittingSet n φ.leafSize (2 * φ.leafCount),
      lift F (tupleToMatrices F n φ.leafSize T) φ.noncommPolynomial ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_coeff_ne_zero hφ
  exact exists_mem_genNoncommABPHittingSet_lift_ne_zero_of_rank_le w hw
    (length_le_leafSize_of_coeff_ne_zero φ w hw)
    fun i j _ => Formula.rank_nisanMatrix_le_two_mul_leafCount φ i j

/-! ### Native running time for general ABPs -/

open Turing.MultiTapeTM in
/-- **Native quasipolynomial running time for general ABPs.** On unary `(n, s)`, the tuples
`genNoncommABPHittingSet n (s - 1) s` for general ABPs with `s` vertices
(`exists_mem_genNoncommABPHittingSet_lift_value_ne_zero`) are computable in
`ComputableInOWithOutput` time and space `O((n + s + 2) ^ (C * (Nat.clog 2 s + 1)))` for an
absolute constant `C`, by `exists_computableInO_genNoncommABPHittingSet`. -/
theorem exists_computableInO_genNoncommABPHittingSet_sub_one :
    ∃ C : ℕ, ComputableInOWithOutput
      (fun q : ℕ × ℕ => genNoncommABPHittingSet q.1 (q.2 - 1) q.2)
      (encProd encUnary encUnary) encNatMatrixTupleList
      (fun q => (q.1 + q.2 + 2) ^ (C * (Nat.clog 2 q.2 + 1)))
      (fun q => (q.1 + q.2 + 2) ^ (C * (Nat.clog 2 q.2 + 1))) := by
  obtain ⟨C₀, hgen⟩ := exists_computableInO_genNoncommABPHittingSet
  obtain ⟨D, hprep⟩ := (by polytime : ComputableInPolyTime
    (fun q : ℕ × ℕ => (q.1, q.2 - 1, q.2))
    (encProd encUnary encUnary) encNoncommABPParams).exists_computableInO_pow
  have hle (q : ℕ × ℕ) : ((encProd encUnary encUnary q).length + 1) ^ D +
      (q.1 + (q.2 - 1) + q.2 + 2) ^ (C₀ * (Nat.clog 2 (q.2 - 1) + 1)) ≤
        (q.1 + q.2 + 2) ^ ((2 * C₀ + 2 * D + 1) * (Nat.clog 2 q.2 + 1)) := by
    rcases q with ⟨n, s⟩
    dsimp only
    set Q := n + s + 2
    set L := Nat.clog 2 s + 1
    have hQ : 2 ≤ Q := by omega
    have hL : 1 ≤ L := Nat.le_add_left 1 _
    have hQ2 : 2 * Q ≤ Q ^ 2 := by nlinarith
    have hlen : (encProd encUnary encUnary (n, s)).length + 1 ≤ Q ^ 2 := by
      refine le_trans ?_ hQ2
      enc_len
    have h1 : ((encProd encUnary encUnary (n, s)).length + 1) ^ D ≤
        Q ^ ((2 * C₀ + 2 * D) * L) :=
      ((Nat.pow_le_pow_left hlen D).trans_eq (by rw [← pow_mul])).trans
        (Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_mul_of_pos_right _ hL)))
    have hc : C₀ * (Nat.clog 2 (s - 1) + 1) ≤ C₀ * L :=
      Nat.mul_le_mul_left C₀ (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.sub_le s 1)) 1)
    have h2 : (n + (s - 1) + s + 2) ^ (C₀ * (Nat.clog 2 (s - 1) + 1)) ≤
        Q ^ ((2 * C₀ + 2 * D) * L) :=
      ((Nat.pow_le_pow_left ((by omega : _ ≤ 2 * Q).trans hQ2) _).trans_eq
        (by rw [← pow_mul])).trans (Nat.pow_le_pow_right (by omega) (by nlinarith [hc]))
    calc _ ≤ 2 * Q ^ ((2 * C₀ + 2 * D) * L) := by omega
      _ ≤ Q ^ L * Q ^ ((2 * C₀ + 2 * D) * L) :=
        Nat.mul_le_mul_right _ (hQ.trans (Nat.le_self_pow (by omega) Q))
      _ = Q ^ ((2 * C₀ + 2 * D + 1) * L) := by
        rw [← pow_add, Nat.add_mul (2 * C₀ + 2 * D) 1 L, one_mul, Nat.add_comm]
  exact ⟨2 * C₀ + 2 * D + 1, (hgen.comp hprep).mono_le hle hle⟩

end Cslib.Circuits.Arithmetic

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.Circuits.Arithmetic

open FreeAlgebra Cslib.BranchingPrograms

-- Non-vacuity check (general ABP, `s = 2`): the program with one edge labelled `1 + x₀` computes
-- the inhomogeneous `1 + x₀`, which is nonzero at a tuple of `2 × 2` matrices emitted for
-- degree `1` and width `2`.
private example :
    ∃ T ∈ genNoncommABPHittingSet 2 1 2,
      lift ℚ (tupleToMatrices ℚ 2 1 T) (1 + ι ℚ (0 : Fin 2)) ≠ 0 := by
  let P : LabelledBP (NoncommAffineForm ℚ (Fin 2)) 2 :=
    .node .target [(⟨1, fun x => if x = 0 then 1 else 0⟩, 0)]
  have hP : P.value NoncommAffineForm.value = 1 + ι ℚ 0 := by
    change LabelledBP.sums _ (LabelledBP.node .target _) (Fin.last 1) = _
    rw [LabelledBP.sums_node_last]
    simp [NoncommAffineForm.value, Fin.sum_univ_two]
  have hne : (1 + ι ℚ (0 : Fin 2)) ≠ 0 := fun h => by
    simpa using congrArg (lift ℚ fun _ : Fin 2 => (0 : ℚ)) h
  have := exists_mem_genNoncommABPHittingSet_lift_value_ne_zero P (hP ▸ hne)
  rw [hP] at this
  exact this

-- Non-vacuity check (formula): the commutator `x₀ x₁ - x₁ x₀`, as the formula
-- `x₀ x₁ + (-1) (x₁ x₀)` with `4` input leaves and `5` leaves, vanishes at every point of `ℚ²`
-- but not at some tuple of `5 × 5` matrices emitted for degree `4` and width `10`.
private example :
    (∀ a : Fin 2 → ℚ, lift ℚ a (ι ℚ 0 * ι ℚ 1 - ι ℚ 1 * ι ℚ 0) = 0) ∧
      ∃ T ∈ genNoncommABPHittingSet 2 4 10,
        lift ℚ (tupleToMatrices ℚ 2 4 T) (ι ℚ 0 * ι ℚ 1 - ι ℚ 1 * ι ℚ (0 : Fin 2)) ≠ 0 := by
  refine ⟨fun a => by simp [mul_comm], ?_⟩
  let φ : Formula (arithSignature ℚ) 2 :=
    .gate .add ![.gate .mul ![.input 0, .input 1],
      .gate .mul ![.gate (.const (-1)) ![], .gate .mul ![.input 1, .input 0]]]
  have hφ : φ.noncommPolynomial = ι ℚ 0 * ι ℚ 1 - ι ℚ 1 * ι ℚ 0 := by
    simp [φ, sub_eq_add_neg]
  have hne : ι ℚ 0 * ι ℚ 1 - ι ℚ 1 * ι ℚ (0 : Fin 2) ≠ 0 := fun h => by
    have h1 := congrArg (coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) h
    rw [map_sub, coeff_mul_mul_of_isHomogeneous _ _ _ (by simpa using isHomogeneous_ι _),
      coeff_mul_mul_of_isHomogeneous _ _ _ (by simpa using isHomogeneous_ι _)] at h1
    simp [coeff_ι, FreeMonoid.of_injective.eq_iff] at h1
  have := exists_mem_genNoncommABPHittingSet_lift_noncommPolynomial_ne_zero φ (hφ ▸ hne)
  rw [hφ] at this
  exact this

-- Non-vacuity check (inhomogeneous formula): `1 + (x₀ x₁ - x₁ x₀)`, with `4` input leaves and
-- `6` leaves, is nonzero at some tuple of `5 × 5` matrices emitted for degree `4` and width `12`.
private example :
    ∃ T ∈ genNoncommABPHittingSet 2 4 12,
      lift ℚ (tupleToMatrices ℚ 2 4 T) (1 + (ι ℚ 0 * ι ℚ 1 - ι ℚ 1 * ι ℚ (0 : Fin 2))) ≠ 0 := by
  let φ : Formula (arithSignature ℚ) 2 :=
    .gate .add ![.gate (.const 1) ![], .gate .add ![.gate .mul ![.input 0, .input 1],
      .gate .mul ![.gate (.const (-1)) ![], .gate .mul ![.input 1, .input 0]]]]
  have hφ : φ.noncommPolynomial = 1 + (ι ℚ 0 * ι ℚ 1 - ι ℚ 1 * ι ℚ 0) := by
    simp [φ, sub_eq_add_neg]
  have hne : 1 + (ι ℚ 0 * ι ℚ 1 - ι ℚ 1 * ι ℚ (0 : Fin 2)) ≠ 0 := fun h => by
    simpa using congrArg (lift ℚ fun _ : Fin 2 => (0 : ℚ)) h
  have := exists_mem_genNoncommABPHittingSet_lift_noncommPolynomial_ne_zero φ (hφ ▸ hne)
  rw [hφ] at this
  exact this

-- Boundary check (`s = 1`, degree `0`): the one-vertex program computes `1`, which is nonzero at
-- a tuple of `1 × 1` matrices emitted for degree `0` and width `1`, for any number of variables.
private example (n : ℕ) :
    ∃ T ∈ genNoncommABPHittingSet n 0 1, lift ℚ (tupleToMatrices ℚ n 0 T) 1 ≠ 0 :=
  exists_mem_genNoncommABPHittingSet_lift_value_ne_zero
    (LabelledBP.target : LabelledBP (NoncommAffineForm ℚ (Fin n)) 1) one_ne_zero

end Cslib.Circuits.Arithmetic
