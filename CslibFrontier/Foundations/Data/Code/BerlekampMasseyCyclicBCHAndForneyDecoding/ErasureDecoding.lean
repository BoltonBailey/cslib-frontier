/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ChienSearch
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ErasureBerlekampMassey
public import CslibFrontier.Foundations.Data.Code.CoordinateErasures
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Errors-and-erasures decoding from consecutive parity checks

A word `c : Fin n → F` satisfies `r` consecutive parity checks for distinct nonzero locators
`loc` when `∑ i, c i * loc i ^ (b + j) = 0` for all `j < r`.
Over a finite field with `r < n`, these checks define a generalized Reed–Solomon code
of redundancy `r` with column multipliers `loc i ^ b`. The decoder is told a set `E` of erased
positions. The received values there are arbitrary. Outside `E` there may be unknown errors.

Following [Blahut2003], Section 7.5, the Berlekamp–Massey recurrence is initialized with the
erasure locator `∏ i ∈ E, (1 - loc i * X)` and run on the remaining `r - #E` checks. Its output is
the locator of the erasures together with the errors.

## Main results

* `Cslib.Code.BerlekampMasseyBCHForney.mixedCandidate_eq`: an executable alternative for
  the same recovery radius. Scale away erasures, locate the remaining errors with bounded
  synthesis, then recover their union with the erasures by direct products. This original
  variant uses power weights and arbitrary erasure values. It does not implement the Euclidean
  stopping rule in [Roth2006], Problem 6.11, part 7, pp. 207–208.

* `Cslib.Code.BerlekampMasseyBCHForney.recoverOn_eq`: an original application for known
  erasure positions. Only the marked weights must be nonzero. The executable product
  formula isolates one marked symbol at a time without building polynomials.
* `Cslib.Code.BerlekampMasseyBCHForney.erasureBM_eq_locator`: when twice the number of errors
  plus the number of erasures is at most `r`, the erasure-initialized recurrence returns the
  locator of the union of the erased and the erroneous positions, and its length is the size of
  that union.
* `Cslib.Code.BerlekampMasseyBCHForney.erasureBMDecode_eq`: under the same bound,
  `Cslib.Code.BerlekampMasseyBCHForney.erasureBMDecode` returns the codeword.
* `Cslib.Code.BerlekampMasseyBCHForney.erasureBMDecode_eq_of_shorten`: an original application
  to shortened and punctured words. Each puncture costs one check. Restoring a known
  zero costs none.

## Differences from the sources

* [Blahut2003] treats BCH codes with first exponent `1` whose locators are the powers of a root
  of unity, and `2 * t` checks. Here the locators are any distinct nonzero elements of any field,
  and the first exponent `b` and the number `r` of checks are arbitrary.
* [Blahut2003] computes the values by extending the syndromes recursively and inverting a Fourier
  transform. `erasureBMDecode` instead corrects each root position of the locator by Forney's
  formula ([Roth2006], Section 6.5, p. 195), with the product of the locator and the syndrome
  polynomial truncated to degree below `r` as evaluator ([Roth2006], Problem 6.11, part 6).
* [Roth2006], Problem 6.11, allows arbitrary nonzero column multipliers, solves the key equation
  by Euclid's algorithm on the modified syndrome polynomial, and sets erased values to zero. Here
  the multipliers are `loc i ^ b`, the key equation is solved by the recurrence, and erased
  values are arbitrary.
* The length update of the recurrence follows the rule in the text of [Blahut2003], p. 205, not
  the update printed in Figure 7.10; see the module docstring of `ErasureBerlekampMassey`.
* The erasure locator is given as a product. The first `ρ` iterations of Figure 7.10 of
  [Blahut2003], which build it, are not formalized.
* `erasureBMDecode` is a noncomputable function on polynomials, unlike the array-based
  `bmForneyDecode`.

The proof multiplies each symbol by the value at its locator of the monic polynomial whose roots
are the erased locators. This removes the erased positions from the error and uses up one check
per erasure (the modified senseword and modified syndromes of [Blahut2003], p. 203). Ordinary
Berlekamp–Massey correctness then applies to the scaled word, and `ErasureBMState.run_eq`
transports it to the erasure-initialized recurrence.

## References

* [R. E. Blahut, *Algebraic Codes for Data Transmission*][Blahut2003], Section 7.5, pp. 201–205.
* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Section 6.5, p. 195, and Problem 6.11,
  pp. 207–208.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code.BerlekampMasseyBCHForney

open Polynomial Finset Lagrange

variable {F : Type*} [Field F] {n r b t : ℕ} {loc : Fin n → F}

/-- Multiply each symbol by the evaluation of the monic polynomial whose roots are the
erased points. No supplied value at an erased position survives this operation. -/
private noncomputable def scaleErasures (loc : Fin n → F) (E : Finset (Fin n)) (w : Fin n → F) :
    Fin n → F :=
  fun i => w i * (nodal E loc).eval (loc i)

/-- For an arbitrary number of available syndromes, coefficient `s + j` of the product
with the erasure locator is check `j` on the scaled word, where `s` is the erasure count. -/
private theorem coeff_locator_mul_syndrome {S : F[X]} {w : Fin n → F}
    (hS : ∀ k < r, S.coeff k = ∑ i, w i * loc i ^ (b + k))
    (E : Finset (Fin n)) (j : ℕ) (hj : E.card + j < r) :
    (bchLocatorOn loc E * S).coeff (E.card + j) =
      ∑ i, scaleErasures loc E w i * loc i ^ (b + j) := by
  induction E using Finset.induction_on generalizing j with
  | empty => simpa [bchLocatorOn, scaleErasures] using hS j (by simpa using hj)
  | @insert a E ha ih =>
    rw [card_insert_of_notMem ha] at hj ⊢
    have step : bchLocatorOn loc (insert a E) =
        (1 - C (loc a) * X) * bchLocatorOn loc E := prod_insert ha
    rw [step, mul_assoc, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul,
      Nat.add_right_comm E.card 1 j, coeff_X_mul, Nat.add_assoc E.card j 1,
      ih (j + 1) (by omega), ih j (by omega), Finset.mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [scaleErasures, scaleErasures, eval_nodal, eval_nodal, prod_insert ha,
      ← Nat.add_assoc, pow_succ]
    ring

/-- Correct the positions in `U` from consecutive power checks with column weights `v`.
Only values outside `U` need to be reliable. -/
@[expose] def recoverOn (loc v : Fin n → F) (U : Finset (Fin n))
    (w : Fin n → F) (i : Fin n) : F :=
  if i ∈ U then
    let weight := fun j => v j * ∏ a ∈ U.erase i, (loc j - loc a)
    w i - (∑ j, w j * weight j) / weight i
  else w i

/-- Direct recovery needs distinct locators and nonzero weights only at marked
positions. The first `U.card` weighted checks suffice, even when some marked symbols
are already correct. -/
theorem recoverOn_eq {v c w : Fin n → F} {U : Finset (Fin n)}
    (hne : ∀ i ∈ U, v i ≠ 0) (hinj : Set.InjOn loc U)
    (hc : ∀ j < U.card, ∑ i, (c * v) i * loc i ^ j = 0)
    (cover : ∀ i, w i ≠ c i → i ∈ U) :
    recoverOn loc v U w = c := by
  funext i
  by_cases hi : i ∈ U
  · let weight := fun j => v j * ∏ a ∈ U.erase i, (loc j - loc a)
    have hi' : weight i ≠ 0 := by
      refine mul_ne_zero (hne i hi) ?_
      simpa only [nodalWeight_eq_eval_nodal_erase_inv, eval_nodal, ne_eq, inv_eq_zero] using
        nodalWeight_ne_zero hinj hi
    have hz : ∑ j, c j * weight j = 0 := by
      have hS (j : ℕ) (hj : j < U.card) :
          (0 : F[X]).coeff j = ∑ k, (c * v) k * loc k ^ (0 + j) := by
        rw [zero_add, hc j hj, coeff_zero]
      have h := coeff_locator_mul_syndrome hS (U.erase i) 0 (by
        simpa only [add_zero] using card_erase_lt_of_mem hi)
      simpa only [weight, scaleErasures, Pi.mul_apply, eval_nodal, zero_add, pow_zero,
        mul_one, mul_zero, coeff_zero, mul_assoc] using h.symm
    have eq : ∑ j, w j * weight j = (w i - c i) * weight i := by
      rw [← sub_zero (∑ j, w j * weight j), ← hz, ← sum_sub_distrib, sub_mul]
      apply sum_eq_single i _ (by simp)
      intro j _ hji
      by_cases h : w j = c j
      · rw [h, sub_self]
      have hj : j ∈ U.erase i := mem_erase.mpr ⟨hji, cover j h⟩
      have zero : weight j = 0 := by
        dsimp only [weight]
        rw [← eval_nodal, eval_nodal_at_node hj, mul_zero]
      rw [zero, mul_zero, mul_zero, sub_self]
    rw [recoverOn, ite_eq_left hi]
    change w i - (∑ j, w j * weight j) / weight i = _
    rw [eq, mul_div_cancel_right₀ _ hi', sub_sub_cancel]
  · rw [recoverOn, ite_eq_right hi]
    exact not_ne_iff.mp fun h => hi (cover i h)

/-- Filling the marked positions enforces the first `U.card` weighted checks on
any input, even when no codeword is supplied. Only the marked locators must be
distinct and only the marked weights must be nonzero. -/
theorem sum_recoverOn_mul_pow_eq_zero {v : Fin n → F} {U : Finset (Fin n)}
    (hne : ∀ i ∈ U, v i ≠ 0) (hinj : Set.InjOn loc U) (w : Fin n → F) (j : ℕ) (hj : j < U.card) :
    ∑ i, (recoverOn loc v U w * v) i * loc i ^ j = 0 := by
  -- Interpolate the check monomial on the marked coordinates.
  have interp (a : F) : a ^ j = ∑ i ∈ U,
      loc i ^ j / (∏ b ∈ U.erase i, (loc i - loc b)) * ∏ b ∈ U.erase i, (a - loc b) := by
    have hp := eq_interpolate (f := (X : F[X]) ^ j) hinj (by
      rw [degree_X_pow]
      exact_mod_cast hj)
    rw [interpolate_eq_sum] at hp
    simpa only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub] using
      congrArg (Polynomial.eval a) hp
  -- The correction is supported on U and has the same check as the input.
  refine (sub_eq_self (a := ∑ i, w i * v i * loc i ^ j)).mp ?_
  rw [← sum_sub_distrib, ← sum_subset (subset_univ U) (by
    intro i _ hi
    simp [recoverOn, hi])]
  calc
    _ = ∑ i ∈ U, ∑ l, w l * v l * (loc i ^ j / (∏ b ∈ U.erase i, (loc i - loc b)) *
          ∏ b ∈ U.erase i, (loc l - loc b)) := by
      refine sum_congr rfl fun i hi => ?_
      simp only [Pi.mul_apply, recoverOn, hi, ↓reduceIte, sub_mul, sub_sub_cancel,
        div_eq_mul_inv, mul_inv_rev, sum_mul]
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_assoc _ _ (v i)⁻¹, inv_mul_cancel_right₀ (hne i hi)]
      ac_rfl
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun l _ => by rw [← mul_sum, ← interp]

private theorem scale_ne_zero (hinj : Function.Injective loc) {E : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ E) : (nodal E loc).eval (loc i) ≠ 0 :=
  eval_nodal_not_at_node fun _ hj => hinj.ne (ne_of_mem_of_not_mem hj hi).symm

/-- Each erasure consumes one consecutive parity check. -/
private theorem isAlternantBCHWord_scaleErasures {c : Fin n → F} (E : Finset (Fin n))
    (hc : ∀ k < r, ∑ i, c i * loc i ^ (b + k) = 0) (budget : 2 * t + E.card ≤ r) :
    IsAlternantBCHWord loc b t (scaleErasures loc E c) := by
  have hS (k : ℕ) (hk : k < r) : (0 : F[X]).coeff k = ∑ i, c i * loc i ^ (b + k) := by
    rw [coeff_zero, hc k hk]
  intro j
  rw [← coeff_locator_mul_syndrome hS E j.val (by omega), mul_zero, coeff_zero]

variable [DecidableEq F]

/-- Scaling removes precisely the marked positions from the disagreement set. -/
private theorem support_scaleErasures (hinj : Function.Injective loc) (E : Finset (Fin n))
    (w c : Fin n → F) :
    (univ.filter fun i => (scaleErasures loc E w - scaleErasures loc E c) i ≠ 0) =
      disagreementsOutside E w c := by
  refine filter_congr fun i _ => ?_
  rw [Pi.sub_apply, sub_ne_zero]
  by_cases hi : i ∈ E
  · simp [scaleErasures, eval_nodal_at_node hi, hi]
  simp [scaleErasures, hi, mul_left_inj' (scale_ne_zero hinj hi)]

omit [DecidableEq F] in
private theorem discrepancy_zero_of_cover {S : F[X]} {w c : Fin n → F}
    (hS : ∀ k < r, S.coeff k = ∑ i, w i * loc i ^ (b + k))
    (hc : ∀ k < r, ∑ i, c i * loc i ^ (b + k) = 0)
    (U : Finset (Fin n)) (cover : ∀ i, w i ≠ c i → i ∈ U)
    {k : ℕ} (lo : U.card ≤ k) (hi : k < r) : (bchLocatorOn loc U * S).coeff k = 0 := by
  classical
  have eq : scaleErasures loc U w = scaleErasures loc U c := by
    funext i
    by_cases he : w i = c i
    · rw [scaleErasures, scaleErasures, he]
    simp [scaleErasures, eval_nodal_at_node (cover i he)]
  have hz (j : ℕ) (hj : j < r) : (0 : F[X]).coeff j = ∑ i, c i * loc i ^ (b + j) := by
    rw [coeff_zero, hc j hj]
  rw [← Nat.add_sub_of_le lo, coeff_locator_mul_syndrome hS U _ (by omega), eq,
    ← coeff_locator_mul_syndrome hz U _ (by omega), mul_zero, coeff_zero]

/-- **Berlekamp–Massey initialized with the erasure locator** ([Blahut2003], Section 7.5,
pp. 203–205). Starting with the known erasures and consuming every remaining check gives the
locator of their union with the unknown errors. This includes erased positions with
zero error magnitude and permits any surplus of checks, odd or even. -/
theorem erasureBM_eq_locator (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {w c : Fin n → F} {S : F[X]} (E : Finset (Fin n))
    (hS : ∀ k < r, S.coeff k = ∑ i, w i * loc i ^ (b + k))
    (hc : ∀ k < r, ∑ i, c i * loc i ^ (b + k) = 0)
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    let U := E ∪ disagreementsOutside E w c
    let st := ErasureBMState.run (bchLocatorOn loc E) E.card S (r - E.card)
    st.len = U.card ∧ st.locator = bchLocatorOn loc U := by
  let D := disagreementsOutside E w c
  let U := E ∪ D
  let run := ErasureBMState.run (bchLocatorOn loc E) E.card S
  have disj := disjoint_disagreementsOutside E w c
  have hcard : U.card = E.card + D.card := card_union_of_disjoint disj
  change 2 * D.card + E.card ≤ r at budget
  suffices ∀ m, 2 * D.card ≤ m → m ≤ r - E.card →
      (run m).len = U.card ∧ (run m).locator = bchLocatorOn loc U from
    this _ (by omega) le_rfl
  intro m hmin
  induction m, hmin using Nat.le_induction with
  | base =>
    intro _
    let e := scaleErasures loc E w - scaleErasures loc E c
    let syn := fun j => (bchLocatorOn loc E * S).coeff (E.card + j)
    have he : cyclicWordWeight e = D.card := congrArg Finset.card (support_scaleErasures hinj E w c)
    have hs := isAlternantBCHWord_scaleErasures E hc budget
    obtain ⟨hlen, hpoly, _⟩ := berlekampMassey_eq_locator_evaluator loc hne hinj b D.card
      hs he.le (syn := syn) (fun j hj => by
        unfold e syn
        rw [add_sub_cancel, coeff_locator_mul_syndrome hS E j (by omega)])
    rw [bchErrorLocator,
      show (univ.filter fun i => e i ≠ 0) = D from support_scaleErasures hinj E w c] at hpoly
    unfold run
    rw [ErasureBMState.run_eq]
    change E.card + (berlekampMasseyLFSR syn _).len = U.card ∧
      bchLocatorOn loc E * (berlekampMasseyLFSR syn _).connectionPoly = bchLocatorOn loc U
    rw [hlen, he, hcard, hpoly, bchLocatorOn, bchLocatorOn, bchLocatorOn, prod_union disj]
    exact ⟨rfl, rfl⟩
  | succ m hm ih =>
    intro h
    obtain ⟨hlen, hloc⟩ := ih (by omega)
    have hz := discrepancy_zero_of_cover hS hc U (mem_union_disagreementsOutside_of_ne E)
      (k := E.card + m) (by omega) (by omega)
    change (ErasureBMState.step _ _ _ (run m)).len = _ ∧
      (ErasureBMState.step _ _ _ (run m)).locator = _
    simp [ErasureBMState.step, hloc, hz, hlen]

/-- Mixed decoding by the erasure-initialized recurrence on the original syndromes,
reciprocal root search, and Forney correction. The decoder consumes all `r` checks and
does not need an estimate of the number of unknown errors. It is a noncomputable function on
polynomials. -/
@[expose] noncomputable def erasureBMDecode (loc : Fin n → F) (b r : ℕ)
    (E : Finset (Fin n)) (w : Fin n → F) : Fin n → F :=
  let S := bchSyndromePrefix loc b r w
  let Λ := (ErasureBMState.run (bchLocatorOn loc E) E.card S (r - E.card)).locator
  let Ω := (Λ * S) %ₘ (X ^ r)
  fun i =>
    let x := (loc i)⁻¹
    if Λ.eval x = 0 then
      w i - (-loc i * (loc i ^ b)⁻¹ * Ω.eval x * (Λ.derivative.eval x)⁻¹)
    else w i

/-- **Errors-and-erasures decoding** ([Blahut2003], Section 7.5, pp. 201–205; the bound is that
of [Roth2006], Problem 6.11, with `d - 1 = r`). Direct recovery with consecutive parity checks.
The erasures need not be errors, and every received value at an erased position is allowed. -/
theorem erasureBMDecode_eq (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {w c : Fin n → F} {E : Finset (Fin n)}
    (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    erasureBMDecode loc b r E w = c := by
  let U := E ∪ disagreementsOutside E w c
  have size : U.card ≤ r := (card_union_le _ _).trans (by omega)
  have hloc := (erasureBM_eq_locator hne hinj E
    (fun _ hj => bchSyndromePrefix_coeff loc b r w hj) hc budget).2
  funext i
  simp only [erasureBMDecode, hloc, bchLocatorOn_eval_inv_eq_zero_iff hne hinj]
  by_cases hi : i ∈ U
  · rw [ite_eq_left hi, ← (forney_formula_of_cover hne hinj hc U
      (mem_union_disagreementsOutside_of_ne E) size hi).2,
      sub_sub_cancel]
  rw [ite_eq_right hi]
  exact not_ne_iff.mp fun h => hi (mem_union_disagreementsOutside_of_ne E i h)

/-- Direct mixed decoding after restoring shortened zeros and designating punctured
positions as erasures. Only the redundancy remaining after puncturing is available. -/
theorem erasureBMDecode_eq_of_shorten {m l : ℕ}
    (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    (kept : Fin m ↪ Fin n) (sent : Fin l ↪ Fin m) {E : Finset (Fin l)}
    {c : Fin n → F} (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    {x rx : Fin l → F} (restore : extend sent x = c ∘ kept)
    (budget : 2 * (disagreementsOutside E rx x).card + E.card + (n - m) ≤ r) :
    erasureBMDecode loc b r ((univ.map kept)ᶜ ∪ E.map (sent.trans kept))
      (extend kept (extend sent rx)) = c := by
  apply erasureBMDecode_eq hne hinj hc
  rw [← map_map, card_erasures_puncture, disagreementsOutside_puncture]
  simp only [extend_emb, ← Function.comp_def (f := c) (g := kept), ← restore,
    disagreementsOutside_extend, card_map, Fintype.card_fin]
  omega

/-! ### Executable recovery by scaling away the erasures -/

-- Store the scaled symbols and checks once before synthesis.
private def locateOutside (loc : Fin n → F) (b t : ℕ) (E : Finset (Fin n))
    (w : Fin n → F) : Option (Finset (Fin n)) :=
  let scaled := Vector.ofFn fun i => w i * ∏ a ∈ E, (loc i - loc a)
  let checks := Array.ofFn fun j : Fin (2 * t) =>
    ∑ i : Fin n, scaled[i.val] * loc i ^ (b + j.val)
  let syn := fun j => if h : j < checks.size then checks[j] else 0
  (boundedBerlekampMassey t syn (2 * t)).map fun result =>
    chienSearch (fun i => (loc i)⁻¹) result.conn

private theorem locateOutside_eq (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {E : Finset (Fin n)} {c w : Fin n → F}
    (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    locateOutside loc b ((r - E.card) / 2) E w = some (disagreementsOutside E w c) := by
  let t := (r - E.card) / 2
  have good := isAlternantBCHWord_scaleErasures E hc (by dsimp [t]; omega : 2 * t + E.card ≤ r)
  have weight : cyclicWordWeight (scaleErasures loc E w - scaleErasures loc E c) ≤ t := by
    rw [cyclicWordWeight, support_scaleErasures hinj]
    dsimp [t]
    omega
  unfold locateOutside
  extract_lets scaled checks syn
  have hsyn (j : ℕ) (hj : j < 2 * t) :
      syn j = ∑ i, scaleErasures loc E w i * loc i ^ (b + j) := by
    dsimp only [t] at hj
    simp [syn, checks, scaled, hj, scaleErasures, eval_nodal]
  have found := boundedBerlekampMassey_chienSearch hne hinj id good weight hsyn
  have h := congrArg (Option.map Prod.snd) found
  have hs := support_scaleErasures hinj E w c
  simp only [Pi.sub_apply, sub_ne_zero] at hs
  simpa only [Option.map_map, Option.map_some, Function.comp_def, id, hs] using h

/-- A full-word candidate for `r` consecutive checks. Overflow or more than `r`
erasures leaves the input unchanged. Beyond the mixed radius the caller must
validate the candidate, including membership in the desired code. -/
def mixedCandidate (loc : Fin n → F) (b r : ℕ) (E : Finset (Fin n))
    (w : Fin n → F) : Vector F n :=
  if E.card ≤ r then
    match locateOutside loc b ((r - E.card) / 2) E w with
    | some D => Vector.ofFn (recoverOn loc (fun i => loc i ^ b) (E ∪ D) w)
    | none => Vector.ofFn w
  else Vector.ofFn w

/-- Every symbol is recovered when twice the number of errors outside the
erasures plus the number of erasures is at most the number of checks. -/
theorem mixedCandidate_eq (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {E : Finset (Fin n)} {c w : Fin n → F}
    (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    mixedCandidate loc b r E w = Vector.ofFn c := by
  have size : (E ∪ disagreementsOutside E w c).card ≤ r :=
    (card_union_le _ _).trans (by omega)
  rw [mixedCandidate, ite_eq_left (by omega), locateOutside_eq hne hinj hc budget]
  refine congrArg Vector.ofFn (recoverOn_eq (fun i _ => pow_ne_zero b (hne i)) hinj.injOn
    (fun j hj => ?_) (mem_union_disagreementsOutside_of_ne E))
  simpa only [Pi.mul_apply, pow_add, mul_assoc] using hc j (lt_of_lt_of_le hj size)

end Cslib.Code.BerlekampMasseyBCHForney
