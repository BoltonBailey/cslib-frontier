/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import Cslib.Init
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Prod

/-!
# Combination and filter generators: the correlation and algebraic attacks

Stinson and Paterson describe two ways to make a keystream from linear feedback shift registers
over `ℤ₂` (Mathlib's `LinearRecurrence`) and an attack on each [Stinson and Paterson, §4.8,
pp. 122–130][StinsonPaterson2019].

**The correlation attack.** A combination generator feeds the outputs of several registers to a
combining function. Their example is the majority function of three bits, which agrees with each
input for 6 of the 8 inputs, so with probability `3/4` when the inputs are uniform
(`card_majority_eq`). The key is the three registers' initial contents, and one register can be
searched for alone, by how often its output agrees with the keystream [Stinson and Paterson, §4.8.1,
pp. 123–127][StinsonPaterson2019]. They assume each input triple equally likely (p. 124); here the
other inputs are also taken independent across positions. Then for any combining function the
expected agreement of a guess with the keystream is the sum over positions of the probability that
the function outputs the guessed bit there (`card_mul_sum_card_agree`). For the majority function it
is `N/4 + A/2` over `N` positions, `A` the positions where the guess agrees with the register
(`four_mul_sum_card_majority`), so it is largest exactly when the guess is the register's output
(`four_mul_sum_card_majority_eq_iff`). With `N` at least the register's order, a register's output
over `N` positions fixes its initial contents, so the correct initial contents are the only ones of
largest expected agreement (`correlation_attack`). The book's claim that a wrong guess agrees about
half the time, and the bound it cites on how many bits suffice (p. 127), are not formalized.

**The algebraic attack.** A filter generator outputs a function `f` of the register's contents.
Since a clock is linear, every output bit is `f` of linear forms in the initial contents, so a
polynomial of degree at most `deg f` in them (`filter_output_mem_degreeLE`), reducing `z²` to `z`
over `ℤ₂`. Replacing each monomial by an unknown gives linear equations (linearization), and when
the coefficient matrix is injective the outputs determine the initial contents
(`eq_of_linearization`). The unknowns are the monomials in between one and `d` cells, of which
there are `∑_{i=1}^{d} (m choose i)` (`card_monomials`) [Stinson and Paterson, §4.8.2,
pp. 127–130][StinsonPaterson2019]. Stinson and Paterson say that `O(m^d)` keystream bits are
needed; the formalization proves that the outputs determine the contents when the equations are
independent, not how many outputs make them so.

## Main definitions

* `majority`: the majority function of three bits.
* `stateMonomial T`: the product of the cells in `T`, as a function of the register's contents.
* `degreeLE m d`: the functions of `m` cells that are sums of monomials in at most `d` cells.
* `Monomials m d`: the monomials in between one and `d` cells.

## Main results

* `card_majority_eq`: the majority function agrees with each input on three of its four values.
* `card_mul_sum_card_agree`, `four_mul_sum_card_majority`, `four_mul_sum_card_majority_le`,
  `four_mul_sum_card_majority_eq_iff`, `correlation_attack`: the correlation attack.
* `comp_mem_degreeLE`, `mkSol_mem_degreeLE`, `filter_output_mem_degreeLE`: the outputs of a filter
  generator have the filter's degree.
* `exists_eq_add_sum`, `eq_of_linearization`, `card_monomials`: linearization.

## References

* [D. R. Stinson, M. B. Paterson, *Cryptography: Theory and Practice*][StinsonPaterson2019]
-/

public section

open Finset

namespace Cslib.Crypto.PRG.NonlinearGenerators

/-! ### The correlation attack -/

section Correlation

variable {α β γ : Type*} [Fintype β] [DecidableEq γ] {N : ℕ}

/-- Fixing one coordinate of a word leaves the others free: the words whose `i`-th letter
satisfies `P`, counted against all letters. -/
private theorem card_filter_apply_mul_card (i : Fin N) (P : β → Prop) [DecidablePred P] :
    #{x : Fin N → β | P (x i)} * Fintype.card β = #{y | P y} * Fintype.card β ^ N := by
  classical
  let e := Equiv.piSplitAt i (fun _ : Fin N => β)
  have h1 : #{x : Fin N → β | P (x i)} = #{p : β × ({j // j ≠ i} → β) | P p.1} :=
    Finset.card_equiv e (by simp [e, Equiv.piSplitAt_apply])
  have h2 : #{p : β × ({j // j ≠ i} → β) | P p.1} =
      #{y | P y} * Fintype.card ({j // j ≠ i} → β) := by
    rw [show (univ.filter fun p : β × ({j // j ≠ i} → β) => P p.1) = univ.filter P ×ˢ univ by
      ext; simp, card_product, card_univ]
  have h3 : Fintype.card β ^ N = Fintype.card β * Fintype.card ({j // j ≠ i} → β) := by
    rw [← Fintype.card_prod, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  rw [h1, h2, h3]
  ring

/-- **The expected agreement of a guess.** A combining function `f` takes the targeted register's
output `a i` and the other inputs `x i`. Summed over all values of the other inputs at every
position (uniform, independent inputs), `|β|` times the total number of positions where the output
agrees with a guess `g` is `|β|^N` times the sum over positions of the number of other inputs for
which `f` outputs `g i`. -/
theorem card_mul_sum_card_agree (f : α → β → γ) (a : Fin N → α) (g : Fin N → γ) :
    Fintype.card β * ∑ x : Fin N → β, #{i | f (a i) (x i) = g i} =
      Fintype.card β ^ N * ∑ i, #{y | f (a i) y = g i} := by
  classical
  have hx : ∀ x : Fin N → β, #{i | f (a i) (x i) = g i} =
      ∑ i, if f (a i) (x i) = g i then 1 else 0 := fun x => card_filter _ _
  simp_rw [hx]
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter, mul_comm, card_filter_apply_mul_card i (fun y => f (a i) y = g i), mul_comm]

/-- The majority function of three bits over `ℤ₂`, with the targeted register's bit first. -/
@[expose] def majority (b : ZMod 2) (x : Fin 2 → ZMod 2) : ZMod 2 := b * x 0 + b * x 1 + x 0 * x 1

/-- The majority function agrees with its first input for three of the four values of the other
two, so with probability `3/4` [Stinson and Paterson, §4.8.1, p. 124][StinsonPaterson2019], and
gives the other bit for one. -/
theorem card_majority_eq (b c : ZMod 2) :
    #{y | majority b y = c} = if c = b then 3 else 1 := by
  revert b c
  decide

/-- **The expected agreement under the majority function.** With uniform other inputs, a guess
`g` agrees with the output of the majority function on `N/4 + A/2` positions on average, `A` the
positions where `g` agrees with the targeted register's output `a`. -/
theorem four_mul_sum_card_majority (a g : Fin N → ZMod 2) :
    4 * ∑ x : Fin N → Fin 2 → ZMod 2, #{i | majority (a i) (x i) = g i} =
      4 ^ N * (N + 2 * #{i | g i = a i}) := by
  have h := card_mul_sum_card_agree majority a g
  have h4 : Fintype.card (Fin 2 → ZMod 2) = 4 := by simp
  rw [h4] at h
  rw [h]
  congr 1
  simp_rw [card_majority_eq]
  rw [card_filter, mul_sum]
  calc (∑ i, if g i = a i then 3 else 1) = ∑ i : Fin N, (1 + 2 * if g i = a i then 1 else 0) :=
        sum_congr rfl fun i _ => by split_ifs <;> rfl
    _ = _ := by rw [sum_add_distrib]; simp

/-- The expected agreement is at most `3N/4`. -/
theorem four_mul_sum_card_majority_le (a g : Fin N → ZMod 2) :
    4 * ∑ x : Fin N → Fin 2 → ZMod 2, #{i | majority (a i) (x i) = g i} ≤ 4 ^ N * (3 * N) := by
  rw [four_mul_sum_card_majority]
  have : #{i | g i = a i} ≤ N := (card_filter_le _ _).trans (by simp)
  gcongr
  omega

/-- It is `3N/4` exactly when the guess is the targeted register's output. -/
theorem four_mul_sum_card_majority_eq_iff (a g : Fin N → ZMod 2) :
    4 * ∑ x : Fin N → Fin 2 → ZMod 2, #{i | majority (a i) (x i) = g i} = 4 ^ N * (3 * N) ↔
      g = a := by
  rw [four_mul_sum_card_majority, Nat.mul_left_cancel_iff (by positivity)]
  have : #{i | g i = a i} ≤ N := (card_filter_le _ _).trans (by simp)
  constructor
  · intro h
    have hc : #{i | g i = a i} = Fintype.card (Fin N) := by simp; omega
    rw [card_eq_iff_eq_univ] at hc
    funext i
    have := hc ▸ mem_univ i
    simpa using this
  · rintro rfl
    simp
    ring

/-- **The correlation attack.** A register of order at most `N` with initial contents `s` feeds
the majority function. Among all initial contents `s'`, its output over `N` positions has the
largest expected agreement with the keystream, `3N/4`, exactly when `s' = s` [Stinson and
Paterson, §4.8.1, pp. 124–125][StinsonPaterson2019]. -/
theorem correlation_attack (E : LinearRecurrence (ZMod 2)) (s s' : Fin E.order → ZMod 2)
    (hN : E.order ≤ N) :
    4 * ∑ x : Fin N → Fin 2 → ZMod 2,
        #{i : Fin N | majority (E.mkSol s i) (x i) = E.mkSol s' i} = 4 ^ N * (3 * N) ↔
      s' = s := by
  rw [four_mul_sum_card_majority_eq_iff (fun i : Fin N => E.mkSol s i)
    (fun i : Fin N => E.mkSol s' i)]
  constructor
  · intro h
    funext j
    have := congr_fun h ⟨j, lt_of_lt_of_le j.isLt hN⟩
    simpa [LinearRecurrence.mkSol_eq_init] using this
  · rintro rfl
    rfl

end Correlation

/-! ### The algebraic attack -/

section Algebraic

variable {m : ℕ}

/-- The monomial `∏_{t ∈ T} z_t`, as a function of the contents `z` of a register. -/
@[expose] def stateMonomial (T : Finset (Fin m)) (z : Fin m → ZMod 2) : ZMod 2 := ∏ t ∈ T, z t

/-- Over `ℤ₂` a monomial is `1` exactly when every cell in it is `1`. -/
theorem stateMonomial_eq (T : Finset (Fin m)) (z : Fin m → ZMod 2) :
    stateMonomial T z = if ∀ t ∈ T, z t = 1 then 1 else 0 := by
  unfold stateMonomial
  split_ifs with h
  · exact prod_eq_one h
  · push Not at h
    obtain ⟨t, ht, hz⟩ := h
    exact prod_eq_zero ht (by revert hz; generalize z t = x; revert x; decide)

/-- Over `ℤ₂`, `z² = z`, so the product of two monomials is the monomial of the union. -/
theorem stateMonomial_mul (T U : Finset (Fin m)) :
    stateMonomial T * stateMonomial U = stateMonomial (T ∪ U) := by
  funext z
  simp only [Pi.mul_apply, stateMonomial_eq, mem_union]
  split_ifs <;> simp_all [or_imp, forall_and]

/-- The functions of degree at most `d`: sums of monomials in at most `d` cells. -/
def degreeLE (m d : ℕ) : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) {F | ∃ T : Finset (Fin m), #T ≤ d ∧ F = stateMonomial T}

/-- A monomial in at most `d` cells has degree at most `d`. -/
theorem stateMonomial_mem_degreeLE {T : Finset (Fin m)} {d : ℕ} (h : #T ≤ d) :
    stateMonomial T ∈ degreeLE m d :=
  Submodule.subset_span ⟨T, h, rfl⟩

/-- A function of degree at most `d` has degree at most any `e ≥ d`. -/
theorem degreeLE_mono {d e : ℕ} (h : d ≤ e) : degreeLE m d ≤ degreeLE m e :=
  Submodule.span_mono fun _ ⟨T, hT, hF⟩ => ⟨T, hT.trans h, hF⟩

/-- Degrees add under products. -/
theorem mul_mem_degreeLE {d e : ℕ} {F G : (Fin m → ZMod 2) → ZMod 2} (hF : F ∈ degreeLE m d)
    (hG : G ∈ degreeLE m e) : F * G ∈ degreeLE m (d + e) := by
  have := Submodule.mul_mem_mul hF hG
  rw [degreeLE, degreeLE, Submodule.span_mul_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨_, ⟨T, hT, rfl⟩, _, ⟨U, hU, rfl⟩, rfl⟩
  dsimp only
  rw [stateMonomial_mul]
  exact stateMonomial_mem_degreeLE ((card_union_le _ _).trans (add_le_add hT hU))

/-- **Degree under a linear change of cells.** If every cell of `L z` is a function of degree at
most one of `z`, then `F ∘ L` has at most the degree of `F`. -/
theorem comp_mem_degreeLE {m' d : ℕ} {F : (Fin m' → ZMod 2) → ZMod 2} (hF : F ∈ degreeLE m' d)
    (L : (Fin m → ZMod 2) → Fin m' → ZMod 2) (hL : ∀ t, (fun z => L z t) ∈ degreeLE m 1) :
    (fun z => F (L z)) ∈ degreeLE m d := by
  have hprod : ∀ T : Finset (Fin m'), (fun z => stateMonomial T (L z)) ∈ degreeLE m #T := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : (fun z => stateMonomial (∅ : Finset (Fin m')) (L z)) =
          stateMonomial (∅ : Finset (Fin m)) := by
        funext
        simp [stateMonomial]
      rw [this]
      exact stateMonomial_mem_degreeLE le_rfl
    | insert t T ht ih =>
      rw [card_insert_of_notMem ht, add_comm]
      convert mul_mem_degreeLE (hL t) ih using 1
      funext z
      simp [stateMonomial, prod_insert ht]
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨T, hT, rfl⟩ := hF
    exact degreeLE_mono hT (hprod T)
  | zero => exact zero_mem _
  | add F G _ _ hF hG => exact add_mem hF hG
  | smul c F _ hF => exact Submodule.smul_mem _ c hF

/-- Every term of a register's output has degree at most one in its initial contents: Stinson and
Paterson's state after `n` clocks, `(z₀, …, z_{m−1}) Aⁿ` [Stinson and Paterson, §4.8.2,
p. 128][StinsonPaterson2019]. -/
theorem mkSol_mem_degreeLE (E : LinearRecurrence (ZMod 2)) (k : ℕ) :
    (fun z => E.mkSol z k) ∈ degreeLE E.order 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < E.order
    · convert stateMonomial_mem_degreeLE (T := {⟨k, hk⟩}) (d := 1) (by simp) using 1
      funext z
      simp only [stateMonomial, prod_singleton]
      exact E.mkSol_eq_init z ⟨k, hk⟩
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + E.order := ⟨k - E.order, by omega⟩
      have : (fun z => E.mkSol z (n + E.order)) =
          ∑ i, E.coeffs i • fun z => E.mkSol z (n + i) := by
        funext z
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact E.is_sol_mkSol z n
      rw [this]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (ih _ (by have := i.isLt; omega))

/-- **The outputs of a filter generator.** If the filter has degree at most `d`, so does every
output bit as a function of the initial contents: Stinson and Paterson's polynomial equations
`yₙ = f((z₀, …, z_{m−1}) Aⁿ)` [Stinson and Paterson, §4.8.2, pp. 128–129][StinsonPaterson2019]. -/
theorem filter_output_mem_degreeLE (E : LinearRecurrence (ZMod 2)) {d : ℕ}
    {f : (Fin E.order → ZMod 2) → ZMod 2} (hf : f ∈ degreeLE E.order d) (n : ℕ) :
    (fun z => f fun j => E.mkSol z (n + j)) ∈ degreeLE E.order d :=
  comp_mem_degreeLE hf _ fun j => mkSol_mem_degreeLE E (n + j)

/-- The monomials in between one and `d` cells: the unknowns after linearization. -/
abbrev Monomials (m d : ℕ) := {T : Finset (Fin m) // T.Nonempty ∧ #T ≤ d}

/-- A function of degree at most `d` is a constant plus a combination of the monomials in between
one and `d` cells. -/
theorem exists_eq_add_sum {d : ℕ} {F : (Fin m → ZMod 2) → ZMod 2} (hF : F ∈ degreeLE m d) :
    ∃ (c : ZMod 2) (C : Monomials m d → ZMod 2),
      ∀ z, F z = c + ∑ T, C T * stateMonomial T.val z := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨T, hT, rfl⟩ := hF
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, 0, fun z => by simp [stateMonomial]⟩
    · refine ⟨0, Pi.single ⟨T, hne, hT⟩ 1, fun z => ?_⟩
      simp [Pi.single_apply]
  | zero => exact ⟨0, 0, fun z => by simp⟩
  | add F G _ _ hF hG =>
    obtain ⟨c, C, h⟩ := hF
    obtain ⟨c', C', h'⟩ := hG
    exact ⟨c + c', C + C', fun z => by simp [h, h', add_mul, sum_add_distrib]; ring⟩
  | smul a F _ hF =>
    obtain ⟨c, C, h⟩ := hF
    exact ⟨a * c, a • C, fun z => by simp [h, mul_add, mul_sum, mul_assoc]⟩

/-- **Linearization.** Write each of `N` output bits as a constant plus a combination, with
coefficients `C`, of the monomials in between one and `d` cells. If `C` is injective, the outputs
determine the initial contents: two contents with the same outputs are equal [Stinson and Paterson,
§4.8.2, pp. 129–130][StinsonPaterson2019]. -/
theorem eq_of_linearization {N d : ℕ} (hd : 1 ≤ d) (F : Fin N → (Fin m → ZMod 2) → ZMod 2)
    (c : Fin N → ZMod 2) (C : Matrix (Fin N) (Monomials m d) (ZMod 2))
    (hF : ∀ n z, F n z = c n + ∑ T, C n T * stateMonomial T.val z)
    (hC : Function.Injective C.mulVec)
    {z z' : Fin m → ZMod 2} (h : ∀ n, F n z = F n z') : z = z' := by
  have hv : (fun T : Monomials m d => stateMonomial T.val z) = fun T => stateMonomial T.val z' := by
    apply hC
    funext n
    have := h n
    rw [hF, hF] at this
    simpa [Matrix.mulVec, dotProduct] using add_left_cancel this
  funext t
  have := congr_fun hv ⟨{t}, singleton_nonempty t, by simpa using hd⟩
  simpa [stateMonomial] using this

/-- There are `∑_{i=1}^{d} (m choose i)` monomials in between one and `d` of `m` cells, the
unknowns after linearization [Stinson and Paterson, §4.8.2, p. 130][StinsonPaterson2019]. -/
theorem card_monomials (m d : ℕ) :
    Fintype.card (Monomials m d) = ∑ i ∈ Icc 1 d, m.choose i := by
  rw [Fintype.card_subtype, card_filter, ← powerset_univ]
  simp_rw [← card_pos]
  rw [sum_powerset_apply_card (fun k => if 0 < k ∧ k ≤ d then 1 else 0), card_univ,
    Fintype.card_fin]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  apply sum_subset
  · intro k
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  · intro k hk hk'
    simp only [mem_filter, mem_range, mem_Icc, not_and] at hk hk'
    exact Nat.choose_eq_zero_of_lt (by omega)

end Algebraic

end Cslib.Crypto.PRG.NonlinearGenerators
