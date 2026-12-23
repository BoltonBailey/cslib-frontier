/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Tseitin
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Tseitin
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import Mathlib.Tactic.Ring

/-!
# Characteristic-2 Tseitin `PCR` size upper bounds and separation from `Resolution`

Over any commutative ring `R` of characteristic `2` (`[CharP R 2]`), the Boolean clause polynomials
of an odd-charged Tseitin formula sum identically to `1`
(`Cslib.Logic.PL.CNF.sum_toBoolPolys_tseitinFormula`). Translating each clause's Boolean polynomial
under `rename (·, true)` into an `NS` combination of its twin-variable `PCR` polynomial and
`PCR.complementAxiom`s, summing across clauses, and simulating the resulting `NS` refutation via
`Cslib.Logic.PL.PC.exists_refutation_of_ns` yields:

1. **Quadratic-size `PCR` refutations (`char = 2`)**: every odd-charged Tseitin formula with
   maximum vertex incidence `k` has a `PCR` refutation of monomial size `O(|V|²)` over every
   commutative ring of characteristic `2`
   (`Cslib.Logic.PL.CNF.pcr_refutableInSize_tseitinFormula_of_charP_two`).
2. **Unconditional exponential separation of `PCR(char = 2)` from `Resolution`**: combining this
   upper bound (on the formalized twin-variable `PCR` encoding of
   [AlekhnovichBenSassonRazborovWigderson2002]) with the formalized exponential `Resolution` lower
   bound on constant-degree Tseitin expanders
   (`Cslib.Logic.PL.Tseitin.exp_div_le_of_refutableInSize`, after [BenSassonWigderson2001]) gives,
   as a library corollary, constant-width (`≤ 120`) unsatisfiable CNFs with quadratic
   `PCR(char = 2)` refutation size and `exp (n / (960 * 36000²))` `Resolution` refutation size
   (`Cslib.Logic.PL.CNF.exists_tseitin_pcr_charTwo_exp_resolution_separation`). Consequently,
   `Resolution` does not polynomially simulate `PCR` over any commutative ring of characteristic `2`
   (`Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_resolution_of_pcr_charTwo`), complementing
   `Cslib.Logic.PL.CNF.RefutableInSize.pcr_refutableInSize` (`PCR` polynomially simulates
   `Resolution`).

## Main results

* `Cslib.Logic.PL.CNF.pcr_refutableInSize_tseitinFormula_of_charP_two`: quadratic `PCR` refutation
  size for odd-charged Tseitin formulas in characteristic `2`.
* `Cslib.Logic.PL.CNF.exists_tseitin_pcr_charTwo_exp_resolution_separation`: quantitative
  exponential separation between `PCR(char = 2)` and `Resolution` on constant-width Tseitin
  expanders.
* `Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_resolution_of_pcr_charTwo`: `Resolution` does
  not polynomially simulate `PCR` over any commutative ring of characteristic `2`.

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space complexity in propositional
  calculus*][AlekhnovichBenSassonRazborovWigderson2002]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow — resolution made
  simple*][BenSassonWigderson2001]
-/

namespace Cslib.Logic.PL.CNF

universe u

open Finset MvPolynomial Cslib.Logic.PL.Algebraic

private theorem exists_ns_rename_toBoolPoly_diff {V R : Type*} [DecidableEq V] [CommRing R]
    {F : List (MvPolynomial (Literal V) R)} (hF : ∀ v : V, PCR.complementAxiom v ∈ F)
    (d : Clause V) :
    ∃ (m : MvPolynomial (Literal V) R) (Q : Fin F.length → MvPolynomial (Literal V) R),
      NS.IsProof F Q (rename (·, true) (d.toBoolPoly R) - m * d.toPCRPoly R) ∧
      m.support.card ≤ 2 ^ d.length ∧ d.width + m.totalDegree ≤ d.length ∧
      NS.size F Q ≤ 3 * d.length * 2 ^ d.length ∧ NS.degree F Q ≤ d.length := by
  induction d with
  | nil =>
    exact ⟨1, fun _ => 0, by simpa using NS.IsProof.zero F,
      card_support_monomial_le_one 0 1,
      by simp [Clause.width], by simp [NS.size_zero], by simp [NS.degree_zero]⟩
  | cons l d ih =>
    obtain ⟨m, Q, hQ, hms, hmd, hQs, hQd⟩ := ih
    simp only [List.length_cons, Clause.toBoolPoly_cons, ← Literal.truthPoly_negate, map_mul]
    let a : MvPolynomial (Literal V) R := rename (·, true) (Literal.truthPoly R l.negate)
    have has : a.support.card ≤ 2 :=
      (support_rename_of_injective (R := R) (Prod.mk_left_injective (α := V) true) ▸
        Finset.card_image_le).trans (Literal.card_support_truthPoly_le l.negate)
    have ha_deg : a.totalDegree ≤ 1 :=
      (totalDegree_rename_le _ _).trans (Literal.totalDegree_truthPoly_le l.negate)
    have hmul_s : NS.size F (fun i => a * Q i) ≤ 3 * d.length * 2 ^ (d.length + 1) :=
      (NS.size_mul_left_le F a Q).trans <| (Nat.mul_le_mul has hQs).trans_eq (by ring)
    have hmul_d : NS.degree F (fun i => a * Q i) ≤ d.length + 1 :=
      (NS.degree_mul_left_le F a Q).trans (Nat.add_le_add hQd ha_deg)
    by_cases hl : l ∈ d
    · have hw : Clause.width (l :: d) = Clause.width d := by simp [Clause.width, hl]
      refine ⟨a * m, fun i => a * Q i, ?_,
        (card_support_mul_le _ _).trans <| (Nat.mul_le_mul has hms).trans_eq (by ring),
        (Nat.add_le_add_left (totalDegree_mul a m) _).trans (by omega),
        hmul_s.trans (Nat.mul_le_mul_right _ (by omega)), hmul_d⟩
      convert hQ.mul_left a using 1
      rw [Clause.toPCRPoly_cons_of_mem hl]
      ring
    · have hw : Clause.width (l :: d) = Clause.width d + 1 := by simp [Clause.width, hl]
      have hms' : m.support.card ≤ 2 ^ (d.length + 1) :=
        hms.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
      rcases l with ⟨v, _ | _⟩
      · refine ⟨m, fun i => a * Q i, ?_, hms', by omega,
          hmul_s.trans (Nat.mul_le_mul_right _ (by omega)), hmul_d⟩
        convert hQ.mul_left a using 1
        simp only [a, Clause.toPCRPoly_cons_of_not_mem hl, Std.Internal.Sat.Literal.negate,
          Bool.not_false, Literal.truthPoly, ↓reduceIte, rename_X]
        ring
      · obtain ⟨j₀, hj₀⟩ := List.get_of_mem (hF v)
        let S : Fin F.length → _ := Pi.single j₀ (-(m * Clause.toPCRPoly d R))
        refine ⟨m, fun i => a * Q i + S i, ?_, hms', by omega, ?_, ?_⟩
        · convert (hQ.mul_left a).add (NS.IsProof.single_mul F j₀ _) using 1
          simp only [a, Clause.toPCRPoly_cons_of_not_mem hl, hj₀, Std.Internal.Sat.Literal.negate,
            Bool.not_true, Literal.truthPoly, Bool.false_eq_true, ↓reduceIte, map_sub, map_one,
            rename_X, PCR.complementAxiom]
          ring
        · have hS : NS.size F S ≤ 3 * 2 ^ d.length := by
            rw [NS.size_single, hj₀, support_neg]
            exact Nat.mul_le_mul (PCR.card_support_complementAxiom_le v) <|
              (card_support_mul_le _ _).trans <|
                (Nat.mul_le_mul hms (Clause.card_support_toPCRPoly_le d)).trans_eq (mul_one _)
          exact (NS.size_add_le F _ S).trans <|
            ((Nat.add_le_add hmul_s hS).trans (Nat.add_le_add_left
              (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right two_pos (Nat.le_add_right d.length 1)))
              _)).trans_eq (by ring)
        · refine (NS.degree_add_le F _ S).trans
            (max_le hmul_d <| (NS.degree_single_le F j₀ _).trans ?_)
          have := PCR.totalDegree_complementAxiom_le (R := R) v
          have := Clause.totalDegree_toPCRPoly_le (R := R) d
          have := totalDegree_mul m (Clause.toPCRPoly d R)
          rw [hj₀, totalDegree_neg]
          omega

private theorem exists_ns_rename_toBoolPoly {V R : Type*} [DecidableEq V] [Fintype V]
    [CommRing R] {φ : CNF V} {c : Clause V} (hc : c ∈ φ) :
    ∃ P, NS.IsProof (φ.toPCRPolys R) P (rename (fun v : V => (v, true)) (c.toBoolPoly R)) ∧
      NS.size (φ.toPCRPolys R) P ≤ (3 * c.length + 1) * 2 ^ c.length ∧
      NS.degree (φ.toPCRPolys R) P ≤ c.length := by
  obtain ⟨m, Q, hQ, hms, hmd, hQs, hQd⟩ := exists_ns_rename_toBoolPoly_diff
    (F := φ.toPCRPolys R) (fun v => φ.axioms_subset_toPCRPolys (PCR.complementAxiom_mem_axioms v)) c
  obtain ⟨i₀, hi₀⟩ := List.get_of_mem (CNF.toPCRPoly_mem_toPCRPolys (R := R) hc)
  let S : Fin (φ.toPCRPolys R).length → _ := Pi.single i₀ m
  exact ⟨fun i => Q i + S i,
    by simpa only [hi₀, mul_comm _ m, sub_add_cancel] using
      hQ.add (NS.IsProof.single_mul (φ.toPCRPolys R) i₀ m),
    (NS.size_add_le _ _ S).trans <| (Nat.add_le_add hQs (d := 2 ^ c.length) <| by
      simpa only [S, NS.size_single, hi₀, Nat.one_mul] using
        Nat.mul_le_mul (Clause.card_support_toPCRPoly_le (R := R) c) hms).trans_eq (by ring),
    (NS.degree_add_le _ _ S).trans <| max_le hQd <| (NS.degree_single_le _ i₀ m).trans <|
      (Nat.add_le_add (hi₀ ▸ Clause.totalDegree_toPCRPoly_le c) le_rfl).trans hmd⟩

/-- In characteristic `2`, a Tseitin formula with odd total charge and maximum vertex incidence `k`
has a `PCR` refutation of quadratic monomial size `O(|V|²)`. -/
public theorem pcr_refutableInSize_tseitinFormula_of_charP_two {V E R : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R] [CharP R 2]
    {ends : E → Sym2 V} {χ : V → Bool} {k : ℕ}
    (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k) (h : parityOn univ χ = true) :
    PC.RefutableInSize ((tseitinFormula ends χ).toPCRPolys R)
      (((3 * k + 1) * 2 ^ (2 * k) * Fintype.card V) ^ 2 +
        (k + 1) * ((3 * k + 1) * 2 ^ (2 * k) * Fintype.card V)) := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (by decide)
  let φ := tseitinFormula ends χ
  have hcl_len (i : Fin φ.length) : (φ.get i).length ≤ k :=
    length_le_of_mem_tseitinFormula hk (List.get_mem φ i)
  choose P hP hPs hPd using fun i : Fin φ.length =>
    exists_ns_rename_toBoolPoly (R := R) (List.get_mem φ i)
  have hQone : NS.IsProof (φ.toPCRPolys R) (fun j => ∑ i : Fin φ.length, P i j) 1 := by
    refine (NS.IsProof.sum Finset.univ fun i _ => hP i).trans ?_
    rw [← map_sum, ← Fin.sum_ofFn, ← Function.comp_def (Clause.toBoolPoly R), ← List.map_ofFn,
      List.ofFn_get]
    simpa only [CNF.toBoolPolys, map_one] using congrArg (rename fun e : E => (e, true))
      (sum_toBoolPolys_tseitinFormula (R := R) h)
  have hQsize : NS.size (φ.toPCRPolys R) (fun j => ∑ i : Fin φ.length, P i j) ≤
      (3 * k + 1) * 2 ^ (2 * k) * Fintype.card V :=
    calc _ ≤ ∑ _ : Fin φ.length, (3 * k + 1) * 2 ^ k :=
          (NS.size_sum_le _ _ P).trans <| Finset.sum_le_sum fun i _ =>
            (hPs i).trans (Nat.mul_le_mul
              (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (hcl_len i)) 1)
              (Nat.pow_le_pow_right two_pos (hcl_len i)))
      _ ≤ (Fintype.card V * 2 ^ k) * ((3 * k + 1) * 2 ^ k) := by
          simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
            Nat.mul_le_mul_right _ (length_tseitinFormula_le (χ := χ) hk)
      _ = _ := by
          rw [two_mul, pow_add]
          ring
  obtain ⟨ls, hls, h1, hls_size, -⟩ := PC.exists_refutation_of_ns hQone hQsize
    (NS.degree_sum_le _ Finset.univ P fun i _ => (hPd i).trans (hcl_len i))
  exact ⟨ls, hls, h1, hls_size⟩

/-- **Quantitative exponential separation between `PCR` in characteristic `2` and `Resolution`**:
for every `n ≥ 4392000`, there is an unsatisfiable CNF `φ` on at most `120 * n` variables with at
most `2 ^ 120 * n` clauses of width at most `120` that has a quadratic-size `PCR` refutation over
every commutative ring of characteristic `2`, whereas every `Resolution` refutation of `φ` has size
at least `exp (n / (960 * 36000²))`.

This is a library corollary combining `pcr_refutableInSize_tseitinFormula_of_charP_two` (on the
formalized twin-variable `PCR` encoding of [AlekhnovichBenSassonRazborovWigderson2002]) with the
formalized exponential `Resolution` lower bound `Tseitin.exp_div_le_of_refutableInSize` (after
[BenSassonWigderson2001]). -/
public theorem exists_tseitin_pcr_charTwo_exp_resolution_separation :
    ∀ n ≥ 4392000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      (∀ (R : Type u) [CommRing R] [CharP R 2],
        PC.RefutableInSize (φ.toPCRPolys R)
          ((361 * 2 ^ 240 * n) ^ 2 + 121 * (361 * 2 ^ 240 * n))) ∧
      ∀ s, φ.RefutableInSize s → Real.exp ((n : ℝ) / (960 * 36000 ^ 2)) ≤ s := by
  intro n hn
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, -, hw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  have hodd : parityOn univ χ = true :=
    Bool.eq_true_of_not_eq_false fun h => hunsat ((satisfiable_tseitinFormula_iff hG).2 h)
  refine ⟨m, hm, tseitinFormula ends χ, hlen, hw, hunsat, fun R _ _ => ?_,
    fun _ hs => Tseitin.exp_div_le_of_refutableInSize hn hm hG hdeg he hs⟩
  simpa [Fintype.card_fin] using
    pcr_refutableInSize_tseitinFormula_of_charP_two (R := R) hdeg hodd

/-- **`Resolution` does not polynomially simulate `PCR` in characteristic `2`**: over any
commutative ring `R` of characteristic `2`, no polynomially bounded `f : ℕ → ℕ` turns every `PCR`
refutation of size `s` of a constant-width (`≤ 120`) CNF `φ` into a `Resolution` refutation of
size `f s`.

This is a library corollary of `exists_tseitin_pcr_charTwo_exp_resolution_separation`, combining
the formalized `PCR` encoding ([AlekhnovichBenSassonRazborovWigderson2002]) with the formalized
Ben-Sasson–Wigderson Tseitin `Resolution` lower bound (`Tseitin.exp_div_le_of_refutableInSize`,
[BenSassonWigderson2001]), and complements `CNF.RefutableInSize.pcr_refutableInSize` (`PCR`
polynomially simulates `Resolution`). -/
public theorem not_exists_polynomiallyBounded_resolution_of_pcr_charTwo
    (R : Type u) [CommRing R] [CharP R 2] :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ (m s : ℕ) (φ : CNF (Fin m)),
      (∀ c ∈ φ, c.width ≤ 120) → PC.RefutableInSize (φ.toPCRPolys R) s →
        φ.RefutableInSize (f s) := by
  rintro ⟨f, hf, hsim⟩
  let C : ℕ := 960 * 36000 ^ 2
  obtain ⟨k, hlt, hk1⟩ := ((hf.comp (by fun_prop : PolynomiallyBounded fun k =>
    (361 * 2 ^ 240 * (C * k)) ^ 2 + 121 * (361 * 2 ^ 240 * (C * k)))).eventually_lt_two_pow.and
    (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨m, -, φ, -, hw, -, hpcr, hres⟩ :=
    exists_tseitin_pcr_charTwo_exp_resolution_separation.{u} (C * k) (by grind)
  have hdiv : ((C * k : ℕ) : ℝ) / (960 * 36000 ^ 2) = k := by
    push_cast [C]
    ring
  exact absurd (Nat.cast_lt (α := ℝ).2 hlt)
    (not_lt_of_ge (by
      simpa using (Real.two_pow_le_exp k).trans (hdiv ▸ hres _ (hsim m _ φ hw (hpcr R)))))

end Cslib.Logic.PL.CNF
