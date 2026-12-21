/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Semantic
public import CslibFrontier.Logics.Propositional.Pigeonhole.Bit
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Degree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Data.Nat.Prime.Basic

/-!
# The semantic degree of the bit pigeonhole principle

For `ℓ ≥ 5`, `n = 2 ^ ℓ` and every number `m` of pigeons, a semantic polynomial calculus
refutation over `ZMod 2` of the bit pigeonhole formula (`Cslib.Logic.PL.CNF.bitPigeonhole`) has
degree greater than `n / 6`
(`Cslib.Logic.PL.SemanticPC.two_pow_lt_six_mul_of_refutableInDegree_bitPigeonhole`). This is
Theorem 3.7 of the ECCC preprint TR26-316
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026], which states the bound for all sufficiently
large `n = 2 ^ ℓ` and every `m > n`. For `m ≤ n` the formula is satisfiable, so there is nothing to
refute.

`two_pow_lt_six_mul_of_refutableInDegree_bitPigeonhole` keeps `ℓ ≥ 5`, the hypothesis of
registered Theorem 3.7. The argument below gives `2 ^ ℓ < 6 * d` for every `ℓ ≥ 1`. At `ℓ = 0`
the conclusion is false for `m ≥ 2`: the formula contains the empty clause and has a refutation
of degree `0`.

## Proof

A semantic refutation of degree `d` puts the constant `1` in the cube calculus in degree `3 d`
(`Cslib.Logic.PL.SemanticPC.RefutableInDegree.one_mem_cubeDerivable`). That derivation forces
`2 ^ ℓ ≤ 6 d`
(`Cslib.Logic.PL.SemanticPC.two_pow_le_two_mul_of_one_mem_cubeDerivable_bitPigeonhole`), and the
inequality is strict because `3` does not divide a power of two. Each collision clause is the
indicator of one address on `2 ℓ` coordinates, so a derivation of `1` in degree `e` already has
`2 ℓ ≤ e`. The bound then substitutes into the functional pigeonhole principle. The report
measures the *pigeon degree* of this refutation and translates it line by line (its Appendix A).
Here the translation is a substitution in the formal system: the bit `t` of the address of pigeon
`i` becomes the sum of the variables `x (i, j)` over the holes `j` whose bit `t` is set.

* The substituted polynomials have degree one, so they do not raise the degree of a refutation
  (`Cslib.Logic.PL.PC.RefutableInDegree.aeval_of_totalDegree_le_one`).
* Modulo the axioms of pigeon `i`, the product expressing that the address of `i` is `a` equals
  `x (i, a)`. So each substituted collision clause is derivable from the functional pigeonhole
  principle `Cslib.Logic.PL.Algebraic.algFPHP` in degree `2 ℓ + 1`, and so is each substituted
  Boolean axiom in degree `2`.
* Every refutation of the functional pigeonhole principle with `n` holes has degree at least
  `n / 2 + 1` (`Cslib.Logic.PL.Algebraic.le_of_pc_refutableInDegree_algFPHP`).

## Main results

* `Cslib.Logic.PL.SemanticPC.two_pow_le_two_mul_of_one_mem_cubeDerivable_bitPigeonhole`: if the
  constant `1` is cube-derivable from the bit pigeonhole clause polynomials in degree `e` and
  `1 ≤ ℓ`, then `2 ^ ℓ ≤ 2 e`.
* `Cslib.Logic.PL.SemanticPC.two_pow_lt_six_mul_of_refutableInDegree_bitPigeonhole`: the semantic
  degree lower bound.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Finset Cslib.BitString Cslib.Logic.PL.Algebraic Cslib.Logic.PL.PC

section Substitution

variable {m n ℓ d : ℕ} {R : Type*} [CommRing R]

/-- Two sums of variables of one pigeon multiply to the sum over the common holes, modulo the
functionality and Boolean axioms. -/
private theorem sum_X_mul_sum_X_sub_mem (i : Fin m) (s t : Finset (Fin n)) (hd : 2 ≤ d) :
    (∑ j ∈ s, X (i, j)) * (∑ j ∈ t, X (i, j)) - ∑ j ∈ s ∩ t, X (i, j) ∈
      derivable (algFPHP m n R) d := by
  rw [show (∑ j ∈ s, X (i, j)) * (∑ j ∈ t, X (i, j)) - ∑ j ∈ s ∩ t, X (i, j) =
      ∑ j ∈ s, ∑ j' ∈ t,
        (X (i, j) * X (i, j') - if j = j' then (X (i, j) : MvPolynomial _ R) else 0) by
    simp only [sum_sub_distrib, sum_mul_sum, sum_ite_eq, sum_ite_mem]]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun j' _ => ?_
  split_ifs with h
  · subst h
    simpa only [boolAxiom, sq] using mem_derivable_of_mem
      (algPHP_sublist_algFPHP.subset (boolAxiom_mem_algPHP (i, j)))
      ((totalDegree_boolAxiom_le _).trans hd)
  · simpa only [sub_zero] using
      mem_derivable_of_mem (algPHPFunctionalityAxiom_mem_algFPHP i h) (by total_degree)

/-- The substitution of the proof: the bit `t` of the address of the pigeon `i` becomes the sum of
the variables of `i` over the holes whose bit `t` is set. -/
private noncomputable def addressBit (R : Type*) [CommRing R] (x : Fin m × Fin ℓ) :
    MvPolynomial (Fin m × Fin (2 ^ ℓ)) R :=
  ∑ j ∈ univ.filter (fun j : Fin (2 ^ ℓ) => (j : ℕ).testBit x.2), X (x.1, j)

/-- The factor of the substituted collision clause for the pigeon `i` and the bit `t`. -/
private noncomputable def addressFactor (R : Type*) [CommRing R] (i : Fin m) (a : Fin ℓ → Bool)
    (t : Fin ℓ) : MvPolynomial (Fin m × Fin (2 ^ ℓ)) R :=
  if a t then addressBit R (i, t) else 1 - addressBit R (i, t)

private theorem totalDegree_addressFactor_le (i : Fin m) (a : Fin ℓ → Bool) (t : Fin ℓ) :
    (addressFactor R i a t).totalDegree ≤ 1 := by
  total_degree [addressFactor, addressBit]

/-- Modulo the axioms of the pigeon `i`, the product saying that its address is `a` is the variable
for the hole with the address `a`. -/
private theorem prod_addressFactor_sub_X_mem (i : Fin m) (a : Fin ℓ → Bool) (hd : ℓ + 1 ≤ d)
    (h2 : 2 ≤ d) :
    ∏ t, addressFactor R i a t - X (i, equivFin ℓ a) ∈
      derivable (algFPHP m (2 ^ ℓ) R) d := by
  let B (t : Fin ℓ) : Finset (Fin (2 ^ ℓ)) := univ.filter fun j => (j : ℕ).testBit t = a t
  have hpigeon : (algPHPPigeonPoly i : MvPolynomial (Fin m × Fin (2 ^ ℓ)) R) ∈
      derivable (algFPHP m (2 ^ ℓ) R) d :=
    mem_derivable_of_mem (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP i))
      ((totalDegree_algPHPPigeonPoly_le i).trans (by omega))
  have hT (T : Finset (Fin ℓ)) (hTd : #T + 1 ≤ d) :
      ∏ t ∈ T, addressFactor R i a t - ∑ j ∈ univ.filter (fun j => ∀ t ∈ T, j ∈ B t), X (i, j) ∈
        derivable (algFPHP m (2 ^ ℓ) R) d := by
    induction T using Finset.induction_on with
    | empty => simpa [algPHPPigeonPoly, sumEqOnePoly] using hpigeon
    | insert u T hu ih =>
      rw [card_insert_of_notMem hu] at hTd
      set U := univ.filter fun j => ∀ t ∈ T, j ∈ B t
      set E := ∑ j ∈ U, (X (i, j) : MvPolynomial _ R)
      rw [prod_insert hu, show (univ.filter fun j => ∀ t ∈ insert u T, j ∈ B t) = B u ∩ U by
        simp only [U, mem_insert, forall_eq_or_imp, filter_and, filter_mem_eq_inter, univ_inter]]
      convert add_mem (add_mem
        (mul_mem_derivable (r := addressFactor R i a u) (ih (by omega))
          ((Nat.add_le_add (by total_degree [totalDegree_addressFactor_le] :
              (∏ t ∈ T, addressFactor R i a t - E).totalDegree ≤ max #T 1)
            (totalDegree_addressFactor_le i a u)).trans (by omega)))
        (by
          cases hu' : a u
          · rw [show addressFactor R i a u - ∑ j ∈ B u, X (i, j) = algPHPPigeonPoly i by
              rw [addressFactor, addressBit, algPHPPigeonPoly, sumEqOnePoly,
                ← sum_filter_add_sum_filter_not univ fun j : Fin (2 ^ ℓ) => (j : ℕ).testBit u]
              simp only [B, hu', Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true]
              ring, mul_comm]
            exact mul_mem_derivable hpigeon
              ((Nat.add_le_add (totalDegree_algPHPPigeonPoly_le i)
                (by total_degree : E.totalDegree ≤ 1)).trans (by omega))
          · simp [addressFactor, addressBit, B, hu'] :
          (addressFactor R i a u - ∑ j ∈ B u, X (i, j)) * E ∈ derivable (algFPHP m (2 ^ ℓ) R) d))
        (sum_X_mul_sum_X_sub_mem i (B u) U h2) using 1
      ring
  simpa only [show (univ.filter fun j : Fin (2 ^ ℓ) => ∀ t ∈ (univ : Finset (Fin ℓ)), j ∈ B t) =
      {equivFin ℓ a} from by
        ext j
        simp only [B, mem_univ, mem_filter, true_and, forall_const, mem_singleton,
          ← (equivFin ℓ).symm.injective.eq_iff, Equiv.symm_apply_apply, funext_iff,
          equivFin_symm_apply],
    sum_singleton] using hT univ (by simpa using hd)

/-- Every substituted collision clause is derivable from the functional pigeonhole principle in
degree `2 ℓ + 1`. -/
private theorem aeval_addressBit_bitHoleClause_mem {i i' : Fin m} (h : i ≠ i') (a : Fin ℓ → Bool)
    (hd : 2 * ℓ + 1 ≤ d) (h2 : 2 ≤ d) :
    aeval (addressBit R) ((CNF.bitHoleClause i i' a).toBoolPoly R) ∈
      derivable (algFPHP m (2 ^ ℓ) R) d := by
  have hside (p : Fin m) : ((List.finRange ℓ).map fun t =>
      aeval (addressBit R) (1 - Literal.truthPoly R ((p, t), !a t))).prod =
        ∏ t, addressFactor R p a t :=
    (Fin.prod_univ_def fun t => addressFactor R p a t).symm ▸
      congrArg List.prod (List.map_congr_left fun t _ => by
        cases ht : a t <;> simp [Literal.truthPoly, addressFactor, ht])
  set j : Fin (2 ^ ℓ) := equivFin ℓ a
  simp only [Clause.toBoolPoly, Clause.toPoly, CNF.bitHoleClause, List.map_append, List.prod_append,
    map_mul, map_list_prod, List.map_map, Function.comp_def, aeval_X, Literal.truthPoly_negate,
    hside]
  have hPX (p : Fin m) : (∏ t, addressFactor R p a t - X (p, j)).totalDegree ≤ max ℓ 1 := by
    total_degree [totalDegree_addressFactor_le]
  convert add_mem (add_mem
    (mul_mem_derivable (r := ∏ t, addressFactor R i' a t)
      (prod_addressFactor_sub_X_mem i a (by omega) h2)
      ((Nat.add_le_add (hPX i) (by total_degree [totalDegree_addressFactor_le] :
        (∏ t, addressFactor R i' a t).totalDegree ≤ ℓ)).trans (by omega)))
    (mul_mem_derivable (r := X (i, j)) (prod_addressFactor_sub_X_mem i' a (by omega) h2)
      ((Nat.add_le_add (hPX i') (totalDegree_X_le _)).trans (by omega))))
    (mem_derivable_of_mem (algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP h j))
      (by total_degree)) using 1
  ring

/-- A polynomial calculus refutation of the bit pigeonhole formula with the Boolean axioms, of a
degree at least `2 ℓ + 1` and at least `2`, gives a refutation of the functional pigeonhole
principle with `2 ^ ℓ` holes of the same degree. -/
private theorem refutableInDegree_algFPHP_of_bitPigeonhole [Nontrivial R]
    (h : PC.RefutableInDegree
      ((CNF.bitPigeonhole m ℓ).toBoolPolys R ++ boolAxioms (Fin m × Fin ℓ) R) d)
    (hd : 2 * ℓ + 1 ≤ d) (h2 : 2 ≤ d) : PC.RefutableInDegree (algFPHP m (2 ^ ℓ) R) d := by
  refine h.aeval_of_totalDegree_le_one (g := addressBit R) (fun _ => by total_degree [addressBit])
    fun f hf _ => ?_
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨_, hc, rfl⟩ := List.mem_map.1 hf
    obtain ⟨_, _, _, hlt, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
    exact aeval_addressBit_bitHoleClause_mem hlt.ne _ hd h2
  · obtain ⟨x, rfl⟩ := mem_boolAxioms.1 hf
    simpa only [boolAxiom, sq, map_sub, map_mul, aeval_X, addressBit, inter_self] using
      sum_X_mul_sum_X_sub_mem (R := R) x.1
        (univ.filter fun j : Fin (2 ^ ℓ) => (j : ℕ).testBit x.2)
        (univ.filter fun j : Fin (2 ^ ℓ) => (j : ℕ).testBit x.2) h2

end Substitution

namespace SemanticPC

/-- A collision clause on `2 ℓ` coordinates is not a function of degree less than `2 ℓ`. -/
private theorem not_mem_lowDegree_bitHoleClause {m ℓ e : ℕ} {i i' : Fin m} (hlt : e < 2 * ℓ)
    (hii : i < i') (a : Fin ℓ → Bool) :
    evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)) ∉
      lowDegree (ZMod 2) (Fin m × Fin ℓ) e := by
  classical
  intro hd
  let S : Finset (Fin m × Fin ℓ) := {i, i'} ×ˢ univ
  let φ : (Fin m × Fin ℓ → Bool) → Fin m × Fin ℓ → Bool := fun x v => xor (!a v.2) (x v)
  have hφ (v) : (fun y => bitVal (ZMod 2) (φ y v)) ∈ lowDegree (ZMod 2) _ 1 := by
    cases ha : a v.2
    · simpa only [Pi.sub_def, Pi.one_apply, φ, ha, Bool.not_false, Bool.true_xor, bitVal_not] using
        one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ZMod 2) v)
    · simpa only [φ, ha, Bool.not_true, Bool.false_xor] using bitVal_mem_lowDegree (R := ZMod 2) v
  have hcomp : monomial (ZMod 2) S ∈ lowDegree (ZMod 2) _ e := by
    convert comp_mem_lowDegree hφ hd using 1
    funext x
    have hiff : (CNF.bitHoleClause i i' a).eval (φ x) = true ↔ ¬ ∀ v ∈ S, x v = true := by
      rw [CNF.eval_bitHoleClause, ← not_and_or]
      simp only [S, mem_product, mem_insert, mem_singleton, mem_univ, and_true, Prod.forall,
        funext_iff, φ, show ∀ b c : Bool, (!b ^^ c) = b ↔ c = true by decide]
      grind
    simp only [monomial_apply, evalCubeHom_apply, Clause.eval_toBoolPoly, hiff, ite_not]
    split_ifs <;> rfl
  have : Nontrivial (ZMod 2) := ⟨0, 1, by decide⟩
  exact one_ne_zero (α := ZMod 2) (by
    simpa [subsetMobius_monomial] using subsetMobius_eq_zero_of_mem_lowDegree hcomp (S := S)
      (by simpa [S, card_product, card_pair hii.ne] using hlt))

/-- The constant `1`, derivable on the cube from the bit pigeonhole clause polynomials, forces
`2 ^ ℓ ≤ 2 e` whenever `1 ≤ ℓ`. A derivation in degree below `2 ℓ` is impossible: each clause is
the indicator of one address on `2 ℓ` coordinates. -/
theorem two_pow_le_two_mul_of_one_mem_cubeDerivable_bitPigeonhole {m ℓ e : ℕ} (hℓ : 1 ≤ ℓ)
    (h : (1 : (Fin m × Fin ℓ → Bool) → ZMod 2) ∈ PC.cubeDerivable
      (evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ''
        {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}) e) :
    2 ^ ℓ ≤ 2 * e := by
  have : Nontrivial (ZMod 2) := ⟨0, 1, by decide⟩
  have he : 2 * ℓ ≤ e := by_contra fun hlt => one_ne_zero <| (Submodule.mem_bot (ZMod 2)).mp <|
    PC.cubeDerivable_le (by
      rintro _ ⟨_, hg, rfl⟩ hd
      obtain ⟨_, hc, rfl⟩ := List.mem_map.1 hg
      obtain ⟨_, _, _, hii, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
      exact absurd hd (not_mem_lowDegree_bitHoleClause (by omega) hii _))
    (fun _ _ hp _ => by simp [(Submodule.mem_bot (ZMod 2)).mp hp]) h
  have hG : ∀ g ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2), g.totalDegree ≤ e + 1 := by
    intro _ hg
    obtain ⟨_, hc, rfl⟩ := List.mem_map.1 hg
    obtain ⟨_, _, _, -, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
    total_degree [Clause.totalDegree_toBoolPoly_le, CNF.length_bitHoleClause]
  have := le_of_pc_refutableInDegree_algFPHP (n := 2 ^ ℓ) Nat.one_le_two_pow
    (refutableInDegree_algFPHP_of_bitPigeonhole
      (PC.RefutableInDegree.of_one_mem_cubeDerivable hG h) (by omega) (by omega))
  omega

/-- **The semantic degree of the bit pigeonhole principle** (Theorem 3.7 of
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026]). Let `ℓ ≥ 5` and `n = 2 ^ ℓ`, and let `m` be
arbitrary. A semantic polynomial calculus refutation over `ZMod 2`, of degree at most `d`, of the
clause polynomials of the bit pigeonhole formula has `n < 6 d`: there is none of degree at most
`n / 6`. -/
theorem two_pow_lt_six_mul_of_refutableInDegree_bitPigeonhole {m ℓ d : ℕ} (hℓ : 5 ≤ ℓ)
    (h : RefutableInDegree (evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ''
      {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}) d) :
    2 ^ ℓ < 6 * d := by
  have hbound := two_pow_le_two_mul_of_one_mem_cubeDerivable_bitPigeonhole (by omega)
    h.one_mem_cubeDerivable
  refine lt_of_le_of_ne (by omega) fun heq => ?_
  have := Nat.prime_three.dvd_of_dvd_pow (m := 2) (n := ℓ) ⟨2 * d, by omega⟩
  omega

end SemanticPC

end Cslib.Logic.PL
