/-
Copyright (c) 2026 Josh Liebow-Feeser, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.CNF.ImplicationChain
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Pebbling.ReversiblePath
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Resolution
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Ring

/-!
# The propositional induction principle in Resolution, PC, PCR, and Nullstellensatz

The `n`-step propositional induction principle `IND_{n+1}` ([BussPitassi1998], §2, p. 3) asserts
over `n + 1` Boolean variables `x₀, …, xₙ` that `x₀` holds, each `xᵢ` implies `xᵢ₊₁`
(`0 ≤ i < n`), and `¬xₙ` holds (`Cslib.Logic.PL.CNF.inductionCNF`). Its Boolean polynomial
translation `(CNF.inductionCNF n).toBoolPolys R` consists of `1 - X 0`, `X i * (1 - X (i + 1))`
for `0 ≤ i < n`, and `X n`, matching equations (1)–(3) of [BussPitassi1998], §2, p. 3, and
appending `boolAxioms (Fin (n + 1)) R` adds the Boolean axioms `X i ^ 2 - X i` (equation (4)).

This module establishes the sharp `O(1)` vs. `Θ(log n)` degree separation between dynamic proof
systems (Resolution, Polynomial Calculus `PC`, and `PCR`) and static Nullstellensatz (`NS`) over
every nontrivial commutative ring `R` ([CleggEdmondsImpagliazzo1996]; [BussPitassi1998]):

* **Resolution and PCR upper bounds:** `CNF.inductionCNF n` admits a resolution refutation
  simultaneously of width at most `2` and length at most `2 * n + 3`
  (`Cslib.Logic.PL.CNF.refutableInWidth_inductionCNF`,
  `Cslib.Logic.PL.CNF.refutableInSize_inductionCNF`), hence a `PCR` refutation of degree at most
  `3` over every commutative ring (`Cslib.Logic.PL.PC.refutableInDegree_inductionCNF_toPCRPolys`).
* **Dynamic PC degree and size bounds:** backward propagation refutes
  `(CNF.inductionCNF n).toBoolPolys R` simultaneously in degree at most `2` and monomial size at
  most `4 * (n + 1)` over every commutative ring without Boolean axioms
  (`Cslib.Logic.PL.PC.refutableInDegree_inductionCNF`,
  `Cslib.Logic.PL.PC.refutableInSize_inductionCNF`), while over any nontrivial commutative ring
  and `n ≥ 1` no degree-`1` PC refutation exists even with Boolean axioms
  (`Cslib.Logic.PL.PC.refutableInDegree_inductionCNF_iff`).
* **Exact static Nullstellensatz degree characterization (`n + 1 < 2 ^ d` for every `n : ℕ`):**
  identifying variable `i : Fin (n + 1)` with vertex `i` of `pathDigraph`
  (`CslibFrontier.Computability.Pebbling.ReversiblePath`, [LiTrompVitanyi1998]), Bennett's
  reversible path-pebbling characterization (`reversiblePebblable_pathDigraph_iff`: vertex `n` is
  reachable with `d` pebbles iff `n + 2 ≤ 2 ^ d`, i.e., `n + 1 < 2 ^ d`) gives both directions
  cleanly:
  1. **Upper bound** (strengthening Theorem 1 of [BussPitassi1998], §4.1, p. 6): telescoping a
     reversible pebbling run refutes `(CNF.inductionCNF n).toBoolPolys R` over every commutative
     ring in `NS.degree` at most `Nat.log 2 (n + 1) + 1` for every `n : ℕ` without Boolean axioms
     (`Cslib.Logic.PL.NS.refutableInDegree_inductionCNF`).
  2. **Lower bound** (`IND_{n+1}` consequence of Theorem 4 of [BussPitassi1998], §4.2, p. 7; the
     `NEARPHP_N` half of Theorem 4 is not formalized): the reachability indicator defines a
     characteristic-free Nullstellensatz design ruling out every static Nullstellensatz refutation
     of `(CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R` of `NS.degree` at most
     `Nat.log 2 (n + 1)` for every `n : ℕ` over every nontrivial commutative ring
     (`Cslib.Logic.PL.NS.not_refutableInDegree_inductionCNF`). Because `NS.degree ≤ m + 2` for
     Buss–Pitassi's multiplier degree `m = maxᵢ deg(Qᵢ)`, this implies `m ≥ ⌊log₂(n + 1)⌋ - 1`
     for every `n : ℕ`, matching or strengthening Theorem 4 everywhere.
  3. **Exact universal threshold:** for every `n, d : ℕ` and every nontrivial commutative ring
     `R`, static Nullstellensatz refutability in degree `d` holds iff `n + 1 < 2 ^ d`
     (`Cslib.Logic.PL.NS.refutableInDegree_inductionCNF_iff`).
* **Unconditional unbounded degree separation:** for every `c : ℕ`, `CNF.inductionCNF (2 ^ c - 1)`
  (`IND_{2^c}`) has Resolution width `≤ 2`, PC degree `≤ 2`, and PCR degree `≤ 3` over every
  commutative ring, yet admits no Nullstellensatz refutation of degree `≤ c` over any nontrivial
  commutative ring (`Cslib.Logic.PL.exists_inductionCNF_degree_separation`).

## Main definitions

* `Cslib.Logic.PL.CNF.inductionCNF`: the `n`-step propositional induction contradiction on
  `Fin (n + 1)`, built from `Cslib.Logic.PL.CNF.implicationChain`.

## Main results

* `Cslib.Logic.PL.CNF.not_satisfiable_inductionCNF`: `CNF.inductionCNF n` is unsatisfiable.
* `Cslib.Logic.PL.CNF.refutableInWidth_inductionCNF`,
  `Cslib.Logic.PL.CNF.refutableInSize_inductionCNF`: width-`2`, `(2 * n + 3)`-line resolution
  refutations of `CNF.inductionCNF n`.
* `Cslib.Logic.PL.PC.refutableInDegree_inductionCNF`,
  `Cslib.Logic.PL.PC.refutableInSize_inductionCNF`,
  `Cslib.Logic.PL.PC.refutableInDegree_inductionCNF_iff`,
  `Cslib.Logic.PL.PC.refutableInDegree_inductionCNF_toPCRPolys`: degree-`2`, size-`4 * (n + 1)`
  Boolean-axiom-free PC refutations, exact PC degree threshold `2` for `n ≥ 1`, and degree-`3` PCR
  refutations.
* `Cslib.Logic.PL.NS.refutableInDegree_inductionCNF`: Boolean-axiom-free static NS degree upper
  bound `Nat.log 2 (n + 1) + 1` for every `n : ℕ` (strengthening Theorem 1 of [BussPitassi1998]).
* `Cslib.Logic.PL.NS.not_refutableInDegree_inductionCNF`: characteristic-free static NS degree
  lower bound `> Nat.log 2 (n + 1)` for every `n : ℕ` (`IND_{n+1}` lower bound of Theorem 4 of
  [BussPitassi1998]).
* `Cslib.Logic.PL.NS.refutableInDegree_inductionCNF_iff`: exact `n + 1 < 2 ^ d` static NS degree
  characterization for every `n, d : ℕ`.
* `Cslib.Logic.PL.exists_inductionCNF_degree_separation`: unconditional unbounded degree
  separation of Resolution, PC, and PCR from Nullstellensatz.

## References

* [S. R. Buss, T. Pitassi, *Good Degree Bounds on Nullstellensatz Refutations of the Induction
  Principle*][BussPitassi1998]
* [M. Clegg, J. Edmonds, R. Impagliazzo, *Using the Groebner Basis Algorithm to Find Proofs of
  Unsatisfiability*][CleggEdmondsImpagliazzo1996]
* [M. Li, J. Tromp, P. Vitányi, *Reversible Simulation of Irreversible Computation by Pebble
  Games*][LiTrompVitanyi1998]
-/

open MvPolynomial Cslib.Logic.PL.Algebraic Cslib.Pebbling

namespace Cslib.Logic.PL

universe u

/-! ### The propositional induction principle CNF and its Boolean polynomials -/

/-- The `n`-step propositional induction principle contradiction (`IND_{n+1}` of
[BussPitassi1998], §2, p. 3) over `n + 1` variables: `x₀`, the implication chain `xᵢ → xᵢ₊₁`
(`0 ≤ i < n`) from `Cslib.Logic.PL.CNF.implicationChain`, and `¬xₙ`. -/
@[expose] public def CNF.inductionCNF (n : ℕ) : CNF (Fin (n + 1)) :=
  [[(0, true)]] ++ CNF.implicationChain (List.finRange (n + 1)) ++ [[(Fin.last n, false)]]

section Axioms

private theorem mem_consecutivePairs_finRange {n : ℕ} {a b : Fin (n + 1)} :
    (a, b) ∈ (List.finRange (n + 1)).consecutivePairs ↔ b.val = a.val + 1 := by
  rw [List.consecutivePairs, List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, hget⟩
    simp only [List.length_zip, List.length_finRange, List.length_tail, Nat.add_sub_cancel] at hk
    simp only [List.getElem_zip, List.getElem_finRange, List.getElem_tail, Prod.mk.injEq] at hget
    rw [← hget.1, ← hget.2]
    rfl
  · intro hab
    refine ⟨a.val, ?_, ?_⟩
    · simp only [List.length_zip, List.length_finRange, List.length_tail, Nat.add_sub_cancel]
      omega
    · simp only [List.getElem_zip, List.getElem_finRange, List.getElem_tail, Prod.mk.injEq]
      exact ⟨Fin.ext rfl, Fin.ext hab.symm⟩

private theorem startClause_mem_inductionCNF (n : ℕ) :
    [(0, true)] ∈ CNF.inductionCNF n := by
  simp [CNF.inductionCNF]

private theorem endClause_mem_inductionCNF (n : ℕ) :
    [(Fin.last n, false)] ∈ CNF.inductionCNF n := by
  simp [CNF.inductionCNF]

private theorem stepClause_mem_inductionCNF {n : ℕ} {a b : Fin (n + 1)} (hab : b.val = a.val + 1) :
    Clause.imp [a] b ∈ CNF.inductionCNF n := by
  simp only [CNF.inductionCNF, CNF.implicationChain, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨(a, b), mem_consecutivePairs_finRange.2 hab, rfl⟩)

variable {R : Type*} [CommRing R]

private theorem toBoolPoly_source (n : ℕ) :
    Clause.toBoolPoly R ([(0, true)] : Clause (Fin (n + 1))) = 1 - X 0 := by
  simp [Literal.truthPoly]

private theorem toBoolPoly_sink (n : ℕ) :
    Clause.toBoolPoly R ([(Fin.last n, false)] : Clause (Fin (n + 1))) = X (Fin.last n) := by
  simp [Literal.truthPoly]

private theorem toBoolPoly_step {n : ℕ} (a b : Fin (n + 1)) :
    Clause.toBoolPoly R (Clause.imp [a] b) = X a * (1 - X b) := by
  simp [Clause.imp, Clause.impLits, Literal.truthPoly, Std.Sat.Literal.negate]

private theorem source_mem_toBoolPolys (n : ℕ) :
    (1 - X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ∈
      (CNF.inductionCNF n).toBoolPolys R :=
  List.mem_map.2 ⟨[(0, true)], startClause_mem_inductionCNF n, toBoolPoly_source n⟩

private theorem sink_mem_toBoolPolys (n : ℕ) :
    (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ∈ (CNF.inductionCNF n).toBoolPolys R :=
  List.mem_map.2 ⟨[(Fin.last n, false)], endClause_mem_inductionCNF n, toBoolPoly_sink n⟩

private theorem step_mem_toBoolPolys {n : ℕ} {a b : Fin (n + 1)} (hab : b.val = a.val + 1) :
    (X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R) ∈ (CNF.inductionCNF n).toBoolPolys R :=
  List.mem_map.2 ⟨Clause.imp [a] b, stepClause_mem_inductionCNF hab, toBoolPoly_step a b⟩

private theorem mem_inductionPolys_cases {n : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    (hf : f ∈ (CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) :
    f = 1 - X 0 ∨ f = X (Fin.last n) ∨
      (∃ a b : Fin (n + 1), b.val = a.val + 1 ∧ f = X a * (1 - X b)) ∨
      (∃ v : Fin (n + 1), f = boolAxiom v) := by
  rcases List.mem_append.1 hf with hcnf | hbool
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcnf
    simp only [CNF.inductionCNF, CNF.implicationChain, List.mem_append, List.mem_singleton,
      List.mem_map] at hc
    rcases hc with (rfl | ⟨⟨a, b⟩, hab, rfl⟩) | rfl
    · exact Or.inl (toBoolPoly_source n)
    · exact Or.inr (Or.inr (Or.inl
        ⟨a, b, mem_consecutivePairs_finRange.1 hab, toBoolPoly_step a b⟩))
    · exact Or.inr (Or.inl (toBoolPoly_sink n))
  · obtain ⟨v, hv⟩ := mem_boolAxioms.1 hbool
    exact Or.inr (Or.inr (Or.inr ⟨v, hv.symm⟩))

private theorem totalDegree_step_eq_two [Nontrivial R] {n : ℕ} {a b : Fin (n + 1)}
    (hab : b.val = a.val + 1) :
    ((X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R)).totalDegree = 2 := by
  have hne : a ≠ b := fun h => by subst h; omega
  refine le_antisymm (by total_degree) ?_
  let m : Fin (n + 1) →₀ ℕ := Finsupp.single a 1 + Finsupp.single b 1
  have hcoeff : ((X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R)).coeff m = -1 := by
    have hne_single : Finsupp.single a 1 ≠ m := by
      intro h
      have := congrArg (fun f => f b) h
      simp [m, hne.symm] at this
    rw [mul_sub, mul_one, show (X a - X a * X b : MvPolynomial (Fin (n + 1)) R).coeff m =
        (X a).coeff m - (X a * X b).coeff m from rfl]
    rw [X, coeff_monomial, ite_eq_right hne_single.symm, zero_sub]
    rw [show (monomial (Finsupp.single a 1) (1 : R) * X b) = monomial m 1 by
      simp [m, X, monomial_mul_monomial]]
    simp
  have hmem : m ∈ ((X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R)).support :=
    mem_support_iff.2 (by rw [hcoeff]; exact neg_ne_zero.2 one_ne_zero)
  have hdeg : m.degree = 2 := by simp [m]
  exact hdeg ▸ le_totalDegree hmem

end Axioms

/-! ### Resolution and PCR upper bounds -/

section ResolutionBounds

private theorem exists_resolution_unit_inductionCNF (n : ℕ) :
    ∀ k (hk : k ≤ n), ∃ ls, (CNF.inductionCNF n).IsProof ls ∧
      [(⟨k, by omega⟩, true)] ∈ ls ∧ ls.length ≤ 2 * k + 1 ∧ ∀ c ∈ ls, c.width ≤ 2 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[[(0, true)]], CNF.IsProof.nil.mem (startClause_mem_inductionCNF n),
      List.mem_cons_self, by simp, fun c hc => ?_⟩
    obtain rfl := List.mem_singleton.1 hc
    exact (List.toFinset_card_le _).trans (by simp)
  | succ k ih =>
    intro hk
    obtain ⟨ls, hls, hmem, hlen, hw⟩ := ih (by omega)
    let a : Fin (n + 1) := ⟨k, by omega⟩
    let b : Fin (n + 1) := ⟨k + 1, by omega⟩
    let cstep : Clause (Fin (n + 1)) := Clause.imp [a] b
    have hstep : cstep ∈ CNF.inductionCNF n := stepClause_mem_inductionCNF (a := a) (b := b) rfl
    have hcstep : cstep = [(a, false), (b, true)] := by
      simp [cstep, Clause.imp, Clause.impLits, Std.Sat.Literal.negate]
    have hres : Clause.resolvent [(a, true)] cstep a = [(b, true)] := by
      simp [Clause.resolvent, hcstep]
    have h1 : (CNF.inductionCNF n).IsProof (cstep :: ls) := hls.mem hstep
    have h2 : (CNF.inductionCNF n).IsProof ([(b, true)] :: cstep :: ls) := by
      have hr := h1.resolvent a (List.mem_cons_of_mem _ hmem) List.mem_cons_self
        List.mem_cons_self (hcstep ▸ List.mem_cons_self)
      rwa [hres] at hr
    refine ⟨[(b, true)] :: cstep :: ls, h2, List.mem_cons_self,
      by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact (List.toFinset_card_le _).trans (by simp)
    · rcases List.mem_cons.1 hc' with rfl | hc''
      · exact (List.toFinset_card_le _).trans (by simp [hcstep])
      · exact hw c hc''

private theorem exists_resolution_refutation_inductionCNF (n : ℕ) :
    ∃ ls, (CNF.inductionCNF n).IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 2 * n + 3 ∧
      ∀ c ∈ ls, c.width ≤ 2 := by
  obtain ⟨ls, hls, hmem, hlen, hw⟩ := exists_resolution_unit_inductionCNF n n le_rfl
  change [(Fin.last n, true)] ∈ ls at hmem
  let cend : Clause (Fin (n + 1)) := [(Fin.last n, false)]
  have hres : Clause.resolvent [(Fin.last n, true)] cend (Fin.last n) = [] := by
    simp [Clause.resolvent, cend]
  have h1 : (CNF.inductionCNF n).IsProof (cend :: ls) := hls.mem (endClause_mem_inductionCNF n)
  have h2 : (CNF.inductionCNF n).IsProof ([] :: cend :: ls) := by
    have hr := h1.resolvent (Fin.last n) (List.mem_cons_of_mem _ hmem) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
    rwa [hres] at hr
  refine ⟨[] :: cend :: ls, h2, List.mem_cons_self, by simp only [List.length_cons]; omega,
    fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with rfl | hc'
  · simp
  · rcases List.mem_cons.1 hc' with rfl | hc''
    · exact (List.toFinset_card_le _).trans (by simp [cend])
    · exact hw c hc''

/-- `CNF.inductionCNF n` has a width-`2` resolution refutation for every `n : ℕ`. -/
public theorem CNF.refutableInWidth_inductionCNF (n : ℕ) :
    (CNF.inductionCNF n).RefutableInWidth 2 := by
  obtain ⟨ls, hls, hnil, -, hw⟩ := exists_resolution_refutation_inductionCNF n
  exact ⟨ls, hls, hnil, hw⟩

/-- `CNF.inductionCNF n` has a resolution refutation of length at most `2 * n + 3` for every
`n : ℕ`. -/
public theorem CNF.refutableInSize_inductionCNF (n : ℕ) :
    (CNF.inductionCNF n).RefutableInSize (2 * n + 3) := by
  obtain ⟨ls, hls, hnil, hlen, -⟩ := exists_resolution_refutation_inductionCNF n
  exact ⟨ls, hls, hnil, hlen⟩

/-- Over every commutative ring `R`, `(CNF.inductionCNF n).toPCRPolys R` has a PCR refutation of
degree at most `3`. -/
public theorem PC.refutableInDegree_inductionCNF_toPCRPolys {R : Type*} [CommRing R] (n : ℕ) :
    PC.RefutableInDegree ((CNF.inductionCNF n).toPCRPolys R) 3 :=
  (CNF.refutableInWidth_inductionCNF n).pcr_refutableInDegree

end ResolutionBounds

/-! ### Dynamic polynomial calculus degree, size, exact threshold (`2`), and unsatisfiability -/

section PCBounds

variable {R : Type*} [CommRing R]

private theorem exists_pc_var_inductionCNF (n : ℕ) :
    ∀ k (hk : k ≤ n),
      ∃ ls, PC.IsProof ((CNF.inductionCNF n).toBoolPolys R) ls ∧
        (X ⟨n - k, by omega⟩ : MvPolynomial (Fin (n + 1)) R) ∈ ls ∧
        PC.size ls ≤ 4 * k + 1 ∧ PC.degree ls ≤ 2 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[X (Fin.last n)], PC.IsProof.nil.mem (sink_mem_toBoolPolys n), List.mem_cons_self,
      ?_, ?_⟩
    · simp only [PC.size_cons, PC.size_nil, add_zero]
      exact (card_support_monomial_le_one (Finsupp.single (Fin.last n) 1) (1 : R)).trans (by omega)
    · simp only [PC.degree_cons, PC.degree_nil, max_le_iff]
      exact ⟨(totalDegree_X_le _).trans (by omega), Nat.zero_le _⟩
  | succ k ih =>
    intro hk
    obtain ⟨ls, hls, hmem, hsize, hdeg⟩ := ih (by omega)
    let a : Fin (n + 1) := ⟨n - (k + 1), by omega⟩
    let b : Fin (n + 1) := ⟨n - k, by omega⟩
    have hab : b.val = a.val + 1 := by simp only [a, b]; omega
    have h1 : PC.IsProof ((CNF.inductionCNF n).toBoolPolys R) ((X a * X b) :: ls) :=
      hls.mulVar a hmem
    have h2 : PC.IsProof ((CNF.inductionCNF n).toBoolPolys R)
        ((X a * (1 - X b)) :: (X a * X b) :: ls) :=
      h1.mem (step_mem_toBoolPolys hab)
    have hlin : C (1 : R) * (X a * (1 - X b)) + C (1 : R) * (X a * X b) =
        (X a : MvPolynomial (Fin (n + 1)) R) := by
      rw [C_1, one_mul, one_mul]; ring
    have h3 : PC.IsProof ((CNF.inductionCNF n).toBoolPolys R)
        (X a :: (X a * (1 - X b)) :: (X a * X b) :: ls) := by
      have h := h2.linear (1 : R) 1 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      rwa [hlin] at h
    refine ⟨X a :: (X a * (1 - X b)) :: (X a * X b) :: ls, h3, List.mem_cons_self, ?_, ?_⟩
    · simp only [PC.size_cons]
      have hs1 : (X a : MvPolynomial (Fin (n + 1)) R).support.card ≤ 1 :=
        card_support_monomial_le_one _ _
      have hs2 : (X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R).support.card ≤ 2 :=
        (card_support_monomial_mul_le (Finsupp.single a 1) (1 : R) (1 - X b)).trans
          (Literal.card_support_truthPoly_le (R := R) (b, false))
      have hs3 : (X a * X b : MvPolynomial (Fin (n + 1)) R).support.card ≤ 1 :=
        (card_support_monomial_mul_le (Finsupp.single a 1) (1 : R) (X b)).trans
          (card_support_monomial_le_one _ _)
      omega
    · simp only [PC.degree_cons, max_le_iff]
      exact ⟨by total_degree, by total_degree, by total_degree, hdeg⟩

private theorem exists_pc_refutation_inductionCNF (n : ℕ) :
    ∃ ls, PC.IsProof ((CNF.inductionCNF n).toBoolPolys R) ls ∧ 1 ∈ ls ∧
      PC.size ls ≤ 4 * (n + 1) ∧ PC.degree ls ≤ 2 := by
  obtain ⟨ls, hls, hmem, hsize, hdeg⟩ := exists_pc_var_inductionCNF (R := R) n n le_rfl
  have hzero : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (Nat.sub_self n)
  rw [hzero] at hmem
  let p0 : MvPolynomial (Fin (n + 1)) R := 1 - X 0
  have h1 : PC.IsProof ((CNF.inductionCNF n).toBoolPolys R) (p0 :: ls) :=
    hls.mem (source_mem_toBoolPolys n)
  have hlin : C (1 : R) * p0 + C (1 : R) * X 0 = (1 : MvPolynomial (Fin (n + 1)) R) := by
    simp only [p0, C_1, one_mul]; ring
  have h2 : PC.IsProof ((CNF.inductionCNF n).toBoolPolys R) (1 :: p0 :: ls) := by
    have h := h1.linear (1 : R) 1 List.mem_cons_self (List.mem_cons_of_mem _ hmem)
    rwa [hlin] at h
  refine ⟨1 :: p0 :: ls, h2, List.mem_cons_self, ?_, ?_⟩
  · simp only [PC.size_cons]
    have hs1 : (1 : MvPolynomial (Fin (n + 1)) R).support.card ≤ 1 :=
      card_support_monomial_le_one 0 1
    have hs2 : p0.support.card ≤ 2 := Literal.card_support_truthPoly_le (R := R) (0, false)
    omega
  · simp only [PC.degree_cons, max_le_iff]
    exact ⟨by rw [totalDegree_one]; omega, (totalDegree_one_sub_X_le 0).trans (by omega), hdeg⟩

/-- Dynamic polynomial calculus refutes `(CNF.inductionCNF n).toBoolPolys R` in constant degree `2`
over every commutative ring `R`, without using any Boolean axioms [CleggEdmondsImpagliazzo1996]. -/
public theorem PC.refutableInDegree_inductionCNF (n : ℕ) :
    PC.RefutableInDegree ((CNF.inductionCNF n).toBoolPolys R) 2 := by
  obtain ⟨ls, hls, h1, -, hdeg⟩ := exists_pc_refutation_inductionCNF (R := R) n
  exact ⟨ls, hls, h1, hdeg⟩

/-- Dynamic polynomial calculus refutes `(CNF.inductionCNF n).toBoolPolys R` in monomial size at
most `4 * (n + 1)` over every commutative ring `R`, without using any Boolean axioms. -/
public theorem PC.refutableInSize_inductionCNF (n : ℕ) :
    PC.RefutableInSize ((CNF.inductionCNF n).toBoolPolys R) (4 * (n + 1)) := by
  obtain ⟨ls, hls, h1, hsize, -⟩ := exists_pc_refutation_inductionCNF (R := R) n
  exact ⟨ls, hls, h1, hsize⟩

/-- The `n`-step propositional induction principle is unsatisfiable. -/
public theorem CNF.not_satisfiable_inductionCNF (n : ℕ) : ¬ (CNF.inductionCNF n).Satisfiable := by
  obtain ⟨ls, hls, h1, -⟩ :=
    (PC.refutableInDegree_inductionCNF (R := ℤ) n).mono (List.subset_append_left _ _) le_rfl
  exact CNF.not_satisfiable_of_pc hls h1

private theorem pc_not_refutableInDegree_one_inductionCNF [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    ¬ PC.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) 1 := by
  rintro ⟨ls, hls, h1, hdeg⟩
  let σ : Fin (n + 1) → R := fun i => if i.val = 0 then 1 else 0
  let M : Submodule R (MvPolynomial (Fin (n + 1)) R) :=
    LinearMap.ker (MvPolynomial.aeval σ).toLinearMap
  have hmem : (1 : MvPolynomial (Fin (n + 1)) R) ∈ M :=
    hls.mem_of_degree_le hdeg M
      (fun f hf hfd => by
        change MvPolynomial.aeval σ f = 0
        rcases mem_inductionPolys_cases hf with rfl | rfl | ⟨a, b, hab, rfl⟩ | ⟨v, rfl⟩
        · simp [σ]
        · simp [σ, Fin.last, show n ≠ 0 by omega]
        · have := totalDegree_step_eq_two (R := R) hab; omega
        · by_cases hv : v.val = 0 <;> simp [boolAxiom, σ])
      (fun v p hp _ => by
        change MvPolynomial.aeval σ (X v * p) = 0
        rw [map_mul, show MvPolynomial.aeval σ p = 0 from hp, mul_zero])
      1 h1
  change MvPolynomial.aeval σ (1 : MvPolynomial (Fin (n + 1)) R) = 0 at hmem
  simp at hmem

/-- **Exact dynamic PC degree threshold for the induction principle:** for `n ≥ 1` over any
nontrivial commutative ring `R`, `CNF.inductionCNF n` (with Boolean axioms) is PC-refutable in
degree `d` iff `2 ≤ d`. -/
public theorem PC.refutableInDegree_inductionCNF_iff [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) {d : ℕ} :
    PC.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) d ↔ 2 ≤ d := by
  constructor
  · intro h
    by_contra hlt
    exact pc_not_refutableInDegree_one_inductionCNF hn (h.mono (List.Subset.refl _) (by omega))
  · intro hd
    exact (PC.refutableInDegree_inductionCNF n).mono (List.subset_append_left _ _) hd

end PCBounds

/-! ### Exact static Nullstellensatz upper bound via reversible path pebbling -/

section NSUpperBound

variable {R : Type*} [CommRing R]

private def NSDerivable {V : Type*} (F : List (MvPolynomial V R)) (d : ℕ)
    (q : MvPolynomial V R) : Prop :=
  ∃ P, NS.IsProof F P q ∧ NS.degree F P ≤ d

private theorem NSDerivable.zero {V : Type*} (F : List (MvPolynomial V R)) (d : ℕ) :
    NSDerivable F d 0 :=
  ⟨fun _ => 0, by simp [NS.IsProof], NS.degree_le_iff.2 fun _ h => absurd rfl h⟩

private theorem NSDerivable.mem {V : Type*} {F : List (MvPolynomial V R)} {d : ℕ}
    {f : MvPolynomial V R} (hf : f ∈ F) (hdeg : f.totalDegree ≤ d) : NSDerivable F d f := by
  classical
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
  refine ⟨Pi.single i 1, NS.IsProof.single F i, NS.degree_le_iff.2 fun j hj => ?_⟩
  have hji : j = i := by
    by_contra hne
    exact hj (Pi.single_eq_of_ne hne 1)
  subst hji
  simpa [Pi.single_eq_same] using hdeg

private theorem NSDerivable.add {V : Type*} {F : List (MvPolynomial V R)} {d : ℕ}
    {p q : MvPolynomial V R} (hp : NSDerivable F d p) (hq : NSDerivable F d q) :
    NSDerivable F d (p + q) := by
  obtain ⟨P, hP, hdegP⟩ := hp
  obtain ⟨Q, hQ, hdegQ⟩ := hq
  refine ⟨fun i => P i + Q i, hP.add hQ, NS.degree_le_iff.2 fun i hi => ?_⟩
  rw [NS.degree_le_iff] at hdegP hdegQ
  by_cases hPi : P i = 0
  · rw [hPi, zero_add] at hi ⊢; exact hdegQ i hi
  · by_cases hQi : Q i = 0
    · rw [hQi, add_zero] at hi ⊢; exact hdegP i hi
    · exact (Nat.add_le_add_left (totalDegree_add _ _) _).trans
        (by have := hdegP i hPi; have := hdegQ i hQi; omega)

private theorem NSDerivable.neg {V : Type*} {F : List (MvPolynomial V R)} {d : ℕ}
    {q : MvPolynomial V R} (hq : NSDerivable F d q) : NSDerivable F d (-q) := by
  obtain ⟨Q, hQ, hdegQ⟩ := hq
  refine ⟨fun i => -Q i, ?_, NS.degree_le_iff.2 fun i hi => ?_⟩
  · change ∑ i, F.get i * -Q i = -q
    simp only [mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg hQ
  · rw [totalDegree_neg]
    exact (NS.degree_le_iff.1 hdegQ) i (neg_ne_zero.1 hi)

private theorem NSDerivable.mul_left {V : Type*} {F : List (MvPolynomial V R)} {d k : ℕ}
    {p q : MvPolynomial V R} (hp : p.totalDegree ≤ k) (hq : NSDerivable F d q) :
    NSDerivable F (d + k) (p * q) := by
  obtain ⟨Q, hQ, hdegQ⟩ := hq
  refine ⟨fun i => p * Q i, hQ.mul_left p, NS.degree_le_iff.2 fun i hi => ?_⟩
  have hQi : Q i ≠ 0 := right_ne_zero_of_mul hi
  have := (NS.degree_le_iff.1 hdegQ) i hQi
  have := totalDegree_mul p (Q i)
  omega

/-- Product of the variables `X v` for `v : Fin (n + 1)` with `v.val ∈ S`. -/
private noncomputable def setMono {n : ℕ} (S : Finset ℕ) : MvPolynomial (Fin (n + 1)) R :=
  ∏ v ∈ Finset.univ.filter (fun v : Fin (n + 1) => v.val ∈ S), X v

private theorem card_filter_val_mem_le {n : ℕ} (S : Finset ℕ) :
    (Finset.univ.filter (fun v : Fin (n + 1) => v.val ∈ S)).card ≤ S.card := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  refine Finset.card_le_card fun k hk => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hk
  exact (Finset.mem_filter.1 hv).2

private theorem totalDegree_prod_X_le {n : ℕ} (A : Finset (Fin (n + 1))) :
    (∏ v ∈ A, (X v : MvPolynomial (Fin (n + 1)) R)).totalDegree ≤ A.card := by total_degree

private theorem nsDerivable_sub_of_place {n d v : ℕ} {C : Finset ℕ} (hv : v ∉ C)
    (hpred : ∀ u, pathDigraph.Adj u v → u ∈ C) (hcard : (insert v C).card ≤ d) :
    NSDerivable ((CNF.inductionCNF n).toBoolPolys R) d (setMono C - setMono (insert v C)) := by
  set FC := Finset.univ.filter (fun w : Fin (n + 1) => w.val ∈ C)
  by_cases hvn : v ≤ n
  · let v' : Fin (n + 1) := ⟨v, by omega⟩
    have hv' : v' ∉ FC := fun h => hv (Finset.mem_filter.1 h).2
    have hFins : Finset.univ.filter (fun w : Fin (n + 1) => w.val ∈ insert v C) = insert v' FC := by
      ext w
      simp [FC, v', Fin.ext_iff]
    have hcard_ins : (insert v' FC).card ≤ d := by
      rw [← hFins]; exact (card_filter_val_mem_le (insert v C)).trans hcard
    have hC_card : FC.card + 1 ≤ d := by rwa [Finset.card_insert_of_notMem hv'] at hcard_ins
    by_cases hv0 : v = 0
    · have hv'0 : v' = 0 := Fin.ext hv0
      have hid : setMono (R := R) (n := n) C - setMono (insert v C) =
          setMono C * (1 - X 0) := by
        simp only [setMono, hFins, hv'0, Finset.prod_insert (hv'0 ▸ hv')]
        ring
      rw [hid]
      have hsrc := NSDerivable.mem (source_mem_toBoolPolys (R := R) n) (totalDegree_one_sub_X_le 0)
      have hmul := hsrc.mul_left (totalDegree_prod_X_le (R := R) FC)
      have hle : 1 + FC.card ≤ d := by omega
      obtain ⟨P, hP, hPd⟩ := hmul
      exact ⟨P, hP, hPd.trans hle⟩
    · let u' : Fin (n + 1) := ⟨v - 1, by omega⟩
      have hu' : u' ∈ FC := Finset.mem_filter.2 ⟨Finset.mem_univ _, hpred (v - 1) (by simp; omega)⟩
      have hprodC : setMono (R := R) (n := n) C = X u' * ∏ w ∈ FC.erase u', X w := by
        simpa only [setMono] using (Finset.mul_prod_erase FC _ hu').symm
      have hid : setMono (R := R) (n := n) C - setMono (insert v C) =
          (∏ w ∈ FC.erase u', X w) * (X u' * (1 - X v')) := by
        have hprodIns : setMono (R := R) (n := n) (insert v C) = X v' * setMono C := by
          simp only [setMono, hFins, Finset.prod_insert hv']
          rfl
        rw [hprodIns, hprodC]; ring
      rw [hid]
      have hstep := NSDerivable.mem (d := 2)
        (step_mem_toBoolPolys (R := R) (a := u') (b := v') (by simp [u', v']; omega))
        (by total_degree)
      have hmul := hstep.mul_left (totalDegree_prod_X_le (R := R) (FC.erase u'))
      have herase : (FC.erase u').card + 1 = FC.card := Finset.card_erase_add_one hu'
      obtain ⟨P, hP, hPd⟩ := hmul
      exact ⟨P, hP, hPd.trans (by omega)⟩
  · have hfeq : Finset.univ.filter (fun w : Fin (n + 1) => w.val ∈ insert v C) = FC := by
      ext w
      simp only [FC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩
    have heq : setMono (R := R) (n := n) (insert v C) = setMono C := by
      simp only [setMono, hfeq]
      rfl
    rw [heq, sub_self]
    exact NSDerivable.zero _ d

private theorem nsDerivable_sub_of_revStep {n d : ℕ} {C D : Finset ℕ} {m : Move ℕ}
    (hstep : RevStep pathDigraph C m D) (hC : C.card ≤ d) (hD : D.card ≤ d) :
    NSDerivable ((CNF.inductionCNF n).toBoolPolys R) d (setMono C - setMono D) := by
  cases hstep with
  | place hv hpred => exact nsDerivable_sub_of_place hv hpred hD
  | @remove v hv hpred =>
    have hpred' : ∀ u, pathDigraph.Adj u v → u ∈ C.erase v := fun u hu =>
      Finset.mem_erase.2 ⟨fun heq => pathDigraph_irrefl v (heq ▸ hu), hpred u hu⟩
    have h1 := nsDerivable_sub_of_place (R := R) (n := n) (d := d) (Finset.notMem_erase v C) hpred'
      (by rwa [Finset.insert_erase hv])
    rw [Finset.insert_erase hv] at h1
    simpa only [neg_sub] using h1.neg

private theorem nsDerivable_sub_of_mTr {n d : ℕ} {C D : Finset ℕ} {ms : List (Move ℕ)}
    (h : (reversiblePebbleGame pathDigraph d).MTr C ms D) (hC : C.card ≤ d) :
    NSDerivable ((CNF.inductionCNF n).toBoolPolys R) d (setMono C - setMono D) := by
  induction h with
  | refl => rw [sub_self]; exact NSDerivable.zero _ d
  | @stepL C₁ m C₂ ms C₃ htr _ ih =>
    have hstep := nsDerivable_sub_of_revStep (R := R) (n := n) htr.1 hC htr.2
    have hrest := ih htr.2
    simpa only [sub_add_sub_cancel] using hstep.add hrest

private theorem ns_refutableInDegree_inductionCNF_of_lt_two_pow {n d : ℕ} (hnd : n + 1 < 2 ^ d) :
    NS.RefutableInDegree ((CNF.inductionCNF n).toBoolPolys R) d := by
  obtain ⟨ms, C, htr, hnC⟩ := reversiblePebblable_pathDigraph_iff.2 (by omega : n + 2 ≤ 2 ^ d)
  have h1 := nsDerivable_sub_of_mTr (R := R) (n := n) htr (by simp)
  have hempty : setMono (R := R) (n := n) ∅ = 1 := by simp [setMono]
  rw [hempty] at h1
  set FC := Finset.univ.filter (fun w : Fin (n + 1) => w.val ∈ C)
  have hlast : Fin.last n ∈ FC := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnC⟩
  have hCcard : C.card ≤ d := card_le_of_reversiblePebbleGame_mTr htr (by simp)
  have hFCcard : FC.card ≤ d := (card_filter_val_mem_le C).trans hCcard
  have hsink := NSDerivable.mem (sink_mem_toBoolPolys (R := R) n) (totalDegree_X_le _)
  have h2_raw := hsink.mul_left (totalDegree_prod_X_le (R := R) (FC.erase (Fin.last n)))
  have herase : (FC.erase (Fin.last n)).card + 1 = FC.card := Finset.card_erase_add_one hlast
  have hprod : (∏ w ∈ FC.erase (Fin.last n), (X w : MvPolynomial (Fin (n + 1)) R)) *
      X (Fin.last n) = setMono C := by
    rw [mul_comm, setMono, Finset.mul_prod_erase FC _ hlast]
  have h2 : NSDerivable ((CNF.inductionCNF n).toBoolPolys R) d (setMono C) := by
    obtain ⟨P, hP, hPd⟩ := h2_raw
    exact ⟨P, hprod ▸ hP, hPd.trans (by omega)⟩
  have hdone : NSDerivable ((CNF.inductionCNF n).toBoolPolys R) d 1 := by
    simpa only [sub_add_cancel] using h1.add h2
  exact hdone

/-- **Strengthened Theorem 1 of [BussPitassi1998]** (§4.1, p. 6): for every `n : ℕ`,
`(CNF.inductionCNF n).toBoolPolys R` admits a static Nullstellensatz refutation of `NS.degree` at
most `Nat.log 2 (n + 1) + 1` over every commutative ring `R`, without using any Boolean axioms. -/
public theorem NS.refutableInDegree_inductionCNF (n : ℕ) :
    NS.RefutableInDegree ((CNF.inductionCNF n).toBoolPolys R) (Nat.log 2 (n + 1) + 1) :=
  ns_refutableInDegree_inductionCNF_of_lt_two_pow
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1))

end NSUpperBound

/-! ### Exact static Nullstellensatz lower bound and universal threshold -/

section NSLowerBound

variable {R : Type*} [CommRing R]

/-- Reachability of a pebble configuration on `pathDigraph` with at most `d` pebbles. -/
private def Reachable (d : ℕ) (C : Finset ℕ) : Prop :=
  ∃ ms, (reversiblePebbleGame pathDigraph d).MTr ∅ ms C

/-- Variable indices in the support of a monomial, embedded directly into `ℕ` so that `0` maps to
the source `0` of `pathDigraph` and `i` maps to `i`. -/
private def monomSet {n : ℕ} (μ : Fin (n + 1) →₀ ℕ) : Finset ℕ :=
  μ.support.image Fin.val

private theorem monomSet_zero {n : ℕ} : monomSet (0 : Fin (n + 1) →₀ ℕ) = ∅ := by
  simp [monomSet]

private theorem monomSet_add_single {n : ℕ} (v : Fin (n + 1)) (μ : Fin (n + 1) →₀ ℕ) :
    monomSet (Finsupp.single v 1 + μ) = insert v.val (monomSet μ) := by
  ext k
  simp only [monomSet, Finset.mem_insert, Finset.mem_image, Finsupp.mem_support_iff,
    add_apply, Finsupp.single_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hvi : v = i
    · exact Or.inl (by subst hvi; rfl)
    · exact Or.inr ⟨i, by simpa [Ne.symm hvi] using hi, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨v, by simp, rfl⟩
    · refine ⟨i, ?_, rfl⟩
      by_cases hvi : v = i <;> simp [hvi, hi]

private theorem card_monomSet_le_totalDegree {n : ℕ} {P : MvPolynomial (Fin (n + 1)) R}
    {μ : Fin (n + 1) →₀ ℕ} (hμ : μ ∈ P.support) : (monomSet μ).card ≤ P.totalDegree := by
  have h1 : (monomSet μ).card ≤ μ.support.card := Finset.card_image_le
  have h2 : μ.support.card ≤ μ.degree := by
    change μ.support.card ≤ ∑ i ∈ μ.support, μ i
    simpa using Finset.sum_le_sum (s := μ.support) (f := fun _ => 1) (g := fun i => μ i)
      fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
  exact h1.trans (h2.trans (le_totalDegree hμ))

/-- Characteristic-free Nullstellensatz design functional for `IND_{n+1}`: the `R`-linear map
sending a monomial `μ` to `1` iff its variable support `monomSet μ` is reachable in
`reversiblePebbleGame pathDigraph d`, and `0` otherwise. -/
private noncomputable def designEval (n d : ℕ) : MvPolynomial (Fin (n + 1)) R →ₗ[R] R :=
  open Classical in
  (basisMonomials (Fin (n + 1)) R).constr R fun μ =>
    if Reachable d (monomSet μ) then (1 : R) else 0

private theorem designEval_monomial (n d : ℕ) (μ : Fin (n + 1) →₀ ℕ) (c : R) :
    designEval n d (monomial μ c) =
      open Classical in if Reachable d (monomSet μ) then c else 0 := by
  classical
  rw [show monomial μ c = c • basisMonomials (Fin (n + 1)) R μ by simp [smul_monomial],
    map_smul, designEval, Module.Basis.constr_basis, smul_eq_mul]
  split_ifs <;> simp

private theorem designEval_one (n d : ℕ) : designEval (R := R) n d 1 = 1 := by
  classical
  rw [show (1 : MvPolynomial (Fin (n + 1)) R) = monomial 0 1 from rfl, designEval_monomial,
    monomSet_zero, ite_eq_left ⟨[], .refl⟩]

private theorem designEval_mul_eq_sum (n d : ℕ) (g P : MvPolynomial (Fin (n + 1)) R) :
    designEval n d (g * P) =
      ∑ μ ∈ P.support, designEval n d (g * monomial μ (P.coeff μ)) := by
  conv_lhs => rw [P.as_sum, Finset.mul_sum, map_sum]

private theorem designEval_boolAxiom_mul (n d : ℕ) (v : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) R) :
    designEval n d (boolAxiom v * P) = 0 := by
  classical
  rw [designEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [boolAxiom, sub_mul, map_sub]
  have h2 : (X v ^ 2 : MvPolynomial (Fin (n + 1)) R) * monomial μ (P.coeff μ) =
      monomial (Finsupp.single v 2 + μ) (P.coeff μ) := by
    simp [X_pow_eq_monomial, monomial_mul_monomial]
  have h1 : (X v : MvPolynomial (Fin (n + 1)) R) * monomial μ (P.coeff μ) =
      monomial (Finsupp.single v 1 + μ) (P.coeff μ) := by
    simp [X, monomial_mul_monomial]
  have hsupp : (Finsupp.single v 2 + μ).support = (Finsupp.single v 1 + μ).support := by
    ext i
    simp only [Finsupp.mem_support_iff, add_apply, Finsupp.single_apply]
    by_cases hiv : v = i <;> simp [hiv]
  rw [h2, h1, designEval_monomial, designEval_monomial]
  have hset : monomSet (Finsupp.single v 2 + μ) = monomSet (Finsupp.single v 1 + μ) := by
    simp [monomSet, hsupp]
  rw [hset, sub_self]

private theorem reachable_iff_insert_of_revStep {d v : ℕ} {A : Finset ℕ}
    (hA : A.card ≤ d) (hB : (insert v A).card ≤ d)
    (hpred : ∀ u, pathDigraph.Adj u v → u ∈ A) :
    Reachable d A ↔ Reachable d (insert v A) := by
  by_cases hv : v ∈ A
  · rw [Finset.insert_eq_of_mem hv]
  · have hstep : RevStep pathDigraph A (.place v) (insert v A) := .place hv hpred
    have hback : RevStep pathDigraph (insert v A) (.remove v) A := hstep.swap pathDigraph_irrefl
    exact ⟨fun ⟨ms, hms⟩ => ⟨ms ++ [.place v], LTS.MTr.stepR _ hms ⟨hstep, hB⟩⟩,
      fun ⟨ms, hms⟩ => ⟨ms ++ [.remove v], LTS.MTr.stepR _ hms ⟨hback, hA⟩⟩⟩

private theorem designEval_source_mul {n d : ℕ} {P : MvPolynomial (Fin (n + 1)) R}
    (hdeg : P.totalDegree + 1 ≤ d) :
    designEval n d ((1 - X 0) * P) = 0 := by
  classical
  rw [designEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  rw [sub_mul, one_mul, map_sub]
  have h1 : (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) * monomial μ (P.coeff μ) =
      monomial (Finsupp.single 0 1 + μ) (P.coeff μ) := by
    simp [X, monomial_mul_monomial]
  rw [h1, designEval_monomial, designEval_monomial, monomSet_add_single]
  have hcard_μ : (monomSet μ).card ≤ d - 1 := by
    have := card_monomSet_le_totalDegree hμ; omega
  have hB : (insert (0 : Fin (n + 1)).val (monomSet μ)).card ≤ d :=
    (Finset.card_insert_le _ _).trans (by omega)
  have hpred : ∀ u, pathDigraph.Adj u (0 : Fin (n + 1)).val → u ∈ monomSet μ :=
    fun _ hu => absurd hu pathDigraph_source
  rw [reachable_iff_insert_of_revStep (by omega) hB hpred, sub_self]

private theorem designEval_sink_mul {n d : ℕ} (hpow : 2 ^ d ≤ n + 1)
    (P : MvPolynomial (Fin (n + 1)) R) :
    designEval n d (X (Fin.last n) * P) = 0 := by
  classical
  rw [designEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  have h1 : (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) * monomial μ (P.coeff μ) =
      monomial (Finsupp.single (Fin.last n) 1 + μ) (P.coeff μ) := by
    simp [X, monomial_mul_monomial]
  rw [h1, designEval_monomial]
  have hnot : ¬ Reachable d (monomSet (Finsupp.single (Fin.last n) 1 + μ)) := by
    rintro ⟨ms, hreach⟩
    have hmem : n ∈ monomSet (Finsupp.single (Fin.last n) 1 + μ) := by
      rw [monomSet_add_single]
      exact Finset.mem_insert_self _ _
    have := add_two_le_of_reversiblePebbleGame_pathDigraph_mTr hreach hmem
    omega
  exact ite_eq_right hnot

private theorem designEval_step_mul {n d : ℕ} {a b : Fin (n + 1)} (hab : b.val = a.val + 1)
    {P : MvPolynomial (Fin (n + 1)) R} (hdeg : P.totalDegree + 2 ≤ d) :
    designEval n d (X a * (1 - X b) * P) = 0 := by
  classical
  rw [designEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have h1 : (X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R) * monomial μ (P.coeff μ) =
      monomial (Finsupp.single a 1 + μ) (P.coeff μ) -
      monomial (Finsupp.single b 1 + (Finsupp.single a 1 + μ)) (P.coeff μ) := by
    rw [mul_sub, mul_one, sub_mul]
    congr 1
    · simp [X, monomial_mul_monomial]
    · rw [mul_assoc, mul_left_comm (X a) (X b)]
      simp [X, monomial_mul_monomial]
  rw [h1, map_sub, designEval_monomial, designEval_monomial]
  have hcard_μ : (monomSet μ).card ≤ d - 2 := by
    have := card_monomSet_le_totalDegree hμ; omega
  set A := monomSet (Finsupp.single a 1 + μ)
  have hA_eq : A = insert a.val (monomSet μ) := monomSet_add_single a μ
  have hB_eq : monomSet (Finsupp.single b 1 + (Finsupp.single a 1 + μ)) = insert b.val A :=
    monomSet_add_single b _
  have hA_card : A.card ≤ d - 1 := by rw [hA_eq]; finset_card
  have hB_card : (insert b.val A).card ≤ d := by finset_card
  have hpred : ∀ u, pathDigraph.Adj u b.val → u ∈ A := by
    intro u hu
    rw [pathDigraph_adj] at hu
    rw [hA_eq]
    exact Finset.mem_insert.2 (.inl (by omega))
  rw [hB_eq, reachable_iff_insert_of_revStep (by omega) hB_card hpred, sub_self]

private theorem ns_lt_two_pow_of_refutableInDegree_inductionCNF [Nontrivial R] {n d : ℕ}
    (h : NS.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) d) :
    n + 1 < 2 ^ d := by
  by_contra hge
  push Not at hge
  obtain ⟨P, hP, hdeg⟩ := h
  have hzero : designEval (R := R) n d 1 = 0 := by
    rw [← hP, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hPi : P i = 0
    · simp [hPi]
    · have hdi := (NS.degree_le_iff.1 hdeg) i hPi
      rcases mem_inductionPolys_cases (List.get_mem _ i) with
        heq | heq | ⟨a, b, hab, heq⟩ | ⟨v, heq⟩
      · rw [heq] at hdi ⊢
        rw [totalDegree_one_sub_X] at hdi
        exact designEval_source_mul (by omega)
      · rw [heq]; exact designEval_sink_mul hge (P i)
      · rw [heq] at hdi ⊢
        rw [totalDegree_step_eq_two (R := R) hab] at hdi
        exact designEval_step_mul hab (by omega)
      · rw [heq]; exact designEval_boolAxiom_mul n d v (P i)
  rw [designEval_one] at hzero
  exact one_ne_zero hzero

/-- **`IND_{n+1}` lower bound of Theorem 4 of [BussPitassi1998]** (§4.2, p. 7; the `NEARPHP_N` half
of Theorem 4 is not formalized): over any nontrivial commutative ring `R`, the `n`-step induction
principle (with Boolean axioms) has no static Nullstellensatz refutation of `NS.degree` at most
`Nat.log 2 (n + 1)`.

Proved via Bennett's reversible path-pebbling lower bound
(`Cslib.Pebbling.add_two_le_of_reversiblePebbleGame_pathDigraph_mTr`) rather than Buss–Pitassi's
`NEARPHP_N` / block-respecting designs (§§4.2–6). In terms of Buss–Pitassi's multiplier degree
`m = maxᵢ deg(Qᵢ)`, since `NS.degree ≤ m + 2`, this implies `m ≥ ⌊log₂(n + 1)⌋ - 1` for every
`n : ℕ`, matching or strengthening Theorem 4 everywhere. -/
public theorem NS.not_refutableInDegree_inductionCNF [Nontrivial R] (n : ℕ) :
    ¬ NS.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) (Nat.log 2 (n + 1)) :=
  fun h => Nat.not_lt.2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
    (ns_lt_two_pow_of_refutableInDegree_inductionCNF h)

/-- **Exact universal static Nullstellensatz degree threshold for the induction principle**
([BussPitassi1998]): for every `n, d : ℕ` and every nontrivial commutative ring `R`,
`CNF.inductionCNF n` (with Boolean axioms) has a static Nullstellensatz refutation of `NS.degree`
at most `d` iff `n + 1 < 2 ^ d` (equivalently `Nat.log 2 (n + 1) + 1 ≤ d`). -/
public theorem NS.refutableInDegree_inductionCNF_iff [Nontrivial R] {n d : ℕ} :
    NS.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) d ↔ n + 1 < 2 ^ d :=
  ⟨ns_lt_two_pow_of_refutableInDegree_inductionCNF, fun hnd =>
    (ns_refutableInDegree_inductionCNF_of_lt_two_pow hnd).mono (List.subset_append_left _ _) le_rfl⟩

end NSLowerBound

/-! ### Unconditional unbounded degree separation -/

/-- **Unconditional unbounded degree separation of Resolution, PC, and PCR from Nullstellensatz**
([CleggEdmondsImpagliazzo1996]; [BussPitassi1998]): for every degree bound `c : ℕ`, there exists
`n : ℕ` (namely `n = 2 ^ c - 1`, giving `IND_{2^c}`) such that `CNF.inductionCNF n` has a
width-`2` resolution refutation, a degree-`2` Boolean-axiom-free PC refutation, and a degree-`3`
PCR refutation over every commutative ring, yet admits no static Nullstellensatz refutation of
degree at most `c` over any nontrivial commutative ring. -/
public theorem exists_inductionCNF_degree_separation (c : ℕ) :
    ∃ n : ℕ,
      (CNF.inductionCNF n).RefutableInWidth 2 ∧
      (∀ (R : Type u) [CommRing R],
        PC.RefutableInDegree ((CNF.inductionCNF n).toBoolPolys R) 2) ∧
      (∀ (R : Type u) [CommRing R],
        PC.RefutableInDegree ((CNF.inductionCNF n).toPCRPolys R) 3) ∧
      (∀ (R : Type u) [CommRing R] [Nontrivial R],
        ¬ NS.RefutableInDegree
          ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) c) := by
  have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  refine ⟨2 ^ c - 1, CNF.refutableInWidth_inductionCNF _,
    fun R _ => PC.refutableInDegree_inductionCNF _,
    fun R _ => PC.refutableInDegree_inductionCNF_toPCRPolys _,
    fun R _ _ hns => ?_⟩
  have hlt := (NS.refutableInDegree_inductionCNF_iff (R := R)).1 hns
  omega

end Cslib.Logic.PL
