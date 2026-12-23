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
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.SupportEval
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Resolution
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
  simp only [List.consecutivePairs, List.mem_iff_getElem, List.length_zip, List.length_finRange,
    List.length_tail, Nat.add_sub_cancel, List.getElem_zip, List.getElem_finRange,
    List.getElem_tail, Prod.mk.injEq, Fin.ext_iff, Fin.val_cast]
  exact ⟨fun ⟨_, _, h1, h2⟩ => by omega, fun h => ⟨a.val, by omega, rfl, h.symm⟩⟩

private theorem stepClause_mem_inductionCNF {n : ℕ} {a b : Fin (n + 1)} (hab : b.val = a.val + 1) :
    Clause.imp [a] b ∈ CNF.inductionCNF n := by
  simp only [CNF.inductionCNF, CNF.implicationChain, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨(a, b), mem_consecutivePairs_finRange.2 hab, rfl⟩)

variable {R : Type*} [CommRing R]

private theorem source_mem_toBoolPolys (n : ℕ) :
    (1 - X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ∈
      (CNF.inductionCNF n).toBoolPolys R :=
  List.mem_map.2 ⟨[(0, true)], by simp [CNF.inductionCNF], by simp [Literal.truthPoly]⟩

private theorem sink_mem_toBoolPolys (n : ℕ) :
    (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ∈ (CNF.inductionCNF n).toBoolPolys R :=
  List.mem_map.2 ⟨[(Fin.last n, false)], by simp [CNF.inductionCNF], by simp [Literal.truthPoly]⟩

private theorem step_mem_toBoolPolys {n : ℕ} {a b : Fin (n + 1)} (hab : b.val = a.val + 1) :
    (X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R) ∈ (CNF.inductionCNF n).toBoolPolys R :=
  List.mem_map.2 ⟨Clause.imp [a] b, stepClause_mem_inductionCNF hab,
    by simp [Clause.imp, Clause.impLits, Literal.truthPoly, Std.Internal.Sat.Literal.negate]⟩

private theorem mem_inductionPolys_cases {n : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    (hf : f ∈ (CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) :
    f = 1 - X 0 ∨ f = X (Fin.last n) ∨
      (∃ a b : Fin (n + 1), b.val = a.val + 1 ∧ f = X a * (1 - X b)) ∨
      (∃ v : Fin (n + 1), f = boolAxiom v) := by
  simp only [CNF.toBoolPolys, CNF.inductionCNF, CNF.implicationChain, List.mem_append,
    List.mem_map, List.mem_singleton, mem_boolAxioms] at hf
  rcases hf with ⟨_, (rfl | ⟨⟨a, b⟩, hab, rfl⟩) | rfl, rfl⟩ | ⟨v, rfl⟩
  · exact Or.inl (by simp [Literal.truthPoly])
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, mem_consecutivePairs_finRange.1 hab,
      by simp [Clause.imp, Clause.impLits, Literal.truthPoly, Std.Internal.Sat.Literal.negate]⟩))
  · exact Or.inr (Or.inl (by simp [Literal.truthPoly]))
  · exact Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))

private theorem totalDegree_step_eq_two [Nontrivial R] {n : ℕ} (a b : Fin (n + 1)) :
    ((X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R)).totalDegree = 2 := by
  have h2 : (-(X a * X b) : MvPolynomial (Fin (n + 1)) R).totalDegree = 2 := by
    rw [totalDegree_neg, show (X a * X b : MvPolynomial (Fin (n + 1)) R) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 by simp [X, monomial_mul_monomial],
      totalDegree_monomial _ one_ne_zero]
    simp [Finsupp.sum_add_index']
  rw [show (X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R) = X a + -(X a * X b) by ring,
    totalDegree_add_eq_right_of_totalDegree_lt (by rw [totalDegree_X, h2]; omega), h2]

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
    exact ⟨[[(0, true)]], CNF.IsProof.nil.mem (by simp [CNF.inductionCNF]),
      List.mem_cons_self, by simp,
      List.forall_mem_singleton.2 ((List.toFinset_card_le _).trans (by simp))⟩
  | succ k ih =>
    intro hk
    obtain ⟨ls, hls, hmem, hlen, hw⟩ := ih (by omega)
    let a : Fin (n + 1) := ⟨k, by omega⟩
    let b : Fin (n + 1) := ⟨k + 1, by omega⟩
    let cstep : Clause (Fin (n + 1)) := Clause.imp [a] b
    have hstep : cstep ∈ CNF.inductionCNF n := stepClause_mem_inductionCNF (a := a) (b := b) rfl
    have hcstep : cstep = [(a, false), (b, true)] := by
      simp [cstep, Clause.imp, Clause.impLits, Std.Internal.Sat.Literal.negate]
    have h2 : (CNF.inductionCNF n).IsProof ([(b, true)] :: cstep :: ls) := by
      have hr := (hls.mem hstep).resolvent a (List.mem_cons_of_mem _ hmem) List.mem_cons_self
        List.mem_cons_self (hcstep ▸ List.mem_cons_self)
      rwa [show Clause.resolvent [(a, true)] cstep a = [(b, true)] by
        simp [Clause.resolvent, hcstep]] at hr
    refine ⟨[(b, true)] :: cstep :: ls, h2, List.mem_cons_self,
      by simp only [List.length_cons]; omega, ?_⟩
    simp only [List.forall_mem_cons]
    exact ⟨(List.toFinset_card_le _).trans (by simp),
      (List.toFinset_card_le _).trans (by simp [hcstep]), hw⟩

private theorem exists_resolution_refutation_inductionCNF (n : ℕ) :
    ∃ ls, (CNF.inductionCNF n).IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 2 * n + 3 ∧
      ∀ c ∈ ls, c.width ≤ 2 := by
  obtain ⟨ls, hls, hmem, hlen, hw⟩ := exists_resolution_unit_inductionCNF n n le_rfl
  change [(Fin.last n, true)] ∈ ls at hmem
  have h2 : (CNF.inductionCNF n).IsProof ([] :: [(Fin.last n, false)] :: ls) := by
    have hr := (hls.mem (by simp [CNF.inductionCNF] :
        [(Fin.last n, false)] ∈ CNF.inductionCNF n)).resolvent
      (Fin.last n) (List.mem_cons_of_mem _ hmem) List.mem_cons_self List.mem_cons_self
      List.mem_cons_self
    rwa [show Clause.resolvent [(Fin.last n, true)] [(Fin.last n, false)] (Fin.last n) = [] by
      simp [Clause.resolvent]] at hr
  refine ⟨[] :: [(Fin.last n, false)] :: ls, h2, List.mem_cons_self,
    by simp only [List.length_cons]; omega, ?_⟩
  simp only [List.forall_mem_cons]
  exact ⟨by simp, (List.toFinset_card_le _).trans (by simp), hw⟩

/-- `CNF.inductionCNF n` has a width-`2` resolution refutation for every `n : ℕ`. -/
public theorem CNF.refutableInWidth_inductionCNF (n : ℕ) :
    (CNF.inductionCNF n).RefutableInWidth 2 :=
  let ⟨ls, hls, hnil, _, hw⟩ := exists_resolution_refutation_inductionCNF n
  ⟨ls, hls, hnil, hw⟩

/-- `CNF.inductionCNF n` has a resolution refutation of length at most `2 * n + 3` for every
`n : ℕ`. -/
public theorem CNF.refutableInSize_inductionCNF (n : ℕ) :
    (CNF.inductionCNF n).RefutableInSize (2 * n + 3) :=
  let ⟨ls, hls, hnil, hlen, _⟩ := exists_resolution_refutation_inductionCNF n
  ⟨ls, hls, hnil, hlen⟩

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
      exact (card_support_X_le_one (Fin.last n)).trans (by omega)
    · simp only [PC.degree_cons, PC.degree_nil, max_le_iff]
      exact ⟨by total_degree, Nat.zero_le _⟩
  | succ k ih =>
    intro hk
    obtain ⟨ls, hls, hmem, hsize, hdeg⟩ := ih (by omega)
    let a : Fin (n + 1) := ⟨n - (k + 1), by omega⟩
    let b : Fin (n + 1) := ⟨n - k, by omega⟩
    have h2 := (hls.mulVar a hmem).mem
      (step_mem_toBoolPolys (a := a) (b := b) (by simp only [a, b]; omega))
    have h3 : PC.IsProof ((CNF.inductionCNF n).toBoolPolys R)
        (X a :: (X a * (1 - X b)) :: (X a * X b) :: ls) := by
      have h := h2.linear (1 : R) 1 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      rwa [show C (1 : R) * (X a * (1 - X b)) + C (1 : R) * (X a * X b) = X a by
        rw [C_1]; ring] at h
    refine ⟨X a :: (X a * (1 - X b)) :: (X a * X b) :: ls, h3, List.mem_cons_self, ?_, ?_⟩
    · simp only [PC.size_cons]
      have : (X a : MvPolynomial (Fin (n + 1)) R).support.card ≤ 1 := card_support_X_le_one a
      have : (X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R).support.card ≤ 2 :=
        (card_support_monomial_mul_le (Finsupp.single a 1) (1 : R) (1 - X b)).trans
          (Literal.card_support_truthPoly_le (R := R) (b, false))
      have : (X a * X b : MvPolynomial (Fin (n + 1)) R).support.card ≤ 1 :=
        (card_support_monomial_mul_le (Finsupp.single a 1) (1 : R) (X b)).trans
          (card_support_X_le_one b)
      omega
    · simp only [PC.degree_cons, max_le_iff]
      exact ⟨by total_degree, by total_degree, by total_degree, hdeg⟩

private theorem exists_pc_refutation_inductionCNF (n : ℕ) :
    ∃ ls, PC.IsProof ((CNF.inductionCNF n).toBoolPolys R) ls ∧ 1 ∈ ls ∧
      PC.size ls ≤ 4 * (n + 1) ∧ PC.degree ls ≤ 2 := by
  obtain ⟨ls, hls, hmem, hsize, hdeg⟩ := exists_pc_var_inductionCNF (R := R) n n le_rfl
  rw [show (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext (Nat.sub_self n)] at hmem
  have h2 : PC.IsProof ((CNF.inductionCNF n).toBoolPolys R) (1 :: (1 - X 0) :: ls) := by
    have h := (hls.mem (source_mem_toBoolPolys n)).linear (1 : R) 1 List.mem_cons_self
      (List.mem_cons_of_mem _ hmem)
    rwa [show C (1 : R) * (1 - X 0) + C (1 : R) * X 0 = (1 : MvPolynomial (Fin (n + 1)) R) by
      rw [C_1]; ring] at h
  refine ⟨1 :: (1 - X 0) :: ls, h2, List.mem_cons_self, ?_, ?_⟩
  · simp only [PC.size_cons]
    have : (1 : MvPolynomial (Fin (n + 1)) R).support.card ≤ 1 := card_support_monomial_le_one 0 1
    have : (1 - X 0 : MvPolynomial (Fin (n + 1)) R).support.card ≤ 2 :=
      Literal.card_support_truthPoly_le (R := R) (0, false)
    omega
  · simp only [PC.degree_cons, max_le_iff]
    exact ⟨by total_degree, by total_degree, hdeg⟩

/-- Dynamic polynomial calculus refutes `(CNF.inductionCNF n).toBoolPolys R` in constant degree `2`
over every commutative ring `R`, without using any Boolean axioms [CleggEdmondsImpagliazzo1996]. -/
public theorem PC.refutableInDegree_inductionCNF (n : ℕ) :
    PC.RefutableInDegree ((CNF.inductionCNF n).toBoolPolys R) 2 :=
  let ⟨ls, hls, h1, _, hdeg⟩ := exists_pc_refutation_inductionCNF (R := R) n
  ⟨ls, hls, h1, hdeg⟩

/-- Dynamic polynomial calculus refutes `(CNF.inductionCNF n).toBoolPolys R` in monomial size at
most `4 * (n + 1)` over every commutative ring `R`, without using any Boolean axioms. -/
public theorem PC.refutableInSize_inductionCNF (n : ℕ) :
    PC.RefutableInSize ((CNF.inductionCNF n).toBoolPolys R) (4 * (n + 1)) :=
  let ⟨ls, hls, h1, hsize, _⟩ := exists_pc_refutation_inductionCNF (R := R) n
  ⟨ls, hls, h1, hsize⟩

/-- The `n`-step propositional induction principle is unsatisfiable. -/
public theorem CNF.not_satisfiable_inductionCNF (n : ℕ) : ¬ (CNF.inductionCNF n).Satisfiable :=
  let ⟨_, hls, h1, _⟩ :=
    (PC.refutableInDegree_inductionCNF (R := ℤ) n).mono (List.subset_append_left _ _) le_rfl
  CNF.not_satisfiable_of_pc hls h1

private theorem pc_not_refutableInDegree_one_inductionCNF [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    ¬ PC.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) 1 := by
  rintro ⟨ls, hls, h1, hdeg⟩
  let σ : Fin (n + 1) → R := fun i => if i.val = 0 then 1 else 0
  have hmem : MvPolynomial.aeval σ (1 : MvPolynomial (Fin (n + 1)) R) = 0 :=
    hls.mem_of_degree_le hdeg (LinearMap.ker (MvPolynomial.aeval σ).toLinearMap)
      (fun f hf hfd => by
        change MvPolynomial.aeval σ f = 0
        rcases mem_inductionPolys_cases hf with rfl | rfl | ⟨a, b, -, rfl⟩ | ⟨v, rfl⟩
        · simp [σ]
        · simp [σ, Fin.last, show n ≠ 0 by omega]
        · have := totalDegree_step_eq_two (R := R) a b
          omega
        · by_cases hv : v.val = 0 <;> simp [boolAxiom, σ])
      (fun v p hp _ => by
        change MvPolynomial.aeval σ (X v * p) = 0
        rw [map_mul, show MvPolynomial.aeval σ p = 0 from hp, mul_zero])
      1 h1
  simp at hmem

/-- **Exact dynamic PC degree threshold for the induction principle:** for `n ≥ 1` over any
nontrivial commutative ring `R`, `CNF.inductionCNF n` (with Boolean axioms) is PC-refutable in
degree `d` iff `2 ≤ d`. -/
public theorem PC.refutableInDegree_inductionCNF_iff [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) {d : ℕ} :
    PC.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) d ↔ 2 ≤ d :=
  ⟨fun h => by_contra fun hlt =>
      pc_not_refutableInDegree_one_inductionCNF hn (h.mono (List.Subset.refl _) (by omega)),
    fun hd => (PC.refutableInDegree_inductionCNF n).mono (List.subset_append_left _ _) hd⟩

end PCBounds

/-! ### Exact static Nullstellensatz upper bound via reversible path pebbling -/

section NSUpperBound

variable {R : Type*} [CommRing R]

private def NSDerivable {V R : Type*} [CommSemiring R] (F : List (MvPolynomial V R)) (d : ℕ)
    (q : MvPolynomial V R) : Prop :=
  ∃ P, NS.IsProof F P q ∧ NS.degree F P ≤ d

private theorem NSDerivable.zero {V R : Type*} [CommSemiring R] (F : List (MvPolynomial V R))
    (d : ℕ) : NSDerivable F d 0 :=
  ⟨fun _ => 0, NS.IsProof.zero F, (NS.degree_zero F).symm ▸ Nat.zero_le d⟩

private theorem NSDerivable.mul_mem {V R : Type*} [CommSemiring R] {F : List (MvPolynomial V R)}
    {d : ℕ} {f g : MvPolynomial V R} (hf : f ∈ F) (hdeg : f.totalDegree + g.totalDegree ≤ d) :
    NSDerivable F d (g * f) :=
  let ⟨i, hi⟩ := List.get_of_mem hf
  ⟨Pi.single i g, by simpa only [hi, mul_comm] using NS.IsProof.single_mul F i g,
    (NS.degree_single_le F i g).trans (hi ▸ hdeg)⟩

private theorem NSDerivable.add {V R : Type*} [CommSemiring R] {F : List (MvPolynomial V R)} {d : ℕ}
    {p q : MvPolynomial V R} (hp : NSDerivable F d p) (hq : NSDerivable F d q) :
    NSDerivable F d (p + q) :=
  let ⟨P, hP, hdP⟩ := hp
  let ⟨Q, hQ, hdQ⟩ := hq
  ⟨fun i => P i + Q i, hP.add hQ, (NS.degree_add_le F P Q).trans (max_le hdP hdQ)⟩

private theorem NSDerivable.neg {V : Type*} {F : List (MvPolynomial V R)} {d : ℕ}
    {q : MvPolynomial V R} (hq : NSDerivable F d q) : NSDerivable F d (-q) :=
  let ⟨Q, hQ, hdQ⟩ := hq
  ⟨fun i => -1 * Q i, by simpa only [neg_one_mul] using hQ.mul_left (-1),
    (NS.degree_mul_left_le F (-1) Q).trans (by simpa using hdQ)⟩

/-- Product of the variables `X v` for `v : Fin (n + 1)` with `v.val ∈ S`. -/
private noncomputable def setMono {n : ℕ} (S : Finset ℕ) : MvPolynomial (Fin (n + 1)) R :=
  ∏ v ∈ Finset.univ.filter (fun v : Fin (n + 1) => v.val ∈ S), X v

private theorem card_filter_val_mem_le {n : ℕ} (S : Finset ℕ) :
    (Finset.univ.filter (fun v : Fin (n + 1) => v.val ∈ S)).card ≤ S.card := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  exact Finset.card_le_card fun k hk => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hk
    exact (Finset.mem_filter.1 hv).2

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
    have hC_card : FC.card + 1 ≤ d := by
      rw [← Finset.card_insert_of_notMem hv', ← hFins]
      exact (card_filter_val_mem_le (insert v C)).trans hcard
    by_cases hv0 : v = 0
    · have hv'0 : v' = 0 := Fin.ext hv0
      rw [show setMono (R := R) (n := n) C - setMono (insert v C) = setMono C * (1 - X 0) by
        simp only [setMono, hFins, hv'0, Finset.prod_insert (hv'0 ▸ hv')]
        ring]
      exact NSDerivable.mul_mem (source_mem_toBoolPolys n) (by
        have := totalDegree_one_sub_X_le (R := R) (0 : Fin (n + 1))
        have : (setMono (R := R) (n := n) C).totalDegree ≤ FC.card := by total_degree [setMono]
        omega)
    · let u' : Fin (n + 1) := ⟨v - 1, by omega⟩
      have hu' : u' ∈ FC := Finset.mem_filter.2 ⟨Finset.mem_univ _, hpred (v - 1) (by simp; omega)⟩
      rw [show setMono (R := R) (n := n) C - setMono (insert v C) =
          (∏ w ∈ FC.erase u', X w) * (X u' * (1 - X v')) by
        have hprodC : setMono (R := R) (n := n) C = X u' * ∏ w ∈ FC.erase u', X w := by
          simpa only [setMono] using (Finset.mul_prod_erase FC _ hu').symm
        have hprodIns : setMono (R := R) (n := n) (insert v C) = X v' * setMono C := by
          simpa only [setMono, hFins] using Finset.prod_insert hv'
        rw [hprodIns, hprodC]
        ring]
      exact NSDerivable.mul_mem
        (step_mem_toBoolPolys (a := u') (b := v') (by simp [u', v']; omega)) (by
          have : (X u' * (1 - X v') : MvPolynomial (Fin (n + 1)) R).totalDegree ≤ 2 := by
            total_degree
          have : (∏ w ∈ FC.erase u', (X w : MvPolynomial (Fin (n + 1)) R)).totalDegree ≤
              (FC.erase u').card := by total_degree
          have := Finset.card_erase_add_one hu'
          omega)
  · have hfeq : Finset.univ.filter (fun w : Fin (n + 1) => w.val ∈ insert v C) = FC :=
      Finset.filter_congr fun w _ => by
        simp only [Finset.mem_insert, or_iff_right (by omega : w.val ≠ v)]
    rw [setMono, setMono, hfeq, sub_self]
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
    simpa only [sub_add_sub_cancel] using
      (nsDerivable_sub_of_revStep (R := R) (n := n) htr.1 hC htr.2).add (ih htr.2)

private theorem ns_refutableInDegree_inductionCNF_of_lt_two_pow {n d : ℕ} (hnd : n + 1 < 2 ^ d) :
    NS.RefutableInDegree ((CNF.inductionCNF n).toBoolPolys R) d := by
  obtain ⟨ms, C, htr, hnC⟩ := reversiblePebblable_pathDigraph_iff.2 (by omega : n + 2 ≤ 2 ^ d)
  have h1 := nsDerivable_sub_of_mTr (R := R) (n := n) htr (by simp)
  rw [show setMono (R := R) (n := n) ∅ = 1 by simp [setMono]] at h1
  set FC := Finset.univ.filter (fun w : Fin (n + 1) => w.val ∈ C)
  have hlast : Fin.last n ∈ FC := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnC⟩
  have hFCcard : FC.card ≤ d :=
    (card_filter_val_mem_le C).trans (card_le_of_reversiblePebbleGame_mTr htr (by simp))
  have h2 : NSDerivable ((CNF.inductionCNF n).toBoolPolys R) d (setMono C) := by
    rw [show setMono (R := R) (n := n) C =
        (∏ w ∈ FC.erase (Fin.last n), X w) * X (Fin.last n) by
      rw [mul_comm, setMono, Finset.mul_prod_erase FC _ hlast]]
    exact NSDerivable.mul_mem (sink_mem_toBoolPolys n) (by
      have := totalDegree_X_le (R := R) (Fin.last n)
      have : (∏ w ∈ FC.erase (Fin.last n), (X w : MvPolynomial (Fin (n + 1)) R)).totalDegree ≤
          (FC.erase (Fin.last n)).card := by total_degree
      have := Finset.card_erase_add_one hlast
      omega)
  change NSDerivable ((CNF.inductionCNF n).toBoolPolys R) d 1
  simpa only [sub_add_cancel] using h1.add h2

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

/-- Characteristic-free weight for `IND_{n+1}`: `1` iff the embedded variable support is reachable
in `reversiblePebbleGame pathDigraph d`, and `0` otherwise. -/
private noncomputable def indWeight {n : ℕ} (R : Type*) [Semiring R] (d : ℕ)
    (S : Finset (Fin (n + 1))) : R :=
  open Classical in if Reachable d (S.image Fin.val) then 1 else 0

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

private theorem supportEval_X_mul {V R : Type*} [CommRing R] [DecidableEq V]
    (w : Finset V → R) (v : V) (P : MvPolynomial V R) :
    NS.supportEval w (X v * P) = NS.supportEval (fun S => w (insert v S)) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [X, monomial_mul_monomial, one_mul, NS.supportEval_monomial, NS.supportEval_monomial,
      Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero, Finset.singleton_union]
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]

private theorem indEval_step_mul {n d : ℕ} {a b : Fin (n + 1)} (hab : b.val = a.val + 1)
    {P : MvPolynomial (Fin (n + 1)) R} (hdeg : P.totalDegree + 2 ≤ d) :
    NS.supportEval (indWeight R d) (X a * (1 - X b) * P) = 0 := by
  rw [mul_assoc, supportEval_X_mul,
    show (1 - X b : MvPolynomial (Fin (n + 1)) R) = sumEqOnePoly {b} id by simp [sumEqOnePoly]]
  exact NS.supportEval_sumEqOnePoly_mul_eq_zero (s := {b}) (v := id) (D := d - 1) (fun S hS => by
    classical
    simp only [Finset.sum_singleton, id, indWeight, Finset.image_insert]
    have := Finset.card_image_le (s := S) (f := Fin.val)
    have hA : (insert a.val (S.image Fin.val)).card ≤ d - 1 :=
      (Finset.card_insert_le _ _).trans (by omega)
    rw [Finset.insert_comm a.val b.val]
    exact if_congr (reachable_iff_insert_of_revStep (d := d) (v := b.val)
      (A := insert a.val (S.image Fin.val)) (by omega)
      ((Finset.card_insert_le _ _).trans (by omega))
      fun u hu => Finset.mem_insert.2 (.inl (by rw [pathDigraph_adj] at hu; omega))) rfl rfl)
    (by omega)

private theorem ns_lt_two_pow_of_refutableInDegree_inductionCNF [Nontrivial R] {n d : ℕ}
    (h : NS.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) d) :
    n + 1 < 2 ^ d := by
  by_contra hge
  push Not at hge
  obtain ⟨P, hP, hdeg⟩ := h
  have hzero : NS.supportEval (indWeight R d) (1 : MvPolynomial (Fin (n + 1)) R) = 0 := by
    rw [← hP, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hPi : P i = 0
    · rw [hPi, mul_zero, map_zero]
    · have hdi := (NS.degree_le_iff.1 hdeg) i hPi
      rcases mem_inductionPolys_cases (List.get_mem _ i) with
        heq | heq | ⟨a, b, hab, heq⟩ | ⟨v, heq⟩
      · rw [heq] at hdi ⊢
        rw [totalDegree_one_sub_X] at hdi
        rw [show (1 - X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) = sumEqOnePoly {0} id by
          simp [sumEqOnePoly]]
        exact NS.supportEval_sumEqOnePoly_mul_eq_zero (s := {0}) (v := id) (D := d) (fun S hS => by
          classical
          simp only [Finset.sum_singleton, id, indWeight, Finset.image_insert]
          have hSc : (S.image Fin.val).card ≤ d - 1 := by
            have := Finset.card_image_le (s := S) (f := Fin.val)
            omega
          exact if_congr (reachable_iff_insert_of_revStep (d := d) (v := (0 : Fin (n + 1)).val)
            (by omega) ((Finset.card_insert_le _ _).trans (by omega))
            fun _ hu => absurd hu pathDigraph_source) rfl rfl) (by omega)
      · rw [heq, show X (Fin.last n) * P i =
            X (Fin.last n) * X (Fin.last n) * P i - boolAxiom (Fin.last n) * P i by
          rw [boolAxiom]; ring, map_sub, NS.supportEval_boolAxiom_mul, sub_zero]
        exact NS.supportEval_X_mul_X_mul_eq_zero (fun S hS _ => by
          rw [indWeight, ite_eq_right]
          rintro ⟨ms, hreach⟩
          have := add_two_le_of_reversiblePebbleGame_pathDigraph_mTr hreach
            (Finset.mem_image.2 ⟨Fin.last n, hS, Fin.val_last n⟩)
          omega) (P i)
      · rw [heq] at hdi ⊢
        rw [totalDegree_step_eq_two (R := R) a b] at hdi
        exact indEval_step_mul hab (by omega)
      · rw [heq]
        exact NS.supportEval_boolAxiom_mul _ v (P i)
  rw [NS.supportEval_one, indWeight, Finset.image_empty, ite_eq_left ⟨[], .refl⟩] at hzero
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
