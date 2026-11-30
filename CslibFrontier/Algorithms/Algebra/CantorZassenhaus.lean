/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.DivMod
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic

/-!
# Characteristic-Independent Cantor–Zassenhaus Finite-Field Root Finding

This module implements randomized finite-field root finding via the degree-one specialization of
Cantor–Zassenhaus splitting over an arbitrary finite field `F` (of either odd or even
characteristic). Polynomials are represented as little-endian coefficient lists
(`Polynomial.CoeffList`), and randomness is modeled as a `Cslib.ProbComp` computation drawing
uniform field elements via `Cslib.ProbComp.uniform F`.

Given a coefficient list `p : List F` representing a nonzero univariate polynomial of degree at
most `d` over a finite field `F` of cardinality `q = Fintype.card F`:

1. **Linear squarefree part (`linearPartCL`)**: computes `g₀ = gcd(p, X^q - X mod p)` using
   binary modular exponentiation (`powModCL`), isolating the squarefree product of distinct linear
   factors `X - r` (`r ∈ F`) and discarding irreducible factors of degree greater than `1` as well
   as root multiplicities (`[vonZurGathenGerhard2013]`, §14.5).
2. **Degree-one characteristic-independent splitting (`czSplitPoly`, `czRefineList`)**:
   specializes equal-degree splitting to degree `1`:
   - In odd characteristic (`q % 2 = 1`), splits factors using `(X - a)^((q - 1)/2) - 1 mod g`
     for a uniform `a ∈ F` (`[Rabin1980b]`; `[CantorZassenhaus1981]`;
     `[vonZurGathenGerhard2013]`, §§14.3 and 14.5).
   - In characteristic `2` (`q = 2^m` with `m = Nat.log 2 q`), splits factors using the Frobenius
     trace polynomial `∑_{k < m} (a * X)^(2^k) mod g` (`tracePolyModCL`) for a uniform `a ∈ F`
     (`[vonZurGathenGerhard2013]`, Exercise 14.16).
   In both regimes, each independent uniform sample `a ∈ F` separates any fixed pair of distinct
   roots `r₁ ≠ r₂` with probability at least `1 / 3` (at least `1 / 2` in characteristic `2` and
   `(q - 1) / (2 * q) ≥ 1 / 3` for all odd prime powers `q ≥ 3`).
3. **Fixed-round sampling schedule & root extraction (`czLoopFacs`, `extractLinearRoots`,
   `findRootsCZ`)**: instead of a Las Vegas loop that retries until all factors are linear,
   `findRootsCZ rounds p` executes a fixed budget of `rounds` synchronous refinement rounds—making
   `0` queries and returning `[]` immediately when `g₀.length ≤ 1`, and otherwise drawing one
   uniform element `a ← ProbComp.uniform F` per round and applying it to every current factor of
   length greater than `2`. Afterward, `extractLinearRoots` reads `-c₀ / c₁` from each length-2
   factor and drops any unsplit factors of degree at least `2`.

## Scope and guarantees

This module delivers **finite-field root finding** (degree-one factors only); it does not return
general equal-degree factors of degree greater than `1`.

- `isQueryBounded_findRootsCZ`: `findRootsCZ` issues at most `rounds` uniform queries (counting
  uniform samples from `ProbComp.uniform F`, not algebraic operations or running time).
- `findRootsCZ_sound`: every element in any supported output is a root of `ofCoeffList p` in `F`.
- `findRootsCZ_complete`: for any nonzero `ofCoeffList p` of degree at most `d`, the probability
  that at least one `F`-root is missing from the output is at most `d^2 * (2 / 3)^rounds`.

## Main definitions

- `Cslib.Algorithms.Algebra.CantorZassenhaus.powModCL`: binary modular exponentiation on
  coefficient lists.
- `Cslib.Algorithms.Algebra.CantorZassenhaus.tracePolyModCL`: Frobenius trace polynomial modulo a
  coefficient list for characteristic-2 splitting.
- `Cslib.Algorithms.Algebra.CantorZassenhaus.linearPartCL`: squarefree linear part
  `gcd(p, X^q - X mod p)`.
- `Cslib.Algorithms.Algebra.CantorZassenhaus.czSplitPoly`, `czRefineList`, `czLoopFacs`,
  `extractLinearRoots`, `findRootsCZ`: degree-one Cantor–Zassenhaus splitting, fixed-round
  refinement loop, linear root extraction, and finite-field root finder.

## Main results

- `Cslib.Algorithms.Algebra.CantorZassenhaus.ofCoeffList_powModCL`: correctness of binary
  modular exponentiation on coefficient lists.
- `Cslib.Algorithms.Algebra.CantorZassenhaus.isQueryBounded_findRootsCZ`: `findRootsCZ` makes at
  most `rounds` uniform queries.
- `Cslib.Algorithms.Algebra.CantorZassenhaus.findRootsCZ_sound`: every returned element is a root
  of `ofCoeffList p` in `F`.
- `Cslib.Algorithms.Algebra.CantorZassenhaus.findRootsCZ_complete`: failure probability of missing
  any `F`-root is at most `d^2 * (2 / 3)^rounds` for nonzero inputs of degree at most `d`.

## References

- [D. G. Cantor and H. Zassenhaus, *A New Algorithm for Factoring Polynomials over Finite
  Fields*][CantorZassenhaus1981]
- [M. O. Rabin, *Probabilistic Algorithms in Finite Fields*][Rabin1980b]
- [J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013],
  Chapter 14 (§§14.3, 14.5 and Exercise 14.16)
-/

public section

namespace Cslib.Algorithms.Algebra.CantorZassenhaus

open Polynomial Polynomial.CoeffList Cslib Cslib.OracleComp Cslib.Probability.PMF
open scoped ENNReal

section PolyModHelper

universe u

variable {F : Type u} [Field F]

private theorem poly_mod_mod (a m : Polynomial F) : (a % m) % m = a % m :=
  Polynomial.mod_eq_of_dvd_sub ⟨-(a / m), by
    have ha := EuclideanDomain.div_add_mod a m; linear_combination ha⟩

end PolyModHelper

section Deterministic

universe u

variable {F : Type u} [Field F] [DecidableEq F]

/-- Binary modular exponentiation `base ^ e mod m` on polynomial coefficient lists. -/
@[expose]
def powModCL (base : List F) (e : ℕ) (m : List F) : List F :=
  if e = 0 then CoeffList.mod [1] m
  else
    let half := powModCL base (e / 2) m
    let sq := CoeffList.mod (CoeffList.mul half half) m
    if e % 2 = 0 then sq else CoeffList.mod (CoeffList.mul sq base) m
termination_by e

/-- `powModCL base e m` represents `(ofCoeffList base) ^ e % ofCoeffList m`. -/
theorem ofCoeffList_powModCL (base : List F) (e : ℕ) (m : List F) :
    ofCoeffList (powModCL base e m) = (ofCoeffList base) ^ e % ofCoeffList m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [powModCL]
    split_ifs with he0 hev
    · subst he0; simp [ofCoeffList_mod, ofCoeffList_cons, ofCoeffList_nil]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by norm_num)
      have hhalf := ih (e / 2) hlt
      simp only [ofCoeffList_mod, ofCoeffList_mul, hhalf]
      have heq : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [heq, pow_add]
      exact (Polynomial.mul_mod _ _ _).symm
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by norm_num)
      have hhalf := ih (e / 2) hlt
      simp only [ofCoeffList_mod, ofCoeffList_mul, hhalf]
      have heq : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [heq, pow_add, pow_one, pow_add]
      rw [← Polynomial.mul_mod ((ofCoeffList base) ^ (e / 2))
        ((ofCoeffList base) ^ (e / 2)) (ofCoeffList m)]
      have h1 := Polynomial.mul_mod
        ((ofCoeffList base) ^ (e / 2) * (ofCoeffList base) ^ (e / 2))
        (ofCoeffList base) (ofCoeffList m)
      have h2 := Polynomial.mul_mod
        ((ofCoeffList base) ^ (e / 2) * (ofCoeffList base) ^ (e / 2) % ofCoeffList m)
        (ofCoeffList base) (ofCoeffList m)
      rw [h1, h2, poly_mod_mod]

/-- Trace polynomial `∑_{k=0}^{m-1} (a * X)^(2^k) mod g` for characteristic-2 degree-one splitting
(`[vonZurGathenGerhard2013]`, Exercise 14.16). -/
@[expose]
def tracePolyModCL (m : ℕ) (a : F) (g : List F) : List F :=
  let step : List F × List F → List F × List F := fun st =>
    (CoeffList.add st.1 st.2, CoeffList.mod (CoeffList.mul st.2 st.2) g)
  (step^[m] ([], CoeffList.mod [0, a] g)).1

private theorem ofCoeffList_tracePolyModCL (m : ℕ) (a : F) (g : List F) :
    ofCoeffList (tracePolyModCL m a g) % ofCoeffList g =
      (∑ k ∈ Finset.range m, (Polynomial.C a * Polynomial.X) ^ (2 ^ k)) % ofCoeffList g := by
  let step : List F × List F → List F × List F := fun st =>
    (CoeffList.add st.1 st.2, CoeffList.mod (CoeffList.mul st.2 st.2) g)
  have hgo : ∀ (k : ℕ) (acc cur : List F) (j : ℕ),
      ofCoeffList cur % ofCoeffList g = (Polynomial.C a * Polynomial.X) ^ (2 ^ j) % ofCoeffList g →
      ofCoeffList (step^[k] (acc, cur)).1 % ofCoeffList g =
        (ofCoeffList acc + ∑ r ∈ Finset.range k,
          (Polynomial.C a * Polynomial.X) ^ (2 ^ (j + r))) % ofCoeffList g := by
    intro k
    induction k with
    | zero => intro acc cur j _; simp
    | succ k ih =>
      intro acc cur j hcur
      rw [Function.iterate_succ_apply]
      dsimp only [step]
      have hsq : ofCoeffList (CoeffList.mod (CoeffList.mul cur cur) g) % ofCoeffList g =
          (Polynomial.C a * Polynomial.X) ^ (2 ^ (j + 1)) % ofCoeffList g := by
        simp only [ofCoeffList_mod, ofCoeffList_mul, poly_mod_mod]
        rw [pow_succ, pow_mul, sq]
        calc
          (ofCoeffList cur * ofCoeffList cur) % ofCoeffList g
              = ((ofCoeffList cur % ofCoeffList g) * (ofCoeffList cur % ofCoeffList g)) %
                  ofCoeffList g := Polynomial.mul_mod _ _ _
          _ = (((Polynomial.C a * Polynomial.X) ^ (2 ^ j) % ofCoeffList g) *
                ((Polynomial.C a * Polynomial.X) ^ (2 ^ j) % ofCoeffList g)) % ofCoeffList g := by
                rw [hcur]
          _ = ((Polynomial.C a * Polynomial.X) ^ (2 ^ j) *
                (Polynomial.C a * Polynomial.X) ^ (2 ^ j)) % ofCoeffList g :=
                (Polynomial.mul_mod _ _ _).symm
      rw [ih (CoeffList.add acc cur) _ (j + 1) hsq, ofCoeffList_add]
      have hsum : ∑ r ∈ Finset.range (k + 1),
            (Polynomial.C a * Polynomial.X) ^ (2 ^ (j + r)) =
          (Polynomial.C a * Polynomial.X) ^ (2 ^ j) +
            ∑ r ∈ Finset.range k, (Polynomial.C a * Polynomial.X) ^ (2 ^ (j + 1 + r)) := by
        rw [Finset.sum_range_succ']
        simp only [add_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => by rw [show j + (r + 1) = j + 1 + r by omega]
      rw [hsum, ← add_assoc]
      simp only [Polynomial.add_mod, hcur]
  have h0 := hgo m [] (CoeffList.mod [0, a] g) 0 (by
    rw [ofCoeffList_mod, poly_mod_mod, ofCoeffList_cons, ofCoeffList_cons, ofCoeffList_nil]
    simp only [map_zero, zero_add, mul_zero, add_zero, pow_zero, pow_one]
    rw [mul_comm])
  simp only [ofCoeffList_nil, zero_add] at h0
  exact h0

/-- Squarefree linear-factor part `gcd(p, X^q - X mod p)` of a univariate coefficient list `p`
(`[vonZurGathenGerhard2013]`, §14.5). -/
@[expose]
def linearPartCL (q : ℕ) (p : List F) : List F :=
  CoeffList.gcd p (CoeffList.sub (powModCL [0, 1] q p) [0, 1])

/-- One degree-one Cantor–Zassenhaus splitting polynomial given field cardinality `q` and sample
`a : F`: `(X - a)^((q - 1)/2) - 1 mod g` when `q` is odd (`[Rabin1980b]`,
`[CantorZassenhaus1981]`, `[vonZurGathenGerhard2013]` §§14.3, 14.5), and the Frobenius trace
polynomial `tracePolyModCL (Nat.log 2 q) a g` when `q` is even (`[vonZurGathenGerhard2013]`,
Exercise 14.16). -/
@[expose]
def czSplitPoly (q : ℕ) (a : F) (g : List F) : List F :=
  if q % 2 = 1 then
    CoeffList.sub (powModCL [-a, 1] ((q - 1) / 2) g) [1]
  else
    tracePolyModCL (Nat.log 2 q) a g

/-- Refine a list of squarefree linear-splitting factors using one sample `a : F`.

Each factor `g` of length at most `2` is kept as is. For a factor `g` of length greater than `2`,
computes `h = gcd(g, czSplitPoly q a g)` and splits `g` into `[h, g / h]` when `1 < h.length`
and `h.length < g.length`, or retains `[g]` otherwise. -/
@[expose]
def czRefineList (q : ℕ) (a : F) (factors : List (List F)) : List (List F) :=
  factors.flatMap fun g =>
    if g.length ≤ 2 then [g]
    else
      let h := CoeffList.gcd g (czSplitPoly q a g)
      if h.length ≤ 1 ∨ h.length ≥ g.length then [g]
      else [h, CoeffList.div g h]

/-- Extract the unique root `-c₀ / c₁` from every linear (length-2) factor in a list, dropping
factors of any other length. -/
@[expose]
def extractLinearRoots (factors : List (List F)) : List F :=
  factors.filterMap fun g =>
    match g with
    | [c₀, c₁] => if c₁ ≠ 0 then some (-(c₀ / c₁)) else none
    | _ => none

private theorem dvd_of_mem_czRefineList_singleton (q : ℕ) (a : F) {g g' : List F}
    (hg' : g' ∈ czRefineList q a [g]) :
    ofCoeffList g' ∣ ofCoeffList g := by
  simp only [czRefineList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hg'
  split_ifs at hg'
  · simp only [List.mem_singleton] at hg'; exact hg' ▸ dvd_rfl
  · simp only [List.mem_singleton] at hg'; exact hg' ▸ dvd_rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg'
    rcases hg' with rfl | rfl
    · exact ofCoeffList_gcd_dvd_left g _
    · have hmod0 : CoeffList.mod g (CoeffList.gcd g (czSplitPoly q a g)) = [] :=
        (mod_eq_nil_iff_dvd _ _).mpr (ofCoeffList_gcd_dvd_left g _)
      have hmul := ofCoeffList_div_mul_add_mod g (CoeffList.gcd g (czSplitPoly q a g))
      rw [hmod0, ofCoeffList_nil, add_zero] at hmul
      exact ⟨_, hmul.symm⟩

end Deterministic

section RootFinding

variable {F : Type} [Field F] [DecidableEq F]

/-- Run `r` synchronous rounds of Cantor–Zassenhaus factor refinement, drawing one uniform sample
from `ProbComp.uniform F` per round and applying `czRefineList` to the current factor list. -/
@[expose]
noncomputable def czLoopFacs [Fintype F] : ℕ → List (List F) → ProbComp (List (List F))
  | 0, facs => pure facs
  | r + 1, facs => do
    let a ← ProbComp.uniform F
    czLoopFacs r (czRefineList (Fintype.card F) a facs)

/-- Fixed-round Cantor–Zassenhaus finite-field root finder over a finite field `F`.

Extracts the squarefree linear part `g₀ = linearPartCL (Fintype.card F) p = gcd(p, X^q - X mod p)`
(discarding irreducible factors of degree greater than `1`), runs `rounds` synchronous refinement
rounds with one uniform draw from `ProbComp.uniform F` per round (or zero draws if `g₀.length ≤ 1`),
and returns the roots extracted from all resulting linear factors. -/
@[expose]
noncomputable def findRootsCZ [Fintype F] (rounds : ℕ) (p : List F) : ProbComp (List F) :=
  let g0 := linearPartCL (Fintype.card F) p
  if g0.length ≤ 1 then pure []
  else do
    let facs ← czLoopFacs rounds [g0]
    pure (extractLinearRoots facs)

/-- `findRootsCZ` issues at most `rounds` uniform queries (one `ProbComp.uniform F` draw per
refinement round, or zero when `linearPartCL (Fintype.card F) p` has length at most `1`). This
counts uniform samples only and makes no claim about algebraic operation count or running time. -/
theorem isQueryBounded_findRootsCZ [Fintype F] (rounds : ℕ) (p : List F) :
    (findRootsCZ (F := F) rounds p).IsQueryBounded rounds := by
  dsimp only [findRootsCZ]
  split_ifs
  · exact IsCostBounded.pure [] rounds
  · have hunif : (ProbComp.uniform F).IsQueryBounded 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbComp.isQueryBounded_unifFin _)
    have hloop : ∀ (r : ℕ) (facs : List (List F)),
        (czLoopFacs (F := F) r facs).IsQueryBounded r := by
      intro r
      induction r with
      | zero => intro facs; exact IsCostBounded.pure _ 0
      | succ r ih =>
        intro facs
        exact (hunif.bind fun a => ih (czRefineList (Fintype.card F) a facs)).mono (by omega)
    exact ((hloop rounds _).bind fun facs =>
      IsCostBounded.pure (extractLinearRoots facs) 0).mono (by omega)

private theorem linearPartCL_spec [Fintype F] (p : List F) :
    ofCoeffList (linearPartCL (Fintype.card F) p) ∣ ofCoeffList p ∧
    ofCoeffList (linearPartCL (Fintype.card F) p) ∣
      (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F) ∧
    ∀ r : F, (ofCoeffList p).eval r = 0 ↔
      (Polynomial.X - Polynomial.C r) ∣ ofCoeffList (linearPartCL (Fintype.card F) p) := by
  set q := Fintype.card F
  have h1 : ofCoeffList (linearPartCL q p) ∣ ofCoeffList p := ofCoeffList_gcd_dvd_left p _
  have hsub_eq : ofCoeffList (CoeffList.sub (powModCL [0, 1] q p) [0, 1]) =
      (Polynomial.X ^ q % ofCoeffList p) - Polynomial.X := by
    simp [ofCoeffList_sub, ofCoeffList_powModCL, ofCoeffList_cons, ofCoeffList_nil]
  have h2 : ofCoeffList (linearPartCL q p) ∣ (Polynomial.X ^ q - Polynomial.X : Polynomial F) := by
    have hgd := ofCoeffList_gcd_dvd_right p (CoeffList.sub (powModCL [0, 1] q p) [0, 1])
    rw [hsub_eq] at hgd
    have hmod_eq : (Polynomial.X ^ q - Polynomial.X : Polynomial F) =
        ((Polynomial.X ^ q % ofCoeffList p) - Polynomial.X) +
          ofCoeffList p * (Polynomial.X ^ q / ofCoeffList p) := by
      have hdiv := EuclideanDomain.div_add_mod (Polynomial.X ^ q) (ofCoeffList p)
      linear_combination hdiv.symm
    rw [hmod_eq]
    exact dvd_add hgd (dvd_mul_of_dvd_left h1 _)
  refine ⟨h1, h2, fun r => ?_⟩
  constructor
  · intro hr
    have hdvd_p : Polynomial.X - Polynomial.C r ∣ ofCoeffList p :=
      Polynomial.dvd_iff_isRoot.mpr hr
    have hdvd_xq : Polynomial.X - Polynomial.C r ∣
        ofCoeffList (CoeffList.sub (powModCL [0, 1] q p) [0, 1]) := by
      rw [hsub_eq]
      have hxq_root : (Polynomial.X ^ q - Polynomial.X : Polynomial F).eval r = 0 := by
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, q,
          FiniteField.pow_card, sub_self]
      have hxq_dvd :
          Polynomial.X - Polynomial.C r ∣ (Polynomial.X ^ q - Polynomial.X : Polynomial F) :=
        Polynomial.dvd_iff_isRoot.mpr hxq_root
      have hmod_eq : (Polynomial.X ^ q % ofCoeffList p) - Polynomial.X =
          (Polynomial.X ^ q - Polynomial.X) -
            ofCoeffList p * (Polynomial.X ^ q / ofCoeffList p) := by
        have hdiv := EuclideanDomain.div_add_mod (Polynomial.X ^ q) (ofCoeffList p)
        linear_combination hdiv
      rw [hmod_eq]
      exact dvd_sub hxq_dvd (dvd_mul_of_dvd_left hdvd_p _)
    exact dvd_ofCoeffList_gcd hdvd_p hdvd_xq
  · intro hdvd
    exact Polynomial.dvd_iff_isRoot.mp (dvd_trans hdvd h1)

private def FactorsInv [Fintype F] (p : List F) (facs : List (List F)) : Prop :=
  (∀ g ∈ facs,
    IsTrimmed g ∧ g ≠ [] ∧ ofCoeffList g ∣ ofCoeffList (linearPartCL (Fintype.card F) p)) ∧
  (facs.map ofCoeffList).prod = ofCoeffList (linearPartCL (Fintype.card F) p)

private theorem factorsInv_singleton_linearPartCL [Fintype F] {p : List F}
    (hlen : ¬ (linearPartCL (Fintype.card F) p).length ≤ 1) :
    FactorsInv p [linearPartCL (Fintype.card F) p] := by
  have hg0_ne : linearPartCL (Fintype.card F) p ≠ [] := by intro h0; simp [h0] at hlen
  refine ⟨fun g hg => ?_, by simp⟩
  simp only [List.mem_singleton] at hg
  subst hg
  exact ⟨isTrimmed_gcd _ _, hg0_ne, dvd_rfl⟩

private theorem czRefineList_preserves_inv [Fintype F] {p : List F} {facs : List (List F)}
    (hinv : FactorsInv p facs) (a : F) :
    FactorsInv p (czRefineList (Fintype.card F) a facs) := by
  set q := Fintype.card F
  obtain ⟨hdiv_all, hprod⟩ := hinv
  have hone : ∀ g ∈ facs,
      let step := if g.length ≤ 2 then [g] else
        let h := CoeffList.gcd g (czSplitPoly q a g)
        if h.length ≤ 1 ∨ h.length ≥ g.length then [g] else [h, CoeffList.div g h]
      (∀ g' ∈ step, IsTrimmed g' ∧ g' ≠ [] ∧ ofCoeffList g' ∣ ofCoeffList (linearPartCL q p)) ∧
      (step.map ofCoeffList).prod = ofCoeffList g := by
    intro g hg_mem
    obtain ⟨hg_trim, hg_ne, hg_dvd⟩ := hdiv_all g hg_mem
    dsimp only
    split_ifs with hlen hsplit
    · exact ⟨fun g' hg' => by
        simp only [List.mem_singleton] at hg'; subst hg'; exact ⟨hg_trim, hg_ne, hg_dvd⟩,
        by simp⟩
    · exact ⟨fun g' hg' => by
        simp only [List.mem_singleton] at hg'; subst hg'; exact ⟨hg_trim, hg_ne, hg_dvd⟩,
        by simp⟩
    · let h := CoeffList.gcd g (czSplitPoly q a g)
      have hh_trim : IsTrimmed h := isTrimmed_gcd _ _
      have hh_ne : h ≠ [] := by intro h0; simp [h, h0] at hsplit
      have hh_dvd_g : ofCoeffList h ∣ ofCoeffList g := ofCoeffList_gcd_dvd_left g _
      have hq_trim : IsTrimmed (CoeffList.div g h) := isTrimmed_div g h
      have hmod0 : CoeffList.mod g h = [] := (mod_eq_nil_iff_dvd g h).mpr hh_dvd_g
      have hmul_eq : ofCoeffList (CoeffList.div g h) * ofCoeffList h = ofCoeffList g := by
        have := ofCoeffList_div_mul_add_mod g h
        rw [hmod0, ofCoeffList_nil, add_zero] at this; exact this
      have hq_ne : CoeffList.div g h ≠ [] := by
        intro h0
        have hg0 : ofCoeffList g = 0 := by rw [← hmul_eq, h0, ofCoeffList_nil, zero_mul]
        exact hg_trim.ofCoeffList_ne_zero hg_ne hg0
      refine ⟨fun g' hg' => ?_, ?_⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg'
        rcases hg' with rfl | rfl
        · exact ⟨hh_trim, hh_ne, dvd_trans hh_dvd_g hg_dvd⟩
        · exact ⟨hq_trim, hq_ne, dvd_trans ⟨ofCoeffList h, hmul_eq.symm⟩ hg_dvd⟩
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [mul_comm, hmul_eq]
  constructor
  · intro g' hg'
    rw [czRefineList, List.mem_flatMap] at hg'
    obtain ⟨g, hg_mem, hg'_in⟩ := hg'
    exact (hone g hg_mem).1 g' hg'_in
  · rw [← hprod, czRefineList]
    clear hprod
    induction facs with
    | nil => simp
    | cons g rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
        List.prod_cons]
      rw [(hone g List.mem_cons_self).2]
      congr 1
      exact ih (fun x hx => hdiv_all x (List.mem_cons_of_mem _ hx))
        (fun x hx => hone x (List.mem_cons_of_mem _ hx))

private theorem czLoopFacs_preserves_inv [Fintype F] {p : List F} :
    ∀ (r : ℕ) (fs : List (List F)), FactorsInv p fs →
      ∀ out ∈ (ProbComp.eval (czLoopFacs r fs)).support, FactorsInv p out := by
  intro r
  induction r with
  | zero =>
    intro fs hinv out hout
    simp only [czLoopFacs, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    exact hout ▸ hinv
  | succ r ih =>
    intro fs hinv out hout
    change out ∈ (ProbComp.eval (ProbComp.uniform F >>= fun a =>
      czLoopFacs r (czRefineList (Fintype.card F) a fs))).support at hout
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
    obtain ⟨a, _, ha_out⟩ := hout
    exact ih _ (czRefineList_preserves_inv hinv a) out ha_out

/-- Soundness of `findRootsCZ`: every element in any supported output is a root of
`ofCoeffList p` in `F`. -/
theorem findRootsCZ_sound [Fintype F] (rounds : ℕ) (p : List F) {roots : List F}
    (hmem : roots ∈ (ProbComp.eval (findRootsCZ rounds p)).support) :
    ∀ r ∈ roots, (ofCoeffList p).eval r = 0 := by
  dsimp only [findRootsCZ] at hmem
  split_ifs at hmem with hlen
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    subst hmem; intro _ h; exact nomatch h
  · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨facs, hfacs_supp, hout⟩ := hmem
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    have hfacs_inv :=
      czLoopFacs_preserves_inv rounds [linearPartCL (Fintype.card F) p]
        (factorsInv_singleton_linearPartCL hlen) facs hfacs_supp
    intro x hx
    rw [extractLinearRoots, List.mem_filterMap] at hx
    obtain ⟨g, hg_mem, hmatch⟩ := hx
    obtain ⟨_, _, hg_dvd⟩ := hfacs_inv.1 g hg_mem
    rcases g with _ | ⟨c₀, _ | ⟨c₁, _ | _⟩⟩
    · cases hmatch
    · cases hmatch
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hmatch
      obtain ⟨hc₁, rfl⟩ := hmatch
      obtain ⟨u, hu⟩ := dvd_trans hg_dvd (linearPartCL_spec p).1
      rw [hu, Polynomial.eval_mul]
      have hlin : (ofCoeffList [c₀, c₁]).eval (-(c₀ / c₁)) = 0 := by
        simp only [ofCoeffList_cons, ofCoeffList_nil, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, mul_zero, add_zero]
        field_simp [hc₁]; ring
      rw [hlin, zero_mul]
    · cases hmatch

private theorem card_cz_not_split_le [Fintype F] {r₁ r₂ : F} (hr : r₁ ≠ r₂)
    (g : List F) (hr₁ : Polynomial.X - Polynomial.C r₁ ∣ ofCoeffList g)
    (hr₂ : Polynomial.X - Polynomial.C r₂ ∣ ofCoeffList g) :
    3 * (Finset.univ.filter fun a : F =>
      ((ofCoeffList (czSplitPoly (Fintype.card F) a g)).eval r₁ = 0) ↔
      ((ofCoeffList (czSplitPoly (Fintype.card F) a g)).eval r₂ = 0)).card ≤
      2 * Fintype.card F := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let same : F → Prop := fun a =>
    ((ofCoeffList (czSplitPoly q a g)).eval r₁ = 0) ↔
      ((ofCoeffList (czSplitPoly q a g)).eval r₂ = 0)
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F)) (p := same)
  rw [Finset.card_univ] at hcomp
  suffices hsep : q ≤ 3 * (Finset.univ.filter fun a : F => ¬ same a).card by
    change 3 * (Finset.univ.filter same).card ≤ 2 * q
    omega
  have hev_mod : ∀ (P : Polynomial F) (r : F), Polynomial.X - Polynomial.C r ∣ ofCoeffList g →
      (P % ofCoeffList g).eval r = P.eval r := by
    intro P r hrd
    have hdiv := EuclideanDomain.div_add_mod P (ofCoeffList g)
    have hr0 : (ofCoeffList g).eval r = 0 := Polynomial.dvd_iff_isRoot.mp hrd
    have h1 := congr_arg (Polynomial.eval r) hdiv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hr0, zero_mul, zero_add] at h1
    exact h1
  by_cases hodd : q % 2 = 1
  · have hq3 : 3 ≤ q := by omega
    set e := (q - 1) / 2
    have h2e : 2 * e = q - 1 := by omega
    have he_pos : 1 ≤ e := by omega
    have hone_ne_neg : (1 : F) ≠ -1 := by
      intro h12
      have h20 : (2 : F) = 0 := by linear_combination h12
      have hchar2 : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h20
      obtain ⟨k, _, hcard⟩ := FiniteField.card F 2
      have hk1 : 1 ≤ (k : ℕ) := k.property
      have heven : 2 ∣ q := by
        rw [show q = Fintype.card F from rfl, hcard]; exact dvd_pow_self 2 (by omega)
      omega
    have hcount_neg : e ≤ (Finset.univ.filter fun u : F => u ^ e = -1).card := by
      have hpos_le : (Finset.univ.filter fun u : F => u ^ e = 1).card ≤ e := by
        have hpne : (Polynomial.X ^ e - 1 : Polynomial F) ≠ 0 := by
          intro h0; have hc := congr_arg (fun P : Polynomial F => P.coeff e) h0
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
            show e ≠ 0 by omega, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
          exact one_ne_zero hc
        have hsub : (Finset.univ.filter fun u : F => u ^ e = 1).val ⊆
            (Polynomial.X ^ e - 1 : Polynomial F).roots := by
          intro u hu; rw [Finset.mem_val, Finset.mem_filter] at hu
          rw [Polynomial.mem_roots hpne, Polynomial.IsRoot.def]; simp [hu.2]
        have hle := Multiset.card_le_card
          ((Multiset.le_iff_subset (Finset.univ.filter _).nodup).mpr hsub)
        have hroots := (Polynomial.card_roots' _).trans
          (Polynomial.natDegree_sub_le (Polynomial.X ^ e : Polynomial F) 1)
        simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_one, Finset.card_val]
          at hle hroots
        omega
      have hcover : (Finset.univ.erase (0 : F)) ⊆
          (Finset.univ.filter fun u : F => u ^ e = 1) ∪
          (Finset.univ.filter fun u : F => u ^ e = -1) := by
        intro u hu
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
        have hpow : (u ^ e) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, h2e]; exact FiniteField.pow_card_sub_one_eq_one u hu0
        have hfac : (u ^ e - 1) * (u ^ e + 1) = 0 := by linear_combination hpow
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp h1⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_neg_of_add_eq_zero_left h2⟩)
      have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard
      omega
    have hne1 : ∀ u : F, u ^ e = -1 → 1 - u ≠ 0 := fun u hu =>
      sub_ne_zero.mpr fun h => by subst h; simp only [one_pow] at hu; exact hone_ne_neg hu
    have hev_odd : ∀ (a r : F), Polynomial.X - Polynomial.C r ∣ ofCoeffList g →
        (ofCoeffList (czSplitPoly q a g)).eval r = (r - a) ^ e - 1 := by
      intro a r hrd
      simp only [czSplitPoly, hodd, ↓reduceIte, ofCoeffList_sub, ofCoeffList_powModCL,
        ofCoeffList_cons, ofCoeffList_nil, Polynomial.eval_sub]
      rw [hev_mod _ r hrd]
      simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        sub_eq_add_neg, add_comm, e]
    have hsplit_ge : e ≤ (Finset.univ.filter fun a : F => ¬ same a).card := by
      refine hcount_neg.trans ?_
      refine Finset.card_le_card_of_injOn (fun u => (r₁ - u * r₂) * (1 - u)⁻¹) ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, same] at hu ⊢
        have hu1 : 1 - u ≠ 0 := hne1 u hu
        let a := (r₁ - u * r₂) * (1 - u)⁻¹
        have hr2a : r₂ - a = (r₂ - r₁) * (1 - u)⁻¹ := by dsimp only [a]; field_simp [hu1]; ring
        have hr1a : r₁ - a = u * (r₂ - a) := by dsimp only [a]; field_simp [hu1]; ring
        have hr2a_ne : r₂ - a ≠ 0 := by
          rw [hr2a]; exact mul_ne_zero (sub_ne_zero.mpr hr.symm) (inv_ne_zero hu1)
        have hpow_r2 : (r₂ - a) ^ e = 1 ∨ (r₂ - a) ^ e = -1 := by
          have hsq : ((r₂ - a) ^ e) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, h2e]; exact FiniteField.pow_card_sub_one_eq_one _ hr2a_ne
          have hfac : ((r₂ - a) ^ e - 1) * ((r₂ - a) ^ e + 1) = 0 := by linear_combination hsq
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h2
        rw [hev_odd a r₁ hr₁, hev_odd a r₂ hr₂, hr1a, mul_pow, hu]
        rcases hpow_r2 with h1 | h2
        · rw [h1]; simp [sub_eq_zero, hone_ne_neg.symm]
        · have hneg1 : (-1 : F) * (-1) = 1 := by ring
          rw [h2, hneg1]; simp [sub_eq_zero, hone_ne_neg.symm]
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        have h1ne : 1 - u₁ ≠ 0 := hne1 u₁ hu₁
        have h2ne : 1 - u₂ ≠ 0 := hne1 u₂ hu₂
        have hcross : (r₁ - u₁ * r₂) * (1 - u₂) = (r₁ - u₂ * r₂) * (1 - u₁) := by
          have := congr_arg (fun z => z * (1 - u₁) * (1 - u₂)) heq
          field_simp [h1ne, h2ne] at this ⊢; linear_combination this
        have hfac : (u₁ - u₂) * (r₁ - r₂) = 0 := by linear_combination hcross
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hr))
    omega
  · obtain ⟨p, hcharp, k, hp_prime, hq_pk⟩ := FiniteField.card' F
    have hp2 : p = 2 := by
      have h2dvd : 2 ∣ p ^ (k : ℕ) := by rw [← hq_pk]; omega
      have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
      exact (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2p |>.symm
    subst hp2
    have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hneg_eq : ∀ x : F, -x = x := fun x => by
      have h : x + x = 0 := by
        have : (2 : F) * x = 0 := by rw [h20, zero_mul]
        linear_combination this
      exact (eq_neg_of_add_eq_zero_left h).symm
    set m := Nat.log 2 q
    have hm_eq : m = (k : ℕ) := by
      dsimp only [m, q]; rw [hq_pk, Nat.log_pow (by norm_num : 1 < 2)]
    have hq_2m : q = 2 ^ m := by rw [hm_eq]; exact hq_pk
    have hm_pos : 1 ≤ m := by rw [hm_eq]; exact k.property
    let tr : F → F := fun x => ∑ j ∈ Finset.range m, x ^ (2 ^ j)
    have hpow2_add : ∀ (j : ℕ) (x y : F), (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
      intro j; induction j with
      | zero => intro x y; simp
      | succ j ih =>
        intro x y
        rw [pow_succ, pow_mul, ih, sq, add_mul, mul_add, mul_add, ← sq, ← sq]
        have hmid : x ^ (2 ^ j) * y ^ (2 ^ j) + y ^ (2 ^ j) * x ^ (2 ^ j) = 0 := by
          rw [mul_comm (y ^ (2 ^ j))]
          have : (2 : F) * (x ^ (2 ^ j) * y ^ (2 ^ j)) = 0 := by rw [h20, zero_mul]
          linear_combination this
        linear_combination hmid
    have htr_add : ∀ x y : F, tr (x + y) = tr x + tr y := fun x y => by
      simp only [tr, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hpow2_add j x y
    have htr_sq : ∀ x : F, (tr x) ^ 2 + tr x = 0 := by
      intro x
      have hsq_sum : ∀ (t : ℕ) (f : ℕ → F), (∑ j ∈ Finset.range t, f j) ^ 2 =
          ∑ j ∈ Finset.range t, (f j) ^ 2 := by
        intro t f; induction t with
        | zero => simp
        | succ t iht =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ← iht]
          simpa using hpow2_add 1 (∑ j ∈ Finset.range t, f j) (f t)
      dsimp only [tr]; rw [hsq_sum]
      have hshift : ∑ j ∈ Finset.range m, (x ^ (2 ^ j)) ^ 2 =
          ∑ j ∈ Finset.range m, x ^ (2 ^ (j + 1)) :=
        Finset.sum_congr rfl fun j _ => by rw [← pow_mul, ← pow_succ]
      rw [hshift]
      have htel : ∑ j ∈ Finset.range m, x ^ (2 ^ (j + 1)) +
          ∑ j ∈ Finset.range m, x ^ (2 ^ j) = x ^ (2 ^ m) + x := by
        have hcancel : ∀ u : F, u + u = 0 := fun u => by
          have : (2 : F) * u = 0 := by rw [h20, zero_mul]
          linear_combination this
        have hmid := hcancel (∑ j ∈ Finset.range (m - 1), x ^ (2 ^ (j + 1)))
        obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have h1' : ∑ j ∈ Finset.range m, x ^ (2 ^ (j + 1)) =
            (∑ j ∈ Finset.range (m - 1), x ^ (2 ^ (j + 1))) + x ^ (2 ^ m) := by
          rw [hm', Nat.add_sub_cancel, Finset.sum_range_succ]
        have h2' : ∑ j ∈ Finset.range m, x ^ (2 ^ j) =
            (∑ j ∈ Finset.range (m - 1), x ^ (2 ^ (j + 1))) + x := by
          rw [hm', Nat.add_sub_cancel, Finset.sum_range_succ']
          simp
        rw [h1', h2']; linear_combination hmid
      rw [htel, ← hq_2m, FiniteField.pow_card]
      have : (2 : F) * x = 0 := by rw [h20, zero_mul]
      linear_combination this
    have htr_01 : ∀ x : F, tr x = 0 ∨ tr x = 1 := by
      intro x
      have h := htr_sq x
      have hfac : tr x * (tr x - 1) = 0 := by
        have h1 : tr x + 1 = tr x - 1 := by rw [sub_eq_add_neg, hneg_eq]
        linear_combination h - tr x * h1
      rcases mul_eq_zero.mp hfac with h0 | h1
      · left; exact h0
      · right; exact sub_eq_zero.mp h1
    have hex_tr1 : ∃ x₀ : F, tr x₀ = 1 := by
      let trP : Polynomial F := ∑ j ∈ Finset.range m, Polynomial.X ^ (2 ^ j)
      have htrP_ne : trP ≠ 0 := by
        intro h0
        have hc := congr_arg (fun P => P.coeff (2 ^ (m - 1))) h0
        rw [Polynomial.coeff_zero] at hc
        change (Polynomial.lcoeff F (2 ^ (m - 1))) trP = 0 at hc
        rw [map_sum] at hc
        rw [Finset.sum_eq_single (m - 1)] at hc
        · simp [Polynomial.lcoeff_apply] at hc
        · intro j hj hne
          rw [Finset.mem_range] at hj
          simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      have htrP_deg : trP.natDegree ≤ 2 ^ (m - 1) := by
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
        dsimp only [Function.comp_apply]
        rw [Finset.mem_range] at hj; rw [Polynomial.natDegree_X_pow]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlt_q : trP.natDegree < q := by
        have h1 : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      by_contra hall; push Not at hall
      have hroots : (Finset.univ : Finset F).val ⊆ trP.roots := by
        intro x _
        rw [Polynomial.mem_roots htrP_ne, Polynomial.IsRoot.def]
        have hev : trP.eval x = tr x := by
          dsimp only [trP, tr]; change (Polynomial.evalRingHom x) _ = _; rw [map_sum]; simp
        rw [hev]; exact (htr_01 x).resolve_right (hall x)
      have hle := Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hroots)
      have hcr := Polynomial.card_roots' trP
      rw [Finset.card_val, Finset.card_univ] at hle; omega
    obtain ⟨x₀, hx₀⟩ := hex_tr1
    have hev_tr : ∀ (a r : F), Polynomial.X - Polynomial.C r ∣ ofCoeffList g →
        (ofCoeffList (czSplitPoly q a g)).eval r = tr (a * r) := by
      intro a r hrd
      simp only [czSplitPoly, hodd, ↓reduceIte]
      have h1 := hev_mod (ofCoeffList (tracePolyModCL m a g)) r hrd
      rw [← h1, ofCoeffList_tracePolyModCL, hev_mod _ r hrd]
      change (Polynomial.evalRingHom r) _ = _; rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by simp
    have hcard_eq : (Finset.univ.filter same).card =
        (Finset.univ.filter fun a : F => ¬ same a).card := by
      let δ : F := x₀ * (r₁ - r₂)⁻¹
      have hδ_tr : tr (δ * (r₁ - r₂)) = 1 := by
        dsimp only [δ]; rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hr), mul_one, hx₀]
      have hδ2 : δ + δ = 0 := by
        have : (2 : F) * δ = 0 := by rw [h20, zero_mul]
        linear_combination this
      have hiff_tr : ∀ a : F, same a ↔ tr (a * (r₁ - r₂)) = 0 := by
        intro a
        dsimp only [same]
        rw [hev_tr a r₁ hr₁, hev_tr a r₂ hr₂]
        have hdiff : tr (a * (r₁ - r₂)) = tr (a * r₁) + tr (a * r₂) := by
          rw [mul_sub, sub_eq_add_neg, hneg_eq, htr_add]
        rw [hdiff]
        rcases htr_01 (a * r₁) with h1 | h1 <;> rcases htr_01 (a * r₂) with h2 | h2 <;>
          simp [h1, h2]
        have : (2 : F) = 0 := h20; linear_combination this
      refine Finset.card_bij (fun a _ => a + δ) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff_tr] at ha ⊢
        rw [add_mul, htr_add, ha, hδ_tr, zero_add]; exact one_ne_zero
      · intro a₁ _ a₂ _ h; exact add_right_cancel h
      · intro b hb
        refine ⟨b + δ, ?_, by rw [add_assoc, hδ2, add_zero]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff_tr] at hb ⊢
        have h1 : tr (b * (r₁ - r₂)) = 1 := (htr_01 _).resolve_left hb
        rw [add_mul, htr_add, h1, hδ_tr]
        have : (2 : F) = 0 := h20; linear_combination this
    omega

/-- Completeness of `findRootsCZ`: if `ofCoeffList p ≠ 0` has degree at most `d`, then the
probability that `findRootsCZ` misses at least one `F`-root is at most
`d^2 * (2 / 3)^rounds`. -/
theorem findRootsCZ_complete [Fintype F] {d : ℕ} (rounds : ℕ)
    (p : List F) (hp : ofCoeffList p ≠ 0) (hdeg : (ofCoeffList p).natDegree ≤ d) :
    (ProbComp.eval (findRootsCZ rounds p)).toOuterMeasure
      {roots | ∃ r : F, (ofCoeffList p).eval r = 0 ∧ r ∉ roots} ≤
      (d ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 3) ^ rounds := by
  classical
  set q := Fintype.card F
  let Rset : Finset F := Finset.univ.filter fun r : F => (ofCoeffList p).eval r = 0
  have hRcard : Rset.card ≤ d := by
    have hsub : Rset.val ⊆ (ofCoeffList p).roots := by
      intro r hr; rw [Finset.mem_val, Finset.mem_filter] at hr
      exact (Polynomial.mem_roots hp).mpr hr.2
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset Rset.nodup).mpr hsub)
    have hcr := Polynomial.card_roots' (ofCoeffList p)
    rw [Finset.card_val] at hle; omega
  have hxq_ne : (Polynomial.X ^ q - Polynomial.X : Polynomial F) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hxq_splits : (Polynomial.X ^ q - Polynomial.X : Polynomial F).Splits := by
    rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, Finset.card_val,
      Finset.card_univ]
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)]
    simp [q]
  have hxq_sqfree : ∀ r : F, ¬ (Polynomial.X - Polynomial.C r) ^ 2 ∣
      (Polynomial.X ^ q - Polynomial.X : Polynomial F) := by
    intro r hdvd
    have h2 : 2 ≤ Multiset.count r (Polynomial.X ^ q - Polynomial.X : Polynomial F).roots := by
      rw [Polynomial.count_roots]
      exact (Polynomial.le_rootMultiplicity_iff hxq_ne).mpr hdvd
    rw [FiniteField.roots_X_pow_card_sub_X,
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ r)] at h2
    omega
  dsimp only [findRootsCZ]
  split_ifs with hlen0
  · have hR_emp : ∀ r : F, (ofCoeffList p).eval r ≠ 0 := by
      intro r hr
      have hdvd := (linearPartCL_spec p).2.2 r |>.mp hr
      have hg0_ne : ofCoeffList (linearPartCL q p) ≠ 0 := by
        rw [linearPartCL, ofCoeffList_gcd]
        intro h0; exact hp (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
      have hdeg_le : (ofCoeffList (linearPartCL q p)).natDegree ≤ 0 := by
        change (linearPartCL q p).length ≤ 1 at hlen0
        have := natDegree_ofCoeffList_le (linearPartCL q p); omega
      have hle1 : (Polynomial.X - Polynomial.C r).natDegree ≤
          (ofCoeffList (linearPartCL q p)).natDegree := Polynomial.natDegree_le_of_dvd hdvd hg0_ne
      rw [Polynomial.natDegree_X_sub_C] at hle1; omega
    rw [ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
    have hnot : ([] : List F) ∉ {roots | ∃ r : F, (ofCoeffList p).eval r = 0 ∧ r ∉ roots} := by
      rintro ⟨r, hr, _⟩; exact hR_emp r hr
    simp [hnot]
  · let Together : F → F → List (List F) → Prop := fun r₁ r₂ facs =>
      ∃ g ∈ facs, (Polynomial.X - Polynomial.C r₁) ∣ ofCoeffList g ∧
        (Polynomial.X - Polynomial.C r₂) ∣ ofCoeffList g
    have huniq_fac : ∀ (facs : List (List F)), FactorsInv p facs →
        ∀ (r : F) (i j : Fin facs.length),
          (Polynomial.X - Polynomial.C r) ∣ ofCoeffList facs[i] →
          (Polynomial.X - Polynomial.C r) ∣ ofCoeffList facs[j] → i = j := by
      intro facs hinv r i j hi hj
      by_contra hne
      have hprod_dvd : ofCoeffList facs[i] * ofCoeffList facs[j] ∣ (facs.map ofCoeffList).prod := by
        have hmul_two : ∀ (l : List (Polynomial F)) (a b : Fin l.length), a ≠ b →
            l[a] * l[b] ∣ l.prod := by
          intro l
          induction l with
          | nil => intro a; exact a.elim0
          | cons x xs ih =>
            rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
            cases a with
            | zero =>
              cases b with
              | zero => exact absurd rfl hab
              | succ b =>
                simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
                  List.prod_cons]
                exact mul_dvd_mul_left x (List.dvd_prod (List.getElem_mem _))
            | succ a =>
              cases b with
              | zero =>
                simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
                  List.prod_cons]
                rw [mul_comm]; exact mul_dvd_mul_left x (List.dvd_prod (List.getElem_mem _))
              | succ b =>
                simp only [Fin.getElem_fin, List.getElem_cons_succ, List.prod_cons]
                have hab' : (⟨a, Nat.lt_of_succ_lt_succ ha⟩ : Fin xs.length) ≠
                    ⟨b, Nat.lt_of_succ_lt_succ hb⟩ := fun h =>
                  hab (Fin.ext (by simpa using congr_arg Fin.val h))
                exact dvd_mul_of_dvd_right (ih _ _ hab') x
        have h1 := hmul_two (facs.map ofCoeffList) ⟨i.val, by simp⟩ ⟨j.val, by simp⟩
          (fun h => hne (Fin.ext (congr_arg (Fin.val : Fin (facs.map ofCoeffList).length → ℕ) h)))
        simpa using h1
      have hsq : (Polynomial.X - Polynomial.C r) ^ 2 ∣
          (Polynomial.X ^ q - Polynomial.X : Polynomial F) := by
        rw [sq]
        exact dvd_trans (mul_dvd_mul hi hj)
          (dvd_trans hprod_dvd (hinv.2 ▸ (linearPartCL_spec p).2.1))
      exact hxq_sqfree r hsq
    have hcov : ∀ facs : List (List F), FactorsInv p facs →
        ∀ r ∈ Rset, ∃ g ∈ facs, (Polynomial.X - Polynomial.C r) ∣ ofCoeffList g := by
      intro facs hinv r hr
      have hdvd : Polynomial.X - Polynomial.C r ∣ (facs.map ofCoeffList).prod := by
        rw [hinv.2]; exact (linearPartCL_spec p).2.2 r |>.mp (Finset.mem_filter.mp hr).2
      have hprime_list : ∀ (l : List (Polynomial F)),
          Polynomial.X - Polynomial.C r ∣ l.prod → ∃ P ∈ l, Polynomial.X - Polynomial.C r ∣ P := by
        intro l
        induction l with
        | nil =>
          intro h1; exfalso
          exact (Polynomial.prime_X_sub_C r).not_isUnit (isUnit_of_dvd_one h1)
        | cons x xs ih =>
          rw [List.prod_cons]
          intro h1
          rcases (Polynomial.prime_X_sub_C r).dvd_or_dvd h1 with hx | hxs
          · exact ⟨x, List.mem_cons_self, hx⟩
          · obtain ⟨P, hP, hPd⟩ := ih hxs
            exact ⟨P, List.mem_cons_of_mem _ hP, hPd⟩
      obtain ⟨P, hP_mem, hP_dvd⟩ := hprime_list _ hdvd
      obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hP_mem
      exact ⟨g, hg_mem, hP_dvd⟩
    have hsep_ok : ∀ facs : List (List F), FactorsInv p facs →
        (∀ r₁ ∈ Rset, ∀ r₂ ∈ Rset, r₁ ≠ r₂ → ¬ Together r₁ r₂ facs) →
        ∀ r ∈ Rset, r ∈ extractLinearRoots facs := by
      intro facs hinv hnosep r hr
      obtain ⟨g, hg_mem, hr_dvd⟩ := hcov facs hinv r hr
      obtain ⟨hg_trim, hg_ne, hg_dvd⟩ := hinv.1 g hg_mem
      have hg_dvd_xq : ofCoeffList g ∣ (Polynomial.X ^ q - Polynomial.X : Polynomial F) :=
        dvd_trans hg_dvd (linearPartCL_spec p).2.1
      have hg_ne0 : ofCoeffList g ≠ 0 := hg_trim.ofCoeffList_ne_zero hg_ne
      have hdeg_g : (ofCoeffList g).natDegree = 1 := by
        have hg_splits : (ofCoeffList g).Splits := hxq_splits.of_dvd hxq_ne hg_dvd_xq
        have hle_univ : (ofCoeffList g).roots ≤ (Finset.univ : Finset F).val := by
          rw [← FiniteField.roots_X_pow_card_sub_X]
          exact Polynomial.roots.le_of_dvd hxq_ne hg_dvd_xq
        have hroots_eq : (ofCoeffList g).roots = {r} := by
          ext a
          by_cases har : a = r
          · subst har
            have hge1 : 1 ≤ Multiset.count a (ofCoeffList g).roots := by
              rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff hg_ne0, pow_one]
              exact hr_dvd
            have hle1 : Multiset.count a (ofCoeffList g).roots ≤ 1 := by
              simpa [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ a)] using
                Multiset.le_iff_count.mp hle_univ a
            rw [Multiset.count_singleton_self]
            omega
          · have hnot : a ∉ (ofCoeffList g).roots := by
              rw [Polynomial.mem_roots hg_ne0, ← Polynomial.dvd_iff_isRoot]
              intro hdvd_a
              have ha_root : (ofCoeffList p).eval a = 0 :=
                Polynomial.dvd_iff_isRoot.mp
                  (dvd_trans hdvd_a (dvd_trans hg_dvd (linearPartCL_spec p).1))
              exact hnosep r hr a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_root⟩)
                (Ne.symm har) ⟨g, hg_mem, hr_dvd, hdvd_a⟩
            simp [Multiset.count_eq_zero.mpr hnot, har]
        rw [hg_splits.natDegree_eq_card_roots, hroots_eq, Multiset.card_singleton]
      have hlen_g : g.length = 2 := by
        have := hg_trim.natDegree_ofCoeffList hg_ne
        have := List.length_pos_of_ne_nil hg_ne; omega
      rcases g with _ | ⟨c₀, _ | ⟨c₁, _ | _⟩⟩ <;> simp at hlen_g
      have hc₁ : c₁ ≠ 0 := by
        intro h0
        have hlast := hg_trim.coeff_last_ne_zero hg_ne
        simp [h0, ofCoeffList_cons, ofCoeffList_nil] at hlast
      rw [extractLinearRoots, List.mem_filterMap]
      refine ⟨[c₀, c₁], hg_mem, ?_⟩
      simp only [hc₁, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq]
      have hroot_g : (ofCoeffList [c₀, c₁]).eval r = 0 := Polynomial.dvd_iff_isRoot.mp hr_dvd
      simp only [ofCoeffList_cons, ofCoeffList_nil, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, mul_zero, add_zero] at hroot_g
      field_simp [hc₁]; linear_combination -hroot_g
    have hnot_together_mono : ∀ (r₁ r₂ : F) (facs : List (List F)) (a : F),
        ¬ Together r₁ r₂ facs → ¬ Together r₁ r₂ (czRefineList q a facs) := by
      intro r₁ r₂ facs a hnot ⟨g', hg'_mem, hr1', hr2'⟩
      rw [czRefineList, List.mem_flatMap] at hg'_mem
      obtain ⟨g, hg_mem, hg'_in⟩ := hg'_mem
      have hg'_dvd : ofCoeffList g' ∣ ofCoeffList g :=
        dvd_of_mem_czRefineList_singleton q a (by simpa [czRefineList] using hg'_in)
      exact hnot ⟨g, hg_mem, dvd_trans hr1' hg'_dvd, dvd_trans hr2' hg'_dvd⟩
    have hpair_step : ∀ (r₁ r₂ : F), r₁ ≠ r₂ → ∀ (k : ℕ) (facs : List (List F)),
        FactorsInv p facs →
        (ProbComp.eval (czLoopFacs k facs)).toOuterMeasure {fs | Together r₁ r₂ fs} ≤
          if Together r₁ r₂ facs then ((2 : ℝ≥0∞) / 3) ^ k else 0 := by
      intro r₁ r₂ hr k
      induction k with
      | zero =>
        intro facs _
        simp only [czLoopFacs, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, pow_zero,
          Set.mem_ofPred_eq]
        split_ifs <;> simp
      | succ k ih =>
        intro facs hinv
        change (ProbComp.eval (ProbComp.uniform F >>= fun a =>
          czLoopFacs k (czRefineList q a facs))).toOuterMeasure {fs | Together r₁ r₂ fs} ≤ _
        rw [ProbComp.eval_bind, ProbComp.eval_uniform]
        by_cases ht : Together r₁ r₂ facs
        · simp only [ht, ↓reduceIte]
          obtain ⟨g, hg_mem, hr₁, hr₂⟩ := ht
          obtain ⟨hg_trim, hg_ne, _⟩ := hinv.1 g hg_mem
          let badA : Set F := {a | ((ofCoeffList (czSplitPoly q a g)).eval r₁ = 0) ↔
            ((ofCoeffList (czSplitPoly q a g)).eval r₂ = 0)}
          have hbad_prob : (uniformOfFintype F).toOuterMeasure badA ≤ (2 : ℝ≥0∞) / 3 := by
            rw [toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
            have hcard := card_cz_not_split_le hr g hr₁ hr₂
            have hq_ne0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            have hq_top : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
            have h3_ne0 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
            have h3_top : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
            rw [ENNReal.mul_inv_le_iff hq_ne0 hq_top]
            have hcast : (3 : ℝ≥0∞) * (Finset.univ.filter (· ∈ badA)).card ≤
                (2 : ℝ≥0∞) * (q : ℝ≥0∞) := by exact_mod_cast hcard
            rw [mul_right_comm, ← div_eq_mul_inv,
              ENNReal.le_div_iff_mul_le (Or.inl h3_ne0) (Or.inl h3_top)]
            simpa [mul_comm] using hcast
          have hgood_zero : ∀ a : F, a ∉ badA → ¬ Together r₁ r₂ (czRefineList q a facs) := by
            intro a ha ⟨g', hg'_in, h1', h2'⟩
            rw [czRefineList, List.mem_flatMap] at hg'_in
            obtain ⟨g₀, hg₀_mem, hg'_from⟩ := hg'_in
            have hg₀_eq : g₀ = g := by
              have hr1_g₀ : Polynomial.X - Polynomial.C r₁ ∣ ofCoeffList g₀ :=
                dvd_trans h1'
                  (dvd_of_mem_czRefineList_singleton q a (by simpa [czRefineList] using hg'_from))
              obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hg₀_mem
              obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hg_mem
              have hij := huniq_fac facs hinv r₁ ⟨i, hi⟩ ⟨j, hj⟩ (by simpa [hgi] using hr1_g₀)
                (by simpa [hgj] using hr₁)
              rw [← hgi, ← hgj]; exact congr_arg (fun idx : Fin facs.length => facs[idx]) hij
            subst g₀
            have hglen3 : 3 ≤ g.length := by
              have hprod2 : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ∣
                  ofCoeffList g := by
                have hcop : IsCoprime (Polynomial.X - Polynomial.C r₁)
                    (Polynomial.X - Polynomial.C r₂) :=
                  (Polynomial.irreducible_X_sub_C r₁).coprime_iff_not_dvd.mpr fun hd =>
                    hr (sub_eq_zero.mp (by
                      have := Polynomial.dvd_iff_isRoot.mp hd
                      simpa [Polynomial.IsRoot.def] using this))
                exact hcop.mul_dvd hr₁ hr₂
              have hdeg2 : 2 ≤ (ofCoeffList g).natDegree := by
                have hle :=
                  Polynomial.natDegree_le_of_dvd hprod2 (hg_trim.ofCoeffList_ne_zero hg_ne)
                rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r₁)
                  (Polynomial.X_sub_C_ne_zero r₂), Polynomial.natDegree_X_sub_C,
                  Polynomial.natDegree_X_sub_C] at hle
                exact hle
              have := natDegree_ofCoeffList_le g; omega
            set h := CoeffList.gcd g (czSplitPoly q a g)
            have hh_trim : IsTrimmed h := isTrimmed_gcd _ _
            have hh_dvd_g : ofCoeffList h ∣ ofCoeffList g := ofCoeffList_gcd_dvd_left g _
            have hh_dvd_s : ofCoeffList h ∣ ofCoeffList (czSplitPoly q a g) :=
              ofCoeffList_gcd_dvd_right g _
            have hmod0 : CoeffList.mod g h = [] := (mod_eq_nil_iff_dvd g h).mpr hh_dvd_g
            have hmul := ofCoeffList_div_mul_add_mod g h
            rw [hmod0, ofCoeffList_nil, add_zero] at hmul
            have hh_ne0 : ofCoeffList h ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hmul
              exact hg_trim.ofCoeffList_ne_zero hg_ne hmul.symm
            have hq_ne0 : ofCoeffList (CoeffList.div g h) ≠ 0 := by
              intro h0; rw [h0, zero_mul] at hmul
              exact hg_trim.ofCoeffList_ne_zero hg_ne hmul.symm
            have hsplit_cases :
                ((Polynomial.X - Polynomial.C r₁ ∣ ofCoeffList h ∧
                  ¬ Polynomial.X - Polynomial.C r₂ ∣ ofCoeffList h) ∨
                 (Polynomial.X - Polynomial.C r₂ ∣ ofCoeffList h ∧
                  ¬ Polynomial.X - Polynomial.C r₁ ∣ ofCoeffList h)) := by
              simp only [badA, Set.mem_ofPred_eq, not_iff] at ha
              by_cases hs1 : (ofCoeffList (czSplitPoly q a g)).eval r₁ = 0
              · left
                have hs2 : (ofCoeffList (czSplitPoly q a g)).eval r₂ ≠ 0 := fun h2 =>
                  ha.mpr h2 hs1
                refine ⟨dvd_ofCoeffList_gcd hr₁ (Polynomial.dvd_iff_isRoot.mpr hs1), fun h2 => ?_⟩
                exact hs2 (Polynomial.dvd_iff_isRoot.mp (dvd_trans h2 hh_dvd_s))
              · right
                have hs2 : (ofCoeffList (czSplitPoly q a g)).eval r₂ = 0 := ha.mp hs1
                refine ⟨dvd_ofCoeffList_gcd hr₂ (Polynomial.dvd_iff_isRoot.mpr hs2), fun h1 => ?_⟩
                exact hs1 (Polynomial.dvd_iff_isRoot.mp (dvd_trans h1 hh_dvd_s))
            have hh_len_gt1 : ¬ h.length ≤ 1 := by
              have hdeg1 : 1 ≤ (ofCoeffList h).natDegree := by
                rcases hsplit_cases with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact (by rw [Polynomial.natDegree_X_sub_C] : 1 = _).trans_le
                    (Polynomial.natDegree_le_of_dvd h1 hh_ne0)
                · exact (by rw [Polynomial.natDegree_X_sub_C] : 1 = _).trans_le
                    (Polynomial.natDegree_le_of_dvd h2 hh_ne0)
              have := natDegree_ofCoeffList_le h; omega
            have hh_len_lt : ¬ h.length ≥ g.length := by
              have hq_deg1 : 1 ≤ (ofCoeffList (CoeffList.div g h)).natDegree := by
                rcases hsplit_cases with ⟨_, h2not⟩ | ⟨_, h1not⟩
                · have h2q : Polynomial.X - Polynomial.C r₂ ∣ ofCoeffList (CoeffList.div g h) := by
                    rw [← hmul] at hr₂
                    exact ((Polynomial.prime_X_sub_C r₂).dvd_or_dvd hr₂).resolve_right h2not
                  exact (by rw [Polynomial.natDegree_X_sub_C] : 1 = _).trans_le
                    (Polynomial.natDegree_le_of_dvd h2q hq_ne0)
                · have h1q : Polynomial.X - Polynomial.C r₁ ∣ ofCoeffList (CoeffList.div g h) := by
                    rw [← hmul] at hr₁
                    exact ((Polynomial.prime_X_sub_C r₁).dvd_or_dvd hr₁).resolve_right h1not
                  exact (by rw [Polynomial.natDegree_X_sub_C] : 1 = _).trans_le
                    (Polynomial.natDegree_le_of_dvd h1q hq_ne0)
              have hdeg_add : (ofCoeffList g).natDegree =
                  (ofCoeffList (CoeffList.div g h)).natDegree + (ofCoeffList h).natDegree := by
                rw [← hmul, Polynomial.natDegree_mul hq_ne0 hh_ne0]
              have hg_d := hg_trim.natDegree_ofCoeffList hg_ne
              have hh_ne : h ≠ [] := fun h0 => hh_len_gt1 (by simp [h0])
              have hh_d := hh_trim.natDegree_ofCoeffList hh_ne
              omega
            have hnot_le2 : ¬ g.length ≤ 2 := by omega
            simp only [hnot_le2, ↓reduceIte, hh_len_gt1, hh_len_lt, or_self, List.mem_cons,
              List.mem_nil_iff, or_false] at hg'_from
            rcases hg'_from with rfl | rfl
            · rcases hsplit_cases with ⟨_, h2n⟩ | ⟨_, h1n⟩
              · exact h2n h2'
              · exact h1n h1'
            · have hno_both (r : F)
                  (hdiv : Polynomial.X - Polynomial.C r ∣ ofCoeffList (CoeffList.div g h))
                  (hh : Polynomial.X - Polynomial.C r ∣ ofCoeffList h) : False := by
                have hsq : (Polynomial.X - Polynomial.C r) ^ 2 ∣
                    (Polynomial.X ^ q - Polynomial.X : Polynomial F) := by
                  rw [sq]
                  exact dvd_trans (mul_dvd_mul hdiv hh)
                    (hmul ▸ dvd_trans (hinv.1 g hg_mem).2.2 (linearPartCL_spec p).2.1)
                exact hxq_sqfree r hsq
              rcases hsplit_cases with ⟨h1h, _⟩ | ⟨h2h, _⟩
              · exact hno_both r₁ h1' h1h
              · exact hno_both r₂ h2' h2h
          rw [pow_succ']
          refine toOuterMeasure_bind_le_mul_ennreal (uniformOfFintype F)
            (fun a => ProbComp.eval (czLoopFacs k (czRefineList q a facs)))
            badA {fs | Together r₁ r₂ fs} hbad_prob ?_ ?_
          · intro a _ _
            have h1 := ih (czRefineList q a facs) (czRefineList_preserves_inv hinv a)
            split_ifs at h1
            · exact h1
            · exact h1.trans bot_le
          · intro a _ ha
            have h1 := ih (czRefineList q a facs) (czRefineList_preserves_inv hinv a)
            simp only [hgood_zero a ha, ↓reduceIte] at h1
            exact le_antisymm h1 bot_le
        · simp only [ht, ↓reduceIte]
          refine toOuterMeasure_bind_le (uniformOfFintype F) _ _ fun a => ?_
          have h1 := ih (czRefineList q a facs) (czRefineList_preserves_inv hinv a)
          simpa [hnot_together_mono r₁ r₂ facs a ht] using h1
    have hinv0 : FactorsInv p [linearPartCL q p] := factorsInv_singleton_linearPartCL hlen0
    let μ := ProbComp.eval (czLoopFacs rounds [linearPartCL q p])
    let pairs := (Rset ×ˢ Rset).filter fun ab => ab.1 ≠ ab.2
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    change (μ.map extractLinearRoots).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_map_apply]
    have hsub_ev :
        (extractLinearRoots ⁻¹' {roots | ∃ r : F, (ofCoeffList p).eval r = 0 ∧ r ∉ roots}) ∩
        μ.support ⊆ ⋃ ab ∈ (pairs : Set (F × F)), {fs | Together ab.1 ab.2 fs} := by
      intro facs ⟨hmiss, hsupp⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hmiss
      obtain ⟨r, hr0, hr_not⟩ := hmiss
      have hfinv := czLoopFacs_preserves_inv rounds [linearPartCL q p] hinv0 facs hsupp
      by_contra hnot_u
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq, not_exists] at hnot_u
      apply hr_not
      refine hsep_ok facs hfinv (fun r₁ hr₁ r₂ hr₂ hne ht => ?_) r
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩)
      exact hnot_u (r₁, r₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr₁, hr₂⟩, hne⟩) ht
    have hmeas_inter : μ.toOuterMeasure (extractLinearRoots ⁻¹'
        {roots | ∃ r : F, (ofCoeffList p).eval r = 0 ∧ r ∉ roots}) =
        μ.toOuterMeasure ((extractLinearRoots ⁻¹'
          {roots | ∃ r : F, (ofCoeffList p).eval r = 0 ∧ r ∉ roots}) ∩ μ.support) := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun facs => ?_
      by_cases hs : facs ∈ μ.support
      · simp [Set.indicator, hs]
      · have hz : μ facs = 0 := by simpa only [PMF.mem_support_iff, not_not] using hs
        simp [Set.indicator, hs, hz]
    rw [hmeas_inter]
    calc
      μ.toOuterMeasure ((extractLinearRoots ⁻¹'
          {roots | ∃ r : F, (ofCoeffList p).eval r = 0 ∧ r ∉ roots}) ∩ μ.support)
          ≤ μ.toOuterMeasure (⋃ ab ∈ (pairs : Set (F × F)), {fs | Together ab.1 ab.2 fs}) :=
            MeasureTheory.measure_mono hsub_ev
      _ ≤ ∑ ab ∈ pairs, μ.toOuterMeasure {fs | Together ab.1 ab.2 fs} :=
            MeasureTheory.measure_biUnion_finset_le pairs _
      _ ≤ ∑ _ab ∈ pairs, ((2 : ℝ≥0∞) / 3) ^ rounds := by
            refine Finset.sum_le_sum fun ab hab => ?_
            have h1 := hpair_step ab.1 ab.2 (Finset.mem_filter.mp hab).2 rounds
              [linearPartCL q p] hinv0
            split_ifs at h1
            · exact h1
            · exact h1.trans bot_le
      _ = (pairs.card : ℝ≥0∞) * ((2 : ℝ≥0∞) / 3) ^ rounds := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 3) ^ rounds := by
            have hpc : pairs.card ≤ d ^ 2 := by
              calc
                pairs.card ≤ (Rset ×ˢ Rset).card := Finset.card_filter_le _ _
                _ = Rset.card * Rset.card := Finset.card_product _ _
                _ ≤ d * d := Nat.mul_le_mul hRcard hRcard
                _ = d ^ 2 := (sq d).symm
            have hpc_e : (pairs.card : ℝ≥0∞) ≤ (d ^ 2 : ℝ≥0∞) := by exact_mod_cast hpc
            gcongr

end RootFinding

end Cslib.Algorithms.Algebra.CantorZassenhaus
