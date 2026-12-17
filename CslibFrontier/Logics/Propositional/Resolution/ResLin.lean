/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.CuttingPlanes.CoefficientSize
public import CslibFrontier.Logics.Propositional.Frege.BoundedDepthTseitin
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.Tseitin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolution over Linear Equations (`Res(lin_R)` & `Res(⊕)`), Tseitin Upper Bounds, and
Exponential DAG `Res(lin_ℚ)` Bit-Size Lower Bounds on Binary Subset-Sum (`CP ≰ Res(lin_ℚ)`)

This module formalizes the canonical propositional proof system **Resolution over linear equations**
`Res(lin_R)` over an arbitrary commutative ring `R` (introduced by
[Raz and Tzameret][RazTzameret2008], with the general-ring definition
of [Part and Tzameret][PartTzameret2020]; cf. the semantic-weakening `𝔽₂` variant
`Res(⊕)` of [Itsykson and Sokolov][ItsyksonSokolov2020]), together with a library-original
binary-coefficient bit-size lower bound for DAG-like `Res(lin_ℚ)` refuting `BVP_0(n)` (dependent on
coefficient bit-lengths, rather than the clause-count theorem of
[Part and Tzameret][PartTzameret2020]):

1. **Canonical `Res(lin_R)` and `Res(⊕)` (`Cslib.Logic.PL.ResLin`):**
   - `LinEq V R` encodes a linear equation `const + ∑ v, coeff v * x_v = 0` over `[CommRing R]`.
   - `LinClause V R := Finset (LinEq V R)` is a finite disjunction of linear equations with exact
     set contraction (`C ∪ {L} ∪ {L} = C ∪ {L}`) built in.
   - `ResLin.IsProof Γ ls` is the full contraction-enabled DAG-like refutation system with input
     hypotheses (`hyp`), Boolean axioms `x_v = 0 ∨ x_v - 1 = 0` (`boolAx`), trivial equation
     `0 = 0` (`tautZero`), arbitrary `R`-linear combinations (`linComb`), nonzero-constant
     simplification (`simplify`), syntactic weakening (`weaken`, `C ⊆ D`), and non-zero-divisor
     scalar contraction (`scaleContract`).
   - Proves soundness over every `[CommRing R]` (`IsProof.holds`, `RefutableInSize.not_satisfiable`)
     and linear-line simulation of canonical Resolution (`ResLin.toResLin_of_resolution`).
2. **Polynomial symbol-count `Res(⊕)` (`R = ZMod 2`) refutations of bounded-degree Tseitin formulas
   and separations from Resolution and `AC⁰`-Frege:**
   - `proofXorSymbols` measures the total symbol count of a `Res(⊕)` proof,
     summing `1 + ∑ e ∈ C, (1 + e.coeff.support.card)` across all lines `C`. Compare
     [PartTzameret2020], ITCS 2020 §3 pp. 19:13–14, which counts variable occurrences and
     coefficient sizes. Our sparse count charges one symbol per line and one per equation
     in addition to the support sizes.
   - Every odd-charge multigraph `ends : E → Sym2 V` with max incidence degree `Δ` admits a
     `Res(⊕)` refutation of `CNF.tseitinFormula ends χ` of symbol count at most
     `(|V| * (7 * 2 ^ Δ + 2) + 2) * ((|V| + 2) * Δ + 5)`
     (`ResLin.refutableInSymbols_resXor_tseitin`).
     Related work not formalized here: `ResLin.IsProof` uses syntactic weakening (`C ⊆ D`) rather
     than the semantic weakening of [ItsyksonSokolov2020] (so upper bounds hold *a fortiori* in
     that system); [PartTzameret2020] Proposition 6 also states implicational completeness (only
     soundness is formalized here); and [PartTzameret2020] Theorem 16 proves the strictly stronger
     tree-like mod-`p` Tseitin upper bound for general primes `p` (whereas here we formalize
     DAG-like `p = 2`). [RazTzameret2008] Theorem 19 is an analogy involving integer
     `R⁰(lin)` and one-hot labels on directed edges.
   - Instantiating on `grid3TseitinCNF n` (`3-CNF`, max degree `≤ 3`) and constant-degree expanders
     (`RotationMap.expander`) yields superpolynomial separations of symbol-count
     `Res(⊕)` over both canonical Resolution
     (`ResLin.not_exists_polynomiallyBounded_resolution_simulates_resXor`) and bounded-depth
     Hilbert `AC⁰`-Frege
     (`ResLin.not_exists_polynomiallyBounded_bdFrege_simulates_resXor_3cnf`).
3. **Library-original exponential DAG-like `Res(lin_ℚ)` binary-coefficient bit-size lower bound on
   `BVP_0(n): 1 + ∑_{i=0}^{n-1} 2^i x_i = 0` and `CP ≰ Res(lin_ℚ)`:**
   - Proves a library-original exponential DAG-like `Res(lin_ℚ)` lower bound on `BVP_0(n)` in
     total coefficient cost (`2 ^ (n - 1) ≤ 24 * (proofBitSize ls) ^ 2`, so
     `proofBitSize ls = Ω(2^(n/2))`) via an elementary mod-`p` Cramer-pivot / Hadamard bit-length
     argument (using weights `2^0, …, 2^{n-1}`). This does **not** formalize [PartTzameret2020]
     (ITCS 2020 Theorem 21 p. 19:22; arXiv:1806.09383 Theorem 23 p. 23), which proves a
     clause-count lower bound `2 ^ ((1 - 0.5 log₂ 3) n)` independent of coefficient
     magnitudes on `1 + 2 x_1 + … + 2^n x_n = 0` via Lemma 19 (`|I(g)| · |K(g)| ≤ 3^n`) and
     fat-clause translation (Theorem 18). The clause-count bound is outside this formalization.
   - Rule mapping: `ResLin.IsProof` has syntactic weakening (`C ⊆ D`) and `Finset` set contraction,
     plus the sound rules `tautZero` (`0 = 0`) and non-zero-divisor `scaleContract`, while
     `proofBitSize` sums `Nat.log 2 |num| + Nat.log 2 den + 2` for each constant and nonzero
     variable coefficient, plus one per line.
   - For every prime `2 ≤ p ≤ 2^n`, the binary expansion `α_p i := (p - 1).testBit i.val`
     satisfies `1 + ∑ 2^i α_p(i) = p ≡ 0 (mod p)`. Clearing denominators (`clearVec`) and applying
     Cramer `2 × 2` integer minors (`Δ • v = c₁ • u₁ + c₂ • u₂`), every rule of `ResLin.IsProof`
     is sound modulo `p` at `α_p` whenever `p` does not divide the proof's bad-prime product `B`.
   - Hence every prime `p ∈ [2 ^ (n - 1), 2 ^ n)` divides `B`; combining with
     `Nat.two_pow_sub_one_le_three_mul_card_primes`
     (`CslibFrontier/Foundations/NumberTheory/PrimeDensity.lean`) proves
     `2 ^ (n - 1) ≤ 24 * (proofBitSize ls) ^ 2` for all `n ≥ 2`
     (`ResLin.two_pow_le_bitSize_sq_bvp`).
   - **Scope note:** This is a **coefficient cost** (`proofBitSize`) exponential
     lower bound for full contraction-enabled DAG-like `Res(lin_ℚ)`; it does not claim a unit-cost
     line-count bound when a single line may carry a `2 ^ n`-bit integer at unit cost `1`.
   - Paired with the `O(n)`-line Cutting Planes refutation of coefficient cost `O(n ^ 3)`
     (`ResLin.refutableInBitSize_bvp`), this proves that `Res(lin_ℚ)` does not polynomially
     simulate Cutting Planes in coefficient cost (`CP ≰ Res(lin_ℚ)`,
     `ResLin.not_exists_polynomiallyBounded_simulates_cuttingPlanes_bvp`).

For finite variable types the dense encoding `encLinClause` accounts for every variable
position and frames both equations and coefficients. `length_encList_encLinClause_xor_le`
bounds its storage from a symbol count, and `proofBitSize_le_length_encList_encLinClause`
shows that the rational coefficient cost lower bound applies to the full signed encoding.

## Main definitions

* `Cslib.Logic.PL.ResLin.LinEq`, `Cslib.Logic.PL.ResLin.LinClause`,
  `Cslib.Logic.PL.ResLin.boolAxiom`: linear equations and `Finset`-contracted linear clauses.
* `Cslib.Logic.PL.ResLin.IsProof`, `Cslib.Logic.PL.ResLin.RefutableInSize`,
  `Cslib.Logic.PL.ResLin.proofXorSymbols`, `Cslib.Logic.PL.ResLin.ResXorRefutableInSymbols`:
  canonical full contraction-enabled DAG-like `Res(lin_R)` and symbol-count `Res(⊕)`
  (`R = ZMod 2`).
* `Cslib.Logic.PL.ResLin.bvpEq`, `Cslib.Logic.PL.ResLin.bvpClauses`,
  `Cslib.Logic.PL.ResLin.bvpIneqs`: binary Subset-Sum (`1 + ∑_{i=0}^{n-1} 2^i x_i = 0`).
* `Cslib.Logic.PL.ResLin.ratMagnitudeBits`, `Cslib.Logic.PL.ResLin.linEqBitSize`,
  `Cslib.Logic.PL.ResLin.linClauseBitSize`, `Cslib.Logic.PL.ResLin.proofBitSize`: unsigned
  coefficient costs for `Res(lin_ℚ)` proofs.

## Main results

* `Cslib.Logic.PL.ResLin.IsProof.holds`, `Cslib.Logic.PL.ResLin.RefutableInSize.not_satisfiable`:
  soundness of `Res(lin_R)` over every commutative ring `R`.
* `Cslib.Logic.PL.ResLin.IsProof.lineProof`: a `Res(lin_R)` derivation is a derivation by
  `Cslib.Logic.PL.ResLin.semanticRules`, the sound rules with at most two premises.
* `Cslib.Logic.PL.ResLin.toResLin_of_resolution`: linear-line simulation of Resolution in
  `Res(lin_R)`.
* `Cslib.Logic.PL.ResLin.refutableInSymbols_resXor_tseitin`,
  `Cslib.Logic.PL.ResLin.refutableInSymbols_resXor_grid3Tseitin`: polynomial symbol-count
  `Res(⊕)` refutations of odd-charge Tseitin formulas (including 3-CNF
  `grid3TseitinCNF n`).
* `Cslib.Logic.PL.ResLin.not_exists_polynomiallyBounded_resolution_simulates_resXor`,
  `Cslib.Logic.PL.ResLin.not_exists_polynomiallyBounded_bdFrege_simulates_resXor_3cnf`:
  unconditional superpolynomial separations `Resolution ⊊ Res(⊕)` and `AC⁰-Frege ⊉ Res(⊕)`
  (the latter on 3-CNFs).
* `Cslib.Logic.PL.ResLin.two_pow_le_bitSize_sq_bvp`: library-original exponential
  coefficient cost lower bound for DAG-like `Res(lin_ℚ)` refuting `BVP_0(n)` for all
  `n ≥ 2` (does not formalize the clause-count theorem [PartTzameret2020] Theorem 21).
* `Cslib.Logic.PL.ResLin.refutableInBitSize_bvp`,
  `Cslib.Logic.PL.ResLin.not_exists_polynomiallyBounded_simulates_cuttingPlanes_bvp`:
  Cutting Planes refutation of `BVP_0(n)` with coefficient cost `O(n ^ 3)` and unconditional
  non-simulation `CP ≰ Res(lin_ℚ)` in coefficient cost.

## References

* [D. Itsykson, D. Sokolov, *Resolution over linear equations modulo two*][ItsyksonSokolov2020]
* [F. Part, I. Tzameret, *Resolution with counting: Dag-like lower bounds and different
  moduli*][PartTzameret2020]
* [R. Raz, I. Tzameret, *Resolution over linear equations and multilinear
  proofs*][RazTzameret2008]
-/

public section

namespace Cslib.Logic.PL

open Cslib Finset

/-! ### Part 1: Canonical `Res(lin_R)` and `Res(⊕)` -/

namespace ResLin

/-- A linear equation `const + ∑ v, coeff v * x_v = 0` over a ring `R`. -/
@[ext]
structure LinEq (V R : Type*) [Zero R] where
  /-- Finitely supported variable coefficients. -/
  coeff : V →₀ R
  /-- Constant term. -/
  const : R

namespace LinEq

variable {V R : Type*}

instance [Zero R] [DecidableEq V] [DecidableEq R] : DecidableEq (LinEq V R) := fun a b =>
  match decEq a.coeff b.coeff, decEq a.const b.const with
  | isTrue h1, isTrue h2 => isTrue (LinEq.ext h1 h2)
  | isFalse h1, _ => isFalse fun h => h1 (congrArg LinEq.coeff h)
  | _, isFalse h2 => isFalse fun h => h2 (congrArg LinEq.const h)

/-- The zero equation `0 = 0`. -/
@[expose] def zero [Zero R] : LinEq V R := ⟨0, 0⟩

instance [Zero R] : Zero (LinEq V R) := ⟨zero⟩

/-- Addition of two linear equations. -/
@[expose] noncomputable def add [AddZeroClass R] (e₁ e₂ : LinEq V R) : LinEq V R :=
  ⟨e₁.coeff + e₂.coeff, e₁.const + e₂.const⟩

noncomputable instance [AddZeroClass R] : Add (LinEq V R) := ⟨add⟩

/-- Scalar multiplication of a linear equation by `α : R`. -/
@[expose] noncomputable def smul [Semiring R] (α : R) (e : LinEq V R) : LinEq V R :=
  ⟨α • e.coeff, α * e.const⟩

noncomputable instance [Semiring R] : SMul R (LinEq V R) := ⟨smul⟩

@[simp] theorem coeff_zero [Zero R] : (0 : LinEq V R).coeff = 0 := rfl
@[simp] theorem const_zero [Zero R] : (0 : LinEq V R).const = 0 := rfl
@[simp] theorem coeff_add [AddZeroClass R] (e₁ e₂ : LinEq V R) :
    (e₁ + e₂).coeff = e₁.coeff + e₂.coeff := rfl
@[simp] theorem const_add [AddZeroClass R] (e₁ e₂ : LinEq V R) :
    (e₁ + e₂).const = e₁.const + e₂.const := rfl
@[simp] theorem coeff_smul [Semiring R] (α : R) (e : LinEq V R) :
    (α • e).coeff = α • e.coeff := rfl
@[simp] theorem const_smul [Semiring R] (α : R) (e : LinEq V R) :
    (α • e).const = α * e.const := rfl

/-- Evaluation `e.const + ∑ v, e.coeff v * (σ v).toNat` on a Boolean assignment `σ : V → Bool`. -/
@[expose] def eval [Semiring R] (σ : V → Bool) (e : LinEq V R) : R :=
  e.const + e.coeff.sum fun v a => if σ v then a else 0

/-- A linear equation holds under `σ` iff `e.eval σ = 0`. -/
@[expose] def Holds [Semiring R] (σ : V → Bool) (e : LinEq V R) : Prop :=
  e.eval σ = 0

@[simp] theorem eval_zero [Semiring R] (σ : V → Bool) : (0 : LinEq V R).eval σ = 0 := by
  simp [eval]

theorem holds_zero [Semiring R] (σ : V → Bool) : (0 : LinEq V R).Holds σ :=
  eval_zero σ

theorem eval_add [CommRing R] (σ : V → Bool) (e₁ e₂ : LinEq V R) :
    (e₁ + e₂).eval σ = e₁.eval σ + e₂.eval σ := by
  classical
  simp only [eval, coeff_add, const_add]
  have hsum : (e₁.coeff + e₂.coeff).sum (fun v a => if σ v then a else 0) =
      e₁.coeff.sum (fun v a => if σ v then a else 0) +
      e₂.coeff.sum (fun v a => if σ v then a else 0) :=
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring)
  rw [hsum]; ring

theorem eval_smul [CommRing R] (σ : V → Bool) (α : R) (e : LinEq V R) :
    (α • e).eval σ = α * e.eval σ := by
  classical
  simp only [eval, coeff_smul, const_smul]
  have hsum : (α • e.coeff).sum (fun v a => if σ v then a else 0) =
      α * e.coeff.sum (fun v a => if σ v then a else 0) := by
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hsum]; ring

/-- Constant equation `c = 0`. -/
@[expose] def ofConst [Zero R] (c : R) : LinEq V R := ⟨0, c⟩

@[simp] theorem eval_ofConst [Semiring R] (σ : V → Bool) (c : R) :
    (ofConst c : LinEq V R).eval σ = c := by
  simp [ofConst, eval]

/-- Propositional literal `(v, pos)` encoded as `x_v - 1 = 0` (`pos = true`) or `x_v = 0`
(`pos = false`). -/
@[expose] noncomputable def lit [Ring R] (v : V) (pos : Bool) : LinEq V R :=
  if pos then ⟨Finsupp.single v 1, -1⟩ else ⟨Finsupp.single v 1, 0⟩

theorem eval_lit [Ring R] (σ : V → Bool) (v : V) (pos : Bool) :
    (lit v pos : LinEq V R).eval σ =
      (if σ v then (1 : R) else 0) - (if pos then 1 else 0) := by
  unfold lit eval
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, sub_zero]
    rw [Finsupp.sum_single_index (by simp)]
  · simp only [↓reduceIte]
    rw [Finsupp.sum_single_index (by simp)]
    abel

theorem holds_lit_iff [Ring R] [Nontrivial R] (σ : V → Bool) (v : V) (pos : Bool) :
    (lit v pos : LinEq V R).Holds σ ↔ σ v = pos := by
  unfold Holds
  rw [eval_lit]
  cases hσ : σ v <;> cases pos <;> simp

end LinEq

/-- A `Res(lin_R)` **linear clause**: a finite set (disjunction) of linear equations, with exact
set contraction (`insert e (insert e C) = insert e C`) built in. -/
abbrev LinClause (V R : Type*) [Zero R] := Finset (LinEq V R)

/-- A linear clause holds under `σ : V → Bool` iff at least one of its equations holds. -/
@[expose] def LinClause.Holds {V R : Type*} [Semiring R] (σ : V → Bool) (C : LinClause V R) :
    Prop :=
  ∃ e ∈ C, e.Holds σ

/-- The Boolean axiom clause `{x_v = 0, x_v - 1 = 0}` for variable `v`. -/
@[expose] noncomputable def boolAxiom {V R : Type*} [DecidableEq V] [Ring R] [DecidableEq R]
    (v : V) : LinClause V R :=
  {LinEq.lit v false, LinEq.lit v true}

theorem holds_boolAxiom {V R : Type*} [DecidableEq V] [Ring R] [DecidableEq R]
    (σ : V → Bool) (v : V) : (boolAxiom v : LinClause V R).Holds σ := by
  cases hv : σ v
  · exact ⟨LinEq.lit v false, by simp [boolAxiom], by simp [LinEq.Holds, LinEq.eval_lit, hv]⟩
  · exact ⟨LinEq.lit v true, by simp [boolAxiom], by simp [LinEq.Holds, LinEq.eval_lit, hv]⟩

/-- Translate a propositional `Clause V` into a `Res(lin_R)` linear clause. -/
@[expose] noncomputable def clauseToLinClause {V R : Type*} [DecidableEq V] [Ring R] [DecidableEq R]
    (c : Clause V) : LinClause V R :=
  (c.map fun l => LinEq.lit l.1 l.2).toFinset

theorem holds_clauseToLinClause_iff {V R : Type*} [DecidableEq V] [Ring R] [DecidableEq R]
    [Nontrivial R] (σ : V → Bool) (c : Clause V) :
    (clauseToLinClause c : LinClause V R).Holds σ ↔ c.eval σ = true := by
  simp only [LinClause.Holds, clauseToLinClause, List.mem_toFinset, List.mem_map,
    Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨_, ⟨⟨v, b⟩, hl, rfl⟩, he⟩
    exact ⟨(v, b), hl, (LinEq.holds_lit_iff σ v b).mp he⟩
  · rintro ⟨⟨v, b⟩, hl, he⟩
    exact ⟨LinEq.lit v b, ⟨(v, b), hl, rfl⟩, (LinEq.holds_lit_iff σ v b).mpr he⟩

/-- Translate a `CNF V` into its set of `Res(lin_R)` linear clauses. -/
@[expose] def cnfToLinClauses {V R : Type*} [DecidableEq V] [Ring R] [DecidableEq R]
    (φ : CNF V) : Set (LinClause V R) :=
  {C | ∃ c ∈ φ, C = clauseToLinClause c}

/-- **Canonical full contraction-enabled DAG-like `Res(lin_R)` proof system**
([RazTzameret2008] Def. 3.1; [PartTzameret2020] ITCS 2020 §3 pp. 19:13–14; cf. semantic-weakening
`𝔽₂` variant of [ItsyksonSokolov2020]): listed from last line to first.
Exact set contraction is built into `Finset` union, alongside scalar contraction (`scaleContract`),
arbitrary `R`-linear combination (`linComb`), nonzero-constant simplification (`simplify`),
syntactic weakening (`weaken`), trivial axiom `0 = 0` (`tautZero`), and Boolean axioms
(`boolAx`). -/
inductive IsProof {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    (Γ : Set (LinClause V R)) : List (LinClause V R) → Prop
  /-- Empty derivation. -/
  | nil : IsProof Γ []
  /-- Input clause hypothesis from `Γ`. -/
  | hyp {ls : List (LinClause V R)} {C : LinClause V R} :
      IsProof Γ ls → C ∈ Γ → IsProof Γ (C :: ls)
  /-- Boolean axiom `{x_v = 0, x_v - 1 = 0}`. -/
  | boolAx {ls : List (LinClause V R)} (v : V) :
      IsProof Γ ls → IsProof Γ (boolAxiom v :: ls)
  /-- Trivial tautology `{0 = 0}`. -/
  | tautZero {ls : List (LinClause V R)} :
      IsProof Γ ls → IsProof Γ ({(0 : LinEq V R)} :: ls)
  /-- Linear combination (Resolution): from `C₁ ∪ {e₁}` and `C₂ ∪ {e₂}`, infer
  `C₁ ∪ C₂ ∪ {α • e₁ + β • e₂}`. -/
  | linComb {ls : List (LinClause V R)} (α β : R) {C₁ C₂ : LinClause V R}
      {e₁ e₂ : LinEq V R} :
      IsProof Γ ls → insert e₁ C₁ ∈ ls → insert e₂ C₂ ∈ ls →
      IsProof Γ (insert (α • e₁ + β • e₂) (C₁ ∪ C₂) :: ls)
  /-- Simplification: drop an unsatisfiable nonzero constant equation `c = 0` (`c ≠ 0`). -/
  | simplify {ls : List (LinClause V R)} {C : LinClause V R} {c : R} (hc : c ≠ 0) :
      IsProof Γ ls → insert (LinEq.ofConst c) C ∈ ls → IsProof Γ (C :: ls)
  /-- Weakening: add arbitrary linear equations (`C ⊆ D`). -/
  | weaken {ls : List (LinClause V R)} {C D : LinClause V R} :
      IsProof Γ ls → C ∈ ls → C ⊆ D → IsProof Γ (D :: ls)
  /-- Scalar contraction: from `C ∪ {γ • e}` with `γ` a non-zero-divisor, infer `C ∪ {e}`. -/
  | scaleContract {ls : List (LinClause V R)} {C : LinClause V R} {e : LinEq V R}
      {γ : R} (hγ : ∀ x : R, γ * x = 0 → x = 0) :
      IsProof Γ ls → insert (γ • e) C ∈ ls → IsProof Γ (insert e C :: ls)

/-- `Γ` is refutable in `Res(lin_R)` in at most `s` lines. -/
@[expose] def RefutableInSize {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    (Γ : Set (LinClause V R)) (s : ℕ) : Prop :=
  ∃ ls : List (LinClause V R), IsProof Γ ls ∧ (∅ : LinClause V R) ∈ ls ∧ ls.length ≤ s

/-- Symbol count of a `ZMod 2` linear equation `e : LinEq V (ZMod 2)`:
`1` symbol for the constant term plus `1` symbol for each nonzero variable coefficient
(our sparse convention, cf. [PartTzameret2020], ITCS 2020 §3 before Definition 5). -/
@[expose] noncomputable def linEqXorSymbols {V : Type*} (e : LinEq V (ZMod 2)) : ℕ :=
  1 + e.coeff.support.card

/-- Symbol count of a `ZMod 2` linear clause `C : LinClause V (ZMod 2)`
(charging `1` for the line delimiter so every line contributes `≥ 1`). -/
@[expose] noncomputable def linClauseXorSymbols {V : Type*} (C : LinClause V (ZMod 2)) : ℕ :=
  1 + ∑ e ∈ C, linEqXorSymbols e

/-- Total symbol count of a `Res(⊕)` proof `ls`. -/
@[expose] noncomputable def proofXorSymbols {V : Type*} (ls : List (LinClause V (ZMod 2))) : ℕ :=
  (ls.map linClauseXorSymbols).sum

theorem length_le_proofXorSymbols {V : Type*} (ls : List (LinClause V (ZMod 2))) :
    ls.length ≤ proofXorSymbols ls := by
  induction ls with
  | nil => simp [proofXorSymbols]
  | cons C ls ih =>
    simp only [proofXorSymbols, List.map_cons, List.sum_cons, List.length_cons,
      linClauseXorSymbols] at *
    omega

/-- `Res(⊕)` refutability in symbol count at most `s`: canonical specialization of
`Res(lin_R)` to `R = ZMod 2` with the line and equation charges of `proofXorSymbols`
(cf. [PartTzameret2020] ITCS 2020 §3 before Definition 5). We use syntactic weakening
`C ⊆ D`. Upper bounds hold *a fortiori* with the semantic weakening of [ItsyksonSokolov2020].
Implies line-count
refutability `RefutableInSize` (`length_le_proofXorSymbols`). -/
@[expose] def ResXorRefutableInSymbols {V : Type*} [DecidableEq V] (φ : CNF V) (s : ℕ) : Prop :=
  ∃ ls : List (LinClause V (ZMod 2)),
    IsProof (cnfToLinClauses φ) ls ∧ (∅ : LinClause V (ZMod 2)) ∈ ls ∧ proofXorSymbols ls ≤ s

theorem ResXorRefutableInSymbols.toRefutableInSize {V : Type*} [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : ResXorRefutableInSymbols φ s) :
    RefutableInSize (R := ZMod 2) (cnfToLinClauses φ) s :=
  let ⟨ls, hls, hbot, hsz⟩ := h
  ⟨ls, hls, hbot, (length_le_proofXorSymbols ls).trans hsz⟩

section DenseEncoding

open Turing.MultiTapeTM

variable {V R : Type} [Fintype V] [Zero R]

/-- Framed constant followed by all framed coefficients in the fixed order of
`Finset.univ.toList`, including zero coefficients to preserve the variable positions. -/
@[expose] noncomputable def encLinEq (enc : R ↪ List Bool) : LinEq V R ↪ List Bool where
  toFun e := encList enc (e.const :: (univ : Finset V).toList.map e.coeff)
  inj' := by
    intro e f h
    obtain ⟨hc, hs⟩ := List.cons.inj ((encList enc).injective h)
    exact LinEq.ext (Finsupp.ext fun i => List.map_inj_left.mp hs i (by simp)) hc

/-- Encode a clause as its canonical list of framed dense equations. -/
@[expose] noncomputable def encLinClause (enc : R ↪ List Bool) :
    LinClause V R ↪ List Bool where
  toFun C := encList (encLinEq enc) C.toList
  inj' := by
    intro C D h
    have hlist : C.toList = D.toList := (encList (encLinEq enc)).injective h
    exact Finset.ext fun e => by rw [← Finset.mem_toList, ← Finset.mem_toList, hlist]

/-- Each symbol budget for an XOR proof gives a bit budget when variable positions are
stored densely. Each field, equation and clause pays its own framing overhead. -/
theorem length_encList_encLinClause_xor_le (ls : List (LinClause V (ZMod 2))) :
    (encList (encLinClause (encFinite (ZMod 2))) ls).length ≤
      proofXorSymbols ls * (2 * (2 * ((Fintype.card V + 1) * 3) + 1) + 1) := by
  have heq (e : LinEq V (ZMod 2)) :
      (encLinEq (encFinite (ZMod 2)) e).length ≤ (Fintype.card V + 1) * 3 := by
    have hbit (z : ZMod 2) : (encFinite (ZMod 2) z).length ≤ 1 := by
      have := length_encFinite_lt z
      rw [Nat.card_eq_fintype_card, ZMod.card] at this
      omega
    let l := e.const :: (univ : Finset V).toList.map e.coeff
    change (encList (encFinite (ZMod 2)) l).length ≤ _
    simpa [l] using length_encList_le (encFinite (ZMod 2)) l (b := 1) (fun z _ => hbit z)
  induction ls with
  | nil => simp [proofXorSymbols]
  | cons C ls ih =>
    have hc : (encLinClause (encFinite (ZMod 2)) C).length ≤
        C.card * (2 * ((Fintype.card V + 1) * 3) + 1) := by
      change (encList (encLinEq (encFinite (ZMod 2))) C.toList).length ≤ _
      rw [← Finset.length_toList]
      exact length_encList_le _ _ (b := (Fintype.card V + 1) * 3) fun e _ => heq e
    have hcount : C.card ≤ ∑ e ∈ C, linEqXorSymbols e := by
      calc C.card = ∑ _e ∈ C, 1 := by simp
           _ ≤ ∑ e ∈ C, linEqXorSymbols e :=
             Finset.sum_le_sum fun e _ => by simp [linEqXorSymbols]
    have hc' := hc.trans (Nat.mul_le_mul_right _ hcount)
    rw [encList_cons, List.length_append, length_delimit]
    change _ ≤ (linClauseXorSymbols C + proofXorSymbols ls) * _
    rw [Nat.add_mul, linClauseXorSymbols, Nat.add_mul, Nat.one_mul]
    nlinarith

end DenseEncoding

/-- The rules of semantic `Res(lin_R)`: every inference on linear clauses from at most two
premises that is sound on Boolean assignments. -/
@[expose] def semanticRules {V R : Type*} [Semiring R] : Set (LineRule (LinClause V R)) :=
  {r | r.premises.length ≤ 2 ∧ ∀ σ, (∀ p ∈ r.premises, p.Holds σ) → r.concl.Holds σ}

/-- **`Res(lin_R)` derivations are line proofs by sound rules.** Over every commutative ring `R`,
each rule of `Res(lin_R)` has at most two premises and is sound, so a derivation is a derivation by
`semanticRules` with the same lines. -/
theorem IsProof.lineProof {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    {Γ : Set (LinClause V R)} {ls : List (LinClause V R)} (h : IsProof Γ ls) :
    LineProof semanticRules Γ ls := by
  induction h with
  | nil => exact .nil
  | hyp _ hC ih => exact ih.hyp hC
  | boolAx v _ ih =>
    exact ih.step (r := ⟨[], boolAxiom v⟩) ⟨by simp, fun σ _ => holds_boolAxiom σ v⟩ (by simp)
  | tautZero _ ih =>
    exact ih.step (r := ⟨[], {0}⟩)
      ⟨by simp, fun σ _ => ⟨0, Finset.mem_singleton_self 0, LinEq.holds_zero σ⟩⟩ (by simp)
  | @linComb ls α β C₁ C₂ e₁ e₂ _ h₁ h₂ ih =>
    refine ih.step (r := ⟨[insert e₁ C₁, insert e₂ C₂], insert (α • e₁ + β • e₂) (C₁ ∪ C₂)⟩)
      ⟨by simp, fun σ hσ => ?_⟩ (by simp [h₁, h₂])
    obtain ⟨f₁, hf₁, hσ₁⟩ := hσ (insert e₁ C₁) (by simp)
    obtain ⟨f₂, hf₂, hσ₂⟩ := hσ (insert e₂ C₂) (by simp)
    rcases Finset.mem_insert.1 hf₁ with rfl | hf₁
    · rcases Finset.mem_insert.1 hf₂ with rfl | hf₂
      · refine ⟨_, Finset.mem_insert_self _ _, ?_⟩
        rw [LinEq.Holds, LinEq.eval_add, LinEq.eval_smul, LinEq.eval_smul, hσ₁, hσ₂, mul_zero,
          mul_zero, add_zero]
      · exact ⟨f₂, Finset.mem_insert_of_mem (Finset.mem_union_right _ hf₂), hσ₂⟩
    · exact ⟨f₁, Finset.mem_insert_of_mem (Finset.mem_union_left _ hf₁), hσ₁⟩
  | @simplify ls C c hc _ hmem ih =>
    refine ih.step (r := ⟨[insert (LinEq.ofConst c) C], C⟩) ⟨by simp, fun σ hσ => ?_⟩
      (by simp [hmem])
    obtain ⟨f, hf, hσf⟩ := hσ (insert (LinEq.ofConst c) C) (by simp)
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact (hc (by simpa [LinEq.Holds] using hσf)).elim
    · exact ⟨f, hf, hσf⟩
  | @weaken ls C D _ hmem hsub ih =>
    refine ih.step (r := ⟨[C], D⟩) ⟨by simp, fun σ hσ => ?_⟩ (by simp [hmem])
    obtain ⟨f, hf, hσf⟩ := hσ C (by simp)
    exact ⟨f, hsub hf, hσf⟩
  | @scaleContract ls C e γ hγ _ hmem ih =>
    refine ih.step (r := ⟨[insert (γ • e) C], insert e C⟩) ⟨by simp, fun σ hσ => ?_⟩
      (by simp [hmem])
    obtain ⟨f, hf, hσf⟩ := hσ (insert (γ • e) C) (by simp)
    rcases Finset.mem_insert.1 hf with rfl | hf
    · rw [LinEq.Holds, LinEq.eval_smul] at hσf
      exact ⟨e, Finset.mem_insert_self _ _, hγ _ hσf⟩
    · exact ⟨f, Finset.mem_insert_of_mem hf, hσf⟩

/-- **Soundness of `Res(lin_R)`**: over every commutative ring `R`, any Boolean assignment
satisfying all hypotheses in `Γ` satisfies every line of a `Res(lin_R)` derivation. -/
theorem IsProof.holds {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    {Γ : Set (LinClause V R)} {ls : List (LinClause V R)} (h : IsProof Γ ls)
    {σ : V → Bool} (hσ : ∀ C ∈ Γ, C.Holds σ) : ∀ C ∈ ls, C.Holds σ :=
  h.lineProof.holds (Sem := fun C => C.Holds σ) hσ fun _ hr => hr.2 σ

theorem RefutableInSize.not_satisfiable {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    [Nontrivial R] {φ : CNF V} {s : ℕ} (h : RefutableInSize (R := R) (cnfToLinClauses φ) s) :
    ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨ls, hls, hbot, -⟩ := h
  have hΓ : ∀ C ∈ (cnfToLinClauses φ : Set (LinClause V R)), C.Holds σ := by
    rintro _ ⟨c, hc, rfl⟩
    rw [CNF.eval_eq_true_iff] at hσ
    exact (holds_clauseToLinClause_iff σ c).mpr (hσ c hc)
  obtain ⟨e, he, -⟩ := hls.holds hΓ ∅ hbot
  exact absurd he (Finset.notMem_empty e)

private theorem IsProof.append {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    {Γ : Set (LinClause V R)} {ls₁ ls₂ : List (LinClause V R)}
    (h1 : IsProof Γ ls₁) (h2 : IsProof Γ ls₂) : IsProof Γ (ls₁ ++ ls₂) := by
  induction h1 with
  | nil => exact h2
  | hyp _ hC ih => exact ih.hyp hC
  | boolAx v _ ih => exact ih.boolAx v
  | tautZero _ ih => exact ih.tautZero
  | linComb α β _ h1' h2' ih =>
    exact ih.linComb α β (List.mem_append_left _ h1') (List.mem_append_left _ h2')
  | simplify hc _ hmem ih => exact ih.simplify hc (List.mem_append_left _ hmem)
  | weaken _ hmem hsub ih => exact ih.weaken (List.mem_append_left _ hmem) hsub
  | scaleContract hγ _ hmem ih => exact ih.scaleContract hγ (List.mem_append_left _ hmem)

private theorem LinEq.lit_injective {V R : Type*} [CommRing R] [Nontrivial R]
    {w v : V} {b b' : Bool} (h : (LinEq.lit w b : LinEq V R) = LinEq.lit v b') :
    w = v ∧ b = b' := by
  have hcoeff := congrArg LinEq.coeff h
  have hconst := congrArg LinEq.const h
  have hvw : w = v := by
    have h1 : (Finsupp.single w (1 : R)) w = (Finsupp.single v (1 : R)) w := by
      have := congrFun (congrArg DFunLike.coe hcoeff) w
      cases b <;> cases b' <;> simpa [LinEq.lit] using this
    by_contra hne
    simp [Ne.symm hne] at h1
  have hbb : b = b' := by
    cases b <;> cases b' <;> simp [LinEq.lit] at hconst ⊢
  exact ⟨hvw, hbb⟩

/-- **Resolution simulation in `Res(lin_R)`** [RazTzameret2008]: every `s`-line Resolution
refutation of `φ` compiles into a `2 * s`-line `Res(lin_R)` refutation over any nontrivial
commutative ring `R`. -/
theorem toResLin_of_resolution {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    [Nontrivial R] {φ : CNF V} {s : ℕ} (h : φ.RefutableInSize s) :
    RefutableInSize (R := R) (cnfToLinClauses φ) (2 * s) := by
  obtain ⟨ls, hls, hbot, hlen⟩ := h
  have hsim : ∀ ls : List (Clause V), CNF.IsProof φ ls →
      ∃ ls' : List (LinClause V R),
        IsProof (cnfToLinClauses φ) ls' ∧
        (∀ c ∈ ls, clauseToLinClause (R := R) c ∈ ls') ∧ ls'.length ≤ 2 * ls.length := by
    intro ls hls
    induction hls with
    | nil => exact ⟨[], .nil, fun _ h => by { cases h }, le_rfl⟩
    | mem _ hc ih =>
      obtain ⟨ls', hls', hmem, hlen'⟩ := ih
      refine ⟨clauseToLinClause _ :: ls', hls'.hyp ⟨_, hc, rfl⟩, fun c hc' => ?_, ?_⟩
      · rcases List.mem_cons.mp hc' with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem c hm)
      · simp only [List.length_cons]
        omega
    | @resolvent ls₀ c₁ c₂ v _ hc₁ hc₂ hv₁ hv₂ ih =>
      obtain ⟨ls', hls', hmem, hlen'⟩ := ih
      let C₁ := (clauseToLinClause (R := R) c₁).erase (LinEq.lit v true)
      let C₂ := (clauseToLinClause (R := R) c₂).erase (LinEq.lit v false)
      have hv1 : LinEq.lit v true ∈ (clauseToLinClause (R := R) c₁) :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, true), hv₁, rfl⟩)
      have hv2 : LinEq.lit v false ∈ (clauseToLinClause (R := R) c₂) :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, false), hv₂, rfl⟩)
      have h1 : insert (LinEq.lit v true) C₁ ∈ ls' :=
        (Finset.insert_erase hv1).symm ▸ hmem c₁ hc₁
      have h2 : insert (LinEq.lit v false) C₂ ∈ ls' :=
        (Finset.insert_erase hv2).symm ▸ hmem c₂ hc₂
      have hcomb_eq : (1 : R) • (LinEq.lit v true : LinEq V R) +
          (-1 : R) • (LinEq.lit v false) = LinEq.ofConst (-1) := by
        ext x
        · simp [LinEq.lit, LinEq.ofConst]
        · simp [LinEq.lit, LinEq.ofConst]
      have hStep1 : IsProof (cnfToLinClauses φ)
          (insert (LinEq.ofConst (-1 : R)) (C₁ ∪ C₂) :: ls') := by
        simpa [hcomb_eq] using hls'.linComb (1 : R) (-1 : R) h1 h2
      have hne : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hStep2 : IsProof (cnfToLinClauses φ)
          ((C₁ ∪ C₂) :: insert (LinEq.ofConst (-1 : R)) (C₁ ∪ C₂) :: ls') :=
        hStep1.simplify hne List.mem_cons_self
      have hsub : C₁ ∪ C₂ = clauseToLinClause (R := R) (c₁.resolvent c₂ v) := by
        ext e
        simp only [C₁, C₂, Finset.mem_union, Finset.mem_erase, clauseToLinClause,
          List.mem_toFinset, List.mem_map, Clause.mem_resolvent]
        constructor
        · rintro (⟨hne', ⟨⟨w, b⟩, hw, rfl⟩⟩ | ⟨hne', ⟨⟨w, b⟩, hw, rfl⟩⟩)
          · exact ⟨(w, b), Or.inl ⟨hw, fun heq => hne' (congrArg (fun l => LinEq.lit l.1 l.2) heq)⟩,
              rfl⟩
          · exact ⟨(w, b), Or.inr ⟨hw, fun heq => hne' (congrArg (fun l => LinEq.lit l.1 l.2) heq)⟩,
              rfl⟩
        · rintro ⟨⟨w, b⟩, (⟨hw, hne'⟩ | ⟨hw, hne'⟩), rfl⟩
          · exact Or.inl ⟨fun heq => hne' (Prod.ext (LinEq.lit_injective heq).1
              (LinEq.lit_injective heq).2), ⟨(w, b), hw, rfl⟩⟩
          · exact Or.inr ⟨fun heq => hne' (Prod.ext (LinEq.lit_injective heq).1
              (LinEq.lit_injective heq).2), ⟨(w, b), hw, rfl⟩⟩
      rw [hsub] at hStep2
      refine ⟨_, hStep2, fun c hc => ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem c hm))
      · simp only [List.length_cons]
        omega
  obtain ⟨ls', hls', hmem, hlen'⟩ := hsim ls hls
  refine ⟨ls', hls', ?_, hlen'.trans (Nat.mul_le_mul_left 2 hlen)⟩
  simpa [clauseToLinClause] using hmem [] hbot

/-! ### Part 2: Polynomial-size `Res(⊕)` refutations of Tseitin formulas -/

section ResXorTseitin

/-- Linear equation `∑_{e ∈ S} x_e + (if b then 1 else 0) = 0` over `ZMod 2`. -/
private noncomputable def parityLinEq {E : Type*} (S : Finset E) (b : Bool) :
    LinEq E (ZMod 2) :=
  ⟨∑ e ∈ S, Finsupp.single e 1, if b then 1 else 0⟩

private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private theorem parityLinEq_insert {E : Type*} [DecidableEq E] {a : E} {S : Finset E} (ha : a ∉ S)
    (b : Bool) :
    (1 : ZMod 2) • LinEq.lit a false + (1 : ZMod 2) • parityLinEq S b =
      parityLinEq (insert a S) b := by
  ext e
  · simp [parityLinEq, LinEq.lit, Finset.sum_insert ha]
  · simp [parityLinEq, LinEq.lit]

private theorem parityLinEq_insert_true {E : Type*} [DecidableEq E] {a : E} {S : Finset E}
    (ha : a ∉ S) (b : Bool) :
    (1 : ZMod 2) • LinEq.lit a true + (1 : ZMod 2) • parityLinEq S (!b) =
      parityLinEq (insert a S) b := by
  ext e
  · simp [parityLinEq, LinEq.lit, Finset.sum_insert ha]
  · cases b
    · change (1 : ZMod 2) * (-1) + (1 : ZMod 2) * 1 = 0; decide
    · change (1 : ZMod 2) * (-1) + (1 : ZMod 2) * 0 = 1; decide

private theorem clauseToLinClause_exclude_congr {E R : Type*} [DecidableEq E] [CommRing R]
    [DecidableEq R] (S : Finset E) {f g : E → Bool} (hfg : ∀ x ∈ S, f x = g x) :
    clauseToLinClause (R := R) (Clause.exclude S f) =
      clauseToLinClause (R := R) (Clause.exclude S g) := by
  ext e
  simp only [clauseToLinClause, List.mem_toFinset, List.mem_map, Clause.mem_exclude]
  constructor <;> rintro ⟨⟨w, p⟩, ⟨hw, hp⟩, rfl⟩
  · exact ⟨(w, p), ⟨hw, by simpa [hfg w hw] using hp⟩, rfl⟩
  · exact ⟨(w, p), ⟨hw, by simpa [← hfg w hw] using hp⟩, rfl⟩

private theorem insert_lit_union_exclude {E : Type*} [DecidableEq E] {a : E} {S : Finset E}
    (f : E → Bool) (K : LinClause E (ZMod 2)) :
    insert (LinEq.lit a (!f a)) K ∪ clauseToLinClause (Clause.exclude S f) =
      K ∪ clauseToLinClause (Clause.exclude (insert a S) f) := by
  ext e
  simp only [Finset.mem_union, Finset.mem_insert, clauseToLinClause, List.mem_toFinset,
    List.mem_map, Clause.mem_exclude]
  constructor
  · rintro ((rfl | heK) | ⟨⟨w, p⟩, ⟨hw, hp⟩, rfl⟩)
    · exact Or.inr ⟨(a, !f a), ⟨Or.inl rfl, rfl⟩, rfl⟩
    · exact Or.inl heK
    · exact Or.inr ⟨(w, p), ⟨Or.inr hw, hp⟩, rfl⟩
  · rintro (heK | ⟨⟨w, p⟩, ⟨hw, hp⟩, rfl⟩)
    · exact Or.inl (Or.inr heK)
    · rcases hw with hwa | hwS
      · dsimp only at hwa hp
        subst hwa
        exact Or.inl (Or.inl (by simp [hp]))
      · exact Or.inr ⟨(w, p), ⟨hwS, hp⟩, rfl⟩

private theorem isProof_linComb_absorb {E : Type*} [DecidableEq E]
    {Γ : Set (LinClause E (ZMod 2))} {ls : List (LinClause E (ZMod 2))}
    {p q r c : LinEq E (ZMod 2)} {K : LinClause E (ZMod 2)} (hls : IsProof Γ ls)
    (h1 : insert p ({c} : LinClause E (ZMod 2)) ∈ ls)
    (h2 : insert q (insert c K) ∈ ls) (heq : (1 : ZMod 2) • p + (1 : ZMod 2) • q = r) :
    IsProof Γ (insert r (insert c K) :: ls) := by
  have h := hls.linComb (1 : ZMod 2) (1 : ZMod 2) h1 h2
  rw [heq] at h
  have hu : ({c} : LinClause E (ZMod 2)) ∪ insert c K = insert c K := by
    ext e
    simp
  rwa [hu] at h

private theorem linEqXorSymbols_zero {E : Type*} :
    linEqXorSymbols (0 : LinEq E (ZMod 2)) = 1 := by
  simp [linEqXorSymbols]

private theorem linEqXorSymbols_ofConst {E : Type*} (c : ZMod 2) :
    linEqXorSymbols (LinEq.ofConst c : LinEq E (ZMod 2)) = 1 := by
  simp [linEqXorSymbols, LinEq.ofConst]

private theorem linEqXorSymbols_lit {E : Type*} (e : E) (b : Bool) :
    linEqXorSymbols (LinEq.lit e b : LinEq E (ZMod 2)) = 2 := by
  cases b <;> simp [linEqXorSymbols, LinEq.lit]

private theorem support_finset_sum_subset {ι E : Type*} [DecidableEq E] (s : Finset ι)
    (f : ι → E →₀ ZMod 2) :
    (∑ i ∈ s, f i).support ⊆ s.biUnion fun i => (f i).support := by
  intro x hx
  by_contra hnot
  rw [Finsupp.mem_support_iff, sum_apply] at hx
  refine hx (Finset.sum_eq_zero fun i hi => ?_)
  by_contra hne
  exact hnot (Finset.mem_biUnion.mpr ⟨i, hi, Finsupp.mem_support_iff.mpr hne⟩)

private theorem support_sum_single_subset {E : Type*} (S : Finset E) :
    (∑ e ∈ S, Finsupp.single e (1 : ZMod 2)).support ⊆ S := by
  classical
  intro x hx
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp (support_finset_sum_subset S _ hx)
  have : x = e := Finset.mem_singleton.mp (Finsupp.support_single_subset hxe)
  exact this ▸ he

private theorem linEqXorSymbols_parityLinEq_le {E : Type*}
    (S : Finset E) (b : Bool) :
    linEqXorSymbols (parityLinEq S b) ≤ 1 + S.card := by
  unfold linEqXorSymbols parityLinEq
  exact Nat.add_le_add_left (Finset.card_le_card (support_sum_single_subset S)) 1

private theorem linClauseXorSymbols_insert_le {E : Type*} [DecidableEq E]
    (e : LinEq E (ZMod 2)) (C : LinClause E (ZMod 2)) :
    linClauseXorSymbols (insert e C) ≤ linEqXorSymbols e + linClauseXorSymbols C := by
  unfold linClauseXorSymbols
  by_cases h : e ∈ C
  · rw [Finset.insert_eq_of_mem h]; omega
  · rw [Finset.sum_insert h]; omega

private theorem linClauseXorSymbols_boolAxiom_le {E : Type*} [DecidableEq E] (a : E) :
    linClauseXorSymbols (boolAxiom a : LinClause E (ZMod 2)) ≤ 5 := by
  unfold boolAxiom
  have h1 := linClauseXorSymbols_insert_le (LinEq.lit a false) {LinEq.lit a true}
  have h2 : linClauseXorSymbols ({LinEq.lit a true} : LinClause E (ZMod 2)) = 3 := by
    simp [linClauseXorSymbols, linEqXorSymbols_lit]
  rw [linEqXorSymbols_lit, h2] at h1
  omega

private theorem linClauseXorSymbols_le_of_le_two {E : Type*}
    {K : LinClause E (ZMod 2)} (hK : ∀ e ∈ K, linEqXorSymbols e ≤ 2) :
    linClauseXorSymbols K ≤ 1 + 2 * K.card := by
  unfold linClauseXorSymbols
  have hsum : ∑ e ∈ K, linEqXorSymbols e ≤ ∑ _e ∈ K, 2 := Finset.sum_le_sum hK
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  omega

private theorem proofXorSymbols_le_length_mul {E : Type*}
    {ls : List (LinClause E (ZMod 2))} {B : ℕ}
    (hB : ∀ C ∈ ls, linClauseXorSymbols C ≤ B) :
    proofXorSymbols ls ≤ ls.length * B := by
  induction ls with
  | nil => simp [proofXorSymbols]
  | cons C ls ih =>
    have h1 := hB C List.mem_cons_self
    have h2 := ih fun D hD => hB D (List.mem_cons_of_mem _ hD)
    simp only [proofXorSymbols, List.map_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul] at h2 ⊢
    omega

private theorem resXor_parityOnEq_step {E : Type*} [DecidableEq E]
    {Γ : Set (LinClause E (ZMod 2))} {a : E} {S : Finset E} (ha : a ∉ S)
    (b : Bool) (K : LinClause E (ZMod 2)) {ls₀ ls₁ : List (LinClause E (ZMod 2))}
    (hKsz : ∀ e ∈ K, linEqXorSymbols e ≤ 2)
    (hls₀ : IsProof Γ ls₀) (hls₁ : IsProof Γ ls₁)
    (hm₀ : insert (parityLinEq S b) (insert (LinEq.lit a true) K) ∈ ls₀)
    (hm₁ : insert (parityLinEq S (!b)) (insert (LinEq.lit a false) K) ∈ ls₁)
    (hsz₀ : ∀ C ∈ ls₀, linClauseXorSymbols C ≤ 2 * (S.card + K.card + 1) + 5)
    (hsz₁ : ∀ C ∈ ls₁, linClauseXorSymbols C ≤ 2 * (S.card + K.card + 1) + 5) :
    ∃ ls : List (LinClause E (ZMod 2)),
      IsProof Γ ls ∧ insert (parityLinEq (insert a S) b) K ∈ ls ∧
      ls.length = ls₀.length + ls₁.length + 5 ∧
      ∀ C ∈ ls, linClauseXorSymbols C ≤ 2 * ((insert a S).card + K.card) + 5 := by
  let K₀ := insert (LinEq.lit a true) K
  let K₁ := insert (LinEq.lit a false) K
  let lsBase := boolAxiom a :: (ls₀ ++ ls₁)
  have hBase : IsProof Γ lsBase := (hls₀.append hls₁).boolAx a
  have hB_mem : insert (LinEq.lit a false) {LinEq.lit a true} ∈ lsBase := List.mem_cons_self
  have h0_mem : insert (parityLinEq S b) K₀ ∈ lsBase :=
    List.mem_cons_of_mem _ (List.mem_append_left _ hm₀)
  have hStep0 : IsProof Γ (insert (parityLinEq (insert a S) b) K₀ :: lsBase) :=
    isProof_linComb_absorb hBase hB_mem h0_mem (parityLinEq_insert ha b)
  have hB_mem' :
      insert (LinEq.lit a true : LinEq E (ZMod 2)) ({LinEq.lit a false} : LinClause E (ZMod 2)) ∈
      insert (parityLinEq (insert a S) b) K₀ :: lsBase := by
    have hcomm :
        insert (LinEq.lit a true : LinEq E (ZMod 2))
          ({LinEq.lit a false} : LinClause E (ZMod 2)) =
          boolAxiom a := by
      ext e
      simp [boolAxiom, or_comm]
    rw [hcomm]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have h1_mem : insert (parityLinEq S (!b)) K₁ ∈
      insert (parityLinEq (insert a S) b) K₀ :: lsBase :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hm₁))
  have hStep1 : IsProof Γ (insert (parityLinEq (insert a S) b) K₁ ::
      insert (parityLinEq (insert a S) b) K₀ :: lsBase) :=
    isProof_linComb_absorb hStep0 hB_mem' h1_mem (parityLinEq_insert_true ha b)
  let P := parityLinEq (insert a S) b
  have hP0 : insert (LinEq.lit a true) (insert P K) ∈
      insert P K₁ :: insert P K₀ :: lsBase := by
    have heq : insert (LinEq.lit a true) (insert P K) = insert P K₀ := by
      ext e
      simp [K₀, or_left_comm]
    rw [heq]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have hP1 : insert (LinEq.lit a false) (insert P K) ∈
      insert P K₁ :: insert P K₀ :: lsBase := by
    have heq : insert (LinEq.lit a false) (insert P K) = insert P K₁ := by
      ext e
      simp [K₁, or_left_comm]
    rw [heq]
    exact List.mem_cons_self
  have hSumLit : (1 : ZMod 2) • (LinEq.lit a true : LinEq E (ZMod 2)) +
      (1 : ZMod 2) • (LinEq.lit a false) = LinEq.ofConst 1 := by
    ext e
    · simp [LinEq.lit, LinEq.ofConst, CharTwo.add_self_eq_zero]
    · simp [LinEq.lit, LinEq.ofConst]
  have hStep2 : IsProof Γ (insert (LinEq.ofConst (1 : ZMod 2)) (insert P K) ::
      insert P K₁ :: insert P K₀ :: lsBase) := by
    have h := hStep1.linComb (1 : ZMod 2) (1 : ZMod 2) hP0 hP1
    simpa [hSumLit] using h
  refine ⟨_, hStep2.simplify zmod2_one_ne_zero List.mem_cons_self, List.mem_cons_self, ?_, ?_⟩
  · simp only [lsBase, List.length_cons, List.length_append]
  · intro C hC
    have hP_sz : linEqXorSymbols P ≤ 1 + (insert a S).card :=
      linEqXorSymbols_parityLinEq_le (insert a S) b
    have hK_sz : linClauseXorSymbols K ≤ 1 + 2 * K.card := linClauseXorSymbols_le_of_le_two hKsz
    have hcard_ins : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    have hPK_sz : linClauseXorSymbols (insert P K) ≤ 2 + (insert a S).card + 2 * K.card := by
      have := linClauseXorSymbols_insert_le P K; omega
    simp only [lsBase, List.mem_cons, List.mem_append] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | h0 | h1
    · omega
    · have := linClauseXorSymbols_insert_le (LinEq.ofConst (1 : ZMod 2)) (insert P K)
      rw [linEqXorSymbols_ofConst] at this; omega
    · have h1 := linClauseXorSymbols_insert_le P K₁
      have h2 := linClauseXorSymbols_insert_le (LinEq.lit a false) K
      rw [linEqXorSymbols_lit] at h2; dsimp only [K₁] at h1 ⊢; omega
    · have h1 := linClauseXorSymbols_insert_le P K₀
      have h2 := linClauseXorSymbols_insert_le (LinEq.lit a true) K
      rw [linEqXorSymbols_lit] at h2; dsimp only [K₀] at h1 ⊢; omega
    · exact (linClauseXorSymbols_boolAxiom_le a).trans (by omega)
    · exact (hsz₀ C h0).trans (by rw [hcard_ins]; omega)
    · exact (hsz₁ C h1).trans (by rw [hcard_ins]; omega)

/-- From any context `K` (of width-2 literal equations) and a `Res(⊕)` derivation where every wrong
assignment `τ` on `S` yields `K ∪ (Clause.exclude S τ).toLinClause ∈ Γ`, derive
`insert (parityLinEq S b) K` in at most `7 * 2 ^ S.card - 5` lines, with every clause having
symbol count at most `2 * (S.card + K.card) + 5`. -/
private theorem resXor_derive_parityOnEq {E : Type*} [DecidableEq E]
    (Γ : Set (LinClause E (ZMod 2))) (S : Finset E) :
    ∀ (b : Bool) (K : LinClause E (ZMod 2)),
      (∀ e ∈ K, linEqXorSymbols e ≤ 2) →
      (∀ A ⊆ S, parityOn S (fun i => decide (i ∈ A)) ≠ b →
        K ∪ clauseToLinClause (Clause.exclude S fun i => decide (i ∈ A)) ∈ Γ) →
      ∃ ls : List (LinClause E (ZMod 2)),
        IsProof Γ ls ∧ insert (parityLinEq S b) K ∈ ls ∧ ls.length ≤ 7 * 2 ^ S.card - 5 ∧
        ∀ C ∈ ls, linClauseXorSymbols C ≤ 2 * (S.card + K.card) + 5 := by
  induction S using Finset.induction_on with
  | empty =>
    intro b K hKsz hK
    have hKb := linClauseXorSymbols_le_of_le_two hKsz
    cases b
    · have hz : parityLinEq (∅ : Finset E) false = 0 := by ext <;> simp [parityLinEq]
      refine ⟨[insert (0 : LinEq E (ZMod 2)) K, {(0 : LinEq E (ZMod 2))}],
        (IsProof.nil.tautZero).weaken List.mem_cons_self
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)),
        by rw [hz]; exact List.mem_cons_self, by simp, ?_⟩
      intro C hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · have h1 := linClauseXorSymbols_insert_le (0 : LinEq E (ZMod 2)) K
        rw [linEqXorSymbols_zero] at h1; simp only [Finset.card_empty, zero_add]; omega
      · simp [linClauseXorSymbols, linEqXorSymbols_zero]
    · have hmem : K ∈ Γ := by
        have h1 := hK ∅ (Finset.empty_subset _) (by simp [parityOn])
        simpa [clauseToLinClause, Clause.exclude] using h1
      refine ⟨[insert (parityLinEq ∅ true) K, K],
        (IsProof.nil.hyp hmem).weaken List.mem_cons_self (Finset.subset_insert _ _),
        List.mem_cons_self, by simp, ?_⟩
      intro C hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · have h1 := linClauseXorSymbols_insert_le (parityLinEq (∅ : Finset E) true) K
        have h2 := linEqXorSymbols_parityLinEq_le (∅ : Finset E) true
        simp only [Finset.card_empty, zero_add] at h2 ⊢; omega
      · simp only [Finset.card_empty, zero_add]; omega
  | @insert a S ha ih =>
    intro b K hKsz hK
    have hK₀ : ∀ A ⊆ S, parityOn S (fun i => decide (i ∈ A)) ≠ b →
        insert (LinEq.lit a true) K ∪
          clauseToLinClause (Clause.exclude S fun i => decide (i ∈ A)) ∈ Γ := by
      intro A hAS hpar
      have haA : a ∉ A := fun h => ha (hAS h)
      have hpar' : parityOn (insert a S) (fun i => decide (i ∈ A)) ≠ b := by
        rw [parityOn_insert ha]
        simp [haA, hpar]
      have hmem := hK A (hAS.trans (Finset.subset_insert a S)) hpar'
      have heq := insert_lit_union_exclude (a := a) (S := S) (fun i => decide (i ∈ A)) K
      rw [← heq] at hmem
      simpa [haA] using hmem
    have hK₁ : ∀ A ⊆ S, parityOn S (fun i => decide (i ∈ A)) ≠ !b →
        insert (LinEq.lit a false) K ∪
          clauseToLinClause (Clause.exclude S fun i => decide (i ∈ A)) ∈ Γ := by
      intro A hAS hpar
      have hfg : ∀ i ∈ S, decide (i ∈ insert a A) = decide (i ∈ A) := fun i hi => by
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp [hia]
      have hpar' : parityOn (insert a S) (fun i => decide (i ∈ insert a A)) ≠ b := by
        rw [parityOn_insert ha, parityOn_congr hfg]
        simp only [Finset.mem_insert_self, decide_true, Bool.true_xor]
        cases b <;> cases h : parityOn S (fun i => decide (i ∈ A)) <;> simp_all
      have hmem := hK (insert a A) (Finset.insert_subset_insert a hAS) hpar'
      have hcongr := clauseToLinClause_exclude_congr (R := ZMod 2) S hfg
      have heq := insert_lit_union_exclude (a := a) (S := S) (fun i => decide (i ∈ insert a A)) K
      rw [← heq, hcongr] at hmem
      simpa using hmem
    have hKsz_ins : ∀ pol : Bool, ∀ e ∈ insert (LinEq.lit a pol : LinEq E (ZMod 2)) K,
        linEqXorSymbols e ≤ 2 := fun pol e he => by
      rcases Finset.mem_insert.mp he with rfl | heK
      · rw [linEqXorSymbols_lit]
      · exact hKsz e heK
    obtain ⟨ls₀, hls₀, hm₀, hlen₀, hsz₀⟩ :=
      ih b (insert (LinEq.lit a true) K) (hKsz_ins true) hK₀
    obtain ⟨ls₁, hls₁, hm₁, hlen₁, hsz₁⟩ :=
      ih (!b) (insert (LinEq.lit a false) K) (hKsz_ins false) hK₁
    have hsz₀' : ∀ C ∈ ls₀, linClauseXorSymbols C ≤ 2 * (S.card + K.card + 1) + 5 := fun C hC =>
      (hsz₀ C hC).trans (by have := Finset.card_insert_le (LinEq.lit a true) K; omega)
    have hsz₁' : ∀ C ∈ ls₁, linClauseXorSymbols C ≤ 2 * (S.card + K.card + 1) + 5 := fun C hC =>
      (hsz₁ C hC).trans (by have := Finset.card_insert_le (LinEq.lit a false) K; omega)
    obtain ⟨ls, hls, hm, hlen, hsz⟩ :=
      resXor_parityOnEq_step ha b K hKsz hls₀ hls₁ hm₀ hm₁ hsz₀' hsz₁'
    refine ⟨ls, hls, hm, ?_, hsz⟩
    have hpos : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
    rw [hlen, Finset.card_insert_of_notMem ha, pow_succ]
    omega

private theorem sum_incidence_eq_ofConst_one {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (ends : E → Sym2 V) (χ : V → Bool)
    (hodd : parityOn (Finset.univ : Finset V) χ = true) :
    (⟨∑ v : V, ∑ e ∈ Multigraph.incidence ends v, Finsupp.single e (1 : ZMod 2),
      ∑ v : V, if χ v then (1 : ZMod 2) else 0⟩ : LinEq E (ZMod 2)) =
      LinEq.ofConst (1 : ZMod 2) := by
  classical
  ext e
  · simp only [LinEq.ofConst, zero_apply]
    rw [sum_apply]
    have hswap : ∑ v : V, (∑ e' ∈ Multigraph.incidence ends v, Finsupp.single e' (1 : ZMod 2)) e =
        ∑ v ∈ Finset.univ.filter (fun v => e ∈ Multigraph.incidence ends v), (1 : ZMod 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [sum_apply]
      by_cases he : e ∈ Multigraph.incidence ends v
      · rw [ite_eq_left he, Finset.sum_eq_single e]
        · simp
        · intro e' _ hne; simp [hne]
        · intro hnot; exact absurd he hnot
      · rw [ite_eq_right he, Finset.sum_eq_zero]
        intro e' he'
        have hne : e' ≠ e := fun h => he (h ▸ he')
        simp [hne]
    rw [hswap, Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases hnd : ends e with ⟨u, w⟩
    by_cases huw : u = w
    · subst huw
      have hemp : Finset.univ.filter (fun v => e ∈ Multigraph.incidence ends v) = ∅ := by
        ext v; simp [Multigraph.mem_incidence, hnd]
      rw [hemp]; simp
    · have hpair : Finset.univ.filter (fun v => e ∈ Multigraph.incidence ends v) = {u, w} := by
        ext v; simp [Multigraph.mem_incidence, hnd, Sym2.mem_iff, huw]
      rw [hpair, Finset.card_pair huw]
      decide
  · simp only [LinEq.ofConst]
    have hpar_zmod : ∀ T : Finset V,
        (∑ v ∈ T, if χ v then (1 : ZMod 2) else 0) = if parityOn T χ then 1 else 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [parityOn]
      | @insert v T hv ihT =>
        rw [Finset.sum_insert hv, ihT, parityOn_insert hv]
        cases χ v <;> cases parityOn T χ <;> decide
    rw [hpar_zmod, hodd]; rfl

/-- **Symbol bound for odd-charge Tseitin in `Res(⊕)`, polynomial for fixed degree**
(cf. [PartTzameret2020] Theorem 16 for the stronger
tree-like mod-`p` upper bound and [ItsyksonSokolov2020] for semantic-weakening `Res(⊕)`): for any
multigraph `ends : E → Sym2 V` with max incidence degree at most `Δ` and odd total charge `χ`,
`Res(⊕)` refutes `CNF.tseitinFormula ends χ` in total symbol count (`proofXorSymbols`) at
most `(|V| * (7 * 2 ^ Δ + 2) + 2) * ((|V| + 2) * Δ + 5)`. -/
theorem refutableInSymbols_resXor_tseitin {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) (χ : V → Bool) {Δ : ℕ}
    (hdeg : ∀ v : V, (Multigraph.incidence ends v).card ≤ Δ)
    (hodd : parityOn (Finset.univ : Finset V) χ = true) :
    ResXorRefutableInSymbols (CNF.tseitinFormula ends χ)
      ((Fintype.card V * (7 * 2 ^ Δ + 2) + 2) * ((Fintype.card V + 2) * Δ + 5)) := by
  let Γ : Set (LinClause E (ZMod 2)) := cnfToLinClauses (CNF.tseitinFormula ends χ)
  let B : ℕ := (Fintype.card V + 2) * Δ + 5
  have hVert : ∀ v : V, ∃ ls : List (LinClause E (ZMod 2)),
      IsProof Γ ls ∧ {parityLinEq (Multigraph.incidence ends v) (χ v)} ∈ ls ∧
      ls.length ≤ 7 * 2 ^ Δ ∧ ∀ C ∈ ls, linClauseXorSymbols C ≤ B := by
    intro v
    obtain ⟨ls, hls, hm, hlen, hsz⟩ := resXor_derive_parityOnEq Γ (Multigraph.incidence ends v)
      (χ v) ∅ (fun _ h => nomatch h) fun A hA hpar => by
        refine ⟨Clause.exclude (Multigraph.incidence ends v) fun i => decide (i ∈ A), ?_, by simp⟩
        rw [CNF.tseitinFormula, List.mem_flatMap]
        refine ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), ?_⟩
        rw [CNF.parityOnEq, List.mem_map]
        exact ⟨A, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hpar⟩),
          rfl⟩
    refine ⟨ls, hls, by simpa using hm,
      (hlen.trans (Nat.sub_le _ _)).trans
        (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by omega) (hdeg v))),
      fun C hC => (hsz C hC).trans ?_⟩
    have hv := hdeg v
    simp only [Finset.card_empty, add_zero, B]
    nlinarith
  let sumEq (S : Finset V) : LinEq E (ZMod 2) :=
    ⟨∑ v ∈ S, ∑ e ∈ Multigraph.incidence ends v, Finsupp.single e 1,
      ∑ v ∈ S, if χ v then (1 : ZMod 2) else 0⟩
  have hSumEqSz : ∀ S : Finset V, linEqXorSymbols (sumEq S) ≤ 1 + Fintype.card V * Δ := fun S => by
    unfold linEqXorSymbols sumEq
    have hsub :
        (∑ v ∈ S, ∑ e ∈ Multigraph.incidence ends v, Finsupp.single e (1 : ZMod 2)).support ⊆
          S.biUnion (Multigraph.incidence ends) := by
      intro x hx
      obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp (support_finset_sum_subset S _ hx)
      exact Finset.mem_biUnion.mpr ⟨v, hv, support_sum_single_subset _ hxv⟩
    have hcard : (S.biUnion (Multigraph.incidence ends)).card ≤ Fintype.card V * Δ := by
      calc (S.biUnion (Multigraph.incidence ends)).card
          ≤ ∑ v ∈ S, (Multigraph.incidence ends v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ S, Δ := Finset.sum_le_sum fun v _ => hdeg v
        _ = S.card * Δ := by simp
        _ ≤ Fintype.card V * Δ := Nat.mul_le_mul_right Δ (Finset.card_le_univ S)
    exact Nat.add_le_add_left ((Finset.card_le_card hsub).trans hcard) 1
  have hFold : ∀ S : Finset V, ∃ ls : List (LinClause E (ZMod 2)),
      IsProof Γ ls ∧ {sumEq S} ∈ ls ∧ ls.length ≤ S.card * (7 * 2 ^ Δ + 2) + 1 ∧
      ∀ C ∈ ls, linClauseXorSymbols C ≤ B := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨[{(0 : LinEq E (ZMod 2))}], IsProof.nil.tautZero, ?_, by simp, ?_⟩
      · have : sumEq ∅ = 0 := by ext <;> simp [sumEq]
        rw [this]; exact List.mem_cons_self
      · intro C hC
        simp only [List.mem_singleton] at hC; subst hC
        simp only [linClauseXorSymbols, Finset.sum_singleton, linEqXorSymbols_zero, B]; omega
    | @insert v S hv ih =>
      obtain ⟨lsS, hlsS, hmS, hlenS, hszS⟩ := ih
      obtain ⟨lsV, hlsV, hmV, hlenV, hszV⟩ := hVert v
      have hApp := hlsS.append hlsV
      have hSumEq : (1 : ZMod 2) • parityLinEq (Multigraph.incidence ends v) (χ v) +
          (1 : ZMod 2) • sumEq S = sumEq (insert v S) := by
        ext e <;> simp [parityLinEq, sumEq, Finset.sum_insert hv]
      have hComb := hApp.linComb (1 : ZMod 2) (1 : ZMod 2)
        (C₁ := ∅) (C₂ := ∅) (List.mem_append_right _ hmV) (List.mem_append_left _ hmS)
      rw [hSumEq, Finset.union_empty] at hComb
      refine ⟨_, hComb, List.mem_cons_self, ?_, ?_⟩
      · rw [List.length_cons, List.length_append, Finset.card_insert_of_notMem hv, Nat.succ_mul]
        omega
      · intro C hC
        simp only [List.mem_cons, List.mem_append] at hC
        rcases hC with rfl | hS | hV
        · simp only [linClauseXorSymbols, Finset.sum_insert (Finset.notMem_empty _),
            Finset.sum_empty, add_zero, B]
          have := hSumEqSz (insert v S); nlinarith
        · exact hszS C hS
        · exact hszV C hV
  obtain ⟨lsAll, hlsAll, hmAll, hlenAll, hszAll⟩ := hFold Finset.univ
  have hFinalEq : sumEq Finset.univ = LinEq.ofConst (1 : ZMod 2) :=
    sum_incidence_eq_ofConst_one ends χ hodd
  rw [hFinalEq] at hmAll
  have hRef := hlsAll.simplify zmod2_one_ne_zero (C := ∅) (by simpa using hmAll)
  refine ⟨∅ :: lsAll, hRef, List.mem_cons_self, ?_⟩
  have hszRef : ∀ C ∈ (∅ : LinClause E (ZMod 2)) :: lsAll, linClauseXorSymbols C ≤ B := by
    intro C hC
    rcases List.mem_cons.mp hC with rfl | hC'
    · simp only [linClauseXorSymbols, Finset.sum_empty, add_zero, B]; omega
    · exact hszAll C hC'
  have hlenRef : ((∅ : LinClause E (ZMod 2)) :: lsAll).length ≤
      Fintype.card V * (7 * 2 ^ Δ + 2) + 2 := by
    simp only [List.length_cons, Finset.card_univ] at hlenAll ⊢; omega
  exact (proofXorSymbols_le_length_mul hszRef).trans (Nat.mul_le_mul_right B hlenRef)

/-- **Polynomial symbol-count `Res(⊕)` refutation of the 3-CNF subdivided grid Tseitin
family `grid3TseitinCNF n`** (in `proofXorSymbols`, vs. stretched-exponential
`AC⁰`-Frege lower bound in `BoundedDepthTseitin.lean`). -/
theorem refutableInSymbols_resXor_grid3Tseitin (n : ℕ) :
    ResXorRefutableInSymbols (Tseitin.grid3TseitinCNF n)
      ((2 * (2 * n + 1) ^ 2 * 58 + 2) * ((2 * (2 * n + 1) ^ 2 + 2) * 3 + 5)) := by
  have h := refutableInSymbols_resXor_tseitin
    (Tseitin.grid3Ends (2 * n + 1)) (Tseitin.grid3Charge n) (Δ := 3)
    (fun v => Tseitin.card_incidence_grid3Ends_le (2 * n + 1) v)
    (Tseitin.parityOn_grid3Charge n)
  obtain ⟨ls, hls, hbot, hsz⟩ := h
  refine ⟨ls, hls, hbot, hsz.trans ?_⟩
  have hcard : Fintype.card (Fin (2 * n + 1) × Fin (2 * n + 1) × Bool) =
      2 * (2 * n + 1) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  rw [hcard]
  norm_num

/-- **Unconditional superpolynomial separation `AC⁰-Frege ⊉ Res(⊕)` on a 3-CNF Tseitin family**,
from the stretched-exponential `Frege.exists_two_pow_le_symbolSize_of_grid3Tseitin_refutation`
([BenSasson2002]): for every fixed alternation depth `d`,
no `PolynomiallyBounded` function simulates symbol-count `Res(⊕)`
(`ResXorRefutableInSymbols`) in depth-`d` Hilbert `Frege` (`Frege.proofSize`) on the 3-CNF family
`Tseitin.grid3TseitinCNF n`. -/
theorem not_exists_polynomiallyBounded_bdFrege_simulates_resXor_3cnf (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      ResXorRefutableInSymbols (Tseitin.grid3TseitinCNF n) s →
      ∃ L' : List (Frege.Formula (Tseitin.Grid3Edge (2 * n + 1))),
        Frege.IsProof ((Tseitin.grid3TseitinCNF n).map Clause.toFormula) L' ∧
        (⊥ : Frege.Formula _) ∈ L' ∧ (∀ φ ∈ L', φ.altDepth ≤ d) ∧ Frege.proofSize L' ≤ f s := by
  rintro ⟨f, hf, hsim⟩
  obtain ⟨K₀, hK₀⟩ := Frege.exists_two_pow_le_symbolSize_of_grid3Tseitin_refutation
  obtain ⟨n_lb, hn_lb⟩ := hK₀ d
  let m : ℕ := 2 * 4 ^ (d + K₀)
  have hm_pos : 0 < m := by positivity
  have hp : PolynomiallyBounded fun s =>
      (2 * (2 * (512 * s) ^ m + 1) ^ 2 * 58 + 2) *
        ((2 * (2 * (512 * s) ^ m + 1) ^ 2 + 2) * 3 + 5) := by
    have hpow : PolynomiallyBounded fun s => (512 * s) ^ m := by fun_prop
    fun_prop
  obtain ⟨s, hs_lt, hs_ge⟩ :=
    ((hf.comp hp).eventually_lt_two_pow.and (Filter.eventually_ge_atTop (max n_lb 1))).exists
  let N : ℕ := (512 * s) ^ m
  have hN_lb : n_lb ≤ N := by
    have h1 : n_lb ≤ 512 * s := by omega
    calc n_lb ≤ 512 * s := h1
      _ = (512 * s) ^ 1 := (pow_one _).symm
      _ ≤ (512 * s) ^ m := Nat.pow_le_pow_right (by omega) hm_pos
  obtain ⟨L', hL', hbot', hdep', hsz'⟩ := hsim N _ (refutableInSymbols_resXor_grid3Tseitin N)
  have h1 := hn_lb N hN_lb L' hL' hbot' hdep'
  have hrpow : (N : ℝ) ^ (1 / (2 * 4 ^ (d + K₀) : ℝ)) = ((512 * s : ℕ) : ℝ) := by
    have hm_cast : (m : ℝ) = (2 * 4 ^ (d + K₀) : ℝ) := by push_cast [m]; rfl
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rw [← hm_cast]
    simp only [N, Nat.cast_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hm_ne, Real.rpow_one]
  rw [hrpow, Nat.floor_natCast, Nat.mul_div_cancel_left _ (by decide : 0 < 512)] at h1
  exact absurd (h1.trans hsz') (not_le_of_gt hs_lt)

/-- **Superpolynomial separation `Resolution ⊊ Res(⊕)`**, from the `exp (n / (960 * 36000 ^ 2))`
Resolution lower bound on `n`-vertex expanders (`Tseitin.exp_div_le_of_refutableInSize`)
([Urquhart1987]; [BenSassonWigderson2001]):
`Res(⊕)` uses ≤ 2 lines per Resolution line (`toResLin_of_resolution`) and refutes bounded-degree
expander Tseitin formulas in quadratic symbol count (`refutableInSymbols_resXor_tseitin`),
whereas canonical Resolution requires exponential line count—no `PolynomiallyBounded` function
simulates symbol-count `Res(⊕)` (`ResXorRefutableInSymbols`) in Resolution. -/
theorem not_exists_polynomiallyBounded_resolution_simulates_resXor :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ (n m : ℕ) (ends : Fin m → Sym2 (Fin n)) (χ : Fin n → Bool) (s : ℕ),
        ResXorRefutableInSymbols (CNF.tseitinFormula ends χ) s →
        (CNF.tseitinFormula ends χ).RefutableInSize (f s) := by
  rintro ⟨f, hf, hsim⟩
  let C₀ : ℕ := 960 * 36000 ^ 2
  have hg : PolynomiallyBounded fun k =>
      f (((C₀ * (k + 1)) * (7 * 2 ^ 120 + 2) + 2) * (((C₀ * (k + 1)) + 2) * 120 + 5)) := by
    have harg : PolynomiallyBounded fun k =>
        ((C₀ * (k + 1)) * (7 * 2 ^ 120 + 2) + 2) * (((C₀ * (k + 1)) + 2) * 120 + 5) := by
      fun_prop
    exact hf.comp harg
  obtain ⟨k, hk⟩ := hg.eventually_lt_two_pow.exists
  let n := C₀ * (k + 1)
  have hn : 4392000 ≤ n := by dsimp only [n, C₀]; omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm, ends, hdeg, hG, he⟩ := Multigraph.exists_expander n (by omega)
  let χ : Fin n → Bool := fun v => decide (v = 0)
  have hodd : parityOn (Finset.univ : Finset (Fin n)) χ = true := by
    simp [χ, parityOn, Finset.filter_eq']
  have hrx := refutableInSymbols_resXor_tseitin ends χ (Δ := 120) hdeg hodd
  rw [Fintype.card_fin] at hrx
  have hres := hsim n m ends χ _ hrx
  have hlb : Real.exp ((n : ℝ) / C₀) ≤
      f ((n * (7 * 2 ^ 120 + 2) + 2) * ((n + 2) * 120 + 5)) := by
    simpa only [C₀, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      Tseitin.exp_div_le_of_refutableInSize hn hm hG hdeg he hres
  have h2_le_exp : (2 : ℝ) ^ k ≤ Real.exp ((n : ℝ) / C₀) := by
    have hdiv : (n : ℝ) / C₀ = (k + 1 : ℕ) := by
      dsimp only [n, C₀]; push_cast; ring
    rw [hdiv]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      _ ≤ (Real.exp 1) ^ (k + 1) := pow_le_pow_left₀ (by norm_num) h2e (k + 1)
      _ = Real.exp ((k + 1 : ℕ) : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  have hltR : (f ((n * (7 * 2 ^ 120 + 2) + 2) * ((n + 2) * 120 + 5)) : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast hk
  exact absurd (hltR.trans_le (h2_le_exp.trans hlb)) (lt_irrefl _)

end ResXorTseitin

/-! ### Part 3: Exponential DAG `Res(lin_ℚ)` Bit-Size Lower Bound on Binary Subset-Sum
(`BVP_0(n)`) via a Mod-`p` Bad-Prime-Product Proof -/

section SubsetSumModP

/-- The Binary Subset-Sum (`BVP_0(n)`) linear equation `1 + ∑_{i : Fin n} 2^i x_i = 0` over `ℚ`. -/
@[expose] noncomputable def bvpEq (n : ℕ) : LinEq (Fin n) ℚ :=
  ⟨Finsupp.equivFunOnFinite.symm fun i : Fin n => (2 : ℚ) ^ i.val, 1⟩

/-- The `Res(lin_ℚ)` input clause set `{{1 + ∑_{i < n} 2^i x_i = 0}}` for `BVP_0(n)`. -/
@[expose] noncomputable def bvpClauses (n : ℕ) : Set (LinClause (Fin n) ℚ) :=
  {{bvpEq n}}

/-- Binary digit cost of the unsigned numerator and denominator of `q : ℚ`, satisfying
`q.num.natAbs * q.den < 2 ^ ratMagnitudeBits q` and `1 ≤ ratMagnitudeBits q`. -/
@[expose] def ratMagnitudeBits (q : ℚ) : ℕ :=
  Nat.log 2 q.num.natAbs + Nat.log 2 q.den + 2

theorem num_mul_den_lt_two_pow_ratMagnitudeBits (q : ℚ) :
    q.num.natAbs * q.den < 2 ^ ratMagnitudeBits q := by
  unfold ratMagnitudeBits
  nat_log

theorem den_lt_two_pow_ratMagnitudeBits (q : ℚ) : q.den < 2 ^ ratMagnitudeBits q := by
  unfold ratMagnitudeBits
  nat_log

theorem num_lt_two_pow_ratMagnitudeBits (q : ℚ) : q.num.natAbs < 2 ^ ratMagnitudeBits q := by
  unfold ratMagnitudeBits
  nat_log

/-- Coefficient magnitude cost of a rational linear equation `e : LinEq (Fin n) ℚ`. -/
@[expose] noncomputable def linEqBitSize {n : ℕ} (e : LinEq (Fin n) ℚ) : ℕ :=
  ratMagnitudeBits e.const + ∑ i ∈ e.coeff.support, ratMagnitudeBits (e.coeff i)

/-- Coefficient magnitude cost of a rational linear clause (charging `1` for the line
delimiter so every line contributes `≥ 1`). -/
@[expose] noncomputable def linClauseBitSize {n : ℕ} (C : LinClause (Fin n) ℚ) : ℕ :=
  1 + ∑ e ∈ C, linEqBitSize e

/-- Total coefficient cost of an unannotated `Res(lin_ℚ)` proof `ls`. -/
@[expose] noncomputable def proofBitSize {n : ℕ} (ls : List (LinClause (Fin n) ℚ)) : ℕ :=
  (ls.map linClauseBitSize).sum

theorem length_le_proofBitSize {n : ℕ} (ls : List (LinClause (Fin n) ℚ)) :
    ls.length ≤ proofBitSize ls := by
  induction ls with
  | nil => simp [proofBitSize]
  | cons C ls ih =>
    simp only [proofBitSize, List.map_cons, List.sum_cons, List.length_cons, linClauseBitSize] at *
    omega

open Turing.MultiTapeTM in
/-- The arithmetic digit cost is a lower bound for actual proof length in the dense,
signed, self-delimiting rational representation. -/
theorem proofBitSize_le_length_encList_encLinClause {n : ℕ} (ls : List (LinClause (Fin n) ℚ)) :
    proofBitSize ls ≤ (encList (encLinClause encRat) ls).length := by
  have hrat (q : ℚ) : ratMagnitudeBits q ≤ (encRat q).length := by
    simp only [ratMagnitudeBits, length_encRat, ← Nat.log2_eq_log_two, Nat.log2_eq_size_sub_one]
    omega
  have heq (e : LinEq (Fin n) ℚ) : linEqBitSize e ≤ (encLinEq encRat e).length := by
    let l := e.const :: (univ : Finset (Fin n)).toList.map e.coeff
    refine le_trans ?_ (sum_length_le_length_encList encRat l)
    simp only [l, List.map_cons, List.sum_cons, List.map_map, Finset.sum_map_toList,
      Function.comp_apply, linEqBitSize]
    refine Nat.add_le_add (hrat _) (le_trans (Finset.sum_le_sum
      (s := e.coeff.support) (fun i _ => hrat (e.coeff i))) ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  induction ls with
  | nil => simp [proofBitSize]
  | cons C ls ih =>
    have hc := sum_length_le_length_encList (encLinEq encRat) C.toList
    rw [Finset.sum_map_toList] at hc
    have hsum := (Finset.sum_le_sum (s := C) fun e _ => heq e).trans hc
    change (∑ e ∈ C, linEqBitSize e) ≤ (encLinClause encRat C).length at hsum
    rw [encList_cons, List.length_append, length_delimit]
    change linClauseBitSize C + proofBitSize ls ≤ _
    unfold linClauseBitSize
    omega

private theorem proofBitSize_cons {n : ℕ} (C : LinClause (Fin n) ℚ)
    (ls : List (LinClause (Fin n) ℚ)) :
    proofBitSize (C :: ls) = linClauseBitSize C + proofBitSize ls := rfl

/-- Common denominator product `e.const.den * ∏_{i ∈ supp e} (e.coeff i).den ≥ 1`. -/
private noncomputable def eqDenom {n : ℕ} (e : LinEq (Fin n) ℚ) : ℕ :=
  e.const.den * ∏ i ∈ e.coeff.support, (e.coeff i).den

private theorem eqDenom_pos {n : ℕ} (e : LinEq (Fin n) ℚ) : 0 < eqDenom e := by
  unfold eqDenom
  exact Nat.mul_pos e.const.pos (Finset.prod_pos fun i _ => (e.coeff i).pos)

/-- Clear all denominators of `e : LinEq (Fin n) ℚ` to an exact integer vector
`Option (Fin n) → ℤ` (`none` = constant term, `some i` = coefficient of `x_i`). -/
private noncomputable def clearVec {n : ℕ} (e : LinEq (Fin n) ℚ) : Option (Fin n) → ℤ
  | none => e.const.num * (∏ i ∈ e.coeff.support, (e.coeff i).den : ℕ)
  | some i =>
    if i ∈ e.coeff.support then
      (e.coeff i).num *
        ((e.const.den * ∏ j ∈ e.coeff.support.erase i, (e.coeff j).den : ℕ) : ℤ)
    else 0

/-- Exact rational-to-integer scaling identity: `(clearVec e k : ℚ) = eqDenom e * entry e k`. -/
private noncomputable def ratVec {n : ℕ} (e : LinEq (Fin n) ℚ) : Option (Fin n) → ℚ
  | none => e.const
  | some i => e.coeff i

private theorem clearVec_cast_eq {n : ℕ} (e : LinEq (Fin n) ℚ) (k : Option (Fin n)) :
    (clearVec e k : ℚ) = (eqDenom e : ℚ) * ratVec e k := by
  cases k with
  | none =>
    simp only [clearVec, ratVec, eqDenom, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    have hd : (e.const.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr e.const.den_nz
    have hq : (e.const.den : ℚ) * e.const = (e.const.num : ℚ) := by
      conv_lhs => arg 2; rw [← Rat.num_div_den e.const]
      exact mul_div_cancel₀ _ hd
    calc (e.const.num : ℚ) * (∏ i ∈ e.coeff.support, (e.coeff i).den : ℕ)
        = ((e.const.den : ℚ) * e.const) * (∏ i ∈ e.coeff.support, (e.coeff i).den : ℕ) := by
          rw [hq]
      _ = (e.const.den : ℚ) * (∏ i ∈ e.coeff.support, (e.coeff i).den : ℕ) * e.const := by ring
  | some i =>
    simp only [clearVec, ratVec, eqDenom]
    by_cases hi : i ∈ e.coeff.support
    · simp only [hi, ↓reduceIte]
      have hprod : ∏ j ∈ e.coeff.support, (e.coeff j).den =
          (e.coeff i).den * ∏ j ∈ e.coeff.support.erase i, (e.coeff j).den :=
        (Finset.mul_prod_erase e.coeff.support (fun j => (e.coeff j).den) hi).symm
      rw [hprod]
      have hd : ((e.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (e.coeff i).den_nz
      have hq : ((e.coeff i).den : ℚ) * e.coeff i = ((e.coeff i).num : ℚ) := by
        conv_lhs => arg 2; rw [← Rat.num_div_den (e.coeff i)]
        exact mul_div_cancel₀ _ hd
      push_cast
      calc ((e.coeff i).num : ℚ) *
            ((e.const.den : ℚ) * ∏ j ∈ e.coeff.support.erase i, ((e.coeff j).den : ℚ))
          = (((e.coeff i).den : ℚ) * e.coeff i) *
              ((e.const.den : ℚ) * ∏ j ∈ e.coeff.support.erase i, ((e.coeff j).den : ℚ)) := by
            rw [hq]
        _ = (e.const.den : ℚ) * (((e.coeff i).den : ℚ) *
              ∏ j ∈ e.coeff.support.erase i, ((e.coeff j).den : ℚ)) * e.coeff i := by ring
    · simp only [hi, ↓reduceIte]
      have h0 : e.coeff i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [h0]

/-- Every cleared integer entry satisfies `|clearVec e k| < 2 ^ linEqBitSize e`. -/
private theorem clearVec_natAbs_lt {n : ℕ} (e : LinEq (Fin n) ℚ) (k : Option (Fin n)) :
    (clearVec e k).natAbs < 2 ^ linEqBitSize e := by
  cases k with
  | none =>
    simp only [clearVec, Int.natAbs_mul, Int.natAbs_natCast, linEqBitSize]
    rw [pow_add]
    have h1 : e.const.num.natAbs < 2 ^ ratMagnitudeBits e.const :=
      num_lt_two_pow_ratMagnitudeBits e.const
    have h2 : ∏ i ∈ e.coeff.support, (e.coeff i).den ≤
        2 ^ (∑ i ∈ e.coeff.support, ratMagnitudeBits (e.coeff i)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun i _ => (den_lt_two_pow_ratMagnitudeBits _).le
    exact Nat.mul_lt_mul_of_lt_of_le' h1 h2 (Finset.prod_pos fun i _ => (e.coeff i).pos)
  | some i =>
    simp only [clearVec]
    by_cases hi : i ∈ e.coeff.support
    · simp only [hi, ↓reduceIte, Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : (e.coeff i).num.natAbs < 2 ^ ratMagnitudeBits (e.coeff i) :=
        num_lt_two_pow_ratMagnitudeBits (e.coeff i)
      have h2 : e.const.den ≤ 2 ^ ratMagnitudeBits e.const :=
        (den_lt_two_pow_ratMagnitudeBits e.const).le
      have h3 : ∏ j ∈ e.coeff.support.erase i, (e.coeff j).den ≤
          2 ^ (∑ j ∈ e.coeff.support.erase i, ratMagnitudeBits (e.coeff j)) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod fun j _ => (den_lt_two_pow_ratMagnitudeBits _).le
      have hsum : ratMagnitudeBits (e.coeff i) +
          ∑ j ∈ e.coeff.support.erase i, ratMagnitudeBits (e.coeff j) =
          ∑ j ∈ e.coeff.support, ratMagnitudeBits (e.coeff j) :=
        Finset.add_sum_erase e.coeff.support (fun j => ratMagnitudeBits (e.coeff j)) hi
      have hmul : (e.coeff i).num.natAbs *
            (e.const.den * ∏ j ∈ e.coeff.support.erase i, (e.coeff j).den) <
          2 ^ ratMagnitudeBits (e.coeff i) * (2 ^ ratMagnitudeBits e.const *
            2 ^ (∑ j ∈ e.coeff.support.erase i, ratMagnitudeBits (e.coeff j))) :=
        Nat.mul_lt_mul_of_lt_of_le' h1 (Nat.mul_le_mul h2 h3)
          (Nat.mul_pos e.const.pos (Finset.prod_pos fun j _ => (e.coeff j).pos))
      calc (e.coeff i).num.natAbs *
            (e.const.den * ∏ j ∈ e.coeff.support.erase i, (e.coeff j).den)
          < 2 ^ ratMagnitudeBits (e.coeff i) * (2 ^ ratMagnitudeBits e.const *
              2 ^ (∑ j ∈ e.coeff.support.erase i, ratMagnitudeBits (e.coeff j))) := hmul
        _ = 2 ^ (ratMagnitudeBits e.const + (ratMagnitudeBits (e.coeff i) +
              ∑ j ∈ e.coeff.support.erase i, ratMagnitudeBits (e.coeff j))) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
        _ = 2 ^ linEqBitSize e := by rw [hsum, linEqBitSize]
    · simp only [hi, ↓reduceIte, Int.natAbs_zero]
      exact Nat.pow_pos (by omega)

/-- Evaluate an integer linear vector `u : Option (Fin n) → ℤ` modulo `p` at `α : Fin n → Bool`. -/
private def evalIntModP {n : ℕ} (p : ℕ) (α : Fin n → Bool) (u : Option (Fin n) → ℤ) : ZMod p :=
  (u none : ZMod p) + ∑ i : Fin n, (u (some i) : ZMod p) * (if α i then 1 else 0)

private theorem evalIntModP_add {n : ℕ} (p : ℕ) (α : Fin n → Bool)
    (u v : Option (Fin n) → ℤ) :
    evalIntModP p α (fun k => u k + v k) = evalIntModP p α u + evalIntModP p α v := by
  simp only [evalIntModP, Int.cast_add, add_mul, Finset.sum_add_distrib]; ring

private theorem evalIntModP_smul {n : ℕ} (p : ℕ) (α : Fin n → Bool) (c : ℤ)
    (u : Option (Fin n) → ℤ) :
    evalIntModP p α (fun k => c * u k) = (c : ZMod p) * evalIntModP p α u := by
  simp only [evalIntModP, Int.cast_mul, mul_assoc, ← Finset.mul_sum, mul_add]

/-- Binary assignment `α_p` encoding `p - 1` in binary, so `1 + ∑ 2^i α_p(i) = p ≡ 0 (mod p)`. -/
private def bvpModPAssign (n p : ℕ) : Fin n → Bool :=
  fun i => (p - 1).testBit i.val

private theorem sum_pow_two_mul_testBit (n m : ℕ) (hm : m < 2 ^ n) :
    ∑ i : Fin n, 2 ^ i.val * (if m.testBit i.val then 1 else 0) = m := by
  induction n generalizing m with
  | zero => simp at hm; simp [hm]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hdiv : m / 2 < 2 ^ n := by rw [pow_succ'] at hm; omega
    have hih := ih (m / 2) hdiv
    have hshift : ∀ i : Fin n,
        2 ^ i.succ.val * (if m.testBit i.succ.val then 1 else 0) =
        2 * (2 ^ i.val * (if (m / 2).testBit i.val then 1 else 0)) := fun i => by
      simp only [Fin.val_succ, pow_succ', Nat.testBit_div_two]
      split_ifs <;> ring
    simp only [hshift, ← Finset.mul_sum, hih, Fin.val_zero, pow_zero, one_mul, Nat.testBit_zero]
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private theorem bvpEq_evalIntModP_eq_zero {n p : ℕ} (hp1 : 1 ≤ p) (hple : p ≤ 2 ^ n) :
    evalIntModP p (bvpModPAssign n p) (clearVec (bvpEq n)) = 0 := by
  have hden1 : eqDenom (bvpEq n) = 1 := by
    unfold eqDenom bvpEq
    simp only [Rat.den_ofNat, one_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    have h : (Finsupp.equivFunOnFinite.symm fun j : Fin n => (2 : ℚ) ^ j.val) i =
        ((2 ^ i.val : ℕ) : ℚ) := by
      rw [Finsupp.equivFunOnFinite_symm_apply_apply]; norm_cast
    rw [h, Rat.den_natCast]
  have hcv_none : clearVec (bvpEq n) none = 1 := by
    have := clearVec_cast_eq (bvpEq n) none
    rw [hden1] at this
    simpa [ratVec, bvpEq] using this
  have hcv_some : ∀ i : Fin n, clearVec (bvpEq n) (some i) = (2 : ℤ) ^ i.val := fun i => by
    have := clearVec_cast_eq (bvpEq n) (some i)
    rw [hden1] at this
    have hrat : ratVec (bvpEq n) (some i) = (2 : ℚ) ^ i.val :=
      Finsupp.equivFunOnFinite_symm_apply_apply _ i
    rw [hrat] at this
    have h1 : (clearVec (bvpEq n) (some i) : ℚ) = ((2 : ℤ) ^ i.val : ℚ) := by
      simpa using this
    exact_mod_cast h1
  unfold evalIntModP
  rw [hcv_none, Int.cast_one]
  have hsum_cast : (1 : ZMod p) +
      ∑ i : Fin n, ((clearVec (bvpEq n) (some i) : ZMod p) *
        if bvpModPAssign n p i then 1 else 0) =
      ((1 + ∑ i : Fin n, 2 ^ i.val * if (p - 1).testBit i.val then 1 else 0 : ℕ) : ZMod p) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcv_some i]
    unfold bvpModPAssign
    split_ifs <;> simp
  rw [hsum_cast, sum_pow_two_mul_testBit n (p - 1) (by omega), Nat.add_sub_cancel' hp1,
    ZMod.natCast_self]

private theorem evalIntModP_eq_zero_of_linComb {n p : ℕ} [Fact p.Prime] {Δ c₁ c₂ : ℤ}
    {u₁ u₂ v : Option (Fin n) → ℤ} {σ : Fin n → Bool}
    (hint : ∀ k, Δ * v k = c₁ * u₁ k + c₂ * u₂ k) (hnd : ¬ (p ∣ Δ.natAbs))
    (h1 : evalIntModP p σ u₁ = 0) (h2 : evalIntModP p σ u₂ = 0) :
    evalIntModP p σ v = 0 := by
  have hmod : (Δ : ZMod p) * evalIntModP p σ v = 0 := by
    rw [← evalIntModP_smul, show (fun k => Δ * v k) = (fun k => c₁ * u₁ k + c₂ * u₂ k) from
      funext hint, evalIntModP_add, evalIntModP_smul, evalIntModP_smul, h1, h2]
    ring
  have hne : (Δ : ZMod p) ≠ 0 := fun h0 =>
    hnd (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mp h0))
  exact (mul_eq_zero.mp hmod).resolve_left hne

private theorem evalIntModP_eq_zero_of_scale {n p : ℕ} [Fact p.Prime] {c₁ c₂ : ℤ}
    {u v : Option (Fin n) → ℤ} {σ : Fin n → Bool}
    (hint : ∀ k, c₁ * v k = c₂ * u k) (hnd : ¬ (p ∣ c₁.natAbs))
    (hu : evalIntModP p σ u = 0) : evalIntModP p σ v = 0 :=
  evalIntModP_eq_zero_of_linComb (Δ := c₁) (c₁ := c₂) (c₂ := 0) (u₁ := u) (u₂ := u)
    (fun k => by rw [hint k, zero_mul, add_zero]) hnd hu hu

/-- **Exact Cramer `2 × 2` integer-combination lemma:** if `e = α • e₁ + β • e₂` over `ℚ`, then
there exists a positive integer pivot `d < 2 ^ (1 + linEqBitSize e₁ + linEqBitSize e₂)` such that
for every prime `p` with `¬ (p ∣ d)`, if `clearVec e₁` and `clearVec e₂` vanish mod `p` at `α`,
then `clearVec e` vanishes mod `p` at `α`! -/
private theorem exists_cramer_pivot {n : ℕ} {e₁ e₂ : LinEq (Fin n) ℚ} (α β : ℚ) :
    ∃ d : ℕ, 0 < d ∧ d < 2 ^ (1 + linEqBitSize e₁ + linEqBitSize e₂) ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ (p ∣ d) → ∀ (σ : Fin n → Bool),
        evalIntModP p σ (clearVec e₁) = 0 → evalIntModP p σ (clearVec e₂) = 0 →
        evalIntModP p σ (clearVec (α • e₁ + β • e₂)) = 0 := by
  let u₁ := clearVec e₁
  let u₂ := clearVec e₂
  let v := clearVec (α • e₁ + β • e₂)
  let a : ℚ := (eqDenom (α • e₁ + β • e₂) : ℚ) * α / (eqDenom e₁ : ℚ)
  let b : ℚ := (eqDenom (α • e₁ + β • e₂) : ℚ) * β / (eqDenom e₂ : ℚ)
  have hrel : ∀ k : Option (Fin n), (v k : ℚ) = a * (u₁ k : ℚ) + b * (u₂ k : ℚ) := fun k => by
    have hd1 : (eqDenom e₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eqDenom_pos e₁).ne'
    have hd2 : (eqDenom e₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eqDenom_pos e₂).ne'
    have hrat : ratVec (α • e₁ + β • e₂) k = α * ratVec e₁ k + β * ratVec e₂ k := by
      cases k <;> simp [ratVec]
    dsimp only [v, u₁, u₂, a, b]
    rw [clearVec_cast_eq, clearVec_cast_eq, clearVec_cast_eq, hrat]
    field_simp
  by_cases hminor : ∃ i j : Option (Fin n), u₁ i * u₂ j - u₁ j * u₂ i ≠ 0
  · obtain ⟨i, j, hΔ⟩ := hminor
    let Δ : ℤ := u₁ i * u₂ j - u₁ j * u₂ i
    let c₁ : ℤ := v i * u₂ j - v j * u₂ i
    let c₂ : ℤ := u₁ i * v j - u₁ j * v i
    have hint_id : ∀ k : Option (Fin n), Δ * v k = c₁ * u₁ k + c₂ * u₂ k := fun k => by
      have hQ : ((Δ * v k : ℤ) : ℚ) = ((c₁ * u₁ k + c₂ * u₂ k : ℤ) : ℚ) := by
        dsimp only [Δ, c₁, c₂]
        push_cast
        rw [hrel i, hrel j, hrel k]
        ring
      exact_mod_cast hQ
    refine ⟨Δ.natAbs, Int.natAbs_pos.mpr hΔ, ?_,
      fun p _ hnd σ h1 h2 => evalIntModP_eq_zero_of_linComb hint_id hnd h1 h2⟩
    have htri : Δ.natAbs ≤ (u₁ i).natAbs * (u₂ j).natAbs + (u₁ j).natAbs * (u₂ i).natAbs := by
      have hsub : Δ = u₁ i * u₂ j + -(u₁ j * u₂ i) := sub_eq_add_neg _ _
      rw [hsub]
      simpa only [Int.natAbs_mul, Int.natAbs_neg] using
        Int.natAbs_add_le (u₁ i * u₂ j) (-(u₁ j * u₂ i))
    dsimp only [u₁, u₂] at htri
    have ha := Nat.mul_lt_mul'' (clearVec_natAbs_lt e₁ i) (clearVec_natAbs_lt e₂ j)
    have hb := Nat.mul_lt_mul'' (clearVec_natAbs_lt e₁ j) (clearVec_natAbs_lt e₂ i)
    have hpow : 2 * (2 ^ linEqBitSize e₁ * 2 ^ linEqBitSize e₂) =
        2 ^ (1 + linEqBitSize e₁ + linEqBitSize e₂) := by
      rw [pow_add, pow_add, pow_one, mul_assoc]
    omega
  · push Not at hminor
    have mkPivot {e : LinEq (Fin n) ℚ} {i : Option (Fin n)} (hu : clearVec e i ≠ 0)
        (hle : linEqBitSize e ≤ 1 + linEqBitSize e₁ + linEqBitSize e₂)
        (hQ : ∀ k : Option (Fin n),
          ((clearVec e i : ℚ) * (v k : ℚ)) = ((v i : ℚ) * (clearVec e k : ℚ))) :
        ∃ d : ℕ, 0 < d ∧ d < 2 ^ (1 + linEqBitSize e₁ + linEqBitSize e₂) ∧
          ∀ (p : ℕ) [Fact p.Prime], ¬ (p ∣ d) → ∀ (σ : Fin n → Bool),
            evalIntModP p σ (clearVec e) = 0 → evalIntModP p σ v = 0 :=
      ⟨(clearVec e i).natAbs, Int.natAbs_pos.mpr hu,
        (clearVec_natAbs_lt e i).trans_le (Nat.pow_le_pow_right (by omega) hle),
        fun _ _ hnd _ h => evalIntModP_eq_zero_of_scale (fun k => by
          have hQk : ((clearVec e i * v k : ℤ) : ℚ) = ((v i * clearVec e k : ℤ) : ℚ) := by
            push_cast
            exact hQ k
          exact_mod_cast hQk) hnd h⟩
    by_cases hu1 : ∃ i : Option (Fin n), u₁ i ≠ 0
    · obtain ⟨i, hi⟩ := hu1
      obtain ⟨d, hpos, hlt, hd⟩ := mkPivot (e := e₁) hi (by omega) fun k => by
        rw [hrel k, hrel i]
        have hdep : (u₁ i : ℚ) * (u₂ k : ℚ) = (u₁ k : ℚ) * (u₂ i : ℚ) :=
          sub_eq_zero.1 (by exact_mod_cast hminor i k)
        calc (u₁ i : ℚ) * (a * u₁ k + b * u₂ k)
            = a * (u₁ i : ℚ) * u₁ k + b * ((u₁ i : ℚ) * u₂ k) := by ring
          _ = a * (u₁ i : ℚ) * u₁ k + b * ((u₁ k : ℚ) * u₂ i) := by rw [hdep]
          _ = (a * u₁ i + b * u₂ i) * u₁ k := by ring
      exact ⟨d, hpos, hlt, fun p _ hnd σ h1 _ => hd p hnd σ h1⟩
    · push Not at hu1
      by_cases hu2 : ∃ j : Option (Fin n), u₂ j ≠ 0
      · obtain ⟨j, hj⟩ := hu2
        obtain ⟨d, hpos, hlt, hd⟩ := mkPivot (e := e₂) hj (by omega) fun k => by
          rw [hrel k, hrel j, hu1 k, hu1 j]
          dsimp only [u₂]
          simp only [Int.cast_zero, mul_zero, zero_add]
          ring
        exact ⟨d, hpos, hlt, fun p _ hnd σ _ h2 => hd p hnd σ h2⟩
      · push Not at hu2
        have hv0 : ∀ k, clearVec (α • e₁ + β • e₂) k = 0 := fun k => by
          have hQ : (v k : ℚ) = 0 := by rw [hrel k, hu1 k, hu2 k]; simp
          exact_mod_cast hQ
        exact ⟨1, Nat.zero_lt_one, Nat.one_lt_pow (by omega) (by omega),
          fun p _ _ σ _ _ => by simp [evalIntModP, hv0]⟩

/-- Exact integer-pivot lemma for scalar contraction `γ • e ↦ e` (`γ ≠ 0`). -/
private theorem exists_scale_pivot {n : ℕ} {e : LinEq (Fin n) ℚ} {γ : ℚ} (hγ : γ ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ d < 2 ^ linEqBitSize (γ • e) ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ (p ∣ d) → ∀ (σ : Fin n → Bool),
        evalIntModP p σ (clearVec (γ • e)) = 0 → evalIntModP p σ (clearVec e) = 0 := by
  let u := clearVec e
  let w := clearVec (γ • e)
  by_cases hw : ∃ i : Option (Fin n), w i ≠ 0
  · obtain ⟨i, hi⟩ := hw
    have hint_id : ∀ k : Option (Fin n), w i * u k = u i * w k := by
      intro k
      have hQ : ((w i * u k : ℤ) : ℚ) = ((u i * w k : ℤ) : ℚ) := by
        push_cast
        have hri : ratVec (γ • e) i = γ * ratVec e i := by cases i <;> simp [ratVec]
        have hrk : ratVec (γ • e) k = γ * ratVec e k := by cases k <;> simp [ratVec]
        dsimp only [w, u]
        rw [clearVec_cast_eq, clearVec_cast_eq, clearVec_cast_eq, clearVec_cast_eq, hri, hrk]
        ring
      exact_mod_cast hQ
    exact ⟨(w i).natAbs, Int.natAbs_pos.mpr hi, clearVec_natAbs_lt (γ • e) i,
      fun p _ hnd σ hw0 => evalIntModP_eq_zero_of_scale hint_id hnd hw0⟩
  · push Not at hw
    have hu0 : ∀ k, clearVec e k = 0 := fun k => by
      have hwk : (w k : ℚ) = 0 := by exact_mod_cast hw k
      rw [clearVec_cast_eq] at hwk
      have hd : (eqDenom (γ • e) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eqDenom_pos _).ne'
      have hrk : ratVec (γ • e) k = γ * ratVec e k := by cases k <;> simp [ratVec]
      rw [hrk] at hwk
      have hrat0 : ratVec e k = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hwk).resolve_left hd)).resolve_left hγ
      have huk : (clearVec e k : ℚ) = 0 := by rw [clearVec_cast_eq, hrat0, mul_zero]
      exact_mod_cast huk
    refine ⟨1, Nat.zero_lt_one, ?_, fun p _ _ σ _ => by simp [evalIntModP, hu0]⟩
    have hpos : 1 ≤ linEqBitSize (γ • e) := by unfold linEqBitSize ratMagnitudeBits; omega
    exact Nat.one_lt_pow (by omega) (by omega)

private theorem evalIntModP_clearVec_lit {n p : ℕ} (v : Fin n) (σ : Fin n → Bool) :
    evalIntModP p σ (clearVec (LinEq.lit v (σ v) : LinEq (Fin n) ℚ)) = 0 := by
  have hden : eqDenom (LinEq.lit v (σ v) : LinEq (Fin n) ℚ) = 1 := by
    cases h : σ v <;> simp [eqDenom, LinEq.lit]
  have h0 : clearVec (LinEq.lit v (σ v) : LinEq (Fin n) ℚ) none = if σ v then -1 else 0 := by
    have := clearVec_cast_eq (LinEq.lit v (σ v) : LinEq (Fin n) ℚ) none
    rw [hden] at this
    have hq : (clearVec (LinEq.lit v (σ v) : LinEq (Fin n) ℚ) none : ℚ) =
        ((if σ v then (-1 : ℤ) else 0) : ℚ) := by
      cases h : σ v <;> simpa [h, ratVec, LinEq.lit] using this
    exact_mod_cast hq
  have h1 : ∀ i : Fin n, clearVec (LinEq.lit v (σ v) : LinEq (Fin n) ℚ) (some i) =
      if i = v then 1 else 0 := fun i => by
    have := clearVec_cast_eq (LinEq.lit v (σ v) : LinEq (Fin n) ℚ) (some i)
    rw [hden] at this
    have hq : (clearVec (LinEq.lit v (σ v) : LinEq (Fin n) ℚ) (some i) : ℚ) =
        ((if i = v then (1 : ℤ) else 0) : ℚ) := by
      by_cases hiv : i = v
      · subst hiv
        cases h : σ i <;> simpa [h, ratVec, LinEq.lit] using this
      · cases h : σ v <;>
          simpa [h, ratVec, LinEq.lit, Finsupp.single_apply, Ne.symm hiv, hiv] using this
    exact_mod_cast hq
  unfold evalIntModP
  rw [h0, Finset.sum_eq_single v]
  · rw [h1 v]
    cases σ v <;> simp
  · intro i _ hne
    simp [h1 i, hne]
  · intro hnot
    exact absurd (Finset.mem_univ v) hnot

private theorem linEqBitSize_le_proofBitSize {n : ℕ} {ls : List (LinClause (Fin n) ℚ)}
    {C : LinClause (Fin n) ℚ} {e : LinEq (Fin n) ℚ} (hC : C ∈ ls) (he : e ∈ C) :
    linEqBitSize e ≤ proofBitSize ls := by
  have h1 : linClauseBitSize C ≤ proofBitSize ls :=
    List.le_sum_of_mem (List.mem_map_of_mem hC)
  have h2 : linEqBitSize e ≤ linClauseBitSize C := by
    unfold linClauseBitSize
    have := Finset.single_le_sum (f := linEqBitSize) (fun _ _ => Nat.zero_le _) he
    omega
  omega

private theorem badProd_step_lt {B k S : ℕ} (hB : B < 2 ^ (k * (1 + 2 * S) + 1)) :
    B < 2 ^ ((k + 1) * (1 + 2 * S) + 1) :=
  hB.trans_le (Nat.pow_le_pow_right (by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) 1))

private theorem badProd_mul_lt {B d k S : ℕ}
    (hB : B < 2 ^ (k * (1 + 2 * S) + 1)) (hd : d < 2 ^ (1 + 2 * S)) :
    B * d < 2 ^ ((k + 1) * (1 + 2 * S) + 1) := by
  have hmul : B * d < 2 ^ (k * (1 + 2 * S) + 1) * 2 ^ (1 + 2 * S) :=
    Nat.mul_lt_mul'' hB hd
  rw [← pow_add] at hmul
  rwa [show k * (1 + 2 * S) + 1 + (1 + 2 * S) = (k + 1) * (1 + 2 * S) + 1 by ring] at hmul

private theorem badProd_cons_mul {n S B d : ℕ} {ls₀ : List (LinClause (Fin n) ℚ)}
    {Cnew : LinClause (Fin n) ℚ}
    (hBpos : 0 < B) (hBlt : B < 2 ^ (ls₀.length * (1 + 2 * S) + 1))
    (hB : ∀ (p : ℕ) [Fact p.Prime], p ≤ 2 ^ n → ¬ (p ∣ B) →
      ∀ C ∈ ls₀, ∃ e ∈ C, evalIntModP p (bvpModPAssign n p) (clearVec e) = 0)
    (hdpos : 0 < d) (hdlt : d < 2 ^ (1 + 2 * S))
    (hnew : ∀ (p : ℕ) [Fact p.Prime], p ≤ 2 ^ n → ¬ (p ∣ B) → ¬ (p ∣ d) →
      ∃ e ∈ Cnew, evalIntModP p (bvpModPAssign n p) (clearVec e) = 0) :
    ∃ B' : ℕ, 0 < B' ∧ B' < 2 ^ ((Cnew :: ls₀).length * (1 + 2 * S) + 1) ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≤ 2 ^ n → ¬ (p ∣ B') →
        ∀ C ∈ Cnew :: ls₀, ∃ e ∈ C, evalIntModP p (bvpModPAssign n p) (clearVec e) = 0 := by
  refine ⟨B * d, Nat.mul_pos hBpos hdpos, badProd_mul_lt hBlt hdlt, fun p _ hple hnd D hD => ?_⟩
  have hndB : ¬ (p ∣ B) := fun h => hnd (dvd_mul_of_dvd_left h d)
  have hndd : ¬ (p ∣ d) := fun h => hnd (dvd_mul_of_dvd_right h B)
  rcases List.mem_cons.mp hD with rfl | hD'
  · exact hnew p hple hndB hndd
  · exact hB p hple hndB D hD'

private theorem badProd_cons_same {n S B : ℕ} {ls₀ : List (LinClause (Fin n) ℚ)}
    {Cnew : LinClause (Fin n) ℚ}
    (hBpos : 0 < B) (hBlt : B < 2 ^ (ls₀.length * (1 + 2 * S) + 1))
    (hB : ∀ (p : ℕ) [Fact p.Prime], p ≤ 2 ^ n → ¬ (p ∣ B) →
      ∀ C ∈ ls₀, ∃ e ∈ C, evalIntModP p (bvpModPAssign n p) (clearVec e) = 0)
    (hnew : ∀ (p : ℕ) [Fact p.Prime], p ≤ 2 ^ n → ¬ (p ∣ B) →
      ∃ e ∈ Cnew, evalIntModP p (bvpModPAssign n p) (clearVec e) = 0) :
    ∃ B' : ℕ, 0 < B' ∧ B' < 2 ^ ((Cnew :: ls₀).length * (1 + 2 * S) + 1) ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≤ 2 ^ n → ¬ (p ∣ B') →
        ∀ C ∈ Cnew :: ls₀, ∃ e ∈ C, evalIntModP p (bvpModPAssign n p) (clearVec e) = 0 :=
  ⟨B, hBpos, badProd_step_lt hBlt, fun p _ hple hnd D hD =>
    (List.mem_cons.mp hD).elim (fun h => h ▸ hnew p hple hnd) (hB p hple hnd D)⟩

private theorem proofBitSize_tail_le {n : ℕ} {C : LinClause (Fin n) ℚ}
    {ls : List (LinClause (Fin n) ℚ)} {S : ℕ} (hS : proofBitSize (C :: ls) ≤ S) :
    proofBitSize ls ≤ S := by
  rw [proofBitSize_cons] at hS
  omega

/-- For any full contraction-enabled `Res(lin_ℚ)` proof `ls` of `bvpClauses n`, there exists a
positive integer `B < 2 ^ (4 * (proofBitSize ls) ^ 2)` such that for every prime `2 ≤ p ≤ 2^n`
not dividing `B`, every clause `C ∈ ls` has an equation whose cleared integer vector vanishes
modulo `p` at `bvpModPAssign n p`! -/
private theorem exists_badProd_unannotated {n : ℕ} {ls : List (LinClause (Fin n) ℚ)}
    (hls : IsProof (bvpClauses n) ls) :
    ∃ B : ℕ, 0 < B ∧ B < 2 ^ (ls.length * (1 + 2 * proofBitSize ls) + 1) ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≤ 2 ^ n → ¬ (p ∣ B) →
        ∀ C ∈ ls, ∃ e ∈ C, evalIntModP p (bvpModPAssign n p) (clearVec e) = 0 := by
  suffices hgen : ∀ (S : ℕ), proofBitSize ls ≤ S →
      ∃ B : ℕ, 0 < B ∧ B < 2 ^ (ls.length * (1 + 2 * S) + 1) ∧
        ∀ (p : ℕ) [Fact p.Prime], p ≤ 2 ^ n → ¬ (p ∣ B) →
          ∀ C ∈ ls, ∃ e ∈ C, evalIntModP p (bvpModPAssign n p) (clearVec e) = 0 from
    hgen (proofBitSize ls) le_rfl
  intro S
  induction hls with
  | nil =>
    intro _
    exact ⟨1, Nat.zero_lt_one, Nat.one_lt_pow (by omega) (by omega),
      fun _ _ _ _ _ hm => by cases hm⟩
  | @hyp ls₀ C hls₀ hC ih =>
    intro hS
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih (proofBitSize_tail_le hS)
    refine badProd_cons_same hBpos hBlt hB fun p _ hple _ => ?_
    rcases hC with rfl
    exact ⟨bvpEq n, Finset.mem_singleton_self _,
      bvpEq_evalIntModP_eq_zero (Fact.out (p := p.Prime)).one_lt.le hple⟩
  | @boolAx ls₀ v hls₀ ih =>
    intro hS
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih (proofBitSize_tail_le hS)
    exact badProd_cons_same hBpos hBlt hB fun p _ _ _ =>
      ⟨LinEq.lit v (bvpModPAssign n p v),
        by cases bvpModPAssign n p v <;> simp [boolAxiom],
        evalIntModP_clearVec_lit v (bvpModPAssign n p)⟩
  | @tautZero ls₀ hls₀ ih =>
    intro hS
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih (proofBitSize_tail_le hS)
    refine badProd_cons_same hBpos hBlt hB fun p _ _ _ => ⟨0, Finset.mem_singleton_self 0, ?_⟩
    have h0 : ∀ k, clearVec (0 : LinEq (Fin n) ℚ) k = 0 := fun k => by
      have := clearVec_cast_eq (0 : LinEq (Fin n) ℚ) k
      have hq : (clearVec (0 : LinEq (Fin n) ℚ) k : ℚ) = 0 := by
        cases k <;> simpa [ratVec] using this
      exact_mod_cast hq
    simp [evalIntModP, h0]
  | @linComb ls₀ α β C₁ C₂ e₁ e₂ hls₀ h1 h2 ih =>
    intro hS
    have hS₀ : proofBitSize ls₀ ≤ S := proofBitSize_tail_le hS
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih hS₀
    obtain ⟨d, hdpos, hdlt, hd⟩ := exists_cramer_pivot (e₁ := e₁) (e₂ := e₂) α β
    have he1_le := (linEqBitSize_le_proofBitSize h1 (Finset.mem_insert_self e₁ C₁)).trans hS₀
    have he2_le := (linEqBitSize_le_proofBitSize h2 (Finset.mem_insert_self e₂ C₂)).trans hS₀
    refine badProd_cons_mul hBpos hBlt hB hdpos
      (hdlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))) fun p _ hple hndB hndd => ?_
    obtain ⟨a₁, ha₁, hha₁⟩ := hB p hple hndB _ h1
    obtain ⟨a₂, ha₂, hha₂⟩ := hB p hple hndB _ h2
    rcases Finset.mem_insert.mp ha₁ with rfl | hC₁
    · rcases Finset.mem_insert.mp ha₂ with rfl | hC₂
      · exact ⟨α • a₁ + β • a₂, Finset.mem_insert_self _ _,
          hd p hndd (bvpModPAssign n p) hha₁ hha₂⟩
      · exact ⟨a₂, Finset.mem_insert_of_mem (Finset.mem_union_right C₁ hC₂), hha₂⟩
    · exact ⟨a₁, Finset.mem_insert_of_mem (Finset.mem_union_left C₂ hC₁), hha₁⟩
  | @simplify ls₀ C c hc hls₀ hmem ih =>
    intro hS
    have hS₀ : proofBitSize ls₀ ≤ S := proofBitSize_tail_le hS
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih hS₀
    have hc_le : ratMagnitudeBits c ≤ S := by
      have he := (linEqBitSize_le_proofBitSize hmem (Finset.mem_insert_self _ C)).trans hS₀
      have hrc : ratMagnitudeBits c ≤ linEqBitSize (LinEq.ofConst c : LinEq (Fin n) ℚ) := by
        simp [linEqBitSize, LinEq.ofConst]
      omega
    refine badProd_cons_mul hBpos hBlt hB (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hc))
      ((num_lt_two_pow_ratMagnitudeBits c).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      fun p _ hple hndB hndc => ?_
    obtain ⟨a, ha, hha⟩ := hB p hple hndB _ hmem
    rcases Finset.mem_insert.mp ha with rfl | hC
    · exfalso
      have hev : evalIntModP p (bvpModPAssign n p)
          (clearVec (LinEq.ofConst c : LinEq (Fin n) ℚ)) = (c.num : ZMod p) := by
        simp [evalIntModP, clearVec, LinEq.ofConst]
      rw [hev] at hha
      exact hndc (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd c.num p).mp hha))
    · exact ⟨a, hC, hha⟩
  | @weaken ls₀ C D' hls₀ hmem hsub ih =>
    intro hS
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih (proofBitSize_tail_le hS)
    refine badProd_cons_same hBpos hBlt hB fun p _ hple hnd => ?_
    obtain ⟨e, he, hhe⟩ := hB p hple hnd C hmem
    exact ⟨e, hsub he, hhe⟩
  | @scaleContract ls₀ C e γ hγ hls₀ hmem ih =>
    intro hS
    have hS₀ : proofBitSize ls₀ ≤ S := proofBitSize_tail_le hS
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih hS₀
    obtain ⟨d, hdpos, hdlt, hd⟩ := exists_scale_pivot (e := e) (γ := γ)
      (fun h0 => one_ne_zero (hγ 1 (by simp [h0])))
    have hge_le := (linEqBitSize_le_proofBitSize hmem (Finset.mem_insert_self (γ • e) C)).trans hS₀
    refine badProd_cons_mul hBpos hBlt hB hdpos
      (hdlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))) fun p _ hple hndB hndd => ?_
    obtain ⟨a, ha, hha⟩ := hB p hple hndB _ hmem
    rcases Finset.mem_insert.mp ha with rfl | hC
    · exact ⟨e, Finset.mem_insert_self _ _, hd p hndd (bvpModPAssign n p) hha⟩
    · exact ⟨a, Finset.mem_insert_of_mem hC, hha⟩

/-- Elementary primorial lower bound via `Nat.two_pow_sub_one_le_three_mul_card_primes`
(`CslibFrontier/Foundations/NumberTheory/PrimeDensity.lean`): if every prime
`p ∈ [2 ^ (n - 1), 2 ^ n)` divides `B` (`0 < B < 2 ^ E`, `2 ≤ n`), then `2 ^ (n - 1) ≤ 6 * E`. -/
private theorem two_pow_sub_one_le_six_mul_of_forall_prime_dvd {n B E : ℕ} (hn : 2 ≤ n)
    (hBpos : 0 < B) (hBlt : B < 2 ^ E)
    (hdvd : ∀ p : ℕ, p.Prime → p ≤ 2 ^ n → p ∣ B) :
    2 ^ (n - 1) ≤ 6 * E := by
  let P : Finset ℕ := (Finset.Ico (2 ^ (n - 1)) (2 ^ n)).filter Nat.Prime
  have hprod_dvd : (∏ p ∈ P, p) ∣ B := by
    refine Finset.prod_primes_dvd B (fun p hp => (Finset.mem_filter.mp hp).2.prime) fun p hp => ?_
    obtain ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
    exact hdvd p hpr (Finset.mem_Ico.mp hIco).2.le
  have hprod_le : ∏ p ∈ P, p ≤ B := Nat.le_of_dvd hBpos hprod_dvd
  have hpow_le_prod : (2 ^ (n - 1)) ^ P.card ≤ ∏ p ∈ P, p := by
    calc (2 ^ (n - 1)) ^ P.card = ∏ _p ∈ P, 2 ^ (n - 1) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod fun p hp =>
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
  have h2pow : 2 ^ ((n - 1) * P.card) < 2 ^ E := by
    rw [pow_mul]
    exact hpow_le_prod.trans_lt (hprod_le.trans_lt hBlt)
  have hexp : (n - 1) * P.card < E := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2pow
  have hprime := Nat.two_pow_sub_one_le_three_mul_card_primes (by omega : 1 < n)
  have h1 : (n - 1) * 2 ^ (n - 1) ≤ (n - 1) * (3 * n * P.card) :=
    Nat.mul_le_mul_left (n - 1) hprime
  have h2 : (n - 1) * (3 * n * P.card) = 3 * n * ((n - 1) * P.card) := by ring
  have h3 : 3 * n * ((n - 1) * P.card) ≤ 3 * n * E := Nat.mul_le_mul_left _ hexp.le
  have h4 : n * 2 ^ (n - 1) ≤ 2 * ((n - 1) * 2 ^ (n - 1)) := by
    have : n ≤ 2 * (n - 1) := by omega
    calc n * 2 ^ (n - 1) ≤ (2 * (n - 1)) * 2 ^ (n - 1) := Nat.mul_le_mul_right _ this
      _ = 2 * ((n - 1) * 2 ^ (n - 1)) := by ring
  have h5 : n * 2 ^ (n - 1) ≤ n * (6 * E) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

/-- **Exponential DAG-Like `Res(lin_ℚ)` Binary-Coefficient Bit-Size Lower Bound for `BVP_0(n)`**
(library-original bit-size lower bound; does **not** formalize the clause-count theorem
[PartTzameret2020] ITCS 2020 Theorem 21 p. 19:22 / arXiv:1806.09383 Theorem 23 p. 23): for
**every `n ≥ 2`** and every canonical `Res(lin_ℚ)` refutation `ls` of
`1 + ∑_{i=0}^{n-1} 2^i x_i = 0` (`ResLin.IsProof`, with `Finset` contraction, syntactic weakening,
`tautZero`, `scaleContract`, and `simplify`),
`2 ^ (n - 1) ≤ 24 * (proofBitSize ls) ^ 2` (so `proofBitSize ls = Ω(2 ^ (n / 2))`). Proved via an
elementary mod-`p` Cramer-pivot / Hadamard bit-length argument; [PartTzameret2020] Theorem 21
proves a clause-count lower bound `2 ^ ((1 - 0.5 log₂ 3) n)` independent of
coefficient magnitudes via `|I(g)| · |K(g)| ≤ 3^n` and fat-clause translation, which remains open
here. -/
theorem two_pow_le_bitSize_sq_bvp {n : ℕ} (hn : 2 ≤ n) {ls : List (LinClause (Fin n) ℚ)}
    (hls : IsProof (bvpClauses n) ls) (hbot : (∅ : LinClause (Fin n) ℚ) ∈ ls) :
    2 ^ (n - 1) ≤ 24 * (proofBitSize ls) ^ 2 := by
  obtain ⟨B, hBpos, hBlt, hB⟩ := exists_badProd_unannotated hls
  have hdvd : ∀ p : ℕ, p.Prime → p ≤ 2 ^ n → p ∣ B := by
    intro p hp hple
    have : Fact p.Prime := ⟨hp⟩
    by_contra hnd
    obtain ⟨e, he, -⟩ := hB p hple hnd ∅ hbot
    exact absurd he (Finset.notMem_empty e)
  have h6 := two_pow_sub_one_le_six_mul_of_forall_prime_dvd hn hBpos hBlt hdvd
  have hlen := length_le_proofBitSize ls
  have hS1 : 1 ≤ proofBitSize ls := by
    have : 0 < ls.length := List.length_pos_of_mem hbot
    omega
  have hbound : ls.length * (1 + 2 * proofBitSize ls) + 1 ≤ 4 * (proofBitSize ls) ^ 2 := by
    have h1 : ls.length * (1 + 2 * proofBitSize ls) ≤
        proofBitSize ls * (1 + 2 * proofBitSize ls) := Nat.mul_le_mul_right _ hlen
    nlinarith
  omega

open Turing.MultiTapeTM in
/-- The exponential bound for the full list of signed, densely encoded rational clauses,
including all coefficient, equation and line boundaries. -/
theorem two_pow_le_encodedLength_sq_bvp {n : ℕ} (hn : 2 ≤ n) {ls : List (LinClause (Fin n) ℚ)}
    (hls : IsProof (bvpClauses n) ls) (hbot : (∅ : LinClause (Fin n) ℚ) ∈ ls) :
    2 ^ (n - 1) ≤ 24 * (encList (encLinClause encRat) ls).length ^ 2 :=
  (two_pow_le_bitSize_sq_bvp hn hls hbot).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (proofBitSize_le_length_encList_encLinClause ls) 2))

/-- The negative half `-∑_{i < n} 2^i x_i ≥ 1` of the Cutting Planes encoding of `BVP_0(n)`. -/
@[expose] noncomputable def bvpNegIneq (n : ℕ) : Ineq (Fin n) :=
  ⟨Finsupp.equivFunOnFinite.symm fun i : Fin n => -((2 : ℤ) ^ i.val), 1⟩

/-- The positive half `∑_{i < n} 2^i x_i ≥ -1` of the Cutting Planes encoding of `BVP_0(n)`. -/
@[expose] noncomputable def bvpPosIneq (n : ℕ) : Ineq (Fin n) :=
  ⟨Finsupp.equivFunOnFinite.symm fun i : Fin n => (2 : ℤ) ^ i.val, -1⟩

/-- The pair of Cutting Planes inequalities encoding `1 + ∑_{i < n} 2^i x_i = 0`. -/
@[expose] noncomputable def bvpIneqs (n : ℕ) : Set (Ineq (Fin n)) :=
  {bvpNegIneq n, bvpPosIneq n}

/-- **Explicit Cutting Planes refutation of `BVP_0(n)` with cubic coefficient cost:**
encoding `1 + ∑_{i < n} 2^i x_i = 0` as the two inequalities `∑ 2^i x_i ≥ -1` and
`-∑ 2^i x_i ≥ 1` (`bvpIneqs n`), adding `2^i * (x_i ≥ 0)` for `i = 0, …, n - 1` cancels every
variable and yields `0 ≥ 1` (`Ineq.contra`) in `3 * n + 1` lines at cost `O(n ^ 3)`. -/
theorem refutableInBitSize_bvp (n : ℕ) :
    CuttingPlanes.RefutableInBitSize (bvpIneqs n) ((3 * n + 1) * ((n + 1) * (n + 2))) := by
  let partIneq (k : ℕ) : Ineq (Fin n) :=
    ⟨Finsupp.equivFunOnFinite.symm fun i : Fin n => if i.val < k then 0 else -((2 : ℤ) ^ i.val), 1⟩
  have hbuild : ∀ (k : ℕ), k ≤ n →
      ∃ ls : List (Ineq (Fin n)),
        CuttingPlanes.IsProof (bvpIneqs n) ls ∧ partIneq k ∈ ls ∧ ls.length ≤ 3 * k + 1 ∧
        CuttingPlanes.maxWeight ls ≤ 2 ^ n := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : partIneq 0 = bvpNegIneq n := by
        ext i <;> simp [partIneq, bvpNegIneq, Finsupp.equivFunOnFinite]
      have hW : (bvpNegIneq n).maxWeight ≤ 2 ^ n := by
        rw [Ineq.maxWeight_le_iff]
        refine ⟨fun i => ?_, by simpa [bvpNegIneq] using Nat.one_le_two_pow⟩
        simp only [bvpNegIneq, Finsupp.equivFunOnFinite_symm_apply_apply, Int.natAbs_neg,
          Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl]
        exact Nat.pow_le_pow_right (by omega) i.isLt.le
      refine ⟨[bvpNegIneq n], CuttingPlanes.IsProof.nil.hyp (by simp [bvpIneqs]),
        by rw [heq]; exact List.mem_cons_self, le_rfl, ?_⟩
      simpa using hW
    | succ k ih =>
      intro hk
      obtain ⟨ls, hls, hm, hlen, hW⟩ := ih (by omega)
      let i₀ : Fin n := ⟨k, by omega⟩
      have h1 := hls.nonneg i₀
      have h2 := h1.smul (2 ^ k) (Nat.pow_pos (by omega)) List.mem_cons_self
      have h3 := h2.add (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) List.mem_cons_self
      have hadd : partIneq k + (2 ^ k) • Ineq.nonneg i₀ = partIneq (k + 1) := by
        ext i
        · simp only [partIneq, Ineq.coeff_add, Ineq.coeff_nsmul, Ineq.coeff_nonneg,
            add_apply, smul_apply, nsmul_eq_mul,
            Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.single_apply]
          by_cases hik : i.val < k
          · have hne : i₀ ≠ i := fun h => by subst h; simp [i₀] at hik
            simp [hik, hne.symm, show i.val < k + 1 by omega]
          · by_cases heq : i = i₀
            · subst heq; simp [i₀]
            · have hne : i₀ ≠ i := fun h => heq h.symm
              have hnot : ¬ i.val < k + 1 := by
                have : i.val ≠ k := fun h => heq (Fin.ext h)
                omega
              simp [hik, hne.symm, hnot]
        · simp [partIneq]
      rw [hadd] at h3
      refine ⟨_, h3, List.mem_cons_self, by simp only [List.length_cons]; omega, ?_⟩
      rw [CuttingPlanes.maxWeight_cons, CuttingPlanes.maxWeight_cons, CuttingPlanes.maxWeight_cons]
      have hW_p : (partIneq (k + 1)).maxWeight ≤ 2 ^ n := by
        rw [Ineq.maxWeight_le_iff]
        refine ⟨fun i => ?_, by simpa [partIneq] using Nat.one_le_two_pow⟩
        simp only [partIneq, Finsupp.equivFunOnFinite_symm_apply_apply]
        split_ifs
        · simp
        · simp only [Int.natAbs_neg, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl]
          exact Nat.pow_le_pow_right (by omega) i.isLt.le
      have hW_s : ((2 ^ k) • Ineq.nonneg i₀).maxWeight ≤ 2 ^ n := by
        rw [Ineq.maxWeight_nsmul]
        have : (Ineq.nonneg i₀).maxWeight = 1 := by
          rw [Ineq.maxWeight, Ineq.bound_nonneg]; simp [Ineq.maxCoeff, Ineq.coeff_nonneg]
        rw [this, mul_one]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hW_nn : (Ineq.nonneg i₀).maxWeight ≤ 2 ^ n := by
        rw [Ineq.maxWeight_le_iff]
        refine ⟨fun i => ?_, by simp⟩
        rw [Ineq.coeff_nonneg, Finsupp.single_apply]
        split_ifs
        · simpa using Nat.one_le_two_pow
        · simp
      exact max_le hW_p (max_le hW_s (max_le hW_nn hW))
  obtain ⟨ls, hls, hm, hlen, hW⟩ := hbuild n le_rfl
  have hcontra : partIneq n = Ineq.contra := by
    ext i
    · simp [partIneq]
    · rfl
  rw [hcontra] at hm
  refine ⟨ls, hls, hm, ?_⟩
  have hbs := CuttingPlanes.bitSize_le_of_bounds (CuttingPlanes.maxSupport_le_fintype ls) hW
  rw [Fintype.card_fin, Nat.log_pow (by omega : 1 < 2)] at hbs
  exact hbs.trans (Nat.mul_le_mul_right _ hlen)

/-- **Unconditional Coefficient-Cost Non-Simulation `CP ≰ Res(lin_ℚ)` on `BVP_0(n)`:**
Cutting Planes refutes `BVP_0(n)` at coefficient cost `O(n ^ 3)` (`refutableInBitSize_bvp`). Every
DAG-like `Res(lin_ℚ)` refutation requires `Ω(2 ^ (n / 2))` coefficient cost
(`two_pow_le_bitSize_sq_bvp`, a library-original binary-coefficient bit-size bound rather than the
separate clause-count theorem of [PartTzameret2020] Theorem 21)—no `PolynomiallyBounded` function
bounds the rational proof cost in terms of the Cutting Planes coefficient cost. -/
theorem not_exists_polynomiallyBounded_simulates_cuttingPlanes_bvp :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ n ≥ 2, ∀ B, CuttingPlanes.RefutableInBitSize (bvpIneqs n) B →
        ∃ ls : List (LinClause (Fin n) ℚ),
          IsProof (bvpClauses n) ls ∧ (∅ : LinClause (Fin n) ℚ) ∈ ls ∧ proofBitSize ls ≤ f B := by
  rintro ⟨f, hf, hsim⟩
  have hg : PolynomiallyBounded fun k =>
      24 * (f ((3 * (k + 2) + 1) * (((k + 2) + 1) * ((k + 2) + 2)))) ^ 2 := by
    have harg : PolynomiallyBounded fun k =>
        (3 * (k + 2) + 1) * (((k + 2) + 1) * ((k + 2) + 2)) := by fun_prop
    have hf' : PolynomiallyBounded fun k =>
        f ((3 * (k + 2) + 1) * (((k + 2) + 1) * ((k + 2) + 2))) := hf.comp harg
    fun_prop
  obtain ⟨k, hk⟩ := hg.eventually_lt_two_pow.exists
  let n := k + 2
  obtain ⟨ls, hls, hbot, hsz⟩ := hsim n (by omega) _ (refutableInBitSize_bvp n)
  have hlb := two_pow_le_bitSize_sq_bvp (by omega : 2 ≤ n) hls hbot
  have h1 : 2 ^ (k + 1) ≤
      24 * (f ((3 * (k + 2) + 1) * (((k + 2) + 1) * ((k + 2) + 2)))) ^ 2 := by
    have : (proofBitSize ls) ^ 2 ≤
        (f ((3 * (k + 2) + 1) * (((k + 2) + 1) * ((k + 2) + 2)))) ^ 2 :=
      Nat.pow_le_pow_left hsz 2
    have hn1 : n - 1 = k + 1 := by omega
    rw [hn1] at hlb
    omega
  have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

end SubsetSumModP

end ResLin

end Cslib.Logic.PL
