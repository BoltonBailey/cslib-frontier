/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Parity
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Positivstellensatz
public import CslibFrontier.Logics.Propositional.CuttingPlanes.ChvatalRank
public import CslibFrontier.Logics.Propositional.LineProof
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Pigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.TseitinExpander
import CslibFrontier.Logics.Propositional.Resolution.Pigeonhole
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lovász–Schrijver (`LS`, `LS_+`) and Dynamic Positivstellensatz Proof Systems

This module formalizes the Lovász–Schrijver lift-and-project calculi (`LS`, `LS_+`, plus the
fractional box-lift subsystem `boxLift`) [LovaszSchrijver1991] and degree-bounded dynamic
Positivstellensatz derivations [GrigorievHirschPasechnik2002], compares dynamic derivations with
static Positivstellensatz (`SOS.Psatz`), and establishes unconditional rank, degree, and size lower
bounds and separations.

## Main definitions and results

1. **Lovász–Schrijver calculi (`LS`):**
   - `LS.Variant`, `LS.rules`, `LS.IsProof`, `LS.DerivableInSize`, `LS.RefutableInSize`,
     `LS.InRound`: variants (`boxLift ≤ ls ≤ lsPlus`), line proofs, size bounds, and round
     hierarchy.
   - `LS.IsProof.eval_nonneg_of_bool`, `LS.RefutableInSize.not_satisfiable`,
     `LS.IsProof.eval_nonneg_of_box`: soundness over `{0, 1}^V` and fractional `[0, 1]^V`
     soundness of `boxLift`.
   - `LS.InRound.exists_isProof`, `LS.IsProof.inRound`: exact equivalence between `LS.InRound`
     and `LS.IsProof`.
   - `CNF.IsProof.ls`, `CNF.RefutableInSize.ls`, `LS.exists_refutableInSize_iff_not_satisfiable`:
     polynomial simulation of resolution and completeness for `LS` and `LS_+`.

2. **Dynamic Positivstellensatz (`DynamicPsatz`) and comparison with static `SOS.Psatz`:**
   - `DynamicPsatz.rules`, `DynamicPsatz.IsProof`, `DynamicPsatz.RefutableInDegree`,
     `DynamicPsatz.RefutableInDegreeAndSize`, `LS.IsProof.toDynamicPsatz`,
     `DynamicPsatz.refutableInDegree_two_iff_not_satisfiable`: dynamic Positivstellensatz
     [GrigorievHirschPasechnik2002] and degree-`2` completeness over Boolean axioms via
     `Resolution ≤_p LS ≤_p DynamicPsatz (deg 2)`.
   - `SOS.Psatz.RefutableInDegree.toDynamicPsatz`,
     `DynamicPsatz.exists_refutableInDegree_iff_static`: static-to-dynamic equal-degree simulation
     and eventual equivalence.
   - `DynamicPsatz.FormalRefutable`, `DynamicPsatz.formalRefutable_iff_static`,
     `DynamicPsatz.exists_forall_dynamicPsatz_formalRefutable_le`: formal-degree-tracked dynamic
     Positivstellensatz coincides with static `SOS.Psatz.RefutableInDegree` at every degree and
     inherits the unconditional `Ω(n)` degree lower bound on expander Tseitin systems.
   - `DynamicPsatz.exists_dynamicPsatz_two_and_not_static_two`: fixed-degree separation
     `StaticPsatz (deg 2) ⊊ DynamicPsatz (deg 2)`.

3. **Unconditional rank, degree, and size lower bounds and separations:**
   - `halfCubeCornerSysPolys`, `halfCubeCornerSysPolys_rank_exact_n`,
     `halfCubeCornerSysPolys_not_refutable_boxLift`: exact `LS` and `LS_+` rank `n` on the
     Chvátal–Cook–Hartmann half-cube corner system (matching [ChvatalCookHartmann1989] for
     Chvátal–Gomory rank), plus separation `boxLift ⊊ LS`.
   - `pigeonhole_inRound_lsPlus_one`, `pigeonhole_lsPlus_refutableInSize`,
     `pigeonhole_ls_rank_ge`, `not_exists_polynomiallyBounded_resolution_of_lsPlus`: linear rank
     separation `LS ⊊ LS_+` on `PHP^{n+1}_n` [GrigorievHirschPasechnik2002] (`LS_+` refutes
     `PHP^m_n` for `m > n` in round `1` and size `≤ 6 * (n + 1) * (m + 1) ^ 2`, whereas `LS`
     requires rank at least `n - 1`), and via [Haken][Haken1985] no polynomially bounded
     simulation of `LS_+` by resolution.

## Scope

* **Distinction between `LS.Variant.boxLift` and `LS_0` (`N_0`):**
  In [LovaszSchrijver1991], the operator `N_0` retains the diagonal Boolean equations `xᵥ² = xᵥ`
  (omitting only symmetry `Y = Yᵀ` of the lifted matrix), whereas `LS.Variant.boxLift` omits
  `±(xᵥ² - xᵥ)` altogether and is sound over `[0, 1]^n`. Accordingly, `boxLift` is strictly
  weaker than `LS_0` (`N_0`), and `halfCubeCornerSysPolys_not_refutable_boxLift` separates
  `boxLift` (not `LS_0`) from `LS`.
* **Distinction between `DynamicPsatz.FormalRefutable` and `DynamicPsatz.RefutableInDegree`:**
  `DynamicPsatz.FormalRefutable` tracks formal degree `k₁ + k₂ ≤ d` across multiplications,
  preventing degree-cancellation shortcuts and matching static `SOS.Psatz.RefutableInDegree` at
  every degree (`formalRefutable_iff_static`). The `Ω(n)` expander Tseitin lower bound
  (`exists_forall_dynamicPsatz_formalRefutable_le`) applies to `FormalRefutable`; total-degree
  dynamic Positivstellensatz (`RefutableInDegree`) is strictly stronger at fixed degree
  (`exists_dynamicPsatz_two_and_not_static_two`) and degree-`2` complete for Boolean CNFs
  (`refutableInDegree_two_iff_not_satisfiable`).

## References

* [L. Lovász, A. Schrijver, *Cones of matrices and set-functions and 0-1 optimization*]
  [LovaszSchrijver1991]
* [D. Grigoriev, E. A. Hirsch, D. V. Pasechnik, *Complexity of semialgebraic proofs*]
  [GrigorievHirschPasechnik2002]
* [B. Barak, D. Steurer, *Proofs, beliefs, and algorithms through the lens of sum-of-squares*,
  lecture notes][BarakSteurer2016]
* [V. Chvátal, W. Cook, M. Hartmann, *On cutting-plane proofs in combinatorial
  optimization*][ChvatalCookHartmann1989]
* [A. Haken, *The intractability of resolution*][Haken1985]
-/

public section

open MvPolynomial Finset

namespace Cslib.Logic.PL

/-! ## Section 1: Lovász–Schrijver Calculi (`boxLift`, `LS`, `LS_+`) -/

namespace LS

/-- Variants of the lift-and-project proof system:
* `boxLift`: fractional box-lift subsystem without Boolean diagonal equations `xᵥ² - xᵥ = 0` or
  PSD squares (sound over `[0, 1]^n`; strictly weaker than `LS_0` in [LovaszSchrijver1991]),
* `ls`: Lovász–Schrijver `LS` with `±(xᵥ² - xᵥ)` diagonal axioms,
* `lsPlus`: Lovász–Schrijver `LS_+`, additionally with nonnegative weighted squares `c · s²` of
  degree-`≤ 1` polynomials. -/
inductive Variant : Type
  | boxLift
  | ls
  | lsPlus
  deriving DecidableEq

/-- Whether Boolean diagonal equations `±(xᵥ² - xᵥ)` are available. -/
@[expose] def Variant.hasBool : Variant → Bool
  | .boxLift => false
  | .ls => true
  | .lsPlus => true

/-- Whether degree-`≤ 2` sum-of-squares axioms `c · s²` (`deg s ≤ 1`) are available. -/
@[expose] def Variant.hasSq : Variant → Bool
  | .boxLift => false
  | .ls => false
  | .lsPlus => true

/-- Strength order `k₁ ≤ k₂` (`boxLift ≤ ls ≤ lsPlus`) on lift-and-project variants. -/
@[expose] def Variant.Le (k₁ k₂ : Variant) : Prop :=
  (k₁.hasBool = true → k₂.hasBool = true) ∧ (k₁.hasSq = true → k₂.hasSq = true)

/-- `boxLift` is the weakest lift-and-project variant. -/
theorem Variant.boxLift_le (k : Variant) : Variant.Le .boxLift k :=
  ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- `lsPlus` is the strongest lift-and-project variant. -/
theorem Variant.le_lsPlus (k : Variant) : Variant.Le k .lsPlus :=
  ⟨fun _ => rfl, fun _ => rfl⟩

section ProofSystem

variable (k : Variant) {V R : Type*} [CommRing R] [LinearOrder R]

/-- Constructors for `LS.rules`. -/
inductive Rule (k : Variant) (V R : Type*) [CommRing R] [LinearOrder R] :
    LineRule (MvPolynomial V R) → Prop where
  | nonneg (v : V) : Rule k V R ⟨[], X v⟩
  | leOne (v : V) : Rule k V R ⟨[], 1 - X v⟩
  | const {c : R} (hc : 0 ≤ c) : Rule k V R ⟨[], C c⟩
  | boolPos (hk : k.hasBool = true) (v : V) : Rule k V R ⟨[], X v ^ 2 - X v⟩
  | boolNeg (hk : k.hasBool = true) (v : V) : Rule k V R ⟨[], X v - X v ^ 2⟩
  | sq (hk : k.hasSq = true) {c : R} (s : MvPolynomial V R) (hc : 0 ≤ c)
      (hs : s.totalDegree ≤ 1) : Rule k V R ⟨[], C c * s ^ 2⟩
  | add (p q : MvPolynomial V R) : Rule k V R ⟨[p, q], p + q⟩
  | smul {c : R} (hc : 0 ≤ c) (p : MvPolynomial V R) : Rule k V R ⟨[p], C c * p⟩
  | mulX (v : V) {p : MvPolynomial V R} (hp : p.totalDegree ≤ 1) : Rule k V R ⟨[p], X v * p⟩
  | mulOneSubX (v : V) {p : MvPolynomial V R} (hp : p.totalDegree ≤ 1) :
      Rule k V R ⟨[p], (1 - X v) * p⟩

/-- The **inference rules of the lift-and-project calculi (`boxLift`, `LS`, `LS_+`)**:
box constraints `xᵥ ≥ 0` and `1 - xᵥ ≥ 0`, nonnegative scalars `C c`, optional diagonal Boolean
equations `±(xᵥ² - xᵥ)`, optional linear squares `c · s²`, positive combinations, and
lift-multiplication of linear (`totalDegree ≤ 1`) lines by `xᵥ` or `1 - xᵥ`. -/
@[expose] def rules (V R : Type*) [CommRing R] [LinearOrder R] :
    Set (LineRule (MvPolynomial V R)) :=
  {r | Rule k V R r}

/-- A **Lovász–Schrijver proof** in variant `k` from inequality hypotheses `Γ`, listed from its
last line to its first. -/
@[expose] def IsProof (Γ : Set (MvPolynomial V R)) (ls : List (MvPolynomial V R)) : Prop :=
  LineProof (rules k V R) Γ ls

/-- Derivability of `p` in variant `k` from `Γ` in at most `s` lines. -/
@[expose] def DerivableInSize (Γ : Set (MvPolynomial V R)) (p : MvPolynomial V R)
    (s : ℕ) : Prop :=
  ∃ ls, IsProof k Γ ls ∧ p ∈ ls ∧ ls.length ≤ s

/-- Refutability (`-1 ≥ 0`) in variant `k` from `Γ` in at most `s` lines. -/
@[expose] def RefutableInSize (Γ : Set (MvPolynomial V R)) (s : ℕ) : Prop :=
  DerivableInSize k Γ (-1) s

end ProofSystem

section Properties

variable {k k' : Variant} {V R : Type*} [CommRing R] [LinearOrder R]
  {Γ Δ : Set (MvPolynomial V R)} {ls ls' : List (MvPolynomial V R)}

private theorem rules_subset_of_le (hle : Variant.Le k k') :
    rules k V R ⊆ rules k' V R := by
  intro r hr
  cases hr with
  | nonneg v => exact Rule.nonneg v
  | leOne v => exact Rule.leOne v
  | const hc => exact Rule.const hc
  | boolPos hk v => exact Rule.boolPos (hle.1 hk) v
  | boolNeg hk v => exact Rule.boolNeg (hle.1 hk) v
  | sq hk s hc hs => exact Rule.sq (hle.2 hk) s hc hs
  | add p q => exact Rule.add p q
  | smul hc p => exact Rule.smul hc p
  | mulX v hp => exact Rule.mulX v hp
  | mulOneSubX v hp => exact Rule.mulOneSubX v hp

/-- Monotonicity of `LS.IsProof` along the variant order `boxLift ≤ ls ≤ lsPlus`. -/
theorem IsProof.mono_variant (hle : Variant.Le k k') (h : IsProof k Γ ls) :
    IsProof k' Γ ls :=
  LineProof.mono_rules h (rules_subset_of_le hle)

/-- Monotonicity of `LS.RefutableInSize` along the variant order `boxLift ≤ ls ≤ lsPlus`. -/
theorem RefutableInSize.mono_variant (hle : Variant.Le k k') {s : ℕ}
    (h : RefutableInSize k Γ s) : RefutableInSize k' Γ s :=
  let ⟨ls, hp, hm, hlen⟩ := h
  ⟨ls, hp.mono_variant hle, hm, hlen⟩

private theorem IsProof.mono_hyp (h : IsProof k Γ ls) (hΓ : Γ ⊆ Δ) : IsProof k Δ ls :=
  LineProof.mono_hyp h hΓ

private theorem IsProof.append (h : IsProof k Γ ls) (h' : IsProof k Γ ls') :
    IsProof k Γ (ls ++ ls') :=
  LineProof.append h h'

private theorem IsProof.nil : IsProof k Γ [] := LineProof.nil
private theorem IsProof.hyp (h : IsProof k Γ ls) {p : MvPolynomial V R} (hp : p ∈ Γ) :
    IsProof k Γ (p :: ls) := LineProof.hyp h hp
private theorem IsProof.nonneg (h : IsProof k Γ ls) (v : V) : IsProof k Γ (X v :: ls) :=
  LineProof.step h (Rule.nonneg v) (by simp)
private theorem IsProof.leOne (h : IsProof k Γ ls) (v : V) : IsProof k Γ ((1 - X v) :: ls) :=
  LineProof.step h (Rule.leOne v) (by simp)
private theorem IsProof.const (h : IsProof k Γ ls) {c : R} (hc : 0 ≤ c) :
    IsProof k Γ (C c :: ls) :=
  LineProof.step h (Rule.const hc) (by simp)
private theorem IsProof.boolPos (hk : k.hasBool = true) (h : IsProof k Γ ls) (v : V) :
    IsProof k Γ ((X v ^ 2 - X v) :: ls) :=
  LineProof.step h (Rule.boolPos hk v) (by simp)
private theorem IsProof.boolNeg (hk : k.hasBool = true) (h : IsProof k Γ ls) (v : V) :
    IsProof k Γ ((X v - X v ^ 2) :: ls) :=
  LineProof.step h (Rule.boolNeg hk v) (by simp)
private theorem IsProof.sq (hk : k.hasSq = true) (h : IsProof k Γ ls) {c : R}
    (s : MvPolynomial V R) (hc : 0 ≤ c) (hs : s.totalDegree ≤ 1) :
    IsProof k Γ ((C c * s ^ 2) :: ls) :=
  LineProof.step h (Rule.sq hk s hc hs) (by simp)
private theorem IsProof.add (h : IsProof k Γ ls) {p q : MvPolynomial V R}
    (hp : p ∈ ls) (hq : q ∈ ls) : IsProof k Γ ((p + q) :: ls) :=
  LineProof.step h (Rule.add p q) (by simp [hp, hq])
private theorem IsProof.smul (h : IsProof k Γ ls) {c : R} (hc : 0 ≤ c) {p : MvPolynomial V R}
    (hp : p ∈ ls) : IsProof k Γ ((C c * p) :: ls) :=
  LineProof.step h (Rule.smul hc p) (by simp [hp])
private theorem IsProof.mulX (h : IsProof k Γ ls) (v : V) {p : MvPolynomial V R}
    (hdeg : p.totalDegree ≤ 1) (hp : p ∈ ls) : IsProof k Γ ((X v * p) :: ls) :=
  LineProof.step h (Rule.mulX v hdeg) (by simp [hp])
private theorem IsProof.mulOneSubX (h : IsProof k Γ ls) (v : V) {p : MvPolynomial V R}
    (hdeg : p.totalDegree ≤ 1) (hp : p ∈ ls) : IsProof k Γ (((1 - X v) * p) :: ls) :=
  LineProof.step h (Rule.mulOneSubX v hdeg) (by simp [hp])

private theorem IsProof.eval_nonneg_aux [IsStrictOrderedRing R] (h : IsProof k Γ ls)
    {x : V → R} (h0 : ∀ v, 0 ≤ x v) (h1 : ∀ v, x v ≤ 1)
    (hbool : k.hasBool = true → ∀ v, x v ^ 2 = x v)
    (hΓ : ∀ f ∈ Γ, 0 ≤ eval x f) : ∀ p ∈ ls, 0 ≤ eval x p := by
  refine LineProof.holds h hΓ fun r hr hp => ?_
  cases hr with
  | nonneg v => simpa using h0 v
  | leOne v => simpa [sub_nonneg] using h1 v
  | const hc => simpa using hc
  | boolPos hk v => simp [hbool hk v]
  | boolNeg hk v => simp [hbool hk v]
  | sq _ s hc _ =>
    rw [map_mul, eval_C, map_pow]
    exact mul_nonneg hc (sq_nonneg _)
  | add p q =>
    rw [map_add]
    exact add_nonneg (hp p (by simp)) (hp q (by simp))
  | smul hc p =>
    rw [map_mul, eval_C]
    exact mul_nonneg hc (hp p (by simp))
  | mulX v _ =>
    rw [map_mul, eval_X]
    exact mul_nonneg (h0 v) (hp _ (by simp))
  | mulOneSubX v _ =>
    rw [map_mul, map_sub, map_one, eval_X]
    exact mul_nonneg (sub_nonneg.2 (h1 v)) (hp _ (by simp))

/-- Every `boxLift` line proof preserves fractional box satisfaction `0 ≤ xᵥ ≤ 1`. -/
theorem IsProof.eval_nonneg_of_box [IsStrictOrderedRing R] (h : IsProof .boxLift Γ ls)
    {x : V → R} (h0 : ∀ v, 0 ≤ x v) (h1 : ∀ v, x v ≤ 1)
    (hΓ : ∀ f ∈ Γ, 0 ≤ eval x f) : ∀ p ∈ ls, 0 ≤ eval x p :=
  h.eval_nonneg_aux h0 h1 (fun hk => by cases hk) hΓ

/-- **Boolean soundness of `boxLift`, `LS`, `LS_+`**: over a strictly ordered commutative ring,
every derived line evaluates to `≥ 0` at every `0/1` assignment satisfying `Γ`. -/
theorem IsProof.eval_nonneg_of_bool [IsStrictOrderedRing R] (h : IsProof k Γ ls)
    {σ : V → Bool} (hΓ : ∀ f ∈ Γ, 0 ≤ eval (fun v => ((σ v).toInt : R)) f) :
    ∀ p ∈ ls, 0 ≤ eval (fun v => ((σ v).toInt : R)) p :=
  h.eval_nonneg_aux
    (fun v => by cases σ v <;> simp [Bool.toInt])
    (fun v => by cases σ v <;> simp [Bool.toInt])
    (fun _ v => by cases σ v <;> simp [Bool.toInt])
    hΓ

/-- Refutable systems have no `0/1` solution. -/
theorem RefutableInSize.not_exists_eval_bool [IsStrictOrderedRing R] {s : ℕ}
    (h : RefutableInSize k Γ s) :
    ¬ ∃ σ : V → Bool, ∀ f ∈ Γ, 0 ≤ eval (fun v => ((σ v).toInt : R)) f := by
  rintro ⟨σ, hσ⟩
  obtain ⟨ls, hp, hneg, -⟩ := h
  have hnn := hp.eval_nonneg_of_bool hσ _ hneg
  simp only [map_neg, map_one] at hnn
  linarith [zero_lt_one (α := R)]

/-- **CNF soundness of `boxLift`, `LS`, and `LS_+`**: a CNF formula refutable in `boxLift`, `LS`,
or `LS_+` is unsatisfiable. -/
theorem RefutableInSize.not_satisfiable [DecidableEq V] [IsStrictOrderedRing R]
    {φ : CNF V} {s : ℕ}
    (h : RefutableInSize k (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial V R)) s) :
    ¬ φ.Satisfiable := by
  intro ⟨σ, hσ⟩
  apply h.not_exists_eval_bool
  refine ⟨σ, ?_⟩
  rw [SOS.Psatz.forall_mem_cnfIneqs_iff]
  refine ⟨fun c hc => ?_, fun v => ?_, fun v => ?_⟩
  · rw [← Ineq.holds_iff_eval_toPoly_nonneg]
    exact (CNF.holds_toIneqs_iff σ φ).2 hσ _ (CNF.toIneq_mem_toIneqs hc)
  · rw [← Ineq.toPoly_nonneg (R := R), ← Ineq.holds_iff_eval_toPoly_nonneg]
    exact Ineq.holds_nonneg σ v
  · rw [← Ineq.toPoly_leOne (R := R), ← Ineq.holds_iff_eval_toPoly_nonneg]
    exact Ineq.holds_leOne σ v

end Properties

/-! ## Section 2: Lovász–Schrijver Lift-and-Project Round Hierarchy (`InRound`) -/

/-- The `r`-th Lovász–Schrijver lift-and-project closure `InRound k Γ r p`:
* Round `0` contains `Γ`, box constraints `X v`, `1 - X v`, nonnegative scalars `C c`, optional
  `±(X v ^ 2 - X v)` (if `k.hasBool`), and optional linear squares `C c * s ^ 2` (if `k.hasSq`).
* Every round is closed under `+` and `C c * _` (`0 ≤ c`).
* Round `r → r + 1` includes `lift` and lifting any round-`r` **linear** (`totalDegree ≤ 1`)
  inequality `p` by `X v` or `1 - X v`. -/
inductive InRound (k : Variant) {V R : Type*} [CommRing R] [LinearOrder R]
    (Γ : Set (MvPolynomial V R)) : ℕ → MvPolynomial V R → Prop where
  | hyp {p : MvPolynomial V R} (hp : p ∈ Γ) : InRound k Γ 0 p
  | nonneg (v : V) : InRound k Γ 0 (X v)
  | leOne (v : V) : InRound k Γ 0 (1 - X v)
  | const {c : R} (hc : 0 ≤ c) : InRound k Γ 0 (C c)
  | boolPos (hk : k.hasBool = true) (v : V) : InRound k Γ 0 (X v ^ 2 - X v)
  | boolNeg (hk : k.hasBool = true) (v : V) : InRound k Γ 0 (X v - X v ^ 2)
  | sq (hk : k.hasSq = true) {c : R} (s : MvPolynomial V R) (hc : 0 ≤ c)
      (hs : s.totalDegree ≤ 1) : InRound k Γ 0 (C c * s ^ 2)
  | lift {r : ℕ} {p : MvPolynomial V R} (h : InRound k Γ r p) : InRound k Γ (r + 1) p
  | add {r : ℕ} {p q : MvPolynomial V R} (hp : InRound k Γ r p) (hq : InRound k Γ r q) :
      InRound k Γ r (p + q)
  | smul {r : ℕ} {c : R} (hc : 0 ≤ c) {p : MvPolynomial V R} (hp : InRound k Γ r p) :
      InRound k Γ r (C c * p)
  | mulX {r : ℕ} (v : V) {p : MvPolynomial V R} (hp : p.totalDegree ≤ 1)
      (h : InRound k Γ r p) : InRound k Γ (r + 1) (X v * p)
  | mulOneSubX {r : ℕ} (v : V) {p : MvPolynomial V R} (hp : p.totalDegree ≤ 1)
      (h : InRound k Γ r p) : InRound k Γ (r + 1) ((1 - X v) * p)

section InRound

variable {k k' : Variant} {V R : Type*} [CommRing R] [LinearOrder R]
  {Γ : Set (MvPolynomial V R)}

/-- Monotonicity of `InRound` in the round index `r₁ ≤ r₂`. -/
theorem InRound.mono_round {r₁ r₂ : ℕ} {p : MvPolynomial V R}
    (hle : r₁ ≤ r₂) (h : InRound k Γ r₁ p) : InRound k Γ r₂ p := by
  induction hle with
  | refl => exact h
  | step _ ih => exact .lift ih

/-- Monotonicity of `InRound` along the variant order `boxLift ≤ ls ≤ lsPlus`. -/
theorem InRound.mono_variant (hle : Variant.Le k k') {r : ℕ} {p : MvPolynomial V R}
    (h : InRound k Γ r p) : InRound k' Γ r p := by
  induction h with
  | hyp hp => exact .hyp hp
  | nonneg v => exact .nonneg v
  | leOne v => exact .leOne v
  | const hc => exact .const hc
  | boolPos hk v => exact .boolPos (hle.1 hk) v
  | boolNeg hk v => exact .boolNeg (hle.1 hk) v
  | sq hk s hc hs => exact .sq (hle.2 hk) s hc hs
  | lift _ ih => exact .lift ih
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | smul hc _ ih => exact .smul hc ih
  | mulX v hp _ ih => exact .mulX v hp ih
  | mulOneSubX v hp _ ih => exact .mulOneSubX v hp ih

private theorem InRound.sum {ι : Type*} (s : Finset ι) {r : ℕ} {f : ι → MvPolynomial V R}
    (hf : ∀ i ∈ s, InRound k Γ r (f i)) : InRound k Γ r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InRound.mono_round (Nat.zero_le r) (.const (R := R) le_rfl)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

/-- Every `InRound` derivation converts into a finite `LS.IsProof` line derivation. -/
theorem InRound.exists_isProof {r : ℕ} {p : MvPolynomial V R} (h : InRound k Γ r p) :
    ∃ ls, IsProof k Γ ls ∧ p ∈ ls := by
  induction h with
  | hyp hp => exact ⟨[_], IsProof.nil.hyp hp, List.mem_cons_self⟩
  | nonneg v => exact ⟨[X v], .nonneg .nil v, List.mem_cons_self⟩
  | leOne v => exact ⟨[1 - X v], .leOne .nil v, List.mem_cons_self⟩
  | const hc => exact ⟨[C _], .const .nil hc, List.mem_cons_self⟩
  | boolPos hk v => exact ⟨[_], .boolPos hk .nil v, List.mem_cons_self⟩
  | boolNeg hk v => exact ⟨[_], .boolNeg hk .nil v, List.mem_cons_self⟩
  | sq hk s hc hs => exact ⟨[_], .sq hk .nil s hc hs, List.mem_cons_self⟩
  | lift _ ih => exact ih
  | add _ _ ih1 ih2 =>
    obtain ⟨ls₁, h₁, hm₁⟩ := ih1
    obtain ⟨ls₂, h₂, hm₂⟩ := ih2
    exact ⟨(_ + _) :: (ls₁ ++ ls₂),
      (h₁.append h₂).add (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂),
      List.mem_cons_self⟩
  | smul hc _ ih =>
    obtain ⟨ls, hls, hm⟩ := ih
    exact ⟨(_ * _) :: ls, hls.smul hc hm, List.mem_cons_self⟩
  | mulX v hp _ ih =>
    obtain ⟨ls, hls, hm⟩ := ih
    exact ⟨(_ * _) :: ls, hls.mulX v hp hm, List.mem_cons_self⟩
  | mulOneSubX v hp _ ih =>
    obtain ⟨ls, hls, hm⟩ := ih
    exact ⟨(_ * _) :: ls, hls.mulOneSubX v hp hm, List.mem_cons_self⟩

/-- Every line of a `LS.IsProof` derivation lies in `InRound k Γ ls.length`. -/
theorem IsProof.inRound {ls : List (MvPolynomial V R)} (h : IsProof k Γ ls) :
    ∀ p ∈ ls, InRound k Γ ls.length p := by
  induction h with
  | nil => intro _ hp; cases hp
  | hyp _ hx ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hm
    · exact (InRound.hyp hx).mono_round (Nat.zero_le _)
    · exact (ih p hm).lift
  | @step ls r _ hr hprem ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hm
    · cases hr with
      | nonneg v => exact (InRound.nonneg v).mono_round (Nat.zero_le _)
      | leOne v => exact (InRound.leOne v).mono_round (Nat.zero_le _)
      | const hc => exact (InRound.const hc).mono_round (Nat.zero_le _)
      | boolPos hk v => exact (InRound.boolPos hk v).mono_round (Nat.zero_le _)
      | boolNeg hk v => exact (InRound.boolNeg hk v).mono_round (Nat.zero_le _)
      | sq hk s hc hs => exact (InRound.sq hk s hc hs).mono_round (Nat.zero_le _)
      | add a b => exact ((ih a (hprem a (by simp))).add (ih b (hprem b (by simp)))).lift
      | smul hc a => exact ((ih a (hprem a (by simp))).smul hc).lift
      | mulX v hd => exact (ih _ (hprem _ (by simp))).mulX v hd
      | mulOneSubX v hd => exact (ih _ (hprem _ (by simp))).mulOneSubX v hd
    · exact (ih p hm).lift

/-- Soundness of `InRound` on `0/1` solutions. -/
theorem InRound.eval_nonneg_of_bool [IsStrictOrderedRing R] {r : ℕ} {p : MvPolynomial V R}
    (h : InRound k Γ r p) {σ : V → Bool}
    (hΓ : ∀ f ∈ Γ, 0 ≤ eval (fun v => ((σ v).toInt : R)) f) :
    0 ≤ eval (fun v => ((σ v).toInt : R)) p :=
  let ⟨_, hls, hm⟩ := h.exists_isProof
  hls.eval_nonneg_of_bool hΓ _ hm

/-- Fractional `[0, 1]` box soundness of the `boxLift` round hierarchy. -/
theorem InRound.eval_nonneg_of_box [IsStrictOrderedRing R] {r : ℕ} {p : MvPolynomial V R}
    (h : InRound .boxLift Γ r p) {x : V → R} (h0 : ∀ v, 0 ≤ x v) (h1 : ∀ v, x v ≤ 1)
    (hΓ : ∀ f ∈ Γ, 0 ≤ eval x f) : 0 ≤ eval x p :=
  let ⟨_, hls, hm⟩ := h.exists_isProof
  hls.eval_nonneg_of_box h0 h1 hΓ _ hm

end InRound

/-! ## Section 3: Polynomial Simulation `Resolution ≤_p LS` and Completeness -/

section ResolutionSim

variable {V R : Type*} [DecidableEq V] [CommRing R] [LinearOrder R]

private noncomputable def litPoly {V R : Type*} [CommRing R] (l : Literal V) :
    MvPolynomial V R :=
  bif l.2 then X l.1 else 1 - X l.1

omit [DecidableEq V] [LinearOrder R] in
private theorem litPoly_totalDegree_le (l : Literal V) :
    (litPoly (R := R) l).totalDegree ≤ 1 := by
  rcases l with ⟨v, _ | _⟩ <;> simp only [litPoly, Bool.cond_false, Bool.cond_true] <;> total_degree

omit [DecidableEq V] in
private theorem litPoly_grows {k : Variant} {Γ : Set (MvPolynomial V R)}
    {ls : List (MvPolynomial V R)} (h : IsProof k Γ ls) (l : Literal V) :
    ∃ ls', LineProof.Grows (rules k V R) Γ ls ls' 1 ∧ litPoly l ∈ ls' := by
  rcases l with ⟨v, _ | _⟩
  · exact ⟨(1 - X v) :: ls, LineProof.Grows.step h (Rule.leOne v) (by simp),
      List.mem_cons_self⟩
  · exact ⟨X v :: ls, LineProof.Grows.step h (Rule.nonneg v) (by simp), List.mem_cons_self⟩

omit [DecidableEq V] in
private theorem litPoly_mul_grows {k : Variant} {Γ : Set (MvPolynomial V R)}
    (useOneSub : Bool) (v : V) :
    ∀ (lits : List (Literal V)) {ls : List (MvPolynomial V R)},
      IsProof k Γ ls → ∀ acc ∈ ls,
        ∃ ls', LineProof.Grows (rules k V R) Γ ls ls' (3 * lits.length) ∧
          acc + (lits.map fun l =>
            (bif useOneSub then 1 - X v else X v) * litPoly l).sum ∈ ls'
  | [], ls, hls, acc, hacc => ⟨ls, by simpa using LineProof.Grows.refl hls, by simpa using hacc⟩
  | l :: lits, ls, hls, acc, hacc => by
    obtain ⟨ls₁, g₁, hl⟩ := litPoly_grows hls l
    let factor : MvPolynomial V R := bif useOneSub then 1 - X v else X v
    have g₂ : LineProof.Grows (rules k V R) Γ ls₁ ((factor * litPoly l) :: ls₁) 1 := by
      cases useOneSub
      · exact LineProof.Grows.step g₁.lineProof (Rule.mulX v (litPoly_totalDegree_le l))
          (by simpa using hl)
      · exact LineProof.Grows.step g₁.lineProof (Rule.mulOneSubX v (litPoly_totalDegree_le l))
          (by simpa using hl)
    let acc' := acc + factor * litPoly l
    have g₃ : LineProof.Grows (rules k V R) Γ ((factor * litPoly l) :: ls₁)
        (acc' :: (factor * litPoly l) :: ls₁) 1 :=
      LineProof.Grows.step g₂.lineProof (Rule.add acc (factor * litPoly l)) fun p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact g₂.subset (g₁.subset hacc)
        · exact (List.mem_singleton.1 hp) ▸ List.mem_cons_self
    have g₁₂₃ := (g₁.trans g₂).trans g₃
    obtain ⟨ls₄, g₄, hmem⟩ := litPoly_mul_grows useOneSub v lits g₁₂₃.lineProof acc'
      List.mem_cons_self
    refine ⟨ls₄, (g₁₂₃.trans g₄).mono (by simp only [List.length_cons]; omega), ?_⟩
    simpa [acc', factor, add_assoc] using hmem

omit [LinearOrder R] in
private theorem clause_toPoly_erase_lit {c : Clause V} {l : Literal V} (hl : l ∈ c) :
    (c.toIneq.toPoly : MvPolynomial V R) =
      litPoly l + ∑ l' ∈ c.toFinset.erase l, litPoly l' - 1 := by
  rw [show (c.toIneq.toPoly : MvPolynomial V R) = ∑ l' ∈ c.toFinset, litPoly l' - 1 from
    Clause.toPoly_toIneq c, ← Finset.add_sum_erase _ _ (List.mem_toFinset.2 hl)]

omit [LinearOrder R] in
private theorem toPoly_resolvent_eq (c₁ c₂ : Clause V) (v : V) :
    ((c₁.resolvent c₂ v).toIneq.toPoly : MvPolynomial V R) =
      ∑ l ∈ c₁.toFinset.erase (v, true) ∪ c₂.toFinset.erase (v, false), litPoly l - 1 := by
  rw [show ((c₁.resolvent c₂ v).toIneq.toPoly : MvPolynomial V R) =
    ∑ l ∈ (c₁.resolvent c₂ v).toFinset, litPoly l - 1 from Clause.toPoly_toIneq _]
  congr 2
  ext l
  simp only [List.mem_toFinset, Clause.mem_resolvent, mem_union, mem_erase]
  tauto

omit [LinearOrder R] in
private theorem sum_resolvent_identity (A B : Finset (Literal V)) (v : V) :
    (1 - X v) * (X v + ∑ l ∈ A, litPoly l - 1) +
        X v * ((1 - X v) + ∑ l ∈ B, litPoly l - 1) +
        ∑ l ∈ A \ B, X v * litPoly l +
        ∑ l ∈ B \ A, (1 - X v) * litPoly l +
        C (2 : R) * (X v ^ 2 - X v) =
      ∑ l ∈ A ∪ B, litPoly (R := R) l - 1 := by
  have hA : ∑ l ∈ A, litPoly (R := R) l =
      ∑ l ∈ A ∩ B, litPoly l + ∑ l ∈ A \ B, litPoly l :=
    (Finset.sum_inter_add_sum_sdiff A B litPoly).symm
  have hB : ∑ l ∈ B, litPoly (R := R) l =
      ∑ l ∈ A ∩ B, litPoly l + ∑ l ∈ B \ A, litPoly l := by
    rw [Finset.inter_comm A B]
    exact (Finset.sum_inter_add_sum_sdiff B A litPoly).symm
  have hU : ∑ l ∈ A ∪ B, litPoly (R := R) l =
      ∑ l ∈ A ∩ B, litPoly l + ∑ l ∈ A \ B, litPoly l + ∑ l ∈ B \ A, litPoly l := by
    have hun : (A ∩ B) ∪ ((A \ B) ∪ (B \ A)) = A ∪ B := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hdisj1 : Disjoint (A ∩ B) ((A \ B) ∪ (B \ A)) := by
      rw [disjoint_union_right]
      exact ⟨disjoint_iff_inter_eq_empty.2 (by ext x; simp),
        disjoint_iff_inter_eq_empty.2 (by ext x; simp)⟩
    rw [← hun, Finset.sum_union hdisj1, Finset.sum_union disjoint_sdiff_sdiff, add_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hA, hB, hU, map_ofNat]
  ring

/-- **One resolution step in Lovász–Schrijver (`LS`, `LS_+`):** from the inequalities of
`c₁` and `c₂`, the inequality of `c₁.resolvent c₂ v` is derivable in at most
`3 * c₁.width + 3 * c₂.width + 8` lines. -/
theorem derivableInSize_toIneq_resolvent [IsOrderedRing R] {k : Variant}
    (hk : k.hasBool = true) {c₁ c₂ : Clause V} {v : V}
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    DerivableInSize (R := R) k {c₁.toIneq.toPoly, c₂.toIneq.toPoly}
      (c₁.resolvent c₂ v).toIneq.toPoly (3 * c₁.width + 3 * c₂.width + 8) := by
  let Γ : Set (MvPolynomial V R) := {c₁.toIneq.toPoly, c₂.toIneq.toPoly}
  let A := c₁.toFinset.erase (v, true)
  let B := c₂.toFinset.erase (v, false)
  let t₁ := (1 - X v) * (c₁.toIneq.toPoly : MvPolynomial V R)
  let t₂ := X v * (c₂.toIneq.toPoly : MvPolynomial V R)
  let ls₃ := (t₁ + t₂) :: t₂ :: t₁ :: [c₂.toIneq.toPoly, c₁.toIneq.toPoly]
  have g0 : IsProof k Γ [c₂.toIneq.toPoly, c₁.toIneq.toPoly] :=
    (IsProof.nil.hyp (Set.mem_insert _ _)).hyp (Set.mem_insert_of_mem _ rfl)
  have g3 : IsProof k Γ ls₃ :=
    ((g0.mulOneSubX v (Ineq.totalDegree_toPoly_le _) (by simp)).mulX v
      (Ineq.totalDegree_toPoly_le _) (by simp)).add (by simp [t₁]) List.mem_cons_self
  obtain ⟨ls₄, g₄, hmem₄⟩ :=
    litPoly_mul_grows false v (A \ B).toList g3 (t₁ + t₂) List.mem_cons_self
  obtain ⟨ls₅, g₅, hmem₅⟩ := litPoly_mul_grows true v (B \ A).toList g₄.lineProof _ hmem₄
  let bterm := (X v ^ 2 - X v : MvPolynomial V R)
  have g6 : IsProof k Γ (C (2 : R) * bterm :: bterm :: ls₅) :=
    IsProof.smul (IsProof.boolPos hk g₅.lineProof v) (by norm_num : (0 : R) ≤ 2) List.mem_cons_self
  have g7 := g6.add (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem₅)) List.mem_cons_self
  have hsum_eq :
      (t₁ + t₂ + ((A \ B).toList.map fun l => (bif false then 1 - X v else X v) * litPoly l).sum +
        ((B \ A).toList.map fun l => (bif true then 1 - X v else X v) * litPoly l).sum +
        C (2 : R) * bterm) = (c₁.resolvent c₂ v).toIneq.toPoly := by
    simp only [Bool.cond_false, Bool.cond_true, Finset.sum_map_toList]
    rw [toPoly_resolvent_eq c₁ c₂ v]
    have hc₁ : (c₁.toIneq.toPoly : MvPolynomial V R) = X v + ∑ l ∈ A, litPoly l - 1 :=
      clause_toPoly_erase_lit hv₁
    have hc₂ : (c₂.toIneq.toPoly : MvPolynomial V R) = (1 - X v) + ∑ l ∈ B, litPoly l - 1 :=
      clause_toPoly_erase_lit hv₂
    simpa [t₁, t₂, hc₁, hc₂, bterm] using sum_resolvent_identity (R := R) A B v
  have g₃_grows : LineProof.Grows (rules k V R) Γ [] ls₃ 5 := by
    simpa using LineProof.Grows.of_append (ls₁ := []) (m₁ := ls₃) g3 (by simp [ls₃])
  have hlen : ls₅.length ≤ 5 + 3 * (A \ B).toList.length + 3 * (B \ A).toList.length := by
    simpa [add_assoc] using ((g₃_grows.trans g₄).trans g₅).length_of_nil
  have hlen_ab : #(A \ B) ≤ c₁.width := by
    have hsub : A \ B ⊆ c₁.toFinset := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
    change #(A \ B) ≤ #c₁.toFinset
    finset_card
  have hlen_ba : #(B \ A) ≤ c₂.width := by
    have hsub : B \ A ⊆ c₂.toFinset := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
    change #(B \ A) ≤ #c₂.toFinset
    finset_card
  refine ⟨_, g7, hsum_eq ▸ List.mem_cons_self, ?_⟩
  simp only [List.length_cons, Finset.length_toList] at hlen ⊢
  omega

/-- **Lovász–Schrijver simulates resolution** (`Resolution ≤_p LS`, hence `≤_p LS_+`): every
`s`-line resolution proof of width at most `w` translates into an `LS` proof from `cnfIneqs φ` of
at most `(6 * w + 8) * s` lines containing the inequality of every clause of the resolution proof
[GrigorievHirschPasechnik2002]. -/
theorem _root_.Cslib.Logic.PL.CNF.IsProof.ls [IsOrderedRing R] {k : Variant}
    (hk : k.hasBool = true) {φ : CNF V} {ls : List (Clause V)} (h : φ.IsProof ls) {w : ℕ}
    (hw : ∀ c ∈ ls, c.width ≤ w) :
    ∃ ls', IsProof k (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial V R)) ls' ∧
      (∀ c ∈ ls, (c.toIneq.toPoly : MvPolynomial V R) ∈ ls') ∧
      ls'.length ≤ (6 * w + 8) * ls.length := by
  obtain ⟨ls', h', hmem, hlen⟩ := (CNF.isProof_iff_lineProof.1 h).simulate
    (fun c => (c.toIneq.toPoly : MvPolynomial V R)) (6 * w + 8)
    (fun c hc _ => ⟨[c.toIneq.toPoly], IsProof.nil.hyp (SOS.Psatz.toPoly_mem_cnfIneqs hc),
      List.mem_cons_self, by simp⟩)
    fun r hr _ hp => by
      obtain ⟨c₁, c₂, v, hv₁, hv₂, rfl⟩ := hr
      obtain ⟨m, hm, hR, hmlen⟩ := derivableInSize_toIneq_resolvent (R := R) hk hv₁ hv₂
      have hw₁ := hw c₁ (hp c₁ (by simp))
      have hw₂ := hw c₂ (hp c₂ (by simp))
      refine ⟨m, hm.mono_hyp fun I hI => Or.inr ?_, hR, by omega⟩
      rcases hI with rfl | rfl <;> simp
  exact ⟨ls', h', hmem, hlen⟩

/-- **Lovász–Schrijver simulates resolution refutations in polynomial size**
[GrigorievHirschPasechnik2002]: an `s`-line resolution refutation of a CNF on `N` variables yields
an `LS` (and `LS_+`) refutation of size at most `(12 * N + 8) * s`. -/
theorem _root_.Cslib.Logic.PL.CNF.RefutableInSize.ls [IsOrderedRing R] {k : Variant}
    (hk : k.hasBool = true) {φ : CNF V} {s : ℕ} (h : φ.RefutableInSize s) :
    RefutableInSize k (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial V R))
      ((12 * #φ.vars.toFinset + 8) * s) := by
  obtain ⟨ls, hp, hnil, hlen⟩ := h
  obtain ⟨ls', h', hmem, hlen'⟩ := hp.ls (R := R) hk fun c hc => hp.width_le hc
  refine ⟨ls', h', by simpa using hmem _ hnil, hlen'.trans ?_⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_left _ hlen

/-- **Refutation completeness of `LS` and `LS_+` for CNFs**: over any strictly ordered commutative
ring, a CNF is refutable in `LS` (or `LS_+`) iff it is unsatisfiable. -/
theorem exists_refutableInSize_iff_not_satisfiable {k : Variant} (hk : k.hasBool = true)
    [IsStrictOrderedRing R] (φ : CNF V) :
    (∃ s, RefutableInSize k (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial V R)) s) ↔
      ¬ φ.Satisfiable :=
  ⟨fun ⟨_, h⟩ => h.not_satisfiable, fun h =>
    let ⟨_, hs⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 h
    ⟨_, hs.ls hk⟩⟩

end ResolutionSim

end LS

/-! ## Section 4: Dynamic Positivstellensatz Calculus and Static `SOS.Psatz` Comparison -/

namespace DynamicPsatz

variable {σ R : Type*} [CommRing R] [LinearOrder R]

/-- Constructors for `DynamicPsatz.rules`. -/
inductive Rule (I E : Set (MvPolynomial σ R)) (d : ℕ) :
    LineRule (MvPolynomial σ R) → Prop where
  | eqMul {g : MvPolynomial σ R} (hg : g ∈ E) (h : MvPolynomial σ R)
      (hd : (h * g).totalDegree ≤ d) : Rule I E d ⟨[], h * g⟩
  | const {c : R} (hc : 0 ≤ c) : Rule I E d ⟨[], C c⟩
  | sq (s : MvPolynomial σ R) (hd : 2 * s.totalDegree ≤ d) : Rule I E d ⟨[], s ^ 2⟩
  | add (p q : MvPolynomial σ R) : Rule I E d ⟨[p, q], p + q⟩
  | smul {c : R} (hc : 0 ≤ c) (p : MvPolynomial σ R) : Rule I E d ⟨[p], C c * p⟩
  | mul {p q : MvPolynomial σ R} (hd : p.totalDegree + q.totalDegree ≤ d) :
      Rule I E d ⟨[p, q], p * q⟩

/-- Inference rules of the **degree-`d` dynamic Positivstellensatz calculus**
[GrigorievHirschPasechnik2002]: equation multiples `h * g`, nonnegative constants `C c`, squares
`s ^ 2` (`2 deg s ≤ d`), addition, nonnegative scaling, and dynamic multiplication `p * q`
whenever `p.totalDegree + q.totalDegree ≤ d`. -/
@[expose] def rules (I E : Set (MvPolynomial σ R)) (d : ℕ) :
    Set (LineRule (MvPolynomial σ R)) :=
  {r | Rule I E d r}

/-- A **degree-`d` dynamic Positivstellensatz proof** from inequalities `I` and equations `E`:
a line-based DAG derivation (`LineProof`) from `{f ∈ I | f.totalDegree ≤ d}` under
`DynamicPsatz.rules I E d`. -/
@[expose] def IsProof (I E : Set (MvPolynomial σ R)) (d : ℕ)
    (ls : List (MvPolynomial σ R)) : Prop :=
  LineProof (rules I E d) {f ∈ I | f.totalDegree ≤ d} ls

/-- Refutability of `(I, E)` in dynamic Positivstellensatz of degree `d`. -/
@[expose] def RefutableInDegree (I E : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∃ ls, IsProof I E d ls ∧ (-1 : MvPolynomial σ R) ∈ ls

/-- Refutability of `(I, E)` in dynamic Positivstellensatz of degree `d` in at most `s` lines. -/
@[expose] def RefutableInDegreeAndSize (I E : Set (MvPolynomial σ R)) (d s : ℕ) : Prop :=
  ∃ ls, IsProof I E d ls ∧ (-1 : MvPolynomial σ R) ∈ ls ∧ ls.length ≤ s

private theorem IsProof.nil {I E : Set (MvPolynomial σ R)} {d : ℕ} : IsProof I E d [] :=
  LineProof.nil
private theorem IsProof.hyp {I E : Set (MvPolynomial σ R)} {d : ℕ} {ls : List (MvPolynomial σ R)}
    (h : IsProof I E d ls) {f : MvPolynomial σ R} (hf : f ∈ I) (hd : f.totalDegree ≤ d) :
    IsProof I E d (f :: ls) := LineProof.hyp h ⟨hf, hd⟩
private theorem IsProof.add {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d ls) {p q : MvPolynomial σ R}
    (hp : p ∈ ls) (hq : q ∈ ls) : IsProof I E d ((p + q) :: ls) :=
  LineProof.step h (Rule.add p q) (by simp [hp, hq])
private theorem IsProof.mul {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d ls) {p q : MvPolynomial σ R}
    (hd : p.totalDegree + q.totalDegree ≤ d) (hp : p ∈ ls) (hq : q ∈ ls) :
    IsProof I E d ((p * q) :: ls) :=
  LineProof.step h (Rule.mul hd) (by simp [hp, hq])

/-- Every line of a degree-`d` dynamic Positivstellensatz proof has total degree at most `d`. -/
theorem IsProof.totalDegree_le {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d ls) :
    ∀ p ∈ ls, p.totalDegree ≤ d := by
  refine LineProof.holds h (fun _ hf => hf.2) fun r hr hp => ?_
  cases hr with
  | eqMul _ _ hd => exact hd
  | const _ => simp
  | sq s hd => exact (totalDegree_pow _ _).trans (by omega)
  | add a b => exact totalDegree_add_le (hp a (by simp)) (hp b (by simp))
  | smul _ a => exact (totalDegree_C_mul_le _ _).trans (hp a (by simp))
  | mul hd => exact (totalDegree_mul _ _).trans hd

/-- **Soundness of dynamic Positivstellensatz:** every line evaluates to `≥ 0` at every common
solution of `(I, E)` over a strictly ordered commutative ring. -/
theorem IsProof.eval_nonneg [IsStrictOrderedRing R] {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d ls)
    {x : σ → R} (hI : ∀ f ∈ I, 0 ≤ eval x f) (hE : ∀ g ∈ E, eval x g = 0) :
    ∀ p ∈ ls, 0 ≤ eval x p := by
  refine LineProof.holds h (fun f hf => hI f hf.1) fun r hr hp => ?_
  cases hr with
  | eqMul hg _ _ => simp [hE _ hg]
  | const hc => simpa using hc
  | sq s _ => rw [map_pow]; exact sq_nonneg _
  | add a b => rw [map_add]; exact add_nonneg (hp a (by simp)) (hp b (by simp))
  | smul hc a => rw [map_mul, eval_C]; exact mul_nonneg hc (hp a (by simp))
  | @mul a b _ => rw [map_mul]; exact mul_nonneg (hp a (by simp)) (hp b (by simp))

/-- Soundness of dynamic Positivstellensatz refutations. -/
theorem RefutableInDegree.not_exists_eval [IsStrictOrderedRing R]
    {I E : Set (MvPolynomial σ R)} {d : ℕ} (h : RefutableInDegree I E d) :
    ¬ ∃ x : σ → R, (∀ f ∈ I, 0 ≤ eval x f) ∧ ∀ g ∈ E, eval x g = 0 := by
  rintro ⟨x, hI, hE⟩
  obtain ⟨ls, hp, hneg⟩ := h
  have hnn := hp.eval_nonneg hI hE _ hneg
  simp only [map_neg, map_one] at hnn
  linarith [zero_lt_one (α := R)]

/-- Monotonicity of `DynamicPsatz.IsProof` in the degree bound `d₁ ≤ d₂`. -/
theorem IsProof.mono_degree {I E : Set (MvPolynomial σ R)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d₁ ls) : IsProof I E d₂ ls := by
  refine (LineProof.mono_rules h ?_).mono_hyp fun f hf => ⟨hf.1, hf.2.trans hd⟩
  intro r hr
  cases hr with
  | eqMul hg h hdeg => exact Rule.eqMul hg h (hdeg.trans hd)
  | const hc => exact Rule.const hc
  | sq s hdeg => exact Rule.sq s (hdeg.trans hd)
  | add a b => exact Rule.add a b
  | smul hc a => exact Rule.smul hc a
  | mul hdeg => exact Rule.mul (hdeg.trans hd)

private theorem IsProof.mono_hyp_set {I₁ I₂ E : Set (MvPolynomial σ R)} {d : ℕ} (hI : I₁ ⊆ I₂)
    {ls : List (MvPolynomial σ R)} (h : IsProof I₁ E d ls) : IsProof I₂ E d ls := by
  refine (LineProof.mono_rules h ?_).mono_hyp fun f hf => ⟨hI hf.1, hf.2⟩
  intro r hr
  cases hr with
  | eqMul hg q hdeg => exact Rule.eqMul hg q hdeg
  | const hc => exact Rule.const hc
  | sq s hdeg => exact Rule.sq s hdeg
  | add a b => exact Rule.add a b
  | smul hc a => exact Rule.smul hc a
  | mul hdeg => exact Rule.mul hdeg

private theorem lsRule_mul_toDynamicPsatz {I' E' : Set (MvPolynomial σ R)}
    {f p : MvPolynomial σ R} (hfI : f ∈ I') (hf : f.totalDegree ≤ 1) (hp : p.totalDegree ≤ 1) :
    let Γ₀ := {q | q ∈ I' ∧ q.totalDegree ≤ 2} ∪
      {y | y ∈ ({ premises := [p], concl := f * p } :
        LineRule (MvPolynomial σ R)).premises.map id}
    ∃ m, LineProof (rules I' E' 2) Γ₀ m ∧ f * p ∈ m ∧ m.length ≤ 3 := by
  intro Γ₀
  have hdeg : f.totalDegree + p.totalDegree ≤ 2 := by omega
  have hf₀ : f ∈ Γ₀ := Or.inl ⟨hfI, hf.trans (by omega)⟩
  have hp₀ : p ∈ Γ₀ := Or.inr (List.mem_map.2 ⟨p, List.mem_cons_self, rfl⟩)
  have hpf : LineProof (rules I' E' 2) Γ₀ [p, f] := (LineProof.nil.hyp hf₀).hyp hp₀
  refine ⟨[f * p, p, f], LineProof.step hpf (Rule.mul hdeg) ?_, List.mem_cons_self, by simp⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp

private theorem lsRule_toDynamicPsatz {k : LS.Variant} {Γ : Set (MvPolynomial σ R)}
    {r : LineRule (MvPolynomial σ R)} (hr : LS.Rule k σ R r) :
    let I' := Γ ∪ {p | ∃ v : σ, p = X v ∨ p = 1 - X v}
    let E' := SOS.Psatz.booleanAxioms σ R
    let Γ₀ := {f | f ∈ I' ∧ f.totalDegree ≤ 2} ∪ {y | y ∈ r.premises.map id}
    ∃ m, LineProof (rules I' E' 2) Γ₀ m ∧ r.concl ∈ m ∧ m.length ≤ 3 := by
  intro I' E' Γ₀
  cases hr with
  | nonneg v =>
    exact ⟨[X v], LineProof.nil.hyp (Or.inl ⟨Or.inr ⟨v, Or.inl rfl⟩,
      (totalDegree_X_le v).trans (by omega)⟩), List.mem_cons_self, by simp⟩
  | leOne v =>
    exact ⟨[1 - X v], LineProof.nil.hyp (Or.inl ⟨Or.inr ⟨v, Or.inr rfl⟩,
      (totalDegree_one_sub_X_le v).trans (by omega)⟩), List.mem_cons_self, by simp⟩
  | const hc =>
    exact ⟨[C _], LineProof.step (R := rules I' E' 2) LineProof.nil (Rule.const hc) (by simp),
      List.mem_cons_self, by simp⟩
  | boolPos _ v =>
    refine ⟨[X v ^ 2 - X v], ?_, List.mem_cons_self, by simp⟩
    simpa using LineProof.step (R := rules I' E' 2) LineProof.nil
      (Rule.eqMul (SOS.Psatz.X_sq_sub_X_mem_booleanAxioms v) 1 (by total_degree)) (by simp)
  | boolNeg _ v =>
    refine ⟨[X v - X v ^ 2], ?_, List.mem_cons_self, by simp⟩
    rw [show (X v - X v ^ 2 : MvPolynomial σ R) = (-1) * (X v ^ 2 - X v) by ring]
    exact LineProof.step (R := rules I' E' 2) LineProof.nil
      (Rule.eqMul (SOS.Psatz.X_sq_sub_X_mem_booleanAxioms v) (-1) (by total_degree)) (by simp)
  | @sq _ c s hc hs =>
    have hs1 : LineProof (rules I' E' 2) Γ₀ [s ^ 2] :=
      LineProof.step (R := rules I' E' 2) LineProof.nil (Rule.sq s (by omega)) (by simp)
    exact ⟨[C c * s ^ 2, s ^ 2],
      LineProof.step (R := rules I' E' 2) hs1 (Rule.smul hc (s ^ 2)) (by simp),
      by simp, by simp⟩
  | add p q =>
    have hp₀ : p ∈ Γ₀ := Or.inr (List.mem_map.2 ⟨p, List.mem_cons_self, rfl⟩)
    have hq₀ : q ∈ Γ₀ :=
      Or.inr (List.mem_map.2 ⟨q, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
    exact ⟨[p + q, q, p],
      LineProof.step (R := rules I' E' 2) ((LineProof.nil.hyp hp₀).hyp hq₀) (Rule.add p q)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp),
      List.mem_cons_self, by simp⟩
  | @smul c hc p =>
    have hp₀ : p ∈ Γ₀ := Or.inr (List.mem_map.2 ⟨p, List.mem_cons_self, rfl⟩)
    exact ⟨[C c * p, p],
      LineProof.step (R := rules I' E' 2) (LineProof.nil.hyp hp₀) (Rule.smul hc p) (by simp),
      List.mem_cons_self, by simp⟩
  | @mulX v p hp =>
    exact lsRule_mul_toDynamicPsatz (Or.inr ⟨v, Or.inl rfl⟩) (totalDegree_X_le v) hp
  | @mulOneSubX v p hp =>
    exact lsRule_mul_toDynamicPsatz (Or.inr ⟨v, Or.inr rfl⟩) (totalDegree_one_sub_X_le v) hp

/-- **Lovász–Schrijver (`boxLift`, `LS`, `LS_+`) simulates into degree-`2` dynamic
Positivstellensatz with at most factor-`3` size overhead** [GrigorievHirschPasechnik2002]: for any
constraints `Γ` of total degree at most `2`, every `LS.IsProof` derivation `ls` lifts to a
`DynamicPsatz` proof of degree `2` from `Γ ∪ {X v, 1 - X v}` and `SOS.Psatz.booleanAxioms` of
length at most `3 * ls.length`. -/
theorem _root_.Cslib.Logic.PL.LS.IsProof.toDynamicPsatz {k : LS.Variant}
    {Γ : Set (MvPolynomial σ R)} (hΓ : ∀ f ∈ Γ, f.totalDegree ≤ 2)
    {ls : List (MvPolynomial σ R)} (h : LS.IsProof k Γ ls) :
    ∃ ls', IsProof (Γ ∪ {p | ∃ v : σ, p = X v ∨ p = 1 - X v})
      (SOS.Psatz.booleanAxioms σ R) 2 ls' ∧ (∀ p ∈ ls, p ∈ ls') ∧
      ls'.length ≤ 3 * ls.length :=
  LineProof.simulate id 3 h
    (fun p hp _ => ⟨[p], IsProof.nil.hyp (Or.inl hp) (hΓ p hp), List.mem_cons_self, by simp⟩)
    (fun _ hr _ _ => lsRule_toDynamicPsatz hr)

/-- Refutation simulation `LS / LS_+ ≤_p DynamicPsatz (deg 2)`. -/
theorem _root_.Cslib.Logic.PL.LS.RefutableInSize.toDynamicPsatz {k : LS.Variant}
    {Γ : Set (MvPolynomial σ R)} (hΓ : ∀ f ∈ Γ, f.totalDegree ≤ 2) {s : ℕ}
    (h : LS.RefutableInSize k Γ s) :
    RefutableInDegreeAndSize (Γ ∪ {p | ∃ v : σ, p = X v ∨ p = 1 - X v})
      (SOS.Psatz.booleanAxioms σ R) 2 (3 * s) := by
  obtain ⟨ls, hp, hneg, hlen⟩ := h
  obtain ⟨ls', hp', hmem, hlen'⟩ := hp.toDynamicPsatz hΓ
  exact ⟨ls', hp', hmem _ hneg, hlen'.trans (Nat.mul_le_mul_left 3 hlen)⟩

/-! ### Formal-degree dynamic Positivstellensatz and static equivalence -/

/-- Constructors for `DynamicPsatz.formalRules`. -/
inductive FormalRule (I E : Set (MvPolynomial σ R)) (d : ℕ) :
    LineRule (MvPolynomial σ R × ℕ) → Prop where
  | eqMul {g : MvPolynomial σ R} (hg : g ∈ E) (h : MvPolynomial σ R)
      (hd : (h * g).totalDegree ≤ d) : FormalRule I E d ⟨[], (h * g, (h * g).totalDegree)⟩
  | const {c : R} (hc : 0 ≤ c) : FormalRule I E d ⟨[], (C c, 0)⟩
  | sq (s : MvPolynomial σ R) (hd : 2 * s.totalDegree ≤ d) :
      FormalRule I E d ⟨[], (s ^ 2, 2 * s.totalDegree)⟩
  | add (p q : MvPolynomial σ R) (k₁ k₂ : ℕ) :
      FormalRule I E d ⟨[(p, k₁), (q, k₂)], (p + q, max k₁ k₂)⟩
  | smul {c : R} (hc : 0 ≤ c) (p : MvPolynomial σ R) (k : ℕ) :
      FormalRule I E d ⟨[(p, k)], (C c * p, k)⟩
  | mul (p q : MvPolynomial σ R) (k₁ k₂ : ℕ) (hk : k₁ + k₂ ≤ d) :
      FormalRule I E d ⟨[(p, k₁), (q, k₂)], (p * q, k₁ + k₂)⟩

/-- Formal-degree-tracked dynamic Positivstellensatz rules over pairs `(p, k)` with explicit
degree bound `k ≤ d`. -/
@[expose] def formalRules (I E : Set (MvPolynomial σ R)) (d : ℕ) :
    Set (LineRule (MvPolynomial σ R × ℕ)) :=
  {r | FormalRule I E d r}

/-- Formal-degree-tracked dynamic Positivstellensatz derivation of degree at most `d`. -/
@[expose] def FormalIsProof (I E : Set (MvPolynomial σ R)) (d : ℕ)
    (ls : List (MvPolynomial σ R × ℕ)) : Prop :=
  LineProof (formalRules I E d) {qk | qk.1 ∈ I ∧ qk.2 = qk.1.totalDegree ∧ qk.2 ≤ d} ls

/-- Formal-degree-`d` dynamic Positivstellensatz refutability. -/
@[expose] def FormalRefutable (I E : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∃ ls k, k ≤ d ∧ FormalIsProof I E d ls ∧ ((-1 : MvPolynomial σ R), k) ∈ ls

private theorem FormalIsProof.nil {I E : Set (MvPolynomial σ R)} {d : ℕ} :
    FormalIsProof I E d [] := LineProof.nil
private theorem FormalIsProof.hyp {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls)
    {f : MvPolynomial σ R} (hf : f ∈ I) (hd : f.totalDegree ≤ d) :
    FormalIsProof I E d ((f, f.totalDegree) :: ls) := LineProof.hyp h ⟨hf, rfl, hd⟩
private theorem FormalIsProof.eqMul {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls)
    {g : MvPolynomial σ R} (hg : g ∈ E) (q : MvPolynomial σ R)
    (hd : (q * g).totalDegree ≤ d) :
    FormalIsProof I E d ((q * g, (q * g).totalDegree) :: ls) :=
  LineProof.step h (FormalRule.eqMul hg q hd) (by simp)
private theorem FormalIsProof.const {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls) {c : R} (hc : 0 ≤ c) :
    FormalIsProof I E d ((C c, 0) :: ls) :=
  LineProof.step h (FormalRule.const hc) (by simp)
private theorem FormalIsProof.sq {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls)
    (s : MvPolynomial σ R) (hd : 2 * s.totalDegree ≤ d) :
    FormalIsProof I E d ((s ^ 2, 2 * s.totalDegree) :: ls) :=
  LineProof.step h (FormalRule.sq s hd) (by simp)
private theorem FormalIsProof.add {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls)
    {p q : MvPolynomial σ R} {k₁ k₂ : ℕ} (hp : (p, k₁) ∈ ls) (hq : (q, k₂) ∈ ls) :
    FormalIsProof I E d ((p + q, max k₁ k₂) :: ls) :=
  LineProof.step h (FormalRule.add p q k₁ k₂) (by simp [hp, hq])
private theorem FormalIsProof.smul {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls)
    {c : R} (hc : 0 ≤ c) {p : MvPolynomial σ R} {k : ℕ} (hp : (p, k) ∈ ls) :
    FormalIsProof I E d ((C c * p, k) :: ls) :=
  LineProof.step h (FormalRule.smul hc p k) (by simp [hp])
private theorem FormalIsProof.mul {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls)
    {p q : MvPolynomial σ R} {k₁ k₂ : ℕ} (hk : k₁ + k₂ ≤ d)
    (hp : (p, k₁) ∈ ls) (hq : (q, k₂) ∈ ls) :
    FormalIsProof I E d ((p * q, k₁ + k₂) :: ls) :=
  LineProof.step h (FormalRule.mul p q k₁ k₂ hk) (by simp [hp, hq])

private theorem FormalIsProof.totalDegree_le_snd {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls) :
    ∀ qk ∈ ls, qk.1.totalDegree ≤ qk.2 := by
  refine LineProof.holds h (fun _ ⟨_, heq, _⟩ => heq.symm.le) fun r hr hp => ?_
  cases hr with
  | eqMul _ _ _ => exact le_rfl
  | const _ => simp
  | sq s _ => exact totalDegree_pow s 2
  | add a b k₁ k₂ =>
    exact (totalDegree_add a b).trans (max_le_max (hp (a, k₁) (by simp)) (hp (b, k₂) (by simp)))
  | smul _ a k => exact (totalDegree_C_mul_le _ a).trans (hp (a, k) (by simp))
  | mul a b k₁ k₂ _ =>
    exact totalDegree_mul_le (hp (a, k₁) (by simp)) (hp (b, k₂) (by simp))

private theorem FormalIsProof.toIsProof {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls) :
    IsProof I E d (ls.map Prod.fst) := by
  induction h with
  | nil => exact LineProof.nil
  | hyp _ hx ih =>
    rcases hx with ⟨hf, heq, hd⟩
    exact LineProof.hyp ih ⟨hf, heq ▸ hd⟩
  | @step ls r hls hr hprem ih =>
    have hmem {p : MvPolynomial σ R} {k : ℕ} (hp : (p, k) ∈ ls) : p ∈ ls.map Prod.fst :=
      List.mem_map_of_mem hp
    cases hr with
    | eqMul hg q hd => exact LineProof.step ih (Rule.eqMul hg q hd) (by simp)
    | const hc => exact LineProof.step ih (Rule.const hc) (by simp)
    | sq s hd => exact LineProof.step ih (Rule.sq s hd) (by simp)
    | add a b k₁ k₂ =>
      exact LineProof.step ih (Rule.add a b) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hmem (hprem (x, k₁) (by simp))
        · exact hmem (hprem (x, k₂) (by simp))
    | smul hc a k =>
      exact LineProof.step ih (Rule.smul hc a) fun x hx => by
        rw [List.mem_singleton.1 hx]
        exact hmem (hprem (a, k) (by simp))
    | mul a b k₁ k₂ hk =>
      have ha := hprem (a, k₁) (by simp)
      have hb := hprem (b, k₂) (by simp)
      have hdeg : a.totalDegree + b.totalDegree ≤ d :=
        (Nat.add_le_add (FormalIsProof.totalDegree_le_snd hls _ ha)
          (FormalIsProof.totalDegree_le_snd hls _ hb)).trans hk
      exact LineProof.step ih (Rule.mul hdeg) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hmem ha
        · exact hmem hb

private theorem formalIsProof_mem_cone [IsOrderedRing R]
    {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls) :
    ∀ qk ∈ ls, qk.2 ≤ d ∧ qk.1 ∈ SOS.Psatz.cone I E qk.2 := by
  refine LineProof.holds h
    (fun _ ⟨hf, heq, hd⟩ => ⟨hd, SOS.Psatz.mem_cone_of_mem_I hf heq.symm.le⟩)
    fun r hr hp => ?_
  cases hr with
  | eqMul hg q hd => exact ⟨hd, SOS.Psatz.mul_mem_cone_of_mem_E hg le_rfl⟩
  | const hc => exact ⟨Nat.zero_le d, SOS.Psatz.C_nonneg_mem_cone hc⟩
  | sq s hd => exact ⟨hd, SOS.Psatz.sq_mem_cone le_rfl⟩
  | add a b k₁ k₂ =>
    obtain ⟨hk₁, ha⟩ := hp (a, k₁) (by simp)
    obtain ⟨hk₂, hb⟩ := hp (b, k₂) (by simp)
    exact ⟨max_le hk₁ hk₂,
      SOS.Psatz.add_mem_cone
        (SOS.Psatz.cone_mono le_rfl le_rfl (le_max_left k₁ k₂) ha)
        (SOS.Psatz.cone_mono le_rfl le_rfl (le_max_right k₁ k₂) hb)⟩
  | smul hc a k =>
    obtain ⟨hk, ha⟩ := hp (a, k) (by simp)
    refine ⟨hk, ?_⟩
    rw [← smul_eq_C_mul]
    exact SOS.Psatz.smul_mem_cone hc ha
  | mul a b k₁ k₂ hk =>
    obtain ⟨_, ha⟩ := hp (a, k₁) (by simp)
    obtain ⟨_, hb⟩ := hp (b, k₂) (by simp)
    exact ⟨hk, SOS.Psatz.mul_mem_cone ha hb⟩

private theorem FormalIsProof.add_list [IsOrderedRing R] {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (xs : List (MvPolynomial σ R × ℕ))
    (hxs : ∀ qk ∈ xs, ∃ ls, FormalIsProof I E d ls ∧ qk ∈ ls) :
    ∃ ls k, k ≤ d ∧ FormalIsProof I E d ls ∧ ((xs.map Prod.fst).sum, k) ∈ ls := by
  induction xs with
  | nil =>
    exact ⟨[(0, 0)], 0, Nat.zero_le d,
      by simpa using FormalIsProof.nil.const (I := I) (E := E) (d := d) (R := R) le_rfl, by simp⟩
  | cons qk xs ih =>
    obtain ⟨ls₁, h₁, hm₁⟩ := hxs qk List.mem_cons_self
    obtain ⟨ls₂, k₂, hk₂, h₂, hm₂⟩ := ih fun qk' hqk' => hxs qk' (List.mem_cons_of_mem _ hqk')
    have hk₁ : qk.2 ≤ d := (formalIsProof_mem_cone h₁ qk hm₁).1
    refine ⟨(qk.1 + (xs.map Prod.fst).sum, max qk.2 k₂) :: (ls₁ ++ ls₂),
      max qk.2 k₂, max_le hk₁ hk₂,
      FormalIsProof.add (h₁.append h₂) (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂),
      by simp⟩

private theorem FormalIsProof.mul_factors {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (hacc : ℕ) (acc : MvPolynomial σ R) (ha : ∃ ls, FormalIsProof I E d ls ∧ (acc, hacc) ∈ ls) :
    ∀ fs : List (MvPolynomial σ R), (∀ f ∈ fs, f ∈ I) →
      hacc + (fs.map MvPolynomial.totalDegree).sum ≤ d →
      ∃ ls, FormalIsProof I E d ls ∧
        (acc * fs.prod, hacc + (fs.map MvPolynomial.totalDegree).sum) ∈ ls
  | [], _, _ => by simpa using ha
  | f :: fs, hfs, hdeg => by
    obtain ⟨ls, hls, hm⟩ := ha
    simp only [List.map_cons, List.sum_cons] at hdeg
    have hnext : ∃ ls', FormalIsProof I E d ls' ∧ (acc * f, hacc + f.totalDegree) ∈ ls' :=
      ⟨(acc * f, hacc + f.totalDegree) :: (f, f.totalDegree) :: ls,
        (hls.hyp (hfs f List.mem_cons_self) (by omega)).mul (by omega)
          (List.mem_cons_of_mem _ hm) List.mem_cons_self,
        List.mem_cons_self⟩
    obtain ⟨ls', hls', hm'⟩ := FormalIsProof.mul_factors (hacc + f.totalDegree) (acc * f) hnext fs
      (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) (by omega)
    refine ⟨ls', hls', ?_⟩
    simpa [List.prod_cons, List.map_cons, List.sum_cons, mul_assoc, add_assoc] using hm'

private theorem FormalIsProof.of_summand {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (t : SOS.Psatz.Summand σ R) (hfac : ↑t.factors ⊆ I) (hw : 0 ≤ t.weight) (hdeg : t.degree ≤ d) :
    ∃ ls, FormalIsProof I E d ls ∧ (t.toPoly, t.degree) ∈ ls := by
  classical
  have hsum_deg : (t.factors.toList.map MvPolynomial.totalDegree).sum =
      ∑ f ∈ t.factors, f.totalDegree := Finset.sum_map_toList _ _
  rw [SOS.Psatz.Summand.degree_def] at hdeg
  have hsq_p : ∃ ls, FormalIsProof I E d ls ∧ (t.base ^ 2, 2 * t.base.totalDegree) ∈ ls :=
    ⟨[(t.base ^ 2, 2 * t.base.totalDegree)], FormalIsProof.nil.sq t.base (by omega),
      List.mem_cons_self⟩
  obtain ⟨ls, hls, hm⟩ := FormalIsProof.mul_factors (2 * t.base.totalDegree) (t.base ^ 2) hsq_p
    t.factors.toList (fun f hf => hfac (Finset.mem_toList.1 hf)) (by omega)
  have hdeg_eq : 2 * t.base.totalDegree +
      (t.factors.toList.map MvPolynomial.totalDegree).sum = t.degree := by
    rw [hsum_deg, SOS.Psatz.Summand.degree_def]
  have hpoly_eq : C t.weight * (t.base ^ 2 * t.factors.toList.prod) = t.toPoly := by
    rw [Finset.prod_toList, SOS.Psatz.Summand.toPoly_def, mul_assoc]
  refine ⟨(t.toPoly, t.degree) :: ls, ?_, List.mem_cons_self⟩
  rw [← hpoly_eq, ← hdeg_eq]
  exact hls.smul hw hm

/-- **Exact degree equivalence (`FormalRefutable ↔ SOS.Psatz.RefutableInDegree`)**: when dynamic
multiplication tracks formal degree, dynamic and static Positivstellensatz refutability coincide at
every degree `d : ℕ`. -/
theorem formalRefutable_iff_static [IsOrderedRing R] (I E : Set (MvPolynomial σ R)) (d : ℕ) :
    FormalRefutable I E d ↔ SOS.Psatz.RefutableInDegree I E d := by
  classical
  constructor
  · rintro ⟨ls, k, hk, hls, hm⟩
    exact SOS.Psatz.neg_one_mem_cone_iff.1
      (SOS.Psatz.cone_mono le_rfl le_rfl hk (formalIsProof_mem_cone hls (-1, k) hm).2)
  · intro h
    obtain ⟨r⟩ := SOS.Psatz.refutableInDegree_iff.1 h
    obtain ⟨ls₁, k₁, hk₁, h₁, hm₁⟩ := FormalIsProof.add_list (I := I) (E := E) (d := d)
      (r.eqTerms.map fun q => (q.1 * q.2, (q.1 * q.2).totalDegree)) fun qk hqk => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hqk
        exact ⟨[(q.1 * q.2, (q.1 * q.2).totalDegree)],
          FormalIsProof.nil.eqMul (r.eqTerm_mem q hq) q.1 (r.totalDegree_eqTerm_le q hq),
          List.mem_cons_self⟩
    obtain ⟨ls₂, k₂, hk₂, h₂, hm₂⟩ := FormalIsProof.add_list (I := I) (E := E) (d := d)
      (r.summands.map fun t => (t.toPoly, t.degree)) fun qk hqk => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hqk
        exact FormalIsProof.of_summand t (r.factors_subset t ht) (r.weight_nonneg t ht)
          (r.degree_le t ht)
    simp only [List.map_map, Function.comp_def] at hm₁ hm₂
    refine ⟨(-1, max k₁ k₂) :: (ls₁ ++ ls₂), max k₁ k₂, max_le hk₁ hk₂, ?_, List.mem_cons_self⟩
    rw [← r.eq]
    exact FormalIsProof.add (h₁.append h₂) (List.mem_append_left _ hm₁)
      (List.mem_append_right _ hm₂)

/-- **Static Positivstellensatz simulates into dynamic Positivstellensatz at equal degree `d`**
[GrigorievHirschPasechnik2002]: every static `SOS.Psatz.RefutableInDegree I E d` yields a
`DynamicPsatz.RefutableInDegree I E d`. -/
theorem _root_.Cslib.Logic.PL.SOS.Psatz.RefutableInDegree.toDynamicPsatz [IsOrderedRing R]
    {I E : Set (MvPolynomial σ R)} {d : ℕ} (h : SOS.Psatz.RefutableInDegree I E d) :
    RefutableInDegree I E d :=
  let ⟨ls, _, _, hls, hm⟩ := (formalRefutable_iff_static I E d).2 h
  ⟨ls.map Prod.fst, hls.toIsProof, List.mem_map_of_mem hm⟩

private theorem isProof_mem_cone [IsOrderedRing R] {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d ls) :
    ∀ p ∈ ls, ∃ dp, p ∈ SOS.Psatz.cone I E dp := by
  refine LineProof.holds h
    (fun f hf => ⟨f.totalDegree, SOS.Psatz.mem_cone_of_mem_I hf.1 le_rfl⟩) fun r hr hp => ?_
  cases hr with
  | eqMul hg q _ => exact ⟨(q * _).totalDegree, SOS.Psatz.mul_mem_cone_of_mem_E hg le_rfl⟩
  | const hc => exact ⟨0, SOS.Psatz.C_nonneg_mem_cone hc⟩
  | sq s _ => exact ⟨2 * s.totalDegree, SOS.Psatz.sq_mem_cone le_rfl⟩
  | add a b =>
    obtain ⟨da, ha⟩ := hp a (by simp)
    obtain ⟨db, hb⟩ := hp b (by simp)
    exact ⟨max da db,
      SOS.Psatz.add_mem_cone
        (SOS.Psatz.cone_mono le_rfl le_rfl (le_max_left da db) ha)
        (SOS.Psatz.cone_mono le_rfl le_rfl (le_max_right da db) hb)⟩
  | smul hc a =>
    obtain ⟨da, ha⟩ := hp a (by simp)
    refine ⟨da, ?_⟩
    rw [← smul_eq_C_mul]
    exact SOS.Psatz.smul_mem_cone hc ha
  | @mul a b _ =>
    obtain ⟨da, ha⟩ := hp a (by simp)
    obtain ⟨db, hb⟩ := hp b (by simp)
    exact ⟨da + db, SOS.Psatz.mul_mem_cone ha hb⟩

/-- **Eventual equivalence between dynamic and static Positivstellensatz**
[GrigorievHirschPasechnik2002]: `(I, E)` admits a dynamic Positivstellensatz refutation of some
degree iff it admits a static `SOS.Psatz` refutation of some (possibly larger) degree. -/
theorem exists_refutableInDegree_iff_static [IsOrderedRing R]
    (I E : Set (MvPolynomial σ R)) :
    (∃ d, RefutableInDegree I E d) ↔ (∃ d, SOS.Psatz.RefutableInDegree I E d) := by
  refine ⟨?_, fun ⟨d, h⟩ => ⟨d, h.toDynamicPsatz⟩⟩
  rintro ⟨d, ls, hls, hneg⟩
  obtain ⟨dp, hdp⟩ := isProof_mem_cone hls (-1) hneg
  exact ⟨dp, SOS.Psatz.neg_one_mem_cone_iff.1 hdp⟩

/-- Soundness of dynamic Positivstellensatz refutations for CNF formulas. -/
theorem not_satisfiable_of_refutableInDegree [DecidableEq σ] [IsStrictOrderedRing R]
    {φ : CNF σ} {d : ℕ}
    (h : RefutableInDegree (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial σ R))
      (SOS.Psatz.booleanAxioms σ R) d) :
    ¬ φ.Satisfiable := by
  rw [← SOS.Psatz.exists_feasible_iff (R := R)]
  exact h.not_exists_eval

/-- **Degree-`2` refutation completeness of dynamic Positivstellensatz for CNFs**: via `Resolution
≤_p LS ≤_p DynamicPsatz (deg 2)`, every unsatisfiable CNF formula has a degree-`2` dynamic
Positivstellensatz refutation. -/
theorem refutableInDegree_two_iff_not_satisfiable [DecidableEq σ] [IsStrictOrderedRing R]
    (φ : CNF σ) :
    RefutableInDegree (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial σ R))
      (SOS.Psatz.booleanAxioms σ R) 2 ↔ ¬ φ.Satisfiable := by
  refine ⟨not_satisfiable_of_refutableInDegree, fun hunsat => ?_⟩
  obtain ⟨s, ls, hls, hneg, -⟩ :=
    (LS.exists_refutableInSize_iff_not_satisfiable (R := R) (k := .ls) rfl φ).2 hunsat
  have hdeg : ∀ f ∈ (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial σ R)), f.totalDegree ≤ 2 := by
    rw [SOS.Psatz.forall_mem_cnfIneqs_iff]
    refine ⟨fun c _ => (Ineq.totalDegree_toPoly_le c.toIneq).trans (by omega),
      fun v => (totalDegree_X_le v).trans (by omega),
      fun v => (totalDegree_one_sub_X_le v).trans (by omega)⟩
  obtain ⟨ls', hp', hmem, -⟩ := hls.toDynamicPsatz hdeg
  have hsub : (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial σ R)) ∪
      {p | ∃ v : σ, p = X v ∨ p = 1 - X v} ⊆ SOS.Psatz.cnfIneqs φ := by
    rintro p (hp | ⟨v, rfl | rfl⟩)
    · exact hp
    · exact SOS.Psatz.X_mem_cnfIneqs φ v
    · exact SOS.Psatz.one_sub_X_mem_cnfIneqs φ v
  exact ⟨ls', hp'.mono_hyp_set hsub, hmem _ hneg⟩

section DynamicVsStaticSep

private noncomputable def sepF₁ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  X 0 ^ 2 + X 0
private noncomputable def sepF₂ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  -(X 0 ^ 2)
private noncomputable def sepF₃ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  X 1 - 1
private noncomputable def sepF₄ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  -(X 0 * X 1) - 1
private noncomputable def sepI (R : Type*) [CommRing R] : Set (MvPolynomial (Fin 2) R) :=
  {sepF₁ R, sepF₂ R, sepF₃ R, sepF₄ R}

private noncomputable abbrev sepM11 : Fin 2 →₀ ℕ := Finsupp.single 1 2
private noncomputable abbrev sepM01 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
private noncomputable abbrev sepM1 : Fin 2 →₀ ℕ := Finsupp.single 1 1

private theorem sepI_dynamicPsatz_two :
    RefutableInDegree (sepI R) ∅ 2 := by
  have ⟨hdeg1, hdeg2, hdeg3, hdeg4⟩ :
      (sepF₁ R).totalDegree ≤ 2 ∧ (sepF₂ R).totalDegree ≤ 2 ∧
      (sepF₃ R).totalDegree ≤ 1 ∧ (sepF₄ R).totalDegree ≤ 2 := by
    dsimp only [sepF₁, sepF₂, sepF₃, sepF₄]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> total_degree
  have h1 : IsProof (sepI R) ∅ 2 [X 0, sepF₂ R, sepF₁ R] := by
    have := (((IsProof.nil (I := sepI R) (E := ∅) (d := 2)).hyp (Or.inl rfl) hdeg1).hyp
      (Or.inr (Or.inl rfl)) hdeg2).add (List.mem_cons_of_mem _ List.mem_cons_self)
      List.mem_cons_self
    simpa [sepF₁, sepF₂, add_assoc] using this
  have h2 : IsProof (sepI R) ∅ 2 [X 0 * sepF₃ R, sepF₃ R, X 0, sepF₂ R, sepF₁ R] :=
    (h1.hyp (Or.inr (Or.inr (Or.inl rfl))) (hdeg3.trans (by omega))).mul
      (Nat.add_le_add (totalDegree_X_le 0) hdeg3)
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have h3 : IsProof (sepI R) ∅ 2
      [X 0 * sepF₃ R + X 0, X 0 * sepF₃ R, sepF₃ R, X 0, sepF₂ R, sepF₁ R] :=
    h2.add List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h4 : IsProof (sepI R) ∅ 2
      [-1, sepF₄ R, X 0 * sepF₃ R + X 0, X 0 * sepF₃ R, sepF₃ R, X 0, sepF₂ R, sepF₁ R] := by
    rw [show (-1 : MvPolynomial (Fin 2) R) = (X 0 * sepF₃ R + X 0) + sepF₄ R by
      simp only [sepF₃, sepF₄]; ring]
    exact (h3.hyp (Or.inr (Or.inr (Or.inr rfl))) hdeg4).add
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  exact ⟨_, h4, List.mem_cons_self⟩

omit [LinearOrder R] in
private theorem sepF_degrees [Nontrivial R] :
    (sepF₁ R).totalDegree = 2 ∧ (sepF₂ R).totalDegree = 2 ∧
      (sepF₃ R).totalDegree = 1 ∧ (sepF₄ R).totalDegree = 2 := by
  have hxy : (X 0 * X 1 : MvPolynomial (Fin 2) R).totalDegree = 2 := by
    have hm : (X 0 * X 1 : MvPolynomial (Fin 2) R) = monomial sepM01 1 := by
      simp [sepM01, X, monomial_mul_monomial]
    rw [hm, totalDegree_monomial _ one_ne_zero]
    simp [sepM01, Finsupp.sum_add_index]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sepF₁, totalDegree_add_eq_left_of_totalDegree_lt] <;>
      simp [totalDegree_X_pow, totalDegree_X]
  · simp [sepF₂, totalDegree_X_pow]
  · rw [show sepF₃ R = X 1 + (-1) by simp [sepF₃, sub_eq_add_neg],
      totalDegree_add_eq_left_of_totalDegree_lt] <;> simp [totalDegree_X]
  · rw [show sepF₄ R = -(X 0 * X 1) + (-1) by simp [sepF₄, sub_eq_add_neg],
      totalDegree_add_eq_left_of_totalDegree_lt]
    · simpa using hxy
    · simp [hxy]

private theorem sepI_summand_singleton [IsStrictOrderedRing R]
    {t : SOS.Psatz.Summand (Fin 2) R} (hsub : ↑t.factors ⊆ sepI R) (hdeg : t.degree ≤ 2)
    {f : MvPolynomial (Fin 2) R} (hf : f ∈ t.factors) :
    ∃ c : R, 0 ≤ t.weight → 0 ≤ c ∧ t.toPoly = C c * f := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := sepF_degrees (R := R)
  rw [SOS.Psatz.Summand.degree_def] at hdeg
  have hpos (g : MvPolynomial (Fin 2) R) (hg : g ∈ t.factors) : 1 ≤ g.totalDegree := by
    rcases hsub hg with rfl | rfl | rfl | rfl <;> omega
  have hb0 : t.base.totalDegree = 0 := by
    have := Finset.single_le_sum (f := MvPolynomial.totalDegree) (fun _ _ => Nat.zero_le _) hf
    have := hpos f hf
    omega
  have hfeq : t.factors = {f} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hf, fun g hg => ?_⟩
    by_contra hne
    have hpair : ({f, g} : Finset _) ⊆ t.factors := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hf
      · exact Finset.mem_singleton.1 hx ▸ hg
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := MvPolynomial.totalDegree)
      hpair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hne)] at hsum
    rcases hsub hf with rfl | rfl | rfl | rfl <;>
      rcases hsub hg with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | omega
  set b₀ := t.base.coeff 0
  have hbase : t.base = C b₀ := totalDegree_eq_zero_iff_eq_C.1 hb0
  refine ⟨t.weight * b₀ ^ 2, fun hw => ⟨mul_nonneg hw (sq_nonneg _), ?_⟩⟩
  rw [SOS.Psatz.Summand.toPoly_def, hfeq, Finset.prod_singleton, hbase, ← map_pow, ← map_mul]

private theorem fin2_finsupp_ne {m n : Fin 2 →₀ ℕ} (i : Fin 2) (h : m i ≠ n i) : m ≠ n :=
  fun heq => h (congrArg (fun f => f i) heq)

omit [LinearOrder R] in
private theorem coeff_sep_quad (w c₀ c₁ c₂ : R) :
    let q : MvPolynomial (Fin 2) R := C w * (C c₀ + C c₁ * X 0 + C c₂ * X 1) ^ 2
    q.coeff sepM11 = w * c₂ ^ 2 ∧ q.coeff sepM01 = 2 * w * c₁ * c₂ ∧
      q.coeff sepM1 = 2 * w * c₀ * c₂ := by
  intro q
  have hexp : q = C (w * c₀ ^ 2) + C (2 * w * c₀ * c₁) * monomial (Finsupp.single 0 1) 1 +
      C (2 * w * c₀ * c₂) * monomial sepM1 1 +
      C (w * c₁ ^ 2) * monomial (Finsupp.single 0 2) 1 +
      C (2 * w * c₁ * c₂) * monomial sepM01 1 + C (w * c₂ ^ 2) * monomial sepM11 1 := by
    have h0sq : monomial (Finsupp.single (0 : Fin 2) 2) (1 : R) = X 0 ^ 2 := by
      simp [X, pow_two, monomial_mul_monomial, ← Finsupp.single_add]
    have h1sq : monomial sepM11 (1 : R) = X 1 ^ 2 := by
      simp [sepM11, X, pow_two, monomial_mul_monomial, ← Finsupp.single_add]
    have h01 : monomial sepM01 (1 : R) = X 0 * X 1 := by simp [sepM01, X, monomial_mul_monomial]
    rw [h0sq, h1sq, h01]
    change C w * (C c₀ + C c₁ * X 0 + C c₂ * X 1) ^ 2 =
      C (w * c₀ ^ 2) + C (2 * w * c₀ * c₁) * X 0 + C (2 * w * c₀ * c₂) * X 1 +
      C (w * c₁ ^ 2) * X 0 ^ 2 + C (2 * w * c₁ * c₂) * (X 0 * X 1) + C (w * c₂ ^ 2) * X 1 ^ 2
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [hexp]
  simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_C_mul, coeff_C, coeff_monomial]
  simp [Finsupp.ext_iff, Fin.forall_fin_two, sepM11, sepM01, sepM1]

private structure SepSummandProps (p : MvPolynomial (Fin 2) R) : Prop where
  c11_nn : 0 ≤ p.coeff sepM11
  c01_nonpos : p.coeff sepM11 = 0 → p.coeff sepM01 ≤ 0
  c1_nn : p.coeff sepM11 = 0 → 0 ≤ p.coeff sepM1
  eval0_nn : p.coeff sepM11 = 0 → p.coeff sepM01 = 0 → p.coeff sepM1 = 0 →
    0 ≤ eval (0 : Fin 2 → R) p

private theorem eq_C_add_sum_C_mul_X_of_totalDegree_le_one {σ R : Type*} [Fintype σ]
    [CommSemiring R] {p : MvPolynomial σ R} (hp : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + ∑ i : σ, C (p.coeff (Finsupp.single i 1)) * X i := by
  classical
  ext m
  rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_C, coeff_sum]
  simp only [coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero]
  by_cases hm0 : m = 0
  · subst hm0
    simp [(Finsupp.single_ne_zero.2 one_ne_zero).symm]
  · rw [ite_eq_right hm0, zero_add]
    by_cases hsum : m.sum (fun _ e => e) ≤ 1
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hm0
      have hmi : m i = 1 := by
        have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
        have hle : m i ≤ m.sum (fun _ e => e) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        omega
      have hm_eq : m = Finsupp.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [hmi]
        · rw [Finsupp.single_eq_of_ne hji]
          by_contra hne
          have hj : j ∈ m.support := Finsupp.mem_support_iff.2 hne
          have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => m k)
            (show ({i, j} : Finset σ) ⊆ m.support by
              intro x hx
              rcases Finset.mem_insert.1 hx with rfl | hx
              · exact hi
              · exact Finset.mem_singleton.1 hx ▸ hj)
            (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_pair (Ne.symm hji)] at hpair
          have : 0 < m j := Nat.pos_of_ne_zero hne
          rw [Finsupp.sum] at hsum
          omega
      subst hm_eq
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        exact ite_eq_right fun h => hji (Finsupp.single_left_injective one_ne_zero h.symm)
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [coeff_eq_zero_of_totalDegree_lt (hp.trans_lt (Nat.lt_of_not_le hsum))]
      symm
      refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hsum ?_
      rw [h, Finsupp.sum_single_index (by simp)]

private theorem sepSummandProps_empty [IsStrictOrderedRing R]
    {t : SOS.Psatz.Summand (Fin 2) R} (hw : 0 ≤ t.weight) (hdeg : t.degree ≤ 2)
    (he : t.factors = ∅) : SepSummandProps t.toPoly := by
  rw [SOS.Psatz.Summand.degree_def, he, Finset.sum_empty, add_zero] at hdeg
  set c₀ := t.base.coeff 0
  set c₁ := t.base.coeff (Finsupp.single 0 1)
  set c₂ := t.base.coeff (Finsupp.single 1 1)
  have hbase : t.base = C c₀ + C c₁ * X 0 + C c₂ * X 1 := by
    have hlin := eq_C_add_sum_C_mul_X_of_totalDegree_le_one (p := t.base) (by omega)
    rw [Fin.sum_univ_two] at hlin
    linear_combination hlin
  have hpoly : t.toPoly = C t.weight * (C c₀ + C c₁ * X 0 + C c₂ * X 1) ^ 2 := by
    rw [SOS.Psatz.Summand.toPoly_def, he, Finset.prod_empty, mul_one, hbase]
  obtain ⟨h11, h01, h1⟩ := coeff_sep_quad t.weight c₀ c₁ c₂
  rw [hpoly]
  refine ⟨h11 ▸ mul_nonneg hw (sq_nonneg _), fun hz => ?_, fun hz => ?_, fun _ _ _ => ?_⟩
  · rw [h11] at hz
    rcases mul_eq_zero.1 hz with hw0 | hc2
    · rw [h01, hw0]; simp
    · rw [h01, sq_eq_zero_iff.1 hc2]; simp
  · rw [h11] at hz
    rcases mul_eq_zero.1 hz with hw0 | hc2
    · rw [h1, hw0]; simp
    · rw [h1, sq_eq_zero_iff.1 hc2]; simp
  · simp only [map_mul, eval_C, map_pow]
    exact mul_nonneg hw (sq_nonneg _)

private theorem sepSummandProps_singleton [IsStrictOrderedRing R]
    {f : MvPolynomial (Fin 2) R} (hf : f ∈ sepI R) {c : R} (hc : 0 ≤ c) :
    SepSummandProps (C c * f) := by
  have h0sq : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) R) = monomial (Finsupp.single 0 2) 1 := by
    simp [X, pow_two, monomial_mul_monomial, ← Finsupp.single_add]
  have h01 : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) R) = monomial sepM01 1 := by
    simp [sepM01, X, monomial_mul_monomial]
  have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = monomial (Finsupp.single 0 1) 1 := rfl
  have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) R) = monomial sepM1 1 := rfl
  rcases hf with rfl | rfl | rfl | rfl
  · refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ _ _ => by simp [sepF₁]⟩ <;>
      (dsimp only [sepF₁]; rw [mul_add, h0sq, hX0])
    · simp [coeff_C_mul, coeff_monomial,
        fin2_finsupp_ne 1 (by simp : sepM11 1 ≠ (Finsupp.single (0 : Fin 2) 2) 1),
        fin2_finsupp_ne 1 (by simp : sepM11 1 ≠ (Finsupp.single (0 : Fin 2) 1) 1)]
    · simp [coeff_C_mul, coeff_monomial,
        fin2_finsupp_ne 1 (by simp : sepM01 1 ≠ (Finsupp.single (0 : Fin 2) 2) 1),
        fin2_finsupp_ne 1 (by simp : sepM01 1 ≠ (Finsupp.single (0 : Fin 2) 1) 1)]
    · simp [coeff_C_mul, coeff_monomial,
        fin2_finsupp_ne 1 (by simp : sepM1 1 ≠ (Finsupp.single (0 : Fin 2) 2) 1),
        fin2_finsupp_ne 1 (by simp : sepM1 1 ≠ (Finsupp.single (0 : Fin 2) 1) 1)]
  · refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ _ _ => by simp [sepF₂]⟩ <;>
      simp [sepF₂, h0sq, coeff_C_mul, coeff_monomial,
        fin2_finsupp_ne 1 (by simp : sepM11 1 ≠ (Finsupp.single (0 : Fin 2) 2) 1),
        fin2_finsupp_ne 1 (by simp : sepM01 1 ≠ (Finsupp.single (0 : Fin 2) 2) 1),
        fin2_finsupp_ne 1 (by simp : sepM1 1 ≠ (Finsupp.single (0 : Fin 2) 2) 1)]
  · refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ _ h1z => ?_⟩
    · simp [sepF₃, hX1, coeff_C_mul, coeff_one, coeff_monomial,
        fin2_finsupp_ne 1 (by simp : sepM11 1 ≠ sepM1 1),
        fin2_finsupp_ne 1 (by simp : sepM11 1 ≠ (0 : Fin 2 →₀ ℕ) 1)]
    · simp [sepF₃, hX1, coeff_C_mul, coeff_one, coeff_monomial,
        fin2_finsupp_ne 0 (by simp : sepM01 0 ≠ sepM1 0),
        fin2_finsupp_ne 0 (by simp : sepM01 0 ≠ (0 : Fin 2 →₀ ℕ) 0)]
    · simpa [sepF₃, hX1, coeff_C_mul, coeff_one, coeff_monomial,
        fin2_finsupp_ne 1 (by simp : sepM1 1 ≠ (0 : Fin 2 →₀ ℕ) 1)] using hc
    · have hcz : c = 0 := by
        simpa [sepF₃, hX1, coeff_C_mul, coeff_one, coeff_monomial,
          fin2_finsupp_ne 1 (by simp : sepM1 1 ≠ (0 : Fin 2 →₀ ℕ) 1)] using h1z
      simp [sepF₃, hcz]
  · refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ h01z _ => ?_⟩
    · simp [sepF₄, h01, coeff_C_mul, coeff_one, coeff_monomial,
        fin2_finsupp_ne 1 (by simp : sepM11 1 ≠ sepM01 1),
        fin2_finsupp_ne 1 (by simp : sepM11 1 ≠ (0 : Fin 2 →₀ ℕ) 1)]
    · simpa [sepF₄, h01, coeff_C_mul, coeff_one, coeff_monomial,
        fin2_finsupp_ne 0 (by simp : sepM01 0 ≠ (0 : Fin 2 →₀ ℕ) 0)] using hc
    · simp [sepF₄, h01, coeff_C_mul, coeff_one, coeff_monomial,
        fin2_finsupp_ne 0 (by simp : sepM1 0 ≠ sepM01 0),
        fin2_finsupp_ne 1 (by simp : sepM1 1 ≠ (0 : Fin 2 →₀ ℕ) 1)]
    · have hcz : c = 0 := by
        simpa [sepF₄, h01, coeff_C_mul, coeff_one, coeff_monomial,
          fin2_finsupp_ne 0 (by simp : sepM01 0 ≠ (0 : Fin 2 →₀ ℕ) 0)] using h01z
      simp [sepF₄, hcz]

omit [LinearOrder R] in
private theorem list_sum_coeff_neg_one {ls : List (MvPolynomial (Fin 2) R)} (hsum : ls.sum = -1)
    {m : Fin 2 →₀ ℕ} (hm : m ≠ 0) : (ls.map fun p => p.coeff m).sum = 0 := by
  have hlist (xs : List (MvPolynomial (Fin 2) R)) :
      (xs.map fun p => p.coeff m).sum = xs.sum.coeff m := by
    induction xs with
    | nil => simp
    | cons p ps ih => simp [ih]
  rw [hlist, hsum, AddMonoidAlgebra.coeff_neg, neg_apply, coeff_one,
    ite_eq_right hm, neg_zero]

private theorem sepI_all_coeff_zero_of_nonneg [IsStrictOrderedRing R]
    {rs : List (SOS.Psatz.Summand (Fin 2) R)}
    (hsum : (rs.map SOS.Psatz.Summand.toPoly).sum = -1)
    {m : Fin 2 →₀ ℕ} (hm : m ≠ 0) (hnn : ∀ t ∈ rs, 0 ≤ t.toPoly.coeff m) :
    ∀ t ∈ rs, t.toPoly.coeff m = 0 := by
  have hsm := list_sum_coeff_neg_one hsum hm
  rw [List.map_map] at hsm
  exact fun t ht => List.all_zero_of_le_zero_le_of_sum_eq_zero (fun _ ha => by
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ha; exact hnn t' ht')
    hsm (List.mem_map_of_mem ht)

private theorem sepI_all_coeff_zero_of_nonpos [IsStrictOrderedRing R]
    {rs : List (SOS.Psatz.Summand (Fin 2) R)}
    (hsum : (rs.map SOS.Psatz.Summand.toPoly).sum = -1)
    {m : Fin 2 →₀ ℕ} (hm : m ≠ 0) (hnp : ∀ t ∈ rs, t.toPoly.coeff m ≤ 0) :
    ∀ t ∈ rs, t.toPoly.coeff m = 0 := by
  have hsm := list_sum_coeff_neg_one hsum hm
  rw [List.map_map] at hsm
  change (rs.map fun t => t.toPoly.coeff m).sum = 0 at hsm
  have hl (l : List R) : (l.map Neg.neg).sum = -l.sum := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih, add_comm]
  have hsm' : (rs.map fun t => -t.toPoly.coeff m).sum = 0 := by
    have h1 := hl (rs.map fun t => t.toPoly.coeff m)
    rw [List.map_map] at h1
    change (rs.map fun t => -t.toPoly.coeff m).sum = -(rs.map fun t => t.toPoly.coeff m).sum at h1
    rw [h1, hsm, neg_zero]
  exact fun t ht => neg_eq_zero.1 <| List.all_zero_of_le_zero_le_of_sum_eq_zero
    (l := rs.map fun t => -t.toPoly.coeff m)
    (fun _ ha => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ha; exact neg_nonneg.2 (hnp t' ht'))
    hsm' (List.mem_map_of_mem ht)

private theorem sepI_not_static_two [IsStrictOrderedRing R] :
    ¬ SOS.Psatz.RefutableInDegree (sepI R) ∅ 2 := by
  classical
  intro hstatic
  obtain ⟨r⟩ := SOS.Psatz.refutableInDegree_iff.1 hstatic
  have hsum_eq : (r.summands.map SOS.Psatz.Summand.toPoly).sum = -1 := by
    have heq_nil : r.eqTerms = [] := by
      cases hq : r.eqTerms with
      | nil => rfl
      | cons q _ => exact False.elim (by simpa using r.eqTerm_mem q (hq ▸ List.mem_cons_self))
    simpa [heq_nil] using r.eq
  have hprops (t : SOS.Psatz.Summand (Fin 2) R) (ht : t ∈ r.summands) :
      SepSummandProps t.toPoly := by
    rcases t.factors.eq_empty_or_nonempty with he | ⟨f, hf⟩
    · exact sepSummandProps_empty (r.weight_nonneg t ht) (r.degree_le t ht) he
    · obtain ⟨c, hc⟩ := sepI_summand_singleton (r.factors_subset t ht) (r.degree_le t ht) hf
      obtain ⟨hcnn, hpoly⟩ := hc (r.weight_nonneg t ht)
      rw [hpoly]
      exact sepSummandProps_singleton (r.factors_subset t ht hf) hcnn
  have h11 := sepI_all_coeff_zero_of_nonneg hsum_eq
    (fin2_finsupp_ne 1 (by simp : sepM11 1 ≠ (0 : Fin 2 →₀ ℕ) 1)) fun t ht => (hprops t ht).c11_nn
  have h01 := sepI_all_coeff_zero_of_nonpos hsum_eq
    (fin2_finsupp_ne 0 (by simp : sepM01 0 ≠ (0 : Fin 2 →₀ ℕ) 0))
    fun t ht => (hprops t ht).c01_nonpos (h11 t ht)
  have h1 := sepI_all_coeff_zero_of_nonneg hsum_eq
    (fin2_finsupp_ne 1 (by simp : sepM1 1 ≠ (0 : Fin 2 →₀ ℕ) 1))
    fun t ht => (hprops t ht).c1_nn (h11 t ht)
  have heval_sum : 0 ≤ eval (0 : Fin 2 → R) (r.summands.map SOS.Psatz.Summand.toPoly).sum := by
    rw [map_list_sum]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    exact (hprops t ht).eval0_nn (h11 t ht) (h01 t ht) (h1 t ht)
  rw [hsum_eq, map_neg, map_one] at heval_sum
  linarith [zero_lt_one (α := R)]

end DynamicVsStaticSep

/-- **Fixed-degree separation (`StaticPsatz (deg 2) ⊊ DynamicPsatz (deg 2)`)** over every strictly
ordered commutative ring `R`: cancelling quadratic terms dynamically (`(X₀² + X₀) + (-X₀²) = X₀`)
lets degree-`2` dynamic Positivstellensatz refute `{X₀² + X₀, -X₀², X₁ - 1, -(X₀ X₁) - 1}` via
`X₀ (X₁ - 1) + X₀ + (-(X₀ X₁) - 1) = -1`, whereas static degree-`2` Positivstellensatz cannot
refute it. -/
theorem exists_dynamicPsatz_two_and_not_static_two [IsStrictOrderedRing R] :
    ∃ I : Set (MvPolynomial (Fin 2) R),
      RefutableInDegree I ∅ 2 ∧ ¬ SOS.Psatz.RefutableInDegree I ∅ 2 :=
  ⟨sepI R, sepI_dynamicPsatz_two, sepI_not_static_two⟩

/-- **Unconditional `Ω(n)` formal-degree lower bound for formal-degree dynamic Positivstellensatz**
on constant-width expander Tseitin parity systems (transferred from static `SOS.Psatz` via
`formalRefutable_iff_static`; see `## Scope` for the distinction from total-degree
`DynamicPsatz.RefutableInDegree`): for every `n ≥ 2` there is an unsatisfiable `120`-bounded-width
parity system on `n` equations whose `DynamicPsatz.FormalRefutable` refutation over every strictly
ordered commutative ring requires formal degree at least `n / 18000`. -/
theorem exists_forall_dynamicPsatz_formalRefutable_le.{u} :
    ∀ n ≥ 2, ∃ m ≤ 120 * n, ∃ P : ParitySystem (Fin m),
      P.length = n ∧ (∀ e ∈ P, #e.vars ≤ 120) ∧ (∀ a, ¬ P.Holds a) ∧
      ∀ (R : Type u) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (d : ℕ),
        FormalRefutable (∅ : Set (MvPolynomial (Fin m) R)) {g | g ∈ P.toPolys R} d →
          n ≤ 18000 * d := by
  intro n hn
  obtain ⟨m, hm, P, hlen, hvars, hunsat, hbound⟩ :=
    ParitySystem.exists_forall_sos_refutableInDegree_le n hn
  refine ⟨m, hm, P, hlen, hvars, hunsat, fun R _ _ _ d hdyn => ?_⟩
  have hstatic : SOS.Psatz.RefutableInDegree (∅ : Set (MvPolynomial (Fin m) R))
      {g | g ∈ P.toPolys R} d :=
    (formalRefutable_iff_static _ _ d).1 hdyn
  exact hbound R d (SOS.Psatz.refutableInDegree_empty_iff.1 hstatic)

end DynamicPsatz

/-! ## Section 5: Unconditional Rank, Degree, and Size Lower Bounds -/

section UnconditionalLowerBounds

section DegTwoEval

variable {V R : Type*} [CommRing R]

private noncomputable def monoVal (y : V → R) (Y : V → V → R) (m : V →₀ ℕ) : R :=
  letI := Classical.decEq V
  if hm0 : m = 0 then 1
  else
    let u := Classical.choose (Finsupp.support_nonempty_iff.2 hm0)
    let m1 := m - Finsupp.single u 1
    if hm1 : m1 = 0 then y u
    else
      let v := Classical.choose (Finsupp.support_nonempty_iff.2 hm1)
      if m1 - Finsupp.single v 1 = 0 then Y u v else 0

private theorem monoVal_zero (y : V → R) (Y : V → V → R) : monoVal y Y 0 = 1 := by
  simp [monoVal]

private theorem choose_support_eq_of_eq_single {m : V →₀ ℕ} {a : V}
    (hm : m ≠ 0) (heq : m = Finsupp.single a 1) :
    Classical.choose (Finsupp.support_nonempty_iff.2 hm) = a := by
  classical
  have hspec := Classical.choose_spec (Finsupp.support_nonempty_iff.2 hm)
  rw [Finsupp.mem_support_iff] at hspec
  have hval := congrArg (fun f => f (Classical.choose (Finsupp.support_nonempty_iff.2 hm))) heq
  rw [hval] at hspec
  by_contra hne
  rw [Finsupp.single_apply, ite_eq_right hne] at hspec
  exact hspec rfl

private theorem monoVal_single_one (y : V → R) (Y : V → V → R) (a : V) :
    monoVal y Y (Finsupp.single a 1) = y a := by
  classical
  have hm0 : Finsupp.single a 1 ≠ 0 := by simp
  simp only [monoVal, hm0, ↓reduceDIte, choose_support_eq_of_eq_single hm0 rfl, tsub_self]

private theorem monoVal_single_add_single_aux (y : V → R) (Y : V → V → R) {m : V →₀ ℕ}
    (hm0 : m ≠ 0) {x z : V}
    (hu : Classical.choose (Finsupp.support_nonempty_iff.2 hm0) = x)
    (hm1 : m - Finsupp.single x 1 = Finsupp.single z 1) :
    monoVal y Y m = Y x z := by
  classical
  have hm1_eq : m - Finsupp.single (Classical.choose (Finsupp.support_nonempty_iff.2 hm0)) 1 =
      Finsupp.single z 1 := by rwa [hu]
  have hm1_ne : m - Finsupp.single (Classical.choose (Finsupp.support_nonempty_iff.2 hm0)) 1 ≠ 0 :=
    hm1_eq.symm ▸ (by simp)
  have hv := choose_support_eq_of_eq_single hm1_ne hm1_eq
  have hzero : m - Finsupp.single (Classical.choose (Finsupp.support_nonempty_iff.2 hm0)) 1 -
      Finsupp.single (Classical.choose (Finsupp.support_nonempty_iff.2 hm1_ne)) 1 = 0 := by
    rw [hv, hm1_eq, tsub_self]
  simp only [monoVal, hm0, ↓reduceDIte, hm1_ne, hzero, ↓reduceIte]
  exact congrArg₂ Y hu hv

private theorem monoVal_single_add_single (y : V → R) {Y : V → V → R}
    (hY : ∀ u v, Y u v = Y v u) (a b : V) :
    monoVal y Y (Finsupp.single a 1 + Finsupp.single b 1) = Y a b := by
  classical
  let m : V →₀ ℕ := Finsupp.single a 1 + Finsupp.single b 1
  have hm0 : m ≠ 0 := fun h => by
    have := congrArg (fun f => f a) h
    simp [m] at this
  have hspec := Classical.choose_spec (Finsupp.support_nonempty_iff.2 hm0)
  rw [Finsupp.mem_support_iff] at hspec
  have hcases : Classical.choose (Finsupp.support_nonempty_iff.2 hm0) = a ∨
      Classical.choose (Finsupp.support_nonempty_iff.2 hm0) = b := by
    by_contra hnot
    push Not at hnot
    simp [m, hnot.1, hnot.2] at hspec
  rcases hcases with hu | hu
  · exact monoVal_single_add_single_aux y Y hm0 hu (by simp [m])
  · exact (monoVal_single_add_single_aux y Y hm0 hu (by simp [m])).trans (hY b a)

private noncomputable def evalDegTwo (y : V → R) (Y : V → V → R) :
    MvPolynomial V R →ₗ[R] R where
  toFun p := ∑ m ∈ p.support, p.coeff m * monoVal y Y m
  map_add' p q := by
    classical
    let S := p.support ∪ q.support
    have hp : ∑ m ∈ p.support, p.coeff m * monoVal y Y m =
        ∑ m ∈ S, p.coeff m * monoVal y Y m :=
      Finset.sum_subset Finset.subset_union_left fun m _ hm => by
        rw [Finsupp.notMem_support_iff.1 hm, zero_mul]
    have hq : ∑ m ∈ q.support, q.coeff m * monoVal y Y m =
        ∑ m ∈ S, q.coeff m * monoVal y Y m :=
      Finset.sum_subset Finset.subset_union_right fun m _ hm => by
        rw [Finsupp.notMem_support_iff.1 hm, zero_mul]
    have hpq : ∑ m ∈ (p + q).support, (p + q).coeff m * monoVal y Y m =
        ∑ m ∈ S, (p + q).coeff m * monoVal y Y m :=
      Finset.sum_subset Finsupp.support_add fun m _ hm => by
        rw [Finsupp.notMem_support_iff.1 hm, zero_mul]
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by
      rw [AddMonoidAlgebra.coeff_add, add_apply, add_mul]
  map_smul' r p := by
    classical
    have hsp : (r • p).support ⊆ p.support := Finsupp.support_smul
    rw [Finset.sum_subset hsp fun m _ hm => by rw [Finsupp.notMem_support_iff.1 hm, zero_mul],
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [mul_assoc]

private theorem evalDegTwo_monomial (y : V → R) (Y : V → V → R) (m : V →₀ ℕ) (c : R) :
    evalDegTwo y Y (monomial m c) = c * monoVal y Y m := by
  classical
  change ∑ m' ∈ (monomial m c).support, (monomial m c).coeff m' * monoVal y Y m' = c * monoVal y Y m
  by_cases hc : c = 0
  · subst hc; simp
  · simp [MvPolynomial.support_monomial, hc]

private theorem evalDegTwo_C (y : V → R) (Y : V → V → R) (c : R) :
    evalDegTwo y Y (C c) = c := by
  rw [C_apply, evalDegTwo_monomial, monoVal_zero, mul_one]

private theorem evalDegTwo_one (y : V → R) (Y : V → V → R) :
    evalDegTwo y Y (1 : MvPolynomial V R) = 1 := by
  rw [← map_one C, evalDegTwo_C]

private theorem evalDegTwo_C_mul (y : V → R) (Y : V → V → R) (c : R) (p : MvPolynomial V R) :
    evalDegTwo y Y (C c * p) = c * evalDegTwo y Y p := by
  rw [← smul_eq_C_mul, (evalDegTwo y Y).map_smul, smul_eq_mul]

private theorem evalDegTwo_X (y : V → R) (Y : V → V → R) (v : V) :
    evalDegTwo y Y (X v) = y v := by
  rw [X, evalDegTwo_monomial, monoVal_single_one, one_mul]

private theorem evalDegTwo_C_mul_X (y : V → R) (Y : V → V → R) (c : R) (v : V) :
    evalDegTwo y Y (C c * X v) = c * y v := by
  rw [evalDegTwo_C_mul, evalDegTwo_X]

private theorem evalDegTwo_X_mul_X (y : V → R) {Y : V → V → R}
    (hY : ∀ u v, Y u v = Y v u) (u v : V) :
    evalDegTwo y Y (X u * X v) = Y u v := by
  rw [X, X, monomial_mul_monomial, one_mul, evalDegTwo_monomial, monoVal_single_add_single y hY,
    one_mul]

private theorem evalDegTwo_X_sq_sub_X (y : V → R) {Y : V → V → R}
    (hY : ∀ u v, Y u v = Y v u) (hdiag : ∀ v, Y v v = y v) (v : V) :
    evalDegTwo y Y (X v ^ 2 - X v) = 0 := by
  rw [pow_two, map_sub, evalDegTwo_X_mul_X y hY, evalDegTwo_X, hdiag, sub_self]

private theorem eval_eq_coeff_zero_add_sum [Fintype V] (y : V → R) {q : MvPolynomial V R}
    (hq : q.totalDegree ≤ 1) :
    eval y q = q.coeff 0 + ∑ i : V, q.coeff (Finsupp.single i 1) * y i := by
  conv_lhs => rw [DynamicPsatz.eq_C_add_sum_C_mul_X_of_totalDegree_le_one hq]
  simp

private theorem evalDegTwo_eq_eval_of_totalDegree_le_one [Finite V]
    (y : V → R) (Y : V → V → R) {p : MvPolynomial V R} (hp : p.totalDegree ≤ 1) :
    evalDegTwo y Y p = eval y p := by
  cases nonempty_fintype V
  conv_lhs => rw [DynamicPsatz.eq_C_add_sum_C_mul_X_of_totalDegree_le_one hp]
  conv_rhs => rw [DynamicPsatz.eq_C_add_sum_C_mul_X_of_totalDegree_le_one hp]
  simp only [map_add, map_sum, evalDegTwo_C, evalDegTwo_C_mul_X, eval_C, eval_mul, eval_X]

private theorem evalDegTwo_X_mul_of_totalDegree_le_one [Fintype V]
    (y : V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u) (u : V)
    {q : MvPolynomial V R} (hq : q.totalDegree ≤ 1) :
    evalDegTwo y Y (X u * q) =
      q.coeff 0 * y u + ∑ v : V, q.coeff (Finsupp.single v 1) * Y u v := by
  conv_lhs =>
    rw [DynamicPsatz.eq_C_add_sum_C_mul_X_of_totalDegree_le_one hq, mul_add, Finset.mul_sum]
  simp only [map_add, map_sum]
  congr 1
  · rw [mul_comm, evalDegTwo_C_mul_X]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [show X u * (C (q.coeff (Finsupp.single v 1)) * X v) =
      C (q.coeff (Finsupp.single v 1)) * (X u * X v) by ring,
      evalDegTwo_C_mul, evalDegTwo_X_mul_X y hY]

private theorem evalDegTwo_one_sub_X_mul_of_totalDegree_le_one [Finite V]
    (y : V → R) (Y : V → V → R) (u : V)
    {q : MvPolynomial V R} (hq : q.totalDegree ≤ 1) :
    evalDegTwo y Y ((1 - X u) * q) = eval y q - evalDegTwo y Y (X u * q) := by
  rw [sub_mul, one_mul, map_sub, evalDegTwo_eq_eval_of_totalDegree_le_one _ _ hq]

private theorem linear_sq_expand [Fintype V] (c₀ : R) (c : V → R) :
    (C c₀ + ∑ v : V, C (c v) * X v) ^ 2 = C (c₀ ^ 2) + ∑ v : V, C (2 * c₀ * c v) * X v +
      ∑ u : V, ∑ v : V, C (c u * c v) * (X u * X v) := by
  sum_ring [map_mul, map_pow, map_ofNat]

private theorem sum_diag_sq_split [Fintype V] [DecidableEq V] (y c : V → R) :
    ∑ u : V, ∑ v : V, c u * c v * (if u = v then y u else y u * y v) =
      (∑ v : V, c v * y v) ^ 2 + ∑ v : V, c v ^ 2 * y v * (1 - y v) := by
  have hmulp : (∑ x : V, c x * y x) ^ 2 = ∑ u : V, ∑ v : V, c u * y u * (c v * y v) := by
    sum_ring
  rw [hmulp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hdiff : ∑ v : V, (c u * c v * (if u = v then y u else y u * y v) -
      c u * y u * (c v * y v)) = c u ^ 2 * y u * (1 - y u) := by
    rw [Finset.sum_eq_single u]
    · simp; ring
    · intro v _ hvu; simp [hvu.symm]; ring
    · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [Finset.sum_sub_distrib] at hdiff
  linear_combination hdiff

private theorem evalDegTwo_diag_sq [Fintype V] [DecidableEq V] (y : V → R)
    {s : MvPolynomial V R} (hs : s.totalDegree ≤ 1) :
    let Y : V → V → R := fun u v => if u = v then y u else y u * y v
    evalDegTwo y Y (s ^ 2) = (eval y s) ^ 2 +
      ∑ v : V, (s.coeff (Finsupp.single v 1)) ^ 2 * y v * (1 - y v) := by
  intro Y
  have hY : ∀ u v, Y u v = Y v u := fun u v => by
    by_cases h : u = v
    · subst h; rfl
    · simp [Y, h, Ne.symm h, mul_comm]
  let c₀ := s.coeff 0
  let c : V → R := fun v => s.coeff (Finsupp.single v 1)
  have hs_eq : s = C c₀ + ∑ v : V, C (c v) * X v :=
    DynamicPsatz.eq_C_add_sum_C_mul_X_of_totalDegree_le_one hs
  rw [eval_eq_coeff_zero_add_sum y hs, add_sq]
  conv_lhs => rw [hs_eq, linear_sq_expand]
  simp only [map_add, map_sum, evalDegTwo_C, evalDegTwo_C_mul, evalDegTwo_X,
    evalDegTwo_X_mul_X y hY]
  sum_ring [Y, sum_diag_sq_split y c]

end DegTwoEval

/-! ### Exact `LS` / `LS_+` Rank `n` on the Half-Cube Corner System and `boxLift ⊊ LS` -/

section HalfCube

/-- The polynomial image `Ineq.toPoly '' CuttingPlanes.halfCubeCornerSys n` of the
Chvátal–Cook–Hartmann half-cube corner system on `n` variables over `R` [ChvatalCookHartmann1989]:
every Boolean corner `a ∈ {0, 1}^n` is cut away, while `x = (1/2, ..., 1/2)` satisfies every
inequality. -/
@[expose] noncomputable def halfCubeCornerSysPolys (n : ℕ) {R : Type*} [CommRing R] :
    Set (MvPolynomial (Fin n) R) :=
  Ineq.toPoly (R := R) '' (CuttingPlanes.halfCubeCornerSys n : Set (Ineq (Fin n)))

private theorem toPoly_cornerIneq {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → Bool) :
    (CuttingPlanes.cornerIneq a).toPoly (R := R) =
      2 * (∑ i : Fin n, (bif a i then 1 - X i else X i)) - 1 := by
  have heq : CuttingPlanes.cornerIneq a =
      (∑ i : Fin n, 2 • (if a i then Ineq.leOne i else Ineq.nonneg i)) + Ineq.contra := by
    ext i
    · simp only [CuttingPlanes.coeff_cornerIneq, Ineq.coeff_add, Ineq.coeff_contra, add_zero]
      have hsum : (∑ j : Fin n, 2 • (if a j then Ineq.leOne j else Ineq.nonneg j)).coeff i =
          ∑ j : Fin n, (2 • (if a j then Ineq.leOne j else Ineq.nonneg j)).coeff i := by
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih => simp
      rw [hsum, Finset.sum_eq_single i]
      · cases a i <;> simp
      · intro j _ hji; cases a j <;> simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [CuttingPlanes.bound_cornerIneq, Ineq.bound_add, Ineq.bound_contra]
      have hsum : (∑ j : Fin n, 2 • (if a j then Ineq.leOne j else Ineq.nonneg j)).bound =
          ∑ j : Fin n, (2 • (if a j then Ineq.leOne j else Ineq.nonneg j)).bound := by
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih => simp
      rw [hsum, Finset.mul_sum]
      have hterm : ∑ j : Fin n, (2 • (if a j then Ineq.leOne j else Ineq.nonneg j)).bound =
          -(∑ j : Fin n, 2 * (a j).toInt) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases a j <;> simp [Bool.toInt]
      rw [hterm]
      ring
  rw [heq, Ineq.toPoly_add, Ineq.toPoly_contra, Ineq.toPoly_sum, Finset.mul_sum, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [two_nsmul, Ineq.toPoly_add]
  cases a i <;> simp <;> ring

private noncomputable def prefixCornerPoly {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → Bool) (k : ℕ) : MvPolynomial (Fin n) R :=
  2 * (∑ i : Fin n, if i.val < k then (bif a i then 1 - X i else X i) else 0) - 1

private theorem prefixCornerPoly_zero {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → Bool) :
    prefixCornerPoly (R := R) a 0 = -1 := by
  simp [prefixCornerPoly]

private theorem prefixCornerPoly_self {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → Bool) :
    prefixCornerPoly (R := R) a n = (CuttingPlanes.cornerIneq a).toPoly := by
  rw [toPoly_cornerIneq]
  simp [prefixCornerPoly]

private theorem prefixCornerPoly_totalDegree_le {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → Bool) (k : ℕ) : (prefixCornerPoly (R := R) a k).totalDegree ≤ 1 := by
  total_degree [prefixCornerPoly, (map_ofNat (C : R →+* MvPolynomial (Fin n) R) 2).symm]
  cases a _ <;> simp only [Bool.cond_true, Bool.cond_false] <;> total_degree

private theorem prefixCornerPoly_step_identity {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → Bool) {k : ℕ} (hk : k < n) :
    let u : Fin n := ⟨k, hk⟩
    (1 - X u) * prefixCornerPoly (R := R) (Function.update a u false) (k + 1) +
      X u * prefixCornerPoly (Function.update a u true) (k + 1) +
      C (4 : R) * (X u ^ 2 - X u) = prefixCornerPoly a k := by
  intro u
  have hsum_upd (b : Bool) :
      (∑ i : Fin n, if i.val < k + 1 then
          (bif Function.update a u b i then 1 - X i else X i)
        else (0 : MvPolynomial (Fin n) R)) =
        (∑ i : Fin n, if i.val < k then
          (bif a i then 1 - X i else X i) else (0 : MvPolynomial (Fin n) R)) +
          (bif b then 1 - X u else X u) := by
    have hsplit := (Finset.add_sum_erase Finset.univ (fun i : Fin n =>
      if i.val < k + 1 then (bif Function.update a u b i then 1 - X i else X i)
      else (0 : MvPolynomial (Fin n) R)) (Finset.mem_univ u)).symm.trans (add_comm _ _)
    have hbase : (∑ i : Fin n, if i.val < k then
          (bif a i then 1 - X i else X i) else (0 : MvPolynomial (Fin n) R)) =
        ∑ i ∈ Finset.univ.erase u,
          if i.val < k then (bif a i then 1 - X i else X i) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp [u]
    rw [hsplit, hbase]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ u := Finset.ne_of_mem_erase hi
      have hne1 : i.val ≠ k := fun h => hne (Fin.ext h)
      have hlt : (i.val < k + 1) ↔ (i.val < k) := by omega
      simp [hlt, Function.update_of_ne hne]
    · simp [u]
  have h0 : prefixCornerPoly (R := R) (Function.update a u false) (k + 1) =
      prefixCornerPoly a k + 2 * X u := by
    simp only [prefixCornerPoly, hsum_upd]; simp; ring
  have h1 : prefixCornerPoly (R := R) (Function.update a u true) (k + 1) =
      prefixCornerPoly a k + 2 * (1 - X u) := by
    simp only [prefixCornerPoly, hsum_upd]; simp; ring
  rw [h0, h1, map_ofNat]
  ring

private theorem prefixCornerPoly_inRound {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {k : LS.Variant} (hk : k.hasBool = true) :
    ∀ r ≤ n, ∀ a : Fin n → Bool,
      LS.InRound k (halfCubeCornerSysPolys (R := R) n) r (prefixCornerPoly a (n - r))
  | 0, _, a => by
    rw [Nat.sub_zero, prefixCornerPoly_self]
    exact LS.InRound.hyp
      ⟨CuttingPlanes.cornerIneq a, CuttingPlanes.mem_halfCubeCornerSys_iff.2 ⟨a, rfl⟩, rfl⟩
  | r + 1, hr, a => by
    have hlt : n - (r + 1) < n := by omega
    let u : Fin n := ⟨n - (r + 1), hlt⟩
    have hupd0 := prefixCornerPoly_inRound (R := R) hk r (by omega) (Function.update a u false)
    have hupd1 := prefixCornerPoly_inRound (R := R) hk r (by omega) (Function.update a u true)
    have hrew : n - r = n - (r + 1) + 1 := by omega
    rw [hrew] at hupd0 hupd1
    have ht0 := hupd0.mulOneSubX u (prefixCornerPoly_totalDegree_le _ _)
    have ht1 := hupd1.mulX u (prefixCornerPoly_totalDegree_le _ _)
    have hb : LS.InRound k (halfCubeCornerSysPolys (R := R) n) (r + 1)
        (C (4 : R) * (X u ^ 2 - X u)) :=
      ((LS.InRound.boolPos (R := R) hk u).smul (by norm_num : (0 : R) ≤ 4)).mono_round
        (Nat.zero_le _)
    have hcomb := (ht0.add ht1).add hb
    rwa [prefixCornerPoly_step_identity a hlt] at hcomb

/-- **Upper bound (`LS` and `LS_+` rank ≤ `n`):** over every strictly ordered commutative ring `R`,
the half-cube corner system on `n` variables is refuted in round `n` for every variant `k` with
Boolean diagonal axioms (`LS`, `LS_+`). -/
theorem halfCubeCornerSysPolys_inRound {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {k : LS.Variant} (hk : k.hasBool = true) (n : ℕ) :
    LS.InRound k (halfCubeCornerSysPolys (R := R) n) n (-1) := by
  have h := prefixCornerPoly_inRound (R := R) hk n le_rfl (fun _ => false)
  simpa [prefixCornerPoly_zero] using h

private theorem cornerIneq_toPoly_nonneg_of_exists_half {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) (a : Fin n → Bool) (y : Fin n → R)
    (hy : ∀ i, y i = 0 ∨ y i = 1 ∨ y i = 1 / 2) (hhalf : ∃ i₀ : Fin n, y i₀ = 1 / 2) :
    0 ≤ eval y ((CuttingPlanes.cornerIneq a).toPoly (R := R)) := by
  rw [toPoly_cornerIneq]
  obtain ⟨i₀, hi₀⟩ := hhalf
  have hterm_nn (i : Fin n) : 0 ≤ eval y (bif a i then 1 - X i else X i) := by
    rcases a i with _ | _ <;> rcases hy i with h | h | h
    all_goals simp [h]
    norm_num
  have hterm_i₀ : (1 / 2 : R) ≤ eval y (bif a i₀ then 1 - X i₀ else X i₀) := by
    rcases a i₀ with _ | _
    · simp [hi₀]
    · simp [hi₀]; norm_num
  have hsum : (1 / 2 : R) ≤ ∑ i : Fin n, eval y (bif a i then 1 - X i else X i) :=
    hterm_i₀.trans (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀))
  simp only [map_sub, map_mul, map_ofNat, map_sum, map_one]
  linarith

private noncomputable def halfDiag {n : ℕ} {R : Type*} [Field R] (y : Fin n → R)
    (u v : Fin n) : R :=
  if u = v then y u else y u * y v

private theorem halfDiag_symm {n : ℕ} {R : Type*} [Field R] (y : Fin n → R) (u v : Fin n) :
    halfDiag y u v = halfDiag y v u := by
  by_cases h : u = v
  · subst h; rfl
  · simp [halfDiag, h, Ne.symm h, mul_comm]

private theorem halfVec_update_vals {n : ℕ} {R : Type*} [Field R] {y : Fin n → R}
    (hy : ∀ i, y i = 0 ∨ y i = 1 ∨ y i = 1 / 2) (v : Fin n) {val : R}
    (hval : val = 0 ∨ val = 1) (i : Fin n) :
    Function.update y v val i = 0 ∨ Function.update y v val i = 1 ∨
      Function.update y v val i = 1 / 2 := by
  by_cases hi : i = v
  · subst hi; simp only [Function.update_self]; tauto
  · simp only [Function.update_of_ne hi]; exact hy i

private theorem halfVec_update_card {n r : ℕ} {R : Type*} [Field R] [DecidableEq R]
    {y : Fin n → R} (hcard : r + 1 < #(Finset.univ.filter fun i => y i = 1 / 2))
    (v : Fin n) (val : R) :
    r < #(Finset.univ.filter fun i => Function.update y v val i = 1 / 2) := by
  have hsub : (Finset.univ.filter fun i => y i = 1 / 2).erase v ⊆
      Finset.univ.filter fun i => Function.update y v val i = 1 / 2 := by
    intro i hi
    have hne : i ≠ v := Finset.ne_of_mem_erase hi
    have heq := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, by simpa [Function.update_of_ne hne] using heq⟩
  have := Finset.pred_card_le_card_erase.trans (Finset.card_le_card hsub)
  omega

private theorem evalDegTwo_halfDiag_mulX_eq {n : ℕ} {R : Type*} [Field R] (y : Fin n → R)
    (v : Fin n) {q : MvPolynomial (Fin n) R} (hq : q.totalDegree ≤ 1) :
    (y v = 0 → evalDegTwo y (halfDiag y) (X v * q) = 0) ∧
    (y v = 1 → evalDegTwo y (halfDiag y) (X v * q) = eval y q) ∧
    (y v = 1 / 2 → evalDegTwo y (halfDiag y) (X v * q) =
      (1 / 2 : R) * eval (Function.update y v 1) q) := by
  rw [evalDegTwo_X_mul_of_totalDegree_le_one y (halfDiag_symm y) v hq]
  refine ⟨fun hv => by simp [halfDiag, hv], fun hv => ?_, fun hv => ?_⟩
  · rw [eval_eq_coeff_zero_add_sum y hq, hv, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hiv : i = v
    · subst hiv; simp [halfDiag, hv]
    · simp [halfDiag, Ne.symm hiv, hv]
  · rw [eval_eq_coeff_zero_add_sum _ hq, hv, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiv : i = v
      · subst hiv; simp [halfDiag, hv]; ring
      · simp [halfDiag, Ne.symm hiv, hiv, hv]; ring

private theorem evalDegTwo_halfDiag_mulOneSubX_half {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (y : Fin n → R) (v : Fin n) {q : MvPolynomial (Fin n) R}
    (hq : q.totalDegree ≤ 1) (hv : y v = 1 / 2) :
    evalDegTwo y (halfDiag y) ((1 - X v) * q) = (1 / 2 : R) * eval (Function.update y v 0) q := by
  have hhalf : (1 : R) - 1 / 2 = 1 / 2 := by norm_num
  rw [evalDegTwo_one_sub_X_mul_of_totalDegree_le_one y (halfDiag y) v hq,
    evalDegTwo_X_mul_of_totalDegree_le_one y (halfDiag_symm y) v hq,
    eval_eq_coeff_zero_add_sum y hq, eval_eq_coeff_zero_add_sum _ hq, hv, mul_add, Finset.mul_sum]
  have hdiff : ∑ i : Fin n, (q.coeff (Finsupp.single i 1) * y i -
      q.coeff (Finsupp.single i 1) * halfDiag y v i) =
      ∑ i : Fin n, (1 / 2 : R) * (q.coeff (Finsupp.single i 1) * Function.update y v 0 i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hiv : i = v
    · subst hiv; simp [halfDiag, hv]
    · simp only [halfDiag, Ne.symm hiv, ↓reduceIte, Function.update_of_ne hiv, hv]
      linear_combination (q.coeff (Finsupp.single i 1) * y i) * hhalf
  rw [Finset.sum_sub_distrib] at hdiff
  linear_combination hdiff + q.coeff 0 * hhalf

private theorem halfCubeCornerSysPolys_lsPlus_mulX {n r : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {v : Fin n} {q : MvPolynomial (Fin n) R} (hqdeg : q.totalDegree ≤ 1)
    (ih : ∀ y : Fin n → R, (∀ i, y i = 0 ∨ y i = 1 ∨ y i = 1 / 2) →
      r < #(Finset.univ.filter fun i => y i = 1 / 2) → 0 ≤ evalDegTwo y (halfDiag y) q)
    {y : Fin n → R} (hy : ∀ i, y i = 0 ∨ y i = 1 ∨ y i = 1 / 2)
    (hcard : r + 1 < #(Finset.univ.filter fun i => y i = 1 / 2)) :
    0 ≤ evalDegTwo y (halfDiag y) (X v * q) := by
  obtain ⟨h0, h1, hhalf⟩ := evalDegTwo_halfDiag_mulX_eq y v hqdeg
  rcases hy v with hv | hv | hv
  · rw [h0 hv]
  · rw [h1 hv, ← evalDegTwo_eq_eval_of_totalDegree_le_one y (halfDiag y) hqdeg]
    exact ih y hy (by omega)
  · rw [hhalf hv, ← evalDegTwo_eq_eval_of_totalDegree_le_one _ (halfDiag _) hqdeg]
    exact mul_nonneg (by norm_num)
      (ih _ (halfVec_update_vals hy v (Or.inr rfl)) (halfVec_update_card hcard v 1))

private theorem halfCubeCornerSysPolys_lsPlus_mulOneSubX {n r : ℕ} {R : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] {v : Fin n} {q : MvPolynomial (Fin n) R}
    (hqdeg : q.totalDegree ≤ 1)
    (ih : ∀ y : Fin n → R, (∀ i, y i = 0 ∨ y i = 1 ∨ y i = 1 / 2) →
      r < #(Finset.univ.filter fun i => y i = 1 / 2) → 0 ≤ evalDegTwo y (halfDiag y) q)
    {y : Fin n → R} (hy : ∀ i, y i = 0 ∨ y i = 1 ∨ y i = 1 / 2)
    (hcard : r + 1 < #(Finset.univ.filter fun i => y i = 1 / 2)) :
    0 ≤ evalDegTwo y (halfDiag y) ((1 - X v) * q) := by
  obtain ⟨h0, h1, _⟩ := evalDegTwo_halfDiag_mulX_eq y v hqdeg
  rcases hy v with hv | hv | hv
  · rw [evalDegTwo_one_sub_X_mul_of_totalDegree_le_one _ _ _ hqdeg, h0 hv, sub_zero,
      ← evalDegTwo_eq_eval_of_totalDegree_le_one y (halfDiag y) hqdeg]
    exact ih y hy (by omega)
  · rw [evalDegTwo_one_sub_X_mul_of_totalDegree_le_one _ _ _ hqdeg, h1 hv, sub_self]
  · rw [evalDegTwo_halfDiag_mulOneSubX_half y v hqdeg hv,
      ← evalDegTwo_eq_eval_of_totalDegree_le_one _ (halfDiag _) hqdeg]
    exact mul_nonneg (by norm_num)
      (ih _ (halfVec_update_vals hy v (Or.inl rfl)) (halfVec_update_card hcard v 0))

private theorem halfCubeCornerSysPolys_lsPlus_invariant {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) {r : ℕ} {p : MvPolynomial (Fin n) R}
    (h : LS.InRound .lsPlus (halfCubeCornerSysPolys (R := R) n) r p) :
    ∀ y : Fin n → R, (∀ i, y i = 0 ∨ y i = 1 ∨ y i = 1 / 2) →
      r < #(Finset.univ.filter fun i => y i = 1 / 2) → 0 ≤ evalDegTwo y (halfDiag y) p := by
  induction h with
  | hyp hp =>
    intro y hy hcard
    obtain ⟨I, hI, rfl⟩ := hp
    obtain ⟨a, rfl⟩ := CuttingPlanes.mem_halfCubeCornerSys_iff.1 hI
    rw [evalDegTwo_eq_eval_of_totalDegree_le_one _ _ (Ineq.totalDegree_toPoly_le _)]
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 hcard
    exact cornerIneq_toPoly_nonneg_of_exists_half n a y hy ⟨i₀, (Finset.mem_filter.1 hi₀).2⟩
  | nonneg v =>
    intro y hy _
    rw [evalDegTwo_X]
    rcases hy v with h | h | h <;> simp [h]
  | leOne v =>
    intro y hy _
    rw [map_sub, evalDegTwo_one, evalDegTwo_X]
    rcases hy v with h | h | h <;> simp [h]
    norm_num
  | const hc =>
    intro _ _ _
    rw [evalDegTwo_C]
    exact hc
  | boolPos _ v =>
    intro y _ _
    rw [evalDegTwo_X_sq_sub_X y (halfDiag_symm y) (fun i => by simp [halfDiag])]
  | boolNeg _ v =>
    intro y _ _
    rw [show X v - X v ^ 2 = -(X v ^ 2 - X v : MvPolynomial (Fin n) R) by ring, map_neg,
      evalDegTwo_X_sq_sub_X y (halfDiag_symm y) (fun i => by simp [halfDiag]), neg_zero]
  | sq _ s hc hs =>
    intro y hy _
    have hy01 (i : Fin n) : 0 ≤ y i ∧ y i ≤ 1 := by
      rcases hy i with h | h | h <;> simp [h]
      norm_num
    rw [evalDegTwo_C_mul]
    change 0 ≤ _ * evalDegTwo y (fun u v => if u = v then y u else y u * y v) (s ^ 2)
    rw [evalDegTwo_diag_sq y hs]
    exact mul_nonneg hc (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (hy01 v).1) (sub_nonneg.2 (hy01 v).2)))
  | lift _ ih =>
    intro y hy hcard
    exact ih y hy (by omega)
  | add _ _ ih1 ih2 =>
    intro y hy hcard
    rw [map_add]
    exact add_nonneg (ih1 y hy hcard) (ih2 y hy hcard)
  | smul hc _ ih =>
    intro y hy hcard
    rw [evalDegTwo_C_mul]
    exact mul_nonneg hc (ih y hy hcard)
  | mulX _ hqdeg _ ih =>
    intro y hy hcard
    exact halfCubeCornerSysPolys_lsPlus_mulX hqdeg ih hy hcard
  | mulOneSubX _ hqdeg _ ih =>
    intro y hy hcard
    exact halfCubeCornerSysPolys_lsPlus_mulOneSubX hqdeg ih hy hcard

private theorem halfCubeCornerSysPolys_lsPlus_rank_gt {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) {r : ℕ} (hr : r < n) :
    ¬ LS.InRound .lsPlus (halfCubeCornerSysPolys (R := R) n) r (-1) := by
  intro h
  let y : Fin n → R := fun _ => 1 / 2
  have hinv := halfCubeCornerSysPolys_lsPlus_invariant n h y (fun _ => Or.inr (Or.inr rfl))
    (by simpa [y] using hr)
  rw [map_neg, evalDegTwo_one] at hinv
  linarith [zero_lt_one (α := R)]

/-- **Exact `LS` and `LS_+` rank `n` on the half-cube corner system** [LovaszSchrijver1991],
[ChvatalCookHartmann1989]: over every strictly ordered field `R` (e.g. `ℚ`, `ℝ`), every variant `k`
with Boolean diagonal axioms (`LS`, `LS_+`) refutes `halfCubeCornerSysPolys n` in round `n` and in
no round `r < n`. -/
theorem halfCubeCornerSysPolys_rank_exact_n {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {k : LS.Variant} (hk : k.hasBool = true) (n : ℕ) :
    LS.InRound k (halfCubeCornerSysPolys (R := R) n) n (-1) ∧
      ∀ r < n, ¬ LS.InRound k (halfCubeCornerSysPolys (R := R) n) r (-1) :=
  ⟨halfCubeCornerSysPolys_inRound hk n, fun _ hr h =>
    halfCubeCornerSysPolys_lsPlus_rank_gt n hr (h.mono_variant (LS.Variant.le_lsPlus _))⟩

/-- **Total separation `boxLift ⊊ LS`:** for every `n ≥ 1` and every strictly ordered field `R`,
`halfCubeCornerSysPolys n` is refutable in `LS` (rank `n`) yet has **no** `boxLift` refutation of
any size, because `x = (1/2, ..., 1/2)` lies in `[0, 1]^n` and satisfies every corner inequality.
(Note that genuine `LS_0` (`N_0`) in [LovaszSchrijver1991] includes `xᵥ² = xᵥ` and refutes this
system in rank `n`.) -/
theorem halfCubeCornerSysPolys_not_refutable_boxLift {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ s, LS.RefutableInSize .boxLift (halfCubeCornerSysPolys (R := R) n) s := by
  rintro ⟨_, ls, hls, hneg, -⟩
  let y : Fin n → R := fun _ => 1 / 2
  have hnn := hls.eval_nonneg_of_box (x := y) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun f hf => by
      obtain ⟨I, hI, rfl⟩ := hf
      obtain ⟨a, rfl⟩ := CuttingPlanes.mem_halfCubeCornerSys_iff.1 hI
      exact cornerIneq_toPoly_nonneg_of_exists_half n a y (fun _ => Or.inr (Or.inr rfl))
        ⟨⟨0, by omega⟩, rfl⟩)
    (-1) hneg
  simp only [map_neg, map_one] at hnn
  linarith [zero_lt_one (α := R)]

end HalfCube

/-! ### Linear Rank Separation `LS ⊊ LS_+` on `PHP^{n+1}_n` and `Resolution ⊊ LS_+` -/

section PigeonholeSeparation

private theorem php_combine_identity {R : Type*} [CommRing R] {m n : ℕ} (hnm : n < m) :
    (∑ i : Fin m, (∑ j : Fin n, (X (i, j) : MvPolynomial (Fin m × Fin n) R) - 1)) +
      (∑ j : Fin n, (1 - ∑ i : Fin m, (X (i, j) : MvPolynomial (Fin m × Fin n) R))) +
      C ((m - n - 1 : ℕ) : R) = -1 := by
  have hcast : (m - n - 1 : ℕ) + n + 1 = m := by omega
  have hC : C ((m - n - 1 : ℕ) : R) =
      (m : MvPolynomial (Fin m × Fin n) R) - (n : MvPolynomial (Fin m × Fin n) R) - 1 := by
    have hm : ((m : ℕ) : MvPolynomial (Fin m × Fin n) R) =
        ((m - n - 1 : ℕ) : MvPolynomial (Fin m × Fin n) R) +
          (n : MvPolynomial (Fin m × Fin n) R) + 1 := by
      have := congrArg (Nat.cast : ℕ → MvPolynomial (Fin m × Fin n) R) hcast.symm
      simpa using this
    rw [map_natCast]
    linear_combination -hm
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  sum_ring [hC]

/-- **`LS_+` refutes `PHP^m_n` (`m > n`) in round `1`** [GrigorievHirschPasechnik2002]:
multiplying `X (i, j) * (1 - X (i, j) - X (i', j))` once from `cnfIneqs`, adding the
degree-`1` squares `(1 - ∑ᵢ Xᵢⱼ)²` and Boolean axioms `(m - 2)(Xᵢⱼ² - Xᵢⱼ)` derives `-1` in round
`1`. -/
theorem pigeonhole_inRound_lsPlus_one {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m n : ℕ} (hnm : n < m) :
    LS.InRound .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n) :
      Set (MvPolynomial (Fin m × Fin n) R)) 1 (-1) := by
  let Γ : Set (MvPolynomial (Fin m × Fin n) R) := SOS.Psatz.cnfIneqs (CNF.pigeonhole m n)
  have hpig (i : Fin m) : LS.InRound .lsPlus Γ 1 (∑ j : Fin n, X (i, j) - 1) :=
    (LS.InRound.hyp (SOS.Psatz.pigeonPoly_mem_cnfIneqs i)).lift
  have hhole (j : Fin n) : LS.InRound .lsPlus Γ 1 (1 - ∑ i : Fin m, X (i, j)) := by
    have hm2 : (0 : R) ≤ (m : R) - 2 :=
      sub_nonneg.2 (by exact_mod_cast (by have := j.pos; omega : 2 ≤ m))
    have hpair : LS.InRound .lsPlus Γ 1
        (∑ i : Fin m, ∑ i' : Fin m,
          (if i = i' then 0 else X (i, j) * (1 - X (i, j) - X (i', j)))) := by
      refine LS.InRound.sum Finset.univ fun i _ => LS.InRound.sum Finset.univ fun i' _ => ?_
      by_cases hii' : i = i'
      · simp only [hii', ↓reduceIte]
        simpa using (LS.InRound.const (R := R) le_rfl).lift
      · simp only [hii', ↓reduceIte]
        exact (LS.InRound.hyp (SOS.Psatz.holePoly_mem_cnfIneqs hii' j)).mulX (i, j)
          (by total_degree)
    have hsq : LS.InRound .lsPlus Γ 1 ((1 - ∑ i : Fin m, X (i, j)) ^ 2) := by
      simpa using (LS.InRound.sq (k := .lsPlus) (Γ := Γ) rfl
        (1 - ∑ i : Fin m, (X (i, j) : MvPolynomial (Fin m × Fin n) R)) zero_le_one
        (by total_degree)).lift
    have hbool : LS.InRound .lsPlus Γ 1
        (C ((m : R) - 2) * ∑ i : Fin m, (X (i, j) ^ 2 - X (i, j))) :=
      ((LS.InRound.sum Finset.univ fun i _ =>
        LS.InRound.boolPos (k := .lsPlus) (Γ := Γ) rfl (i, j)).smul hm2).lift
    have hid :=
      SOS.Psatz.sum_hole_identity (fun i : Fin m => (X (i, j) : MvPolynomial (Fin m × Fin n) R))
    have hC : C ((m : R) - 2) = ((m : MvPolynomial (Fin m × Fin n) R) - 2) := by
      simp only [map_sub, map_natCast, map_ofNat]
    rw [← hC] at hid
    exact hid ▸ (hpair.add hsq).add hbool
  have hc : LS.InRound .lsPlus Γ 1 (C ((m - n - 1 : ℕ) : R)) :=
    (LS.InRound.const (Nat.cast_nonneg _)).lift
  have hall := ((LS.InRound.sum Finset.univ fun i _ => hpig i).add
    (LS.InRound.sum Finset.univ fun j _ => hhole j)).add hc
  rwa [php_combine_identity hnm] at hall

private theorem lsIsProof_add_list_len {k : LS.Variant} {V R : Type*} [CommRing R] [LinearOrder R]
    {Γ : Set (MvPolynomial V R)} {B : ℕ} (xs : List (MvPolynomial V R))
    (hxs : ∀ p ∈ xs, ∃ ls, LS.IsProof k Γ ls ∧ p ∈ ls ∧ ls.length ≤ B) :
    ∃ ls, LS.IsProof k Γ ls ∧ xs.sum ∈ ls ∧ ls.length ≤ (B + 1) * xs.length + 1 := by
  induction xs with
  | nil =>
    exact ⟨[0], by simpa using (LS.IsProof.nil (k := k) (Γ := Γ)).const (R := R) le_rfl,
      List.mem_cons_self, by simp⟩
  | cons p xs ih =>
    obtain ⟨ls₁, h₁, hm₁, hlen₁⟩ := hxs p List.mem_cons_self
    obtain ⟨ls₂, h₂, hm₂, hlen₂⟩ := ih fun q hq => hxs q (List.mem_cons_of_mem _ hq)
    refine ⟨(p + xs.sum) :: (ls₁ ++ ls₂),
      (h₁.append h₂).add (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂),
      List.mem_cons_self, ?_⟩
    simp only [List.length_cons, List.length_append]
    nlinarith

private theorem lsIsProof_php_pigeons {R : Type*} [CommRing R] [LinearOrder R] (m n : ℕ) :
    ∃ ls₁, LS.IsProof .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n) :
        Set (MvPolynomial (Fin m × Fin n) R)) ls₁ ∧
      (∑ i : Fin m, (∑ j : Fin n, (X (i, j) : MvPolynomial (Fin m × Fin n) R) - 1)) ∈ ls₁ ∧
      ls₁.length ≤ 2 * m + 1 := by
  let xs : List (MvPolynomial (Fin m × Fin n) R) :=
    (Finset.univ : Finset (Fin m)).toList.map fun i => ∑ j : Fin n, X (i, j) - 1
  obtain ⟨ls₁, h₁, hm₁, hlen₁⟩ := lsIsProof_add_list_len (k := .lsPlus) (B := 1) xs fun p hp => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
    exact ⟨[∑ j : Fin n, X (i, j) - 1],
      LS.IsProof.nil.hyp (SOS.Psatz.pigeonPoly_mem_cnfIneqs i), List.mem_cons_self, le_rfl⟩
  refine ⟨ls₁, h₁, by simpa [xs] using hm₁, by simpa [xs] using hlen₁⟩

private theorem lsIsProof_php_hole_pairs {R : Type*} [CommRing R] [LinearOrder R]
    {m n : ℕ} (j : Fin n) :
    ∃ lsA, LS.IsProof .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n) :
        Set (MvPolynomial (Fin m × Fin n) R)) lsA ∧
      (∑ i : Fin m, ∑ i' : Fin m, (if i = i' then 0 else
        (X (i, j) : MvPolynomial (Fin m × Fin n) R) * (1 - X (i, j) - X (i', j)))) ∈ lsA ∧
      lsA.length ≤ 3 * (m * m) + 1 := by
  let Γ : Set (MvPolynomial (Fin m × Fin n) R) := SOS.Psatz.cnfIneqs (CNF.pigeonhole m n)
  let pairs : List (MvPolynomial (Fin m × Fin n) R) :=
    (Finset.univ : Finset (Fin m × Fin m)).toList.map fun p =>
      if p.1 = p.2 then 0 else X (p.1, j) * (1 - X (p.1, j) - X (p.2, j))
  obtain ⟨lsA, hA, hmA, hlenA⟩ := lsIsProof_add_list_len (k := .lsPlus) (Γ := Γ) (B := 2)
    pairs fun q hq => by
      obtain ⟨⟨i, i'⟩, _, rfl⟩ := List.mem_map.1 hq
      by_cases hii' : i = i'
      · simp only [hii', ↓reduceIte]
        exact ⟨[0], by simpa using (LS.IsProof.nil (k := .lsPlus) (Γ := Γ)).const (R := R) le_rfl,
          List.mem_cons_self, by simp⟩
      · simp only [hii', ↓reduceIte]
        exact ⟨[X (i, j) * (1 - X (i, j) - X (i', j)), 1 - X (i, j) - X (i', j)],
          (LS.IsProof.nil.hyp (SOS.Psatz.holePoly_mem_cnfIneqs hii' j)).mulX (i, j)
            (by total_degree) List.mem_cons_self,
          List.mem_cons_self, le_rfl⟩
  have hsum : pairs.sum = ∑ i : Fin m, ∑ i' : Fin m,
      (if i = i' then 0 else X (i, j) * (1 - X (i, j) - X (i', j))) := by
    rw [show pairs.sum = ∑ p : Fin m × Fin m,
      (if p.1 = p.2 then 0 else X (p.1, j) * (1 - X (p.1, j) - X (p.2, j))) by simp [pairs],
      Fintype.sum_prod_type]
  exact ⟨lsA, hA, hsum ▸ hmA, by simpa [pairs] using hlenA⟩

private theorem lsIsProof_php_hole_single {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m n : ℕ} (hnm : n < m) (j : Fin n) :
    ∃ ls, LS.IsProof .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n) :
        Set (MvPolynomial (Fin m × Fin n) R)) ls ∧
      (1 - ∑ i : Fin m, (X (i, j) : MvPolynomial (Fin m × Fin n) R)) ∈ ls ∧
      ls.length ≤ 3 * m ^ 2 + 3 * m + 5 := by
  let Γ : Set (MvPolynomial (Fin m × Fin n) R) := SOS.Psatz.cnfIneqs (CNF.pigeonhole m n)
  have hm2 : (0 : R) ≤ (m : R) - 2 :=
    sub_nonneg.2 (by exact_mod_cast (by have := j.pos; omega : 2 ≤ m))
  obtain ⟨lsA, hA, hmA, hlenA⟩ := lsIsProof_php_hole_pairs (R := R) j
  let sqp : MvPolynomial (Fin m × Fin n) R := (1 - ∑ i : Fin m, X (i, j)) ^ 2
  have hsq : LS.IsProof .lsPlus Γ [sqp] := by
    simpa [sqp] using LS.IsProof.nil.sq (k := .lsPlus) (Γ := Γ) rfl
      (1 - ∑ i : Fin m, (X (i, j) : MvPolynomial (Fin m × Fin n) R)) zero_le_one
      (by total_degree)
  let bterms : List (MvPolynomial (Fin m × Fin n) R) :=
    (Finset.univ : Finset (Fin m)).toList.map fun i => C ((m : R) - 2) * (X (i, j) ^ 2 - X (i, j))
  obtain ⟨lsB, hB, hmB, hlenB⟩ := lsIsProof_add_list_len (k := .lsPlus) (Γ := Γ) (B := 2)
    bterms fun q hq => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hq
      exact ⟨[C ((m : R) - 2) * (X (i, j) ^ 2 - X (i, j)), X (i, j) ^ 2 - X (i, j)],
        (LS.IsProof.nil.boolPos (k := .lsPlus) (Γ := Γ) rfl (i, j)).smul hm2 List.mem_cons_self,
        List.mem_cons_self, le_rfl⟩
  have hb_eq : bterms.sum = ((m : MvPolynomial (Fin m × Fin n) R) - 2) *
      ∑ i : Fin m, (X (i, j) ^ 2 - X (i, j)) := by
    have hs : bterms.sum = ∑ i : Fin m, C ((m : R) - 2) * (X (i, j) ^ 2 - X (i, j)) := by
      simp [bterms]
    rw [hs, ← Finset.mul_sum, map_sub, map_natCast, map_ofNat]
  have hid :=
    SOS.Psatz.sum_hole_identity (fun i : Fin m => (X (i, j) : MvPolynomial (Fin m × Fin n) R))
  let comb := ((hA.append hsq).append hB).add
    (List.mem_append_left _ (List.mem_append_left _ hmA))
    (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  refine ⟨_, comb.add List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_append_right _ hmB)),
    ?_, ?_⟩
  · rw [← hid, ← hb_eq]
    exact List.mem_cons_self
  · have hb_len : bterms.length = m := by simp [bterms]
    rw [hb_len] at hlenB
    simp only [List.length_cons, List.length_append, List.length_nil]
    nlinarith

/-- **Polynomial-size `LS_+` refutation of `PHP^m_n` (`m > n`):** `LS_+` refutes `PHP^m_n` in at
most `6 * (n + 1) * (m + 1) ^ 2` lines. -/
theorem pigeonhole_lsPlus_refutableInSize {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m n : ℕ} (hnm : n < m) :
    LS.RefutableInSize .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n) :
      Set (MvPolynomial (Fin m × Fin n) R)) (6 * (n + 1) * (m + 1) ^ 2) := by
  let Γ : Set (MvPolynomial (Fin m × Fin n) R) := SOS.Psatz.cnfIneqs (CNF.pigeonhole m n)
  obtain ⟨ls₁, h₁, hm₁, hlen₁⟩ := lsIsProof_php_pigeons (R := R) m n
  let holes : List (MvPolynomial (Fin m × Fin n) R) :=
    (Finset.univ : Finset (Fin n)).toList.map fun j => 1 - ∑ i : Fin m, X (i, j)
  obtain ⟨ls₂, h₂, hm₂, hlen₂⟩ := lsIsProof_add_list_len (k := .lsPlus) (Γ := Γ)
    (B := 3 * m ^ 2 + 3 * m + 5) holes fun q hq => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hq
      exact lsIsProof_php_hole_single hnm j
  have hsum₂ : holes.sum = ∑ j : Fin n,
      (1 - ∑ i : Fin m, (X (i, j) : MvPolynomial (Fin m × Fin n) R)) := by simp [holes]
  have hlen_holes : holes.length = n := by simp [holes]
  rw [hsum₂] at hm₂
  rw [hlen_holes] at hlen₂
  have h12 := (h₁.append h₂).const (Nat.cast_nonneg (m - n - 1))
  have hadd1 := h12.add (List.mem_cons_of_mem _ (List.mem_append_left _ hm₁))
    (List.mem_cons_of_mem _ (List.mem_append_right _ hm₂))
  have hadd2 := hadd1.add List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨_, hadd2, ?_, ?_⟩
  · rw [← php_combine_identity (R := R) hnm]
    exact List.mem_cons_self
  · simp only [List.length_cons, List.length_append]
    nlinarith

private structure PartialMatching (n : ℕ) where
  hole : Fin (n + 1) → Option (Fin n)
  inj : ∀ {i₁ i₂ : Fin (n + 1)} {j : Fin n}, hole i₁ = some j → hole i₂ = some j → i₁ = i₂

namespace PartialMatching

private def matchedPigeons {n : ℕ} (M : PartialMatching n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => (M.hole i).isSome

private def matchedHoles {n : ℕ} (M : PartialMatching n) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∃ i, M.hole i = some j

private def freeHoles {n : ℕ} (M : PartialMatching n) : Finset (Fin n) :=
  Finset.univ \ M.matchedHoles

private def size {n : ℕ} (M : PartialMatching n) : ℕ := #M.matchedPigeons

private theorem card_matchedHoles_eq_size {n : ℕ} (M : PartialMatching n) :
    #M.matchedHoles = M.size := by
  classical
  symm
  refine Finset.card_bij (fun i hi => Option.get _ (Finset.mem_filter.1 hi).2) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i, (Option.some_get _).symm⟩⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (Option.some_get (Finset.mem_filter.1 hi₁).2).symm
    have h2 := (Option.some_get (Finset.mem_filter.1 hi₂).2).symm
    rw [heq] at h1
    exact M.inj h1 h2
  · intro j hj
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hj).2
    have hsome : (M.hole i).isSome := by simp [hi]
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hsome⟩, ?_⟩
    exact Option.some.inj (by simpa [Option.some_get] using hi)

private theorem card_freeHoles {n : ℕ} (M : PartialMatching n) :
    #M.freeHoles = n - M.size := by
  rw [freeHoles, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, M.card_matchedHoles_eq_size]

private theorem mem_freeHoles_iff {n : ℕ} (M : PartialMatching n) (j : Fin n) :
    j ∈ M.freeHoles ↔ j ∉ M.matchedHoles := by
  simp [freeHoles]

private def extend {n : ℕ} (M : PartialMatching n) (i : Fin (n + 1)) (j : Fin n)
    (_hi : M.hole i = none) (hj : j ∉ M.matchedHoles) : PartialMatching n where
  hole i' := if i' = i then some j else M.hole i'
  inj := by
    intro i₁ i₂ j₀ h1 h2
    by_cases hi1 : i₁ = i <;> by_cases hi2 : i₂ = i
    · exact hi1.trans hi2.symm
    · simp only [hi1, ↓reduceIte] at h1
      simp only [hi2, ↓reduceIte] at h2
      have : j = j₀ := Option.some.inj h1
      subst this
      exact False.elim (hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i₂, h2⟩⟩))
    · simp only [hi1, ↓reduceIte] at h1
      simp only [hi2, ↓reduceIte] at h2
      have : j = j₀ := Option.some.inj h2
      subst this
      exact False.elim (hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i₁, h1⟩⟩))
    · simp only [hi1, ↓reduceIte] at h1
      simp only [hi2, ↓reduceIte] at h2
      exact M.inj h1 h2

private theorem size_extend {n : ℕ} (M : PartialMatching n) (i : Fin (n + 1)) (j : Fin n)
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) :
    (M.extend i j hi hj).size = M.size + 1 := by
  have hpi : (M.extend i j hi hj).matchedPigeons = insert i M.matchedPigeons := by
    ext i'
    simp only [matchedPigeons, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hii : i' = i <;> simp [extend, hii, hi]
  have hnot : i ∉ M.matchedPigeons := by
    simp [matchedPigeons, hi]
  rw [size, hpi, Finset.card_insert_of_notMem hnot, size]

private theorem matchedHoles_extend {n : ℕ} (M : PartialMatching n) (i : Fin (n + 1)) (j : Fin n)
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) :
    (M.extend i j hi hj).matchedHoles = insert j M.matchedHoles := by
  ext j₀
  simp only [matchedHoles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  simp only [extend]
  constructor
  · rintro ⟨i', hi'⟩
    split_ifs at hi' with hii
    · exact Or.inl (Option.some.inj hi'.symm)
    · exact Or.inr ⟨i', hi'⟩
  · rintro (rfl | ⟨i', hi'⟩)
    · exact ⟨i, by simp⟩
    · have hne : i' ≠ i := fun h => by subst h; simp [hi] at hi'
      exact ⟨i', by simp [hne, hi']⟩

open scoped Classical in
private noncomputable def matchVal {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) (u : Fin (n + 1) × Fin n) : R :=
  if M.hole u.1 = some u.2 then 1
  else if M.hole u.1 ≠ none ∨ u.2 ∈ M.matchedHoles then 0
  else 1 / ((n - M.size : ℕ) : R)

open scoped Classical in
private noncomputable def matchPairVal {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) (u v : Fin (n + 1) × Fin n) : R :=
  if u = v then matchVal M u
  else if M.hole u.1 = some u.2 then matchVal M v
  else if M.hole v.1 = some v.2 then matchVal M u
  else if M.hole u.1 = none ∧ u.2 ∉ M.matchedHoles ∧
      M.hole v.1 = none ∧ v.2 ∉ M.matchedHoles ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 then
    1 / (((n - M.size : ℕ) : R) * ((n - M.size - 1 : ℕ) : R))
  else 0

private theorem matchPairVal_symm {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) (u v : Fin (n + 1) × Fin n) :
    matchPairVal (R := R) M u v = matchPairVal (R := R) M v u := by
  classical
  by_cases huv : u = v
  · subst huv; rfl
  · simp only [matchPairVal, huv, Ne.symm huv, ↓reduceIte]
    by_cases hu : M.hole u.1 = some u.2 <;> by_cases hv : M.hole v.1 = some v.2
    · simp only [hu, hv, ↓reduceIte, matchVal]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp only [hu, hv, ↓reduceIte]
      have hiff : (M.hole u.1 = none ∧ u.2 ∉ M.matchedHoles ∧
          M.hole v.1 = none ∧ v.2 ∉ M.matchedHoles ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2) ↔
          (M.hole v.1 = none ∧ v.2 ∉ M.matchedHoles ∧
          M.hole u.1 = none ∧ u.2 ∉ M.matchedHoles ∧ v.1 ≠ u.1 ∧ v.2 ≠ u.2) := by
        tauto
      by_cases h1 : M.hole u.1 = none ∧ u.2 ∉ M.matchedHoles ∧
          M.hole v.1 = none ∧ v.2 ∉ M.matchedHoles ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2
      · simp [h1, hiff.1 h1]
      · have h2 : ¬ (M.hole v.1 = none ∧ v.2 ∉ M.matchedHoles ∧
            M.hole u.1 = none ∧ u.2 ∉ M.matchedHoles ∧ v.1 ≠ u.1 ∧ v.2 ≠ u.2) :=
          fun h => h1 (hiff.2 h)
        simp [h1, h2]

private theorem matchPairVal_diag {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) (u : Fin (n + 1) × Fin n) :
    matchPairVal (R := R) M u u = matchVal (R := R) M u := by
  simp [matchPairVal]

private theorem matchVal_nonneg {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (u : Fin (n + 1) × Fin n) :
    0 ≤ matchVal (R := R) M u := by
  classical
  simp only [matchVal]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact one_div_nonneg.2 (Nat.cast_nonneg _)

private theorem matchVal_le_one {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hn : 2 ≤ n) (hM : M.size ≤ n - 2)
    (u : Fin (n + 1) × Fin n) : matchVal (R := R) M u ≤ 1 := by
  classical
  simp only [matchVal]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · have hge : (1 : R) ≤ ((n - M.size : ℕ) : R) := by
      exact_mod_cast (by omega : 1 ≤ n - M.size)
    exact div_le_one_of_le₀ hge (Nat.cast_nonneg _)

private theorem matchVal_pigeon_sum {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hn : 2 ≤ n) (hM : M.size ≤ n - 2)
    (i : Fin (n + 1)) :
    ∑ j : Fin n, matchVal (R := R) M (i, j) = 1 := by
  classical
  cases hhi : M.hole i with
  | some j₀ =>
    rw [Finset.sum_eq_single j₀]
    · simp [matchVal, hhi]
    · intro j _ hj; simp [matchVal, hhi, hj.symm]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  | none =>
    have hfree : ∀ j : Fin n, matchVal (R := R) M (i, j) =
        if j ∈ M.freeHoles then 1 / ((n - M.size : ℕ) : R) else 0 := fun j => by
      by_cases hj : j ∈ M.matchedHoles <;> simp [matchVal, hhi, mem_freeHoles_iff, hj]
    simp_rw [hfree]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter, M.card_freeHoles, nsmul_eq_mul,
      mul_one_div, div_self]
    have hpos : (0 : R) < ((n - M.size : ℕ) : R) := by exact_mod_cast (by omega : 0 < n - M.size)
    exact hpos.ne'

private theorem matchVal_hole_pair_le_one {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hn : 2 ≤ n) (hM : M.size ≤ n - 2)
    {i i' : Fin (n + 1)} (hii' : i ≠ i') (j : Fin n) :
    matchVal (R := R) M (i, j) + matchVal M (i', j) ≤ 1 := by
  classical
  by_cases hj : j ∈ M.matchedHoles
  · obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.1 hj).2
    by_cases hi : i = i₀
    · subst hi
      have hi'0 : matchVal (R := R) M (i', j) = 0 := by
        simp [matchVal, show M.hole i' ≠ some j from fun h => hii' (M.inj hi₀ h), hj]
      rw [hi'0, add_zero]
      exact matchVal_le_one M hn hM (i, j)
    · have hi0 : matchVal (R := R) M (i, j) = 0 := by
        simp [matchVal, show M.hole i ≠ some j from fun h => hi (M.inj h hi₀), hj]
      rw [hi0, zero_add]
      exact matchVal_le_one M hn hM (i', j)
  · have hbound (x : Fin (n + 1)) : matchVal (R := R) M (x, j) ≤ 1 / 2 := by
      simp only [matchVal]
      split_ifs with h1 h2
      · exact False.elim (hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, h1⟩⟩))
      · norm_num
      · have h2le : (2 : R) ≤ ((n - M.size : ℕ) : R) := by
          exact_mod_cast (by omega : 2 ≤ n - M.size)
        exact one_div_le_one_div_of_le (by norm_num) h2le
    linarith [hbound i, hbound i']

private theorem matchPairVal_eq_mul_extend {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) {i : Fin (n + 1)} {j : Fin n}
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) (v : Fin (n + 1) × Fin n) :
    matchPairVal (R := R) M (i, j) v =
      matchVal M (i, j) * matchVal (M.extend i j hi hj) v := by
  classical
  rw [show matchVal (R := R) M (i, j) = 1 / ((n - M.size : ℕ) : R) by simp [matchVal, hi, hj]]
  by_cases hv : v = (i, j)
  · subst hv; simp [matchPairVal, matchVal, hi, hj, extend]
  · simp only [matchPairVal, Ne.symm hv, ↓reduceIte, show ¬ (M.hole i = some j) by simp [hi]]
    by_cases hv_matched : M.hole v.1 = some v.2
    · have hne : v.1 ≠ i := fun h => by rw [h, hi] at hv_matched; cases hv_matched
      simp [hv_matched, matchVal, extend, hne, hi, hj]
    · simp only [hv_matched, ↓reduceIte]
      have hfree_cond : (M.hole i = none ∧ j ∉ M.matchedHoles ∧
          M.hole v.1 = none ∧ v.2 ∉ M.matchedHoles ∧ i ≠ v.1 ∧ j ≠ v.2) ↔
          (M.hole v.1 = none ∧ v.2 ∉ M.matchedHoles ∧ v.1 ≠ i ∧ v.2 ≠ j) :=
        ⟨fun ⟨_, _, h1, h2, h3, h4⟩ => ⟨h1, h2, h3.symm, h4.symm⟩,
          fun ⟨h1, h2, h3, h4⟩ => ⟨hi, hj, h1, h2, h3.symm, h4.symm⟩⟩
      by_cases hcond : M.hole v.1 = none ∧ v.2 ∉ M.matchedHoles ∧ v.1 ≠ i ∧ v.2 ≠ j
      · rcases hcond with ⟨hvn, hvm, hvi, hvj⟩
        rw [ite_eq_left (hfree_cond.2 ⟨hvn, hvm, hvi, hvj⟩)]
        have hv_ext : matchVal (R := R) (M.extend i j hi hj) v =
            1 / ((n - (M.size + 1) : ℕ) : R) := by
          rw [matchVal, M.matchedHoles_extend i j hi hj, M.size_extend]
          simp [hvi, hvn, hvm, hvj, extend]
        rw [hv_ext, show n - (M.size + 1) = n - M.size - 1 by omega, div_mul_div_comm, one_mul,
          mul_comm ((n - M.size : ℕ) : R)]
      · rw [ite_eq_right (by rwa [hfree_cond])]
        have hv0 : matchVal (R := R) (M.extend i j hi hj) v = 0 := by
          rcases eq_or_ne v.1 i with hvi | hvi
          · simp [matchVal, extend, hvi, Ne.symm (fun h => hv (Prod.ext hvi h))]
          · by_cases hnone : M.hole v.1 = none
            · rw [matchVal, M.matchedHoles_extend i j hi hj]
              by_cases hj2 : v.2 = j
              · simp [hvi, hnone, hj2, extend]
              · have hm_in : v.2 ∈ M.matchedHoles := by tauto
                simp [hvi, hnone, hm_in, extend]
            · simp [matchVal, extend, hvi, hv_matched, hnone]
        rw [hv0, mul_zero]

private theorem sum_extend_matchVal_eq {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hM : M.size + 1 ≤ n - 2)
    {i : Fin (n + 1)} (hi : M.hole i = none) {v : Fin (n + 1) × Fin n} (hvi : v.1 = i) :
    ∑ j' ∈ M.freeHoles.attach,
        matchVal (R := R) (M.extend i j'.val hi ((M.mem_freeHoles_iff j'.val).1 j'.property)) v =
      ((n - M.size : ℕ) : R) * matchVal M v := by
  classical
  have hpos1 : (0 : R) < ((n - M.size : ℕ) : R) := by exact_mod_cast (by omega : 0 < n - M.size)
  by_cases hv2 : v.2 ∈ M.matchedHoles
  · rw [show matchVal (R := R) M v = 0 by simp [matchVal, hvi, hi, hv2], mul_zero]
    refine Finset.sum_eq_zero fun j' _ => ?_
    have hj'ne : j'.val ≠ v.2 := fun h => (M.mem_freeHoles_iff j'.val).1 j'.property (h ▸ hv2)
    simp [matchVal, extend, hvi, hj'ne]
  · have hv2_free : v.2 ∈ M.freeHoles := (M.mem_freeHoles_iff v.2).2 hv2
    rw [show matchVal (R := R) M v = 1 / ((n - M.size : ℕ) : R) by simp [matchVal, hvi, hi, hv2],
      mul_one_div, div_self hpos1.ne', Finset.sum_eq_single ⟨v.2, hv2_free⟩]
    · simp [matchVal, extend, hvi]
    · intro j' _ hj'
      simp [matchVal, extend, hvi, show j'.val ≠ v.2 from fun h => hj' (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_attach _ ⟨v.2, hv2_free⟩) h

private theorem sum_extend_matchVal_ne_free {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hM : M.size + 1 ≤ n - 2)
    {i : Fin (n + 1)} (hi : M.hole i = none) {v : Fin (n + 1) × Fin n} (hvi : v.1 ≠ i)
    (hvn : M.hole v.1 = none) (hvm : v.2 ∉ M.matchedHoles) :
    ∑ j' ∈ M.freeHoles.attach,
        matchVal (R := R) (M.extend i j'.val hi ((M.mem_freeHoles_iff j'.val).1 j'.property)) v =
      ((n - M.size : ℕ) : R) * matchVal M v := by
  classical
  have hpos1 : (0 : R) < ((n - M.size : ℕ) : R) := by exact_mod_cast (by omega : 0 < n - M.size)
  have hpos2 : (0 : R) < ((n - M.size - 1 : ℕ) : R) := by
    exact_mod_cast (by omega : 0 < n - M.size - 1)
  rw [show matchVal (R := R) M v = 1 / ((n - M.size : ℕ) : R) by simp [matchVal, hvn, hvm],
    mul_one_div, div_self hpos1.ne']
  have hv2_free : v.2 ∈ M.freeHoles := (M.mem_freeHoles_iff v.2).2 hvm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨v.2, hv2_free⟩)]
  have h0 : matchVal (R := R) (M.extend i v.2 hi ((M.mem_freeHoles_iff v.2).1 hv2_free)) v = 0 := by
    rw [matchVal, M.matchedHoles_extend i v.2 hi ((M.mem_freeHoles_iff v.2).1 hv2_free)]
    simp [hvi, hvn, extend]
  have hcongr : ∑ j' ∈ M.freeHoles.attach.erase ⟨v.2, hv2_free⟩,
      matchVal (R := R) (M.extend i j'.val hi ((M.mem_freeHoles_iff j'.val).1 j'.property)) v =
      ∑ _j' ∈ M.freeHoles.attach.erase ⟨v.2, hv2_free⟩, 1 / ((n - M.size - 1 : ℕ) : R) := by
    refine Finset.sum_congr rfl fun j' hj' => ?_
    have hj'ne : v.2 ≠ j'.val := fun h => (Finset.ne_of_mem_erase hj') (Subtype.ext h.symm)
    have hsize : n - (M.extend i j'.val hi ((M.mem_freeHoles_iff j'.val).1 j'.property)).size =
        n - M.size - 1 := by rw [M.size_extend]; omega
    rw [matchVal, M.matchedHoles_extend i j'.val hi ((M.mem_freeHoles_iff j'.val).1 j'.property),
      hsize]
    simp [hvi, hvn, hvm, hj'ne, extend]
  rw [h0, zero_add, hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_attach _ _),
    Finset.card_attach, M.card_freeHoles, nsmul_eq_mul, mul_one_div, div_self hpos2.ne']

private theorem sum_extend_matchVal {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hM : M.size + 1 ≤ n - 2)
    {i : Fin (n + 1)} (hi : M.hole i = none) (v : Fin (n + 1) × Fin n) :
    ∑ j' ∈ M.freeHoles.attach,
        matchVal (R := R) (M.extend i j'.val hi ((M.mem_freeHoles_iff j'.val).1 j'.property)) v =
      ((n - M.size : ℕ) : R) * matchVal M v := by
  classical
  rcases eq_or_ne v.1 i with hvi | hvi
  · exact sum_extend_matchVal_eq M hM hi hvi
  · by_cases hv_matched : M.hole v.1 = some v.2
    · rw [show matchVal (R := R) M v = 1 by simp [matchVal, hv_matched], mul_one]
      have hterm (j' : M.freeHoles) : matchVal (R := R)
          (M.extend i j'.val hi ((M.mem_freeHoles_iff j'.val).1 j'.property)) v = 1 := by
        simp [matchVal, extend, hvi, hv_matched]
      simp only [hterm, Finset.sum_const, Finset.card_attach, M.card_freeHoles, nsmul_eq_mul,
        mul_one]
    · by_cases hv_free : M.hole v.1 = none ∧ v.2 ∉ M.matchedHoles
      · exact sum_extend_matchVal_ne_free M hM hi hvi hv_free.1 hv_free.2
      · have hvM : matchVal (R := R) M v = 0 := by
          rcases eq_or_ne (M.hole v.1) none with hnone | hne
          · have hv2 : v.2 ∈ M.matchedHoles := by tauto
            simp [matchVal, hnone, hv2]
          · simp [matchVal, hv_matched, hne]
        rw [hvM, mul_zero]
        refine Finset.sum_eq_zero fun j' _ => ?_
        rcases eq_or_ne (M.hole v.1) none with hnone | hne
        · have hv2 : v.2 ∈ M.matchedHoles := by tauto
          have hme := M.matchedHoles_extend i j'.val hi ((M.mem_freeHoles_iff j'.val).1 j'.property)
          rw [matchVal, hme]
          simp [hvi, hnone, hv2, extend]
        · simp [matchVal, extend, hvi, hv_matched, hne]

private theorem matchVal_pair_eq_zero_of_blocked {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) {i : Fin (n + 1)} {j : Fin n}
    (hmatched : M.hole i ≠ some j) (hfree : ¬ (M.hole i = none ∧ j ∉ M.matchedHoles)) :
    matchVal (R := R) M (i, j) = 0 ∧ ∀ v, matchPairVal (R := R) M (i, j) v = 0 := by
  classical
  have hm0 : matchVal (R := R) M (i, j) = 0 := by
    rcases eq_or_ne (M.hole i) none with hnone | hne
    · have hj : j ∈ M.matchedHoles := by tauto
      simp [matchVal, hnone, hj]
    · simp [matchVal, hmatched, hne]
  refine ⟨hm0, fun v => ?_⟩
  by_cases hv : v = (i, j)
  · subst hv; rw [matchPairVal_diag, hm0]
  · simp only [matchPairVal, Ne.symm hv, ↓reduceIte, hmatched]
    by_cases hvm : M.hole v.1 = some v.2
    · simp [hvm, hm0]
    · simp only [hvm, ↓reduceIte]
      split_ifs with hc
      · exact absurd ⟨hc.1, hc.2.1⟩ hfree
      · rfl

private theorem evalDegTwo_match_mulX_of_matched {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) {i : Fin (n + 1)} {j : Fin n} (hmatched : M.hole i = some j)
    {q : MvPolynomial (Fin (n + 1) × Fin n) R} (hq : q.totalDegree ≤ 1) :
    evalDegTwo (matchVal (R := R) M) (matchPairVal M) (X (i, j) * q) = eval (matchVal M) q := by
  classical
  rw [evalDegTwo_X_mul_of_totalDegree_le_one (matchVal M) (matchPairVal_symm M) (i, j) hq,
    eval_eq_coeff_zero_add_sum _ hq]
  have hm1 : matchVal (R := R) M (i, j) = 1 := by simp [matchVal, hmatched]
  rw [hm1, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v = (i, j)
  · subst hv; rw [matchPairVal_diag, hm1]
  · simp [matchPairVal, Ne.symm hv, hmatched]

private theorem evalDegTwo_match_mulX_of_free {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) {i : Fin (n + 1)} {j : Fin n}
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles)
    {q : MvPolynomial (Fin (n + 1) × Fin n) R} (hq : q.totalDegree ≤ 1) :
    evalDegTwo (matchVal (R := R) M) (matchPairVal M) (X (i, j) * q) =
      matchVal M (i, j) * eval (matchVal (M.extend i j hi hj)) q := by
  sum_ring [evalDegTwo_X_mul_of_totalDegree_le_one (matchVal M) (matchPairVal_symm M) (i, j) hq,
    eval_eq_coeff_zero_add_sum _ hq, matchPairVal_eq_mul_extend M hi hj]

private theorem evalDegTwo_match_mulOneSubX_of_free {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hM : M.size + 1 ≤ n - 2)
    {i : Fin (n + 1)} {j : Fin n} (hi : M.hole i = none) (hj : j ∉ M.matchedHoles)
    {q : MvPolynomial (Fin (n + 1) × Fin n) R} (hq : q.totalDegree ≤ 1) :
    ((n - M.size : ℕ) : R) *
        evalDegTwo (matchVal (R := R) M) (matchPairVal M) ((1 - X (i, j)) * q) =
      ∑ j' ∈ M.freeHoles.attach.erase ⟨j, (M.mem_freeHoles_iff j).2 hj⟩,
        eval (matchVal (R := R) (M.extend i j'.val hi
          ((M.mem_freeHoles_iff j'.val).1 j'.property))) q := by
  classical
  let H : R := ((n - M.size : ℕ) : R)
  have hH_pos : (0 : R) < H := by
    dsimp only [H]
    exact_mod_cast (by omega : 0 < n - M.size)
  have hmij : H * matchVal (R := R) M (i, j) = 1 := by simp [H, matchVal, hi, hj, hH_pos.ne']
  have heval_sum : H * eval (matchVal (R := R) M) q =
      ∑ j' ∈ M.freeHoles.attach, eval (matchVal (R := R) (M.extend i j'.val hi
        ((M.mem_freeHoles_iff j'.val).1 j'.property))) q := by
    simp_rw [eval_eq_coeff_zero_add_sum _ hq]
    rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach,
      M.card_freeHoles, nsmul_eq_mul, Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, mul_left_comm, sum_extend_matchVal M hM hi v]
  rw [evalDegTwo_one_sub_X_mul_of_totalDegree_le_one _ _ _ hq,
    evalDegTwo_match_mulX_of_free M hi hj hq, mul_sub, ← mul_assoc, hmij, one_mul, heval_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨j, (M.mem_freeHoles_iff j).2 hj⟩),
    add_comm, add_sub_cancel_right]

private theorem pigeonhole_ls_invariant_hyp {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (hn : 2 ≤ n) (M : PartialMatching n) (hM : M.size ≤ n - 2)
    {p : MvPolynomial (Fin (n + 1) × Fin n) R}
    (hp : p ∈ (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
      Set (MvPolynomial (Fin (n + 1) × Fin n) R))) :
    0 ≤ evalDegTwo (matchVal (R := R) M) (matchPairVal M) p := by
  have hall_deg : ∀ q ∈ (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
      Set (MvPolynomial (Fin (n + 1) × Fin n) R)), q.totalDegree ≤ 1 := by
    rw [SOS.Psatz.forall_mem_cnfIneqs_iff]
    exact ⟨fun c _ => Ineq.totalDegree_toPoly_le c.toIneq, fun v => totalDegree_X_le v,
      fun v => totalDegree_one_sub_X_le v⟩
  rw [evalDegTwo_eq_eval_of_totalDegree_le_one _ _ (hall_deg _ hp)]
  have hall_eval : ∀ q ∈ (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
      Set (MvPolynomial (Fin (n + 1) × Fin n) R)), 0 ≤ eval (matchVal M) q := by
    rw [SOS.Psatz.forall_mem_cnfIneqs_iff]
    refine ⟨fun c hc => ?_, fun v => by simpa using matchVal_nonneg M v,
      fun v => by simpa [sub_nonneg] using matchVal_le_one M hn hM v⟩
    rw [CNF.mem_pigeonhole] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
    · rw [SOS.Psatz.toPoly_toIneq_pigeonClause]; simp [matchVal_pigeon_sum M hn hM i]
    · rw [SOS.Psatz.toPoly_toIneq_holeClause hii'.ne]
      simp only [map_sub, map_one, eval_X]
      linarith [matchVal_hole_pair_le_one (R := R) M hn hM hii'.ne j]
  exact hall_eval _ hp

private theorem pigeonhole_ls_invariant_mulX {n r : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {u : Fin (n + 1) × Fin n} {q : MvPolynomial (Fin (n + 1) × Fin n) R}
    (hqdeg : q.totalDegree ≤ 1)
    (ih : ∀ M : PartialMatching n, M.size + r ≤ n - 2 →
      0 ≤ evalDegTwo (matchVal (R := R) M) (matchPairVal M) q)
    {M : PartialMatching n} (hM : M.size + (r + 1) ≤ n - 2) :
    0 ≤ evalDegTwo (matchVal (R := R) M) (matchPairVal M) (X u * q) := by
  rcases u with ⟨i, j⟩
  by_cases hmatched : M.hole i = some j
  · rw [evalDegTwo_match_mulX_of_matched M hmatched hqdeg,
      ← evalDegTwo_eq_eval_of_totalDegree_le_one (matchVal M) (matchPairVal M) hqdeg]
    exact ih M (by omega)
  · by_cases hfree : M.hole i = none ∧ j ∉ M.matchedHoles
    · rw [evalDegTwo_match_mulX_of_free M hfree.1 hfree.2 hqdeg,
        ← evalDegTwo_eq_eval_of_totalDegree_le_one _ (matchPairVal _) hqdeg]
      exact mul_nonneg (matchVal_nonneg M (i, j))
        (ih (M.extend i j hfree.1 hfree.2) (by rw [M.size_extend]; omega))
    · obtain ⟨hm0, hp0⟩ := matchVal_pair_eq_zero_of_blocked (R := R) M hmatched hfree
      rw [evalDegTwo_X_mul_of_totalDegree_le_one (matchVal M) (matchPairVal_symm M) (i, j) hqdeg]
      simp [hm0, hp0]

private theorem pigeonhole_ls_invariant_mulOneSubX {n r : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {u : Fin (n + 1) × Fin n} {q : MvPolynomial (Fin (n + 1) × Fin n) R}
    (hqdeg : q.totalDegree ≤ 1)
    (ih : ∀ M : PartialMatching n, M.size + r ≤ n - 2 →
      0 ≤ evalDegTwo (matchVal (R := R) M) (matchPairVal M) q)
    {M : PartialMatching n} (hM : M.size + (r + 1) ≤ n - 2) :
    0 ≤ evalDegTwo (matchVal (R := R) M) (matchPairVal M) ((1 - X u) * q) := by
  rcases u with ⟨i, j⟩
  by_cases hmatched : M.hole i = some j
  · rw [evalDegTwo_one_sub_X_mul_of_totalDegree_le_one _ _ _ hqdeg,
      evalDegTwo_match_mulX_of_matched M hmatched hqdeg, sub_self]
  · by_cases hfree : M.hole i = none ∧ j ∉ M.matchedHoles
    · have hH_pos : (0 : R) < ((n - M.size : ℕ) : R) := by
        exact_mod_cast (by omega : 0 < n - M.size)
      have hsum_nn : 0 ≤ ((n - M.size : ℕ) : R) *
          evalDegTwo (matchVal (R := R) M) (matchPairVal M) ((1 - X (i, j)) * q) := by
        rw [evalDegTwo_match_mulOneSubX_of_free M (by omega) hfree.1 hfree.2 hqdeg]
        refine Finset.sum_nonneg fun j' _ => ?_
        have hih := ih (M.extend i j'.val hfree.1 ((M.mem_freeHoles_iff j'.val).1 j'.property))
          (by rw [M.size_extend]; omega)
        rwa [evalDegTwo_eq_eval_of_totalDegree_le_one _ _ hqdeg] at hih
      exact nonneg_of_mul_nonneg_right hsum_nn hH_pos
    · obtain ⟨hm0, hp0⟩ := matchVal_pair_eq_zero_of_blocked (R := R) M hmatched hfree
      rw [evalDegTwo_one_sub_X_mul_of_totalDegree_le_one _ _ _ hqdeg,
        evalDegTwo_X_mul_of_totalDegree_le_one (matchVal M) (matchPairVal_symm M) (i, j) hqdeg]
      simp only [hm0, mul_zero, zero_add, hp0, Finset.sum_const_zero, sub_zero]
      rw [← evalDegTwo_eq_eval_of_totalDegree_le_one (matchVal M) (matchPairVal M) hqdeg]
      exact ih M (by omega)

private theorem pigeonhole_ls_invariant {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (hn : 2 ≤ n) :
    ∀ {r : ℕ} {p : MvPolynomial (Fin (n + 1) × Fin n) R},
      LS.InRound .ls (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
        Set (MvPolynomial (Fin (n + 1) × Fin n) R)) r p →
      ∀ M : PartialMatching n, M.size + r ≤ n - 2 →
        0 ≤ evalDegTwo (matchVal (R := R) M) (matchPairVal M) p := by
  intro r p h
  induction h with
  | hyp hp =>
    intro M hM
    exact pigeonhole_ls_invariant_hyp hn M (by omega) hp
  | nonneg v =>
    intro M _
    rw [evalDegTwo_X]
    exact matchVal_nonneg M v
  | leOne v =>
    intro M hM
    rw [map_sub, evalDegTwo_one, evalDegTwo_X, sub_nonneg]
    exact matchVal_le_one M hn (by omega) v
  | const hc =>
    intro _ _
    rw [evalDegTwo_C]
    exact hc
  | boolPos _ v =>
    intro M _
    rw [evalDegTwo_X_sq_sub_X (matchVal M) (matchPairVal_symm M) (matchPairVal_diag M)]
  | boolNeg _ v =>
    intro M _
    rw [show X v - X v ^ 2 = -(X v ^ 2 - X v : MvPolynomial (Fin (n + 1) × Fin n) R) by ring,
      map_neg, evalDegTwo_X_sq_sub_X (matchVal M) (matchPairVal_symm M) (matchPairVal_diag M),
      neg_zero]
  | sq hk _ _ _ => exact False.elim (by cases hk)
  | lift _ ih =>
    intro M hM
    exact ih M (by omega)
  | add _ _ ih1 ih2 =>
    intro M hM
    rw [map_add]
    exact add_nonneg (ih1 M hM) (ih2 M hM)
  | smul hc _ ih =>
    intro M hM
    rw [evalDegTwo_C_mul]
    exact mul_nonneg hc (ih M hM)
  | mulX _ hqdeg _ ih =>
    intro M hM
    exact pigeonhole_ls_invariant_mulX hqdeg ih hM
  | mulOneSubX _ hqdeg _ ih =>
    intro M hM
    exact pigeonhole_ls_invariant_mulOneSubX hqdeg ih hM

end PartialMatching

/-- **Lower bound (`LS` rank ≥ `n - 1` on `PHP^{n+1}_n`)** [GrigorievHirschPasechnik2002]: for
every `n ≥ 2` and every field `R` with a strict order (e.g. `ℝ`, `ℚ`), `LS` requires rank at least
`n - 1` to refute `PHP^{n+1}_n`, even though `LS_+` refutes it in round `1`
(`pigeonhole_inRound_lsPlus_one`). -/
theorem pigeonhole_ls_rank_ge {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {r : ℕ} (hr : r < n - 1) :
    ¬ LS.InRound .ls (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
      Set (MvPolynomial (Fin (n + 1) × Fin n) R)) r (-1) := by
  intro h
  let M₀ : PartialMatching n := ⟨fun _ => none, fun h => by cases h⟩
  have hM0 : M₀.size = 0 := by simp [PartialMatching.size, PartialMatching.matchedPigeons, M₀]
  have hinv := PartialMatching.pigeonhole_ls_invariant hn h M₀ (by rw [hM0]; omega)
  rw [map_neg, evalDegTwo_one] at hinv
  linarith [zero_lt_one (α := R)]

/-- **Superpolynomial separation (`Resolution ⊊ LS_+`):** no polynomially bounded function
translates `LS_+` refutations into resolution refutations on `PHP^{n+1}_n`, since `LS_+` refutes
`PHP^{n+1}_n` in size `≤ 6 (n + 1) (n + 2) ^ 2` (`pigeonhole_lsPlus_refutableInSize`), whereas every
resolution refutation requires size at least `2 ^ (n / 24)`
(`CNF.two_pow_le_of_refutableInSize_pigeonhole`). -/
theorem not_exists_polynomiallyBounded_resolution_of_lsPlus :
    ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧
      ∀ n s, LS.RefutableInSize .lsPlus
        (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
          Set (MvPolynomial (Fin (n + 1) × Fin n) ℝ)) s →
        (CNF.pigeonhole (n + 1) n).RefutableInSize (f s) := by
  rintro ⟨f, hf, hsim⟩
  let g : ℕ → ℕ := fun m => 6 * (24 * m + 1) * (24 * m + 2) ^ 2
  have hg : Cslib.PolynomiallyBounded g := by
    dsimp only [g]
    fun_prop
  have hfg : Cslib.PolynomiallyBounded (fun m => f (g m)) := hf.comp hg
  have hlt := hfg.eventually_lt_two_pow
  rw [Filter.eventually_atTop] at hlt
  obtain ⟨m, hm⟩ := hlt
  have hls : LS.RefutableInSize .lsPlus
      (SOS.Psatz.cnfIneqs (CNF.pigeonhole (24 * m + 1) (24 * m)) :
        Set (MvPolynomial (Fin (24 * m + 1) × Fin (24 * m)) ℝ)) (g m) := by
    simpa [g] using pigeonhole_lsPlus_refutableInSize (R := ℝ) (m := 24 * m + 1) (n := 24 * m)
      (by omega)
  have hres := hsim (24 * m) (g m) hls
  have hpow := CNF.two_pow_le_of_refutableInSize_pigeonhole hres
  rw [Nat.mul_div_cancel_left _ (by omega)] at hpow
  have := hm m le_rfl
  omega

end PigeonholeSeparation

end UnconditionalLowerBounds

end Cslib.Logic.PL
