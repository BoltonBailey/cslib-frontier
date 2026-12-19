/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Nonuniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.RealizePPT

/-!
# Two-Parameter Single-Server cPIR

A `SingleServerCPIRFamily` fixes the database shape `ι κ` as a function of the security parameter
`κ`. Single-server cPIR is often stated instead for one protocol that takes the security parameter
`κ` and an arbitrary database length `N` at run time, with correctness and communication bounds for
all `(κ, N)` and privacy across every polynomial size schedule `N(κ)`, tracked under #13761 and
motivated by [KushilevitzOstrovsky1997]. `SingleServerCPIRTwoParam` is that interface: `query`,
`answer` and `reconstruct` take both `κ` and `N`, over databases `Fin N → β`.
`SingleServerCPIRTwoParam.toFamily N` runs it on the size schedule `N`, so every family notion
applies to each schedule.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRTwoParam`: a single-server cPIR
  protocol taking the security parameter and the database length.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRTwoParam.ofFixed`: lift a
  database-length-indexed family of fixed-shape protocols to a two-parameter protocol.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRTwoParam.toFamily`: the family on a
  size schedule `N`.
* `SingleServerCPIRTwoParam.IsCorrect`, `SingleServerCPIRTwoParam.IsStatCorrect`,
  `SingleServerCPIRTwoParam.HasCommBound`: correctness and communication for every `(κ, N)`.
* `SingleServerCPIRTwoParam.IsCompPrivate`, `SingleServerCPIRTwoParam.IsChosenIndexPrivate`:
  uniform family privacy for every unary polynomial-time size schedule.
* `SingleServerCPIRTwoParam.IsNonuniformPrivate`: nonuniform family privacy for every polynomially
  bounded size schedule.
* `Cslib.Crypto.Protocols.PIR.Computational.ceilSqrt`: integer ceiling square root `⌈√N⌉`.
* `Cslib.Crypto.Protocols.PIR.Computational.padFlatToMatrixIdx`,
  `Cslib.Crypto.Protocols.PIR.Computational.padFlatToMatrixDb`: row-major embedding of an arbitrary
  flat index `Fin N` and database `Fin N → α` into a zero-padded `ceilSqrt N × ceilSqrt N` matrix.

## Main results

* `SingleServerCPIRTwoParam.run_eq`, `SingleServerCPIRTwoParam.serverQuery_toFamily`: unfolding
  equations for execution and induced server queries.
* `SingleServerCPIRTwoParam.isCorrect_ofFixed`, `SingleServerCPIRTwoParam.isStatCorrect_ofFixed`,
  `SingleServerCPIRTwoParam.hasCommBound_ofFixed`: lifting pointwise fixed-length guarantees.
* `SingleServerCPIRTwoParam.isCorrect_toFamily`, `SingleServerCPIRTwoParam.isStatCorrect_toFamily`,
  `SingleServerCPIRTwoParam.hasCommBound_toFamily`: correctness and communication bounds hold on
  every size schedule.
* `SingleServerCPIRTwoParam.IsChosenIndexPrivate.isCompPrivate`,
  `SingleServerCPIRTwoParam.IsNonuniformPrivate.isCompPrivate`: the family implications, across
  polynomial-time schedules.
* `le_sq_ceilSqrt`, `ceilSqrt_le`, `ceilSqrt_le_sqrt_add_one`, `sq_ceilSqrt_sub_one_lt`,
  `lt_mul_of_ceilSqrt_sub_one_mul`, `polynomiallyBounded_ceilSqrt`, `computableInPolyTime_ceilSqrt`,
  `computableInPolyTime_ceilSqrtOneHot`, `polynomiallyBounded_encSilentOption_ceilSqrtOneHot`,
  `padFlatToMatrixDb_padFlatToMatrixIdx`: shared ceiling square root bounds, complexity helpers,
  and padded matrix round-trip equations.

## Scope and modeling boundaries

* **Schedule classes**: `IsCompPrivate` and `IsChosenIndexPrivate` quantify over schedules
  `N : ℕ → ℕ` computable in polynomial time in unary (`ComputableInPolyTime N encUnary encUnary`),
  so uniform reductions can evaluate `N κ` from `1^κ`. `IsNonuniformPrivate` quantifies over every
  `PolynomiallyBounded` schedule `N`, computable or not.

## References

This module is an **original** interface, motivated by the single-database cPIR setting of
[KushilevitzOstrovsky1997] (no internal definition numbers are claimed).

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- A one-round single-server computational PIR protocol taking the security parameter `κ` and the
database length `N` at run time, over databases `Fin N → β` (entries default to `Bool`). -/
structure SingleServerCPIRTwoParam (β : Type := Bool) where
  /-- Randomized query generation on `(κ, N)` and index `i : Fin N`, returning
  `(state, serverQuery)`. -/
  query : (κ N : ℕ) → Fin N → ProbComp (List Bool × List Bool)
  /-- Deterministic server answer on `(κ, N)`, database `x`, and query `q`. -/
  answer : (κ N : ℕ) → (Fin N → β) → List Bool → List Bool
  /-- Deterministic reconstruction on `(κ, N)`, index `i`, state, and answer. -/
  reconstruct : (κ N : ℕ) → Fin N → List Bool → List Bool → β

namespace SingleServerCPIRTwoParam

variable {β : Type}

/-- Build a two-parameter protocol from a database-length-indexed sequence of fixed-shape protocols
`P N` on `Fin N → β`. -/
@[expose] def ofFixed (P : (N : ℕ) → SingleServerCPIR (Fin N) β) : SingleServerCPIRTwoParam β where
  query κ N := (P N).query κ
  answer κ N := (P N).answer κ
  reconstruct κ N := (P N).reconstruct κ

/-- The family running `P` at security parameter `κ` on databases of length `N κ`. -/
@[expose] def toFamily (P : SingleServerCPIRTwoParam β) (N : ℕ → ℕ) :
    SingleServerCPIRFamily (fun κ => Fin (N κ)) (fun _ => β) where
  query κ := P.query κ (N κ)
  answer κ := P.answer κ (N κ)
  reconstruct κ := P.reconstruct κ (N κ)

/-- One-round execution at `(κ, N)` on database `x` and index `i`. -/
def run (P : SingleServerCPIRTwoParam β) (κ N : ℕ) (x : Fin N → β) (i : Fin N) :
    ProbComp β := do
  let (st, q) ← P.query κ N i
  return P.reconstruct κ N i st (P.answer κ N x q)

/-- Unfolding equation for `SingleServerCPIRTwoParam.run`. -/
theorem run_eq (P : SingleServerCPIRTwoParam β) (κ N : ℕ) (x : Fin N → β) (i : Fin N) :
    P.run κ N x i = (do
      let (st, q) ← P.query κ N i
      return P.reconstruct κ N i st (P.answer κ N x q)) := by
  rw [run]

/-- Perfect correctness at every security parameter, database length, database, and index. -/
@[expose] def IsCorrect (P : SingleServerCPIRTwoParam β) : Prop :=
  ∀ κ N x i, ProbComp.eval (P.run κ N x i) = PMF.pure (x i)

/-- `δ`-statistical correctness: at `(κ, N)` the output is within statistical distance `δ κ N` of
the requested entry. -/
@[expose] def IsStatCorrect (P : SingleServerCPIRTwoParam β) (δ : ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ κ N x i, CloseTo (ProbComp.eval (P.run κ N x i)) (PMF.pure (x i)) (δ κ N)

/-- Worst-case communication bound `B κ N` on query plus answer wire length. -/
@[expose] def HasCommBound (P : SingleServerCPIRTwoParam β) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ κ N x i r q, (r, q) ∈ (ProbComp.eval (P.query κ N i)).support →
    q.length + (P.answer κ N x q).length ≤ B κ N

/-- Uniform query privacy for a two-parameter protocol, novel to this library: for every unary
polynomial-time size schedule `N : ℕ → ℕ`, the induced family `P.toFamily N` satisfies
`SingleServerCPIRFamily.IsCompPrivate` under binary index encodings `encFinNat (N κ)`.
[KushilevitzOstrovsky1997] is the closest source. Implied by both `IsChosenIndexPrivate` and
`IsNonuniformPrivate`; plausible as unconditionally met by whole-database download and failed by
index-leaking protocols. -/
@[expose] def IsCompPrivate (P : SingleServerCPIRTwoParam β) : Prop :=
  ∀ N : ℕ → ℕ, ComputableInPolyTime N encUnary encUnary →
    (P.toFamily N).IsCompPrivate fun κ => encFinNat (N κ)

/-- Adaptive chosen-index privacy for a two-parameter protocol, novel to this library: for every
unary polynomial-time size schedule `N : ℕ → ℕ`, the induced family `P.toFamily N` satisfies
`SingleServerCPIRFamily.IsChosenIndexPrivate` under binary index encodings `encFinNat (N κ)`.
[KushilevitzOstrovsky1997] is the closest source. Implies `IsCompPrivate`
(`IsChosenIndexPrivate.isCompPrivate`); plausible as unconditionally met by whole-database
download, implied by `QuadraticResiduosityHard` for 2D Goldwasser–Micali cPIR, and failed by
index-leaking protocols. -/
@[expose] def IsChosenIndexPrivate (P : SingleServerCPIRTwoParam β) : Prop :=
  ∀ N : ℕ → ℕ, ComputableInPolyTime N encUnary encUnary →
    (P.toFamily N).IsChosenIndexPrivate fun κ => encFinNat (N κ)

/-- Nonuniform query privacy for a two-parameter protocol, novel to this library: for every
polynomially bounded size schedule `N : ℕ → ℕ` (computable or not), the induced family
`P.toFamily N` satisfies `SingleServerCPIRFamily.IsNonuniformPrivate` under binary index encodings
`encFinNat (N κ)`. [KushilevitzOstrovsky1997] is the closest source. Implies `IsCompPrivate`
(`IsNonuniformPrivate.isCompPrivate`); plausible as unconditionally met by whole-database download,
implied by `Encryption.NonuniformWordINDCPA` for 2D Goldwasser–Micali cPIR, and failed by
index-leaking protocols. -/
@[expose] def IsNonuniformPrivate (P : SingleServerCPIRTwoParam β) : Prop :=
  ∀ N : ℕ → ℕ, PolynomiallyBounded N →
    (P.toFamily N).IsNonuniformPrivate fun κ => encFinNat (N κ)

/-- The server query of `P.toFamily N` at `κ` is that of `P` at `(κ, N κ)`. -/
theorem serverQuery_toFamily (P : SingleServerCPIRTwoParam β) (N : ℕ → ℕ) (κ : ℕ)
    (i : Fin (N κ)) :
    (P.toFamily N).serverQuery κ i = Prod.snd <$> P.query κ (N κ) i := by
  rw [SingleServerCPIRFamily.serverQuery_eq, toFamily]

/-- Pointwise perfect correctness lifts through `ofFixed`. -/
theorem isCorrect_ofFixed {P : (N : ℕ) → SingleServerCPIR (Fin N) β}
    (h : ∀ N, (P N).IsCorrect) : (ofFixed P).IsCorrect := fun κ N x i => by
  simpa only [run, ofFixed, ← SingleServerCPIR.run_eq] using h N κ x i

/-- Pointwise statistical correctness lifts through `ofFixed`. -/
theorem isStatCorrect_ofFixed {P : (N : ℕ) → SingleServerCPIR (Fin N) β} {δ : ℕ → ℕ → ℝ≥0}
    (h : ∀ N, (P N).IsStatCorrect fun κ => δ κ N) : (ofFixed P).IsStatCorrect δ := fun κ N x i => by
  simpa only [run, ofFixed, ← SingleServerCPIR.run_eq] using h N κ x i

/-- Pointwise worst-case communication bounds lift through `ofFixed`. -/
theorem hasCommBound_ofFixed {P : (N : ℕ) → SingleServerCPIR (Fin N) β} {B : ℕ → ℕ → ℕ}
    (h : ∀ N, (P N).HasCommBound fun κ => B κ N) : (ofFixed P).HasCommBound B :=
  fun κ N x i r q hsupp => h N κ x i r q hsupp

/-- Correctness for every `(κ, N)` gives correctness on every size schedule. -/
theorem isCorrect_toFamily {P : SingleServerCPIRTwoParam β} (h : P.IsCorrect) (N : ℕ → ℕ) :
    (P.toFamily N).IsCorrect := fun κ x i => by
  simpa only [SingleServerCPIRFamily.run_eq, toFamily, run] using h κ (N κ) x i

/-- Statistical correctness for every `(κ, N)` gives statistical correctness on every schedule. -/
theorem isStatCorrect_toFamily {P : SingleServerCPIRTwoParam β} {δ : ℕ → ℕ → ℝ≥0}
    (h : P.IsStatCorrect δ) (N : ℕ → ℕ) : (P.toFamily N).IsStatCorrect fun κ => δ κ (N κ) :=
  fun κ x i => by
    simpa only [SingleServerCPIRFamily.run_eq, toFamily, run] using h κ (N κ) x i

/-- A communication bound `B κ N` gives the bound `B κ (N κ)` on the size schedule `N`. -/
theorem hasCommBound_toFamily {P : SingleServerCPIRTwoParam β} {B : ℕ → ℕ → ℕ}
    (h : P.HasCommBound B) (N : ℕ → ℕ) : (P.toFamily N).HasCommBound fun κ => B κ (N κ) :=
  fun κ x i r q hsupp => h κ (N κ) x i r q hsupp

/-- Adaptive chosen-index privacy implies uniform query privacy, across polynomial-time
schedules. -/
theorem IsChosenIndexPrivate.isCompPrivate {P : SingleServerCPIRTwoParam β}
    (h : P.IsChosenIndexPrivate) : P.IsCompPrivate :=
  fun N hN => (h N hN).isCompPrivate

/-- Nonuniform privacy implies uniform query privacy, across polynomial-time schedules: every
unary polynomial-time schedule is polynomially bounded. -/
theorem IsNonuniformPrivate.isCompPrivate {P : SingleServerCPIRTwoParam β}
    (h : P.IsNonuniformPrivate) : P.IsCompPrivate :=
  fun N hN => (h N hN.polynomiallyBounded).isCompPrivate

/-- Whole-database download as a two-parameter protocol: an empty query, the database as the
answer, and the requested bit read off it. -/
private def download : SingleServerCPIRTwoParam where
  query _ _ _ := pure ([], [])
  answer _ _ x _ := List.ofFn x
  reconstruct _ _ i _ ans := ans.getD i.val false

/- Whole-database download is correct, chosen-index and nonuniformly private, with communication
`N`: the server query does not depend on the index. -/
private example : download.IsCorrect ∧ download.IsStatCorrect (fun _ _ => 0) ∧
    download.IsChosenIndexPrivate ∧ download.IsNonuniformPrivate ∧
    download.HasCommBound fun _ N => N := by
  have hcorr : download.IsCorrect := fun κ N x i => by
    simp [download, run, List.getD_eq_getElem?_getD]
  refine ⟨hcorr, fun κ N x i => hcorr κ N x i ▸ CloseTo.refl _,
    fun N _ A _ => ?_, fun N _ i₀ i₁ _ _ => ?_, fun κ N x i r q h => ?_⟩
  · refine negligible_zero.congr fun κ => ?_
    have hq : ∀ bit, (download.toFamily N).chosenIndexGame A bit κ =
        (download.toFamily N).chosenIndexGame A false κ := fun bit => by
      simp [SingleServerCPIRFamily.chosenIndexGame_eq, serverQuery_toFamily, download]
    dsimp only
    rw [hq true, Game.advantage_self]
  · convert NonuniformlyIndistinguishable.refl (fun _ => PMF.pure ([] : List Bool)) using 1 <;>
      funext κ <;> cases i₀ κ <;> cases i₁ κ <;>
      simp [serverQuery_toFamily, download]
  · simp only [download, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [download]

end SingleServerCPIRTwoParam

/-! ### Ceiling Square Root and Zero-Padded Square-Matrix Indexing -/

/-- Integer ceiling square root `⌈√N⌉`: `0` when `N = 0` and `Nat.sqrt (N - 1) + 1` otherwise. -/
@[expose] def ceilSqrt (N : ℕ) : ℕ :=
  if N = 0 then 0 else Nat.sqrt (N - 1) + 1

/-- Ceiling square root of `0` is `0`. -/
@[simp, scoped grind =] theorem ceilSqrt_zero : ceilSqrt 0 = 0 := rfl

/-- Every `N` fits inside a `ceilSqrt N × ceilSqrt N` square matrix. -/
theorem le_sq_ceilSqrt (N : ℕ) : N ≤ ceilSqrt N ^ 2 := by
  by_cases h0 : N = 0
  · simp [h0]
  · simp only [ceilSqrt, h0, ↓reduceIte, sq]
    have hlt := Nat.lt_succ_sqrt (N - 1)
    rw [Nat.succ_eq_add_one] at hlt
    omega

scoped grind_pattern le_sq_ceilSqrt => ceilSqrt N

/-- `ceilSqrt N` is at most `N`. -/
theorem ceilSqrt_le (N : ℕ) : ceilSqrt N ≤ N := by
  by_cases h0 : N = 0
  · simp [h0]
  · simp only [ceilSqrt, h0, ↓reduceIte]
    have hle := Nat.sqrt_le_self (N - 1)
    omega

scoped grind_pattern ceilSqrt_le => ceilSqrt N

/-- `ceilSqrt N` is at most `Nat.sqrt N + 1`. -/
theorem ceilSqrt_le_sqrt_add_one (N : ℕ) : ceilSqrt N ≤ Nat.sqrt N + 1 := by
  by_cases h0 : N = 0
  · simp [h0]
  · simp only [ceilSqrt, h0, ↓reduceIte]
    exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.sub_le N 1)) 1

/-- For positive `N`, `(ceilSqrt N - 1) ^ 2 < N`, giving tightness of the ceiling square root. -/
theorem sq_ceilSqrt_sub_one_lt {N : ℕ} (hN : 0 < N) : (ceilSqrt N - 1) ^ 2 < N := by
  have h0 : N ≠ 0 := hN.ne'
  simp only [ceilSqrt, h0, ↓reduceIte, Nat.add_sub_cancel, sq]
  have hsq := Nat.sqrt_le (N - 1)
  omega

/-- Sublinearity bridge for `ceilSqrt`-padded `B`-bit block-matrix schemes: whenever
`t < (ceilSqrt N - 1) * B` and, writing `ceilSqrt N = s + 1`, we have
`s * wire ≤ (s ^ 2 + 1) * t`, it follows that `wire < N * B`. -/
theorem lt_mul_of_ceilSqrt_sub_one_mul {N B t wire : ℕ}
    (h : t < (ceilSqrt N - 1) * B)
    (hwire : ∀ s, ceilSqrt N = s + 1 → s * wire ≤ (s ^ 2 + 1) * t) :
    wire < N * B := by
  have hs_pos : 0 < ceilSqrt N - 1 := Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt h)
  have hsq : (ceilSqrt N - 1) ^ 2 + 1 ≤ N :=
    sq_ceilSqrt_sub_one_lt (lt_of_lt_of_le (by omega) (ceilSqrt_le N))
  set s := ceilSqrt N - 1
  have h1 : s * wire ≤ (s ^ 2 + 1) * t := hwire s (by omega)
  have h2 : (s ^ 2 + 1) * t < (s ^ 2 + 1) * (s * B) :=
    Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos _)
  have h3 : (s ^ 2 + 1) * (s * B) ≤ s * (N * B) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (s ^ 2 + 1) s, Nat.mul_assoc]
    exact Nat.mul_le_mul_left s (Nat.mul_le_mul_right B hsq)
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3))

/-- Taking `ceilSqrt` pointwise preserves `PolynomiallyBounded` size schedules. -/
theorem polynomiallyBounded_ceilSqrt {N : ℕ → ℕ} (hN : PolynomiallyBounded N) :
    PolynomiallyBounded fun κ => ceilSqrt (N κ) :=
  hN.mono_of_le fun κ => ceilSqrt_le (N κ)

/-- Taking `ceilSqrt` pointwise preserves unary polynomial-time computability. -/
theorem computableInPolyTime_ceilSqrt {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fun κ => ceilSqrt (N κ)) encUnary encUnary := by
  have hsub : ComputableInPolyTime (fun κ => N κ - 1) encUnary encUnary := by
    realize_ppt
  have hsqrt : ComputableInPolyTime (fun κ => Nat.sqrt (N κ - 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_sqrt.comp hsub
  have heq : (fun κ => ceilSqrt (N κ)) =
      fun κ => if decide (N κ = 0) then 0 else Nat.sqrt (N κ - 1) + 1 := by
    funext κ
    simp [ceilSqrt]
  rw [heq]
  realize_ppt

/-- Computing the length-`ceilSqrt (N κ)` one-hot column selector from `(1^κ, w)` is
polynomial-time for any unary polynomial-time size schedule `N`. -/
theorem computableInPolyTime_ceilSqrtOneHot {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => oneHotNat (ceilSqrt (N p.1)) (ofBits p.2 % ceilSqrt (N p.1)))
      (encProd encUnary encBits) encBits := by
  have hs := computableInPolyTime_ceilSqrt hN
  realize_ppt

/-- The optional length-`ceilSqrt (N κ)` one-hot column selector encoding has polynomially bounded
length along any `PolynomiallyBounded` size schedule `N`. -/
theorem polynomiallyBounded_encSilentOption_ceilSqrtOneHot {N : ℕ → ℕ}
    (hN : PolynomiallyBounded N) (i : ∀ κ, Option (Fin (N κ))) :
    PolynomiallyBounded (fun κ => (encSilentOption encBits
      ((i κ).map fun a : Fin (N κ) =>
        oneHotNat (ceilSqrt (N κ)) (a.val % ceilSqrt (N κ)))).length) :=
  ((polynomiallyBounded_ceilSqrt hN).add (.const 1)).mono_of_le fun κ => by
    cases i κ with
    | none => simp [encSilentOption]
    | some a =>
      simp only [Option.map_some, encSilentOption, Function.Embedding.coeFn_mk, Option.elim_some,
        List.length_cons, encBits_apply, length_oneHotNat]
      omega

/-- Row-major reindexing of an arbitrary flat index `i : Fin N` into the `ceilSqrt N × ceilSqrt N`
padded square matrix. -/
@[expose] def padFlatToMatrixIdx (N : ℕ) (i : Fin N) : Fin (ceilSqrt N) × Fin (ceilSqrt N) :=
  flatToMatrixIdx (ceilSqrt N) ⟨i.val, lt_of_lt_of_le i.isLt (le_sq_ceilSqrt N)⟩

/-- Row-major view of a flat database `x : Fin N → α` zero-padded with `default` to a
`ceilSqrt N × ceilSqrt N` square matrix. -/
@[expose] def padFlatToMatrixDb {α : Type} (N : ℕ) (default : α) (x : Fin N → α) :
    Fin (ceilSqrt N) × Fin (ceilSqrt N) → α :=
  flatToMatrixDb (ceilSqrt N) fun k => if h : k.val < N then x ⟨k.val, h⟩ else default

/-- Looking up `padFlatToMatrixIdx N i` in `padFlatToMatrixDb N default x` recovers `x i`. -/
@[simp, scoped grind =] theorem padFlatToMatrixDb_padFlatToMatrixIdx {α : Type} (N : ℕ)
    (default : α) (x : Fin N → α) (i : Fin N) :
    padFlatToMatrixDb N default x (padFlatToMatrixIdx N i) = x i := by
  simp [padFlatToMatrixDb, padFlatToMatrixIdx, i.isLt]

/-- Row coordinate of `padFlatToMatrixIdx N i` is `i.val / ceilSqrt N`. -/
@[simp, scoped grind =] theorem val_padFlatToMatrixIdx_fst (N : ℕ) (i : Fin N) :
    (padFlatToMatrixIdx N i).1.val = i.val / ceilSqrt N :=
  val_flatToMatrixIdx_fst (ceilSqrt N) ⟨i.val, lt_of_lt_of_le i.isLt (le_sq_ceilSqrt N)⟩

/-- Column coordinate of `padFlatToMatrixIdx N i` is `i.val % ceilSqrt N`. -/
@[simp, scoped grind =] theorem val_padFlatToMatrixIdx_snd (N : ℕ) (i : Fin N) :
    (padFlatToMatrixIdx N i).2.val = i.val % ceilSqrt N :=
  val_flatToMatrixIdx_snd (ceilSqrt N) ⟨i.val, lt_of_lt_of_le i.isLt (le_sq_ceilSqrt N)⟩

end Cslib.Crypto.Protocols.PIR.Computational
