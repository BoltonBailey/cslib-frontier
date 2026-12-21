/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Traverse.FindM
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible

/-!
# Concrete query-bounded security and attacks for ideal-permutation commitments

Packages the query-bounded static hiding theorem `permComHiding_advantage_le` and target-preimage
binding theorem `permComTargetPreimage_succProbability_le` from
`CslibFrontier.Crypto.Protocols.Commitment.IdealPerm` into `Game.IndistinguishableWithin` and
`Game.SuccWithin`, derives resource monotonicity and asymptotic `Game.Indistinguishable` bridges,
and exhibits sharp concrete attacks with explicit query-budget and advantage/success witnesses
(from which callers directly refute `Game.IndistinguishableWithin` or `Game.SuccWithin` over
arbitrary `{Within}`):

* **Concrete hiding bounds:** `HidingWithinQueries` and `HidingFamilyWithinQueries` capture the
  per-digest uniform query count `Q` for fixed messages `m₀, m₁` in
  `permComHiding_indistinguishableWithin` and `permComHiding_indistinguishableWithin_family`,
  lifting via `Game.IndistinguishableWithin.indistinguishable` when `|Opening|⁻¹` and `|Tail|⁻¹`
  are negligible (yielding static hiding bound `2 * Q * (|Opening|⁻¹ + |Tail|⁻¹)`).
* **Concrete hiding attacks:** `hidingZeroOpeningAttack` (`1` forward query when `Subsingleton
  Opening`, exact advantage `1 - (|Tail| - 1) / (|State| - 1)`, `1` under `Subsingleton Tail`, and
  at least `1 - |Digest|⁻¹` in general), `hidingZeroTailAttack` (`1` inverse query when
  `Subsingleton Tail`, advantage `1` for disjoint message ranges), and
  `hidingExhaustOpeningAttack` (at most `rs.length` forward queries on covering
  `rs : List Opening` via `List.findM?`, advantage `1` under `Subsingleton Tail`).
* **Concrete target-preimage bounds:** `TargetPreimageWithinQueries`,
  `TargetPreimageFamilyWithinQueries`, and `targetPreimageBound` package the asymmetric forward and
  inverse query counts `(Q_fwd, Q_inv)` for a fixed target digest `cStar` and valid set `Valid` into
  unconditional `Game.SuccWithin`, with asymptotic lifting to
  `Game.Indistinguishable ... (fun _ _ => PMF.pure false)` when `|Tail| / |State|` and
  `|Valid| / |State|` are negligible.
* **Concrete target-preimage attacks:** `targetPreimageInverseAttack` (`(0, 1)` queries, exact
  success probability `|Valid| / |State|` for arbitrary `Valid : Finset State`), the fixed
  zero-query guess `pure x₀` (`(0, 0)` queries, exact success probability `|Tail| / |State|`), and
  `targetPreimageExhaustForwardAttack` (at most `(xs.length, 0)` forward/inverse queries on
  covering `xs : List State` via `List.findM?`, exact success probability `1` on `Finset.univ`).

## Main definitions

* `Cslib.Crypto.Protocols.Commitment.IdealPerm.HidingWithinQueries`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.HidingFamilyWithinQueries`: per-digest query-count
  predicates for static hiding.
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.TargetPreimageWithinQueries`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.TargetPreimageFamilyWithinQueries`: asymmetric
  `(Q_fwd, Q_inv)` query-count predicates for fixed-target preimage binding.
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.targetPreimageBound`: nonnegative real (`ℝ≥0`)
  fixed-target preimage upper bound clamping at `1`.
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.hidingZeroOpeningAttack`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.hidingZeroTailAttack`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.hidingExhaustOpeningAttack`: exposed concrete hiding
  distinguishers.
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.targetPreimageInverseAttack`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.targetPreimageExhaustForwardAttack`: exposed concrete
  target-preimage adversaries.

## Main results

* `Cslib.Crypto.Protocols.Commitment.IdealPerm.permComHiding_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.permComHiding_indistinguishableWithin_family`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.permComHiding_indistinguishable_of_queryBounded`:
  concrete and asymptotic static hiding bounds.
* `IdealPerm.permComTargetPreimage_succWithin`,
  `IdealPerm.permComTargetPreimage_succWithin_family`,
  `IdealPerm.permComTargetPreimage_indistinguishable_pure_false_of_queryBounded`:
  concrete and asymptotic fixed-target preimage bounds.
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.advantage_hidingZeroOpeningAttack`,
  `IdealPerm.advantage_hidingZeroOpeningAttack_of_subsingleton_tail`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.hidingZeroOpeningAttack_advantage_ge`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.advantage_hidingZeroTailAttack`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.advantage_hidingExhaustOpeningAttack`: concrete
  hiding advantage results.
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.succProbability_targetPreimageInverseAttack`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.succProbability_targetPreimage_pure`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.succProbability_targetPreimageExhaustForwardAttack`:
  concrete fixed-target preimage success results.
-/

public section

namespace Cslib.Crypto.Protocols.Commitment.IdealPerm

open Cslib.Crypto Cslib.OracleComp Cslib.Probability Cslib.RandomPermutation
open scoped ENNReal NNReal BigOperators

/-! ### Query-bounded resource predicates and concrete bounds -/

/-- Uniform per-digest bidirectional query count `Q` for a static-hiding adversary against fixed
messages. -/
@[expose] def HidingWithinQueries {Digest State : Type} (_n Q : ℕ)
    (A : Digest → ProbOracleComp (PermOracleSpec State) Bool) : Prop :=
  ∀ c : Digest, ProbOracleComp.IsQueryBounded (A c) Q

/-- Increasing the hiding query count preserves `HidingWithinQueries`. -/
theorem hidingWithinQueries_mono {Digest State : Type} {n Q Q' : ℕ}
    {A : Digest → ProbOracleComp (PermOracleSpec State) Bool}
    (hQ : HidingWithinQueries n Q A) (hle : Q ≤ Q') :
    HidingWithinQueries n Q' A :=
  fun c => (hQ c).mono hle

/-- Security-parameter-indexed per-digest query count `Q` for a static-hiding adversary family
against fixed messages. -/
@[expose] def HidingFamilyWithinQueries {Digest State : ℕ → Type} (n Q : ℕ)
    (A : ∀ n, Digest n → ProbOracleComp (PermOracleSpec (State n)) Bool) : Prop :=
  HidingWithinQueries n Q (A n)

/-- Asymmetric forward- and inverse-query counts `(Q_fwd, Q_inv)` for fixed-target preimage
binding. -/
@[expose] def TargetPreimageWithinQueries {State : Type} (_n : ℕ) (r : ℕ × ℕ)
    (A : ProbOracleComp (PermOracleSpec State) State) : Prop :=
  IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost State)) A r.1 ∧
    IsCostBounded (Sum.elim (fun _ => 0) (permInvCost State)) A r.2

/-- Increasing either forward or inverse query count preserves `TargetPreimageWithinQueries`. -/
theorem targetPreimageWithinQueries_mono {State : Type} {n : ℕ} {r r' : ℕ × ℕ}
    {A : ProbOracleComp (PermOracleSpec State) State}
    (hr : TargetPreimageWithinQueries n r A)
    (hfwd : r.1 ≤ r'.1) (hinv : r.2 ≤ r'.2) :
    TargetPreimageWithinQueries n r' A :=
  ⟨hr.1.mono hfwd, hr.2.mono hinv⟩

/-- Security-parameter-indexed forward/inverse query counts `(Q_fwd, Q_inv)` for fixed-target
preimage adversaries. -/
@[expose] def TargetPreimageFamilyWithinQueries {State : ℕ → Type} (n : ℕ) (r : ℕ × ℕ)
    (A : ∀ n, ProbOracleComp (PermOracleSpec (State n)) (State n)) : Prop :=
  TargetPreimageWithinQueries n r (A n)

/-- Any uniform bidirectional query count `Q` satisfies any split `(qFwd, qInv)` with
`Q ≤ qFwd` and `Q ≤ qInv`. -/
theorem targetPreimageWithinQueries_of_isQueryBounded {State : Type} {n Q qFwd qInv : ℕ}
    {A : ProbOracleComp (PermOracleSpec State) State} (hQ : ProbOracleComp.IsQueryBounded A Q)
    (hfwd : Q ≤ qFwd) (hinv : Q ≤ qInv) :
    TargetPreimageWithinQueries n (qFwd, qInv) A := by
  refine ⟨(hQ.of_le ?_).mono hfwd, (hQ.of_le ?_).mono hinv⟩
  · rintro (_ | x | y) <;> simp [permFwdCost]
  · rintro (_ | x | y) <;> simp [permInvCost]

/-- Concrete `Game.IndistinguishableWithin` static-hiding bound for fixed messages `m₀, m₁` and
fixed `PermCommitmentSpec` under per-digest query count `Q` (`HidingWithinQueries`). -/
theorem permComHiding_indistinguishableWithin
    {Msg Opening Digest Tail State : Type}
    [Fintype Opening] [Nonempty Opening] [Fintype Tail] [Fintype State] [DecidableEq State]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ m₁ : Msg) :
    Game.IndistinguishableWithin
      (fun A _ => permComHidingWorld spec m₀ A)
      (fun A _ => permComHidingWorld spec m₁ A)
      HidingWithinQueries
      (fun _ Q =>
        2 * (Q : ℝ≥0) * ((Fintype.card Opening : ℝ≥0)⁻¹ + (Fintype.card Tail : ℝ≥0)⁻¹)) :=
  fun _ _ A hQ =>
    have : Nonempty State := ⟨spec.encode m₀ (Classical.arbitrary Opening)⟩
    have : Nonempty Tail := ⟨(spec.stateEquiv (spec.encode m₀ (Classical.arbitrary Opening))).2⟩
    permComHiding_advantage_le spec m₀ m₁ A hQ

/-- Concrete `Game.IndistinguishableWithin` static-hiding bound for fixed messages `m₀ n, m₁ n` in
an `n`-indexed commitment family under per-digest query count `Q` (`HidingFamilyWithinQueries`). -/
theorem permComHiding_indistinguishableWithin_family
    {Msg Opening Digest Tail State : ℕ → Type}
    [∀ n, Fintype (Opening n)] [∀ n, Nonempty (Opening n)]
    [∀ n, Fintype (Tail n)] [∀ n, Fintype (State n)] [∀ n, DecidableEq (State n)]
    (spec : ∀ n, PermCommitmentSpec (Msg n) (Opening n) (Digest n) (Tail n) (State n))
    (m₀ m₁ : ∀ n, Msg n) :
    Game.IndistinguishableWithin
      (fun A n => permComHidingWorld (spec n) (m₀ n) (A n))
      (fun A n => permComHidingWorld (spec n) (m₁ n) (A n))
      HidingFamilyWithinQueries
      (fun n Q =>
        2 * (Q : ℝ≥0) * ((Fintype.card (Opening n) : ℝ≥0)⁻¹ +
          (Fintype.card (Tail n) : ℝ≥0)⁻¹)) :=
  fun n Q A hQ => permComHiding_indistinguishableWithin (spec n) (m₀ n) (m₁ n) n Q (A n) hQ

/-- Concrete-to-asymptotic static hiding bridge for fixed messages `m₀, m₁`: if every adversary in
`Admissible` eventually obeys a polynomially bounded per-digest query count schedule under
`HidingFamilyWithinQueries`, and both `|Opening n|⁻¹` and `|Tail n|⁻¹` are negligible, then
`permComHidingWorld` is asymptotically `Indistinguishable` against `Admissible`. -/
theorem permComHiding_indistinguishable_of_queryBounded
    {Msg Opening Digest Tail State : ℕ → Type}
    [∀ n, Fintype (Opening n)] [∀ n, Nonempty (Opening n)]
    [∀ n, Fintype (Tail n)] [∀ n, Fintype (State n)] [∀ n, DecidableEq (State n)]
    (spec : ∀ n, PermCommitmentSpec (Msg n) (Opening n) (Digest n) (Tail n) (State n))
    (m₀ m₁ : ∀ n, Msg n)
    {Admissible : (∀ n, Digest n → ProbOracleComp (PermOracleSpec (State n)) Bool) → Prop}
    (hsched : ∀ A, Admissible A →
      ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧
        ∀ᶠ n in Filter.atTop, HidingFamilyWithinQueries n (Q n) A)
    (hopen : Negligible fun n => (Fintype.card (Opening n) : ℝ≥0)⁻¹)
    (htail : Negligible fun n => (Fintype.card (Tail n) : ℝ≥0)⁻¹) :
    Game.Indistinguishable
      (fun A n => permComHidingWorld (spec n) (m₀ n) (A n))
      (fun A n => permComHidingWorld (spec n) (m₁ n) (A n))
      Admissible := by
  refine (permComHiding_indistinguishableWithin_family spec m₀ m₁).indistinguishable
    PolynomiallyBounded hsched fun _ _ => by negligible

/-- Nonnegative real (`ℝ≥0`) fixed-target preimage success bound clamping at `1` once
`qFwd + qInv + 1` reaches `stateCard`. -/
@[expose] noncomputable def targetPreimageBound
    (tailCard validCard stateCard qFwd qInv : ℕ) : ℝ≥0 :=
  if qFwd + qInv + 1 < stateCard then
    min 1
      ((((qFwd + 1 : ℕ) : ℝ≥0) * (tailCard : ℝ≥0) + (qInv : ℕ) * (validCard : ℝ≥0)) /
        ((stateCard - (qFwd + qInv + 1) : ℕ) : ℝ≥0))
  else
    1

/-- Concrete `Game.SuccWithin` fixed-target preimage binding bound holding unconditionally across
all forward and inverse query counts `(qFwd, qInv) : ℕ × ℕ` via `targetPreimageBound` for fixed
target digest `cStar` and valid set `Valid`. -/
theorem permComTargetPreimage_succWithin
    {Digest Tail State : Type}
    [Fintype Tail] [DecidableEq Digest] [Fintype State] [DecidableEq State]
    (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State) (cStar : Digest) :
    Game.SuccWithin
      (fun A _ => permComTargetPreimageGame stateEquiv Valid cStar A)
      TargetPreimageWithinQueries
      (fun _ r =>
        targetPreimageBound (Fintype.card Tail) Valid.card (Fintype.card State) r.1 r.2) := by
  intro _ r A ⟨hfwd, hinv⟩
  dsimp only [targetPreimageBound]
  split_ifs with hlt
  · have : Nonempty State := Fintype.card_pos_iff.mp (by omega)
    refine le_min (Game.succProbability_le_one _) ?_
    rw [← ENNReal.coe_le_coe, div_eq_mul_inv, ENNReal.coe_mul,
      ENNReal.coe_inv (by exact_mod_cast (Nat.sub_pos_of_lt hlt).ne')]
    simpa [Nat.cast_add, Nat.cast_mul] using
      permComTargetPreimage_succProbability_le stateEquiv Valid cStar A hfwd hinv
  · exact Game.succProbability_le_one _

/-- Security-parameter-indexed `Game.SuccWithin` fixed-target preimage binding bound for fixed
targets `cStar n` and valid sets `Valid n` under forward/inverse query counts
(`TargetPreimageFamilyWithinQueries`). -/
theorem permComTargetPreimage_succWithin_family
    {Digest Tail State : ℕ → Type}
    [∀ n, Fintype (Tail n)] [∀ n, DecidableEq (Digest n)]
    [∀ n, Fintype (State n)] [∀ n, DecidableEq (State n)]
    (stateEquiv : ∀ n, State n ≃ Digest n × Tail n)
    (Valid : ∀ n, Finset (State n)) (cStar : ∀ n, Digest n) :
    Game.SuccWithin
      (fun A n => permComTargetPreimageGame (stateEquiv n) (Valid n) (cStar n) (A n))
      TargetPreimageFamilyWithinQueries
      (fun n r =>
        targetPreimageBound (Fintype.card (Tail n)) (Valid n).card (Fintype.card (State n))
          r.1 r.2) :=
  fun n _ A ⟨hfwd, hinv⟩ =>
    permComTargetPreimage_succWithin (stateEquiv n) (Valid n) (cStar n) n _ (A n) ⟨hfwd, hinv⟩

/-- Concrete-to-asymptotic fixed-target preimage binding bridge: if every adversary in `Admissible`
eventually obeys a polynomially bounded forward/inverse query count schedule `(qFwd, qInv)`, and
both `|Tail n| / |State n|` and `|Valid n| / |State n|` are negligible on nonempty `State n`, then
`permComTargetPreimageGame` against fixed targets `cStar n` is asymptotically indistinguishable from
`PMF.pure false` against `Admissible`. -/
theorem permComTargetPreimage_indistinguishable_pure_false_of_queryBounded
    {Digest Tail State : ℕ → Type}
    [∀ n, Fintype (Tail n)] [∀ n, DecidableEq (Digest n)]
    [∀ n, Fintype (State n)] [∀ n, DecidableEq (State n)] [∀ n, Nonempty (State n)]
    (stateEquiv : ∀ n, State n ≃ Digest n × Tail n)
    (Valid : ∀ n, Finset (State n)) (cStar : ∀ n, Digest n)
    {Admissible : (∀ n, ProbOracleComp (PermOracleSpec (State n)) (State n)) → Prop}
    (hsched : ∀ A, Admissible A →
      ∃ r : ℕ → ℕ × ℕ,
        (PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2)) ∧
          ∀ᶠ n in Filter.atTop, TargetPreimageFamilyWithinQueries n (r n) A)
    (htail : Negligible fun n => (Fintype.card (Tail n) : ℝ≥0) / (Fintype.card (State n) : ℝ≥0))
    (hvalid : Negligible fun n => ((Valid n).card : ℝ≥0) / (Fintype.card (State n) : ℝ≥0)) :
    Game.Indistinguishable
      (fun A n => permComTargetPreimageGame (stateEquiv n) (Valid n) (cStar n) (A n))
      (fun _ _ => PMF.pure false) Admissible := by
  have hstate : Negligible fun n => (Fintype.card (State n) : ℝ≥0)⁻¹ :=
    negligible_of_le htail fun n => by
      have : Nonempty (Tail n) := ⟨(stateEquiv n (Classical.arbitrary (State n))).2⟩
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Fintype.card_pos) zero_le
  refine ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
    (permComTargetPreimage_succWithin_family stateEquiv Valid cStar)).indistinguishable
      (fun r => PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
      hsched fun r ⟨hfwd, hinv⟩ => ?_
  have hneg : Negligible fun n =>
      (((r n).1 + (r n).2 + 1 : ℕ) : ℝ≥0) * (Fintype.card (State n) : ℝ≥0)⁻¹ := by
    negligible
  clear hstate
  have hev : ∀ᶠ n in Filter.atTop,
      targetPreimageBound (Fintype.card (Tail n)) (Valid n).card (Fintype.card (State n))
          (r n).1 (r n).2 ≤
        2 * (((r n).1 + 1 : ℕ) : ℝ≥0) *
            ((Fintype.card (Tail n) : ℝ≥0) / (Fintype.card (State n) : ℝ≥0)) +
          2 * ((r n).2 : ℝ≥0) * (((Valid n).card : ℝ≥0) / (Fintype.card (State n) : ℝ≥0)) := by
    filter_upwards [(hneg 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))] with n hn
    rw [pow_zero, one_mul, ← div_eq_mul_inv,
      div_lt_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by norm_num)] at hn
    have hlt : ((r n).1 + (r n).2 + 1) * 2 < 1 * Fintype.card (State n) := by exact_mod_cast hn
    simp only [targetPreimageBound, show (r n).1 + (r n).2 + 1 < Fintype.card (State n) by omega,
      ↓reduceIte, ← mul_div_assoc, ← add_div, mul_assoc, ← mul_add]
    refine (min_le_right _ _).trans <| (div_le_div_iff₀
      (by exact_mod_cast (by omega : 0 < Fintype.card (State n) - ((r n).1 + (r n).2 + 1)))
      (by exact_mod_cast Fintype.card_pos)).mpr ?_
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : Fintype.card (State n) ≤
      2 * (Fintype.card (State n) - ((r n).1 + (r n).2 + 1)))) zero_le
  negligible eventually hev

/-! ### Concrete hiding and target-preimage attacks -/

/-- `1`-forward-query hiding distinguisher attacking zero/unique opening randomness: probes
`forward (spec.encode m₀ r₀)` and checks whether its digest matches the challenge `c`. -/
@[expose] def hidingZeroOpeningAttack {Msg Opening Digest Tail State : Type} [DecidableEq Digest]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (r₀ : Opening) :
    Digest → ProbOracleComp (PermOracleSpec State) Bool := fun c => do
  let y ← ProbOracleComp.query (spec := PermOracleSpec State)
    (PermQuery.forward (spec.encode m₀ r₀))
  return decide ((spec.stateEquiv y).1 = c)

/-- `hidingZeroOpeningAttack` makes at most `1` permutation oracle query on every digest. -/
theorem hidingWithinQueries_hidingZeroOpeningAttack
    {Msg Opening Digest Tail State : Type} [DecidableEq Digest]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (r₀ : Opening)
    (n : ℕ) :
    HidingWithinQueries n 1 (hidingZeroOpeningAttack spec m₀ r₀) :=
  fun _ => (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Under `Subsingleton Opening`, `hidingZeroOpeningAttack` achieves exact advantage
`1 - (|Tail| - 1) / (|State| - 1)` whenever `spec.encode m₀ r₀ ≠ spec.encode m₁ r₀`. -/
theorem advantage_hidingZeroOpeningAttack
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype Tail] [Fintype State] [DecidableEq State] [DecidableEq Digest] [Subsingleton Opening]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (r₀ : Opening)
    (hne : spec.encode m₀ r₀ ≠ spec.encode m₁ r₀) :
    Game.advantage (permComHidingWorld spec m₀ (hidingZeroOpeningAttack spec m₀ r₀))
      (permComHidingWorld spec m₁ (hidingZeroOpeningAttack spec m₀ r₀)) =
      1 - ((Fintype.card Tail - 1 : ℕ) : ℝ≥0) / ((Fintype.card State - 1 : ℕ) : ℝ≥0) := by
  have : Nonempty State := ⟨spec.encode m₀ r₀⟩
  have h1lt : 1 < Fintype.card State := Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
  have hr : ∀ r : Opening, r = r₀ := fun r => Subsingleton.elim r r₀
  have hunused (y₀ : State) :
      freshAnswers [(spec.encode m₀ r₀, y₀)] (.forward (spec.encode m₁ r₀)) =
        Finset.univ.erase y₀ := by
    ext y
    by_cases hy : y = y₀ <;> simp [freshAnswers, unusedRange, invLookup, hy]
  have hprog := uniform_interpret_eq_lazy (do
    let y₀ ← OracleComp.query (spec := PermOracleSpec State) (.forward (spec.encode m₀ r₀))
    let y₁ ← OracleComp.query (spec := PermOracleSpec State) (.forward (spec.encode m₁ r₀))
    return decide ((spec.stateEquiv y₀).1 = (spec.stateEquiv y₁).1))
  simp only [interp_norm, pmf_norm, evalPerm_forward] at hprog
  dsimp only [StateT.run] at hprog
  rw [answer_of_cachedAnswer_eq_none (by rfl) (by simp)] at hprog
  simp only [pmf_norm, PermQuery.toCacheEntry_forward] at hprog
  rw [show permComHidingWorld spec m₀ (hidingZeroOpeningAttack spec m₀ r₀) = PMF.pure true by
      simp [permComHidingWorld, hidingZeroOpeningAttack, interp_norm, pmf_norm, hr, PMF.bind_const],
    Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability]
  simp only [permComHidingWorld, hidingZeroOpeningAttack, interp_norm, pmf_norm, hr,
    PMF.bind_const, evalPerm_forward]
  rw [hprog, PMF.bind_apply]
  have hstep (y₀ : State) :
      ((answer (.forward (spec.encode m₁ r₀)) [(spec.encode m₀ r₀, y₀)]).bind fun res =>
        PMF.pure (decide ((spec.stateEquiv y₀).1 = (spec.stateEquiv res.1).1))) true =
        ((Fintype.card Tail - 1 : ℕ) : ℝ≥0∞) * ((Fintype.card State - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [answer_of_cachedAnswer_eq_none (by simp [cachedAnswer, hne.symm]) (Finset.card_pos.mp <| by
        rw [hunused, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        omega),
      PMF.bind_map, Function.comp_def, Probability.PMF.bind_pure_decide_apply_true,
      Probability.PMF.toOuterMeasure_uniformOfFinset, hunused,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      show (Finset.univ.erase y₀).filter
          (· ∈ {y₁ | (spec.stateEquiv y₀).1 = (spec.stateEquiv y₁).1}) =
        (Finset.univ.filter
          fun y₁ : State => (spec.stateEquiv y₁).1 = (spec.stateEquiv y₀).1).erase y₀
      from Finset.ext fun _ => by simp [Finset.mem_erase, and_comm, eq_comm],
      Finset.card_erase_of_mem (by simp), card_digest_fiber]
  simp_rw [hstep]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp [ENNReal.toNNReal_inv, div_eq_mul_inv]

/-- Exact `advantage = 1` for `hidingZeroOpeningAttack` when both `Opening` and `Tail` are
subsingletons (`Fintype Tail` not required). -/
theorem advantage_hidingZeroOpeningAttack_of_subsingleton_tail
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype State] [DecidableEq State] [DecidableEq Digest]
    [Subsingleton Opening] [Subsingleton Tail]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (r₀ : Opening)
    (hne : spec.encode m₀ r₀ ≠ spec.encode m₁ r₀) :
    Game.advantage (permComHidingWorld spec m₀ (hidingZeroOpeningAttack spec m₀ r₀))
      (permComHidingWorld spec m₁ (hidingZeroOpeningAttack spec m₀ r₀)) = 1 := by
  have : Unique Tail := ⟨⟨(spec.stateEquiv (spec.encode m₀ r₀)).2⟩, fun _ => Subsingleton.elim _ _⟩
  let : Fintype Tail := inferInstance
  rw [advantage_hidingZeroOpeningAttack spec r₀ hne]
  simp [Fintype.card_unique]

/-- **General `1`-query hiding break under `Subsingleton Opening` (`Tail` arbitrary):**
for `spec` with `Subsingleton Opening`, `hidingZeroOpeningAttack` achieves advantage at least
`1 - |Digest|⁻¹` whenever `spec.encode m₀ r₀ ≠ spec.encode m₁ r₀`. -/
theorem hidingZeroOpeningAttack_advantage_ge
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype Digest] [DecidableEq Digest] [Fintype State] [DecidableEq State]
    [Subsingleton Opening]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (r₀ : Opening)
    (hne : spec.encode m₀ r₀ ≠ spec.encode m₁ r₀) :
    1 - (Fintype.card Digest : ℝ≥0)⁻¹ ≤
      Game.advantage (permComHidingWorld spec m₀ (hidingZeroOpeningAttack spec m₀ r₀))
        (permComHidingWorld spec m₁ (hidingZeroOpeningAttack spec m₀ r₀)) := by
  have : Nonempty State := ⟨spec.encode m₀ r₀⟩
  let : Fintype Tail := digestFintypeOfStateEquiv (spec.stateEquiv.trans (Equiv.prodComm _ _))
  have h1lt : 1 < Fintype.card State := Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
  have hD : 0 < Fintype.card Digest :=
    Fintype.card_pos_iff.mpr ⟨(spec.stateEquiv (spec.encode m₀ r₀)).1⟩
  have hcardS : Fintype.card State = Fintype.card Digest * Fintype.card Tail :=
    (Fintype.card_congr spec.stateEquiv).trans (Fintype.card_prod _ _)
  rw [advantage_hidingZeroOpeningAttack spec r₀ hne]
  refine tsub_le_tsub_left ?_ 1
  rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < Fintype.card State - 1)), mul_comm,
    ← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast (by
    rw [Nat.sub_mul, one_mul, mul_comm, ← hcardS]
    omega : (Fintype.card Tail - 1) * Fintype.card Digest ≤ Fintype.card State - 1)

/-- `1`-inverse-query hiding distinguisher attacking zero tail randomness (`Subsingleton Tail`):
inverts `(c, t₀)` directly to recover the encoded state and tests membership in `encode m₀`. -/
@[expose] def hidingZeroTailAttack {Msg Opening Digest Tail State : Type}
    [Fintype Opening] [DecidableEq State]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (t₀ : Tail) :
    Digest → ProbOracleComp (PermOracleSpec State) Bool := fun c => do
  let x ← ProbOracleComp.query (spec := PermOracleSpec State)
    (PermQuery.inverse (spec.stateEquiv.symm (c, t₀)))
  return decide (∃ r : Opening, spec.encode m₀ r = x)

/-- `hidingZeroTailAttack` makes at most `1` permutation oracle query on every digest. -/
theorem hidingWithinQueries_hidingZeroTailAttack
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [DecidableEq State]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (t₀ : Tail) (n : ℕ) :
    HidingWithinQueries n 1 (hidingZeroTailAttack spec m₀ t₀) :=
  fun _ => (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Under `Subsingleton Tail` and disjoint `encode m₀` / `encode m₁` ranges, `hidingZeroTailAttack`
achieves exact `Game.advantage = 1` regardless of `|Opening|`. -/
theorem advantage_hidingZeroTailAttack
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype State] [DecidableEq State] [Subsingleton Tail]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (t₀ : Tail)
    (hdisj : ∀ r₀ r₁ : Opening, spec.encode m₀ r₀ ≠ spec.encode m₁ r₁) :
    Game.advantage (permComHidingWorld spec m₀ (hidingZeroTailAttack spec m₀ t₀))
      (permComHidingWorld spec m₁ (hidingZeroTailAttack spec m₀ t₀)) = 1 := by
  have ht (y : State) : spec.stateEquiv.symm ((spec.stateEquiv y).1, t₀) = y := by
    rw [Subsingleton.elim t₀ (spec.stateEquiv y).2, Prod.mk.eta, spec.stateEquiv.symm_apply_apply]
  rw [show permComHidingWorld spec m₀ (hidingZeroTailAttack spec m₀ t₀) = PMF.pure true by
      simp [permComHidingWorld, hidingZeroTailAttack, interp_norm, pmf_norm, ht, PMF.bind_const],
    show permComHidingWorld spec m₁ (hidingZeroTailAttack spec m₀ t₀) = PMF.pure false by
      simp [permComHidingWorld, hidingZeroTailAttack, interp_norm, pmf_norm, ht, hdisj,
        PMF.bind_const],
    Game.advantage_pure_of_ne Bool.false_ne_true.symm]

/-- Short-circuiting forward scan over `xs : List α`, querying `forward (f x)` until `pred y`
succeeds. Deterministic evaluation reduces `List.findM?` to `List.find?`. -/
private theorem interpret_findM?_forward {α State : Type} (π : Equiv.Perm State)
    (f : α → State) (pred : State → Bool) (xs : List α) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (evalPerm π q))
        (xs.findM? fun x =>
          pred <$> ProbOracleComp.query (spec := PermOracleSpec State) (PermQuery.forward (f x))) =
      PMF.pure (xs.find? fun x => pred (π (f x))) := by
  rw [List.findM?_eq_findSomeM?]
  induction xs with
  | nil => simp [List.findSomeM?_nil, interp_norm, pmf_norm]
  | cons x xs ih =>
    rw [List.findSomeM?_cons, List.find?_cons]
    simp only [interp_norm, pmf_norm, evalPerm_forward]
    cases pred (π (f x)) <;> simp only [↓reduceIte, Bool.false_eq_true, interp_norm, pmf_norm, ih]

/-- Forward-query exhaustion hiding distinguisher scanning `rs : List Opening` via `List.findM?`
under fixed message `m₀`: stops at the first `r ∈ rs` whose digest matches `c` (`true`) and
otherwise returns `false`. May repeat entries in `rs` and makes at most `rs.length` forward
queries. -/
@[expose] def hidingExhaustOpeningAttack {Msg Opening Digest Tail State : Type}
    [DecidableEq Digest] (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg)
    (rs : List Opening) : Digest → ProbOracleComp (PermOracleSpec State) Bool := fun c =>
  Option.isSome <$> rs.findM? fun r =>
    (fun y => decide ((spec.stateEquiv y).1 = c)) <$>
      ProbOracleComp.query (spec := PermOracleSpec State) (PermQuery.forward (spec.encode m₀ r))

/-- `hidingExhaustOpeningAttack` makes at most `rs.length` forward queries (an upper bound even
when `rs` contains duplicate openings or the scan stops early). -/
theorem hidingWithinQueries_hidingExhaustOpeningAttack
    {Msg Opening Digest Tail State : Type} [DecidableEq Digest]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (rs : List Opening)
    (n : ℕ) :
    HidingWithinQueries n rs.length (hidingExhaustOpeningAttack spec m₀ rs) :=
  fun _ => by
    simpa [hidingExhaustOpeningAttack, ProbOracleComp.IsQueryBounded] using
      OracleComp.IsCostBounded.findM? (xs := rs) (n := 1) fun r _ =>
        (isCostBounded_map_iff _ _ 1).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- Under the coverage hypothesis `∀ r : Opening, r ∈ rs` (`rs` may contain duplicate entries),
`Subsingleton Tail`, and disjoint ranges for fixed messages `m₀, m₁`,
`hidingExhaustOpeningAttack` achieves exact `Game.advantage = 1` using at most `rs.length` forward
queries. -/
theorem advantage_hidingExhaustOpeningAttack
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype State] [DecidableEq State] [DecidableEq Digest] [Subsingleton Tail]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (rs : List Opening)
    (hcover : ∀ r : Opening, r ∈ rs)
    (hdisj : ∀ r₀ r₁ : Opening, spec.encode m₀ r₀ ≠ spec.encode m₁ r₁) :
    Game.advantage (permComHidingWorld spec m₀ (hidingExhaustOpeningAttack spec m₀ rs))
      (permComHidingWorld spec m₁ (hidingExhaustOpeningAttack spec m₀ rs)) = 1 := by
  have hworld (m : Msg) (b : Bool)
      (hb : ∀ (π : Equiv.Perm State) (r : Opening),
        (rs.find? fun r' => decide ((spec.stateEquiv (π (spec.encode m₀ r'))).1 =
          (spec.stateEquiv (π (spec.encode m r))).1)).isSome = b) :
      permComHidingWorld spec m (hidingExhaustOpeningAttack spec m₀ rs) = PMF.pure b := by
    simp [permComHidingWorld, hidingExhaustOpeningAttack, interp_norm, pmf_norm,
      interpret_findM?_forward, hb, PMF.bind_const]
  rw [hworld m₀ true fun _ r => List.find?_isSome.mpr ⟨r, hcover r, decide_eq_true rfl⟩,
    hworld m₁ false fun π r => Option.isSome_eq_false_iff.mpr <| Option.isNone_iff_eq_none.mpr <|
      List.find?_eq_none.mpr fun r' _ hd => hdisj r' r <| π.injective <|
        spec.stateEquiv.injective <| Prod.ext (of_decide_eq_true hd) (Subsingleton.elim _ _),
    Game.advantage_pure_of_ne Bool.false_ne_true.symm]

/-- `1`-inverse-query target-preimage attack querying `inverse (stateEquiv.symm (cStar, t₀))`. -/
@[expose] def targetPreimageInverseAttack {Digest Tail State : Type}
    (stateEquiv : State ≃ Digest × Tail) (t₀ : Tail) (cStar : Digest) :
    ProbOracleComp (PermOracleSpec State) State :=
  ProbOracleComp.query (spec := PermOracleSpec State)
    (PermQuery.inverse (stateEquiv.symm (cStar, t₀)))

/-- `targetPreimageInverseAttack` uses `(0, 1)` queries (`0` forward, `1` inverse). -/
theorem targetPreimageWithinQueries_inverseAttack {Digest Tail State : Type}
    (stateEquiv : State ≃ Digest × Tail) (t₀ : Tail) (cStar : Digest) (n : ℕ) :
    TargetPreimageWithinQueries n (0, 1)
      (targetPreimageInverseAttack stateEquiv t₀ cStar) :=
  ⟨by simpa [targetPreimageInverseAttack, permFwdCost] using
      ProbOracleComp.isCostBounded_query (spec := PermOracleSpec State) (permFwdCost State) _,
   by simpa [targetPreimageInverseAttack, permInvCost] using
      ProbOracleComp.isCostBounded_query (spec := PermOracleSpec State) (permInvCost State) _⟩

/-- For arbitrary `Valid : Finset State` and fixed target `cStar`, `targetPreimageInverseAttack`
wins `permComTargetPreimageGame` with exact probability `Valid.card / |State|` in `(0, 1)`
queries. -/
theorem succProbability_targetPreimageInverseAttack
    {Digest Tail State : Type} [DecidableEq Digest] [Fintype State] [DecidableEq State]
    (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State) (t₀ : Tail) (cStar : Digest) :
    Game.succProbability (permComTargetPreimageGame stateEquiv Valid cStar
      (targetPreimageInverseAttack stateEquiv t₀ cStar)) =
      (Valid.card : ℝ≥0) / (Fintype.card State : ℝ≥0) := by
  have : Nonempty State := ⟨stateEquiv.symm (cStar, t₀)⟩
  rw [Game.succProbability, show permComTargetPreimageGame stateEquiv Valid cStar
      (targetPreimageInverseAttack stateEquiv t₀ cStar) =
      (PMF.uniformOfFintype State).map fun x => decide (x ∈ Valid) by
    rw [← uniformPerm_map_apply_eq_uniform (stateEquiv.symm (cStar, t₀)),
      ← Probability.PMF.uniformOfFintype_map_equiv (Equiv.inv (Equiv.Perm State))]
    simp [permComTargetPreimageGame, targetPreimageInverseAttack, interp_norm, pmf_norm, PMF.map],
    Probability.PMF.map_decide_apply_true, show {x : State | x ∈ Valid} = ↑Valid from rfl,
    Probability.PMF.toOuterMeasure_uniformOfFintype]
  simp [ENNReal.toNNReal_inv, div_eq_mul_inv]

/-- For fixed target `cStar` and `x₀ ∈ Valid`, the zero-query guess `pure x₀` succeeds in
`permComTargetPreimageGame` with exact probability `|Tail| / |State|`. -/
theorem succProbability_targetPreimage_pure
    {Digest Tail State : Type} [Fintype Tail] [DecidableEq Digest]
    [Fintype State] [DecidableEq State]
    (stateEquiv : State ≃ Digest × Tail) {Valid : Finset State} {x₀ : State} (hx₀ : x₀ ∈ Valid)
    (cStar : Digest) :
    Game.succProbability (permComTargetPreimageGame stateEquiv Valid cStar (pure x₀)) =
      (Fintype.card Tail : ℝ≥0) / (Fintype.card State : ℝ≥0) := by
  have : Nonempty State := ⟨x₀⟩
  rw [Game.succProbability, show permComTargetPreimageGame stateEquiv Valid cStar (pure x₀) =
      (PMF.uniformOfFintype State).map fun y => decide ((stateEquiv y).1 = cStar) by
    rw [← uniformPerm_map_apply_eq_uniform x₀]
    simp [permComTargetPreimageGame, interp_norm, pmf_norm, hx₀, PMF.map],
    Probability.PMF.map_decide_apply_true, Probability.PMF.toOuterMeasure_uniformOfFintype]
  simp [card_digest_fiber, ENNReal.toNNReal_inv, div_eq_mul_inv]

/-- Forward-query exhaustion target-preimage attack scanning `xs : List State` via `List.findM?`:
queries `forward x` along `xs`, stops at the first `x ∈ xs` hitting fixed target digest `cStar`,
and returns `fallback` if none match. `xs` may repeat entries, so the attack issues at most
`(xs.length, 0)` forward/inverse queries. -/
@[expose] def targetPreimageExhaustForwardAttack {Digest Tail State : Type} [DecidableEq Digest]
    (stateEquiv : State ≃ Digest × Tail) (cStar : Digest) (fallback : State)
    (xs : List State) : ProbOracleComp (PermOracleSpec State) State :=
  (·.getD fallback) <$> xs.findM? fun x =>
    (fun y => decide ((stateEquiv y).1 = cStar)) <$>
      ProbOracleComp.query (spec := PermOracleSpec State) (PermQuery.forward x)

/-- `targetPreimageExhaustForwardAttack` makes at most `(xs.length, 0)` forward/inverse queries
(an upper bound even when `xs` contains duplicates or a hit short-circuits early). -/
theorem targetPreimageWithinQueries_exhaustForwardAttack
    {Digest Tail State : Type} [DecidableEq Digest]
    (stateEquiv : State ≃ Digest × Tail) (cStar : Digest) (fallback : State) (xs : List State)
    (n : ℕ) :
    TargetPreimageWithinQueries n (xs.length, 0)
      (targetPreimageExhaustForwardAttack stateEquiv cStar fallback xs) :=
  ⟨by simpa [targetPreimageExhaustForwardAttack, permFwdCost] using
      OracleComp.IsCostBounded.findM? (xs := xs) (n := 1) fun x _ =>
        (isCostBounded_map_iff _ _ 1).mpr
          (ProbOracleComp.isCostBounded_query (permFwdCost State) (.forward x)),
   by simpa [targetPreimageExhaustForwardAttack, permInvCost] using
      OracleComp.IsCostBounded.findM? (xs := xs) (n := 0) fun x _ =>
        (isCostBounded_map_iff _ _ 0).mpr
          (ProbOracleComp.isCostBounded_query (permInvCost State) (.forward x))⟩

/-- Under the coverage hypothesis `∀ x : State, x ∈ xs` (`xs` may repeat entries) and
`Valid = Finset.univ`, `targetPreimageExhaustForwardAttack` finds a preimage of fixed target `cStar`
with exact probability `1` using at most `xs.length` forward queries and `0` inverse queries. -/
theorem succProbability_targetPreimageExhaustForwardAttack
    {Digest Tail State : Type} [DecidableEq Digest] [Fintype State] [DecidableEq State]
    (stateEquiv : State ≃ Digest × Tail) (cStar : Digest)
    (fallback : State) (xs : List State) (hcover : ∀ x : State, x ∈ xs) :
    Game.succProbability (permComTargetPreimageGame stateEquiv Finset.univ cStar
      (targetPreimageExhaustForwardAttack stateEquiv cStar fallback xs)) = 1 := by
  refine Game.succProbability_bind_eq_of_support _ fun π _ => Game.succProbability_eq_one_iff.mpr ?_
  simp only [targetPreimageExhaustForwardAttack, interp_norm, pmf_norm, interpret_findM?_forward]
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp <|
    List.find?_isSome (p := fun x => decide ((stateEquiv (π x)).1 = cStar)).mpr
      ⟨π.symm (stateEquiv.symm (cStar, (stateEquiv fallback).2)), hcover _, by simp⟩
  simp [hz, List.find?_some hz]

end Cslib.Crypto.Protocols.Commitment.IdealPerm
