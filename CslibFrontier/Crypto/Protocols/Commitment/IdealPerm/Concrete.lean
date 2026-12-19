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
import CslibFrontier.Languages.Probabilistic.Traverse.FindM
import CslibFrontier.Probability.PMF.EventCalculus
import Cslib.Foundations.Control.Monad.IsMonadHom.List
import CslibFrontier.Tactic.UniformRelabel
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
  have hle_fwd : ∀ req : PermQuery State, permFwdCost State req ≤ 1 := by
    rintro (x | y) <;> simp [permFwdCost]
  have hle_inv : ∀ req : PermQuery State, permInvCost State req ≤ 1 := by
    rintro (x | y) <;> simp [permInvCost]
  have hf : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost State)) A Q :=
    hQ.of_le fun | .inl _ => le_rfl | .inr req => hle_fwd req
  have hi : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost State)) A Q :=
    hQ.of_le fun | .inl _ => le_rfl | .inr req => hle_inv req
  exact ⟨hf.mono hfwd, hi.mono hinv⟩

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

/-- When `qFwd + qInv + 1 < stateCard`, `permComTargetPreimage_succProbability_le` yields the direct
nonnegative real (`ℝ≥0`) ratio bound. -/
private theorem succProbability_permComTargetPreimage_le_ratio
    {Digest Tail State : Type}
    [Fintype Tail] [DecidableEq Digest] [Fintype State] [DecidableEq State] [Nonempty State]
    (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State) (cStar : Digest)
    (A : ProbOracleComp (PermOracleSpec State) State) {qFwd qInv : ℕ}
    (hfwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost State)) A qFwd)
    (hinv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost State)) A qInv)
    (hlt : qFwd + qInv + 1 < Fintype.card State) :
    Game.succProbability (permComTargetPreimageGame stateEquiv Valid cStar A) ≤
      (((qFwd + 1 : ℕ) : ℝ≥0) * (Fintype.card Tail : ℝ≥0) +
          (qInv : ℝ≥0) * (Valid.card : ℝ≥0)) /
        ((Fintype.card State - (qFwd + qInv + 1) : ℕ) : ℝ≥0) := by
  have h := permComTargetPreimage_succProbability_le stateEquiv Valid cStar A hfwd hinv
  have hden : ((Fintype.card State - (qFwd + qInv + 1) : ℕ) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hlt).ne'
  rw [← ENNReal.coe_le_coe]
  refine h.trans_eq ?_
  rw [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_inv hden]
  push_cast
  rfl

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
    exact le_min (Game.succProbability_le_one _)
      (succProbability_permComTargetPreimage_le_ratio stateEquiv Valid cStar A hfwd hinv hlt)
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

private theorem inv_sub_le_two_mul_inv {a b : ℕ} (hle : b ≤ a / 2) (hpos : 0 < a) :
    ((a - b : ℕ) : ℝ≥0)⁻¹ ≤ 2 * (a : ℝ≥0)⁻¹ := by
  have hlt : b < a := lt_of_le_of_lt hle (Nat.div_lt_self hpos (by norm_num))
  have hden_pos : (0 : ℝ≥0) < ((a - b : ℕ) : ℝ≥0) := by exact_mod_cast Nat.sub_pos_of_lt hlt
  have ha_pos : (0 : ℝ≥0) < (a : ℝ≥0) := by exact_mod_cast hpos
  have hge : (a : ℝ≥0) ≤ ((a - b : ℕ) : ℝ≥0) * 2 := by
    have hnat : a ≤ (a - b) * 2 := by omega
    exact_mod_cast hnat
  calc ((a - b : ℕ) : ℝ≥0)⁻¹
      = 1 * ((a - b : ℕ) : ℝ≥0)⁻¹ := (one_mul _).symm
    _ = ((a : ℝ≥0) * (a : ℝ≥0)⁻¹) * ((a - b : ℕ) : ℝ≥0)⁻¹ := by
          rw [mul_inv_cancel₀ ha_pos.ne']
    _ ≤ ((((a - b : ℕ) : ℝ≥0) * 2) * (a : ℝ≥0)⁻¹) * ((a - b : ℕ) : ℝ≥0)⁻¹ := by
          gcongr
    _ = 2 * (a : ℝ≥0)⁻¹ := by
          field_simp [ha_pos.ne', hden_pos.ne']

private theorem targetPreimageBound_le_two_mul
    {tailCard validCard stateCard qFwd qInv : ℕ}
    (hle : qFwd + qInv + 1 ≤ stateCard / 2) (hpos : 0 < stateCard) :
    targetPreimageBound tailCard validCard stateCard qFwd qInv ≤
      2 * (((qFwd + 1 : ℕ) : ℝ≥0) * (tailCard : ℝ≥0) + (qInv : ℝ≥0) * (validCard : ℝ≥0)) *
        (stateCard : ℝ≥0)⁻¹ := by
  have hlt : qFwd + qInv + 1 < stateCard := lt_of_le_of_lt hle (Nat.div_lt_self hpos (by norm_num))
  have hinv_le := inv_sub_le_two_mul_inv hle hpos
  simp only [targetPreimageBound, hlt, ↓reduceIte]
  refine (min_le_right _ _).trans ?_
  rw [div_eq_mul_inv]
  calc (((qFwd + 1 : ℕ) : ℝ≥0) * (tailCard : ℝ≥0) + (qInv : ℝ≥0) * (validCard : ℝ≥0)) *
        ((stateCard - (qFwd + qInv + 1) : ℕ) : ℝ≥0)⁻¹
      ≤ (((qFwd + 1 : ℕ) : ℝ≥0) * (tailCard : ℝ≥0) + (qInv : ℝ≥0) * (validCard : ℝ≥0)) *
          (2 * (stateCard : ℝ≥0)⁻¹) := mul_le_mul_of_nonneg_left hinv_le zero_le
    _ = 2 * (((qFwd + 1 : ℕ) : ℝ≥0) * (tailCard : ℝ≥0) + (qInv : ℝ≥0) * (validCard : ℝ≥0)) *
          (stateCard : ℝ≥0)⁻¹ := by ring

private theorem eventually_le_half_of_negligible_inv
    {State : ℕ → Type} [∀ n, Fintype (State n)] [∀ n, Nonempty (State n)]
    {qSum : ℕ → ℕ} (hpolySum : PolynomiallyBounded qSum)
    (hstate : Negligible fun n => (Fintype.card (State n) : ℝ≥0)⁻¹) :
    ∀ᶠ n in Filter.atTop, qSum n ≤ Fintype.card (State n) / 2 := by
  have hnegRatio : Negligible fun n => ↑(2 * qSum n) * (Fintype.card (State n) : ℝ≥0)⁻¹ := by
    negligible
  have htend : Filter.Tendsto
      (fun n => (2 : ℝ) * (qSum n : ℝ) * (Fintype.card (State n) : ℝ)⁻¹)
      Filter.atTop (nhds 0) := by
    have h0 := hnegRatio 0
    simp only [pow_zero, one_mul, Nat.cast_mul, Nat.cast_ofNat] at h0
    have h0R := NNReal.tendsto_coe.mpr h0
    simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_ofNat,
      NNReal.coe_zero] at h0R
    simpa only [mul_assoc] using h0R
  filter_upwards [htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have hpos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlt' : (2 * (qSum n : ℝ)) < (1 / 2 : ℝ) * (Fintype.card (State n) : ℝ) := by
    rw [← mul_inv_lt_iff₀ hpos]
    simpa using hn
  have hltNat : 4 * qSum n < Fintype.card (State n) := by
    have hreal : ((4 * qSum n : ℕ) : ℝ) < (Fintype.card (State n) : ℝ) := by
      calc ((4 * qSum n : ℕ) : ℝ) = 2 * (2 * (qSum n : ℝ)) := by
            push_cast
            ring
        _ < 2 * ((1 / 2 : ℝ) * (Fintype.card (State n) : ℝ)) :=
            mul_lt_mul_of_pos_left hlt' (by norm_num)
        _ = (Fintype.card (State n) : ℝ) := by ring
    exact_mod_cast hreal
  omega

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
  have hstate : Negligible fun n => (Fintype.card (State n) : ℝ≥0)⁻¹ := by
    refine negligible_of_le htail fun n => ?_
    have : Nonempty (Tail n) := ⟨(stateEquiv n (Classical.arbitrary (State n))).2⟩
    have h1 : (1 : ℝ≥0) ≤ (Fintype.card (Tail n) : ℝ≥0) := by exact_mod_cast Fintype.card_pos
    rw [← one_div]
    exact div_le_div_of_nonneg_right h1 zero_le
  refine ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
    (permComTargetPreimage_succWithin_family stateEquiv Valid cStar)).indistinguishable
      (fun r => PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
      hsched fun r ⟨hfwd, hinv⟩ => ?_
  have heventuallyHalf := eventually_le_half_of_negligible_inv ((hfwd.add hinv).add (.const 1))
    hstate
  clear hstate
  negligible eventually (by
    filter_upwards [heventuallyHalf] with n hn
    simpa only [mul_add, add_mul, mul_assoc] using
      targetPreimageBound_le_two_mul hn Fintype.card_pos)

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
    HidingWithinQueries n 1 (hidingZeroOpeningAttack spec m₀ r₀) := by
  intro c
  unfold hidingZeroOpeningAttack
  change ProbOracleComp.IsQueryBounded
    (ProbOracleComp.query (spec := PermOracleSpec State)
      (PermQuery.forward (spec.encode m₀ r₀)) >>= fun y =>
        pure (decide ((spec.stateEquiv y).1 = c))) (1 + 0)
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => IsCostBounded.pure _ 0

/-- Under `Subsingleton Opening`, `hidingZeroOpeningAttack` accepts `m₀` with probability `1`. -/
private theorem permComHidingWorld_m0_hidingZeroOpeningAttack
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype State] [DecidableEq State] [DecidableEq Digest] [Subsingleton Opening]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (r₀ : Opening) :
    permComHidingWorld spec m₀ (hidingZeroOpeningAttack spec m₀ r₀) = PMF.pure true := by
  unfold permComHidingWorld hidingZeroOpeningAttack
  simp only [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind,
    OracleComp.interpret_pure]
  have hr : ∀ r : Opening, r = r₀ := fun r => Subsingleton.elim r r₀
  simp [hr, PMF.bind_const]

/-- By `RandomPermutation.uniform_interpret_eq_lazy` on the `2`-query forward program querying
`x₀` then `x₁ ≠ x₀`, the exact digest collision probability is `(|Tail| - 1) / (|State| - 1)`. -/
private theorem perm_digest_collision_prob
    {Digest Tail State : Type} [Fintype Tail] [DecidableEq Digest]
    [Fintype State] [DecidableEq State]
    (stateEquiv : State ≃ Digest × Tail) {x₀ x₁ : State} (hne : x₀ ≠ x₁) :
    ((PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
      PMF.pure (decide ((stateEquiv (π x₀)).1 = (stateEquiv (π x₁)).1))) true =
      ((Fintype.card Tail - 1 : ℕ) : ℝ≥0∞) * ((Fintype.card State - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Nonempty State := ⟨x₀⟩
  let prog : OracleComp (PermOracleSpec State) Bool := do
    let y₀ ← OracleComp.query (spec := PermOracleSpec State) (.forward x₀)
    let y₁ ← OracleComp.query (spec := PermOracleSpec State) (.forward x₁)
    return decide ((stateEquiv y₀).1 = (stateEquiv y₁).1)
  have hlhs :
      ((PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
        PMF.pure (decide ((stateEquiv (π x₀)).1 = (stateEquiv (π x₁)).1))) =
        (do
          let π ← PMF.uniformOfFintype (Equiv.Perm State)
          OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) prog) := by
    simp [prog, Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind,
      OracleComp.interpret_query, evalPerm_forward]
  have h1lt : 1 < Fintype.card State := Fintype.one_lt_card_iff.mpr ⟨x₀, x₁, hne⟩
  have hunused1 (y₀ : State) : unusedRange [(x₀, y₀)] = Finset.univ.erase y₀ := by
    ext y; by_cases hy : y = y₀ <;> simp [unusedRange, invLookup, hy]
  have hne0 : (freshAnswers ([] : Cache State) (.forward x₀)).Nonempty := by
    simp only [freshAnswers_nil, Finset.univ_nonempty]
  have hne1 (y₀ : State) : (freshAnswers [(x₀, y₀)] (.forward x₁)).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [freshAnswers, hunused1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hstep1 (y₀ : State) :
      ((answer (.forward x₁) [(x₀, y₀)]).bind fun res =>
        PMF.pure (decide ((stateEquiv y₀).1 = (stateEquiv res.1).1))) true =
        ((Fintype.card Tail - 1 : ℕ) : ℝ≥0∞) *
          ((Fintype.card State - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hmiss : cachedAnswer [(x₀, y₀)] (.forward x₁) = none := by
      simp [cachedAnswer, hne.symm]
    rw [answer_of_cachedAnswer_eq_none hmiss (hne1 y₀), PMF.bind_map, Function.comp_def]
    change ((PMF.uniformOfFinset (freshAnswers [(x₀, y₀)] (.forward x₁)) (hne1 y₀)).map
      fun y₁ => decide ((stateEquiv y₀).1 = (stateEquiv y₁).1)) true = _
    rw [Probability.PMF.map_apply_eq_toOuterMeasure,
      Probability.PMF.toOuterMeasure_uniformOfFinset]
    rw [freshAnswers, hunused1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hfilt :
        (Finset.univ.erase y₀).filter (· ∈ {y₁ | decide ((stateEquiv y₀).1 =
            (stateEquiv y₁).1) = true}) =
          (Finset.univ.filter fun y₁ : State => (stateEquiv y₁).1 = (stateEquiv y₀).1).erase
            y₀ := by
      ext y₁; simp [Finset.mem_erase, and_comm, eq_comm]
    rw [hfilt, Finset.card_erase_of_mem (by simp), card_digest_fiber]
  rw [hlhs, uniform_interpret_eq_lazy prog]
  simp only [prog, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
    Probability.PMF.monad_bind_eq_bind, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
  rw [answer_of_cachedAnswer_eq_none (by rfl : cachedAnswer ([] : Cache State) (.forward x₀) = none)
      hne0]
  simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind,
    PermQuery.toCacheEntry_forward]
  rw [PMF.bind_apply]
  simp_rw [hstep1]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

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
  have h1lt : 1 < Fintype.card State :=
    Fintype.one_lt_card_iff.mpr ⟨spec.encode m₀ r₀, spec.encode m₁ r₀, hne⟩
  have hle_card : Fintype.card Tail ≤ Fintype.card State := by
    have : Nonempty Digest := ⟨(spec.stateEquiv (spec.encode m₀ r₀)).1⟩
    have : Fintype Digest := digestFintypeOfStateEquiv spec.stateEquiv
    calc Fintype.card Tail ≤ Fintype.card Digest * Fintype.card Tail :=
          Nat.le_mul_of_pos_left _ Fintype.card_pos
      _ = Fintype.card State := (Fintype.card_congr spec.stateEquiv).trans (Fintype.card_prod _ _)
        |>.symm
  rw [permComHidingWorld_m0_hidingZeroOpeningAttack spec m₀ r₀, ← NNReal.coe_inj,
    Game.coe_advantage_pure_true_left]
  have hm1_eq : permComHidingWorld spec m₁ (hidingZeroOpeningAttack spec m₀ r₀) =
      (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
        PMF.pure (decide ((spec.stateEquiv (π (spec.encode m₀ r₀))).1 =
          (spec.stateEquiv (π (spec.encode m₁ r₀))).1)) := by
    unfold permComHidingWorld hidingZeroOpeningAttack
    simp only [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind,
      OracleComp.interpret_pure]
    congr 1 with π
    have hr : ∀ r : Opening, r = r₀ := fun r => Subsingleton.elim r r₀
    simp [hr, PMF.bind_const]
  have hprob : (permComHidingWorld spec m₁ (hidingZeroOpeningAttack spec m₀ r₀) true).toReal =
      ((Fintype.card Tail - 1 : ℕ) : ℝ) / ((Fintype.card State - 1 : ℕ) : ℝ) := by
    rw [hm1_eq, perm_digest_collision_prob spec.stateEquiv hne, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
  have hle_div :
      ((Fintype.card Tail - 1 : ℕ) : ℝ≥0) / ((Fintype.card State - 1 : ℕ) : ℝ≥0) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ zero_le
    exact_mod_cast Nat.sub_le_sub_right hle_card 1
  rw [hprob, NNReal.coe_sub hle_div, NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_natCast]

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
  have : Nonempty Digest := ⟨(spec.stateEquiv (spec.encode m₀ r₀)).1⟩
  have : Nonempty Tail := ⟨(spec.stateEquiv (spec.encode m₀ r₀)).2⟩
  have h1lt : 1 < Fintype.card State :=
    Fintype.one_lt_card_iff.mpr ⟨spec.encode m₀ r₀, spec.encode m₁ r₀, hne⟩
  have hcardS : Fintype.card State = Fintype.card Digest * Fintype.card Tail :=
    (Fintype.card_congr spec.stateEquiv).trans (Fintype.card_prod _ _)
  have hmul : (Fintype.card Tail - 1) * Fintype.card Digest ≤ Fintype.card State - 1 := by
    have hD : 1 ≤ Fintype.card Digest := Fintype.card_pos
    have hT : 1 ≤ Fintype.card Tail := Fintype.card_pos
    rw [Nat.sub_mul, one_mul, mul_comm (Fintype.card Tail), ← hcardS]
    omega
  rw [advantage_hidingZeroOpeningAttack spec r₀ hne]
  refine tsub_le_tsub_left ?_ 1
  rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < Fintype.card State - 1)), mul_comm,
    ← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast (Fintype.card_pos (α := Digest)))]
  exact_mod_cast hmul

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
    HidingWithinQueries n 1 (hidingZeroTailAttack spec m₀ t₀) := by
  intro c
  unfold hidingZeroTailAttack
  change ProbOracleComp.IsQueryBounded
    (ProbOracleComp.query (spec := PermOracleSpec State)
      (PermQuery.inverse (spec.stateEquiv.symm (c, t₀))) >>= fun x =>
        pure (decide (∃ r : Opening, spec.encode m₀ r = x))) (1 + 0)
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => IsCostBounded.pure _ 0

/-- Under `Subsingleton Tail` and disjoint `encode m₀` / `encode m₁` ranges, `hidingZeroTailAttack`
achieves exact `Game.advantage = 1` regardless of `|Opening|`. -/
theorem advantage_hidingZeroTailAttack
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype State] [DecidableEq State] [Subsingleton Tail]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (t₀ : Tail)
    (hdisj : ∀ r₀ r₁ : Opening, spec.encode m₀ r₀ ≠ spec.encode m₁ r₁) :
    Game.advantage (permComHidingWorld spec m₀ (hidingZeroTailAttack spec m₀ t₀))
      (permComHidingWorld spec m₁ (hidingZeroTailAttack spec m₀ t₀)) = 1 := by
  have ht : ∀ y : State, spec.stateEquiv.symm ((spec.stateEquiv y).1, t₀) = y := fun y => by
    conv_rhs => rw [← spec.stateEquiv.symm_apply_apply y]
    exact congrArg spec.stateEquiv.symm (Prod.ext rfl (Subsingleton.elim _ _))
  have hm0 : permComHidingWorld spec m₀ (hidingZeroTailAttack spec m₀ t₀) = PMF.pure true := by
    unfold permComHidingWorld hidingZeroTailAttack
    simp only [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind,
      OracleComp.interpret_pure]
    simp [ht, PMF.bind_const]
  have hm1 : permComHidingWorld spec m₁ (hidingZeroTailAttack spec m₀ t₀) = PMF.pure false := by
    unfold permComHidingWorld hidingZeroTailAttack
    simp only [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind,
      OracleComp.interpret_pure]
    simp [ht, hdisj, PMF.bind_const]
  rw [hm0, hm1, Game.advantage_pure_of_ne Bool.false_ne_true.symm]

/-- Short-circuiting forward scan over `xs : List α`, querying `forward (f x)` until `pred y`
succeeds. Deterministic evaluation reduces `List.findM?` to `List.find?`. -/
private theorem interpret_findM?_forward {α State : Type} (π : Equiv.Perm State)
    (f : α → State) (pred : State → Bool) (xs : List α) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (evalPerm π q))
        (xs.findM? fun x =>
          pred <$> ProbOracleComp.query (spec := PermOracleSpec State) (PermQuery.forward (f x))) =
      PMF.pure (xs.find? fun x => pred (π (f x))) := by
  have hhom :
      IsMonadHom (OracleComp (PermOracleSpec State)) (ProbOracleComp (PermOracleSpec State))
        (fun {γ} => OracleComp.liftRight (spec₁ := unifSpec) (α := γ)) :=
    .mk' OracleComp.liftRight_pure OracleComp.liftRight_bind
  have hlift :
      (xs.findM? fun x =>
          pred <$> ProbOracleComp.query (spec := PermOracleSpec State) (PermQuery.forward (f x))) =
        OracleComp.liftRight (spec₁ := unifSpec)
          (xs.findM? fun x => pred <$>
            OracleComp.query (spec := PermOracleSpec State) (PermQuery.forward (f x))) := by
    rw [hhom.map_listFindM?]
    simp only [Function.comp_def, OracleComp.liftRight_map, OracleComp.liftRight_query]
    rfl
  rw [hlift, OracleComp.interpret_sumHandler_liftRight, ← OracleComp.evalWith_eq_interpret,
    OracleComp.evalWith_pure_oracle, OracleComp.evalPure_findM?]
  simp [evalPerm_forward]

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
    HidingWithinQueries n rs.length (hidingExhaustOpeningAttack spec m₀ rs) := by
  intro c
  rw [hidingExhaustOpeningAttack, ProbOracleComp.IsQueryBounded, isCostBounded_map_iff]
  simpa using OracleComp.IsCostBounded.findM? (xs := rs) (n := 1) fun r _ =>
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
  have hm0 :
      permComHidingWorld spec m₀ (hidingExhaustOpeningAttack spec m₀ rs) = PMF.pure true := by
    unfold permComHidingWorld hidingExhaustOpeningAttack
    simp_rw [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_map,
      interpret_findM?_forward, ← Probability.PMF.monad_pure_eq_pure, map_pure,
      Probability.PMF.monad_pure_eq_pure]
    have htrue : ∀ (π : Equiv.Perm State) (r : Opening),
        (rs.find? fun r' => decide ((spec.stateEquiv (π (spec.encode m₀ r'))).1 =
          (spec.stateEquiv (π (spec.encode m₀ r))).1)).isSome = true :=
      fun π r => List.find?_isSome.mpr ⟨r, hcover r, decide_eq_true rfl⟩
    simp [htrue, PMF.bind_const]
  have hm1 :
      permComHidingWorld spec m₁ (hidingExhaustOpeningAttack spec m₀ rs) = PMF.pure false := by
    unfold permComHidingWorld hidingExhaustOpeningAttack
    simp_rw [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_map,
      interpret_findM?_forward, ← Probability.PMF.monad_pure_eq_pure, map_pure,
      Probability.PMF.monad_pure_eq_pure]
    have hfalse : ∀ (π : Equiv.Perm State) (r : Opening),
        (rs.find? fun r' => decide ((spec.stateEquiv (π (spec.encode m₀ r'))).1 =
          (spec.stateEquiv (π (spec.encode m₁ r))).1)).isSome = false := by
      intro π r
      rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, List.find?_eq_none]
      intro r' _ hd
      rw [decide_eq_true_eq] at hd
      have hpair : spec.stateEquiv (π (spec.encode m₀ r')) =
          spec.stateEquiv (π (spec.encode m₁ r)) := Prod.ext hd (Subsingleton.elim _ _)
      exact hdisj r' r (π.injective (spec.stateEquiv.injective hpair))
    simp [hfalse, PMF.bind_const]
  rw [hm0, hm1, Game.advantage_pure_of_ne Bool.false_ne_true.symm]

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
      (targetPreimageInverseAttack stateEquiv t₀ cStar) := by
  refine ⟨?_, ?_⟩
  · simpa [targetPreimageInverseAttack, permFwdCost] using
      ProbOracleComp.isCostBounded_query (spec := PermOracleSpec State) (permFwdCost State)
        (PermQuery.inverse (stateEquiv.symm (cStar, t₀)))
  · simpa [targetPreimageInverseAttack, permInvCost] using
      ProbOracleComp.isCostBounded_query (spec := PermOracleSpec State) (permInvCost State)
        (PermQuery.inverse (stateEquiv.symm (cStar, t₀)))

/-- Uniform random inverse-permutation evaluation at a fixed `y₀` is uniform on `State`. -/
private theorem uniformPerm_map_symm_apply_eq_uniform {State : Type}
    [Fintype State] [DecidableEq State] [Nonempty State] (y₀ : State) :
    (PMF.uniformOfFintype (Equiv.Perm State)).map (fun π => π.symm y₀) =
      PMF.uniformOfFintype State := by
  let symmEquiv : Equiv.Perm State ≃ Equiv.Perm State :=
    ⟨Equiv.symm, Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩
  rw [← uniformPerm_map_apply_eq_uniform y₀]
  relabel_uniform symmEquiv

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
  have heq : permComTargetPreimageGame stateEquiv Valid cStar
      (targetPreimageInverseAttack stateEquiv t₀ cStar) =
      (PMF.uniformOfFintype State).map (fun x => decide (x ∈ Valid)) := by
    have h0 : permComTargetPreimageGame stateEquiv Valid cStar
        (targetPreimageInverseAttack stateEquiv t₀ cStar) =
        ((PMF.uniformOfFintype (Equiv.Perm State)).map
          (fun π => π.symm (stateEquiv.symm (cStar, t₀)))).map
          (fun x => decide (x ∈ Valid)) := by
      unfold permComTargetPreimageGame targetPreimageInverseAttack
      simp [Probability.PMF.monad_bind_eq_bind, evalPerm_inverse, Equiv.apply_symm_apply,
        PMF.map, Function.comp_def]
    rw [h0, uniformPerm_map_symm_apply_eq_uniform]
  rw [heq, Game.succProbability, Probability.PMF.map_decide_apply_true,
    show {x : State | x ∈ Valid} = ↑Valid from rfl,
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
  have : Nonempty Digest := ⟨(stateEquiv x₀).1⟩
  have : Nonempty Tail := ⟨(stateEquiv x₀).2⟩
  let : Fintype Digest := digestFintypeOfStateEquiv stateEquiv
  have heq : permComTargetPreimageGame stateEquiv Valid cStar (pure x₀) =
      (PMF.uniformOfFintype Digest).map (fun d => decide (d = cStar)) := by
    have h0 : permComTargetPreimageGame stateEquiv Valid cStar (pure x₀) =
        ((PMF.uniformOfFintype (Equiv.Perm State)).map (fun π => π x₀)).map
          (fun y => decide ((stateEquiv y).1 = cStar)) := by
      unfold permComTargetPreimageGame
      simp [Probability.PMF.monad_bind_eq_bind, hx₀, PMF.map, Function.comp_def]
    rw [h0, uniformPerm_map_apply_eq_uniform]
    rw [← PMF.uniformOfFintype_prod_map_fst (α := Digest) (β := Tail), PMF.map_comp]
    relabel_uniform stateEquiv
  rw [heq, Game.succProbability, PMF.map_apply, tsum_fintype]
  simp only [eq_comm (a := true), decide_eq_true_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, PMF.uniformOfFintype_apply]
  have hcardS : Fintype.card State = Fintype.card Digest * Fintype.card Tail :=
    (Fintype.card_congr stateEquiv).trans (Fintype.card_prod Digest Tail)
  have hposD : (Fintype.card Digest : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hposT : (Fintype.card Tail : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, hcardS, Nat.cast_mul]
  field_simp [hposD, hposT]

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
      (targetPreimageExhaustForwardAttack stateEquiv cStar fallback xs) := by
  rw [TargetPreimageWithinQueries, targetPreimageExhaustForwardAttack,
    isCostBounded_map_iff, isCostBounded_map_iff]
  refine ⟨?_, ?_⟩
  · simpa [permFwdCost] using OracleComp.IsCostBounded.findM? (xs := xs) (n := 1) fun x _ =>
      (isCostBounded_map_iff _ _ 1).mpr (by
        simpa [permFwdCost] using ProbOracleComp.isCostBounded_query
          (spec := PermOracleSpec State) (permFwdCost State) (PermQuery.forward x))
  · simpa [permInvCost] using OracleComp.IsCostBounded.findM? (xs := xs) (n := 0) fun x _ =>
      (isCostBounded_map_iff _ _ 0).mpr (by
        simpa [permInvCost] using ProbOracleComp.isCostBounded_query
          (spec := PermOracleSpec State) (permInvCost State) (PermQuery.forward x))

/-- Under the coverage hypothesis `∀ x : State, x ∈ xs` (`xs` may repeat entries) and
`Valid = Finset.univ`, `targetPreimageExhaustForwardAttack` finds a preimage of fixed target `cStar`
with exact probability `1` using at most `xs.length` forward queries and `0` inverse queries. -/
theorem succProbability_targetPreimageExhaustForwardAttack
    {Digest Tail State : Type} [DecidableEq Digest] [Fintype State] [DecidableEq State]
    (stateEquiv : State ≃ Digest × Tail) (cStar : Digest)
    (fallback : State) (xs : List State) (hcover : ∀ x : State, x ∈ xs) :
    Game.succProbability (permComTargetPreimageGame stateEquiv Finset.univ cStar
      (targetPreimageExhaustForwardAttack stateEquiv cStar fallback xs)) = 1 := by
  dsimp only [permComTargetPreimageGame]
  rw [targetPreimageExhaustForwardAttack]
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
  refine Game.succProbability_bind_eq_of_support _ fun π _ => Game.succProbability_eq_one_iff.mpr ?_
  rw [OracleComp.interpret_map, interpret_findM?_forward, ← Probability.PMF.monad_pure_eq_pure,
    map_pure, Probability.PMF.monad_pure_eq_pure, PMF.pure_bind]
  have hex : (xs.find? fun x => decide ((stateEquiv (π x)).1 = cStar)).isSome :=
    List.find?_isSome.mpr
      ⟨π.symm (stateEquiv.symm (cStar, (stateEquiv fallback).2)), hcover _, by simp⟩
  rcases Option.isSome_iff_exists.mp hex with ⟨z, hz⟩
  have hhit := List.find?_some hz
  rw [decide_eq_true_eq] at hhit
  simp [hz, hhit]

end Cslib.Crypto.Protocols.Commitment.IdealPerm
