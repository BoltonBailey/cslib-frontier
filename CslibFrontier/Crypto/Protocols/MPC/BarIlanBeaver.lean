/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Crypto.Protocols.MPC.Composition
public import CslibFrontier.Crypto.Protocols.MPC.SharedMul
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Foundations.Data.Fin.NeZero
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.QueryCount.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Bar-Ilan–Beaver Multi-Party Field Inversion and Secure Field Division

This module formalizes an `MPC.Basic` field-inversion protocol step after the random-unit masking
idea of [Bar-Ilan and Beaver][BarIlanBeaver1989] (§3, Lemma 6 and its protocol, PDF page 5),
together with a consuming `MPC.Basic` secure field-division protocol built by composing inversion
with shared multiplication:

1. **Multi-Party Field Inversion (`InvOp`, `invHybridSpec`, `invWorld`, `invSchedule`,
   `invProtocol`, `invFunctionality`, `invSim`, `sum_output_invProtocol`,
   `idealJoint_eq_realJoint_invProtocol`):** an `m`-party protocol in the random-unit-mask plus
   shared-multiplication hybrid model (`invWorld`) computing additive shares of `(∑ i, x_i)⁻¹`.
   Output correctness (`sum_output_invProtocol`) holds unconditionally for all `m` and all
   `x : Fin m → F` (including zero input sum and `m = 0`), while exact joint view-and-output
   privacy (`idealJoint_eq_realJoint_invProtocol`) holds against every static coalition
   `I : Finset (Fin m)` whenever `∑ i, x i ≠ 0`.
2. **Secure Field Division Consumer (`divSchedule`, `divCoins`, `divFunctionality`, `divProtocol`,
   `divSim`, `sum_output_divProtocol`, `idealJoint_eq_realJoint_divProtocol`):** composes
   `invProtocol` on denominator shares `b_i` with `.sharedMul` on `(a_i, y_i)` in `invWorld F m`
   via `Protocol.compose` to compute additive shares of `(∑ i, a_i) / (∑ i, b_i)`, proving
   unconditional output correctness (`sum_output_divProtocol`) and exact joint privacy against every
   proper static coalition `I ≠ Finset.univ` whenever `∑ i, b_i ≠ 0`
   (`idealJoint_eq_realJoint_divProtocol`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.InvOp`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invHybridSpec`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invWorld`: hybrid oracle operations, specification,
  and memoryless world.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invSchedule`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invProtocol`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invViewOf`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invFunctionality`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invSim`: inversion protocol, view constructor,
  functionality, and static-coalition simulator.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divSchedule`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divCoins`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divFunctionality`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divProtocol`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divSim`: composed secure field-division consumer of
  `invProtocol` in `invWorld`.

## Main results

* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.isQueryBounded_invWorld_iff`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.isQueryBounded_run_invWorld`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.isQueryBounded_run_invProtocol`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.isQueryBounded_run_divProtocol`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.isQueryBounded_run_invProtocol_invWorld`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.isQueryBounded_run_divProtocol_invWorld`: closed
  uniform-sampling and oracle query budgets (`2`/`1` per oracle op, `3` for `invProtocol`, `4` for
  `divProtocol`).
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.sum_output_invProtocol`: output shares of
  `invProtocol` sum to `(∑ i, x_i)⁻¹` for every `x : Fin m → F`.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.idealJoint_eq_realJoint_invProtocol`: exact joint
  view-and-output equality between `idealJoint` and `realJoint` of `invProtocol` for every static
  coalition `I` when `∑ i, x_i ≠ 0`.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.sum_output_divProtocol`: output shares of
  `divProtocol` sum to `(∑ i, (ab i).1) / (∑ i, (ab i).2)` for every `ab : Fin m → F × F`.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.idealJoint_eq_realJoint_divProtocol`: exact joint
  view-and-output equality between `idealJoint` and `realJoint` of `divProtocol` for every proper
  static coalition `I ≠ Finset.univ` when `∑ i, (ab i).2 ≠ 0`.

## Interface lemmas

* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.outputAt_invProtocol`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.evalWith_invProtocol`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.eval_idealJoint_invSim`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.realJoint_divProtocol_eq`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.eval_idealJoint_divSim`: structural evaluation
  equations for `invProtocol`, `invSim`, `divProtocol`, and `divSim`.

## Scope

* [Bar-Ilan and Beaver's group-inversion protocol][BarIlanBeaver1989] (§3, Lemma 6, PDF page 5)
  uses left masking in an arbitrary group. The lemma bounds communication and rounds in terms of
  secret multiplication and random group-element generation. This module formalizes additive
  shares over a commutative field and two ideal oracles in the passive static model; constant-round
  fault tolerance, prefix-product protocols, and PPT efficiency certificates are out of scope.
* The paper treats private extended inversion separately in §8.2 (PDF page 8). When the input
  sum `∑ i, x_i` is zero, `invProtocol` opens `0` and every party outputs `0`, matching
  `(0 : F)⁻¹ = 0` in Lean. When `m = 0`, both sums are empty (`0`).
* `invSchedule` consists of two oracle rounds (`.sampleMask` and `.sharedMul`) followed by an
  all-to-all broadcast phase; `allToAllSchedule` expands that phase to `m²` point-to-point rounds
  including self-pairs.
* `invSim` and `divSim` are unrestricted `ProbComp` simulators under passive/semi-honest static
  corruptions. Privacy requires nonzero denominator/input sum (`∑ i, x_i ≠ 0` for `invProtocol`,
  and `∑ i, (ab i).2 ≠ 0` with `I ≠ Finset.univ` for `divProtocol`) because opening `u = 0`
  reveals zero input sum.
* No `CslibFrontierResults/` registration is claimed here.

## References

* [Judit Bar-Ilan and Donald Beaver, *Non-Cryptographic Fault-Tolerant Computing in a Constant
  Number of Rounds of Interaction*][BarIlanBeaver1989], §3, Lemma 6 and its protocol.
  PDF page numbers refer to Beaver's copy.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.BarIlanBeaver

open Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC

/-- Oracle operations for the Bar-Ilan–Beaver inversion hybrid model:
* `sampleMask`: samples uniform `r ∈ Fˣ` and returns uniform additive shares (summing to `(r : F)`
  when `m > 0`, and returning the empty tuple when `m = 0`).
* `sharedMul`: `m`-party shared multiplication returning additive shares (summing to
  `(∑ i, (q i).fst) * (∑ i, (q i).snd)` when `m > 0`). -/
inductive InvOp where
  | sampleMask
  | sharedMul
  deriving DecidableEq, Repr

/-- Hybrid oracle specification for `m`-party Bar-Ilan–Beaver inversion over `F`. -/
@[expose, reducible] def invHybridSpec (F : Type) (m : ℕ) : MultiOracleSpec where
  Op := InvOp
  arity _ := m
  Query op _ := match op with
    | .sampleMask => Unit
    | .sharedMul => F × F
  Answer _ _ := F

/-- Sample `m` uniform additive shares of a uniformly random invertible field element `r ∈ Fˣ`
(summing to `(r : F)` when `m > 0`, and returning the empty tuple when `m = 0`). -/
private noncomputable def sampleUnitMask (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) : ProbComp (Fin m → F) := do
  let r ← ProbComp.uniform Fˣ
  ProbComp.sampleAdditiveShares m (r : F)

/-- Ideal memoryless world for `invHybridSpec F m`, answering `.sampleMask` via a uniform unit
mask sharing and `.sharedMul` via `sharedMulFunctionality m`. -/
noncomputable def invWorld (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    MultiOracleWorld (invHybridSpec F m) :=
  fun op q => match op with
    | .sampleMask => sampleUnitMask F m
    | .sharedMul => sharedMulFunctionality m q

/-- Oracle query cost for `invHybridSpec F m`: `2` uniform draws per `.sampleMask` and `1` per
`.sharedMul`. -/
@[expose, reducible] def invOpCost : InvOp → ℕ
  | .sampleMask => 2
  | .sharedMul => 1

/-- Exact unit-query threshold for `invWorld F m`: `.sampleMask` requires `2 ≤ n` uniform sampling
calls and `.sharedMul` requires `1 ≤ n`. -/
theorem isQueryBounded_invWorld_iff (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (op : (invHybridSpec F m).Op)
    (q : (s : Fin ((invHybridSpec F m).arity op)) → (invHybridSpec F m).Query op s) (n : ℕ) :
    (invWorld F m op q).IsQueryBounded n ↔ invOpCost op ≤ n := by
  cases op with
  | sampleMask =>
    simp only [OracleComp.IsQueryBounded, invWorld, sampleUnitMask, invOpCost,
      ProbComp.isCostBounded_uniform_bind_iff, ProbComp.isCostBounded_sampleAdditiveShares_iff,
      forall_const]
    omega
  | sharedMul => exact ProbComp.isCostBounded_sampleAdditiveShares_iff _ m _ n

/-- Running a `ProbOracleComp (invHybridSpec F m).toOracleSpec` program with at most `c` private
uniform draws and weighted oracle budget `q` (`2` per `.sampleMask`, `1` per `.sharedMul`)
against `invWorld F m` makes at most `c + q` uniform sampling calls. -/
theorem isQueryBounded_run_invWorld {F α : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    {program : ProbOracleComp (invHybridSpec F m).toOracleSpec α} {c q : ℕ}
    (hcoin : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program c)
    (hmask : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun r => invOpCost r.1)
      program q) :
    (ProbOracleComp.run program fun r => invWorld F m r.1 r.2).IsQueryBounded (c + q) := by
  refine ((hcoin.add hmask).of_le (cost' := Sum.elim (fun _ => 1) fun r => invOpCost r.1)
    fun r => by cases r <;> simp).interpret fun
    | .inl n => ProbComp.isQueryBounded_unifFin n
    | .inr ⟨op, q⟩ => (isQueryBounded_invWorld_iff F m op q _).mpr le_rfl

private theorem isQueryBounded_run_zeroCoin_protocol_invWorld {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} {sc : Schedule m (invHybridSpec F m)}
    {In Coins Out : Fin m → Type} (proto : Protocol m (invHybridSpec F m) sc In Coins Out)
    (hcoin : ∀ coinCost i, OracleComp.IsCostBounded coinCost (proto.sampleCoins i) 0)
    (x : (i : Fin m) → In i) {q : ℕ} (hq : sc.oracleCost invOpCost = q) :
    (ProbOracleComp.run (proto.run x) fun r => invWorld F m r.1 r.2).IsQueryBounded q := by
  simpa only [Nat.zero_add] using isQueryBounded_run_invWorld (c := 0) (q := q)
    (by simpa only [Nat.mul_zero, Schedule.oracleCost_zero, Nat.add_zero] using
      proto.isCostBounded_run (fun _ => 1) (cCoin := 0) (hcoin _) x (fun _ => 0))
    (by simpa only [hq, Nat.mul_zero, Nat.zero_add] using
      proto.isCostBounded_run (fun _ => 0) (cCoin := 0) (hcoin _) x invOpCost)

/-- Schedule for `invProtocol F m`: two oracle rounds (`.sampleMask`, `.sharedMul`) followed by an
all-to-all broadcast phase in `F` (`allToAllSchedule` expands that phase to `m²` point-to-point
rounds including self-pairs). -/
@[expose, reducible] def invSchedule (F : Type) (m : ℕ) : Schedule m (invHybridSpec F m) :=
  .oracle .sampleMask (Function.Embedding.refl (Fin m)) ::
    .oracle .sharedMul (Function.Embedding.refl (Fin m)) ::
    allToAllSchedule m (spec := invHybridSpec F m) F

/-- `m`-party Bar-Ilan–Beaver secure inversion protocol over `F` in `invWorld F m`:
1. Query `.sampleMask` for additive shares `r_i` of random unit `r ∈ Fˣ`.
2. Query `.sharedMul` on `(x_i, r_i)` for additive shares `w_i` of `(∑ j, x_j) * r`.
3. Run an all-to-all broadcast phase on `w_i`, reconstruct `u = ∑ j, w_j`, and output
   `u⁻¹ * r_i`. -/
def invProtocol (F : Type) [Field F] (m : ℕ) :
    Protocol m (invHybridSpec F m) (invSchedule F m)
      (fun _ => F) (fun _ => Unit) (fun _ => F) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := m) (spec := invHybridSpec F m)
      (State := fun _ => F × Unit)
      (Out := fun _ => F)
      (op := .sampleMask) (parties := Function.Embedding.refl (Fin m))
      (sc := .oracle .sharedMul (Function.Embedding.refl (Fin m)) ::
        allToAllSchedule m (spec := invHybridSpec F m) F)
      (fun _ _ => ())
      (Steps.oracle (m := m) (spec := invHybridSpec F m)
        (State := fun i => (F × Unit) ×
          (Round.oracle (spec := invHybridSpec F m) .sampleMask
            (Function.Embedding.refl (Fin m))).Received i)
        (Out := fun _ => F)
        (op := .sharedMul) (parties := Function.Embedding.refl (Fin m))
        (sc := allToAllSchedule m (spec := invHybridSpec F m) F)
        (fun i ((x_i, _), recvMask) => (x_i, recvMask i rfl))
        (broadcastSteps m (spec := invHybridSpec F m)
          (Msg := F)
          (State := fun i => ((F × Unit) ×
              (Round.oracle (spec := invHybridSpec F m) .sampleMask
                (Function.Embedding.refl (Fin m))).Received i) ×
            (Round.oracle (spec := invHybridSpec F m) .sharedMul
              (Function.Embedding.refl (Fin m))).Received i)
          (Out := fun _ => F)
          (fun i (_, recvMul) => recvMul i rfl)
          (fun i ((_, recvMask), _) msgs =>
            (∑ j : Fin m, msgs j)⁻¹ * recvMask i rfl)))

/-- Assembles party `i`'s concrete `PartyView` in `invProtocol F m` from its input `x_i`,
`.sampleMask` share `r_i`, `.sharedMul` share `w_i`, and broadcast vector `msgs`. -/
@[expose] def invViewOf {F : Type} {m : ℕ} (i : Fin m) (x_i r_i w_i : F) (msgs : Fin m → F) :
    PartyView (fun _ => F) (fun _ => Unit) (invSchedule F m) i where
  input := x_i
  coins := ()
  received := (Round.receivedOracleRefl (spec := invHybridSpec F m) (op := .sampleMask) i r_i,
    (Round.receivedOracleRefl (spec := invHybridSpec F m) (op := .sharedMul) i w_i,
     receivedScheduleOfInbox (spec := invHybridSpec F m) i msgs (allPairs m)))

/-- `invProtocol` makes at most `2` external calls to `invHybridSpec F m` (and `0` private
uniform draws). -/
theorem isQueryBounded_run_invProtocol (F : Type) [Field F] (m : ℕ) (x : Fin m → F) :
    ((invProtocol F m).run x).IsQueryBounded 2 := by
  simpa only [invSchedule, Schedule.oracleCost_oracle, allToAllSchedule, oracleCost_msgSchedule,
    Nat.mul_zero, Nat.zero_add] using
    ((invProtocol F m).isCostBounded_run (fun _ => 1) (cCoin := 0)
      (fun _ => .pure _ 0) x (fun _ => 1)).of_le fun r => by cases r <;> simp

/-- Running `(invProtocol F m).run x` against `invWorld F m` makes at most `3` uniform sampling
calls (`2` for `.sampleMask` plus `1` for `.sharedMul`). -/
theorem isQueryBounded_run_invProtocol_invWorld (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (x : Fin m → F) :
    (ProbOracleComp.run ((invProtocol F m).run x)
        fun r => invWorld F m r.1 r.2).IsQueryBounded 3 :=
  isQueryBounded_run_zeroCoin_protocol_invWorld (invProtocol F m)
    (fun _ _ => OracleComp.IsCostBounded.pure _ 0) x <| by
      simp only [invSchedule, Schedule.oracleCost_oracle, allToAllSchedule, oracleCost_msgSchedule,
        invOpCost]

/-- Output extracted by party `i` in `invProtocol` from a `.sampleMask` share `r_i`, `.sharedMul`
share `w_i`, and broadcast vector `msgs`. -/
theorem outputAt_invProtocol {F : Type} [Field F] {m : ℕ} (i : Fin m) (x_i r_i w_i : F)
    (msgs : Fin m → F) :
    (invProtocol F m).steps.outputAt i (x_i, ())
        (Round.receivedOracleRefl (spec := invHybridSpec F m) (op := .sampleMask) i r_i,
          Round.receivedOracleRefl (spec := invHybridSpec F m) (op := .sharedMul) i w_i,
          receivedScheduleOfInbox i msgs (allPairs m)) =
      (∑ j : Fin m, msgs j)⁻¹ * r_i := by
  simp [invProtocol, Steps.outputAt]

/-- Exact evaluation law for `(invProtocol F m).evalWith (invWorld F m) x`: draws a uniform unit
`r : Fˣ`, additive shares `rShares` of `(r : F)`, and `sharedMulFunctionality` shares `wShares`
of `(∑ j, x j) * r`, assembling each party's `invViewOf` and output share
`(∑ j, wShares j)⁻¹ * rShares i`. -/
theorem evalWith_invProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (x : Fin m → F) :
    (invProtocol F m).evalWith (invWorld F m) x =
      (ProbComp.eval (ProbComp.uniform Fˣ)).bind fun r =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (r : F))).bind fun rShares =>
          (ProbComp.eval (sharedMulFunctionality m (fun j => (x j, rShares j)))).map
            fun wShares =>
              (fun i => invViewOf i (x i) (rShares i) (wShares i) wShares,
               fun i => (∑ j : Fin m, wShares j)⁻¹ * rShares i) := by
  simp only [Protocol.evalWith_eq, invProtocol, invWorld, sampleUnitMask, ProbComp.eval_pi_pure,
    Steps.evalWith_oracle, evalWith_broadcastSteps, Function.Embedding.refl_apply,
    Round.deliverOracle_apply, pmf_norm]
  peel_binds r rShares wShares
  simp [invViewOf, Protocol.outputOfView, Steps.outputAt,
    Round.deliverOracle_refl_eq (spec := invHybridSpec F m) (op := .sampleMask),
    Round.deliverOracle_refl_eq (spec := invHybridSpec F m) (op := .sharedMul)]

/-- Output correctness of `invProtocol`: for every `m` and every `x : Fin m → F` (including zero
input sum and `m = 0`), every supported execution outputs additive shares summing to
`(∑ i, x i)⁻¹`. -/
theorem sum_output_invProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (x : Fin m → F)
    {res : ((i : Fin m) → PartyView (fun _ => F) (fun _ => Unit) (invSchedule F m) i) ×
      ((i : Fin m) → F)}
    (hres : res ∈ ((invProtocol F m).evalWith (invWorld F m) x).support) :
    (∑ i : Fin m, res.snd i) = (∑ i : Fin m, x i)⁻¹ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have : NeZero m := ⟨hm⟩
    supp_cases hres [evalWith_invProtocol] with ⟨r, rShares, hrShares, wShares, hwShares, rfl⟩
    have hsumR := ProbComp.sum_sampleAdditiveShares (r : F) hrShares
    have hsumW := ProbComp.sum_sampleAdditiveShares _ hwShares
    simp only [← Finset.mul_sum, hsumW, hsumR, mul_inv]
    exact inv_mul_cancel_right₀ r.ne_zero _

/-- Ideal randomized inversion functionality: outputs uniform additive shares summing to
`(∑ i, x i)⁻¹` (when `m > 0`). -/
noncomputable def invFunctionality (F : Type) [Field F] [Fintype F] (m : ℕ) :
    Functionality m (fun _ => F) (fun _ => F) :=
  fun x => ProbComp.sampleAdditiveShares m (∑ i : Fin m, x i)⁻¹

/-- Static-coalition simulator for `invProtocol` in `invWorld F m`: samples a uniform nonzero
opened product `u : Fˣ` and uniform additive shares `w` of `(u : F)`, and sets each corrupted
party `i ∈ I`'s mask share to `(u : F) * outI i`. -/
noncomputable def invSim (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (I : Finset (Fin m)) :
    CoalitionSimulator (invSchedule F m) (fun _ => F) (fun _ => Unit) (fun _ => F) I :=
  fun xI outI => do
    let u ← ProbComp.uniform Fˣ
    let w ← ProbComp.sampleAdditiveShares m (u : F)
    return fun i => invViewOf i.val (xI i) ((u : F) * outI i) (w i.val) w

/-- Expanded joint distribution of `idealJoint (invFunctionality F m) I (invSim F m I) x`. -/
theorem eval_idealJoint_invSim {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (I : Finset (Fin m)) (x : Fin m → F) :
    ProbComp.eval (idealJoint (invFunctionality F m) I (invSim F m I) x) =
      (ProbComp.eval (ProbComp.sampleAdditiveShares m (∑ i : Fin m, x i)⁻¹)).bind fun y =>
        (ProbComp.eval (ProbComp.uniform Fˣ)).bind fun u =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares m (u : F))).map fun w =>
            (fun i : I => invViewOf i.val (x i.val) ((u : F) * y i.val) (w i.val) w, y) := by
  simp only [eval_idealJoint, invFunctionality, invSim, Finset.restrict, pmf_norm]
  rfl

/-- Exact joint view-and-output equality for `invProtocol` in `invWorld F m`: for every static
coalition `I : Finset (Fin m)` and every nonzero-sum input tuple `x : Fin m → F` (`∑ i, x i ≠ 0`),
the ideal joint distribution under `invFunctionality` and `invSim` equals `realJoint`. -/
theorem idealJoint_eq_realJoint_invProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (I : Finset (Fin m)) (x : Fin m → F) (hx : ∑ i : Fin m, x i ≠ 0) :
    ProbComp.eval (idealJoint (invFunctionality F m) I (invSim F m I) x) =
      (invProtocol F m).realJoint (invWorld F m) I x := by
  have : NeZero m := ⟨fun h => hx (by simp [h])⟩
  let X : Fˣ := Units.mk0 (∑ i : Fin m, x i) hx
  let e : (Fˣ × (↥(Finset.univ.erase (0 : Fin m)) → F)) ≃
      ((↥(Finset.univ.erase (0 : Fin m)) → F) × Fˣ) :=
    { toFun := fun ⟨r, rE⟩ => (fun k => ((X * r : Fˣ) : F)⁻¹ * rE k, X * r)
      invFun := fun ⟨yE, u⟩ => (X⁻¹ * u, fun k => (u : F) * yE k)
      left_inv := fun ⟨r, rE⟩ => Prod.ext (by simp) (funext fun k => by field_simp)
      right_inv := fun ⟨yE, u⟩ => Prod.ext (funext fun k => by simp) (by simp) }
  rw [eval_idealJoint_invSim, Protocol.realJoint, evalWith_invProtocol]
  simp only [ProbComp.eval_uniform, sharedMulFunctionality,
    ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase (0 : Fin m),
    ProbComp.sum_completeSharesErase, pmf_norm, Prod.map, Finset.restrict_def, id_eq]
  relabel_uniform ← e with p
  rw [show (∑ i : Fin m, x i) * (p.1 : F) = ((X * p.1 : Fˣ) : F) by simp [X]]
  peel_binds wE
  have hcomp : ProbComp.completeSharesErase (0 : Fin m) (∑ i : Fin m, x i)⁻¹
      (fun k => ((X * p.1 : Fˣ) : F)⁻¹ * p.2 k) =
      fun i => ((X * p.1 : Fˣ) : F)⁻¹ * ProbComp.completeSharesErase 0 (p.1 : F) p.2 i := by
    ext i
    dsimp only [ProbComp.completeSharesErase]
    split_ifs
    · simp only [mul_sub, Finset.mul_sum, X, Units.val_mul, mul_inv,
        inv_mul_cancel_right₀ p.1.ne_zero, Units.val_mk0]
    · rfl
  simp only [e, Equiv.coe_fn_mk, hcomp, mul_inv_cancel_left₀ (X * p.1).ne_zero]

/-! ### Consuming protocol: secure field division via `invProtocol` and `.sharedMul` -/

private inductive DivOp where
  | inv
  | sharedMul
  deriving DecidableEq, Repr

@[reducible] private def divHybridSpec (F : Type) (m : ℕ) : MultiOracleSpec where
  Op := DivOp
  arity _ := m
  Query op _ := match op with
    | .inv => F
    | .sharedMul => F × F
  Answer _ _ := F

private noncomputable def divHybridWorld (F : Type) [Field F] [Fintype F] (m : ℕ) :
    MultiOracleWorld (divHybridSpec F m) :=
  fun op q => match op with
    | .inv => invFunctionality F m q
    | .sharedMul => sharedMulFunctionality m q

@[reducible] private def divHybridSchedule (F : Type) (m : ℕ) : Schedule m (divHybridSpec F m) :=
  [.oracle .inv (Function.Embedding.refl (Fin m)),
   .oracle .sharedMul (Function.Embedding.refl (Fin m))]

@[reducible] private def divSubSchedule (F : Type) (m : ℕ) :
    (op : (divHybridSpec F m).Op) → Schedule ((divHybridSpec F m).arity op) (invHybridSpec F m)
  | .inv => invSchedule F m
  | .sharedMul => [.oracle .sharedMul (Function.Embedding.refl (Fin m))]

@[reducible] private def divSubCoins (F : Type) (m : ℕ) :
    (op : (divHybridSpec F m).Op) → Fin ((divHybridSpec F m).arity op) → Type :=
  fun _ _ => Unit

/-- Composed schedule for `divProtocol F m` in `invHybridSpec F m`: runs `invSchedule F m` to
invert the denominator shares and then invokes `.sharedMul` once on numerator and inverse shares. -/
@[expose, reducible] def divSchedule (F : Type) (m : ℕ) : Schedule m (invHybridSpec F m) :=
  (invSchedule F m).map (Round.embed (Function.Embedding.refl (Fin m))) ++
    ([Round.oracle (spec := invHybridSpec F m) .sharedMul
      (Function.Embedding.refl (Fin m))].map (Round.embed (Function.Embedding.refl (Fin m))) ++ [])

/-- Per-party composed coin type for `divProtocol F m` (every component is `Unit`). -/
@[expose, reducible] def divCoins (m : ℕ) (i : Fin m) : Type :=
  Unit ×
    (((s : Fin m) → Function.Embedding.refl (Fin m) s = i → Unit) ×
      (((s : Fin m) → Function.Embedding.refl (Fin m) s = i → Unit) × Unit))

private def divHybridProtocol (F : Type) (m : ℕ) :
    Protocol m (divHybridSpec F m) (divHybridSchedule F m)
      (fun _ => F × F) (fun _ => Unit) (fun _ => F) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := m) (spec := divHybridSpec F m)
      (State := fun _ => (F × F) × Unit)
      (Out := fun _ => F)
      (op := .inv) (parties := Function.Embedding.refl (Fin m))
      (sc := [.oracle .sharedMul (Function.Embedding.refl (Fin m))])
      (fun _ ((_, b_i), _) => b_i)
      (Steps.oracle (m := m) (spec := divHybridSpec F m)
        (State := fun i => ((F × F) × Unit) ×
          (Round.oracle (spec := divHybridSpec F m) .inv
            (Function.Embedding.refl (Fin m))).Received i)
        (Out := fun _ => F)
        (op := .sharedMul) (parties := Function.Embedding.refl (Fin m))
        (sc := [])
        (fun i (((a_i, _), _), recvInv) => (a_i, recvInv i rfl))
        (Steps.done fun i (_, recvMul) => recvMul i rfl))

private def sharedMulOracleProtocol (F : Type) (m : ℕ) :
    Protocol m (invHybridSpec F m) [.oracle .sharedMul (Function.Embedding.refl (Fin m))]
      (fun _ => F × F) (fun _ => Unit) (fun _ => F) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := m) (spec := invHybridSpec F m)
      (State := fun _ => (F × F) × Unit)
      (Out := fun _ => F)
      (op := .sharedMul) (parties := Function.Embedding.refl (Fin m))
      (sc := [])
      (fun _ (xy_i, _) => xy_i)
      (Steps.done fun i (_, recvMul) => recvMul i rfl)

private def sharedMulOracleSim (F : Type) (m : ℕ) (I : Finset (Fin m)) :
    CoalitionSimulator [.oracle (spec := invHybridSpec F m) .sharedMul
      (Function.Embedding.refl (Fin m))] (fun _ => F × F) (fun _ => Unit) (fun _ => F) I :=
  fun xyI zI =>
    pure fun i =>
      ⟨xyI i, (),
        (Round.receivedOracleRefl (spec := invHybridSpec F m) (op := .sharedMul) i.val (zI i), ())⟩

private theorem idealJoint_eq_realJoint_sharedMulOracle {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (I : Finset (Fin m)) (xy : Fin m → F × F) :
    ProbComp.eval (idealJoint (sharedMulFunctionality m) I (sharedMulOracleSim F m I) xy) =
      (sharedMulOracleProtocol F m).realJoint (invWorld F m) I xy := by
  simp only [eval_idealJoint, Protocol.realJoint, Protocol.evalWith_eq, sharedMulOracleProtocol,
    sharedMulOracleSim, invWorld, ProbComp.eval_pi_pure, Steps.evalWith_oracle,
    Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt, Function.Embedding.refl_apply,
    pmf_norm, Prod.map, Finset.restrict_def]
  peel_binds z
  simp [Round.deliverOracle_refl_eq (spec := invHybridSpec F m) (op := .sharedMul)]

private def divSub (F : Type) [Field F] (m : ℕ) :
    (op : (divHybridSpec F m).Op) →
      Protocol ((divHybridSpec F m).arity op) (invHybridSpec F m) (divSubSchedule F m op)
        ((divHybridSpec F m).Query op) (divSubCoins F m op) ((divHybridSpec F m).Answer op)
  | .inv => invProtocol F m
  | .sharedMul => sharedMulOracleProtocol F m

private noncomputable def divSubSim (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    (op : (divHybridSpec F m).Op) → (J : Finset (Fin ((divHybridSpec F m).arity op))) →
      CoalitionSimulator (divSubSchedule F m op) ((divHybridSpec F m).Query op)
        (divSubCoins F m op) ((divHybridSpec F m).Answer op) J
  | .inv, J => invSim F m J
  | .sharedMul, J => sharedMulOracleSim F m J

/-- Ideal randomized field-division functionality: outputs uniform additive shares summing to
`(∑ i, (ab i).1) / (∑ i, (ab i).2)` (when `m > 0`). -/
noncomputable def divFunctionality (F : Type) [Field F] [Fintype F] (m : ℕ) :
    Functionality m (fun _ => F × F) (fun _ => F) :=
  fun ab => ProbComp.sampleAdditiveShares m ((∑ i : Fin m, (ab i).1) / (∑ i : Fin m, (ab i).2))

private noncomputable def divHybridSim (F : Type) [Field F] [Fintype F] (m : ℕ)
    (I : Finset (Fin m)) :
    CoalitionSimulator (divHybridSchedule F m) (fun _ => F × F) (fun _ => Unit) (fun _ => F) I :=
  fun abI zI => do
    let yI ← ProbComp.uniform (I → F)
    return fun i =>
      ⟨abI i, (),
        (Round.receivedOracleRefl (spec := divHybridSpec F m) (op := .inv) i.val (yI i),
         (Round.receivedOracleRefl (spec := divHybridSpec F m) (op := .sharedMul) i.val (zI i),
          ()))⟩

private theorem idealJoint_eq_realJoint_divHybridProtocol {F : Type} [Field F] [Fintype F] {m : ℕ}
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (ab : Fin m → F × F) :
    ProbComp.eval (idealJoint (divFunctionality F m) I (divHybridSim F m I) ab) =
      (divHybridProtocol F m).realJoint (divHybridWorld F m) I ab := by
  have : NeZero m := Fin.neZero_of_ne_univ hI
  simp only [eval_idealJoint, Protocol.realJoint, Protocol.evalWith_eq, divHybridProtocol,
    divHybridWorld, divHybridSim, divFunctionality, invFunctionality, ProbComp.eval_pi_pure,
    Steps.evalWith_oracle, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt,
    ProbComp.eval_uniform, Function.Embedding.refl_apply, Round.deliverOracle_apply, id_eq,
    pmf_norm, Prod.map, Finset.restrict_def]
  rw [← ProbComp.eval_restrict_sampleAdditiveShares (I := I) hI (∑ i : Fin m, (ab i).2)⁻¹]
  peel_binds y
  simp only [sharedMulFunctionality, ProbComp.sum_sampleAdditiveShares _ y_mem, ← div_eq_mul_inv]
  peel_binds z
  simp [Round.deliverOracle_refl_eq (spec := divHybridSpec F m) (op := .inv),
    Round.deliverOracle_refl_eq (spec := divHybridSpec F m) (op := .sharedMul)]

/-- Composed `m`-party secure field-division protocol in `invWorld F m`, built via
`Protocol.compose` from `invProtocol` (on denominator shares) and `.sharedMul`. -/
noncomputable def divProtocol (F : Type) [Field F] (m : ℕ) :
    Protocol m (invHybridSpec F m) (divSchedule F m)
      (fun _ => F × F) (divCoins m) (fun _ => F) :=
  (divHybridProtocol F m).compose (divSub F m)

/-- Composed static-coalition simulator for `divProtocol F m` in `invWorld F m`. -/
noncomputable def divSim (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (I : Finset (Fin m)) :
    CoalitionSimulator (divSchedule F m) (fun _ => F × F) (divCoins m) (fun _ => F) I :=
  composeSim (divHybridProtocol F m) (divHybridSim F m I) (divSubSim F m)

private theorem isCostBounded_divProtocol_sampleCoins {F : Type} [Field F] (m : ℕ)
    (coinCost : ℕ → ℕ) (i : Fin m) :
    OracleComp.IsCostBounded coinCost ((divProtocol F m).sampleCoins i) 0 := by
  dsimp only [divProtocol, divHybridProtocol, Protocol.compose, Composition.sampleSubCoins]
  have hslot (op : DivOp) : OracleComp.IsCostBounded coinCost
      (Composition.sampleSlotCoins (Function.Embedding.refl (Fin m))
        (divSub F m op).sampleCoins i) 0 :=
    Composition.isCostBounded_sampleSlotCoins _ _ _ (fun _ => by cases op <;> exact .pure _ 0) i
  exact ((OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
    ((hslot .inv).bind fun _ =>
      ((hslot .sharedMul).bind fun _ => (OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
        .pure _ 0).bind fun _ => .pure _ 0).bind fun _ => .pure _ 0).mono (by omega)

/-- `divProtocol` makes at most `3` external calls to `invHybridSpec F m` (and `0` private
uniform draws). -/
theorem isQueryBounded_run_divProtocol (F : Type) [Field F] (m : ℕ) (ab : Fin m → F × F) :
    ((divProtocol F m).run ab).IsQueryBounded 3 := by
  simpa only [divSchedule, Schedule.oracleCost_append, Schedule.oracleCost_map_embed, invSchedule,
    Schedule.oracleCost_oracle, allToAllSchedule, oracleCost_msgSchedule, Schedule.oracleCost_nil,
    Nat.mul_zero, Nat.zero_add] using
    ((divProtocol F m).isCostBounded_run (fun _ => 1) (cCoin := 0)
      (isCostBounded_divProtocol_sampleCoins m _) ab (fun _ => 1)).of_le fun r => by
        cases r <;> simp

/-- Running `(divProtocol F m).run ab` against `invWorld F m` makes at most `4` uniform sampling
calls (`2` for `.sampleMask` plus `1 + 1` for the two `.sharedMul` calls). -/
theorem isQueryBounded_run_divProtocol_invWorld (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (ab : Fin m → F × F) :
    (ProbOracleComp.run ((divProtocol F m).run ab) fun r => invWorld F m r.1 r.2).IsQueryBounded
      4 :=
  isQueryBounded_run_zeroCoin_protocol_invWorld (divProtocol F m)
    (fun _ => isCostBounded_divProtocol_sampleCoins m _) ab <| by
      simp only [divSchedule, Schedule.oracleCost_append, Schedule.oracleCost_map_embed,
        invSchedule, allToAllSchedule, oracleCost_msgSchedule, Schedule.oracleCost_oracle,
        Schedule.oracleCost_nil, invOpCost]

/-- Expanded real joint distribution of `divProtocol F m` in `invWorld F m`. -/
theorem realJoint_divProtocol_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (I : Finset (Fin m)) (ab : Fin m → F × F) :
    (divProtocol F m).realJoint (invWorld F m) I ab =
      ((invProtocol F m).evalWith (invWorld F m) (fun s => (ab s).2)).bind fun resInv =>
        (ProbComp.eval (sharedMulFunctionality m (fun s => ((ab s).1, resInv.2 s)))).map
          fun z =>
            (fun i : I =>
              ⟨ab i.val, ((), (fun _ _ => (), (fun _ _ => (), ()))),
                Schedule.Received.append
                  (Composition.pushScheduleReceivedRestrict
                    (Function.Embedding.refl (Fin m)) I (invSchedule F m)
                    (fun s => (resInv.1 s.val).received) i)
                  (Composition.pushScheduleReceivedRestrict (Function.Embedding.refl (Fin m)) I
                    [Round.oracle (spec := invHybridSpec F m) .sharedMul
                      (Function.Embedding.refl (Fin m))]
                    (fun s => (Round.receivedOracleRefl (spec := invHybridSpec F m)
                      (op := .sharedMul) s.val (z s.val), ())) i)⟩,
             z) := by
  rw [divProtocol, Protocol.realJoint_compose_eq_kernelRun]
  simp only [Composition.kernelRun, divHybridProtocol, divSub, divSubSchedule,
    ProbComp.eval_pi_pure, Function.Embedding.refl_apply, Round.deliverOracle_apply,
    ← idealJoint_eq_realJoint_sharedMulOracle, eval_idealJoint, sharedMulOracleSim, pmf_norm]
  rw [Protocol.realJoint]
  simp only [pmf_norm, Prod.map, id_eq]
  peel_binds resInv z
  exact congrArg PMF.pure
    (Prod.ext (funext fun _ => PartyView.ext rfl (Subsingleton.elim _ _) rfl) rfl)

/-- Expanded ideal joint distribution of `divProtocol F m` under `divFunctionality` and `divSim`. -/
theorem eval_idealJoint_divSim {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (I : Finset (Fin m)) (ab : Fin m → F × F) :
    ProbComp.eval (idealJoint (divFunctionality F m) I (divSim F m I) ab) =
      (ProbComp.eval (divFunctionality F m ab)).bind fun z =>
        (PMF.uniformOfFintype (I → F)).bind fun yI =>
          (ProbComp.eval (ProbComp.uniform Fˣ)).bind fun u =>
            (ProbComp.eval (ProbComp.sampleAdditiveShares m (u : F))).map fun w =>
              (fun i : I =>
                ⟨ab i.val, ((), (fun _ _ => (), (fun _ _ => (), ()))),
                  Schedule.Received.append
                    (Composition.pushScheduleReceivedRestrict
                      (Function.Embedding.refl (Fin m)) I (invSchedule F m)
                      (fun s => (invViewOf s.val (ab s.val).2
                        ((u : F) * yI ⟨(Function.Embedding.refl (Fin m)) s.val,
                          Composition.mem_subCoalition.1 s.property⟩)
                        (w s.val) w).received) i)
                    (Composition.pushScheduleReceivedRestrict (Function.Embedding.refl (Fin m)) I
                      [Round.oracle (spec := invHybridSpec F m) .sharedMul
                        (Function.Embedding.refl (Fin m))]
                      (fun s => (Round.receivedOracleRefl (spec := invHybridSpec F m)
                        (op := .sharedMul) s.val (z s.val), ())) i)⟩,
               z) := by
  simp only [eval_idealJoint, divSim, composeSim, divHybridSim, divHybridProtocol,
    Composition.expandSimSteps, divSubSim, divSubSchedule, invSim, sharedMulOracleSim,
    ProbComp.eval_uniform, pmf_norm, Finset.restrict]
  peel_binds z yI u w
  exact congrArg PMF.pure
    (Prod.ext (funext fun _ => PartyView.ext rfl (Subsingleton.elim _ _) rfl) rfl)

/-- Output correctness of `divProtocol`: for every `m` and every `ab : Fin m → F × F` (including
zero denominator sum and `m = 0`), every supported execution outputs additive shares summing to
`(∑ i, (ab i).1) / (∑ i, (ab i).2)`. -/
theorem sum_output_divProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (ab : Fin m → F × F)
    {res : ((i : Fin m) → PartyView (fun _ => F × F) (divCoins m) (divSchedule F m) i) ×
      ((i : Fin m) → F)}
    (hres : res ∈ ((divProtocol F m).evalWith (invWorld F m) ab).support) :
    (∑ i : Fin m, res.snd i) = (∑ i : Fin m, (ab i).1) / (∑ i : Fin m, (ab i).2) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have : NeZero m := ⟨hm⟩
    have hrj : (Finset.univ.restrict res.1, res.2) ∈
        ((divProtocol F m).realJoint (invWorld F m) Finset.univ ab).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨res, hres, rfl⟩
    supp_cases hrj [realJoint_divProtocol_eq] with ⟨resInv, hresInv, z, hz, -, rfl⟩
    simpa [sum_output_invProtocol _ hresInv, div_eq_mul_inv] using
      ProbComp.sum_sampleAdditiveShares _ hz

/-- Exact joint view-and-output equality for `divProtocol` in `invWorld F m`: for every proper
static coalition `I ≠ Finset.univ` and every `ab : Fin m → F × F` with nonzero denominator sum
`∑ i, (ab i).2 ≠ 0`, the ideal joint distribution under `divFunctionality` and `divSim` equals
`realJoint`. -/
theorem idealJoint_eq_realJoint_divProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (ab : Fin m → F × F)
    (hb : ∑ i : Fin m, (ab i).2 ≠ 0) :
    ProbComp.eval (idealJoint (divFunctionality F m) I (divSim F m I) ab) =
      (divProtocol F m).realJoint (invWorld F m) I ab := by
  have hker (c₁ : Fin m → Unit) :
      Composition.kernelRun (fun op J q => (divSub F m op).realJoint (invWorld F m) J q)
        I (divHybridProtocol F m).steps (fun i => (ab i, c₁ i)) =
      Composition.kernelRun
        (fun op J q => ProbComp.eval (idealJoint (divHybridWorld F m op) J (divSubSim F m op J) q))
        I (divHybridProtocol F m).steps (fun i => (ab i, c₁ i)) := by
    simp only [divHybridProtocol, divSub, divSubSim, Composition.kernelRun,
      Function.Embedding.refl_apply, ← idealJoint_eq_realJoint_invProtocol _ _ hb,
      ← idealJoint_eq_realJoint_sharedMulOracle]
    rfl
  rw [divProtocol, Protocol.realJoint_compose_eq_kernelRun]
  simp_rw [hker]
  rw [← Protocol.realJoint_bind_expandSimSteps_eq_kernelRun
    (divHybridProtocol F m) (divHybridWorld F m) (divSubSim F m) I ab,
    ← idealJoint_eq_realJoint_divHybridProtocol I hI ab]
  simp [divSim, idealJoint, composeSim, pmf_norm]

end Cslib.Crypto.Protocols.MPC.BarIlanBeaver
