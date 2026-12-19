/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PuncturablePRF
public import CslibFrontier.Crypto.Protocols.OT.BaseOT
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Interactive Single-Point VOLE (SPVOLE) from GGM Puncturable PRFs and Base-OT

Formalizes interactive Single-Point Vector Oblivious Linear Evaluation (SPVOLE) of length `2 ^ d`
over an **arbitrary finite commutative ring `F`** (no `CharP F 2` restriction) from a
length-doubling generator `G : PRG.Generator (BitString κ) (BitString (2 * κ))` and a `d`-instance
1-out-of-2 `BaseOTScheme`, matching the canonical party roles of
`CslibFrontier/Crypto/Protocols/VOLE/Basic.lean` (`w x = u x * Δ + v x`):

* **GGM tree and level sums on `BitString κ`:** internal tree nodes live in `BitString κ`
  (coordinatewise XOR `+`), reusing `Cslib.Crypto.GGM.evalBits`, `Cslib.Crypto.PuncturedKey`,
  `Cslib.Crypto.ggmPuncture`, `Cslib.Crypto.ggmEvalPunc`, `Cslib.Crypto.pprfRealDist`, and
  `Cslib.Crypto.pprfIdealDist` directly with zero parallel GGM tree or hybrid machinery.
  `spvoleLevelSums` computes the `d` per-level left/right XOR sums of the GGM tree;
  `spvolePeelCopath` and `spvoleSibSumsOfCopath` form an explicit bijection between off-path
  sibling level sums `Fin d → BitString κ` and punctured keys `PuncturedKey κ d`
  (`spvolePeelCopath_sibSums`, `spvoleSibSumsOfCopath_ggmPuncture`,
  `spvolePeelCopath_sibSumsOfCopath`, `spvoleSibSumsOfCopath_peelCopath`).
* **Interactive SPVOLE over arbitrary `CommRing F`:** leaves map into `F` via
  `leaf : BitString κ → F` (and `leafEquiv : BitString κ ≃ F` for corrupted-sender simulation so
  uniform `BitString κ` pushes forward to uniform `F`). Given a scalar base-VOLE correlation
  `wBase = uBase * Δ + vBase`:
  - The **VOLE Receiver (OT-Sender)** samples `s ←$ BitString κ`, sends `spvoleLevelSums G d s`
    into `ot`, sends the ring sum-correction `msgSum = wBase - ∑ x, leaf (GGM.evalBits G s x)`,
    and outputs `w x = leaf (GGM.evalBits G s x)`.
  - The **VOLE Sender (OT-Receiver)** holds `α : BitString d` and `(uBase, vBase)`, uses OT choice
    bits `fun l => !(α l)`, peels `pk = spvolePeelCopath G α chosen`, computes
    `vPunc x = spvoleEvalPunc G leaf pk x`, sets `u x = if x = α then uBase else 0`, and sets
    `v x = if x = α then vBase - msgSum - ∑ y ∈ Finset.univ.erase α, vPunc y else vPunc x`.
  Because the sum-correction uses ring subtraction rather than characteristic-2 addition, both
  correctness and simulation hold over every finite commutative ring `F`.
* **Correctness and concrete semi-honest reductions:**
  - `spvoleExec_correct_prob` bounds correlation failure probability by `ot.failProb` (exact via
    `spvoleExec_correct` when `ot.failProb = 0`), both pointwise on `BitString d` and as
    `(out.toVOLECorrelation Δ).Valid` on `Fin (2 ^ d)`.
  - `spvoleExec_corruptReceiverAdvantage_le` bounds corrupted VOLE-Receiver (OT-Sender) advantage
    against `spvoleReceiverSim` by the uniform average of `ot.corruptSenderAdvantage` on
    `spvoleToOTSenderDist` (zero PRG loss).
  - `spvoleExec_corruptSenderAdvantage_le` bounds corrupted VOLE-Sender (OT-Receiver) advantage
    against `spvoleSenderSim` by the uniform average of `ot.corruptReceiverAdvantage` on
    `spvoleToOTRecvDist` plus the selective PPRF distinguishing advantage of `spvoleToPPRFDist`
    between `pprfRealDist G α` and `pprfIdealDist G α`.

Uniform strict-PPT certificates, word-level realizations, and asymptotic security headlines live in
`CslibFrontier/Crypto/Protocols/VOLE/SPVOLE/Uniform.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.spvoleSubtreeLevelSum`,
  `Cslib.Crypto.Protocols.VOLE.spvoleLevelSums`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSibSums`,
  `Cslib.Crypto.Protocols.VOLE.spvolePeelCopath`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSibSumsOfCopath`,
  `Cslib.Crypto.Protocols.VOLE.spvoleEvalPunc`: GGM level sums, co-path peeling bijection, and
  ring-valued punctured leaf evaluation.
* `Cslib.Crypto.Protocols.VOLE.SPVOLEReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLESenderView`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEExecOut`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEExecOut.toVOLECorrelation`: named interactive SPVOLE view
  and output records.
* `Cslib.Crypto.Protocols.VOLE.spvoleSenderOut`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec`,
  `Cslib.Crypto.Protocols.VOLE.spvoleReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSenderSim`,
  `Cslib.Crypto.Protocols.VOLE.spvoleToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.spvoleToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.spvoleToPPRFDist`: interactive SPVOLE execution, simulators, and
  exposed OT/PPRF reductions.

## Main results

* `Cslib.Crypto.Protocols.VOLE.spvoleLevelSums_eq_sum`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSibSumsOfCopath_eq_sum`,
  `Cslib.Crypto.Protocols.VOLE.spvolePeelCopath_sibSumsOfCopath`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSibSumsOfCopath_peelCopath`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSibSumsOfCopath_ggmPuncture`,
  `Cslib.Crypto.Protocols.VOLE.spvolePeelCopath_sibSums`,
  `Cslib.Crypto.Protocols.VOLE.spvoleEvalPunc_peelCopath_sibSums`: exact level-sum and co-path
  bijection laws.
* `Cslib.Crypto.Protocols.VOLE.spvoleSenderOut_eq_honest`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_correct_prob`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_correct_prob_valid`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_correct`: algebraic correctness and failure-probability
  bounds over arbitrary `CommRing F`.
* `Cslib.Crypto.Protocols.VOLE.spvoleExec_eval_recv_real_eq`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_eval_recv_sim_eq`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_eval_sender_real_eq`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_eval_sender_otSim_eq`,
  `Cslib.Crypto.Protocols.VOLE.spvoleToPPRFDist_ideal_eq_sim`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_corruptReceiverAdvantage_le`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_corruptSenderAdvantage_le`: exact game-hop identities
  and concrete semi-honest security reductions.

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ## 1. GGM Level Sums and Co-Path Bijection -/

section LevelSumBijection

/-- Sum of the `b`-children of all depth-`k` nodes in the GGM tree rooted at `s`. -/
@[expose] def spvoleSubtreeLevelSum {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (s : BitString κ) (k : ℕ) (b : Bool) : BitString κ :=
  ∑ p : BitString k, BitString.block (G (GGM.evalBits G s p)) (finTwoEquiv.symm b)

/-- The `d` pairs of per-level left/right XOR sums in a depth-`d` GGM tree rooted at `s`:
at level `l`, entry `b` is the XOR of all `b`-children of depth-`l` nodes. -/
@[expose] def spvoleLevelSums {κ : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ))) :
    (d : ℕ) → BitString κ → Fin d → Bool → BitString κ
  | 0, _, i, _ => i.elim0
  | d + 1, s, i, b =>
      Fin.cases
        (fun bit => BitString.block (G s) (finTwoEquiv.symm bit))
        (fun l bit =>
          spvoleLevelSums G d (BitString.block (G s) (finTwoEquiv.symm false)) l bit +
          spvoleLevelSums G d (BitString.block (G s) (finTwoEquiv.symm true)) l bit)
        i b

/-- The `d` off-path sibling level sums along `α : BitString d` in the GGM tree rooted at `s`. -/
@[expose] def spvoleSibSums {κ d : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (s : BitString κ) (α : BitString d) : Fin d → BitString κ :=
  fun l => spvoleLevelSums G d s l (!(α l))

/-- Top-down XOR peeling of off-path sibling level sums `sibSums : Fin d → BitString κ` along
`α : BitString d` into a `PuncturedKey κ d`. -/
@[expose] def spvolePeelCopath {κ : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ))) :
    {d : ℕ} → BitString d → (Fin d → BitString κ) → PuncturedKey κ d
  | 0, α, _ => ⟨α, Fin.elim0⟩
  | d + 1, α, sibSums =>
      let sib0 := sibSums 0
      let tailSibSums : Fin d → BitString κ :=
        fun l => sibSums l.succ + spvoleLevelSums G d sib0 l (!(α l.succ))
      let sub := spvolePeelCopath G (Fin.tail α) tailSibSums
      ⟨α, Fin.cons sib0 sub.copath⟩

/-- Reconstruct the `d` off-path sibling level sums from a punctured key `pk : PuncturedKey κ d`
(inverse to `spvolePeelCopath G pk.puncturedPoint`). -/
@[expose] def spvoleSibSumsOfCopath {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) :
    {d : ℕ} → PuncturedKey κ d → Fin d → BitString κ
  | 0, _, i => i.elim0
  | d + 1, pk, i =>
      let sib0 := pk.copath 0
      let sub : PuncturedKey κ d := ⟨Fin.tail pk.puncturedPoint, Fin.tail pk.copath⟩
      Fin.cases sib0
        (fun l =>
          spvoleSibSumsOfCopath G sub l +
            spvoleLevelSums G d sib0 l (!(pk.puncturedPoint l.succ)))
        i

/-- Evaluate a punctured GGM key into `F` via `leaf : BitString κ → F`, returning `0` at
`pk.puncturedPoint` and `leaf z` at every other point. -/
@[expose] def spvoleEvalPunc {κ d : ℕ} {F : Type*} [Zero F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (pk : PuncturedKey κ d) (x : BitString d) : F :=
  match ggmEvalPunc G pk x with
  | none => 0
  | some z => leaf z

@[simp] theorem puncturedPoint_spvolePeelCopath {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (α : BitString d) (sibSums : Fin d → BitString κ) :
    (spvolePeelCopath G α sibSums).puncturedPoint = α := by
  cases d <;> rfl

/-- Closed-form identity for `spvoleLevelSums`: level `l`, branch `b` is the XOR of all
`b`-children of depth-`l.val` nodes (`spvoleSubtreeLevelSum`). -/
theorem spvoleLevelSums_eq_sum {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (s : BitString κ) (l : Fin d) (b : Bool) :
    spvoleLevelSums G d s l b = spvoleSubtreeLevelSum G s l.val b := by
  induction d generalizing s with
  | zero => exact l.elim0
  | succ d ih =>
    refine Fin.cases ?_ ?_ l
    · simp only [spvoleLevelSums, Fin.cases_zero, spvoleSubtreeLevelSum]
      change BitString.block (G s) (finTwoEquiv.symm b) =
        ∑ p : BitString 0, BitString.block (G (GGM.evalBits G s p)) (finTwoEquiv.symm b)
      rw [Fintype.sum_unique]
      rfl
    · intro l'
      simp only [spvoleLevelSums, Fin.cases_succ, ih, spvoleSubtreeLevelSum, Fin.val_succ]
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (l'.val + 1) => Bool),
        Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rfl

/-- Closed-form identity for `spvoleSibSumsOfCopath`: level `l` equals `pk.copath l` XORed with
the depth-`(l - 1 - j)` off-path subtree sums of all earlier co-path seeds `j < l`. -/
theorem spvoleSibSumsOfCopath_eq_sum {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (pk : PuncturedKey κ d) (l : Fin d) :
    spvoleSibSumsOfCopath G pk l =
      pk.copath l +
        ∑ j : Fin l.val,
          spvoleSubtreeLevelSum G (pk.copath ⟨j.val, lt_trans j.isLt l.isLt⟩)
            (l.val - 1 - j.val) (!(pk.puncturedPoint l)) := by
  induction d with
  | zero => exact l.elim0
  | succ d ih =>
    refine Fin.cases ?_ ?_ l
    · change pk.copath 0 = pk.copath 0 + ∑ j : Fin 0,
        spvoleSubtreeLevelSum G (pk.copath ⟨j.val, lt_trans j.isLt (Nat.zero_lt_succ d)⟩)
          (0 - 1 - j.val) (!(pk.puncturedPoint 0))
      simp
    · intro l'
      simp only [spvoleSibSumsOfCopath, Fin.cases_succ, spvoleLevelSums_eq_sum]
      rw [ih ⟨Fin.tail pk.puncturedPoint, Fin.tail pk.copath⟩ l']
      change (pk.copath l'.succ +
          ∑ j : Fin l'.val,
            spvoleSubtreeLevelSum G
              (pk.copath ⟨j.val + 1, Nat.succ_lt_succ (lt_trans j.isLt l'.isLt)⟩)
              (l'.val - 1 - j.val) (!(pk.puncturedPoint l'.succ))) +
          spvoleSubtreeLevelSum G (pk.copath 0) l'.val (!(pk.puncturedPoint l'.succ)) =
        pk.copath l'.succ +
          ∑ j : Fin (l'.val + 1),
            spvoleSubtreeLevelSum G (pk.copath ⟨j.val, lt_trans j.isLt l'.succ.isLt⟩)
              (l'.val + 1 - 1 - j.val) (!(pk.puncturedPoint l'.succ))
      rw [Fin.sum_univ_succ, add_assoc,
        add_comm _ (spvoleSubtreeLevelSum G (pk.copath 0) l'.val _)]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show l'.val - 1 - j.val = l'.val + 1 - 1 - (j.val + 1) by omega]
      rfl

/-- Peeling after reconstructing level sums recovers `pk` identically. -/
theorem spvolePeelCopath_sibSumsOfCopath {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (pk : PuncturedKey κ d) :
    spvolePeelCopath G pk.puncturedPoint (spvoleSibSumsOfCopath G pk) = pk := by
  induction d with
  | zero =>
    ext i <;> exact i.elim0
  | succ d ih =>
    simp only [spvolePeelCopath, spvoleSibSumsOfCopath, Fin.cases_zero, Fin.cases_succ,
      BitString.add_cancel_right]
    have hsub := ih ⟨Fin.tail pk.puncturedPoint, Fin.tail pk.copath⟩
    dsimp only at hsub
    rw [hsub]
    exact PuncturedKey.ext rfl (Fin.cons_self_tail pk.copath)

/-- Reconstructing level sums after peeling recovers `sibSums` identically. -/
theorem spvoleSibSumsOfCopath_peelCopath {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (α : BitString d) (sibSums : Fin d → BitString κ) :
    spvoleSibSumsOfCopath G (spvolePeelCopath G α sibSums) = sibSums := by
  induction d with
  | zero =>
    funext i
    exact i.elim0
  | succ d ih =>
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [spvoleSibSumsOfCopath, spvolePeelCopath]
    · intro l
      simp only [spvoleSibSumsOfCopath, spvolePeelCopath, Fin.cases_succ, Fin.cons_zero,
        Fin.tail_cons]
      have hsub :
          (⟨Fin.tail α, (spvolePeelCopath G (Fin.tail α) fun k =>
              sibSums k.succ + spvoleLevelSums G d (sibSums 0) k (!(α k.succ))).copath⟩ :
            PuncturedKey κ d) =
          spvolePeelCopath G (Fin.tail α) fun k =>
            sibSums k.succ + spvoleLevelSums G d (sibSums 0) k (!(α k.succ)) :=
        PuncturedKey.ext (puncturedPoint_spvolePeelCopath G _ _).symm rfl
      rw [hsub, ih]
      exact BitString.add_cancel_right _ _

/-- Reconstructing level sums from `ggmPuncture G s α` yields `spvoleSibSums G s α`. -/
theorem spvoleSibSumsOfCopath_ggmPuncture {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (s : BitString κ) (α : BitString d) :
    spvoleSibSumsOfCopath G (ggmPuncture G s α) = spvoleSibSums G s α := by
  induction d generalizing s with
  | zero =>
    funext i
    exact i.elim0
  | succ d ih =>
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [spvoleSibSumsOfCopath, ggmPuncture, spvoleSibSums, spvoleLevelSums]
    · intro l
      simp only [spvoleSibSumsOfCopath, ggmPuncture, Fin.cases_succ, Fin.cons_zero, Fin.tail_cons,
        spvoleSibSums, spvoleLevelSums]
      have hsub :
          (⟨Fin.tail α,
              (ggmPuncture G (BitString.block (G s) (finTwoEquiv.symm (α 0)))
                (Fin.tail α)).copath⟩ : PuncturedKey κ d) =
          ggmPuncture G (BitString.block (G s) (finTwoEquiv.symm (α 0))) (Fin.tail α) :=
        PuncturedKey.ext (puncturedPoint_ggmPuncture G _ _).symm rfl
      rw [hsub, ih]
      dsimp only [spvoleSibSums, Fin.tail]
      cases α 0
      · rfl
      · exact add_comm _ _

/-- Peeling the honest off-path level sums `spvoleSibSums G s α` recovers `ggmPuncture G s α`. -/
theorem spvolePeelCopath_sibSums {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (s : BitString κ) (α : BitString d) :
    spvolePeelCopath G α (spvoleSibSums G s α) = ggmPuncture G s α := by
  have h := spvolePeelCopath_sibSumsOfCopath G (ggmPuncture G s α)
  rwa [puncturedPoint_ggmPuncture, spvoleSibSumsOfCopath_ggmPuncture] at h

/-- Closed-form recursion equation for every coordinate of `spvolePeelCopath`: entry `l` equals
`sibSums l` XORed with the off-path subtree sums of earlier peeled co-path entries `j < l`. -/
theorem spvolePeelCopath_copath_eq_sum {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (α : BitString d) (sibSums : Fin d → BitString κ) (l : Fin d) :
    (spvolePeelCopath G α sibSums).copath l =
      sibSums l +
        ∑ j : Fin l.val,
          spvoleSubtreeLevelSum G
            ((spvolePeelCopath G α sibSums).copath ⟨j.val, lt_trans j.isLt l.isLt⟩)
            (l.val - 1 - j.val) (!(α l)) := by
  have h := congrFun (spvoleSibSumsOfCopath_peelCopath G α sibSums) l
  rw [spvoleSibSumsOfCopath_eq_sum, puncturedPoint_spvolePeelCopath] at h
  rw [← h, BitString.add_cancel_right]

@[simp] theorem spvoleEvalPunc_puncturedPoint {κ d : ℕ} {F : Type*} [Zero F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (pk : PuncturedKey κ d) :
    spvoleEvalPunc G leaf pk pk.puncturedPoint = 0 := by
  simp [spvoleEvalPunc]

/-- Evaluating `ggmPuncture G s α` into `F` returns `0` at `α` and `leaf (GGM.evalBits G s x)`
at every `x ≠ α`. -/
theorem spvoleEvalPunc_ggmPuncture {κ d : ℕ} {F : Type*} [Zero F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (s : BitString κ) (α x : BitString d) :
    spvoleEvalPunc G leaf (ggmPuncture G s α) x =
      if x = α then 0 else leaf (GGM.evalBits G s x) := by
  by_cases hx : x = α
  · subst hx
    simp only [↓reduceIte]
    simpa only [puncturedPoint_ggmPuncture] using
      spvoleEvalPunc_puncturedPoint G leaf (ggmPuncture G s x)
  · simp [spvoleEvalPunc, hx, ggmEvalPunc_of_ne G s hx]

/-- Evaluating the peeled punctured key from `spvoleSibSums G s α` returns `0` at `α` and
`leaf (GGM.evalBits G s x)` everywhere else. -/
theorem spvoleEvalPunc_peelCopath_sibSums {κ d : ℕ} {F : Type*} [Zero F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (s : BitString κ) (α x : BitString d) :
    spvoleEvalPunc G leaf (spvolePeelCopath G α (spvoleSibSums G s α)) x =
      if x = α then 0 else leaf (GGM.evalBits G s x) := by
  rw [spvolePeelCopath_sibSums, spvoleEvalPunc_ggmPuncture]

end LevelSumBijection

/-! ## 2. Interactive SPVOLE Records, Execution, Simulators, and Reductions -/

section ProtocolDefinitions

/-- Corrupted VOLE-Receiver (OT-Sender) view in interactive SPVOLE: the GGM root seed `rootSeed`,
scalar base-VOLE tag `wBase`, and Base-OT OT-Sender transcript `trOT`. -/
@[ext] structure SPVOLEReceiverView (κ : ℕ) (F TrOTS : Type) where
  /-- Receiver's GGM tree root seed `s`. -/
  rootSeed : BitString κ
  /-- Receiver's scalar base-VOLE tag `wBase`. -/
  wBase : F
  /-- Base-OT OT-Sender transcript. -/
  trOT : TrOTS
  deriving DecidableEq

/-- Corrupted VOLE-Sender (OT-Receiver) view in interactive SPVOLE: punctured index `alpha`,
base-VOLE shares `(uBase, vBase)`, OT-received sibling level sums `sibSums`, Base-OT OT-Receiver
transcript `trOT`, receiver sum-correction message `msgSum`, and sender output mask `v`. -/
@[ext] structure SPVOLESenderView (κ d : ℕ) (F TrOTR : Type) where
  /-- Sender's punctured index `α : BitString d`. -/
  alpha : BitString d
  /-- Sender's scalar base-VOLE value `uBase`. -/
  uBase : F
  /-- Sender's scalar base-VOLE mask `vBase`. -/
  vBase : F
  /-- OT-received off-path sibling level sums `Fin d → BitString κ`. -/
  sibSums : Fin d → BitString κ
  /-- Base-OT OT-Receiver transcript. -/
  trOT : TrOTR
  /-- Receiver's ring sum-correction message `wBase - ∑ x, leaf (GGM.evalBits G s x)`. -/
  msgSum : F
  /-- Sender's output mask vector `v : BitString d → F`. -/
  v : BitString d → F
  deriving DecidableEq

/-- Joint execution output of interactive SPVOLE, packaging the receiver's tag vector `w`, receiver
view, sender's unit-vector share `u`, sender's mask vector `v`, and sender view. -/
@[ext] structure SPVOLEExecOut (κ d : ℕ) (F TrOTS TrOTR : Type) where
  /-- Receiver's output tag vector `w : BitString d → F`. -/
  w : BitString d → F
  /-- Corrupted VOLE-Receiver view. -/
  receiverView : SPVOLEReceiverView κ F TrOTS
  /-- Sender's single-point unit vector `u : BitString d → F` (`uBase` at `α`, `0` elsewhere). -/
  u : BitString d → F
  /-- Sender's output mask vector `v : BitString d → F`. -/
  v : BitString d → F
  /-- Corrupted VOLE-Sender view. -/
  senderView : SPVOLESenderView κ d F TrOTR
  deriving DecidableEq

/-- Reindex a length-`2 ^ d` SPVOLE execution output by `Fin (2 ^ d)` via
`(BitString.equivFin d).symm`, yielding a `VOLECorrelation F (2 ^ d)`. -/
@[expose] def SPVOLEExecOut.toVOLECorrelation {κ d : ℕ} {F TrOTS TrOTR : Type}
    (out : SPVOLEExecOut κ d F TrOTS TrOTR) (delta : F) : VOLECorrelation F (2 ^ d) :=
  let idx := (BitString.equivFin d).symm
  ⟨out.u ∘ idx, out.v ∘ idx, delta, out.w ∘ idx⟩

/-- Deterministic SPVOLE sender mask vector `v : BitString d → F` peeled from `(sibSums, msgSum)`
using ring subtraction (valid over any commutative ring `F`). -/
@[expose] def spvoleSenderOut {κ d : ℕ} {F : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (vBase : F) (α : BitString d) (sibSums : Fin d → BitString κ) (msgSum : F) :
    BitString d → F :=
  let pk := spvolePeelCopath G α sibSums
  let vPunc := spvoleEvalPunc G leaf pk
  fun x =>
    if x = α then vBase - msgSum - ∑ y ∈ Finset.univ.erase α, vPunc y
    else vPunc x

/-- Full interactive SPVOLE execution from `(G, leaf, ot)` on receiver base tag `wBase` and sender
inputs `(α, uBase, vBase)` over an arbitrary commutative ring `F`. -/
@[expose] noncomputable def spvoleExec {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    (wBase : F) (α : BitString d) (uBase vBase : F) :
    ProbComp (SPVOLEExecOut κ d F TrOTS TrOTR) := do
  let s ← ProbComp.uniform (BitString κ)
  let otRes ← ot.exec (spvoleLevelSums G d s) (fun l => !(α l))
  let w : BitString d → F := fun x => leaf (GGM.evalBits G s x)
  let msgSum : F := wBase - ∑ x : BitString d, w x
  let u : BitString d → F := fun x => if x = α then uBase else 0
  let v := spvoleSenderOut G leaf vBase α otRes.chosen msgSum
  return ⟨w, ⟨s, wBase, otRes.senderTranscript⟩, u, v,
    ⟨α, uBase, vBase, otRes.chosen, otRes.receiverTranscript, msgSum, v⟩⟩

/-- Corrupted VOLE-Receiver (OT-Sender) simulator: samples a fresh GGM root seed `s`, invokes
`simOTS` on `spvoleLevelSums G d s`, and returns `⟨s, wBase, trOT⟩` with no dependence on
`(α, uBase, vBase)`. -/
@[expose] noncomputable def spvoleReceiverSim {κ d : ℕ} {F TrOTS : Type}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (simOTS : (Fin d → Bool → BitString κ) → ProbComp TrOTS) (wBase : F) :
    ProbComp (SPVOLEReceiverView κ F TrOTS) := do
  let s ← ProbComp.uniform (BitString κ)
  let trOT ← simOTS (spvoleLevelSums G d s)
  return ⟨s, wBase, trOT⟩

/-- Corrupted VOLE-Sender (OT-Receiver) simulator: samples a fresh GGM root seed `s'` and an
independent uniform correction message `msgSum ←$ F`, sets `sibSums := spvoleSibSums G s' α`,
invokes `simOTR` on `(fun l => !(α l), sibSums)`, and computes `v := spvoleSenderOut ...` with no
dependence on `(Δ, wBase)`. -/
@[expose] noncomputable def spvoleSenderSim {κ d : ℕ} {F TrOTR : Type} [CommRing F] [Fintype F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    (α : BitString d) (uBase vBase : F) :
    ProbComp (SPVOLESenderView κ d F TrOTR) := do
  let s' ← ProbComp.uniform (BitString κ)
  let msgSum ← ProbComp.uniform F
  let sibSums := spvoleSibSums G s' α
  let trOT ← simOTR (fun l => !(α l)) sibSums
  let v := spvoleSenderOut G leaf vBase α sibSums msgSum
  return ⟨α, uBase, vBase, sibSums, trOT, msgSum, v⟩

/-- Explicit OT-Sender distinguisher constructed from an SPVOLE corrupted-Receiver distinguisher `D`
at root seed `s`. -/
@[expose] def spvoleToOTSenderDist {κ d : ℕ} {F TrOTS : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (wBase : F) (α : BitString d) (vBase : F)
    (D : SPVOLEReceiverView κ F TrOTS × (BitString d → F) → ProbComp Bool)
    (s : BitString κ) : TrOTS × (Fin d → BitString κ) → ProbComp Bool := fun p =>
  let msgSum : F := wBase - ∑ x : BitString d, leaf (GGM.evalBits G s x)
  let v := spvoleSenderOut G leaf vBase α p.2 msgSum
  D (⟨s, wBase, p.1⟩, v)

/-- Explicit OT-Receiver distinguisher constructed from an SPVOLE corrupted-Sender distinguisher `D`
at root seed `s`. -/
@[expose] def spvoleToOTRecvDist {κ d : ℕ} {F TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (wBase : F) (α : BitString d) (uBase vBase : F)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool)
    (s : BitString κ) : (Fin d → BitString κ) × TrOTR → ProbComp Bool := fun p =>
  let w : BitString d → F := fun x => leaf (GGM.evalBits G s x)
  let msgSum : F := wBase - ∑ x : BitString d, w x
  let v := spvoleSenderOut G leaf vBase α p.1 msgSum
  D (⟨α, uBase, vBase, p.1, p.2, msgSum, v⟩, w)

/-- Explicit selective PPRF distinguisher constructed from an SPVOLE corrupted-Sender distinguisher
`D`: reconstructs sibling level sums via `spvoleSibSumsOfCopath`, runs `simOTR`, forms `msgSum`,
`v`, and `w` using `leaf p.2` at `α`, and feeds `(senderView, w)` to `D`. -/
@[expose] def spvoleToPPRFDist {κ d : ℕ} {F TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    (wBase : F) (α : BitString d) (uBase vBase : F)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool)
    (p : PuncturedKey κ d × BitString κ) : ProbComp Bool := do
  let sibSums := spvoleSibSumsOfCopath G p.1
  let trOT ← simOTR (fun l => !(α l)) sibSums
  let vPunc := spvoleEvalPunc G leaf p.1
  let w : BitString d → F := fun x => if x = α then leaf p.2 else vPunc x
  let msgSum : F := wBase - (leaf p.2 + ∑ y ∈ Finset.univ.erase α, vPunc y)
  let v := spvoleSenderOut G leaf vBase α sibSums msgSum
  D (⟨α, uBase, vBase, sibSums, trOT, msgSum, v⟩, w)

end ProtocolDefinitions

/-! ## 3. Correctness and Concrete Semi-Honest Security Reductions -/

section ProtocolProofs

/-- Exact algebraic correctness identity over any commutative ring `F`: when `wBase = uBase * Δ +
vBase` and OT delivers the honest sibling level sums `spvoleSibSums G s α`, `spvoleSenderOut`
yields `leaf (GGM.evalBits G s x) - (if x = α then uBase else 0) * Δ` at every `x : BitString d`.
-/
theorem spvoleSenderOut_eq_honest {κ d : ℕ} {F : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase)
    (s : BitString κ) (α : BitString d) :
    spvoleSenderOut G leaf vBase α (spvoleSibSums G s α)
        (wBase - ∑ x : BitString d, leaf (GGM.evalBits G s x)) =
      fun x => leaf (GGM.evalBits G s x) - (if x = α then uBase else 0) * Δ := by
  funext x
  dsimp only [spvoleSenderOut]
  by_cases hx : x = α
  · subst hx
    have hsum : ∑ y ∈ Finset.univ.erase x,
        spvoleEvalPunc G leaf (spvolePeelCopath G x (spvoleSibSums G s x)) y =
        ∑ y ∈ Finset.univ.erase x, leaf (GGM.evalBits G s y) :=
      Finset.sum_congr rfl fun y hy => by
        simp [spvoleEvalPunc_peelCopath_sibSums, (Finset.mem_erase.mp hy).1]
    have hsplit : ∑ y : BitString d, leaf (GGM.evalBits G s y) =
        leaf (GGM.evalBits G s x) + ∑ y ∈ Finset.univ.erase x, leaf (GGM.evalBits G s y) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)).symm
    simp only [↓reduceIte, hsum, hsplit, hwBase]
    ring
  · simp only [hx, ↓reduceIte, zero_mul, sub_zero, spvoleEvalPunc_peelCopath_sibSums]

/-- **SPVOLE Correctness (pointwise, general `ot.failProb`):** when `wBase = uBase * Δ + vBase`,
the VOLE relation `∀ x, out.w x = out.u x * Δ + out.v x` fails with probability at most
`ot.failProb` over any commutative ring `F`. -/
theorem spvoleExec_correct_prob {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d) :
    (ProbComp.eval (spvoleExec G leaf ot wBase α uBase vBase)).toOuterMeasure
        {out | ∃ x, out.w x ≠ out.u x * Δ + out.v x} ≤
      (ot.failProb : ℝ≥0∞) := by
  simp only [spvoleExec, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun s => ?_
  have hsub :
      (fun otRes : BaseOTResult d (BitString κ) TrOTS TrOTR =>
        let w : BitString d → F := fun x => leaf (GGM.evalBits G s x)
        let msgSum : F := wBase - ∑ x : BitString d, w x
        let u : BitString d → F := fun x => if x = α then uBase else 0
        let v := spvoleSenderOut G leaf vBase α otRes.chosen msgSum
        (⟨w, ⟨s, wBase, otRes.senderTranscript⟩, u, v,
          ⟨α, uBase, vBase, otRes.chosen, otRes.receiverTranscript, msgSum, v⟩⟩ :
          SPVOLEExecOut κ d F TrOTS TrOTR)) ⁻¹'
        {out | ∃ x, out.w x ≠ out.u x * Δ + out.v x} ⊆
      {res | res.chosen ≠ spvoleSibSums G s α} := by
    intro otRes ⟨x, hx⟩ heq
    apply hx
    dsimp only
    rw [heq, spvoleSenderOut_eq_honest G leaf hwBase s α]
    ring
  change ((ProbComp.eval (ot.exec (spvoleLevelSums G d s) (fun l => !(α l)))).map _).toOuterMeasure
      _ ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  exact (MeasureTheory.measure_mono hsub).trans
    (ot.toOuterMeasure_chosen_ne_le (spvoleLevelSums G d s) (fun l => !(α l)))

/-- **SPVOLE Correctness as `VOLECorrelation.Valid`:** `(out.toVOLECorrelation Δ).Valid` fails
with probability at most `ot.failProb`. -/
theorem spvoleExec_correct_prob_valid {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d) :
    (ProbComp.eval (spvoleExec G leaf ot wBase α uBase vBase)).toOuterMeasure
        {out | ¬ (out.toVOLECorrelation Δ).Valid} ≤
      (ot.failProb : ℝ≥0∞) := by
  have heq : {out : SPVOLEExecOut κ d F TrOTS TrOTR | ¬ (out.toVOLECorrelation Δ).Valid} =
      {out | ∃ x, out.w x ≠ out.u x * Δ + out.v x} := by
    ext out
    simp only [Set.mem_ofPred_eq, VOLECorrelation.Valid, SPVOLEExecOut.toVOLECorrelation,
      not_forall]
    exact ⟨fun ⟨i, hi⟩ => ⟨(BitString.equivFin d).symm i, hi⟩,
      fun ⟨x, hx⟩ => ⟨BitString.equivFin d x, by simpa using hx⟩⟩
  rw [heq]
  exact spvoleExec_correct_prob G leaf ot hwBase α

/-- **SPVOLE Support Correctness (`ot.failProb = 0`):** every supported execution produces a
valid length-`2 ^ d` `VOLECorrelation F (2 ^ d)`. -/
theorem spvoleExec_correct {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR) (h0 : ot.failProb = 0)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    {out : SPVOLEExecOut κ d F TrOTS TrOTR}
    (hout : out ∈ (ProbComp.eval (spvoleExec G leaf ot wBase α uBase vBase)).support) :
    (out.toVOLECorrelation Δ).Valid := by
  have hle := spvoleExec_correct_prob_valid G leaf ot hwBase α
  rw [h0, ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff] at hle
  by_contra hbad
  exact Set.disjoint_left.mp hle hout hbad

/-- Exact randomized-root OT identity for the real SPVOLE corrupted-Receiver experiment. -/
theorem spvoleExec_eval_recv_real_eq {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    (wBase : F) (α : BitString d) (uBase vBase : F)
    (D : SPVOLEReceiverView κ F TrOTS × (BitString d → F) → ProbComp Bool) :
    ProbComp.eval (do
        let out ← spvoleExec G leaf ot wBase α uBase vBase
        D (out.receiverView, out.v)) =
      (PMF.uniformOfFintype (BitString κ)).bind fun s =>
        ProbComp.eval (ot.exec (spvoleLevelSums G d s) (fun l => !(α l)) >>= fun r =>
          spvoleToOTSenderDist G leaf wBase α vBase D s (r.senderTranscript, r.chosen)) := by
  simp only [spvoleExec, spvoleToOTSenderDist, pmf_norm, ProbComp.eval_uniform]

/-- Exact randomized-root OT identity for the simulated SPVOLE corrupted-Receiver experiment. -/
theorem spvoleExec_eval_recv_sim_eq {κ d : ℕ} {F TrOTS : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOTS : (Fin d → Bool → BitString κ) → ProbComp TrOTS)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    (D : SPVOLEReceiverView κ F TrOTS × (BitString d → F) → ProbComp Bool) :
    ProbComp.eval (do
        let viewR ← spvoleReceiverSim G simOTS wBase
        D (viewR, fun x =>
          leaf (GGM.evalBits G viewR.rootSeed x) - (if x = α then uBase else 0) * Δ)) =
      (PMF.uniformOfFintype (BitString κ)).bind fun s =>
        ProbComp.eval (simOTS (spvoleLevelSums G d s) >>= fun trS =>
          spvoleToOTSenderDist G leaf wBase α vBase D s (trS, spvoleSibSums G s α)) := by
  simp only [spvoleReceiverSim, spvoleToOTSenderDist, pmf_norm, ProbComp.eval_uniform,
    spvoleSenderOut_eq_honest G leaf hwBase]

/-- **Concrete Semi-Honest Corrupted VOLE-Receiver Reduction (Zero PRG Loss):** compares the real
SPVOLE execution against `spvoleReceiverSim` paired with the honest sender share
`v x = w x - u x * Δ`, bounded unconditionally by the uniform average over root seeds `s` of
`ot.corruptSenderAdvantage` on `spvoleToOTSenderDist`. -/
theorem spvoleExec_corruptReceiverAdvantage_le {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    (simOTS : (Fin d → Bool → BitString κ) → ProbComp TrOTS)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    (D : SPVOLEReceiverView κ F TrOTS × (BitString d → F) → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← spvoleExec G leaf ot wBase α uBase vBase
        D (out.receiverView, out.v))
      (ProbComp.eval do
        let viewR ← spvoleReceiverSim G simOTS wBase
        D (viewR, fun x =>
          leaf (GGM.evalBits G viewR.rootSeed x) - (if x = α then uBase else 0) * Δ)) ≤
      (∑ s : BitString κ,
        ot.corruptSenderAdvantage simOTS (spvoleLevelSums G d s) (fun l => !(α l))
          (spvoleToOTSenderDist G leaf wBase α vBase D s)) /
        Fintype.card (BitString κ) := by
  rw [spvoleExec_eval_recv_real_eq, spvoleExec_eval_recv_sim_eq G leaf simOTS hwBase]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

/-- Exact randomized-root OT identity for the real SPVOLE corrupted-Sender experiment. -/
theorem spvoleExec_eval_sender_real_eq {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    (wBase : F) (α : BitString d) (uBase vBase : F)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool) :
    ProbComp.eval (do
        let out ← spvoleExec G leaf ot wBase α uBase vBase
        D (out.senderView, out.w)) =
      (PMF.uniformOfFintype (BitString κ)).bind fun s =>
        ProbComp.eval (ot.exec (spvoleLevelSums G d s) (fun l => !(α l)) >>= fun r =>
          spvoleToOTRecvDist G leaf wBase α uBase vBase D s (r.chosen, r.receiverTranscript)) := by
  simp only [spvoleExec, spvoleToOTRecvDist, pmf_norm, ProbComp.eval_uniform]

/-- Exact identity equating the OT-simulated SPVOLE corrupted-Sender hybrid with `spvoleToPPRFDist`
fed from `pprfRealDist G α`. -/
theorem spvoleExec_eval_sender_otSim_eq {κ d : ℕ} {F TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    (wBase : F) (α : BitString d) (uBase vBase : F)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool) :
    (PMF.uniformOfFintype (BitString κ)).bind (fun s =>
        ProbComp.eval (simOTR (fun l => !(α l)) (spvoleSibSums G s α) >>= fun trR =>
          spvoleToOTRecvDist G leaf wBase α uBase vBase D s
            (spvoleSibSums G s α, trR))) =
      (pprfRealDist G α).bind fun p =>
        ProbComp.eval (spvoleToPPRFDist G leaf simOTR wBase α uBase vBase D p) := by
  simp only [pprfRealDist, spvoleToPPRFDist, spvoleToOTRecvDist, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  have hw : (fun x => if x = α then leaf (GGM.evalBits G s α)
      else spvoleEvalPunc G leaf (ggmPuncture G s α) x) =
      fun x => leaf (GGM.evalBits G s x) := by
    funext x
    by_cases hx : x = α
    · subst hx; simp
    · simp [hx, spvoleEvalPunc_ggmPuncture]
  have hsum : leaf (GGM.evalBits G s α) +
      ∑ y ∈ Finset.univ.erase α, spvoleEvalPunc G leaf (ggmPuncture G s α) y =
      ∑ x : BitString d, leaf (GGM.evalBits G s x) := by
    have herase : ∑ y ∈ Finset.univ.erase α, spvoleEvalPunc G leaf (ggmPuncture G s α) y =
        ∑ y ∈ Finset.univ.erase α, leaf (GGM.evalBits G s y) :=
      Finset.sum_congr rfl fun y hy => by
        simp [spvoleEvalPunc_ggmPuncture, (Finset.mem_erase.mp hy).1]
    rw [herase, Finset.add_sum_erase Finset.univ (fun x => leaf (GGM.evalBits G s x))
      (Finset.mem_univ α)]
  simp only [spvoleSibSumsOfCopath_ggmPuncture, hw, hsum]

/-- Exact bijection equating `spvoleToPPRFDist` on `pprfIdealDist G α` with `spvoleSenderSim`
paired with the honest receiver share `w x = u x * Δ + v x` over any finite commutative ring `F`.
-/
theorem spvoleToPPRFDist_ideal_eq_sim {κ d : ℕ} {F TrOTR : Type} [CommRing F] [Fintype F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leafEquiv : BitString κ ≃ F)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool) :
    (pprfIdealDist G α).bind (fun p =>
        ProbComp.eval (spvoleToPPRFDist G leafEquiv simOTR wBase α uBase vBase D p)) =
      ProbComp.eval (do
        let viewS ← spvoleSenderSim G leafEquiv simOTR α uBase vBase
        D (viewS, fun x => (if x = α then uBase else 0) * Δ + viewS.v x)) := by
  simp only [pprfIdealDist, spvoleToPPRFDist, spvoleSenderSim, pmf_norm, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun s' => ?_)
  set S : F := ∑ y ∈ Finset.univ.erase α, spvoleEvalPunc G leafEquiv (ggmPuncture G s' α) y
  let eMsg : BitString κ ≃ F := leafEquiv.trans
    { toFun := fun t => wBase - (t + S)
      invFun := fun m => wBase - m - S
      left_inv := fun t => by ring
      right_inv := fun m => by ring }
  relabel_uniform eMsg with y
  simp only [spvoleSibSumsOfCopath_ggmPuncture]
  refine congrArg (PMF.bind _) (funext fun trOT => ?_)
  have hw : (fun x => if x = α then leafEquiv y
      else spvoleEvalPunc G leafEquiv (ggmPuncture G s' α) x) =
      fun x => (if x = α then uBase else 0) * Δ +
        spvoleSenderOut G leafEquiv vBase α (spvoleSibSums G s' α) (eMsg y) x := by
    funext x
    dsimp only [spvoleSenderOut, eMsg, S]
    rw [spvolePeelCopath_sibSums]
    by_cases hx : x = α
    · subst hx
      simp only [↓reduceIte, Equiv.trans_apply, Equiv.coe_fn_mk, hwBase]
      ring
    · simp [hx]
  simp only [hw, eMsg, Equiv.trans_apply, Equiv.coe_fn_mk, S]

/-- **Concrete Semi-Honest Corrupted VOLE-Sender Reduction:** over any finite commutative ring `F`
with leaf bijection `leafEquiv : BitString κ ≃ F`, compares the real SPVOLE execution against
`spvoleSenderSim` paired with `w x = u x * Δ + viewS.v x`, bounded by the uniform average of
`ot.corruptReceiverAdvantage` on `spvoleToOTRecvDist` plus the selective PPRF distinguishing
advantage of `spvoleToPPRFDist` between `pprfRealDist G α` and `pprfIdealDist G α`. -/
theorem spvoleExec_corruptSenderAdvantage_le {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    [Fintype F] (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (leafEquiv : BitString κ ≃ F) (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← spvoleExec G leafEquiv ot wBase α uBase vBase
        D (out.senderView, out.w))
      (ProbComp.eval do
        let viewS ← spvoleSenderSim G leafEquiv simOTR α uBase vBase
        D (viewS, fun x => (if x = α then uBase else 0) * Δ + viewS.v x)) ≤
      (∑ s : BitString κ,
        ot.corruptReceiverAdvantage simOTR (spvoleLevelSums G d s) (fun l => !(α l))
          (spvoleToOTRecvDist G leafEquiv wBase α uBase vBase D s)) /
        Fintype.card (BitString κ) +
      Game.advantage
        ((pprfRealDist G α).bind fun p =>
          ProbComp.eval (spvoleToPPRFDist G leafEquiv simOTR wBase α uBase vBase D p))
        ((pprfIdealDist G α).bind fun p =>
          ProbComp.eval (spvoleToPPRFDist G leafEquiv simOTR wBase α uBase vBase D p)) := by
  rw [spvoleExec_eval_sender_real_eq, ← spvoleToPPRFDist_ideal_eq_sim G leafEquiv simOTR hwBase]
  refine (Game.advantage_triangle _ ((pprfRealDist G α).bind fun p =>
      ProbComp.eval (spvoleToPPRFDist G leafEquiv simOTR wBase α uBase vBase D p)) _).trans ?_
  refine add_le_add ?_ le_rfl
  rw [← spvoleExec_eval_sender_otSim_eq G leafEquiv simOTR wBase α uBase vBase D]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

end ProtocolProofs

end Cslib.Crypto.Protocols.VOLE
