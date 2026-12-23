/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao
public import CslibFrontier.Crypto.Protocols.MPC.Yao.Security
public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.PrvSim
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Privacy
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Steps for Yao's protocol in the ideal OT hybrid model over concrete garbling schemes

This module instantiates `Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure` and
`Scheme.PrvSimSecureUniversal.yaoHybridSemiHonestSecure` as steps in the ideal `batchOTWorld`
oblivious-transfer hybrid model (#6045), rather than plain-model Theorem 7 of [LindellPinkas2009]
(ePrint 2004/175, §4.2, p. 15) or Theorem 14 of [BellareHoangRogaway2012] (§7.1, p. 35), which
compose with a concrete semi-honest 1-out-of-2 oblivious-transfer protocol, for the library's two
garbling schemes whose `prv.sim` simulator `simWord` serves every adversary:

* `PseudorandomFunction.yaoOneSidedHybridSemiHonestSecure_pointPermute` and
  `PseudorandomFunction.yaoHybridSemiHonestSecure_pointPermute`: point-and-permute garbling
  `PointPermute.scheme family` of valid conventional circuits, with the topology as side
  information, for every pseudorandom function `family`;
* `CircularCorrelationRobust.yaoOneSidedHybridSemiHonestSecure_halfGates` and
  `CircularCorrelationRobust.yaoHybridSemiHonestSecure_halfGates`: half-gates garbling
  `HalfGates.scheme hash` of XOR–AND circuits, with the circuit as side information, for every
  circular correlation robust hash family `hash`.

Each rests only on its named assumption, `PseudorandomFunction` or `CircularCorrelationRobust`,
both standard, with the public parameters drawn by a PPT sampler: the novel
`Scheme.PrvSimSecureUniversal` is proved here for the scheme, not assumed. All four are steps in
the ideal `batchOTWorld` oblivious-transfer hybrid model (#6045), with the other deviations that
`Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure` and
`Scheme.PrvSimSecureUniversal.yaoHybridSemiHonestSecure` list. Neither scheme is the
double-encryption construction of [LindellPinkas2009] (§4.1, p. 12): point-and-permute garbling is
this library's variant of `Garble1` of [BellareHoangRogaway2012], and half-gates garbling is the
scheme of [ZahurRosulekEvans2015] with the differences that
`CircularCorrelationRobust.prvSim_halfGates` lists.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.PointPermuteYaoViewInput`,
  `Cslib.Crypto.Protocols.MPC.Yao.encPointPermuteYaoViewInput`: bundled typed garbled-circuit
  view input and machine encoding for `MPC.yaoEvaluatorDistinguisher` and
  `MPC.yaoBothEvaluatorDistinguisher` over `PointPermute.scheme`.

## Main results

* `Cslib.Crypto.PseudorandomFunction.yaoOneSidedHybridSemiHonestSecure_pointPermute`
* `Cslib.Crypto.CircularCorrelationRobust.yaoOneSidedHybridSemiHonestSecure_halfGates`
* `Cslib.Crypto.PseudorandomFunction.yaoHybridSemiHonestSecure_pointPermute`
* `Cslib.Crypto.CircularCorrelationRobust.yaoHybridSemiHonestSecure_halfGates`
* `Cslib.Crypto.Protocols.MPC.Yao.eval_prvSimExperiment_oneSidedEvaluatorToPrvSim_pointPermute`,
  `Cslib.Crypto.Protocols.MPC.Yao.eval_prvSimExperiment_evaluatorToPrvSim_pointPermute`: exact
  both-world (`b : Bool`) game equalities linking the certified word-level reductions
  `Yao.oneSidedEvaluatorToPrvSim` and `Yao.evaluatorToPrvSim` over `PointPermute.scheme` to the
  typed per-instance distinguishers `MPC.yaoEvaluatorDistinguisher` and
  `MPC.yaoBothEvaluatorDistinguisher`.
* `Cslib.Crypto.Protocols.MPC.Yao.isPPTOn_yaoEvaluatorDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPTOn_yaoBothEvaluatorDistinguisher`: direct uniform
  strict-PPT certificates for `MPC.yaoEvaluatorDistinguisher` and
  `MPC.yaoBothEvaluatorDistinguisher` on `PointPermuteYaoViewInput`.

## References

* [Y. Lindell, B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009], cited in the ePrint version 2004/175 of June 26, 2006:
  §4.1 (p. 12) and Protocol 2 & Theorem 7 (§4.2, p. 15).
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012],
  §3.4 (p. 9) and §7.1 (Fig. 16, p. 34; Theorem 14, p. 35).
* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015], §2 (p. 5) and §4.1 (pp. 10–12).
-/

public section

namespace Cslib.Crypto

open Garbling Protocols.MPC Probability Turing.MultiTapeTM

private theorem prvSimUniversal_pointPermute {family : List Bool → List Bool → List Bool}
    (h : PseudorandomFunction family) :
    (PointPermute.scheme family).PrvSimSecureUniversal phiTopo encValidCircuit encValidTopo :=
  ⟨PointPermute.simWord family, PointPermute.isPPTOn_simWord h.polyTime,
    fun _ _ _ hB => h.negligible_prvSimAdvantage_simWord hB⟩

private theorem prvSimUniversal_halfGates {hash : List Bool → List Bool → List Bool}
    (h : CircularCorrelationRobust hash) :
    (HalfGates.scheme hash).PrvSimSecureUniversal (SideInfo.circ (HalfGates.scheme hash))
      encXorAndCircuit encXorAndCircuit :=
  ⟨HalfGates.simWord hash, HalfGates.isPPTOn_simWord h.polyTime,
    fun _ _ _ hB => h.negligible_prvSimAdvantage_simWord hB⟩

/-- Step in the ideal `batchOTWorld` oblivious-transfer hybrid model (#6045), not plain-model
Theorem 7 of [LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15) or Theorem 14 of
[BellareHoangRogaway2012] (§7.1, p. 35), which compose with a concrete semi-honest 1-out-of-2
oblivious-transfer protocol: one-sided Yao's protocol (`Yao.oneSidedFamily`, where party `0`
outputs `[]` and party `1` outputs the decoded circuit result) over point-and-permute garbling is
semi-honest secure in the `batchOTWorld` hybrid across every static coalition `I : Finset (Fin 2)`,
for every pseudorandom function `family` and every PPT sampler of the public parameters, with the
other deviations that `Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure` lists. The
garbling simulator is `PointPermute.simWord family`
(`PseudorandomFunction.negligible_prvSimAdvantage_simWord`), with the topology as side
information. -/
theorem PseudorandomFunction.yaoOneSidedHybridSemiHonestSecure_pointPermute
    {family : List Bool → List Bool → List Bool} (h : PseudorandomFunction family)
    {samp : ℕ → ProbComp (Yao.Params (PointPermute.scheme family))}
    (hsamp : IsPPTOn encUnary (Yao.encParams encValidCircuit) samp) (I : Finset (Fin 2)) :
    (Yao.oneSidedFamily (PointPermute.scheme family)).SemiHonestSecure
      (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
      (fun _ c => Yao.oneSidedFunctionality (PointPermute.scheme family) c)
      (fun n => ProbComp.eval (samp n)) I (Yao.oneSidedEncoding _ encValidCircuit) := by
  by_cases hI : I = {1}
  · subst hI
    have heff := PointPermute.scheme_isEfficient h.polyTime
    refine ⟨Yao.oneSidedEvaluatorSim _ phiTopo (PointPermute.simWord family),
      Yao.isPPT_oneSidedEvaluatorSim heff.inLen phiTopo_polyTime
        (PointPermute.isPPTOn_simWord h.polyTime), fun Z hZ =>
      negligible_of_eventually_le (h.negligible_prvSimAdvantage_simWord
        (Yao.isPPT_oneSidedEvaluatorToPrvSim heff.inLen heff.ev hsamp hZ)) ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [Yao.advantage_oneSidedEvaluator_eq rfl (PointPermute.scheme_isValid family).correct hn]
  · exact (prvSimUniversal_pointPermute h).yaoOneSidedHybridSemiHonestSecure
      (PointPermute.scheme_isEfficient h.polyTime) rfl (PointPermute.scheme_isValid family).correct
      phiTopo_polyTime hsamp I

/-- Step in the ideal `batchOTWorld` oblivious-transfer hybrid model (#6045), not plain-model
Theorem 7 of [LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15) or Theorem 14 of
[BellareHoangRogaway2012] (§7.1, p. 35), which compose with a concrete semi-honest 1-out-of-2
oblivious-transfer protocol: one-sided Yao's protocol (`Yao.oneSidedFamily`, where party `0`
outputs `[]` and party `1` outputs the decoded circuit result) over half-gates garbling is
semi-honest secure in the `batchOTWorld` hybrid across every static coalition `I : Finset (Fin 2)`,
for every circular correlation robust hash family `hash` and every PPT sampler of the public
parameters, with the other deviations that
`Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure` lists. The garbling simulator is
`HalfGates.simWord hash` (`CircularCorrelationRobust.negligible_prvSimAdvantage_simWord`), with the
circuit as side information. -/
theorem CircularCorrelationRobust.yaoOneSidedHybridSemiHonestSecure_halfGates
    {hash : List Bool → List Bool → List Bool} (h : CircularCorrelationRobust hash)
    {samp : ℕ → ProbComp (Yao.Params (HalfGates.scheme hash))}
    (hsamp : IsPPTOn encUnary (Yao.encParams encXorAndCircuit) samp) (I : Finset (Fin 2)) :
    (Yao.oneSidedFamily (HalfGates.scheme hash)).SemiHonestSecure
      (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
      (fun _ c => Yao.oneSidedFunctionality (HalfGates.scheme hash) c)
      (fun n => ProbComp.eval (samp n)) I (Yao.oneSidedEncoding _ encXorAndCircuit) :=
  (prvSimUniversal_halfGates h).yaoOneSidedHybridSemiHonestSecure
    (HalfGates.scheme_isEfficient h.polyTime) rfl (HalfGates.scheme_correct hash) .id' hsamp I

/-- Step in the ideal `batchOTWorld` oblivious-transfer hybrid model (#6045), not plain-model
Theorem 7 of [LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15, which composes with a concrete
semi-honest 1-out-of-2 oblivious-transfer protocol): Yao's protocol over point-and-permute
garbling is semi-honest secure in the `batchOTWorld` hybrid against the corruption of either
party, for every pseudorandom function `family` and every PPT sampler of the public parameters,
with the other deviations that `Scheme.PrvSimSecureUniversal.yaoHybridSemiHonestSecure` lists. The
garbling simulator is `PointPermute.simWord family`, which serves every adversary
(`PseudorandomFunction.negligible_prvSimAdvantage_simWord`), with the topology as side
information. -/
theorem PseudorandomFunction.yaoHybridSemiHonestSecure_pointPermute
    {family : List Bool → List Bool → List Bool} (h : PseudorandomFunction family)
    {samp : ℕ → ProbComp (Yao.Params (PointPermute.scheme family))}
    (hsamp : IsPPTOn encUnary (Yao.encParams encValidCircuit) samp) (i : Fin 2) :
    (Yao.family (PointPermute.scheme family)).SemiHonestSecure
      (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
      (fun _ c => Yao.functionality (PointPermute.scheme family) c)
      (fun n => ProbComp.eval (samp n)) {i} (Yao.encoding _ encValidCircuit) := by
  fin_cases i
  · exact Yao.hybridSemiHonestSecure_garbler
      (PointPermute.scheme_isEfficient h.polyTime).coins rfl
      (PointPermute.scheme_isValid family).correct _
  · change (Yao.family (PointPermute.scheme family)).SemiHonestSecure _ _ _ {1} _
    have heff := PointPermute.scheme_isEfficient h.polyTime
    refine ⟨Yao.evaluatorSim _ phiTopo (PointPermute.simWord family),
      Yao.isPPT_evaluatorSim heff.inLen phiTopo_polyTime
        (PointPermute.isPPTOn_simWord h.polyTime), fun Z hZ =>
      negligible_of_eventually_le (h.negligible_prvSimAdvantage_simWord
        (Yao.isPPT_evaluatorToPrvSim heff.inLen heff.ev hsamp hZ)) ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [Yao.advantage_evaluator_eq rfl (PointPermute.scheme_isValid family).correct hn]

/-- Step in the ideal `batchOTWorld` oblivious-transfer hybrid model (#6045), not plain-model
Theorem 7 of [LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15, which composes with a concrete
semi-honest 1-out-of-2 oblivious-transfer protocol): Yao's protocol over half-gates garbling is
semi-honest secure in the `batchOTWorld` hybrid against the corruption of either party, for every
circular correlation robust hash family `hash` and every PPT sampler of the public parameters,
with the other deviations that `Scheme.PrvSimSecureUniversal.yaoHybridSemiHonestSecure` lists. The
garbling simulator is `HalfGates.simWord hash`, which serves every adversary
(`CircularCorrelationRobust.negligible_prvSimAdvantage_simWord`), with the circuit as side
information. -/
theorem CircularCorrelationRobust.yaoHybridSemiHonestSecure_halfGates
    {hash : List Bool → List Bool → List Bool} (h : CircularCorrelationRobust hash)
    {samp : ℕ → ProbComp (Yao.Params (HalfGates.scheme hash))}
    (hsamp : IsPPTOn encUnary (Yao.encParams encXorAndCircuit) samp) (i : Fin 2) :
    (Yao.family (HalfGates.scheme hash)).SemiHonestSecure
      (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
      (fun _ c => Yao.functionality (HalfGates.scheme hash) c)
      (fun n => ProbComp.eval (samp n)) {i} (Yao.encoding _ encXorAndCircuit) :=
  (prvSimUniversal_halfGates h).yaoHybridSemiHonestSecure
    (HalfGates.scheme_isEfficient h.polyTime) rfl (HalfGates.scheme_correct hash) .id' hsamp i

/-! ### Linking the typed point-and-permute Yao distinguishers to the certified word reductions -/

namespace Protocols.MPC.Yao

/-- The conventional circuit of `c.fn` viewed with `c.garblerLen + c.evaluatorLen` inputs. -/
@[expose] noncomputable def pointPermuteSplitCircuit {prf : List Bool → List Bool → List Bool}
    (c : Params (PointPermute.scheme prf)) :
    Circuits.Circuit (Circuits.fullSignature 2 Bool) (c.garblerLen + c.evaluatorLen) c.fn.val.m :=
  (Nat.add_sub_of_le c.garblerLen_le : c.garblerLen + c.evaluatorLen = c.fn.val.n).symm ▸
    ConventionalCircuit.toCircuit c.fn

/-- The `PointPermute.slotTweak` map transported to `pointPermuteSplitCircuit c`. -/
@[expose] noncomputable def pointPermuteSplitTweak {prf : List Bool → List Bool → List Bool}
    (k : ℕ) (c : Params (PointPermute.scheme prf)) :
    Garbling.Slot (pointPermuteSplitCircuit c).topology → BitString k :=
  Eq.rec (motive := fun m (hm : c.fn.val.n = m) =>
      Garbling.Slot (hm ▸ ConventionalCircuit.toCircuit c.fn).topology → BitString k)
    (PointPermute.slotTweak (ConventionalCircuit.toCircuit c.fn).topology k)
    (Nat.add_sub_of_le c.garblerLen_le : c.garblerLen + c.evaluatorLen = c.fn.val.n).symm

/-- Typed one-sided Yao distinguisher induced by a word-level `Yao.oneSidedFamily` environment `Z`
at parameter `k`, circuit parameters `c`, and saved state `st`. -/
@[expose] noncomputable def pointPermuteOneSidedTypedDistinguisher
    {prf : List Bool → List Bool → List Bool} (k : ℕ) (c : Params (PointPermute.scheme prf))
    (st : List Bool) {setup : ℕ → PMF (Params (PointPermute.scheme prf))}
    (Z : Environment (oneSidedFamily (PointPermute.scheme prf)) setup {1})
    (r : ((i : ({1} : Finset (Fin 2))) → PartyView (YaoIn c.garblerLen c.evaluatorLen)
        (YaoCoins (pointPermuteSplitCircuit c) (BitString (k + 1)))
        (yaoSchedule (pointPermuteSplitCircuit c) (BitString (k + 1))) i) ×
      ((i : Fin 2) → YaoOut c.fn.val.m i)) : ProbComp Bool :=
  let v := r.1 ⟨1, Finset.mem_singleton_self 1⟩
  let (msg, ot, _) := v.received
  let V : Garbling.View (pointPermuteSplitCircuit c).topology (BitString (k + 1)) :=
    ⟨(msg rfl).table, Fin.append (msg rfl).labels (ot 1 rfl), (msg rfl).decoding⟩
  let V' : Garbling.View (ConventionalCircuit.toCircuit c.fn).topology (BitString (k + 1)) :=
    Eq.rec (motive := fun m (hm : c.fn.val.n = m) =>
        Garbling.View (hm ▸ ConventionalCircuit.toCircuit c.fn).topology (BitString (k + 1)) →
        Garbling.View (ConventionalCircuit.toCircuit c.fn).topology (BitString (k + 1)))
      id (Nat.add_sub_of_le c.garblerLen_le : c.garblerLen + c.evaluatorLen = c.fn.val.n).symm V
  Z.guess k c st
    (singletonView (oneSidedViewOfPrvView c v.input (PointPermute.viewWord k _ V')),
      oneSidedOutputs (List.ofFn (r.2 1)))

/-- Typed two-output Yao distinguisher induced by a word-level `Yao.family` environment `Z` at
parameter `k`, circuit parameters `c`, and saved state `st`. -/
@[expose] noncomputable def pointPermuteBothTypedDistinguisher
    {prf : List Bool → List Bool → List Bool} (k : ℕ) (c : Params (PointPermute.scheme prf))
    (st : List Bool) {setup : ℕ → PMF (Params (PointPermute.scheme prf))}
    (Z : Environment (Yao.family (PointPermute.scheme prf)) setup {1})
    (r : ((i : ({1} : Finset (Fin 2))) → PartyView (YaoIn c.garblerLen c.evaluatorLen)
        (YaoCoins (pointPermuteSplitCircuit c) (BitString (k + 1)))
        (yaoBothSchedule (pointPermuteSplitCircuit c) (BitString (k + 1))) i) ×
      (Fin 2 → Fin c.fn.val.m → Bool)) : ProbComp Bool :=
  let v := r.1 ⟨1, Finset.mem_singleton_self 1⟩
  let (r₀, _) := Schedule.Received.split (sc₁ := yaoSchedule (pointPermuteSplitCircuit c)
    (BitString (k + 1))) v.received
  let (msg, ot, _) := r₀
  let V : Garbling.View (pointPermuteSplitCircuit c).topology (BitString (k + 1)) :=
    ⟨(msg rfl).table, Fin.append (msg rfl).labels (ot 1 rfl), (msg rfl).decoding⟩
  let V' : Garbling.View (ConventionalCircuit.toCircuit c.fn).topology (BitString (k + 1)) :=
    Eq.rec (motive := fun m (hm : c.fn.val.n = m) =>
        Garbling.View (hm ▸ ConventionalCircuit.toCircuit c.fn).topology (BitString (k + 1)) →
        Garbling.View (ConventionalCircuit.toCircuit c.fn).topology (BitString (k + 1)))
      id (Nat.add_sub_of_le c.garblerLen_le : c.garblerLen + c.evaluatorLen = c.fn.val.n).symm V
  Z.guess k c st
    (singletonView (viewOfPrvView c v.input (PointPermute.viewWord k _ V')),
      fun _ => List.ofFn (r.2 1))

private theorem garblingView_mk_append {n₀ n₁ m s : ℕ}
    {τ : Circuits.Circuit.Topology (n₀ + n₁) m s} {K : Type} (V : Garbling.View τ K) :
    (⟨V.table, Fin.append (fun i => V.input (Fin.castAdd n₁ i))
        (fun j => V.input (Fin.natAdd n₀ j)), V.decoding⟩ : Garbling.View τ K) = V := by
  cases V with
  | mk table input decoding =>
    simp only [Garbling.View.mk.injEq, true_and, and_true]
    funext i
    exact Fin.addCases (fun a => by simp) (fun b => by simp) i

private theorem ofList_append_ofFn {n₀ n₁ : ℕ} (x₀ : BitString n₀) (x₁ : BitString n₁) :
    BitString.ofList (n₀ + n₁) (List.ofFn x₀ ++ List.ofFn x₁) = Fin.append x₀ x₁ := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · simp [BitString.ofList, List.getD_eq_getElem?_getD]

private theorem list_ofFn_eval_pointPermuteSplitCircuit {prf : List Bool → List Bool → List Bool}
    (c : Params (PointPermute.scheme prf)) (x : (i : Fin 2) → Input c i) :
    List.ofFn ((pointPermuteSplitCircuit c).eval Circuits.fullInterpretation (yaoInput x)) =
      (PointPermute.scheme prf).ev c.fn (circuitInput x) := by
  have hcast : ∀ {n₀ n₁ N m : ℕ} (hN : n₀ + n₁ = N)
      (C : Circuits.Circuit (Circuits.fullSignature 2 Bool) N m)
      (x₀ : BitString n₀) (x₁ : BitString n₁),
      (hN.symm ▸ C).eval Circuits.fullInterpretation (Fin.append x₀ x₁) =
        C.eval Circuits.fullInterpretation
          (BitString.ofList N (List.ofFn x₀ ++ List.ofFn x₁)) := by
    intro n₀ n₁ N m hN C x₀ x₁
    subst hN
    rw [ofList_append_ofFn]
  have hN : c.garblerLen + c.evaluatorLen = c.fn.val.n := Nat.add_sub_of_le c.garblerLen_le
  exact (congrArg List.ofFn (hcast (N := c.fn.val.n) hN
    (ConventionalCircuit.toCircuit c.fn) (x 0) (x 1))).trans (by
      rw [ConventionalCircuit.eval_toCircuit]
      exact congrArg c.fn.val.evalCirc
        (BitString.ofFn_ofList (n := c.fn.val.n) (length_circuitInput x)))

private theorem pointPermute_split_world_eq
    {prf : List Bool → List Bool → List Bool} (k : ℕ) (c : Params (PointPermute.scheme prf))
    (x : (i : Fin 2) → Input c i) (g : PrvView → ProbComp Bool)
    (D : Garbling.View (pointPermuteSplitCircuit c).topology (BitString (k + 1)) → ProbComp Bool)
    (hD : ∀ V, D V = g (PointPermute.viewWord k _ (Eq.rec
      (motive := fun m (hm : c.fn.val.n = m) =>
        Garbling.View (hm ▸ ConventionalCircuit.toCircuit c.fn).topology (BitString (k + 1)) →
        Garbling.View (ConventionalCircuit.toCircuit c.fn).topology (BitString (k + 1)))
      id (Nat.add_sub_of_le c.garblerLen_le : c.garblerLen + c.evaluatorLen = c.fn.val.n).symm V)))
    (b : Bool) :
    (ProbComp.eval (if b then (PointPermute.scheme prf).prvView k ⟨c.fn, circuitInput x⟩
        else PointPermute.simWord prf k ((PointPermute.scheme prf).ev c.fn (circuitInput x))
          (phiTopo.phi c.fn))).bind (fun V => ProbComp.eval (g V)) =
      if b then
        realGame (pointPermuteSplitCircuit c) Circuits.fullInterpretation
          (PRF.label (PRF.atLevel prf (k + 1))) (pointPermuteSplitTweak k c) (yaoInput x) D
      else
        simGame (pointPermuteSplitCircuit c) Circuits.fullInterpretation
          (PRF.label (PRF.atLevel prf (k + 1))) (pointPermuteSplitTweak k c) (yaoInput x) D := by
  have haux : ∀ {n₀ n₁ N m : ℕ} (hN : n₀ + n₁ = N)
      (C : Circuits.Circuit (Circuits.fullSignature 2 Bool) N m)
      (tw : Garbling.Slot C.topology → BitString k) (x₀ : BitString n₀) (x₁ : BitString n₁)
      (g' : Garbling.View C.topology (BitString (k + 1)) → ProbComp Bool)
      (D' : Garbling.View (hN.symm ▸ C).topology (BitString (k + 1)) → ProbComp Bool),
      (∀ V, D' V = g' (Eq.rec (motive := fun m (hm : N = m) =>
          Garbling.View (hm ▸ C).topology (BitString (k + 1)) →
          Garbling.View C.topology (BitString (k + 1))) id hN.symm V)) →
      (if b then
        (ProbComp.eval (garble C Circuits.fullInterpretation
          (PRF.label (PRF.atLevel prf (k + 1))) tw)).bind fun G =>
            ProbComp.eval (g' (G.view (BitString.ofList N (List.ofFn x₀ ++ List.ofFn x₁))))
      else
        (ProbComp.eval (simulate C.topology (PRF.label (PRF.atLevel prf (k + 1))) tw
          (C.eval Circuits.fullInterpretation
            (BitString.ofList N (List.ofFn x₀ ++ List.ofFn x₁))))).bind fun V =>
            ProbComp.eval (g' V)) =
        if b then
          realGame (hN.symm ▸ C) Circuits.fullInterpretation
            (PRF.label (PRF.atLevel prf (k + 1)))
            (Eq.rec (motive := fun m (hm : N = m) =>
              Garbling.Slot (hm ▸ C).topology → BitString k) tw hN.symm)
            (Fin.append x₀ x₁) D'
        else
          simGame (hN.symm ▸ C) Circuits.fullInterpretation
            (PRF.label (PRF.atLevel prf (k + 1)))
            (Eq.rec (motive := fun m (hm : N = m) =>
              Garbling.Slot (hm ▸ C).topology → BitString k) tw hN.symm)
            (Fin.append x₀ x₁) D' := by
    intro n₀ n₁ N m hN C tw x₀ x₁ g' D' hD'
    subst hN
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, realGame, simGame,
      ofList_append_ofFn, hD', id_eq, ProbComp.eval_bind]
  have hy : BitString.ofList c.fn.val.m ((PointPermute.scheme prf).ev c.fn (circuitInput x)) =
      (ConventionalCircuit.toCircuit c.fn).eval Circuits.fullInterpretation
        (BitString.ofList c.fn.val.n (circuitInput x)) := by
    rw [← BitString.ofList_ofFn (bits := (ConventionalCircuit.toCircuit c.fn).eval _ _),
      ConventionalCircuit.eval_toCircuit,
      BitString.ofFn_ofList (n := c.fn.val.n) (length_circuitInput x)]
    rfl
  have hlaw := haux (Nat.add_sub_of_le c.garblerLen_le : c.garblerLen + c.evaluatorLen = c.fn.val.n)
    (ConventionalCircuit.toCircuit c.fn)
    (PointPermute.slotTweak (ConventionalCircuit.toCircuit c.fn).topology k) (x 0) (x 1)
    (fun V => g (PointPermute.viewWord k _ V)) D hD
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, PointPermute.eval_simWord, hy, pmf_norm] at hlaw ⊢
    exact hlaw
  · simp only [↓reduceIte, PointPermute.eval_prvView prf k c.fn (length_circuitInput x),
      pmf_norm] at hlaw ⊢
    exact hlaw

/-- Exact both-world (`b : Bool`) game equality linking the certified word-level reduction
`Yao.oneSidedEvaluatorToPrvSim` over `PointPermute.scheme` to the typed per-instance
distinguisher `MPC.yaoEvaluatorDistinguisher` across both `Garbling.realGame` (`b = true`) and
`Garbling.simGame` (`b = false`). -/
theorem eval_prvSimExperiment_oneSidedEvaluatorToPrvSim_pointPermute
    (prf : List Bool → List Bool → List Bool)
    (samp : ℕ → ProbComp (Params (PointPermute.scheme prf)))
    (Z : Environment (oneSidedFamily (PointPermute.scheme prf))
      (fun n => ProbComp.eval (samp n)) {1}) (k : ℕ) (b : Bool) :
    ProbComp.eval (prvSimExperiment (PointPermute.scheme prf) phiTopo k
        (PointPermute.simWord prf k) (oneSidedEvaluatorToPrvSim samp Z k) b) =
      (ProbComp.eval (samp k)).bind fun c => open scoped Classical in
        if hc : c ∈ (ProbComp.eval (samp k)).support then
          (ProbComp.eval (Z.choose k c hc)).bind fun ch =>
            if b then
              realGame (pointPermuteSplitCircuit c) Circuits.fullInterpretation
                (PRF.label (PRF.atLevel prf (k + 1))) (pointPermuteSplitTweak k c)
                (yaoInput ch.inputs)
                (yaoEvaluatorDistinguisher (pointPermuteSplitCircuit c) (ch.inputs 1)
                  ((pointPermuteSplitCircuit c).eval Circuits.fullInterpretation
                    (yaoInput ch.inputs))
                  (pointPermuteOneSidedTypedDistinguisher k c ch.state Z))
            else
              simGame (pointPermuteSplitCircuit c) Circuits.fullInterpretation
                (PRF.label (PRF.atLevel prf (k + 1))) (pointPermuteSplitTweak k c)
                (yaoInput ch.inputs)
                (yaoEvaluatorDistinguisher (pointPermuteSplitCircuit c) (ch.inputs 1)
                  ((pointPermuteSplitCircuit c).eval Circuits.fullInterpretation
                    (yaoInput ch.inputs))
                  (pointPermuteOneSidedTypedDistinguisher k c ch.state Z))
        else PMF.pure false := by
  simp only [prvSimExperiment, oneSidedEvaluatorToPrvSim, pmf_norm]
  refine PMF.bind_congr_on_support (ProbComp.eval (samp k)) _ _ fun c hc => ?_
  simp only [hc, ↓reduceDIte, length_circuitInput, ↓reduceIte, Option.getD_some, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ch => ?_)
  simp only [BitString.ofList_ofFn (n := c.evaluatorLen) (ch.inputs 1)]
  have hbody := pointPermute_split_world_eq (prf := prf) k c ch.inputs
    (fun V => Z.guess k c ch.state
      (singletonView (oneSidedViewOfPrvView c (ch.inputs 1) V),
        oneSidedOutputs ((PointPermute.scheme prf).ev c.fn (circuitInput ch.inputs))))
    (yaoEvaluatorDistinguisher (pointPermuteSplitCircuit c) (ch.inputs 1)
      ((pointPermuteSplitCircuit c).eval Circuits.fullInterpretation (yaoInput ch.inputs))
      (pointPermuteOneSidedTypedDistinguisher k c ch.state Z))
    (fun V => by
      simp only [yaoEvaluatorDistinguisher, pointPermuteOneSidedTypedDistinguisher, singletonView,
        MPC.evaluatorView, yaoOutputs]
      congr 1
      refine Prod.ext ?_ (congrArg oneSidedOutputs (list_ofFn_eval_pointPermuteSplitCircuit c _))
      exact congrArg singletonView (congrArg (oneSidedViewOfPrvView c (ch.inputs 1))
        (congrArg (PointPermute.viewWord k _) (congrArg _ (garblingView_mk_append V))))) b
  cases b <;> simpa only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind] using hbody

/-- Exact both-world (`b : Bool`) game equality linking the certified word-level reduction
`Yao.evaluatorToPrvSim` over `PointPermute.scheme` to the typed per-instance distinguisher
`MPC.yaoBothEvaluatorDistinguisher` across both `Garbling.realGame` (`b = true`) and
`Garbling.simGame` (`b = false`). -/
theorem eval_prvSimExperiment_evaluatorToPrvSim_pointPermute
    (prf : List Bool → List Bool → List Bool)
    (samp : ℕ → ProbComp (Params (PointPermute.scheme prf)))
    (Z : Environment (Yao.family (PointPermute.scheme prf))
      (fun n => ProbComp.eval (samp n)) {1}) (k : ℕ) (b : Bool) :
    ProbComp.eval (prvSimExperiment (PointPermute.scheme prf) phiTopo k
        (PointPermute.simWord prf k) (evaluatorToPrvSim samp Z k) b) =
      (ProbComp.eval (samp k)).bind fun c => open scoped Classical in
        if hc : c ∈ (ProbComp.eval (samp k)).support then
          (ProbComp.eval (Z.choose k c hc)).bind fun ch =>
            if b then
              realGame (pointPermuteSplitCircuit c) Circuits.fullInterpretation
                (PRF.label (PRF.atLevel prf (k + 1))) (pointPermuteSplitTweak k c)
                (yaoInput ch.inputs)
                (yaoBothEvaluatorDistinguisher (pointPermuteSplitCircuit c) (ch.inputs 1)
                  ((pointPermuteSplitCircuit c).eval Circuits.fullInterpretation
                    (yaoInput ch.inputs))
                  (pointPermuteBothTypedDistinguisher k c ch.state Z))
            else
              simGame (pointPermuteSplitCircuit c) Circuits.fullInterpretation
                (PRF.label (PRF.atLevel prf (k + 1))) (pointPermuteSplitTweak k c)
                (yaoInput ch.inputs)
                (yaoBothEvaluatorDistinguisher (pointPermuteSplitCircuit c) (ch.inputs 1)
                  ((pointPermuteSplitCircuit c).eval Circuits.fullInterpretation
                    (yaoInput ch.inputs))
                  (pointPermuteBothTypedDistinguisher k c ch.state Z))
        else PMF.pure false := by
  simp only [prvSimExperiment, evaluatorToPrvSim, pmf_norm]
  refine PMF.bind_congr_on_support (ProbComp.eval (samp k)) _ _ fun c hc => ?_
  simp only [hc, ↓reduceDIte, length_circuitInput, ↓reduceIte, Option.getD_some, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ch => ?_)
  simp only [BitString.ofList_ofFn (n := c.evaluatorLen) (ch.inputs 1)]
  have hbody := pointPermute_split_world_eq (prf := prf) k c ch.inputs
    (fun V => Z.guess k c ch.state
      (singletonView (viewOfPrvView c (ch.inputs 1) V),
        fun _ => (PointPermute.scheme prf).ev c.fn (circuitInput ch.inputs)))
    (yaoBothEvaluatorDistinguisher (pointPermuteSplitCircuit c) (ch.inputs 1)
      ((pointPermuteSplitCircuit c).eval Circuits.fullInterpretation (yaoInput ch.inputs))
      (pointPermuteBothTypedDistinguisher k c ch.state Z))
    (fun V => by
      simp only [yaoBothEvaluatorDistinguisher, pointPermuteBothTypedDistinguisher, singletonView,
        evaluatorBothView, Schedule.Received.split_append, MPC.evaluatorView,
        list_ofFn_eval_pointPermuteSplitCircuit]
      exact congrArg (Z.guess k c ch.state) (Prod.ext (congrArg singletonView
        (congrArg (viewOfPrvView c (ch.inputs 1))
          (congrArg (PointPermute.viewWord k _) (congrArg _ (garblingView_mk_append V))))) rfl)) b
  cases b <;> simpa only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind] using hbody

/-! ### Direct uniform PPT certificates for typed Yao evaluator distinguishers -/

private theorem pointPermute_viewWord_injective (k : ℕ) (f : ValidCircuit) :
    Function.Injective (PointPermute.viewWord k (ConventionalCircuit.toCircuit f).topology) := by
  let τ := (ConventionalCircuit.toCircuit f).topology
  have hlabel {a b : BitString (k + 1) × Bool} (hab : labelBits a = labelBits b) : a = b := by
    simp only [labelBits_apply] at hab
    obtain ⟨h1, h2⟩ := List.append_inj hab (by simp)
    exact Prod.ext (List.ofFn_injective h1) (by simpa using h2)
  intro V₁ V₂ h
  obtain ⟨hfn, hin, hdec⟩ := PrvView.mk.inj h
  have hdec' : V₁.decoding = V₂.decoding := List.ofFn_injective hdec
  have hin' : V₁.input = V₂.input := funext fun i => by
    have hi := congrArg (BitString.listRow (k + 2) i) hin
    rw [BitString.listRow_flatten_ofFn _ (fun _ => length_labelBits _) i,
      BitString.listRow_flatten_ofFn _ (fun _ => length_labelBits _) i] at hi
    exact hlabel hi
  have hbody : PointPermute.encodeBody k τ V₁.table = PointPermute.encodeBody k τ V₂.table :=
    (Prod.mk.inj (PointPermute.encFn.injective hfn)).2
  let w := PointPermute.wireWidth f.val.n (ConventionalCircuit.toCircuit f).size
  have htable : V₁.table = V₂.table := funext fun ⟨g, ρ⟩ => by
    have hgateLen (V : Garbling.View τ (BitString (k + 1)))
        (g' : Fin (ConventionalCircuit.toCircuit f).size) :
        ((List.ofFn fun a => BitString.lowBits w ((τ.wires g' a).toNat + 1)).flatten ++
          (List.ofFn fun i : Fin (2 ^ τ.arity g') =>
            labelBits (V.table (PointPermute.rowOf τ g' i))).flatten).length =
          2 * w + 4 * (k + 2) := by
      have har : τ.arity g' = 2 := ConventionalCircuit.arity_topology_toCircuit f g'
      simp only [List.length_append, List.length_flatten, List.map_ofFn, Function.comp_def,
        BitString.length_lowBits, length_labelBits, List.sum_ofFn, Finset.sum_const,
        Finset.card_fin, smul_eq_mul, har]
      norm_num
    have hg := congrArg (BitString.listRow (2 * w + 4 * (k + 2)) g) hbody
    dsimp only [PointPermute.encodeBody] at hg
    rw [BitString.listRow_flatten_ofFn _ (hgateLen V₁) g,
      BitString.listRow_flatten_ofFn _ (hgateLen V₂) g] at hg
    have hhar : τ.arity g = 2 := ConventionalCircuit.arity_topology_toCircuit f g
    have hrows := (List.append_inj hg rfl).2
    have hidx : PointPermute.rowIndex ρ < 2 ^ τ.arity g :=
      (PointPermute.rowIndex_lt_four hhar ρ).trans_eq (by rw [hhar]; norm_num)
    let i₀ : Fin (2 ^ τ.arity g) := ⟨PointPermute.rowIndex ρ, hidx⟩
    have hr := congrArg (BitString.listRow (k + 2) i₀) hrows
    rw [BitString.listRow_flatten_ofFn _ (fun _ => length_labelBits _) i₀,
      BitString.listRow_flatten_ofFn _ (fun _ => length_labelBits _) i₀] at hr
    have heq := hlabel hr
    have hrowEq : PointPermute.rowOf τ g i₀ = ⟨g, ρ⟩ :=
      Sigma.ext rfl (heq_of_eq (PointPermute.testBit_rowIndex_of_eq_two hhar ρ))
    simpa only [hrowEq] using heq
  cases V₁
  cases V₂
  cases htable
  cases hin'
  cases hdec'
  rfl

private def castPointPermuteView {prf : List Bool → List Bool → List Bool}
    (c : Params (PointPermute.scheme prf)) (k : ℕ)
    (V : Garbling.View (pointPermuteSplitCircuit c).topology (BitString (k + 1))) :
    Garbling.View (ConventionalCircuit.toCircuit c.fn).topology (BitString (k + 1)) :=
  Eq.rec (motive := fun m (hm : c.fn.val.n = m) =>
      Garbling.View (hm ▸ ConventionalCircuit.toCircuit c.fn).topology (BitString (k + 1)) →
      Garbling.View (ConventionalCircuit.toCircuit c.fn).topology (BitString (k + 1)))
    id (Nat.add_sub_of_le c.garblerLen_le : c.garblerLen + c.evaluatorLen = c.fn.val.n).symm V

private theorem castPointPermuteView_injective {prf : List Bool → List Bool → List Bool}
    (c : Params (PointPermute.scheme prf)) (k : ℕ) :
    Function.Injective (castPointPermuteView c k) := by
  have haux : ∀ {N M m : ℕ} (h : N = M)
      (C : Circuits.Circuit (Circuits.fullSignature 2 Bool) N m),
      Function.Injective (Eq.rec (motive := fun n (hn : N = n) =>
        Garbling.View (hn ▸ C).topology (BitString (k + 1)) →
        Garbling.View C.topology (BitString (k + 1))) id h) := by
    intro N M m h C
    subst h
    exact Function.injective_id
  exact haux
    (Nat.add_sub_of_le c.garblerLen_le : c.garblerLen + c.evaluatorLen = c.fn.val.n).symm
    (ConventionalCircuit.toCircuit c.fn)

/-- Bundled typed view input for `MPC.yaoEvaluatorDistinguisher` and
`MPC.yaoBothEvaluatorDistinguisher` over `PointPermute.scheme`. -/
structure PointPermuteYaoViewInput where
  /-- The security parameter `k`. -/
  secParam : ℕ
  /-- The valid conventional circuit being garbled. -/
  fn : ValidCircuit
  /-- The number of garbler input wires. -/
  garblerLen : ℕ
  /-- Proof that `garblerLen` does not exceed the circuit's input width. -/
  garblerLen_le : garblerLen ≤ fn.val.n
  /-- The word-level environment's saved state. -/
  envState : List Bool
  /-- The evaluator's input bits. -/
  evaluatorInput : BitString (fn.val.n - garblerLen)
  /-- The evaluated circuit output bits. -/
  output : BitString fn.val.m
  /-- The typed garbled-circuit view of `pointPermuteSplitCircuit`. -/
  view : Garbling.View
    ((Nat.add_sub_of_le garblerLen_le :
        garblerLen + (fn.val.n - garblerLen) = fn.val.n).symm ▸
      ConventionalCircuit.toCircuit fn).topology
    (BitString (secParam + 1))

/-- View a `PointPermuteYaoViewInput`'s circuit parameters as `Params (PointPermute.scheme prf)`. -/
@[expose] def PointPermuteYaoViewInput.params (x : PointPermuteYaoViewInput)
    (prf : List Bool → List Bool → List Bool) : Params (PointPermute.scheme prf) :=
  ⟨x.fn, x.garblerLen, x.garblerLen_le⟩

/-- Machine encoding of `PointPermuteYaoViewInput`: aligns directly with the guessing-stage input
encoding of `Yao.oneSidedEvaluatorToPrvSim` and `Yao.evaluatorToPrvSim` via
`PointPermute.viewWord`. -/
noncomputable def encPointPermuteYaoViewInput (prf : List Bool → List Bool → List Bool) :
    PointPermuteYaoViewInput ↪ List Bool where
  toFun x := encProd encUnary (encProd
      (encReductionState (G := PointPermute.scheme prf) encValidCircuit)
      (encSilentOption encPrvView))
    (x.secParam, ⟨x.params prf, x.envState, List.ofFn x.evaluatorInput, List.ofFn x.output⟩,
      some (PointPermute.viewWord x.secParam (ConventionalCircuit.toCircuit x.fn).topology
        (castPointPermuteView (x.params prf) x.secParam x.view)))
  inj' := by
    rintro ⟨k₁, f₁, g₁, hg₁, st₁, x₁, y₁, V₁⟩ ⟨k₂, f₂, g₂, hg₂, st₂, x₂, y₂, V₂⟩ h
    have h' := (encProd encUnary (encProd
      (encReductionState (G := PointPermute.scheme prf) encValidCircuit)
      (encSilentOption encPrvView))).injective h
    obtain ⟨hk, hrest⟩ := Prod.mk.inj h'
    subst hk
    obtain ⟨hst, hV⟩ := Prod.mk.inj hrest
    obtain ⟨hc, rfl, hx, hy⟩ := ReductionState.mk.inj hst
    have hf : f₁ = f₂ := congrArg Params.fn hc
    have hg : g₁ = g₂ := congrArg Params.garblerLen hc
    subst hf hg
    obtain rfl : x₁ = x₂ := List.ofFn_injective hx
    obtain rfl : y₁ = y₂ := List.ofFn_injective hy
    have hV' := castPointPermuteView_injective (prf := prf) ⟨f₁, g₁, hg₁⟩ k₁
      (pointPermute_viewWord_injective k₁ f₁ (Option.some.inj hV))
    subst hV'
    rfl

private noncomputable def pointPermuteYaoViewToGuess (prf : List Bool → List Bool → List Bool)
    (x : PointPermuteYaoViewInput) :
    ℕ × ReductionState (PointPermute.scheme prf) × Option PrvView :=
  (x.secParam, ⟨x.params prf, x.envState, List.ofFn x.evaluatorInput, List.ofFn x.output⟩,
    some (PointPermute.viewWord x.secParam (ConventionalCircuit.toCircuit x.fn).topology
      (castPointPermuteView (x.params prf) x.secParam x.view)))

private theorem isPPTOn_pointPermuteYaoView_of_guess {prf : List Bool → List Bool → List Bool}
    {g : ℕ × ReductionState (PointPermute.scheme prf) × Option PrvView → ProbComp Bool}
    (hg : IsPPTOn (encProd encUnary (encProd
      (encReductionState (G := PointPermute.scheme prf) encValidCircuit)
      (encSilentOption encPrvView))) encBool g)
    {f : PointPermuteYaoViewInput → ProbComp Bool}
    (heq : ∀ x, ProbComp.eval (g (pointPermuteYaoViewToGuess prf x)) = ProbComp.eval (f x)) :
    IsPPTOn (encPointPermuteYaoViewInput prf) encBool f :=
  (hg.preprocess (ComputableInPolyTime.of_eq (f := pointPermuteYaoViewToGuess prf)
    (encIn := encPointPermuteYaoViewInput prf) fun _ => rfl)).congr heq

private theorem ofList_ofFn_evaluatorInput (prf : List Bool → List Bool → List Bool)
    (x : PointPermuteYaoViewInput) :
    BitString.ofList (x.params prf).evaluatorLen (List.ofFn x.evaluatorInput) = x.evaluatorInput :=
  BitString.ofList_ofFn x.evaluatorInput

/-- **Direct uniform strict-PPT certificate for `MPC.yaoEvaluatorDistinguisher`**: over
`PointPermute.scheme prf`, the typed one-sided Yao evaluator distinguisher induced by any PPT
word-level environment `Z` is uniform strict PPT on `encPointPermuteYaoViewInput prf`. -/
theorem isPPTOn_yaoEvaluatorDistinguisher {prf : List Bool → List Bool → List Bool}
    {setup : ℕ → PMF (Params (PointPermute.scheme prf))}
    {Z : Environment (oneSidedFamily (PointPermute.scheme prf)) setup {1}}
    (hZ : Z.IsPPT (oneSidedEncoding (PointPermute.scheme prf) encValidCircuit)) :
    IsPPTOn (encPointPermuteYaoViewInput prf) encBool
      fun x => yaoEvaluatorDistinguisher (pointPermuteSplitCircuit (x.params prf)) x.evaluatorInput
        x.output (pointPermuteOneSidedTypedDistinguisher x.secParam (x.params prf) x.envState Z)
        x.view :=
  isPPTOn_pointPermuteYaoView_of_guess
    (isPPTOn_oneSidedEvaluatorToPrvSim_guess (G := PointPermute.scheme prf)
      (encFn := encValidCircuit) circuitData_polyTime.fst' hZ.guess) fun x => by
    simp only [pointPermuteYaoViewToGuess, yaoEvaluatorDistinguisher,
      pointPermuteOneSidedTypedDistinguisher, singletonView, MPC.evaluatorView, yaoOutputs,
      Option.getD_some, ofList_ofFn_evaluatorInput, castPointPermuteView]
    exact congrArg ProbComp.eval (congrArg (Z.guess x.secParam (x.params prf) x.envState)
      (Prod.ext (congrArg singletonView
        (congrArg (oneSidedViewOfPrvView (x.params prf) x.evaluatorInput)
          (congrArg (PointPermute.viewWord x.secParam _)
            (congrArg _ (garblingView_mk_append x.view).symm)))) rfl))

/-- **Direct uniform strict-PPT certificate for `MPC.yaoBothEvaluatorDistinguisher`**: over
`PointPermute.scheme prf`, the typed two-output Yao evaluator distinguisher induced by any PPT
word-level environment `Z` is uniform strict PPT on `encPointPermuteYaoViewInput prf`. -/
theorem isPPTOn_yaoBothEvaluatorDistinguisher {prf : List Bool → List Bool → List Bool}
    {setup : ℕ → PMF (Params (PointPermute.scheme prf))}
    {Z : Environment (Yao.family (PointPermute.scheme prf)) setup {1}}
    (hZ : Z.IsPPT (Yao.encoding (PointPermute.scheme prf) encValidCircuit)) :
    IsPPTOn (encPointPermuteYaoViewInput prf) encBool
      fun x => yaoBothEvaluatorDistinguisher (pointPermuteSplitCircuit (x.params prf))
        x.evaluatorInput x.output
        (pointPermuteBothTypedDistinguisher x.secParam (x.params prf) x.envState Z) x.view :=
  isPPTOn_pointPermuteYaoView_of_guess
    (isPPTOn_evaluatorToPrvSim_guess (G := PointPermute.scheme prf)
      (encFn := encValidCircuit) circuitData_polyTime.fst' hZ.guess) fun x => by
    simp only [pointPermuteYaoViewToGuess, yaoBothEvaluatorDistinguisher,
      pointPermuteBothTypedDistinguisher, singletonView, evaluatorBothView,
      Schedule.Received.split_append, MPC.evaluatorView, Option.getD_some,
      ofList_ofFn_evaluatorInput, castPointPermuteView]
    exact congrArg ProbComp.eval (congrArg (Z.guess x.secParam (x.params prf) x.envState)
      (Prod.ext (congrArg singletonView (congrArg (viewOfPrvView (x.params prf) x.evaluatorInput)
        (congrArg (PointPermute.viewWord x.secParam _)
          (congrArg _ (garblingView_mk_append x.view).symm)))) rfl))

end Protocols.MPC.Yao

end Cslib.Crypto
