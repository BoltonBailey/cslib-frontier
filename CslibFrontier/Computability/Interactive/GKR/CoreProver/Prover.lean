/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.CoreProver.LayerTable
public import CslibFrontier.Computability.Interactive.GKR.Verifier
public import CslibFrontier.Computability.Complexity.Classes.IP.OptimalProver
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Interactive.GKR.CoreProver.Sumcheck
import CslibFrontier.Computability.Interactive.GKR.LinePoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic core GKR honest prover, completeness, and native runtime

Constructs the deterministic `Prover.ofHistoryFun` honest prover for the core GKR rounds
(`coreHistoryReply`, `coreHistoryProver`), proves reply-length and transcript bounds
(`length_coreHistoryReply_le`, `length_coreHistoryReply_le_of_width_le`,
`support_run_verifierWithLineCheck_coreHistoryProver_bounds`), establishes exact completeness
(`acceptProb_verifierWithLineCheck_coreHistoryProver_withCheck`,
`acceptProb_verifierWithLineCheck_coreHistoryProver`) against `verifierWithLineCheck`, and
certifies native multi-tape `ComputableInOWithOutput` per-message and total-interaction polynomial
runtime for padded-wiring (`exists_computableInO_coreHistoryReply_of_paddedWiring`,
`exists_polyTimeCoreProver_of_paddedWiring`) and `IsLogSpaceUniform`
(`exists_computableInO_coreHistoryReply_of_isLogSpaceUniform`,
`exists_polyTimeCoreProver_of_isLogSpaceUniform`) circuit families.
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.BitString Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### Explicit deterministic core GKR honest prover -/

/-- Internal state tracked by the deterministic core GKR honest prover across the output challenge,
sumcheck rounds, and line-restriction steps. -/
private structure CoreState where
  started : Bool
  remaining : ℕ
  point : List ℕ
  challenges : List ℕ
  awaitingChallenge : Bool

/-- Tuple encoding of `CoreState`. -/
private enc_structure encCoreState : CoreState where
  started : encBool,
  remaining : encNat,
  point : encNatList,
  challenges : encNatList,
  awaitingChallenge : encBool

private def coreInit : CoreState := ⟨false, 0, [], [], false⟩

/-- Parameterized single-message core GKR state transition shared between `coreStateOfHistory` and
its padded polynomial-time realization. -/
private def coreStepWith (depth : ℕ) (width : ℕ → ℕ) (modulus : ℕ) (s : CoreState)
    (msg : List Bool) : CoreState :=
  if !s.started then
    ⟨true, depth, (Decoder.list Decoder.nat).decode msg, [], false⟩
  else if s.remaining = 0 then
    s
  else if !s.awaitingChallenge then
    { s with awaitingChallenge := true }
  else
    let r := Decoder.nat.decode msg
    let i := s.remaining - 1
    let kIn := width i
    if s.challenges.length < 2 * kIn then
      { s with challenges := s.challenges ++ [r], awaitingChallenge := false }
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      ⟨true, i, lineMod modulus kIn y w r, [], false⟩

private def coreStep {I : Type} (C : I → LayeredCircuit) (inst : Instance I)
    (s : CoreState) (msg : List Bool) : CoreState :=
  coreStepWith (C inst.index).depth (C inst.index).width inst.modulus s msg

private def coreReply {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (inst : Instance I) (s : CoreState) : List Bool :=
  if !s.started || s.remaining = 0 || s.awaitingChallenge then
    []
  else
    let i := s.remaining - 1
    let kIn := (C inst.index).width i
    let W := evalLayerTable C wiring inst.index inst.modulus inst.input i
    if s.challenges.length < 2 * kIn then
      encodeResidues inst.modulus
        (sumcheckRoundCoeffs C wiring inst.index i inst.modulus W s.point s.challenges)
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      encodeResidues inst.modulus (linePolyCoeffs inst.modulus kIn W y w)

private def coreStateOfHistoryWith (depth : ℕ) (width : ℕ → ℕ) (modulus : ℕ)
    (h : Interaction.History) : CoreState :=
  h.foldl (fun s pair => coreStepWith depth width modulus s pair.1) coreInit

private def coreStateOfHistory {I : Type} (C : I → LayeredCircuit) (inst : Instance I)
    (h : Interaction.History) : CoreState :=
  coreStateOfHistoryWith (C inst.index).depth (C inst.index).width inst.modulus h

/-- History-function reply for `Prover.ofHistoryFun`: reconstructs the core GKR round state from
`h` and computes the honest sumcheck or line-restriction polynomial reply. -/
def coreHistoryReply {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (inst : Instance I) (h : Interaction.History) (_msg : List Bool) : List Bool :=
  coreReply C wiring inst (coreStateOfHistory C inst h)

/-- `Prover.ofHistoryFun` presentation of the deterministic core GKR honest prover. -/
@[expose] noncomputable def coreHistoryProver {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) : Complexity.Prover Unit :=
  Prover.ofHistoryFun (coreHistoryReply C wiring inst)

@[simp] theorem coreHistoryProver_eq {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) :
    coreHistoryProver C wiring inst = Prover.ofHistoryFun (coreHistoryReply C wiring inst) := rfl

@[simp] theorem coreHistoryReply_nil {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) (msg : List Bool) :
    coreHistoryReply C wiring inst [] msg = [] := by
  unfold coreHistoryReply coreStateOfHistory coreStateOfHistoryWith coreReply coreInit
  rfl

private theorem coreStepWith_remaining_le (depth : ℕ) (width : ℕ → ℕ) (modulus : ℕ)
    (s : CoreState) (msg : List Bool) (hs : s.remaining ≤ depth) :
    (coreStepWith depth width modulus s msg).remaining ≤ depth := by
  dsimp only [coreStepWith]
  split_ifs <;> (try dsimp only) <;> omega

private theorem coreStateOfHistory_remaining_le {I : Type} (C : I → LayeredCircuit)
    (inst : Instance I) (h : Interaction.History) :
    (coreStateOfHistory C inst h).remaining ≤ (C inst.index).depth := by
  suffices ∀ (l : Interaction.History) (s : CoreState), s.remaining ≤ (C inst.index).depth →
      (l.foldl (fun st p => coreStepWith (C inst.index).depth (C inst.index).width inst.modulus
        st p.1) s).remaining ≤ (C inst.index).depth from this h coreInit (Nat.zero_le _)
  intro l
  induction l with
  | nil => exact fun _ hs => hs
  | cons p l ih => exact fun s hs => ih _ (coreStepWith_remaining_le _ _ _ s p.1 hs)

/-- Every reply produced by `coreHistoryReply` has bit length at most
`(W + 3) * elemWidth inst.modulus` whenever every layer `i < (C inst.index).depth` has width at
most `W`. -/
theorem length_coreHistoryReply_le_of_width_le {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) (h : Interaction.History)
    (msg : List Bool) {W : ℕ} (hW : ∀ i < (C inst.index).depth, (C inst.index).width i ≤ W) :
    (coreHistoryReply C wiring inst h msg).length ≤ (W + 3) * elemWidth inst.modulus := by
  have hrem := coreStateOfHistory_remaining_le C inst h
  dsimp only [coreHistoryReply, coreReply]
  set s := coreStateOfHistory C inst h
  split_ifs with hskip hsc
  · simp
  · rw [length_encodeResidues (fun _ hc =>
        mem_sumcheckRoundCoeffs_lt C wiring inst.index _ inst.modulus _ _ _ hc),
      length_sumcheckRoundCoeffs]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hi : s.remaining - 1 < (C inst.index).depth := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip
      omega
    have hw : (C inst.index).width (s.remaining - 1) ≤ W := hW (s.remaining - 1) hi
    rw [length_encodeResidues (fun _ hc => mem_linePolyCoeffs_lt inst.modulus _ _ _ _ hc),
      length_linePolyCoeffs]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Every reply produced by `coreHistoryReply` has bit length at most
`((C inst.index).sizeBound + 3) * elemWidth inst.modulus`. -/
theorem length_coreHistoryReply_le {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) (h : Interaction.History)
    (msg : List Bool) :
    (coreHistoryReply C wiring inst h msg).length ≤
      ((C inst.index).sizeBound + 3) * elemWidth inst.modulus :=
  length_coreHistoryReply_le_of_width_le C wiring inst h msg fun _ hi =>
    (C inst.index).width_le_sizeBound hi.le

/-- On every execution of `verifierWithLineCheck` (with a deterministic line checker) against
`coreHistoryProver`, the transcript has at most `1 + depth * (4 * sizeBound + 2)` rounds, every
verifier message has length at most `sizeBound * (2 * (encNat p).length + 1)`, and every prover
reply has length at most `(sizeBound + 3) * elemWidth p`. -/
theorem support_run_verifierWithLineCheck_coreHistoryProver_bounds {I : Type}
    (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool) (check : LineEquation I → Bool)
    (inst : Instance I) {out : Bool × Interaction.History}
    (hout : out ∈ ((coreHistoryProver C wiring inst).run
      (verifierWithLineCheck C (fun q => pure (check q)) inst) []).support) :
    out.2.length ≤ 1 + (C inst.index).depth * (4 * (C inst.index).sizeBound + 2) ∧
    (∀ e ∈ out.2,
      e.1.length ≤ (C inst.index).sizeBound * (2 * (encNat inst.modulus).length + 1) ∧
      e.2.length ≤ ((C inst.index).sizeBound + 3) * elemWidth inst.modulus) := by
  obtain ⟨hlen, hmsg, hrep⟩ :=
    support_runWith_verifierWithLineCheck_historyReply C check inst
      (coreHistoryReply C wiring inst) hout
  have hsum : ∑ i ∈ Finset.range (C inst.index).depth, (4 * (C inst.index).width i + 2) ≤
      (C inst.index).depth * (4 * (C inst.index).sizeBound + 2) := by
    calc _ ≤ ∑ _i ∈ Finset.range (C inst.index).depth, (4 * (C inst.index).sizeBound + 2) :=
          Finset.sum_le_sum fun i hi => by
            have := (C inst.index).width_le_sizeBound (Finset.mem_range.mp hi).le
            omega
      _ = _ := by simp
  have hmax : max 1 ((C inst.index).width (C inst.index).depth) ≤ (C inst.index).sizeBound :=
    max_le (C inst.index).one_le_sizeBound ((C inst.index).width_le_sizeBound le_rfl)
  refine ⟨hlen.trans (Nat.add_le_add_left hsum 1), fun e he => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  refine ⟨(hmsg _ (List.getElem_mem hk)).trans (Nat.mul_le_mul_right _ hmax), ?_⟩
  rw [hrep k hk]
  exact length_coreHistoryReply_le C wiring inst _ _

/-! ### Perfect completeness of `coreHistoryProver` -/

private theorem run_ofHistoryFun_filtered_eq_stateful {S α : Type} (init : S)
    (step : S → List Bool → S) (reply : S → List Bool)
    (isCore : List Bool → Bool) (delReply : List Bool → List Bool)
    (comp : FunctionOracleComp Unit α) (h : Interaction.History) :
    let P_hist := Prover.ofHistoryFun fun hist msg =>
      if isCore msg then
        reply ((hist.filter fun e => isCore e.1).foldl (fun s p => step s p.1) init)
      else delReply msg
    let P_st : Complexity.Prover Unit :=
      { State := S, init := init, respond := fun q s =>
          if isCore q.2 then PMF.pure (reply s, step s q.2) else PMF.pure (delReply q.2, s) }
    (P_hist.run comp h).map Prod.fst =
      (P_st.run comp ((h.filter fun e => isCore e.1).foldl (fun s p => step s p.1) init)).map
        Prod.fst := by
  intro P_hist P_st
  let repr (hist : Interaction.History) : S :=
    (hist.filter fun e => isCore e.1).foldl (fun s p => step s p.1) init
  have heq := ProbOracleComp.runWith_map_state P_hist.respond P_st.respond repr
    (fun q hist => by
      cases hm : isCore q.2 <;>
        simp [P_hist, P_st, Complexity.Prover.ofHistoryFun, repr, hm]) comp h
  simpa only [Prover.run_eq_runWith, PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map Prod.fst) heq

private theorem acceptProb_verifierWithLineCheck_coreProver_withCheck {I : Type}
    (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (isCore : List Bool → Bool) (delReply : List Bool → List Bool)
    (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (C inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor C)
    (hw : ∀ g r, r < (C inst.index).depth →
      ∀ (a : Fin ((C inst.index).width (r + 1)) → Bool) (b c : Fin ((C inst.index).width r) → Bool),
        wiring ⟨inst.index, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C inst.index).isWiring g r a b c)
    (hcore : ∀ w, ((∃ n, w = encNat n) ∨ (∃ ns, w = encNatList ns) ∨ w = []) →
      isCore w = true)
    (hcheck : ∀ q : LineEquation I, q.index = inst.index → q.modulus = inst.modulus →
      q.Correct C →
      ∀ (State : Type) (r : Unit × List Bool → StateT State PMF (List Bool)),
        (∀ w s, isCore w = false → r ((), w) s = PMF.pure (delReply w, s)) →
        ∀ s, ProbOracleComp.runWith r (check q) s = PMF.pure (true, s)) :
    let P : Complexity.Prover Unit :=
      { State := CoreState, init := coreInit, respond := fun q s =>
          if isCore q.2 then PMF.pure (coreReply C wiring inst s, coreStep C inst s q.2)
          else PMF.pure (delReply q.2, s) }
    acceptProb (verifierWithLineCheck C check inst) P = 1 := by
  intro P
  have : Fact inst.modulus.Prime := ⟨hp⟩
  have hm : max inst.modulus 1 = inst.modulus := max_eq_left hp.pos
  refine acceptProb_verifierWithLineCheck_of_honestProver_withCheck C check inst hmin hcorr
    P (fun q hidx hmod hq s => hcheck q hidx hmod hq CoreState P.respond
      (fun w s' hw0 => by simp [P, hw0]) s)
    (fun rem pt ch wait => ⟨true, rem, pt, ch, wait⟩) ?_ ?_
  · intro r _ _
    have hc : isCore (encNatList r) = true := hcore _ (Or.inr (Or.inl ⟨r, rfl⟩))
    exact ⟨[], by simp [P, hc, coreInit, coreReply, coreStep, coreStepWith,
      (Decoder.list Decoder.nat).decode_enc]⟩
  intro i hi z _
  have hreq : isCore [] = true := hcore _ (Or.inr (Or.inr rfl))
  let W := evalLayerTable C wiring inst.index inst.modulus inst.input i
  exact
    { sumcheckRequest := fun ch hch =>
        ⟨sumcheckRoundCoeffs C wiring inst.index i inst.modulus W z ch,
          by simp [length_sumcheckRoundCoeffs],
          fun c hc => hm ▸ mem_sumcheckRoundCoeffs_lt C wiring inst.index i inst.modulus W z ch hc,
          by rw [ofNatCoeffList_sumcheckRoundCoeffs C wiring inst.index i inst.modulus W z ch
              (by omega) (fun g => hw g i hi),
            tableFn_evalLayerTable C wiring inst.index inst.modulus inst.input hw i (by omega)],
          by simp [P, hreq, coreReply, coreStep, coreStepWith, hch, W]⟩
      sumcheckChallenge := fun ch hch r _ => by
        have hc : isCore (encNat r) = true := hcore _ (Or.inl ⟨r, rfl⟩)
        exact ⟨[], by
          simp only [P, hc, ↓reduceIte, coreReply, coreStep, coreStepWith, Bool.not_true,
            Bool.false_or, Bool.false_eq_true, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Bool.or_true, Nat.add_sub_cancel, hch, Decoder.nat.decode_enc]⟩
      lineRequest := fun ch hch => by
        set kIn := (C inst.index).width i
        refine ⟨linePolyCoeffs inst.modulus kIn W (ch.take kIn) ((ch.drop kIn).take kIn),
          by simp [length_linePolyCoeffs, kIn],
          fun c hc => hm ▸ mem_linePolyCoeffs_lt inst.modulus kIn W _ _ hc,
          by rw [ofNatCoeffList_linePolyCoeffs,
            tableFn_evalLayerTable C wiring inst.index inst.modulus inst.input hw i (by omega)],
          by simp [P, hreq, coreReply, coreStep, coreStepWith, hch, W, kIn]⟩
      lineChallenge := fun ch hch t _ => by
        have hc : isCore (encNat t) = true := hcore _ (Or.inl ⟨t, rfl⟩)
        exact ⟨[], by
          simp only [P, hc, ↓reduceIte, coreReply, coreStep, coreStepWith, Bool.not_true,
            Bool.false_or, Bool.false_eq_true, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Bool.or_true, Nat.add_sub_cancel, hch, lt_self_iff_false, Decoder.nat.decode_enc]⟩ }

/-- **Perfect completeness of a multiplexed `coreHistoryReply` prover.** Assume a correct output,
a prime modulus meeting `minModulus` and correct wiring on valid layer queries. The prover
answers core messages with `coreHistoryReply` on the filtered core history and other messages
with `delReply`. It is accepted with certainty if `isCore` recognizes the empty word and all
encoded naturals and lists of naturals, and `check` accepts every correct same-index,
same-modulus line equation with certainty and preserves state whenever non-core messages
are answered by `delReply` without changing state. -/
theorem acceptProb_verifierWithLineCheck_coreHistoryProver_withCheck {I : Type}
    (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (isCore : List Bool → Bool) (delReply : List Bool → List Bool)
    (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (C inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor C)
    (hw : ∀ g r, r < (C inst.index).depth →
      ∀ (a : Fin ((C inst.index).width (r + 1)) → Bool) (b c : Fin ((C inst.index).width r) → Bool),
        wiring ⟨inst.index, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C inst.index).isWiring g r a b c)
    (hcore : ∀ w, ((∃ n, w = encNat n) ∨ (∃ ns, w = encNatList ns) ∨ w = []) →
      isCore w = true)
    (hcheck : ∀ q : LineEquation I, q.index = inst.index → q.modulus = inst.modulus →
      q.Correct C →
      ∀ (State : Type) (r : Unit × List Bool → StateT State PMF (List Bool)),
        (∀ w s, isCore w = false → r ((), w) s = PMF.pure (delReply w, s)) →
        ∀ s, ProbOracleComp.runWith r (check q) s = PMF.pure (true, s)) :
    acceptProb (verifierWithLineCheck C check inst)
      (Prover.ofHistoryFun fun h msg =>
        if isCore msg then
          coreHistoryReply C wiring inst (h.filter fun e => isCore e.1) msg
        else delReply msg) = 1 := by
  have heq := congrArg (fun μ : PMF Bool => μ true)
    (run_ofHistoryFun_filtered_eq_stateful coreInit (coreStep C inst)
      (coreReply C wiring inst) isCore delReply (verifierWithLineCheck C check inst) [])
  exact heq.trans (acceptProb_verifierWithLineCheck_coreProver_withCheck C wiring check isCore
    delReply inst hp hmin hcorr hw hcore hcheck)

/-- **Perfect completeness of `coreHistoryProver`**: against `verifierWithLineCheck` with any
line-equation checker accepting all correct equations, `coreHistoryProver C wiring inst` is
accepted with probability `1` whenever `inst.modulus` is prime, meets `minModulus`, and `inst`
carries the true circuit output, provided `wiring` is correct on valid layer queries. -/
theorem acceptProb_verifierWithLineCheck_coreHistoryProver {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (check : LineEquation I → Bool)
    (hcheck : ∀ q : LineEquation I, q.Correct C → check q = true)
    (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (C inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor C)
    (hw : ∀ g r, r < (C inst.index).depth →
      ∀ (a : Fin ((C inst.index).width (r + 1)) → Bool) (b c : Fin ((C inst.index).width r) → Bool),
        wiring ⟨inst.index, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C inst.index).isWiring g r a b c) :
    acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
      (coreHistoryProver C wiring inst) = 1 := by
  simpa only [coreHistoryProver, ↓reduceIte, List.filter_true] using
    acceptProb_verifierWithLineCheck_coreHistoryProver_withCheck C wiring
      (fun q => pure (check q)) (fun _ => true) (fun _ => []) inst hp hmin hcorr hw
      (fun _ _ => rfl) fun q _ _ hq _ _ _ s => by simp [ProbOracleComp.runWith_pure, hcheck q hq]

/-! ### Native multi-tape runtime certificates via unary size padding -/

section Runtime

open ComputableInPolyTime

attribute [local fun_prop] lineMod_pt linePolyCoeffs_pt encodeResidues_pt

private theorem polyBounded_add3 {α : Type} (f g h : α → ℕ) :
    let sz := fun a => f a + g a + h a
    PolyBounded sz f ∧ PolyBounded sz g ∧ PolyBounded sz h :=
  ⟨PolyBounded.self.mono fun _ => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    PolyBounded.self.mono fun _ => Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _),
    PolyBounded.self.mono fun _ => Nat.le_add_left _ _⟩

private theorem exists_poly_mono_bound {α β : Type} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {size T S : α → ℕ}
    (hO : ComputableInOWithOutput f encIn encOut T S)
    (hT : PolyBounded size T) (hS : PolyBounded size S) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInOWithOutput f encIn encOut (fun a => P (size a)) (fun a => P (size a)) := by
  obtain ⟨P, hP, hmP, hle⟩ := Cslib.GenericRAM.exists_mono_poly (hT.add hS)
  exact ⟨P, hP, hmP, hO.mono_le (fun a => (Nat.le_add_right _ _).trans (hle a))
    (fun a => (Nat.le_add_left _ _).trans (hle a))⟩

private theorem computableInPolyTime_foldl_max_nat {α : Type} {enc : α ↪ List Bool}
    {l : α → List ℕ} (hl : ComputableInPolyTime l enc encNatList) :
    ComputableInPolyTime (fun x => (l x).foldl max 1) enc encNat := by
  refine foldl_inv (encA := encNat) hl (by polytime) (binary_max' (by polytime) (by polytime))
    (fun x acc => acc = 1 ∨ acc ∈ l x) (fun _ => Or.inl rfl)
    (fun _ acc a ha hinv => by
      rcases max_choice acc a with h | h <;> rw [h]
      · exact hinv
      · exact .inr ha)
    (size := fun x => (encNatList (l x)).length + 1)
    (hl.polyBounded_length.add (.const 1)) fun x acc hinv => ?_
  rcases hinv with rfl | hmem
  · simp [encNat_apply]
  · exact (length_le_encList_of_mem encNat hmem).trans (Nat.le_succ _)

/-- Polynomial-time access to a circuit family's depth, widths, and Boolean wiring once a unary
size pad `pad ≥ W ι + (C ι).sizeBound` is supplied alongside the input. -/
private structure PaddedCoreAccess {I : Type} (encI : I ↪ List Bool) (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (W : I → ℕ) where
  depthP : I × ℕ → ℕ
  widthP : (I × ℕ) × ℕ → ℕ
  wiringP : WiringQuery I × ℕ → Bool
  depthP_polyTime : ComputableInPolyTime depthP (encProd encI encUnary) encUnary
  widthP_polyTime : ComputableInPolyTime widthP (encProd (encProd encI encUnary) encNat) encUnary
  wiringP_polyTime :
    ComputableInPolyTime wiringP (encProd (encWiringQuery I encI encNat) encUnary) encBool
  depthP_le : ∀ ι pad, depthP (ι, pad) ≤ pad
  widthP_le : ∀ ι pad i, widthP ((ι, pad), i) ≤ pad
  depthP_eq : ∀ ι pad, W ι + (C ι).sizeBound ≤ pad → depthP (ι, pad) = (C ι).depth
  widthP_eq : ∀ ι pad i, W ι + (C ι).sizeBound ≤ pad → i ≤ (C ι).depth →
    widthP ((ι, pad), i) = (C ι).width i
  wiringP_eq : ∀ q pad, W q.index + (C q.index).sizeBound ≤ pad → q.layer < (C q.index).depth →
    wiringP (q, pad) = wiring q

private theorem coreStateOfHistoryWith_congr {d₁ d₂ : ℕ} {w₁ w₂ : ℕ → ℕ} {p : ℕ}
    (hd : d₁ = d₂) (hw : ∀ i ≤ d₂, w₁ i = w₂ i) (h : Interaction.History) :
    coreStateOfHistoryWith d₁ w₁ p h = coreStateOfHistoryWith d₂ w₂ p h := by
  subst hd
  suffices ∀ (l : Interaction.History) (s : CoreState), s.remaining ≤ d₁ →
      l.foldl (fun st e => coreStepWith d₁ w₁ p st e.1) s =
        l.foldl (fun st e => coreStepWith d₁ w₂ p st e.1) s from this h coreInit (Nat.zero_le _)
  intro l
  induction l with
  | nil => exact fun _ _ => rfl
  | cons e l ih =>
    intro s hs
    have hstep : coreStepWith d₁ w₁ p s e.1 = coreStepWith d₁ w₂ p s e.1 := by
      unfold coreStepWith
      simp [hw (s.remaining - 1) (by omega)]
    simpa only [List.foldl_cons, hstep] using ih _ (coreStepWith_remaining_le d₁ w₂ p s e.1 hs)

private theorem computableInPolyTime_paddedCoreStep {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        coreStepWith (acc.depthP (q.1.1.1.index, q.1.1.2))
          (fun i => acc.widthP ((q.1.1.1.index, q.1.1.2), i)) q.1.1.1.modulus q.1.2 q.2.1)
      (encProd (encProd (encProd (encInstance I encI) encUnary) encCoreState)
        (encProd encBits encBits)) encCoreState := by
  have _ := acc.depthP_polyTime
  have _ := acc.widthP_polyTime
  have _ := (Decoder.list Decoder.nat).computableInPolyTime
  have _ := Decoder.nat.computableInPolyTime
  unfold coreStepWith
  polytime

private theorem computableInPolyTime_paddedCoreStateOfHistory {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun u : (Instance I × Interaction.History) × ℕ =>
        coreStateOfHistoryWith (acc.depthP (u.1.1.index, u.2))
          (fun i => acc.widthP ((u.1.1.index, u.2), i)) u.1.1.modulus u.1.2)
      (encProd (encProd (encInstance I encI) (encList (encProd encBits encBits))) encUnary)
      encCoreState := by
  let U := (Instance I × Interaction.History) × ℕ
  let encHist := encList (encProd encBits encBits)
  let encIn := encProd (encProd (encInstance I encI) encHist) encUnary
  obtain ⟨pL, hpL, hmL, hbL⟩ :=
    Cslib.GenericRAM.exists_mono_poly
      (Decoder.list Decoder.nat).computableInPolyTime.polyBounded_length
  obtain ⟨pN, hpN, hmN, hbN⟩ :=
    Cslib.GenericRAM.exists_mono_poly Decoder.nat.computableInPolyTime.polyBounded_length
  let inv (u : U) (pre : Interaction.History) (s : CoreState) : Prop :=
    s.remaining ≤ u.2 ∧ s.challenges.length ≤ pre.length ∧
      (encNatList s.point).length ≤
        max (pL (encHist u.1.2).length) (u.2 * (2 * ((encNat u.1.1.modulus).length + 1) + 1)) ∧
      ∀ v ∈ s.challenges, (encNat v).length ≤ pN (encHist u.1.2).length
  refine (foldlWith_spec (encP := encProd (encInstance I encI) encUnary)
    (par := fun u => (u.1.1, u.2)) (list := fun u => u.1.2)
    (step := fun par s a => coreStepWith (acc.depthP (par.1.index, par.2))
      (fun i => acc.widthP ((par.1.index, par.2), i)) par.1.modulus s a.1)
    (by polytime) (by polytime) (by polytime) (computableInPolyTime_paddedCoreStep acc) inv
    (fun _ => ⟨Nat.zero_le _, le_rfl, by simp [coreInit], by simp [coreInit]⟩)
    (fun u pre s a hpre ⟨hrem, hclen, hpt, hcmem⟩ => by
      have hmlen : a.1.length ≤ (encHist u.1.2).length := by
        have h1 := length_le_encList_of_mem (encProd encBits encBits)
          (hpre.subset (List.mem_append_right _ (List.mem_singleton_self a)))
        enc_len [encHist] at h1 ⊢
      dsimp only [coreStepWith]
      split_ifs
      · exact ⟨acc.depthP_le _ _, Nat.zero_le _,
          ((hbL a.1).trans (hmL hmlen)).trans (le_max_left _ _), by simp⟩
      · exact ⟨hrem, hclen.trans (by simp), hpt, hcmem⟩
      · exact ⟨hrem, hclen.trans (by simp), hpt, hcmem⟩
      · exact ⟨hrem, by simpa using Nat.add_le_add_right hclen 1, hpt,
          fun v hv => (List.mem_append.mp hv).elim (hcmem v)
            (fun heq => (List.mem_singleton.mp heq) ▸ (hbN a.1).trans (hmN hmlen))⟩
      · refine ⟨Nat.sub_le_of_le_add (hrem.trans (Nat.le_succ _)), Nat.zero_le _,
          (length_encList_le_mul encNat
            ((length_lineMod _ _ _ _ _).le.trans (acc.widthP_le _ _ _)) fun v hv => ?_).trans
            (le_max_right _ _), by simp⟩
        rcases Nat.eq_zero_or_pos u.1.1.modulus with hp0 | hp0
        · simp only [lineMod, hp0, ↓reduceIte, List.mem_replicate] at hv
          simp [hv.2, encNat_apply]
        · exact (length_encNat_mono (mem_lineMod_lt hp0 _ _ _ v hv).le).trans (Nat.le_succ _))
    (size := fun u => 2 * (u.2 + 1) + 2 * (pL (encHist u.1.2).length +
      u.2 * (2 * ((encNat u.1.1.modulus).length + 1) + 1)) +
      2 * ((encHist u.1.2).length * (2 * pN (encHist u.1.2).length + 1)) + 16)
    (by
      have h1 (u : U) : u.2 ≤ (encIn u).length := by enc_len [encIn]
      have h2 (u : U) : (encHist u.1.2).length ≤ (encIn u).length := by enc_len [encIn, encHist]
      have h3 (u : U) : (encNat u.1.1.modulus).length ≤ (encIn u).length := by
        enc_len [encIn, encInstance_apply, encInstanceFields]
      growth_poly [h1, h2, h3])
    fun u pre s hpre ⟨hrem, hclen, hpt, hcmem⟩ => ?_).1
  have hremLen : (encNat s.remaining).length ≤ u.2 + 1 := by
    simpa [encNat_apply, Nat.size_eq_bits_len] using
      (Nat.size_le.mpr (hrem.trans_lt Nat.lt_two_pow_self)).trans (Nat.le_succ _)
  have hchLen : (encNatList s.challenges).length ≤ _ :=
    length_encList_le_mul encNat (hclen.trans (hpre.length_le.trans
      (SizedListEncoding.length_le (encProd encBits encBits) (encL := encHist) u.1.2))) hcmem
  have hpt' := hpt.trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  enc_len [encCoreState_apply, encCoreStateFields]

private theorem exists_paddedCoreHistoryReply_pt_eq {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ∃ f : (Instance I × (Interaction.History × List Bool)) × ℕ → List Bool,
      ComputableInPolyTime f (encProd (Interaction.encReplyInput (encInstance I encI)) encUnary)
        encBits ∧
      ∀ x pad, W x.1.index + (C x.1.index).sizeBound ≤ pad →
        f (x, pad) = coreHistoryReply C wiring x.1 x.2.1 x.2.2 := by
  let U := (Instance I × (Interaction.History × List Bool)) × ℕ
  let encU := encProd (Interaction.encReplyInput (encInstance I encI)) encUnary
  obtain ⟨fTbl, hfTbl_pt, hfTbl_eq⟩ :=
    exists_computableInPolyTime_evalLayerTable_of_padded acc.widthP_polyTime acc.wiringP_polyTime
  obtain ⟨fSc, hfSc_pt, hfSc_eq⟩ :=
    exists_computableInPolyTime_sumcheckRoundCoeffs_of_padded acc.wiringP_polyTime
  let s (u : U) : CoreState :=
    coreStateOfHistoryWith (acc.depthP (u.1.1.index, u.2))
      (fun i => acc.widthP ((u.1.1.index, u.2), i)) u.1.1.modulus u.1.2.1
  let kIn (u : U) : ℕ := acc.widthP ((u.1.1.index, u.2), (s u).remaining - 1)
  let kOut (u : U) : ℕ := acc.widthP ((u.1.1.index, u.2), (s u).remaining - 1 + 1)
  let tbl (u : U) : List ℕ :=
    fTbl ⟨u.1.1.index, u.1.1.modulus, u.1.1.input, (s u).remaining - 1, u.2⟩
  let paddedReply (u : U) : List Bool :=
    if !(s u).started || (s u).remaining = 0 || (s u).awaitingChallenge then []
    else if (s u).challenges.length < 2 * kIn u then
      encodeResidues u.1.1.modulus
        (fSc ⟨u.1.1.index, (s u).remaining - 1, kIn u, kOut u, u.1.1.modulus, tbl u,
          (s u).point, (s u).challenges, u.2⟩)
    else
      encodeResidues u.1.1.modulus
        (linePolyCoeffs u.1.1.modulus (kIn u) (tbl u) ((s u).challenges.take (kIn u))
          (((s u).challenges.drop (kIn u)).take (kIn u)) (min u.2 (2 ^ kIn u)))
  refine ⟨paddedReply, ?_, fun x pad hpad => ?_⟩
  · have _ := acc.widthP_polyTime
    have _ := computableInPolyTime_paddedCoreStateOfHistory acc
    have hstate : ComputableInPolyTime s encU encCoreState := by polytime
    have hkIn : ComputableInPolyTime kIn encU encUnary := by polytime
    have hkOut : ComputableInPolyTime kOut encU encUnary := by polytime
    have htbl : ComputableInPolyTime tbl encU encNatList := by polytime
    unfold paddedReply
    polytime
  · have hst : s (x, pad) = coreStateOfHistory C x.1 x.2.1 :=
      coreStateOfHistoryWith_congr (acc.depthP_eq _ _ hpad) (acc.widthP_eq _ _ · hpad) _
    have hrem := coreStateOfHistory_remaining_le C x.1 x.2.1
    simp only [paddedReply, coreHistoryReply, coreReply, kIn, kOut, tbl, hst]
    set st := coreStateOfHistory C x.1 x.2.1
    by_cases hskip : !st.started || st.remaining = 0 || st.awaitingChallenge
    · simp [hskip]
    · have hr0 : st.remaining ≠ 0 := fun h => hskip (by simp [h])
      have hi : st.remaining - 1 < (C x.1.index).depth := by omega
      have hsb : (C x.1.index).sizeBound ≤ pad := (Nat.le_add_left _ _).trans hpad
      have htbl_eq :=
        hfTbl_eq C wiring ⟨x.1.index, x.1.modulus, x.1.input, st.remaining - 1, pad⟩
          (hi.le.trans ((C x.1.index).depth_le_sizeBound.trans hsb))
          (fun j hj => ((C x.1.index).two_pow_width_le_sizeBound (hj.trans hi.le)).trans hsb)
          (fun j hj => acc.widthP_eq x.1.index pad j hpad (hj.trans hi.le))
          (fun g r a b c hr => acc.wiringP_eq ⟨x.1.index, g, r, a, b, c⟩ pad hpad (hr.trans hi))
      simp only [hskip, Bool.false_eq_true, ↓reduceIte,
        acc.widthP_eq x.1.index _ _ hpad hi.le,
        acc.widthP_eq x.1.index _ (st.remaining - 1 + 1) hpad hi, htbl_eq]
      split_ifs
      · exact congrArg (encodeResidues x.1.modulus) (hfSc_eq C wiring _ rfl rfl
          (((C x.1.index).two_pow_width_le_sizeBound hi.le).trans hsb)
          (((C x.1.index).two_pow_width_le_sizeBound hi).trans hsb)
          (fun g a u v => acc.wiringP_eq ⟨x.1.index, g, st.remaining - 1, a, u, v⟩ pad hpad hi))
      · rw [Nat.min_eq_right (((C x.1.index).two_pow_width_le_sizeBound hi.le).trans hsb),
          hst, acc.widthP_eq x.1.index _ _ hpad hi.le]

private theorem exists_computableInO_of_paddedAccess {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W)
    (pad : I → ℕ) (hpad_ge : ∀ ι, W ι + (C ι).sizeBound ≤ pad ι)
    (hpad_le : ∀ ι, pad ι ≤ W ι + (C ι).sizeBound)
    (hpad_comp : ∃ P₀ : ℕ → ℕ, Cslib.PolynomiallyBounded P₀ ∧ Monotone P₀ ∧
      ComputableInOWithOutput pad encI encUnary
        (fun ι => P₀ (W ι + (C ι).sizeBound + (encI ι).length))
        (fun ι => P₀ (W ι + (C ι).sizeBound + (encI ι).length))) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInOWithOutput
        (fun x : Instance I × (Interaction.History × List Bool) =>
          coreHistoryReply C wiring x.1 x.2.1 x.2.2)
        (Interaction.encReplyInput (encInstance I encI)) encBits
        (fun x => P (W x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length))
        (fun x => P (W x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length)) := by
  let encIn := Interaction.encReplyInput (encInstance I encI)
  obtain ⟨P₀, hP₀, _, hpadO⟩ := hpad_comp
  obtain ⟨paddedReply, hreply_pt, hreply_eq⟩ := exists_paddedCoreHistoryReply_pt_eq acc
  obtain ⟨Tidx, Sidx, hTidx, hSidx, hidxO⟩ :=
    (by polytime : ComputableInPolyTime
      (fun x : Instance I × (Interaction.History × List Bool) => x.1.index)
      encIn encI).exists_computableInO
  have hidO : ComputableInOWithOutput id encIn encIn (fun x => (encIn x).length)
      (fun x => (encIn x).length) :=
    ComputableInOWithOutput.of_linear (ComputableInDegree.of_eq fun _ => rfl)
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ := hreply_pt.exists_computableInO
  have hcomp := hfO.comp (hidO.prod (hpadO.comp hidxO))
  dsimp only [Function.comp_def, id_eq] at hcomp
  let sz (x : Instance I × (Interaction.History × List Bool)) : ℕ :=
    W x.1.index + (C x.1.index).sizeBound + (encIn x).length
  obtain ⟨hW, hS, hL⟩ := polyBounded_add3
    (fun x : Instance I × (Interaction.History × List Bool) => W x.1.index)
    (fun x => (C x.1.index).sizeBound) (fun x => (encIn x).length)
  have hidxL : PolyBounded sz (fun x => (encI x.1.index).length) :=
    hL.mono fun x => by
      enc_len [encIn, Interaction.encReplyInput, encInstance_apply, encInstanceFields]
  have hmidL : PolyBounded sz (fun x => (encProd encIn encUnary (x, pad x.1.index)).length) :=
    (by
      have hpadB := (hW.add hS).mono fun x => hpad_le x.1.index
      growth_poly [hL, hpadB] :
      PolyBounded sz (fun x => 2 * (encIn x).length + pad x.1.index + 2)).mono
      fun x => by enc_len [encUnary_apply]
  have hP0B : PolyBounded sz (fun x =>
      P₀ (W x.1.index + (C x.1.index).sizeBound + (encI x.1.index).length)) :=
    (PolyBounded.of_polynomiallyBounded
      (fun x : Instance I × (Interaction.History × List Bool) =>
        W x.1.index + (C x.1.index).sizeBound + (encI x.1.index).length) hP₀).comp
      (by growth_poly [hW, hS, hidxL])
  have hEq : (fun x : Instance I × (Interaction.History × List Bool) =>
      paddedReply (x, pad x.1.index)) = fun x => coreHistoryReply C wiring x.1 x.2.1 x.2.2 :=
    funext fun x => hreply_eq x (pad x.1.index) (hpad_ge x.1.index)
  rw [← hEq]
  exact exists_poly_mono_bound hcomp
    (by growth_poly [hL, hTidx.comp hL, hP0B, hTf.comp hmidL])
    (by growth_poly [hL, hSidx.comp hL, hP0B, hSf.comp hmidL])

/-- Lift a per-message `poly(W + sizeBound + |encReplyInput|)` runtime bound to a total
`poly(W + sizeBound + |encInstance|)` prover-time bound across all rounds of every execution
against `verifierWithLineCheck`. -/
private theorem exists_totalTime_of_perMessage {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    {time : Instance I × (Interaction.History × List Bool) → ℕ} {P : ℕ → ℕ}
    (hP : Cslib.PolynomiallyBounded P) (hmP : Monotone P)
    (htime : ∀ x, time x ≤ P (W x.1.index + (C x.1.index).sizeBound +
      (Interaction.encReplyInput (encInstance I encI) x).length)) :
    ∃ P_tot : ℕ → ℕ, Cslib.PolynomiallyBounded P_tot ∧ Monotone P_tot ∧
      ∀ (check : LineEquation I → Bool) (inst : Instance I)
        {out : Bool × Interaction.History},
        out ∈ ((coreHistoryProver C wiring inst).run
          (verifierWithLineCheck C (fun q => pure (check q)) inst) []).support →
        (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1)) ≤
          P_tot (W inst.index + (C inst.index).sizeBound + (encInstance I encI inst).length) := by
  let Q₀ (M : ℕ) : ℕ :=
    2 * M + 2 * ((1 + M * (4 * M + 2)) *
      (2 * (2 * (M * (2 * M + 1)) + 1 + (M + 3) * (M + 1)) + 1)) + M * (2 * M + 1) + 4
  let P_tot (M : ℕ) : ℕ := (1 + M * (4 * M + 2)) * P (M + Q₀ M)
  have hQ₀_mono : Monotone Q₀ := fun _ _ _ => by dsimp only [Q₀]; gcongr
  refine ⟨P_tot, by dsimp only [P_tot, Q₀]; fun_prop,
    fun _ _ hab => Nat.mul_le_mul (by gcongr) (hmP (Nat.add_le_add hab (hQ₀_mono hab))),
    fun check inst out hout => ?_⟩
  obtain ⟨hlen, hentry⟩ :=
    support_run_verifierWithLineCheck_coreHistoryProver_bounds C wiring check inst hout
  set S := (C inst.index).sizeBound
  set L := (encInstance I encI inst).length
  set M := W inst.index + S + L
  have hd : (C inst.index).depth ≤ M := (C inst.index).depth_le_sizeBound.trans (by omega)
  have hpL : (encNat inst.modulus).length ≤ L := by
    enc_len [L, encInstance_apply, encInstanceFields]
  have hewL : elemWidth inst.modulus ≤ L + 1 := by
    have hlog : Nat.log 2 inst.modulus ≤ (encNat inst.modulus).length := by
      simpa only [encNat_apply, Nat.size_eq_bits_len, Nat.log2_eq_log_two] using
        Nat.log2_le_size inst.modulus
    unfold elemWidth
    omega
  have hpre_len : out.2.length ≤ 1 + M * (4 * M + 2) := hlen.trans (by gcongr; omega)
  have hpre_el : ∀ e ∈ out.2,
      e.1.length ≤ M * (2 * M + 1) ∧ e.2.length ≤ (M + 3) * (M + 1) := fun e he => by
    obtain ⟨h1, h2⟩ := hentry e he
    exact ⟨h1.trans (by gcongr <;> omega), h2.trans (by gcongr <;> omega)⟩
  have hround (k : Fin out.2.length) :
      time (inst, out.2.take k.val, (out.2[k.val]).1) ≤ P (M + Q₀ M) := by
    have hin_len : (Interaction.encReplyInput (encInstance I encI)
        (inst, out.2.take k.val, (out.2[k.val]).1)).length ≤ Q₀ M := by
      refine (Interaction.length_encReplyInput_take_le (encInstance I encI) inst
        hpre_len hpre_el k).trans ?_
      have hInst : (encInstance I encI inst).length ≤ M := Nat.le_add_left L _
      dsimp only [Q₀]
      omega
    exact (htime _).trans (hmP (Nat.add_le_add (Nat.le_add_right _ _) hin_len))
  calc (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1))
      ≤ ∑ _k : Fin out.2.length, P (M + Q₀ M) := Finset.sum_le_sum fun k _ => hround k
    _ = out.2.length * P (M + Q₀ M) := by simp
    _ ≤ P_tot M := Nat.mul_le_mul_right _ hpre_len

private theorem exists_computableInO_paddedSizeBound (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary) :
    ∃ P₀ : ℕ → ℕ, Cslib.PolynomiallyBounded P₀ ∧ Monotone P₀ ∧
      ComputableInOWithOutput (fun n => n + (C n).sizeBound) encNat encUnary
        (fun n => P₀ (n + (C n).sizeBound + (encNat n).length))
        (fun n => P₀ (n + (C n).sizeBound + (encNat n).length)) := by
  obtain ⟨Td, Sd, hTd, hSd, hdO⟩ := hd.exists_computableInO
  have hidN : ComputableInOWithOutput id encNat encNat (fun n => (encNat n).length)
      (fun n => (encNat n).length) :=
    ComputableInOWithOutput.of_linear (ComputableInDegree.of_eq fun _ => rfl)
  have hpadBin_pt : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        p.1 + max p.2 (((List.range (p.2 + 1)).map fun i => 2 ^ (C p.1).width i).foldl max 1))
      (encProd encNat encUnary) encNat := by
    have hmap : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range (p.2 + 1)).map fun i => 2 ^ (C p.1).width i)
        (encProd encNat encUnary) encNatList :=
      mapWithInput (range_binary' (by polytime)) (binary_two_pow.comp (by polytime))
    exact binary_add' (fst encNat encUnary)
      (binary_max' (unary_to_binary.comp (snd encNat encUnary))
        (computableInPolyTime_foldl_max_nat hmap))
  obtain ⟨Tp, Sp, hTp, hSp, hpO⟩ := hpadBin_pt.exists_computableInO
  have hpadO :=
    ComputableInOWithOutput.natToUnary.comp
      (hpO.comp (hidN.prod (ComputableInOWithOutput.natToUnary.comp hdO)))
  dsimp only [Function.comp_def, id_eq] at hpadO
  change ComputableInOWithOutput (fun n => n + (C n).sizeBound) _ _
    (fun n => _ + (n + (C n).sizeBound)) (fun n => _ + (n + (C n).sizeBound)) at hpadO
  let sz (n : ℕ) : ℕ := n + (C n).sizeBound + (encNat n).length
  obtain ⟨hN, hS, hL⟩ := polyBounded_add3 (fun n => n) (fun n => (C n).sizeBound)
    (fun n => (encNat n).length)
  have hD : PolyBounded sz (fun n => (C n).depth) := hS.mono fun n => (C n).depth_le_sizeBound
  have hmidL : PolyBounded sz (fun n => (encProd encNat encUnary (n, (C n).depth)).length) :=
    (by growth_poly [hL, hD] :
      PolyBounded sz (fun n => 2 * (encNat n).length + (C n).depth + 2)).mono
      fun n => by enc_len [encUnary_apply]
  exact exists_poly_mono_bound hpadO
    (by growth_poly [hL, hTd.comp hL, hD, hTp.comp hmidL, hN, hS])
    (by growth_poly [hL, hSd.comp hL, hD, hSp.comp hmidL, hN, hS])

/-- **Native `poly(S, log p, |encReplyInput|)` runtime certificate for the core GKR honest prover**
under polynomial-time binary-layer / unary-index wiring. Each message of
`coreHistoryProver C wiring inst` is computed deterministically in time and space polynomial in
`inst.index + (C inst.index).sizeBound + |encReplyInput|`. -/
theorem exists_computableInO_coreHistoryReply_of_paddedWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInOWithOutput
        (fun ⟨inst, h, msg⟩ => coreHistoryReply C wiring inst h msg)
        (Interaction.encReplyInput (encInstance ℕ encNat)) encBits
        (fun x => P (x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance ℕ encNat) x).length))
        (fun x => P (x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance ℕ encNat) x).length)) := by
  let acc : PaddedCoreAccess encNat C wiring id := {
    depthP := fun p => min p.2 (C p.1).depth
    widthP := fun u => min u.1.2 ((C u.1.1).width u.2)
    wiringP := fun p => wiring { p.1 with index := min p.2 p.1.index }
    depthP_polyTime := binary_min_unary' (snd encNat encUnary) (hd.comp (fst encNat encUnary))
    widthP_polyTime := by polytime
    wiringP_polyTime := by
      have hmin : ComputableInPolyTime (fun p : WiringQuery ℕ × ℕ => min p.2 p.1.index)
          (encProd (encWiringQuery ℕ encNat encNat) encUnary) encUnary :=
        binary_min_unary' (snd _ encUnary) (by polytime)
      polytime
    depthP_le := fun _ _ => Nat.min_le_left _ _
    widthP_le := fun _ _ _ => Nat.min_le_left _ _
    depthP_eq := fun n _ hpad =>
      Nat.min_eq_right (((C n).depth_le_sizeBound.trans (Nat.le_add_left _ _)).trans hpad)
    widthP_eq := fun n _ _ hpad hi =>
      Nat.min_eq_right ((((C n).width_le_sizeBound hi).trans (Nat.le_add_left _ _)).trans hpad)
    wiringP_eq := fun q pad hpad _ => by
      have h : min pad q.index = q.index := Nat.min_eq_right ((Nat.le_add_right _ _).trans hpad)
      simp [h]
  }
  have hres := exists_computableInO_of_paddedAccess acc (fun n => n + (C n).sizeBound)
    (fun _ => le_rfl) (fun _ => le_rfl) (exists_computableInO_paddedSizeBound C hd hw)
  exact hres

/-- **Complete `poly(S, log p, |encInstance|)` core GKR honest prover** under polynomial-time
padded wiring: combines perfect completeness (`acceptProb = 1` against `verifierWithLineCheck`
whenever `check` accepts all correct line equations), the native multi-tape
`ComputableInOWithOutput`
per-message runtime bound `≤ P (2 * S + |encReplyInput|)`, the reply-length bound
`≤ (S + 3) * elemWidth p`, and the total prover-time bound `≤ P_tot (2 * S + |encInstance|)`
across all rounds of every execution. The delegated line-equation subprotocol prover remains open
under #892. -/
theorem exists_polyTimeCoreProver_of_paddedWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hcorrect : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c) :
    ∃ (time : Instance ℕ × (Interaction.History × List Bool) → ℕ) (P P_tot : ℕ → ℕ),
      Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      Cslib.PolynomiallyBounded P_tot ∧ Monotone P_tot ∧
      ComputableInOWithOutput
        (fun ⟨inst, h, msg⟩ => coreHistoryReply C wiring inst h msg)
        (Interaction.encReplyInput (encInstance ℕ encNat)) encBits time time ∧
      (∀ (inst : Instance ℕ) (h : Interaction.History) (msg : List Bool) (S : ℕ),
        inst.index ≤ S → (C inst.index).depth ≤ S →
        (∀ i ≤ (C inst.index).depth, 2 ^ (C inst.index).width i ≤ S) →
        time (inst, h, msg) ≤
            P (2 * S + (Interaction.encReplyInput (encInstance ℕ encNat) (inst, h, msg)).length) ∧
        (coreHistoryReply C wiring inst h msg).length ≤ (S + 3) * elemWidth inst.modulus) ∧
      (∀ (check : LineEquation ℕ → Bool) (inst : Instance ℕ) (S : ℕ),
        inst.index ≤ S → (C inst.index).depth ≤ S →
        (∀ i ≤ (C inst.index).depth, 2 ^ (C inst.index).width i ≤ S) →
        ∀ (out : Bool × Interaction.History),
          out ∈ ((coreHistoryProver C wiring inst).run
            (verifierWithLineCheck C (fun q => pure (check q)) inst) []).support →
          out.2.length ≤ 1 + S * (4 * S + 2) ∧
          (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1)) ≤
            P_tot (2 * S + (encInstance ℕ encNat inst).length)) ∧
      (∀ (check : LineEquation ℕ → Bool),
        (∀ q : LineEquation ℕ, q.Correct C → check q = true) →
        ∀ (inst : Instance ℕ), inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
          inst.CorrectOutputFor C →
          acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
            (coreHistoryProver C wiring inst) = 1) := by
  obtain ⟨P, hP, hmP, hcomp⟩ :=
    exists_computableInO_coreHistoryReply_of_paddedWiring C hd hw hlookup
  obtain ⟨P_tot, hP_tot, hmP_tot, htot⟩ :=
    exists_totalTime_of_perMessage (W := id) hP hmP (fun _ => le_rfl)
  refine ⟨_, P, P_tot, hP, hmP, hP_tot, hmP_tot, hcomp, fun inst h msg S hS1 hS2 hS3 => ?_,
    fun check inst S hS1 hS2 hS3 out hout => ?_,
    fun check hcheck inst hp hmin hcorr =>
      acceptProb_verifierWithLineCheck_coreHistoryProver C wiring check hcheck inst hp hmin hcorr
        (fun g r hr a b c => hcorrect inst.index g r hr a b c)⟩
  · have hsb : (C inst.index).sizeBound ≤ S := LayeredCircuit.sizeBound_le _ hS2 hS3
    exact ⟨hmP (Nat.add_le_add_right ((Nat.add_le_add hS1 hsb).trans (by omega)) _),
      (length_coreHistoryReply_le C wiring inst h msg).trans (Nat.mul_le_mul_right _ (by omega))⟩
  · have hsb : (C inst.index).sizeBound ≤ S := LayeredCircuit.sizeBound_le _ hS2 hS3
    have hlen := (support_run_verifierWithLineCheck_coreHistoryProver_bounds C wiring check inst
      hout).1
    exact ⟨hlen.trans (by gcongr),
      (htot check inst hout).trans
        (hmP_tot (Nat.add_le_add_right ((Nat.add_le_add hS1 hsb).trans (by omega)) _))⟩

/-- **Native `poly(S, log p, |encReplyInput|)` runtime certificate for `IsLogSpaceUniform` circuit
families**: for any index type `I` with encoding `encI`, log-space uniform `C : I → LayeredCircuit`,
and polynomial-time Boolean wiring recognizer `wiring`, `coreHistoryReply C wiring` runs in time
and space polynomial in `(C inst.index).sizeBound + |encReplyInput|`. -/
theorem exists_computableInO_coreHistoryReply_of_isLogSpaceUniform {I : Type}
    {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hu : LayeredCircuit.IsLogSpaceUniform encI C) {wiring : WiringQuery I → Bool}
    (hw : ComputableInPolyTime wiring (encWiringQuery I encI encUnary) encBool) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInOWithOutput
        (fun ⟨inst, h, msg⟩ => coreHistoryReply C wiring inst h msg)
        (Interaction.encReplyInput (encInstance I encI)) encBits
        (fun x => P ((C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length))
        (fun x => P ((C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length)) := by
  have hdU := hu.depth.computableInPolyTime
  have _ := hu.width.computableInPolyTime
  let acc : PaddedCoreAccess encI C wiring (fun _ => 0) := {
    depthP := fun p => min p.2 (C p.1).depth
    widthP := fun u => min u.1.2 ((C u.1.1).width (min u.1.2 u.2))
    wiringP := fun p => wiring { p.1 with layer := min p.2 p.1.layer }
    depthP_polyTime := by polytime
    widthP_polyTime := by polytime
    wiringP_polyTime := by polytime
    depthP_le := fun _ _ => Nat.min_le_left _ _
    widthP_le := fun _ _ _ => Nat.min_le_left _ _
    depthP_eq := fun ι _ hpad => Nat.min_eq_right ((C ι).depth_le_sizeBound.trans (by omega))
    widthP_eq := fun ι pad i hpad hi => by
      have hmi : min pad i = i :=
        Nat.min_eq_right (hi.trans ((C ι).depth_le_sizeBound.trans (by omega)))
      simpa only [hmi] using Nat.min_eq_right (((C ι).width_le_sizeBound hi).trans (by omega))
    wiringP_eq := fun q pad hpad hql => by
      have hml : min pad q.layer = q.layer :=
        Nat.min_eq_right (hql.le.trans ((C q.index).depth_le_sizeBound.trans (by omega)))
      simp [hml]
  }
  have hsb_pt : ComputableInPolyTime (fun ι => (C ι).sizeBound) encI encNat := by
    have hmap : ComputableInPolyTime
        (fun ι => (List.range ((C ι).depth + 1)).map fun i => 2 ^ (C ι).width i)
        encI encNatList := mapWithInput (range.comp (by polytime)) (by polytime)
    unfold LayeredCircuit.sizeBound
    exact binary_max' (unary_to_binary.comp hdU) (computableInPolyTime_foldl_max_nat hmap)
  obtain ⟨Ts, Ss, hTs, hSs, hsO⟩ := hsb_pt.exists_computableInO
  obtain ⟨_, hS, hL⟩ := polyBounded_add3 (fun _ : I => 0) (fun ι => (C ι).sizeBound)
    (fun ι => (encI ι).length)
  obtain ⟨P, hP, hmP, hcomp⟩ := exists_computableInO_of_paddedAccess acc
    (fun ι => (C ι).sizeBound) (fun _ => Nat.le_of_eq (zero_add _))
    (fun _ => Nat.le_of_eq (zero_add _).symm)
    (exists_poly_mono_bound (ComputableInOWithOutput.natToUnary.comp hsO)
      ((hTs.comp hL).add hS) ((hSs.comp hL).add hS))
  exact ⟨P, hP, hmP, by simpa only [zero_add] using hcomp⟩

/-- **Complete `poly(sizeBound, log p, |encInstance|)` core GKR honest prover** for any
`IsLogSpaceUniform` circuit family: combines perfect completeness, per-message
`ComputableInOWithOutput`
runtime, reply-length bound, and total prover-time bound across all rounds of every execution. -/
theorem exists_polyTimeCoreProver_of_isLogSpaceUniform {I : Type}
    {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hu : LayeredCircuit.IsLogSpaceUniform encI C) {wiring : WiringQuery I → Bool}
    (hw : ComputableInPolyTime wiring (encWiringQuery I encI encUnary) encBool)
    (hcorrect : ∀ ι g i, i < (C ι).depth →
      ∀ (a : Fin ((C ι).width (i + 1)) → Bool) (b c : Fin ((C ι).width i) → Bool),
        wiring ⟨ι, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g i a b c) :
    ∃ (time : Instance I × (Interaction.History × List Bool) → ℕ) (P P_tot : ℕ → ℕ),
      Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      Cslib.PolynomiallyBounded P_tot ∧ Monotone P_tot ∧
      ComputableInOWithOutput
        (fun ⟨inst, h, msg⟩ => coreHistoryReply C wiring inst h msg)
        (Interaction.encReplyInput (encInstance I encI)) encBits time time ∧
      (∀ (inst : Instance I) (h : Interaction.History) (msg : List Bool),
        time (inst, h, msg) ≤ P ((C inst.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) (inst, h, msg)).length) ∧
        (coreHistoryReply C wiring inst h msg).length ≤
          ((C inst.index).sizeBound + 3) * elemWidth inst.modulus) ∧
      (∀ (check : LineEquation I → Bool) (inst : Instance I),
        ∀ (out : Bool × Interaction.History),
          out ∈ ((coreHistoryProver C wiring inst).run
            (verifierWithLineCheck C (fun q => pure (check q)) inst) []).support →
          out.2.length ≤ 1 + (C inst.index).depth * (4 * (C inst.index).sizeBound + 2) ∧
          (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1)) ≤
            P_tot ((C inst.index).sizeBound + (encInstance I encI inst).length)) ∧
      (∀ (check : LineEquation I → Bool),
        (∀ q : LineEquation I, q.Correct C → check q = true) →
        ∀ (inst : Instance I), inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
          inst.CorrectOutputFor C →
          acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
            (coreHistoryProver C wiring inst) = 1) := by
  obtain ⟨P, hP, hmP, hcomp⟩ := exists_computableInO_coreHistoryReply_of_isLogSpaceUniform hu hw
  let time (x : Instance I × (Interaction.History × List Bool)) : ℕ :=
    P ((C x.1.index).sizeBound + (Interaction.encReplyInput (encInstance I encI) x).length)
  obtain ⟨P_tot, hP_tot, hmP_tot, htot⟩ :=
    exists_totalTime_of_perMessage (encI := encI) (C := C) (W := fun _ => 0) (time := time)
      hP hmP fun _ => (congrArg (fun k => P (k + _)) (zero_add _)).ge
  exact ⟨time, P, P_tot, hP, hmP, hP_tot, hmP_tot, hcomp,
    fun inst h msg => ⟨le_rfl, length_coreHistoryReply_le C wiring inst h msg⟩,
    fun check inst out hout =>
      ⟨(support_run_verifierWithLineCheck_coreHistoryProver_bounds C wiring check inst hout).1,
        by simpa only [zero_add] using htot check inst hout⟩,
    fun check hcheck inst hp hmin hcorr =>
      acceptProb_verifierWithLineCheck_coreHistoryProver C wiring check hcheck inst hp hmin hcorr
        (fun g r hr a b c => hcorrect inst.index g r hr a b c)⟩

end Runtime

end Cslib.Interactive.GKR
