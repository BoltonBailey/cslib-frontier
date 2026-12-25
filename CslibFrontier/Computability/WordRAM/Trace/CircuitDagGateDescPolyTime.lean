/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagGateRun
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagOutRunPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BinarySearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Gate descent on a circuit DAG in polynomial time

`gateDescBounded` (in `CircuitDagGateRun`) finds gate `g` of node `i` of a circuit DAG
`Dag WireExpr SubstExpr AugFamily` with the machines `gateDescStep` and `balGateStep`, then renames
its argument wires with the output-descent machine `outRun`. This file shows that it runs in
polynomial time, for every DAG under `eAugDag` and cache under `eDagCache`. As for `outRun` in
`CircuitDagOutRunPolyTime`, every pushed frame has node indices and fuels bounded by the input and
counts of bounded binary width. A step pushes at most `U` frames, where `U` is linear in the input
length (a balanced node pushes up to `dagBalFuel k` frames), so `iterateWith_spec` gives a
polynomial-time run for a unary node fuel.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eBalGateState`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eGateDescState`: encodings of the states of
  interval halving and gate descent.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.gateDescBounded_polyTime`: `gateDescBounded`
  is polynomial-time in a unary step budget, node fuel and node index and a binary gate index.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] binary_add' binary_sub' binary_div' binary_mod' binary_lt' binary_le'
  dagCache_size_polyTime dagCache_outputCount_polyTime

/-! ### Gate descent -/

section GateDesc

/-- Encoding of `BalGateState`: the interval fuel in unary, interval ends and gate indices in
binary, and frames under `eOutCont`. -/
enc_inductive eBalGateState : BalGateState where
  | active : encUnary, encNat, encNat, encNat, (encList eOutCont)
  | member : encNat, encNat, (encList eOutCont)
  | op : encNat, (encList eOutCont)

attribute [nolint defsWithUnderscore] eBalGateState_toSum eBalGateState_elim

/-- Encoding of `GateDescState`: node fuels and node indices in unary, gate and member indices in
binary, and frames under `eOutCont`. -/
enc_inductive eGateDescState : GateDescState where
  | call : encUnary, encUnary, encNat, (encList eOutCont)
  | found : encUnary, encNat, encNat, (encList eOutCont)
  | missing

attribute [nolint defsWithUnderscore] eGateDescState_toSum eGateDescState_elim

/-- The parameters of interval halving at the balanced node `balNode`: its input count `n`, the
gate count `sop` of its operator, its family `fam`, and the node fuel `f`. -/
private structure BalGatePar where
  n : ℕ
  sop : ℕ
  fam : AugFamily
  f : ℕ
  balNode : ℕ

private enc_structure eBalGatePar : BalGatePar where
  n : encNat, sop : encNat, fam : eAugFamily, f : encUnary, balNode : encUnary

attribute [local fun_prop] dagBalFuel_polyTime dagBalSize_polyTime
  augFamily_sizeSum_polyTime augFamily_memberCode_polyTime listGetElem?_binary_with
  eOutCont_shift_polyTime eOutCont_rep_polyTime eOutCont_parL_polyTime eOutCont_parR_polyTime
  eOutCont_compC_polyTime eOutCont_bal_polyTime
  eBalGateState_active_polyTime eBalGateState_member_polyTime eBalGateState_op_polyTime
  eGateDescState_call_polyTime eGateDescState_found_polyTime eGateDescState_missing_polyTime

/-- Locating the member of a family that holds a gate is polynomial-time. -/
@[local fun_prop]
private theorem locateBlock_sizeSum_polyTime {fam : γ → AugFamily} {k x : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hk : ComputableInPolyTime k encIn encNat) (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun z => Algorithms.Lean.locateBlock (fam z).sizeSum (k z) (x z))
      encIn encNat :=
  Algorithms.Lean.computableInPolyTime_locateBlock hfam hk hx
    (augFamily_sizeSum_polyTime (fst _ _) (snd _ _))

private theorem balGateStep_polyTime :
    ComputableInPolyTime (fun q : BalGatePar × BalGateState =>
        balGateStep q.1.n q.1.sop q.1.fam q.1.f q.1.balNode q.2)
      (encProd eBalGatePar eBalGateState) eBalGateState := by
  have hActive : ComputableInPolyTime (fun q : BalGatePar × ℕ × ℕ × ℕ × ℕ × List OutCont =>
      let (lo, len, g, ks) := q.2.2
      let sL := dagBalSize q.1.sop q.1.fam lo (len / 2)
      let sR := dagBalSize q.1.sop q.1.fam (lo + len / 2) (len - len / 2)
      Nat.casesOn (motive := fun _ => BalGateState) q.2.1 (.active 0 lo len g ks) fun bf =>
        if len ≤ 1 then .member lo g ks
        else if g < sL + sR then
          if g < sL then .active bf lo (len / 2) g ks
          else .active bf (lo + len / 2) (len - len / 2) (g - sL) (.shift q.1.n sL :: ks)
        else .op (g - (sL + sR)) (.bal q.1.f q.1.balNode bf lo len :: ks))
      (encProd eBalGatePar (encProd encUnary (encProd encNat (encProd encNat
        (encProd encNat (encList eOutCont)))))) eBalGateState := by
    dsimp only
    apply unary_casesOn (by polytime) (by polytime)
    apply ite_decide (by polytime) (by polytime)
    apply ite_decide (binary_lt' (by polytime) (by polytime)) _ (by polytime)
    apply ite_decide <;> polytime
  refine (eBalGateState_elim_polyTime hActive (g1 := fun q => .member q.2.1 q.2.2.1 q.2.2.2)
    (g2 := fun q => .op q.2.1 q.2.2) (by polytime) (by polytime)).of_enc_eq
    fun ⟨_, st⟩ => congrArg eBalGateState ?_
  rcases st with ⟨_ | bf, lo, len, g, ks⟩ | _ | _ <;> rfl

-- The interval endpoints shrink during halving, so their width bound `R` can be tighter than the
-- bound `B` for the gate index and the stack.
private def balGateBound (L U B R : ℕ) : BalGateState → Prop
  | .active bf lo len g ks =>
    bf ≤ U ∧ (lo + len).size ≤ R ∧ g.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k
  | .member lo g ks => lo.size ≤ B ∧ g.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k
  | .op g ks => g.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k

-- A halving step pushes at most one frame, whose counts are interval sizes of width at most `B`.
private theorem balGateBound.descend {n sop f bn L U B R : ℕ} {fam : AugFamily}
    (hf : f ≤ U) (hbn : bn ≤ U) (hn : n.size ≤ B)
    (hB : 2 * R + (eAugFamily fam).length + sop.size + 30 ≤ B)
    {st : BalGateState} (hok : balGateBound L U B R st) :
    balGateBound (L + 1) U B R (balGateStep n sop fam f bn st) := by
  rcases st with ⟨_ | bf', lo, len, g, ks⟩ | ⟨lo, g, ks⟩ | ⟨g, ks⟩
  · obtain ⟨hbf, hll, hg, hlen, hks⟩ := hok
    exact ⟨hbf, hll, hg, by omega, hks⟩
  · obtain ⟨hbf, hll, hg, hlen, hks⟩ := hok
    dsimp only [balGateStep]
    split_ifs with h1 h2 h3
    · exact ⟨(Nat.size_le_size (Nat.le_add_right lo len)).trans (by omega), hg, by omega, hks⟩
    · exact ⟨by omega,
        (Nat.size_le_size (Nat.add_le_add_left (Nat.div_le_self len 2) lo)).trans hll,
        hg, by omega, hks⟩
    · have hsum : lo + len / 2 + (len - len / 2) = lo + len := by omega
      have hleft := Nat.size_le_size (Nat.add_le_add_left (Nat.div_le_self len 2) lo)
      have hsz := size_dagBalSize_le sop fam lo (len / 2)
      exact ⟨by omega, by rwa [hsum], (Nat.size_le_size (Nat.sub_le _ _)).trans hg,
        outContOk.cons (by omega) hks ⟨hn, by omega⟩⟩
    · exact ⟨(Nat.size_le_size (Nat.sub_le _ _)).trans hg,
        outContOk.cons (by omega) hks ⟨hf, hbn, by omega, by omega⟩⟩
  · exact ⟨hok.1, hok.2.1, hok.2.2.1.trans (Nat.le_succ _), hok.2.2.2⟩
  · exact ⟨hok.1, hok.2.1.trans (Nat.le_succ _), hok.2.2⟩

private theorem length_eBalGateState_le {L U B R : ℕ} {st : BalGateState} (hR : R ≤ B)
    (hok : balGateBound L U B R st) :
    (eBalGateState st).length ≤ 6 * U + 10 * B + L * (20 * U + 40 * B + 41) + 20 := by
  rcases st with ⟨bf, lo, len, g, ks⟩ | ⟨lo, g, ks⟩ | ⟨g, ks⟩
  · obtain ⟨hbf, hll, hg, hlen, hmem⟩ := hok
    have hlo : lo.size ≤ B := (Nat.size_le_size (Nat.le_add_right lo len)).trans (hll.trans hR)
    have hln : len.size ≤ B := (Nat.size_le_size (Nat.le_add_left len lo)).trans (hll.trans hR)
    have hks := length_outConts_le hlen hmem
    enc_len [eBalGateState_apply, eBalGateState_toSum, length_encNat_eq_size]
  · obtain ⟨_, _, hlen, hmem⟩ := hok
    have := length_outConts_le hlen hmem
    enc_len [eBalGateState_apply, eBalGateState_toSum, length_encNat_eq_size]
  · obtain ⟨_, hlen, hmem⟩ := hok
    have := length_outConts_le hlen hmem
    enc_len [eBalGateState_apply, eBalGateState_toSum, length_encNat_eq_size]

@[local fun_prop]
private theorem balGateRun_polyTime
    {n sop : γ → ℕ} {fam : γ → AugFamily} {f bn bf lo len g : γ → ℕ} {ks : γ → List OutCont}
    (hn : ComputableInPolyTime n encIn encNat) (hsop : ComputableInPolyTime sop encIn encNat)
    (hfam : ComputableInPolyTime fam encIn eAugFamily) (hf : ComputableInPolyTime f encIn encUnary)
    (hbn : ComputableInPolyTime bn encIn encUnary) (hbf : ComputableInPolyTime bf encIn encUnary)
    (hlo : ComputableInPolyTime lo encIn encNat) (hlen : ComputableInPolyTime len encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat)
    (hks : ComputableInPolyTime ks encIn (encList eOutCont)) :
    ComputableInPolyTime
      (fun x => balGateRun (n x) (sop x) (fam x) (f x) (bn x) (bf x) (lo x) (len x) (g x) (ks x))
      encIn eBalGateState := by
  let U : γ → ℕ := fun x => f x + bn x + bf x + (encList eOutCont (ks x)).length + 4
  let B0 : γ → ℕ := fun x =>
    (n x).size + (lo x).size + (len x).size + (g x).size + (encList eOutCont (ks x)).length + 4
  let B : γ → ℕ := fun x => 2 * B0 x + (eAugFamily (fam x)).length + (sop x).size + 30
  let L0 : γ → ℕ := fun x => (encList eOutCont (ks x)).length
  exact (iterateWith_spec
    (step := fun p : BalGatePar => balGateStep p.n p.sop p.fam p.f p.balNode)
    (par := fun x => ⟨n x, sop x, fam x, f x, bn x⟩) (by polytime) hbf (by polytime)
    balGateStep_polyTime
    (fun x s => balGateBound (L0 x + s) (U x) (B x) (B0 x))
    (fun x => by
      have hadd := Nat.size_add_le_max (lo x) (len x)
      have hksl := length_le_length_encList eOutCont (ks x)
      refine ⟨by dsimp only [U]; omega, by dsimp only [B0]; omega, by dsimp only [B, B0]; omega,
        by dsimp only [L0]; omega, fun k hk => ?_⟩
      have hkl := length_le_encList_of_mem eOutCont hk
      exact outContOk_mono (by dsimp only [U]; omega) (by dsimp only [B, B0]; omega)
        (outContOk_of_enc k))
    (fun x _ _ _ hok =>
      balGateBound.descend (by dsimp only [U]; omega) (by dsimp only [U]; omega)
        (by dsimp only [B, B0]; omega) le_rfl hok)
    (size := fun x => 6 * U x + 10 * B x + (L0 x + bf x) * (20 * U x + 40 * B x + 41) + 20)
    (by growth_poly [hn, hsop, hfam, hf, hbn, hbf, hlo, hlen, hg, hks,
      fun n : ℕ => (length_encNat_eq_size n).symm])
    (fun x s st hs hok =>
      (length_eBalGateState_le (by dsimp only [B]; omega) hok).trans (by gcongr))).1

/-- Case analysis on a computed state of interval halving is polynomial-time when each branch is,
as a function of the input and the constructor's fields. -/
@[local fun_prop]
private theorem eBalGateState_elim_polyTime' {β : Type} {encB : β ↪ List Bool}
    {st : γ → BalGateState} {g0 : γ → ℕ × ℕ × ℕ × ℕ × List OutCont → β}
    {g1 : γ → ℕ × ℕ × List OutCont → β} {g2 : γ → ℕ × List OutCont → β}
    (hst : ComputableInPolyTime st encIn eBalGateState)
    (h0 : ComputableInPolyTime (fun p : γ × _ => g0 p.1 p.2) (encProd encIn (encProd encUnary
      (encProd encNat (encProd encNat (encProd encNat (encList eOutCont)))))) encB)
    (h1 : ComputableInPolyTime (fun p : γ × _ => g1 p.1 p.2)
      (encProd encIn (encProd encNat (encProd encNat (encList eOutCont)))) encB)
    (h2 : ComputableInPolyTime (fun p : γ × _ => g2 p.1 p.2)
      (encProd encIn (encProd encNat (encList eOutCont))) encB) :
    ComputableInPolyTime (fun x => eBalGateState_elim (st x) (g0 x) (g1 x) (g2 x)) encIn encB :=
  (eBalGateState_elim_polyTime h0 h1 h2).comp (id'.prod hst)

/-- A call step of gate descent, from a DAG, its cache, a node fuel, a node, a gate and a frame
stack, is polynomial-time. -/
private theorem gateDescStep_call_polyTime :
    ComputableInPolyTime
      (fun q : (Dag WireExpr SubstExpr AugFamily × DagCache) × (ℕ × ℕ × ℕ × List OutCont) =>
        gateDescStep q.1.1 q.1.2 (.call q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
      (encProd (encProd eAugDag eDagCache) (encProd encUnary (encProd encUnary (encProd encNat
        (encList eOutCont))))) eGateDescState := by
  have h : ComputableInPolyTime
      (fun q : (Dag WireExpr SubstExpr AugFamily × DagCache) × (ℕ × ℕ × ℕ × List OutCont) =>
        let K := q.1.2; let i := q.2.2.1; let g := q.2.2.2.1; let ks := q.2.2.2.2
        Nat.casesOn (motive := fun _ => GateDescState) q.2.1 .missing fun f =>
          q.1.1.nodes[i]?.elim .missing fun nd =>
            DagNode.casesOn (motive := fun _ => GateDescState) nd
              (fun _ _ => .found i 0 g ks) (fun _ _ _ => .found i 0 g ks)
              (fun n d c => if g < K.size c then .call f c g ks
                else .call f d (g - K.size c) (.compC f c n (K.size c) (K.outputCount c) :: ks))
              (fun n c d => if g < K.size c then .call f c g ks
                else .call f d (g - K.size c) (.shift n (K.size c) :: ks))
              (fun n k c => if 0 < K.size c ∧ g / K.size c < k then
                  .call f c (g % K.size c) (.rep n (K.size c) k (g / K.size c) :: ks)
                else .missing)
              (fun n p a b => if g < K.size a then .call f a g (.parL n p :: ks)
                else .call f b (g - K.size a) (.parR n p (K.size a) :: ks))
              (fun _ _ _ => .missing) (fun _ _ _ => .found i 0 g ks)
              (fun n k fam => let s := fam.sizeSum; let t := Algorithms.Lean.locateBlock s k g
                if g < s k then .found i t (g - s t) (.shift n (s t) :: ks) else .missing)
              (fun n op unit k fam => if k = 0 then .call f unit g ks
                else eBalGateState_elim (balGateRun n (K.size op) fam f i (dagBalFuel k) 0 k g ks)
                  (fun _ => .missing) (fun r => .found i r.1 r.2.1 r.2.2)
                  (fun r => .call f op r.1 r.2))
              (fun _ => .found i 0 g ks))
      (encProd (encProd eAugDag eDagCache) (encProd encUnary (encProd encUnary (encProd encNat
        (encList eOutCont))))) eGateDescState := by
    dsimp only
    apply unary_casesOn (by polytime) (by polytime)
    apply optionElimWithInput (by polytime) (by polytime)
    apply augNode_cases_polyTime (snd _ _)
    case hReplicate =>
      exact ite_decide (decide_and (binary_lt' (const 0) (by polytime))
        (binary_lt' (by polytime) (by polytime))) (by polytime) (by polytime)
    case hComp | hAppend | hParallel | hPi =>
      exact ite_decide (binary_lt' (by polytime) (by polytime)) (by polytime) (by polytime)
    all_goals polytime
  refine h.of_enc_eq fun ⟨⟨D, K⟩, fuel, i, g, ks⟩ => congrArg eGateDescState ?_
  rcases fuel with _ | f
  · rfl
  dsimp only [gateDescStep]
  cases D.nodes[i]? with
  | none => rfl
  | some nd =>
    cases nd with
    | balanced n op unit k fam =>
      dsimp only [Option.elim]
      split_ifs
      · rfl
      · rcases balGateRun n (K.size op) fam f i (dagBalFuel k) 0 k g ks <;> rfl
    | _ => rfl

private theorem gateDescStep_polyTime :
    ComputableInPolyTime
      (fun q : (Dag WireExpr SubstExpr AugFamily × DagCache) × GateDescState =>
        gateDescStep q.1.1 q.1.2 q.2)
      (encProd (encProd eAugDag eDagCache) eGateDescState) eGateDescState :=
  (eGateDescState_elim_polyTime gateDescStep_call_polyTime
    (g1 := fun q => .found q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (by polytime)
    (const (encOut := eGateDescState) .missing)).of_enc_eq fun ⟨_, st⟩ =>
      congrArg eGateDescState <| by cases st <;> rfl

private theorem gateLeafLookup_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    {i sub g : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hi : ComputableInPolyTime i encIn encUnary)
    (hsub : ComputableInPolyTime sub encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => gateLeafLookup (D x) (i x) (sub x) (g x))
      encIn (encOption encGate) := by
  have h : ComputableInPolyTime (fun x => (D x).nodes[i x]?.elim none fun nd =>
      DagNode.casesOn (motive := fun _ => Option (Circuits.Boolean.Op × List ℕ)) nd
        (fun _ cd => cd.1[g x]?) (fun _ fam t => (fam.memberCode t).1[g x]?)
        (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
        (fun _ _ _ => none)
        (fun _ _ _ =>
          ([(.const false, []), (.const true, [])] : List (Circuits.Boolean.Op × List ℕ))[g x]?)
        (fun _ _ fam => (fam.memberCode (sub x)).1[g x]?)
        (fun _ _ _ _ fam => (fam.memberCode (sub x)).1[g x]?)
        (fun count => if g x = 0 then some (.const false, [])
          else if g x < 1 + 2 * count then
            if (g x - 1) % 2 = 0 then
              some (.and, [count + (g x - 1) / 2, 2 * count + 2 * ((g x - 1) / 2)])
            else some (.or, [(g x - 1) / 2, 2 * count + 2 * ((g x - 1) / 2) + 1])
          else none)) encIn (encOption encGate) := by
    apply optionElimWithInput (by polytime) (by polytime)
    apply augNode_cases_polyTime (snd _ _)
    case hPropagate =>
      apply ite_decide (by polytime) (by polytime)
      apply ite_decide (binary_lt' (by polytime) (by polytime)) _ (by polytime)
      apply ite_decide <;> polytime
    all_goals polytime
  refine h.of_enc_eq fun x => congrArg (encOption encGate) ?_
  unfold gateLeafLookup
  cases (D x).nodes[i x]? with
  | none => rfl
  | some nd => cases nd <;> rfl

private theorem outRetGet_polyTime {st : γ → OutState}
    (hst : ComputableInPolyTime st encIn eOutState) :
    ComputableInPolyTime (fun x => outRetGet (st x)) encIn encNat := by
  have h : ComputableInPolyTime (fun x => OutState.casesOn (motive := fun _ => ℕ) (st x)
      (fun _ _ _ _ => 0) (fun val ks => val.elim 0 fun w => ks.head?.elim w fun _ => 0) 0)
      encIn encNat := by
    apply outState_cases_polyTime hst (const 0) _ (const 0)
    apply optionElimWithInput (encB := encNat) (by polytime) (by polytime)
    apply optionElimWithInput (encB := eOutCont) (by polytime) (by polytime) (const 0)
  refine h.of_enc_eq fun x => congrArg encNat ?_
  rcases st x with _ | ⟨_ | w, _ | _⟩ | _ <;> rfl

/-- Size bounds on a gate-descent state: at most `L` frames, each satisfying `outContOk U B`, node
fuels and indices at most `U`, and gate and member indices of width at most `B`. -/
private def gateDescStateOk (L U B : ℕ) : GateDescState → Prop
  | .call f i g ks => f ≤ U ∧ i ≤ U ∧ g.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k
  | .found il sub gl ks =>
    il ≤ U ∧ sub.size ≤ B ∧ gl.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k
  | .missing => True

private theorem balGateRun_ok (n sop : ℕ) (fam : AugFamily) (f bn bf lo len g : ℕ)
    (ks : List OutCont) {L U B : ℕ}
    (hf : f ≤ U) (hbn : bn ≤ U) (hbf : bf ≤ U)
    (hn : n.size ≤ B) (hll : 2 * (lo + len).size + (eAugFamily fam).length + sop.size + 30 ≤ B)
    (hg : g.size ≤ B) (hlen : ks.length ≤ L) (hks : ∀ k ∈ ks, outContOk U B k) :
    match balGateRun n sop fam f bn bf lo len g ks with
    | .member lo' g' ks' =>
      lo'.size ≤ B ∧ g'.size ≤ B ∧ ks'.length ≤ L + bf ∧ ∀ k ∈ ks', outContOk U B k
    | .op g' ks' => g'.size ≤ B ∧ ks'.length ≤ L + bf ∧ ∀ k ∈ ks', outContOk U B k
    | .active .. => True := by
  have hinv (s : ℕ) : balGateBound (L + s) U B (lo + len).size
      ((balGateStep n sop fam f bn)^[s] (.active bf lo len g ks)) := by
    induction s with
    | zero => exact ⟨hbf, le_rfl, hg, hlen, hks⟩
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact balGateBound.descend hf hbn hn hll ih
  have hfin := hinv bf
  unfold balGateRun
  cases hst : (balGateStep n sop fam f bn)^[bf] (.active bf lo len g ks) with
  | active => trivial
  | member | op => rwa [hst] at hfin

-- A balanced node without members calls its unit. Otherwise halving ends at a member, found with
-- its gate, or at the operator, called with its gate; it pushes at most `dagBalFuel k` frames.
private theorem gateDescStep_balanced_ok (K : DagCache) {N L U B f i g n op unit k : ℕ}
    {fam : AugFamily} {ks : List OutCont}
    (hfields : n.size + op + unit + k.size + (eAugFamily fam).length ≤ N) (hU : N + 4 ≤ U)
    (hB : 3 * N + (eDagCache K).length + 30 ≤ B) (hf : f + 1 ≤ U) (hi : i ≤ U) (hg : g.size ≤ B)
    (hlen : ks.length ≤ L) (hks : ∀ k ∈ ks, outContOk U B k) :
    gateDescStateOk (L + U) U B
      (if k = 0 then .call f unit g ks
      else match balGateRun n (K.size op) fam f i (dagBalFuel k) 0 k g ks with
        | .member t g' ks' => .found i t g' ks'
        | .op g' ks' => .call f op g' ks'
        | .active .. => .missing) := by
  have := dagBalFuel_le_size_add_two k
  have := size_dagCache_size_le K op
  split_ifs
  · exact ⟨by omega, by omega, hg, by omega, hks⟩
  have hbr := balGateRun_ok n (K.size op) fam f i (dagBalFuel k) 0 k g ks
    (by omega) hi (by omega) (by omega) (by simp only [Nat.zero_add]; omega) hg hlen hks
  rcases hres : balGateRun n (K.size op) fam f i (dagBalFuel k) 0 k g ks with
    _ | ⟨lo', g', ks'⟩ | ⟨g', ks'⟩
  · trivial
  · rw [hres] at hbr
    exact ⟨hi, hbr.1, hbr.2.1, by omega, hbr.2.2.2⟩
  · rw [hres] at hbr
    exact ⟨by omega, by omega, hbr.1, by omega, hbr.2.2⟩

-- A call finds a gate at the node, finds none, or calls a child stored in the node with at most
-- one frame pushed; a balanced node may push up to `dagBalFuel k` frames.
private theorem gateDescStep_call_ok (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    {L U B : ℕ} (hU : (encList eAugNode D.nodes).length + 4 ≤ U)
    (hB : 3 * (encList eAugNode D.nodes).length + (eDagCache K).length + 30 ≤ B)
    {fuel i g : ℕ} {ks : List OutCont} (hok : gateDescStateOk L U B (.call fuel i g ks)) :
    gateDescStateOk (L + U) U B (gateDescStep D K (.call fuel i g ks)) := by
  obtain ⟨hf, hi, hg, hlen, hks⟩ := hok
  cases fuel with
  | zero => trivial
  | succ f =>
    dsimp only [gateDescStep]
    cases hnd : D.nodes[i]? with
    | none => trivial
    | some nd =>
      have hfields := (payload_le_length_eAugNode nd).trans
        (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hnd))
      cases nd with dsimp only at hfields ⊢
      | leaf | gen | subst | propagate => exact ⟨hi, by simp, hg, by omega, hks⟩
      | wire => trivial
      | pi n k fam =>
        split_ifs with hpi
        · have hloc := Algorithms.Lean.locateBlock_spec (S := memberSizeSum fam) hpi
            (by rw [DagCodeFamilySums.memberSizeSum_eq]; exact Nat.zero_le _)
          exact ⟨hi, (Nat.size_le_size (le_of_lt hloc.1)).trans (by omega),
            (Nat.size_le_size (Nat.sub_le ..)).trans hg,
            outContOk.cons (by omega) hks ⟨by omega, (Nat.size_le_size hloc.2.1).trans hg⟩⟩
        · trivial
      | comp _ _ c | append _ c _ | parallel _ _ c _ =>
        have := size_dagCache_size_le K c
        have := size_dagCache_outputCount_le K c
        split_ifs <;>
          first | exact ⟨by omega, by omega, hg, by omega, hks⟩
                | exact ⟨by omega, by omega, hg,
                    outContOk.cons (by omega) hks ⟨by omega, by omega⟩⟩
                | exact ⟨by omega, by omega, (Nat.size_le_size (Nat.sub_le ..)).trans hg,
                    outContOk.cons (by omega) hks ⟨by omega, by omega⟩⟩
      | replicate n k c =>
        have := size_dagCache_size_le K c
        split_ifs
        · exact ⟨by omega, by omega, (Nat.size_le_size (Nat.mod_le ..)).trans hg,
            outContOk.cons (by omega) hks
              ⟨by omega, by omega, by omega, (Nat.size_le_size (Nat.div_le_self ..)).trans hg⟩⟩
        · trivial
      | balanced n op unit k fam =>
        exact gateDescStep_balanced_ok K hfields hU hB hf hi hg hlen hks

private theorem gateDescStep_ok (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache) {L U B : ℕ}
    (hU : (encList eAugNode D.nodes).length + 4 ≤ U)
    (hB : 3 * (encList eAugNode D.nodes).length + (eDagCache K).length + 30 ≤ B)
    {st : GateDescState} (hok : gateDescStateOk L U B st) :
    gateDescStateOk (L + U) U B (gateDescStep D K st) := by
  rcases st with ⟨fuel, i, g, ks⟩ | ⟨il, sub, gl, ks⟩ | _
  · exact gateDescStep_call_ok D K hU hB hok
  · exact ⟨hok.1, hok.2.1, hok.2.2.1, by have := hok.2.2.2.1; omega, hok.2.2.2.2⟩
  · trivial

private theorem length_eGateDescState_le {L U B : ℕ} {st : GateDescState}
    (hok : gateDescStateOk L U B st) :
    (eGateDescState st).length ≤ 6 * U + 6 * B + L * (20 * U + 40 * B + 41) + 16 := by
  rcases st with ⟨f, i, g, ks⟩ | ⟨il, sub, gl, ks⟩ | _
  iterate 2
    obtain ⟨_, _, _, hlen, hmem⟩ := hok
    have := length_outConts_le hlen hmem
    enc_len [eGateDescState_apply, eGateDescState_toSum, length_encNat_eq_size]
  · enc_len [eGateDescState_apply, eGateDescState_toSum, encUnit_apply]

/-- `gateDescBounded` is polynomial-time for every encoded DAG and cache, in a unary step budget,
node fuel and node index and a binary gate index. -/
theorem gateDescBounded_polyTime
    {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache} {steps fuel i g : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => gateDescBounded (D x) (K x) (steps x) (fuel x) (i x) (g x))
      encIn (encOption encGate) := by
  let U : γ → ℕ := fun x => (encList eAugNode (D x).nodes).length + fuel x + i x + 4
  let B : γ → ℕ := fun x =>
    3 * (encList eAugNode (D x).nodes).length + (eDagCache (K x)).length + (g x).size + 30
  have hiter := (iterateWith_spec
    (step := fun p st => gateDescStep p.1 p.2 st) (hD.prod hK) hfuel
    (eGateDescState_call_polyTime hfuel hi hg (const (encOut := encList eOutCont) []))
    gateDescStep_polyTime
    (fun x s st => gateDescStateOk (s * U x) (U x) (B x) st)
    (fun x => ⟨by dsimp only [U]; omega, by dsimp only [U]; omega,
      by dsimp only [B]; omega, by simp, by simp⟩)
    (fun x s st _ hok => by
      have hstep := gateDescStep_ok (D x) (K x) (by dsimp only [U]; omega)
        (by dsimp only [B]; omega) hok
      rwa [← Nat.succ_mul] at hstep)
    (size := fun x => 6 * U x + 6 * B x + (fuel x * U x) * (20 * U x + 40 * B x + 41) + 16)
    (by growth_poly [eAugDag_nodes_polyTime hD, hK, hfuel, hi, hg,
      fun n : ℕ => (length_encNat_eq_size n).symm])
    (fun x s st hs hok => (length_eGateDescState_le hok).trans (by gcongr))).1
  have hwire : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × List OutCont =>
      (gateLeafLookup (D p.1) p.2.1 p.2.2.1 p.2.2.2.1).map fun gate =>
        (gate.1, gate.2.map fun w => outRetGet (outRun (D p.1) (K p.1)
          (dagWireCap (D p.1) (K p.1)) (steps p.1) (.ret (some w) p.2.2.2.2))))
      (encProd encIn (encProd encUnary (encProd encNat (encProd encNat (encList eOutCont)))))
      (encOption encGate) := by
    refine optionMapWithInput
      (gateLeafLookup_polyTime (by polytime) (by polytime) (by polytime) (by polytime)) ?_
    refine (fst' (snd _ _)).prod (mapWithInput (snd' (snd _ _)) ?_)
    exact outRetGet_polyTime (outRun_polyTime (by polytime) (by polytime)
      (dagWireCap_polyTime (by polytime) (by polytime)) (by polytime)
      (eOutState_ret_polyTime ((optionSome encNat).comp (by polytime)) (by polytime)))
  refine ((eGateDescState_elim_polyTime (const none) hwire (const none)).comp
    (id'.prod hiter)).of_enc_eq fun x => congrArg (encOption encGate) ?_
  dsimp only [Function.comp_apply, gateDescBounded]
  cases (gateDescStep (D x) (K x))^[fuel x] (.call (fuel x) (i x) (g x) []) <;> rfl

end GateDesc

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
