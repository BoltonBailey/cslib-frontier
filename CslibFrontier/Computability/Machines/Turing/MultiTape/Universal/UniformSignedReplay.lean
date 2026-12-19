/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.ReplayMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.EncLen
-- To keep PolyTime tactics out of the fixed-degree replay module, reuse the body of replaySign,
-- Status, eStatus, scanIndex, checkPadding, pad_degree, scanAll, finishScan, Within, within_start,
-- within_fold, statusLinearFactor and linear_status_bound here.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.ReplayMachine
-- To avoid exporting table helpers, reuse the body of indexedTick, arityTag, tagEntry,
-- arityTable, replayTable, appliedTick, allowedIndex, allowedIndex_degree and verdict_degree.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.IndexedReplay

/-!
# Replay of a runtime signed description

The signed verifier for the Hamiltonian-cycle projection reads the program from its input.
The cost of dispatch therefore includes computing transition multiplicities from that table.

## Main definitions

* `signedWordVerdict` evaluates an encoded description on a supplied indexed word.

## Main results

* `computableInPolyTime_signedWordVerdict` includes the description in the input length.
* `sum_signedWordVerdict`: summing `signedWordVerdict` over all `t`-bit guess words reproduces
  `run t x`.
-/

public section

namespace Turing.MultiTapeTM.Universal.Signed

open ComputableInPolyTime

private theorem actions_poly :
    ComputableInPolyTime (fun p : Desc × Key => actions p.1 p.2)
      (encProd eDesc eKey) (encList eAct) := by
  polytime [actions]

private theorem arityTag_poly :
    ComputableInPolyTime (fun p : Desc × Key => arityTag p.1 p.2)
      (encProd eDesc eKey) eSym := by
  let tag (as : List Act) := if as.length = 1 then some 1 else
    if as.length = 2 then some 2 else (none : Option ℕ)
  have ht : ComputableInPolyTime tag (encList eAct) eSym := by
    polytime [tag]
  apply (ht.comp actions_poly).of_enc_eq
  intro p
  simp only [Function.comp_apply, arityTag, tag]
  rcases actions p.1 p.2 with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp

private theorem tagEntry_poly :
    ComputableInPolyTime (fun p : Desc × (Key × Act) => tagEntry p.1 p.2)
      (encProd eDesc (encProd eKey eAct)) (encProd eKey eAct) := by
  have ht := arityTag_poly
  polytime [tagEntry]

private theorem arityTable_poly :
    ComputableInPolyTime arityTable eDesc eDesc := by
  have ht := tagEntry_poly
  polytime [arityTable]

private theorem replayTable_poly :
    ComputableInPolyTime (fun p : Desc × Bool => replayTable p.1 p.2)
      (encProd eDesc encBool) eDesc := by
  polytime [replayTable]

/-- One machine executes an indexed signed transition with both the description and
the current configuration supplied at run time. -/
private theorem computableInPolyTime_indexedTick :
    ComputableInPolyTime (fun p : Desc × TickInput =>
      indexedTick p.1 p.2.input p.2.current p.2.bit)
      (encProd eDesc eTickInput) (encSum encSign eState) := by
  have ht := arityTable_poly
  have hr := replayTable_poly
  have ha := allowedIndex_degree.computableInPolyTime
  have hv := verdict_degree.computableInPolyTime
  have ho := (ComputableInDegree.optionToList encUnary).computableInPolyTime
  have hstep (d : Desc × TickInput → Desc)
      (hd : ComputableInPolyTime d (encProd eDesc eTickInput) eDesc) :
      ComputableInPolyTime (fun p => Universal.step (d p) p.2.input p.2.current.cfg)
        (encProd eDesc eTickInput) (encProd eCfg eSym) := by
    apply computableInPolyTime_step.comp (g := fun p => ((d p, p.2.input), p.2.current.cfg))
    polytime
  have htag := hstep (fun p => arityTable p.1) (by polytime)
  have hnext := hstep (fun p => replayTable p.1 p.2.bit) (by polytime)
  polytime [indexedTick, appliedTick]

private abbrev Param := Desc × List ℕ
private abbrev eParam := encProd eDesc (encList encUnary)
private abbrev eRound := encProd (encProd eParam eStatus) encBool

private theorem uniform_scanIndex :
    ComputableInPolyTime (fun p : (Param × Status) × Bool =>
      scanIndex p.1.1.1 p.1.1.2 p.1.2 p.2) eRound eStatus := by
  have hp := pad_degree.computableInPolyTime
  have ht := computableInPolyTime_indexedTick.comp
    (g := fun p : ((Param × Status) × Bool) × State => (p.1.1.1.1, ⟨p.1.1.1.2, p.2, p.1.2⟩))
    (encIn := encProd eRound eState) (by polytime)
  polytime [scanIndex]

private abbrev eInput := encProd eParam (encList encBool)

private theorem uniform_scanAll :
    ComputableInPolyTime (fun p : Param × List Bool => scanAll p.1.1 (p.1.2, p.2))
      eInput eStatus := by
  let N (p : Param × List Bool) := (eInput p).length
  refine foldlWith (step := fun (q : Param) s b => scanIndex q.1 q.2 s b)
    (par := Prod.fst) (list := Prod.snd) (encL := encList encBool)
    (init := fun p => Sum.inr (initial p.1.1))
    (by polytime) (by polytime) (by polytime [initial]) uniform_scanIndex
    (B := fun p => 200 * (N p + 1) ^ 3)
    (PolyBounded.of_forall_le 200 3 fun _ => le_rfl) ?_
  intro p i _
  let d := p.1.1
  let x := p.1.2
  let bs := p.2.take i
  have hz := within_fold d x bs (.inr (initial d)) 0 (within_start d x)
  have hbound := linear_status_bound d x _ _ hz
  have hlen : descLen d ≤ N p ∧ (encList encUnary x).length + bs.length ≤ N p := by
    have hb := length_le_length_encList encBool p.2
    enc_len [N, eInput, eParam, descLen, d, x, bs, List.length_take]
  have hC : statusLinearFactor (descLen d) ≤ 200 * (descLen d + 1) ^ 2 := by
    dsimp only [statusLinearFactor, cfgBound, tapeBound]
    nlinarith [Nat.zero_le ((descLen d) ^ 2)]
  apply hbound.trans
  rw [Nat.zero_add, pow_succ _ 2, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (hC.trans (Nat.mul_le_mul_left 200
    (Nat.pow_le_pow_left (Nat.add_le_add_right hlen.1 1) _))) (Nat.add_le_add_right hlen.2 1)

/-- Uniform polynomial-time signed replay, including all ticks of the supplied guess word.
The table and job are both runtime inputs. -/
private theorem computableInPolyTime_replaySign :
    ComputableInPolyTime (fun p : Param × List Bool => replaySign p.1.1 (p.1.2, p.2))
      eInput encSign := by
  have hs := uniform_scanAll
  have ht := computableInPolyTime_indexedTick.comp
    (g := fun p : (Param × List Bool) × State => (p.1.1.1, ⟨p.1.1.2, p.2, false⟩))
    (encIn := encProd eInput eState) (by polytime)
  polytime [replaySign, finishScan]

private theorem binarySymbol_poly :
    ComputableInPolyTime binarySymbol eSym encBool := by
  have h : ComputableInPolyTime (fun a : Option ℕ =>
      decide (a = none) || decide (a = some 0) || decide (a = some 1)) eSym encBool := by
    polytime
  apply h.of_enc_eq
  intro a
  rcases a with _ | ⟨_ | _ | v⟩ <;> simp [binarySymbol]

private theorem valid_poly : ComputableInPolyTime valid eDesc encBool := by
  have ha := actions_poly
  have hb := binarySymbol_poly
  have ho : ComputableInPolyTime (fun v : Option (Option ℕ) => v.all binarySymbol)
      (encOption eSym) encBool := by
    apply (hb.comp (ComputableInDegree.optionGetD eSym none).computableInPolyTime).of_enc_eq
    intro v
    cases v <;> rfl
  polytime [valid]

private def framedDescription (w : List Bool) := decodeDesc (undelimit w)

private theorem framedDescription_poly :
    ComputableInPolyTime framedDescription encBits eDesc := by
  polytime [framedDescription]

private theorem canonicalDescription_poly :
    ComputableInPolyTime (fun w => decide (delimit (eDesc (framedDescription w)) <+: w) &&
      valid (framedDescription w)) encBits encBool := by
  have hd := framedDescription_poly
  have hv := valid_poly
  simp only [List.prefix_iff_eq_take]
  polytime

/-- The verdict on one indexed guess word, with invalid program descriptions rejected. -/
@[expose] def signedWordVerdict (x bits : List Bool) : SignType :=
  match decode x with
  | none => .zero
  | some d => replaySign d (x.map eBit, bits)

/-- A uniform multitape algorithm for the two input words of the signed verifier. It
validates the framed table before replaying it on the supplied index bits. -/
theorem computableInPolyTime_signedWordVerdict :
    ComputableInPolyTime (fun p : List Bool × List Bool => signedWordVerdict p.1 p.2)
      (encProd encBits encBits) encSign := by
  have hd := framedDescription_poly
  have hc := canonicalDescription_poly
  have hr := computableInPolyTime_replaySign
  have h : ComputableInPolyTime (fun p : List Bool × List Bool =>
      let d := framedDescription p.1
      if decide (delimit (eDesc d) <+: p.1) && valid d then
        replaySign d (p.1.map eBit, p.2)
      else SignType.zero) (encProd encBits encBits) encSign := by
    polytime
  apply h.of_enc_eq
  intro p
  dsimp only [signedWordVerdict, decode, framedDescription]
  split_ifs <;> simp_all

/-- Guessing one bit per simulated tick reproduces `run t x` from `signedWordVerdict`. -/
theorem sum_signedWordVerdict (t : ℕ) (x : List Bool) :
    ∑ b : Fin t → Bool, (signedWordVerdict x (List.ofFn b) : ℤ) = run t x := by
  cases hd : decode x with
  | none => simp [signedWordVerdict, run, hd]
  | some d =>
    simpa only [signedWordVerdict, run, hd, replaySign_eq] using
      sum_indexedReplay d (x.map eBit) (initial d) t

end Turing.MultiTapeTM.Universal.Signed
