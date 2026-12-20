/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FramePrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Split
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.Space

/-!
# Depth-space evaluation of De Morgan circuits (Borodin's simulation)

This module proves Borodin's space-optimal evaluation bound for bounded-fan-in De Morgan circuits
[Borodin1977]: a De Morgan circuit `c` of depth `d` on an input word `x` can be evaluated by a
multi-tape Turing machine within workspace `O(d + log₂ |enc(x, c)|)`
(`Cslib.Circuits.Boolean.computableInSpace_evalCircuit_depth`).

A naive recursive traversal stores one `O(log |c|)`-bit wire index per depth level, costing
`O(d · log |c|)` space. Following [Borodin1977], the stack stores only a 3-state frame per level
(`EvalFrame`: descending left, descending right with left child `false`, or descending right with
left child `true`), using `O(d)` bits in total. At each step, the current wire index is recomputed
from the designated output wire by walking the path from top to bottom in `O(d + log |enc(x, c)|)`
space, querying gate entries from `encList encGate` by binary index without copying the gate list.

## Main definitions

* `Cslib.Circuits.Boolean.evalCircuitOnBits`: evaluate a single-output De Morgan circuit on a bit
  word (returning `false` when lengths disagree).

## Main results

* `Cslib.Circuits.Boolean.computableInSpace_evalCircuit_depth`: Borodin's space bound
  `O(c.depth + log₂ |enc(x, c)|)` for evaluating De Morgan circuits.

## References

* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- Bind an intermediate value `h (r, a)` into a context-space function `g (b, proj a)`,
keeping the budget `(encR r).length + log₂ (encA a).length` without unfolding encodings. -/
private theorem bindWith_context_proj {R A A₀ B C : Type}
    {encR : R ↪ List Bool} {encA : A ↪ List Bool} {encA₀ : A₀ ↪ List Bool}
    {encB : B ↪ List Bool} {encC : C ↪ List Bool}
    {proj : A → A₀} {h : R × A → B} {g : B × A₀ → C}
    (hproj : ComputableInLogSpace proj encA encA₀)
    (hproj_le : ∀ a, (encA₀ (proj a)).length ≤ (encA a).length)
    (hh : ComputableInSpaceWithOutput h (encProd encR encA) encB
      fun p => (encR p.1).length + Nat.log2 (encA p.2).length)
    (hg : ComputableInSpaceWithOutput g (encProd encB encA₀) encC
      fun p => (encB p.1).length + Nat.log2 (encA₀ p.2).length) :
    ComputableInSpaceWithOutput (fun p : R × A => g (h p, proj p.2)) (encProd encR encA) encC
      fun p => (encR p.1).length + Nat.log2 (encA p.2).length := by
  let S : R × A → ℕ := fun p => 2 * (encR p.1).length + Nat.log2 (encA p.2).length + 2
  have hg' := hg.comp_logSpace_context (S := S)
    (by logspace : ComputableInLogSpace (fun x : B × (R × A) => (x.1, proj x.2.2))
      (encProd encB (encProd encR encA)) (encProd encB encA₀))
    (.of_le fun x => by
      have : Nat.log2 (encA₀ (proj x.2.2)).length ≤ Nat.log2 (encA x.2.2).length := by
        simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (hproj_le x.2.2)
      dsimp only [S]
      omega)
    (log2_length_encProd_le encR encA)
  refine (ComputableInSpaceWithOutput.bindWith hh hg').weaken ⟨6, fun p => ?_⟩
  have := log2_length_encProd_le encR encA p
  dsimp only [S]
  omega

private theorem bindWith_context {R A B C : Type}
    {encR : R ↪ List Bool} {encA : A ↪ List Bool} {encB : B ↪ List Bool} {encC : C ↪ List Bool}
    {h : R × A → B} {g : B × A → C}
    (hh : ComputableInSpaceWithOutput h (encProd encR encA) encB
      fun p => (encR p.1).length + Nat.log2 (encA p.2).length)
    (hg : ComputableInSpaceWithOutput g (encProd encB encA) encC
      fun p => (encB p.1).length + Nat.log2 (encA p.2).length) :
    ComputableInSpaceWithOutput (fun p : R × A => g (h p, p.2)) (encProd encR encA) encC
      fun p => (encR p.1).length + Nat.log2 (encA p.2).length :=
  budget_let (S := fun a => Nat.log2 (encA a).length) hh hg (.refl _)
    (.of_le fun _ => Nat.le_add_left _ _)

/-! ### Binary-indexed element lookup in `encList` -/

private structure ListScanState where
  pos : ℕ
  idx : ℕ
  target : ℕ
  acc : List Bool
  inData : Bool
  found : Bool
  done : Bool

private enc_structure encListScanState : ListScanState logspace where
  pos : encNat,
  idx : encNat,
  target : encNat,
  acc : encBits,
  inData : encBool,
  found : encBool,
  done : encBool

private def listScanStep (p : ListScanState × (ℕ × List Bool)) : Option ListScanState :=
  let st := p.1
  if st.done then none
  else
    match p.2.2[st.pos]? with
    | none => some { st with acc := [], found := false, done := true }
    | some b =>
      if st.inData then
        some { st with
          pos := st.pos + 1
          acc := if st.idx = st.target then st.acc ++ [b] else []
          inData := false }
      else if b then
        some { st with pos := st.pos + 1, inData := true }
      else if st.idx = st.target then
        some { st with found := true, done := true }
      else
        some { st with pos := st.pos + 1, idx := st.idx + 1, acc := [], inData := false }

private theorem listScanStep_inSpace :
    ComputableInSpaceWithOutput listScanStep
      (encProd encListScanState (encProd encNat encBits)) (encSilentOption encListScanState)
      fun p => (encListScanState p.1).length + Nat.log2 (encProd encNat encBits p.2).length := by
  let encCtx : (ℕ × List Bool) ↪ List Bool := encProd encNat encBits
  let B : ListScanState × (ℕ × List Bool) → ℕ :=
    fun p => (encListScanState p.1).length + Nat.log2 (encCtx p.2).length
  have : ComputableInSpaceWithOutput (fun p : ListScanState × (ℕ × List Bool) => p.1)
      (encProd encListScanState encCtx) encListScanState B := budget_registers (.refl _)
  have : ComputableInSpaceWithOutput
      (fun p : ListScanState × (ℕ × List Bool) => p.2.2[p.1.pos]?)
      (encProd encListScanState encCtx) (encSilentOption encBool) B :=
    (computableInLogSpace_bitsGetElem?.comp' (by logspace : ComputableInLogSpace
      (fun p : ListScanState × (ℕ × List Bool) => (p.2.2, p.1.pos))
      (encProd encListScanState encCtx) (encProd encBits encNat))).inSpace_context ⟨2, fun p => by
        cases h : p.2.2[p.1.pos]? <;> simp [h, encSilentOption]⟩
  have hsnoc : ComputableInSpaceWithOutput (fun p : List Bool × Bool => p.1 ++ [p.2])
      (encProd encBits encBool) encBits (fun p => (encProd encBits encBool p).length) :=
    ((fst encBits encBool).append ((snd encBits encBool).of_enc_eq (encC := encBits)
      (g := fun p : List Bool × Bool => [p.2]) fun _ => rfl) fun _ => rfl).weaken
      (.add (.refl _) (.refl _))
  have := budget_comp_linear hsnoc (by space : ComputableInSpaceWithOutput
    (fun p : ListScanState × (ℕ × List Bool) => (p.1.acc, (p.2.2[p.1.pos]?).getD false))
    (encProd encListScanState encCtx) (encProd encBits encBool) B)
  refine (by space : ComputableInSpaceWithOutput (fun p : ListScanState × (ℕ × List Bool) =>
      if p.1.done then none
      else some (if (p.2.2[p.1.pos]?).isSome then
        if p.1.inData then ⟨p.1.pos + 1, p.1.idx, p.1.target,
          if p.1.idx = p.1.target then p.1.acc ++ [(p.2.2[p.1.pos]?).getD false] else [],
          false, p.1.found, p.1.done⟩
        else if (p.2.2[p.1.pos]?).getD false then
          ⟨p.1.pos + 1, p.1.idx, p.1.target, p.1.acc, true, p.1.found, p.1.done⟩
        else if p.1.idx = p.1.target then
          ⟨p.1.pos, p.1.idx, p.1.target, p.1.acc, p.1.inData, true, true⟩
        else ⟨p.1.pos + 1, p.1.idx + 1, p.1.target, [], false, p.1.found, p.1.done⟩
      else ⟨p.1.pos, p.1.idx, p.1.target, [], p.1.inData, false, true⟩))
    (encProd encListScanState encCtx) (encSilentOption encListScanState) B).of_enc_eq
    fun ⟨⟨pos, idx, target, acc, inData, found, done⟩, _, raw⟩ => congrArg _ (by
      cases done <;> cases h : raw[pos]? <;> grind [listScanStep])

private theorem encList_chunk_end_le {ε : Type} (encE : ε ↪ List Bool) (l : List ε)
    {idx : ℕ} (hlt : idx < l.length) :
    (encList encE (l.take idx)).length + (2 * (encE l[idx]).length + 1) ≤
      (encList encE l).length := by
  have h := congrArg List.length (encList_split_at encE l hlt)
  enc_len at h ⊢

private theorem encList_getElem?_chunk {ε : Type} (encE : ε ↪ List Bool) (l : List ε)
    {idx t : ℕ} (hlt : idx < l.length) (ht : t < (delimit (encE l[idx])).length) :
    (encList encE l)[(encList encE (l.take idx)).length + t]? = (delimit (encE l[idx]))[t]? := by
  rw [encList_split_at encE l hlt, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left ht]

private def listScanFinal {ε : Type} (encE : ε ↪ List Bool) (p : ℕ × List ε) : ListScanState :=
  match p.2[p.1]? with
  | none => ⟨(encList encE p.2).length, p.2.length, p.1, [], false, false, true⟩
  | some e =>
    ⟨(encList encE (p.2.take p.1)).length + 2 * (encE e).length, p.1, p.1, encE e, false, true,
      true⟩

private def ListScanInv {ε : Type} (encE : ε ↪ List Bool) (p : ℕ × List ε) (m : ℕ) :
    ListScanState → Prop
  | ⟨pos, idx, tgt, acc, inData, found, true⟩ =>
    tgt = p.1 ∧ pos ≤ (encList encE p.2).length ∧ idx ≤ p.2.length ∧
      m = 2 * ((encList encE p.2).length + 1 - pos) ∧
      (⟨pos, idx, tgt, acc, inData, found, true⟩ : ListScanState) = listScanFinal encE p
  | ⟨pos, idx, tgt, acc, inData, found, false⟩ =>
    tgt = p.1 ∧ pos ≤ (encList encE p.2).length ∧ idx ≤ p.2.length ∧
      m = 2 * ((encList encE p.2).length + 1 - pos) + 1 ∧
      found = false ∧ idx ≤ p.1 ∧
      if h : idx < p.2.length then
        let off := (encList encE (p.2.take idx)).length
        let w := encE p.2[idx]
        match inData with
        | true => ∃ j < w.length, pos = off + 2 * j + 1 ∧ acc = if idx = p.1 then w.take j else []
        | false => ∃ j ≤ w.length, pos = off + 2 * j ∧ acc = if idx = p.1 then w.take j else []
      else
        idx = p.2.length ∧ pos = (encList encE p.2).length ∧ inData = false ∧ acc = []

private theorem listScan_step_inData {ε : Type} (encE : ε ↪ List Bool) (p : ℕ × List ε)
    {m : ℕ} {st st' : ListScanState}
    (htgt : st.target = p.1) (hidx : st.idx ≤ p.2.length) (hdone : st.done = false)
    (hfound : st.found = false) (hidx_le : st.idx ≤ p.1) (hlt : st.idx < p.2.length)
    (hin : st.inData = true)
    (hm : m = 2 * ((encList encE p.2).length + 1 - st.pos) + 1)
    (hjex : ∃ j < (encE p.2[st.idx]).length,
      st.pos = (encList encE (p.2.take st.idx)).length + 2 * j + 1 ∧
      st.acc = if st.idx = p.1 then (encE p.2[st.idx]).take j else [])
    (hst' : listScanStep (st, (p.1, encList encE p.2)) = some st') :
    ∃ m' < m, ListScanInv encE p m' st' := by
  have hbound := encList_chunk_end_le encE p.2 hlt
  obtain ⟨j, hj, hpos_eq, hacc_eq⟩ := hjex
  have hread : (encList encE p.2)[st.pos]? = some (encE p.2[st.idx])[j] := by
    rw [hpos_eq, Nat.add_assoc, encList_getElem?_chunk encE p.2 hlt (by enc_len),
      getElem?_delimit_two_mul_add_one hj, List.getElem?_eq_getElem hj]
  simp only [listScanStep, hdone, Bool.false_eq_true, ↓reduceIte, hread, hin, htgt,
    Option.some.injEq] at hst'
  subst hst'
  refine ⟨2 * ((encList encE p.2).length + 1 - (st.pos + 1)) + 1, by omega,
    rfl, by omega, hidx, rfl, hfound, hidx_le, ?_⟩
  simp only [hlt, ↓reduceDIte]
  exact ⟨j + 1, by omega, by omega, by split_ifs with heq <;> simp [hacc_eq, heq]⟩

private theorem listScan_step_tag {ε : Type} (encE : ε ↪ List Bool) (p : ℕ × List ε)
    {m : ℕ} {st st' : ListScanState}
    (htgt : st.target = p.1) (hpos : st.pos ≤ (encList encE p.2).length)
    (hidx : st.idx ≤ p.2.length) (hdone : st.done = false)
    (hfound : st.found = false) (hidx_le : st.idx ≤ p.1) (hlt : st.idx < p.2.length)
    (hin : st.inData = false)
    (hm : m = 2 * ((encList encE p.2).length + 1 - st.pos) + 1)
    (hjex : ∃ j ≤ (encE p.2[st.idx]).length,
      st.pos = (encList encE (p.2.take st.idx)).length + 2 * j ∧
      st.acc = if st.idx = p.1 then (encE p.2[st.idx]).take j else [])
    (hst' : listScanStep (st, (p.1, encList encE p.2)) = some st') :
    ∃ m' < m, ListScanInv encE p m' st' := by
  have hbound := encList_chunk_end_le encE p.2 hlt
  obtain ⟨j, hj, hpos_eq, hacc_eq⟩ := hjex
  by_cases hjlt : j < (encE p.2[st.idx]).length
  · have hread : (encList encE p.2)[st.pos]? = some true := by
      rw [hpos_eq, encList_getElem?_chunk encE p.2 hlt (by enc_len), getElem?_delimit_two_mul hjlt]
    simp only [listScanStep, hdone, Bool.false_eq_true, ↓reduceIte, hread, hin,
      Option.some.injEq] at hst'
    subst hst'
    refine ⟨2 * ((encList encE p.2).length + 1 - (st.pos + 1)) + 1, by omega,
      htgt, by omega, hidx, rfl, hfound, hidx_le, ?_⟩
    simp only [hlt, ↓reduceDIte]
    exact ⟨j, hjlt, by omega, hacc_eq⟩
  · have hjeq : j = (encE p.2[st.idx]).length := by omega
    have hread : (encList encE p.2)[st.pos]? = some false := by
      rw [hpos_eq, hjeq, encList_getElem?_chunk encE p.2 hlt (by enc_len),
        getElem?_delimit_two_mul_length]
    simp only [listScanStep, hdone, Bool.false_eq_true, ↓reduceIte, hread, hin, htgt] at hst'
    by_cases heq : st.idx = p.1 <;>
      simp only [heq, ↓reduceIte, Option.some.injEq] at hst' <;> subst hst'
    · exact ⟨2 * ((encList encE p.2).length + 1 - st.pos), by omega, rfl, hpos, heq ▸ hidx, rfl, by
        simp [listScanFinal, ← heq, List.getElem?_eq_getElem hlt, hpos_eq, hjeq, hacc_eq]⟩
    · have hoff_succ : (encList encE (p.2.take (st.idx + 1))).length =
          (encList encE (p.2.take st.idx)).length + 2 * (encE p.2[st.idx]).length + 1 := by
        enc_len [List.take_succ_eq_append_getElem hlt, encList_append, List.append_nil]
      refine ⟨2 * ((encList encE p.2).length + 1 - (st.pos + 1)) + 1, by omega,
        rfl, by omega, by omega, rfl, hfound, by omega, ?_⟩
      by_cases hlt' : st.idx + 1 < p.2.length
      · simp only [hlt', ↓reduceDIte]
        exact ⟨0, Nat.zero_le _, by omega, by simp⟩
      · have htake : p.2.take (st.idx + 1) = p.2 := List.take_of_length_le (by omega)
        simp only [hlt', ↓reduceDIte, and_true]
        exact ⟨by omega, by rw [hpos_eq, hjeq, ← hoff_succ, htake]⟩

private theorem listScan_step_inv {ε : Type} (encE : ε ↪ List Bool) (p : ℕ × List ε)
    {m : ℕ} {st st' : ListScanState} (hinv : ListScanInv encE p m st)
    (hst' : listScanStep (st, (p.1, encList encE p.2)) = some st') :
    ∃ m' < m, ListScanInv encE p m' st' := by
  rcases st with ⟨pos, idx, tgt, acc, inData, found, _ | _⟩
  · obtain ⟨htgt, hpos, hidx, hm, hfound, hidx_le, hcase⟩ := hinv
    by_cases hlt : idx < p.2.length <;> simp only [hlt, ↓reduceDIte] at hcase
    · cases inData
      · exact listScan_step_tag encE p htgt hpos hidx rfl hfound hidx_le hlt rfl hm hcase hst'
      · exact listScan_step_inData encE p htgt hidx rfl hfound hidx_le hlt rfl hm hcase hst'
    · obtain ⟨hidx_eq, hpos_eq, hin, _⟩ := hcase
      have hread : (encList encE p.2)[pos]? = none := List.getElem?_eq_none (by omega)
      simp only [listScanStep, Bool.false_eq_true, ↓reduceIte, hread, Option.some.injEq] at hst'
      subst hst'
      exact ⟨2 * ((encList encE p.2).length + 1 - pos), by omega, htgt, hpos, hidx, rfl, by
        simp [listScanFinal, List.getElem?_eq_none (show p.2.length ≤ p.1 by omega),
          hpos_eq, hidx_eq, htgt, hin]⟩
  · simp [listScanStep] at hst'

private theorem listScan_budget_inv {ε : Type} (encE : ε ↪ List Bool) (p : ℕ × List ε)
    {m : ℕ} {st : ListScanState} (hinv : ListScanInv encE p m st) :
    (encListScanState st).length + Nat.log2 (encProd encNat (encList encE) p).length ≤
      24 * ((encNat p.1).length + Nat.log2 (encList encE p.2).length +
        (p.2[p.1]?.elim 0 fun e => (encE e).length) + 1) := by
  rcases st with ⟨pos, idx, tgt, acc, inData, found, done⟩
  have ⟨htgt, hpos, hidx, hacc_len⟩ : tgt = p.1 ∧ pos ≤ (encList encE p.2).length ∧
      idx ≤ p.2.length ∧ acc.length ≤ (p.2[p.1]?.elim 0 fun e => (encE e).length) := by
    cases done with
    | true =>
      obtain ⟨htgt, hpos, hidx, -, hfinal⟩ := hinv
      refine ⟨htgt, hpos, hidx, ?_⟩
      rw [show acc = (listScanFinal encE p).acc from congrArg ListScanState.acc hfinal]
      cases hget : p.2[p.1]? <;> simp [listScanFinal, hget]
    | false =>
      obtain ⟨htgt, hpos, hidx, -, -, -, hcase⟩ := hinv
      refine ⟨htgt, hpos, hidx, ?_⟩
      by_cases hlt : idx < p.2.length <;> simp only [hlt, ↓reduceDIte] at hcase
      · have ⟨j, hj⟩ : ∃ j, acc = if idx = p.1 then (encE p.2[idx]).take j else [] := by
          cases inData <;> exact ⟨hcase.choose, hcase.choose_spec.2.2⟩
        by_cases heq : idx = p.1
        · simp [hj, heq, List.getElem?_eq_getElem (heq ▸ hlt)]
        · simp [hj, heq]
      · simp [hcase.2.2.2]
  have hpos_len := length_encNat_le_log2 hpos
  have hidx_len := length_encNat_le_log2
    (hidx.trans (SizedListEncoding.length_le (encA := encE) (encL := encList encE) p.2))
  have hlog_in := log2_length_encProd_le encNat (encList encE) p
  enc_len [encListScanState_apply, encListScanStateFields, htgt] at hlog_in ⊢

/-- Binary-indexed lookup in a framed list `encList encE`, charging only the index, `log₂` of the
encoded list length, and the length of the retrieved element (if in range). -/
private theorem encList_getElem?_inSpace {ε : Type} (encE : ε ↪ List Bool) :
    ComputableInSpaceWithOutput (fun p : ℕ × List ε => p.2[p.1]?)
      (encProd encNat (encList encE)) (encSilentOption encE)
      fun p => (encNat p.1).length + Nat.log2 (encList encE p.2).length +
        (p.2[p.1]?.elim 0 fun e => (encE e).length) := by
  have hloop := loopWith_of_invariant (encA := encProd encNat (encList encE))
    (encR := encListScanState)
    (f := listScanFinal encE)
    (B := fun p => 24 * ((encNat p.1).length + Nat.log2 (encList encE p.2).length +
      (p.2[p.1]?.elim 0 fun e => (encE e).length) + 1))
    (ListScanInv encE)
    (by
      have := framedPrefix Prod.fst (encProd encNat (encList encE)) encNat
        (fun p => encList encE p.2) fun _ => rfl
      space : ComputableInSpaceWithOutput
        (fun p : ℕ × List ε => (⟨0, 0, p.1, [], false, false, false⟩ : ListScanState))
        (encProd encNat (encList encE)) encListScanState fun p => (encNat p.1).length)
    (of_encIn_eq (fun q : ListScanState × (ℕ × List ε) => (q.1, (q.2.1, encList encE q.2.2)))
      listScanStep_inSpace fun _ => rfl)
    (fun p => by
      refine ⟨2 * ((encList encE p.2).length + 1) + 1, rfl, Nat.zero_le _, Nat.zero_le _, rfl,
        rfl, Nat.zero_le _, ?_⟩
      by_cases h : 0 < p.2.length <;> simp only [h, ↓reduceDIte]
      · exact ⟨0, Nat.zero_le _, by simp, by simp⟩
      · simp [List.eq_nil_of_length_eq_zero (show p.2.length = 0 by omega)])
    (fun p _ _ _ hinv hst' => listScan_step_inv encE p hinv hst')
    (fun p _ st hinv hnone => by
      rcases st with ⟨pos, _, _, _, _, _, _ | _⟩
      · cases hget : (encList encE p.2)[pos]? with
        | none => simp [listScanStep, hget] at hnone
        | some _ =>
          simp only [listScanStep, hget, Bool.false_eq_true, ↓reduceIte] at hnone
          split_ifs at hnone
      · exact hinv.2.2.2.2)
    (fun p _ _ hinv => listScan_budget_inv encE p hinv)
  exact ((budget_comp_linear
      (by space : ComputableInSpaceWithOutput
        (fun st : ListScanState => if st.found then some st.acc else none)
        encListScanState (encSilentOption encBits) fun st => (encListScanState st).length)
      hloop).of_enc_eq
      (encC := encSilentOption encE) (g := fun p : ℕ × List ε => p.2[p.1]?) fun p => by
        cases hget : p.2[p.1]? <;>
          simp [listScanFinal, hget, encSilentOption_none, encSilentOption_some]).weaken
    ⟨60, fun p => by
      have := log2_length_encProd_le encNat (encList encE) p
      dsimp only
      omega⟩

/-! ### Circuit evaluation inputs and logspace-bounded accessors -/

/-- The input to Borodin's circuit evaluator: an input bit word and a single-output De Morgan
circuit. -/
private structure EvalInput where
  /-- Input bit word. -/
  bits : List Bool
  /-- Single-output De Morgan circuit bundled with its input count. -/
  circ : Σ n, Circuit signature n 1

/-- The canonical encoding of `⟨x, ⟨n, c⟩⟩`: framed input bits followed by `encCircuit 1`,
bit-for-bit identical to `encProd encBits (encCircuit 1)`. -/
private enc_structure encEvalInput : EvalInput logspace where
  bits : encBits,
  circ : (encCircuit 1)

private theorem length_encNat_wire_le (a : EvalInput) {w : ℕ} (hw : w < a.circ.1 + a.circ.2.size) :
    (encNat w).length ≤ Nat.log2 (encEvalInput a).length + 2 := by
  have hn : a.circ.1 ≤ (encEvalInput a).length :=
    (le_length_encCircuit a.circ).trans (by simp [encEvalInput_apply, encEvalInputFields])
  have hs : a.circ.2.size ≤ (encEvalInput a).length :=
    (Circuit.size_le_length_encCircuit encOp a.circ).trans
      (by simp [encEvalInput_apply, encEvalInputFields])
  have hlog := length_encNat_le_log2 (show w ≤ 2 * (encEvalInput a).length by omega)
  have hpos : (encEvalInput a).length ≠ 0 := by enc_len [encEvalInput_apply, encEvalInputFields]
  have h2 : Nat.log2 (2 * (encEvalInput a).length) ≤ Nat.log2 (encEvalInput a).length + 1 := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, mul_comm, Nat.log_mul_base one_lt_two hpos]
  omega

private theorem evalInputCode_logSpace :
    ComputableInLogSpace (fun a : EvalInput => a.circ.2.code) encEvalInput encCode :=
  (ComputableInLogSpace.of_dropDelimited (encIn := encCircuit 1) (encOut := encCode)
    (f := fun c : Σ n, Circuit signature n 1 => c.2.code) fun _ => by
      simp [encCircuit_apply, encProd_apply]).comp
    (by logspace : ComputableInLogSpace EvalInput.circ encEvalInput (encCircuit 1))

private theorem length_encGate_mem_le (a : EvalInput) {g : Op × List ℕ}
    (hg : g ∈ a.circ.2.code.1) :
    (encGate g).length ≤ 19 + 4 * Nat.log2 (encEvalInput a).length := by
  rw [Circuit.code, Program.code_eq_ofFn_lines] at hg
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
  set line := a.circ.2.program.lines j
  have hop : (encOp line.op).length ≤ 4 := by
    cases line.op with | const b => cases b <;> decide | _ => decide
  have hargs := (length_encList_le encNat line.code.2 (b := Nat.log2 (encEvalInput a).length + 2)
    fun _ hi =>
      let ⟨k, hk⟩ := List.mem_ofFn.mp hi
      hk ▸ length_encNat_wire_le a (Wire.toNat_lt _)).trans
    (Nat.mul_le_mul_right _ (show line.code.2.length ≤ 2 by
      rw [Line.length_code_snd]
      cases line.op <;> simp))
  have hlen : (encGate line.code).length =
      2 * (encOp line.op).length + 1 + (encList encNat line.code.2).length := by
    simp [encGate, Line.code_fst]
  omega

private theorem inputCount_inSpace :
    ComputableInSpaceWithOutput (fun a : EvalInput => a.circ.1) encEvalInput encNat
      fun a => Nat.log2 (encEvalInput a).length := by
  refine (ComputableInLogSpace.unaryToBinary <| (ComputableInLogSpace.of_undelimit
    (encIn := encCircuit 1) (encOut := encUnary) (f := fun c : Σ n, Circuit signature n 1 => c.1)
    fun _ => by simp [encCircuit_apply, encProd_apply]).comp
      (by logspace : ComputableInLogSpace EvalInput.circ encEvalInput (encCircuit 1)))
    |>.inSpace_of_length_log
    ⟨1, fun a => by
      simpa using length_encNat_le_log2 ((le_length_encCircuit a.circ).trans (by simp))⟩

private theorem inputCount_inSpace_ctx {R : Type} (encR : R ↪ List Bool) :
    ComputableInSpaceWithOutput (fun p : R × EvalInput => p.2.circ.1)
      (encProd encR encEvalInput) encNat
      fun p => (encR p.1).length + Nat.log2 (encEvalInput p.2).length :=
  budget_ofInput inputCount_inSpace (.refl _) (.of_le fun _ => Nat.le_add_left _ _)

private theorem outWire_inSpace :
    ComputableInSpaceWithOutput
      (fun a : EvalInput => (a.circ.2.outputs 0).toNat) encEvalInput encNat
      fun a => Nat.log2 (encEvalInput a).length := by
  have := evalInputCode_logSpace
  refine ((by logspace : ComputableInLogSpace (fun a : EvalInput => a.circ.2.code.2.headD 0)
    encEvalInput encNat).congr_fun fun _ => by simp [Circuit.code]).inSpace_of_length_log
    ⟨3, fun a => (length_encNat_wire_le a (Wire.toNat_lt (a.circ.2.outputs 0))).trans (by omega)⟩

private theorem readInputBit_inSpace :
    ComputableInSpaceWithOutput (fun p : ℕ × EvalInput => p.2.bits.getD p.1 false)
      (encProd encNat encEvalInput) encBool
      fun p => (encNat p.1).length + Nat.log2 (encEvalInput p.2).length :=
  (budget_optionGetD false ((computableInLogSpace_bitsGetElem?.comp' (by logspace :
    ComputableInLogSpace (fun p : ℕ × EvalInput => (p.2.bits, p.1))
      (encProd encNat encEvalInput) (encProd encBits encNat))).inSpace_context
    ⟨2, fun p => by cases h : p.2.bits[p.1]? <;> simp [h, encSilentOption]⟩)).of_enc_eq fun _ => by
      simp [List.getD_eq_getElem?_getD]

private theorem readGate_inSpace :
    ComputableInSpaceWithOutput (fun p : ℕ × EvalInput => p.2.circ.2.code.1[p.1]?)
      (encProd encNat encEvalInput) (encSilentOption encGate)
      fun p => (encNat p.1).length + Nat.log2 (encEvalInput p.2).length := by
  have := evalInputCode_logSpace.comp' (ComputableInLogSpace.snd encNat encEvalInput)
  refine ((encList_getElem?_inSpace encGate).comp_logSpace
    (by logspace : ComputableInLogSpace (fun p : ℕ × EvalInput => (p.1, p.2.circ.2.code.1))
      (encProd encNat encEvalInput) (encProd encNat (encList encGate)))).weaken ⟨25, fun p => ?_⟩
  have hlen_gates : (encList encGate p.2.circ.2.code.1).length ≤ (encEvalInput p.2).length := by
    have : (encEvalInput p.2).length = 2 * p.2.bits.length + 1 + (2 * p.2.circ.1 + 1 +
        (2 * (encList encGate p.2.circ.2.code.1).length + 1 +
          (encList encNat p.2.circ.2.code.2).length)) := by
      simp [encEvalInput_apply, encEvalInputFields, encCircuit_apply, encCode]
    omega
  have hlog_g : Nat.log2 (encList encGate p.2.circ.2.code.1).length ≤
      Nat.log2 (encEvalInput p.2).length := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right hlen_gates
  have hel : (p.2.circ.2.code.1[p.1]?.elim 0 fun e => (encGate e).length) ≤
      19 + 4 * Nat.log2 (encEvalInput p.2).length := by
    cases h : p.2.circ.2.code.1[p.1]? with
    | none => exact Nat.zero_le _
    | some g => exact length_encGate_mem_le p.2 (List.mem_of_getElem? h)
  have hlog_in := log2_length_encProd_le encNat encEvalInput p
  change (encNat p.1).length + Nat.log2 (encList encGate p.2.circ.2.code.1).length +
      (p.2.circ.2.code.1[p.1]?.elim 0 fun e => (encGate e).length) +
      Nat.log2 (encProd encNat encEvalInput p).length ≤
    25 * ((encNat p.1).length + Nat.log2 (encEvalInput p.2).length + 1)
  omega

/-! ### 3-state stack frames and top-down path recomputation -/

/-- A 3-state stack frame for Borodin's depth-space evaluation of fan-in-2 De Morgan circuits. -/
private inductive EvalFrame where
  | left
  | rightWithFalse
  | rightWithTrue
  deriving DecidableEq

private instance : FinEnum EvalFrame :=
  FinEnum.ofList [.left, .rightWithFalse, .rightWithTrue] fun f => by cases f <;> decide

private abbrev encEvalFrame : EvalFrame ↪ List Bool := encFinEnum EvalFrame

private theorem length_encEvalFrame_le (f : EvalFrame) : (encEvalFrame f).length ≤ 2 := by
  have h := length_encFinEnum_lt f
  have : Nat.card EvalFrame = 3 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard]
    rfl
  change (encFinEnum EvalFrame f).length ≤ 2
  omega

/-- Private wire-and-frame step argument `(wire, frame)` for `wireStep`. -/
private structure WireStepArg where
  /-- Current wire index (binary-encoded). -/
  wire : ℕ
  /-- Direction frame to follow downward. -/
  frame : EvalFrame

/-- Private right-nested encoding of `WireStepArg` (`wire` binary, `frame`), bit-for-bit identical
to `encProd encNat encEvalFrame`. -/
private enc_structure encWireStepArg : WireStepArg logspace where
  wire : encNat,
  frame : encEvalFrame

/-- One downward step along a frame from wire `w`: inputs stay fixed, and gate wires advance to
argument `0` (for `.left`) or argument `1` (for `.rightWithFalse` / `.rightWithTrue`). -/
private def wireStep (p : WireStepArg × EvalInput) : ℕ :=
  if p.1.wire < p.2.circ.1 then p.1.wire
  else
    match p.2.circ.2.code.1[p.1.wire - p.2.circ.1]? with
    | none => 0
    | some g => g.2.getD (match p.1.frame with | .left => 0 | _ => 1) 0

private theorem wireStep_lt (w : ℕ) (f : EvalFrame) (a : EvalInput)
    (hw : w < a.circ.1 + a.circ.2.size) : wireStep (⟨w, f⟩, a) < a.circ.1 + a.circ.2.size := by
  unfold wireStep
  dsimp only
  split_ifs with hlt
  · exact hw
  · cases hget : a.circ.2.code.1[w - a.circ.1]? with
    | none => exact Nat.zero_lt_of_lt hw
    | some g =>
      dsimp only
      rw [List.getD_eq_getElem?_getD]
      cases harg : g.2[match f with | .left => 0 | _ => 1]? with
      | none => exact Nat.zero_lt_of_lt hw
      | some v =>
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (by
          simpa [Circuit.code, Program.code_eq_ofFn_lines] using List.mem_of_getElem? hget)
        obtain ⟨arg, harg'⟩ := List.mem_ofFn.mp (List.mem_of_getElem? harg)
        exact harg' ▸ Wire.toNat_lt _

private theorem wireStep_inSpace :
    ComputableInSpaceWithOutput wireStep (encProd encWireStepArg encEvalInput) encNat
      fun p => (encWireStepArg p.1).length + Nat.log2 (encEvalInput p.2).length := by
  let B : WireStepArg × EvalInput → ℕ :=
    fun p => (encWireStepArg p.1).length + Nat.log2 (encEvalInput p.2).length
  have : ComputableInSpaceWithOutput (fun p : WireStepArg × EvalInput => p.1)
      (encProd encWireStepArg encEvalInput) encWireStepArg B := budget_registers (.refl _)
  have := inputCount_inSpace_ctx encWireStepArg
  have : ComputableInSpaceWithOutput
      (fun p : WireStepArg × EvalInput => p.2.circ.2.code.1[p.1.wire - p.2.circ.1]?)
      (encProd encWireStepArg encEvalInput) (encSilentOption encGate) B :=
    bindWith_context (encR := encWireStepArg) (encA := encEvalInput) (by space) readGate_inSpace
  refine (by space : ComputableInSpaceWithOutput (fun p : WireStepArg × EvalInput =>
      if p.1.wire < p.2.circ.1 then p.1.wire
      else if (p.2.circ.2.code.1[p.1.wire - p.2.circ.1]?).isSome then
        ((p.2.circ.2.code.1[p.1.wire - p.2.circ.1]?).getD (.const false, [])).2.getD
          (match p.1.frame with | .left => 0 | _ => 1) 0
      else 0) (encProd encWireStepArg encEvalInput) encNat B).of_enc_eq fun p => congrArg encNat (by
    by_cases hlt : p.1.wire < p.2.circ.1
    · simp [wireStep, hlt]
    · cases h : p.2.circ.2.code.1[p.1.wire - p.2.circ.1]? <;> simp [wireStep, hlt, h])

/-- Walk down from the circuit's output wire along `path` (stored innermost-frame-first, so we walk
`path.reverse`). -/
private def walkPath (p : List EvalFrame × EvalInput) : ℕ :=
  p.1.reverse.foldl (fun w f => wireStep (⟨w, f⟩, p.2)) (p.2.circ.2.outputs 0).toNat

/-- Private loop state `(frames, wire)` for top-down path recomputation `walkStep`. -/
private structure WalkState where
  /-- Remaining path frames to descend (outermost first). -/
  frames : List EvalFrame
  /-- Current wire index (binary-encoded). -/
  wire : ℕ

/-- Private right-nested encoding of `WalkState` (`frames`, `wire` binary), bit-for-bit identical
to `encProd (encList encEvalFrame) encNat`. -/
private enc_structure encWalkState : WalkState logspace where
  frames : (encList encEvalFrame),
  wire : encNat

private def walkStep (q : WalkState × (List EvalFrame × EvalInput)) : Option WalkState :=
  match q.1.frames with
  | [] => none
  | f :: rest => some ⟨rest, wireStep (⟨q.1.wire, f⟩, q.2.2)⟩

private theorem walkStep_inSpace :
    ComputableInSpaceWithOutput walkStep
      (encProd encWalkState (encProd (encList encEvalFrame) encEvalInput))
      (encSilentOption encWalkState)
      fun q => (encWalkState q.1).length +
        Nat.log2 (encProd (encList encEvalFrame) encEvalInput q.2).length := by
  let encCtx := encProd (encList encEvalFrame) encEvalInput
  let B : WalkState × (List EvalFrame × EvalInput) → ℕ :=
    fun q => (encWalkState q.1).length + Nat.log2 (encCtx q.2).length
  have : ComputableInSpaceWithOutput (fun q : WalkState × (List EvalFrame × EvalInput) => q.1)
      (encProd encWalkState encCtx) encWalkState B := budget_registers (.refl _)
  have : ComputableInSpaceWithOutput
      (fun q : WalkState × (List EvalFrame × EvalInput) =>
        wireStep (⟨q.1.wire, q.1.frames.headD EvalFrame.left⟩, q.2.2))
      (encProd encWalkState encCtx) encNat B :=
    bindWith_context_proj (encR := encWalkState) (encA := encCtx) (encA₀ := encEvalInput)
      (ComputableInLogSpace.snd (encList encEvalFrame) encEvalInput)
      (fun _ => by simp [encCtx]) (by space) wireStep_inSpace
  refine (by space : ComputableInSpaceWithOutput
      (fun q : WalkState × (List EvalFrame × EvalInput) =>
        if q.1.frames.isEmpty then none
        else some ⟨q.1.frames.tail, wireStep (⟨q.1.wire, q.1.frames.headD EvalFrame.left⟩, q.2.2)⟩)
      (encProd encWalkState encCtx) (encSilentOption encWalkState) B).of_enc_eq fun q => by
    unfold walkStep
    cases q.1.frames <;> rfl

private theorem walkPath_inSpace :
    ComputableInSpaceWithOutput walkPath (encProd (encList encEvalFrame) encEvalInput) encNat
      fun p => (encList encEvalFrame p.1).length + Nat.log2 (encEvalInput p.2).length := by
  let Inv (p : List EvalFrame × EvalInput) (m : ℕ) (r : WalkState) : Prop :=
    m = r.frames.length ∧
      (encList encEvalFrame r.frames).length ≤ (encList encEvalFrame p.1).length ∧
      r.wire < p.2.circ.1 + p.2.circ.2.size ∧
      r.frames.foldl (fun w f => wireStep (⟨w, f⟩, p.2)) r.wire = walkPath p
  have hloop := loopWith_of_invariant (encA := encProd (encList encEvalFrame) encEvalInput)
    (encR := encWalkState) (f := fun p : List EvalFrame × EvalInput => ⟨[], walkPath p⟩)
    (B := fun p => 10 * ((encList encEvalFrame p.1).length +
      Nat.log2 (encEvalInput p.2).length + 1))
    Inv
    (by
      have := budget_registers (encR := encList encEvalFrame) (encA := encEvalInput) (.refl _)
      have := budget_ofInput (encR := encList encEvalFrame) outWire_inSpace (.refl _)
        (.of_le fun _ => Nat.le_add_left _ _)
      have := listReverse encEvalFrame
      space : ComputableInSpaceWithOutput
        (fun p : List EvalFrame × EvalInput =>
          (⟨p.1.reverse, (p.2.circ.2.outputs 0).toNat⟩ : WalkState))
        (encProd (encList encEvalFrame) encEvalInput) encWalkState
        fun p => (encList encEvalFrame p.1).length + Nat.log2 (encEvalInput p.2).length)
    walkStep_inSpace
    (fun p => ⟨p.1.reverse.length, rfl, by rw [length_encList_reverse], Wire.toNat_lt _, rfl⟩)
    (fun p _ r _ ⟨hm, hlen_r, hr_lt, hfold⟩ hstep_eq => by
      rcases r with ⟨_ | ⟨f, rest⟩, w⟩
      · simp [walkStep] at hstep_eq
      · simp only [walkStep, Option.some.injEq] at hstep_eq
        subst hstep_eq
        refine ⟨rest.length, by simp [hm], rfl, ?_, wireStep_lt w f p.2 hr_lt, by simpa using hfold⟩
        enc_len [encList_cons] at hlen_r ⊢)
    (fun p _ r ⟨_, _, _, hfold⟩ hnone => by
      rcases r with ⟨_ | _, w⟩
      · exact congrArg (WalkState.mk []) hfold
      · simp [walkStep] at hnone)
    (fun p _ r ⟨_, hlen_r, hr_lt, _⟩ => by
      have hw_len := length_encNat_wire_le p.2 hr_lt
      have hlog_ctx := log2_length_encProd_le (encList encEvalFrame) encEvalInput p
      enc_len [encWalkState_apply, encWalkStateFields] at hlog_ctx ⊢)
  exact (budget_comp_linear
    (by space : ComputableInSpaceWithOutput WalkState.wire encWalkState encNat
      fun st => (encWalkState st).length) hloop).weaken
    ⟨25, fun p => by
      have := log2_length_encProd_le (encList encEvalFrame) encEvalInput p
      dsimp only
      omega⟩

/-! ### Borodin's depth-space DFS evaluator -/

private structure EvalState where
  path : List EvalFrame
  ret : Option Bool
  done : Bool

private enc_structure encEvalState : EvalState logspace where
  path : (encList encEvalFrame),
  ret : (encSilentOption encBool),
  done : encBool

private def combineParent (op : Op) (f : EvalFrame) (b : Bool)
    (rest : List EvalFrame) : EvalState :=
  match op with
  | .not => ⟨rest, some (!b), false⟩
  | .and =>
    match f with
    | .left => ⟨(if b then .rightWithTrue else .rightWithFalse) :: rest, none, false⟩
    | .rightWithFalse => ⟨rest, some false, false⟩
    | .rightWithTrue => ⟨rest, some b, false⟩
  | .or =>
    match f with
    | .left => ⟨(if b then .rightWithTrue else .rightWithFalse) :: rest, none, false⟩
    | .rightWithFalse => ⟨rest, some b, false⟩
    | .rightWithTrue => ⟨rest, some true, false⟩
  | _ => ⟨[], some false, true⟩

private def evalStepDesc (q : EvalState × EvalInput) : EvalState :=
  let st := q.1
  let a := q.2
  let w := walkPath (st.path, a)
  if w < a.circ.1 then ⟨st.path, some (a.bits.getD w false), false⟩
  else
    match a.circ.2.code.1[w - a.circ.1]? with
    | none => ⟨[], some false, true⟩
    | some g =>
      match g.1 with
      | .const b => ⟨st.path, some b, false⟩
      | _ => ⟨.left :: st.path, none, false⟩

private def evalStepRet (q : EvalState × EvalInput) : EvalState :=
  let st := q.1
  let a := q.2
  let b := st.ret.getD false
  match st.path with
  | [] => ⟨[], some b, true⟩
  | f :: rest =>
    let pw := walkPath (rest, a)
    match a.circ.2.code.1[pw - a.circ.1]? with
    | none => ⟨[], some false, true⟩
    | some g => combineParent g.1 f b rest

private def evalStep (q : EvalState × EvalInput) : Option EvalState :=
  if q.1.done then none
  else if q.1.ret.isSome then some (evalStepRet q)
  else some (evalStepDesc q)

private abbrev evalStepBudget (q : EvalState × EvalInput) : ℕ :=
  (encEvalState q.1).length + Nat.log2 (encEvalInput q.2).length

private theorem evalStep_readGate_inSpace {p : EvalState × EvalInput → List EvalFrame}
    (hp : ComputableInSpaceWithOutput p (encProd encEvalState encEvalInput) (encList encEvalFrame)
      evalStepBudget) :
    ComputableInSpaceWithOutput (fun q => q.2.circ.2.code.1[walkPath (p q, q.2) - q.2.circ.1]?)
      (encProd encEvalState encEvalInput) (encOption encGate) evalStepBudget := by
  have := inputCount_inSpace_ctx encEvalState
  have := bindWith_context (encR := encEvalState) (encA := encEvalInput) hp walkPath_inSpace
  exact bindWith_context (encR := encEvalState) (encA := encEvalInput)
    (by space : ComputableInSpaceWithOutput (fun q => walkPath (p q, q.2) - q.2.circ.1)
      (encProd encEvalState encEvalInput) encNat evalStepBudget) readGate_inSpace

private theorem evalStepDesc_inSpace :
    ComputableInSpaceWithOutput evalStepDesc (encProd encEvalState encEvalInput) encEvalState
      evalStepBudget := by
  have : ComputableInSpaceWithOutput (fun q : EvalState × EvalInput => q.1)
      (encProd encEvalState encEvalInput) encEvalState evalStepBudget := budget_registers (.refl _)
  have := inputCount_inSpace_ctx encEvalState
  have hpath : ComputableInSpaceWithOutput (fun q : EvalState × EvalInput => q.1.path)
      (encProd encEvalState encEvalInput) (encList encEvalFrame) evalStepBudget := by space
  have hw := bindWith_context (encR := encEvalState) (encA := encEvalInput) hpath walkPath_inSpace
  have := bindWith_context (encR := encEvalState) (encA := encEvalInput) hw readInputBit_inSpace
  have := evalStep_readGate_inSpace hpath
  refine (by space : ComputableInSpaceWithOutput (fun q : EvalState × EvalInput =>
      let w := walkPath (q.1.path, q.2)
      let g := q.2.circ.2.code.1[w - q.2.circ.1]?
      if w < q.2.circ.1 then ⟨q.1.path, some (q.2.bits.getD w false), false⟩
      else if g.isSome then
        let op := (g.getD (.const false, [])).1
        if match op with | .const _ => true | _ => false then
          ⟨q.1.path, some (match op with | .const b => b | _ => false), false⟩
        else ⟨.left :: q.1.path, none, false⟩
      else ⟨[], some false, true⟩)
    (encProd encEvalState encEvalInput) encEvalState evalStepBudget).of_enc_eq
      fun ⟨⟨path, _, _⟩, xs, n, c⟩ => congrArg encEvalState (by
    by_cases hlt : walkPath (path, ⟨xs, ⟨n, c⟩⟩) < n
    · simp [evalStepDesc, hlt]
    · cases h : c.code.1[walkPath (path, ⟨xs, ⟨n, c⟩⟩) - n]? with
      | none => simp [evalStepDesc, hlt, h]
      | some g => cases hop : g.1 <;> simp [evalStepDesc, hlt, h, hop])

private theorem evalStepRet_inSpace :
    ComputableInSpaceWithOutput evalStepRet (encProd encEvalState encEvalInput) encEvalState
      evalStepBudget := by
  have : ComputableInSpaceWithOutput (fun q : EvalState × EvalInput => q.1)
      (encProd encEvalState encEvalInput) encEvalState evalStepBudget := budget_registers (.refl _)
  have := evalStep_readGate_inSpace
    (by space : ComputableInSpaceWithOutput (fun q : EvalState × EvalInput => q.1.path.tail) _ _
      evalStepBudget)
  refine (by space : ComputableInSpaceWithOutput (fun q : EvalState × EvalInput =>
      let b := q.1.ret.getD false
      let rest := q.1.path.tail
      let g := q.2.circ.2.code.1[walkPath (rest, q.2) - q.2.circ.1]?
      if q.1.path.isEmpty then ⟨[], some b, true⟩
      else if g.isSome then
        let t : Op × EvalFrame × Bool :=
          ((g.getD (.const false, [])).1, q.1.path.headD .left, b)
        if match t with | (.const _, _, _) => true | _ => false then ⟨[], some false, true⟩
        else if match t with | (.and, .left, _) | (.or, .left, _) => true | _ => false then
          ⟨(if b then EvalFrame.rightWithTrue else .rightWithFalse) :: rest, none, false⟩
        else ⟨rest, some (match t with
          | (.not, _, b) => !b | (.and, .rightWithFalse, _) => false
          | (.and, .rightWithTrue, b) => b | (.or, .rightWithFalse, b) => b
          | (.or, .rightWithTrue, _) => true | _ => false), false⟩
      else ⟨[], some false, true⟩)
    (encProd encEvalState encEvalInput) encEvalState evalStepBudget).of_enc_eq
      fun ⟨⟨path, _, _⟩, xs, n, c⟩ => congrArg encEvalState (by
    cases path with
    | nil => simp [evalStepRet]
    | cons f rest =>
      cases h : c.code.1[walkPath (rest, ⟨xs, ⟨n, c⟩⟩) - n]? with
      | none => simp [evalStepRet, h]
      | some g => cases hop : g.1 <;> cases f <;> simp [evalStepRet, combineParent, h, hop])

private theorem evalStep_inSpace :
    ComputableInSpaceWithOutput evalStep (encProd encEvalState encEvalInput)
      (encSilentOption encEvalState)
      evalStepBudget := by
  have : ComputableInSpaceWithOutput (fun q : EvalState × EvalInput => q.1)
      (encProd encEvalState encEvalInput) encEvalState evalStepBudget := budget_registers (.refl _)
  have := evalStepRet_inSpace
  have := evalStepDesc_inSpace
  space [evalStep]

/-! ### Correctness and depth bound of Borodin's DFS -/

private theorem getElem?_circuit_code_fst {n : ℕ} (c : Circuit signature n 1) (k : Fin c.size) :
    c.code.1[k.val]? = some (c.program.lines k).code := by
  rw [Circuit.code, Program.code_eq_ofFn_lines, List.getElem?_ofFn]
  simp [k.isLt]

/-- Exact number of DFS loop iterations required to evaluate wire `w` of `c` (from `ret = none`
at `w` until returning `ret = some _` at `w`). -/
private def wireTreeSteps {n : ℕ} (c : Circuit signature n 1) (w : Wire n c.size) : ℕ :=
  match w with
  | .input _ => 1
  | .gate k =>
    match h : (c.program.lines k).op with
    | .const _ => 1
    | .not =>
      1 + wireTreeSteps c ((c.program.lines k).wires ⟨0, by simp [h]⟩) + 1
    | .and | .or =>
      1 + wireTreeSteps c ((c.program.lines k).wires ⟨0, by simp [h]⟩) + 1 +
        wireTreeSteps c ((c.program.lines k).wires ⟨1, by simp [h]⟩) + 1
termination_by c.program.wireDepths w
decreasing_by
  all_goals exact c.program.wireDepths_lines_lt k _

private theorem wireTreeSteps_gate {n : ℕ} (c : Circuit signature n 1) (k : Fin c.size) :
    wireTreeSteps c (.gate k) =
      match h : (c.program.lines k).op with
      | .const _ => 1
      | .not => 1 + wireTreeSteps c ((c.program.lines k).wires ⟨0, by simp [h]⟩) + 1
      | .and | .or => 1 + wireTreeSteps c ((c.program.lines k).wires ⟨0, by simp [h]⟩) + 1 +
          wireTreeSteps c ((c.program.lines k).wires ⟨1, by simp [h]⟩) + 1 := by
  rw [wireTreeSteps]

/-- Valid DFS path invariant: `path` descends from `c.outputs 0` to wire `w`, storing the exact
left-child value in every `.rightWithFalse` / `.rightWithTrue` frame, and tracking `anc` remaining
ancestor steps. -/
private inductive ValidPath {n : ℕ} (c : Circuit signature n 1) (x : Fin n → Bool) :
    List EvalFrame → Wire n c.size → ℕ → Prop where
  | nil : ValidPath c x [] (c.outputs 0) 1
  | left_not {rest : List EvalFrame} {k : Fin c.size} {anc : ℕ}
      (hrest : ValidPath c x rest (.gate k) anc)
      (hop : (c.program.lines k).op = .not) :
      ValidPath c x (.left :: rest) ((c.program.lines k).wires ⟨0, by simp [hop]⟩) (anc + 1)
  | left_bin {rest : List EvalFrame} {k : Fin c.size} {anc : ℕ}
      (hrest : ValidPath c x rest (.gate k) anc)
      (hop : (c.program.lines k).op = .and ∨ (c.program.lines k).op = .or) :
      ValidPath c x (.left :: rest)
        ((c.program.lines k).wires ⟨0, by rcases hop with h | h <;> simp [h]⟩)
        (anc + 1 + wireTreeSteps c
          ((c.program.lines k).wires ⟨1, by rcases hop with h | h <;> simp [h]⟩) + 1)
  | right_bin {rest : List EvalFrame} {k : Fin c.size} {anc : ℕ} {b : Bool}
      (hrest : ValidPath c x rest (.gate k) anc)
      (hop : (c.program.lines k).op = .and ∨ (c.program.lines k).op = .or)
      (hleft : c.program.trace interpretation x
        ((c.program.lines k).wires ⟨0, by rcases hop with h | h <;> simp [h]⟩) = b) :
      ValidPath c x ((if b then .rightWithTrue else .rightWithFalse) :: rest)
        ((c.program.lines k).wires ⟨1, by rcases hop with h | h <;> simp [h]⟩)
        (anc + 1)

private theorem wireStep_gate_eq {n : ℕ} {c : Circuit signature n 1} {xs : List Bool}
    (k : Fin c.size) (f : EvalFrame) (idx : ℕ)
    (hidx : (match f with | .left => 0 | _ => 1) = idx)
    (hlt : idx < signature.Arity (c.program.lines k).op) :
    wireStep (⟨(Wire.gate k : Wire n c.size).toNat, f⟩, ⟨xs, ⟨n, c⟩⟩) =
      ((c.program.lines k).wires ⟨idx, hlt⟩).toNat := by
  have hnot : ¬ (n + k.val < n) := by omega
  simp only [wireStep, Wire.toNat_gate, hnot, ↓reduceIte, Nat.add_sub_cancel_left,
    getElem?_circuit_code_fst c k, Line.code, hidx, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    hlt, ↓reduceDIte, Option.getD_some]

private theorem ValidPath.walkPath_eq {n : ℕ} {c : Circuit signature n 1} {x : Fin n → Bool}
    {xs : List Bool} {path : List EvalFrame} {w : Wire n c.size} {anc : ℕ}
    (h : ValidPath c x path w anc) :
    walkPath (path, ⟨xs, ⟨n, c⟩⟩) = w.toNat := by
  have hcons (f rest) : walkPath (f :: rest, ⟨xs, ⟨n, c⟩⟩) =
      wireStep (⟨walkPath (rest, ⟨xs, ⟨n, c⟩⟩), f⟩, ⟨xs, ⟨n, c⟩⟩) := by simp [walkPath]
  induction h with
  | nil => rfl
  | @left_not _ k _ _ hop ih =>
    exact (hcons _ _).trans (ih ▸ wireStep_gate_eq k .left 0 rfl (by simp [hop]))
  | @left_bin _ k _ _ hop ih =>
    exact (hcons _ _).trans (ih ▸ wireStep_gate_eq k .left 0 rfl
      (by rcases hop with h | h <;> simp [h]))
  | @right_bin _ k _ b _ hop _ ih =>
    exact (hcons _ _).trans (ih ▸ wireStep_gate_eq k _ 1 (by cases b <;> rfl)
      (by rcases hop with h | h <;> simp [h]))

private theorem ValidPath.length_add_depth_le {n : ℕ} {c : Circuit signature n 1} {x : Fin n → Bool}
    {path : List EvalFrame} {w : Wire n c.size} {anc : ℕ} (h : ValidPath c x path w anc) :
    path.length + c.program.wireDepths w ≤ c.depth := by
  induction h with
  | nil => simpa [Circuit.outputDepths] using c.depth_le_iff.mp le_rfl 0
  | @left_not rest k _ _ _ ih | @left_bin rest k _ _ _ ih | @right_bin rest k _ _ _ _ _ ih =>
    have hstep (idx) :
        rest.length + 1 + c.program.wireDepths ((c.program.lines k).wires idx) ≤ c.depth := by
      have hlt := c.program.wireDepths_lines_lt k idx
      rw [Program.wireDepths_gateWire] at ih
      omega
    exact hstep _

/-- Evaluate a single-output De Morgan circuit on a bit word; returns `false` if the word length
does not match the circuit's input count. -/
@[expose] def evalCircuitOnBits : List Bool × (Σ n, Circuit signature n 1) → Bool
  | (xs, ⟨n, c⟩) =>
    if h : xs.length = n then
      c.eval interpretation (fun i => xs[i.val]'(by omega)) 0
    else false

private def evalInputOf (a : EvalInput) : Fin a.circ.1 → Bool :=
  fun i => a.bits.getD i.val false

private def EvalInv (a : EvalInput) (m : ℕ) : EvalState → Prop
  | ⟨path, ret, true⟩ =>
    path = [] ∧ ret = some (a.circ.2.eval interpretation (evalInputOf a) 0) ∧ m = 0
  | ⟨path, ret, false⟩ =>
    ∃ (w : Wire a.circ.1 a.circ.2.size) (anc : ℕ),
      ValidPath a.circ.2 (evalInputOf a) path w anc ∧
      match ret with
      | none => m = wireTreeSteps a.circ.2 w + anc
      | some b => b = a.circ.2.program.trace interpretation (evalInputOf a) w ∧ m = anc

private theorem evalLoop_step_none (a : EvalInput) {m : ℕ} {st st' : EvalState}
    {w : Wire a.circ.1 a.circ.2.size} {anc : ℕ}
    (hdone : st.done = false) (hsr : st.ret = none)
    (hvp : ValidPath a.circ.2 (evalInputOf a) st.path w anc)
    (hm : m = wireTreeSteps a.circ.2 w + anc)
    (hstep : evalStep (st, a) = some st') :
    ∃ m' < m, EvalInv a m' st' := by
  simp only [evalStep, evalStepDesc, hdone, hsr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    hvp.walkPath_eq (xs := a.bits), Option.some.injEq] at hstep
  cases w with
  | input i =>
    simp only [Wire.toNat_input, i.isLt, ↓reduceIte] at hstep
    subst hstep
    have hwt : wireTreeSteps a.circ.2 (.input i) = 1 := by unfold wireTreeSteps; rfl
    exact ⟨anc, by omega, .input i, anc, hvp, by simp [evalInputOf], rfl⟩
  | gate k =>
    have hnot : ¬ (a.circ.1 + k.val < a.circ.1) := by omega
    simp only [Wire.toNat_gate, hnot, ↓reduceIte, Nat.add_sub_cancel_left,
      getElem?_circuit_code_fst a.circ.2 k, Line.code_fst] at hstep
    rw [wireTreeSteps_gate] at hm
    split at hm
    · rename_i b hop
      simp only [hop] at hstep
      subst hstep
      have htr : a.circ.2.program.trace interpretation (evalInputOf a) (.gate k) = b := by
        rw [Program.trace_gate]
        generalize a.circ.2.program.lines k = l at hop ⊢
        rcases l with ⟨op, _⟩
        dsimp only at hop
        subst hop
        rfl
      exact ⟨anc, by omega, .gate k, anc, hvp, htr.symm, rfl⟩
    · rename_i hop
      simp only [hop] at hstep
      subst hstep
      change m = 1 + wireTreeSteps a.circ.2 ((a.circ.2.program.lines k).wires ⟨0, by simp [hop]⟩) +
        1 + anc at hm
      exact ⟨wireTreeSteps a.circ.2 ((a.circ.2.program.lines k).wires ⟨0, by simp [hop]⟩) +
        (anc + 1), by omega, _, anc + 1, .left_not hvp hop, rfl⟩
    all_goals
      rename_i hop
      simp only [hop] at hstep
      subst hstep
      change m = 1 + wireTreeSteps a.circ.2 ((a.circ.2.program.lines k).wires ⟨0, by simp [hop]⟩) +
        1 + wireTreeSteps a.circ.2 ((a.circ.2.program.lines k).wires ⟨1, by simp [hop]⟩) +
        1 + anc at hm
      exact ⟨wireTreeSteps a.circ.2 ((a.circ.2.program.lines k).wires ⟨0, by simp [hop]⟩) +
        (anc + 1 + wireTreeSteps a.circ.2 ((a.circ.2.program.lines k).wires ⟨1, by simp [hop]⟩) +
          1), by omega, _, _, .left_bin hvp (by simp [hop]), rfl⟩

private theorem evalLoop_step_some (a : EvalInput) {m : ℕ} {st st' : EvalState}
    {w : Wire a.circ.1 a.circ.2.size} {anc : ℕ} {b : Bool}
    (hdone : st.done = false) (hsr : st.ret = some b)
    (hvp : ValidPath a.circ.2 (evalInputOf a) st.path w anc)
    (hb_eq : b = a.circ.2.program.trace interpretation (evalInputOf a) w) (hm : m = anc)
    (hstep : evalStep (st, a) = some st') :
    ∃ m' < m, EvalInv a m' st' := by
  rcases st with ⟨path, ret, done⟩
  dsimp only at hdone hsr hvp
  simp only [evalStep, evalStepRet, hdone, hsr, Option.isSome_some, Option.getD_some,
    Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
  cases hvp with
  | nil =>
    subst hstep
    exact ⟨0, by omega, rfl, by simp [hb_eq, Circuit.eval], rfl⟩
  | @left_not rest k anc' hrest hop =>
    simp only [hrest.walkPath_eq (xs := a.bits), Wire.toNat_gate, Nat.add_sub_cancel_left,
      getElem?_circuit_code_fst a.circ.2 k, Line.code_fst, combineParent, hop] at hstep
    subst hstep
    have htr : a.circ.2.program.trace interpretation (evalInputOf a) (.gate k) = !b := by
      rw [hb_eq, Program.trace_gate]
      generalize a.circ.2.program.lines k = l at hop ⊢
      rcases l with ⟨op, _⟩
      dsimp only at hop ⊢
      subst hop
      rfl
    exact ⟨anc', by omega, .gate k, anc', hrest, htr.symm, rfl⟩
  | @left_bin rest k anc' hrest hop =>
    simp only [hrest.walkPath_eq (xs := a.bits), Wire.toNat_gate, Nat.add_sub_cancel_left,
      getElem?_circuit_code_fst a.circ.2 k, Line.code_fst, combineParent] at hstep
    have hstep' : (⟨(if b then .rightWithTrue else .rightWithFalse) :: rest, none, false⟩ :
        EvalState) = st' := by rcases hop with h | h <;> simpa only [h] using hstep
    subst hstep'
    exact ⟨wireTreeSteps a.circ.2 ((a.circ.2.program.lines k).wires
      ⟨1, by rcases hop with h | h <;> simp [h]⟩) + (anc' + 1), by omega,
      _, anc' + 1, .right_bin hrest hop hb_eq.symm, rfl⟩
  | @right_bin rest k anc' b0 hrest hop hleft =>
    simp only [hrest.walkPath_eq (xs := a.bits), Wire.toNat_gate, Nat.add_sub_cancel_left,
      getElem?_circuit_code_fst a.circ.2 k, Line.code_fst, combineParent] at hstep
    have htr : a.circ.2.program.trace interpretation (evalInputOf a) (.gate k) =
        match (a.circ.2.program.lines k).op with
        | .and => b0 && b | .or => b0 || b | _ => false := by
      rw [← hleft, hb_eq, Program.trace_gate]
      generalize a.circ.2.program.lines k = l at hop ⊢
      rcases l with ⟨_, _⟩
      dsimp only at hop ⊢
      rcases hop with rfl | rfl <;> rfl
    rcases hop with hop | hop <;> cases b0 <;>
      simp only [hop, Bool.false_eq_true, ↓reduceIte] at hstep htr ⊢ <;>
      · subst hstep
        exact ⟨anc', by omega, .gate k, anc', hrest, by simp [htr], rfl⟩

/-- The DFS loop evaluates `c` on `x` (when `x.length = c.1`, using `x.getD i false` for inputs). -/
private theorem evalCircuitLoop_inSpace :
    ComputableInSpaceWithOutput
      (fun a : EvalInput => a.circ.2.eval interpretation (evalInputOf a) 0)
      encEvalInput encBool
      fun a => a.circ.2.depth + Nat.log2 (encEvalInput a).length := by
  have hloop := loopWith_of_invariant (encA := encEvalInput) (encR := encEvalState)
    (S := fun _ => 0)
    (f := fun a => ⟨[], some (a.circ.2.eval interpretation (evalInputOf a) 0), true⟩)
    (B := fun a => 12 * (a.circ.2.depth + Nat.log2 (encEvalInput a).length + 1))
    EvalInv (budget_const (Bs := fun _ => 0) (⟨[], none, false⟩ : EvalState)) evalStep_inSpace
    (fun a => ⟨wireTreeSteps a.circ.2 (a.circ.2.outputs 0) + 1, a.circ.2.outputs 0, 1, .nil, rfl⟩)
    (fun a _ st _ hinv hstep_eq => by
      rcases st with ⟨path, ret, _ | _⟩
      · obtain ⟨_, _, hvp, hret⟩ := hinv
        cases ret with
        | none => exact evalLoop_step_none a rfl rfl hvp hret hstep_eq
        | some _ => exact evalLoop_step_some a rfl rfl hvp hret.1 hret.2 hstep_eq
      · simp [evalStep] at hstep_eq)
    (fun _ _ st hinv hnone => by
      rcases st with ⟨path, ret, _ | _⟩
      · simp only [evalStep, Bool.false_eq_true, ↓reduceIte] at hnone
        split_ifs at hnone
      · obtain ⟨rfl, rfl, _⟩ := hinv
        rfl)
    (fun a _ st hinv => by
      have hpath_le : st.path.length ≤ a.circ.2.depth := by
        rcases st with ⟨path, ret, _ | _⟩
        · obtain ⟨_, _, hvp, -⟩ := hinv
          exact (Nat.le_add_right _ _).trans hvp.length_add_depth_le
        · simp [hinv.1]
      have hlen_path := (length_encList_le encEvalFrame st.path (b := 2)
        fun f _ => length_encEvalFrame_le f).trans (Nat.mul_le_mul_right _ hpath_le)
      have hlen_ret : (encSilentOption encBool st.ret).length ≤ 2 := by
        cases st.ret <;> simp [encSilentOption]
      dsimp only [evalStepBudget]
      enc_len [encEvalState_apply, encEvalStateFields])
  exact (budget_comp_linear
    (by space : ComputableInSpaceWithOutput (fun st : EvalState => st.ret.getD false)
      encEvalState encBool fun st => (encEvalState st).length) hloop).weaken
    ⟨20, fun _ => by dsimp only; omega⟩

/-- **Borodin's depth-space circuit evaluation bound** [Borodin1977]: evaluating a single-output
De Morgan circuit `c` on a bit word `x` is computable on a deterministic multi-tape Turing machine
in workspace `O(c.depth + log₂ |enc(x, c)|)`. -/
theorem computableInSpace_evalCircuit_depth :
    ComputableInSpaceWithOutput evalCircuitOnBits
      (encProd encBits (encCircuit 1)) encBool
      fun ⟨x, ⟨n, c⟩⟩ =>
        c.depth + Nat.log2 (encProd encBits (encCircuit 1) (x, ⟨n, c⟩)).length := by
  let B : EvalInput → ℕ := fun p => p.circ.2.depth + Nat.log2 (encEvalInput p).length
  have : ComputableInSpaceWithOutput (fun p : EvalInput => p.bits.length) encEvalInput encNat B :=
    ((computableInLogSpace_bitsLength.comp
      (by logspace : ComputableInLogSpace EvalInput.bits encEvalInput encBits))
      |>.inSpace_of_length_log
      ⟨1, fun p => by
        simpa using length_encNat_le_log2
          (show p.bits.length ≤ (encEvalInput p).length by
            enc_len [encEvalInput_apply, encEvalInputFields])⟩).mono_le fun _ => Nat.le_add_left _ _
  have := inputCount_inSpace.mono_le (S₁ := B) fun _ => Nat.le_add_left _ _
  have := evalCircuitLoop_inSpace
  refine (((by space : ComputableInSpaceWithOutput (fun p : EvalInput =>
      if p.bits.length = p.circ.1 then p.circ.2.eval interpretation (evalInputOf p) 0 else false)
      encEvalInput encBool B).of_encIn_eq (encIn' := encProd encBits (encCircuit 1))
    (fun p : List Bool × (Σ n, Circuit signature n 1) => EvalInput.mk p.1 p.2)
    fun _ => rfl).of_enc_eq fun ⟨xs, ⟨n, c⟩⟩ => ?_).mono_le fun _ => le_rfl
  dsimp only [evalCircuitOnBits]
  split_ifs with h
  · refine congrArg (fun f => encBool (c.eval interpretation f 0)) (funext fun i => ?_)
    simp [evalInputOf, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i.val < xs.length)]
  · rfl

end Cslib.Circuits.Boolean
