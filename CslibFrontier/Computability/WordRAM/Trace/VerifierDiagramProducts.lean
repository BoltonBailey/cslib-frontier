/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedGraphContraction
public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramRows
import Mathlib.Tactic.FinCases

/-!
# Row products of the verifier diagram

Fix the exterior bits `τ` and the link bits `β` of the verifier diagram. Every packed incidence
slot of the checker rows then carries one bit, and these bits form a port labelling `ℓ` of the
canonical circuit graph (`verifierPorts`). Its type is the type of the summation variable of
`packedGraphContraction`. The rows of the diagram factor as follows.

* A checker row is its packed checker template evaluated at `ℓ`. The template's literal cells
  are never linked, assigned or pinned: links, exterior sites and pins all sit on incidence
  slots or on the private ends of stream links.
* A private row is the processor word of its chunk. Each chunk bit is linked to the copy port
  of a stream output, so it reads that port's bit under `ℓ`.
* A blank row is the processor word of an all-false chunk.

## Main definitions

* `Cslib.WordRAM.Probe.NativeTraceCheck.verifierPorts`: the port labelling read off the verifier
  diagram.

## Main results

* `Cslib.WordRAM.Probe.NativeTraceCheck.prod_verifierDiagram_rows`: the product of the signed row
  counts of the verifier diagram, for any spec.
-/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Jobs RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}
  (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
  (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
  (hp : 16 * (eDesc processor).length + 64 ≤ n)
  (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
  (hcap : checkerWordCount C n + count ≤ R)
  (τ : BitString (Fintype.card (spec.Site (a + C.size))))
  (β : BitString (2 * (consumerLayout C (nativeLayout C
    (checkerCircuitBase checker processor src n)).consumers).count + count * (n / 8)))

/-- The port labelling read off the verifier diagram: each raw port of the canonical graph
reads the word bit at its packed incidence slot. Its type `PortAssignment C` is the type of the
summation variable of `packedGraphContraction`. -/
@[expose] noncomputable def verifierPorts : PortAssignment C := fun v k =>
  let s := liftSlots ((Nat.le_add_right ..).trans hcap)
    (packedIncidenceSlot checker n _ (by omega) hh (v, k))
  LinkerWords.word (verifierDiagram spec hn hh hp pins hpin hcap τ) β s.1 s.2

/-! ### Links of the rectangle diagram -/

/-- Every linked cell of the rectangle diagram is a packed incidence slot or the private end
of a stream link. -/
private theorem rectangleDiagram_endpoint_cases
    (u : Fin (2 * (consumerLayout C (nativeLayout C
      (checkerCircuitBase checker processor src n)).consumers).count + count * (n / 8)))
    (j : Fin 2) :
    let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap
    (∃ q, D.endpoint (u, j) = liftSlots ((Nat.le_add_right ..).trans hcap)
      (packedIncidenceSlot checker n (checkerVertexCount C) (by omega) hh q)) ∨
      ∃ i, D.endpoint (u, j) = D.endpoint (Fin.natAdd _ i, 1) := by
  intro D
  induction u using Fin.addCases with
  | left u =>
    left
    dsimp only [D, rectangleDiagram]
    rw [appendEndpoints_left]
    exact ⟨_, rfl⟩
  | right i =>
    fin_cases j
    · exact .inl ⟨_, rectangleDiagram_endpoint_natAdd_zero hn hh hp pins hpin hcap i⟩
    · exact .inr ⟨i, rfl⟩

/-! ### Cell values -/

/-- A cell that is neither a packed incidence slot nor the private end of a stream link
reads the rectangle's literal template. -/
private theorem verifierDiagram_word_plain
    (s : LinkerWords.Slot R n)
    (hs1 : ∀ q, s ≠ liftSlots ((Nat.le_add_right ..).trans hcap)
      (packedIncidenceSlot checker n (checkerVertexCount C) (by omega) hh q))
    (hs2 : ∀ i, s ≠ (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
      hcap).endpoint (Fin.natAdd _ i, 1)) :
    LinkerWords.word (verifierDiagram spec hn hh hp pins hpin hcap τ) β s.1 s.2 =
      rectangleLiteral C checker processor (checkerWordCount C n) s := by
  let hR : checkerWordCount C n ≤ R := (Nat.le_add_right ..).trans hcap
  let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap
  have hlink : s ∉ Set.range D.endpoint := by
    rintro ⟨⟨u, j⟩, hu⟩
    rcases rectangleDiagram_endpoint_cases hn hh hp pins hpin hcap u j with ⟨q, hq⟩ | ⟨i, hi⟩
    · exact hs1 q (hu.symm.trans hq)
    · exact hs2 i (hu.symm.trans hi)
  have hsite : s ∉ Set.range ((Fintype.equivFin _).symm.toEmbedding.trans
      (rectangleExteriorSites (processor := processor) (src := src) spec (by omega) hh hR)) := by
    rintro ⟨x, hx⟩
    obtain ⟨q, hq⟩ := rectangleExteriorSites_incidence spec (by omega) hh hR _
    exact hs1 q (hx.symm.trans hq)
  have hnone : rectanglePin spec (by omega) hh hR s = none := by
    apply ExteriorSpec.pin_of_not_mem <;> exact fun ⟨_, h⟩ => hs1 _ h.symm
  unfold verifierDiagram
  dsimp only
  rw [word_assigned_pinnedDiagram _ _ _ _ _ s hlink, Function.extend_apply' _ _ _ hsite, hnone]
  rfl

/-- The private end of a stream link reads the copy port of its output vertex. -/
private theorem verifierDiagram_word_target (i : Fin (count * (n / 8))) :
    let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap
    LinkerWords.word (verifierDiagram spec hn hh hp pins hpin hcap τ) β
        (D.endpoint (Fin.natAdd _ i, 1)).1 (D.endpoint (Fin.natAdd _ i, 1)).2 =
      verifierPorts spec hn hh hp pins hpin hcap τ β (outputVertex C (pins i)) 1 := by
  intro D
  let D' := verifierDiagram (src := src) spec hn hh hp pins hpin hcap τ
  have hE : D'.endpoint = D.endpoint :=
    (assignedDiagram_endpoint ..).trans (pinnedDiagram_endpoint ..)
  have h1 := LinkerWords.word_endpoint D' β (Fin.natAdd _ i, 1)
  have h0 := LinkerWords.word_endpoint D' β (Fin.natAdd _ i, 0)
  rw [hE] at h1 h0
  rw [rectangleDiagram_endpoint_natAdd_zero hn hh hp pins hpin hcap i] at h0
  exact h1.trans h0.symm

/-! ### Row words -/

/-- The packed checker words of `C` fill the first `checkerWordCount C n` rows. -/
private theorem checkerWords_checkerRecords_length :
    (checkerWords checker n (checkerRecords C)).length = checkerWordCount C n := by
  simp only [checkerWords_length, checkerRecords_length]
  rfl

/-- The `x`-th checker row of the verifier diagram is the `x`-th packed checker template,
evaluated at the port labelling `verifierPorts`. -/
private theorem verifierDiagram_checkerRow :
    let words := checkerWords checker n (checkerRecords C)
    ∀ (x : ℕ) (hx : x < words.length) (hxR : x < R),
      List.ofFn (LinkerWords.word (verifierDiagram spec hn hh hp pins hpin hcap τ) β
          ⟨x, hxR⟩) =
        words[x].map
          (Sum.elim id ((verifierPorts spec hn hh hp pins hpin hcap τ β).raw C)) := by
  intro words x hx hxR
  let hR : checkerWordCount C n ≤ R := (Nat.le_add_right ..).trans hcap
  let place := packedIncidenceSlot checker n (checkerVertexCount C) (by omega) hh
  have hK : words.length = checkerWordCount C n := checkerWords_checkerRecords_length
  have hwx : words[x].length = n := by
    obtain ⟨batch, hb, hw⟩ := List.mem_map.mp (List.getElem_mem hx)
    have := vertexBatches_size n _ hb
    rw [← hw]
    exact checkerSlots_length checker n batch (by omega)
  apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, hwx])
  intro j hj _
  rw [List.length_ofFn] at hj
  have hj' : j < words[x].length := hwx ▸ hj
  rw [List.getElem_ofFn, List.getElem_map]
  have hentry : (words[x]?).bind (fun word => word[j]?) = some words[x][j] := by
    rw [List.getElem?_eq_getElem hx, Option.bind_some, List.getElem?_eq_getElem hj']
  by_cases hinc : ∃ q, (place q).1.val = x ∧ (place q).2.val = j
  · obtain ⟨⟨v, k⟩, h1, h2⟩ := hinc
    have hw : words[x][j] = .inr (3 * v.val + k.val) :=
      Option.some.inj (hentry.symm.trans (h1 ▸ h2 ▸ checkerWords_incidence ..))
    rw [hw, Sum.elim_inr, PortAssignment.raw_port]
    exact congrArg₂ _ (Fin.ext h1.symm) (Fin.ext h2.symm)
  · have hs1 q (hq : ((⟨x, hxR⟩ : Fin R), (⟨j, hj⟩ : Fin n)) = liftSlots hR (place q)) : False :=
      hinc ⟨q, (congrArg (·.1.val) hq).symm, (congrArg (·.2.val) hq).symm⟩
    have hs2 i (hi : ((⟨x, hxR⟩ : Fin R), (⟨j, hj⟩ : Fin n)) =
        (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
          hcap).endpoint (Fin.natAdd _ i, 1)) : False := by
      have : x = checkerWordCount C n + (finProdFinEquiv.symm i).1.val :=
        (congrArg (·.1.val) hi).trans
          (rectangleDiagram_endpoint_natAdd_one_fst_val hn hh hp pins hpin hcap i)
      omega
    rw [verifierDiagram_word_plain spec hn hh hp pins hpin hcap τ β _ hs1 hs2]
    unfold rectangleLiteral checkerLiteral
    dsimp only
    rw [ite_eq_left (show x < checkerWordCount C n by omega), List.getElem?_map,
      List.getElem?_eq_getElem hx, Option.map_some, Option.bind_some, List.getElem?_map,
      List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
    cases he : words[x][j] with
    | inl b => rfl
    | inr raw =>
      rw [he] at hentry
      -- The arithmetic position agrees definitionally with `packedIncidenceSlot`.
      obtain ⟨v, hv, c, h1, h2⟩ := exists_incidence_of_checkerWords_eq_inr checker n _ hentry
      exact absurd ⟨(⟨v, by rwa [checkerRecords_length] at hv⟩, c), h1.symm, h2.symm⟩ hinc

/-- All rows after the checker use the same processor template. A data slot reads its
linked output while the chunk index is in range, and reads false on padding rows. -/
private theorem verifierDiagram_processorRow
    (x : ℕ) (hxR : checkerWordCount C n + x < R) :
    List.ofFn (LinkerWords.word (verifierDiagram spec hn hh hp pins hpin hcap τ) β
        ⟨_, hxR⟩) =
      processorWord processor n (List.ofFn fun b : Fin (n / 8) =>
        if h : x < count then
          exteriorValues C ((verifierPorts spec hn hh hp pins hpin hcap τ β).raw C)
            (pins (finProdFinEquiv (⟨x, h⟩, b)))
        else false) := by
  let K := checkerWordCount C n
  let hR : K ≤ R := (Nat.le_add_right ..).trans hcap
  rw [← processorSlots_eval]
  have hlen := processorSlots_length processor n hn hp
  apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, hlen])
  intro j hj _
  rw [List.length_ofFn] at hj
  have hj' : j < (processorSlots processor n).length := by rwa [hlen]
  rw [List.getElem_ofFn, List.getElem_map]
  have hentry : (processorSlots processor n)[j]? = some (processorSlots processor n)[j] :=
    List.getElem?_eq_getElem hj'
  by_cases linked : x < count ∧ ∃ b, (processorSlots processor n)[j]? = some (.inr b)
  · obtain ⟨hx, b, hb⟩ := linked
    have hjb := (processorSlots_getElem?_eq_inr_iff processor n j b).mp hb
    let i := finProdFinEquiv ((⟨x, hx⟩ : Fin count), b)
    have ht1 :=
      rectangleDiagram_endpoint_natAdd_one_fst_val (src := src) hn hh hp pins hpin hcap i
    have ht2 :=
      rectangleDiagram_endpoint_natAdd_one_snd_val (src := src) hn hh hp pins hpin hcap i
    simp only [i, Equiv.symm_apply_apply] at ht1 ht2
    rw [Option.some.inj (hentry.symm.trans hb), Sum.elim_inr, dite_eq_left hx]
    refine (congrArg₂ _ (Fin.ext ht1.symm) (Fin.ext (ht2.trans hjb.symm).symm)).trans ?_
    rw [verifierDiagram_word_target spec hn hh hp pins hpin hcap τ β i]
    exact (PortAssignment.raw_port ..).symm
  have hs1 q (hq : ((⟨_, hxR⟩ : Fin R), (⟨j, hj⟩ : Fin n)) = liftSlots hR
      (packedIncidenceSlot checker n (checkerVertexCount C) (by omega) hh q)) : False :=
    (Nat.not_lt_of_ge (Nat.le_add_right ..))
      ((congrArg (·.1.val) hq).trans_lt (packedIncidenceSlot checker n _ (by omega) hh q).1.isLt)
  have hs2 i (hi : ((⟨_, hxR⟩ : Fin R), (⟨j, hj⟩ : Fin n)) =
      (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        hcap).endpoint (Fin.natAdd _ i, 1)) : False := by
    have row :=
      rectangleDiagram_endpoint_natAdd_one_fst_val (src := src) hn hh hp pins hpin hcap i
    have col :=
      rectangleDiagram_endpoint_natAdd_one_snd_val (src := src) hn hh hp pins hpin hcap i
    have hx := Nat.add_left_cancel ((congrArg (·.1.val) hi).trans row)
    exact linked ⟨hx.trans_lt (finProdFinEquiv.symm i).1.isLt, _,
      ((congrArg (Fin.val ∘ Prod.snd) hi).trans col) ▸ processorSlotAddress_source ..⟩
  rw [verifierDiagram_word_plain spec hn hh hp pins hpin hcap τ β _ hs1 hs2]
  unfold rectangleLiteral
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right K x)), List.getElem?_map, hentry]
  cases he : (processorSlots processor n)[j] with
  | inl => rfl
  | inr b =>
    rw [Sum.elim_inr, dite_eq_right fun h => linked ⟨h, b, hentry.trans (congrArg some he)⟩]
    rfl

/-! ### Row products -/

/-- **Row products of the verifier diagram.** For fixed exterior bits `τ` and link bits `β`,
the signed product over all rows of the verifier diagram splits into three factors.

* The checker rows give the product of the packed checker templates, evaluated at the port
  labelling `ℓ = verifierPorts … τ β`. This is the checker-word product in the summand of
  `packedGraphContraction` at `ℓ`, without its guard and its `value` factor.
* The `c`-th private row is the processor word of chunk `c`. Its bits are the copy ports of the
  linked outputs under `ℓ`.
* Every remaining row is the processor word of an all-false chunk. -/
theorem prod_verifierDiagram_rows :
    let ℓ := verifierPorts spec hn hh hp pins hpin hcap τ β
    ∏ q : Fin R, Signed.universalCount (List.ofFn
        (LinkerWords.word (verifierDiagram spec hn hh hp pins hpin hcap τ) β q)) =
      ((checkerWords checker n (checkerRecords C)).map
          (fun word => Signed.universalCount (word.map (Sum.elim id (ℓ.raw C))))).prod *
        (∏ c : Fin count, Signed.universalCount (processorWord processor n
          (List.ofFn fun b : Fin (n / 8) =>
            exteriorValues C (ℓ.raw C) (pins (finProdFinEquiv (c, b)))))) *
        Signed.universalCount (processorWord processor n (List.replicate (n / 8) false)) ^
          (R - (checkerWordCount C n + count)) := by
  intro ℓ
  let K := checkerWordCount C n
  let words := checkerWords checker n (checkerRecords C)
  let D' := verifierDiagram (src := src) spec hn hh hp pins hpin hcap τ
  let F (x : ℕ) : ℤ :=
    if h : x < R then Signed.universalCount (List.ofFn (LinkerWords.word D' β ⟨x, h⟩)) else 1
  have hK : words.length = K := checkerWords_checkerRecords_length
  have hsplit := Finset.prod_range_add F (K + count) (R - (K + count))
  rw [Nat.add_sub_cancel' hcap, Finset.prod_range_add F K count] at hsplit
  have hrows : ∏ q : Fin R, Signed.universalCount (List.ofFn (LinkerWords.word D' β q)) =
      ∏ x ∈ Finset.range R, F x := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun q _ => by simp only [F, q.isLt, dite_true]
  change ∏ q : Fin R, Signed.universalCount (List.ofFn (LinkerWords.word D' β q)) = _
  rw [hrows, hsplit]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · rw [← hK, Finset.prod_range, ← List.ofFn_getElem_eq_map, List.prod_ofFn]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hxR : x.val < R := by omega
    simp only [F, hxR, dite_true]
    rw [verifierDiagram_checkerRow spec hn hh hp pins hpin hcap τ β x.val x.isLt hxR]
  · rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hxR : K + c.val < R := by omega
    simp only [F, hxR, dite_true]
    rw [verifierDiagram_processorRow spec hn hh hp pins hpin hcap τ β c.val hxR]
    simp only [c.isLt, dite_true, Fin.eta, ℓ]
  · rw [Finset.prod_congr rfl fun x hx => ?_, Finset.prod_const, Finset.card_range]
    rw [Finset.mem_range] at hx
    have hxR : K + (count + x) < R := by omega
    rw [Nat.add_assoc]
    simp only [F, hxR, dite_true]
    rw [verifierDiagram_processorRow spec hn hh hp pins hpin hcap τ β _ hxR]
    simp [Nat.not_lt_of_ge (Nat.le_add_right count x)]

end Cslib.WordRAM.Probe.NativeTraceCheck

end
