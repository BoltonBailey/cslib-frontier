/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridNetwork
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeMaps
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectorFieldLists
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshPortTemplate
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Selector maps of local recipes decode the actual selector maps

The list interpreter `SelectorMap.admit`/`SelectorMap.labels` mirrors the dependent decoders of
the shrinking grid maps (`ShrinkGrid.partyEntryLabels`, through `localEntry`) and of the refresh
port maps (`RefreshTable.portParameterLabelsAt`, through `readPortSelectors`). Both decoders read
`u` selectors from an anchor header, check that all incident headers agree, reject unused
selector codes, check the announced payload widths, and cut one base slice per copy and incident
field. The list interpreter does the same on physical words, with the base widths, the width
checks, the padded output chunks and the scalar numbers given as tables.

For the concrete serializers, a table key is one copy's base slices followed by its output chunk.
Its length is bounded by the base widths of the fixed table.

## Main results

* `Recipe.SelectorMap.encodes_partyEntryLabels` verifies the six-party grid map.
* `Recipe.SelectorMap.encodes_portParameterLabelsAt` and
  `Recipe.SelectorMap.encodes_portTemplateSelect` verify refresh port maps.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe.SelectorMap

open Cslib Circuits.Frontier.SixPartyLayout BitString

section Generic

variable {E : Type} {I : E → Prop} {N u s : ℕ}

variable [Fintype E] [Fintype (Subtype I)]

/-- Apply the label constructor to the common selector sequence and slices. -/
private def decodeFields (width : Fin N → E → ℕ) (payload : E → ℕ)
    (anchor : Subtype I) (x : (e : Subtype I) → SelectorField u s (payload e.val))
    {Out Par : Type} (output : Fin u → Out)
    (mk : (sel : Fin N) → ((e : Subtype I) → BitString (width sel e.val)) → Out → Par) :
    Option (Fin u → Par) :=
  (readSequence width payload anchor x).map fun seq i =>
    mk (seq.val i) (sequenceSlice width payload seq (fun e => (x e).bits) i) (output i)

private theorem encodes_decodeFields (d : SelectorMap) (env : Env) {m : ℕ}
    (inc : Fin m ≃ Subtype I) (anchor : Subtype I) (width : Fin N → E → ℕ) (payload : E → ℕ)
    (x : (e : Subtype I) → SelectorField u s (payload e.val)) {Out Par : Type}
    (outBits : Out → List Bool) (output : Fin u → Out)
    (mk : (sel : Fin N) → ((e : Subtype I) → BitString (width sel e.val)) → Out → Par)
    (number : Par → ℕ)
    (hcopies : d.copies = u) (hheader : d.headerBits = s) (hselectors : d.selectors = N)
    (hsupply : d.supplyBits env =
      List.ofFn fun k => List.ofFn (SelectorField.equivBits u s _ (x (inc k))))
    (hanchor : d.anchor = inc.symm anchor)
    (hwidths : ∀ (k : Fin m) (sel : Fin N), (d.widths.getD k []).getD sel 0 = width sel (inc k).val)
    (hchecks : ∀ c, c ∈ d.checks ↔ ∃ e, c = (List.ofFn fun sel => width sel e, payload e))
    (hdemand : ∀ i : Fin u, Src.readAll env (d.demand.getD i []) = outBits (output i))
    (htable : ∀ (sel : Fin N) src o, (d.table.getD sel []).getD (BitString.lsbValue
      ((List.ofFn fun k => List.ofFn (src (inc k))).flatten ++ outBits o)) 0 =
        number (mk sel src o)) :
    d.Encodes (decodeFields width payload anchor x output mk) number env := by
  have hhead (e : Subtype I) :
      (List.ofFn (SelectorField.equivBits u s _ (x e))).take d.headerLength =
        List.ofFn (blocksEquiv.symm (x e).header) := by
    rw [SelectorField.ofFn_equivBits]
    exact List.take_left' (by simp [headerLength, hcopies, hheader])
  have hanchorHeader : d.anchorHeader env = List.ofFn (blocksEquiv.symm (x anchor).header) := by
    rw [anchorHeader, hsupply, hanchor, List.getD_ofFn, Equiv.apply_symm_apply, hhead]
  have hnums : d.selectorNumbers env =
      List.ofFn fun i => (BitString.equivFin s ((x anchor).header i)).val := by
    rw [selectorNumbers, hanchorHeader, hcopies, hheader, List.map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    change lsbValue (listBlock s (List.ofFn (blocksEquiv.symm (x anchor).header)) i) = _
    rw [listBlock_ofFn, block_blocksEquiv_symm, lsbValue_ofFn]
  have hagree : ((d.supplyBits env).all fun bits =>
      bits.take d.headerLength == d.anchorHeader env) = true ↔
        ∀ e, (x e).header = (x anchor).header := by
    rw [List.all_eq_true, hsupply, List.forall_mem_ofFn_iff, hanchorHeader,
      ← inc.forall_congr_right]
    exact forall_congr' fun k => by rw [hhead, beq_iff_eq, List.ofFn_inj, Equiv.apply_eq_iff_eq]
  have hrange : ((d.selectorNumbers env).all (· < d.selectors)) = true ↔
      ∀ i, (BitString.equivFin s ((x anchor).header i)).val < N := by
    rw [List.all_eq_true, hnums, List.forall_mem_ofFn_iff, hselectors]
    simp
  unfold Encodes admit decodeFields readSequence
  simp only [Bool.and_eq_true, hagree, hrange]
  by_cases hA : ∀ e, (x e).header = (x anchor).header
  · rw [ite_eq_left hA]
    by_cases hR : ∀ i, (BitString.equivFin s ((x anchor).header i)).val < N
    · let seq : Fin u → Fin N := fun i => ⟨_, hR i⟩
      have numbers : d.selectorNumbers env = List.ofFn fun i => (seq i).val := hnums
      -- Reindex the physical checks by edge, so their sums give the typed payload equation.
      have hcheck : (d.checks.all fun c =>
          ((d.selectorNumbers env).map (c.1.getD · 0)).sum == c.2) = true ↔
            payloadWidth width seq = payload := by
        rw [List.all_eq_true, funext_iff]; simp only [hchecks, forall_exists_index]
        rw [forall_comm]
        simp only [forall_eq, beq_iff_eq, numbers, List.map_ofFn, Function.comp_def,
          List.getD_ofFn, List.sum_ofFn, payloadWidth]
      rw [hcheck, show decodeSelectors N (x anchor).header = some seq from dite_eq_left hR,
        Option.bind_some]
      by_cases hW : payloadWidth width seq = payload
      · rw [dite_eq_left hW, Option.map_some]
        refine ⟨iff_of_true ⟨⟨hA, hR⟩, hW⟩ rfl, ?_⟩
        rintro l ⟨⟩
        let src (i : Fin u) (e : Subtype I) : BitString (width (seq i) e.val) :=
          sliceAtWidth (fun j => width (seq j) e.val) (congrFun hW e.val) (x e).bits i
        have hsel (i : Fin u) : (d.selectorNumbers env).getD i 0 = seq i := by
          rw [numbers, List.getD_ofFn]
        have hslice (k : Fin m) (i : Fin u) : d.slice env k i = List.ofFn (src i (inc k)) := by
          unfold slice headerLength; dsimp only
          rw [hsel, hwidths, List.map_take, numbers, List.map_ofFn,
            show ((fun x => (d.widths.getD k []).getD x 0) ∘ fun j => (seq j).val) =
              fun j => width (seq j) (inc k).val from funext fun j => hwidths k (seq j),
            List.sum_take_ofFn, hsupply, List.getD_ofFn, SelectorField.ofFn_equivBits,
            hcopies, hheader,
            ← List.drop_drop, List.drop_left' (by simp)]
          exact (ofFn_sliceAtWidth (fun j => width (seq j) (inc k).val)
            (congrFun hW (inc k).val) (x (inc k)).bits i).symm
        rw [labels, hcopies, List.map_range_eq_ofFn]
        refine congrArg List.ofFn (funext fun i => ?_)
        rw [hsel, key, hdemand i,
          show d.supply.length = m by simpa [supplyBits] using congrArg List.length hsupply,
          List.flatMap_def, List.map_range_eq_ofFn]
        simp only [hslice]; exact htable _ _ _
      · rw [dite_eq_right hW, Option.map_none]
        exact ⟨iff_of_false (fun ⟨_, h⟩ => hW h) Bool.false_ne_true, fun _ h => nomatch h⟩
    · rw [decodeSelectors, dite_eq_right hR, Option.bind_none, Option.map_none]
      exact ⟨iff_of_false (fun ⟨⟨_, h⟩, _⟩ => hR h) Bool.false_ne_true, fun _ h => nomatch h⟩
  · rw [ite_eq_right hA, Option.map_none]
    exact ⟨iff_of_false (fun ⟨⟨h, _⟩, _⟩ => hA h) Bool.false_ne_true, fun _ h => nomatch h⟩

end Generic

section Shrink

open ShrinkGrid

variable {K : Type} (S : ShrinkGrid K) {u : ℕ} (old : Demand → ℕ)
  (z : Demand → Fin (S.resolution + 1))
  (v : PayloadVector u (S.shape z).bound) (p : Party) (x : BitString (targetWidth old p))
  (input : SourceFields (fun e => u * S.power + (v e).val) p)

private theorem partyEntryLabels_eq_decodeFields :
    S.partyEntryLabels old z v p x input =
      decodeFields (S.shape z).width (fun e => (v e).val) (SixPartyLayout.anchor p)
        (fun e => (SelectorField.equivBits u S.power (v e.val).val).symm (input e))
        (sliceFields (fun _ : Fin u => targetWidth (fun e => S.power * (z e).val) p)
          (BitString.zeroExtend x))
        (fun sel src o => (⟨sel, p, src, o⟩ : S.PartyParameters z)) := by
  rfl

/-- A selector map decodes an actual six-party grid map.

The incident supply fields are listed by `inc`; field `k` holds the physical word of incident
edge `inc k`, and the anchor is the party's anchor edge. Selectors have `S.power` bits and range
over the base terms of direction `z`. The width rows are the base widths of the incident
edges, the checks are the base width rows with the announced payloads of all supply edges, and
output chunk `i` is the `i`-th slice of the padded old demand field. The table lists the
number of each base entry, keyed by its source slices in incident order followed by its output
slice. -/
theorem encodes_partyEntryLabels (d : SelectorMap) (env : Env)
    (number : S.PartyParameters z → ℕ) {m : ℕ} (inc : Fin m ≃ Incident p)
    (hcopies : d.copies = u) (hheader : d.headerBits = S.power)
    (hselectors : d.selectors = (S.shape z).count)
    (hsupply : d.supplyBits env = List.ofFn fun k => List.ofFn (input (inc k)))
    (hanchor : d.anchor = inc.symm (SixPartyLayout.anchor p))
    (hwidths : ∀ (k : Fin m) (sel : Fin (S.shape z).count),
      (d.widths.getD k []).getD sel 0 = (S.shape z).width sel (inc k).val)
    (hchecks : ∀ c, c ∈ d.checks ↔
      ∃ e, c = (List.ofFn fun sel => (S.shape z).width sel e, (v e).val))
    (hdemand : ∀ i : Fin u, Src.readAll env (d.demand.getD i []) = List.ofFn
      (sliceFields (fun _ : Fin u => targetWidth (fun e => S.power * (z e).val) p)
        (BitString.zeroExtend x) i))
    (htable : ∀ (sel : Fin (S.shape z).count) (src : SourceFields ((S.shape z).width sel) p)
      (o : BitString (targetWidth (fun e => S.power * (z e).val) p)),
      (d.table.getD sel []).getD (BitString.lsbValue
        ((List.ofFn fun k => List.ofFn (src (inc k))).flatten ++ List.ofFn o)) 0 =
          number ⟨sel, p, src, o⟩) :
    d.Encodes (S.partyEntryLabels old z v p x input) number env := by
  rw [partyEntryLabels_eq_decodeFields]
  refine encodes_decodeFields d env inc (SixPartyLayout.anchor p) _ _ _ List.ofFn _ _ number
    hcopies hheader hselectors ?_ hanchor hwidths hchecks hdemand htable
  rw [hsupply]
  simp only [Equiv.apply_symm_apply]

end Shrink

section Refresh

open RotationMap PartyTensor PortRefresh

variable {V D K : Type} [Fintype V] [DecidableEq V] [Fintype D] {G : RotationMap V D}
  {base : RefreshTie V → ℕ} (S : RefreshTable G base K) (i₀ : D) {u s : ℕ}
  (old : RefreshTie V → ℕ) (payload : V × D → ℕ)
  (v : V) (bits : (e : G.PortArcs v) → BitString (u * s + payload e.val))
  (exterior : WireEnds tieSrc tieDst old v)

private theorem portParameterLabelsAt_eq_decodeFields :
    S.portParameterLabelsAt i₀ old payload v bits exterior =
      decodeFields S.width payload ⟨(v, i₀), Or.inl rfl⟩
        (fun e => (SelectorField.equivBits u s (payload e.val)).symm (bits e))
        (fun i a j => sliceFields (fun _ : Fin u => base a) (BitString.zeroExtend (exterior a j)) i)
        (fun sel src o => (⟨sel, v, o, src⟩ : S.PortParameter)) := by
  unfold RefreshTable.portParameterLabelsAt RefreshTable.portParameterLabels
    packedPortEntries readPortSelectors decodeFields
  rw [Option.map_map]
  refine congrArg (fun f => Option.map f _) ?_
  funext seq i
  simp only [Function.comp_apply]
  unfold demandSlice
  rw [Function.update_self]

/-- A selector map decodes an actual refresh port map at its own exterior word.

The incident arcs are listed by `inc`; field `k` holds the physical word of arc `inc k`, and
the anchor is the outgoing slot `i₀`. Selectors have `s` bits and range over the table's
terms. The width rows are the term widths of the incident arcs, the checks are the term width
rows with the announced payloads of all arcs, and output chunk `i` is the `i`-th slice of the
padded exterior word, serialized by `demandBits`. The table lists the number of each port
parameter, keyed by its supply slices in incident order followed by its serialized demand. -/
theorem encodes_portParameterLabelsAt (d : SelectorMap) (env : Env)
    (demandBits : WireEnds tieSrc tieDst base v → List Bool) (number : S.PortParameter → ℕ)
    {m : ℕ} (inc : Fin m ≃ G.PortArcs v)
    (hcopies : d.copies = u) (hheader : d.headerBits = s) (hselectors : d.selectors = S.count)
    (hsupply : d.supplyBits env = List.ofFn fun k => List.ofFn (bits (inc k)))
    (hanchor : d.anchor = inc.symm ⟨(v, i₀), Or.inl rfl⟩)
    (hwidths : ∀ (k : Fin m) (sel : Fin S.count),
      (d.widths.getD k []).getD sel 0 = S.width sel (inc k).val)
    (hchecks : ∀ c, c ∈ d.checks ↔ ∃ e, c = (List.ofFn fun sel => S.width sel e, payload e))
    (hdemand : ∀ i : Fin u, Src.readAll env (d.demand.getD i []) =
      demandBits fun a j =>
        sliceFields (fun _ : Fin u => base a) (BitString.zeroExtend (exterior a j)) i)
    (htable : ∀ (sel : Fin S.count) (src : (e : G.PortArcs v) → BitString (S.width sel e.val))
      (o : WireEnds tieSrc tieDst base v),
      (d.table.getD sel []).getD (BitString.lsbValue
        ((List.ofFn fun k => List.ofFn (src (inc k))).flatten ++ demandBits o)) 0 =
          number ⟨sel, v, o, src⟩) :
    d.Encodes (S.portParameterLabelsAt i₀ old payload v bits exterior) number env := by
  rw [portParameterLabelsAt_eq_decodeFields]
  refine encodes_decodeFields d env inc _ _ _ _ demandBits _ _ number hcopies hheader
    hselectors ?_ hanchor hwidths hchecks hdemand htable
  rw [hsupply]
  simp only [Equiv.apply_symm_apply]

end Refresh

section Template

open RotationMap PartyTensor PortRefresh

variable {n : ℕ} {D K : Type} {G : RotationMap (Fin n) D} {old : RefreshTie (Fin n) → ℕ}
  {announced : Fin n × D → ℕ} (T : G.PortTemplate old announced K) (v : Fin n)
  (demand : WireEnds tieSrc tieDst old v) (bits : (e : G.PortArcs v) → BitString (announced e.val))

/-- A selector map decodes the selected refresh table of a port template, read on the announced
physical arc words. The hypotheses are those of `encodes_portParameterLabelsAt` for the
template's anchor, header width, copies, base demand, table and payloads. -/
theorem encodes_portTemplateSelect (d : SelectorMap) (env : Env)
    (demandBits : WireEnds tieSrc tieDst T.base v → List Bool)
    (number : T.table.PortParameter → ℕ) {m : ℕ} (inc : Fin m ≃ G.PortArcs v)
    (hcopies : d.copies = T.copies) (hheader : d.headerBits = T.headerWidth)
    (hselectors : d.selectors = T.table.count)
    (hsupply : d.supplyBits env = List.ofFn fun k => List.ofFn (bits (inc k)))
    (hanchor : d.anchor = inc.symm ⟨(v, T.anchor), Or.inl rfl⟩)
    (hwidths : ∀ (k : Fin m) (sel : Fin T.table.count),
      (d.widths.getD k []).getD sel 0 = T.table.width sel (inc k).val)
    (hchecks : ∀ c, c ∈ d.checks ↔
      ∃ e, c = (List.ofFn fun sel => T.table.width sel e, T.payload e))
    (hdemand : ∀ i : Fin T.copies, Src.readAll env (d.demand.getD i []) =
      demandBits fun a j =>
        sliceFields (fun _ : Fin T.copies => T.base a) (BitString.zeroExtend (demand a j)) i)
    (htable : ∀ (sel : Fin T.table.count)
      (src : (e : G.PortArcs v) → BitString (T.table.width sel e.val))
      (o : WireEnds tieSrc tieDst T.base v),
      (d.table.getD sel []).getD (BitString.lsbValue
        ((List.ofFn fun k => List.ofFn (src (inc k))).flatten ++ demandBits o)) 0 =
          number ⟨sel, v, o, src⟩) :
    d.Encodes (T.select v demand bits) number env := by
  let := T.finite
  refine encodes_portParameterLabelsAt T.table T.anchor old T.payload v _ demand d env
    demandBits number inc hcopies hheader hselectors ?_ hanchor hwidths hchecks hdemand htable
  rw [hsupply]
  refine congrArg List.ofFn (funext fun k => ?_)
  have hcast : ∀ {a b} (h : a = b) (f : BitString a) (g : BitString b), f ≍ g →
      List.ofFn f = List.ofFn g := by rintro _ _ rfl _ _ h; exact congrArg List.ofFn (eq_of_heq h)
  exact hcast (T.width_eq (inc k).val) _ _ (by simp)

end Template

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe.SelectorMap
