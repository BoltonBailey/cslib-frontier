/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Undirected
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Graph
import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.ColumnCompiler
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.RoutingPolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Logics.Propositional.CNF.Compact

/-!
# Width-three CNF inputs to the routed Hamiltonian construction

Pad the nonempty short clauses using the existing exact-three reduction.
Variables are numbered by their first position among the occurrences, so the construction
depends on how many literals are present and is independent of the magnitude of a binary
variable name. A malformed formula maps to the output for a fixed inconsistent formula.
-/

public section

namespace Cslib.Complexity.Plesnik

open Cslib.Logic.PL

private theorem compact_width (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) :
    ∀ c ∈ φ.compact, c.length = 3 := by
  intro c hc
  have hmem := List.mem_map_of_mem (f := List.length) hc
  rw [CNF.map_length_compact] at hmem
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp hmem
  exact heq.symm.trans (h d hd)

private def indexedLiteral (φ : CNF ℕ) (c : Logic.PL.Clause ℕ) (hc : c ∈ φ.compact)
    (i : Fin c.length) : Literal φ.vars.length :=
  let l := c[i.val]
  (⟨l.1, CNF.mem_vars_compact_lt φ (CNF.mem_vars.mpr ⟨c, hc, l.2, List.getElem_mem i.isLt⟩)⟩,
    l.2)

private def indexedFormula (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) :
    Formula φ.vars.length :=
  φ.compact.attach.map fun c i =>
    indexedLiteral φ c.val c.property (Fin.cast (compact_width φ h c.val c.property).symm i)

private def numericOccurrence {n : ℕ} {F : Formula n} (o : Layout.Occurrence F) :
    Cslib.Logic.PL.Occurrence ℕ :=
  ⟨o.1.val, o.2.val, ((Layout.target F o).1.val, (Layout.target F o).2)⟩

private theorem numericOccurrence_inj {n : ℕ} {F : Formula n} :
    Function.Injective (numericOccurrence (F := F)) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg Cslib.Logic.PL.Occurrence.clause h))
    (Fin.ext (congrArg Cslib.Logic.PL.Occurrence.pos h))

private theorem indexedFormula_occurrences (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) :
    (Layout.occurrences (indexedFormula φ h)).map numericOccurrence =
      Cslib.Logic.PL.occurrences φ.compact := by
  let F := indexedFormula φ h
  let cols := List.finRange F.length
  unfold Layout.occurrences Cslib.Logic.PL.occurrences
  rw [List.map_flatMap]
  have hzip : φ.compact.zipIdx = cols.map (fun j =>
      (φ.compact[j.val]'(by simpa [F, indexedFormula] using j.isLt), j.val)) := by
    apply List.ext_getElem
    · simp [cols, F, indexedFormula]
    · intro i hi hj
      simp only [List.getElem_zipIdx, List.getElem_finRange, List.getElem_map, cols, Nat.zero_add]
      rfl
  rw [hzip, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  have hc : j.val < φ.compact.length := by simpa [F, indexedFormula] using j.isLt
  let c := φ.compact[j.val]
  have hc3 := compact_width φ h c (List.getElem_mem hc)
  apply List.ext_getElem
  · simp [c, hc3]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_finRange, Nat.zero_add]
    apply Cslib.Logic.PL.Occurrence.ext
    · rfl
    · rfl
    · have hi' : i < c.length := by
        rw [hc3]
        simpa only [List.length_map, List.length_finRange] using hi
      change ((F[j.val] _).1.val, (F[j.val] _).2) = c[i]'hi'
      have hread : F[j.val] = fun k =>
          indexedLiteral φ c (List.getElem_mem hc) (Fin.cast hc3.symm k) := by
        let lift (e : {d // d ∈ φ.compact}) (k : Fin 3) :=
          indexedLiteral φ e.val e.property (Fin.cast (compact_width φ h e.val e.property).symm k)
        have he : j.val < (φ.compact.attach.map lift).length := j.isLt
        change (φ.compact.attach.map lift)[j.val]'he = _
        rw [List.getElem_map]
        have hs : φ.compact.attach[j.val]'(by simpa only [List.length_attach] using hc) =
            ⟨c, List.getElem_mem hc⟩ := by
          exact List.getElem_attach _
        exact congrArg lift hs
      rw [hread]
      rfl

private def groupedOccurrences (φ : CNF ℕ) : List (Cslib.Logic.PL.Occurrence ℕ) :=
  let os := Cslib.Logic.PL.occurrences φ.compact
  (List.range φ.vars.length).flatMap fun v =>
    [true, false].flatMap fun sign => os.filter fun o => o.lit == (v, sign)

private theorem indexedFormula_grouped (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) :
    (Layout.grouped (indexedFormula φ h)).map numericOccurrence = groupedOccurrences φ := by
  unfold Layout.grouped groupedOccurrences Layout.buckets
  rw [List.map_flatMap, List.flatMap_assoc]
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  apply List.flatMap_congr
  intro v _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 1 <;> rw [← indexedFormula_occurrences φ h, List.filter_map]
  all_goals
    apply congrArg (List.map numericOccurrence)
    apply List.filter_congr
    intro o _
    apply Bool.eq_iff_iff.mpr
    simp [numericOccurrence, Prod.ext_iff, Fin.ext_iff]

private def numericLayers (φ : CNF ℕ) : List (List ℕ) :=
  Layout.layers (Cslib.Logic.PL.occurrences φ.compact) (groupedOccurrences φ)

private theorem numericLayers_agree (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) :
    numericLayers φ = Layout.scheduleLayers (indexedFormula φ h) := by
  unfold numericLayers Layout.scheduleLayers
  rw [← indexedFormula_occurrences φ h, ← indexedFormula_grouped φ h,
    Layout.layers_map numericOccurrence numericOccurrence_inj]

open Turing.MultiTapeTM ComputableInPolyTime

private theorem compactOccurrences_polyTime :
    ComputableInPolyTime (fun φ : CNF ℕ => Cslib.Logic.PL.occurrences φ.compact)
      encCNF (encList SAT.encOccurrence) := by
  have hcompact : ComputableInPolyTime (fun φ : CNF ℕ => φ.compact)
      encCNF encCNF := by
    simpa only [Function.comp_def, show (fun n : ℕ => n) = id from rfl, CNF.relabel_id,
      encCNF, encCNFOver] using
      (CNF.computableInPolyTime_relabel unary_to_binary).comp (CNF.isPolyTime_compact encNat)
  exact SAT.computableInPolyTime_occurrences.comp hcompact

private theorem groupedOccurrences_polyTime :
    ComputableInPolyTime groupedOccurrences encCNF (encList SAT.encOccurrence) := by
  have hn := range_binary.comp (SAT.computableInPolyTime_vars_length (id' (encIn := encCNF)))
  have hos := compactOccurrences_polyTime
  unfold groupedOccurrences
  polytime

private theorem numericLayers_polyTime :
    ComputableInPolyTime numericLayers encCNF (encList (encList encNat)) :=
  (Layout.computableInPolyTime_layers SAT.encOccurrence).comp
    (compactOccurrences_polyTime.prod groupedOccurrences_polyTime)

private abbrev NumericOccurrence := Cslib.Logic.PL.Occurrence ℕ

private def numericOrder (φ : CNF ℕ) (column : ℕ) : List NumericOccurrence :=
  Layout.route ((numericLayers φ).take column).flatten (Cslib.Logic.PL.occurrences φ.compact)

private theorem numericOrder_eq (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) (j : ℕ) :
    numericOrder φ j = (Layout.orderAt (indexedFormula φ h) j).map numericOccurrence := by
  rw [numericOrder, Layout.orderAt, numericLayers_agree φ h, ← indexedFormula_occurrences φ h,
    Layout.map_route]

private def numericSerpent (φ : CNF ℕ) (j : ℕ) : List NumericOccurrence :=
  let lanes := numericOrder φ (j + 1)
  if j % 2 == 0 then lanes.reverse else lanes

private def numericRelays (φ : CNF ℕ) : List (ℕ × NumericOccurrence) :=
  (List.range (numericLayers φ).length).flatMap fun j => (numericSerpent φ j).map (j, ·)

private theorem numericRelays_eq (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) :
    numericRelays φ = (Layout.relayNames (indexedFormula φ h)).map
      (fun (j, o) => (j.val, numericOccurrence o)) := by
  simp only [numericRelays, Layout.relayNames, numericLayers_agree φ h,
    ← List.map_coe_finRange_eq_range,
     List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  rw [numericSerpent, numericOrder_eq φ h]
  by_cases even : j.val % 2 = 0 <;>
    simp [Layout.serpent, even, List.map_map, List.map_reverse, Function.comp_def]

private def numericRelaySource (φ : CNF ℕ) (j : ℕ) (o : NumericOccurrence) : ℕ :=
  24 * φ.length + 2 * (numericRelays φ).idxOf (j, o)

private def numericVariableSource (φ : CNF ℕ) (v : ℕ) (positive : Bool) : ℕ :=
  24 * φ.length + 2 * (numericRelays φ).length + 4 * v + if positive then 0 else 2

private def numericSpan (φ : CNF ℕ) (j : ℕ) (o : NumericOccurrence) :
    SlotGraph.Coupling ℕ :=
  let start := if j = 0 then 24 * o.clause + 8 * o.pos else numericRelaySource φ (j - 1) o
  ((start, false), (numericRelaySource φ j o, true))

private def numericFan (φ : CNF ℕ) (o : NumericOccurrence) : SlotGraph.Coupling ℕ :=
  ((numericRelaySource φ ((numericLayers φ).length - 1) o, false),
    (numericVariableSource φ o.lit.1 o.lit.2, true))

private def numericComplement (φ : CNF ℕ) (v : ℕ) : SlotGraph.Patch ℕ :=
  .single ((numericVariableSource φ v true, false), (numericVariableSource φ v false, false))

private def numericSlab (φ : CNF ℕ) (j : ℕ) : List (SlotGraph.Patch ℕ) :=
  (Layout.indexedColumnPieces ((numericLayers φ)[j]?.getD []) (numericOrder φ j)).map
    (Layout.pieceOp (j % 2 == 0) (numericSpan φ j))

private def numericProgram (φ : CNF ℕ) : List (SlotGraph.Patch ℕ) :=
  (List.range (numericLayers φ).length).flatMap (numericSlab φ) ++
    (groupedOccurrences φ).reverse.map (fun o => .single (numericFan φ o)) ++
    (List.range (φ.vars.length + 1)).map (numericComplement φ)

private theorem relayIdx_transport (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3)
    (j : Fin (Layout.columns (indexedFormula φ h))) (o : Layout.Occurrence (indexedFormula φ h)) :
    (numericRelays φ).idxOf (j.val, numericOccurrence o) =
      (Layout.relayId (indexedFormula φ h) j o).val := by
  rw [numericRelays_eq φ h]
  let f (k : Fin (Layout.columns (indexedFormula φ h)) × Layout.Occurrence (indexedFormula φ h)) :
      ℕ × NumericOccurrence := (k.1.val, numericOccurrence k.2)
  change ((Layout.relayNames (indexedFormula φ h)).map f).idxOf (f (j, o)) =
    (Layout.relayNames (indexedFormula φ h)).idxOf (j, o)
  apply List.idxOf_map_of_injective
  intro a b hab
  exact Prod.ext (Fin.ext (congrArg Prod.fst hab)) (numericOccurrence_inj (congrArg Prod.snd hab))

private theorem numericSpan_eq (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3)
    (j : Fin (Layout.columns (indexedFormula φ h))) (o : Layout.Occurrence (indexedFormula φ h)) :
    numericSpan φ j.val (numericOccurrence o) =
      let l := Layout.spanLink (indexedFormula φ h) j o
      ((Numbering.branchNumber l.1.1, l.1.2), (Numbering.branchNumber l.2.1, l.2.2)) := by
  have hlen : (indexedFormula φ h).length = φ.length := by simp [indexedFormula]
  simp only [numericSpan, numericRelaySource, relayIdx_transport, Layout.spanLink,
    Numbering.branchNumber, hlen, Layout.prior]
  split_ifs with hj
  · have hs : ∀ i : Fin 3, (ThreeOr.site i).val = 8 * i.val := by decide +kernel
    simp [numericOccurrence, hs]
  · rw [relayIdx_transport φ h ⟨j.val - 1, by omega⟩ o]

private theorem numericFan_eq (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3)
    (o : Layout.Occurrence (indexedFormula φ h)) :
    numericFan φ (numericOccurrence o) =
      let l := Layout.fanLink (indexedFormula φ h) o
      ((Numbering.branchNumber l.1.1, l.1.2), (Numbering.branchNumber l.2.1, l.2.2)) := by
  have hlen : (indexedFormula φ h).length = φ.length := by simp [indexedFormula]
  rw [numericFan, numericRelaySource, numericVariableSource, numericLayers_agree φ h]
  rw [show ((Layout.scheduleLayers (indexedFormula φ h)).length - 1) =
    (Layout.lastCol (indexedFormula φ h)).val from rfl, relayIdx_transport φ h]
  simp only [numericRelays_eq φ h, List.length_map, Layout.fanLink, Numbering.branchNumber,
    hlen, numericOccurrence]
  rfl

private def mapColumnPiece {A B : Type} (f : A → B) : Layout.ColumnPiece A → Layout.ColumnPiece B
  | .straight a => .straight (f a)
  | .crossing a b => .crossing (f a) (f b)

private theorem columnPieces_map {A B : Type} (f : A → B) (ks : List ℕ) (xs : List A) :
    Layout.columnPieces ks (xs.map f) = (Layout.columnPieces ks xs).map (mapColumnPiece f) := by
  match ks, xs with
  | 0 :: ks, a :: b :: tail =>
    simp [Layout.columnPieces, mapColumnPiece, columnPieces_map f _ tail]
  | (k + 1) :: ks, a :: tail =>
    simp [Layout.columnPieces, mapColumnPiece, columnPieces_map f _ tail]
  | [], xs => simp [Layout.columnPieces, mapColumnPiece, List.map_map, Function.comp_def]
  | 0 :: _, [] | (_ + 1) :: _, [] | 0 :: _, [_] => simp [Layout.columnPieces, mapColumnPiece]

private theorem numericSlab_eq (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3)
    (j : Fin (Layout.columns (indexedFormula φ h))) :
    numericSlab φ j.val =
      (Layout.slabOps (j.val % 2 == 0) (Layout.spanLink (indexedFormula φ h) j)
        ((Layout.scheduleLayers (indexedFormula φ h))[j.val]?.getD [])
        (Layout.orderAt (indexedFormula φ h) j.val)).map
          (SlotGraph.Patch.map Numbering.branchNumber) := by
  let F := indexedFormula φ h
  have hj : j.val < (Layout.scheduleLayers F).length := j.isLt
  have mem : ((Layout.scheduleLayers F)[j.val]?.getD []) ∈ Layout.scheduleLayers F := by
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  have valid := (Layout.layer_valid (Layout.grouped_perm F).symm mem).2
  rw [numericSlab, numericLayers_agree φ h, numericOrder_eq φ h,
    Layout.indexedColumnPieces_eq _ _ valid, columnPieces_map, Layout.slabOps,
    List.map_map, List.map_map]
  apply List.map_congr_left
  intro p _
  cases p with
  | straight o =>
    simp only [Function.comp_apply, mapColumnPiece, Layout.pieceOp, SlotGraph.Patch.map]
    rw [numericSpan_eq φ h]
  | crossing a b =>
    simp only [Function.comp_apply, mapColumnPiece, Layout.pieceOp]
    rw [numericSpan_eq φ h, numericSpan_eq φ h]
    by_cases flip : j.val % 2 = 0 <;> simp [SlotGraph.Patch.map, flip, Prod.swap]

private theorem numericProgram_eq (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) :
    numericProgram φ = (Layout.routedProgram (indexedFormula φ h)).map
      (SlotGraph.Patch.map Numbering.branchNumber) := by
  have hlen : (indexedFormula φ h).length = φ.length := by simp [indexedFormula]
  have hrelays : (numericRelays φ).length = (Layout.relayNames (indexedFormula φ h)).length := by
    rw [numericRelays_eq φ h, List.length_map]
  rw [numericProgram, Layout.routedProgram]
  simp only [List.map_append, List.map_flatMap, List.append_assoc]
  refine congrArg₂ List.append ?_ ?_
  · rw [numericLayers_agree φ h, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    apply List.flatMap_congr
    intro j _
    exact numericSlab_eq φ h j
  · refine congrArg₂ List.append ?_ ?_
    · rw [← indexedFormula_grouped φ h, ← List.map_reverse, List.map_map, List.map_map]
      apply List.map_congr_left
      intro o _
      simp only [Function.comp_apply, numericFan_eq φ h, SlotGraph.Patch.map]
    · rw [List.range_succ, List.map_append, List.map_singleton, ← List.map_coe_finRange_eq_range,
        List.map_map, List.map_map]
      refine congrArg₂ List.append ?_ ?_
      · apply List.map_congr_left
        intro v _
        simp [numericComplement, numericVariableSource, Base.variableLink, hlen, hrelays,
          Numbering.branchNumber, SlotGraph.Patch.map]
      · simp [numericComplement, numericVariableSource, Base.spareLink, hlen, hrelays,
          Numbering.branchNumber, SlotGraph.Patch.map]

private abbrev encNumericRelay : ℕ × NumericOccurrence ↪ List Bool :=
  encProd encNat SAT.encOccurrence

private theorem columns_polyTime :
    ComputableInPolyTime (fun φ => (numericLayers φ).length) encCNF encUnary :=
  (length_list _).comp numericLayers_polyTime

private theorem numericOrder_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => numericOrder p.1 p.2)
      (encProd encCNF encNat) (encList SAT.encOccurrence) := by
  have phi := fst encCNF encNat
  exact (Layout.computableInPolyTime_route_prefix SAT.encOccurrence).comp
    (((compactOccurrences_polyTime.prod numericLayers_polyTime).comp phi).prod
      (snd encCNF encNat))

private theorem parity_polyTime {X : Type} {enc : X ↪ List Bool} {j : X → ℕ}
    (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun x => j x % 2 == 0) enc encBool :=
  (binary_mod.comp (hj.prod (const 2))).beq (const 0)

private theorem numericSerpent_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => numericSerpent p.1 p.2)
      (encProd encCNF encNat) (encList SAT.encOccurrence) := by
  have j := snd encCNF encNat
  have ord := numericOrder_polyTime.comp ((fst encCNF encNat).prod (binary_add' j (const 1)))
  exact (parity_polyTime j).ite' ((listReverse _).comp ord) ord

private theorem numericRelays_polyTime :
    ComputableInPolyTime numericRelays encCNF (encList encNumericRelay) := by
  let input := encProd (encProd encCNF encNat) SAT.encOccurrence
  have tag : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × NumericOccurrence => (p.1.2, p.2)) input encNumericRelay :=
    (fst (encProd encCNF encNat) SAT.encOccurrence).snd'.prod
      (snd (encProd encCNF encNat) SAT.encOccurrence)
  exact flatMapWithInput (range_binary.comp columns_polyTime)
    (mapWithInput numericSerpent_polyTime tag)

private theorem clauseCount_polyTime :
    ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary := by
  polytime

private theorem numericRelaySource_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × (ℕ × NumericOccurrence) =>
      numericRelaySource p.1 p.2.1 p.2.2) (encProd encCNF encNumericRelay) encNat := by
  have phi := fst encCNF encNumericRelay
  have nclauses := unary_to_binary.comp (clauseCount_polyTime.comp phi)
  have j := unary_to_binary.comp (idxOfWithInput (numericRelays_polyTime.comp phi)
    (snd encCNF encNumericRelay))
  exact binary_add' (binary_mul' (const 24) nclauses) (binary_mul' (const 2) j)

private theorem numericVariableSource_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × (ℕ × Bool) =>
      numericVariableSource p.1 p.2.1 p.2.2)
      (encProd encCNF (encProd encNat encBool)) encNat := by
  let key := encProd encNat encBool
  have phi := fst encCNF key
  have sym := snd encCNF key
  have nclauses := unary_to_binary.comp (clauseCount_polyTime.comp phi)
  have nrelays := unary_to_binary.comp ((length_list _).comp (numericRelays_polyTime.comp phi))
  have head := binary_add' (binary_mul' (const 24) nclauses) (binary_mul' (const 2) nrelays)
  exact binary_add' (binary_add' head (binary_mul' (const 4) sym.fst'))
    (sym.snd'.ite' (const 0) (const 2))

private theorem numericSpan_polyTime :
    ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × NumericOccurrence) => numericSpan p.1 p.2.1 p.2.2)
      (encProd encCNF encNumericRelay) SlotGraph.encXorPorts := by
  have phi := fst encCNF encNumericRelay
  have jo := snd encCNF encNumericRelay
  have j := jo.fst'
  have o := jo.snd'
  have c : ComputableInPolyTime (fun x : NumericOccurrence => x.clause)
      SAT.encOccurrence encNat := by polytime
  have pos : ComputableInPolyTime (fun x : NumericOccurrence => x.pos)
      SAT.encOccurrence encNat := by polytime
  have clause := binary_add' (binary_mul' (const 24) (c.comp o))
    (binary_mul' (const 8) (pos.comp o))
  have prev := numericRelaySource_polyTime.comp
    (phi.prod ((binary_sub' j (const 1)).prod o))
  have start := (j.decide_eq' (const 0)).ite clause prev
  refine ((start.prod (const (encOut := encBool) false)).prod
    (numericRelaySource_polyTime.prod (const (encOut := encBool) true))).of_enc_eq ?_
  intro x
  simp only [numericSpan, decide_eq_true_eq, Function.comp_apply]

private theorem numericFan_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × NumericOccurrence => numericFan p.1 p.2)
      (encProd encCNF SAT.encOccurrence) SlotGraph.encXorPorts := by
  have phi := fst encCNF SAT.encOccurrence
  have o := snd encCNF SAT.encOccurrence
  have final := binary_sub' (unary_to_binary.comp (columns_polyTime.comp phi)) (const 1)
  have relay := numericRelaySource_polyTime.comp (phi.prod (final.prod o))
  have lit : ComputableInPolyTime (fun x : NumericOccurrence => x.lit)
      SAT.encOccurrence (encProd encNat encBool) := by polytime
  have var := numericVariableSource_polyTime.comp (phi.prod (lit.comp o))
  exact (relay.prod (const false)).prod (var.prod (const true))

private theorem numericComplement_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => numericComplement p.1 p.2)
      (encProd encCNF encNat) SlotGraph.encPatch := by
  let source (sign : Bool) :=
    numericVariableSource_polyTime.comp ((fst encCNF encNat).prod
      ((snd encCNF encNat).prod (const (encOut := encBool) sign)))
  exact SlotGraph.computableInPolyTime_patchSingle.comp
    (((source true).prod (const false)).prod ((source false).prod (const false)))

private theorem numericSlab_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => numericSlab p.1 p.2)
      (encProd encCNF encNat) (encList SlotGraph.encPatch) := by
  let context := encProd encCNF encNat
  let occ := SAT.encOccurrence
  have j := snd encCNF encNat
  have layer := listGetD_binary (encA := encList encNat) []
    (numericLayers_polyTime.comp (fst encCNF encNat)) j
  have pieces := (Layout.computableInPolyTime_indexedColumnPieces occ).comp
    (layer.prod numericOrder_polyTime)
  have link : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × NumericOccurrence =>
      numericSpan p.1.1 p.1.2 p.2) (encProd context occ) SlotGraph.encXorPorts := by
    have x := fst context occ
    exact numericSpan_polyTime.comp (x.fst'.prod (x.snd'.prod (snd context occ)))
  let pair := encProd occ occ
  have x := fst context pair
  have ends := snd context pair
  have a := link.comp (x.prod ends.fst')
  have b := link.comp (x.prod ends.snd')
  have flipped := b.snd'.prod b.fst'
  have orient := (parity_polyTime (j.comp x)).ite' flipped b
  have hs := SlotGraph.computableInPolyTime_patchSingle.comp link
  have hc := SlotGraph.computableInPolyTime_patchCrossing.comp (a.prod orient)
  have mode := Layout.computableInPolyTime_columnPieceElim
    (straight := fun (p : CNF ℕ × ℕ) o => SlotGraph.Patch.single (numericSpan p.1 p.2 o))
    (crossing := fun (p : CNF ℕ × ℕ) a b =>
      SlotGraph.Patch.crossing (numericSpan p.1 p.2 a)
        (if p.2 % 2 == 0 then (numericSpan p.1 p.2 b).swap else numericSpan p.1 p.2 b))
    hs hc
  let run (p : CNF ℕ × ℕ) (piece : Layout.ColumnPiece NumericOccurrence) :=
    Layout.pieceOp (p.2 % 2 == 0) (numericSpan p.1 p.2) piece
  exact (mapWithInput (f := run) pieces (mode.of_enc_eq (by
    rintro ⟨p, piece⟩
    cases piece <;> rfl))).of_enc_eq (by
      intro p
      simp [numericSlab, run, List.getD_eq_getElem?_getD])

private theorem numericProgram_polyTime :
    ComputableInPolyTime numericProgram encCNF (encList SlotGraph.encPatch) := by
  let out := SlotGraph.encPatch
  have slabs := flatMapWithInput (range_binary.comp columns_polyTime) numericSlab_polyTime
  have fans := mapWithInput (f := fun φ o => SlotGraph.Patch.single (numericFan φ o))
    ((listReverse _).comp groupedOccurrences_polyTime)
    (SlotGraph.computableInPolyTime_patchSingle.comp numericFan_polyTime)
  have vars := SAT.computableInPolyTime_vars_length (id' (encIn := encCNF))
  have complements := mapWithInput (range_binary.comp (unary_succ.comp vars))
    numericComplement_polyTime
  let appendOps {f g : CNF ℕ → List (SlotGraph.Patch ℕ)}
      (hf : ComputableInPolyTime f encCNF (encList out))
      (hg : ComputableInPolyTime g encCNF (encList out)) :=
    (listAppend out).comp (hf.prod hg)
  exact appendOps (appendOps slabs fans) complements

private theorem indexedFormula_sat_iff (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) :
    (∃ x, satisfies x (indexedFormula φ h)) ↔ φ.Satisfiable := by
  rw [← CNF.satisfiable_compact]
  constructor
  · rintro ⟨x, hx⟩
    let σ (v : ℕ) : Bool := if hv : v < φ.vars.length then x ⟨v, hv⟩ else false
    refine ⟨σ, (CNF.eval_eq_true_iff _ _).mpr ?_⟩
    intro c hc
    obtain ⟨i, hi⟩ := hx _ (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩)
    let j := Fin.cast (compact_width φ h c hc).symm i
    let l := indexedLiteral φ c hc j
    have hσ : σ c[j.val].1 = x l.1 := dite_eq_left l.1.isLt
    exact (Logic.PL.Clause.eval_eq_true_iff _ _).mpr
      ⟨c[j.val], List.getElem_mem j.isLt, hσ.trans hi⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => σ i.val, ?_⟩
    intro t ht
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨l, hl, hs⟩ := (Logic.PL.Clause.eval_eq_true_iff _ _).mp
      ((CNF.eval_eq_true_iff _ _).mp hσ c hc)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    refine ⟨Fin.cast (compact_width φ h c hc) ⟨i, hi⟩, ?_⟩
    simpa only [indexedLiteral, Fin.val_cast] using hs

private def reject : Formula 1 := [fun _ => (0, true), fun _ => (0, false)]

private theorem reject_unsat : ¬∃ x, satisfies x reject := by
  rintro ⟨x, hx⟩
  obtain ⟨_, ht⟩ := hx (fun _ => (0, true)) (by simp [reject])
  obtain ⟨_, hf⟩ := hx (fun _ => (0, false)) (by simp [reject])
  have h : true = false := ht.symm.trans hf
  cases h

/-- The routed directed Hamiltonian-cycle instance of a width-three CNF formula. -/
def reduce (φ : CNF ℕ) : Graph :=
  let pad := toExactThreeSAT φ
  if h : ∀ c ∈ pad, c.length = 3 then
    Layout.directedGraph (indexedFormula pad h)
  else Layout.directedGraph reject

private def numericGraph (φ : CNF ℕ) : Graph :=
  Layout.emitGraph ((SlotGraph.runPatchRows
    (Base.baseRows φ.length (numericRelays φ).length φ.vars.length) (numericProgram φ)).map
      SlotGraph.SlotRow.destinations)

private theorem numericGraph_eq (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) :
    numericGraph φ = Layout.directedGraph (indexedFormula φ h) := by
  have hlen : (indexedFormula φ h).length = φ.length := by simp [indexedFormula]
  rw [Layout.directedGraph_eq_runPatchRows, numericGraph, numericProgram_eq φ h,
    numericRelays_eq φ h, List.length_map]
  let ops := (Layout.routedProgram (indexedFormula φ h)).map
    (SlotGraph.Patch.map Numbering.branchNumber)
  exact congrArg (fun m => Layout.emitGraph
    ((SlotGraph.runPatchRows
      (Base.baseRows m (Layout.relayNames (indexedFormula φ h)).length φ.vars.length) ops).map
        SlotGraph.SlotRow.destinations)) hlen.symm

private theorem numericGraph_polyTime : ComputableInPolyTime numericGraph encCNF encGraph := by
  have seed := Base.computableInPolyTime_baseRows clauseCount_polyTime
    ((length_list _).comp numericRelays_polyTime)
    (SAT.computableInPolyTime_vars_length (id' (encIn := encCNF)))
  have run := SlotGraph.computableInPolyTime_runPatchRows seed numericProgram_polyTime (by
    intro φ
    rw [Base.baseRows_eq]
    exact SlotGraph.slotRows_inBounds _)
  exact Layout.computableInPolyTime_emitGraph.comp
    (SlotGraph.computableInPolyTime_destinations.comp run)

/-- The reduction from width-three CNF to the listed directed graph runs in polynomial time. -/
theorem computableInPolyTime_reduce : ComputableInPolyTime reduce encCNF encGraph := by
  let width (φ : CNF ℕ) := φ.all (fun c => c.length == 3)
  have guard : ComputableInPolyTime width encCNF encBool := by
    unfold width
    polytime
  refine (((guard.ite' numericGraph_polyTime (const (Layout.directedGraph reject))).comp
    computableInPolyTime_toExactThreeSAT)).of_enc_eq ?_
  intro φ
  let pad := toExactThreeSAT φ
  have test : width pad = true ↔ ∀ c ∈ pad, c.length = 3 := by
    simp [width, List.all_eq_true]
  symm
  change encGraph (if width pad then numericGraph pad else Layout.directedGraph reject) =
    encGraph (if h : ∀ c ∈ pad, c.length = 3 then Layout.directedGraph (indexedFormula pad h)
      else Layout.directedGraph reject)
  by_cases h : ∀ c ∈ pad, c.length = 3
  · rw [ite_eq_left (test.mpr h), dite_eq_left h, numericGraph_eq pad h]
  · rw [ite_eq_right (mt test.mp h), dite_eq_right h]

/-- The CNF reduction emits a routed fixed-width graph with linearly many layout clauses
and variable names. The fixed rejection formula has two clauses and one variable. -/
theorem reduce_eq_directedGraph (φ : CNF ℕ) : ∃ (n : Nat) (F : Formula n),
    reduce φ = Layout.directedGraph F ∧ F.length ≤ max φ.length 2 ∧
      n ≤ max (3 * φ.length) 1 := by
  unfold reduce
  dsimp only
  split_ifs with h
  · have length : (toExactThreeSAT φ).length = φ.length := by simp [toExactThreeSAT]
    have vars := CNF.length_vars_le_mul_length (fun c hc => (h c hc).le)
    rw [length] at vars
    refine ⟨_, _, rfl, ?_, vars.trans (Nat.le_max_left _ _)⟩
    simp [indexedFormula, length]
  · exact ⟨1, reject, rfl, Nat.le_max_right _ _, Nat.le_max_right _ _⟩

/-- The directed routing preserves the answer of the native width-three SAT language. -/
theorem reduce_mem_iff (φ : CNF ℕ) : reduce φ ∈ DirHamCycle ↔ φ ∈ ThreeSAT := by
  rw [← mem_ExactThreeSAT_toExactThreeSAT_iff]
  unfold reduce
  dsimp only
  split_ifs with h
  · rw [Layout.directedGraph_mem_iff, indexedFormula_sat_iff]
    exact ⟨fun hs => ⟨h, hs⟩, fun hs => hs.2⟩
  · rw [Layout.directedGraph_mem_iff]
    exact iff_of_false reject_unsat (fun hs => h hs.1)

/-- The same CNF reduces to the undirected Hamiltonian-cycle language via the vertex split. -/
theorem split_reduce_mem_iff (φ : CNF ℕ) : (reduce φ).split ∈ HamCycle ↔ φ ∈ ThreeSAT :=
  (Graph.split_mem_HamCycle_iff _).trans (reduce_mem_iff φ)

/-- The explicit directed output has quadratically many vertices in the source clause count.
This includes the fixed rejection case. -/
theorem reduce_vertices_le (φ : CNF ℕ) :
    (reduce φ).vertices.length ≤ 1044 * φ.length ^ 2 + 546 * φ.length + 5028 := by
  unfold reduce
  dsimp only
  split_ifs with h
  · have hvars := CNF.length_vars_le_mul_length (fun c hc => (h c hc).le)
    have hn : (toExactThreeSAT φ).length = φ.length := by simp [toExactThreeSAT]
    have hm : (indexedFormula (toExactThreeSAT φ) h).length = φ.length := by
      simp [indexedFormula, hn]
    have hb := Layout.directedGraph_vertices_le (indexedFormula (toExactThreeSAT φ) h)
    rw [hm] at hb
    rw [hn] at hvars
    omega
  · have hb := Layout.directedGraph_vertices_le reject
    change _ ≤ 5028 at hb
    omega

/-- Arc counts remain linear in the directed output's vertex count. -/
theorem reduce_arcs_le (φ : CNF ℕ) :
    (reduce φ).edges.length ≤ 2 * (reduce φ).vertices.length := by
  unfold reduce
  dsimp only
  split_ifs <;> exact Layout.directedGraph_edges_le _

/-- The undirected graph also has a quadratic vertex and edge bound. -/
theorem split_reduce_size_le (φ : CNF ℕ) :
    (reduce φ).split.vertices.length + (reduce φ).split.edges.length ≤
      7 * (1044 * φ.length ^ 2 + 546 * φ.length + 5028) := by
  have hvertices := reduce_vertices_le φ
  have harcs := reduce_arcs_le φ
  rw [Graph.length_split_fst, Graph.length_split_snd]
  omega

private example : (reduce [[(1000, true), (1000, true)]]).split ∈ HamCycle := by
  apply (split_reduce_mem_iff _).2
  exact ⟨by decide, fun _ => true, by decide⟩

private example : reduce [[]] ∉ DirHamCycle := by
  rw [reduce_mem_iff]
  rintro ⟨_, σ, hσ⟩
  simp [CNF.eval, Clause.eval] at hσ

end Cslib.Complexity.Plesnik
