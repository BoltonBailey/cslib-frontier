/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Numbering
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Executing Plesník patches on numbered rows

Keep both slots at each vertex, including the stored destination of a disabled slot.
The finite XOR table appends eight rows and redirects the two named slots. Numeric
destinations computed this way use the numbering of the corresponding typed expansion.
A prefix invariant bounds the encoded slot table throughout a sequence of XOR rewrites.

## Main results

* `installXorRows_renumber` identifies one flat rewrite with its typed graph expansion.
* `installCrossRows_renumber` identifies the complete crossover rewrite.
* `runPatchRows_renumber` identifies a flat program with the corresponding typed expansion.
* `computableInPolyTime_runPatchRows` bounds execution on framed lists and binary vertex names.
-/

public section

namespace Cslib.Complexity.Plesnik.SlotGraph

open Turing.MultiTapeTM ComputableInPolyTime

/-- Both slots of a numbered vertex. Each carries its destination and enabled flag. -/
@[ext]
structure SlotRow where
  /-- The slot selected by `false`. -/
  basic : ℕ × Bool
  /-- The slot selected by `true`. -/
  alternate : ℕ × Bool

/-- Encode the basic slot then the alternate slot, framing the basic slot.
Each slot encodes a framed binary destination followed by its enabled bit. -/
enc_structure encSlotRow : SlotRow where
  basic : (encProd encNat encBool), alternate : (encProd encNat encBool)

/-- The framed list of slot rows, in vertex order. -/
abbrev encSlotRows : List SlotRow ↪ List Bool := encList encSlotRow

private def SlotRow.get (row : SlotRow) (s : Bool) : ℕ × Bool :=
  if s then row.alternate else row.basic

/-- Read the enabled destinations in basic-then-alternate slot order. -/
@[expose] def SlotRow.destinations (row : SlotRow) : List ℕ :=
  (if row.basic.2 then [row.basic.1] else []) ++
    (if row.alternate.2 then [row.alternate.1] else [])

/-- Discard the disabled slots of each numbered row in polynomial time. -/
theorem computableInPolyTime_destinations :
    ComputableInPolyTime (List.map SlotRow.destinations)
      encSlotRows (encList (encList encNat)) := by
  apply map
  unfold SlotRow.destinations
  polytime

private def rowAt (rows : List SlotRow) (port : Tag ℕ) : ℕ × Bool :=
  (rows.getD (min rows.length port.1) ⟨(0, false), (0, false)⟩).get port.2

private def rowOf {k : ℕ} (g : SlotGraph (Fin k)) (i : Fin k) : SlotRow :=
  ⟨((g.dest i false).val, g.enabled i false), ((g.dest i true).val, g.enabled i true)⟩

/-- Store both slots of a densely numbered graph in vertex order. -/
@[expose] def slotRows {k : ℕ} (g : SlotGraph (Fin k)) : List SlotRow :=
  (List.finRange k).map fun u => ⟨((g.dest u false).val, g.enabled u false),
    ((g.dest u true).val, g.enabled u true)⟩

@[simp] private theorem length_slotRows {k : ℕ} (g : SlotGraph (Fin k)) :
    (slotRows g).length = k := by simp [slotRows]

private theorem getElem_slotRows {k : ℕ} (g : SlotGraph (Fin k)) (u : Fin k) :
    (slotRows g)[u.val]'(by simp) = rowOf g u := by
  simp [slotRows, rowOf]

private theorem rowAt_slotRows {k : ℕ} (g : SlotGraph (Fin k)) (u : Fin k) (s : Bool) :
    rowAt (slotRows g) (u.val, s) = ((g.dest u s).val, g.enabled u s) := by
  have h : u.val < (slotRows g).length := by simp
  unfold rowAt
  rw [Nat.min_eq_right h.le, List.getD_eq_getElem _ _ h, getElem_slotRows g u]
  cases s <;> rfl

private def redirect (a b : Tag ℕ) (size u : ℕ) (s : Bool)
    (slot : ℕ × Bool) : ℕ × Bool :=
  (if u == a.1 && s == a.2 then size else if u == b.1 && s == b.2 then size + 7 else slot.1, slot.2)

private def xorRows (size a b : ℕ) : List SlotRow :=
  [⟨(size + 4, true), (size + 4, false)⟩,
    ⟨(size, true), (size + 2, true)⟩,
    ⟨(size + 6, true), (size + 6, false)⟩,
    ⟨(size + 2, true), (a, true)⟩,
    ⟨(size + 5, true), (b, true)⟩,
    ⟨(size + 1, true), (size + 1, false)⟩,
    ⟨(size + 5, true), (size + 7, true)⟩,
    ⟨(size + 3, true), (size + 3, false)⟩]

/-- Redirect two numbered slots and append the eight rows of the XOR gadget.
An out-of-range port reads a disabled slot with destination zero. -/
def installXorRows (rows : List SlotRow) (a b : Tag ℕ) : List SlotRow :=
  (rows.zipIdx.map fun (row, u) =>
    ⟨redirect a b rows.length u false row.basic, redirect a b rows.length u true row.alternate⟩) ++
      xorRows rows.length (rowAt rows a).1 (rowAt rows b).1

private theorem xorRows_at {k : ℕ} (g : SlotGraph (Fin k)) (a b : Tag (Fin k))
    (i : Fin 8) (s : Bool) :
    ((xorRows k (g.dest a.1 a.2).val (g.dest b.1 b.2).val)[i.val]'(by simp [xorRows])).get s =
      ((((Numbering.fin k).sum (Numbering.fin 8)).encode ((g.xor a b).dest (.inr i) s)).val,
        (g.xor a b).enabled (.inr i) s) := by
  fin_cases i <;> cases s <;> rfl

private theorem installXorRows_eq {k : ℕ} (g : SlotGraph (Fin k)) (a b : Tag (Fin k)) :
    installXorRows (slotRows g) (a.1.val, a.2) (b.1.val, b.2) =
      slotRows (((Numbering.fin k).sum (Numbering.fin 8)).renumber (g.xor a b)) := by
  let num := (Numbering.fin k).sum (Numbering.fin 8)
  let out := num.renumber (g.xor a b)
  have hlen : (installXorRows (slotRows g) (a.1.val, a.2) (b.1.val, b.2)).length = k + 8 := by
    simp [installXorRows, xorRows]
  refine List.ext_getElem (by rw [hlen, length_slotRows]; rfl) fun u hu hu' => ?_
  have hk : u < k + 8 := hlen ▸ hu
  rw [getElem_slotRows out ⟨u, hk⟩]
  simp only [installXorRows, rowAt_slotRows, length_slotRows]
  by_cases h : u < k
  · rw [List.getElem_append_left (by simpa using h)]
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, getElem_slotRows g ⟨u, h⟩]
    have hd : num.decode (⟨u, hk⟩ : Fin num.size) = .inl ⟨u, h⟩ :=
      Fin.addCases_left (motive := fun _ => Fin k ⊕ Fin 8) ⟨u, h⟩
    have samePort (t : Tag (Fin k)) (s : Bool) :
        (u == t.1.val && s == t.2) = true ↔ ((⟨u, h⟩, s) : Tag (Fin k)) = t := by
      rcases t with ⟨_, _⟩
      simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, Fin.ext_iff]
    refine SlotRow.ext ?_ ?_ <;>
      · simp only [rowOf, out, Numbering.renumber, hd, xor, redirect, encode, samePort]
        split_ifs <;> rfl
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
    simp only [List.length_map, List.length_zipIdx, length_slotRows]
    have hsub : u - k < 8 := by omega
    have huv : (⟨u, hk⟩ : Fin (k + 8)) = Fin.natAdd k ⟨u - k, hsub⟩ :=
      Fin.ext (by simp [Nat.add_sub_of_le (Nat.le_of_not_gt h)])
    have hd : num.decode (⟨u, hk⟩ : Fin num.size) = .inr ⟨u - k, hsub⟩ :=
      (congrArg num.decode huv).trans (Fin.addCases_right (motive := fun _ => Fin k ⊕ Fin 8) _)
    simp only [rowOf, out, Numbering.renumber, hd]
    exact SlotRow.ext (xorRows_at g a b ⟨u - k, hsub⟩ false) (xorRows_at g a b ⟨u - k, hsub⟩ true)

/-- The flat rewrite gives exactly the numbered table of the typed XOR expansion. -/
theorem installXorRows_renumber {V : Type} [DecidableEq V] (num : Numbering V)
    (g : SlotGraph V) (a b : Tag V) :
    installXorRows (slotRows (num.renumber g))
        ((num.encode a.1).val, a.2) ((num.encode b.1).val, b.2) =
      slotRows ((num.sum (Numbering.fin 8)).renumber (g.xor a b)) := by
  rw [num.renumber_xor]
  exact installXorRows_eq (num.renumber g) (num.encode a.1, a.2) (num.encode b.1, b.2)

/-- A pair of slots, each encoded by a framed binary vertex label and its slot bit. -/
abbrev encXorPorts : (Tag ℕ × Tag ℕ) ↪ List Bool :=
  encProd (encProd encNat encBool) (encProd encNat encBool)

/-- The single-XOR instruction adds exactly eight numbered rows. -/
theorem length_installXorRows (rows : List SlotRow) (a b : Tag ℕ) :
    (installXorRows rows a b).length = rows.length + 8 := by
  simp [installXorRows, xorRows]

/-- Every stored slot destination is an index in the table, including disabled slots. -/
def SlotsInBounds (rows : List SlotRow) : Prop :=
  ∀ row ∈ rows, row.basic.1 < rows.length ∧ row.alternate.1 < rows.length

/-- The slot table of a graph numbered by a finite ordinal has in-range destinations. -/
theorem slotRows_inBounds {k : ℕ} (g : SlotGraph (Fin k)) : SlotsInBounds (slotRows g) := by
  intro row hr
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr
  simpa only [length_slotRows] using And.intro (g.dest u false).isLt (g.dest u true).isLt

private theorem rowAt_lt_of_inBounds {rows : List SlotRow} (h : SlotsInBounds rows) (r : Tag ℕ) :
    (rowAt rows r).1 < rows.length + 8 := by
  unfold rowAt
  by_cases hi : min rows.length r.1 < rows.length
  · rw [List.getD_eq_getElem _ _ hi]
    obtain ⟨hl, hr⟩ := h _ (List.getElem_mem hi)
    cases r.2 <;> simp [SlotRow.get] <;> omega
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    cases r.2 <;> simp [SlotRow.get]

/-- The XOR rewrite preserves destination bounds, including on out-of-range port requests. -/
theorem installXorRows_inBounds {rows : List SlotRow} (h : SlotsInBounds rows) (a b : Tag ℕ) :
    SlotsInBounds (installXorRows rows a b) := by
  have ha := rowAt_lt_of_inBounds h a
  have hb := rowAt_lt_of_inBounds h b
  intro row hr
  rw [length_installXorRows]
  rcases List.mem_append.mp hr with he | hn
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    simp only [List.length_map, List.length_zipIdx] at hi
    obtain ⟨hl, hr⟩ := h _ (List.getElem_mem hi)
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, redirect]
    constructor <;> split_ifs <;> omega
  · simp only [xorRows, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      constructor <;> dsimp only <;> omega

/-- In-range tables have a uniform quadratic bound on their encoded length in the row count. -/
theorem length_encSlotRows_le {rows : List SlotRow} (h : SlotsInBounds rows) :
    (encSlotRows rows).length ≤ 15 * (rows.length + 1) ^ 2 := by
  have perRow (row : SlotRow) (hr : row ∈ rows) :
      (encSlotRow row).length ≤ 6 * rows.length + 7 := by
    obtain ⟨hb, ha⟩ := h row hr
    have hl := length_encNat_le_self row.basic.1
    have hr := length_encNat_le_self row.alternate.1
    simp only [encSlotRow_apply, length_encProd, encBool_apply, List.length_singleton]
    omega
  calc
    _ ≤ rows.length * (2 * (6 * rows.length + 7) + 1) := length_encList_le _ _ perRow
    _ ≤ (rows.length + 1) * (15 * (rows.length + 1)) :=
      Nat.mul_le_mul (Nat.le_succ _) (by omega)
    _ = _ := by simp [pow_two, Nat.mul_left_comm]

private theorem zipIdx_binary {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun rows : List α => rows.zipIdx)
      (encList enc) (encList (encProd enc encNat)) :=
  ((map ((fst enc encUnary).prod (unary_to_binary.comp (snd enc encUnary)))).comp
    (zipIdx enc)).of_enc_eq fun _ => by simp

/-- Apply one XOR rewrite in polynomial time on a framed slot table with binary names. -/
theorem computableInPolyTime_installXorRows :
    ComputableInPolyTime (fun p : List SlotRow × (Tag ℕ × Tag ℕ) =>
      installXorRows p.1 p.2.1 p.2.2) (encProd encSlotRows encXorPorts) encSlotRows := by
  have read : ComputableInPolyTime (fun p : List SlotRow × Tag ℕ => rowAt p.1 p.2)
      (encProd encSlotRows (encProd encNat encBool)) (encProd encNat encBool) := by
    unfold rowAt SlotRow.get
    polytime
  let input := encProd (encProd encSlotRows encXorPorts) (encProd encSlotRow encNat)
  have size : ComputableInPolyTime
      (fun p : (List SlotRow × (Tag ℕ × Tag ℕ)) × (SlotRow × ℕ) => p.1.1.length)
      input encNat := unary_to_binary.comp (by polytime)
  let edit (p : List SlotRow × (Tag ℕ × Tag ℕ)) (z : SlotRow × ℕ) : SlotRow :=
    ⟨redirect p.2.1 p.2.2 p.1.length z.2 false z.1.basic,
      redirect p.2.1 p.2.2 p.1.length z.2 true z.1.alternate⟩
  have step : ComputableInPolyTime (fun p => edit p.1 p.2) input encSlotRow := by
    unfold edit redirect
    apply encSlotRow_mk_polyTime <;> polytime
  have hedit := mapWithInput (f := edit)
    ((zipIdx_binary encSlotRow).comp (fst encSlotRows encXorPorts)) step
  have hadd : ComputableInPolyTime (fun p : List SlotRow × (Tag ℕ × Tag ℕ) =>
      xorRows p.1.length (rowAt p.1 p.2.1).1 (rowAt p.1 p.2.2).1)
      (encProd encSlotRows encXorPorts) encSlotRows := by
    unfold xorRows
    polytime
  exact (listAppend encSlotRow).comp (hedit.prod hadd)

/-- Apply a sequence of numbered XOR links, retaining the labels of old vertices. -/
def wireRows (rows : List SlotRow) (links : List (Coupling ℕ)) : List SlotRow :=
  links.foldl (fun acc p => installXorRows acc p.1 p.2) rows

/-- Numbering the result of a typed XOR sequence gives the same rows as the flat fold. -/
theorem wireRows_renumber {V : Type} [DecidableEq V] (num : Numbering V) (g : SlotGraph V)
    (count : ℕ) (link : Fin count → Coupling V) :
    let port := Prod.map (fun v => (num.encode v).val) (id : Bool → Bool)
    wireRows (slotRows (num.renumber g))
        ((List.finRange count).map fun i => Prod.map port port (link i)) =
      slotRows ((num.expandedNumbering count).renumber (wireAll g count link)) := by
  dsimp only [Prod.map, id_eq]
  match count with
  | 0 => rfl
  | count + 1 =>
    simp only [wireRows, List.finRange_succ, List.map_cons, List.map_map, List.foldl_cons,
      Numbering.expandedNumbering, wireAll]
    rw [installXorRows_renumber]
    exact wireRows_renumber (num.sum (Numbering.fin 8)) (g.xor (link 0).1 (link 0).2)
      count (fun i => liftPair (link i.succ))

private def rungNames (n : ℕ) : List ℕ := [n, n + 5, n + 2, n + 7]

private def redirectRung (row : SlotRow) (size rank : ℕ) : SlotRow :=
  if rank < 4 then
    ⟨(size + 2 * rank, row.basic.2), (size + 2 * rank, row.alternate.2)⟩
  else row

private def rungPair (rows : List SlotRow) (source rank : ℕ) : List SlotRow :=
  let next := rows.length + 2 * rank + 1
  let dst := (rowAt rows (source, false)).1
  [⟨(next, true), (next, true)⟩, ⟨(dst, true), (dst, false)⟩]

-- The last eight rows are the XOR whose four rungs receive a pair of relays.
private def insertRungRows (rows : List SlotRow) : List SlotRow :=
  let homes := rungNames (rows.length - 8)
  (rows.zipIdx.map fun (row, u) => redirectRung row rows.length (homes.idxOf u)) ++
    (homes.zipIdx.flatMap fun (u, rank) => rungPair rows u rank)

private theorem computableInPolyTime_insertRungRows :
    ComputableInPolyTime insertRungRows encSlotRows encSlotRows := by
  have size : ComputableInPolyTime (fun rows : List SlotRow => rows.length) encSlotRows encNat :=
    unary_to_binary.comp (by polytime)
  have names : ComputableInPolyTime (fun rows : List SlotRow => rungNames (rows.length - 8))
      encSlotRows (encList encNat) := by
    unfold rungNames
    polytime
  let editInput := encProd encSlotRows (encProd encSlotRow encNat)
  let index (p : List SlotRow × (SlotRow × ℕ)) := (rungNames (p.1.length - 8)).idxOf p.2.2
  have rank : ComputableInPolyTime index editInput encNat :=
    unary_to_binary.comp (idxOfWithInput
      (names.comp (fst encSlotRows (encProd encSlotRow encNat)))
      ((snd encSlotRow encNat).comp (snd encSlotRows (encProd encSlotRow encNat))))
  have target := binary_add' (size.comp (fst encSlotRows (encProd encSlotRow encNat)))
    (binary_mul' (const 2) rank)
  let edit (rows : List SlotRow) (z : SlotRow × ℕ) :=
    redirectRung z.1 rows.length (index (rows, z))
  have rewrite : ComputableInPolyTime (fun p => edit p.1 p.2) editInput encSlotRow := by
    have yes : ComputableInPolyTime (fun p : List SlotRow × (SlotRow × ℕ) =>
        (⟨(p.1.length + 2 * index p, p.2.1.basic.2),
          (p.1.length + 2 * index p, p.2.1.alternate.2)⟩ : SlotRow)) editInput encSlotRow :=
      encSlotRow_mk_polyTime (target.prod (by polytime)) (target.prod (by polytime))
    refine ((binary_lt' rank (const 4)).ite yes
      ((fst encSlotRow encNat).comp (snd encSlotRows (encProd encSlotRow encNat)))).of_enc_eq ?_
    rintro ⟨_, _, _⟩
    simp only [edit, redirectRung, Function.comp_apply, decide_eq_true_eq]
  have read : ComputableInPolyTime (fun p : List SlotRow × ℕ => (rowAt p.1 (p.2, false)).1)
      (encProd encSlotRows encNat) encNat := by
    unfold rowAt SlotRow.get
    polytime
  have add : ComputableInPolyTime (fun p : List SlotRow × (ℕ × ℕ) => rungPair p.1 p.2.1 p.2.2)
      (encProd encSlotRows (encProd encNat encNat)) encSlotRows := by
    have dst := read.comp ((fst encSlotRows (encProd encNat encNat)).prod
      ((fst encNat encNat).comp (snd encSlotRows (encProd encNat encNat))))
    have next := binary_add' (binary_add' (size.comp (fst encSlotRows (encProd encNat encNat)))
      (binary_mul' (const 2) ((snd encNat encNat).comp (snd encSlotRows (encProd encNat encNat)))))
      (const 1)
    exact (cons encSlotRow).comp
      ((encSlotRow_mk_polyTime (next.prod (const true)) (next.prod (const true))).prod
        ((cons encSlotRow).comp
          ((encSlotRow_mk_polyTime (dst.prod (const true)) (dst.prod (const false))).prod
            (const []))))
  exact (listAppend encSlotRow).comp
    ((mapWithInput (f := edit) (zipIdx_binary encSlotRow) rewrite).prod
      (flatMapWithInput (f := fun rows (z : ℕ × ℕ) => rungPair rows z.1 z.2)
        ((zipIdx_binary encNat).comp names) add))

private theorem length_rungRows (rows : List SlotRow) :
    (insertRungRows rows).length = rows.length + 8 := by
  simp [insertRungRows, rungNames, rungPair]

private theorem insertRungRows_inBounds {rows : List SlotRow} (h : SlotsInBounds rows) :
    SlotsInBounds (insertRungRows rows) := by
  intro row hr
  rw [length_rungRows]
  rcases List.mem_append.mp hr with hhead | htail
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hhead
    simp only [List.length_map, List.length_zipIdx] at hi
    obtain ⟨hb, ha⟩ := h _ (List.getElem_mem hi)
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, redirectRung]
    split <;> constructor <;> (try dsimp only) <;> omega
  · let n := rows.length - 8
    change row ∈ rungPair rows n 0 ++ rungPair rows (n + 5) 1 ++
      (rungPair rows (n + 2) 2 ++ rungPair rows (n + 7) 3) at htail
    simp only [List.mem_append, rungPair, List.mem_cons, List.not_mem_nil, or_false] at htail
    rcases htail with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) | (rfl | rfl)
    all_goals first
      | exact ⟨rowAt_lt_of_inBounds h _, rowAt_lt_of_inBounds h _⟩
      | constructor <;> dsimp only <;> omega

private theorem rungNames_idxOf_lt {n u : ℕ} (h : u < n) :
    (rungNames n).idxOf u = 4 := by
  simp [rungNames, show n ≠ u by omega, show n + 5 ≠ u by omega,
    show n + 2 ≠ u by omega, show n + 7 ≠ u by omega]

private theorem rungNames_idxOf_rung (n : ℕ) (i : Fin 8) :
    (rungNames n).idxOf (n + i.val) = ((rung? i).map Fin.val).getD 4 := by
  fin_cases i <;> simp [rungNames, rung?]

private theorem insertRungRows_prefix {V : Type} (num : Numbering V)
    (g : SlotGraph (Sum V (Fin 8))) (i : Fin (num.size + 8)) :
    let old : SlotGraph (Fin (num.size + 8)) := (num.sum (Numbering.fin 8)).renumber g
    let new : SlotGraph (Fin (num.size + 8 + 8)) :=
      ((num.sum (Numbering.fin 8)).sum Numbering.fourPairs).renumber (addRelays g (rungSites V))
    redirectRung (rowOf old i) (num.size + 8) ((rungNames num.size).idxOf i.val) =
      rowOf new (i.castAdd 8) := by
  let old : SlotGraph (Fin (num.size + 8)) := (num.sum (Numbering.fin 8)).renumber g
  let new : SlotGraph (Fin (num.size + 8 + 8)) :=
    ((num.sum (Numbering.fin 8)).sum Numbering.fourPairs).renumber (addRelays g (rungSites V))
  refine Fin.addCases (motive := fun u =>
    redirectRung (rowOf old u) (num.size + 8) ((rungNames num.size).idxOf u.val) =
      rowOf new (u.castAdd 8)) (fun u => ?_) (fun u => ?_) i
  · change redirectRung (rowOf old (u.castAdd 8)) _ ((rungNames num.size).idxOf u.val) = _
    rw [rungNames_idxOf_lt u.isLt]
    simp [redirectRung, rowOf, old, new, Numbering.renumber, Numbering.sum, Numbering.fin,
      Numbering.fourPairs, addRelays, rungSites]
  · change redirectRung (rowOf old (Fin.natAdd num.size u)) _
      ((rungNames num.size).idxOf (num.size + u.val)) = _
    rw [rungNames_idxOf_rung]
    cases hu : rung? u <;>
      simp [redirectRung, rowOf, old, new, Numbering.renumber, Numbering.sum, Numbering.fin,
        Numbering.fourPairs, addRelays, rungSites, hu]

private theorem insertRungRows_suffix {V : Type} (num : Numbering V)
    (g : SlotGraph (Sum V (Fin 8))) (i : Fin 8) :
    let old : SlotGraph (Fin (num.size + 8)) := (num.sum (Numbering.fin 8)).renumber g
    let new : SlotGraph (Fin (num.size + 8 + 8)) :=
      ((num.sum (Numbering.fin 8)).sum Numbering.fourPairs).renumber (addRelays g (rungSites V))
    let tail := (rungNames num.size).zipIdx.flatMap fun (u, rank) => rungPair (slotRows old) u rank
    tail[i.val]'(by simp [tail, rungNames, rungPair]) =
      rowOf new (Fin.natAdd (num.size + 8) i) := by
  intro old new tail
  have source (j : Fin 4) :
      (rowAt (slotRows old) (num.size + (rung j).val, false)).1 =
        ((num.sum (Numbering.fin 8)).encode (g.dest (.inr (rung j)) false)).val := by
    simpa only [old, Numbering.renumber, Numbering.sum, Numbering.fin, Fin.val_natAdd,
      Fin.addCases_right, id_eq] using
      congrArg Prod.fst (rowAt_slotRows old (Fin.natAdd num.size (rung j)) false)
  have h0 : (rowAt (slotRows old) (num.size, false)).1 = _ :=
    (congrArg (fun x => (rowAt (slotRows old) (x, false)).1) (Nat.add_zero _)).symm.trans (source 0)
  have h1 : (rowAt (slotRows old) (num.size + 5, false)).1 = _ := source 1
  have h2 : (rowAt (slotRows old) (num.size + 2, false)).1 = _ := source 2
  have h3 : (rowAt (slotRows old) (num.size + 7, false)).1 = _ := source 3
  fin_cases i <;>
    simp [tail, rungNames, rungPair, rowOf, new, Numbering.renumber, Numbering.sum, Numbering.fin,
      Numbering.fourPairs, addRelays, rungSites, rung, h0, h1, h2, h3]

private theorem insertRungRows_renumber {V : Type} (num : Numbering V)
    (g : SlotGraph (Sum V (Fin 8))) :
    insertRungRows (slotRows ((num.sum (Numbering.fin 8)).renumber g)) =
      slotRows (((num.sum (Numbering.fin 8)).sum Numbering.fourPairs).renumber
        (addRelays g (rungSites V))) := by
  let old : SlotGraph (Fin (num.size + 8)) := (num.sum (Numbering.fin 8)).renumber g
  let new : SlotGraph (Fin (num.size + 8 + 8)) :=
    ((num.sum (Numbering.fin 8)).sum Numbering.fourPairs).renumber (addRelays g (rungSites V))
  change insertRungRows (slotRows old) = slotRows new
  refine List.ext_getElem (by simp [length_rungRows]) fun u _ hv => ?_
  have hnew : u < num.size + 8 + 8 := (length_slotRows new) ▸ hv
  rw [getElem_slotRows new ⟨u, hnew⟩]
  simp only [insertRungRows, length_slotRows, Nat.add_sub_cancel]
  by_cases h : u < num.size + 8
  · rw [List.getElem_append_left (by simpa using h)]
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, getElem_slotRows old ⟨u, h⟩]
    exact insertRungRows_prefix num g ⟨u, h⟩
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
    simp only [List.length_map, List.length_zipIdx, length_slotRows]
    have hi : u - (num.size + 8) < 8 := by omega
    have heq : (⟨u, hnew⟩ : Fin (num.size + 8 + 8)) = Fin.natAdd (num.size + 8) ⟨_, hi⟩ :=
      Fin.ext (by simp [Nat.add_sub_of_le (Nat.le_of_not_gt h)])
    rw [heq]
    exact insertRungRows_suffix num g ⟨_, hi⟩

private def crossingTail (size : ℕ) (across : Coupling ℕ) : List (Coupling ℕ) :=
  let relay := size + 8
  [(across.1, (relay, true)), ((relay, false), (relay + 2, true)),
    ((relay + 2, false), (relay + 4, true)), ((relay + 4, false), (relay + 6, true)),
    ((relay + 6, false), across.2)]

private theorem crossingTail_eq {V : Type} (num : Numbering V) (across : Coupling V) :
    let numbering := (num.sum (Numbering.fin 8)).sum Numbering.fourPairs
    crossingTail num.size
        (((num.encode across.1.1).val, across.1.2),
          ((num.encode across.2.1).val, across.2.2)) =
      (List.finRange 5).map (fun i =>
        (((numbering.encode (mini across i).1.1).val, (mini across i).1.2),
          ((numbering.encode (mini across i).2.1).val, (mini across i).2.2))) := by
  rfl

/-- Execute the vertical XOR, insert its rung relays and then apply the five horizontal XORs. -/
def installCrossRows (rows : List SlotRow) (vertical across : Coupling ℕ) : List SlotRow :=
  wireRows (insertRungRows (installXorRows rows vertical.1 vertical.2))
    (crossingTail rows.length across)

/-- The two couplings in a crossing, encoded as the vertical ports and then the across ports.
Each coupling lists its first port before its second, with binary vertices and one-bit slot tags. -/
abbrev encCrossPorts : Coupling ℕ × Coupling ℕ ↪ List Bool := encProd encXorPorts encXorPorts

/-- Apply a full crossing rewrite in polynomial time. -/
theorem computableInPolyTime_installCrossRows :
    ComputableInPolyTime (fun p : List SlotRow × (Coupling ℕ × Coupling ℕ) =>
      installCrossRows p.1 p.2.1 p.2.2) (encProd encSlotRows encCrossPorts) encSlotRows := by
  let input := encProd encSlotRows encCrossPorts
  have seed := computableInPolyTime_insertRungRows.comp
    (computableInPolyTime_installXorRows.comp
      ((fst encSlotRows encCrossPorts).prod
        ((fst encXorPorts encXorPorts).comp (snd encSlotRows encCrossPorts))))
  have relay := binary_add' (unary_to_binary.comp (show ComputableInPolyTime
      (fun p : List SlotRow × (Coupling ℕ × Coupling ℕ) => p.1.length) input encUnary by polytime))
    (const 8)
  let tag (j : ℕ) (s : Bool) := (binary_add' relay (const j)).prod (const (encOut := encBool) s)
  have across := (snd encXorPorts encXorPorts).comp (snd encSlotRows encCrossPorts)
  let step {r : _ → List SlotRow} {p q : _ → Tag ℕ}
      (hr : ComputableInPolyTime r input encSlotRows)
      (hp : ComputableInPolyTime p input (encProd encNat encBool))
      (hq : ComputableInPolyTime q input (encProd encNat encBool)) :=
    computableInPolyTime_installXorRows.comp (hr.prod (hp.prod hq))
  exact step (step (step (step (step seed across.fst' (tag 0 true))
    (tag 0 false) (tag 2 true)) (tag 2 false) (tag 4 true))
    (tag 4 false) (tag 6 true)) (tag 6 false) across.snd'

/-- The flat crossing rewrite agrees with the numbered graph of the typed crossing. -/
theorem installCrossRows_renumber {V : Type} [DecidableEq V] (num : Numbering V)
    (g : SlotGraph V) (vertical across : Coupling V) :
    let op := Patch.crossing vertical across
    let port := Prod.map (fun v => (num.encode v).val) (id : Bool → Bool)
    installCrossRows (slotRows (num.renumber g))
        (Prod.map port port vertical) (Prod.map port port across) =
      slotRows ((Numbering.installNumbering g num op).renumber (install g op).graph) := by
  dsimp only [Prod.map, id_eq]
  unfold installCrossRows
  rw [installXorRows_renumber, insertRungRows_renumber, length_slotRows, crossingTail_eq]
  exact wireRows_renumber _ _ _ (mini across)

private theorem wireRows_length (rows : List SlotRow) (links : List (Coupling ℕ)) :
    (wireRows rows links).length = rows.length + 8 * links.length := by
  induction links generalizing rows with
  | nil => simp [wireRows]
  | cons link links ih =>
    simp only [wireRows, List.foldl_cons] at ih ⊢
    rw [ih, length_installXorRows, List.length_cons]
    omega

private theorem wireRows_inBounds {rows : List SlotRow} (h : SlotsInBounds rows)
    (links : List (Coupling ℕ)) : SlotsInBounds (wireRows rows links) := by
  induction links generalizing rows with
  | nil => exact h
  | cons _ _ ih => exact ih (installXorRows_inBounds h _ _)

private def patchCode : Patch ℕ ≃ Coupling ℕ ⊕ (Coupling ℕ × Coupling ℕ) where
  toFun
    | .single a => .inl a
    | .crossing a b => .inr (a, b)
  invFun
    | .inl a => .single a
    | .inr (a, b) => .crossing a b
  left_inv := by intro op; cases op <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

/-- A single XOR uses tag zero and one encoded coupling. A crossing uses tag one
and the vertical and across couplings, with binary names throughout. -/
def encPatch : Patch ℕ ↪ List Bool := encOfEquiv patchCode (encSum encXorPorts encCrossPorts)

/-- Encode a single numbered XOR instruction in polynomial time. -/
theorem computableInPolyTime_patchSingle :
    ComputableInPolyTime (Patch.single (V := ℕ)) encXorPorts encPatch :=
  (sumInl encXorPorts encCrossPorts).of_enc_eq (fun _ => rfl)

/-- Encode a numbered crossing instruction in polynomial time. -/
theorem computableInPolyTime_patchCrossing :
    ComputableInPolyTime (fun p : Coupling ℕ × Coupling ℕ => Patch.crossing p.1 p.2)
      encCrossPorts encPatch :=
  (sumInr encXorPorts encCrossPorts).of_enc_eq (fun _ => rfl)

private def stepRows (rows : List SlotRow) : Patch ℕ → List SlotRow
  | .single a => installXorRows rows a.1 a.2
  | .crossing a b => installCrossRows rows a b

private theorem rows_length (rows : List SlotRow) (op : Patch ℕ) :
    (stepRows rows op).length = rows.length + Numbering.added op := by
  cases op with
  | single a => exact length_installXorRows rows a.1 a.2
  | crossing a b =>
    simp only [stepRows, installCrossRows, wireRows_length, length_rungRows,
      length_installXorRows, crossingTail, List.length_cons, List.length_nil, Numbering.added]

private theorem stepRows_inBounds {rows : List SlotRow} (h : SlotsInBounds rows) (op : Patch ℕ) :
    SlotsInBounds (stepRows rows op) := by
  cases op with
  | single a => exact installXorRows_inBounds h a.1 a.2
  | crossing a _ => exact wireRows_inBounds (insertRungRows_inBounds
      (installXorRows_inBounds h a.1 a.2)) _

private theorem computableInPolyTime_stepRows :
    ComputableInPolyTime (fun p : List SlotRow × Patch ℕ => stepRows p.1 p.2)
      (encProd encSlotRows encPatch) encSlotRows := by
  have step := sumElimSnd (left := fun rows (a : Coupling ℕ) => installXorRows rows a.1 a.2)
    (right := fun rows (p : Coupling ℕ × Coupling ℕ) => installCrossRows rows p.1 p.2)
    computableInPolyTime_installXorRows computableInPolyTime_installCrossRows
  refine (step.comp (ComputableInPolyTime.of_eq (f := fun p : List SlotRow × Patch ℕ =>
    (p.1, patchCode p.2)) (fun _ => rfl))).of_enc_eq ?_
  rintro ⟨_, op⟩
  cases op <;> simp only [Function.comp_apply, patchCode, Equiv.coe_fn_mk,
    Sum.elim_inl, Sum.elim_inr, stepRows]

/-- Execute the numbered Plesník instructions in order. Their ports are fixed by the initial
numbering, and every new vertex is appended to the slot table. -/
def runPatchRows (rows : List SlotRow) (ops : List (Patch ℕ)) : List SlotRow :=
  ops.foldl stepRows rows

/-- A polynomial-time source of in-range rows and instructions can execute the numbered program.
Each instruction appends at most 56 rows and keeps all destinations in range. -/
theorem computableInPolyTime_runPatchRows {γ : Type} {enc : γ ↪ List Bool}
    {seed : γ → List SlotRow} {ops : γ → List (Patch ℕ)}
    (hseed : ComputableInPolyTime seed enc encSlotRows)
    (hops : ComputableInPolyTime ops enc (encList encPatch))
    (hvalid : ∀ x, SlotsInBounds (seed x)) :
    ComputableInPolyTime (fun x => runPatchRows (seed x) (ops x)) enc encSlotRows := by
  let bound (x : γ) := (encSlotRows (seed x)).length + 56 * (encList encPatch (ops x)).length + 1
  have hbound : PolyBounded (fun x => (enc x).length) bound :=
    (hseed.polyBounded_length.add ((PolyBounded.const 56).mul hops.polyBounded_length)).add
      (.const 1)
  refine (foldl_spec hops hseed computableInPolyTime_stepRows
    (fun x done rows => SlotsInBounds rows ∧ rows.length ≤ (seed x).length + 56 * done.length)
    (fun x => ⟨hvalid x, by simp⟩) ?_ ((PolyBounded.const 15).mul (hbound.pow 2)) ?_).1
  · intro x done rows op _ h
    refine ⟨stepRows_inBounds h.1 op, ?_⟩
    rw [rows_length, List.length_append, List.length_singleton]
    have hadded : Numbering.added op ≤ 56 := by cases op <;> simp [Numbering.added]
    omega
  · intro x done rows hd h
    refine (length_encSlotRows_le h.1).trans
      (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left ?_ 2))
    have hs := length_le_length_encList encSlotRow (seed x)
    have hl := hd.length_le.trans (length_le_length_encList encPatch (ops x))
    dsimp only [bound, encSlotRows]
    omega

/-- Running the flat program yields the table of the consecutively numbered typed expansion. -/
theorem runPatchRows_renumber {V W : Type} [DecidableEq W] (num : Numbering W)
    (g : SlotGraph W) (loc : V → W) (ops : List (Patch V)) :
    runPatchRows (slotRows (num.renumber g))
        (ops.map (Patch.map fun v => (num.encode (loc v)).val)) =
      slotRows ((Numbering.program g loc num ops).renumber (patchProgram g loc ops).graph) := by
  match ops with
  | [] => rfl
  | op :: ops =>
    let step := install g (op.map loc)
    let next := Numbering.installNumbering g num (op.map loc)
    let _ := step.decEq
    have head : stepRows (slotRows (num.renumber g))
        (op.map fun v => (num.encode (loc v)).val) =
        slotRows (next.renumber step.graph) := by
      cases op with
      | single a => exact installXorRows_renumber num g (loc a.1.1, a.1.2) (loc a.2.1, a.2.2)
      | crossing a b =>
        exact installCrossRows_renumber num g
          ((loc a.1.1, a.1.2), (loc a.2.1, a.2.2)) ((loc b.1.1, b.1.2), (loc b.2.1, b.2.2))
    have keep : (fun v => (next.encode (step.original (loc v))).val) =
        (fun v => (num.encode (loc v)).val) :=
      funext fun v => Numbering.program_old_val g loc num [op] (loc v)
    simp only [runPatchRows, List.map_cons, List.foldl_cons, head]
    rw [← keep]
    exact runPatchRows_renumber next step.graph (step.original ∘ loc) ops

-- The two slots of a shared source are redirected independently, preserving their flags.
private example :
    ((installXorRows [⟨(0, true), (0, false)⟩] (0, false) (0, true)).head?.map
      SlotRow.destinations) = some [1] := by decide +kernel

end Cslib.Complexity.Plesnik.SlotGraph
