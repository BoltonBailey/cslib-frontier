/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Routed

/-!
# Distinct and enabled ports of the routed patches

Two occurrence lanes in the same crossing name distinct original slots.
Every original port stays enabled through the preceding patches. These facts
let the local tile correspondence apply to every instruction of the routed program.
Literal bypass slots and relay slots are each replaced at most once across that program.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open SlotGraph

variable {n : ℕ}

private theorem relayId_eq {F : Formula n} {j k : Fin (columns F)} {a b : Occurrence F}
    (eq : relayId F j a = relayId F k b) : j = k ∧ a = b := by
  have h := congrArg (fun i : Fin (relayNames F).length => (relayNames F)[i.val]) eq
  rw [relay_lookup, relay_lookup] at h
  exact Prod.mk.inj h

private theorem relayId_injective (F : Formula n) (j : Fin (columns F)) :
    Function.Injective (relayId F j) :=
  fun _ _ eq => (relayId_eq eq).2

private theorem prior_injective (F : Formula n) (j : Fin (columns F)) :
    Function.Injective (prior F j) := by
  intro a b eq
  by_cases hj : j.val = 0
  · simpa [prior, hj, Prod.ext_iff] using eq
  · have hpre : j.val - 1 < columns F := by have := j.isLt; omega
    exact relayId_injective F ⟨j.val - 1, hpre⟩ (by simpa [prior, hj] using eq)

/-- The routed instructions have distinct slot tags across all their ports. -/
theorem routedProgram_ports_nodup (F : Formula n) {op : Patch (Name F)}
    (hop : op ∈ routedProgram F) : op.ports.Nodup := by
  cases op with
  | single a =>
    have dif : a.1 ≠ a.2 := routed_valid F _ hop
    simpa [Patch.ports] using dif
  | crossing _ _ =>
    simp only [routedProgram, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton,
      reduceCtorEq, and_false, exists_false, or_false] at hop
    obtain ⟨j, _, hj⟩ := hop
    obtain ⟨piece, hp, eq⟩ := List.mem_map.mp hj
    rcases piece with _ | ⟨a, b⟩
    · cases eq
    · rw [← eq]
      have all : ((columnPieces ((scheduleLayers F)[j.val]?.getD [])
          (orderAt F j.val)).flatMap ColumnPiece.before).Nodup :=
        (columnPieces_before _ _).symm ▸ orderAt_nodup F j.val
      have hab : a ≠ b := by simpa [ColumnPiece.before] using (List.nodup_flatMap.mp all).1 _ hp
      have ha : prior F j a ≠ prior F j b := fun e => hab (prior_injective F j e)
      have hb : relayId F j a ≠ relayId F j b := fun e => hab (relayId_injective F j e)
      cases (j.val % 2 == 0) <;> simp [pieceOp, spanLink, Patch.ports, List.nodup_cons, ha, hb]

/-- The ports of a routed instruction are distinct and enabled when mapped into the
current installation state. The preceding patches can be any list on the same host. -/
theorem routedProgram_relocated_ports (F : Formula n) (before : List (Patch (Name F)))
    {op : Patch (Name F)} (hop : op ∈ routedProgram F) :
    let g := Base.base F.length (relayNames F).length n
    let out := patchProgram g Base.vertex before
    let relocated := op.map (out.original ∘ Base.vertex)
    Function.Injective relocated.port ∧
      ∀ i, out.graph.enabled (relocated.port i).1 (relocated.port i).2 = true := by
  let g := Base.base F.length (relayNames F).length n
  let out := patchProgram g Base.vertex before
  let f := out.original ∘ Base.vertex
  have hf : Function.Injective f := fun _ _ eq => Base.vertex_inj (out.injective eq)
  have nd : (op.map f).ports.Nodup := by
    rw [Patch.ports_map]
    exact (routedProgram_ports_nodup F hop).map fun _ _ eq =>
      Prod.ext (hf (congrArg Prod.fst eq)) (congrArg (Prod.snd : Tag out.Vertex → Bool) eq)
  refine ⟨fun _ _ eq => Fin.ext (nd.getElem_inj_iff.mp eq), fun i => ?_⟩
  have hi : (op.map f).port i ∈ (op.map f).ports := List.getElem_mem i.isLt
  rw [Patch.ports_map] at hi
  obtain ⟨t, _, eq⟩ := List.mem_map.mp hi
  rw [← eq]
  exact (patchProgram_enabled g Base.vertex before (Base.vertex t.1) t.2).trans
    (Base.branch_enabled _ _)

private def slabPorts (F : Formula n) (j : Fin (columns F)) : List (Tag (Name F)) :=
  (slabOps (j.val % 2 == 0) (spanLink F j) ((scheduleLayers F)[j.val]?.getD [])
    (orderAt F j.val)).flatMap Patch.ports

private def fanPorts (F : Formula n) : List (Tag (Name F)) :=
  ((grouped F).reverse.map (fun o => Patch.single (fanLink F o))).flatMap Patch.ports

private theorem slabPorts_nodup (F : Formula n) (j : Fin (columns F)) :
    (slabPorts F j).Nodup := by
  refine (slabOps_ports_perm _ _ _ _).nodup_iff.mpr <|
    List.nodup_flatMap.mpr ⟨fun _ _ => by simp [spanLink],
      (orderAt_nodup F j.val).imp fun distinct t left right => ?_⟩
  simp only [spanLink, List.mem_cons, List.not_mem_nil, or_false] at left right
  rcases left with left | left <;> rcases right with right | right
  · exact distinct (prior_injective F j (congrArg Prod.fst (left.symm.trans right)))
  · exact Bool.false_ne_true (congrArg Prod.snd (left.symm.trans right))
  · exact Bool.false_ne_true (congrArg Prod.snd (right.symm.trans left))
  · exact distinct (relayId_injective F j (Base.Branch.relay.inj
      (congrArg Prod.fst (left.symm.trans right))))

private theorem column_port_count_le_one (F : Formula n) (tag : Tag (Name F)) (owner : ℕ)
    (columnUse : ∀ j : Fin (columns F), j.val ≠ owner → tag ∉ slabPorts F j) :
    ((List.finRange (columns F)).flatMap (slabPorts F)).count tag ≤ 1 := by
  suffices ∀ (js : List (Fin (columns F))), js.Nodup →
      (js.flatMap (slabPorts F)).count tag ≤ 1 from this _ (List.nodup_finRange _)
  intro js nd
  induction js with
  | nil => simp
  | cons j rest ih =>
    obtain ⟨fresh, tailNodup⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.count_append]
    by_cases owns : j.val = owner
    · have avoid : tag ∉ rest.flatMap (slabPorts F) := fun mem => by
        obtain ⟨k, hk, uses⟩ := List.mem_flatMap.mp mem
        exact columnUse k (fun same => fresh (Fin.ext (owns.trans same.symm) ▸ hk)) uses
      rw [List.count_eq_zero.mpr avoid, Nat.add_zero]
      exact List.nodup_iff_count_le_one.mp (slabPorts_nodup F j) tag
    · rw [List.count_eq_zero.mpr (columnUse j owns), Nat.zero_add]
      exact ih tailNodup

private theorem routedProgram_port_count_eq (F : Formula n) (tag : Tag (Name F))
    (variableUse : tag ∉ ((List.finRange n).map (fun x => Patch.single
      (Base.variableLink x))).flatMap Patch.ports)
    (spareUse : tag ∉ (Patch.single Base.spareLink).ports) :
    ((routedProgram F).flatMap Patch.ports).count tag =
      ((List.finRange (columns F)).flatMap (slabPorts F)).count tag + (fanPorts F).count tag := by
  simp only [routedProgram, List.flatMap_append, List.count_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.count_eq_zero.mpr variableUse,
    List.count_eq_zero.mpr spareUse, Nat.add_zero, List.flatMap_assoc, fanPorts]
  rfl

private theorem routedProgram_column_port_count_eq (F : Formula n) (tag : Tag (Name F))
    (fanUse : tag ∉ fanPorts F)
    (variableUse : tag ∉ ((List.finRange n).map (fun x => Patch.single
      (Base.variableLink x))).flatMap Patch.ports)
    (spareUse : tag ∉ (Patch.single Base.spareLink).ports) :
    ((routedProgram F).flatMap Patch.ports).count tag =
      ((List.finRange (columns F)).flatMap (slabPorts F)).count tag := by
  rw [routedProgram_port_count_eq F tag variableUse spareUse,
    List.count_eq_zero.mpr fanUse, Nat.add_zero]

private theorem literal_port_count_eq (F : Formula n) (c : Fin F.length) (i : Fin 3) (b : Bool) :
    ((routedProgram F).flatMap Patch.ports).count (.literal c i, b) =
      ((List.finRange (columns F)).flatMap (slabPorts F)).count (.literal c i, b) :=
  routedProgram_column_port_count_eq F _ (by simp [fanPorts, fanLink, Patch.ports])
    (by simp [Base.variableLink, Patch.ports]) (by simp [Base.spareLink, Patch.ports])

/-- Across the complete compiler program, a literal's bypass slot is used by
at most one patch port. Only the first relay slab can use a literal slot. -/
theorem routedProgram_literal_port_count_le_one (F : Formula n) (c : Fin F.length) (i : Fin 3) :
    ((routedProgram F).flatMap Patch.ports).count (.literal c i, false) ≤ 1 := by
  rw [literal_port_count_eq]
  refine column_port_count_le_one F _ 0 fun j later => ?_
  rw [slabPorts, (slabOps_ports_perm _ _ _ _).mem_iff]
  simp [spanLink, prior, later]

/-- The first relay slab uses every literal occurrence's bypass slot. -/
theorem routedProgram_literal_bypass_used (F : Formula n) (c : Fin F.length) (i : Fin 3) :
    (.literal c i, false) ∈ (routedProgram F).flatMap Patch.ports := by
  rw [← List.count_pos_iff, literal_port_count_eq, List.count_pos_iff]
  let j : Fin (columns F) := ⟨0, by rw [columns_eq]; omega⟩
  refine List.mem_flatMap.mpr ⟨j, List.mem_finRange _, ?_⟩
  rw [slabPorts, (slabOps_ports_perm _ _ _ _).mem_iff]
  exact List.mem_flatMap.mpr ⟨(c, i), Base.occurrences_all F _, by simp [spanLink, prior, j]⟩

/-- The routed program leaves every literal's alternate slot in its clause cap. -/
theorem routedProgram_literal_alternate_unused (F : Formula n) (c : Fin F.length)
    (i : Fin 3) : (.literal c i, true) ∉ (routedProgram F).flatMap Patch.ports := by
  rw [← List.count_eq_zero, literal_port_count_eq, List.count_eq_zero]
  intro mem
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp mem
  rw [slabPorts, (slabOps_ports_perm _ _ _ _).mem_iff] at hj
  simp [spanLink] at hj

private theorem slabPorts_avoid_relay_basic (F : Formula n) (k j : Fin (columns F))
    (o : Occurrence F) (different : j.val ≠ k.val + 1) :
    (.relay (relayId F k o), false) ∉ slabPorts F j := by
  rw [slabPorts, (slabOps_ports_perm _ _ _ _).mem_iff]
  rintro mem
  obtain ⟨_, _, matchPort⟩ := List.mem_flatMap.mp mem
  simp only [spanLink, List.mem_cons, List.not_mem_nil, or_false] at matchPort
  rcases matchPort with h | h
  · have source := congrArg Prod.fst h
    by_cases first : j.val = 0
    · simp [prior, first] at source
    · rw [prior, dite_eq_right first] at source
      have same := congrArg Fin.val (relayId_eq (Base.Branch.relay.inj source)).1
      change k.val = j.val - 1 at same
      omega
  · exact Bool.false_ne_true (congrArg Prod.snd h)

private theorem fanPorts_relay_basic_count_le_one (F : Formula n)
    (k : Fin (columns F)) (o : Occurrence F) :
    (fanPorts F).count (.relay (relayId F k o), false) ≤ 1 := by
  let tag : Tag (Name F) := (.relay (relayId F k o), false)
  have parts : (fanPorts F).Perm
      ((grouped F).reverse.map (fun a => (fanLink F a).1) ++
        (grouped F).reverse.map (fun a => (fanLink F a).2)) := by
    simpa only [fanPorts, List.flatMap_map, Function.comp_def, Patch.ports,
      List.singleton_append, ← List.map_eq_flatMap] using
      (List.flatMap_append_perm (grouped F).reverse
        (fun a => [(fanLink F a).1]) (fun a => [(fanLink F a).2])).symm
  have noTarget : tag ∉ (grouped F).reverse.map (fun a => (fanLink F a).2) := by
    simp [tag, fanLink]
  change (fanPorts F).count tag ≤ 1
  rw [parts.count_eq, List.count_append, List.count_eq_zero.mpr noTarget, Nat.add_zero]
  have nd : (grouped F).reverse.Nodup :=
    List.nodup_reverse.mpr (final_order F ▸ orderAt_nodup F (columns F))
  exact List.nodup_iff_count_le_one.mp (nd.map fun _ _ h =>
    relayId_injective F (lastCol F) (Base.Branch.relay.inj (congrArg Prod.fst h))) tag

/-- The two slots of a relay are each replaced by at most one patch port. -/
theorem routedProgram_relay_port_count_le_one (F : Formula n) (k : Fin (columns F))
    (o : Occurrence F) (slot : Bool) :
    ((routedProgram F).flatMap Patch.ports).count (.relay (relayId F k o), slot) ≤ 1 := by
  cases slot with
  | false =>
    let tag : Tag (Name F) := (.relay (relayId F k o), false)
    rw [routedProgram_port_count_eq F tag (by simp [tag, Base.variableLink, Patch.ports])
      (by simp [tag, Base.spareLink, Patch.ports])]
    by_cases final : k = lastCol F
    · have noCols : tag ∉ (List.finRange (columns F)).flatMap (slabPorts F) := fun mem => by
        obtain ⟨j, _, use⟩ := List.mem_flatMap.mp mem
        refine slabPorts_avoid_relay_basic F k j o (fun eq => ?_) use
        rw [final, lastCol_succ] at eq
        exact j.isLt.ne eq
      rw [List.count_eq_zero.mpr noCols, Nat.zero_add]
      exact fanPorts_relay_basic_count_le_one F k o
    · have noFan : tag ∉ fanPorts F := by
        simp only [fanPorts, List.flatMap_map, List.mem_flatMap, List.mem_reverse,
          Patch.ports, fanLink, List.mem_cons, List.not_mem_nil, or_false]
        rintro ⟨_, _, h | h⟩
        · exact final (relayId_eq (Base.Branch.relay.inj (congrArg Prod.fst h))).1
        · exact Bool.false_ne_true (congrArg Prod.snd h)
      rw [List.count_eq_zero.mpr noFan, Nat.add_zero]
      exact column_port_count_le_one F tag (k.val + 1) (slabPorts_avoid_relay_basic F k · o)
  | true =>
    rw [routedProgram_column_port_count_eq F _ (by simp [fanPorts, fanLink, Patch.ports])
      (by simp [Base.variableLink, Patch.ports]) (by simp [Base.spareLink, Patch.ports])]
    refine column_port_count_le_one F _ k.val fun j different => ?_
    rw [slabPorts, (slabOps_ports_perm _ _ _ _).mem_iff]
    intro mem
    obtain ⟨_, _, matchPort⟩ := List.mem_flatMap.mp mem
    simp only [spanLink, List.mem_cons, List.not_mem_nil, or_false] at matchPort
    rcases matchPort with h | h
    · exact Bool.false_ne_true (congrArg Prod.snd h.symm)
    · exact different
        (congrArg Fin.val (relayId_eq (Base.Branch.relay.inj (congrArg Prod.fst h))).1).symm

-- Repeating a literal does not identify the original sources of its two positions.
private example :
    let F : Formula 1 := [fun _ => (0, true)]
    let j : Fin (columns F) := ⟨0, by simp [columns_eq]⟩
    prior F j (⟨0, by decide⟩, 0) ≠ prior F j (⟨0, by decide⟩, 1) := by
  dsimp only
  intro e
  exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.snd (prior_injective _ _ e))

end Cslib.Complexity.Plesnik.Layout
