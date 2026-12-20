/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChrisMythos, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
import CslibFrontier.Computability.Circuit.Boolean.GateElimination
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# A circuit lower bound for the crown graph

The crown graph on two indexed blocks has all off-diagonal edges. A circuit for it
tests disequality when exactly one index is selected from each block. Its values elsewhere are
arbitrary. We formalize OpenGoat result `L-meta-17187` [OpenGoat2026Crown] using native
De Morgan acyclic circuits (`Circuit Boolean.signature`, with `{const, not, and, or}` gates
and typed wires). Every gate counts once, including `not` gates. Block coordinates are chosen
in any ambient input space with disjoint ranges.

The proof restricts two essential coordinates of a common index and counts gates that become
constant or copy one of their arguments. A private truth-table search checks the nine promised
inputs in the three-index base. Simultaneous relabeling of the two blocks, and
swapping them, reduce the search to five possible first tables.

## Main results

* `Cslib.Circuits.Boolean.two_mul_le_size_of_computes_crown`: gives the lower bound
  `2 * n ≤ c.size` for every `n ≥ 3` over the De Morgan basis when `not` gates are charged.

## References

* [OpenGoat2026Crown]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Function BitString GateElimination

namespace Crown

variable {m n g : ℕ}

private abbrev value (p : Program signature m g) (ρ : PartialAssignment (Fin m)) :=
  restricted interpretation p ρ

private def KeyGate (p : Program signature m g) (ρ : PartialAssignment (Fin m)) (k : Fin g) :
    Prop :=
  ¬IsConst (value p ρ (.gate k)) ∧ ∀ s, value p ρ (.gate k) ≠ value p ρ ((p.lines k).wires s)

open scoped Classical in
private noncomputable def keyGates (p : Program signature m g) (ρ : PartialAssignment (Fin m)) :
    Finset (Fin g) :=
  {k | KeyGate p ρ k}

private theorem mem_keyGates {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {k : Fin g} : k ∈ keyGates p ρ ↔ KeyGate p ρ k := by
  classical simp [keyGates]

private theorem keyGates_update_subset (p : Program signature m g)
    {ρ : PartialAssignment (Fin m)} {i : Fin m} (hi : ρ i = none) (b : Bool) :
    keyGates p (update ρ i (some b)) ⊆ keyGates p ρ := fun k hk => by
  simp only [mem_keyGates, KeyGate, value, restricted_update interpretation hi b] at hk ⊢
  exact ⟨fun hc => hk.1 fun _ _ => hc _ _, fun s hs => hk.2 s (by rw [hs])⟩

/-- Following dependence backwards either arrives directly at the input (through copies), or
finds the first gate reading it. In the second case we also keep the next gate on that path,
if there is one before the output. -/
private theorem reader_path (p : Program signature m g) (ρ : PartialAssignment (Fin m))
    (i : Fin m) (o : Wire m g) (h : ¬DependsOn (value p ρ o) {i}ᶜ) :
    value p ρ o = (· i) ∨
      ∃ k, KeyGate p ρ k ∧
        (∃ s, value p ρ ((p.lines k).wires s) = (· i)) ∧
        (value p ρ o = value p ρ (.gate k) ∨
          ∃ j, KeyGate p ρ j ∧ ∃ t,
            value p ρ ((p.lines j).wires t) = value p ρ (.gate k)) := by
  classical
  induction o using p.wire_induction with
  | input j =>
    cases hv : ρ j with
    | some b =>
      exact (h fun _ _ _ => by
        simp [value, restricted, PartialAssignment.fill_of_eq_some hv]).elim
    | none =>
      by_cases e : j = i
      · subst e
        exact .inl (funext fun _ => by
          simp [value, restricted, PartialAssignment.fill_of_eq_none hv])
      · exact (h fun _ _ hxy => by
          simpa [value, restricted, PartialAssignment.fill_of_eq_none hv] using
            hxy j (by simpa using e)).elim
  | gate k ih =>
    by_cases hcopy : ∃ s, value p ρ (.gate k) = value p ρ ((p.lines k).wires s)
    · obtain ⟨s, hs⟩ := hcopy
      exact hs ▸ ih s (hs ▸ h)
    · have hk : KeyGate p ρ k := ⟨fun hc => h fun _ _ _ => hc _ _, fun s hs => hcopy ⟨s, hs⟩⟩
      obtain ⟨s, hs⟩ : ∃ s, ¬DependsOn (value p ρ ((p.lines k).wires s)) {i}ᶜ := by
        by_contra! hall
        exact h (show DependsOn (restricted interpretation p ρ (.gate k)) {i}ᶜ from
          restricted_gate interpretation p ρ k ▸
            dependsOn_of_forall_dependsOn interpretation _ _ hall)
      exact .inr ((ih s hs).elim (fun he => ⟨k, hk, ⟨s, he⟩, .inl rfl⟩)
        fun ⟨j, hj, hread, hp⟩ => ⟨j, hj, hread, .inr (hp.elim (fun eq => ⟨k, hk, s, eq⟩) id)⟩)

private theorem not_keyGate_of_const_arg (p : Program signature m g)
    (ρ : PartialAssignment (Fin m)) (k : Fin g) (s : Fin (signature.Arity (p.lines k).op))
    (hs : IsConst (value p ρ ((p.lines k).wires s))) : ¬KeyGate p ρ k := by
  intro ⟨hnc, hcopy⟩
  obtain ⟨b, hb⟩ := isConst_iff_exists_forall_eq.mp hs
  have he := restricted_gate interpretation p ρ k
  generalize hline : p.lines k = line at s hb hcopy he
  obtain ⟨op, wires⟩ := line
  cases op with
  | const _ => exact Fin.elim0 s
  | not =>
    exact hnc fun _ _ => by
      simp [he, lineFunction, interpretation, Subsingleton.elim 0 s ▸ hb]
  | and | or =>
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl <;> cases b <;> solve
    | apply hnc
      intro _ _
      simp [he, lineFunction, interpretation, hb]
    | apply hcopy 0
      funext _
      simp [he, lineFunction, interpretation, hb]
    | apply hcopy 1
      funext _
      simp [he, lineFunction, interpretation, hb]

private theorem const_arg_input_update (p : Program signature m g)
    {ρ : PartialAssignment (Fin m)} {i : Fin m} (hi : ρ i = none) (b : Bool)
    {w : Wire m g} (hw : value p ρ w = (· i)) (x : BitString m) :
    value p (update ρ i (some b)) w x = b := by
  simp only [value, restricted_update interpretation hi b, comp_apply, hw,
    PartialAssignment.fill_of_eq_some (update_self i (some b) ρ)]

private theorem canalyzing_value (p : Program signature m g)
    {ρ : PartialAssignment (Fin m)} {i : Fin m} (hi : ρ i = none) (k : Fin g)
    (s : Fin (signature.Arity (p.lines k).op)) (hs : value p ρ ((p.lines k).wires s) = (· i)) :
    ∃ b : Bool, IsConst (value p (update ρ i (some b)) (.gate k)) := by
  have he (b : Bool) := restricted_gate interpretation p (update ρ i (some b)) k
  have hc (b : Bool) := const_arg_input_update p hi b hs
  generalize hline : p.lines k = line at s he hc
  obtain ⟨op, wires⟩ := line
  cases op with
  | const _ => exact Fin.elim0 s
  | not => exact ⟨false, fun _ _ => by
      simp [he, lineFunction, interpretation, Subsingleton.elim 0 s ▸ hc false]⟩
  | and =>
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl <;>
      exact ⟨false, fun x y => by simp [he, lineFunction, interpretation, hc]⟩
  | or =>
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl <;>
      exact ⟨true, fun x y => by simp [he, lineFunction, interpretation, hc]⟩

private theorem one_gate_saved (p : Program signature m g)
    {ρ : PartialAssignment (Fin m)} {i : Fin m} (hi : ρ i = none) (o : Wire m g)
    (h : ¬DependsOn (value p ρ o) {i}ᶜ) (b : Bool)
    (hout : ¬IsConst (value p (update ρ i (some b)) o)) :
    #(keyGates p (update ρ i (some b))) + 1 ≤ #(keyGates p ρ) := by
  rcases reader_path p ρ i o h with eq | ⟨k, hk, ⟨s, hs⟩, _⟩
  · exact (hout fun x y => by simp [const_arg_input_update p hi b eq]).elim
  exact Finset.card_lt_card ⟨keyGates_update_subset p hi b, fun hsub =>
    not_keyGate_of_const_arg p _ k s (fun x y => by simp [const_arg_input_update p hi b hs])
      (mem_keyGates.mp (hsub (mem_keyGates.mpr hk)))⟩

private theorem two_gates_saved (p : Program signature m g)
    {ρ : PartialAssignment (Fin m)} {i : Fin m} (hi : ρ i = none) (o : Wire m g)
    (h : ¬DependsOn (value p ρ o) {i}ᶜ)
    (hout : ∀ b, ¬IsConst (value p (update ρ i (some b)) o)) :
    ∃ b : Bool, #(keyGates p (update ρ i (some b))) + 2 ≤ #(keyGates p ρ) := by
  classical
  rcases reader_path p ρ i o h with eq | ⟨k, hk, ⟨s, hs⟩, hp⟩
  · exact (hout false fun x y => by simp [const_arg_input_update p hi false eq]).elim
  obtain ⟨b, hb⟩ := canalyzing_value p hi k s hs
  have copy (w w' : Wire m g) (e : value p ρ w = value p ρ w') :
      value p (update ρ i (some b)) w = value p (update ρ i (some b)) w' := by
    simp only [value, restricted_update interpretation hi b, e]
  rcases hp with ho | ⟨j, hj, t, ht⟩
  · exact (hout b (copy o (.gate k) ho ▸ hb)).elim
  have hjk : j ≠ k := by
    rintro rfl
    exact hk.2 t ht.symm
  have hcard := card_le_card (insert_subset (mem_keyGates.mpr hj)
    (insert_subset (mem_keyGates.mpr hk) (keyGates_update_subset p hi b)))
  rw [card_insert_of_notMem fun hm => (mem_insert.1 hm).elim hjk fun h' =>
        not_keyGate_of_const_arg p _ j t (copy _ _ ht ▸ hb) (mem_keyGates.1 h'),
    card_insert_of_notMem fun hm => (mem_keyGates.1 hm).1 hb] at hcard
  exact ⟨b, by lia⟩

private def point (i j : Fin m) : BitString m := fun t => decide (t = i ∨ t = j)

private theorem eq_of_dependsOn_compl {F : BooleanFunction m} {i : Fin m}
    (h : DependsOn F {i}ᶜ) (x : BitString m) (b : Bool) : F (update x i b) = F x :=
  h fun t ht => update_of_ne (by simpa using ht) b x

private theorem value_update_apply {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {i : Fin m} (hi : ρ i = none) (b : Bool) (w : Wire m g) (x : BitString m) :
    value p (update ρ i (some b)) w x = value p ρ w (update x i b) := by
  simp only [value, restricted, comp_apply, PartialAssignment.fill_update,
    PartialAssignment.fill_update_of_eq_none hi]

private structure Represents (p : Program signature m g) (ρ : PartialAssignment (Fin m))
    (o : Wire m g) (a b : Fin n → Fin m) : Prop where
  correct : ∀ u v, value p ρ o (point (a u) (b v)) = decide (u ≠ v)
  disjoint : ∀ u v, a u ≠ b v
  freeLeft : ∀ u, ρ (a u) = none
  freeRight : ∀ v, ρ (b v) = none

private theorem Represents.symm {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {o : Wire m g} {a b : Fin n → Fin m} (h : Represents p ρ o a b) :
    Represents p ρ o b a where
  correct u v := by
    have hpt : point (b u) (a v) = point (a v) (b u) := funext fun t => by simp [point, or_comm]
    rw [hpt, h.correct]
    exact decide_eq_decide.mpr ne_comm
  disjoint u v := (h.disjoint v u).symm
  freeLeft := h.freeRight
  freeRight := h.freeLeft

private theorem Represents.left_inj {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {o : Wire m g} {a b : Fin n → Fin m} (h : Represents p ρ o a b) :
    Injective a := fun u v eq => by_contra fun hne => by
  have hu := h.correct u u
  rw [eq, h.correct] at hu
  exact hne (Eq.symm (by simpa using hu))

private theorem Represents.exists_essential_pair {p : Program signature m g}
    {ρ : PartialAssignment (Fin m)} {o : Wire m g} {a b : Fin n → Fin m}
    (h : Represents p ρ o a b) (hn : 3 ≤ n) :
    ∃ u, ¬DependsOn (value p ρ o) {a u}ᶜ ∧ ¬DependsOn (value p ρ o) {b u}ᶜ := by
  classical
  let s (f : Fin n → Fin m) :=
    univ.filter fun u : Fin 3 => DependsOn (value p ρ o) {f (u.castLE hn)}ᶜ
  have hle {a' b' : Fin n → Fin m} (h' : Represents p ρ o a' b') : #(s a') ≤ 1 :=
    card_le_one.2 fun u hu v hv => by_contra fun huv => by
      have hpt (w : Fin 3) : update (point (a' (w.castLE hn)) (b' (u.castLE hn)))
          (a' (w.castLE hn)) false = fun t => decide (t = b' (u.castLE hn)) :=
        funext fun t => by by_cases ht : t = a' (w.castLE hn) <;> simp [point, ht, h'.disjoint]
      have h1 := eq_of_dependsOn_compl (mem_filter.1 hu).2
        (point (a' (u.castLE hn)) (b' (u.castLE hn))) false
      have h2 := eq_of_dependsOn_compl (mem_filter.1 hv).2
        (point (a' (v.castLE hn)) (b' (u.castLE hn))) false
      rw [hpt, h'.correct] at h1 h2
      rw [h1] at h2
      exact huv (Fin.ext (Eq.symm (by simpa [Fin.ext_iff] using h2)))
  obtain ⟨u, _, hu⟩ := exists_mem_notMem_of_card_lt_card (s := s a ∪ s b) (t := univ) (by
    grind [hle h, hle h.symm, card_union_le (s a) (s b), card_univ, Fintype.card_fin])
  exact ⟨u.castLE hn, by simpa [s] using hu⟩

private theorem restrict_pair (p : Program signature m g) (ρ : PartialAssignment (Fin m))
    (o : Wire m g) {i j : Fin m} (hij : i ≠ j) (hi : ρ i = none) (hj : ρ j = none)
    (hdi : ¬DependsOn (value p ρ o) {i}ᶜ) (hdj : ¬DependsOn (value p ρ o) {j}ᶜ)
    (hnci : ∀ b, ¬IsConst (value p (update ρ i (some b)) o))
    (hncj : ¬IsConst (value p (update ρ j (some false)) o))
    (hncij : ¬IsConst (value p (update (update ρ i (some false)) j (some false)) o)) :
    ∃ b : Bool,
      #(keyGates p (update (update ρ i (some b)) j (some false))) + 2 ≤ #(keyGates p ρ) ∧
      ∀ x, value p (update (update ρ i (some b)) j (some false)) o x =
        value p (update (update ρ i (some false)) j (some false)) o x := by
  have hfj (b : Bool) : update ρ i (some b) j = none := by simp [update_of_ne hij.symm, hj]
  have hfi : update ρ j (some false) i = none := by simp [update_of_ne hij, hi]
  by_cases hdj' : DependsOn (value p (update ρ i (some false)) o) {j}ᶜ
  · by_cases hdi' : DependsOn (value p (update ρ j (some false)) o) {i}ᶜ
    · obtain ⟨b, hsave⟩ := two_gates_saved p hi o hdi hnci
      refine ⟨b, (Nat.add_le_add_right (card_le_card
        (keyGates_update_subset p (hfj b) false)) 2).trans hsave, fun x => by
        rw [update_comm hij, update_comm hij, value_update_apply hfi, value_update_apply hfi,
          eq_of_dependsOn_compl hdi', eq_of_dependsOn_compl hdi']⟩
    · have h₂ := one_gate_saved p hfi o hdi' false (update_comm hij.symm _ _ _ ▸ hncij)
      rw [update_comm hij.symm] at h₂
      exact ⟨false, by grind [one_gate_saved p hj o hdj false hncj], fun _ => rfl⟩
  · exact ⟨false, by grind [one_gate_saved p hi o hdi false (hnci false),
      one_gate_saved p (hfj false) o hdj' false hncij], fun _ => rfl⟩

private theorem reduce {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {o : Wire m g} {a b : Fin (n + 1) → Fin m} (h : Represents p ρ o a b) (hn : 2 ≤ n) :
    ∃ (ρ' : PartialAssignment (Fin m)) (a' b' : Fin n → Fin m), Represents p ρ' o a' b' ∧
      #(keyGates p ρ') + 2 ≤ #(keyGates p ρ) := by
  obtain ⟨u, hdi, hdj⟩ := h.exists_essential_pair (by lia)
  let a' := a ∘ u.succAbove
  let b' := b ∘ u.succAbove
  have hne (i : Fin n) := Fin.succAbove_ne u i
  have hkeep {x y z : Fin m} (hzx : z ≠ x) (hzy : z ≠ y) :
      update (point x y) z false = point x y := by
    rw [← show point x y z = false by simp [point, hzx, hzy], update_eq_self]
  have hi := h.freeLeft u
  have hj := h.freeRight u
  have hij := h.disjoint u u
  have hfj : update ρ (a u) (some false) (b u) = none := by simp [update_of_ne hij.symm, hj]
  have hval {ρ' : PartialAssignment (Fin m)}
      (hρ : ∀ i j, value p ρ' o (point (a' i) (b' j)) = value p ρ o (point (a' i) (b' j))) :
      ¬IsConst (value p ρ' o) := fun hc => by
    have he := hc (point (a' ⟨0, by lia⟩) (b' ⟨0, by lia⟩))
      (point (a' ⟨0, by lia⟩) (b' ⟨1, by lia⟩))
    rw [hρ, hρ] at he
    simp [a', b', h.correct, Fin.succAbove_right_injective.ne_iff] at he
  have hkeepA (i j : Fin n) : update (point (a' i) (b' j)) (a u) false = point (a' i) (b' j) :=
    hkeep (h.left_inj.ne (hne i).symm) (h.disjoint _ _)
  have hkeepB (i j : Fin n) : update (point (a' i) (b' j)) (b u) false = point (a' i) (b' j) :=
    hkeep (h.disjoint _ _).symm (h.symm.left_inj.ne (hne j).symm)
  have hrestore (i j : Fin n) :
      value p (update (update ρ (a u) (some false)) (b u) (some false)) o (point (a' i) (b' j)) =
        value p ρ o (point (a' i) (b' j)) := by
    rw [value_update_apply hfj, hkeepB, value_update_apply hi, hkeepA]
  have hnci : ∀ c, ¬IsConst (value p (update ρ (a u) (some c)) o)
    | false => hval fun i j => by rw [value_update_apply hi, hkeepA]
    | true => fun hc => by
        have h1 (j : Fin m) : update (fun t => decide (t = j)) (a u) true = point (a u) j :=
          funext fun t => by by_cases ht : t = a u <;> simp [point, ht]
        have he := hc (fun t => decide (t = b u)) (fun t => decide (t = b' ⟨0, by lia⟩))
        simp [value_update_apply hi, h1, b', h.correct, (hne _).symm] at he
  obtain ⟨c, hcard, he⟩ := restrict_pair p ρ o hij hi hj hdi hdj hnci
    (hval fun i j => by rw [value_update_apply hj, hkeepB]) (hval hrestore)
  refine ⟨_, a', b', ⟨fun i j => by
      rw [he, hrestore]
      simp [a', b', h.correct, Fin.succAbove_right_injective.ne_iff],
    fun i j => h.disjoint _ _,
    fun i => by simp [a', update_of_ne (h.disjoint _ _),
      update_of_ne (h.left_inj.ne (hne i)), h.freeLeft],
    fun j => by simp [b', update_of_ne (h.symm.left_inj.ne (hne j)),
      update_of_ne (h.disjoint _ _).symm, h.freeRight]⟩, hcard⟩

/- The induction starts with a nine-row truth table. Tables are encoded little-endian,
in row-major order on the two promised indices. -/

private abbrev Table := Nat

-- Constants and the three row and three column indicators, respectively.
private def baseTables : List Table := [0, 511, 7, 56, 448, 73, 146, 292]

private def complement (x : Table) : Table := 511 - x

private def nextTables (ws : List Table) : List Table :=
  ws.flatMap fun x => complement x :: ws.flatMap fun y => [x &&& y, x ||| y]

private def freshTables (ws : List Table) : List Table :=
  ((nextTables ws).filter fun x => !(ws.contains x)).eraseDups

private def finishesWith (target x : Table) (ws : List Table) : Bool :=
  (x == target) || (complement x == target) ||
    ((x &&& target == target) && ws.any (fun y => x &&& y == target)) ||
    ((x ||| target == target) && ws.any (fun y => x ||| y == target))

private def canFinish (target : Table) (ws : List Table) : Bool :=
  ws.any (finishesWith target · ws)

private inductive TableTrace : List Table → ℕ → List Table → Prop where
  | nil (ws) : TableTrace ws 0 ws
  | cons {ws k ws' z} :
      z ∈ freshTables ws → TableTrace (z :: ws) k ws' → TableTrace ws (k + 1) ws'

private theorem TableTrace.snoc {ws k ws' z} (t : TableTrace ws k ws')
    (hz : z ∈ freshTables ws') : TableTrace ws (k + 1) (z :: ws') := by
  induction t with
  | nil => exact .cons hz (.nil _)
  | cons ht _ ih => exact .cons ht (ih hz)

private theorem TableTrace.subset {ws k ws'} (t : TableTrace ws k ws') :
    ∀ z ∈ ws, z ∈ ws' := by
  induction t with
  | nil => exact fun _ h => h
  | cons _ _ ih => exact fun z hz => ih z (List.mem_cons_of_mem _ hz)

private theorem mem_nextTables {z : Table} {ws : List Table} :
    z ∈ nextTables ws ↔
      ∃ x ∈ ws, z = complement x ∨ ∃ y ∈ ws, z = x &&& y ∨ z = x ||| y := by
  simp only [nextTables, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

private theorem mem_freshTables {z : Table} {ws : List Table} :
    z ∈ freshTables ws ↔ z ∈ nextTables ws ∧ z ∉ ws := by
  simp [freshTables]

private theorem finishesWith_iff {target x : Table} {ws : List Table} :
    finishesWith target x ws = true ↔
      x = target ∨ complement x = target ∨
        ∃ y ∈ ws, x &&& y = target ∨ x ||| y = target := by
  simp only [finishesWith, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  grind [Nat.and_assoc, Nat.or_assoc]

private theorem canFinish_iff {target : Table} {ws : List Table} :
    canFinish target ws = true ↔ target ∈ ws ∨ target ∈ nextTables ws := by
  simp only [canFinish, List.any_eq_true, finishesWith_iff, mem_nextTables]
  grind

private theorem canFinish_cons {target z : Table} {ws : List Table}
    (h : canFinish target (z :: ws) = true) :
    canFinish target ws = true ∨ finishesWith target z ws = true := by
  simp only [canFinish_iff, mem_nextTables, finishesWith_iff, List.mem_cons] at h ⊢
  grind [Nat.and_comm, Nat.or_comm]

-- The mask records both available tables and candidates. Moving a candidate into the
-- available list preserves its bit. After a move, only operations using the new table
-- can produce candidates that were not already covered.
private def covered (ws : List Table) (state : Nat × List Table) (x : Table) : Prop :=
  x ∈ ws ∨ x ∈ state.2

private def validMask (ws : List Table) (state : Nat × List Table) : Prop :=
  ∀ x, state.1.testBit x = true ↔ covered ws state x

private def coversNext (ws : List Table) (state : Nat × List Table) : Prop :=
  ∀ x ∈ nextTables ws, covered ws state x

private def pushTable (state : Nat × List Table) (x : Table) : Nat × List Table :=
  if state.1.testBit x then state else (state.1 ||| 2 ^ x, x :: state.2)

private def pushTables (state : Nat × List Table) (xs : List Table) : Nat × List Table :=
  xs.foldl pushTable state

private def tableMask : List Table → Nat
  | [] => 0
  | x :: xs => tableMask xs ||| 2 ^ x

private theorem validMask_init (ws : List Table) : validMask ws (tableMask ws, []) := fun x => by
  induction ws with
  | nil => simp [covered, tableMask]
  | cons z ws ih =>
    simp only [covered, List.not_mem_nil, or_false] at ih ⊢
    simp [tableMask, ih]
    grind

private theorem validMask_push {ws : List Table} {state : Nat × List Table} (h : validMask ws state)
    (x : Table) :
    validMask ws (pushTable state x) ∧ ∀ y, covered ws (pushTable state x) y ↔
      y ∈ x :: ws ∨ y ∈ state.2 := by
  unfold pushTable
  split_ifs with hx
  · exact ⟨h, fun y => by grind [(h x).1 hx, covered]⟩
  · exact ⟨fun y => by
        have := h y
        simp [covered] at this ⊢
        grind,
      fun y => by grind [covered]⟩

private theorem validMask_pushTables {ws : List Table} {state : Nat × List Table}
    (h : validMask ws state) (xs : List Table) :
    validMask ws (pushTables state xs) ∧
      ∀ y, covered ws (pushTables state xs) y ↔ y ∈ xs ∨ covered ws state y := by
  induction xs generalizing state with
  | nil => exact ⟨h, by simp [pushTables]⟩
  | cons x xs ih =>
    obtain ⟨hx, hpush⟩ := validMask_push h x
    obtain ⟨hxs, he⟩ := ih hx
    refine ⟨hxs, fun y => ?_⟩
    simp only [pushTables, List.foldl_cons] at he ⊢
    rw [he, hpush]
    simp only [covered, List.mem_cons]
    grind

private def fromFresh (x : Table) (ws : List Table) : List Table :=
  complement x :: ws.flatMap fun y => [x &&& y, x ||| y]

private def extendState (ws : List Table) (state : Nat × List Table) (x : Table) :
    Nat × List Table :=
  pushTables (state.1, state.2.erase x) (fromFresh x ws)

private theorem extend_valid {ws : List Table} {state : Nat × List Table} (h : validMask ws state)
    (hc : coversNext ws state) {x : Table} (hx : x ∈ state.2) :
    validMask (x :: ws) (extendState ws state x) ∧
      coversNext (x :: ws) (extendState ws state x) := by
  have hrem (y : Table) : covered (x :: ws) (state.1, state.2.erase x) y ↔ covered ws state y := by
    simp only [covered, List.mem_cons]
    by_cases hxy : y = x <;> simp [hxy, hx, List.mem_erase_of_ne]
  have h' : validMask (x :: ws) (state.1, state.2.erase x) := fun y => (h y).trans (hrem y).symm
  obtain ⟨hmask, hmem⟩ := validMask_pushTables h' (fromFresh x ws)
  refine ⟨hmask, fun y hy => (hmem y).2 ?_⟩
  have := hrem y
  have := hc y
  simp only [mem_nextTables, fromFresh, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
    or_false, covered] at hy this ⊢
  grind [Nat.and_comm, Nat.or_comm]

private def searchCached (target : Table) :
    ℕ → List Table → Nat × List Table → Bool
  | 0, ws, state => ws.contains target || state.2.contains target
  | 1, ws, state => ws.contains target || state.2.any (finishesWith target · ws)
  | k + 2, ws, state => ws.contains target || state.2.contains target ||
      state.2.any (fun x => searchCached target (k + 1) (x :: ws) (extendState ws state x))

private def search (target : Table) (fuel : ℕ) (ws : List Table) : Bool :=
  searchCached target fuel ws (pushTables (tableMask ws, []) (nextTables ws))

private theorem TableTrace.canFinish {target : Table} {ws k ws'}
    (t : TableTrace ws k ws') (hm : target ∈ ws') (hf : k ≤ 1) : canFinish target ws = true := by
  cases t with
  | nil => exact canFinish_iff.2 (.inl hm)
  | @cons _ k _ x hx t =>
    obtain rfl : k = 0 := by lia
    cases t
    exact canFinish_iff.2 ((List.mem_cons.1 hm).elim
      (fun eq => .inr (eq ▸ (mem_freshTables.1 hx).1)) Or.inl)

private theorem TableTrace.searchCached {target : Table} {ws k ws'} {state : Nat × List Table}
    (t : TableTrace ws k ws') (hmask : validMask ws state) (hcov : coversNext ws state)
    (hm : target ∈ ws') (fuel : ℕ) (hf : k ≤ fuel + 1) :
    searchCached target fuel ws state = true := by
  induction t generalizing state fuel with
  | nil => rcases fuel with _ | _ | _ <;> simp [Crown.searchCached, hm]
  | @cons ws k ws' z hz t ih =>
    have hzstate := (hcov _ (mem_freshTables.1 hz).1).resolve_left (mem_freshTables.1 hz).2
    rcases fuel with _ | _ | q
    · simp only [Crown.searchCached, Bool.or_eq_true, List.contains_iff_mem]
      exact (canFinish_iff.1 ((TableTrace.cons hz t).canFinish hm (by lia))).elim Or.inl (hcov _)
    · simp only [Crown.searchCached, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true]
      rcases canFinish_cons (t.canFinish hm (by lia)) with hd | hd
      · exact (canFinish_iff.1 hd).elim .inl fun hnext =>
          (hcov _ hnext).imp_right fun h => ⟨target, h, finishesWith_iff.2 (.inl rfl)⟩
      · exact .inr ⟨z, hzstate, hd⟩
    · obtain ⟨hmask', hcov'⟩ := extend_valid hmask hcov hzstate
      exact Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2
        ⟨z, hzstate, ih hmask' hcov' hm (q + 1) (by lia)⟩))

private theorem TableTrace.search {target : Table} {ws k ws'} (t : TableTrace ws k ws')
    (hm : target ∈ ws') (fuel : ℕ) (hf : k ≤ fuel + 1) : search target fuel ws = true := by
  obtain ⟨hmask, hmem⟩ := validMask_pushTables (validMask_init ws) (nextTables ws)
  exact t.searchCached hmask (fun x hx => (hmem x).2 (.inl hx)) hm fuel hf

private def packBits (f : Fin 9 → Bool) : BitVec 9 :=
  (BitVec.ofBoolListLE (List.ofFn f)).setWidth 9

private def pack (f : Fin 9 → Bool) : Table := (packBits f).toNat

private theorem pack_bit (f : Fin 9 → Bool) {k : ℕ} (hk : k < 9) :
    (packBits f)[k] = f ⟨k, hk⟩ := by
  rw [packBits, BitVec.getElem_setWidth, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]

private theorem pack_const (b : Bool) : pack (fun _ => b) = (if b then 511 else 0) := by
  cases b <;> decide

private theorem pack_not (f : Fin 9 → Bool) : pack (fun i => !f i) = complement (pack f) := by
  rw [pack, show packBits (fun i => !f i) = ~~~packBits f from
    BitVec.eq_of_getLsbD_eq fun k hk => by simp [pack_bit, hk], BitVec.toNat_not, complement, pack]

private theorem pack_and (f q : Fin 9 → Bool) : pack (fun i => f i && q i) = pack f &&& pack q := by
  simp only [pack, show packBits (fun i => f i && q i) = packBits f &&& packBits q from
    BitVec.eq_of_getLsbD_eq fun k hk => by simp [pack_bit, hk], BitVec.toNat_and]

private theorem pack_or (f q : Fin 9 → Bool) : pack (fun i => f i || q i) = pack f ||| pack q := by
  simp only [pack, show packBits (fun i => f i || q i) = packBits f ||| packBits q from
    BitVec.eq_of_getLsbD_eq fun k hk => by simp [pack_bit, hk], BitVec.toNat_or]

private theorem value_castSucc (p : Program signature m g) (line : Line signature m g)
    (ρ : PartialAssignment (Fin m)) (w : Wire m g) :
    value (p.gate line) ρ w.castSucc = value p ρ w :=
  funext fun x => p.trace_gate_castSucc line interpretation (ρ.fill x) w

open scoped Classical in
private theorem card_keyGates_gate (p : Program signature m g) (line : Line signature m g)
    (ρ : PartialAssignment (Fin m)) :
    #(keyGates (p.gate line) ρ) =
      #(keyGates p ρ) + if KeyGate (p.gate line) ρ (Fin.last g) then 1 else 0 := by
  have hcast (k : Fin g) : KeyGate (p.gate line) ρ k.castSucc ↔ KeyGate p ρ k := by
    unfold KeyGate
    rw [Program.lines_gate_castSucc]
    simp only [Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
      ← Wire.castSucc_gate, value_castSucc]
  simp only [keyGates, Finset.card_filter, Fin.sum_univ_castSucc, hcast]

private theorem table_trace (p : Program signature m g) (ρ : PartialAssignment (Fin m))
    (sample : Fin 9 → BitString m)
    (hinput : ∀ i : Fin m, pack (fun r => ρ.fill (sample r) i) ∈ baseTables) :
    ∃ k ws, k ≤ #(keyGates p ρ) ∧ TableTrace baseTables k ws ∧
      ∀ w, pack (value p ρ w ∘ sample) ∈ ws := by
  classical
  induction p with
  | empty =>
    exact ⟨0, baseTables, Nat.zero_le _, .nil _, fun w => w.casesOn hinput fun k => Fin.elim0 k⟩
  | @gate g p line ih =>
    obtain ⟨k, ws, hbound, htrace, hmem⟩ := ih
    let z := pack (value (p.gate line) ρ (.gate (Fin.last g)) ∘ sample)
    have h0 : (0 : Table) ∈ ws := htrace.subset _ (by decide)
    have h1 : (511 : Table) ∈ ws := htrace.subset _ (by decide)
    have hfinish (ws' : List Table) (hz : z ∈ ws') (hsub : ∀ t ∈ ws, t ∈ ws') (w : Wire m (g + 1)) :
        pack (value (p.gate line) ρ w ∘ sample) ∈ ws' :=
      w.lastCases hz fun w => by simpa only [value_castSucc] using hsub _ (hmem w)
    by_cases hz : z ∈ ws
    · rw [card_keyGates_gate]
      exact ⟨k, ws, hbound.trans (Nat.le_add_right ..), htrace, hfinish ws hz fun _ h => h⟩
    have hkey : KeyGate (p.gate line) ρ (Fin.last g) := by
      refine ⟨fun hc => hz ?_, ?_⟩
      · obtain ⟨c, hc⟩ := isConst_iff_exists_forall_eq.1 hc
        have hfn : value (p.gate line) ρ (.gate (Fin.last g)) ∘ sample = fun _ => c :=
          funext fun _ => hc _
        cases c <;> simpa only [z, hfn, pack_const]
      · rw [Program.lines_gate_last]
        intro s eq
        change value (p.gate line) ρ (.gate (Fin.last g)) =
          value (p.gate line) ρ (line.wires s).castSucc at eq
        rw [value_castSucc] at eq
        exact hz (by simpa only [z, eq] using hmem (line.wires s))
    have hlast : value (p.gate line) ρ (.gate (Fin.last g)) =
        lineFunction interpretation line (value p ρ) := by
      rw [value, restricted_gate, Program.lines_gate_last]
      funext x
      simp only [Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
        value_castSucc, lineFunction]
    have hgen : z ∈ nextTables ws := by
      change pack (value (p.gate line) ρ (.gate (Fin.last g)) ∘ sample) ∈ nextTables ws
      rw [hlast]
      obtain ⟨op, inputs⟩ := line
      cases op with
      | const _ => exact (hkey.1 fun _ _ => by simp [hlast, lineFunction, interpretation]).elim
      | not => exact mem_nextTables.2 ⟨_, hmem (inputs 0), .inl (pack_not _)⟩
      | and => exact mem_nextTables.2 ⟨_, hmem (inputs 0),
          .inr ⟨_, hmem (inputs 1), .inl (pack_and _ _)⟩⟩
      | or => exact mem_nextTables.2 ⟨_, hmem (inputs 0),
          .inr ⟨_, hmem (inputs 1), .inr (pack_or _ _)⟩⟩
    refine ⟨k + 1, z :: ws, ?_, htrace.snoc (mem_freshTables.2 ⟨hgen, hz⟩),
      hfinish _ List.mem_cons_self fun _ ht => List.mem_cons_of_mem _ ht⟩
    rw [card_keyGates_gate, ite_eq_left hkey]
    exact Nat.add_le_add_right hbound _

private def row (r : Fin 9) : Fin 3 := ⟨r.val / 3, by lia⟩

private def col (r : Fin 9) : Fin 3 := ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩

private def permutations : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

private def position (i j : Fin 3) : Fin 9 := ⟨3 * i.val + j.val, by lia⟩

private def symmetry (π : Fin 6 × Bool) (r : Fin 9) : Fin 9 :=
  if π.2 then position (permutations π.1 (row r)) (permutations π.1 (col r))
  else position (permutations π.1 (col r)) (permutations π.1 (row r))

private def relabel (π : Fin 9 → Fin 9) (x : Table) : Table :=
  pack fun r => x.testBit (π r)

private theorem relabel_not (π : Fin 9 → Fin 9) {x : Table} (hx : x < 512) :
    relabel π (complement x) = complement (relabel π x) := by
  have he (r : Fin 9) : (complement x).testBit r = !x.testBit r := by
    simpa [BitVec.getLsbD, BitVec.toNat_not, Nat.mod_eq_of_lt hx, complement, r.isLt] using
      BitVec.getLsbD_not (x := BitVec.ofNat 9 x) (i := r)
  simp only [relabel, he, pack_not]

private theorem nextTables_lt {z : Table} {ws : List Table}
    (hbound : ∀ x ∈ ws, x < 512) (hz : z ∈ nextTables ws) : z < 512 := by
  obtain ⟨x, hx, rfl | ⟨y, hy, rfl | rfl⟩⟩ := mem_nextTables.1 hz
  · exact (Nat.sub_le ..).trans_lt (by decide)
  · exact Nat.and_lt_two_pow (n := 9) x (hbound y hy)
  · exact Nat.or_lt_two_pow (n := 9) (hbound x hx) (hbound y hy)

private theorem TableTrace.relabel_to {ws k ws'} (t : TableTrace ws k ws')
    (π : Fin 9 → Fin 9) (replacement : List Table) (hb : ∀ x ∈ ws, x < 512)
    (hmap : ∀ x ∈ ws, relabel π x ∈ replacement) :
    ∃ l finish, l ≤ k ∧ TableTrace replacement l finish ∧
      ∀ x ∈ ws', relabel π x ∈ finish := by
  induction t generalizing replacement with
  | nil => exact ⟨0, replacement, le_rfl, .nil _, hmap⟩
  | @cons ws k ws' z hz _ ih =>
    have hn := (mem_freshTables.1 hz).1
    have hb' (x) (hx : x ∈ z :: ws) : x < 512 :=
      (List.mem_cons.1 hx).elim (fun e => e ▸ nextTables_lt hb hn) (hb x)
    by_cases hm : relabel π z ∈ replacement
    · obtain ⟨l, finish, hl, t, hf⟩ := ih replacement hb' fun x hx =>
        (List.mem_cons.1 hx).elim (fun e => e ▸ hm) (hmap x)
      exact ⟨l, finish, by lia, t, hf⟩
    · obtain ⟨l, finish, hl, t, hf⟩ := ih (relabel π z :: replacement) hb' fun x hx =>
        (List.mem_cons.1 hx).elim (fun e => e ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (hmap x h))
      have hgen : relabel π z ∈ nextTables replacement := by
        obtain ⟨x, hx, rfl | ⟨y, hy, rfl | rfl⟩⟩ := mem_nextTables.1 hn
        · exact mem_nextTables.2 ⟨_, hmap x hx, .inl (relabel_not π (hb x hx))⟩
        · exact mem_nextTables.2 ⟨_, hmap x hx,
            .inr ⟨_, hmap y hy, .inl (by simp [relabel, pack_and])⟩⟩
        · exact mem_nextTables.2 ⟨_, hmap x hx,
            .inr ⟨_, hmap y hy, .inr (by simp [relabel, pack_or])⟩⟩
      exact ⟨l + 1, finish, by lia, .cons (mem_freshTables.2 ⟨hgen, hm⟩) t, hf⟩

-- Complement of a row, then AND and OR of a row with a column, for equal and unequal indices.
private def representatives : List Table := [504, 1, 2, 79, 151]

private theorem search_representatives :
    ∀ z ∈ representatives, search 238 3 (z :: baseTables) = false := by decide +kernel

private theorem base_lower {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {o : Wire m g} {a b : Fin 3 → Fin m} (h : Represents p ρ o a b) :
    6 ≤ #(keyGates p ρ) := by
  classical
  let sample : Fin 9 → BitString m := fun r => point (a (row r)) (b (col r))
  have hinput (i : Fin m) : pack (fun r => ρ.fill (sample r) i) ∈ baseTables := by
    cases hf : ρ i with
    | some c => cases c <;> simp [PartialAssignment.fill_of_eq_some hf, pack_const, baseTables]
    | none =>
      simp only [PartialAssignment.fill_of_eq_none hf]
      by_cases ha : ∃ u, a u = i
      · obtain ⟨u, rfl⟩ := ha
        simpa [sample, point, h.disjoint, h.left_inj.eq_iff] using
          (by decide : ∀ u : Fin 3, pack (fun r => decide (u = row r)) ∈ baseTables) u
      · by_cases hb : ∃ u, b u = i
        · obtain ⟨u, rfl⟩ := hb
          simpa [sample, point, (h.disjoint _ _).symm, h.symm.left_inj.eq_iff] using
            (by decide : ∀ u : Fin 3, pack (fun r => decide (u = col r)) ∈ baseTables) u
        · have h0 : (fun r => sample r i) = fun _ => false := funext fun r =>
            decide_eq_false fun h' => h'.elim (fun e => ha ⟨_, e.symm⟩) (fun e => hb ⟨_, e.symm⟩)
          simpa only [h0, pack_const, Bool.false_eq_true, ↓reduceIte] using
            (by decide : (0 : Table) ∈ baseTables)
  obtain ⟨k, ws, hk, ht, hmem⟩ := table_trace p ρ sample hinput
  have hm : 238 ∈ ws := by
    simpa only [show value p ρ o ∘ sample = fun r => decide (row r ≠ col r) from
        funext fun r => h.correct (row r) (col r),
      (by decide : pack (fun r => decide (row r ≠ col r)) = 238)] using hmem o
  by_contra hlt
  cases ht with
  | nil => exact (by decide : 238 ∉ baseTables) hm
  | @cons _ k _ z hz tail =>
    obtain ⟨π, hz'⟩ := (by decide +kernel :
      ∀ z ∈ freshTables baseTables, ∃ π, relabel (symmetry π) z ∈ representatives) z hz
    obtain ⟨l, _, hl, tl, hm'⟩ := tail.relabel_to (symmetry π)
      (relabel (symmetry π) z :: baseTables)
      (fun x hx => (List.mem_cons.1 hx).elim
        (fun e => e ▸ nextTables_lt (by decide) (mem_freshTables.1 hz).1)
        ((by decide : ∀ x ∈ baseTables, x < 512) x))
      (fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _
          ((by decide +kernel : ∀ π, ∀ x ∈ baseTables, relabel (symmetry π) x ∈ baseTables) π x h)))
    have ht' := (by decide +kernel : ∀ π, relabel (symmetry π) 238 = 238) π ▸ hm' 238 hm
    exact Bool.false_ne_true ((search_representatives _ hz').symm.trans (tl.search ht' 3 (by lia)))

private theorem lower_of_search {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {o : Wire m g} {a b : Fin n → Fin m} (h : Represents p ρ o a b) (hn : 3 ≤ n) :
    2 * n ≤ #(keyGates p ρ) := by
  induction n, hn using Nat.le_induction generalizing ρ with
  | base => exact base_lower h
  | succ n hn ih =>
    obtain ⟨_, _, _, h', hcard⟩ := reduce h (by lia)
    grind [ih h']

end Crown

/-- A native De Morgan circuit (`Circuit Boolean.signature`, over `{const, not, and, or}`)
realizing the crown graph on one-hot pairs of `n ≥ 3` indices uses at least `2 * n` gates.
The two blocks occupy disjoint input wires in an arbitrary ambient input space `Fin m`, and
evaluation outside the promised one-hot pairs is arbitrary.

Formalizes OpenGoat's `PEqualNP.Outside.L_meta_17187` [OpenGoat2026Crown], generalizing the
fixed `2 * n` input space to arbitrary `m` with disjoint embeddings `a, b : Fin n → Fin m`
(recovered at `m = 2 * n`, `a = Fin.castAdd n`, `b = Fin.natAdd n`). Charging `not` gates is
essential: `2 * n - 1` binary `and`/`or` gates (or full fan-in-2 `B₂` gates) suffice. Compared
to `PEqualNP.MetaComplexity.FanInTwo`, which uses 0/1/2-input `{and, or, not}` gates with free
`false` on out-of-bounds wires, `Circuit Boolean.signature` has explicit `const` gates counted
in `c.size`; the proof bounds only non-constant, non-copy `KeyGate`s, so constant gates are not
relied upon. -/
theorem two_mul_le_size_of_computes_crown {m n : ℕ} {c : Circuit signature m 1}
    {a b : Fin n → Fin m} (hn : 3 ≤ n) (hdisjoint : ∀ u v, a u ≠ b v)
    (h : ∀ u v, c.eval interpretation (fun i => decide (i = a u ∨ i = b v)) 0 =
      decide (u ≠ v)) : 2 * n ≤ c.size := by
  have hp : Crown.Represents c.program PartialAssignment.empty (c.outputs 0) a b :=
    ⟨fun u v => by
        unfold Crown.value restricted
        rw [comp_apply, PartialAssignment.fill_empty]
        exact h u v,
      hdisjoint, fun _ => rfl, fun _ => rfl⟩
  exact (Crown.lower_of_search hp hn).trans (by
    simpa using (Finset.card_le_univ (s := Crown.keyGates c.program PartialAssignment.empty)))

end Cslib.Circuits.Boolean
