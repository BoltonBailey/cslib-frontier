/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.Initial
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.GroupProgram.GroupScript
public import CslibFrontier.Foundations.Algebra.BigOperators.WriteSteps
public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.MoveIdentity
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.PlayMoves
import CslibFrontier.Foundations.Algebra.BigOperators.PiFinset
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.List.ReduceOption

/-!
# Executions of a group and weighted sums of base parties

This file expresses the value of a group of parties after a plan (`Cut.Plan.groupValue`) as a sum
over sequential `WriteStep` executions (`groupSteps`, `groupValue_eq_exec`) and relates the
weighted sums of base-party simulations (`simSem`, `packSem`) to runs of the automaton and their
tape segments (`sideLetters`, `weightedSum_simSem`, `sum_map_packSem`).

## Main definitions

* `groupCells`, `baseCells`, `roleCells`: the cells of a group and the cells written by each base
  party and role.
* `initialContents`, `InitialFits`, `baseWriteStep`, `roleContents`, `roleWriteStep`,
  `groupSteps`: sequential write steps for base parties and roles.
* `sideLetters`: the letters that a run of the automaton writes on the sides of the tapes.

## Main results

* `roleCells_subset_groupCells`, `roleContents_new`: cell inclusion and role-content evaluation.
* `groupValue_eq_exec`: the value of a group as a sum over executions of its write steps.
* `sideLetters_channelSide`, `sum_length_sideLetters_le`, `length_sideLetters_le`: properties of
  letters written on tape sides.
* `weightedSum_simSem`, `exists_of_mem_simSem`, `one_of_mem_packSem`, `sum_map_packSem`: weighted
  sums and support characterizations for block simulations and base-party packing.

## References

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], Appendix J.3: the evaluator described in the
proof of Theorem J.3 (pp. 53–54). Ported from the source modules `Nc.Grp.GrpSteps`,
`Nc.Grp.GrpVal`, `Nc.Grp.SegSum`, `Nc.Grp.SumSeg`, `Nc.Grp.SumSim`, and `Nc.Grp.SumBase`.
-/

/-! ## The value of a group as a sum over executions -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cut Finset Tape

variable {F : Type*} {Γ S Q : Type} [CommSemiring F] [Fintype Γ] [DecidableEq Γ] [Fintype S]
  [DecidableEq S] [Fintype Q] [DecidableEq Q] {A' E K U0 U1 ub c : ℕ} {G : Type*} [DecidableEq G]
  {M : Moves F (K + K + A') E}

/-- The cells of the group `g`: the copies, at the parties of the group, of the units seen in the
end that they hold. -/
def groupCells (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (o : M.Channel → Fin U1)
    (grp : Fin (K + K + A') → G) (g : G) : Finset (Cell M U0 U1) :=
  {c | grp c.party = g ∧ c.unit ∈ Plan.seenAt n o E ∧
    Play.Holds (UnitId.holder M.channelParty) c.party c.unit}

@[simp] theorem mem_groupCells {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)}
    {o : M.Channel → Fin U1} {grp : Fin (K + K + A') → G} {g : G} {c : Cell M U0 U1} :
    c ∈ groupCells n o grp g ↔ grp c.party = g ∧ c.unit ∈ Plan.seenAt n o E ∧
      Play.Holds (UnitId.holder M.channelParty) c.party c.unit := by
  simp [groupCells]

/-- The cells that the base party `p` writes: its copies of the initial units seen in the end, if
it is in the group `g`. -/
def baseCells (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (o : M.Channel → Fin U1)
    (grp : Fin (K + K + A') → G) (g : G) (p : Fin (K + K)) : Finset (Cell M U0 U1) :=
  (groupCells n o grp g).filter fun c => c.party = Fin.castAdd A' p ∧ c.unit ∈ initialUnits n

/-- The cells that the role `r` writes: the copies at its party of the new units of its move seen
in the end, if its party is in the group `g`. -/
def roleCells (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (o : M.Channel → Fin U1)
    (grp : Fin (K + K + A') → G) (g : G) (r : M.Role) : Finset (Cell M U0 U1) :=
  (groupCells n o grp g).filter fun c => c.party = M.roleParty r ∧ c.unit ∈ newUnits M r.1 o

section Subset

variable {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)} {o : M.Channel → Fin U1}
  {grp : Fin (K + K + A') → G} {g : G}

theorem roleCells_subset_groupCells (r : M.Role) : roleCells n o grp g r ⊆ groupCells n o grp g :=
  filter_subset _ _

end Subset

/-- The contents that the base party `p` writes, for what it writes (`R`) and reads (`C`): unit
`k` of the string from `a` to `b` is unit `k` of the bit string of the segments that `p` writes
for `b` if `a = p`, and of the segments that `p` reads from `a` otherwise. New units are
absent. -/
@[expose] noncomputable def initialContents {N : Type*} (cb : Option Γ → BitString c)
    (R C : Option S → Fin (K + K) → List Γ) (p : Fin (K + K)) :
    UnitId (K + K) U0 N U1 → UnitContent ub
  | .init a b k => unitsOf ub (segmentString cb fun s => if a = p then R s b else C s a) k
  | .new _ _ => none

/-- The conditions on what the base party `p` writes (`R`) and reads (`C`), besides its weight:
the row data `ρ` are those of `R`, the strings from `p` to every party `b` and from `b` to `p`
have `n p b` and `n b p` units, and the string from `p` to itself has the same first `U0` units
as written and as read. -/
@[expose] noncomputable def InitialFits (ub U0 : ℕ) (cb : Option Γ → BitString c)
    (ρ : Option S → RowData (K + K))
    (n : Fin (K + K) → Fin (K + K) → ℕ) (p : Fin (K + K)) (R C : Option S → Fin (K + K) → List Γ) :
    Prop :=
  (∀ s, (ρ s).Ok (R s)) ∧ (∀ b, unitCount ub (segmentString cb fun s => R s b) = n p b) ∧
    (∀ b, unitCount ub (segmentString cb fun s => C s b) = n b p) ∧
    ∀ k : Fin U0, unitsOf ub (segmentString cb fun s => R s p) k =
      unitsOf ub (segmentString cb fun s => C s p) k

noncomputable instance (ub U0 : ℕ) (cb : Option Γ → BitString c) (ρ : Option S → RowData (K + K))
    (n : Fin (K + K) → Fin (K + K) → ℕ) (p : Fin (K + K)) (R C : Option S → Fin (K + K) → List Γ) :
    Decidable (InitialFits ub U0 cb ρ n p R C) := by
  unfold InitialFits
  infer_instance

/-- The contents that the role `r` writes for the indices and strings `ig` of its blocks: unit
`k` of a channel of the role is unit `k` of the string on the channel (`Cut.sideString`). -/
@[expose] noncomputable def roleContents (r : M.Role) {B : ℕ}
    (ig : Σ i : Fin B → (M.law r.1).Index,
      ∀ j (ν : (M.law r.1).ChannelAt r.2), BitString ((M.law r.1).length (i j) ν)) :
    UnitId (K + K) U0 M.Channel U1 → UnitContent ub
  | .init _ _ _ => none
  | .new ν k =>
      Function.extend (fun ν' : (M.law r.1).ChannelAt r.2 => (⟨r.1, ν'.val⟩ : M.Channel))
        (fun ν' => unitsOf ub (sideString (M.law r.1).label (fun i => (M.law r.1).length i ν') ig.1
          fun j => ig.2 j ν') k) (fun _ => none) ν

theorem roleContents_new (r : M.Role) {B : ℕ}
    (ig : Σ i : Fin B → (M.law r.1).Index,
      ∀ j (ν : (M.law r.1).ChannelAt r.2), BitString ((M.law r.1).length (i j) ν))
    (ν : (M.law r.1).ChannelAt r.2) (k : Fin U1) :
    roleContents (ub := ub) (U0 := U0) r ig (.new ⟨r.1, ν.val⟩ k) =
      unitsOf ub (sideString (M.law r.1).label (fun i => (M.law r.1).length i ν) ig.1
        fun j => ig.2 j ν) k := by
  rw [roleContents]
  exact Function.Injective.extend_apply
    (fun _ _ (h : (⟨r.1, _⟩ : M.Channel) = _) => Subtype.ext (eq_of_heq (Sigma.mk.inj h).2)) _ _ ν

section Steps

variable (mu : Letter S Unit Γ → Matrix Q Q F) (T : ℕ) (cb : Option Γ → BitString c)
  (P : Plan M U0 U1) (q : Fin (K + 1) → Q) (x : Fin K → List Γ)
  (ρ : Option S → Fin (K + K) → RowData (K + K)) (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1))
  (o : M.Channel → Fin U1) (grp : Fin (K + K + A') → G) (g : G)

/-- The step of the base party `p` of the group `g`: it chooses what `p` writes (`R`) and reads
(`C`), at most `T` letters for every party on every tape, with the weight of `p`
(`Cut.partyWeight`) under the conditions `InitialFits`, and writes the copies at `p` of the
initial units of the group (`initialContents`). It reads no cell. -/
@[expose] noncomputable def baseWriteStep (p : Fin (K + K)) :
    WriteStep F (Cell M U0 U1) (UnitContent ub) where
  Choice := (Option S → Fin (K + K) → List Γ) × (Option S → Fin (K + K) → List Γ)
  choices := (Fintype.piFinset fun _ => Fintype.piFinset fun _ => List.wordsLe Γ T) ×ˢ
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => List.wordsLe Γ T
  written := baseCells n o grp g p
  weight RC _ := if InitialFits ub U0 cb (fun s => ρ s p) (fun a b => n a b) p RC.1 RC.2 then
    partyWeight mu T q x p RC.1 RC.2 else 0
  contents RC _ c := initialContents cb RC.1 RC.2 p c.unit
  read := ∅

/-- The step of the role `r` of the group `g`: it chooses an index and the strings on the
channels of the role for each of the `count * ub` bits of the move, with the product of the
entries of the table of the role at the bits given at its slots, provided that these units are
present and that the strings on the channels have as many units as the outcome says; and it
writes the copies at the party of the role of the new units of the move (`roleContents`). It reads
the copies at its party of the units given at its slots. -/
@[expose] noncomputable def roleWriteStep (r : M.Role) :
    WriteStep F (Cell M U0 U1) (UnitContent ub) where
  Choice := Σ i : Fin (P.count n o r.1 * ub) → (M.law r.1).Index,
    ∀ j (ν : (M.law r.1).ChannelAt r.2), BitString ((M.law r.1).length (i j) ν)
  choices := univ
  written := roleCells n o grp g r
  weight ig y := if (∀ e : (M.law r.1).SlotAt r.2, ∀ u ∈ P.ids n o ⟨r.1, e.val⟩,
      y ⟨M.roleParty r, u⟩ ≠ none) ∧ ∀ ν : (M.law r.1).ChannelAt r.2,
      unitCount ub (sideString (M.law r.1).label (fun i => (M.law r.1).length i ν) ig.1
        fun j => ig.2 j ν) = o ⟨r.1, ν.val⟩ + 1 then
    ∏ j, (M.law r.1).table r.2 (ig.1 j) (fun e => (slotBits (P.count n o r.1)
      (P.ids n o ⟨r.1, e.val⟩) fun u => y ⟨M.roleParty r, u⟩).getD j false) (ig.2 j) else 0
  contents ig _ c := roleContents r ig c.unit
  read := univ.filter fun c => c.party = M.roleParty r ∧
    ∃ e : (M.law r.1).SlotAt r.2, c.unit ∈ P.given n o ⟨r.1, e.val⟩

/-- The steps of the group `g`: its base parties, then its roles in the order of the moves. -/
@[expose] noncomputable def groupSteps (ub : ℕ) :
    List (WriteStep F (Cell M U0 U1) (UnitContent ub)) :=
  (baseParties grp g).map (baseWriteStep mu T cb q x ρ n o grp g) ++
    (groupRoles grp g M).map (roleWriteStep P n o grp g)

end Steps

section Facts

variable {mu : Letter S Unit Γ → Matrix Q Q F} {T : ℕ} {cb : Option Γ → BitString c}
  {P : Plan M U0 U1} {q : Fin (K + 1) → Q} {x : Fin K → List Γ}
  {ρ : Option S → Fin (K + K) → RowData (K + K)} {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)}
  {o : M.Channel → Fin U1} {grp : Fin (K + K + A') → G} {g : G}

/-- The party of a role holds a new unit of its move exactly at the channels of the role. -/
private theorem holds_new_iff {r : M.Role} {ν : (M.law r.1).Channel} {k : Fin U1} :
    Play.Holds (UnitId.holder M.channelParty) (M.roleParty r)
        (.new ⟨r.1, ν⟩ k : UnitId (K + K) U0 M.Channel U1) ↔
      Play.Holds (M.law r.1).channelEnd r.2 ν := by
  simp only [Play.Holds, UnitId.holder, Moves.channelParty, Moves.channelRole, Moves.roleParty,
    (M.party_injective _).eq_iff]

private theorem writtenCells_groupSteps :
    WriteStep.writtenCells (groupSteps mu T cb P q x ρ n o grp g ub) = groupCells n o grp g := by
  ext ⟨a, u⟩
  simp only [WriteStep.mem_writtenCells, groupSteps, List.mem_append, List.mem_map]
  refine ⟨fun ⟨_, hs, hc⟩ => hs.elim (fun ⟨_, _, h⟩ => (mem_filter.1 (h ▸ hc)).1)
      fun ⟨_, _, h⟩ => (mem_filter.1 (h ▸ hc)).1, fun hc => ?_⟩
  obtain ⟨h1, h2, d, h3⟩ := mem_groupCells.1 hc
  dsimp only at h1 h2 h3
  subst h3
  rcases u with ⟨a', b', k⟩ | ⟨ν, k⟩
  · exact ⟨_, .inl ⟨_, mem_baseParties.2 h1, rfl⟩,
      mem_filter.2 ⟨hc, rfl, init_mem_initialUnits.2 (Plan.init_mem_seenAt.1 h2)⟩⟩
  · exact ⟨_, .inr ⟨M.channelRole ν d, mem_groupRoles.2 h1, rfl⟩,
      mem_filter.2 ⟨hc, rfl, new_mem_newUnits.2 ⟨rfl, (Plan.new_mem_seenAt.1 h2).2⟩⟩⟩

/-- **The steps of a group are sequential.** -/
private theorem sequential_groupSteps {cap : ℕ} (hP : P.Ok cap) :
    WriteStep.Sequential (groupSteps mu T cb P q x ρ n o grp g ub) := by
  have hread (r r' : M.Role) (h : r.1 ≤ r'.1) :
      Disjoint (roleWriteStep (ub := ub) P n o grp g r).read
        (roleWriteStep (ub := ub) P n o grp g r').written :=
    disjoint_left.2 fun ⟨_, u⟩ hc hc' => by
      obtain ⟨_, _, e, he⟩ := mem_filter.1 hc
      obtain ⟨_, _, hu, -⟩ := mem_newUnits.1 (mem_filter.1 hc').2.2
      exact (Plan.new_mem_seenAt.1 (hu ▸ (Plan.mem_cur.1
        (hP.given_subset n o ⟨r.1, e.val⟩ he)).1)).1.not_ge h
  refine WriteStep.Sequential.of_pairwise (List.pairwise_append.2 ⟨?_, ?_, ?_⟩) ?_
  · exact List.pairwise_map.2 ((nodup_baseParties grp g).imp fun hpp' =>
      ⟨disjoint_left.2 fun _ hc hc' =>
        hpp' (Fin.castAdd_injective _ _ ((mem_filter.1 hc).2.1.symm.trans (mem_filter.1 hc').2.1)),
        disjoint_empty_left _⟩)
  · refine List.pairwise_map.2 ((pairwise_groupRoles grp g M).imp fun {r r'} h =>
      ⟨disjoint_left.2 fun _ hc hc' => h.1 ?_, hread _ _ h.2⟩)
    rcases r, r' with ⟨⟨x, p⟩, ⟨x', p'⟩⟩
    obtain ⟨_, _, h2, -⟩ := mem_newUnits.1 (mem_filter.1 hc).2.2
    obtain rfl : x = x' := (new_mem_newUnits.1 (h2 ▸ (mem_filter.1 hc').2.2)).1
    exact congrArg (Sigma.mk x)
      (M.party_injective x ((mem_filter.1 hc).2.1.symm.trans (mem_filter.1 hc').2.1))
  · exact List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ =>
      ⟨disjoint_left.2 fun ⟨_, u⟩ hc hc' => match u with
        | .init .. => init_notMem_newUnits (mem_filter.1 hc').2.2
        | .new .. => new_notMem_initialUnits (mem_filter.1 hc).2.2, disjoint_empty_left _⟩
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs <;> obtain ⟨r, -, rfl⟩ := List.mem_map.1 hs
    · exact ⟨disjoint_empty_left _, fun _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩
    refine ⟨hread r r le_rfl, fun _ _ y y' hy => ⟨?_, fun _ _ => rfl⟩⟩
    have h (e : (M.law r.1).SlotAt r.2) (u) (hu : u ∈ P.ids n o ⟨r.1, e.val⟩) :
        y ⟨M.roleParty r, u⟩ = y' ⟨M.roleParty r, u⟩ :=
      hy _ (mem_filter.2 ⟨mem_univ _, rfl, e, Plan.mem_ids.1 hu⟩)
    have hs (e : (M.law r.1).SlotAt r.2) : slotBits (P.count n o r.1) (P.ids n o ⟨r.1, e.val⟩)
        (fun u => y ⟨M.roleParty r, u⟩) = slotBits (P.count n o r.1) (P.ids n o ⟨r.1, e.val⟩)
        (fun u => y' ⟨M.roleParty r, u⟩) :=
      congrArg (· ++ _) (List.flatMap_congr fun u hu => congrArg _ (h e u hu))
    simp only [roleWriteStep, hs]
    exact if_congr (and_congr_left' (forall_congr' fun e =>
      forall₂_congr fun u hu => by rw [h e u hu])) rfl rfl

/-- The cells that a base party of the group writes are its copies of the initial units of the
strings from and to it. -/
theorem mem_baseCells {p : Fin (K + K)} (hp : grp (Fin.castAdd A' p) = g)
    {c : Cell M U0 U1} : c ∈ baseCells n o grp g p ↔
      ∃ (a b : Fin (K + K)) (k : Fin U0), (k : ℕ) < n a b ∧ (a = p ∨ b = p) ∧
        c = ⟨Fin.castAdd A' p, .init a b k⟩ := by
  rcases c with ⟨q, ⟨a, b, k⟩ | ⟨ν, k⟩⟩
  · simp only [baseCells, mem_filter, mem_groupCells, Cell.mk.injEq, UnitId.init.injEq,
      init_mem_initialUnits, Plan.init_mem_seenAt, UnitId.holds_init]
    exact ⟨fun ⟨⟨_, hk, hh⟩, hq, _⟩ => ⟨a, b, k, hk, by grind, hq, rfl, rfl, rfl⟩,
      fun ⟨_, _, _, hk, hab, hq, ha, hb, hk'⟩ => by grind⟩
  · simp [baseCells, new_notMem_initialUnits]

/-- The cells that a role of the group writes are the copies at its party of the new units of
its channels. -/
theorem mem_roleCells {r : M.Role} (hr : grp (M.roleParty r) = g) {c : Cell M U0 U1} :
    c ∈ roleCells n o grp g r ↔ ∃ (ν : (M.law r.1).ChannelAt r.2) (k : Fin U1),
      k ≤ o ⟨r.1, ν.val⟩ ∧ c = ⟨M.roleParty r, .new ⟨r.1, ν.val⟩ k⟩ := by
  simp only [roleCells, mem_filter, mem_groupCells]
  refine ⟨fun ⟨⟨_, _, hh⟩, hpc, hu⟩ => ?_, fun ⟨ν, k, hk, hc⟩ => hc ▸
    ⟨⟨hr, Plan.new_mem_seenAt.2 ⟨r.1.isLt, hk⟩, holds_new_iff.2 ν.property⟩, rfl,
      new_mem_newUnits.2 ⟨rfl, hk⟩⟩⟩
  obtain ⟨ν, k, hu', hk⟩ := mem_newUnits.1 hu
  obtain ⟨_, _⟩ := c
  subst hpc hu'
  exact ⟨⟨ν, holds_new_iff.1 hh⟩, k, hk, rfl⟩

private theorem ite_ite_zero {P Q R : Prop} {_ : Decidable P} {_ : Decidable Q} {_ : Decidable R}
    {a : F} (h : P ∧ Q ↔ R) : (if P then (if Q then a else 0) else 0) = if R then a else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

/-- The factor of a base party is its table at the beginning, at its copies of the units. -/
private theorem factor_baseWriteStep {p : Fin (K + K)} (hp : grp (Fin.castAdd A' p) = g)
    {y : Cell M U0 U1 → UnitContent ub} (hy : ∀ c ∉ groupCells n o grp g, y c = none) :
    (baseWriteStep mu T cb q x ρ n o grp g p).factor y = initialTable mu T cb q x
      (fun s => ρ s p) (fun a b => n a b) p fun u => y ⟨Fin.castAdd A' p, u⟩ := by
  simp only [WriteStep.factor, baseWriteStep]
  rw [initialTable, ← sum_product']
  refine sum_congr rfl fun RC _ => ite_ite_zero ⟨fun ⟨hw, h1, h2, h3, h4⟩ => ?_,
    fun ⟨h1, h2, h3⟩ => ⟨fun c hc => ?_, h1, fun b => (h2 b).1, fun b => (h3 b).1,
      fun k => ((h2 p).2 k).symm.trans ((h3 p).2 k)⟩⟩
  · have key (a b : Fin (K + K)) (k : Fin U0) (hab : a = p ∨ b = p) :
        y ⟨Fin.castAdd A' p, .init a b k⟩ = unitsOf ub
          (segmentString cb fun s => if a = p then RC.1 s b else RC.2 s a) k := by
      by_cases hk : (k : ℕ) < n a b
      · exact hw _ ((mem_baseCells hp).2 ⟨a, b, k, hk, hab, rfl⟩)
      · rw [hy _ fun hc => hk (Plan.init_mem_seenAt.1 (mem_groupCells.1 hc).2.1), eq_comm,
          unitsOf_eq_none]
        rcases hab with rfl | rfl <;> split_ifs <;> simp_all
    exact ⟨h1, fun b => ⟨h2 b, fun k => by simpa using key p b k (.inl rfl)⟩,
      fun b => ⟨h3 b, fun k =>
        (key b p k (.inr rfl)).trans (by by_cases h : b = p <;> simp [h, h4 k])⟩⟩
  · obtain ⟨a, b, k, -, rfl | rfl, rfl⟩ := (mem_baseCells hp).1 hc
    · simp [initialContents, (h2 b).2 k]
    · by_cases hap : a = b <;> simp [initialContents, hap, (h2 b).2 k, (h3 a).2 k]

/-- The factor of a role is its table, at the copies of the units at its party. -/
private theorem factor_roleWriteStep {r : M.Role} (hr : grp (M.roleParty r) = g)
    {y : Cell M U0 U1 → UnitContent ub} (hy : ∀ c ∉ groupCells n o grp g, y c = none) :
    (roleWriteStep P n o grp g r).factor y =
      roleTableAt P n o r fun u => y ⟨M.roleParty r, u⟩ := by
  simp only [WriteStep.factor, roleWriteStep, roleTableAt, Cut.roleTable]
  split_ifs with hpres
  · rw [← univ_sigma_univ, sum_sigma]
    refine sum_congr rfl fun i _ => sum_congr rfl fun ig _ => ?_
    simp only [eq_true hpres, true_and]
    refine ite_ite_zero ⟨fun ⟨h, hc⟩ ν => ⟨hc ν, fun k => ?_⟩,
      fun h => ⟨fun c hc => ?_, fun ν => (h ν).1⟩⟩
    · dsimp only
      by_cases hk : k ≤ o ⟨r.1, ν.val⟩
      · exact (h _ ((mem_roleCells hr).2 ⟨ν, k, hk, rfl⟩)).trans (roleContents_new ..)
      · rw [hy _ fun hc => hk (Plan.new_mem_seenAt.1 (mem_groupCells.1 hc).2.1).2, eq_comm,
          unitsOf_eq_none, hc ν]
        exact Nat.succ_le_of_lt (not_le.1 hk)
    · obtain ⟨ν, k, -, rfl⟩ := (mem_roleCells hr).1 hc
      exact ((h ν).2 k).trans (roleContents_new r ⟨i, ig⟩ ν k).symm
  · exact sum_eq_zero fun _ _ => by simp only [eq_false hpres, false_and, ite_false, ite_self]

/-- The product of the factors of the steps is the product of the tables of the parties of the
group after the moves. -/
private theorem prod_factor {y : Cell M U0 U1 → UnitContent ub}
    (hy : ∀ c ∉ groupCells n o grp g, y c = none) :
    ((groupSteps mu T cb P q x ρ n o grp g ub).map fun s => s.factor y).prod =
      ∏ a with grp a = g, finalTable P mu T cb q x ρ n o a fun u => y ⟨a, u⟩ := by
  simp only [groupSteps, List.map_append, List.map_map, List.prod_append, finalTable, partyTable,
    prod_mul_distrib]
  congr 1
  · rw [← List.prod_toFinset _ (nodup_baseParties grp g), prod_filter, Fin.prod_univ_add]
    simp only [initialTables, Fin.addCases_left, Fin.addCases_right, ite_self, prod_const_one,
      mul_one, ← prod_filter]
    exact prod_congr (Finset.ext fun _ => by simp [mem_baseParties]) fun _ hp =>
      factor_baseWriteStep (by simpa using hp) hy
  · rw [← List.prod_toFinset _ (nodup_groupRoles grp g M), prod_comm]
    simp only [prod_ite_eq, mem_filter, mem_univ, true_and, ← prod_filter]
    exact prod_congr (Finset.ext fun _ => by simp [mem_groupRoles]) fun _ hr =>
      factor_roleWriteStep (by simpa using hr) hy

/-- **The value of a group is the sum over the executions of its steps**, from empty contents, of
the condition that the copies of the current units agree within the group and are the contents
`b` of the units shared with other groups. -/
theorem groupValue_eq_exec {cap : ℕ} (hP : P.Ok cap)
    (b : UnitId (K + K) U0 M.Channel U1 → UnitContent ub) :
    P.groupValue mu T cb q x ρ n o grp g b =
      WriteStep.exec (groupSteps mu T cb P q x ρ n o grp g ub)
      (fun y => if Play.GroupAgree (UnitId.holder M.channelParty) grp g (P.cur n o E) b
        (fun a u => y ⟨a, u⟩) then 1 else 0) fun _ => none := by
  rw [← WriteStep.sum_prod_factor_mul_eq_exec (sequential_groupSteps hP),
    writtenCells_groupSteps, Plan.groupValue, Play.groupValue_eq_sum_filter, sum_filter]
  refine sum_equiv ⟨fun z c => z c.party c.unit, fun y a u => y ⟨a, u⟩, fun _ => rfl, fun _ => rfl⟩
    (fun z => by
      simp only [Play.mem_groupContents, mem_filter, mem_univ, true_and, mem_groupCells]
      exact ⟨fun h c => h c.party c.unit, fun h a u => h ⟨a, u⟩⟩) fun z hz => by
    rw [Equiv.coe_fn_mk, prod_factor fun c hc => (Play.mem_groupContents.1 hz) c.party c.unit
      (by simpa using hc), mul_ite, mul_one, mul_zero]

end Facts

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end

/-! ## What a base party writes and reads -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cut Finset Interpreter Interpreter.Tree List.StairRefinement

/-! ### Cutting the letters of the tapes -/

section Cuts

variable {M : Type*} [AddCommMonoid M] {Γ : Type*} [Finite Γ] [DecidableEq Γ] (sep : List Bool)
  (code : Γ → List Bool) (T : ℕ)

/-- The sum over the cuts of the remaining letters `rest` is the sum over the number `j` of letters
that the partner at hand still takes before its segment is closed. -/
private theorem sum_map_cuts (G : List (List Bool) → M) (f : ℕ) (fs : List ℕ)
    (as out : List (List Bool)) :
    ∀ (rest : List (List Bool)) (tk : Bool) (cur : List Bool),
      ((cuts sep f tk cur fs as rest out).map G).sum =
        ∑ j ∈ range (rest.length + 1), if flagAllows f (tk || decide (0 < j)) then
          ((cutsClose sep ((rest.take j).reverse.flatten ++ cur) fs as (rest.drop j) out).map
            G).sum else 0
  | [], tk, cur => by
      simp only [cuts_eq, cutsTake, List.append_nil, List.length_nil, zero_add, range_one,
        sum_singleton, lt_self_iff_false, decide_false, Bool.or_false]
      split_ifs <;> simp
  | a :: rest, tk, cur => by
    rw [cuts_eq, List.map_append, List.sum_append, sum_range_succ', add_comm, cutsTake,
      sum_map_cuts G f fs as out rest true (a ++ cur)]
    congr 1
    · exact sum_congr rfl fun _ _ => by simp
    · split_ifs <;> simp_all

/-- The sum over segments `X` of the letters `l` that obey the flags `fl`, of a function of the
strings of the partners: the segment of every partner `b`, a separator, and the string `acc b`
that it has from the later tapes. -/
private noncomputable abbrev segSum {m : ℕ} (fl : Fin m → ℕ) (acc : Fin m → List Bool) (l : List Γ)
    (G : List (List Bool) → M) : M :=
  ∑ X ∈ Fintype.piFinset fun _ : Fin m => List.wordsLe Γ T,
    if cat X = l ∧ ∀ b, flagAllows (fl b) (decide (X b ≠ [])) then
      G (List.ofFn fun b => (X b).flatMap code ++ (sep ++ acc b)) else 0

/-- The sum over `cuts` for `m + 1` partners starting from a fresh partner. -/
private theorem sum_map_cuts_fresh {m : ℕ} (fl : Fin (m + 1) → ℕ) (acc : Fin (m + 1) → List Bool)
    (l : List Γ) (out : List (List Bool)) (G : List (List Bool) → M) (hl : l.length ≤ T) :
    ((cuts sep (fl (Fin.last m)) false (sep ++ acc (Fin.last m))
      (List.ofFn fun b => fl b.castSucc).reverse (List.ofFn fun b => acc b.castSucc).reverse
      (l.map code).reverse out).map G).sum =
      segSum sep code T fl acc l fun r => G (r ++ out) := by
  rw [sum_map_cuts, segSum, Cslib.ForMathlib.Fin.sum_piFinset_const_snoc]
  simp only [List.length_reverse, List.length_map, Bool.false_or, List.take_reverse,
    List.drop_reverse, List.reverse_reverse, ← List.map_drop, ← List.map_take, ← List.flatMap_def]
  have hcat (X : Fin m → List Γ) (Y : List Γ) :
      cat (Fin.snoc X Y : Fin (m + 1) → List Γ) = cat X ++ Y := by
    simp only [cat, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append,
      List.flatten_append, List.flatten_singleton]
  refine sum_of_injOn (fun j => l.drop (l.length - j))
    (fun j hj j' hj' e => by
      have := congrArg List.length e
      simp only [coe_range, Set.mem_Iio, List.length_drop] at hj hj' this; omega)
    (fun j _ => List.mem_wordsLe.2 ((List.length_drop ..).trans_le (by omega)))
    (fun Y _ hY => sum_eq_zero fun X _ => ite_eq_right_iff.2 fun ⟨h, _⟩ =>
      (hY ⟨Y.length, mem_coe.2 (mem_range.2 (by
        have := congrArg List.length h
        simp only [hcat, List.length_append] at this; omega)), by simp [← h, hcat]⟩).elim)
    fun j hj => ?_
  rw [mem_range] at hj
  have e1 : decide (l.drop (l.length - j) ≠ []) = decide (0 < j) := by
    simp only [decide_eq_decide, ne_eq, ← List.length_eq_zero_iff, List.length_drop]; omega
  have e2 (X : Fin m → List Γ) : cat X ++ l.drop (l.length - j) = l ↔
      cat X = l.take (l.length - j) := by
    rw [← List.append_left_inj (l.drop (l.length - j)) (s₁ := cat X), List.take_append_drop]
  simp only [hcat, e2, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, e1]
  split_ifs with hc
  · simp only [hc, and_true]
    cases m with
    | zero =>
      rw [Fintype.piFinset_of_isEmpty, Fintype.sum_unique]
      cases l.take (l.length - j) <;> simp [cutsClose, cat, Fin.snoc]
    | succ m =>
      simp only [List.ofFn_succ', List.concat_eq_append, List.reverse_append,
        List.reverse_singleton, List.singleton_append, cutsClose, List.headD_cons, List.tail_cons]
      simpa only [segSum, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
        List.concat_eq_append, List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using
        sum_map_cuts_fresh (fun b => fl b.castSucc) (fun b => acc b.castSucc)
          (l.take (l.length - j)) _ G ((List.length_take ..).trans_le (by omega))
  · simp [hc]

/-- **The sum over the cuts of the letters `l i` of the tapes `i`**, the last tape first, for
partners with the flags `fl i` and the strings `acc` from the later tapes. -/
private theorem sum_map_cutTapes {F : Type} [CommRing F] {m : ℕ} (hm : 0 < m) :
    ∀ {N : ℕ} (fl : Fin N → Fin m → ℕ) (l : Fin N → List Γ), (∀ i, (l i).length ≤ T) →
      ∀ (acc : Fin m → List Bool) (G : List (List Bool) → M),
      ((cutTapes F sep (List.ofFn fun i => ⟨(List.ofFn (fl i.rev)).reverse,
        ((l i.rev).map code).reverse⟩) (List.ofFn acc).reverse).map Prod.snd |>.map G).sum =
        ∑ X ∈ Fintype.piFinset fun _ : Fin N => Fintype.piFinset fun _ : Fin m =>
          List.wordsLe Γ T, if ∀ i, cat (X i) = l i ∧ ∀ b, flagAllows (fl i b) (decide (X i b ≠ []))
          then G (List.ofFn fun b =>
            (List.ofFn fun i => (X i b).flatMap code ++ sep).flatten ++ acc b).reverse else 0
  | 0, _, _, _, _, _ => by simp [Fintype.piFinset_of_isEmpty, cutTapes]
  | N + 1, fl, l, hl, acc, G => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [List.ofFn_succ, show cutTapes F sep (_ :: _) _ =
      (cutTape F sep _ _).weightedBind (cutTapes F sep _) from rfl,
      List.map_snd_weightedBind, List.sum_map_flatMap, Cslib.ForMathlib.Fin.sum_piFinset_const_snoc,
      cutTape, List.map_map, List.map_map]
    simp only [Function.comp_def, Fin.rev_zero, Fin.rev_succ]
    rw [List.ofFn_succ' (n := m') (f := fl (Fin.last N)), List.ofFn_succ' (n := m') (f := acc)]
    simp only [List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, tapeCuts, List.headD_cons, List.tail_cons]
    rw [sum_map_cuts_fresh sep code T (fl (Fin.last N)) acc (l (Fin.last N)) [] _ (hl _)]
    refine sum_congr rfl fun Y _ => ?_
    simp only [List.append_nil]
    rw [sum_map_cutTapes hm (fun i => fl i.castSucc) (fun i => l i.castSucc) (fun i => hl _)]
    simp only [Fin.forall_fin_succ' (n := N), Fin.snoc_castSucc, Fin.snoc_last,
      List.ofFn_succ' (n := N), List.concat_eq_append, List.flatten_append, List.flatten_singleton,
      List.append_assoc]
    split_ifs with h
    · simp only [h, forall_const, and_true]
    · simp only [h, and_false, ite_false, sum_const_zero]

end Cuts

/-! ### Simulating the automaton -/

section Sim

variable {Γ S : Type} [DecidableEq S]

/-- The letters that a run of the automaton writes on the side `d` of the tape `s`, in order. The
input channel is the side `true` of the tape `none`, and the side `false` of `none` gets no
letter. -/
@[expose] def sideLetters (u : List (Tape.Letter S Unit Γ)) (z : Option S × Bool) : List Γ :=
  Automata.Weighted.proj (u.reduceOption.map fun a => (channelSide a.1, a.2)) z

/-- The letters on the side of a channel are the letters that the run emits on the channel. -/
theorem sideLetters_channelSide (u : List (Tape.Letter S Unit Γ)) (ch : Tape.Ch S Unit) :
    sideLetters u (channelSide ch) = Tape.emit u ch := by
  have hinj : Function.Injective (channelSide : Tape.Ch S Unit → _) := by
    rintro (⟨s, d⟩ | ⟨⟨⟩⟩) (⟨s', d'⟩ | ⟨⟨⟩⟩) h <;> simp_all [channelSide]
  simp [sideLetters, Tape.emit, Automata.Weighted.proj, List.filter_map, Function.comp_def,
    hinj.eq_iff]

theorem sideLetters_none_false (u : List (Tape.Letter S Unit Γ)) :
    sideLetters u (none, false) = [] := by
  simp only [sideLetters, Automata.Weighted.proj, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp]
  rintro _ ⟨⟨s, d⟩ | ⟨⟨⟩⟩, a⟩ - rfl <;> simp [channelSide]

/-- A run writes at most as many letters on a side of a tape as it has steps. -/
theorem length_sideLetters_le (u : List (Tape.Letter S Unit Γ)) (z : Option S × Bool) :
    (sideLetters u z).length ≤ u.length :=
  (List.length_map _).trans_le ((List.length_filter_le _ _).trans
    ((List.length_map _).trans_le (List.reduceOption_length_le u)))

variable [Fintype S]

/-- A run writes at most as many letters on the sides `d` of all tapes as it has steps. -/
theorem sum_length_sideLetters_le (u : List (Tape.Letter S Unit Γ)) (d : Bool) :
    ∑ s, (sideLetters u (s, d)).length ≤ u.length :=
  (sum_le_sum fun s _ => single_le_sum (f := fun d => (sideLetters u (s, d)).length)
    (fun _ _ => Nat.zero_le _) (mem_univ d)).trans ((Fintype.sum_prod_type _).symm.trans_le
      ((Automata.Weighted.sum_length_proj _).trans_le
        ((List.length_map _).trans_le (List.reduceOption_length_le u))))


/-- What the run `u` pushes on an output list are the codes of its letters on the side of the
list, the last first. -/
private theorem flatMap_letterPush {c : ℕ} (cb : Option Γ → Fin c → Bool)
    (u : List (Tape.Letter S Unit Γ)) (j : Fin (tapeCount S + tapeCount S)) :
    u.reverse.flatMap (letterPush cb · j) =
      ((sideLetters u (outputSide j)).map (letterCode cb)).reverse := by
  induction u with
  | nil => simp [sideLetters, Automata.Weighted.proj]
  | cons z u ih =>
    rw [List.reverse_cons, List.flatMap_append, ih, List.flatMap_singleton]
    rcases z with _ | ⟨ch, a⟩
    · simp [letterPush, sideLetters]
    · simp only [letterPush, sideLetters, List.reduceOption_cons_of_some, List.map_cons,
        Automata.Weighted.proj_cons]
      split_ifs <;> simp

variable {F : Type} [CommRing F] {θ : List Bool → F} {Q : Type} [Fintype Γ] [Fintype Q] {c : ℕ}

private theorem exists_of_mem_run_simTable (mu : Tape.Letter S Unit Γ → Matrix Q Q F)
    (cb : Option Γ → Fin c → Bool) :
    ∀ {k : ℕ} {s : Transducer.State (Fintype.card Q) 0 (tapeCount S + tapeCount S) (List Bool)}
      {r : F × Transducer.State (Fintype.card Q) 0 (tapeCount S + tapeCount S) (List Bool)},
      r ∈ Transducer.run θ (simTable θ mu cb) k s → ∃ u : List (Tape.Letter S Unit Γ),
        u.length = k ∧ ∀ j, r.2.outputs j = u.reverse.flatMap (letterPush cb · j) ++ s.outputs j
  | 0, s, r, h => ⟨[], rfl, fun _ => by simp_all [Transducer.run_zero]⟩
  | k + 1, s, r, h => by
    obtain ⟨a, ha, r, hr, rfl⟩ := List.mem_weightedBind_iff.1 h
    obtain ⟨u, hu, hr'⟩ := exists_of_mem_run_simTable mu cb hr
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 ho
    exact ⟨z.1 :: u, by simp [hu], fun j => by simp [hr', Transducer.Choice.apply]⟩

/-- The output lists of a simulation are the codes of the letters of a run of `T` steps on the
sides of the tapes, the last first. -/
theorem exists_of_mem_simSem (mu : Tape.Letter S Unit Γ → Matrix Q Q F)
    (cb : Option Γ → Fin c → Bool) {T : ℕ} {qa qb : Fin (Fintype.card Q)} {r : F × Outputs S}
    (h : r ∈ simSem θ mu cb T qa qb) : ∃ u : List (Tape.Letter S Unit Γ), u.length = T ∧
      r.2 = fun j => ((sideLetters u (outputSide j)).map (letterCode cb)).reverse := by
  obtain ⟨a, ha, r', hr', rfl⟩ := List.mem_weightedBind_iff.1 h
  obtain ⟨u, hu, hout⟩ := exists_of_mem_run_simTable mu cb ha
  obtain ⟨-, rfl⟩ : a.2.control = qb ∧ r' = (1, a.2.outputs) := by simpa using hr'
  exact ⟨u, hu, by simpa [← flatMap_letterPush] using funext hout⟩

variable [DecidableEq Q]

/-- The runs of the automaton as a transducer, from the state `q`. -/
private theorem weightedSum_run_simTable (mu : Tape.Letter S Unit Γ → Matrix Q Q F)
    (cb : Option Γ → Fin c → Bool) (hmu : ∀ z q q', ∃ e : WE, e.val θ = mu z q q') :
    ∀ (k : ℕ) (q : Q) (out : Outputs S)
      (H : Transducer.State (Fintype.card Q) 0 (tapeCount S + tapeCount S) (List Bool) → F),
      (Transducer.run θ (simTable θ mu cb) k ⟨Fintype.equivFin Q q, Fin.elim0, out⟩).weightedSum H =
        ∑ u : Fin k → Tape.Letter S Unit Γ, ∑ q', ((List.ofFn u).map mu).prod q q' *
          H ⟨Fintype.equivFin Q q', Fin.elim0,
            fun j => (List.ofFn u).reverse.flatMap (letterPush cb · j) ++ out j⟩
  | 0, q, out, H => by simp [Transducer.run_zero, Matrix.one_apply]
  | k + 1, q, out, H => by
    rw [Transducer.weightedSum_run_succ _ rfl, Fintype.sum_prod_type,
      ← (Fin.consEquiv fun _ => Tape.Letter S Unit Γ).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    have helim : (fun i : Fin 0 => (Fin.elim0 i : List Bool).tail) = Fin.elim0 := funext (·.elim0)
    sum_ring [Transducer.Choice.apply, val_termOf (hmu _ _ _), Equiv.symm_apply_apply, helim,
      weightedSum_run_simTable mu cb hmu k, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ, List.map_cons, List.prod_cons, Matrix.mul_apply, List.reverse_cons,
      List.flatMap_append, List.flatMap_singleton, List.append_assoc]

/-- **The sum over a simulation**: the sum over the runs `u` of `T` steps of the weight of the
run from `q` to `q'` times `G` at the codes of the letters of `u` on the sides of the tapes. -/
theorem weightedSum_simSem (mu : Tape.Letter S Unit Γ → Matrix Q Q F)
    (cb : Option Γ → Fin c → Bool) (hmu : ∀ z q q', ∃ e : WE, e.val θ = mu z q q') (T : ℕ)
    (q q' : Q) (G : Outputs S → F) :
    (simSem θ mu cb T (Fintype.equivFin Q q) (Fintype.equivFin Q q')).weightedSum G =
      ∑ u : Fin T → Tape.Letter S Unit Γ, ((List.ofFn u).map mu).prod q q' *
        G fun j => ((sideLetters (List.ofFn u) (outputSide j)).map (letterCode cb)).reverse := by
  rw [simSem, List.weightedSum_weightedBind, weightedSum_run_simTable mu cb hmu]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single q' (fun q'' _ h => by simp [(Fintype.equivFin Q).injective.ne h]) (by simp)]
  simp [flatMap_letterPush]

end Sim

/-! ### What a base party writes and reads -/

section Pack

variable {F : Type} [CommRing F] {Γ S : Type} [Finite Γ] [DecidableEq Γ] [Fintype S]
  [DecidableEq S] {c T : ℕ} {M' : Type*} [AddCommMonoid M']

omit [Finite Γ] [DecidableEq Γ] [DecidableEq S] in
/-- The bit string of segments on all tapes, as the codes of their letters with separators. -/
private theorem segmentString_eq (cb : Option Γ → Fin c → Bool) (Y : Option S → List Γ) :
    segmentString cb Y =
      (tapes S).flatMap fun s => (Y s).flatMap (letterCode cb) ++ separator cb := by
  simp only [segmentString, bitsOf, joinSegments, List.flatMap_assoc, List.flatMap_append,
    List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil, separator, tapes]
  rfl

/-- **The sum over cutting and writing the letters `l s` of all tapes `s`**, the last tape first,
for partners with the flags `fl s`, each partner starting from the closing bit `1`. -/
private theorem sum_map_cutPut_tapes (cb : Option Γ → Fin c → Bool) {m : ℕ} (hm : 0 < m)
    (ub : ℕ) (kss : List (List (List Bool))) (t : Tree)
    (fl : Option S → Fin m → ℕ) (l : Option S → List Γ) (hl : ∀ s, (l s).length ≤ T)
    (G : Tree → M') :
    (((cutPut F (separator cb) ub (List.ofFn fun i : Fin (tapeCount S) =>
      ⟨(List.ofFn (fl ((tapes S).get i.rev))).reverse,
        ((l ((tapes S).get i.rev)).map (letterCode cb)).reverse⟩) m kss t).map Prod.snd).map
      G).sum =
      ∑ X ∈ Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin m => List.wordsLe Γ T,
        if ∀ s, cat (X s) = l s ∧ ∀ b, flagAllows (fl s b) (decide (X s b ≠ [])) then
          ((putStrings ub kss (List.ofFn fun b => segmentString cb (fun s => X s b) ++ [true])
            t).map G).sum else 0 := by
  let e : Fin (tapeCount S) ≃ Option S := (nodup_toList _).getEquivOfForallMemList _ fun s =>
    mem_toList.2 (mem_univ s)
  have hmap (s : List (List Bool)) :
      ((putStrings ub kss s.reverse t).map ((1 : F), ·)).map Prod.snd =
        putStrings ub kss s.reverse t := by simp [Function.comp_def]
  rw [cutPut, List.map_snd_weightedBind, List.sum_map_flatMap,
    show List.replicate m [true] = (List.ofFn fun _ : Fin m => [true]).reverse by simp]
  simp only [hmap]
  rw [sum_map_cutTapes (separator cb) (letterCode cb) T hm (fun i => fl ((tapes S).get i))
      (fun i => l ((tapes S).get i)) fun i => hl _]
  refine sum_equiv (e.arrowCongr (Equiv.refl _)) (fun X => by simpa [Fintype.mem_piFinset] using
    (e.symm.forall_congr_right (q := fun i => ∀ b, (X i b).length ≤ T)).symm) fun X _ => ?_
  have hs (b : Fin m) :
      (List.ofFn fun i => (X i b).flatMap (letterCode cb) ++ separator cb).flatten =
      (tapes S).flatMap fun s => (X (e.symm s) b).flatMap (letterCode cb) ++ separator cb := by
    rw [List.flatMap_def, ← List.ofFn_getElem_eq_map]
    exact congrArg List.flatten (congrArg List.ofFn (funext fun i =>
      congrArg (fun j => (X j b).flatMap (letterCode cb) ++ separator cb)
        (e.symm_apply_apply i).symm))
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id,
    ← e.forall_congr_right (q := fun s => cat (X (e.symm s)) = l s ∧ _), e.symm_apply_apply,
    segmentString_eq, hs, List.reverse_reverse]
  rfl

omit [Finite Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] in
/-- The flags of a row allow the segments of the partners exactly when the segments fit the row
data, if a row that is not empty has its first partner before its last one. -/
private theorem forall_flagAllows_rowFlag {A : ℕ} {d : RowData A}
    (hd : d.empty = false → d.first ≤ d.last) {X : Fin A → List Γ} :
    (∀ b, flagAllows (rowFlag d b) (decide (X b ≠ [])) = true) ↔ d.Ok X := by
  cases he : d.empty
  · have hfl := hd he
    simp only [RowData.Ok, rowFlag, he, Bool.false_eq_true, ite_false]
    exact ⟨fun h => ⟨by simpa [flagAllows] using h d.first, by simpa [flagAllows] using h d.last,
      fun b hb => by
        have := h b
        split_ifs at this <;> grind [flagAllows]⟩,
      fun ⟨h1, h2, h3⟩ b => by split_ifs <;> grind [flagAllows]⟩
  · simp [RowData.Ok, rowFlag, he, flagAllows]

private theorem one_of_mem_cutTapes (sep : List Bool) :
    ∀ (items : List CutItem) (accs : List (List Bool)), ∀ q ∈ cutTapes F sep items accs, q.1 = 1
  | [], _ => by simp [cutTapes]
  | _ :: items, _ => List.fst_eq_one_of_mem_weightedBind (by simp [cutTape])
      (one_of_mem_cutTapes sep items)

omit [DecidableEq S] in
/-- All weights of what a base party writes and reads are `1`. -/
theorem one_of_mem_packSem (sep : List Bool) (ub : ℕ) (B : Body) (o : Outputs S)
    (t : Tree) : ∀ q ∈ packSem F sep ub B o t, q.1 = 1 :=
  List.fst_eq_one_of_mem_weightedBind
    (List.fst_eq_one_of_mem_weightedBind (one_of_mem_cutTapes sep _ _) (by simp))
    fun _ => List.fst_eq_one_of_mem_weightedBind (one_of_mem_cutTapes sep _ _) (by simp)

variable {A' E K U0 U1 ub : ℕ} {M : Moves F (K + K + A') E}

/-- **What a base party writes and reads.** If the base party `p` has the letters `w (s, d)` on
the side `d` of every tape `s`, at most `T` on each, the sum of `G` over the tries after it has cut
the letters and written the units of the strings that it writes and reads is the sum over the
segments `R` that it writes, which fit its row data, and `C` that it reads, of the sum over
writing the units of their strings. -/
theorem sum_map_packSem (cb : Option Γ → Fin c → Bool)
    (ρ : Option S → Fin (K + K) → RowData (K + K)) (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1))
    (key : Cell M U0 U1 → List Bool) (dkey : Fin (K + K) × Fin U0 → List Bool) {p : Fin (K + K)}
    (hρ : ∀ s, (ρ s p).empty = false → (ρ s p).first ≤ (ρ s p).last)
    {w : Option S × Bool → List Γ} (hw : ∀ z, (w z).length ≤ T) {o : Outputs S}
    (ho : ∀ j, o j = ((w (outputSide j)).map (letterCode cb)).reverse) (t : Tree)
    (G : Tree → M') :
    (((packSem F (separator cb) ub (baseBody ρ n key dkey p) o t).map Prod.snd).map G).sum =
      ∑ R ∈ Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin (K + K) =>
        List.wordsLe Γ T, if (∀ s, cat (R s) = w (s, false)) ∧ ∀ s, (ρ s p).Ok (R s) then
          ((putStrings ub (baseBody ρ n key dkey p).writeKeys
            (List.ofFn fun b => segmentString cb (fun s => R s b) ++ [true]) t).map fun t₁ =>
            ∑ C ∈ Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin (K + K) =>
              List.wordsLe Γ T, if ∀ s, cat (C s) = w (s, true) then
                ((putStrings ub (baseBody ρ n key dkey p).readKeys
                  (List.ofFn fun b => segmentString cb (fun s => C s b) ++ [true]) t₁).map G).sum
              else 0).sum
        else 0 := by
  have hwi : writeItems (baseBody ρ n key dkey p).flags o = List.ofFn fun i : Fin (tapeCount S) =>
      ⟨(List.ofFn fun b => rowFlag (ρ ((tapes S).get i.rev) p) b).reverse,
        ((w ((tapes S).get i.rev, false)).map (letterCode cb)).reverse⟩ :=
    congrArg List.ofFn (funext fun i => by
      simp [baseBody, ho, outputSide,
        List.getElem?_eq_getElem (Nat.sub_lt ((Nat.zero_le _).trans_lt i.isLt) (Nat.succ_pos _))])
  have hri : readItems (K + K) o = List.ofFn fun i : Fin (tapeCount S) =>
      ⟨(List.ofFn fun _ : Fin (K + K) => 2).reverse,
        ((w ((tapes S).get i.rev, true)).map (letterCode cb)).reverse⟩ := by
    simp [readItems, ho, outputSide, -Fin.natAdd_eq_addNat]
  rw [packSem, List.map_snd_weightedBind, List.sum_map_flatMap,
    show (baseBody ρ n key dkey p).writeKeys.length = K + K from List.length_ofFn, hwi,
    sum_map_cutPut_tapes cb (Fin.pos p) ub _ t (fun s b => rowFlag (ρ s p) b)
      (fun s => w (s, false)) fun s => hw _]
  refine sum_congr rfl fun R _ => ?_
  simp only [forall_and, forall_flagAllows_rowFlag (hρ _)]
  congr! 4 with _ t₁
  rw [hri, sum_map_cutPut_tapes cb (Fin.pos p) ub _ t₁ (fun _ _ => 2)
    (fun s => w (s, true)) fun s => hw _]
  simp [flagAllows]

end Pack

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end
