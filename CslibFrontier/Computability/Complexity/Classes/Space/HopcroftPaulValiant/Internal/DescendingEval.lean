/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.Descending
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.PebblingWords
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.SavitchWalk
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant.Parameters
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Internal descending-DAG Savitch pebbling-walk evaluator

Shared coupled Savitch walk-and-table state (`jointWalkInit`, `jointWalkStep`), per-step
invariants, and the budget-parameterized native descending-DAG evaluator.

## Main definitions

* `Cslib.Complexity.HopcroftPaulValiant.Internal.jointWalkInit`: initial walk and empty table.
* `Cslib.Complexity.HopcroftPaulValiant.Internal.jointWalkStep`: coupled Savitch walk/table step.

## Main results

* `Cslib.Complexity.HopcroftPaulValiant.Internal.lookup_eq_of_joint_walk`: completed table lookup.
* `Cslib.Complexity.HopcroftPaulValiant.Internal.jointWalk_iterate_bounds`: walk/table invariants.
* `Cslib.Complexity.HopcroftPaulValiant.Internal.eval_descending_of_blackPebblable`: native
  descending-DAG evaluation from any computable black-pebbling budget.
-/

public section

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.Pebbling Cslib.Reachability

namespace Cslib.Complexity.HopcroftPaulValiant.Internal

attribute [local fun_prop] Descending.budget_diffIndex Descending.budget_getD_diffIndex
  Descending.budget_lookup Descending.budget_erase

/-! ### Shared walk, `diffIndex`, and pebble-table invariants -/

/-- `Descending.diffIndex u v` never exceeds `u.length`. -/
theorem diffIndex_le_length (u v : List Bool) : Descending.diffIndex u v ≤ u.length := by
  unfold Descending.diffIndex
  cases hf : (List.range u.length).find? fun i => u.getD i false != v.getD i false with
  | none => exact le_rfl
  | some j => exact (List.mem_range.mp (List.mem_of_find?_eq_some hf)).le

/-- Singleton indicator list as `List.ofFn`. -/
theorem indicatorSingleton_eq_ofFn {n t : ℕ} (ht : t < n) :
    Cslib.BitString.indicatorList {⟨t, ht⟩} = List.ofFn fun i : Fin n => decide (i.val = t) := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [Cslib.BitString.indicatorList, List.getElem_ofFn, Finset.mem_singleton, Fin.ext_iff]

/-- Initial joint `(Walk.State, table)` starting from the empty configuration and targeting `v`. -/
@[expose] def jointWalkInit (N : ℕ) (v : Fin N) : Walk.State × List (ℕ × List Bool) :=
  ((List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)]), [])

/-- One coupled step advancing Savitch's pebbling walk and updating the `(vertex, value)` table. -/
@[expose] def jointWalkStep {d : ℕ} (child : ℕ → Fin d → ℕ)
    (gates : ℕ → (Fin d → List Bool) → List Bool) (source : List Bool) (pebbles N : ℕ) :
    Walk.State × List (ℕ × List Bool) → Walk.State × List (ℕ × List Bool) :=
  fun (st, tbl) =>
    let st' := Walk.step (wordStep (Descending.ready child) pebbles) N st
    (st', Descending.tableStep child gates source pebbles st.1 st'.1 tbl)

private theorem length_encTable_bound {N : ℕ} (value : ℕ → List Bool) {C : Finset (Fin N)}
    {tbl : List (ℕ × List Bool)} (hholds : Descending.Holds value C tbl) {B : ℕ}
    (hB : ∀ i < N, (value i).length ≤ B) :
    (Descending.encTable tbl).length ≤ tbl.length * (4 * N.size + 2 * B + 3) := by
  refine (length_encList_le (encProd encNat encBits) tbl (b := 2 * N.size + B + 1)
    fun q hq => ?_).trans_eq (by ring)
  obtain ⟨v, _, hv⟩ := (hholds.mem_keys q.1).1 (List.mem_map_of_mem hq)
  have hq1 : (encNat q.1).length ≤ N.size :=
    hv ▸ (length_encNat_mono (Nat.le_of_lt v.isLt)).trans (length_encNat_eq_size N).le
  have hq2 : q.2.length ≤ B := (hholds.value_eq q hq).symm ▸ hv ▸ hB v v.isLt
  enc_len

section JointWalk

variable {d : ℕ} (child : ℕ → Fin d → ℕ) (gates : ℕ → (Fin d → List Bool) → List Bool)
  (source : List Bool) (pebbles N : ℕ)

private theorem jointWalkStep_fst (s : Walk.State × List (ℕ × List Bool)) (j : ℕ) :
    ((jointWalkStep child gates source pebbles N)^[j] s).1 =
      (Walk.step (wordStep (Descending.ready child) pebbles) N)^[j] s.1 :=
  Function.Semiconj.iterate_right (f := Prod.fst) (fun _ => rfl) j s

variable (value : ℕ → List Bool) (hchild : ∀ i, 0 < i → ∀ a, child i a < i)
  (hzero : value 0 = source)
  (hsucc : ∀ i, 0 < i → i < N → value i = gates i fun a => value (child i a))
include hchild hzero hsucc

/-- At the end of the `2 ^ (N + 1) - 1`-step joint walk, `v` is stored with value `value v`. -/
theorem lookup_eq_of_joint_walk {v : Fin N}
    (hreach : Reachability.reach (wordStep (Descending.ready child) pebbles) N N
      (List.replicate N false) (Cslib.BitString.indicatorList {v}) = true) :
    ((((jointWalkStep child gates source pebbles N)^[2 ^ (N + 1) - 1]
      (jointWalkInit N v)).2).lookup (v : ℕ)) = some (value v) := by
  let edge := wordStep (Descending.ready child) pebbles
  let initS := jointWalkInit N v
  refine Descending.lookup_eq_of_tableStep (s := pebbles) child gates source hchild hzero hsucc
    (fun j => ((Walk.step edge N)^[j] initS.1).1)
    (fun j => ((jointWalkStep child gates source pebbles N)^[j] initS).2) (2 ^ (N + 1) - 1)
    (fun j _ => (Walk.width_iterate edge (w := N) (s := initS.1)
      ⟨List.length_replicate, by simp [initS, jointWalkInit]⟩ j).1)
    rfl (fun j _ => (Walk.eq_or_edge_iterate (d := N) List.length_replicate
      (Cslib.BitString.length_indicatorList _) hreach j).imp Eq.symm id)
    rfl (fun j _ => by
      rw [Function.iterate_succ_apply']
      dsimp only [jointWalkStep]
      rw [jointWalkStep_fst, Function.iterate_succ_apply'])
    (by
      dsimp only [initS, jointWalkInit]
      rw [Walk.iterate_step_run])

private theorem holds_joint_walk {v : Fin N}
    (hreach : Reachability.reach (wordStep (Descending.ready child) pebbles) N N
      (List.replicate N false) (Cslib.BitString.indicatorList {v}) = true) (j : ℕ) :
    let cur := (jointWalkStep child gates source pebbles N)^[j] (jointWalkInit N v)
    Descending.Holds (N := N) value (Cslib.BitString.supportOfList N cur.1.1) cur.2 ∧
      cur.2.length ≤ pebbles := by
  let edge := wordStep (Descending.ready child) pebbles
  let initS := jointWalkInit N v
  let stepFn := jointWalkStep child gates source pebbles N
  have hw (k : ℕ) := (Walk.width_iterate edge (w := N) (s := initS.1)
    ⟨List.length_replicate, by simp [initS, jointWalkInit]⟩ k).1
  induction j with
  | zero =>
    exact ⟨by simpa [initS, jointWalkInit, ← Cslib.BitString.indicatorList_empty] using
      Descending.holds_nil, Nat.zero_le _⟩
  | succ j ih =>
    have he := (Walk.eq_or_edge_iterate (d := N) List.length_replicate
      (Cslib.BitString.length_indicatorList _) hreach j).imp Eq.symm id
    have hw2 := hw (j + 1)
    rw [Function.iterate_succ_apply' (Walk.step edge N) j] at hw2 he
    have hfst : (stepFn^[j] initS).1 = (Walk.step edge N)^[j] initS.1 := jointWalkStep_fst ..
    rw [Function.iterate_succ_apply' stepFn j initS]
    dsimp only [stepFn, jointWalkStep] at ih ⊢
    rw [hfst] at ih ⊢
    exact ⟨Descending.holds_tableStep_of_wordStep child gates source hchild hzero hsucc
      (hw j) hw2 he ih.1, Descending.length_tableStep_le child gates source ih.2⟩

/-- Unified per-step encoding, `Holds`, width, and stack-level invariants for `jointWalkStep`. -/
theorem jointWalk_iterate_bounds (B : ℕ) (hval_len : ∀ i < N, (value i).length ≤ B) {v : Fin N}
    (hreach : Reachability.reach (wordStep (Descending.ready child) pebbles) N N
      (List.replicate N false) (Cslib.BitString.indicatorList {v}) = true) (j : ℕ)
    {word : List Bool} {stack : List (List Bool × ℕ)} {tbl : List (ℕ × List Bool)}
    (hcur : (jointWalkStep child gates source pebbles N)^[j] (jointWalkInit N v) =
      ((word, stack), tbl)) :
    (Walk.encState (word, stack)).length ≤ 6 * ((N + 1) * (N + N + 1)) ∧
      (Descending.encTable tbl).length ≤ pebbles * (4 * N.size + 2 * B + 3) ∧
      Descending.Holds value (Cslib.BitString.supportOfList N word) tbl ∧
      word.length = N ∧ Walk.topLevel (word, stack) ≤ N := by
  let edge := wordStep (Descending.ready child) pebbles
  let initS := jointWalkInit N v
  have hhw := Walk.width_iterate edge (w := N) (s := initS.1)
    ⟨List.length_replicate, by simp [initS, jointWalkInit, Cslib.BitString.length_indicatorList]⟩ j
  have hhd := Walk.levelsLE_iterate edge N (s := initS.1) (Walk.levelsLE_singleton N _) j
  have hholds := holds_joint_walk child gates source pebbles N value hchild hzero hsucc hreach j
  have hfst : (word, stack) = (Walk.step edge N)^[j] initS.1 := by
    rw [← jointWalkStep_fst child gates source pebbles N initS j, hcur]
  rw [hcur] at hholds
  rw [← hfst] at hhw hhd
  exact ⟨Walk.length_encState_le hhw hhd,
    (length_encTable_bound value hholds.1 hval_len).trans (Nat.mul_le_mul_right _ hholds.2),
    hholds.1, hhw.1, Walk.topLevel_le hhd⟩

end JointWalk

/-! ### Generic native descending-DAG evaluator -/

private abbrev IndState := ℕ × ℕ × List Bool
private noncomputable def encIndState : IndState ↪ List Bool :=
  encProd encNat (encProd encNat encBits)
private def indStep (s : IndState) : IndState :=
  (s.1, s.2.1 + 1, s.2.2 ++ [decide (s.2.1 = s.1)])

private theorem iterate_indStep (t k : ℕ) :
    indStep^[k] (t, 0, []) = (t, k, List.ofFn fun i : Fin k => decide (i.val = t)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, indStep, List.ofFn_succ_last]
    rfl

private theorem singletonWord_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ => List.ofFn fun i : Fin q.1 => decide (i.val = q.2))
      (encProd encNat encNat) encBits fun q => q.1 + (encProd encNat encNat q).length + 1 := by
  have hind : ComputableInSpaceWithOutput indStep encIndState encIndState
      (fun s => (encIndState s).length) := by space [indStep]
  have hbound (q : ℕ × ℕ) (k : ℕ) (hk : k ≤ q.1) :
      (encIndState (indStep^[k] (q.2, 0, []))).length ≤
        3 * (q.1 + (encProd encNat encNat q).length + 1) := by
    have := length_encNat_mono hk
    enc_len [iterate_indStep, encIndState, List.length_ofFn]
  have hiter := ComputableInSpaceWithOutput.iterate (fst encNat encNat)
    (by space : ComputableInSpaceWithOutput (fun q : ℕ × ℕ => (q.2, 0, ([] : List Bool)))
      (encProd encNat encNat) encIndState fun q => (encProd encNat encNat q).length)
    hind hbound hbound
  exact (hiter.snd'.snd'.weaken (.of_le_linear 12 12 fun q => by enc_len)).of_enc_eq fun q => by
    rw [iterate_indStep]

private theorem budget_pi {α Index Value : Type} [Fintype Index]
    {encIn : α ↪ List Bool} {enc : Value ↪ List Bool} {values : α → Index → Value} {Bs : α → ℕ}
    (hIn : (fun a => (encIn a).length) ≼ Bs)
    (hvalues : ∀ i, ComputableInSpaceWithOutput (fun a => values a i) encIn enc Bs) :
    ComputableInSpaceWithOutput values encIn (encPi enc) Bs := by
  classical
  choose T hT using fun i => (hvalues i).exists_inO
  refine (of_inO (ComputableInOWithOutput.pi hT)).weaken (hIn.add ⟨Fintype.card Index, fun a => ?_⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem lookup_length_le_encTable (t : List (ℕ × List Bool)) (k : ℕ) :
    ((t.lookup k).getD []).length ≤ (Descending.encTable t).length := by
  cases hl : t.lookup k with
  | none => simp
  | some w =>
    have hle := length_le_encList_of_mem (encProd encNat encBits) (List.mem_of_lookup_eq_some hl)
    enc_len [Descending.encTable, Option.getD_some] at hle ⊢

private structure DagParam (α : Type) where
  input : α
  pebbles : ℕ
private enc_structure encDagParam (α : Type) (encP : α ↪ List Bool) : DagParam α where
  input : encP, pebbles : encNat

private structure DagRT (α : Type) where
  param : DagParam α
  width : ℕ
  walk : Walk.State
  table : List (ℕ × List Bool)
private enc_structure encDagRT (α : Type) (encP : α ↪ List Bool) : DagRT α where
  param : (encDagParam α encP), width : encUnary, walk : Walk.encState, table : Descending.encTable
private instance {α : Type} [Inhabited α] : Inhabited (DagRT α) :=
  ⟨⟨⟨default, 0⟩, 0, ([], []), []⟩⟩

private structure DagY (α : Type) where
  prev : DagRT α
  nextWalk : Walk.State
private enc_structure encDagY (α : Type) (encP : α ↪ List Bool) : DagY α where
  prev : (encDagRT α encP), nextWalk : Walk.encState

private noncomputable def dagRoundMid {α : Type} (edge : DagParam α → List Bool → List Bool → Bool)
    (x : DagRT α) : DagY α :=
  ⟨x, (Walk.roundStep edge ((x.param, x.width), x.walk)).2⟩
private noncomputable def dagRoundSpace {α : Type} (encP : α ↪ List Bool)
    (Se : DagParam α × List Bool × List Bool → ℕ) (x : DagRT α) : ℕ :=
  (encDagRT α encP x).length + (Walk.topLevel x.walk + 1) * (Walk.topLevel x.walk + x.width + 1) +
    Reachability.edgeMax Se x.param x.width
private noncomputable def dagEdgeSpace {α : Type} (encP : α ↪ List Bool) (Sg : α → ℕ)
    (q : DagParam α × List Bool × List Bool) : ℕ :=
  (encProd (encDagParam α encP) (encProd encBits encBits) q).length +
    ((encProd (encDagParam α encP) encNat (q.1, Descending.diffIndex q.2.1 q.2.2)).length +
      Sg q.1.input) + (encDagParam α encP q.1).length

section DagEval

variable {α : Type} {encP : α ↪ List Bool} {d : ℕ}
  (N target : α → ℕ) (hN : ∀ p, 2 ≤ N p) (htarget : ∀ p, target p < N p)
  (child : α → ℕ → Fin d → ℕ) (hchild : ∀ p i, 0 < i → ∀ a, child p i a < i)
  (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
  (value : α → ℕ → List Bool)
  (hzero : ∀ p, value p 0 = source p)
  (hsucc : ∀ p i, 0 < i → i < N p → value p i = gates p i fun a => value p (child p i a))
  (B Sg : α → ℕ) (hval_len : ∀ p i, i < N p → (value p i).length ≤ B p)
  (hN_in : ComputableInSpaceWithOutput N encP encNat fun p => (encP p).length + Sg p)
  (htarget_in : ComputableInSpaceWithOutput target encP encNat fun p => (encP p).length + Sg p)
  (hchild_in : ∀ a, ComputableInSpaceWithOutput (fun q : α × ℕ => child q.1 q.2 a)
    (encProd encP encNat) encNat fun q => (encProd encP encNat q).length + Sg q.1)
  (hsource_in : ComputableInSpaceWithOutput source encP encBits fun p => (encP p).length + Sg p)
  (hgates_in : ComputableInSpaceWithOutput
    (fun q : α × ℕ × (Fin d → List Bool) => gates q.1 q.2.1 q.2.2)
    (encProd encP (encProd encNat (encPi encBits))) encBits
    fun q => (encProd encP (encProd encNat (encPi encBits)) q).length + Sg q.1)

private noncomputable abbrev dagEdgeFn : DagParam α → List Bool → List Bool → Bool :=
  fun q u v => wordStep (Descending.ready (child q.input)) q.pebbles u v
private noncomputable def dagUpdate (y : DagY α) : DagRT α :=
  ⟨y.prev.param, y.prev.width, y.nextWalk,
    Descending.tableStep (child y.prev.param.input) (gates y.prev.param.input)
      (source y.prev.param.input) y.prev.param.pebbles y.prev.walk.1 y.nextWalk.1 y.prev.table⟩
private noncomputable def dagJointStep (x : DagRT α) : DagRT α :=
  dagUpdate child gates source (dagRoundMid (dagEdgeFn child) x)
private noncomputable def dagInit (peb : ℕ → ℕ) (p : α) : DagRT α :=
  ⟨⟨p, peb (N p)⟩, N p, (jointWalkInit (N p) ⟨target p, htarget p⟩).1, []⟩
private abbrev dagOutSpace (peb : ℕ → ℕ) (p : α) : ℕ :=
  (encP p).length + (N p) ^ 2 + peb (N p) * (B p + Nat.log2 (N p) + 1) + Sg p + 1

section
include hchild_in hsource_in hgates_in

private theorem dagUpdate_inSpace :
    ComputableInSpaceWithOutput (dagUpdate child gates source) (encDagY α encP) (encDagRT α encP)
      fun y => (encDagY α encP y).length + Sg y.prev.param.input + 1 := by
  let Sy : DagY α → ℕ := fun y => (encDagY α encP y).length + Sg y.prev.param.input + 1
  let idx (y : DagY α) := Descending.diffIndex y.prev.walk.1 y.nextWalk.1
  let inp (y : DagY α) (a : Fin d) :=
    (y.prev.table.lookup (child y.prev.param.input (idx y) a)).getD []
  have hIn : (fun y : DagY α => (encDagY α encP y).length) ≼ Sy :=
    .of_le fun _ => Nat.le_succ_of_le (Nat.le_add_right _ _)
  have hp_len (y : DagY α) : (encP y.prev.param.input).length ≤ (encDagY α encP y).length :=
    (encDagParam_input_length_le α encP y.prev.param).trans
      ((encDagRT_param_length_le α encP y.prev).trans (encDagY_prev_length_le α encP y))
  have hi_len (y : DagY α) : (encNat (idx y)).length ≤ (encDagY α encP y).length := by
    have := (length_encNat_mono (diffIndex_le_length y.prev.walk.1 y.nextWalk.1)).trans
      (length_encNat_le_self _)
    have hw := (encDagRT_walk_length_le α encP y.prev).trans (encDagY_prev_length_le α encP y)
    enc_len [Walk.encState, idx] at hw ⊢
  have _ : ComputableInSpaceWithOutput (fun y : DagY α => source y.prev.param.input)
      (encDagY α encP) encBits Sy :=
    budget_comp hsource_in (by space) (.of_le fun y =>
      Nat.le_succ_of_le (Nat.add_le_add_right (hp_len y) _))
  have _ : ComputableInSpaceWithOutput inp (encDagY α encP) (encPi encBits) Sy :=
    budget_pi hIn fun a => Descending.budget_lookup (by space)
      (budget_comp (hchild_in a) (f := fun y : DagY α => (y.prev.param.input, idx y)) (by space)
        ⟨4, fun y => by
          have := hp_len y
          have := hi_len y
          enc_len [Sy]⟩)
  have hgates_y : ComputableInSpaceWithOutput
      (fun y : DagY α => gates y.prev.param.input (idx y) (inp y))
      (encDagY α encP) encBits Sy :=
    budget_comp hgates_in (f := fun y : DagY α => (y.prev.param.input, idx y, inp y)) (by space)
      ⟨8 * d + 12, fun y => by
        have htbl := (encDagRT_table_length_le α encP y.prev).trans
          (encDagY_prev_length_le α encP y)
        have hpi := length_encPi_le encBits (inp y)
          (bound := (Descending.encTable y.prev.table).length)
          fun _ => lookup_length_le_encTable _ _
        rw [Fintype.card_fin] at hpi
        have h1 := hp_len y
        have h2 := hi_len y
        simp only [Sy, length_encProd]
        nlinarith only [hpi, htbl, h1, h2]⟩
  dsimp only [idx, inp] at hgates_y
  unfold dagUpdate Descending.tableStep Descending.entry
  rw [show (default : List Bool) = [] from rfl]
  space

private theorem dagJointStep_inSpace :
    ComputableInSpaceWithOutput (dagJointStep child gates source)
      (encDagRT α encP) (encDagRT α encP)
      fun x => dagRoundSpace encP (dagEdgeSpace encP Sg) x +
        ((encDagY α encP (dagRoundMid (dagEdgeFn child) x)).length + Sg x.param.input + 1) := by
  let encParam := encDagParam α encP
  have hchild_p : ∀ a : Fin d, ComputableInSpaceWithOutput
      (fun q : DagParam α × ℕ => child q.1.input q.2 a) (encProd encParam encNat) encNat
      (fun (q, i) => (encProd encParam encNat (q, i)).length + Sg q.input) := fun a => by
    have _ : (fun q : DagParam α × ℕ => (encProd encParam encNat q).length) ≼
        (fun (q, i) => (encProd encParam encNat (q, i)).length + Sg q.input) :=
      .of_le fun ⟨⟨_, _⟩, _⟩ => Nat.le_add_right _ _
    exact budget_comp (hchild_in a) (f := fun q : DagParam α × ℕ => (q.1.input, q.2)) (by space)
      (.of_le fun ⟨⟨p, s⟩, i⟩ => by
        enc_len [encParam, encDagParam_apply, encDagParamFields])
  obtain ⟨Te, hedge⟩ := (Descending.wordStep_inSpace
    (child := fun q : DagParam α => child q.input) (s := DagParam.pebbles) hchild_p
    (of_inO (encDagParam_pebbles_inO α encP))).exists_inO
  have hedge' : ComputableInOWithOutput (fun (p, u, v) => dagEdgeFn child p u v)
      (Reachability.encEdgeArgs (encDagParam α encP)) encBool Te (dagEdgeSpace encP Sg) := hedge
  have hmid : ComputableInSpaceWithOutput (dagRoundMid (dagEdgeFn child)) (encDagRT α encP)
      (encDagY α encP) (dagRoundSpace encP (dagEdgeSpace encP Sg)) := by
    have _ : (fun x : DagRT α => (encDagRT α encP x).length) ≼
        dagRoundSpace encP (dagEdgeSpace encP Sg) :=
      .of_le fun _ => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have _ := snd' (budget_comp (Walk.computableInSpace_roundStep
      (encP := encDagParam α encP) hedge')
      (f := fun x : DagRT α => ((x.param, x.width), x.walk)) (by space) ⟨2, fun x => by
        have hl : (Walk.encRound (encDagParam α encP) ((x.param, x.width), x.walk)).length ≤
            2 * (encDagRT α encP x).length := by
          enc_len [Walk.encRound, encDagRT_apply, encDagRTFields]
        simp only [dagRoundSpace]
        omega⟩)
    space [dagRoundMid]
  exact (dagUpdate_inSpace child gates source Sg hchild_in hsource_in hgates_in).comp hmid

end

private theorem dagJointStep_iterate_eq (peb : ℕ → ℕ) (p : α) (k : ℕ) :
    let cur := (dagJointStep child gates source)^[k] (dagInit N target htarget peb p)
    let jw := (jointWalkStep (child p) (gates p) (source p) (peb (N p)) (N p))^[k]
      (jointWalkInit (N p) ⟨target p, htarget p⟩)
    cur.param = ⟨p, peb (N p)⟩ ∧ cur.width = N p ∧ cur.walk = jw.1 ∧ cur.table = jw.2 := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases hcur : (dagJointStep child gates source)^[k] (dagInit N target htarget peb p) with
      ⟨param, width, walk, tbl⟩
    rw [hcur] at ih
    obtain ⟨rfl, rfl, hwalk, htbl⟩ := ih
    have hpair : (walk, tbl) =
        (jointWalkStep (child p) (gates p) (source p) (peb (N p)) (N p))^[k]
          (jointWalkInit (N p) ⟨target p, htarget p⟩) := Prod.ext hwalk htbl
    rw [Function.iterate_succ_apply', hcur, Function.iterate_succ_apply', ← hpair]
    exact ⟨rfl, rfl, rfl, rfl⟩

section
include hN hchild hzero hsucc hval_len

private theorem dagIterate_state_bound (peb : ℕ → ℕ) (hpeb_le : ∀ n, peb n ≤ n) (p : α)
    (hreach : Reachability.reach (wordStep (Descending.ready (child p)) (peb (N p))) (N p) (N p)
      (List.replicate (N p) false) (Cslib.BitString.indicatorList {⟨target p, htarget p⟩}) = true)
    (j : ℕ) :
    let cur := (dagJointStep child gates source)^[j] (dagInit N target htarget peb p)
    (encDagRT α encP cur).length ≤ 100 * dagOutSpace (encP := encP) N B Sg peb p ∧
      Walk.topLevel cur.walk ≤ N p := by
  intro cur
  obtain ⟨(hpar : cur.param = _), (hwid : cur.width = _), (hwalk : cur.walk = _),
      (htbl : cur.table = _)⟩ :=
    dagJointStep_iterate_eq N target htarget child gates source peb p j
  rcases hjw : (jointWalkStep (child p) (gates p) (source p) (peb (N p)) (N p))^[j]
      (jointWalkInit (N p) ⟨target p, htarget p⟩) with ⟨⟨word, stack⟩, tbl⟩
  rw [hjw] at hwalk htbl
  obtain ⟨hws_enc, htbl_raw, _, _, htop⟩ := jointWalk_iterate_bounds (child p) (gates p) (source p)
    (peb (N p)) (N p) (value p) (hchild p) (hzero p) (hsucc p) (B p) (hval_len p) hreach j hjw
  have hsl : (Walk.encState cur.walk).length ≤ 24 * (N p) ^ 2 := by
    rw [hwalk]
    nlinarith only [hws_enc, hN p]
  have := (length_encNat_mono (hpeb_le (N p))).trans (length_encNat_le_self _)
  have htbl_len : (Descending.encTable cur.table).length ≤
      7 * (peb (N p) * (B p + Nat.log2 (N p) + 1)) := by
    rw [htbl]
    rw [← natLog2_add_one_eq_size (Nat.lt_of_lt_of_le (by decide) (hN p))] at htbl_raw
    exact htbl_raw.trans ((Nat.mul_le_mul_left _
      (by omega : 4 * (Nat.log2 (N p) + 1) + 2 * B p + 3 ≤
        7 * (B p + Nat.log2 (N p) + 1))).trans_eq (by ring))
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (N p)
  refine ⟨?_, hwalk ▸ htop⟩
  simp only [Walk.encState, length_encProd, encBits_apply] at hsl
  enc_len [encDagRT_apply, encDagRTFields, hpar, hwid, encDagParam_apply, encDagParamFields,
    dagOutSpace]

end

section
include hN

private theorem dagIter_space_bound (peb : ℕ → ℕ) (hpeb_le : ∀ n, peb n ≤ n) (p : α) (k : ℕ)
    (hstate : ∀ j, (encDagRT α encP
        ((dagJointStep child gates source)^[j] (dagInit N target htarget peb p))).length ≤
          100 * dagOutSpace (encP := encP) N B Sg peb p ∧
      Walk.topLevel ((dagJointStep child gates source)^[j]
        (dagInit N target htarget peb p)).walk ≤ N p) :
    let cur := (dagJointStep child gates source)^[k] (dagInit N target htarget peb p)
    dagRoundSpace encP (dagEdgeSpace encP Sg) cur +
      ((encDagY α encP (dagRoundMid (dagEdgeFn child) cur)).length + Sg cur.param.input + 1) ≤
      600 * dagOutSpace (encP := encP) N B Sg peb p := by
  intro cur
  obtain ⟨hB1, htop⟩ := hstate k
  obtain ⟨(hpar_k : cur.param = _), (hwid_k : cur.width = _), _, _⟩ :=
    dagJointStep_iterate_eq N target htarget child gates source peb p k
  have h1 : ((dagJointStep child gates source)^[k + 1] (dagInit N target htarget peb p)).walk =
      (Walk.roundStep (dagEdgeFn child) ((cur.param, cur.width), cur.walk)).2 := by
    rw [Function.iterate_succ_apply']
    rfl
  have hr2_le := h1 ▸ (encDagRT_walk_length_le α encP _).trans (hstate (k + 1)).1
  have : (Walk.topLevel cur.walk + 1) * (Walk.topLevel cur.walk + N p + 1) ≤ 6 * (N p) ^ 2 := by
    nlinarith only [htop, hN p]
  have hemax : Reachability.edgeMax (dagEdgeSpace encP Sg) ⟨p, peb (N p)⟩ (N p) ≤
      24 * ((encP p).length + (N p) ^ 2 + Sg p + 1) :=
    listMax_le fun u hu => listMax_le fun v hv => by
      have hul : u.length = N p := Cslib.BitString.mem_enumList.mp hu
      have hvl : v.length = N p := Cslib.BitString.mem_enumList.mp hv
      have := ((length_encNat_mono (diffIndex_le_length u v)).trans
        (length_encNat_le_self u.length)).trans_eq hul
      have := (length_encNat_mono (hpeb_le (N p))).trans (length_encNat_le_self _)
      have : 2 * N p ≤ (N p) ^ 2 := by nlinarith only [hN p]
      enc_len [dagEdgeSpace, encDagParam_apply, encDagParamFields, hul, hvl]
  change (encDagRT α encP cur).length ≤ 100 * dagOutSpace (encP := encP) N B Sg peb p at hB1
  dsimp only [dagRoundSpace, dagRoundMid, dagOutSpace] at hB1 hr2_le ⊢
  rw [hpar_k, hwid_k] at hr2_le ⊢
  enc_len [encDagY_apply, encDagYFields] at hr2_le ⊢

end

include hN hchild hzero hsucc hval_len hN_in htarget_in hchild_in hsource_in hgates_in

/-- Generic native `ComputableInSpaceWithOutput` evaluation of a descending in-degree-`≤ d` DAG
given any linear-space-computable black-pebbling budget `peb : ℕ → ℕ`. -/
theorem eval_descending_of_blackPebblable (peb : ℕ → ℕ) (hpeb_le : ∀ n, peb n ≤ n)
    (hpeb_in : ComputableInSpaceWithOutput peb encNat encNat (fun n => (encNat n).length))
    (hblack : ∀ p, BlackPebblable (Descending.graph (child p)) (peb (N p)) ⟨target p, htarget p⟩) :
    ComputableInSpaceWithOutput (fun p => value p (target p)) encP encBits
      fun p => (encP p).length + (N p) ^ 2 + peb (N p) * (B p + Nat.log2 (N p) + 1) + Sg p + 1 := by
  rcases isEmpty_or_nonempty α with _ | ⟨⟨p₀⟩⟩
  · exact ((const (encB := encBits) []).mono_le fun p => isEmptyElim p).of_enc_eq
      fun p => isEmptyElim p
  have : Inhabited α := ⟨p₀⟩
  let S_out := dagOutSpace (encP := encP) N B Sg peb
  have hS_bound (p : α) : (encP p).length + Sg p ≤ S_out p ∧ N p + 1 ≤ S_out p ∧
      (encNat (N p)).length ≤ S_out p ∧ (encNat (target p)).length ≤ S_out p := by
    have := length_encNat_le_self (N p)
    have := length_encNat_mono (htarget p).le
    have : 2 * N p ≤ (N p) ^ 2 := by nlinarith only [hN p]
    dsimp only [S_out, dagOutSpace]
    omega
  have _ : (fun p => (encP p).length) ≼ S_out :=
    .of_le fun p => le_trans (Nat.le_add_right _ _) (hS_bound p).1
  have hN_s := hN_in.weaken (.of_le fun p => (hS_bound p).1)
  have htarget_s := htarget_in.weaken (.of_le fun p => (hS_bound p).1)
  have _ : ComputableInSpaceWithOutput N encP encUnary S_out :=
    budget_comp (g := fun n : ℕ => n) (of_inO ComputableInOWithOutput.natToUnary) hN_s
      (.of_le fun p => Nat.le_of_succ_le (hS_bound p).2.1)
  have _ : ComputableInSpaceWithOutput
      (fun p => Cslib.BitString.indicatorList {⟨target p, htarget p⟩}) encP encBits S_out :=
    (budget_comp singletonWord_inSpace (budget_prod hN_s htarget_s) ⟨4, fun p => by
      have := hS_bound p
      enc_len⟩).of_enc_eq fun p => by rw [indicatorSingleton_eq_ofFn (htarget p)]
  have hinit_s : ComputableInSpaceWithOutput (dagInit N target htarget peb) encP (encDagRT α encP)
      S_out := by space [dagInit, jointWalkInit]
  have hreach (p : α) := (Descending.reach_wordStep_ready_iff_blackPebblable (child p)
    fun i hi hiN a => (hchild p i hi a).trans hiN).mpr (hblack p)
  have hstate (p : α) (j : ℕ) := dagIterate_state_bound (encP := encP) N target hN htarget child
    hchild gates source value hzero hsucc B Sg hval_len peb hpeb_le p (hreach p) j
  have hiter := ComputableInSpaceWithOutput.iterate (n := fun p => 2 ^ (N p + 1) - 1)
    (budget_natPred (budget_twoPow (budget_natSucc hN_s) (.of_le fun p => (hS_bound p).2.1)))
    hinit_s (dagJointStep_inSpace child gates source Sg hchild_in hsource_in hgates_in)
    (Q := fun p => 600 * S_out p) (B := fun p => 100 * S_out p)
    (fun p k _ => dagIter_space_bound (encP := encP) N target hN htarget child gates source B Sg
      peb hpeb_le p k (hstate p)) (fun p k _ => (hstate p k).1)
  refine (Descending.budget_lookup (encDagRT_table_budget α encP (hiter.weaken
    (.of_le_linear 1200 1200 fun p => by
      have := length_encNat_le_of_lt_two_pow
        (Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide : 0 < 1) : 2 ^ (N p + 1) - 1 < _)
      have := (hS_bound p).2.1
      omega))) htarget_s).of_enc_eq fun p => congrArg encBits ?_
  have h2 := (dagJointStep_iterate_eq N target htarget child gates source peb p
    (2 ^ (N p + 1) - 1)).2.2.2
  rw [show ((dagJointStep child gates source)^[2 ^ (N p + 1) - 1]
      (dagInit N target htarget peb p)).table = _ from h2,
    lookup_eq_of_joint_walk (child p) (gates p) (source p) (peb (N p)) (N p) (value p)
      (hchild p) (hzero p) (hsucc p) (hreach p), Option.getD_some]

end DagEval

end Cslib.Complexity.HopcroftPaulValiant.Internal
