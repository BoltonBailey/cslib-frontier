/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.OccurrenceInitialization
public import CslibFrontier.Computability.PolyTime.CSP.SortMetadataRuns
import CslibFrontier.Computability.PolyTime.CSP.Atom
import CslibFrontier.Computability.PolyTime.CSP.Vars
import CslibFrontier.Computability.PolyTime.CSP.StateSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Polynomial-time occurrence initialization and closure

The initializer uses scope and port lengths to generate fresh ranges and atom tables. The
prefix size bound tracks the original relation payloads and bounds fresh names and dart
indices by the occurrence count. The closing program runs the initializer, sorts by original
variable, and collapses equal-variable runs. Its assignment theorem recovers an original
valuation using the representative of each collapsed run and sets unused names to false.
-/

public section

namespace Cslib.Complexity.CSP.CrossInsertion

open Cslib.Logic.PL Cslib.Logic.PL.CSP OrderedBoundary Graph Turing.MultiTapeTM Cslib.BitString
open Cslib.AdjacentSortTrace

variable {Rel : Type}

private def initializationBudgetParameter (encRel : Rel ↪ List Bool) (F : CSP Rel ℕ) : ℕ :=
  2 * (encCSP encRel encNat F).length + F.vars.length + 3

private theorem budget_poly (encRel : Rel ↪ List Bool) :
    PolyBounded (fun F => (encCSP encRel encNat F).length)
      (initializationBudgetParameter encRel) := by
  have hM := (computableInPolyTime_length_vars encRel encNat).polyBounded
  exact (((PolyBounded.const 2).mul PolyBounded.self).add hM).add (.const 3)

private theorem prefix_size (encRel : Rel ↪ List Bool) (F G : CSP Rel ℕ) (hG : G <+: F) :
    (encState encRel (initializeOccurrences G)).length ≤
      64 * (4 * initializationBudgetParameter encRel F + 1) ^ 3 := by
  let N := initializationBudgetParameter encRel F
  let I := initializeOccurrences G
  obtain ⟨hrows, hports, hvars, hoccurrences, _, hdarts, hentries, hrow⟩ :=
    fields_initializeOccurrences G
  have hM : G.vars.length ≤ F.vars.length := (hG.flatMap Constraint.scope).length_le
  have hE : (encCSP encRel encNat G).length ≤ (encCSP encRel encNat F).length :=
    length_encList_sublist (encConstraint encRel encNat) hG.sublist
  let S : State Rel := ⟨G, [], ⟨[]⟩⟩
  have hS : (encState encRel S).length ≤ N := by
    dsimp only [N, initializationBudgetParameter, S]
    enc_len [encState_apply, encStateFields, encRotationCertificate_apply,
      encRotationCertificateFields]
  obtain ⟨hsourceRows, _, _, hsourceRelations, _⟩ := State.component_size_le_encoding encRel S
  have hN : G.vars.length ≤ N := by dsimp only [N, initializationBudgetParameter]; omega
  have hrel : I.body.map Constraint.rel = G.map Constraint.rel := by
    have hl : I.body.length = G.length := hrows
    apply List.ext_getElem (by simp only [List.length_map, hl])
    intro i h1 h2
    simp only [List.getElem_map]
    rw [hrow ⟨i, by simpa only [List.length_map] using h2⟩]
  apply State.encoding_length_le encRel I (4 * N)
  · rw [hrows]; exact hsourceRows.trans (by omega)
  · rw [hoccurrences, ← CSP.vars_length_eq_occurrences]; omega
  · rw [hports, List.length_range]; omega
  · rw [hdarts]; omega
  · rw [hrel]; exact hsourceRelations.trans (by omega)
  · intro z hz
    have hm : z ∈ List.range G.vars.length := by
      change z ∈ (initializeOccurrences G).body.vars ++ (initializeOccurrences G).ports at hz
      simpa only [hvars, hports, List.mem_append, or_self] using hz
    have hb := List.mem_range.mp hm
    exact (Nat.size_le_self z).trans (by omega)
  · intro v hv
    have hb := hentries v hv
    exact (Nat.size_le_self v).trans (by omega)

/-- Initialize any encoded CSP in polynomial time. Scope lengths bound the ranges and tables
emitted by the row fold. -/
theorem computableInPolyTime_initializeOccurrences (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime initializeOccurrences (encCSP encRel encNat) (encState encRel) := by
  let input := encPair (encState encRel) (encConstraint encRel encNat)
  have hI := ComputableInPolyTime.fst (encState encRel) (encConstraint encRel encNat)
  have hc := ComputableInPolyTime.snd (encState encRel) (encConstraint encRel encNat)
  have hscope := encConstraint_scope_polyTime hc
  have hn := (ComputableInPolyTime.length_list encNat).comp hscope
  have hm := (ComputableInPolyTime.length_list encNat).comp (encState_ports_polyTime encRel hI)
  have hindices := ComputableInPolyTime.unary_range' hn
  have hnames : ComputableInPolyTime
      (fun p : State Rel × Constraint Rel ℕ => List.range' p.1.ports.length p.2.scope.length)
      input (encList encNat) := by
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun p i => p.1.ports.length + i) hindices
      (ComputableInPolyTime.binary_add'
        ((ComputableInPolyTime.unary_to_binary.comp hm).comp
          (ComputableInPolyTime.fst input encUnary))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd input encUnary)))
    simpa only [input, List.range'_eq_map_range, Function.comp_def] using hmap
  have hb := encState_body_polyTime encRel hI
  have hp := encState_ports_polyTime encRel hI
  have hr := encState_rotation_polyTime encRel hI
  have hrow := encConstraint_mk_polyTime (encConstraint_rel_polyTime hc) hnames
  have hbody := ComputableInPolyTime.listAppend' hb
    (ComputableInPolyTime.cons' hrow (ComputableInPolyTime.const []))
  have hports := ComputableInPolyTime.listAppend' hp hnames
  have hM : ComputableInPolyTime
      (fun p : State Rel × Constraint Rel ℕ => p.1.body.occurrences.length) input encUnary := by
    simpa only [CSP.vars_length_eq_occurrences, Function.comp_def] using
      (computableInPolyTime_length_vars encRel encNat).comp hb
  have htable := computableInPolyTime_appendRawCertificate hM hm hn hn hr
    (computableInPolyTime_atomBoundaryCertificate.comp hn)
  have hstep := encState_mk_polyTime encRel hbody hports htable
  have hbound : PolyBounded (fun F => (encCSP encRel encNat F).length)
      (fun F => 64 * (4 * initializationBudgetParameter encRel F + 1) ^ 3) :=
    (PolyBounded.const 64).mul
      ((((PolyBounded.const 4).mul (budget_poly encRel)).add (.const 1)).pow 3)
  exact (ComputableInPolyTime.foldl_spec
    (encA := encConstraint encRel encNat) (encL := encCSP encRel encNat)
    ComputableInPolyTime.id' (ComputableInPolyTime.const (⟨[], [], ⟨[]⟩⟩ : State Rel)) hstep
    (fun _ consumed I => I = initializeOccurrences consumed) (fun _ => rfl)
    (fun _ consumed I c _ hI => by
      rw [hI]
      simp only [initializeOccurrences, List.foldl_append, List.foldl_cons, List.foldl_nil]) hbound
    (fun F consumed I hp hI => by rw [hI]; exact prefix_size encRel F consumed hp)).1

variable {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
variable (g : PPGadget ar sem cross) (w : GadgetWitness g)

/-- Initialize the occurrences, then sort and close the ports using their original variables. -/
@[expose] def sortAndCloseInitializedOccurrences (F : CSP Rel ℕ) : State Rel :=
  sortAndCloseMetadataRuns g w (initializeOccurrences F) F.vars

private theorem aligned (F : CSP Rel ℕ) :
    F.vars.length = (initializeOccurrences F).ports.length := by
  rw [(fields_initializeOccurrences F).2.1, List.length_range]

/-- Closure returns an accepted state with empty ports and a valid body rotation certificate. -/
theorem accepted_sortAndCloseInitializedOccurrences (F : CSP Rel ℕ) :
    let K := sortAndCloseInitializedOccurrences g w F
    K.Accepted ∧ K.ports = [] ∧ verifyRotationCertificate K.body K.rotation = true := by
  obtain ⟨_, _, _, _, hi, _, _, _⟩ := fields_initializeOccurrences F
  obtain ⟨_, _, hports, _⟩ := components_sortAndCloseMetadataRuns g w _ _ (aligned F)
  exact ⟨accepted_sortAndCloseMetadataRuns g w _ _ hi,
    hports, body_accepted_sortAndCloseMetadataRuns g w _ _ (aligned F) hi⟩

/-- Raw arity iff holds even when the semantics accepts a malformed scope. -/
theorem wellFormed_sortAndCloseInitializedOccurrences_iff (F : CSP Rel ℕ) :
    (sortAndCloseInitializedOccurrences g w F).body.WellFormed ar ↔ F.WellFormed ar :=
  (wellFormed_sortAndCloseMetadataRuns_iff g w _ _).trans
    (wellFormed_initializeOccurrences_iff ar F)

/-- The number of CROSS insertions is bounded by the number of unordered pairs
of input occurrences. Each insertion adds one copy of the gadget body. The final
table has two entries per output occurrence, including for nullary scopes. -/
theorem components_sortAndCloseInitializedOccurrences (F : CSP Rel ℕ) :
    let T := (compute F.vars).requests.length
    let K := sortAndCloseInitializedOccurrences g w F
    T ≤ F.vars.length.choose 2 ∧
      K.body.length = F.length + T * g.body.length ∧
      K.body.occurrences.length = F.occurrences.length + T * g.body.occurrences.length ∧
      K.ports = [] ∧ K.rotation.successor.length = 2 * K.body.occurrences.length := by
  obtain ⟨hrows, hports, hvars, hoccurrences, _, hdarts, _, _⟩ := fields_initializeOccurrences F
  obtain ⟨hclosedRows, hclosedOccurrences, hclosedPorts, _, _, hclosedDarts⟩ :=
    components_sortAndCloseMetadataRuns g w (initializeOccurrences F) F.vars (aligned F)
  refine ⟨(components_compute F.vars).2.1, hclosedRows.trans (by rw [hrows]),
    hclosedOccurrences.trans (by rw [hoccurrences]), hclosedPorts, ?_⟩
  by_cases hn : F.vars = []
  · rw [sortAndCloseInitializedOccurrences, hn,
      sortAndCloseMetadataRuns_eq_self g w _ [] (Or.inr rfl)]
    rw [hdarts, ← CSP.vars_length_eq_occurrences, hvars, hports, List.length_range, hn]
    rfl
  · exact (hclosedDarts hn).1

private theorem read_initialized_port (F : CSP Rel ℕ) (η : ℕ → Bool) (k : ℕ)
    (hk : k < F.vars.length) :
    ((initializeOccurrences F).ports.map η).getD k false = η k := by
  rw [(fields_initializeOccurrences F).2.1,
    List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hk),
    List.getElem_map, List.getElem_range]

/-- Recover a satisfying source valuation from the first occurrence of each variable,
using the tagged label and its run representative. Set unused source variables to false. -/
theorem recover_sortAndCloseInitializedOccurrences (F : CSP Rel ℕ) (τ : ℕ → Bool)
    (ht : (sortAndCloseInitializedOccurrences g w F).body.eval sem τ = true) :
    let I := initializeOccurrences F
    let R := compute F.vars
    let J := sortBoundaryMetadata g w I F.vars
    let η := fun k => τ (closeMetadataRunsRelabel J R.sortedKeys (2 ^ R.requests.length * k))
    F.eval sem (fun v => if v ∈ F.vars then η (F.vars.idxOf v) else false) = true := by
  have h := recover_sortAndCloseMetadataRuns g w (initializeOccurrences F) F.vars
    (aligned F) τ ht
  apply recover_initializeOccurrences sem F _ h.1
  intro i j hi hj he
  have hv := h.2.2 i j hi hj he
  simpa only [read_initialized_port F _ i hi, read_initialized_port F _ j hj] using hv

/-- Every satisfying source assignment forwards via its live occurrence projection.
EVERY old FRESH name has the checked tag extension; outside the fresh range that projection
is false. This does not promise preservation at all original binary variable labels. -/
theorem forward_sortAndCloseInitializedOccurrences (F : CSP Rel ℕ) (σ : ℕ → Bool)
    (hs : F.eval sem σ = true) :
    ∃ τ : ℕ → Bool, (sortAndCloseInitializedOccurrences g w F).body.eval sem τ = true ∧
      ∀ k, τ (2 ^ (compute F.vars).requests.length * k) =
        if k < F.vars.length then σ (F.vars.getD k 0) else false := by
  let η := fun k => if k < F.vars.length then σ (F.vars.getD k 0) else false
  have hi := forward_initializeOccurrences sem F σ hs
  apply forward_sortAndCloseMetadataRuns g w (initializeOccurrences F) F.vars (aligned F) η hi
  intro i j hi hj he
  simp only [read_initialized_port F _ i hi, read_initialized_port F _ j hj,
    η, ite_eq_left hi, ite_eq_left hj, he]

/-- Raw satisfiability iff for the actual initialized/sorted/closed body. Source arity is
separate and preserved exactly; no many-one/source-problem theorem is claimed here. -/
theorem satisfiable_sortAndCloseInitializedOccurrences_iff (F : CSP Rel ℕ) :
    (sortAndCloseInitializedOccurrences g w F).body.Satisfiable sem ↔ F.Satisfiable sem := by
  constructor
  · rintro ⟨τ, ht⟩
    exact ⟨_, recover_sortAndCloseInitializedOccurrences g w F τ ht⟩
  · rintro ⟨σ, hs⟩
    obtain ⟨τ, ht, _⟩ := forward_sortAndCloseInitializedOccurrences g w F σ hs
    exact ⟨τ, ht⟩

/-- Fixed composition of the actual initializer, original metadata extraction and checked
sort/all-runs caller is plain polynomial time for every raw CSP and encoded Rel. -/
theorem computableInPolyTime_sortAndCloseInitializedOccurrences (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (sortAndCloseInitializedOccurrences g w)
      (encCSP encRel encNat) (encState encRel) := by
  have hinput := (computableInPolyTime_initializeOccurrences encRel).prod
    (computableInPolyTime_vars encRel encNat)
  have hcompiled := (computableInPolyTime_sortAndCloseMetadataRuns g w encRel).comp hinput
  have heq : sortAndCloseInitializedOccurrences g w =
      fun F => sortAndCloseMetadataRuns g w (initializeOccurrences F) F.vars := by
    funext F
    rfl
  rw [heq]
  simpa only [Function.comp_def] using hcompiled

end Cslib.Complexity.CSP.CrossInsertion
