/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.BoundaryGroup
public import Mathlib.Data.List.Chain
import Mathlib.Data.List.SplitBy

/-!
# Closing every actual consecutive metadata run

The original metadata list funds a State-only fold. The current port count identifies its
unconsumed suffix; each live callback closes exactly that suffix's first run. Once exhausted,
callbacks are literal identities. No sorting, partition or termination certificate is input.

The original construction tracks global collapses on changing names, including names shared
by different runs. One output assignment pulls back through their actual composition;
forwarding requires the source values to agree within each consecutive metadata run. The
literal final table checks the body when the source is accepted. This is a step toward
[#3091](https://github.com/cslib-community/cslib-frontier/issues/3091), not atom assembly,
original-variable reconstruction, a planarization reduction or a hardness theorem.
-/

public section

namespace Cslib.Complexity.CSP.CrossInsertion

open Cslib.Logic.PL Cslib.Logic.PL.CSP OrderedBoundary Graph

variable {Rel : Type}

/-- Close all maximal consecutive equal-key runs. Alignment is checked before the actual
original key list funds the fold. Binary key magnitudes never count iterations; exhausted
callbacks, empty input and mismatch preserve the entire current raw State. -/
@[expose] def closeMetadataRuns (I : State Rel) (keys : List ℕ) : State Rel :=
  if keys.length ≠ I.ports.length then I else
    keys.foldl (fun J _ =>
      closeFirstMetadataRun J (keys.drop (keys.length-J.ports.length))) I

private def pending (keys : List ℕ) (I : State Rel) : List ℕ :=
  keys.drop (keys.length-I.ports.length)

private def step (keys : List ℕ) (I : State Rel) : State Rel :=
  closeFirstMetadataRun I (pending keys I)

private def runLength (keys : List ℕ) : ℕ :=
  (keys.takeWhile (fun b => decide (b=keys.headD 0))).length

private def collapse (keys : List ℕ) (I : State Rel) (z : ℕ) : ℕ :=
  if z ∈ I.ports.take (runLength (pending keys I)) then I.ports.headD 0 else z

private def stage (keys : List ℕ) (I : State Rel) : ℕ → State Rel
  | 0 => I
  | s+1 => step keys (stage keys I s)

private def pull (keys : List ℕ) (I : State Rel) : ℕ → ℕ → ℕ
  | 0 => id
  | s+1 => collapse keys (stage keys I s) ∘ pull keys I s

/-- The relabeling performed by `closeMetadataRuns`. Each run is identified with its first
port in the current state. Mismatched metadata leaves each label fixed. -/
def closeMetadataRunsRelabel (I : State Rel) (keys : List ℕ) : ℕ → ℕ :=
  if keys.length = I.ports.length then pull keys I keys.length else id

private theorem stage_iterate (keys : List ℕ) (I : State Rel) (s : ℕ) :
    stage keys I s = (step keys)^[s] I := by
  induction s with
  | zero => rfl
  | succ s ih => rw [stage, ih, Function.iterate_succ_apply']

private theorem aligned_output (I : State Rel) (keys : List ℕ)
    (hl : keys.length = I.ports.length) : closeMetadataRuns I keys = stage keys I keys.length := by
  rw [closeMetadataRuns,ite_eq_right (not_not.mpr hl),stage_iterate]
  exact List.foldl_const (step keys) I keys

private theorem pending_length (keys : List ℕ) (I : State Rel)
    (h : I.ports.length ≤ keys.length) : (pending keys I).length = I.ports.length := by
  simp only [pending, List.length_drop]
  omega

private theorem run_length_le (keys : List ℕ) : runLength keys ≤ keys.length :=
  (List.takeWhile_sublist _).length_le

private theorem run_length_pos {keys : List ℕ} (h : keys ≠ []) : 0 < runLength keys := by
  cases keys with
  | nil => exact (h rfl).elim
  | cons a ks => simp [runLength]

private theorem drop_runLength (keys : List ℕ) :
    keys.drop (runLength keys) = keys.dropWhile (fun b => decide (b = keys.headD 0)) := by
  simpa only [runLength, List.drop_left] using (congrArg (List.drop (runLength keys))
    (List.takeWhile_append_dropWhile (p := fun b => decide (b = keys.headD 0)) (l := keys))).symm

private theorem step_empty (keys : List ℕ) (I : State Rel) (h : I.ports = []) :
    step keys I = I :=
  closeFirstMetadataRun_eq_self I _ (.inr (by simp [pending, h]))

private theorem collapse_of_pending_eq {keys : List ℕ} {I : State Rel} {a : ℕ} {ks : List ℕ}
    (he : pending keys I = a :: ks) :
    collapse keys I = fun z =>
      if z ∈ I.ports.take ((a :: ks).takeWhile (fun b => decide (b = a))).length then
        I.ports.headD 0
      else z :=
  funext fun _ => by simp only [collapse, he, runLength, List.headD_cons]

private theorem step_ports (keys : List ℕ) (I : State Rel)
    (h : I.ports.length ≤ keys.length) :
    (step keys I).ports = (I.ports.drop (runLength (pending keys I))).map (collapse keys I) := by
  have hl := pending_length keys I h
  cases he : pending keys I with
  | nil =>
    have hz : I.ports = [] :=
      List.length_eq_zero_iff.mp (by simpa only [he, List.length_nil] using hl.symm)
    simp [step_empty keys I hz, hz]
  | cons a ks =>
    obtain ⟨-, h2, -⟩ := fields_closeFirstMetadataRun I a ks (he ▸ hl)
    rw [step, he, collapse_of_pending_eq he, runLength, List.headD_cons]
    exact h2

private theorem step_ports_length (keys : List ℕ) (I : State Rel)
    (h : I.ports.length ≤ keys.length) :
    (step keys I).ports.length = I.ports.length - runLength (pending keys I) := by
  rw [step_ports keys I h, List.length_map, List.length_drop]

private theorem pending_step (keys : List ℕ) (I : State Rel)
    (h : I.ports.length ≤ keys.length) :
    pending keys (step keys I) = (pending keys I).drop (runLength (pending keys I)) := by
  have hlen := step_ports_length keys I h
  have hr := (run_length_le (pending keys I)).trans_eq (pending_length keys I h)
  simpa only [pending, List.drop_drop] using
    congrArg keys.drop (show keys.length - (step keys I).ports.length =
      keys.length - I.ports.length + runLength (pending keys I) by omega)

private theorem stage_fields (keys : List ℕ) (I : State Rel)
    (hl : keys.length = I.ports.length) (s : ℕ) :
    let J := stage keys I s
    J.ports.length ≤ I.ports.length - s ∧
      J.body = I.body.relabel (pull keys I s) ∧
      (0 < s → I.ports ≠ [] → J.rotation.successor.length =
        2 * (I.body.occurrences.length + J.ports.length) ∧
        ∀ v ∈ J.rotation.successor, v < 2 * (I.body.occurrences.length + J.ports.length)) := by
  induction s with
  | zero =>
    have hid : Constraint.relabel (Rel := Rel) (id : ℕ → ℕ) = id :=
      funext fun ⟨_, _⟩ => by simp [Constraint.relabel]
    simp [stage, pull, CSP.relabel, hid]
  | succ s ih =>
    dsimp only [stage, pull] at ih ⊢
    set J := stage keys I s
    have hp : J.ports.length ≤ keys.length := by omega
    have hk := pending_length keys J hp
    cases he : pending keys J with
    | nil =>
      have hz : J.ports = [] :=
        List.length_eq_zero_iff.mp (by simpa only [he, List.length_nil] using hk.symm)
      have hC : collapse keys J = id := funext fun _ => by simp [collapse, he, runLength]
      rw [step_empty keys J hz]
      refine ⟨by simp [hz], by simpa only [hC, Function.id_comp] using ih.2.1, fun _ hn => ?_⟩
      cases s with
      | zero => exact (hn hz).elim
      | succ s => exact ih.2.2 (Nat.succ_pos s) hn
    | cons a ks =>
      obtain ⟨hf1, -, hf3⟩ := fields_closeFirstMetadataRun J a ks (he ▸ hk)
      have := run_length_pos (List.cons_ne_nil a ks)
      have := (run_length_le (a :: ks)).trans_eq (he ▸ hk)
      have : (step keys J).ports.length = J.ports.length - runLength (a :: ks) := by
        simpa only [he] using step_ports_length keys J hp
      have : J.body.occurrences.length = I.body.occurrences.length := by
        simp [ih.2.1, CSP.relabel, Constraint.relabel, CSP.length_occurrences, Function.comp_def]
      refine ⟨by omega, ?_, fun _ _ => ?_⟩
      · rw [step, he, hf1, ← collapse_of_pending_eq he, ih.2.1]
        simp only [CSP.relabel, Constraint.relabel, List.map_map, Function.comp_def]
        rfl
      · rwa [← show J.body.occurrences.length + J.ports.length - runLength (a :: ks) =
            I.body.occurrences.length + (step keys J).ports.length by omega, step, he]

/-- Mismatch and empty metadata preserve the entire raw input, including surplus or huge
malformed successor entries. Nonempty aligned metadata is not an identity claim. -/
theorem closeMetadataRuns_eq_self (I : State Rel) (keys : List ℕ)
    (h : keys.length ≠ I.ports.length ∨ keys = []) : closeMetadataRuns I keys = I := by
  rcases h with h | rfl
  · simp only [closeMetadataRuns, ite_eq_left h]
  · simp [closeMetadataRuns]

/-- Closing aligned runs consumes the ports and relabels the body. A nonempty run sequence
emits a body-sized rotation table with bounded entries. -/
theorem fields_closeMetadataRuns (I : State Rel) (keys : List ℕ)
    (hl : keys.length = I.ports.length) :
    let K := closeMetadataRuns I keys
    K.body = I.body.relabel (closeMetadataRunsRelabel I keys) ∧ K.ports = [] ∧
      (keys ≠ [] → K.rotation.successor.length = 2*I.body.occurrences.length ∧
        ∀ v ∈ K.rotation.successor, v < 2*I.body.occurrences.length) := by
  obtain ⟨h1, h2, h3⟩ := stage_fields keys I hl keys.length
  have hp : (stage keys I keys.length).ports = [] := List.length_eq_zero_iff.mp (by omega)
  rw [aligned_output I keys hl, closeMetadataRunsRelabel, ite_eq_left hl]
  refine ⟨h2, hp, fun hn => ?_⟩
  simpa only [hp, List.length_nil, Nat.add_zero] using h3 (List.length_pos_iff.mpr hn)
    fun h => hn (List.length_eq_zero_iff.mp (hl.trans (congrArg List.length h)))

/-- Every executed first-run closure preserves the complete checker internally. -/
theorem accepted_closeMetadataRuns (I : State Rel) (keys : List ℕ) (hI : I.Accepted) :
    (closeMetadataRuns I keys).Accepted := by
  unfold closeMetadataRuns
  split
  exacts [hI, keys.foldlRecOn (motive := State.Accepted) _ hI fun J hJ _ _ =>
    accepted_closeFirstMetadataRun J _ hJ]

/-- Exact arity iff on every raw input. Semantic truth does not replace the arity guard. -/
theorem wellFormed_closeMetadataRuns_iff (ar : Rel → ℕ) (I : State Rel) (keys : List ℕ) :
    (closeMetadataRuns I keys).body.WellFormed ar ↔ I.body.WellFormed ar := by
  unfold closeMetadataRuns
  split
  exacts [Iff.rfl, keys.foldlRecOn
    (motive := fun J : State Rel => J.body.WellFormed ar ↔ I.body.WellFormed ar)
    _ Iff.rfl fun J hJ _ _ => (wellFormed_closeFirstMetadataRun_iff ar J _).trans hJ]

/-- Closing all runs retains every indexed relation/scope-width pair, including duplicate
rows and nullaries, and consumes all ports exactly on aligned input. -/
theorem components_closeMetadataRuns (I : State Rel) (keys : List ℕ) :
    let K := closeMetadataRuns I keys
    K.body.length = I.body.length ∧ K.body.occurrences.length = I.body.occurrences.length ∧
      K.body.map (fun c => (c.rel,c.scope.length)) = I.body.map (fun c => (c.rel,c.scope.length)) ∧
      K.ports.length = if keys.length = I.ports.length then 0 else I.ports.length := by
  by_cases hl : keys.length = I.ports.length
  · obtain ⟨hb, hp, -⟩ := fields_closeMetadataRuns I keys hl
    simp [hb, hp, hl, CSP.relabel, Constraint.relabel, CSP.length_occurrences, Function.comp_def]
  · simp [closeMetadataRuns_eq_self I keys (Or.inl hl), hl]

/-- Every emitted body/port name is selected from the original body/ports; no group step
increases the original maximum name width, even when names occur in multiple runs. -/
theorem names_closeMetadataRuns_subset (I : State Rel) (keys : List ℕ) :
    (closeMetadataRuns I keys).body.vars++(closeMetadataRuns I keys).ports ⊆
      I.body.vars++I.ports := by
  unfold closeMetadataRuns
  split
  exacts [List.Subset.refl _, keys.foldlRecOn
    (motive := fun J : State Rel => J.body.vars ++ J.ports ⊆ I.body.vars ++ I.ports)
    _ (List.Subset.refl _) fun J hJ _ _ => (names_closeFirstMetadataRun_subset J _).trans hJ]

/-- At exhaustion the literal emitted certificate checks the actual original-language body.
Empty aligned inputs retain their entire certificate; source acceptance supplies this case. -/
theorem body_accepted_closeMetadataRuns (I : State Rel) (keys : List ℕ)
    (hl : keys.length = I.ports.length) (hI : I.Accepted) :
    verifyRotationCertificate (closeMetadataRuns I keys).body
      (closeMetadataRuns I keys).rotation = true := by
  have hb := (verify_eq_true_iff _ _ _).mp (accepted_closeMetadataRuns I keys hI).2
  rw [(fields_closeMetadataRuns I keys hl).2.1, verifyRotationCertificate_probeBody_nil] at hb
  exact hb.2

private theorem takeWhile_ne_head_dropWhile (keys : List ℕ)
    {x : ℕ} (hx : x ∈ keys.takeWhile (fun b => decide (b = keys.headD 0)))
    {y : ℕ} (hy : y ∈ (keys.drop (runLength keys)).head?) : x ≠ y := by
  rw [drop_runLength, Option.mem_def] at hy
  have hpy := List.head?_dropWhile_not (fun b => decide (b = keys.headD 0)) keys
  rw [hy] at hpy
  have := of_decide_eq_true (List.mem_takeWhile_imp (p := fun b => decide (b = keys.headD 0)) hx)
  have := of_decide_eq_false hpy
  grind

private theorem split_first_run (keys : List ℕ) (hn : keys ≠ []) :
    keys.splitBy (fun a b => decide (a = b)) = keys.takeWhile (fun b => decide (b = keys.headD 0))
      ::
        (keys.drop (runLength keys)).splitBy (fun a b => decide (a = b)) := by
  set p : ℕ → Bool := fun b => decide (b = keys.headD 0)
  have hpre : keys.takeWhile p ≠ [] := List.length_pos_iff.mp (run_length_pos hn)
  have hc : (keys.takeWhile p).IsChain (fun x y => decide (x = y)) :=
    List.isChain_iff_getElem.mpr fun _ _ => decide_eq_true <|
      (of_decide_eq_true (List.mem_takeWhile_imp (p := p) (List.getElem_mem _))).trans
        (of_decide_eq_true (List.mem_takeWhile_imp (p := p) (List.getElem_mem _))).symm
  have hb : ∀ x ∈ (keys.takeWhile p).getLast?, ∀ y ∈ (keys.drop (runLength keys)).head?,
      decide (x = y) = false := fun x hx y hy =>
    decide_eq_false (takeWhile_ne_head_dropWhile keys (List.mem_of_mem_getLast? hx) hy)
  conv_lhs => rw [← List.takeWhile_append_dropWhile (p := p) (l := keys), ← drop_runLength]
  rw [List.splitBy_append hb, List.splitBy_of_isChain hpre hc]
  rfl

private def closedBlocks (keys : List ℕ) (I : State Rel) (s : ℕ) : List (List ℕ) :=
  ((List.range s).map (fun i => (pending keys (stage keys I i)).takeWhile
    (fun b => decide (b=(pending keys (stage keys I i)).headD 0)))).filter
      (fun xs => decide (xs≠[]))

private theorem closedBlocks_step (keys : List ℕ) (I : State Rel) (s : ℕ) :
    closedBlocks keys I (s+1) = closedBlocks keys I s ++
      if pending keys (stage keys I s) = [] then [] else
        [(pending keys (stage keys I s)).takeWhile
          (fun b => decide (b = (pending keys (stage keys I s)).headD 0))] := by
  simp only [closedBlocks, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : pending keys (stage keys I s) = []
  · simp [h]
  · simp only [ite_eq_right h, decide_eq_true (List.length_pos_iff.mp (run_length_pos h)), ite_true]

private theorem partition_prefix (keys : List ℕ) (I : State Rel)
    (hl : keys.length = I.ports.length) (s : ℕ) :
    closedBlocks keys I s ++
      (pending keys (stage keys I s)).splitBy (fun a b => decide (a = b)) = keys.splitBy (fun a b
        => decide (a = b)) := by
  induction s with
  | zero => simp [closedBlocks, stage, pending, hl]
  | succ s ih =>
    have hp : (stage keys I s).ports.length ≤ keys.length :=
      (stage_fields keys I hl s).1.trans ((Nat.sub_le _ _).trans hl.ge)
    rw [closedBlocks_step, stage, pending_step keys (stage keys I s) hp]
    by_cases hn : pending keys (stage keys I s) = []
    · simpa only [hn, List.drop_nil, List.splitBy_nil, ↓reduceIte, List.append_nil] using ih
    · rwa [ite_eq_right hn, List.append_assoc, List.singleton_append, ← split_first_run _ hn]

private theorem split_count (keys : List ℕ) :
    (keys.splitBy (fun a b => decide (a = b))).length = if keys = [] then 0 else 1+(keys.zip
      keys.tail).countP (fun p => decide (p.1 ≠ p.2)) := by
  induction keys using List.twoStepInduction with
  | nil => simp
  | singleton a => simp [List.splitBy_of_isChain]
  | cons_cons a b ks _ih ihTail =>
    rw [split_first_run (a :: b :: ks) (List.cons_ne_nil _ _)]
    by_cases hab : a = b
    · subst b
      rw [List.length_cons,
        show (a :: a :: ks).drop (runLength (a :: a :: ks)) =
          (a :: ks).drop (runLength (a :: ks)) by simp [runLength],
        ← List.length_cons, ← split_first_run (a :: ks) (List.cons_ne_nil _ _), ihTail]
      simp
    · simp [runLength, hab, eq_comm, ihTail, Nat.add_assoc]

/-- The nonempty blocks closed by the ACTUAL prefix callbacks are exactly `List.splitBy`
consecutive equality runs, in order. Thus their concatenation is all metadata, and literal
fusion/hide counts are `P-G` and `G`; no separate instrumented execution is used. -/
theorem partition_closeMetadataRuns (I : State Rel) (keys : List ℕ)
    (hl : keys.length = I.ports.length) :
    let states := fun s => (fun J : State Rel => closeFirstMetadataRun J
      (keys.drop (keys.length-J.ports.length)))^[s] I
    let blocks := ((List.range keys.length).map (fun s =>
      (keys.drop (keys.length-(states s).ports.length)).takeWhile
        (fun b => decide (b = (keys.drop (keys.length-(states s).ports.length)).headD 0)))).filter
          (fun xs => decide (xs ≠ []))
    let F := ((List.range keys.length).map (fun s =>
      ((keys.drop (keys.length-(states s).ports.length)).takeWhile
        (fun b => decide (b = (keys.drop (keys.length-(states s).ports.length)).headD
          0))).length-1)).sum
    let G := if keys = [] then 0 else 1+(keys.zip keys.tail).countP (fun p => decide (p.1 ≠ p.2))
    blocks = keys.splitBy (fun a b => decide (a = b)) ∧ blocks.flatten = keys ∧
      F = I.ports.length-G ∧ blocks.length = G ∧ F+blocks.length = I.ports.length := by
  have hp : (stage keys I keys.length).ports = [] :=
    aligned_output I keys hl ▸ (fields_closeMetadataRuns I keys hl).2.1
  have he : closedBlocks keys I keys.length = keys.splitBy (fun a b => decide (a = b)) := by
    simpa only [pending, hp, List.length_nil, Nat.sub_zero, List.drop_length,
      List.splitBy_nil, List.append_nil] using partition_prefix keys I hl keys.length
  have hsum (l : List (List ℕ)) :
      (l.map (fun xs => xs.length - 1)).sum + (l.filter (fun xs => decide (xs ≠ []))).length =
        (l.filter (fun xs => decide (xs ≠ []))).flatten.length := by
    induction l with
    | nil => simp
    | cons xs l ih => cases xs <;> simp at ih ⊢ <;> omega
  have hflat : (closedBlocks keys I keys.length).flatten = keys := he ▸ List.flatten_splitBy _ _
  have htot := hsum ((List.range keys.length).map fun s =>
    (pending keys (stage keys I s)).takeWhile
      (fun b => decide (b = (pending keys (stage keys I s)).headD 0)))
  simp only [List.map_map, Function.comp_def] at htot
  replace htot : _ + (closedBlocks keys I keys.length).length = I.ports.length :=
    htot.trans ((congrArg List.length hflat).trans hl)
  have hlen_eq := he ▸ split_count keys
  dsimp only
  simp_rw [show (fun J : State Rel => closeFirstMetadataRun J
    (keys.drop (keys.length - J.ports.length))) = step keys from rfl, ← stage_iterate]
  exact ⟨he, hflat, Nat.eq_sub_of_add_eq (hlen_eq ▸ htot), hlen_eq, htot⟩

private theorem first_run_agreement {α : Type*} (keys : List ℕ) (values : List α)
    (hl : keys.length = values.length) :
    (keys.zip values).IsChain (fun a b => a.1 = b.1 → a.2 = b.2) ↔
      (values.take (runLength keys)).IsChain (· = ·) ∧
      ((keys.drop (runLength keys)).zip (values.drop (runLength keys))).IsChain
        (fun a b => a.1 = b.1 → a.2 = b.2) := by
  set p := fun b => decide (b = keys.headD 0)
  have hp : (keys.takeWhile p).length = (values.take (runLength keys)).length := by
    rw [List.length_take, Nat.min_eq_left ((run_length_le keys).trans_eq hl)]
    rfl
  have hprefix : ((keys.takeWhile p).zip (values.take (runLength keys))).IsChain
      (fun a b => a.1 = b.1 → a.2 = b.2) ↔ (values.take (runLength keys)).IsChain (· = ·) := by
    conv_rhs => rw [← List.map_snd_zip hp.ge, List.isChain_map]
    exact ⟨fun h => h.imp_of_mem_imp fun a b ha hb hab => hab <|
        (of_decide_eq_true (List.mem_takeWhile_imp (p := p) (List.of_mem_zip ha).1)).trans
          (of_decide_eq_true (List.mem_takeWhile_imp (p := p) (List.of_mem_zip hb).1)).symm,
      fun h => h.imp fun _ _ h _ => h⟩
  have hboundary : ∀ a ∈ ((keys.takeWhile p).zip (values.take (runLength keys))).getLast?,
      ∀ b ∈ ((keys.drop (runLength keys)).zip (values.drop (runLength keys))).head?,
      a.1 = b.1 → a.2 = b.2 := fun a ha b hb he => by
    have ha' := (List.of_mem_zip (List.mem_of_mem_getLast? ha)).1
    have hb' : b.1 ∈ (keys.drop (runLength keys)).head? := by
      cases h1 : keys.drop (runLength keys) <;> cases h2 : values.drop (runLength keys) <;>
        simp only [h1, h2, List.zip_nil_left, List.zip_nil_right, List.zip_cons_cons,
          List.head?_nil, List.head?_cons, Option.mem_def, reduceCtorEq, Option.some.injEq] at hb ⊢
      exact congrArg Prod.fst hb
    exact absurd he (takeWhile_ne_head_dropWhile keys ha' hb')
  rw [show keys.zip values = (keys.takeWhile p).zip (values.take (runLength keys)) ++
      (keys.drop (runLength keys)).zip (values.drop (runLength keys)) by
      conv_lhs => rw [← List.takeWhile_append_dropWhile (p := p) (l := keys), ← drop_runLength,
        ← List.take_append_drop (runLength keys) values, List.zip_append hp],
    List.isChain_append, hprefix]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hboundary⟩⟩

private theorem selected_values_constant (I : State Rel) (keys : List ℕ) (σ : ℕ → Bool)
    (hl : keys.length = I.ports.length)
    (h : (keys.zip (I.ports.map σ)).IsChain (fun a b => a.1 = b.1 → a.2 = b.2)) :
    ∀ z ∈ I.ports.take (runLength keys), σ z = σ (I.ports.headD 0) := by
  cases he : I.ports with
  | nil => simp
  | cons x xs =>
    have hn : keys ≠ [] := fun h => by simp [h, he] at hl
    have hv := ((first_run_agreement keys (I.ports.map σ) (by simpa using hl)).mp h).1
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (run_length_pos hn).ne'
    rw [← List.map_take, hr, he, List.take_succ_cons, List.map_cons] at hv
    intro z hz
    simp only [hr, List.take_succ_cons, List.mem_cons, List.headD_cons] at hz ⊢
    exact hz.elim (congrArg σ) fun h =>
      ((List.pairwise_cons.mp hv.pairwise).1 _ (List.mem_map_of_mem h)).symm

private theorem pull_shift (keys : List ℕ) (I : State Rel) (s : ℕ) :
    pull keys I (s+1) = pull keys (step keys I) s ∘ collapse keys I := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [pull, show stage keys I (s + 1) = stage keys (step keys I) s by
      rw [stage_iterate, stage_iterate, Function.iterate_succ_apply], ih]
    rfl

private theorem pull_chain (keys : List ℕ) (fuel : ℕ) (I : State Rel)
    (hp : I.ports.length ≤ keys.length) (hf : I.ports.length ≤ fuel) :
    ((pending keys I).zip (I.ports.map (pull keys I fuel))).IsChain
      (fun a b => a.1 = b.1 → a.2 = b.2) := by
  induction fuel generalizing I with
  | zero => simp [List.length_eq_zero_iff.mp (by omega : I.ports.length = 0), pending]
  | succ fuel ih =>
    by_cases hz : I.ports = []
    · simp [hz, pending]
    · have hl := pending_length keys I hp
      have := run_length_pos (keys := pending keys I) fun h =>
        hz (List.length_eq_zero_iff.mp (by simpa only [h, List.length_nil] using hl.symm))
      have := step_ports_length keys I hp
      rw [pull_shift]
      refine (first_run_agreement _ _ (by simpa only [List.length_map] using hl)).mpr ⟨?_, ?_⟩
      · rw [← List.map_take, List.map_congr_left
          (g := fun _ => pull keys (step keys I) fuel (I.ports.headD 0)) fun z hz' => by
          simp only [Function.comp_apply, collapse, ite_eq_left hz']]
        exact (List.isChain_map _).mpr (List.isChain_iff_getElem.mpr fun _ _ => rfl)
      · simpa only [pending_step keys I hp, step_ports keys I hp, List.map_map,
          ← List.map_drop] using ih (step keys I) (by omega) (by omega)

private theorem comp_pull_eq (keys : List ℕ) (fuel : ℕ) (I : State Rel)
    (hp : I.ports.length ≤ keys.length) (σ : ℕ → Bool)
    (he : ((pending keys I).zip (I.ports.map σ)).IsChain
      (fun a b => a.1 = b.1 → a.2 = b.2)) :
    σ ∘ pull keys I fuel = σ := by
  induction fuel generalizing I with
  | zero => rfl
  | succ fuel ih =>
    have hl := pending_length keys I hp
    have hσ : σ ∘ collapse keys I = σ := funext fun z => by
      by_cases hm : z ∈ I.ports.take (runLength (pending keys I))
      · simpa only [Function.comp_apply, collapse, ite_eq_left hm] using
          (selected_values_constant I (pending keys I) σ hl he z hm).symm
      · simp only [Function.comp_apply, collapse, ite_eq_right hm]
    have htail := ((first_run_agreement _ _ (by simpa only [List.length_map] using hl)).mp he).2
    have hJ := step_ports_length keys I hp
    rw [pull_shift, ← Function.comp_assoc, ih (step keys I) (by omega) (by
      simpa only [pending_step keys I hp, step_ports keys I hp, List.map_map, hσ,
        ← List.map_drop] using htail), hσ]

/-- ONE satisfying final assignment recovers source truth through the composition of the
ACTUAL global collapses. The adjacent chain says precisely that values agree on every
maximal consecutive equal-key run; different separated runs are not identified by metadata.
No source checker, arity, distinctness or disjoint-name premise is used. -/
theorem recover_closeMetadataRuns (sem : Rel → List Bool → Bool) (I : State Rel)
    (keys : List ℕ) (hl : keys.length = I.ports.length) (τ : ℕ → Bool)
    (ht : (closeMetadataRuns I keys).body.eval sem τ = true) :
    let relabel := closeMetadataRunsRelabel I keys
    I.body.eval sem (τ ∘ relabel) = true ∧
      (keys.zip (I.ports.map (τ ∘ relabel))).IsChain
        (fun a b => a.1 = b.1 → a.2 = b.2) := by
  dsimp only
  refine ⟨by rwa [(fields_closeMetadataRuns I keys hl).1, CSP.eval_relabel] at ht, ?_⟩
  rw [closeMetadataRunsRelabel, ite_eq_left hl, ← List.map_map, List.zip_map_right,
    List.isChain_map]
  have hc : (keys.zip (I.ports.map (pull keys I keys.length))).IsChain
      (fun a b => a.1 = b.1 → a.2 = b.2) := by
    simpa only [pending, hl, Nat.sub_self, List.drop_zero] using
      pull_chain keys keys.length I hl.ge hl.ge
  exact hc.imp fun _ _ h he => congrArg τ (h he)

/-- A source assignment already constant within each consecutive metadata run satisfies
the final body UNCHANGED on every natural name, including unused names. This does not infer
source equalities from arbitrary output values at eliminated labels. -/
theorem forward_closeMetadataRuns (sem : Rel → List Bool → Bool) (I : State Rel)
    (keys : List ℕ) (hl : keys.length = I.ports.length) (σ : ℕ → Bool)
    (hs : I.body.eval sem σ = true)
    (he : (keys.zip (I.ports.map σ)).IsChain (fun a b => a.1 = b.1 → a.2 = b.2)) :
    (closeMetadataRuns I keys).body.eval sem σ = true := by
  rw [(fields_closeMetadataRuns I keys hl).1, CSP.eval_relabel, closeMetadataRunsRelabel,
    ite_eq_left hl, comp_pull_eq keys keys.length I hl.ge σ
      (by simpa only [pending, hl, Nat.sub_self, List.drop_zero] using he)]
  exact hs

end Cslib.Complexity.CSP.CrossInsertion
