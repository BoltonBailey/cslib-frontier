/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.Propagation
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time membership for satisfiable unique games

For each fixed finite alphabet `Fin L`, label propagation
(`Cslib.Complexity.UniqueGames.Propagation.solve`) runs in polynomial time on the multi-tape Turing
machine model under the graph encoding `Graph.encoding (encPi (encFinEnum (Fin L)))` of
`Cslib.Complexity.UniqueGamesConjecture`.

To avoid building closures of type `ℕ → Fin L` at runtime, we evaluate a table-reading check
directly on `(Propagation.run (List.finRange L) g).table`, show it agrees pointwise with
`(Propagation.solve (List.finRange L) g).isSome`, and combine it with
`Propagation.solvedBy_gapUniqueGames_one` and `Propagation.solve_isSome_iff`.

For `L = 0`, `Fin 0` is empty, so no labelling `ℕ → Fin 0` exists: every graph has `unsatVal = 1`
(satisfaction value `0`) and is unsatisfiable (`not_satisfiable_fin_zero`), so
`(GapUniqueGames (Fin 0) 1 s).yes = ∅` and
`{g : Graph (Fin 0 → Fin 0) | IsUniqueGame g ∧ (g.toGraph permutationEval).Satisfiable} = ∅`.
Both belong to `PromiseP` / `P`, decided by the constant-`false` algorithm.

## Main results

* `Cslib.Complexity.UniqueGames.Propagation.computableInPolyTime_isSome_solve`: for every
  `[NeZero L]`, `(solve (List.finRange L) ·).isSome` is computable in polynomial time under
  `Graph.encoding (encPi (encFinEnum (Fin L)))`.
* `Cslib.Complexity.gapUniqueGames_one_mem_PromiseP_of_pos`: for `0 < L` and every `s : ℝ`,
  `GapUniqueGames (Fin L) 1 s ∈ PromiseP (Graph.encoding (encPi (encFinEnum (Fin L))))`.
* `Cslib.Complexity.gapUniqueGames_zero_mem_PromiseP`: explicit characterization and `PromiseP`
  membership for `L = 0`.
* `Cslib.Complexity.gapUniqueGames_one_mem_PromiseP`: unconditional `PromiseP` membership for all
  `L : ℕ` and `s : ℝ`.
* `Cslib.Complexity.isUniqueGame_mem_P`, `Cslib.Complexity.satisfiable_uniqueGame_mem_P`: `P`
  membership for recognizing unique games and deciding their satisfiability.
-/

public section

namespace Cslib.Complexity.UniqueGames.Propagation

open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

section PolyTime

open ComputableInPolyTime

private noncomputable abbrev encUGFn (L : ℕ) : (Fin L → Fin L) ↪ List Bool :=
  encPi (encFinEnum (Fin L))

private noncomputable abbrev encUGGraph (L : ℕ) : Graph (Fin L → Fin L) ↪ List Bool :=
  Graph.encoding (encUGFn L)

private noncomputable abbrev encUGEdge (L : ℕ) : Edge (Fin L → Fin L) ↪ List Bool :=
  Edge.encoding (encUGFn L)

private noncomputable abbrev encUGTable (L : ℕ) : List (Option (Fin L → Fin L)) ↪ List Bool :=
  encList (encSilentOption (encUGFn L))

private noncomputable def encUGCand (L : ℕ) : (Fin L → Bool) ↪ List Bool :=
  encPi encBool

private abbrev encUGVerts : List ℕ ↪ List Bool :=
  encList encUnary

noncomputable section

private enc_structure encUGState (L : ℕ) : State (Fin L) where
  table : (encUGTable L),
  cand : (encUGCand L),
  stack : encUGVerts,
  comp : encUGVerts

end

attribute [local fun_prop] encUGState_table_polyTime encUGState_cand_polyTime
  encUGState_stack_polyTime encUGState_comp_polyTime encUGState_mk_polyTime

private abbrev optBound (L : ℕ) : ℕ := L * (2 * L + 1) + 1

private abbrev optCellBound (L : ℕ) : ℕ := 2 * optBound L + 1

private lemma optBound_spec (L : ℕ) (o : Option (Fin L → Fin L)) :
    (encSilentOption (encUGFn L) o).length ≤ optBound L := by
  cases o with
  | none => simp [encSilentOption_none]
  | some f =>
    have hpi := length_encPi_le (encFinEnum (Fin L)) f (bound := L) fun i =>
      (length_encFinEnum_lt (f i)).le.trans (by simp)
    enc_len [Fintype.card_fin, optBound, encUGFn] at hpi ⊢

private lemma candBound_spec (L : ℕ) (c : Fin L → Bool) :
    (encUGCand L c).length ≤ 3 * L := by
  have hpi := length_encPi_le encBool c (bound := 1) fun _ => by simp [encBool_apply]
  simpa [encUGCand, Nat.mul_comm] using hpi

private lemma length_encUGState_eq (L : ℕ) (S : State (Fin L)) :
    (encUGState L S).length =
      2 * (encUGTable L S.table).length + 2 * (encUGCand L S.cand).length +
        2 * (encUGVerts S.stack).length + (encUGVerts S.comp).length + 3 := by
  enc_len [encUGState_apply, encUGStateFields]

private lemma length_encUGTable_le_mul (L : ℕ) (t : List (Option (Fin L → Fin L))) :
    (encUGTable L t).length ≤ t.length * optCellBound L :=
  length_encList_le (encSilentOption (encUGFn L)) t fun o _ => optBound_spec L o

@[local fun_prop]
private theorem poly_slots (L : ℕ) :
    ComputableInPolyTime (slots (C := Fin L → Fin L)) (encUGGraph L) encUnary :=
  ((unary_foldl_max 0).comp (by polytime : ComputableInPolyTime
    (fun g : Graph (Fin L → Fin L) => g.vertices :: g.edges.map fun e => max e.src e.dst + 1)
    (encUGGraph L) (encList encUnary))).of_enc_eq fun g => by simp [slots, List.foldl_map]

@[local fun_prop]
private theorem poly_push {L : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → State (Fin L)} {w : γ → ℕ} {f : γ → Fin L → Fin L}
    (hs : ComputableInPolyTime s encIn (encUGState L))
    (hw : ComputableInPolyTime w encIn encUnary)
    (hf : ComputableInPolyTime f encIn (encUGFn L)) :
    ComputableInPolyTime (fun x => push (s x) (w x) (f x)) encIn (encUGState L) := by
  polytime [push]

@[local fun_prop]
private theorem poly_get {L : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → State (Fin L)} {v : γ → ℕ}
    (hs : ComputableInPolyTime s encIn (encUGState L))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).get (v x)) encIn (encSilentOption (encUGFn L)) := by
  polytime [State.get]

@[local fun_prop]
private theorem poly_extend (L : ℕ) :
    ComputableInPolyTime
      (fun p : State (Fin L) × Edge (Fin L → Fin L) => extend (List.finRange L) p.1 p.2)
      (encProd (encUGState L) (encUGEdge L)) (encUGState L) := by
  unfold extend
  option_match_to_elim
  have hpre : ComputableInPolyTime
      (fun r : (Fin L → Fin L) × (Fin L → Fin L) => preimage (List.finRange L) r.1 ∘ r.2)
      (encProd (encUGFn L) (encUGFn L)) (encUGFn L) := of_finite _
  have hcomp : ComputableInPolyTime
      (fun r : (Fin L → Fin L) × (Fin L → Fin L) => r.1 ∘ r.2)
      (encProd (encUGFn L) (encUGFn L)) (encUGFn L) := of_finite _
  polytime

@[local fun_prop]
private theorem poly_prune (L : ℕ) :
    ComputableInPolyTime
      (fun p : State (Fin L) × Edge (Fin L → Fin L) => prune p.1 p.2)
      (encProd (encUGState L) (encUGEdge L)) (encUGState L) := by
  unfold prune
  option_match_to_elim
  refine optionElimWithInput (by polytime) (by polytime)
    (optionElimWithInput (by polytime) (by polytime)
      (encUGState_mk_polyTime L (by polytime) ?_ (by polytime) (by polytime)))
  exact (of_finite (encIn := encProd (encProd (encUGCand L) (encUGFn L))
      (encProd (encUGFn L) (encUGFn L))) (encOut := encUGCand L)
    fun r a => r.1.1 a && decide (r.2.1 (r.1.2 a) = r.2.2 a)).comp
    (by fun_prop : ComputableInPolyTime
      (fun p : ((State (Fin L) × Edge (Fin L → Fin L)) × (Fin L → Fin L)) × (Fin L → Fin L) =>
        ((p.1.1.1.cand, p.1.2), (p.1.1.2.constraint, p.2))) _ _)

private def visitGrowth (L : ℕ) (n : ℕ) : ℕ :=
  4 * optCellBound L + 2 * (2 * n + 1) + 6 * L

private lemma length_encUGState_push_le (L : ℕ) (S : State (Fin L)) (w : ℕ) (f : Fin L → Fin L) :
    (encUGState L (push S w f)).length ≤
      (encUGState L S).length + 4 * optCellBound L + 2 * (2 * w + 1) := by
  have htab := length_encList_set_le (encSilentOption (encUGFn L)) S.table w (some f)
  have hopt := optBound_spec L (some f)
  enc_len [length_encUGState_eq, push, optCellBound, encUGVerts, encUGTable]

private lemma length_encUGState_prune_le (L : ℕ) (S : State (Fin L)) (e : Edge (Fin L → Fin L)) :
    (encUGState L (prune S e)).length ≤ (encUGState L S).length + 6 * L := by
  obtain ⟨p, hp⟩ := prune_eq S e
  have hcand := candBound_spec L (fun a => S.cand a && p a)
  enc_len [hp, length_encUGState_eq]

private lemma length_encUGState_visit_le (L : ℕ) (labels : List (Fin L)) (S : State (Fin L))
    (e : Edge (Fin L → Fin L)) (n : ℕ) (hsrc : e.src < n) (hdst : e.dst < n) :
    (encUGState L (visit labels S e)).length ≤
      (encUGState L S).length + visitGrowth L n := by
  refine (length_encUGState_prune_le L (extend labels S e) e).trans ?_
  unfold extend visitGrowth
  split
  · exact (Nat.add_le_add_right (length_encUGState_push_le L S e.dst _) _).trans (by omega)
  · exact (Nat.add_le_add_right (length_encUGState_push_le L S e.src _) _).trans (by omega)
  · omega

@[local fun_prop]
private theorem poly_scan (L : ℕ) :
    ComputableInPolyTime
      (fun p : Graph (Fin L → Fin L) × State (Fin L) => scan (List.finRange L) p.1 p.2)
      (encProd (encUGGraph L) (encUGState L)) (encUGState L) := by
  simp_rw [show ∀ g (S : State (Fin L)), scan (List.finRange L) g S =
      S.stack.head?.elim S fun u =>
        (adj g u).foldl (visit (List.finRange L)) ⟨S.table, S.cand, S.stack.drop 1, u :: S.comp⟩
    from fun _ S => by cases h : S.stack <;> simp [scan, h]]
  exact optionElimWithInput (by fun_prop) (by fun_prop) <|
    foldlWithInput_of_bounded_growth (encA := encUGEdge L) (by fun_prop)
      ⟨by polytime [adj, incident], by polytime [visit], inferInstance, inferInstance⟩
      ⟨by growth_poly [poly_slots L], fun q acc e he =>
        length_encUGState_visit_le L _ acc e (slots q.1.1)
          (src_lt_slots (List.mem_filter.mp he).1) (dst_lt_slots (List.mem_filter.mp he).1)⟩

private theorem poly_settle (L : ℕ) [NeZero L] :
    ComputableInPolyTime (settle (List.finRange L)) (encUGState L) (encUGState L) := by
  have hcandPick : ComputableInPolyTime
      (fun c : Fin L → Bool => ((List.finRange L).find? c).getD default)
      (encUGCand L) (encFinEnum (Fin L)) := of_finite _
  have hfreeze : ComputableInPolyTime (fun p : Fin L × Option (Fin L → Fin L) => freeze p.1 p.2)
      (encProd (encFinEnum (Fin L)) (encSilentOption (encUGFn L))) (encSilentOption (encUGFn L)) :=
    of_finite _
  unfold settle
  refine encUGState_mk_polyTime L (foldlWithInput_of_bounded_growth (encA := encUnary)
    (by fun_prop) ⟨by fun_prop, by polytime, inferInstance, inferInstance⟩
    ⟨.const (optCellBound L), fun S t v _ => ?_⟩) (by fun_prop) (by fun_prop) (by fun_prop)
  refine (length_encList_set_le (encSilentOption (encUGFn L)) t v _).trans ?_
  have := optBound_spec L (freeze (((List.finRange L).find? S.cand).getD default) (t.getD v none))
  enc_len [encUGTable, optCellBound]

private lemma length_encUGState_scan_le (L : ℕ) (labels : List (Fin L))
    (g : Graph (Fin L → Fin L)) (S : State (Fin L)) :
    (encUGState L (scan labels g S)).length ≤
      (encUGState L S).length + g.edges.length * visitGrowth L (slots g) := by
  unfold scan
  cases hs : S.stack with
  | nil => exact Nat.le_add_right _ _
  | cons u rest =>
    have hS₀ : (encUGState L { S with stack := rest, comp := u :: S.comp }).length ≤
        (encUGState L S).length := by enc_len [length_encUGState_eq, hs, encUGVerts]
    let rec go : ∀ (l : List (Edge (Fin L → Fin L))) (acc : State (Fin L)), (∀ e ∈ l, e ∈ g.edges) →
        (encUGState L (l.foldl (visit labels) acc)).length ≤
          (encUGState L acc).length + l.length * visitGrowth L (slots g)
      | [], _, _ => by simp
      | e :: l, acc, hl => by
        have he := hl e List.mem_cons_self
        have := length_encUGState_visit_le L labels acc e (slots g)
          (src_lt_slots he) (dst_lt_slots he)
        have := go l (visit labels acc e) fun _ h => hl _ (List.mem_cons_of_mem _ h)
        simp only [List.foldl_cons, List.length_cons, Nat.succ_mul] at this ⊢
        omega
    exact (go (adj g u) _ fun e he => (List.mem_filter.mp he).1).trans
      (Nat.add_le_add hS₀ (Nat.mul_le_mul_right _ (List.length_filter_le _ _)))

private lemma length_encUGState_iterate_scan_le (L : ℕ) (labels : List (Fin L))
    (g : Graph (Fin L → Fin L)) (S : State (Fin L)) (k : ℕ) :
    (encUGState L ((scan labels g)^[k] S)).length ≤
      (encUGState L S).length + k * (g.edges.length * visitGrowth L (slots g)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := length_encUGState_scan_le L labels g ((scan labels g)^[k] S)
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    omega

private lemma length_encUGState_settle_le (L : ℕ) [NeZero L] (labels : List (Fin L))
    (S : State (Fin L)) :
    (encUGState L (settle labels S)).length ≤
      4 * (S.table.length * optCellBound L) + 2 * (3 * L) +
        2 * (encUGVerts S.stack).length + 4 := by
  have htab := (length_encUGTable_le_mul L (settle labels S).table).trans (by rw [settle_length])
  have hcand := candBound_spec L (settle labels S).cand
  enc_len [length_encUGState_eq, settle, encUGVerts] at htab hcand ⊢

private theorem poly_step (L : ℕ) [NeZero L] :
    ComputableInPolyTime
      (fun p : (Graph (Fin L → Fin L) × State (Fin L)) × Edge (Fin L → Fin L) =>
        step (List.finRange L) p.1.1 p.1.2 p.2)
      (encProd (encProd (encUGGraph L) (encUGState L)) (encUGEdge L)) (encUGState L) := by
  unfold step
  option_match_to_elim
  exact optionElimWithInput (by fun_prop)
    ((poly_settle L).comp (iterateWithInput_of_bounded_growth (by fun_prop) (by polytime [start])
      (by polytime) ⟨by growth_poly [poly_slots L],
        fun p acc => length_encUGState_scan_le L _ p.1.1 acc⟩)) (by fun_prop)

private def runBound (L : ℕ) (g : Graph (Fin L → Fin L)) : ℕ :=
  4 * (slots g * optCellBound L) + 2 * (3 * L) +
    2 * (4 * (slots g * optCellBound L) + 2 * (3 * L) +
      2 * (2 * slots g + 1) + 4 + slots g * (g.edges.length * visitGrowth L (slots g))) + 4

private lemma length_encUGState_step_le (L : ℕ) [NeZero L]
    (g : Graph (Fin L → Fin L)) (acc : State (Fin L)) (e : Edge (Fin L → Fin L))
    (he : e ∈ g.edges) (hlen : acc.table.length = slots g)
    (hbound : (encUGState L acc).length ≤ runBound L g) :
    (encUGState L (step (List.finRange L) g acc e)).length ≤ runBound L g := by
  unfold step
  rcases acc.get e.src with _ | _
  · have hsrc := src_lt_slots he
    have hstartLen : (start acc e.src).table.length = slots g := by simpa [start] using hlen
    have htab := (length_encUGTable_le_mul L (start acc e.src).table).trans (by rw [hstartLen])
    have hcand := candBound_spec L (fun _ : Fin L => true)
    have hS₀ := length_encUGState_eq L (start acc e.src)
    have hiter :=
      length_encUGState_iterate_scan_le L (List.finRange L) g (start acc e.src) (slots g)
    have hset := length_encUGState_settle_le L (List.finRange L)
      ((scan (List.finRange L) g)^[slots g] (start acc e.src))
    have hstack := length_encUGState_eq L ((scan (List.finRange L) g)^[slots g] (start acc e.src))
    rw [length_iterate_scan, hstartLen] at hset
    enc_len [start, encUGVerts, runBound] at hS₀ htab hiter hset hstack ⊢
  · exact hbound

private theorem poly_run (L : ℕ) [NeZero L] :
    ComputableInPolyTime (run (List.finRange L)) (encUGGraph L) (encUGState L) := by
  unfold run
  refine (foldlWith_spec id' (by fun_prop) (by polytime [init]) (poly_step L)
    (fun g _ acc => acc.table.length = slots g ∧ (encUGState L acc).length ≤ runBound L g)
    (fun g => ?_) (fun g _ acc e hpre ⟨hlen, hbound⟩ =>
      ⟨(length_step _ g acc e).trans hlen,
        length_encUGState_step_le L g acc e (hpre.subset (by simp)) hlen hbound⟩)
    (by growth_poly [poly_slots L]) (fun _ _ _ _ h => h.2)).1
  have htab : (encUGTable L (List.replicate (slots g) none)).length = slots g := by
    simp [encUGTable, length_encList]
  have hcand := candBound_spec L (fun _ : Fin L => true)
  refine ⟨List.length_replicate, ?_⟩
  enc_len [init, length_encUGState_eq, htab, encUGVerts, runBound]

end PolyTime

/-- Label propagation over `List.finRange L` is polynomial-time computable in the multi-tape
Turing machine model under the `UniqueGamesConjecture` graph encoding. -/
theorem computableInPolyTime_isSome_solve (L : ℕ) [NeZero L] :
    ComputableInPolyTime (fun g : Graph (Fin L → Fin L) => (solve (List.finRange L) g).isSome)
      (Graph.encoding (encPi (encFinEnum (Fin L)))) encBool := by
  have hval : ComputableInPolyTime
      (fun o : Option (Fin L → Fin L) => o.elim default fun f => f default)
      (encSilentOption (encUGFn L)) (encFinEnum (Fin L)) := .of_finite _
  have hchk : ComputableInPolyTime
      (fun r : (Fin L → Fin L) × (Fin L × Fin L) => decide (r.1 r.2.1 = r.2.2))
      (encProd (encUGFn L) (encProd (encFinEnum (Fin L)) (encFinEnum (Fin L)))) encBool :=
    .of_finite _
  have := encUGState_table_polyTime L (poly_run L)
  exact (by polytime [check, labelling, State.get] : ComputableInPolyTime
    (fun g : Graph (Fin L → Fin L) => check g (labelling (List.finRange L) g))
    (encUGGraph L) encBool).of_enc_eq fun g => congrArg encBool <| by
      cases h : check g (labelling (List.finRange L) g) <;> simp [solve, h]

end Cslib.Complexity.UniqueGames.Propagation

namespace Cslib.Complexity

open Cslib.Complexity.UniqueGames.Propagation Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-- For `0 < L`, `GapUniqueGames (Fin L) 1 s` is in `PromiseP` under the encoding of
`UniqueGamesConjecture`, via label propagation over `List.finRange L`. -/
theorem gapUniqueGames_one_mem_PromiseP_of_pos {L : ℕ} (hL : 0 < L) (s : ℝ) :
    GapUniqueGames (Fin L) 1 s ∈ PromiseP (Graph.encoding (encPi (encFinEnum (Fin L)))) :=
  have : NeZero L := ⟨hL.ne'⟩
  mem_PromiseP_iff.2 ⟨_, computableInPolyTime_isSome_solve L,
    solvedBy_gapUniqueGames_one (fun a => List.mem_finRange a) s⟩

/-- Over `Fin 0`, no labelling `ℕ → Fin 0` exists, so no graph is satisfiable. -/
theorem not_satisfiable_fin_zero (g : Graph (Fin 0 → Fin 0)) :
    ¬ (g.toGraph permutationEval).Satisfiable :=
  fun ⟨σ, _⟩ => Fin.elim0 (σ 0)

/-- Over `Fin 0`, no labelling `ℕ → Fin 0` exists, so every graph has `unsatVal = 1`
(satisfaction value `0`) and `GapUniqueGames (Fin 0) 1 s` has no yes-instances. -/
theorem gapUniqueGames_zero_yes (s : ℝ) :
    (GapUniqueGames (Fin 0) 1 s).yes = ∅ := by
  ext g
  simp [GapUniqueGames, ConstraintGraph.unsatVal_eq_one_of_isEmpty]

/-- Over `Fin 0`, every graph has satisfaction value `0` and every edge table `Fin 0 → Fin 0` is
bijective, so `GapUniqueGames (Fin 0) 1 s` has every graph as a no-instance when `0 ≤ s < 1` and
no no-instances otherwise. -/
theorem gapUniqueGames_zero_no (s : ℝ) :
    (GapUniqueGames (Fin 0) 1 s).no = if 0 ≤ s ∧ s < 1 then Set.univ else ∅ := by
  ext g
  have hu : IsUniqueGame g := fun _ _ => ⟨fun a => Fin.elim0 a, fun b => Fin.elim0 b⟩
  split_ifs with h <;>
    simp [GapUniqueGames, ConstraintGraph.unsatVal_eq_one_of_isEmpty, hu, h]

/-- `GapUniqueGames (Fin 0) 1 s ∈ PromiseP`: there are no yes-instances, so the constant-`false`
decider solves the promise problem. -/
theorem gapUniqueGames_zero_mem_PromiseP (s : ℝ) :
    GapUniqueGames (Fin 0) 1 s ∈ PromiseP (Graph.encoding (encPi (encFinEnum (Fin 0)))) :=
  mem_PromiseP_iff.2 ⟨fun _ => false, .const false,
    fun _ hg => (gapUniqueGames_zero_yes s ▸ hg).elim, fun _ _ => rfl⟩

/-- For every alphabet size `L : ℕ` and soundness threshold `s : ℝ`, `GapUniqueGames (Fin L) 1 s`
belongs to `PromiseP` under the encoding used by `UniqueGamesConjecture`. -/
theorem gapUniqueGames_one_mem_PromiseP (L : ℕ) (s : ℝ) :
    GapUniqueGames (Fin L) 1 s ∈ PromiseP (Graph.encoding (encPi (encFinEnum (Fin L)))) :=
  Nat.eq_zero_or_pos L |>.elim (fun h => h ▸ gapUniqueGames_zero_mem_PromiseP s)
    (fun h => gapUniqueGames_one_mem_PromiseP_of_pos h s)

private def isUniqueGameBool (L : ℕ) (g : Graph (Fin L → Fin L)) : Bool :=
  g.edges.all fun e => decide (Function.Bijective e.constraint)

private theorem isUniqueGameBool_eq_true (L : ℕ) (g : Graph (Fin L → Fin L)) :
    isUniqueGameBool L g = true ↔ IsUniqueGame g := by
  simp [isUniqueGameBool, IsUniqueGame]

private theorem computableInPolyTime_isUniqueGameBool (L : ℕ) :
    ComputableInPolyTime (isUniqueGameBool L)
      (Graph.encoding (encPi (encFinEnum (Fin L)))) encBool := by
  have hbij : ComputableInPolyTime (fun f : Fin L → Fin L => decide (Function.Bijective f))
      (encPi (encFinEnum (Fin L))) encBool := .of_finite _
  polytime [isUniqueGameBool]

/-- Checking `IsUniqueGame` belongs to `P` for every fixed alphabet size `L`. -/
theorem isUniqueGame_mem_P (L : ℕ) :
    {g : Graph (Fin L → Fin L) | IsUniqueGame g} ∈
      P (Graph.encoding (encPi (encFinEnum (Fin L)))) :=
  ⟨isUniqueGameBool L, computableInPolyTime_isUniqueGameBool L,
    fun g => (isUniqueGameBool_eq_true L g).symm⟩

/-- Deciding satisfiability of unique games belongs to `P` for every fixed alphabet size `L`. -/
theorem satisfiable_uniqueGame_mem_P (L : ℕ) :
    {g : Graph (Fin L → Fin L) | IsUniqueGame g ∧ (g.toGraph permutationEval).Satisfiable} ∈
      P (Graph.encoding (encPi (encFinEnum (Fin L)))) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact (show {g : Graph (Fin 0 → Fin 0) |
        IsUniqueGame g ∧ (g.toGraph permutationEval).Satisfiable} = ∅ from
      Set.eq_empty_of_forall_notMem fun g h => not_satisfiable_fin_zero g h.2) ▸ empty_mem_P
  · have : NeZero L := ⟨hL.ne'⟩
    have := computableInPolyTime_isUniqueGameBool L
    have := computableInPolyTime_isSome_solve L
    exact ⟨fun g => isUniqueGameBool L g && (solve (List.finRange L) g).isSome, by polytime,
      fun g => by simp +contextual [isUniqueGameBool_eq_true, and_congr_right_iff,
        solve_isSome_iff (fun a => List.mem_finRange a)]⟩

end Cslib.Complexity
