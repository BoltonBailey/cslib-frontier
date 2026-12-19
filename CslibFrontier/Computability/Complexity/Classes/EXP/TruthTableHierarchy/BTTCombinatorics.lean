/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine
import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.Simulation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Flatten

/-!
# Greedy-sunflower bucket-splitting combinatorics for `≤ᵖ_{btt}` non-sparseness

Internal Layer-A combinatorial engine for the Buhrman–Homer (1992) / Watanabe (1987)
unconditional `≤ᵖ_{btt}` non-sparseness theorem: defines `BTTEntry`, `BTTParam`, `BTTState`,
polynomial-time bucket-splitting `diagStep`, polynomial size preservation (`StateBounded`),
sunflower witness preservation (`HasWitness`, `KillsOracle`), and ID uniqueness (`AllIdsNodup`).

## Main results

* `Cslib.Complexity.TruthTableHierarchy.computableInPolyTime_diagStep`,
  `Cslib.Complexity.TruthTableHierarchy.diagStep_preserves_stateBounded`,
  `Cslib.Complexity.TruthTableHierarchy.length_encBTTState_le`: polynomial-time and state-size
  contract.
* `Cslib.Complexity.TruthTableHierarchy.diagStep_iterate_witness`,
  `Cslib.Complexity.TruthTableHierarchy.diagStep_zero_kills`: witness preservation and termination.
* `Cslib.Complexity.TruthTableHierarchy.diagStep_iterate_allIds_props`: ID uniqueness and range
  invariance across rounds.
-/

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

public section

namespace Cslib.Complexity.TruthTableHierarchy

/-! ### Bucket-splitting records and polynomial-time step -/

/-- One instance inside a bucket: block index `id` and `(query, fixedAnswer)` list `pairs`. -/
structure BTTEntry where
  /-- Index into the enumerated word block. -/
  id : ℕ
  /-- Query strings paired with optional fixed oracle answers. -/
  pairs : List (List Bool × Option Bool)

/-- Flattened `encProd` encoding of `BTTEntry`. -/
enc_structure encBTTEntry : BTTEntry where
  id : encUnary,
  pairs : (encList (encProd encBits (encOption encBool)))

/-- Parameters carried across the `k + 1` bucket-splitting rounds. -/
structure BTTParam where
  /-- Machine description of the combiner `d`. -/
  decDesc : Desc
  /-- Unary step/time budget `N`. -/
  budget : ℕ
  /-- Sparsity threshold `s`. -/
  sparseBound : ℕ
  /-- Enumerated block of candidate words. -/
  words : List (List Bool)

/-- Flattened `encProd` encoding of `BTTParam`. -/
enc_structure encBTTParam : BTTParam where
  decDesc : eDesc,
  budget : encUnary,
  sparseBound : encUnary,
  words : (encList encBits)

/-- State of the iterative bucket-splitting procedure: active buckets and committed assignments. -/
structure BTTState where
  /-- Active buckets of partially restricted entries. -/
  buckets : List (List BTTEntry)
  /-- Committed `(id, value)` diagonal assignments. -/
  assigned : List (ℕ × Bool)

/-- Flattened `encProd` encoding of `BTTState`. -/
enc_structure encBTTState : BTTState where
  buckets : (encList (encList encBTTEntry)),
  assigned : (encList (encProd encUnary encBool))

/-- The unfixed queries remaining in a `BTTEntry`. -/
@[expose] def freeQueries (e : BTTEntry) : List (List Bool) :=
  (e.pairs.filter fun p => !p.2.isSome).map Prod.fst

@[fun_prop]
private theorem computableInPolyTime_freeQueries :
    ComputableInPolyTime freeQueries encBTTEntry (encList encBits) := by
  polytime [freeQueries]

private def restrictEntry (z : List Bool) (b : Bool) (e : BTTEntry) : BTTEntry :=
  { id := e.id
    pairs := e.pairs.map fun p => if p.1 == z && !p.2.isSome then (p.1, some b) else p }

@[fun_prop]
private theorem computableInPolyTime_restrictEntry {α : Type} {encIn : α ↪ List Bool}
    {fz : α → List Bool} {fb : α → Bool} {fe : α → BTTEntry}
    (hz : ComputableInPolyTime fz encIn encBits) (hb : ComputableInPolyTime fb encIn encBool)
    (he : ComputableInPolyTime fe encIn encBTTEntry) :
    ComputableInPolyTime (fun a => restrictEntry (fz a) (fb a) (fe a)) encIn encBTTEntry := by
  have _ := hz
  have _ := hb
  have _ := he
  polytime [restrictEntry]

/-- Evaluate combiner `par.decDesc` on `e`'s word with every unfixed query answered `false`. -/
@[expose] noncomputable def evalZero (par : BTTParam) (e : BTTEntry) : Bool :=
  let w := par.words[e.id]?.getD []
  let ans := e.pairs.map fun p => p.2.getD false
  let out := universal (par.decDesc, (encProd encBits encBits (w, ans)).map eBit, par.budget)
  decide (out.1 = [eBit true])

@[fun_prop]
private theorem computableInPolyTime_evalZero :
    ComputableInPolyTime (fun p : BTTParam × BTTEntry => evalZero p.1 p.2)
      (encProd encBTTParam encBTTEntry) encBool := by
  have _ : ComputableInPolyTime
      (fun p : BTTParam × BTTEntry => p.2.pairs.map fun q => q.2.getD false)
      (encProd encBTTParam encBTTEntry) encBits :=
    ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop)
  polytime [evalZero]

private def greedyDisjointStep (s : ℕ) (acc : List BTTEntry) (e : BTTEntry) : List BTTEntry :=
  if acc.length < s + 1 &&
     acc.all (fun e' => (freeQueries e).all fun z => decide (z ∉ freeQueries e')) then
    acc ++ [e]
  else acc

private def greedyDisjoint (s : ℕ) (B : List BTTEntry) : List BTTEntry :=
  B.foldl (greedyDisjointStep s) []

@[fun_prop]
private theorem computableInPolyTime_greedyDisjoint :
    ComputableInPolyTime (fun p : ℕ × List BTTEntry => greedyDisjoint p.1 p.2)
      (encProd encUnary (encList encBTTEntry)) (encList encBTTEntry) := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List BTTEntry) × BTTEntry =>
        let (sAcc, e) := p
        greedyDisjointStep sAcc.1 sAcc.2 e)
      (encProd (encProd encUnary (encList encBTTEntry)) encBTTEntry) (encList encBTTEntry) := by
    polytime [greedyDisjointStep]
  exact (ComputableInPolyTime.foldlWith_spec (par := Prod.fst) (list := Prod.snd)
    (init := fun _ => []) (step := greedyDisjointStep) (by fun_prop) (by fun_prop) (.const []) hstep
    (fun _ consumed acc => List.Sublist acc consumed) (fun _ => List.nil_sublist _)
    (fun _ consumed acc e _ hsub => by
      dsimp only [greedyDisjointStep]
      split_ifs
      · exact hsub.append (List.Sublist.refl [e])
      · exact hsub.trans (List.sublist_append_left consumed [e]))
    (size := fun p => (encList encBTTEntry p.2).length)
    (ComputableInPolyTime.snd encUnary (encList encBTTEntry)).polyBounded_length
    (fun _ _ _ hpref hsub => length_encList_sublist encBTTEntry (hsub.trans hpref.sublist))).1

private def hitCount (B : List BTTEntry) (z : List Bool) : ℕ :=
  (B.filter fun e => decide (z ∈ freeQueries e)).length

@[local simp]
private theorem hitCount_cons (e : BTTEntry) (B : List BTTEntry) (z : List Bool) :
    hitCount (e :: B) z = hitCount B z + if z ∈ freeQueries e then 1 else 0 := by
  unfold hitCount
  rw [List.filter_cons]
  by_cases hz : z ∈ freeQueries e <;> simp [hz]

private def pickBestQuery (B : List BTTEntry) (H : List (List Bool)) : List Bool :=
  H.foldl (fun best z => if hitCount B best < hitCount B z then z else best) (H.headD [])

@[fun_prop]
private theorem computableInPolyTime_pickBestQuery :
    ComputableInPolyTime (fun p : List BTTEntry × List (List Bool) => pickBestQuery p.1 p.2)
      (encProd (encList encBTTEntry) (encList encBits)) encBits := by
  have hstep : ComputableInPolyTime
      (fun p : (List BTTEntry × List Bool) × List Bool =>
        let (Bbest, z) := p
        if hitCount Bbest.1 Bbest.2 < hitCount Bbest.1 z then z else Bbest.2)
      (encProd (encProd (encList encBTTEntry) encBits) encBits) encBits := by
    polytime [hitCount]
  exact (ComputableInPolyTime.foldlWith_spec (par := Prod.fst) (list := Prod.snd)
    (init := fun p => p.2.headD [])
    (step := fun B best z => if hitCount B best < hitCount B z then z else best)
    (by fun_prop) (by fun_prop) (by fun_prop) hstep
    (fun p _ best => best = [] ∨ best ∈ p.2)
    (fun p => by cases p.2 with | nil => exact .inl rfl | cons _ _ => exact .inr (by simp))
    (fun _ _ _ _ hpref hinv => by
      split_ifs
      · exact .inr (hpref.sublist.subset (by simp))
      · exact hinv)
    (size := fun p => (encList encBits p.2).length)
    (ComputableInPolyTime.snd (encList encBTTEntry) (encList encBits)).polyBounded_length
    (fun p _ _ _ hinv => hinv.elim (fun h => by simp [h])
      (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits) p.2 _))).1

private def splitHalf (useDrop bit : Bool) (z : List Bool) (Bstar : List BTTEntry) :
    List BTTEntry :=
  (if useDrop then Bstar.drop (Bstar.length / 2) else Bstar.take (Bstar.length / 2)).map
    (restrictEntry z bit)

@[fun_prop]
private theorem computableInPolyTime_splitHalf (useDrop bit : Bool) :
    ComputableInPolyTime (fun p : List Bool × List BTTEntry => splitHalf useDrop bit p.1 p.2)
      (encProd encBits (encList encBTTEntry)) (encList encBTTEntry) := by
  have hslice : ComputableInPolyTime
      (fun p : List Bool × List BTTEntry =>
        if useDrop then p.2.drop (p.2.length / 2) else p.2.take (p.2.length / 2))
      (encProd encBits (encList encBTTEntry)) (encList encBTTEntry) := by
    cases useDrop
    · exact ComputableInPolyTime.listTakeWithInput (by polytime) (by polytime)
    · exact ComputableInPolyTime.listDropWithInput (by polytime) (by polytime)
  refine ComputableInPolyTime.mapWithInput hslice ?_
  polytime

private theorem mem_splitHalf {u b : Bool} {z : List Bool} {L : List BTTEntry} {e : BTTEntry}
    (he : e ∈ splitHalf u b z L) : ∃ e₀ ∈ L, e = restrictEntry z b e₀ := by
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  cases u
  · exact ⟨e₀, List.mem_of_mem_take he₀, rfl⟩
  · exact ⟨e₀, List.mem_of_mem_drop he₀, rfl⟩

private def stepBucketSplit (s : ℕ) (B : List BTTEntry) : List (List BTTEntry) :=
  let z := pickBestQuery B ((greedyDisjoint s B).flatMap freeQueries)
  let Bstar := B.filter fun e => decide (z ∈ freeQueries e)
  [splitHalf false false z Bstar, splitHalf true true z Bstar].filter fun b => !b.isEmpty

private noncomputable def stepBucket (par : BTTParam) (B : List BTTEntry) :
    List (List BTTEntry) × List (ℕ × Bool) :=
  if B.isEmpty then ([], [])
  else
    (B.find? fun e => (freeQueries e).isEmpty).elim
      (let M := greedyDisjoint par.sparseBound B
       if par.sparseBound + 1 ≤ M.length then
         ([], M.map fun e => (e.id, !evalZero par e))
       else
         (stepBucketSplit par.sparseBound B, []))
      (fun e => ([], [(e.id, !evalZero par e)]))

/-- One global round of the bucket-splitting diagonalization. -/
noncomputable def diagStep (par : BTTParam) (st : BTTState) : BTTState :=
  let outs := st.buckets.map (stepBucket par)
  { buckets := outs.flatMap Prod.fst
    assigned := st.assigned ++ outs.flatMap Prod.snd }

@[local simp]
private theorem mem_diagStep_buckets {par : BTTParam} {st : BTTState} {B' : List BTTEntry} :
    B' ∈ (diagStep par st).buckets ↔ ∃ B ∈ st.buckets, B' ∈ (stepBucket par B).1 := by
  simp [diagStep]

@[local simp]
private theorem mem_diagStep_assigned {par : BTTParam} {st : BTTState} {p : ℕ × Bool} :
    p ∈ (diagStep par st).assigned ↔
      p ∈ st.assigned ∨ ∃ B ∈ st.buckets, p ∈ (stepBucket par B).2 := by
  simp [diagStep]

/-- `diagStep` is computable in polynomial time. -/
theorem computableInPolyTime_diagStep :
    ComputableInPolyTime (fun p : BTTParam × BTTState => diagStep p.1 p.2)
      (encProd encBTTParam encBTTState) encBTTState := by
  have hsb : ComputableInPolyTime (fun p : BTTParam × List BTTEntry => stepBucket p.1 p.2)
      (encProd encBTTParam (encList encBTTEntry))
      (encProd (encList (encList encBTTEntry)) (encList (encProd encUnary encBool))) := by
    polytime [stepBucket, stepBucketSplit]
  have _ : ComputableInPolyTime
      (fun p : BTTParam × BTTState => p.2.buckets.map (stepBucket p.1))
      (encProd encBTTParam encBTTState)
      (encList (encProd (encList (encList encBTTEntry)) (encList (encProd encUnary encBool)))) :=
    ComputableInPolyTime.mapWith hsb (by fun_prop) (by fun_prop)
  polytime [diagStep]

/-! ### Greedy-disjoint properties and size bounds -/

private theorem greedyDisjoint_props (s : ℕ) (B : List BTTEntry) :
    List.Sublist (greedyDisjoint s B) B ∧
    (greedyDisjoint s B).Pairwise (fun e₁ e₂ => ∀ z ∈ freeQueries e₁, z ∉ freeQueries e₂) ∧
    (greedyDisjoint s B).length ≤ s + 1 ∧
    ((greedyDisjoint s B).length < s + 1 →
      ∀ e ∈ B, freeQueries e ≠ [] →
        ∃ z ∈ (greedyDisjoint s B).flatMap freeQueries, z ∈ freeQueries e) := by
  have hinv : ∀ (L acc : List BTTEntry),
      acc.Pairwise (fun e₁ e₂ => ∀ z ∈ freeQueries e₁, z ∉ freeQueries e₂) →
      acc.length ≤ s + 1 →
      List.Sublist (L.foldl (greedyDisjointStep s) acc) (acc ++ L) ∧
      (L.foldl (greedyDisjointStep s) acc).Pairwise
        (fun e₁ e₂ => ∀ z ∈ freeQueries e₁, z ∉ freeQueries e₂) ∧
      (L.foldl (greedyDisjointStep s) acc).length ≤ s + 1 ∧
      List.Sublist acc (L.foldl (greedyDisjointStep s) acc) ∧
      ((L.foldl (greedyDisjointStep s) acc).length < s + 1 →
        ∀ e ∈ L, freeQueries e ≠ [] →
          ∃ z ∈ (L.foldl (greedyDisjointStep s) acc).flatMap freeQueries, z ∈ freeQueries e) := by
    intro L
    induction L with
    | nil => exact fun _ hpw hlen => ⟨by simp, hpw, hlen, .refl _, fun _ _ he => by simp at he⟩
    | cons e L ih =>
      intro acc hpw hlen
      have h1 : List.Sublist (greedyDisjointStep s acc e) (acc ++ [e]) ∧
          List.Sublist acc (greedyDisjointStep s acc e) ∧
          (greedyDisjointStep s acc e).Pairwise
            (fun e₁ e₂ => ∀ z ∈ freeQueries e₁, z ∉ freeQueries e₂) ∧
          (greedyDisjointStep s acc e).length ≤ s + 1 := by
        dsimp only [greedyDisjointStep]
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
          refine ⟨.refl _, List.sublist_append_left _ _, List.pairwise_append.mpr ⟨hpw,
            List.pairwise_singleton _ _, fun e₁ he₁ e₂ he₂ z hz₁ hz₂ =>
              hc.2 e₁ he₁ z (List.mem_singleton.mp he₂ ▸ hz₂) hz₁⟩, by
            simp only [List.length_append, List.length_singleton]
            omega⟩
        · exact ⟨List.sublist_append_left _ _, .refl _, hpw, hlen⟩
      obtain ⟨hsub_up, hsub_dn, hpw1, hlen1⟩ := h1
      obtain ⟨hup', hpw', hlen', hdn', hmax'⟩ := ih (greedyDisjointStep s acc e) hpw1 hlen1
      refine ⟨hup'.trans (by
          simpa only [List.append_assoc, List.singleton_append] using hsub_up.append (.refl L)),
        hpw', hlen', hsub_dn.trans hdn', fun hlt e' he' hne => ?_⟩
      rcases List.mem_cons.mp he' with rfl | heL
      · have hacc_lt : acc.length < s + 1 := Nat.lt_of_le_of_lt (hsub_dn.trans hdn').length_le hlt
        by_cases hall : acc.all (fun a => (freeQueries e').all fun z => decide (z ∉ freeQueries a))
        · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (freeQueries e') hne
          exact ⟨z, List.mem_flatMap.mpr ⟨e', hdn'.subset (by
            simp only [greedyDisjointStep, decide_eq_true hacc_lt, hall, Bool.and_self, ↓reduceIte,
              List.mem_append, List.mem_singleton, or_true]), hz⟩, hz⟩
        · simp only [List.all_eq_true, decide_eq_true_eq, not_forall, not_not] at hall
          obtain ⟨a, ha, z, hze, hza⟩ := hall
          exact ⟨z, List.mem_flatMap.mpr ⟨a, (hsub_dn.trans hdn').subset ha, hza⟩, hze⟩
      · exact hmax' hlt e' heL hne
  obtain ⟨hsub, hpw, hlen, _, hmax⟩ := hinv B [] List.Pairwise.nil (Nat.zero_le _)
  exact ⟨by simpa [greedyDisjoint] using hsub, hpw, hlen, hmax⟩

/-- Size bound predicate for a single `BTTEntry`. -/
structure EntryBounded (k N : ℕ) (e : BTTEntry) : Prop where
  /-- Entry index is at most `N`. -/
  id_le : e.id ≤ N
  /-- Number of query pairs is at most `k`. -/
  pairs_length_le : e.pairs.length ≤ k
  /-- Every query string has length at most `N`. -/
  query_length_le : ∀ p ∈ e.pairs, p.1.length ≤ N

/-- Size bound predicate preserved across every round of `diagStep`. -/
structure StateBounded (k N : ℕ) (st : BTTState) : Prop where
  /-- Total entries across active buckets plus committed assignments is at most `N`. -/
  total_le : (st.buckets.map List.length).sum + st.assigned.length ≤ N
  /-- Every active bucket is non-empty. -/
  buckets_ne_nil : ∀ B ∈ st.buckets, B ≠ []
  /-- Every entry in every active bucket satisfies `EntryBounded k N`. -/
  entry_bounded : ∀ B ∈ st.buckets, ∀ e ∈ B, EntryBounded k N e
  /-- Every committed assignment index is at most `N`. -/
  assigned_id_le : ∀ p ∈ st.assigned, p.1 ≤ N

private theorem length_encBTTEntry_le {k N : ℕ} {e : BTTEntry} (h : EntryBounded k N e) :
    (encBTTEntry e).length ≤ 2 * N + 1 + k * (4 * N + 16) := by
  have hsum : (encList (encProd encBits (encOption encBool)) e.pairs).length ≤ k * (4 * N + 16) :=
    (length_encList_le _ _ (b := 2 * N + 7) fun x hx => by
      have hxN := h.query_length_le x hx
      have hopt : (encOption encBool x.2).length ≤ 3 := by
        rcases x.2 with _ | (_ | _) <;> simp [encOption]
      simp only [length_encProd, encBits_apply]
      omega).trans
      ((Nat.mul_le_mul_left _ (by omega)).trans (Nat.mul_le_mul_right _ h.pairs_length_le))
  have hid := h.id_le
  enc_len [encBTTEntry_apply, encBTTEntryFields]

/-- Polynomial upper bound on the encoded length of any `StateBounded k N` state. -/
theorem length_encBTTState_le {k N : ℕ} {st : BTTState} (h : StateBounded k N st) :
    (encBTTState st).length ≤
      2 * (N * (2 * (N * (2 * (2 * N + 1 + k * (4 * N + 16)) + 1)) + 1)) + 1 +
      N * (2 * (2 * N + 3) + 1) := by
  have hblen : st.buckets.length ≤ N := by
    have h1 : st.buckets.length ≤ (st.buckets.map List.length).sum := by
      rw [show st.buckets.length = (st.buckets.map fun _ => 1).sum by simp]
      exact List.sum_le_sum fun B hB =>
        Nat.pos_of_ne_zero (List.length_pos_of_ne_nil (h.buckets_ne_nil B hB)).ne'
    exact h1.trans (Nat.le_trans (Nat.le_add_right _ _) h.total_le)
  have hbuckets : (encList (encList encBTTEntry) st.buckets).length ≤
      N * (2 * (N * (2 * (2 * N + 1 + k * (4 * N + 16)) + 1)) + 1) :=
    (length_encList_le _ _ (b := N * (2 * (2 * N + 1 + k * (4 * N + 16)) + 1)) fun B hB =>
      (length_encList_le _ _ fun e he => length_encBTTEntry_le (h.entry_bounded B hB e he)).trans
        (Nat.mul_le_mul_right _ ((List.le_sum_of_mem (List.mem_map.mpr ⟨B, hB, rfl⟩)).trans
          (Nat.le_trans (Nat.le_add_right _ _) h.total_le)))).trans
      (Nat.mul_le_mul_right _ hblen)
  have hassigned : (encList (encProd encUnary encBool) st.assigned).length ≤
      N * (2 * (2 * N + 3) + 1) :=
    (length_encList_le _ _ (b := 2 * N + 3) fun p hp => by
      have hpN := h.assigned_id_le p hp
      enc_len).trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_left _ _) h.total_le))
  enc_len [encBTTState_apply, encBTTStateFields]

private structure BucketStepBounded (k N : ℕ) (B : List BTTEntry)
    (out : List (List BTTEntry) × List (ℕ × Bool)) : Prop where
  total_le : (out.1.map List.length).sum + out.2.length ≤ B.length
  buckets_ne_nil : ∀ B' ∈ out.1, B' ≠ []
  entry_bounded : ∀ B' ∈ out.1, ∀ e ∈ B', EntryBounded k N e
  assigned_id_le : ∀ p ∈ out.2, p.1 ≤ N

private theorem stepBucket_size_props {k N : ℕ} (par : BTTParam) (B : List BTTEntry)
    (hB : ∀ e ∈ B, EntryBounded k N e) : BucketStepBounded k N B (stepBucket par B) := by
  have hrestrict {z : List Bool} {b : Bool} {e : BTTEntry} (h : EntryBounded k N e) :
      EntryBounded k N (restrictEntry z b e) :=
    ⟨h.id_le, by simp [restrictEntry, h.pairs_length_le], fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      split_ifs <;> exact h.query_length_le q hq⟩
  unfold stepBucket
  split_ifs with hEmpty
  · exact ⟨by simp, by simp, by simp, by simp⟩
  · cases hfind : B.find? fun e => (freeQueries e).isEmpty with
    | some e =>
      have heB := List.mem_of_find?_eq_some hfind
      exact ⟨by simpa using Nat.succ_le_of_lt (List.length_pos_of_mem heB), by simp, by simp,
        fun p hp => by
          obtain rfl : p = (e.id, !evalZero par e) := by simpa using hp
          exact (hB e heB).id_le⟩
    | none =>
      dsimp only [Option.elim_none]
      split_ifs with hMlen
      · have hsub := (greedyDisjoint_props par.sparseBound B).1
        refine ⟨by simpa using hsub.length_le, by simp, by simp, fun p hp => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        exact (hB e (hsub.subset he)).id_le
      · dsimp only [stepBucketSplit]
        set z := pickBestQuery B ((greedyDisjoint par.sparseBound B).flatMap freeQueries)
        set Bstar := B.filter fun e => decide (z ∈ freeQueries e)
        have hlen : (([splitHalf false false z Bstar, splitHalf true true z Bstar].filter
            fun b => !b.isEmpty).map List.length).sum ≤ B.length := by
          have h1 : (([splitHalf false false z Bstar, splitHalf true true z Bstar].filter
              fun b => !b.isEmpty).map List.length).sum ≤
              ([splitHalf false false z Bstar, splitHalf true true z Bstar].map List.length).sum :=
            (List.filter_sublist.map List.length).sum_le_sum (fun _ _ => Nat.zero_le _)
          have h2 : ([splitHalf false false z Bstar, splitHalf true true z Bstar].map
              List.length).sum = Bstar.length := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              splitHalf, Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_take,
              List.length_drop]
            omega
          exact h1.trans (h2.le.trans (List.length_filter_le _ _))
        refine ⟨by simpa using hlen,
          fun B' hB' => by simpa using (List.mem_filter.mp hB').2,
          fun B' hB' e he => ?_, by simp⟩
        rcases (by simpa using (List.mem_filter.mp hB').1 :
            B' = splitHalf false false z Bstar ∨ B' = splitHalf true true z Bstar) with
            rfl | rfl <;>
        · obtain ⟨e₀, he₀, rfl⟩ := mem_splitHalf he
          exact hrestrict (hB e₀ (List.mem_of_mem_filter he₀))

/-- `diagStep` preserves `StateBounded k N`. -/
theorem diagStep_preserves_stateBounded {k N : ℕ} (par : BTTParam) {st : BTTState}
    (h : StateBounded k N st) : StateBounded k N (diagStep par st) := by
  have hsum : ∀ (bs : List (List BTTEntry)), (∀ B ∈ bs, ∀ e ∈ B, EntryBounded k N e) →
      (((bs.map (stepBucket par)).flatMap Prod.fst).map List.length).sum +
        ((bs.map (stepBucket par)).flatMap Prod.snd).length ≤ (bs.map List.length).sum := by
    intro bs hbs
    induction bs with
    | nil => simp
    | cons B bs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append,
        List.length_append, List.sum_cons]
      have h1 := (stepBucket_size_props par B fun e he => hbs B (by simp) e he).total_le
      have h2 := ih fun B' hB' => hbs B' (by simp [hB'])
      omega
  refine ⟨by
      simp only [diagStep, List.length_append]
      have h1 := hsum st.buckets h.entry_bounded
      have h2 := h.total_le
      omega,
    fun B' hB' => by
      obtain ⟨B, hB, hB''⟩ := mem_diagStep_buckets.mp hB'
      exact (stepBucket_size_props par B (h.entry_bounded B hB)).buckets_ne_nil B' hB'',
    fun B' hB' e he => by
      obtain ⟨B, hB, hB''⟩ := mem_diagStep_buckets.mp hB'
      exact (stepBucket_size_props par B (h.entry_bounded B hB)).entry_bounded B' hB'' e he,
    fun p hp => (mem_diagStep_assigned.mp hp).elim (h.assigned_id_le p) fun ⟨B, hB, hp⟩ =>
      (stepBucket_size_props par B (h.entry_bounded B hB)).assigned_id_le p hp⟩

/-! ### Greedy-sunflower threshold and witness preservation -/

/-- Threshold bucket size guaranteeing a diagonalizing witness against an `s`-sparse oracle. -/
def bttThresh : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, s => 2 * (r + 1) * s * bttThresh r s

@[local simp, local grind =]
private theorem bttThresh_zero (s : ℕ) : bttThresh 0 s = 1 := rfl

private theorem bttThresh_pos {r s : ℕ} (hs : 1 ≤ s) : 1 ≤ bttThresh r s := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact Nat.mul_pos (by nlinarith) ih

local grind_pattern bttThresh_pos => bttThresh r s

/-- For sufficiently large block length `L`, `bttThresh k (2 ^ (L / (2 * (k + 1)))) ≤ 2 ^ L`. -/
theorem bttThresh_le_two_pow_of_le {k L : ℕ} (hL : 2 * ((2 * (k + 1)) ^ k + 1) ≤ L) :
    bttThresh k (2 ^ (L / (2 * (k + 1)))) ≤ 2 ^ L := by
  have hpow : ∀ r s, bttThresh r s ≤ (2 * (r + 1) * s) ^ r := fun r s => by
    induction r with
    | zero => simp
    | succ r ih =>
      refine (Nat.mul_le_mul_left _ ih).trans ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_left (by nlinarith) _
  have h1 := hpow k (2 ^ (L / (2 * (k + 1))))
  rw [mul_pow, ← pow_mul] at h1
  have hexp1 : (2 * (k + 1)) ^ k < 2 ^ ((2 * (k + 1)) ^ k) := Nat.lt_two_pow_self
  have hexp2 : (L / (2 * (k + 1))) * k ≤ L / 2 := by
    have := Nat.mul_div_le L (2 * (k + 1))
    have : 2 * ((L / (2 * (k + 1))) * k) ≤ L := by nlinarith
    omega
  exact h1.trans (by nat_log)

private theorem length_le_mul_best_hits (B : List BTTEntry) (H : List (List Bool))
    (hcover : ∀ e ∈ B, ∃ z ∈ H, z ∈ freeQueries e) :
    B.length ≤ H.length * hitCount B (pickBestQuery B H) := by
  have hsum : B.length ≤ (H.map (hitCount B)).sum := by
    induction B with
    | nil => simp
    | cons e B ih =>
      obtain ⟨z₀, hz₀H, hz₀e⟩ := hcover e (by simp)
      have hih := ih fun e' he' => hcover e' (by simp [he'])
      have hstep : (H.map (hitCount (e :: B))).sum =
          (H.map (hitCount B)).sum + (H.map fun z => if z ∈ freeQueries e then 1 else 0).sum := by
        clear hcover hih ih hz₀H hz₀e
        induction H with
        | nil => simp
        | cons z H' ihH =>
          simp only [List.map_cons, List.sum_cons, hitCount_cons, ihH]
          omega
      have hpos : 1 ≤ (H.map fun z => if z ∈ freeQueries e then 1 else 0).sum :=
        List.le_sum_of_mem (xs := H.map fun z => if z ∈ freeQueries e then 1 else 0)
          (List.mem_map.mpr ⟨z₀, hz₀H, by simp [hz₀e]⟩)
      simp only [List.length_cons, hstep]
      omega
  let step : List Bool → List Bool → List Bool := fun b z =>
    if hitCount B b < hitCount B z then z else b
  have hmax (L : List (List Bool)) : ∀ init : List Bool,
      hitCount B init ≤ hitCount B (L.foldl step init) ∧
      ∀ z ∈ L, hitCount B z ≤ hitCount B (L.foldl step init) := by
    induction L with
    | nil => exact fun _ => ⟨le_rfl, fun _ h => by simp at h⟩
    | cons h t ih =>
      intro init
      obtain ⟨hge1, hge2⟩ := ih (step init h)
      have h1 : hitCount B init ≤ hitCount B (step init h) ∧
          hitCount B h ≤ hitCount B (step init h) := by
        dsimp only [step]
        split_ifs <;> omega
      exact ⟨h1.1.trans hge1, fun z hz =>
        (List.mem_cons.mp hz).elim (fun hzh => hzh ▸ h1.2.trans hge1) (hge2 z)⟩
  exact hsum.trans
    ((List.sum_le_sum fun z hz => (hmax H (H.headD [])).2 z hz).trans
      (by simp [pickBestQuery, step]))

/-- Agreement of an entry's already-fixed queries with oracle `S`, plus query length bound `≤ N`. -/
structure AgreesWith (S : Set (List Bool)) (N : ℕ) (e : BTTEntry) : Prop where
  /-- Every fixed query pair agrees with membership in `S`. -/
  fixed_iff : ∀ p ∈ e.pairs, ∀ c, p.2 = some c → (c = true ↔ p.1 ∈ S)
  /-- Every query string has length at most `N`. -/
  query_length_le : ∀ p ∈ e.pairs, p.1.length ≤ N

private theorem freeQueries_restrictEntry (z : List Bool) (b : Bool) (e : BTTEntry) :
    freeQueries (restrictEntry z b e) = (freeQueries e).filter (· != z) := by
  have h (pairs : List (List Bool × Option Bool)) :
      (((pairs.map fun p => if p.1 == z && !p.2.isSome then (p.1, some b) else p).filter
        fun p => !p.2.isSome).map Prod.fst) =
        ((pairs.filter fun p => !p.2.isSome).map Prod.fst).filter (· != z) := by
    induction pairs with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨q, _ | _⟩
      · by_cases hq : q = z <;> simp_all
      · simp_all
  exact h e.pairs

/-- If `e` agrees with `S` on fixed entries and none of `freeQueries e` lies in `S`, then
filling every `none` with `false` yields exact semantic membership in `S`. -/
theorem map_getD_eq_decide_mem {S : Set (List Bool)} [DecidablePred (· ∈ S)] {N : ℕ}
    {e : BTTEntry} (he : AgreesWith S N e) (hfree : ∀ z ∈ freeQueries e, z ∉ S) :
    (e.pairs.map fun p => p.2.getD false) = e.pairs.map fun p => decide (p.1 ∈ S) := by
  refine List.map_congr_left fun p hp => ?_
  cases h2 : p.2 with
  | none =>
    have hnot : p.1 ∉ S :=
      hfree p.1 (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [h2]⟩, rfl⟩)
    simp [hnot]
  | some c =>
    exact Bool.eq_iff_iff.mpr ((he.fixed_iff p hp c h2).trans decide_eq_true_iff.symm)

/-- A pair `(id, val)` kills oracle `S` when `id` corresponds to a valid entry agreeing with `S`
whose unfixed queries avoid `S` and `val = !evalZero par e`. -/
@[expose] def KillsOracle (S : Set (List Bool)) (par : BTTParam)
    (Qmax : ℕ) (initQueries : ℕ → List (List Bool)) (p : ℕ × Bool) : Prop :=
  ∃ e : BTTEntry, e.id = p.1 ∧ e.pairs.map Prod.fst = initQueries p.1 ∧
    AgreesWith S Qmax e ∧ (∀ z ∈ freeQueries e, z ∉ S) ∧ p.2 = !evalZero par e

/-- Bucket invariant for the inductive correctness proof of `diagStep`. -/
structure GoodBucket (S : Set (List Bool)) (par : BTTParam) (Qmax : ℕ)
    (initQueries : ℕ → List (List Bool)) (fuel : ℕ) (B : List BTTEntry) : Prop where
  /-- Bucket size meets the sunflower threshold. -/
  length_ge : bttThresh fuel par.sparseBound ≤ B.length
  /-- Every entry preserves initial queries, agrees with `S`, and has at most `fuel` free
  queries. -/
  entry_spec : ∀ e ∈ B, e.pairs.map Prod.fst = initQueries e.id ∧ AgreesWith S Qmax e ∧
    (freeQueries e).length ≤ fuel

/-- State invariant: either an entry killing `S` is committed, or an active bucket is good. -/
@[expose] def HasWitness (S : Set (List Bool)) (par : BTTParam) (Qmax : ℕ)
    (initQueries : ℕ → List (List Bool)) (fuel : ℕ) (st : BTTState) : Prop :=
  (∃ p ∈ st.assigned, KillsOracle S par Qmax initQueries p) ∨
  (∃ B ∈ st.buckets, GoodBucket S par Qmax initQueries fuel B)

private theorem exists_disjoint_from_sparse {S : Set (List Bool)} {N s : ℕ}
    (hS : ∀ (T : Finset (List Bool)), (∀ z ∈ T, z ∈ S ∧ z.length ≤ N) → T.card ≤ s)
    {M : List BTTEntry}
    (hpw : M.Pairwise fun e₁ e₂ => ∀ z ∈ freeQueries e₁, z ∉ freeQueries e₂)
    (hlen : s + 1 ≤ M.length) (hbd : ∀ e ∈ M, ∀ z ∈ freeQueries e, z.length ≤ N) :
    ∃ e ∈ M, ∀ z ∈ freeQueries e, z ∉ S := by
  by_contra h
  push Not at h
  choose f hf_mem hfS using fun i : Fin M.length => h M[i.val] (List.getElem_mem i.isLt)
  have hinj : Function.Injective f := fun i j hij => by_contra fun hne =>
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
      (fun hlt => List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hlt (f i)
        (hf_mem i) (hij ▸ hf_mem j))
      (fun hgt => List.pairwise_iff_getElem.mp hpw j.val i.val j.isLt i.isLt hgt (f j)
        (hf_mem j) (hij.symm ▸ hf_mem i))
  have hTle := hS (Finset.univ.image f) fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hfS i, hbd M[i.val] (List.getElem_mem i.isLt) (f i) (hf_mem i)⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hTle
  omega

private theorem goodBucket_map_restrictEntry {S : Set (List Bool)}
    {par : BTTParam} {Qmax : ℕ} {initQueries : ℕ → List (List Bool)} {fuel : ℕ}
    {B L : List BTTEntry} {z : List Bool} {b : Bool}
    (hBgood : ∀ e ∈ B, e.pairs.map Prod.fst = initQueries e.id ∧ AgreesWith S Qmax e ∧
      (freeQueries e).length ≤ fuel + 1)
    (hb : b = true ↔ z ∈ S) (hL : ∀ e ∈ L, e ∈ B.filter fun e => decide (z ∈ freeQueries e))
    (hLlen : bttThresh fuel par.sparseBound ≤ L.length) :
    GoodBucket S par Qmax initQueries fuel (L.map (restrictEntry z b)) := by
  refine ⟨by simpa using hLlen, fun e he => ?_⟩
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  have he₀star := hL e₀ he₀
  obtain ⟨hfst0, hagree0, hle0⟩ := hBgood e₀ (List.mem_filter.mp he₀star).1
  have hlt : (freeQueries (restrictEntry z b e₀)).length < (freeQueries e₀).length :=
    (freeQueries_restrictEntry z b e₀).symm ▸
      List.length_filter_lt_length_iff_exists.mpr
        ⟨z, of_decide_eq_true (List.mem_filter.mp he₀star).2, by simp⟩
  refine ⟨(show (restrictEntry z b e₀).pairs.map Prod.fst = e₀.pairs.map Prod.fst by
      simp only [restrictEntry, List.map_map]
      exact List.map_congr_left fun p _ => by
        dsimp only [Function.comp_apply]
        split_ifs <;> rfl).trans hfst0,
    ⟨fun p hp c hc => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        by_cases hcond : (q.1 == z && !q.2.isSome) = true
        · simp only [hcond, ↓reduceIte] at hc ⊢
          simpa only [beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).1,
            ← Option.some_injective _ hc] using hb
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hc ⊢
          exact hagree0.fixed_iff q hq c hc,
      fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        split_ifs <;> exact hagree0.query_length_le q hq⟩,
    by omega⟩

private theorem stepBucketSplit_preserves_good {S : Set (List Bool)}
    {par : BTTParam} {Qmax : ℕ} {initQueries : ℕ → List (List Bool)} {fuel : ℕ}
    {B : List BTTEntry} (hs : 1 ≤ par.sparseBound)
    (hB : GoodBucket S par Qmax initQueries (fuel + 1) B)
    (hne_free : ∀ e ∈ B, freeQueries e ≠ [])
    (hMlt : (greedyDisjoint par.sparseBound B).length < par.sparseBound + 1) :
    ∃ B' ∈ stepBucketSplit par.sparseBound B, GoodBucket S par Qmax initQueries fuel B' := by
  classical
  set M := greedyDisjoint par.sparseBound B
  obtain ⟨hMsub, -, -, hMmax⟩ := greedyDisjoint_props par.sparseBound B
  set H := M.flatMap freeQueries
  have hHlen : H.length ≤ (fuel + 1) * par.sparseBound := by
    have hMle : M.length ≤ par.sparseBound := Nat.lt_succ_iff.mp hMlt
    have h1 : H.length ≤ M.length * (fuel + 1) := by
      rw [List.length_flatMap]
      exact (List.sum_le_sum fun e heM => (hB.entry_spec e (hMsub.subset heM)).2.2).trans (by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul]
        exact le_rfl)
    nlinarith
  set z := pickBestQuery B H
  set Bstar := B.filter fun e => decide (z ∈ freeQueries e)
  have hBstar_len : 2 * bttThresh fuel par.sparseBound ≤ Bstar.length := by
    have h1 : 2 * (fuel + 1) * par.sparseBound * bttThresh fuel par.sparseBound ≤
        ((fuel + 1) * par.sparseBound) * Bstar.length :=
      hB.length_ge.trans
        ((length_le_mul_best_hits B H fun e heB => hMmax hMlt e heB (hne_free e heB)).trans
          (Nat.mul_le_mul_right _ hHlen))
    have hpos : 0 < (fuel + 1) * par.sparseBound := Nat.mul_pos (Nat.succ_pos _) hs
    nlinarith
  have hslice_len (b : Bool) : bttThresh fuel par.sparseBound ≤
      (if b then Bstar.drop (Bstar.length / 2) else Bstar.take (Bstar.length / 2)).length := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_take]
      omega
    · simp only [↓reduceIte, List.length_drop]
      omega
  have hslice_mem (b : Bool) : ∀ e ∈ (if b then Bstar.drop (Bstar.length / 2)
      else Bstar.take (Bstar.length / 2)), e ∈ Bstar := by
    cases b
    · exact fun _ h => List.mem_of_mem_take h
    · exact fun _ h => List.mem_of_mem_drop h
  have hne (b : Bool) : (splitHalf b b z Bstar).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos (by
      have := hslice_len b
      simp only [splitHalf, List.length_map]
      grind))
  exact ⟨splitHalf (decide (z ∈ S)) (decide (z ∈ S)) z Bstar,
    List.mem_filter.mpr ⟨by
      cases decide (z ∈ S)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self, by simp [hne]⟩,
    goodBucket_map_restrictEntry hB.entry_spec decide_eq_true_iff (hslice_mem _) (hslice_len _)⟩

private theorem kills_of_find_empty {S : Set (List Bool)} {par : BTTParam} {Qmax fuel : ℕ}
    {initQueries : ℕ → List (List Bool)} {st : BTTState} {B : List BTTEntry} {e : BTTEntry}
    (hB : B ∈ st.buckets) (hBempty : B.isEmpty = false)
    (hBgood : GoodBucket S par Qmax initQueries fuel B)
    (hfind : (B.find? fun e => (freeQueries e).isEmpty) = some e) :
    ∃ p ∈ (diagStep par st).assigned, KillsOracle S par Qmax initQueries p := by
  have hfe : freeQueries e = [] := by simpa using List.find?_some hfind
  obtain ⟨hfst, hagree, _⟩ := hBgood.entry_spec e (List.mem_of_find?_eq_some hfind)
  exact ⟨(e.id, !evalZero par e),
    mem_diagStep_assigned.mpr (.inr ⟨B, hB, by simp [stepBucket, hBempty, hfind]⟩),
    e, rfl, hfst, hagree, by simp [hfe], rfl⟩

private theorem diagStep_preserves_witness {S : Set (List Bool)}
    {par : BTTParam} {Qmax : ℕ} {initQueries : ℕ → List (List Bool)} {fuel : ℕ} {st : BTTState}
    (hs : 1 ≤ par.sparseBound)
    (hS : ∀ (T : Finset (List Bool)), (∀ z ∈ T, z ∈ S ∧ z.length ≤ Qmax) →
      T.card ≤ par.sparseBound)
    (hw : HasWitness S par Qmax initQueries (fuel + 1) st) :
    HasWitness S par Qmax initQueries fuel (diagStep par st) := by
  rcases hw with ⟨p, hp, hkill⟩ | ⟨B, hB, hBgood⟩
  · exact .inl ⟨p, mem_diagStep_assigned.mpr (.inl hp), hkill⟩
  · have hBempty : B.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos (by
        have := hBgood.length_ge
        grind))
    cases hfind : B.find? fun e => (freeQueries e).isEmpty with
    | some e => exact .inl (kills_of_find_empty hB hBempty hBgood hfind)
    | none =>
      have hne_free : ∀ e ∈ B, freeQueries e ≠ [] := fun e heB hnil => by
        have := List.find?_eq_none.mp hfind e heB
        simp [hnil] at this
      obtain ⟨hMsub, hMpw, -, -⟩ := greedyDisjoint_props par.sparseBound B
      by_cases hMbig : par.sparseBound + 1 ≤ (greedyDisjoint par.sparseBound B).length
      · obtain ⟨e, heM, hefree⟩ := exists_disjoint_from_sparse hS hMpw hMbig fun e heM z hz => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
          exact (hBgood.entry_spec e (hMsub.subset heM)).2.1.query_length_le p
            (List.mem_filter.mp hp).1
        obtain ⟨hfst, hagree, _⟩ := hBgood.entry_spec e (hMsub.subset heM)
        exact .inl ⟨(e.id, !evalZero par e),
          mem_diagStep_assigned.mpr (.inr ⟨B, hB, by
            simp only [stepBucket, hBempty, Bool.false_eq_true, ↓reduceIte, hfind, Option.elim_none,
              hMbig]
            exact List.mem_map.mpr ⟨e, heM, rfl⟩⟩),
          e, rfl, hfst, hagree, hefree, rfl⟩
      · obtain ⟨B', hB'mem, hB'good⟩ :=
          stepBucketSplit_preserves_good hs hBgood hne_free (Nat.lt_of_not_le hMbig)
        exact .inr ⟨B', mem_diagStep_buckets.mpr ⟨B, hB, by
          simpa [stepBucket, hBempty, hfind, hMbig] using hB'mem⟩, hB'good⟩

/-- Iterating `diagStep` `j ≤ k` times preserves `HasWitness` while decrementing `fuel` by `j`. -/
theorem diagStep_iterate_witness {S : Set (List Bool)} {par : BTTParam} {Qmax k : ℕ}
    {initQueries : ℕ → List (List Bool)} {initSt : BTTState}
    (hs : 1 ≤ par.sparseBound)
    (hS : ∀ (T : Finset (List Bool)), (∀ z ∈ T, z ∈ S ∧ z.length ≤ Qmax) →
      T.card ≤ par.sparseBound)
    (h0 : HasWitness S par Qmax initQueries k initSt) :
    ∀ j ≤ k, HasWitness S par Qmax initQueries (k - j) ((diagStep par)^[j] initSt) := fun j hj => by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hprev := ih (by omega)
    rw [show k - j = (k - (j + 1)) + 1 by omega] at hprev
    exact diagStep_preserves_witness hs hS hprev

/-- At `fuel = 0`, one final `diagStep` commits a killing assignment into `assigned`. -/
theorem diagStep_zero_kills {S : Set (List Bool)}
    {par : BTTParam} {Qmax : ℕ} {initQueries : ℕ → List (List Bool)} {st : BTTState}
    (hw : HasWitness S par Qmax initQueries 0 st) :
    ∃ p ∈ (diagStep par st).assigned, KillsOracle S par Qmax initQueries p := by
  rcases hw with ⟨p, hp, hkill⟩ | ⟨B, hB, hBgood⟩
  · exact ⟨p, mem_diagStep_assigned.mpr (.inl hp), hkill⟩
  · have hBne : B ≠ [] := List.ne_nil_of_length_pos (by
      have := hBgood.length_ge
      grind)
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil B hBne
    obtain ⟨e, hfind⟩ := Option.isSome_iff_exists.mp
      (show (B.find? fun e => (freeQueries e).isEmpty).isSome = true from
        List.find?_isSome.mpr ⟨e₀, he₀, List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero
          (Nat.eq_zero_of_le_zero (hBgood.entry_spec e₀ he₀).2.2))⟩)
    exact kills_of_find_empty hB (by simp [hBne]) hBgood hfind

/-! ### ID uniqueness and range invariance -/

/-- All `id`s appearing in active buckets and committed assignments of `st`. -/
@[expose] def allIds (st : BTTState) : List ℕ :=
  st.buckets.flatMap (List.map BTTEntry.id) ++ st.assigned.map Prod.fst

private theorem exists_sublist_perm_allIds_diagStep (par : BTTParam) (st : BTTState) :
    ∃ L : List ℕ, L.Perm (allIds (diagStep par st)) ∧ List.Sublist L (allIds st) := by
  have hbucket (B : List BTTEntry) :
      List.Sublist
        ((stepBucket par B).1.flatMap (List.map BTTEntry.id) ++ (stepBucket par B).2.map Prod.fst)
        (B.map BTTEntry.id) := by
    unfold stepBucket
    split_ifs
    · simp
    · cases hfind : B.find? fun e => (freeQueries e).isEmpty with
      | some e =>
        simpa using List.singleton_sublist.mpr
          (List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some hfind, rfl⟩)
      | none =>
        dsimp only [Option.elim_none]
        split_ifs
        · simp only [List.flatMap_nil, List.nil_append, List.map_map]
          exact (greedyDisjoint_props par.sparseBound B).1.map BTTEntry.id
        · simp only [List.map_nil, List.append_nil, stepBucketSplit]
          refine (List.filter_sublist.map (List.map BTTEntry.id)).flatten.trans ?_
          have heq (z : List Bool) (L : List BTTEntry) :
              (List.map (List.map BTTEntry.id)
                [splitHalf false false z L, splitHalf true true z L]).flatten =
                L.map BTTEntry.id := by
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil, splitHalf, Bool.false_eq_true, ↓reduceIte, List.map_map,
              Function.comp_def, restrictEntry, ← List.map_append, List.take_append_drop]
          rw [heq]
          exact List.filter_sublist.map BTTEntry.id
  have hperm : ∀ (bs : List (List BTTEntry)),
      ∃ L : List ℕ, L.Perm
        (((bs.map (stepBucket par)).flatMap Prod.fst).flatMap (List.map BTTEntry.id) ++
          ((bs.map (stepBucket par)).flatMap Prod.snd).map Prod.fst) ∧
        List.Sublist L (bs.flatMap (List.map BTTEntry.id)) := fun bs => by
    induction bs with
    | nil => exact ⟨[], by simp, .refl _⟩
    | cons B bs ih =>
      obtain ⟨L, hLP, hLS⟩ := ih
      refine ⟨((stepBucket par B).1.flatMap (List.map BTTEntry.id) ++
        (stepBucket par B).2.map Prod.fst) ++ L, ?_, (hbucket B).append hLS⟩
      simp only [List.map_cons, List.flatMap_cons, List.flatMap_append, List.map_append]
      refine (List.Perm.append_left _ hLP).trans ?_
      simp only [List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
  obtain ⟨L, hLP, hLS⟩ := hperm st.buckets
  refine ⟨L ++ st.assigned.map Prod.fst, ?_, hLS.append (.refl _)⟩
  simp only [allIds, diagStep, List.map_append]
  refine (List.Perm.append_right _ hLP).trans ?_
  simp only [List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

/-- Iterating `diagStep` preserves ID uniqueness and range membership. -/
theorem diagStep_iterate_allIds_props (par : BTTParam) {initSt : BTTState} {m : ℕ}
    (hnodup : (allIds initSt).Nodup) (hsub : allIds initSt ⊆ List.range m) (j : ℕ) :
    (allIds ((diagStep par)^[j] initSt)).Nodup ∧
      allIds ((diagStep par)^[j] initSt) ⊆ List.range m := by
  induction j with
  | zero => exact ⟨hnodup, hsub⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨L, hLP, hLS⟩ := exists_sublist_perm_allIds_diagStep par _
    exact ⟨hLP.nodup_iff.mp (ih.1.sublist hLS), fun a ha => ih.2 (hLS.subset (hLP.symm.subset ha))⟩

end Cslib.Complexity.TruthTableHierarchy
