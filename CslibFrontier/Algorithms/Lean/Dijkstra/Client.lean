/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Dijkstra.ListInstance
public import CslibFrontier.DataStructure.AdjacencyList.Spec
public import CslibFrontier.DataStructure.Dictionary.Spec
public import CslibFrontier.DataStructure.PriorityQueue.Spec
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Tactic.Linarith

/-!
# Dijkstra's algorithm as a client of abstract interfaces

This file writes Dijkstra's single-source shortest-path algorithm [Dijkstra][Dijkstra1959]
[CLRS2009] as an adaptive client (`Cslib.DataStructure.StateTransitionSpec.Client`, the free monad
that `OracleComp` also uses) of three interfaces, combined by `Cslib.DataStructure.product` into
`Cslib.Algorithms.Lean.Dijkstra.spec`:

* the indexed min-priority queue `Cslib.DataStructure.PriorityQueue.indexedMinPQSpec` on the
  vertices;
* a map of tentative distances, the dictionary `Cslib.DataStructure.Dictionary.spec`, in which a
  vertex is absent until it is reached;
* the adjacency lists of the graph, `Cslib.DataStructure.AdjacencyList.spec`, read one edge at a
  time.

Each answer the client sees is one vertex, distance or weight; the graph and the distances stay
behind the interfaces. The client inserts a vertex into the queue when it first reaches it and
decreases its key when its distance improves. It needs no visited set, because the distance of a
visited vertex never improves. The main loop runs at most `n` rounds, one per visited vertex.

Running the client against the transition functions of the specifications
(`Cslib.DataStructure.StateTransitionSpec.runClient`) is a pure Lean computation. Its correctness
(`Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct`) rests on the machine-free invariant
`Cslib.Algorithms.Dijkstra.Instance.Inv` and on the relaxation of parallel edges
`Cslib.Algorithms.Dijkstra.ListInstance.relaxEdges_eq_relax`, both used unchanged. The same
induction counts the operations by kind (`Cslib.Algorithms.Lean.Dijkstra.countP_kind_dijkstra_le`):
at most `min n (m + 1)` insertions, `min n (m + 2)` extractions, `m` key decreases, `2 m + 1`
distance-map queries and `min (n + m) (2 m + 1)` graph queries. Only reached vertices are
inserted, and each insertion after the source's is caused by an edge, so the counts need not grow
with `n`. `CslibFrontier.Algorithms.Lean.Dijkstra.Cost` turns the counts into costs.

No statement here concerns a machine. The client's continuations are Lean functions, and their
computation is not charged.

## Main definitions

* `Cslib.Algorithms.Lean.Dijkstra.spec`: the three interfaces of Dijkstra's algorithm.
* `Cslib.Algorithms.Lean.Dijkstra.relaxEdge`, `Cslib.Algorithms.Lean.Dijkstra.scan`,
  `Cslib.Algorithms.Lean.Dijkstra.loop`, `Cslib.Algorithms.Lean.Dijkstra.dijkstra`: the client,
  from relaxing one edge to the whole algorithm.
* `Cslib.Algorithms.Lean.Dijkstra.init`, `Cslib.Algorithms.Lean.Dijkstra.HasDistances`: the
  initial state and the final states of the interfaces.
* `Cslib.Algorithms.Lean.Dijkstra.OpKind`, `Cslib.Algorithms.Lean.Dijkstra.kind`: the kinds of
  operation, for counting.
* `Cslib.Algorithms.Lean.Dijkstra.rateBound`, `Cslib.Algorithms.Lean.Dijkstra.maxCount`: the
  bounds on the operations, weighted and by kind.

## Main results

* `Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct`: every operation of the client is admissible,
  and it ends with the distances in the distance map.
* `Cslib.Algorithms.Lean.Dijkstra.sum_rate_dijkstra_le`,
  `Cslib.Algorithms.Lean.Dijkstra.countP_kind_dijkstra_le`: the operation counts.

## References

* [E. W. Dijkstra, *A note on two problems in connexion with graphs*][Dijkstra1959]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Dijkstra

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.Algorithms.Dijkstra (ListInstance)

/-- The interfaces of Dijkstra's algorithm on `Fin n`: an indexed min-priority queue with keys
at most `K`, a map of tentative distances with values below `V`, and the adjacency lists of the
graph. -/
abbrev spec (n K V : ℕ) : StateTransitionSpec :=
  product (indexedMinPQSpec n K) (product (Dictionary.spec n V n) (AdjacencyList.spec n))

instance instHasStepFnSpec (n K V : ℕ) : (spec n K V).HasStepFn
    (productStepFn _ _ IndexedMinPQ.step
      (productStepFn (Dictionary.spec n V n) (AdjacencyList.spec n) Dictionary.step
        AdjacencyList.step)) :=
  instHasStepFnProduct _ _

variable {n K V : ℕ}

/-- One call to the priority queue. -/
abbrev queue (o : IndexedMinPQ.Op n) : (spec n K V).Client (IndexedMinPQ.Op.Result o) :=
  PFunctor.FreeM.lift (P := (spec n K V).signature) (.inl o)

/-- Look up the tentative distance of `v`: `none` while `v` is unreached. -/
abbrev getDist (v : Fin n) : (spec n K V).Client (Option ℕ) :=
  PFunctor.FreeM.lift (P := (spec n K V).signature) (.inr (.inl (.query v)))

/-- Set the tentative distance of `v` to `d`. -/
abbrev setDist (v : Fin n) (d : ℕ) : (spec n K V).Client Unit :=
  PFunctor.FreeM.lift (P := (spec n K V).signature) (.inr (.inl (.insert v d)))

/-- The number of edges out of `u`. -/
abbrev degree (u : Fin n) : (spec n K V).Client ℕ :=
  PFunctor.FreeM.lift (P := (spec n K V).signature) (.inr (.inr (.degree u)))

/-- The `i`-th edge out of `u`: its target and its weight. -/
abbrev edge (u : Fin n) (i : ℕ) : (spec n K V).Client (Fin n × ℕ) :=
  PFunctor.FreeM.lift (P := (spec n K V).signature) (.inr (.inr (.edge u i)))

/-- Relax the `i`-th edge out of `u`, a vertex at distance `du`. An unreached target is reached
and inserted into the queue; a reached target whose distance improves has its key decreased. -/
def relaxEdge (u : Fin n) (du i : ℕ) : (spec n K V).Client Unit := do
  let (v, c) ← edge u i
  match ← getDist v with
  | none =>
    setDist v (du + c)
    queue (.insert v (du + c))
  | some dv =>
    if du + c < dv then
      setDist v (du + c)
      queue (.decreaseKey v (du + c))

/-- Relax every edge out of `u`, a vertex at distance `du`. -/
def scan (u : Fin n) (du : ℕ) : (spec n K V).Client Unit := do
  let d ← degree u
  (List.range d).forM (relaxEdge u du)

/-- The main loop, for at most `k` rounds: extract a vertex of least key from the queue and
relax the edges out of it, until the queue is empty. -/
def loop : ℕ → (spec n K V).Client Unit
  | 0 => pure ()
  | k + 1 => do
    match ← queue .extractMin with
    | none => pure ()
    | some (u, du) =>
      scan u du
      loop k

/-- **Dijkstra's algorithm** from the source `src`, as a client of `spec`: reach the source at
distance `0`, then run the main loop for `n` rounds. The distances are left in the distance
map. -/
def dijkstra (src : Fin n) : (spec n K V).Client Unit := do
  setDist src 0
  queue (.insert src 0)
  loop n

/-- The initial state for a graph `G`: an empty queue, an empty distance map and the adjacency
lists of `G`. -/
def init (G : ListInstance) : (spec G.n K V).State :=
  (IndexedMinPQ.empty G.n, Dictionary.empty G.n, G.adj)

/-- The kinds of operation of `spec`, for counting them. -/
inductive OpKind where
  /-- A queue insertion. -/
  | insert
  /-- A queue extraction. -/
  | extractMin
  /-- A queue key decrease. -/
  | decreaseKey
  /-- A queue inspection, `isEmpty` or `getKey`. -/
  | inspect
  /-- A lookup or update of the distance map. -/
  | distance
  /-- A query to the adjacency lists. -/
  | graph
  deriving DecidableEq, Repr

/-- The kind of an operation of `spec`. -/
def kind : (spec n K V).Op → OpKind
  | .inl (.insert _ _) => .insert
  | .inl .extractMin => .extractMin
  | .inl (.decreaseKey _ _) => .decreaseKey
  | .inl .isEmpty | .inl (.getKey _) => .inspect
  | .inr (.inl _) => .distance
  | .inr (.inr _) => .graph

section Proof

variable (rate : OpKind → ℕ) {pU pQ : ℕ}

/-- The total rate of a history. -/
private def weight (hist : List (spec n K V).Op) : ℕ := (hist.map fun o => rate (kind o)).sum

/-- The number of unreached vertices. -/
private def unreached (dm : Dictionary.State n) : ℕ :=
  (Finset.univ.filter fun v => dm v = none).card

/-- The potential of a state: `pU` per unreached vertex and `pQ` per queued vertex. -/
private def pot (pU pQ : ℕ) (s : (spec n K V).State) : ℕ :=
  pU * unreached s.2.1 + pQ * (IndexedMinPQ.dom s.1).card

/-- A run of `p` from `s` is admissible, ends in `s'`, and has total rate at most `b`, amortized
against the potential `pot pU pQ`. -/
private def Runs (pU pQ : ℕ) (s : (spec n K V).State) (p : (spec n K V).Client Unit)
    (s' : (spec n K V).State) (b : ℕ) : Prop :=
  (spec n K V).ValidHistory s ((spec n K V).clientHistory s p) ∧
    (spec n K V).clientState s p = s' ∧
    weight rate ((spec n K V).clientHistory s p) + pot pU pQ s' ≤ b + pot pU pQ s

/-- The amortized rate of relaxing one edge. -/
private def edgeRate (pU pQ : ℕ) : ℕ :=
  rate .graph + 2 * rate .distance + rate .decreaseKey + (rate .insert + pQ - pU)

private theorem Runs.bind {s s₁ s₂ : (spec n K V).State} {p q : (spec n K V).Client Unit}
    {b₁ b₂ : ℕ} (h₁ : Runs rate pU pQ s p s₁ b₁) (h₂ : Runs rate pU pQ s₁ q s₂ b₂) :
    Runs rate pU pQ s (p >>= fun _ => q) s₂ (b₁ + b₂) := by
  obtain ⟨hv₁, rfl, hw₁⟩ := h₁
  obtain ⟨hv₂, rfl, hw₂⟩ := h₂
  simp only [Runs, client_simps, weight, List.map_append, List.sum_append] at hw₁ hw₂ ⊢
  exact ⟨⟨hv₁, hv₂⟩, trivial, by omega⟩

private theorem Runs.pure (s : (spec n K V).State) : Runs rate pU pQ s (pure ()) s 0 :=
  ⟨trivial, rfl, le_rfl⟩

private theorem Runs.mono {s s' : (spec n K V).State} {p : (spec n K V).Client Unit} {b b' : ℕ}
    (h : Runs rate pU pQ s p s' b) (hb : b ≤ b') : Runs rate pU pQ s p s' b' :=
  ⟨h.1, h.2.1, by have := h.2.2; omega⟩

private theorem Runs.of_bind_pure {s s' : (spec n K V).State} {p : (spec n K V).Client Unit}
    {b : ℕ} (h : Runs rate pU pQ s (p >>= fun _ => Pure.pure ()) s' b) :
    Runs rate pU pQ s p s' b := by
  have hrun : (spec n K V).runClient s (p >>= fun _ => Pure.pure ()) =
      ((spec n K V).clientResult s p, (spec n K V).clientState s p,
        (spec n K V).clientHistory s p) := by
    simp only [Bind.bind, StateTransitionSpec.runClient_bind, StateTransitionSpec.runClient_pure',
      List.append_nil]
    rfl
  simpa only [Runs, StateTransitionSpec.clientHistory, StateTransitionSpec.clientState,
    hrun] using h

/-- A call followed by a continuation. -/
private theorem Runs.lift_bind {s s' : (spec n K V).State} (o : (spec n K V).Op)
    {k : (spec n K V).Result o → (spec n K V).Client Unit} {b B : ℕ} (hv : (spec n K V).valid s o)
    (h : Runs rate pU pQ ((spec n K V).stepFn s o).1 (k ((spec n K V).stepFn s o).2) s' b)
    (hB : rate (kind o) + pot pU pQ ((spec n K V).stepFn s o).1 + b ≤ B + pot pU pQ s) :
    Runs rate pU pQ s (PFunctor.FreeM.lift o >>= k) s' B := by
  obtain ⟨hv', hs', hw'⟩ := h
  simp only [Runs, StateTransitionSpec.clientHistory, StateTransitionSpec.clientState,
    StateTransitionSpec.runClient_lift_bind', StateTransitionSpec.validHistory_cons,
    weight, List.map_cons, List.sum_cons] at hw' ⊢
  exact ⟨⟨hv, hv'⟩, hs', by omega⟩

/-- A call that leaves the state alone, followed by a continuation. -/
private theorem Runs.lift_bind_of_eq {s s' : (spec n K V).State} (o : (spec n K V).Op)
    {k : (spec n K V).Result o → (spec n K V).Client Unit} {b : ℕ} (hv : (spec n K V).valid s o)
    (hs : ((spec n K V).stepFn s o).1 = s)
    (h : Runs rate pU pQ ((spec n K V).stepFn s o).1 (k ((spec n K V).stepFn s o).2) s' b) :
    Runs rate pU pQ s (PFunctor.FreeM.lift o >>= k) s' (rate (kind o) + b) :=
  Runs.lift_bind rate o hv h (by rw [hs]; omega)

/-- The relaxation of a tentative distance through a path of length `x`. -/
private def relaxOpt (x : ℕ) : Option ℕ → Option ℕ
  | none => some x
  | some d => some (min x d)

/-- The queue holds the reached vertices outside the visited set `T`, keyed by their tentative
distances. -/
private def syncQ (T : Finset (Fin n)) (dm : Dictionary.State n) : IndexedMinPQ.State n :=
  fun v => if v ∈ T then none else dm v

private theorem syncQ_update {T : Finset (Fin n)} {dm : Dictionary.State n} {v : Fin n}
    (hv : v ∉ T) (x : Option ℕ) :
    Function.update (syncQ T dm) v x = syncQ T (Function.update dm v x) :=
  funext fun w => by rcases eq_or_ne w v with rfl | hw <;> simp [syncQ, *]

/-- Reaching an unreached vertex `v` at distance `d`: record its distance, insert it into the
queue, and continue with `k`. -/
private theorem Runs.setDist_insert {T : Finset (Fin n)} {dm : Dictionary.State n}
    {adj : AdjacencyList.State n} {v : Fin n} {d : ℕ} {k : (spec n K V).Client Unit}
    {s' : (spec n K V).State} {b : ℕ} (hvT : v ∉ T) (hdm : dm v = none) (hK : d ≤ K) (hV : d < V)
    (hk : Runs rate pU pQ (syncQ T (Function.update dm v (some d)),
      Function.update dm v (some d), adj) k s' b) :
    Runs rate pU pQ (syncQ T dm, dm, adj)
      (setDist v d >>= fun _ => queue (.insert v d) >>= fun _ => k) s'
      (rate .distance + (rate .insert + pQ - pU) + b) := by
  have hq : (IndexedMinPQ.dom (syncQ T (Function.update dm v (some d)))).card =
      (IndexedMinPQ.dom (syncQ T dm)).card + 1 := by
    rw [← syncQ_update hvT, IndexedMinPQ.dom_insert, Finset.card_insert_of_notMem]
    simp [syncQ, hvT, hdm]
  have hdom : (Dictionary.dom dm).card < n := by
    simpa using Finset.card_lt_univ_of_notMem (s := Dictionary.dom dm) (x := v)
      (by simp [Dictionary.dom, hdm])
  refine Runs.lift_bind rate (.inr (.inl (.insert v d))) ⟨.inl hdom, hV⟩
    (b := rate .insert + pQ + b)
    (Runs.lift_bind rate (.inl (.insert v d))
      (by simp [IndexedMinPQ.valid, syncQ, hvT, hdm, hK])
      (by simpa only [IndexedMinPQ.step, syncQ_update hvT] using hk)
      (by simp only [IndexedMinPQ.step, syncQ_update hvT, pot, hq, kind, Nat.mul_succ]; omega))
    (by
      have := Finset.card_filter_apply_update_of_neg_of_pos (Finset.mem_univ v)
        (fun _ o => o = none) dm (some d) (by simp) hdm
      simp only [pot, unreached, ← this, Nat.mul_succ, kind]; omega)

/-- **One edge.** Relaxing the edge `(v, c)` out of `u` updates the tentative distance of `v` and,
unless `v` is visited, its key. A visited target must not improve. -/
private theorem relaxEdge_runs (T : Finset (Fin n)) (dm : Dictionary.State n)
    (adj : AdjacencyList.State n) {u v : Fin n} {du c i : ℕ} (hi : i < (adj u).length)
    (hvc : (adj u)[i] = (v, c))
    (hT : v ∈ T → ∃ dv, dm v = some dv ∧ dv ≤ du + c) (hK : du + c ≤ K) (hV : du + c < V) :
    Runs rate pU pQ (syncQ T dm, dm, adj) (relaxEdge (K := K) (V := V) u du i)
      (syncQ T (Function.update dm v (relaxOpt (du + c) (dm v))),
        Function.update dm v (relaxOpt (du + c) (dm v)), adj) (edgeRate rate pU pQ) := by
  unfold relaxEdge
  refine Runs.mono rate (b := rate .graph + (rate .distance +
      (rate .distance + rate .decreaseKey + (rate .insert + pQ - pU)))) ?_
    (by simp only [edgeRate]; omega)
  refine Runs.lift_bind_of_eq rate (.inr (.inr (.edge u i))) hi rfl ?_
  dsimp only
  rw [AdjacencyList.step_edge _ _ hi, hvc]
  refine Runs.lift_bind_of_eq rate (.inr (.inl (.query v))) trivial rfl ?_
  dsimp only
  rcases hdm : dm v with _ | dv
  · have hvT : v ∉ T := fun h => by obtain ⟨_, h1, _⟩ := hT h; simp [hdm] at h1
    simpa only [Runs, client_simps, List.append_nil, relaxOpt] using
      (Runs.setDist_insert (K := K) (V := V) rate (pU := pU) (pQ := pQ) (adj := adj)
        hvT hdm hK hV (Runs.pure rate _)).mono rate (by omega)
  · by_cases hlt : du + c < dv
    · have hvT : v ∉ T := fun h => by
        obtain ⟨_, h1, h2⟩ := hT h
        simp only [hdm, Option.some.injEq] at h1
        omega
      have hq : (IndexedMinPQ.dom (syncQ T (Function.update dm v (some (du + c))))).card =
          (IndexedMinPQ.dom (syncQ T dm)).card := by
        rw [← syncQ_update hvT, IndexedMinPQ.dom_decreaseKey
          (IndexedMinPQ.mem_dom_iff.mpr ⟨dv, by simp [syncQ, hvT, hdm]⟩)]
      have hunr : unreached (Function.update dm v (some (du + c))) = unreached dm :=
        congrArg Finset.card <| Finset.filter_apply_update_of_iff Finset.univ
          (fun _ o => o = none) dm (some (du + c)) (by simp [hdm])
      simp only [relaxOpt, min_eq_left hlt.le, hlt, ↓reduceIte]
      refine Runs.mono rate (b := rate .distance + rate .decreaseKey) ?_ (by omega)
      refine Runs.lift_bind rate (.inr (.inl (.insert v (du + c)))) ⟨.inr (by simp [hdm]), hV⟩
        (b := rate .decreaseKey) ?_ (by simp only [pot, hunr, kind]; omega)
      exact Runs.of_bind_pure rate (Runs.lift_bind rate (.inl (.decreaseKey v (du + c)))
        ⟨⟨dv, by simp [syncQ, hvT, hdm], hlt.le⟩, hK⟩ (b := 0)
        (by simpa only [IndexedMinPQ.step, syncQ_update hvT] using Runs.pure rate _)
        (by simp only [IndexedMinPQ.step, syncQ_update hvT, pot, hq, kind]; omega))
    · simp only [relaxOpt, min_eq_right (Nat.le_of_not_lt hlt), hlt, ↓reduceIte]
      rw [← hdm, Function.update_eq_self]
      exact (Runs.pure rate _).mono rate (Nat.zero_le _)

/-- The effect of relaxing the edges `es` out of a vertex at distance `du` on the distance map. -/
private def scanMap (du : ℕ) (es : List (Fin n × ℕ)) (dm : Dictionary.State n) :
    Dictionary.State n :=
  es.foldl (fun dm (v, c) => Function.update dm v (relaxOpt (du + c) (dm v))) dm

/-- Relaxing edges never changes the tentative distance of a vertex that no edge improves. -/
private theorem scanMap_of_le {du : ℕ} {dm : Dictionary.State n} {v : Fin n} {dv : ℕ}
    (es : List (Fin n × ℕ)) (hv : dm v = some dv) (hle : ∀ c, (v, c) ∈ es → dv ≤ du + c) :
    scanMap du es dm v = some dv := by
  induction es generalizing dm with
  | nil => exact hv
  | cons e es ih =>
    obtain ⟨w, c⟩ := e
    refine ih ?_ fun c' hc' => hle c' (List.mem_cons_of_mem _ hc')
    rcases eq_or_ne v w with rfl | hw
    · simp [hv, relaxOpt, min_eq_right (hle c List.mem_cons_self)]
    · simp [Function.update_of_ne hw, hv]

/-- **The edge scan.** Relaxing the first `k` edges out of `u` updates the distance map and keeps
the queue synchronized with it, at rate `rate .graph + 2 * rate .distance + rate .decreaseKey`
per edge, amortized. -/
private theorem forM_relaxEdge_runs (T : Finset (Fin n)) (dm : Dictionary.State n)
    (adj : AdjacencyList.State n) (u : Fin n) (du : ℕ)
    (hset : ∀ v c, (v, c) ∈ adj u → v ∈ T → ∃ dv, dm v = some dv ∧ dv ≤ du + c)
    (hbound : ∀ v c, (v, c) ∈ adj u → du + c ≤ K ∧ du + c < V) {k : ℕ}
    (hk : k ≤ (adj u).length) :
    Runs rate pU pQ (syncQ T dm, dm, adj)
      ((List.range k).forM (relaxEdge (K := K) (V := V) u du))
      (syncQ T (scanMap du ((adj u).take k) dm), scanMap du ((adj u).take k) dm, adj)
      (k * edgeRate rate pU pQ) := by
  induction k with
  | zero => simpa [scanMap] using Runs.pure rate (syncQ T dm, dm, adj)
  | succ k ih =>
    rcases hvc : (adj u)[k] with ⟨v, c⟩
    have hmem : (v, c) ∈ adj u := hvc ▸ List.getElem_mem hk
    have hT : v ∈ T → ∃ dv, scanMap du ((adj u).take k) dm v = some dv ∧ dv ≤ du + c := fun hvT =>
      let ⟨dv, hdv, hle⟩ := hset v c hmem hvT
      ⟨dv, scanMap_of_le _ hdv fun c' hc' =>
        let ⟨_, hdv', hle'⟩ := hset v c' (List.mem_of_mem_take hc') hvT
        (Option.some.inj (hdv.symm.trans hdv')).trans_le hle', hle⟩
    rw [List.range_succ, List.take_add_one, List.getElem?_eq_getElem hk, hvc]
    change Runs rate pU pQ _ (forM (List.range k ++ [k]) (relaxEdge u du)) _ _
    simp only [List.forM_append, List.forM_cons, List.forM_nil, Option.toList_some, scanMap,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ((ih (Nat.le_of_succ_le hk)).bind rate
      ((relaxEdge_runs rate T _ adj hk hvc hT (hbound v c hmem).1 (hbound v c hmem).2).bind rate
        (Runs.pure rate _))).mono rate (by rw [Nat.add_one_mul]; omega)

/-- Scanning the edges out of `u` relaxes them all. -/
private theorem scan_runs (T : Finset (Fin n)) (dm : Dictionary.State n)
    (adj : AdjacencyList.State n) (u : Fin n) (du : ℕ)
    (hset : ∀ v c, (v, c) ∈ adj u → v ∈ T → ∃ dv, dm v = some dv ∧ dv ≤ du + c)
    (hbound : ∀ v c, (v, c) ∈ adj u → du + c ≤ K ∧ du + c < V) :
    Runs rate pU pQ (syncQ T dm, dm, adj) (scan (K := K) (V := V) u du)
      (syncQ T (scanMap du (adj u) dm), scanMap du (adj u) dm, adj)
      (rate .graph + (adj u).length * edgeRate rate pU pQ) :=
  Runs.lift_bind_of_eq rate (.inr (.inr (.degree u))) trivial rfl <| by
    simpa only [AdjacencyList.step, List.take_length] using
      forM_relaxEdge_runs rate T dm adj u du hset hbound le_rfl

/-! ### Tentative distances -/

/-- The tentative distances of a distance map: `⊤` while unreached. -/
private def tentative (dm : Dictionary.State n) (v : Fin n) : ℕ∞ :=
  (dm v).elim ⊤ (↑)

/-- The tentative distance of `v` after scanning `es` is the machine-free scan of `es`. -/
private theorem tentative_scanMap_apply (du : ℕ) (es : List (Fin n × ℕ))
    (dm : Dictionary.State n) (v : Fin n) :
    tentative (scanMap du es dm) v = ListInstance.relaxEdges du es v (tentative dm v) := by
  induction es generalizing dm with
  | nil => rfl
  | cons e es ih =>
    rw [scanMap, List.foldl_cons, ← scanMap, ih]
    refine congrArg (ListInstance.relaxEdges du es v) ?_
    rcases eq_or_ne e.1 v with rfl | hw
    · rcases hdm : dm e.1 with _ | d <;>
        simp [tentative, relaxOpt, hdm, Nat.mono_cast.map_min, min_comm]
    · simp [tentative, Function.update_of_ne hw.symm, hw]

/-! ### The main loop -/

/-- The loop invariant: visited vertices are reached, and the tentative distances satisfy the
invariant of Dijkstra's algorithm. -/
private structure Good (G : ListInstance) (T : Finset (Fin G.n)) (dm : Dictionary.State G.n) :
    Prop where
  reached : ∀ v ∈ T, dm v ≠ none
  inv : G.toInstance.Inv T (tentative dm)

/-- **Visiting a vertex.** If the queue's least key is `du`, for `u`, then `u` is unvisited and at
distance `du`; every edge out of `u` into `u` or a visited vertex is already relaxed; the new keys
respect the bounds; and after the edges out of `u` are relaxed, the invariant holds with `u`
visited. -/
private theorem Good.visit {G : ListInstance} {T : Finset (Fin G.n)} {dm : Dictionary.State G.n}
    (hgood : Good G T dm) (hK : G.n * G.maxWeight ≤ K) (hV : G.n * G.maxWeight < V) {u : Fin G.n}
    {du : ℕ} (hf : IndexedMinPQ.findMin (syncQ T dm) = some (u, du)) :
    u ∉ T ∧ (∀ v c, (v, c) ∈ G.adj u → v ∈ insert u T → ∃ dv, dm v = some dv ∧ dv ≤ du + c) ∧
      (∀ v c, (v, c) ∈ G.adj u → du + c ≤ K ∧ du + c < V) ∧
      Good G (insert u T) (scanMap du (G.adj u) dm) := by
  have hqu := IndexedMinPQ.findMin_eq_some_state hf
  have huT : u ∉ T := fun h => by simp [syncQ, h] at hqu
  have hdu : dm u = some du := by simpa [syncQ, huT] using hqu
  have hDu : tentative dm u = du := by simp [tentative, hdu]
  have hmin : ∀ v ∉ T, tentative dm u ≤ tentative dm v := fun v hv => by
    rcases hdv : dm v with _ | dv
    · simp [tentative, hdv]
    · simpa [tentative, hdu, hdv] using
        IndexedMinPQ.findMin_key_le hf (v := v) (k' := dv) (by simp [syncQ, hv, hdv])
  have hfin : tentative dm u ≠ ⊤ := hDu ▸ ENat.natCast_ne_top du
  have hset : ∀ v c, (v, c) ∈ G.adj u → v ∈ insert u T →
      ∃ dv, dm v = some dv ∧ dv ≤ du + c := fun v c hvc hv => by
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · exact ⟨du, hdu, Nat.le_add_right du c⟩
    obtain ⟨dv, hdv⟩ := Option.ne_none_iff_exists'.mp (hgood.reached v hvT)
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.mp fun h => G.lightest_eq_none_iff.mp h c hvc
    refine ⟨dv, hdv, ENat.natCast_le_natCast.mp <|
      (show (dv : ℕ∞) = G.toInstance.dist G.source v by
        simpa [tentative, hdv, ListInstance.toInstance] using hgood.inv.eq_of_mem v hvT).trans_le <|
      (G.toInstance.dist_le_edge hc').trans <| by
        simpa [Nat.cast_add] using add_le_add (hDu ▸ hgood.inv.dist_le u)
          (ENat.natCast_le_natCast.mpr ((G.lightest_eq_some_iff.mp hc').2 c hvc))⟩
  have hduW : du ≤ T.card * G.toInstance.maxWeight :=
    ENat.natCast_le_natCast.mp (by rw [Nat.cast_mul, ← hDu]; exact hgood.inv.bound u hfin)
  have hbound : ∀ v c, (v, c) ∈ G.adj u → du + c ≤ K ∧ du + c < V := fun v c hvc => by
    have : T.card + 1 ≤ G.n := by
      simpa [Finset.card_insert_of_notMem huT] using Finset.card_le_univ (insert u T)
    constructor <;> nlinarith [G.le_maxWeight hvc, G.toInstance_maxWeight_le]
  refine ⟨huT, hset, hbound, fun v hv => ?_,
    (funext fun v => (tentative_scanMap_apply du (G.adj u) dm v).trans
      (hDu ▸ ListInstance.relaxEdges_eq_relax G (tentative dm) u v)) ▸
      Dijkstra.Instance.Inv.step _ hgood.inv huT hmin hfin⟩
  obtain ⟨dv, hdv⟩ := Option.ne_none_iff_exists'.mp
    ((Finset.mem_insert.mp hv).elim (· ▸ by simp [hdu]) (hgood.reached v))
  simp [scanMap_of_le _ hdv fun c hvc =>
    let ⟨_, hdv', hle⟩ := hset v c hvc hv
    (Option.some.inj (hdv.symm.trans hdv')).trans_le hle]

/-- **The main loop.** From a state satisfying the invariant with visited set `T`, enough rounds
leave an empty queue and the distances in the distance map, at amortized rate
`rate .extractMin + rate .graph - pQ` per round and `edgeRate rate pU pQ` per edge out of an
unvisited vertex, with `pQ - rate .graph` for a final extraction from an empty queue. -/
private theorem loop_runs (G : ListInstance) (hK : G.n * G.maxWeight ≤ K)
    (hV : G.n * G.maxWeight < V) (k : ℕ) :
    ∀ (T : Finset (Fin G.n)) (dm : Dictionary.State G.n), Good G T dm → G.n - T.card ≤ k →
      ∃ dist, (∀ v, tentative dist v = G.dist G.source v) ∧
        Runs rate pU pQ (syncQ T dm, dm, G.adj) (loop (K := K) (V := V) k)
          (IndexedMinPQ.empty G.n, dist, G.adj)
          (k * (rate .extractMin + rate .graph - pQ) + (pQ - rate .graph) +
            (∑ v ∈ Tᶜ, (G.adj v).length) * edgeRate rate pU pQ) := by
  induction k with
  | zero =>
    intro T dm hgood hk
    obtain rfl : T = Finset.univ := Finset.eq_univ_of_card T
      (le_antisymm (by simpa using T.card_le_univ) (by simp only [Fintype.card_fin]; omega))
    exact ⟨dm, Dijkstra.Instance.Inv.eq_dist _ hgood.inv fun v hv => absurd (Finset.mem_univ v) hv,
      (funext fun _ => by simp [syncQ, IndexedMinPQ.empty] :
        syncQ Finset.univ dm = IndexedMinPQ.empty G.n) ▸
        (Runs.pure rate _).mono rate (Nat.zero_le _)⟩
  | succ k ih =>
    intro T dm hgood hk
    rw [loop]
    rcases hf : IndexedMinPQ.findMin (syncQ T dm) with _ | ⟨u, du⟩
    · have hq : syncQ T dm = IndexedMinPQ.empty G.n := funext fun v =>
        IndexedMinPQ.notMem_dom_iff.mp
          (IndexedMinPQ.findMin_eq_none_iff.mp hf ▸ Finset.notMem_empty v)
      refine ⟨dm, Dijkstra.Instance.Inv.eq_dist _ hgood.inv fun (v : Fin G.n) (hv : v ∉ T) => by
          have := congrFun hq v
          simp_all [syncQ, IndexedMinPQ.empty, tentative],
        Runs.lift_bind rate (b := 0) (.inl .extractMin) trivial
          (by simpa only [IndexedMinPQ.step, hf] using hq ▸ Runs.pure rate _)
          (by simp only [IndexedMinPQ.step, hf, kind, add_one_mul]; omega)⟩
    · obtain ⟨huT, hset, hbound, hgood'⟩ := hgood.visit hK hV hf
      obtain ⟨dist, hdist, hrest⟩ := ih (insert u T) (scanMap du (G.adj u) dm) hgood'
        (by rw [Finset.card_insert_of_notMem huT]; omega)
      have hsync : Function.update (syncQ T dm) u none = syncQ (insert u T) dm :=
        funext fun v => by rcases eq_or_ne v u with rfl | hv <;> simp [syncQ, *]
      have hcard : (IndexedMinPQ.dom (syncQ (insert u T) dm)).card + 1 =
          (IndexedMinPQ.dom (syncQ T dm)).card :=
        hsync ▸ (IndexedMinPQ.dom_erase_update _ _).symm ▸
          Finset.card_erase_add_one (IndexedMinPQ.findMin_mem_dom hf)
      refine ⟨dist, hdist, Runs.lift_bind rate (.inl .extractMin) trivial
        (by simpa only [IndexedMinPQ.step, hf, hsync] using
          (scan_runs rate (insert u T) dm G.adj u du hset hbound).bind rate hrest)
        (by
          simp only [IndexedMinPQ.step, hf, hsync, kind,
            ← Finset.add_sum_erase Tᶜ (fun v => (G.adj v).length) (Finset.mem_compl.mpr huT),
            Finset.compl_insert, add_mul, pot, ← hcard, Nat.mul_succ]
          omega)⟩

/-- **The whole run.** From the initial state, Dijkstra's algorithm leaves an empty queue and the
distances in the distance map. -/
private theorem dijkstra_runs (G : ListInstance) (hK : G.n * G.maxWeight ≤ K)
    (hV : G.n * G.maxWeight < V) :
    ∃ dist, (∀ v, tentative dist v = G.dist G.source v) ∧
      Runs rate pU pQ (init G) (dijkstra (K := K) (V := V) G.source)
        (IndexedMinPQ.empty G.n, dist, G.adj)
        (rate .distance + (rate .insert + pQ - pU) +
          (G.n * (rate .extractMin + rate .graph - pQ) + (pQ - rate .graph) +
            G.m * edgeRate rate pU pQ)) := by
  set dm₀ := Function.update (Dictionary.empty G.n) G.source (some 0)
  have hgood : Good G ∅ dm₀ :=
    ⟨fun _ hv => absurd hv (Finset.notMem_empty _),
      (show tentative dm₀ = Function.update (fun _ => ⊤) G.source 0 from funext fun v => by
        rcases eq_or_ne v G.source with rfl | hv <;> simp [dm₀, tentative, Dictionary.empty, *]) ▸
        Dijkstra.Instance.Inv.init G.toInstance⟩
  obtain ⟨dist, hdist, hloop⟩ :=
    loop_runs rate (pU := pU) (pQ := pQ) G hK hV G.n ∅ dm₀ hgood (by simp)
  exact ⟨dist, hdist,
    (Prod.ext (funext fun _ => by simp [init, syncQ, IndexedMinPQ.empty, Dictionary.empty]) rfl :
      init (K := K) (V := V) G = (syncQ ∅ (Dictionary.empty G.n), Dictionary.empty G.n, G.adj)) ▸
    Runs.setDist_insert rate (Finset.notMem_empty _) rfl (Nat.zero_le K) (by omega)
      ((by simp [ListInstance.m] : ∑ v ∈ (∅ : Finset (Fin G.n))ᶜ, (G.adj v).length = G.m) ▸
        hloop)⟩

end Proof

/-! ### Correctness -/

/-- The final state of Dijkstra's algorithm on `G`: the queue is empty, the graph is unchanged,
and the distance map sends each vertex `v` to `some d` exactly when `d` is the distance from the
source to `v`. So it sends `v` to `none` exactly when `v` is unreachable. -/
def HasDistances (G : ListInstance) (s : (spec G.n K V).State) : Prop :=
  ∃ dist : Dictionary.State G.n, s = (IndexedMinPQ.empty G.n, dist, G.adj) ∧
    ∀ v d, dist v = some d ↔ G.dist G.source v = d

/-- **Correctness of Dijkstra's algorithm** against the specifications of its interfaces. Run
from an empty queue and an empty distance map on a graph whose largest weight `W` satisfies
`n W ≤ K` and `n W < V`, every operation the client issues is admissible, and it ends with the
distances from the source in the distance map. -/
theorem dijkstra_correct (G : ListInstance) (hK : G.n * G.maxWeight ≤ K)
    (hV : G.n * G.maxWeight < V) :
    (spec G.n K V).ValidHistory (init G) ((spec G.n K V).clientHistory (init G)
      (dijkstra G.source)) ∧
    HasDistances G ((spec G.n K V).clientState (init G) (dijkstra G.source)) := by
  obtain ⟨dist, hdist, hv, hs, _⟩ := dijkstra_runs (fun _ => 0) (pU := 0) (pQ := 0) G hK hV
  refine ⟨hv, dist, hs, fun v d => ?_⟩
  rcases h : dist v with _ | d' <;> simp [← hdist v, tentative, h]

/-! ### Operation counts -/

/-- The total rate of the operations Dijkstra's algorithm issues on a graph with `n` vertices and
`m` edges, at most. It is the lesser of two bounds: at most `n` insertions and extractions, and
`n + m` graph queries; or at most `m + 1` insertions, `m + 2` extractions and `2 m + 1` graph
queries. Both allow `m` key decreases and `2 m + 1` distance-map queries. -/
def rateBound (rate : OpKind → ℕ) (n m : ℕ) : ℕ :=
  min (n * rate .insert + n * rate .extractMin + m * rate .decreaseKey +
      (2 * m + 1) * rate .distance + (n + m) * rate .graph)
    ((m + 1) * rate .insert + (m + 2) * rate .extractMin + m * rate .decreaseKey +
      (2 * m + 1) * rate .distance + (2 * m + 1) * rate .graph)

/-- **Operations, weighted.** Under any rate per kind of operation, the operations Dijkstra's
algorithm issues have total rate at most `rateBound rate n m`. -/
theorem sum_rate_dijkstra_le (G : ListInstance) (hK : G.n * G.maxWeight ≤ K)
    (hV : G.n * G.maxWeight < V) (rate : OpKind → ℕ) :
    (((spec G.n K V).clientHistory (init G) (dijkstra G.source)).map
      fun o => rate (kind o)).sum ≤ rateBound rate G.n G.m := by
  refine le_min ?_ ?_
  · obtain ⟨dist, _, _, _, hw⟩ := dijkstra_runs rate (pU := rate .insert) (pQ := 0) G hK hV
    simp only [weight, init, pot, unreached, Dictionary.empty, Finset.filter_true,
      Finset.card_univ, Fintype.card_fin, zero_mul, add_zero, edgeRate, Nat.sub_self, Nat.sub_zero,
      Nat.zero_sub] at hw ⊢
    nlinarith [Nat.zero_le (rate .insert * (Finset.univ.filter fun v => dist v = none).card)]
  · obtain ⟨_, _, _, _, hw⟩ :=
      dijkstra_runs rate (pU := 0) (pQ := rate .extractMin + rate .graph) G hK hV
    simp only [weight, init, pot, IndexedMinPQ.dom_empty, Finset.card_empty, zero_mul, mul_zero,
      add_zero, edgeRate, Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add] at hw ⊢
    nlinarith

/-- The number of operations of each kind that Dijkstra's algorithm issues on a graph with `n`
vertices and `m` edges, at most. -/
def maxCount (n m : ℕ) : OpKind → ℕ
  | .insert => min n (m + 1)
  | .extractMin => min n (m + 2)
  | .decreaseKey => m
  | .inspect => 0
  | .distance => 2 * m + 1
  | .graph => min (n + m) (2 * m + 1)

/-- **Operation counts.** Dijkstra's algorithm issues at most `min n (m + 1)` insertions,
`min n (m + 2)` extractions and `m` key decreases, never inspects the queue, and issues at most
`2 m + 1` distance-map queries and `min (n + m) (2 m + 1)` graph queries. -/
theorem countP_kind_dijkstra_le (G : ListInstance) (hK : G.n * G.maxWeight ≤ K)
    (hV : G.n * G.maxWeight < V) (k : OpKind) :
    ((spec G.n K V).clientHistory (init G) (dijkstra G.source)).countP (kind · = k) ≤
      maxCount G.n G.m k := by
  have h := sum_rate_dijkstra_le G hK hV fun k' => if k' = k then 1 else 0
  simp only [List.sum_map_ite, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
    List.map_const', mul_zero, add_zero, ← List.countP_eq_length_filter] at h
  cases k <;> simpa [rateBound, maxCount] using h

end Cslib.Algorithms.Lean.Dijkstra
