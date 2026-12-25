/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix
public import CslibFrontier.Algorithms.TemporalNetworks.Dispatchability
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.MinimumEquivalentDigraph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Set.Card
import CslibFrontier.Tactic.PolyTime

/-!
# The smallest part of a temporal network

A simple temporal network can have constraints that follow from the others. How few of them are
enough? Here constraints can only be removed, and the schedules have to stay the same. To decide
whether `k` constraints are enough is `NP`-hard (`equivalentPart_npHard`). The same holds if the
result has to be dispatchable, so that it can be executed by checks between neighbouring
time-points only (`dispatchablePart_npHard`). It is no easier if the given network is known to be
dispatchable, and if the only other possibility is that even a part that is not dispatchable needs
more than `k` constraints (`smallestPart_npHard`).

This is about the number of constraints. A part from which no further constraint can be removed is
another matter: removing one constraint after the other gives one, but it need not be a smallest
one.

## Proof

The reduction is from the minimum equivalent digraph problem (`minimumEquivalentDigraph_npHard`): do
at most `k` arcs of a graph have the same reachability as all of them? A graph gives a network with
a time-point for every vertex and the constraint "`v` is not after `u`" for every arc from `u` to
`v`.

All bounds are zero, so every part is dispatchable. Some of the constraints have the same schedules
as all of them if and only if the same time-points can be reached from each other. For if `v` can no
longer be reached from `u`, then the time-points that can be reached from `u` can be put before all
others, and `v` is after `u`.

## Relation to the literature

[Sou2017] studies such parts for systems of inequalities `x i - x j ≤ c i j`, which are simple
temporal networks under another name. Theorem 2 there is the `NP`-hardness of finding a smallest
part, by the same reduction from graphs. Differences:

* `equivalentPart_npHard` is that result as a decision problem with a bound `k`, for integers in
  binary as bounds, and times in any linearly ordered ring instead of the real numbers. The source
  assumes that there is a schedule, at most one constraint from one time-point to another, and none
  from a time-point to itself. None of this is assumed here. The additional instances make the
  problem no easier, so the hardness is not a stronger result; the networks of the reduction have a
  schedule.
* The source does not consider dispatchability, so `smallestPart_npHard` and
  `dispatchablePart_npHard` are not in it.
* It also shows that the smallest part can be found in polynomial time if no cycle has weight zero,
  and that this is always possible if new constraints can be added. This is not formalized here.

The two decision problems are also in `NP`, see `Problems.SmallestTemporalNetwork.NPComplete`.
Nothing is proved here about approximation.

The result does not contradict those that find dispatchable networks with the fewest entries. In
`Algorithms.TemporalNetworks.MinimalDispatchability` no two time-points are simultaneous, and
`Algorithms.TemporalNetworks.SimultaneousTimePoints` merges those that are. Both can add
constraints.

## Main definitions

* `Cslib.Complexity.TemporalNetwork`: a list of time-points and a list of constraints
  (`TemporalConstraint`), with the encoding `TemporalNetwork.enc` and the matrix
  `TemporalNetwork.matrix`.
* `Cslib.Complexity.TemporalNetwork.PartInstance`: a network and a number of constraints, with the
  encoding `TemporalNetwork.encPart`.
* `Cslib.Complexity.TemporalNetwork.IsEquivalentPart`: some of the entries, with the same schedules.
* `Cslib.Complexity.TemporalNetwork.numEntries`: the number of entries.
* `Cslib.Complexity.TemporalNetwork.smallestPart`: the promise problem.

## Main results

* `Cslib.Complexity.TemporalNetwork.smallestPart_npHard`: the promise problem is `NP`-hard.
* `Cslib.Complexity.TemporalNetwork.dispatchablePart_npHard` and
  `Cslib.Complexity.TemporalNetwork.equivalentPart_npHard`: so are the two decision problems.
* `Cslib.Complexity.TemporalNetwork.minimumEquivalentDigraph_polyTimeReducible_equivalentPart`: the
  reduction, for parts with the same schedules.

## References

* [K. C. Sou, *Minimum Equivalent Precedence Relation Systems*][Sou2017]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Relation ForMathlib.Digraph
open Algorithms.ShortestPaths Algorithms.TemporalNetworks

/-- A constraint of a simple temporal network. -/
structure TemporalConstraint where
  /-- The time-point from which the time is measured. -/
  source : ℕ
  /-- The time-point to which the time is measured. -/
  target : ℕ
  /-- `target` comes at most this much after `source`. -/
  bound : ℤ
  deriving DecidableEq, Repr

/-- Two numbers, and the bound in signed binary. -/
dec_structure encTemporalConstraint decTemporalConstraint : TemporalConstraint where
  source : Decoder.nat, target : Decoder.nat, bound : Decoder.intBin

private example (c : TemporalConstraint) : encTemporalConstraint c =
    encProd encNat (encProd encNat encIntBin) (c.source, c.target, c.bound) :=
  rfl

attribute [local fun_prop] encTemporalConstraint_mk_polyTime

/-- A simple temporal network with integers as bounds. -/
structure TemporalNetwork where
  /-- The time-points, possibly with repetitions. -/
  points : List ℕ
  /-- The constraints. -/
  constraints : List TemporalConstraint
  deriving DecidableEq, Repr

namespace TemporalNetwork

/-- Lists of numbers and bounds in binary. -/
enc_structure enc : TemporalNetwork where
  points : (encList encNat),
  constraints : (encList encTemporalConstraint)

attribute [local fun_prop] enc_mk_polyTime

/-- An instance `(network, bound)` of the problems below. -/
structure PartInstance where
  /-- The network. -/
  network : TemporalNetwork
  /-- The number of constraints that has to be enough. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- The network, and the number in binary. -/
enc_structure encPart : PartInstance where
  network : enc,
  bound : encNat

attribute [local fun_prop] encPart_mk_polyTime

/-- The matrix of a network: the least bound for two time-points, or `⊤` if there is none.
Constraints on numbers that are not time-points are ignored. -/
@[expose] def matrix (K : Type*) [IntCast K] [LinearOrder K] (N : TemporalNetwork)
    (i j : {v // v ∈ N.points}) : WithTop K :=
  ((N.constraints.filter fun c => c.source = i.val ∧ c.target = j.val).map
    fun c => (c.bound : K)).minimum

section Matrix

variable {K : Type*} [IntCast K] [LinearOrder K] {N : TemporalNetwork}
  {i j : {v // v ∈ N.points}}

/-- An entry of the matrix is at most the bound of each constraint for it. -/
theorem matrix_le {c : TemporalConstraint} (hc : c ∈ N.constraints) (hi : c.source = i.val)
    (hj : c.target = j.val) : N.matrix K i j ≤ ((c.bound : K) : WithTop K) :=
  List.minimum_le_of_mem' (List.mem_map_of_mem (List.mem_filter.mpr ⟨hc, by simp [hi, hj]⟩))

/-- A number is at most an entry of the matrix exactly when it is at most the bound of each
constraint for it. -/
theorem coe_le_matrix_iff {a : K} : (a : WithTop K) ≤ N.matrix K i j ↔
    ∀ c ∈ N.constraints, c.source = i.val → c.target = j.val → a ≤ c.bound := by
  refine ⟨fun h c hc hi hj => WithTop.coe_le_coe.mp (h.trans (matrix_le hc hi hj)), fun h =>
    List.le_minimum_of_forall_le ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  rintro _ ⟨c, ⟨hc, hi, hj⟩, rfl⟩
  exact WithTop.coe_le_coe.mpr (h c hc hi hj)

/-- An entry without constraints is `⊤`. -/
theorem matrix_eq_top (h : ∀ c ∈ N.constraints, ¬ (c.source = i.val ∧ c.target = j.val)) :
    N.matrix K i j = ⊤ := by
  rw [matrix, List.minimum_eq_top, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  simpa using h

end Matrix

section Part

variable {V K : Type*}

/-- `E` consists of some of the entries of `D` and has the same schedules. -/
structure IsEquivalentPart [AddMonoid K] [LE K] (E D : V → V → WithTop K) : Prop where
  /-- Entries are kept or removed. -/
  eq_or_eq_top : ∀ i j, E i j = D i j ∨ E i j = ⊤
  /-- The schedules are the same. -/
  isFeasiblePotential_iff : ∀ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s ↔
    (distanceGraph D).IsFeasiblePotential (fun _ => True) s

/-- The number of entries, counting those on the diagonal. It is `0` if there are infinitely many,
which does not happen for a `TemporalNetwork`. -/
@[expose] noncomputable def numEntries (D : V → V → WithTop K) : ℕ :=
  {e : V × V | D e.1 e.2 ≠ ⊤}.ncard

/-! ### Networks in which every entry is zero -/

/-- The network with an entry `0` wherever `A` holds. -/
private noncomputable def zeros [Zero K] (A : V → V → Prop) (i j : V) : WithTop K :=
  open Classical in if A i j then 0 else ⊤

variable [LinearOrder K] [AddCommGroup K]

omit [LinearOrder K] in
private theorem zeros_eq_top_iff {A : V → V → Prop} {i j : V} :
    (zeros A i j : WithTop K) = ⊤ ↔ ¬ A i j := by
  unfold zeros
  split_ifs with h <;> simp [h]

private theorem isFeasiblePotential_zeros_iff {A : V → V → Prop} {s : V → K} :
    (distanceGraph (zeros A)).IsFeasiblePotential (fun _ => True) s ↔
      ∀ i j, A i j → s j ≤ s i := by
  rw [isFeasiblePotential_distanceGraph_iff]
  refine forall₂_congr fun i j => ?_
  unfold zeros
  split_ifs with h <;> simp [h]

/-- With zeros only, every path is a vee-path of weight `0`. -/
private theorem isDispatchable_zeros [IsOrderedAddMonoid K] [Finite V] (A : V → V → Prop) :
    IsDispatchable (zeros A : V → V → WithTop K) := by
  have hw : ∀ a, (distanceGraph (zeros A : V → V → WithTop K)).weight a = 0 := fun a => by
    have h := coe_distanceGraph_weight _ a
    have ha : A a.val.1 a.val.2 := not_not.mp fun h => a.property (zeros_eq_top_iff.mpr h)
    simp only [zeros, ha, ite_true] at h
    exact_mod_cast h
  have hz : ∀ p, (distanceGraph (zeros A : V → V → WithTop K)).walkWeight p = 0 := fun p => by
    induction p with
    | nil => rfl
    | cons a p ih => rw [Cslib.Algorithms.ShortestPaths.ArcGraph.walkWeight_cons, hw, ih, add_zero]
  exact isDispatchable_iff_hasVeePaths.mpr fun i j ⟨p, hp⟩ =>
    ⟨[], p, hp, by simp, fun a _ => (hw a).ge, fun r _ => by rw [hz, hz]⟩

omit [LinearOrder K] in
private theorem numEntries_zeros (A : V → V → Prop) :
    numEntries (zeros A : V → V → WithTop K) = {e : V × V | A e.1 e.2}.ncard := by
  simp only [numEntries, ne_eq, zeros_eq_top_iff, not_not]

/-- With zeros only, the parts with the same schedules are those with the same reachability. -/
private theorem isEquivalentPart_zeros_iff [Nontrivial K] [IsOrderedAddMonoid K]
    {A : V → V → Prop} {E : V → V → WithTop K} :
    IsEquivalentPart E (zeros A) ↔ ∃ B, IsEquivalentSubgraph B A ∧ E = zeros B := by
  classical
  have hle : ∀ {B : V → V → Prop} {s : V → K}, (∀ i j, B i j → s j ≤ s i) →
      ∀ i j, ReflTransGen B i j → s j ≤ s i := fun {_ s} hs i j h => by
    simpa [reflTransGen_eq_self] using h.lift (p := (· ≥ ·)) s hs
  constructor
  · intro hE
    let B : V → V → Prop := fun i j => E i j ≠ ⊤
    have hBA : ∀ i j, B i j → A i j := fun i j h => not_not.mp fun hA =>
      h (((hE.eq_or_eq_top i j).resolve_right h).trans (zeros_eq_top_iff.mpr hA))
    have hEB : E = zeros B := by
      funext i j
      by_cases h : E i j = ⊤
      · rw [h, eq_comm, zeros_eq_top_iff]
        exact not_not.mpr h
      · rw [(hE.eq_or_eq_top i j).resolve_right h, zeros, zeros, ite_eq_left (hBA i j h),
          ite_eq_left h]
    refine ⟨B, ⟨hBA, fun i j => ⟨ReflTransGen.mono hBA i j, fun h => ?_⟩⟩, hEB⟩
    by_contra hij
    obtain ⟨a, ha⟩ := exists_zero_lt (α := K)
    -- put everything that can be reached from `i` first
    have hs := (hE.isFeasiblePotential_iff fun v => if ReflTransGen B i v then 0 else a).mp (by
      rw [hEB, isFeasiblePotential_zeros_iff]
      intro u v huv
      by_cases hu : ReflTransGen B i u
      · simp [hu, hu.tail huv]
      · simp only [hu, ite_false]
        split_ifs
        exacts [ha.le, le_rfl])
    have := hle (isFeasiblePotential_zeros_iff.mp hs) i j h
    simp only [hij, ReflTransGen.refl, ite_true, ite_false] at this
    exact ha.not_ge this
  · rintro ⟨B, hB, rfl⟩
    refine ⟨fun i j => ?_, fun s => ?_⟩
    · by_cases h : B i j
      · simp [zeros, h, hB.le i j h]
      · exact .inr (zeros_eq_top_iff.mpr h)
    · rw [isFeasiblePotential_zeros_iff, isFeasiblePotential_zeros_iff]
      exact ⟨fun h i j hij => hle h i j ((hB.reflTransGen_iff i j).mpr (.single hij)),
        fun h i j hij => h i j (hB.le i j hij)⟩

end Part

/-! ### The reduction -/

/-- The network for a graph: a time-point for each vertex, and a constraint with bound zero for each
arc. -/
private def ofGraph (G : Graph) : TemporalNetwork where
  points := G.vertices
  constraints := G.edges.map fun e => ⟨e.1, e.2, 0⟩

variable {K : Type*} [Ring K] [LinearOrder K]

private theorem matrix_ofGraph (G : Graph) : (ofGraph G).matrix K = zeros G.toDigraph.Adj := by
  funext i j
  have h0 : ∀ w ∈ ((ofGraph G).constraints.filter fun c => c.source = i.val ∧ c.target = j.val).map
      fun c => (c.bound : K), w = 0 := by
    simp [ofGraph]
  unfold matrix zeros
  split_ifs with h
  · refine le_antisymm (List.minimum_le_of_mem' ?_)
      (List.le_minimum_of_forall_le fun w hw => by simp [h0 w hw])
    simpa [ofGraph] using show (i.val, j.val) ∈ G.edges from h
  · refine matrix_eq_top ?_
    simp only [ofGraph, List.mem_map, forall_exists_index, and_imp]
    rintro _ e he rfl ⟨hi, hj⟩
    exact h (show (i.val, j.val) ∈ G.edges from hi ▸ hj ▸ he)

/-- The reduction: the network, and the same number. -/
private def reduce (I : MinimumEquivalentDigraphInstance) : PartInstance :=
  ⟨ofGraph I.graph, I.bound⟩

private theorem computableInPolyTime_reduce :
    ComputableInPolyTime reduce encMinimumEquivalentDigraph encPart := by
  have h : ComputableInPolyTime ofGraph encGraph enc := by
    unfold ofGraph
    exact enc_mk_polyTime (by fun_prop) (by fun_prop)
  unfold reduce
  fun_prop

variable [IsStrictOrderedRing K]

variable (K)

/-- The minimum equivalent digraph problem reduces to the problem for networks. -/
theorem minimumEquivalentDigraph_polyTimeReducible_equivalentPart :
    PolyTimeReducible encMinimumEquivalentDigraph encPart minimumEquivalentDigraph
      {I : PartInstance | ∃ E, IsEquivalentPart E (I.network.matrix K) ∧
        numEntries E ≤ I.bound} := by
  refine ⟨reduce, computableInPolyTime_reduce, fun x => ?_⟩
  have hm : (reduce x).network.matrix K = zeros x.graph.toDigraph.Adj := matrix_ofGraph x.graph
  constructor
  · rintro ⟨B, hB, hn⟩
    exact ⟨zeros B, hm ▸ isEquivalentPart_zeros_iff.mpr ⟨B, hB, rfl⟩,
      (numEntries_zeros B).trans_le hn⟩
  · rintro ⟨E, hE, hn⟩
    obtain ⟨B, hB, rfl⟩ := isEquivalentPart_zeros_iff.mp (hm ▸ hE)
    exact ⟨B, hB, (numEntries_zeros B).symm.trans_le hn⟩

/-- **Finding a smallest part of a dispatchable network.** Given a dispatchable network and a number
`bound`, the answer has to be *yes* if at most `bound` of its constraints form a dispatchable
network with the same schedules, and *no* if every part with the same schedules, dispatchable or
not, has more. -/
@[expose] def smallestPart : PromiseProblem PartInstance where
  yes := {I | IsDispatchable (I.network.matrix K) ∧
    ∃ E, IsEquivalentPart E (I.network.matrix K) ∧ IsDispatchable E ∧ numEntries E ≤ I.bound}
  no := {I | IsDispatchable (I.network.matrix K) ∧
    ∀ E, IsEquivalentPart E (I.network.matrix K) → I.bound < numEntries E}
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, E, hE, _, h⟩ h' => (h'.2 E hE).not_ge h

/-- **Finding a smallest part of a dispatchable network is `NP`-hard**, even if in every other case
more constraints are needed also without dispatchability. -/
theorem smallestPart_npHard : PromiseProblem.NPHard encPart (smallestPart K) := by
  refine PromiseProblem.NPHard.trans
    (PromiseProblem.npHard_ofSet_iff.mpr minimumEquivalentDigraph_npHard)
    ⟨reduce, computableInPolyTime_reduce, fun x hx => ?_, fun x hx => ?_⟩ <;>
  have hm : (reduce x).network.matrix K = zeros x.graph.toDigraph.Adj :=
    matrix_ofGraph x.graph
  · obtain ⟨B, hB, hn⟩ := hx
    exact ⟨hm ▸ isDispatchable_zeros _, zeros B, hm ▸ isEquivalentPart_zeros_iff.mpr ⟨B, hB, rfl⟩,
      isDispatchable_zeros B, (numEntries_zeros B).trans_le hn⟩
  · refine ⟨hm ▸ isDispatchable_zeros _, fun E hE => not_le.mp fun hn => hx ?_⟩
    obtain ⟨B, hB, rfl⟩ := isEquivalentPart_zeros_iff.mp (hm ▸ hE)
    exact ⟨B, hB, (numEntries_zeros B).symm.trans_le hn⟩

/-- **It is `NP`-hard to decide whether at most `k` constraints of a network form a dispatchable
network with the same schedules.** -/
theorem dispatchablePart_npHard : NPHard encPart
    {I : PartInstance | ∃ E, IsEquivalentPart E (I.network.matrix K) ∧ IsDispatchable E ∧
      numEntries E ≤ I.bound} :=
  (smallestPart_npHard K).npHard_of_subset (fun _ h => h.2)
    (Set.disjoint_left.mpr fun _ ⟨E, hE, _, h⟩ h' => (h'.2 E hE).not_ge h)

/-- **It is `NP`-hard to decide whether at most `k` constraints of a network have the same
schedules.** -/
theorem equivalentPart_npHard : NPHard encPart
    {I : PartInstance | ∃ E, IsEquivalentPart E (I.network.matrix K) ∧ numEntries E ≤ I.bound} :=
  minimumEquivalentDigraph_npHard.trans
    (minimumEquivalentDigraph_polyTimeReducible_equivalentPart K)

/-! ### Examples -/

/-- Of two constraints for the same time-points, the matrix has the smaller bound. -/
private example : (⟨[0, 1], [⟨0, 1, 5⟩, ⟨0, 1, 2⟩]⟩ : TemporalNetwork).matrix ℤ
    ⟨0, by simp⟩ ⟨1, by simp⟩ = 2 := by
  decide

/-- `1` is not after `0`. -/
private def pair : TemporalNetwork := ⟨[0, 1], [⟨0, 1, 0⟩]⟩

private theorem matrix_pair : pair.matrix ℤ = zeros fun i j => i.val = 0 ∧ j.val = 1 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [matrix, pair, zeros]

/-- One constraint is enough for `pair`, as it has no more. -/
private example : ⟨pair, 1⟩ ∈ (smallestPart ℤ).yes := by
  have hd : IsDispatchable (pair.matrix ℤ) := matrix_pair ▸ isDispatchable_zeros _
  refine ⟨hd, _, ⟨fun _ _ => .inl rfl, fun _ => Iff.rfl⟩, hd, ?_⟩
  refine (Set.ncard_le_one (Set.toFinite _)).mpr fun e he e' he' => ?_
  simp only [matrix_pair, Set.mem_ofPred_eq, ne_eq, zeros_eq_top_iff, not_not] at he he'
  exact Prod.ext (Subtype.ext (he.1.trans he'.1.symm)) (Subtype.ext (he.2.trans he'.2.symm))

/-- Its constraint cannot be removed. -/
private example : ⟨pair, 0⟩ ∈ (smallestPart ℤ).no := by
  refine ⟨matrix_pair ▸ isDispatchable_zeros _, fun E hE => Nat.pos_of_ne_zero fun h => ?_⟩
  have h' : ∀ i j, E i j = ⊤ := fun i j => by
    have := (Set.ncard_eq_zero (Set.toFinite _)).mp h
    by_contra hij
    exact (this ▸ hij : (i, j) ∈ (∅ : Set _))
  have hs := (hE.isFeasiblePotential_iff fun i => (i.val : ℤ)).mp
    (isFeasiblePotential_distanceGraph_iff.mpr fun i j => by simp [h'])
  rw [matrix_pair, isFeasiblePotential_zeros_iff] at hs
  simpa using hs ⟨0, by simp [pair]⟩ ⟨1, by simp [pair]⟩ ⟨rfl, rfl⟩

end TemporalNetwork

end Cslib.Complexity
