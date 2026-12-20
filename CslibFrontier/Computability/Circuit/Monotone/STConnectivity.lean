/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Computability.Circuit.STConnectivity
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
import CslibFrontier.Computability.Circuit.Monotone.Spira
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Computability.Communication.Lifting.Simulation
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import Mathlib.Order.Sym2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone depth and formula size of undirected st-connectivity

**Karchmer and Wigderson** showed that every monotone circuit testing st-connectivity of an
undirected graph on `N` vertices has depth `Ω(log² N)`, and hence that every monotone formula for it
has size `N ^ Ω(log N)` [Karchmer and Wigderson, Corollaries 4.1 and 4.2][KarchmerWigderson1990].
Here every monotone formula computing
`BitString.Graph.stConnectivity s t`, for distinct vertices `s` and `t` of `Fin N`, has depth `d`
with `(log₂ N)² ≤ 2 ^ 7 d + 2 ^ 12`, counting AND and OR gates of fan-in two with constants free
(`Monotone.sq_log_le_mul_eformulaDepth_stConnectivity_add`), and so has every monotone circuit
computing it (`Monotone.sq_log_le_mul_depthWith_add_of_computes_stConnectivity`). The vertices `s`
and `t` are among the `N`. The constants are not optimized, and the depth bound says nothing when
`log₂ N ≤ 64`.

Balancing monotone formulas (`Monotone.eformulaDepth_le_four_mul_clog`) turns the depth bound into
the size bound: every monotone formula computing the function has at least
`2 ^ ((log₂ N)² / 2 ^ 9 - 9)` input leaves
(`Monotone.two_pow_le_leafSize_of_computes_stConnectivity`).

The proof derives the depth bound from deterministic query-to-communication lifting, along the route
of [Raz and McKenzie, Section 4.1][RazMcKenzie1997] (the conference version). That section is a
sketch: it names the lifted problem and the number of vertices, but does not write out the two
players' graphs. The graphs below are this library's write-up.

* The *outer search problem*: given `z : Fin n → Bool`, find a position at which the word
  `0, z 0, …, z (n - 1), 1` changes value. A decision tree for it has depth at least
  `⌈log₂ (n + 1)⌉`, since each of the `n + 1` words `0 ^ k 1 ^ (n - k)` has its own single solution.
* The *reduction* from the problem lifted by the index gadget, in which Alice holds pointers
  `x : Fin n → Fin m` and Bob holds blocks `y : Fin n → Fin m → Bool`. Fix a vertex `v (i, a)`,
  apart from `s` and `t`, for each `i` and `a`. Alice takes the path
  `s, v (0, x 0), …, v (n - 1, x (n - 1)), t`. Bob colours `s` with `0`, `t` with `1`, `v (i, a)`
  with `y i a` and every other vertex with `0`, and takes all edges between vertices of the same
  colour, the graph that [Jukna, Section 7.4][Jukna2012] gives Bob for the directed problem. Then
  `s` reaches `t` in Alice's graph but not in Bob's, and an edge of Alice's graph missing from
  Bob's is a step of her path at which the colour changes. So a protocol for the monotone
  Karchmer–Wigderson game of st-connectivity solves the lifted problem on at least `n m + 2`
  vertices.
* The lifting theorem (`Communication.Lifting.depth_mul_logb_le`, in the form of
  [Göös, Pitassi and Watson, Theorem 3][GoosPitassiWatson2018]) at `n = 2 ^ k - 1` and
  `m = 2 ^ (12 k)` gives `3 k ²` bits on at least `2 ^ (13 k)` vertices, and the monotone
  Karchmer–Wigderson theorem (`Monotone.eformulaDepth_eq_ecomplexity`) turns bits into formula
  depth.

The matching upper bound on the depth, and with it the separation of the monotone versions of
`NC¹` and `AC¹`, is in `CslibFrontier.Computability.Circuit.Monotone.STConnectivityUpperBound`.

## Main results

* `Cslib.Circuits.Monotone.sq_log_le_mul_eformulaDepth_stConnectivity_add`: monotone formulas for
  undirected st-connectivity need depth `Ω(log² N)`.
* `Cslib.Circuits.Monotone.sq_log_le_mul_depthWith_add_of_computes_stConnectivity`: so do monotone
  circuits.
* `Cslib.Circuits.Monotone.two_pow_le_leafSize_of_computes_stConnectivity`: monotone formulas for
  undirected st-connectivity have size `N ^ Ω(log N)`.

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [R. Raz and P. McKenzie, *Separation of the monotone NC hierarchy*][RazMcKenzie1997]
* [M. Göös, T. Pitassi and T. Watson, *Deterministic communication vs. partition
  number*][GoosPitassiWatson2018]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Monotone

open BitString.Graph Communication Communication.Lifting

variable {n m N : ℕ}

/-! ### The outer search problem -/

/-- The word `0, z 0, …, z (n - 1), 1`, continued by ones. -/
private def pad (z : Fin n → Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => if h : j < n then z ⟨j, h⟩ else true

/-- The outer search problem: `j ≤ n` is a position at which the word `0, z, 1` changes value. -/
private def Changes (z : Fin n → Bool) (j : Fin (n + 1)) : Prop :=
  pad z j ≠ pad z ((j : ℕ) + 1)

/-- A decision tree solving the outer search problem has depth at least `⌈log₂ (n + 1)⌉`: the word
`0 ^ k 1 ^ (n - k)` has the single solution `k`, so the tree takes `n + 1` values on these. -/
private theorem clog_le_depth_of_changes {t : DecisionTree (Fin n) (Fin (n + 1))}
    (ht : ∀ z, Changes z (t.eval z)) : Nat.clog 2 (n + 1) ≤ t.depth := by
  let word (k : Fin (n + 1)) : Fin n → Bool := fun i => decide ((k : ℕ) ≤ i)
  have hpad (k : Fin (n + 1)) {j : ℕ} (hj : j ≤ n + 1) :
      pad (word k) j = decide ((k : ℕ) < j) := by
    have := k.isLt
    cases j with
    | zero => simp [pad]
    | succ j =>
      by_cases h : j < n
      · simp [pad, word, h]
      · simp [pad, h, show (k : ℕ) < j + 1 by omega]
  have heval (k : Fin (n + 1)) : t.eval (word k) = k := by
    have h := ht (word k)
    have := (t.eval (word k)).isLt
    rw [Changes, hpad k (by omega), hpad k (by omega), Ne, decide_eq_decide] at h
    exact Fin.ext (by omega)
  have hinj : Set.InjOn t.eval (Finset.univ.map ⟨word, Function.LeftInverse.injective heval⟩ :
      Set (Fin n → Bool)) := by
    simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    exact congrArg word ((heval a).symm.trans (h.trans (heval b)))
  exact Nat.clog_le_of_le_pow (by simpa using t.card_le_two_pow_depth_of_injOn hinj fun _ _ => rfl)

/-! ### The reduction

In this section `v (i, a)` is the vertex standing for the value `a` of the `i`-th pointer. -/

section Reduction

variable (s t : Fin N) (v : Fin n × Fin m ↪ Fin N)

/-- Alice's path `s, v (0, x 0), …, v (n - 1, x (n - 1)), t`, continued by `t`. -/
private def path (x : Fin n → Fin m) : ℕ → Fin N
  | 0 => s
  | j + 1 => if h : j < n then v (⟨j, h⟩, x ⟨j, h⟩) else t

/-- Alice's graph: the edges of her path. -/
private def aliceGraph (x : Fin n → Fin m) : SimpleGraph (Fin N) :=
  .fromEdgeSet (Set.range fun j : Fin (n + 1) => s(path s t v x j, path s t v x ((j : ℕ) + 1)))

/-- Bob's colouring: `v (i, a)` has the colour `y i a`, `t` has the colour `1`, and every other
vertex, `s` among them, has the colour `0`. -/
private noncomputable def colour (y : Fin n → Fin m → Bool) : Fin N → Bool :=
  Function.extend v (fun q => y q.1 q.2) fun u => decide (u = t)

/-- Bob's graph: the edges between vertices of the same colour. -/
private def bobGraph (y : Fin n → Fin m → Bool) : SimpleGraph (Fin N) :=
  .fromRel fun a b => colour t v y a = colour t v y b

/-- The layer of a vertex: `i + 1` for `v (i, a)`, `n + 1` for `t`, and `0` for any other. -/
private noncomputable def layer : Fin N → ℕ :=
  Function.extend v (fun q => (q.1 : ℕ) + 1) fun u => if u = t then n + 1 else 0

/-- The answer read off an edge of the input: the lower layer of its two ends, cut off at `n`. -/
private noncomputable def answer (k : Fin (edgeCount N)) : Fin (n + 1) :=
  ⟨min (((edgeEquiv N).symm k).val.map (layer t v)).inf n,
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

variable {s t v} (hst : s ≠ t) (hs : ∀ q, v q ≠ s) (ht : ∀ q, v q ≠ t)
include hst hs ht

/-- The `j`-th vertex of Alice's path lies in the `j`-th layer. -/
private theorem layer_path (x : Fin n → Fin m) {j : ℕ} (hj : j ≤ n + 1) :
    layer t v (path s t v x j) = j := by
  cases j with
  | zero => simp [path, layer, Function.extend_apply' _ _ _ (not_exists.2 hs), hst]
  | succ j =>
    by_cases h : j < n
    · simp [path, layer, h, v.injective.extend_apply]
    · obtain rfl : j = n := by omega
      simp [path, layer, Function.extend_apply' _ _ _ (not_exists.2 ht)]

/-- Along Alice's path, Bob's colours spell the word `0, ind x y, 1`. -/
private theorem colour_path (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) (j : ℕ) :
    colour t v y (path s t v x j) = pad (ind x y) j := by
  cases j with
  | zero => simp [path, pad, colour, Function.extend_apply' _ _ _ (not_exists.2 hs), hst]
  | succ j =>
    by_cases h : j < n
    · simp [path, pad, colour, h, v.injective.extend_apply]
    · simp [path, pad, colour, h, Function.extend_apply' _ _ _ (not_exists.2 ht)]

/-- `s` reaches `t` along Alice's path. -/
private theorem reachable_aliceGraph (x : Fin n → Fin m) : (aliceGraph s t v x).Reachable s t := by
  have h : ∀ j ≤ n + 1, (aliceGraph s t v x).Reachable s (path s t v x j) := fun j hj => by
    induction j with
    | zero => exact .refl _
    | succ j ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      refine (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨⟨j, by omega⟩, rfl⟩, fun h => ?_⟩
      have := congrArg (layer t v) h
      rw [layer_path hst hs ht x (by omega), layer_path hst hs ht x hj] at this
      omega
  simpa [path] using h (n + 1) le_rfl

/-- Bob's graph keeps `s` away from `t`: the two ends of a walk in it have the same colour. -/
private theorem not_reachable_bobGraph (y : Fin n → Fin m → Bool) :
    ¬(bobGraph t v y).Reachable s t := fun h => by
  have heq := h.apply_eq_of_adj (f := colour t v y) fun _ _ hab =>
    ((SimpleGraph.fromRel_adj _ _ _).1 hab).2.elim id Eq.symm
  simp [colour, Function.extend_apply' _ _ _ (not_exists.2 hs),
    Function.extend_apply' _ _ _ (not_exists.2 ht), hst] at heq

/-- An edge of Alice's graph that is missing from Bob's graph is a step of her path at which the
colour changes, and the answer read off it is the position of this step. -/
private theorem changes_answer (x : Fin n → Fin m) (y : Fin n → Fin m → Bool)
    {k : Fin (edgeCount N)}
    (hk : ExceedsAt (ofGraph (aliceGraph s t v x)) (ofGraph (bobGraph t v y)) k) :
    Changes (ind x y) (answer t v k) := by
  have hbit (G : SimpleGraph (Fin N)) :
      ofGraph G k = true ↔ ((edgeEquiv N).symm k).val ∈ G.edgeSet := by
    simpa only [graph_ofGraph, Equiv.apply_symm_apply] using
      (mem_edgeSet_graph (ofGraph G) ((edgeEquiv N).symm k)).symm
  obtain ⟨hA, hB⟩ := hk
  rw [hbit, aliceGraph, SimpleGraph.edgeSet_fromEdgeSet] at hA
  obtain ⟨⟨j, hj⟩, -⟩ := hA
  replace hj : s(path s t v x j, path s t v x ((j : ℕ) + 1)) = ((edgeEquiv N).symm k).val := hj
  rw [← Bool.not_eq_true, hbit, ← hj, SimpleGraph.mem_edgeSet] at hB
  have := j.isLt
  have hlow := layer_path hst hs ht x (j := j) (by omega)
  have hhigh := layer_path hst hs ht x (j := (j : ℕ) + 1) (by omega)
  have hanswer : answer t v k = j := Fin.ext <| by
    simp only [answer, ← hj, Sym2.map_mk, Sym2.inf_mk, hlow, hhigh]
    rw [inf_of_le_left (by omega), min_eq_left (by omega)]
  rw [Changes, hanswer, ← colour_path hst hs ht x y, ← colour_path hst hs ht x y]
  exact fun h => hB ((SimpleGraph.fromRel_adj _ _ _).2
    ⟨fun heq => by have := congrArg (layer t v) heq; omega, .inl h⟩)

end Reduction

/-- **The reduction.** On at least `n m + 2` vertices, a protocol for the monotone
Karchmer–Wigderson game of st-connectivity gives a protocol of the same depth for the outer search
problem lifted by the index gadget. -/
private theorem exists_solves_lift_changes {s t : Fin N} (hst : s ≠ t) (hN : n * m + 2 ≤ N)
    {p : KWProtocol (Fin (edgeCount N))}
    (hp : p.Solves ExceedsAt {x | stConnectivity s t x = true} {y | stConnectivity s t y = false}) :
    ∃ q : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) (Fin (n + 1)),
      q.Solves (lift Changes) Set.univ Set.univ ∧ q.depth = p.depth := by
  obtain ⟨e⟩ : Nonempty (Fin n × Fin m ↪ (({s, t} : Finset (Fin N))ᶜ : Finset (Fin N))) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
        Finset.card_compl, Finset.card_pair hst, Fintype.card_fin]
      omega)
  let v : Fin n × Fin m ↪ Fin N := e.trans (Function.Embedding.subtype _)
  have hv (q) : v q ≠ s ∧ v q ≠ t := by simpa [v, not_or] using Finset.mem_compl.1 (e q).property
  have hs (q) : v q ≠ s := (hv q).1
  have ht (q) : v q ≠ t := (hv q).2
  refine ⟨(p.comap (fun x => ofGraph (aliceGraph s t v x))
    fun y => ofGraph (bobGraph t v y)).map (answer t v), fun x _ y _ => ?_, by simp⟩
  simp only [lift, Protocol.run_map, Protocol.run_comap]
  refine changes_answer hst hs ht x y (hp _ ?_ _ ?_)
  · exact stConnectivity_eq_true.2 (by simpa using reachable_aliceGraph hst hs ht x)
  · exact Bool.eq_false_iff.2 fun h =>
      not_reachable_bobGraph hst hs ht y (by simpa using stConnectivity_eq_true.1 h)

/-! ### The bound -/

/-- Lifting at `n = 2 ^ k - 1` pointers into blocks of `2 ^ (12 k)` bits: on at least
`2 ^ (13 k)` vertices, the monotone Karchmer–Wigderson game of st-connectivity needs `3 k ²`
bits. -/
private theorem three_mul_sq_le_depth {k : ℕ} {s t : Fin N} (hst : s ≠ t) (hk : 4 ≤ k)
    (hN : 2 ^ (13 * k) ≤ N) {p : KWProtocol (Fin (edgeCount N))}
    (hp : p.Solves ExceedsAt {x | stConnectivity s t x = true} {y | stConnectivity s t y = false}) :
    3 * k ^ 2 ≤ p.depth := by
  have hnum : ∀ j, 4 ≤ j → 320 * (12 * j + 1) ≤ 2 ^ (4 * j) := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j _ ih => rw [Nat.mul_succ 4, pow_add]; omega
  have hvertices : (2 ^ k - 1) * 2 ^ (12 * k) + 2 ≤ N := by
    have := Nat.le_self_pow (by omega : 12 * k ≠ 0) 2
    have := Nat.le_mul_of_pos_left (2 ^ (12 * k)) (Nat.two_pow_pos k)
    rw [show 13 * k = k + 12 * k by omega, pow_add] at hN
    rw [Nat.sub_one_mul]
    omega
  obtain ⟨q, hq, hdepth⟩ := exists_solves_lift_changes hst hvertices hp
  have hside : 320 * (2 ^ k - 1) ^ 2 * (12 * k + 1) ≤ 2 ^ (6 * k) :=
    ((by gcongr; exact Nat.sub_le _ _ :
        320 * (2 ^ k - 1) ^ 2 * (12 * k + 1) ≤ 320 * (2 ^ k) ^ 2 * (12 * k + 1)).trans_eq
      (by rw [← pow_mul, mul_comm k 2]; ring)).trans <|
      (Nat.mul_le_mul_right (2 ^ (2 * k)) (hnum k hk)).trans_eq
        (by rw [← pow_add, show 4 * k + 2 * k = 6 * k by omega])
  have hsqrt : Real.sqrt ((2 ^ (12 * k) : ℕ) : ℝ) = 2 ^ (6 * k) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show 12 * k = 6 * k * 2 by omega, pow_mul,
      Real.sqrt_sq (by positivity)]
  obtain ⟨T, hT, hTq⟩ := depth_mul_logb_le
    (Nat.pow_le_pow_right two_pos (by omega : 4 ≤ 12 * k))
    (by rw [Nat.log_pow one_lt_two, hsqrt]; exact_mod_cast hside) hq
  have htree : k ≤ T.depth :=
    (by rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.clog_pow 2 k one_lt_two] :
      k = Nat.clog 2 (2 ^ k - 1 + 1)).trans_le (clog_le_depth_of_changes hT)
  have hlifted : T.depth * (12 * k) ≤ 4 * q.depth := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow] at hTq
    exact_mod_cast hTq
  have h := (Nat.mul_le_mul_right (12 * k) htree).trans hlifted
  rw [hdepth, show k * (12 * k) = 4 * (3 * k ^ 2) by ring] at h
  omega

/-- **Karchmer and Wigderson: monotone formulas for undirected st-connectivity need depth
`Ω(log² N)`** [KarchmerWigderson1990]. For distinct vertices `s` and `t` of an undirected simple
graph on `Fin N`, one input bit for each possible edge, every monotone formula computing whether
`t` is reachable from `s` has depth `d` with `(log₂ N)² ≤ 2 ^ 7 d + 2 ^ 12`, where `log₂` is rounded
down, `N` counts all vertices, AND and OR gates of fan-in two cost one, and constants are free.
The depth `eformulaDepth` is `⊤` only for functions that are not monotone, and st-connectivity is
monotone (`BitString.Graph.monotone_stConnectivity`). This is the formula form of
[Karchmer and Wigderson, Corollary 4.1][KarchmerWigderson1990]. The constants are explicit and not
optimized. The proof follows [Raz and McKenzie, Section 4.1][RazMcKenzie1997]. -/
theorem sq_log_le_mul_eformulaDepth_stConnectivity_add {N : ℕ} {s t : Fin N} (hst : s ≠ t) :
    ((Nat.log 2 N ^ 2 : ℕ) : ℕ∞) ≤ 2 ^ 7 * eformulaDepth (stConnectivity s t) + 2 ^ 12 := by
  rcases le_or_gt (Nat.log 2 N) 64 with hL | hL
  · exact le_add_left <| by
      exact_mod_cast (Nat.pow_le_pow_left hL 2).trans (by norm_num : 64 ^ 2 ≤ 2 ^ 12)
  have : NeZero (edgeCount N) := ⟨(Fintype.card_pos_iff.2 ⟨edge hst⟩).ne'⟩
  rw [eformulaDepth_eq_ecomplexity]
  set k := Nat.log 2 N / 13
  have hN : 2 ^ (13 * k) ≤ N :=
    (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_log_le_self 2 s.pos.ne')
  have hsq : Nat.log 2 N ^ 2 ≤ 256 * k ^ 2 :=
    (Nat.pow_le_pow_left (show Nat.log 2 N ≤ 16 * k by omega) 2).trans_eq (by ring)
  cases hc : Protocol.ecomplexity ExceedsAt {x | stConnectivity s t x = true}
      {y | stConnectivity s t y = false} using ENat.recTopCoe with
  | top => simp
  | coe c =>
    obtain ⟨p, hp, hpc⟩ := Protocol.ecomplexity_le_iff.mp hc.le
    have h := three_mul_sq_le_depth hst (k := k) (by omega) hN hp
    exact_mod_cast (by omega : Nat.log 2 N ^ 2 ≤ 2 ^ 7 * c + 2 ^ 12)

/-- **Karchmer and Wigderson: monotone circuits for undirected st-connectivity need depth
`Ω(log² N)`** [KarchmerWigderson1990], the circuit form of
`sq_log_le_mul_eformulaDepth_stConnectivity_add`: for distinct vertices `s` and `t` of `Fin N`,
every circuit over the monotone basis (AND and OR of fan-in two, and constants) computing whether
`t` is reachable from `s` has depth `d` with `(log₂ N)² ≤ 2 ^ 7 d + 2 ^ 12`, counting AND and OR
gates. This is the form in which the source states the bound. -/
theorem sq_log_le_mul_depthWith_add_of_computes_stConnectivity {N : ℕ} {s t : Fin N} (hst : s ≠ t)
    {C : Circuit signature (edgeCount N) 1}
    (hC : C.Computes interpretation (single (stConnectivity s t))) :
    Nat.log 2 N ^ 2 ≤ 2 ^ 7 * C.depthWith binaryCost + 2 ^ 12 := by
  have h : eformulaDepth (stConnectivity s t) ≤ C.depthWith binaryCost :=
    (Formula.minDepthWith_le (hC.toFormula 0)).trans
      (by exact_mod_cast C.depthWith_toFormula_le 0 binaryCost)
  have hle : ((Nat.log 2 N ^ 2 : ℕ) : ℕ∞) ≤ 2 ^ 7 * (C.depthWith binaryCost : ℕ∞) + 2 ^ 12 :=
    (sq_log_le_mul_eformulaDepth_stConnectivity_add hst).trans (by gcongr)
  exact_mod_cast hle

/-- **Karchmer and Wigderson: monotone formulas for undirected st-connectivity have size
`N ^ Ω(log N)`** [Karchmer and Wigderson, Corollary 4.2][KarchmerWigderson1990]. For distinct
vertices `s` and `t` of `Fin N`, every monotone formula computing whether `t` is reachable from `s`
has at least `2 ^ ((log₂ N)² / 2 ^ 9 - 9)` input leaves, where `log₂` is rounded down, the division
and the subtraction are those of natural numbers, and constant leaves are not counted. As in the
source, it follows from the depth bound (`sq_log_le_mul_eformulaDepth_stConnectivity_add`) and the
balancing of monotone formulas (`eformulaDepth_le_four_mul_clog`). The constants are explicit and
not optimized, and the bound asks for no more than one leaf when `log₂ N < 72`. -/
theorem two_pow_le_leafSize_of_computes_stConnectivity {N : ℕ} {s t : Fin N} (hst : s ≠ t)
    {F : Formula signature (edgeCount N)}
    (hF : F.Computes interpretation (stConnectivity s t)) :
    2 ^ (Nat.log 2 N ^ 2 / 2 ^ 9 - 9) ≤ F.leafSize := by
  have h' : ((Nat.log 2 N ^ 2 : ℕ) : ℕ∞) ≤ 2 ^ 7 * (4 * (Nat.clog 2 F.leafSize : ℕ∞)) + 2 ^ 12 :=
    (sq_log_le_mul_eformulaDepth_stConnectivity_add hst).trans (by
      gcongr
      exact eformulaDepth_le_four_mul_clog hF)
  have h : Nat.log 2 N ^ 2 ≤ 2 ^ 7 * (4 * Nat.clog 2 F.leafSize) + 2 ^ 12 := by exact_mod_cast h'
  -- the function is not constant, so the formula has a leaf
  have hleaf : F.leafSize ≠ 0 := fun h₀ =>
    (by rwa [Ne, stConnectivity_eq_true, graph_ofGraph, SimpleGraph.reachable_bot] :
        stConnectivity s t (ofGraph ⊥) ≠ true)
      (((hF (ofGraph ⊥)).symm.trans (Formula.eval_eq_of_leafSize_eq_zero h₀ _ _ _)).trans
        ((hF (ofGraph ⊤)).trans (by
          rw [stConnectivity_eq_true, graph_ofGraph]
          exact SimpleGraph.Adj.reachable hst)))
  refine (Nat.pow_le_pow_right two_pos
    (show Nat.log 2 N ^ 2 / 2 ^ 9 - 9 ≤ Nat.clog 2 F.leafSize - 1 by omega)).trans ?_
  rcases (Nat.one_le_iff_ne_zero.2 hleaf).eq_or_lt with h₁ | h₁
  · simp [← h₁]
  · exact (Nat.pow_pred_clog_lt_self 2 h₁).le

end Cslib.Circuits.Monotone
