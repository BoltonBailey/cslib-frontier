/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.DepthHierarchy
public import CslibFrontier.Computability.Circuit.Monotone.Unbounded
public import CslibFrontier.Computability.Circuit.STConnectivity
import CslibFrontier.Computability.Circuit.Monotone.STConnectivity
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Circuit.Unfolding
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Monotone circuits for undirected st-connectivity, and monotone `NC¹ ≠` monotone `AC¹`

Repeated squaring of the adjacency matrix: `v` is within `2 ^ (k + 1)` steps of `u` exactly when
some `w` is within `2 ^ k` steps of `u` and within `2 ^ k` steps of `v`. So `d = ⌈log₂ N⌉` rounds
decide undirected st-connectivity on `N` vertices, and each round is a disjunction of `N`
conjunctions for each pair of vertices.

* With gates of fan-in two, the disjunction over `w` is a balanced tree. This gives monotone
  circuits of polynomial size and depth `d (d + 1) + 1`
  (`Monotone.exists_computes_stConnectivity`), and so monotone formulas of that depth
  (`Monotone.eformulaDepth_stConnectivity_le`). The order `log² N` of this depth is that of the
  lower bound of [Karchmer and Wigderson][KarchmerWigderson1990]
  (`Monotone.sq_log_le_mul_eformulaDepth_stConnectivity_add`).
* With gates of unbounded fan-in, circuits of polynomial size and depth `2 d + 1` do it
  (`Monotone.exists_unbounded_computes_stConnectivity`).

So the language of st-connectivity is in monotone `NC²` and in monotone `AC¹` and, by the lower
bound, not in monotone `NC¹`. Hence **monotone `NC¹` is strictly contained in monotone `AC¹`**
(`Monotone.MonotoneNC_one_ssubset_MonotoneAC_one`). The classes are nonuniform.

The introduction of [Karchmer and Wigderson][KarchmerWigderson1990] (p. 256) says that
st-connectivity has monotone circuits of size `O(N² log N)` and depth `O(log² N)`, and draws this
separation; their Section 4.1 describes the protocol that powers the adjacency matrix. The depth
here is of that order. The size bound is not proved here: these circuits have `O(N³ log N)` gates.

## Main definitions

* `Cslib.Circuits.Monotone.stConnectivityLanguage`: st-connectivity on adjacency bits as a
  language, one slice for each number of vertices. This is the input representation of the monotone
  lower bound. `Cslib.Complexity.STCON` is the directed problem on encoded instances, used for
  uniform space classes.

## Main results

* `Cslib.Circuits.Monotone.exists_computes_stConnectivity`: monotone circuits of fan-in two,
  polynomial size and depth `O(log² N)`.
* `Cslib.Circuits.Monotone.eformulaDepth_stConnectivity_le`: monotone formula depth `O(log² N)`.
* `Cslib.Circuits.Monotone.exists_unbounded_computes_stConnectivity`: monotone circuits of
  unbounded fan-in, polynomial size and depth `O(log N)`.
* `Cslib.Circuits.Monotone.stConnectivityLanguage_mem_MonotoneNC_two`,
  `Cslib.Circuits.Monotone.stConnectivityLanguage_mem_MonotoneAC_one`,
  `Cslib.Circuits.Monotone.stConnectivityLanguage_notMem_MonotoneNC_one`: where the language lies.
* `Cslib.Circuits.Monotone.MonotoneNC_one_ssubset_MonotoneAC_one`: the separation.

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.BitString Cslib.BitString.Graph

variable {N : ℕ}

/-! ### Distances and middle vertices -/

/-- `v` is within `2 L` steps of `u` exactly when some vertex is within `L` steps of both. -/
private theorem edist_le_two_mul_iff {G : SimpleGraph (Fin N)} {L : ℕ} {u v : Fin N} :
    G.edist u v ≤ (2 * L : ℕ) ↔ ∃ w, G.edist u w ≤ L ∧ G.edist w v ≤ L := by
  refine ⟨fun h => ?_, fun ⟨w, h₁, h₂⟩ => by
    rw [two_mul, Nat.cast_add]
    exact SimpleGraph.edist_triangle.trans (add_le_add h₁ h₂)⟩
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
  rw [← hp, Nat.cast_le] at h
  exact ⟨p.getVert L,
    (SimpleGraph.edist_le (p.take L)).trans
      (by rw [SimpleGraph.Walk.take_length]; exact_mod_cast min_le_left _ _),
    (SimpleGraph.edist_le (p.drop L)).trans
      (by rw [SimpleGraph.Walk.drop_length]; exact_mod_cast (by omega : p.length - L ≤ L))⟩

/-- With at least as many steps as vertices, being within the bound is being reachable. -/
private theorem edist_le_iff_reachable {G : SimpleGraph (Fin N)} {L : ℕ} (hL : N ≤ L)
    {u v : Fin N} : G.edist u v ≤ L ↔ G.Reachable u v :=
  ⟨fun h => SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h),
    fun h => by
      obtain ⟨p, hp⟩ := h.exists_isPath
      have := hp.length_lt
      rw [Fintype.card_fin] at this
      exact (SimpleGraph.edist_le p).trans (by exact_mod_cast (by omega : p.length ≤ L))⟩

/-! ### Repeated squaring -/

/-- Circuits that decide "within one step" and square the relation decide st-connectivity: the
wire `finProdFinEquiv (u, v)` carries the pair `(u, v)`. -/
private theorem exists_computes_of_squaring {σ : Signature} {I : Interpretation σ Bool}
    {init : Circuit σ (edgeCount N) (N * N)} {step : Circuit σ (N * N) (N * N)}
    (hinit : ∀ x u v, init.eval I x (finProdFinEquiv (u, v)) = true ↔ (graph x).edist u v ≤ 1)
    (hstep : ∀ y u v, step.eval I y (finProdFinEquiv (u, v)) = true ↔
      ∃ w, y (finProdFinEquiv (u, w)) = true ∧ y (finProdFinEquiv (w, v)) = true)
    (s t : Fin N) :
    ∃ C : Circuit σ (edgeCount N) 1, C.Computes I (single (stConnectivity s t)) ∧
      C.depth ≤ Nat.clog 2 N * step.depth + init.depth ∧
      C.size = init.size + Nat.clog 2 N * step.size := by
  have hiter (x : BitString (edgeCount N)) (k : ℕ) : ∀ u v,
      (step.eval I)^[k] (init.eval I x) (finProdFinEquiv (u, v)) = true ↔
        (graph x).edist u v ≤ (2 ^ k : ℕ) := by
    induction k with
    | zero => simpa using hinit x
    | succ k ih =>
      intro u v
      rw [Function.iterate_succ_apply', pow_succ', edist_le_two_mul_iff, hstep]
      exact exists_congr fun w => and_congr (ih u w) (ih w v)
  refine ⟨(Circuit.wiring σ fun _ => finProdFinEquiv (s, t)).comp
    ((step.iterate (Nat.clog 2 N)).comp init), fun x => funext fun o => ?_, ?_, ?_⟩
  · rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_iterate, Circuit.eval_wiring,
      single_apply, Bool.eq_iff_iff, Function.comp_apply, hiter,
      edist_le_iff_reachable (Nat.le_pow_clog one_lt_two N), stConnectivity_eq_true]
  · circuit_bound
  · simp only [Circuit.size_comp, Circuit.size_wiring, Circuit.size_iterate, Nat.add_zero]

/-! ### Fan-in two -/

/-- The wire of the pair `p` in the first layer: whether its vertices are equal or adjacent. -/
private noncomputable def initGate (p : Fin N × Fin N) : Circuit signature (edgeCount N) 1 :=
  if h : p.1 = p.2 then Circuit.oneGate (Op.const true) Fin.elim0
  else Circuit.wiring _ fun _ => edgeEquiv N (edge h)

/-- The first layer, one wire for each pair of vertices. -/
private noncomputable def initCircuit (N : ℕ) : Circuit signature (edgeCount N) (N * N) :=
  Circuit.pi fun i => initGate (finProdFinEquiv.symm i)

/-- The squaring step for the pair `p`: the disjunction over `w`, as a balanced tree, of the
conjunction of the wires `(p.1, w)` and `(w, p.2)`. -/
private def stepFormula (p : Fin N × Fin N) : Formula signature (N * N) :=
  Formula.balanced Op.or rfl (const false) <| (List.finRange N).map fun w =>
    and (.input (finProdFinEquiv (p.1, w))) (.input (finProdFinEquiv (w, p.2)))

/-- One squaring step. -/
private def stepCircuit (N : ℕ) : Circuit signature (N * N) (N * N) :=
  Circuit.pi fun i => (stepFormula (finProdFinEquiv.symm i)).toCircuit

private theorem eval_initCircuit (x : BitString (edgeCount N)) (u v : Fin N) :
    (initCircuit N).eval interpretation x (finProdFinEquiv (u, v)) = true ↔
      (graph x).edist u v ≤ 1 := by
  simp only [initCircuit, Circuit.eval_pi, Equiv.symm_apply_apply,
    SimpleGraph.edist_le_one_iff_adj_or_eq, initGate]
  split_ifs with h
  · simp [h]
  · simp [h, graph_adj h]

private theorem eval_stepFormula (y : BitString (N * N)) (p : Fin N × Fin N) :
    (stepFormula p).eval interpretation y = true ↔
      ∃ w, y (finProdFinEquiv (p.1, w)) = true ∧ y (finProdFinEquiv (w, p.2)) = true := by
  have hor (l : List (Formula signature (N * N))) :
      (Formula.balanced Op.or rfl (const false) l).eval interpretation y =
        l.any fun F => F.eval interpretation y := by
    rw [Formula.eval_balanced]
    change l.balancedFold (· || ·) false _ = _
    rw [List.balancedFold_eq_foldr]
    induction l <;> simp_all
  rw [stepFormula, hor]
  simp

private theorem eval_stepCircuit (y : Fin (N * N) → Bool) (u v : Fin N) :
    (stepCircuit N).eval interpretation y (finProdFinEquiv (u, v)) = true ↔
      ∃ w, y (finProdFinEquiv (u, w)) = true ∧ y (finProdFinEquiv (w, v)) = true := by
  simp only [stepCircuit, Circuit.eval_pi, Equiv.symm_apply_apply, Formula.eval_toCircuit,
    eval_stepFormula]

private theorem depth_initCircuit_le : (initCircuit N).depth ≤ 1 :=
  Circuit.depth_pi_le _ fun _ => by
    unfold initGate
    split <;> simp

private theorem size_initCircuit_le : (initCircuit N).size ≤ N * N := by
  rw [initCircuit, Circuit.size_pi]
  refine (Finset.sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans_eq (by simp)
  unfold initGate
  split <;> simp

private theorem depth_stepCircuit_le : (stepCircuit N).depth ≤ Nat.clog 2 N + 1 :=
  Circuit.depth_pi_le _ fun _ => by
    refine (Formula.depth_toCircuit_le _).trans ?_
    rw [← Formula.depthWith_one, stepFormula, Nat.add_comm]
    refine (Formula.depthWith_balanced_le (d := 1) _ ?_ (by simp)).trans (by simp)
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index]
    rintro _ _ rfl
    simp

private theorem size_stepFormula_le (p : Fin N × Fin N) : (stepFormula p).size ≤ 2 * N := by
  have := Formula.size_balanced_add_one (op := Op.or) (hop := rfl) (const false)
    (l := (List.finRange N).map fun w =>
      and (.input (finProdFinEquiv (p.1, w))) (.input (finProdFinEquiv (w, p.2))))
    (by simpa using List.ne_nil_of_mem (List.mem_finRange p.1))
  have hleaf (a b : Fin (N * N)) : (and (.input a) (.input b) : Formula signature _).size = 1 := rfl
  simp only [List.map_map, Function.comp_def, hleaf, List.map_const', List.sum_replicate,
    List.length_map, List.length_finRange, smul_eq_mul, mul_one] at this
  rw [stepFormula]
  omega

private theorem size_stepCircuit_le : (stepCircuit N).size ≤ N * N * (2 * N) := by
  rw [stepCircuit, Circuit.size_pi]
  exact (Finset.sum_le_sum (g := fun _ => 2 * N) fun _ _ =>
    (Formula.size_toCircuit _).trans_le (size_stepFormula_le _)).trans_eq (by simp)

/-- **Undirected st-connectivity has monotone circuits of polynomial size and depth
`O(log² N)`**: with `d = ⌈log₂ N⌉`, of AND and OR gates of fan-in two and constants, with depth at
most `d (d + 1) + 1` and at most `N² + 2 d N³` gates. -/
theorem exists_computes_stConnectivity (s t : Fin N) :
    ∃ C : Circuit signature (edgeCount N) 1,
      C.Computes interpretation (single (stConnectivity s t)) ∧
        C.depth ≤ Nat.clog 2 N * (Nat.clog 2 N + 1) + 1 ∧
        C.size ≤ N ^ 2 + Nat.clog 2 N * (2 * N ^ 3) := by
  obtain ⟨C, hC, hdepth, hsize⟩ :=
    exists_computes_of_squaring eval_initCircuit eval_stepCircuit s t
  exact ⟨C, hC, hdepth.trans (Nat.add_le_add (Nat.mul_le_mul_left _ depth_stepCircuit_le)
      depth_initCircuit_le),
    hsize.trans_le (Nat.add_le_add (size_initCircuit_le.trans_eq (sq N).symm)
      (Nat.mul_le_mul_left _ (size_stepCircuit_le.trans_eq (by ring))))⟩

/-- **Undirected st-connectivity has monotone formulas of depth `O(log² N)`**: with
`d = ⌈log₂ N⌉`, of depth at most `d (d + 1) + 1`, counting AND and OR gates of fan-in two with
constants free. -/
theorem eformulaDepth_stConnectivity_le (s t : Fin N) :
    eformulaDepth (stConnectivity s t) ≤ (Nat.clog 2 N * (Nat.clog 2 N + 1) + 1 : ℕ) := by
  obtain ⟨C, hC, hdepth, -⟩ := exists_computes_stConnectivity s t
  refine (Formula.minDepthWith_le (hC.toFormula 0)).trans (Nat.cast_le.2 ?_)
  exact (C.depthWith_toFormula_le 0 binaryCost).trans
    ((Circuit.depthWith_le_depth (fun op => by cases op <;> simp [binaryCost]) C).trans hdepth)

/-! ### Unbounded fan-in -/

/-- One squaring step with a single disjunction of unbounded fan-in. -/
private def unboundedStepCircuit (N : ℕ) : Circuit Unbounded.signature (N * N) (N * N) :=
  Circuit.pi fun i =>
    (Circuit.oneGate (Unbounded.Op.or N) id).comp <| Circuit.pi fun w =>
      Circuit.oneGate (Unbounded.Op.and 2)
        ![finProdFinEquiv ((finProdFinEquiv.symm i).1, w),
          finProdFinEquiv (w, (finProdFinEquiv.symm i).2)]

private theorem eval_unboundedStepCircuit (y : Fin (N * N) → Bool) (u v : Fin N) :
    (unboundedStepCircuit N).eval Unbounded.interpretation y (finProdFinEquiv (u, v)) = true ↔
      ∃ w, y (finProdFinEquiv (u, w)) = true ∧ y (finProdFinEquiv (w, v)) = true := by
  simp only [unboundedStepCircuit, Circuit.eval_pi, Equiv.symm_apply_apply, Circuit.eval_comp,
    Circuit.eval_oneGate, Unbounded.interpretation_or, Unbounded.interpretation_and, id_eq,
    decide_eq_true_eq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

/-- **Undirected st-connectivity has monotone circuits of unbounded fan-in, polynomial size and
depth `O(log N)`**: with `d = ⌈log₂ N⌉`, of depth at most `2 d + 1` and at most
`N² + d N² (N + 1)` gates. -/
theorem exists_unbounded_computes_stConnectivity (s t : Fin N) :
    ∃ C : Circuit Unbounded.signature (edgeCount N) 1,
      C.Computes Unbounded.interpretation (single (stConnectivity s t)) ∧
        C.depth ≤ 2 * Nat.clog 2 N + 1 ∧
        C.size ≤ N ^ 2 + Nat.clog 2 N * (N ^ 2 * (N + 1)) := by
  have hstep : (unboundedStepCircuit N).depth ≤ 2 := by
    circuit_bound [unboundedStepCircuit]
  have hsize : (unboundedStepCircuit N).size = N ^ 2 * (N + 1) := by
    simp [unboundedStepCircuit, Circuit.size_pi, Circuit.size_comp, Unbounded.Op.arity, sq]
  obtain ⟨C, hC, hCd, hCs⟩ := exists_computes_of_squaring
    (init := (initCircuit N).mapOp Unbounded.ofBinary) (I := Unbounded.interpretation)
    (fun x u v => by
      rw [Circuit.eval_mapOp (I := interpretation)]
      exact eval_initCircuit x u v)
    eval_unboundedStepCircuit s t
  rw [Circuit.depth_mapOp] at hCd
  rw [Circuit.size_mapOp, hsize] at hCs
  refine ⟨C, hC, hCd.trans (Nat.add_le_add ?_ depth_initCircuit_le), ?_⟩
  · rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hstep
  · rw [hCs, sq N]
    exact Nat.add_le_add_right size_initCircuit_le _

/-! ### The language, and the separation of monotone `NC¹` and monotone `AC¹` -/

open Classical in
/-- Undirected st-connectivity as a language: the words of length `edgeCount N`, for some `N ≥ 2`,
that encode a graph on `N` vertices (one bit for each unordered pair) in which the second vertex is
reachable from the first. -/
noncomputable def stConnectivityLanguage : Language Bool :=
  Language.ofSlices fun n x =>
    if h : ∃ M, edgeCount (M + 2) = n then
      stConnectivity (0 : Fin (h.choose + 2)) 1 (x ∘ Fin.cast h.choose_spec)
    else false

/-- A vertex added to `n` brings `n` possible edges. -/
private theorem edgeCount_succ (n : ℕ) : edgeCount (n + 1) = n + edgeCount n := by
  rw [edgeCount_eq_choose, edgeCount_eq_choose, Nat.choose_succ_succ' n 1, Nat.choose_one_right]

private theorem strictMono_edgeCount_add_two : StrictMono fun M => edgeCount (M + 2) :=
  strictMono_nat_of_lt_succ fun M => by
    have := edgeCount_succ (M + 2)
    change edgeCount (M + 2) < edgeCount (M + 2 + 1)
    omega

/-- At length `edgeCount (M + 2)` the language is st-connectivity of the first two of `M + 2`
vertices. -/
theorem slice_stConnectivityLanguage (M : ℕ) :
    stConnectivityLanguage.slice (edgeCount (M + 2)) = stConnectivity (0 : Fin (M + 2)) 1 := by
  have hex : ∃ M', edgeCount (M' + 2) = edgeCount (M + 2) := ⟨M, rfl⟩
  have key (M' : ℕ) (h : edgeCount (M' + 2) = edgeCount (M + 2))
      (x : BitString (edgeCount (M + 2))) :
      stConnectivity (0 : Fin (M' + 2)) 1 (x ∘ Fin.cast h) =
        stConnectivity (0 : Fin (M + 2)) 1 x := by
    obtain rfl : M' = M := strictMono_edgeCount_add_two.injective h
    rfl
  rw [stConnectivityLanguage, Language.slice_ofSlices]
  funext x
  rw [dite_eq_left hex]
  exact key _ hex.choose_spec x

/-- At a length that is not `edgeCount (M + 2)` for any `M`, the language has no word. -/
theorem slice_stConnectivityLanguage_of_forall_ne {n : ℕ} (hn : ∀ M, edgeCount (M + 2) ≠ n) :
    stConnectivityLanguage.slice n = fun _ => false := by
  rw [stConnectivityLanguage, Language.slice_ofSlices]
  funext x
  rw [dite_eq_right (not_exists.2 hn)]

/-- Circuits for st-connectivity of polynomial size and depth `O((log N) ^ i)`, over a basis that
contains the monotone one, put the language in the corresponding depth class. -/
private theorem stConnectivityLanguage_mem_polylogDepth {σ : Signature}
    {I : Interpretation σ Bool} (φ : signature.Hom σ) [φ.Preserves interpretation I] {i c : ℕ}
    (h : ∀ (N : ℕ) (s t : Fin N), ∃ C : Circuit σ (edgeCount N) 1,
      C.Computes I (single (stConnectivity s t)) ∧
        C.depth ≤ c * (Nat.clog 2 N + 1) ^ i ∧ C.size ≤ 3 * N ^ 4) :
    stConnectivityLanguage ∈ Boolean.PolylogDepth I i := by
  refine Boolean.PolylogDepth.mem_iff.2 ⟨c * 2 ^ i + 1, fun n => 3 * (n + 2) ^ 4, by fun_prop,
    fun n => ?_⟩
  by_cases hn : ∃ M, edgeCount (M + 2) = n
  · obtain ⟨M, rfl⟩ := hn
    obtain ⟨C, hC, hdepth, hsize⟩ := h (M + 2) 0 1
    have hMn : M + 1 ≤ edgeCount (M + 2) := (edgeCount_succ (M + 1)).symm ▸ Nat.le_add_right _ _
    have hlog : Nat.clog 2 (M + 2) ≤ Nat.log 2 (edgeCount (M + 2)) + 1 :=
      Nat.clog_le_of_le_pow <| by
        have := Nat.lt_pow_succ_log_self one_lt_two (edgeCount (M + 2))
        omega
    refine ⟨C, by rwa [slice_stConnectivityLanguage], hdepth.trans <|
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
        (show _ ≤ 2 * (Nat.log 2 (edgeCount (M + 2)) + 1) by omega) i)).trans <|
      (Nat.mul_pow 2 _ i).symm ▸ (Nat.mul_assoc c _ _).symm ▸
        Nat.mul_le_mul_right _ (Nat.le_succ _),
      hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩
  · exact ⟨(Circuit.oneGate (Op.const false) Fin.elim0).mapOp φ, fun x => funext fun _ => by
        rw [Circuit.eval_mapOp (I := interpretation), Circuit.eval_oneGate, single_apply,
          slice_stConnectivityLanguage_of_forall_ne (not_exists.1 hn)]
        rfl,
      by rw [Circuit.depth_mapOp, Circuit.depth_oneGate]
         exact Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (Nat.succ_pos _)),
      by rw [Circuit.size_mapOp, Circuit.size_oneGate]
         exact Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos _))⟩

/-- **Undirected st-connectivity is in monotone `NC²`.** -/
theorem stConnectivityLanguage_mem_MonotoneNC_two : stConnectivityLanguage ∈ MonotoneNC 2 := by
  refine stConnectivityLanguage_mem_polylogDepth (Signature.Hom.id signature) (c := 1)
    fun N s t => ?_
  obtain ⟨C, hC, hdepth, hsize⟩ := exists_computes_stConnectivity s t
  have := Nat.pow_le_pow_right s.pos (show 2 ≤ 4 by omega)
  have := (Nat.mul_le_mul_right (2 * N ^ 3)
    (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)).trans_eq (by ring : N * (2 * N ^ 3) = 2 * N ^ 4)
  exact ⟨C, hC, hdepth.trans (by rw [one_mul, sq, Nat.add_mul, one_mul]; omega), by omega⟩

/-- **Undirected st-connectivity is in monotone `AC¹`.** -/
theorem stConnectivityLanguage_mem_MonotoneAC_one : stConnectivityLanguage ∈ MonotoneAC 1 := by
  refine stConnectivityLanguage_mem_polylogDepth Unbounded.ofBinary (c := 2) fun N s t => ?_
  obtain ⟨C, hC, hdepth, hsize⟩ := exists_unbounded_computes_stConnectivity s t
  have := Nat.pow_le_pow_right s.pos (show 2 ≤ 4 by omega)
  have := (Nat.mul_le_mul (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
    (Nat.mul_le_mul_left (N ^ 2) (show N + 1 ≤ 2 * N by have := s.pos; omega))).trans_eq
    (by ring : N * (N ^ 2 * (2 * N)) = 2 * N ^ 4)
  exact ⟨C, hC, hdepth.trans (by rw [pow_one]; omega), by omega⟩

/-- **Undirected st-connectivity is not in monotone `NC¹`**, by the `Ω(log² N)` depth lower bound
of [Karchmer and Wigderson][KarchmerWigderson1990]. -/
theorem stConnectivityLanguage_notMem_MonotoneNC_one :
    stConnectivityLanguage ∉ MonotoneNC 1 := by
  intro hmem
  obtain ⟨c, _, -, hC⟩ := Boolean.PolylogDepth.mem_iff.1 hmem
  set k := 2 ^ 13 * (c + 1)
  obtain ⟨M, hM⟩ : ∃ M, M + 2 = 2 ^ k :=
    ⟨2 ^ k - 2, Nat.sub_add_cancel (Nat.le_self_pow (by omega) 2)⟩
  obtain ⟨C, hCc, hdepth, -⟩ := hC (edgeCount (M + 2))
  rw [slice_stConnectivityLanguage] at hCc
  have hlower := sq_log_le_mul_depthWith_add_of_computes_stConnectivity
    (s := (0 : Fin (M + 2))) (t := 1) (by simp) hCc
  have hbinary :=
    Circuit.depthWith_le_depth (cost := binaryCost) (fun op => by cases op <;> simp [binaryCost]) C
  have hlog : Nat.log 2 (edgeCount (M + 2)) ≤ 2 * k :=
    (Nat.log_mono_right (b := 2) (by
      rw [edgeCount_eq_choose, Nat.mul_comm, pow_mul, ← hM]
      exact Nat.choose_le_pow _ _)).trans_eq (Nat.log_pow one_lt_two _)
  rw [show Nat.log 2 (M + 2) = k by rw [hM, Nat.log_pow one_lt_two]] at hlower
  simp only [pow_one] at hdepth
  have hbound : C.depth ≤ c * (2 * k + 1) := hdepth.trans (Nat.mul_le_mul_left _ (by omega))
  have hk2 : k ^ 2 ≤ 2 ^ 7 * (c * (2 * k + 1)) + 2 ^ 12 := by omega
  nlinarith [show k = 2 ^ 13 * (c + 1) from rfl]

/-- Monotone `NCⁱ ⊆` monotone `ACⁱ`. -/
theorem MonotoneNC_subset_MonotoneAC (i : ℕ) : MonotoneNC i ⊆ MonotoneAC i :=
  Boolean.PolylogDepth.mono Unbounded.ofBinary

/-- **Monotone `NC¹` is strictly contained in monotone `AC¹`**, both nonuniform: undirected
st-connectivity separates them, by the lower bound of
[Karchmer and Wigderson][KarchmerWigderson1990] and repeated squaring. -/
theorem MonotoneNC_one_ssubset_MonotoneAC_one : MonotoneNC 1 ⊂ MonotoneAC 1 :=
  ⟨MonotoneNC_subset_MonotoneAC 1, fun h =>
    stConnectivityLanguage_notMem_MonotoneNC_one (h stConnectivityLanguage_mem_MonotoneAC_one)⟩

end Cslib.Circuits.Monotone
