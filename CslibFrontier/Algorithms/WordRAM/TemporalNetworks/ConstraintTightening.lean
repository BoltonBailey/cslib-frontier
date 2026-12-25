/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.ConstraintTightening.Solve
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith

/-!
# Tightening a constraint, in time proportional to what changes

`IncrementalPathConsistency.tighten` restores partial path consistency after one entry of a network
on a chordal graph goes down. This file gives a fixed program for the word RAM that computes the
same entries. Its number of instructions is at most a constant times the number of arcs at the
vertices that it touches: the tail `a` of the new constraint, and the ends of the entries that
change.

## Main definitions

* `Instance`: a network with its graph and the new constraint, with its code and a bound for its
  words.
* `Instance.output`, `Instance.outputWords`: the result of `tighten`, and its code.
* `Instance.touched`: the vertex `a` and the ends of the entries that change.

## Main results

* `exists_tighten_program`: the program and its running time.
* `exists_tighten_program_min`: the time is at most a constant times the number of edges, and at
  most a constant times the number of touched vertices times the greatest degree.

## The algorithm

The program makes the visits of `IncrementalPathConsistency.localRun`. Each vertex has a list of
the arcs that lead to it from vertices visited in full. When a list gets its `k`-th arc, the arc is
also put on the stack `k`. The next vertex is found on the highest stack that is not empty, and
arcs to vertices that were visited in the meantime are thrown away. Only a full visit puts arcs on
lists and stacks, one for each of its arcs at most, so the full visits pay for all other work: the
visits that are dropped, and the steps from a stack to the next lower one. The workspace is not
cleared at the start, since the memory behind the input is zero, and the codes are chosen so that
zero stands for the initial values.

If several vertices have the most neighbors visited in full, the program takes the one that was
listed last, and `localRun` the first one in its input list. So the program follows `localRun` for a
certain order of the vertices. The result does not depend on this order.

## Relation to the source

These are the running times in Theorems 3 and 5 of [PlankenDeWeerdtYorkeSmith2010], in the form of
one bound that implies the others.

* **Theorem 3** says that the basic algorithm, which visits all vertices, takes time and space
  linear in the number of edges. Here the improved algorithm has this time bound. It gives the same
  result, and no program for the basic algorithm is given. Nothing is said about space.
* **Theorem 5** bounds the time of the improved algorithm by the number of edges, and by the number
  of ends of changed entries times the greatest degree. The sum of the degrees of the touched
  vertices is at most either bound, up to a factor of two.
* **The vertex `a`.** The source counts `a` among the ends of changed entries. If no entry changes,
  there are none, but `a` is still visited. Here `a` always counts as touched. If the network
  becomes inconsistent, it is the only touched vertex.
* **Initial values.** The source fills several arrays with an entry for every vertex, and does not
  discuss the time for this. It assumes that the graph is connected, so this fits into the first
  bound, but in general not into the second. Here the initial values cost nothing, since unused
  memory is zero in this machine model, and the graph need not be connected. The theorem is about
  one update, starting from memory that is zero behind the input. The program does not clear its
  workspace, so a second update in the same memory is not covered. The source resets its arrays in
  every call.
* **Output.** The new entries replace the old ones in memory, in the place where the input had them.
  So the output takes no time for entries that do not change.
* **Input.** The graph is given by its arcs, sorted by their tails, with the place in this list
  where each vertex starts. The two arcs of an edge have the numbers `2 k` and `2 k + 1`, so each
  is found from the other in constant time, and the new constraint is given by the number of its
  arc. To compute these numbers would take time linear in the size of the graph. That the graph is
  chordal and the network partially path-consistent are assumptions, as in the source, and are not
  tested.
* **Numbers.** Entries are integers or `⊤`, where the source has real numbers. Each entry takes one
  word, every instruction costs one, and the constant is not given.

## References

* [L. R. Planken, M. M. de Weerdt and N. Yorke-Smith, *Incrementally Solving STNs by Enforcing
  Partial Path Consistency*][PlankenDeWeerdtYorkeSmith2010], Section 3: Theorems 3 and 5
-/

public section

namespace Cslib.Algorithms.WordRAM.ConstraintTightening

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open IncrementalPathConsistency (tighten tightenLocal localRun)
open Cslib.ForMathlib.SimpleGraph (IsChordal IsPerfectEliminationOrder
  isPerfectEliminationOrder_iff_fin)
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top)
open EntryRemoval (HT Bd bd_top bd_zero)

/-- The graph whose edges join the tails of the arcs `j` and `back j`. -/
@[expose] def arcGraph {n m : ℕ} (tail : Fin (2 * m) → Fin n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ j, tail j = u ∧ tail (back j) = v
  symm := ⟨fun _ _ ⟨h, j, hu, hv⟩ => ⟨h.symm, back j, hv, by rwa [back_back]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n m : ℕ} (tail : Fin (2 * m) → Fin n) : DecidableRel (arcGraph tail).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- A partially path-consistent network with integers as entries on a chordal graph, and a new bound
for one of its arcs. The edge number `k` is the pair of the arcs `2 k` and `2 k + 1`, which go in
opposite directions. -/
structure Instance where
  /-- The number of vertices. -/
  n : ℕ
  /-- The number of edges. -/
  m : ℕ
  /-- The tail of an arc. -/
  tail : Fin (2 * m) → Fin n
  /-- No edge is a loop or listed twice. -/
  inj i j : tail i = tail j → tail (back i) = tail (back j) → i = j
  /-- The entries. -/
  net : Fin n → Fin n → WithTop ℤ
  /-- The graph is chordal. -/
  chordal : IsChordal (arcGraph tail)
  /-- The network is partially path-consistent. -/
  consistent : IsPartiallyPathConsistent (arcGraph tail) net
  /-- The arc with the new bound. -/
  arc : Fin (2 * m)
  /-- The new bound. -/
  bound : ℤ

namespace Instance
variable (I : Instance)

/-- The graph. -/
@[expose] def graph : SimpleGraph (Fin I.n) := arcGraph I.tail

instance : DecidableRel I.graph.Adj := inferInstanceAs (DecidableRel (arcGraph I.tail).Adj)

/-- The arcs from a vertex. -/
@[expose] def out (v : Fin I.n) : List (Fin (2 * I.m)) :=
  (List.finRange (2 * I.m)).filter fun j => I.tail j = v

/-- The number of arcs from the first `v` vertices. -/
@[expose] def offset (v : ℕ) : ℕ := (((List.finRange I.n).take v).flatMap I.out).length

/-- The graph as arrays. -/
@[expose] def arrays : Arrays I.n I.m where
  tail := I.tail
  out := I.out
  start v := I.offset v

/-- The network after the constraint was tightened, or `none` if it is inconsistent. -/
@[expose] def output : Option (Fin I.n → Fin I.n → WithTop ℤ) :=
  tighten I.graph (List.finRange I.n) I.net (I.tail I.arc) (I.tail (back I.arc)) I.bound

/-- The output words: `0` if the network is inconsistent, and otherwise `1` and the entries of all
arcs. -/
@[expose] def outputWords : List ℕ :=
  outWords I.arrays I.output

/-- The input words: the numbers of vertices and edges, the offsets of the vertices in the list of
arcs sorted by their tails, this list, the tails, the new bound, its arc, and the entries. -/
@[expose] def encode : List ℕ :=
  [I.n, I.m] ++ ((List.range (I.n + 1)).map I.offset ++
    (((List.finRange I.n).flatMap I.out).map Fin.val ++
      ((List.finRange (2 * I.m)).map (fun j => (I.tail j : ℕ)) ++
        ([encodeDist I.bound, I.arc] ++
          ((List.finRange (2 * I.m)).map (fun j => encodeDist (I.net (I.tail j) (I.tail (back j))))
            ++ [])))))

/-- The tail of the new constraint, and the ends of the entries that change. -/
@[expose] def touched : Finset (Fin I.n) :=
  {v | v = I.tail I.arc ∨ ∃ D ∈ I.output, ∃ y, D v y ≠ I.net v y ∨ D y v ≠ I.net y v}

/-- The largest absolute value of a finite entry or the new bound. -/
@[expose] def maxAbs : ℕ :=
  max I.bound.natAbs
    (Finset.univ.sup fun e : Fin I.n × Fin I.n => ((I.net e.1 e.2).untopD 0).natAbs)

/-- A bound for all words that the program uses. -/
@[expose] def wordBound : ℕ :=
  7 * I.n + 10 * I.m + 8 * ((2 * I.n + 1) * I.maxAbs) + 16

private theorem tail_ne (j : Fin (2 * I.m)) : I.tail j ≠ I.tail (back j) := fun h =>
  back_ne j (I.inj (back j) j h.symm (by rw [back_back]; exact h))

theorem graph_adj {u v : Fin I.n} : I.graph.Adj u v ↔ ∃ j, I.tail j = u ∧ I.tail (back j) = v :=
  ⟨And.right, fun ⟨j, hu, hv⟩ => ⟨fun e => I.tail_ne j (by rw [hu, hv, e]), j, hu, hv⟩⟩

private theorem rep : I.arrays.Rep I.graph where
  mem_out v j := by simp [arrays, out]
  simple v := by
    refine List.Nodup.map_on (fun i hi j hj h => ?_) ((List.nodup_finRange _).filter _)
    simp only [arrays, out, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hi hj
    exact I.inj i j (hi.trans hj.symm) h
  adj u v := I.graph_adj

private theorem length_out (v : Fin I.n) : (I.out v).length = I.graph.degree v := by
  have hnd : ((I.out v).map I.arrays.head).Nodup := I.rep.simple v
  rw [← List.length_map I.arrays.head, ← List.toFinset_card_of_nodup hnd,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp only [List.mem_toFinset, List.mem_map, SimpleGraph.mem_neighborFinset, graph_adj, out,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  rfl

private theorem length_arcs : ((List.finRange I.n).flatMap I.out).length = 2 * I.m := by
  have h₁ := I.rep.degSum_le (List.nodup_finRange I.n)
  have hnd : ((List.finRange I.n).flatMap I.out).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun v _ => (I.rep.simple v).of_map _,
      (List.nodup_finRange I.n).imp fun {u v} huv j hu hv => huv ?_⟩
    exact ((I.rep.mem_out u j).mp hu).symm.trans ((I.rep.mem_out v j).mp hv)
  refine le_antisymm (by simpa using hnd.length_le_card) ?_
  have := ((List.nodup_finRange (2 * I.m)).subperm (l₂ := (List.finRange I.n).flatMap I.out)
    fun j _ => by simp [out]).length_le
  simpa using this

theorem length_encode : I.encode.length = I.n + 6 * I.m + 5 := by
  simp only [encode, List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range, List.length_finRange, length_arcs]
  omega

private theorem offset_succ (v : Fin I.n) :
    I.offset (v + 1) = I.offset v + (I.out v).length := by
  simp [offset, List.take_succ_finRange v.isLt]

private theorem offset_le (v : ℕ) : I.offset v ≤ 2 * I.m := by
  rw [← I.length_arcs]
  conv_rhs => rw [← List.take_append_drop v (List.finRange I.n), List.flatMap_append,
    List.length_append]
  exact Nat.le_add_right _ _

private theorem getElem_arcs (v : Fin I.n) (i : ℕ) (hi : i < (I.out v).length) :
    ∃ h, ((List.finRange I.n).flatMap I.out)[I.offset v + i]'h = (I.out v)[i] := by
  have e : (List.finRange I.n).flatMap I.out =
      ((List.finRange I.n).take v).flatMap I.out ++
        (I.out v ++ ((List.finRange I.n).drop (v + 1)).flatMap I.out) := by
    conv_lhs => rw [← List.take_append_drop v (List.finRange I.n),
      List.drop_eq_getElem_cons (by simp), List.flatMap_append, List.flatMap_cons]
    simp
  have h : I.offset v + i < ((List.finRange I.n).flatMap I.out).length := by
    have := I.offset_succ v
    have := I.offset_le (v + 1)
    rw [length_arcs]
    omega
  refine ⟨h, ?_⟩
  simp only [e]
  rw [List.getElem_append_right (by simp [offset])]
  simp only [offset, Nat.add_sub_cancel_left]
  exact List.getElem_append_left hi

private theorem bd_net (i j : Fin I.n) : Bd I.maxAbs (I.net i j) := by
  rintro z hz
  have := (Finset.le_sup (f := fun e : Fin I.n × Fin I.n => ((I.net e.1 e.2).untopD 0).natAbs)
    (Finset.mem_univ (i, j))).trans (le_max_right I.bound.natAbs _)
  rw [hz] at this
  change z.natAbs ≤ I.maxAbs at this
  omega

private theorem bd_bound : Bd I.maxAbs (I.bound : WithTop ℤ) := by
  rw [EntryRemoval.bd_coe]
  have : I.bound.natAbs ≤ I.maxAbs := le_max_left _ _
  omega

private theorem code_le {v : WithTop ℤ} (h : Bd I.maxAbs v) : encodeDist v ≤ I.wordBound := by
  have h₁ := h.encode_le
  have h₂ : I.maxAbs ≤ (2 * I.n + 1) * I.maxAbs := Nat.le_mul_of_pos_left _ (by omega)
  unfold wordBound
  omega

/-- The input fits when `wordBound` does. -/
theorem inputFits_encode {w : ℕ} (hw : Fits w I.wordBound) : InputFits w I.encode := by
  have hn : I.n ≤ I.wordBound := by
    unfold wordBound
    omega
  have hm : 2 * I.m ≤ I.wordBound := by
    unfold wordBound
    omega
  refine ⟨hw.of_le (by rw [length_encode, wordBound]; omega), fun x hx => hw.of_le ?_⟩
  simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range, List.mem_finRange, true_and] at hx
  rcases hx with (rfl | rfl) | ⟨v, -, rfl⟩ | ⟨j, -, rfl⟩ | ⟨j, rfl⟩ | (rfl | rfl) | ⟨j, rfl⟩
  · exact hn
  · omega
  · exact (I.offset_le v).trans hm
  · exact j.isLt.le.trans hm
  · exact (I.tail j).isLt.le.trans hn
  · exact I.code_le I.bd_bound
  · exact I.arc.isLt.le.trans hm
  · exact I.code_le (I.bd_net _ _)

private theorem input {w : ℕ} (hw : Fits w I.wordBound) :
    Input w I.arrays I.net I.bound I.arc (Memory.State.init I.encode) := by
  have hlen := I.length_encode
  have hin := I.inputFits_encode hw
  have hfit : I.encode.length + 1 + Lay.size ⟨I.n, I.m⟩ ≤ I.wordBound := by
    rw [hlen, wordBound]
    wram_omega
  have hf : Fits w (I.encode.length + 1) := hw.of_le (by omega)
  have hfr : (Memory.State.init I.encode).frontier = I.encode.length + 1 := rfl
  have harcs := I.length_arcs
  -- the parts of the input
  let P₀ : List ℕ := [I.n, I.m]
  let P₁ := (List.range (I.n + 1)).map I.offset
  let P₂ := ((List.finRange I.n).flatMap I.out).map Fin.val
  let P₃ := (List.finRange (2 * I.m)).map fun j => (I.tail j : ℕ)
  let P₄ := [encodeDist (I.bound : WithTop ℤ), (I.arc : ℕ)]
  let P₅ := (List.finRange (2 * I.m)).map fun j => encodeDist (I.net (I.tail j) (I.tail (back j)))
  have l₀ : P₀.length = 2 := rfl
  have l₁ : P₁.length = I.n + 1 := by simp [P₁]
  have l₂ : P₂.length = 2 * I.m := by simp only [P₂, List.length_map, harcs]
  have l₃ : P₃.length = 2 * I.m := by simp [P₃]
  have l₄ : P₄.length = 2 := rfl
  have l₅ : P₅.length = 2 * I.m := by simp [P₅]
  have e : I.encode = P₀ ++ (P₁ ++ (P₂ ++ (P₃ ++ (P₄ ++ (P₅ ++ []))))) := rfl
  have cell := @Data.init_mem_slice 0 I.encode
  have hoff (v : ℕ) (hv : v < I.n + 1) :
      (Memory.State.init I.encode).mem (3 + v) = I.offset v :=
    (cell P₀ P₁ _ e (i := v) (by omega) (by omega)).trans (by simp [P₁])
  have hzero {a : ℕ} (ha : Lay.mark ⟨I.n, I.m⟩ ≤ a) :
      (Memory.State.init I.encode).mem a = 0 :=
    Data.init_mem_of_length_lt (r := 0) (by rw [hlen]; wram_omega)
  have htop : swapTop (encodeDist ⊤) = 0 := congrArg swapTop encodeDist_top
  have hcon (i : ℕ) (hi : i < 2) :
      (Memory.State.init I.encode).mem (Lay.bound ⟨I.n, I.m⟩ + i) = P₄[i] :=
    cell (P₀ ++ P₁ ++ P₂ ++ P₃) P₄ (P₅ ++ []) (by simp only [e, List.append_assoc]) hi (by
      simp only [List.length_append, l₀, l₁, l₂, l₃]; wram_omega)
  refine ⟨?_, hcon 0 (by omega), hcon 1 (by omega)⟩
  exact
  { fit := (Memory.wellFormed_init hin hf).mem_fits
    fits := hw.of_le (hfit.trans (by omega))
    fr := by
      dsimp only
      rw [hfr, hlen]
      wram_omega
    start v := hoff v (by omega)
    stop v := (hoff (v + 1) (by omega)).trans (I.offset_succ v)
    out_lt v i hi := by
      have := I.offset_succ v
      have := I.offset_le (v + 1)
      change I.offset v + i < _
      change i < (I.out v).length at hi
      omega
    out v i hi := by
      obtain ⟨h, e'⟩ := I.getElem_arcs v i hi
      refine (cell (P₀ ++ P₁) P₂ (P₃ ++ (P₄ ++ (P₅ ++ [])))
        (by simp only [e, List.append_assoc]) (i := I.offset v + i)
        (by rw [l₂, ← harcs]; exact h) (by
          simp only [List.length_append, l₀, l₁, arrays]; wram_omega)).trans ?_
      simp only [P₂, List.getElem_map, e']
      rfl
    tail j := (cell (P₀ ++ P₁ ++ P₂) P₃ (P₄ ++ (P₅ ++ []))
      (by simp only [e, List.append_assoc]) (i := j)
      (by rw [l₃]; exact j.isLt) (by
        simp only [List.length_append, l₀, l₁, l₂]; wram_omega)).trans (by simp [P₃, arrays])
    weight j := (cell (P₀ ++ P₁ ++ P₂ ++ P₃ ++ P₄) P₅ [] (by simp only [e, List.append_assoc])
      (i := j) (by rw [l₅]; exact j.isLt) (by
        simp only [List.length_append, l₀, l₁, l₂, l₃, l₄]; wram_omega)).trans (by
          simp only [P₅, List.getElem_map, List.getElem_finRange]; rfl)
    mark v := hzero (by wram_omega)
    cnt v := hzero (by wram_omega)
    toA v := (hzero (by wram_omega)).trans htop.symm
    fromB v := (hzero (by wram_omega)).trans htop.symm
    lst v := hzero (by wram_omega)
    stk k := hzero (by wram_omega) }

private theorem isChordal : IsChordal I.graph := I.chordal

private theorem isConsistent : IsPartiallyPathConsistent I.graph I.net := I.consistent

private theorem adj : I.graph.Adj (I.tail I.arc) (I.tail (back I.arc)) :=
  I.graph_adj.mpr ⟨I.arc, rfl, rfl⟩

/-- The order of the vertices does not matter. -/
private theorem tightenLocal_eq {vs : List (Fin I.n)} (hvs : ∀ v, v ∈ vs) :
    tightenLocal I.graph vs I.net (I.tail I.arc) (I.tail (back I.arc)) I.bound = I.output := by
  rw [IncrementalPathConsistency.tightenLocal_eq_tighten I.isChordal I.isConsistent I.adj,
    output]
  obtain ⟨d, hd, hdD⟩ := I.isConsistent.exists_isShortestDistanceMatrix I.isChordal
  by_cases hc : 0 ≤ (I.bound : WithTop ℤ) + I.net (I.tail (back I.arc)) (I.tail I.arc)
  · rw [IncrementalPathConsistency.tighten_eq_some I.isChordal I.isConsistent hd hc I.adj hvs,
      IncrementalPathConsistency.tighten_eq_some I.isChordal I.isConsistent hd hc I.adj
        (List.mem_finRange ·)]
  · rw [tighten, tighten, ite_eq_left (not_le.mp hc), ite_eq_left (not_le.mp hc)]

/-- The vertices visited in full are the touched ones. -/
private theorem degSum_eq {vs : List (Fin I.n)} (hvs : ∀ v, v ∈ vs) (h : I.output ≠ none) :
    I.arrays.degSum
      (localRun I.graph vs I.net (I.tail I.arc) (I.tail (back I.arc)) I.bound).2 =
        ∑ v ∈ I.touched, I.graph.degree v := by
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.mp h
  have hmem := IncrementalPathConsistency.mem_localRun_iff ((I.tightenLocal_eq hvs).trans hD)
  have hnd := IncrementalPathConsistency.nodup_localRun (Γ := I.graph) vs I.net (I.tail I.arc)
    (I.tail (back I.arc)) I.bound
  have : I.touched = (localRun I.graph vs I.net (I.tail I.arc) (I.tail (back I.arc))
      I.bound).2.toFinset := by
    ext v
    simp [touched, hmem, hD]
  rw [this, List.sum_toFinset _ hnd, Arrays.degSum]
  exact congrArg List.sum (List.map_congr_left fun v _ => I.length_out v)

private theorem one_le_sum : 1 ≤ ∑ v ∈ I.touched, I.graph.degree v :=
  ((SimpleGraph.degree_pos_iff_exists_adj _ _).mpr ⟨_, I.adj⟩).trans_le
    (Finset.single_le_sum (f := fun v => I.graph.degree v) (fun _ _ => Nat.zero_le _)
      (by simp [touched]))

/-- The touched vertices have at most `2 m` arcs. -/
theorem sum_degree_touched_le : ∑ v ∈ I.touched, I.graph.degree v ≤ 2 * I.m := by
  have := I.rep.degSum_le (I.touched.nodup_toList)
  simpa only [Arrays.degSum, arrays, length_out, Finset.sum_map_toList] using this

end Instance

/-- **Tightening a constraint in time proportional to the arcs at the touched vertices.** There is a
fixed word-RAM program, with a constant `C`, that computes the entries of `Instance.output`, or
finds that the network becomes inconsistent. Its number of instructions is at most `C` times the
sum of the degrees of the touched vertices, at every word width that fits `Instance.wordBound`. The
touched vertices are the tail of the new constraint and the ends of the entries that change. -/
theorem exists_tighten_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      prog.ComputesListInTime (fun _ (I : Instance) => I.encode)
        (fun I _ => C * ∑ v ∈ I.touched, I.graph.degree v)
        (fun I w => Fits w I.wordBound) Instance.outputWords := by
  obtain ⟨r, C, pc, prog, hnw, frontier, _, run⟩ :=
    realizes_tightenProg.exists_standard_basis_init_program_state_from_words 0
  refine ⟨r, 70 * C + 1, prog, hnw, fun I w hw hin => ?_⟩
  have hlen := I.length_encode
  have hI := I.input hw
  have hfr : (Memory.State.init I.encode).frontier = I.encode.length + 1 := rfl
  obtain ⟨hsafe, vs, hvs, hspec⟩ := tightenProg_triple (Γ := I.graph) (M := I.maxAbs) hI I.rep
    ⟨hw.of_le (by unfold Instance.wordBound; omega)⟩
    (hw.of_le (by rw [hfr, hlen, Instance.wordBound]; wram_omega)) I.bd_bound I.bd_net
  have hout := I.tightenLocal_eq hvs
  change HT _ _ _ (24 + 45 * if tightenLocal I.graph vs I.net (I.tail I.arc) (I.tail (back I.arc))
    I.bound = none then 0 else _) (fun r t => outputList t.mem r = outWords I.arrays (tightenLocal
    I.graph vs I.net (I.tail I.arc) (I.tail (back I.arc)) I.bound) ∧ Fits w (r + (outWords I.arrays
    (tightenLocal I.graph vs I.net (I.tail I.arc) (I.tail (back I.arc)) I.bound)).length)) at hspec
  rw [hout] at hspec
  have hlayout : ∀ j : Fin 2, I.encode.getD j.val 0 = WordEncoding.encode (I.n, I.m) j := by
    rintro ⟨_ | _ | _, h⟩
    · rfl
    · rfl
    · omega
  obtain ⟨y, t, hr, hhalt, hm, _, hcost⟩ :=
    run w (I.n, I.m) I.encode hlayout (show 2 ≤ I.encode.length by omega) (hw.of_le (by
      rw [hlen, Instance.wordBound]; omega)) hin hsafe hspec.validHistory
  have hymem : y.mem = ((Memory.spec w).clientState (Memory.State.init I.encode)
      (tightenProg (I.n, I.m))).mem := congrArg Memory.State.mem hm
  refine ⟨t + 1, ⟨⟨pc, y⟩, t, _, hr, hhalt, hymem ▸ hspec.post.1, hspec.post.2, rfl⟩, ?_⟩
  have hmc := (framedTriple_iff_realization.mp hspec).2.1
  have hpos := I.one_le_sum
  have hle : (if I.output = none then 0 else I.arrays.degSum (localRun I.graph vs I.net
      (I.tail I.arc) (I.tail (back I.arc)) I.bound).2) ≤ ∑ v ∈ I.touched, I.graph.degree v := by
    split_ifs with h
    exacts [Nat.zero_le _, (I.degSum_eq hvs h).le]
  have hle' := Nat.mul_le_mul_left 45 hle
  have hpoly : memoryCost (tightenProg (I.n, I.m)) (Memory.State.init I.encode) + 0 + 1 ≤
      70 * ∑ v ∈ I.touched, I.graph.degree v := by
    refine (Nat.succ_le_succ (hmc.trans (Nat.add_le_add_left hle' 24))).trans ?_
    omega
  have hmul := Nat.mul_le_mul_left C hpoly
  rw [← mul_assoc, mul_comm C] at hmul
  linarith only [hcost, hmul, hpos]

/-- **Both bounds of the source** (compare [PlankenDeWeerdtYorkeSmith2010], Theorem 5): the number
of instructions is at most a constant times the number of edges, and at most the same constant times
the number of touched vertices times the greatest degree. -/
theorem exists_tighten_program_min :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      prog.ComputesListInTime (fun _ (I : Instance) => I.encode)
        (fun I _ => C * min I.m (I.touched.card * I.graph.maxDegree))
        (fun I w => Fits w I.wordBound) Instance.outputWords := by
  obtain ⟨r, C, prog, hnw, h⟩ := exists_tighten_program
  refine ⟨r, 2 * C, prog, hnw, h.mono (fun I _ => ?_) fun _ _ h => h⟩
  have h₁ := I.sum_degree_touched_le
  have h₂ : ∑ v ∈ I.touched, I.graph.degree v ≤ I.touched.card * I.graph.maxDegree := by
    simpa using Finset.sum_le_card_nsmul I.touched _ _ fun v _ => I.graph.degree_le_maxDegree v
  rw [mul_comm 2 C, mul_assoc]
  exact Nat.mul_le_mul_left C (by omega)

/-! ### Examples -/

/-- The arcs of the complete graph on three vertices. -/
private def triangleTail : Fin (2 * 3) → Fin 3 := ![0, 1, 0, 2, 1, 2]

/-- The entries of the example. -/
private def triangleNet (i j : Fin 3) : WithTop ℤ := if i = j then 0 else 5

private theorem triangle_chordal : IsChordal (arcGraph triangleTail) :=
  IsPerfectEliminationOrder.isChordal (σ := [0, 1, 2])
    (isPerfectEliminationOrder_iff_fin.mpr (by decide +kernel)) (by decide)

private theorem triangle_consistent :
    IsPartiallyPathConsistent (arcGraph triangleTail) triangleNet := by
  constructor <;> decide +kernel

/-- The complete graph on three vertices with all entries `5`, and the new bound `c` for the arc
from `0` to `1`. -/
private def triangle (c : ℤ) : Instance where
  n := 3
  m := 3
  tail := triangleTail
  inj := by decide +kernel
  net := triangleNet
  chordal := triangle_chordal
  consistent := triangle_consistent
  arc := 0
  bound := c

/-- The bound `-4` lowers entries at all vertices. The numbers have the codes `9` for `-4`, `2` for
`1` and `10` for `5`. -/
private example : (triangle (-4)).outputWords = [1, 9, 10, 2, 10, 10, 2] ∧
    (triangle (-4)).touched = Finset.univ := by decide +kernel

/-- If the bound stays the same, only the tail of the constraint is touched. -/
private example : (triangle 5).touched = {(0 : Fin 3)} := by decide +kernel

/-- A bound above the old one changes nothing. -/
private example : (triangle 7).outputWords = (triangle 5).outputWords := by decide +kernel

/-- The bound `-6` makes the network inconsistent, and the output is one word. -/
private example : (triangle (-6)).outputWords = [0] ∧ (triangle (-6)).touched = {(0 : Fin 3)} := by
  decide +kernel

/-- The input has `n + 6 m + 5` words. -/
private example : (triangle 5).encode.length = 26 := by decide +kernel

end Cslib.Algorithms.WordRAM.ConstraintTightening
