/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
public import CslibFrontier.Computability.Complexity.Problems.LongPath
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.FineGrained.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Color coding: colorful paths

A path is *colorful* under a coloring of the vertices when its vertices have pairwise distinct
colors. Alon, Yuster and Zwick decide whether a graph with `k` colors has a colorful path on `k`
vertices by dynamic programming over the sets of colors [AlonYusterZwick1995, Lemma 3.1]
[CyganEtAl2015, Lemma 5.5]: for each set `S` of colors, list the vertices `v` at which some
colorful path with color set exactly `S` ends. Such a path is the single vertex `v` when
`S = {χ v}`, and otherwise extends a colorful path with color set `S \ {χ v}` ending at a neighbor
of `v`. Color coding then finds a path on `k` vertices with probability at least `e ^ (-k)` by
running this procedure on a uniformly random coloring.

`Cslib.Complexity.ColorfulPath` is the problem: an instance (`ColorfulPathInstance`) packages a
graph, a list of colors parallel to its vertex list (`Cslib.Complexity.colorOf`), and a target
`length` (`k`), encoded by `Cslib.Complexity.encColorfulPathInstance`. The question is whether
there is a path on `k` vertices with pairwise distinct colors less than `k`. The color sets are bit
masks `m < 2 ^ k`, and the table (`Cslib.Complexity.ColorCoding.table`) has one entry per mask in
increasing order, so that the entry at `m - 2 ^ χ v` precedes that at `m`.

*Resources.* The table on `N` masks is polynomial-time with `N` in unary
(`Cslib.Complexity.ColorCoding.computableInPolyTime_table`), so the decider runs in polynomial time
on the instance padded by `2 ^ min(n, k)`, with `n` the number of distinct vertices. Padding
(`Cslib.Complexity.DecidableInExpTime.of_computableInPolyTime_pad`) gives a multi-tape machine
within time `2 ^ (δ k)` times a polynomial in the encoded length, for some constant `δ`
(`Cslib.Complexity.ColorfulPath_decidableInExpTime`), so `ColorfulPath` is fixed-parameter
tractable in `k` (`Cslib.Complexity.ColorfulPath_mem_FPT`). The constant `δ` is not explicit: the
`2 ^ k` operations of the RAM analysis are not claimed for multi-tape machines.

## Main definitions

* `Cslib.Complexity.ColorfulPathInstance`: graph, color list, and target length `k`, encoded by
  `Cslib.Complexity.encColorfulPathInstance`.
* `Cslib.Complexity.ColorfulPath`: colorful paths on `k` vertices with colors less than `k`, the
  colors given by a list (`Cslib.Complexity.colorOf`).
* `Cslib.Complexity.ColorCoding.Reaches`: the colorful paths with a given color set and last
  vertex.
* `Cslib.Complexity.ColorCoding.table`: the dynamic programming table over color sets.
* `Cslib.Complexity.ColorCoding.TableInput`: graph, color list, and unary mask count `numSets`
  for `Cslib.Complexity.ColorCoding.computableInPolyTime_table`.
* `Cslib.Complexity.colorfulPathBool`: the decider.

## Main results

* `Cslib.Complexity.ColorCoding.reaches_iff`: the recurrence of the dynamic programming.
* `Cslib.Complexity.ColorCoding.mem_table_getD`: correctness of the table: the entry at a color
  set lists exactly the endpoints of colorful paths with that color set.
* `Cslib.Complexity.ColorCoding.exists_reaches_iff`: colorful paths with color set
  `{0, …, k - 1}` are the colorful paths on `k` vertices with colors less than `k`.
* `Cslib.Complexity.colorfulPathBool_eq_true_iff`: correctness of the decider.
* `Cslib.Complexity.ColorCoding.computableInPolyTime_table`: the table on `N` color sets is
  polynomial-time for `N` in unary.
* `Cslib.Complexity.ColorfulPath_decidableInExpTime`, `Cslib.Complexity.ColorfulPath_mem_FPT`:
  colorful k-Path in time `2 ^ O(k)` times a polynomial, and in `FPT`.

## References

* [N. Alon, R. Yuster, U. Zwick, *Color-coding*][AlonYusterZwick1995]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- An instance of `Cslib.Complexity.ColorfulPath`: a graph `graph`, a list of vertex
colors `colors` parallel to its vertex list (`Cslib.Complexity.colorOf`), and a target path length
`length`. -/
@[ext]
structure ColorfulPathInstance where
  /-- The input graph. -/
  graph : Graph
  /-- Vertex colors listed parallel to `graph.vertices` (`Cslib.Complexity.colorOf`). -/
  colors : List ℕ
  /-- The target number of vertices (and available colors). -/
  length : ℕ
deriving DecidableEq, Repr

/-- Binary encoding of `ColorfulPathInstance` as `(graph, (colors, length))`. -/
enc_structure encColorfulPathInstance : ColorfulPathInstance where
  graph : encGraph, colors : (encList encNat), length : encNat

/-- **Colorful k-Path** [CyganEtAl2015, Section 5.2]: the instances `⟨G, cs, k⟩` such that `G` has a
path on `k` vertices whose colors are pairwise distinct and less than `k`; colors are given by a
list parallel to the vertex list (`Cslib.Complexity.colorOf`). -/
@[expose]
def ColorfulPath : Set ColorfulPathInstance :=
  {x | ∃ p : List ℕ, x.graph.IsVertexPath p ∧ p.length = x.length ∧
    (p.map (colorOf x.graph x.colors)).Nodup ∧
      ∀ v ∈ p, colorOf x.graph x.colors v < x.length}

theorem mem_ColorfulPath_iff {G : Graph} {cs : List ℕ} {k : ℕ} :
    (⟨G, cs, k⟩ : ColorfulPathInstance) ∈ ColorfulPath ↔
      ∃ p : List ℕ, G.IsVertexPath p ∧ p.length = k ∧
        (p.map (colorOf G cs)).Nodup ∧ ∀ v ∈ p, colorOf G cs v < k :=
  Iff.rfl

namespace ColorCoding

variable (G : Graph) (χ : ℕ → ℕ)

/-- The color set `m`, read as a bit mask, is the set of colors of a colorful path of `G`
ending at `v`. -/
def Reaches (m v : ℕ) : Prop :=
  ∃ p : List ℕ, G.IsVertexPath (p ++ [v]) ∧ ((p ++ [v]).map χ).Nodup ∧
    ∀ c, m.testBit c = true ↔ c ∈ (p ++ [v]).map χ

/-- Unfolding `ColorCoding.Reaches` for external `module` clients. -/
theorem reaches_iff_exists {G : Graph} {χ : ℕ → ℕ} {m v : ℕ} :
    Reaches G χ m v ↔ ∃ p : List ℕ, G.IsVertexPath (p ++ [v]) ∧ ((p ++ [v]).map χ).Nodup ∧
      ∀ c, m.testBit c = true ↔ c ∈ (p ++ [v]).map χ :=
  Iff.rfl

/-- The entry of the dynamic programming table at the color set `m`, given the entries at
smaller color sets: the vertices `v` with `χ v ∈ m` such that `m = {χ v}`, or some neighbor of
`v` is in the entry at `m \ {χ v}`. -/
@[expose]
def entry (T : List (List ℕ)) (m : ℕ) : List ℕ :=
  G.distinctVertices.filter fun v => m.testBit (χ v) &&
    (m == 2 ^ χ v || (T.getD (m - 2 ^ χ v) []).any fun u => G.adjBool u v)

/-- The dynamic programming table on the color sets `0, …, N - 1`. -/
@[expose]
def table (N : ℕ) : List (List ℕ) :=
  (List.range N).foldl (fun T m => T ++ [entry G χ T m]) []

variable {G χ}

/-- **The recurrence of the dynamic programming** [CyganEtAl2015, Lemma 5.5]: a colorful path with
color set `m` ends at `v` exactly when `χ v ∈ m`, and either `m = {χ v}` or a colorful path with
color set `m \ {χ v}` ends at a neighbor of `v`. -/
theorem reaches_iff {m v : ℕ} :
    Reaches G χ m v ↔ v ∈ G.vertices ∧ m.testBit (χ v) = true ∧
      (m = 2 ^ χ v ∨ ∃ u, Reaches G χ (m - 2 ^ χ v) u ∧ G.toSimpleGraph.Adj u v) := by
  constructor
  · rintro ⟨p, hp, hnd, hm⟩
    have hbit : m.testBit (χ v) = true := (hm _).2 (by simp)
    refine ⟨hp.2.1 v (by simp), hbit, ?_⟩
    rcases List.eq_nil_or_concat' p with rfl | ⟨L, u, rfl⟩
    · exact .inl (Nat.eq_two_pow_of_testBit fun c => by simpa using hm c)
    · rw [List.map_append, List.nodup_append] at hnd
      have hch := List.isChain_append.1 hp.2.2
      have hva : χ v ∉ (L ++ [u]).map χ := fun h => hnd.2.2 _ h _ (by simp) rfl
      refine .inr ⟨u, ⟨L, ⟨(List.nodup_append.1 hp.1).1,
        fun x hx => hp.2.1 x (List.mem_append_left _ hx), hch.1⟩, hnd.1, fun c => ?_⟩,
        hch.2.2 u (by simp) v (by simp)⟩
      simp only [Nat.testBit_sub_two_pow hbit, Bool.and_eq_true, hm, decide_eq_true_iff,
        List.map_append, List.mem_append, List.map_singleton, List.mem_singleton]
      grind
  · rintro ⟨hv, hbit, rfl | ⟨u, ⟨p, hp, hnd, hm⟩, hadj⟩⟩
    · exact ⟨[], ⟨by simp, by simp [hv], by simp⟩, by simp,
        fun c => by simp [Nat.testBit_two_pow, eq_comm]⟩
    · have hva : χ v ∉ (p ++ [u]).map χ := fun h => by
        simpa [Nat.testBit_sub_two_pow hbit] using (hm (χ v)).2 h
      refine ⟨p ++ [u], ⟨List.nodup_append.2 ⟨hp.1, by simp, by grind [List.mem_map_of_mem]⟩,
        fun x hx => by grind [hp.2.1],
        List.isChain_append.2 ⟨hp.2.2, by simp, by simp [hadj]⟩⟩,
        List.map_append ▸ List.nodup_append.2 ⟨hnd, by simp, by grind⟩, fun c => ?_⟩
      rw [List.map_append, List.mem_append, ← hm c, Nat.testBit_sub_two_pow hbit,
        Bool.and_eq_true, decide_eq_true_iff, List.map_singleton, List.mem_singleton]
      by_cases hc : c = χ v <;> simp [hc, hbit]

theorem table_succ (N : ℕ) :
    table G χ (N + 1) = table G χ N ++ [entry G χ (table G χ N) N] := by
  simp only [table, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_table (N : ℕ) : (table G χ N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [table_succ, List.length_append, ih, List.length_singleton]

/-- **Correctness of the colorful-path table** [AlonYusterZwick1995, Lemma 3.1]
[CyganEtAl2015, Lemma 5.5]: below `N`, the entry at the color set `m` lists the vertices at
which some colorful path with color set `m` ends. -/
theorem mem_table_getD {N m v : ℕ} (hm : m < N) :
    v ∈ (table G χ N).getD m [] ↔ Reaches G χ m v := by
  induction N generalizing m v with
  | zero => omega
  | succ N ih =>
    rw [table_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [List.getD_append _ _ _ _ (by rwa [length_table])]
      exact ih hm
    · rw [List.getD_append_right _ _ _ _ (by rw [length_table]), length_table, Nat.sub_self,
        List.getD_cons_zero, entry, List.mem_filter, Graph.mem_distinctVertices,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, reaches_iff]
      refine and_congr_right fun _ => and_congr_right fun hbit => or_congr_right ?_
      exact exists_congr fun u =>
        and_congr (ih (Nat.sub_lt_self (Nat.two_pow_pos _) (Nat.ge_two_pow_of_testBit hbit)))
          (Graph.adjBool_eq_true_iff G u v)

/-- The colorful paths on `k` vertices with colors less than `k` are the colorful paths ending
anywhere with color set `{0, …, k - 1}`. -/
theorem exists_reaches_iff {k : ℕ} (hk : 0 < k) :
    (∃ v, Reaches G χ (2 ^ k - 1) v) ↔ ∃ p : List ℕ, G.IsVertexPath p ∧ p.length = k ∧
      (p.map χ).Nodup ∧ ∀ v ∈ p, χ v < k := by
  constructor
  · rintro ⟨v, p, hp, hnd, hm⟩
    have hfs : ((p ++ [v]).map χ).toFinset = Finset.range k := Finset.ext fun c => by
      simpa [Nat.testBit_two_pow_sub_one, or_comm] using (hm c).symm
    refine ⟨p ++ [v], hp, ?_, hnd, fun x hx => ?_⟩
    · rw [← List.length_map (f := χ), ← List.toFinset_card_of_nodup hnd, hfs, Finset.card_range]
    · simpa [← Finset.mem_range, ← hfs, or_comm] using List.mem_map_of_mem hx
  · rintro ⟨p, hp, hlen, hnd, hlt⟩
    rcases List.eq_nil_or_concat' p with rfl | ⟨L, v, rfl⟩
    · exact absurd hlen.symm hk.ne'
    have hfs : ((L ++ [v]).map χ).toFinset = Finset.range k := Finset.eq_of_subset_of_card_le
      (fun c hc => by simp only [List.mem_toFinset, List.mem_map, Finset.mem_range] at hc ⊢; grind)
      (by rw [Finset.card_range, List.toFinset_card_of_nodup hnd, List.length_map, hlen])
    exact ⟨v, L, hp, hnd, fun c => by
      simp [Nat.testBit_two_pow_sub_one, ← Finset.mem_range, ← hfs, or_comm]⟩

/-! ### Polynomial time on padded inputs -/

variable (G χ) in
/-- `Cslib.Complexity.ColorCoding.entry` with colors capped at `m`: the same entry
(`Cslib.Complexity.ColorCoding.entry_eq_entryCapped`), whose powers of two have length at most
`m + 1`. -/
private def entryCapped (T : List (List ℕ)) (m : ℕ) : List ℕ :=
  G.distinctVertices.filter fun v => m.testBit (min m (χ v)) &&
    (m == 2 ^ min m (χ v) || (T.getD (m - 2 ^ min m (χ v)) []).any fun u => G.adjBool u v)

private theorem entry_eq_entryCapped (T : List (List ℕ)) (m : ℕ) :
    entry G χ T m = entryCapped G χ T m := by
  refine List.filter_congr fun v _ => ?_
  rcases le_or_gt m (χ v) with h | h
  · have h₂ : m < 2 ^ χ v := Nat.lt_two_pow_self.trans_le (by gcongr)
    simp [min_eq_left h, Nat.testBit_lt_two_pow Nat.lt_two_pow_self, Nat.testBit_lt_two_pow h₂]
  · rw [min_eq_right h.le]

end ColorCoding

namespace ColorCoding

/-- Parameters for building the dynamic-programming table: the input graph, vertex color list
(`Cslib.Complexity.colorOf`), and unary bound `numSets` on color-set masks. -/
@[ext]
structure TableInput where
  /-- The input graph. -/
  graph : Graph
  /-- Vertex colors listed parallel to `graph.vertices` (`Cslib.Complexity.colorOf`). -/
  colors : List ℕ
  /-- Number of color-set masks to tabulate (encoded in unary). -/
  numSets : ℕ
deriving DecidableEq, Repr

/-- Encoding of `ColorCoding.TableInput` with `numSets` in unary (`encUnary`). -/
enc_structure encTableInput : TableInput where
  graph : encGraph, colors : (encList encNat), numSets : encUnary

/-- Binary encoding of dynamic-programming tables (`List (List ℕ)`): lists of vertex lists. -/
abbrev encTable : List (List ℕ) ↪ List Bool := encList (encList encNat)

/-- The input of a step of the table computation: the table parameters, the table so far, and
the color set in unary. -/
@[ext]
structure StepInput where
  /-- Table parameters (`graph`, `colors`, and unary `numSets`). -/
  input : TableInput
  /-- Dynamic-programming table rows accumulated for smaller color-set masks. -/
  table : List (List ℕ)
  /-- Current color-set mask (encoded in unary). -/
  mask : ℕ
deriving DecidableEq, Repr

/-- Encoding of `ColorCoding.StepInput` with `input` under `encTableInput`, `table` under
`encTable`, and `mask` in unary (`encUnary`). -/
enc_structure encStepInput : StepInput where
  input : encTableInput, table : encTable, mask : encUnary

end ColorCoding

section

open scoped ColorCoding

open ComputableInPolyTime in
private theorem computableInPolyTime_entryCapped :
    ComputableInPolyTime
      (fun q : ColorCoding.StepInput =>
        ColorCoding.entryCapped q.input.graph (colorOf q.input.graph q.input.colors) q.table
          q.mask)
      ColorCoding.encStepInput (encList encNat) := by
  let enc := encProd ColorCoding.encStepInput encNat
  have hmask : ComputableInPolyTime (fun q : ColorCoding.StepInput × ℕ => q.1.mask) enc encNat :=
    unary_to_binary.comp (by polytime)
  have _ := beq hmask (by polytime : ComputableInPolyTime (fun q : ColorCoding.StepInput × ℕ =>
      2 ^ min q.1.mask (colorOf q.1.input.graph q.1.input.colors q.2)) enc encNat)
  have _ : ComputableInPolyTime (fun q : ColorCoding.StepInput × ℕ =>
      q.1.table.getD (q.1.mask - 2 ^ min q.1.mask (colorOf q.1.input.graph q.1.input.colors q.2))
        []) enc (encList encNat) :=
    listGetD_binary (encA := encList encNat) [] (by polytime) (by polytime)
  polytime [ColorCoding.entryCapped]

open ComputableInPolyTime in
/-- The table on `N` color sets, for `N` in unary (`ColorCoding.TableInput`), is polynomial-time. -/
theorem ColorCoding.computableInPolyTime_table :
    ComputableInPolyTime
      (fun x : TableInput => table x.graph (colorOf x.graph x.colors) x.numSets)
      encTableInput encTable := by
  simp only [table, entry_eq_entryCapped]
  have hV : PolyBounded (fun x : TableInput => (encTableInput x).length)
      (fun x : TableInput => (encList encNat x.graph.distinctVertices).length) :=
    (by polytime : ComputableInPolyTime (fun x : TableInput => x.graph.distinctVertices)
      encTableInput (encList encNat)).polyBounded_length
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (const []) ⟨range.comp (by polytime), ?_, inferInstance, inferInstance⟩
    (growth := fun x => 2 * (encList encNat x.graph.distinctVertices).length + 1)
    ⟨by growth_poly, fun x T m _ => ?_⟩
  · have _ := computableInPolyTime_entryCapped.comp (by polytime : ComputableInPolyTime
      (fun q : (TableInput × List (List ℕ)) × ℕ => (⟨q.1.1, q.1.2, q.2⟩ : StepInput))
      (encProd (encProd encTableInput encTable) encUnary) encStepInput)
    polytime
  · simp only [encTable, encList_append, List.length_append, encList_cons, encList_nil,
      List.append_nil, length_delimit]
    have := length_encList_sublist encNat
      (l₁ := entryCapped x.graph (colorOf x.graph x.colors) T m) List.filter_sublist
    omega

/-- The padded test of the dynamic programming: whether the table on `numSets` color sets has a
nonempty entry at the color set `numSets - 1`. -/
@[expose]
def ColorCoding.lastEntryNonempty (x : TableInput) : Bool :=
  !((table x.graph (colorOf x.graph x.colors) x.numSets).getD (x.numSets - 1) []).isEmpty

/-- **The color-coding decider for colorful k-paths** [CyganEtAl2015, Lemma 5.5]: accept when
`k = 0`; otherwise check that `k` is at most the number `n` of distinct vertices, and that the table
on the color sets `0, …, 2 ^ k - 1` has a nonempty entry at `{0, …, k - 1}`. -/
@[expose]
def colorfulPathBool (x : ColorfulPathInstance) : Bool :=
  x.length == 0 || (decide (x.length ≤ x.graph.distinctVertices.length) &&
    ColorCoding.lastEntryNonempty
      ⟨x.graph, x.colors, 2 ^ min x.graph.distinctVertices.length x.length⟩)

theorem colorfulPathBool_eq_true_iff (x : ColorfulPathInstance) :
    colorfulPathBool x = true ↔ x ∈ ColorfulPath := by
  obtain ⟨G, cs, k⟩ := x
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact iff_of_true (by simp [colorfulPathBool]) ⟨[], by simp [Graph.IsVertexPath]⟩
  have hlt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos
  simp only [colorfulPathBool, beq_eq_false_iff_ne.2 hk.ne', Bool.false_or, Bool.and_eq_true,
    decide_eq_true_iff, ColorCoding.lastEntryNonempty, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  refine ⟨fun ⟨hkn, hne⟩ => ?_, fun hx => ?_⟩
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (by rwa [Nat.min_eq_right hkn] at hne)
    exact (ColorCoding.exists_reaches_iff hk).1 ⟨v, (ColorCoding.mem_table_getD hlt).1 hv⟩
  · have hkn : k ≤ G.distinctVertices.length := hx.elim fun _ h => h.2.1.symm.trans_le h.1.length_le
    obtain ⟨v, hv⟩ := (ColorCoding.exists_reaches_iff hk).2 hx
    exact ⟨hkn, by simpa only [Nat.min_eq_right hkn] using
      List.ne_nil_of_mem ((ColorCoding.mem_table_getD hlt).2 hv)⟩

private theorem computableInPolyTime_colorfulPathPad :
    ComputableInPolyTime
      (fun y : ColorfulPathInstance × ℕ => y.1.length == 0 ||
        (decide (y.1.length ≤ y.1.graph.distinctVertices.length) &&
          ColorCoding.lastEntryNonempty ⟨y.1.graph, y.1.colors, y.2⟩))
      (encProd encColorfulPathInstance encUnary) encBool := by
  have _ := ColorCoding.computableInPolyTime_table.comp
    (by polytime : ComputableInPolyTime
      (fun y : ColorfulPathInstance × ℕ =>
        (⟨y.1.graph, y.1.colors, y.2⟩ : ColorCoding.TableInput))
      (encProd encColorfulPathInstance encUnary) ColorCoding.encTableInput)
  polytime [ColorCoding.lastEntryNonempty]

end

/-- **Colorful k-Path in time `2 ^ O(k)` times a polynomial** [AlonYusterZwick1995, Lemma 3.1]
[CyganEtAl2015, Lemma 5.5], on multi-tape machines: the dynamic programming over color sets
(`Cslib.Complexity.colorfulPathBool`) runs on the input padded to length `2 ^ min(n, k)`. The
constant `δ` is not explicit; the bound `2 ^ k` of the RAM analysis is not claimed. -/
theorem ColorfulPath_decidableInExpTime :
    ∃ δ : ℝ,
      DecidableInExpTime ColorfulPath encColorfulPathInstance ColorfulPathInstance.length δ :=
  DecidableInExpTime.of_computableInPolyTime_pad computableInPolyTime_colorfulPathPad
    (ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime))
    (fun _ => min_le_right _ _) fun x => (colorfulPathBool_eq_true_iff x).symm

/-- **Colorful k-Path is fixed-parameter tractable** in `k`. -/
theorem ColorfulPath_mem_FPT :
    ColorfulPath ∈ FPT encColorfulPathInstance ColorfulPathInstance.length :=
  ColorfulPath_decidableInExpTime.elim fun _ => DecidableInExpTime.mem_FPT

end Cslib.Complexity
