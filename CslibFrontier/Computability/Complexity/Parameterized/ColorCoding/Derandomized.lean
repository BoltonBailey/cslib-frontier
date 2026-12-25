/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.ColorCoding
public import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.Basic
import CslibFrontier.Computability.Complexity.FineGrained.Padding
import CslibFrontier.Computability.Complexity.PerfectHashFamily
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic color coding for k-Path

A `k`-vertex path of `G` is colorful under some member of any perfect hash family for `k`-element
sets of positions in the vertex list of `G`. So `⟨G, k⟩ ∈ LongPath` exactly when one of the
colorings in the family has a colorful path on `k` vertices
(`Cslib.Complexity.mem_LongPath_iff_of_isPerfectHashFamily`). This uses the classical
derandomization method ([AlonYusterZwick1995] and [CyganEtAl2015], cited strictly as classical
background).

The decider `Cslib.Complexity.longPathBool` enumerates `Cslib.perfectHashFamily n k`, for `n` the
length of the vertex list, via `Cslib.Complexity.genPerfectHashFamily` and runs
`Cslib.Complexity.colorfulPathBool` on each coloring. Here `Cslib.perfectHashFamily n k` has at
most `n * 2 ^ (25 * k)` members (`Cslib.card_perfectHashFamily_le`).

*Resources and scope.* `Cslib.Complexity.LongPath_decidableInExpTime` and
`Cslib.Complexity.LongPath_mem_FPT` give an independent multi-tape Turing machine formulation in
time `2 ^ (δ * k) * poly(|enc x|)` using the classical method: the family and dynamic programming
tables run in polynomial time on the instance padded by `2 ^ min(n', k)` in unary (where `n'` is
the number of distinct vertices), and
`Cslib.Complexity.DecidableInExpTime.of_computableInPolyTime_pad` removes the padding with a
non-explicit constant `δ`. This Lean result uses `Cslib.perfectHashFamily` (`n * 2 ^ (25 * k)`)
and does not claim tighter literature derandomization bounds or the `O^*((2e) ^ k)` RAM operation
bound.

## Main definitions

* `Cslib.Complexity.longPathBool`: the deterministic color-coding decider for k-Path.

## Main results

* `Cslib.Complexity.mem_LongPath_iff_of_isPerfectHashFamily`: k-Path is colorful k-Path under some
  member of a perfect hash family.
* `Cslib.Complexity.longPathBool_eq_true_iff`: correctness of the decider.
* `Cslib.Complexity.LongPath_decidableInExpTime`, `Cslib.Complexity.LongPath_mem_FPT`:
  independent multi-tape deterministic `2 ^ (δ * k) * poly(|enc x|)` decidability and `FPT`
  membership for k-Path (without tighter literature bounds or RAM `O^*((2e) ^ k)`).

## References

* [N. Alon, R. Yuster, U. Zwick, *Color-coding*][AlonYusterZwick1995]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- **Derandomized color coding** (classical background: [AlonYusterZwick1995],
[CyganEtAl2015]): for a perfect hash family `P` of colorings of the positions in
the vertex list of `G` by `k` colors, `G` has a path on `k` vertices exactly when it has a
colorful one under some member of `P`. -/
theorem mem_LongPath_iff_of_isPerfectHashFamily {G : Graph} {k : ℕ}
    {P : Finset (Fin G.vertices.length → Fin k)} (hP : IsPerfectHashFamily P k) :
    (⟨G, k⟩ : LongPathInstance) ∈ LongPath ↔
      ∃ f ∈ P, (⟨G, List.ofFn fun i => (f i : ℕ), k⟩ : ColorfulPathInstance) ∈ ColorfulPath := by
  refine ⟨fun ⟨p, hp, hlen⟩ => ?_, fun ⟨_, _, p, hp, hlen, _⟩ => ⟨p, hp, hlen⟩⟩
  let pos (v : {v // v ∈ p}) : Fin G.vertices.length :=
    ⟨G.vertices.idxOf v.val, List.idxOf_lt_length_of_mem (hp.2.1 _ v.property)⟩
  have hpos : Function.Injective pos := fun u v huv =>
    Subtype.ext ((List.idxOf_inj (hp.2.1 _ u.property)).1 (congrArg Fin.val huv))
  obtain ⟨f, hfP, hinj⟩ := hP (p.attach.toFinset.image pos) <| by
    rw [Finset.card_image_of_injective _ hpos,
      List.toFinset_card_of_nodup (List.nodup_attach.2 hp.1), List.length_attach]
    exact hlen
  have hcolor (v : ℕ) (hv : v ∈ p) :
      colorOf G (List.ofFn fun i => (f i : ℕ)) v = f (pos ⟨v, hv⟩) := by
    have hlt : G.vertices.idxOf v < G.vertices.length :=
      List.idxOf_lt_length_of_mem (hp.2.1 v hv)
    simp [colorOf, hp.2.1 v hv, List.getD_eq_getElem?_getD, hlt, pos]
  have hmem (v : {v // v ∈ p}) : pos v ∈ (p.attach.toFinset.image pos : Finset _) :=
    Finset.mem_image_of_mem _ (List.mem_toFinset.2 (List.mem_attach _ v))
  refine ⟨f, hfP, p, hp, hlen, (List.nodup_map_iff_inj_on hp.1).2 fun u hu v hv huv => ?_,
    fun v hv => (hcolor v hv).trans_lt (f _).isLt⟩
  rw [hcolor u hu, hcolor v hv] at huv
  exact congrArg Subtype.val (hpos (hinj (hmem ⟨u, hu⟩) (hmem ⟨v, hv⟩) (Fin.ext huv)))

/-- The decider on the instance padded by the number `N` of color sets, with `log₂ N` colors. -/
private def longPathPad (y : LongPathInstance × ℕ) : Bool :=
  y.1.target == 0 || (decide (y.1.target ≤ y.1.graph.distinctVertices.length) &&
    (genPerfectHashFamily y.1.graph.vertices.length (Nat.log 2 y.2)).any fun cs =>
      ColorCoding.lastEntryNonempty ⟨y.1.graph, cs, y.2⟩)

/-- **Deterministic color-coding decider for k-Path** (classical method, cf.
[AlonYusterZwick1995] and [CyganEtAl2015]): accept when `k = 0`;
otherwise check that `k` is at most the number of distinct vertices, and that
`Cslib.Complexity.colorfulPathBool` accepts one of the colorings of
`Cslib.perfectHashFamily`. -/
def longPathBool (x : LongPathInstance) : Bool :=
  x.target == 0 || (decide (x.target ≤ x.graph.distinctVertices.length) &&
    (genPerfectHashFamily x.graph.vertices.length x.target).any fun cs =>
      colorfulPathBool ⟨x.graph, cs, x.target⟩)

/-- **Correctness of the deterministic color-coding decider.** -/
theorem longPathBool_eq_true_iff (x : LongPathInstance) :
    longPathBool x = true ↔ x ∈ LongPath := by
  obtain ⟨G, k⟩ := x
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact iff_of_true (by simp [longPathBool]) (mem_LongPath_zero G)
  by_cases hkn : k ≤ G.distinctVertices.length
  · rw [mem_LongPath_iff_of_isPerfectHashFamily
      (isPerfectHashFamily_perfectHashFamily G.vertices.length k hk)]
    simp only [longPathBool, beq_eq_false_iff_ne.2 hk.ne', hkn, decide_true, Bool.true_and,
      Bool.false_or, List.any_eq_true, mem_genPerfectHashFamily, colorfulPathBool_eq_true_iff]
    grind
  · exact iff_of_false (by simp [longPathBool, hk.ne', hkn])
      (not_mem_LongPath_of_lt (Nat.lt_of_not_le hkn))

private theorem longPathBool_eq_longPathPad (x : LongPathInstance) :
    longPathBool x = longPathPad (x, 2 ^ min x.graph.distinctVertices.length x.target) := by
  rcases Nat.eq_zero_or_pos x.target with hk | hk
  · simp [longPathBool, longPathPad, hk]
  by_cases hkn : x.target ≤ x.graph.distinctVertices.length
  · simp [longPathBool, longPathPad, colorfulPathBool, beq_eq_false_iff_ne.2 hk.ne', hkn]
  · simp [longPathBool, longPathPad, hkn]

open ComputableInPolyTime in
open scoped ColorCoding in
private theorem computableInPolyTime_longPathPad :
    ComputableInPolyTime longPathPad (encProd encLongPath encUnary) encBool := by
  have hfam : ComputableInPolyTime
      (fun y : LongPathInstance × ℕ =>
        genPerfectHashFamily y.1.graph.vertices.length (Nat.log 2 y.2))
      (encProd encLongPath encUnary) (encList (encList encNat)) :=
    computableInPolyTime_genPerfectHashFamily (w := Prod.snd) (by polytime) (by polytime)
      (by polytime) fun _ => Nat.le_succ _
  have htable := ColorCoding.computableInPolyTime_table.comp
    (by polytime : ComputableInPolyTime
      (fun q : (LongPathInstance × ℕ) × List ℕ =>
        (⟨q.1.1.graph, q.2, q.1.2⟩ : ColorCoding.TableInput))
      (encProd (encProd encLongPath encUnary) (encList encNat)) ColorCoding.encTableInput)
  have htest : ComputableInPolyTime
      (fun q : (LongPathInstance × ℕ) × List ℕ =>
        ColorCoding.lastEntryNonempty ⟨q.1.1.graph, q.2, q.1.2⟩)
      (encProd (encProd encLongPath encUnary) (encList encNat)) encBool := by
    polytime [ColorCoding.lastEntryNonempty]
  have _ := anyWithEncoding (encL := encList (encList encNat)) htest id' hfam
  polytime [longPathPad]

/-- **Independent multi-tape formulation of deterministic color coding for k-Path:**
`LongPath` is decidable on deterministic multi-tape Turing machines in time
`2 ^ (δ * k) * poly(|enc x|)` for a non-explicit `δ : ℝ`, by padding the input to length
`2 ^ min(n, k)` and running `Cslib.Complexity.longPathBool`.

Classical background: [AlonYusterZwick1995] and [CyganEtAl2015]. This Lean formulation uses
`Cslib.perfectHashFamily` (`n * 2 ^ (25 * k)`) and does not claim tighter literature
derandomization bounds or the RAM `O^*((2e) ^ k)` operation bound. -/
theorem LongPath_decidableInExpTime :
    ∃ δ : ℝ, DecidableInExpTime LongPath encLongPath LongPathInstance.target δ :=
  DecidableInExpTime.of_computableInPolyTime_pad computableInPolyTime_longPathPad
    (ν := fun x => min x.graph.distinctVertices.length x.target)
    (ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime))
    (fun _ => min_le_right _ _) fun x => by
      rw [← longPathBool_eq_longPathPad, longPathBool_eq_true_iff]

/-- **Independent multi-tape FPT membership for k-Path:** `LongPath` is fixed-parameter
tractable in `k` by a deterministic multi-tape machine (via `LongPath_decidableInExpTime`, without
claiming tighter literature derandomization bounds or RAM `O^*((2e) ^ k)`). -/
theorem LongPath_mem_FPT : LongPath ∈ FPT encLongPath LongPathInstance.target :=
  LongPath_decidableInExpTime.elim fun _ => DecidableInExpTime.mem_FPT

end Cslib.Complexity
