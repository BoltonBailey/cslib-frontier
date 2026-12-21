/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TrellisStream
import CslibFrontier.Foundations.Data.Code.TrellisDistance

/-!
# Free distance of the binary (7, 5) encoder

The two generator polynomials are 1 + X + X² and 1 + X². The state stores the two
previous inputs, newest first. A potential on pairs of states bounds the cost until
two paths rejoin. Two consecutive matching output pairs determine the earlier state,
so this finite comparison suffices even for arbitrary infinite inputs. The local
potential and the synchronization argument are original.

The encoder is the retagged presentation of [Roth2006], Example 14.8 and Figure 14.13,
pp. 472–473, with its two state coordinates reversed. See also Example 14.14, p. 485.
The free distance is computed directly for this encoder.
-/

public section

namespace Cslib.Code.Trellis

open Finset

/-- The binary convolutional encoder with octal generators 7 and 5. -/
@[expose] def sevenFive : Encoder (Bool × Bool) Bool (Fin 2 → Bool) where
  tr s u := (u, s.1)
  label s u := ![u ^^ s.1 ^^ s.2, u ^^ s.2]

private abbrev start : Bool × Bool := (false, false)

/-- Remaining cost to merge, indexed by the two state differences, newest first. -/
private def potential (s t : Bool × Bool) : ℕ :=
  if s.1 != t.1 then 3 else if s.2 != t.2 then 2 else 0

-- Two consecutive matching labels determine the state before those labels.
private theorem sync : ∀ s t a b c d,
    sevenFive.label s a = sevenFive.label t b →
      sevenFive.label (sevenFive.tr s a) c = sevenFive.label (sevenFive.tr t b) d → s = t := by
  decide +kernel

-- The two paths in Figure 14.9 emit 11 10 11 00 and 11 01 01 11.
-- They both return to 00 and can be continued by a common stream of zeros.
private theorem upper : sevenFive.freeDist start ≤ 5 := by
  let x : List.Vector Bool 4 := ⟨[true, false, false, false], rfl⟩
  let y : List.Vector Bool 4 := ⟨[true, true, false, false], rfl⟩
  have hx : concat id (sevenFive.encodeBlock start x) ∈
      concat id '' sevenFive.blockCode start {start} 4 :=
    ⟨_, ⟨x, rfl, rfl⟩, rfl⟩
  have hy : concat id (sevenFive.encodeBlock start y) ∈
      concat id '' sevenFive.blockCode start {start} 4 :=
    ⟨_, ⟨y, rfl, rfl⟩, rfl⟩
  have hd : hammingDist (concat id (sevenFive.encodeBlock start x))
      (concat id (sevenFive.encodeBlock start y)) = 5 := by
    dsimp only [x, y]
    decide +kernel
  have hne := hammingDist_pos.mp ((Nat.succ_pos 4).trans_eq hd.symm)
  refine (sevenFive.freeDist_le_minDist_blockCode start start 4).trans ?_
  exact (minDist_le_hammingDist hx hy hne).trans_eq (by simp [hd])

-- Any finite total distance is already attained on a prefix. The next two
-- output pairs then agree, so that prefix ends in a common state.
/-- The binary (7, 5) encoder has free distance five over all infinite inputs.
See [Roth2006], Example 14.5, pp. 463–464, and Example 14.11, p. 479. -/
theorem freeDist_sevenFive : sevenFive.freeDist (false, false) = 5 := by
  refine le_antisymm upper ((sevenFive.le_freeDist_iff start (d := 5)).mpr ?_)
  intro u v hne
  let dist (i : ℕ) := hammingDist ((sevenFive.encodeStream start u).get i)
    ((sevenFive.encodeStream start v).get i)
  let cost (n : ℕ) := ∑ i ∈ range n, dist i
  change ∃ n, 5 ≤ cost n
  by_contra! h
  have hb : BddAbove (Set.range cost) :=
    ⟨5, Set.forall_mem_range.mpr fun i => (h i).le⟩
  obtain ⟨n, hn⟩ := Nat.sSup_mem (Set.range_nonempty cost) hb
  have hmax (i : ℕ) : cost i ≤ cost n := hn.symm ▸ le_csSup hb (Set.mem_range_self i)
  have step (i : ℕ) : cost (i + 1) = cost i + dist i := sum_range_succ dist i
  have hz := hmax (n + 1 + 1)
  rw [step, step] at hz
  have he := hammingDist_eq_zero.mp (show dist n = 0 by omega)
  have he' := hammingDist_eq_zero.mp (show dist (n + 1) = 0 by omega)
  have ht : sevenFive.mtr start (u.take n) = sevenFive.mtr start (v.take n) := by
    apply sync _ _ _ _ (u.get (n + 1)) (v.get (n + 1)) he
    change sevenFive.label (sevenFive.mtr start (u.take (n + 1))) _ =
      sevenFive.label (sevenFive.mtr start (v.take (n + 1))) _ at he'
    simpa only [Stream'.take_succ', Cslib.FLTS.mtr, List.foldl_append, List.foldl_cons,
      List.foldl_nil] using he'
  have hdiff : u.take n ≠ v.take n := by
    intro htakes
    have hzero : cost n = 0 := by
      change ∑ i ∈ range n, hammingDist _ _ = 0
      rw [← sevenFive.sum_zipWith_encode_take start hammingDist u v n, htakes,
        sevenFive.sum_zipWith_encode_take]
      simp
    apply hne
    apply Stream'.ext
    intro i
    have hi := hmax (i + 1)
    rw [step] at hi
    exact hammingDist_eq_zero.mp (show dist i = 0 by omega)
  have hle := sevenFive.distance_le_of_potential hammingDist 5 potential
    (by decide +kernel)
    (by decide +kernel) (by simp) ht hdiff
  rw [sevenFive.sum_zipWith_encode_take] at hle
  exact (h n).not_ge hle

end Cslib.Code.Trellis
