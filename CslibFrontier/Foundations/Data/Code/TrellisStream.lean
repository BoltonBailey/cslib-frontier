/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TrellisRate
public import Mathlib.Data.Stream.Init
public import CslibFrontier.Foundations.Data.Code.Concatenation
import CslibFrontier.Foundations.Data.List.ZipSum

/-!
# Trellis streams and free distance

Free distance compares distinct infinite sequences of output blocks. A pair need never
return to the same state, and its distance can be infinite.

## Main results

* `Cslib.Code.Trellis.Encoder.le_freeDist_iff` characterizes finite lower bounds by prefixes.
* `Cslib.Code.Trellis.Encoder.freeDist_le_minDist_blockCode` proves [Roth2006], (14.6),
  for paths with any fixed terminal state.
-/

public section

namespace Cslib.Code.Trellis.Encoder

open Finset

variable {σ α β : Type*} (G : Encoder σ α β) (s : σ)

/-- The label stream of the infinite path with successive tags `u` from state `s`.
Its range as `u` varies is Roth's sequence set `C(G)` [Roth2006], §14.1.3, p. 457. -/
@[expose] def encodeStream (u : Stream' α) : Stream' β :=
  fun i => G.label (G.mtr s (u.take i)) (u.get i)

/-- A finite path can be continued with any stream of tags from its terminal state. -/
theorem encodeStream_append (x : List α) (u : Stream' α) :
    G.encodeStream s (x ++ₛ u) = G.encode s x ++ₛ G.encodeStream (G.mtr s x) u := by
  induction x generalizing s with
  | nil => rfl
  | cons a x ih =>
    rw [Stream'.cons_append_stream, encode, Stream'.cons_append_stream]
    apply Stream'.ext
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      rw [Stream'.get_succ_cons]
      exact congrArg (fun w => Stream'.get w i) (ih (G.tr s a))

/-- Cutting an input stream after `l` steps preserves exactly the first `l` output labels. -/
theorem encode_take (u : Stream' α) (l : ℕ) :
    G.encode s (u.take l) = (G.encodeStream s u).take l := by
  have h := G.encodeStream_append s (u.take l) (u.drop l)
  rw [Stream'.append_take_drop] at h
  rw [h, Stream'.take_append_of_le_length _ _ _ (by simp), List.take_of_length_le (by simp)]

/-- The cumulative branch cost of two finite paths obtained by truncating input streams. -/
theorem sum_zipWith_encode_take {M : Type*} [AddCommMonoid M] (cost : β → β → M)
    (u v : Stream' α) (l : ℕ) :
    (List.zipWith cost (G.encode s (u.take l)) (G.encode s (v.take l))).sum =
      ∑ i ∈ range l, cost ((G.encodeStream s u).get i) ((G.encodeStream s v).get i) := by
  rw [encode_take, encode_take, List.sum_zipWith_eq_sum_range cost
    (G.encodeStream s u).head (G.encodeStream s v).head, Stream'.length_take,
    Stream'.length_take, min_self]
  refine sum_congr rfl fun i hi => ?_
  simp only [List.getD_eq_getElem?_getD, Stream'.getElem?_take (mem_range.mp hi), Option.getD_some]

variable {ι F : Type*} [Fintype ι] [DecidableEq F] (E : Encoder σ α (ι → F))

/-- Free distance [Roth2006], §14.2.1, p. 463. The number of differing symbols in
two infinite sequences is the supremum of their finite prefix distances. The infimum
ranges over distinct output sequences, even when multiple inputs give the same output.
For at most one output sequence the distance is `⊤`, as for `Code.minDist`. -/
noncomputable def freeDist (s : σ) : ℕ∞ :=
  ⨅ u, ⨅ v, ⨅ _ : E.encodeStream s u ≠ E.encodeStream s v,
    ⨆ l : ℕ, ((∑ i ∈ range l, hammingDist ((E.encodeStream s u).get i)
      ((E.encodeStream s v).get i) : ℕ) : ℕ∞)

/-- A finite lower bound on free distance holds exactly when each distinct output pair
reaches the bound in some finite prefix. The prefix length may vary with the pair. -/
theorem le_freeDist_iff {d : ℕ} :
    (d : ℕ∞) ≤ E.freeDist s ↔ ∀ u v, E.encodeStream s u ≠ E.encodeStream s v →
      ∃ l, d ≤ ∑ i ∈ range l, hammingDist ((E.encodeStream s u).get i)
        ((E.encodeStream s v).get i) := by
  simp only [freeDist, le_iInf_iff]
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.cast_succ, ENat.natCast_add_one_le_iff, lt_iSup_iff, Nat.cast_lt,
      Nat.succ_le_iff]

private theorem get_encodeStream_prefix {l : ℕ} (x : List.Vector α l) (u : Stream' α) (i : Fin l) :
    (G.encodeStream s (x.toList ++ₛ u)).get i = G.encodeBlock s x i := by
  rw [encodeStream_append, Stream'.get_append_left _ _ _ (by simp)]
  rfl

/-- **Free distance bounds cycle distance** [Roth2006], (14.6), p. 464.
Roth takes `t = s` and a nontrivial cycle code. The bound holds for every common terminal
state `t` and also when the block code has at most one word. Flattening with `concat id`
counts individual symbols in each block. -/
theorem freeDist_le_minDist_blockCode (t : σ) (l : ℕ) :
    E.freeDist s ≤ minDist (concat id '' E.blockCode s {t} l) := by
  refine le_minDist_iff.mpr ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hne
  change E.mtr s x.toList = t at hx
  change E.mtr s y.toList = t at hy
  obtain ⟨⟨i, j⟩, hij⟩ := Function.ne_iff.mp hne
  let z := Stream'.const (x.get i)
  let u := x.toList ++ₛ z
  let v := y.toList ++ₛ z
  have hne' : E.encodeStream s u ≠ E.encodeStream s v := by
    intro h
    have he := congrArg (fun w => Stream'.get w i) h
    simp only [u, v, get_encodeStream_prefix] at he
    exact hij (congrFun he j)
  refine iInf_le_of_le u (iInf_le_of_le v (iInf_le_of_le hne' ?_))
  rw [hammingDist_concat]
  refine iSup_le fun m => Nat.cast_le.mpr ?_
  let f := fun i => hammingDist ((E.encodeStream s u).get i) ((E.encodeStream s v).get i)
  calc
    ∑ i ∈ range m, f i ≤ ∑ i ∈ range (l + m), f i :=
      sum_le_sum_of_subset (range_mono (Nat.le_add_left _ _))
    _ = ∑ i ∈ range l, f i := by
      rw [sum_range_add, add_eq_left]
      refine sum_eq_zero fun k _ => ?_
      simp only [f, u, v, encodeStream_append, hx, hy]
      have htail (w : List.Vector α l) :
          (E.encode s w.toList ++ₛ E.encodeStream t z).get (l + k) =
            (E.encodeStream t z).get k := by
        simpa using Stream'.get_append_right k (E.encode s w.toList) (E.encodeStream t z)
      rw [htail, htail, hammingDist_self]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [f, u, v, get_encodeStream_prefix, id_eq]

-- Distinct inputs can yield just one output, leaving no pair to compare.
private example :
    let H : Encoder Unit Bool (Fin 1 → Bool) := ⟨⟨fun _ _ => ()⟩, fun _ _ _ => false⟩
    H.freeDist () = ⊤ := by
  intro H
  apply top_unique
  simp only [freeDist, le_iInf_iff]
  intro u v h
  exact (h rfl).elim

end Cslib.Code.Trellis.Encoder
