/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic
public import CslibFrontier.Algorithms.WordRAM.BellmanFord
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.GetD

/-!
# Networks with uncertain durations as word-RAM inputs

An `Instance` has numbered time-points and links and integer bounds. `Instance.encode` writes it as
a list of `n² + 4m + 2` words, and `Instance.wordBound` bounds all words that the program uses.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.WordRAM Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist)

/-- A simple temporal network with uncertainty, with numbered time-points and links and integers as
bounds. -/
structure Instance where
  /-- The number of time-points. -/
  n : ℕ
  /-- The number of contingent links. -/
  m : ℕ
  /-- The network. -/
  net : STNU (Fin n) (Fin m) ℤ
  /-- Least durations are not negative, greatest durations are positive and not below the least
  ones, and links end at different time-points. -/
  wellFormed : net.WeaklyWellFormed

namespace Instance

variable (I : Instance)

/-- There are at most as many links as time-points. -/
theorem m_le_n : I.m ≤ I.n := by
  simpa using Fintype.card_le_of_injective _ I.wellFormed.tgt_injective

/-- The requirements as words, row by row, with `1` for `⊤`. -/
@[expose] def reqWords : List ℕ :=
  (List.finRange I.n).flatMap fun i => (List.finRange I.n).map fun j => encodeDist (I.net.req i j)

/-- One word for every link. -/
@[expose] def linkWords (f : Fin I.m → ℕ) : List ℕ := (List.finRange I.m).map f

/-- The input: the numbers of time-points and links, the requirements row by row, and then for all
links the activations, the contingent time-points, the least and the greatest durations. -/
@[expose] def encode : List ℕ :=
  [I.n, I.m] ++ I.reqWords ++ I.linkWords (fun k => (I.net.act k).val) ++
    I.linkWords (fun k => (I.net.tgt k).val) ++
    I.linkWords (fun k => Signed.encode (I.net.lower k)) ++
    I.linkWords fun k => Signed.encode (I.net.upper k)

/-- The largest absolute value of a finite bound. -/
@[expose] def maxAbs : ℕ :=
  max (Finset.univ.sup fun e : Fin I.n × Fin I.n => (I.net.req e.1 e.2).untopD 0 |>.natAbs)
    (Finset.univ.sup fun k => max (I.net.lower k).natAbs (I.net.upper k).natAbs)

/-- A bound for all words that the program uses. -/
@[expose] def wordBound : ℕ := I.n * I.n + 11 * I.n + 2 * I.maxAbs + 5

private theorem length_reqWords : I.reqWords.length = I.n * I.n := by
  simp [reqWords, List.length_flatMap]

theorem length_encode : I.encode.length = I.n * I.n + 4 * I.m + 2 := by
  simp [encode, linkWords, length_reqWords]
  omega

theorem encodeDist_req_le (i j : Fin I.n) : encodeDist (I.net.req i j) ≤ 2 * I.maxAbs + 1 := by
  have h : ((I.net.req i j).untopD 0).natAbs ≤ I.maxAbs :=
    (Finset.le_sup (f := fun e : Fin I.n × Fin I.n => ((I.net.req e.1 e.2).untopD 0).natAbs)
      (Finset.mem_univ (i, j))).trans (le_max_left _ _)
  cases e : I.net.req i j with
  | top => simp
  | coe z => rw [e] at h; exact Signed.encode_le_two_mul_add_one h

private theorem natAbs_le (k : Fin I.m) :
    max (I.net.lower k).natAbs (I.net.upper k).natAbs ≤ I.maxAbs :=
  (Finset.le_sup (f := fun k => max (I.net.lower k).natAbs (I.net.upper k).natAbs)
    (Finset.mem_univ k)).trans (le_max_right _ _)

theorem encode_lower_le (k : Fin I.m) : Signed.encode (I.net.lower k) ≤ 2 * I.maxAbs + 1 :=
  Signed.encode_le_two_mul_add_one ((le_max_left _ _).trans (I.natAbs_le k))

theorem encode_upper_le (k : Fin I.m) : Signed.encode (I.net.upper k) ≤ 2 * I.maxAbs :=  by
  have h := (le_max_right _ _).trans (I.natAbs_le k)
  have := I.wellFormed.upper_pos k
  simp only [Signed.encode, not_lt.mpr this.le, ite_false]
  omega

section Input
variable {r : ℕ}

theorem init_one : (Data.init I.encode : Data r).mem 1 = I.n := by
  simp [encode]

theorem init_two : (Data.init I.encode : Data r).mem 2 = I.m := by
  simp [encode]

theorem init_req (i j : Fin I.n) :
    (Data.init I.encode : Data r).mem (i.val * I.n + j.val + 3) = encodeDist (I.net.req i j) := by
  have hij : i.val * I.n + j.val < I.reqWords.length := by
    rw [length_reqWords]
    exact List.mul_add_lt_sq i.isLt j.isLt
  rw [Data.init_mem_slice I.encode [I.n, I.m] I.reqWords
    (I.linkWords (fun k => (I.net.act k).val) ++ (I.linkWords (fun k => (I.net.tgt k).val) ++
      (I.linkWords (fun k => Signed.encode (I.net.lower k)) ++
        I.linkWords (fun k => Signed.encode (I.net.upper k)))))
    (i := i.val * I.n + j.val) (by simp only [encode, List.append_assoc]) hij
    (by simp only [List.length_cons, List.length_nil]; omega)]
  have h := Data.init_mem_flatMap_finRange (r := 0) [] (fun i j => encodeDist (I.net.req i j)) i j
  rw [Data.init_mem_append] at h
  exact (List.getD_eq_getElem _ _ hij).symm.trans h

theorem init_act (k : Fin I.m) :
    (Data.init I.encode : Data r).mem (I.n * I.n + 3 + k) = I.net.act k := by
  rw [Data.init_mem_slice I.encode
    ([I.n, I.m] ++ I.reqWords)
    (I.linkWords (fun k => (I.net.act k).val))
    (I.linkWords (fun k => (I.net.tgt k).val) ++
      (I.linkWords (fun k => Signed.encode (I.net.lower k)) ++
        I.linkWords (fun k => Signed.encode (I.net.upper k))))
    (i := k) (by simp only [encode, List.append_assoc]) (by simp [linkWords])
    (by simp [length_reqWords])]
  simp [linkWords]

theorem init_tgt (k : Fin I.m) :
    (Data.init I.encode : Data r).mem (I.n * I.n + 3 + I.m + k) = I.net.tgt k := by
  rw [Data.init_mem_slice I.encode
    ([I.n, I.m] ++ I.reqWords ++
      I.linkWords (fun k => (I.net.act k).val))
    (I.linkWords (fun k => (I.net.tgt k).val))
    (I.linkWords (fun k => Signed.encode (I.net.lower k)) ++
      I.linkWords (fun k => Signed.encode (I.net.upper k)))
    (i := k) (by simp only [encode, List.append_assoc]) (by simp [linkWords])
    (by simp [linkWords, length_reqWords]; omega)]
  simp [linkWords]

theorem init_lower (k : Fin I.m) :
    (Data.init I.encode : Data r).mem (I.n * I.n + 3 + I.m + I.m + k) =
      Signed.encode (I.net.lower k) := by
  rw [Data.init_mem_slice I.encode
    ([I.n, I.m] ++ I.reqWords ++
      I.linkWords (fun k => (I.net.act k).val) ++
      I.linkWords (fun k => (I.net.tgt k).val))
    (I.linkWords (fun k => Signed.encode (I.net.lower k)))
    (I.linkWords (fun k => Signed.encode (I.net.upper k)))
    (i := k) (by simp only [encode, List.append_assoc]) (by simp [linkWords])
    (by simp [linkWords, length_reqWords]; omega)]
  simp [linkWords]

theorem init_upper (k : Fin I.m) :
    (Data.init I.encode : Data r).mem (I.n * I.n + 3 + I.m + I.m + I.m + k) =
      Signed.encode (I.net.upper k) := by
  rw [Data.init_mem_slice I.encode
    ([I.n, I.m] ++ I.reqWords ++
      I.linkWords (fun k => (I.net.act k).val) ++
      I.linkWords (fun k => (I.net.tgt k).val) ++
      I.linkWords (fun k => Signed.encode (I.net.lower k)))
    (I.linkWords (fun k => Signed.encode (I.net.upper k)))
    ([])
    (i := k) (by simp only [encode, List.append_assoc, List.append_nil]) (by simp [linkWords])
    (by simp [linkWords, length_reqWords]; omega)]
  simp [linkWords]

theorem init_of_le {a : ℕ} (h : I.n * I.n + 4 * I.m + 3 ≤ a) :
    (Data.init I.encode : Data r).mem a = 0 :=
  Data.init_mem_of_length_lt (by rw [length_encode]; omega)

end Input

/-- The input fits when `wordBound` does. -/
theorem inputFits_encode {w : ℕ} (hw : Fits w I.wordBound) : InputFits w I.encode := by
  have hm := I.m_le_n
  refine ⟨hw.of_le (by rw [length_encode, wordBound]; omega), fun a ha => hw.of_le ?_⟩
  unfold wordBound
  simp only [encode, linkWords, reqWords, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ha
  rcases ha with ((((ha | ⟨i, j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · omega
  · have := I.encodeDist_req_le i j; omega
  · omega
  · omega
  · have := I.encode_lower_le k; omega
  · have := I.encode_upper_le k; omega

end Instance

end Cslib.Algorithms.WordRAM.TemporalNetworks
