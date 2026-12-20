/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, next to `LinearAlgebra/Matrix/Permanent`)

public import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
public import Mathlib.Data.Matrix.Basis
import CslibFrontier.Foundations.Data.Matrix.Permanent
import Mathlib.Tactic.Ring

/-!
# A three-vertex gadget for simultaneous substitution in two permanent entries

Attach the two distinguished entries through separate ports of a three-vertex gadget. Its
internal matrix has the same port minors as the identity except for its full permanent, which
is `1 + 2 * t`. The identity block contracts to two unit edges. Thus the enlarged permanent
equals the permanent after adding those two units, plus `2 * t` times the original permanent.
If the entries originally vanish and `2 * t = 1`, this adds their simultaneous Boolean
substitutions. The ports can share a source or a target.

The gadget in [Orzel et al., §3.2, proof of Claim 8][OrzelSrinivasanTavenasYehudayoff2025]
appears here transposed and with the internal vertices renumbered. The parameter `t` extends
the paper's half to an arbitrary element of a commutative ring.

## Main results

* `Cslib.ForMathlib.Matrix.permanent_twoEntrySelector`: the permanent after attaching the two ports.
-/

public section

open Matrix

namespace Cslib.ForMathlib.Matrix

open Finset Function

variable {V R : Type*} [DecidableEq V]

namespace twoEntrySelector

/-- Unit connections from the two chosen indices to ports zero and one. -/
@[expose] def links [Zero R] [One R] (u v : V) : Matrix V (Fin 3) R :=
  of fun i k => ![if i = u then 1 else 0, if i = v then 1 else 0, 0] k

/-- The weighted three-vertex block, with vertices zero and one serving as ports. -/
@[expose] def block [CommRing R] (t : R) : Matrix (Fin 3) (Fin 3) R :=
  of ![![0, t, 1], ![-1, 1 + t, 1], ![1, -t, 1]]

end twoEntrySelector

open twoEntrySelector

variable [CommRing R]

/-- Attach one unit incoming and outgoing edge at each port of the three-vertex selector block.
The host matrix is kept in the upper-left block. -/
@[expose] def twoEntrySelector (A : Matrix V V R) (e f : V × V) (t : R) :
    Matrix (V ⊕ Fin 3) (V ⊕ Fin 3) R :=
  fromBlocks A (links e.1 f.1) (links e.2 f.2)ᵀ (block t)

private def port : Fin 2 ↪ Fin 3 := ⟨![0, 1], by decide⟩

private def kept (s : Finset (Fin 2)) : List (Fin 3) :=
  (if 0 ∈ s then [] else [0]) ++ (if 1 ∈ s then [] else [1]) ++ [2]

private theorem kept_spec : ∀ s : Finset (Fin 2),
    (kept s).Nodup ∧ ∀ i, i ∈ kept s ↔ i ∉ s.map port := by decide +kernel

private theorem minors (t : R) (O I : Finset (Fin 2)) :
    permOnList (block t) (kept O) (kept I) =
      permOnList (1 : Matrix (Fin 3) (Fin 3) R) (kept O) (kept I) +
        if I = ∅ ∧ O = ∅ then 2 * t else 0 := by
  have empty (s : Finset (Fin 2)) : s = ∅ ↔ 0 ∉ s ∧ 1 ∉ s := by
    simp [Finset.eq_empty_iff_forall_notMem, Fin.forall_fin_two]
  by_cases ho₀ : 0 ∈ O <;> by_cases ho₁ : 1 ∈ O <;>
    by_cases hi₀ : 0 ∈ I <;> by_cases hi₁ : 1 ∈ I <;>
    simp [empty, kept, ho₀, ho₁, hi₀, hi₁, block, permOnList, Matrix.one_apply, Matrix.of_apply,
      List.erase_cons]
  ring

/-- Compare the port minors with those of the identity block, keeping the exterior fixed. -/
private theorem split_permanent [Fintype V] (A : Matrix V V R) (e f : V × V) (t : R) :
    (fromBlocks A (links e.1 f.1) (links e.2 f.2)ᵀ (block t)).permanent =
      (fromBlocks A (links e.1 f.1) (links e.2 f.2)ᵀ 1).permanent +
        2 * t * A.permanent := by
  let D : Matrix (V ⊕ Fin 3) (V ⊕ Fin 3) R :=
    fromBlocks A (links e.1 f.1) (links e.2 f.2)ᵀ 0
  let G : Finset (V ⊕ Fin 3) := univ.map Embedding.inr
  let outside (s : Finset (Fin 2)) := univ \ G ∪ (s.map port).map Embedding.inr
  have expand (H : Matrix (Fin 3) (Fin 3) R) :
      (fromBlocks A (links e.1 f.1) (links e.2 f.2)ᵀ H).permanent =
      ∑ O : Finset (Fin 2), ∑ I : Finset (Fin 2),
        permOnList H (kept O) (kept I) * permOn D (outside O) (outside I) := by
    let N : Matrix (V ⊕ Fin 3) (V ⊕ Fin 3) R := fromBlocks 0 0 0 H
    have add : fromBlocks A (links e.1 f.1) (links e.2 f.2)ᵀ H = N + D := by
      ext (i | i) (j | j) <;> simp [N, D]
    rw [add, permanent_eq_permOn, permOn_add_of_gadget Embedding.inr port port N D
      (fun i hi j => ?_) (fun j hj i => ?_) (fun k hk j => ?_) (fun k hk i => ?_)
        (subset_univ _) (subset_univ _)]
    · refine sum_congr rfl fun O _ => sum_congr rfl fun I _ => ?_
      rw [permOn_map_sdiff_eq_permOnList _ N (kept_spec O).1 (kept_spec I).1
        (kept_spec O).2 (kept_spec I).2]
      rfl
    · cases i with
      | inl x => cases j <;> rfl
      | inr k => exact (hi k rfl).elim
    · cases j with
      | inl x => cases i <;> rfl
      | inr k => exact (hj k rfl).elim
    · have h0 : k ≠ 0 := hk 0
      have h1 : k ≠ 1 := hk 1
      have h2 : k = 2 := by omega
      subst k
      cases j <;> rfl
    · have h0 : k ≠ 0 := hk 0
      have h1 : k ≠ 1 := hk 1
      have h2 : k = 2 := by omega
      subst k
      cases i <;> rfl
  have hEmpty : outside ∅ = univ.map (Embedding.inl : V ↪ V ⊕ Fin 3) := by
    ext (x | k) <;> simp [outside, G]
  rw [expand, expand]
  simp only [minors, add_mul, sum_add_distrib, ite_and, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true, hEmpty, permOn_map_map, ← permanent_eq_permOn]
  rfl

variable {d : ℕ}

private def extend (A : Matrix (Fin d) (Fin d) R) (s t : Fin d) (a b : R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  of fun i j => Fin.lastCases (Fin.lastCases 1 (fun y => if y = t then b else 0) j)
    (fun x => Fin.lastCases (if x = s then a else 0) (A x) j) i

private theorem permanent_extend (A : Matrix (Fin d) (Fin d) R) (s t : Fin d) (a b : R) :
    (extend A s t a b).permanent = (A + single s t (a * b)).permanent := by
  cases d with
  | zero => exact Fin.elim0 s
  | succ n =>
    rw [permanent_eq_of_relay _ s t a b (by simp [extend])
      (fun j => by simp [extend]) (fun i => by simp [extend])]
    congr 1
    ext i j
    simp [extend, single_apply, eq_comm]

private theorem extend_add_single (A : Matrix (Fin d) (Fin d) R) (s t u v : Fin d)
    (a b c : R) :
    extend A s t a b + single u.castSucc v.castSucc c =
      extend (A + single u v c) s t a b := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [extend, single_apply]

/-- With an identity block the two ports are unit relays and the third vertex is isolated. -/
private theorem permanent_ports (A : Matrix (Fin d) (Fin d) R) (e f : Fin d × Fin d) :
    (fromBlocks A (links e.1 f.1) (links e.2 f.2)ᵀ 1).permanent =
      (A + single f.1 f.2 1 + single e.1 e.2 1).permanent := by
  let P := extend A e.1 e.2 1 1
  let Q := extend P f.1.castSucc f.2.castSucc 1 1
  let M := extend Q e.1.castSucc.castSucc e.2.castSucc.castSucc 0 0
  have left (i : Fin d) : (@finSumFinEquiv d 3) (.inl i) = i.castSucc.castSucc.castSucc := rfl
  have right (i : Fin 3) : (@finSumFinEquiv d 3) (.inr i) =
      ![(Fin.last d).castSucc.castSucc, (Fin.last (d + 1)).castSucc, Fin.last (d + 2)] i := by
    fin_cases i <;> rfl
  have h : fromBlocks A (links e.1 f.1) (links e.2 f.2)ᵀ 1 =
      M.submatrix (@finSumFinEquiv d 3) (@finSumFinEquiv d 3) := by
    ext (i | i) (j | j) <;> simp only [submatrix_apply, left, right]
    · simp [M, Q, P, extend]
    · fin_cases j <;> simp [M, Q, P, extend, links]
    · fin_cases i <;> simp [M, Q, P, extend, links, Function.swap]
    · fin_cases i <;> fin_cases j <;>
        simp [M, Q, P, extend, f.1.castSucc_ne_last.symm, f.2.castSucc_ne_last.symm]
  rw [h, Cslib.ForMathlib.Matrix.permanent_submatrix_equiv, permanent_extend, zero_mul,
    single_zero, add_zero,
    permanent_extend, one_mul, extend_add_single, permanent_extend, one_mul]

/-- The three-vertex gadget adds two unit edges and contributes an additional `2 * t` times
the original permanent. The identity is valid even when the edges share an endpoint. -/
theorem permanent_twoEntrySelector (A : Matrix (Fin d) (Fin d) R) (e f : Fin d × Fin d)
    (t : R) :
    (twoEntrySelector A e f t).permanent =
      (A + single f.1 f.2 1 + single e.1 e.2 1).permanent + 2 * t * A.permanent := by
  rw [twoEntrySelector, split_permanent, permanent_ports]

end Cslib.ForMathlib.Matrix
