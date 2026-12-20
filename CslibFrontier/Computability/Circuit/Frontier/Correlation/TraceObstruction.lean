/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Compiler.Network
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Positivity

/-!
# When frontier states cost at least the mass they cover

Suppose that for any two pairs of distinct inputs, some reachable signal changes on
both pairs. At every vertex cut, the crossing values together with the input bits on
one side determine the whole input. The side may depend on the cut.

Thus each frontier state has uniform probability at most the reciprocal of two to
the cut rank, for every quadratic target. Covering all but a fraction δ of the inputs
costs at least 1 - δ even with different layouts for each output and many layers.
This obstructs a bound on the original circuit traces. Simplifying the circuit or
changing its representation may remove the obstruction.

## Main definitions

* `Cslib.Circuits.Frontier.Compiler.HasIntersectingTraceDifferences` requires a common
  changed edge for any two pairs of distinct inputs.

## Main results

* `Cslib.Circuits.Frontier.Compiler.injective_trace_on_one_side`
  One side suffices for all crossing traces, for arbitrary alphabets and output counts.
* `Cslib.Circuits.Frontier.Compiler.one_le_frontierSeparator_bound`
  The separator cost obstructs a nontrivial estimate for single-output Boolean circuits.
* `Cslib.Circuits.Frontier.Compiler.exists_xor_probes`
  A binary code and a family of pairwise XOR wires suffice for intersecting differences.
-/

public section

namespace Cslib.Circuits.Frontier.Compiler

open Set Matrix

variable {n : ℕ} {σ : Signature}

section General

variable {m : ℕ} {U : Type*} (c : Circuit σ n m) (I : Interpretation σ U)

/-- Any two nonempty changes of input change some common reachable edge value. -/
@[expose] def HasIntersectingTraceDifferences : Prop :=
  ∀ x y u v, x ≠ y → u ≠ v → ∃ e : Edge c,
    c.program.trace I x e.signal.val ≠ c.program.trace I y e.signal.val ∧
    c.program.trace I u e.signal.val ≠ c.program.trace I v e.signal.val

/-- At a cut of the circuit, knowing the crossing trace and the input bits on one
side determines the entire input. The same side works for every crossing trace. -/
theorem injective_trace_on_one_side (h : HasIntersectingTraceDifferences c I)
    (L : Set (Vertex c)) :
    let X := (network c I fun _ => univ).readIn L
    let T := fun x => ((graph c).edgeCut L).domRestrict
      (fun e : Edge c => c.program.trace I x e.signal.val)
    Function.Injective (fun x => (T x, X.domRestrict x)) ∨
      Function.Injective (fun x => (T x, Xᶜ.domRestrict x)) := by
  intro X T
  have hs (x) : (network c I fun _ => univ).Satisfies x
      (fun e => c.program.trace I x e.signal.val) := satisfies_trace (fun _ => mem_univ _)
  by_contra hnot
  simp only [Function.Injective, not_or, not_forall, exists_prop] at hnot
  obtain ⟨⟨x, y, hxy, hne⟩, ⟨u, v, huv, hne'⟩⟩ := hnot
  obtain ⟨α, hα, hl, -⟩ := (hs x).splice (L := L) (z := y) (hs y)
    (domRestrict_eq_domRestrict_iff.mp (congrArg Prod.fst hxy))
    (domRestrict_eq_domRestrict_iff.mp (congrArg Prod.snd hxy.symm)) (fun _ _ => rfl)
  obtain ⟨β, hβ, -, hr⟩ := (hs u).splice (L := L) (z := u) (hs v)
    (domRestrict_eq_domRestrict_iff.mp (congrArg Prod.fst huv)) (fun _ _ => rfl)
    (domRestrict_eq_domRestrict_iff.mp (congrArg Prod.snd huv))
  obtain ⟨-, rfl⟩ := satisfies_iff.mp hα
  obtain ⟨-, rfl⟩ := satisfies_iff.mp hβ
  obtain ⟨e, he, he'⟩ := h x y u v hne hne'
  exact he' (hr (fun hm => he (hl hm).symm))

end General

variable {K : Type*} [Field K] (c : Circuit σ n 1) (I : Interpretation σ Bool)

private theorem ncard_mul_pow_le {A : Set (Fin n → Bool)} (X : Set (Fin n))
    (h : InjOn X.domRestrict A) {r : ℕ} (hr : r ≤ Xᶜ.ncard) :
    A.ncard * 2 ^ r ≤ 2 ^ n := by
  refine (Nat.mul_le_mul_right _ (by
    simpa [Nat.card_fun, Fintype.card_bool] using
      ncard_le_ncard_of_injOn X.domRestrict (fun _ _ => mem_univ _) h)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.add_le_add_left hr X.ncard).trans_eq ((ncard_add_ncard_compl X).trans (Nat.card_fin n)))

private theorem state_mass (h : HasIntersectingTraceDifferences c I)
    (π : Layout (Vertex c)) (M : Matrix (Fin n) (Fin n) K)
    (t : ℕ) (s : Edge c → Option Bool) :
    let N := network c I fun _ => univ
    ({x | N.frontierValues π t (fun e => c.program.trace I x e.signal.val) = s}.ncard : ℝ) ≤
      ((2 : ℝ) ^ M.cutRank (N.revealedBy π t))⁻¹ * 2 ^ n := by
  intro N
  let A := {x | N.frontierValues π t (fun e => c.program.trace I x e.signal.val) = s}
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  suffices A.ncard * 2 ^ M.cutRank (N.revealedBy π t) ≤ 2 ^ n by exact_mod_cast this
  unfold Network.revealedBy
  split
  · have hf {x y} (hx : x ∈ A) (hy : y ∈ A) :=
      domRestrict_eq_domRestrict_iff.mpr ((N.frontierValues_eq_iff π).mp (hx.trans hy.symm))
    rcases injective_trace_on_one_side c I h (π.initial t) with hl | hr
    · exact ncard_mul_pow_le (N.readIn (π.initial t))
        (fun _ hx _ hy hxy => hl (Prod.ext (hf hx hy) hxy))
        (M.cutRank_transpose_compl _ ▸ Mᵀ.cutRank_le_ncard _)
    · exact ncard_mul_pow_le (N.readIn (π.initial t))ᶜ
        (fun _ hx _ hy hxy => hr (Prod.ext (hf hx hy) hxy))
        ((compl_compl (N.readIn (π.initial t))).symm ▸ M.cutRank_le_ncard _)
  · rw [show M.cutRank univ = 0 from Nat.eq_zero_of_le_zero (by
      rw [← M.cutRank_transpose_compl, compl_univ, ← ncard_empty (Fin n)]
      exact Mᵀ.cutRank_le_ncard _)]
    simpa using A.ncard_le_card

/-- The separator estimate is at least one for every cover outside the exception set.
Layouts and layers may depend on the output. For a quadratic target take its polar
matrix as `M`. -/
theorem one_le_frontierSeparator_bound (h : HasIntersectingTraceDifferences c I)
    (M : Matrix (Fin n) (Fin n) K) (π : Bool → Layout (Vertex c))
    (V : Bool → Finset (ℕ × (Edge c → Option Bool))) (D : Set (Fin n → Bool))
    (hV : ∀ x ∉ D, ∃ v ∈ V (c.eval I x 0),
      (network c I fun _ => univ).frontierValues (π (c.eval I x 0)) v.1
        (fun e => c.program.trace I x e.signal.val) = v.2) :
    let δ := (D.ncard : ℝ) / 2 ^ n
    1 ≤ δ + Real.sqrt ((1 - δ) * ∑ b, ∑ v ∈ V b,
      ((2 : ℝ) ^ M.cutRank
        ((network c I fun _ => univ).revealedBy (π b) v.1))⁻¹) := by
  classical
  intro δ
  let W (b : Bool) (v : ℕ × (Edge c → Option Bool)) :=
    {x | (network c I fun _ => univ).frontierValues (π b) v.1
      (fun e => c.program.trace I x e.signal.val) = v.2}
  have he : 1 - δ = (Dᶜ.ncard : ℝ) / 2 ^ n := by
    rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, add_comm Dᶜ.ncard,
      show D.ncard + Dᶜ.ncard = 2 ^ n by
        simpa [Nat.card_fun, Fintype.card_bool] using ncard_add_ncard_compl D,
      Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  rw [add_comm, ← sub_le_iff_le_add, he]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity)
  refine (Nat.cast_le (α := ℝ).mpr ((ncard_le_ncard fun x hx =>
    let ⟨v, hv, hs⟩ := hV x hx
    mem_iUnion₂.mpr ⟨c.eval I x 0, Finset.mem_univ _, mem_iUnion₂.mpr ⟨v, hv, hs⟩⟩).trans
    ((Finset.set_ncard_biUnion_le _ _).trans
      (Finset.sum_le_sum fun b _ => Finset.set_ncard_biUnion_le _ (W b))))).trans ?_
  simp only [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun v _ => state_mass c I h (π b) M v.1 v.2

private theorem probe_budget {m d q : ℕ} (hm : 0 < m) (hq : m * m ≤ q * (d * d)) :
    (2 ^ m * 2 ^ m) * (m * m - d * d) ^ (q * (m + m)) < (m * m) ^ (q * (m + m)) := by
  have hp := lt_of_lt_of_le (Nat.mul_pos hm hm) hq
  have hq' : 0 < q := Nat.pos_of_mul_pos_right hp
  have hd : 0 < d * d := Nat.pos_of_mul_pos_left hp
  rw [← pow_add, pow_mul, pow_mul, ← mul_pow]
  refine Nat.pow_lt_pow_left ?_ (by omega)
  set a := m * m - d * d
  rcases eq_or_ne a 0 with ha | ha
  · rw [ha, zero_pow hq'.ne', mul_zero]
    positivity
  have ht := pow_add_mul_le_add_pow (Nat.zero_le a) (Nat.zero_le (2 * a + d * d)) q
  rw [Nat.cast_id, show a + d * d = m * m by omega, mul_comm q, mul_assoc] at ht
  have hlt : a ^ q < a ^ (q - 1) * (q * (d * d)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq', pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (Nat.pos_of_ne_zero ha))
  omega

private theorem exists_pairs {m d k : ℕ}
    (hk : (2 ^ m * 2 ^ m) * (m * m - d * d) ^ k < (m * m) ^ k) :
    ∃ p : Fin k → Fin m × Fin m, ∀ X Y : Set (Fin m), d ≤ X.ncard → d ≤ Y.ncard →
      ∃ i, (p i).1 ∈ X ∧ (p i).2 ∈ Y := by
  classical
  let S := Finset.univ.filter fun a : Set (Fin m) × Set (Fin m) =>
    d ≤ a.1.ncard ∧ d ≤ a.2.ncard
  let B (a : Set (Fin m) × Set (Fin m)) := {p : Fin k → Fin m × Fin m | ∀ i, p i ∈ (a.1 ×ˢ a.2)ᶜ}
  have hb (a) (ha : a ∈ S) : (B a).ncard ≤ (m * m - d * d) ^ k := by
    have hd := (Finset.mem_filter.mp ha).2
    have he := ncard_add_ncard_compl (a.1 ×ˢ a.2)
    rw [ncard_prod, Nat.card_prod, Nat.card_fin] at he
    have hm := Nat.mul_le_mul hd.1 hd.2
    have hh : (B a).ncard ≤ (a.1 ×ˢ a.2)ᶜ.ncard ^ k := by
      simpa only [Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq] using
        Nat.card_le_card_of_injective
          (f := fun (p : B a) (i : Fin k) => (⟨p.val i, p.property i⟩ : ↥(a.1 ×ˢ a.2)ᶜ))
          fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
    exact hh.trans (Nat.pow_le_pow_left (by omega) k)
  by_contra! h
  have ht : (m * m) ^ k ≤ S.card * (m * m - d * d) ^ k := by
    simpa only [ncard_univ, Nat.card_fun, Nat.card_prod, Nat.card_fin, Finset.sum_const,
      smul_eq_mul] using (ncard_le_ncard (s := (univ : Set (Fin k → Fin m × Fin m)))
      (t := ⋃ a ∈ S, B a) fun p _ =>
        let ⟨X, Y, hx, hy, hp⟩ := h p
        mem_iUnion₂.mpr ⟨(X, Y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy⟩,
          fun i hi => hp i hi.1 hi.2⟩).trans
      ((Finset.set_ncard_biUnion_le _ B).trans (Finset.sum_le_sum hb))
  exact hk.not_ge (ht.trans (Nat.mul_le_mul_right _
    (by simpa only [Fintype.card_prod, Fintype.card_set, Fintype.card_fin] using S.card_le_univ)))

/-- Pick pairs of coordinates before choosing a circuit. If the trace contains a binary
code of distance at least `d` and the indicated pairwise XORs, its differences intersect.
For a code of length `m > 0`, take any integer `q` at least the inverse squared relative
distance. The hypothesis asks for `2 q m` pairwise XOR wires in the trace. -/
theorem exists_xor_probes {m d q : ℕ} (C : (Fin n → Bool) → Fin m → Bool)
    (hd : ∀ x y, x ≠ y → d ≤ {j | C x j ≠ C y j}.ncard)
    (hm : 0 < m) (hq : m * m ≤ q * (d * d)) :
    ∃ p : Fin (q * (m + m)) → Fin m × Fin m, ∀ {σ : Signature} {k : ℕ}
      (c : Circuit σ n k) (I : Interpretation σ Bool),
      (∀ j, ∃ e : Edge c, ∀ x, c.program.trace I x e.signal.val = C x j) →
      (∀ i, ∃ e : Edge c, ∀ x, c.program.trace I x e.signal.val =
        (C x (p i).1 ^^ C x (p i).2)) → HasIntersectingTraceDifferences c I := by
  obtain ⟨p, hp⟩ := exists_pairs (probe_budget hm hq)
  refine ⟨p, fun {_ _} c I hc hx x y u v hxy huv => ?_⟩
  obtain ⟨i, ha, hb⟩ := hp _ _ (hd x y hxy) (hd u v huv)
  by_cases h₁ : C u (p i).1 = C v (p i).1
  · by_cases h₂ : C x (p i).2 = C y (p i).2
    · obtain ⟨e, he⟩ := hx i
      exact ⟨e, by simpa [he, h₂] using ha, by simpa [he, h₁] using hb⟩
    · obtain ⟨e, he⟩ := hc (p i).2
      exact ⟨e, by simpa [he] using h₂, by simpa [he] using hb⟩
  · obtain ⟨e, he⟩ := hc (p i).1
    exact ⟨e, by simpa [he] using ha, by simpa [he] using h₁⟩

end Cslib.Circuits.Frontier.Compiler
