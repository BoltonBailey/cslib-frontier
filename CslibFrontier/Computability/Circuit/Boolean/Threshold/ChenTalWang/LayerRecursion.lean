/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.WindowPolynomial
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Ring

/-!
# Layer recursion for list-approximating `1hotSUM`

Given nested layers `Layer 0, …, Layer K ⊆ [m]`, advice integers `a 0, …, a K` and a window width
`w`, the polynomials
`A_{K,s} := E_{Layer K, a_K, s}`, `A_{k,s} := ∑_t E_{Layer k, 2t + a_k, s} · A_{k+1,t}`
have total degree at most `(K + 1) · 2w` (`totalDegree_layerPoly_le`), and whenever the layer
counts satisfy `|#x_{Layer k} - 2 #x_{Layer (k+1)} - a_k| ≤ w` (`k < K`) and
`|#x_{Layer K} - a_K| ≤ w`, the polynomial `A_{0,s}` is the indicator of `#x_{Layer 0} = s`
(`eval_layerPoly`). Here `E_{L,c,s}` is a window polynomial of degree `2w` for the indicator of
`weightOn L x = s` on the window `|weightOn L x - c| ≤ w`.

This is the deterministic part of the construction in the proof of
[Chen, Tal, Wang, Lemma 5.1][ChenTalWang2026] (condition (4) there), with the minor generalization
that the last advice `a_K` is arbitrary rather than `0`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.layerPoly`: the recursion `A`.
* `Cslib.Circuits.Boolean.ChenTalWang.LayerCondition`: condition (4) at layer `k`.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.totalDegree_layerPoly_le`
* `Cslib.Circuits.Boolean.ChenTalWang.eval_layerPoly`

## References

* [L. Chen, A. Tal, Y. Wang, *ECCC TR26-039*, Lemma 5.1][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset MvPolynomial Cslib.BitString

variable {m : ℕ}

/-- Window polynomial `E_{L,c,s}`: total degree at most `2w`, and the indicator of
`weightOn L x = s` whenever `|weightOn L x - c| ≤ w`. -/
private noncomputable def windowIndicator (L : Finset (Fin m)) (w : ℕ) (c : ℤ) (s : ℕ) :
    MvPolynomial (Fin m) (ZMod 2) :=
  Classical.choose (exists_window_poly L (fun u => if u = s then 1 else 0) (c - w).toNat (2 * w))

private theorem totalDegree_windowIndicator_le (L : Finset (Fin m)) (w : ℕ) (c : ℤ) (s : ℕ) :
    (windowIndicator L w c s).totalDegree ≤ 2 * w :=
  (Classical.choose_spec
    (exists_window_poly L (fun u => if u = s then 1 else 0) (c - w).toNat (2 * w))).1

private theorem eval_windowIndicator (L : Finset (Fin m)) (w : ℕ) (c : ℤ) (s : ℕ) (x : BitString m)
    (h : |(weightOn L x : ℤ) - c| ≤ w) :
    eval (fun i => bitVal (ZMod 2) (x i)) (windowIndicator L w c s) =
      if weightOn L x = s then 1 else 0 := by
  have hs := (Classical.choose_spec
    (exists_window_poly L (fun u => if u = s then 1 else 0) (c - w).toNat (2 * w))).2 x
  have h1 := Int.self_le_toNat (c - w)
  rw [abs_le] at h
  apply hs
  · rw [Int.toNat_le]
    omega
  · have : ((weightOn L x : ℕ) : ℤ) ≤ (((c - w).toNat + 2 * w : ℕ) : ℤ) := by
      push_cast
      omega
    exact_mod_cast this

private theorem weightOn_le (L : Finset (Fin m)) (x : BitString m) : weightOn L x ≤ m :=
  (card_filter_le _ _).trans ((card_le_univ L).trans (by simp))

/-- The recursion from the last layer `K` backwards: `layerPoly … j` belongs to layer `K - j`. -/
noncomputable def layerPoly (layer : ℕ → Finset (Fin m)) (a : ℕ → ℤ) (w K : ℕ) :
    ℕ → ℕ → MvPolynomial (Fin m) (ZMod 2)
  | 0, s => windowIndicator (layer K) w (a K) s
  | j + 1, s => ∑ t ∈ range (m + 1),
      windowIndicator (layer (K - (j + 1))) w (2 * (t : ℤ) + a (K - (j + 1))) s *
        layerPoly layer a w K j t

theorem totalDegree_layerPoly_le (layer : ℕ → Finset (Fin m)) (a : ℕ → ℤ) (w K j s : ℕ) :
    (layerPoly layer a w K j s).totalDegree ≤ (j + 1) * (2 * w) := by
  induction j generalizing s with
  | zero => simpa [layerPoly] using totalDegree_windowIndicator_le (layer K) w (a K) s
  | succ j ih =>
    simp only [layerPoly]
    total_degree [totalDegree_windowIndicator_le]
    exact le_of_eq (by ring)

/-- `layerPoly … K` only reads the advice entries `a k` with `k ≤ K`. -/
theorem layerPoly_congr (layer : ℕ → Finset (Fin m)) {a a' : ℕ → ℤ} (w K : ℕ)
    (h : ∀ k ≤ K, a k = a' k) (j s : ℕ) :
    layerPoly layer a w K j s = layerPoly layer a' w K j s := by
  induction j generalizing s with
  | zero => simp only [layerPoly, h K le_rfl]
  | succ j ih => simp only [layerPoly, h (K - (j + 1)) (Nat.sub_le _ _), ih]

/-- Condition (4) of the source at layer `k`. -/
@[expose]
def LayerCondition (layer : ℕ → Finset (Fin m)) (a : ℕ → ℤ) (w k : ℕ) (x : BitString m) : Prop :=
  |(weightOn (layer k) x : ℤ) - 2 * weightOn (layer (k + 1)) x - a k| ≤ w

private theorem eval_layerPoly_aux (layer : ℕ → Finset (Fin m)) (a : ℕ → ℤ) (w K : ℕ)
    (x : BitString m) (hK : |(weightOn (layer K) x : ℤ) - a K| ≤ w) :
    ∀ j ≤ K, (∀ k, K - j ≤ k → k < K → LayerCondition layer a w k x) →
      ∀ s, eval (fun i => bitVal (ZMod 2) (x i)) (layerPoly layer a w K j s) =
        if weightOn (layer (K - j)) x = s then 1 else 0 := by
  intro j
  induction j with
  | zero =>
      intro _ _ s
      simpa [layerPoly] using eval_windowIndicator (layer K) w (a K) s x hK
  | succ j ih =>
    intro hj hB s
    have ih' := ih (by omega) (fun k h1 h2 => hB k (by omega) h2)
    simp only [layerPoly, map_sum, map_mul]
    simp_rw [ih']
    simp only [mul_ite, mul_one, mul_zero]
    have hm := mem_range.2 (Nat.lt_succ_of_le (weightOn_le (layer (K - j)) x))
    rw [Finset.sum_ite_eq (range (m + 1)) (weightOn (layer (K - j)) x)]
    simp only [hm, ↓reduceIte]
    apply eval_windowIndicator
    have hb := hB (K - (j + 1)) le_rfl (by omega)
    have hk : K - (j + 1) + 1 = K - j := by omega
    rw [LayerCondition, hk] at hb
    convert hb using 2
    ring

/-- **Layer recursion** (deterministic part of [Chen, Tal, Wang, Lemma 5.1][ChenTalWang2026]):
under condition (4) at every layer `k < K` and `|#x_{Layer K} - a_K| ≤ w`, the polynomial
`A_{0,s}` evaluates to the indicator of `#x_{Layer 0} = s`. -/
theorem eval_layerPoly (layer : ℕ → Finset (Fin m)) (a : ℕ → ℤ) (w K : ℕ) (x : BitString m)
    (hK : |(weightOn (layer K) x : ℤ) - a K| ≤ w)
    (hB : ∀ k < K, LayerCondition layer a w k x) (s : ℕ) :
    eval (fun i => bitVal (ZMod 2) (x i)) (layerPoly layer a w K K s) =
      if weightOn (layer 0) x = s then 1 else 0 := by
  simpa using eval_layerPoly_aux layer a w K x hK K le_rfl (fun k _ h => hB k h) s

end Cslib.Circuits.Boolean.ChenTalWang
