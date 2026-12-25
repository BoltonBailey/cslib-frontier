/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product

import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Ring

/-!
# Entrywise Tail Union Bounds for RLWE Key-Switching Key Laws

Reusable outer-measure union bounds for continuations that sample a single RLWE key-switching key
from `Cslib.Crypto.RLWE.kskLaw` or a finite product of key-switching keys from
`Cslib.Probability.PMF.pi` and `kskLaw`, isolating the entrywise `ℓ_∞` error event
`∀ j i, |(e j).coeffs i| ≤ B` for `Cslib.Crypto.RLWE.IsKSK` (background: [Brakerski2012],
[LyubashevskyPeikertRegev2010]).

## Scope

* Applies to any continuation codomain `β`, arbitrary event `ev : Set β`, and arbitrary
  base-`2^b` gadget lengths `ℓ` and moduli `q` (with `[NeZero q]` and dependent `q, ℓ : ι → ℕ` in
  the product bound).
* Bounds the probability that a sampled key fails to admit an `IsKSK` integer error decomposition
  within `ℓ_∞` bound `B` by summing the per-digit error tail bounds `δ`; sub-Gaussian
  specializations and scheme-specific error games live in downstream modules.

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.toOuterMeasure_kskLaw_bind_le`: tail union bound for a continuation sampling
  a single key-switching key from `kskLaw`.
* `Cslib.Crypto.RLWE.toOuterMeasure_pi_kskLaw_bind_le`: tail union bound for a continuation
  sampling a finite indexed family of key-switching keys via `Probability.PMF.pi` and `kskLaw`.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012, LNCS vol. 7417, pp. 868--886, Springer, 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010, LNCS vol. 6110, pp. 1--23, Springer, 2010.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Probability
open scoped NNReal ENNReal

private theorem toOuterMeasure_kskLaw_bad_le {d q ℓ b B : ℕ} [NeZero q]
    (errIntLaw : PMF (Negacyclic ℤ d)) (s s_in : Negacyclic (ZMod q) d)
    {δ : ℝ≥0} (herr : errIntLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤ δ) :
    (kskLaw ℓ b (errIntLaw.map (castPoly (q := q))) s s_in).toOuterMeasure
      {ksk | ¬ ∃ e : Fin ℓ → Negacyclic ℤ d,
        IsKSK b s s_in ksk e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)} ≤
      (((ℓ : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) := by
  let bad (j : Fin ℓ) : Set (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) :=
    {p | ¬ ∃ e : Negacyclic ℤ d,
      (⟨p.1, p.2⟩ : Ciphertext d q).phase s = (2 ^ (j.val * b) : ZMod q) • s_in + castPoly e ∧
      ∀ i, |e.coeffs i| ≤ (B : ℤ)}
  have hsub : (fun f : Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d =>
        (⟨fun j => ⟨(f j).1, (f j).2⟩⟩ : KeySwitchKey d q ℓ)) ⁻¹'
      {ksk | ¬ ∃ e : Fin ℓ → Negacyclic ℤ d,
        IsKSK b s s_in ksk e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)} ⊆
      {f | ∃ j, f j ∈ bad j} := fun f hf => by
    by_contra hnot
    have hcoord (j : Fin ℓ) : ∃ e : Negacyclic ℤ d,
        (⟨(f j).1, (f j).2⟩ : Ciphertext d q).phase s =
          (2 ^ (j.val * b) : ZMod q) • s_in + castPoly e ∧
        ∀ i, |e.coeffs i| ≤ (B : ℤ) := not_not.mp fun hj => hnot ⟨j, hj⟩
    choose e he_ph he_bd using hcoord
    exact hf ⟨e, he_ph, he_bd⟩
  rw [kskLaw, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((Probability.PMF.toOuterMeasure_pi_exists_le _ bad).trans ?_)
  have hcoord (j : Fin ℓ) :
      (do
        let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
        let e ← errIntLaw.map (castPoly (q := q))
        return (a, a * s + (2 ^ (j.val * b) : ZMod q) • s_in + e)).toOuterMeasure (bad j) ≤
        (δ : ℝ≥0∞) := by
    simp only [pmf_norm, PMF.bind_map]
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (Probability.PMF.toOuterMeasure_bind_le_add errIntLaw _
        {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} (bad j) 0 fun e _ he => ?_).trans
        (by simpa only [add_zero] using herr)
    have hmem : (a, a * s + (2 ^ (j.val * b) : ZMod q) • s_in + castPoly e) ∉ bad j :=
      not_not.mpr ⟨e, by
        simp only [Ciphertext.phase]
        ring, not_not.mp he⟩
    simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right hmem, le_rfl]
  calc ∑ j : Fin ℓ, _ ≤ ∑ _j : Fin ℓ, (δ : ℝ≥0∞) := Finset.sum_le_sum fun j _ => hcoord j
    _ = (((ℓ : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) := by simp

/-- Tail union bound for a continuation `cont` sampling a single key-switching key from `kskLaw`:
if `errIntLaw` exceeds `ℓ_∞` bound `B` with probability at most `δ` and `cont ksk` triggers event
`ev` with probability at most `errRest` whenever `ksk` admits an `IsKSK` integer error vector
bounded by `B`, then the bound holds with total failure probability at most `ℓ * δ + errRest`. -/
theorem toOuterMeasure_kskLaw_bind_le {β : Type*} {d q ℓ b B : ℕ} [NeZero q]
    (errIntLaw : PMF (Negacyclic ℤ d)) (s s_in : Negacyclic (ZMod q) d)
    {δ : ℝ≥0} (herr : errIntLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤ δ)
    (ev : Set β) (cont : KeySwitchKey d q ℓ → PMF β) {errRest : ℝ≥0}
    (hgood : ∀ ksk, (∃ e : Fin ℓ → Negacyclic ℤ d,
      IsKSK b s s_in ksk e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)) →
      (cont ksk).toOuterMeasure ev ≤ errRest) :
    ((kskLaw ℓ b (errIntLaw.map (castPoly (q := q))) s s_in).bind cont).toOuterMeasure ev ≤
      ((ℓ : ℝ≥0) * δ + errRest : ℝ≥0) := by
  rw [ENNReal.coe_add]
  exact (Probability.PMF.toOuterMeasure_bind_le_add _ _ _ ev (errRest : ℝ≥0∞) fun ksk _ hk =>
    hgood ksk (not_not.mp hk)).trans
    (add_le_add (toOuterMeasure_kskLaw_bad_le errIntLaw s s_in herr) le_rfl)

/-- Tail union bound for a continuation `cont` sampling a finite indexed product of key-switching
keys via `Probability.PMF.pi` and `kskLaw`: sums the per-key digit-weighted bounds `ℓ k * δ k`
with the good-event continuation bound `errRest`. -/
theorem toOuterMeasure_pi_kskLaw_bind_le {ι β : Type*} [Fintype ι] {d : ℕ}
    {q ℓ : ι → ℕ} [∀ k, NeZero (q k)] (b B : ℕ)
    (errIntLaw : ι → PMF (Negacyclic ℤ d)) (s s_in : ∀ k, Negacyclic (ZMod (q k)) d)
    (δ : ι → ℝ≥0)
    (herr : ∀ k, (errIntLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤ δ k)
    (ev : Set β) (cont : (∀ k, KeySwitchKey d (q k) (ℓ k)) → PMF β) {errRest : ℝ≥0}
    (hgood : ∀ ks, (∀ k, ∃ e : Fin (ℓ k) → Negacyclic ℤ d,
      IsKSK b (s k) (s_in k) (ks k) e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)) →
      (cont ks).toOuterMeasure ev ≤ errRest) :
    ((Probability.PMF.pi fun k =>
      kskLaw (ℓ k) b ((errIntLaw k).map (castPoly (q := q k))) (s k) (s_in k)).bind
        cont).toOuterMeasure ev ≤
      ((∑ k : ι, (ℓ k : ℝ≥0) * δ k) + errRest : ℝ≥0) := by
  rw [ENNReal.coe_add]
  refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
    {ks | ¬ ∀ k, ∃ e : Fin (ℓ k) → Negacyclic ℤ d,
      IsKSK b (s k) (s_in k) (ks k) e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)} ev (errRest : ℝ≥0∞)
    fun ks _ hks => hgood ks (not_not.mp hks)).trans (add_le_add ?_ le_rfl)
  let bad (k : ι) : Set (KeySwitchKey d (q k) (ℓ k)) :=
    {ksk | ¬ ∃ e : Fin (ℓ k) → Negacyclic ℤ d,
      IsKSK b (s k) (s_in k) ksk e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)}
  have hsub : {ks : ∀ k, KeySwitchKey d (q k) (ℓ k) | ¬ ∀ k, ∃ e : Fin (ℓ k) → Negacyclic ℤ d,
      IsKSK b (s k) (s_in k) (ks k) e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)} ⊆
    {ks | ∃ k, ks k ∈ bad k} := fun _ h => not_forall.mp h
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((Probability.PMF.toOuterMeasure_pi_exists_le _ bad).trans ?_)
  push_cast
  exact Finset.sum_le_sum fun k _ => toOuterMeasure_kskLaw_bad_le (errIntLaw k) (s k) (s_in k)
    (herr k)

end Cslib.Crypto.RLWE
