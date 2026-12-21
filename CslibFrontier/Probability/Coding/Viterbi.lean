/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TrellisRate
public import CslibFrontier.Foundations.Data.Code.Trellis.Scoring
public import CslibFrontier.Probability.Product
import CslibFrontier.Foundations.Data.List.ZipSum

/-!
# Maximum-likelihood decoding on a trellis

For a finite-output memoryless channel, [Roth2006], §14.3, pp. 466–469, minimizes
a sum of negative log likelihoods. Here Viterbi multiplies probabilities in reverse
order of preference. In the additive notation for this monoid, addition multiplies
masses and zero is probability one. Zero likelihoods and ties require no special case.
-/

public section

namespace Cslib.Code.Trellis.Encoder

open Cslib.Probability OrderDual Additive
open scoped ENNReal

variable {σ α β Y : Type*} [Finite Y] {n : ℕ} (G : Encoder σ α β) (s : σ)
  (W : β → PMF Y) (y : Fin n → Y)

/-- Branch cost for a maximum-likelihood search. Higher mass has lower cost. -/
noncomputable def likelihoodCost (x : β) (z : Y) : Additive ℝ≥0∞ᵒᵈ :=
  ofMul (toDual (W x z))

private theorem cost_eq (u : List.Vector α n) :
    (List.zipWith (likelihoodCost W) (G.encode s u.toList) (List.ofFn y)).sum =
      ofMul (toDual (PMF.pi (W ∘ G.encodeBlock s u) y)) := by
  have hu : List.ofFn (G.encodeBlock s u) = G.encode s u.toList := by
    let v : List.Vector β n := ⟨G.encode s u.toList, by rw [length_encode, u.toList_length]⟩
    exact (List.Vector.toList_ofFn v.get).symm.trans
      (congrArg List.Vector.toList (List.Vector.ofFn_get v))
  rw [← hu, ← List.map_uncurry_zip_eq_zipWith, List.sum_map_zip_ofFn, PMF.pi_apply]
  simp only [Function.uncurry_apply_pair, likelihoodCost, Function.comp_apply]
  rw [← ofMul_prod]
  rfl

variable [DecidableEq σ] {states : List σ} {tags : List α} {T : Set σ}
  [DecidablePred (· ∈ T)]

/-- Whenever the chosen endpoints admit a path, Viterbi returns a word of greatest
likelihood among all words in the code. Taking `T = {s}` gives the cycle code of
[Roth2006], (14.11). Neither distinct outgoing labels nor losslessness is needed. -/
theorem exists_viterbi_maximum_likelihood (hs : ∀ i, i ∈ states) (ha : ∀ a, a ∈ tags)
    (hne : (G.blockCode s T n).Nonempty) :
    ∃ (p : Path σ α (Additive ℝ≥0∞ᵒᵈ)) (u : List.Vector α n),
      viterbi (fun t => decide (t ∈ T))
        ((List.ofFn y).map (encoderLayer states tags G (likelihoodCost W))) s = some p ∧
      p.labels = u.toList ∧ G.mtr s u.toList ∈ T ∧
      ∀ c ∈ G.blockCode s T n,
        PMF.pi (W ∘ c) y ≤ PMF.pi (W ∘ G.encodeBlock s u) y := by
  let accept := fun t => decide (t ∈ T)
  let layers := (List.ofFn y).map (encoderLayer states tags G (likelihoodCost W))
  have path (v : List.Vector α n) (h : G.mtr s v.toList ∈ T) :
      ∃ es, Valid accept s layers es ∧ es.map Branch.label = v.toList :=
    (G.exists_valid_iff (likelihoodCost W) hs ha).mpr
      ⟨by rw [v.toList_length, List.length_ofFn], decide_eq_true h⟩
  obtain ⟨_, v, hv, rfl⟩ := hne
  obtain ⟨es, he, _⟩ := path v hv
  obtain ⟨p, hp, _⟩ := he.exists_viterbi_le
  let u : List.Vector α n := ⟨p.labels, by
    rw [length_labels hp, show layers.length = n by simp [layers]]⟩
  obtain ⟨hvalid, hc, hmin⟩ := viterbi_optimal hp
  obtain ⟨ht, hcost⟩ := hvalid.encoder
  refine ⟨p, u, hp, rfl, of_decide_eq_true ht, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨xs, hx, heq⟩ := path z hz
  have hb := hmin xs hx
  rw [hc, pathCost, pathCost, hcost, hx.encoder.2, heq] at hb
  change (List.zipWith _ (G.encode s u.toList) _).sum ≤ _ at hb
  rw [G.cost_eq s W y u, G.cost_eq s W y z] at hb
  exact hb

end Cslib.Code.Trellis.Encoder
