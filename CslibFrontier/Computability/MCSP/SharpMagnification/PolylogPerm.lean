/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification.HighGirthDetector
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.Polynomial
import CslibFrontier.Probability.UniformEmbedding
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.Linarith

/-!
# Eulerian miss probability for polynomial Feistel permutations

Express the selected edge set as an event on an ordered tuple of distinct images.
Under a uniform permutation the high-girth estimate applies. Under iterated Feistel
permutations the probability increases by at most the statistical distance on this tuple.
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Crypto.LubyRackoff Cslib.Probability Finset
open scoped Cslib.Probability.PMF

/-- Rewrites an event on the image of a subset `S` under a random permutation family `π` as the
outer measure of an ordered-tuple event on `Fin S.card ↪ D`. -/
private theorem tuple_event_prob {D ι : Type} [Fintype ι] [Nonempty ι]
    {n : ℕ} (e : Fin n ≃ D) (S : Finset (Fin n)) (P : Finset (Fin n) → Prop)
    [DecidablePred P] (π : ι → Equiv.Perm D) :
    let x := (S.orderEmbOfFin rfl).toEmbedding.trans e.toEmbedding
    let E := {y : Fin S.card ↪ D | P (univ.image fun i => e.symm (y i))}
    (((PMF.uniformOfFintype ι).map fun i => x.trans (π i).toEmbedding).toOuterMeasure E).toReal =
      (#{i | P (S.image fun j => e.symm (π i (e j)))} : ℝ) / Fintype.card ι := by
  classical
  intro x E
  rw [PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  congr 3
  ext i
  simp only [mem_filter, mem_univ, true_and, Set.mem_preimage, E, Set.mem_ofPred_eq]
  change P (univ.image ((fun j => e.symm (π i (e j))) ∘ S.orderEmbOfFin rfl)) ↔ _
  rw [← Finset.image_image, S.image_orderEmbOfFin_univ rfl]

/-- A uniform `|S_x|`-embedding into `ZMod p × ZMod p` lands in an Eulerian edge set of a high-girth
graph `G` with probability at most `1 / (p ^ 2 - r_bound + (g - 1) / 2).choose ((g - 1) / 2)`. -/
theorem uniformTuple_eulerian_prob_le {p m g r_bound : ℕ} [Fact p.Prime]
    (e : Fin (p ^ 2) ≃ ZMod p × ZMod p) {G : SimpleGraph (Fin m)} (hcyc : (g : ℕ∞) ≤ G.egirth)
    {edgeMap : Fin (p ^ 2) → Sym2 (Fin m)} (hinj : Function.Injective edgeMap)
    (hmem : ∀ e', edgeMap e' ∈ G.edgeSet) {S_x : Finset (Fin (p ^ 2))}
    (hSx_ne : S_x.Nonempty) (hkr : S_x.card ≤ r_bound) :
    let x := (S_x.orderEmbOfFin rfl).toEmbedding.trans e.toEmbedding
    let E := {y : Fin S_x.card ↪ ZMod p × ZMod p |
      IsEulerianEdgeSet edgeMap (Finset.univ.image fun i => e.symm (y i))}
    let _ : Nonempty (Fin S_x.card ↪ ZMod p × ZMod p) := ⟨x⟩
    ((PMF.uniformOfFintype (Fin S_x.card ↪ ZMod p × ZMod p)).toOuterMeasure E).toReal ≤
      1 / (((p ^ 2 - r_bound + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) := by
  classical
  intro x E _
  have hmap : (PMF.uniformOfFintype (Equiv.Perm (ZMod p × ZMod p))).map
      (fun π => x.trans π.toEmbedding) =
      PMF.uniformOfFintype (Fin S_x.card ↪ ZMod p × ZMod p) :=
    uniformPerm_map_embedding_eq_uniform x
  rw [← hmap]
  refine (tuple_event_prob e S_x (IsEulerianEdgeSet edgeMap) id).trans_le ?_
  refine le_trans (le_of_eq ?_) (perm_eulerian_prob_le hcyc hinj hmem hSx_ne hkr)
  congr 2
  · exact congrArg Nat.cast (card_equiv (Equiv.permCongr e.symm) fun π => by
      simp only [mem_filter, mem_univ, true_and, id_eq]
      rfl)
  · simp [Fintype.card_perm, sq]

/-- **Iterated Luby–Rackoff Eulerian miss bound:** for a high-girth 1-detector on `Fin (p ^ 2)`
and any nonempty difference set `S_x` of size at most `r_bound` (`3 * r_bound ≤ rPoly`, `t ≥ 1`),
the probability that `feistel3IterPerm rPoly t ks` maps `S_x` to an Eulerian edge subset is at
most `1 / (p ^ 2 - r_bound + α).choose α + (1 / 2) * (2 * δ) ^ t`. -/
theorem feistel3IterPerm_eulerian_prob_le {p m g r_bound rPoly t : ℕ} [Fact p.Prime]
    (e : Fin (p ^ 2) ≃ ZMod p × ZMod p) {G : SimpleGraph (Fin m)} (hcyc : (g : ℕ∞) ≤ G.egirth)
    {edgeMap : Fin (p ^ 2) → Sym2 (Fin m)} (hinj : Function.Injective edgeMap)
    (hmem : ∀ e', edgeMap e' ∈ G.edgeSet) {S_x : Finset (Fin (p ^ 2))}
    (hSx_ne : S_x.Nonempty) (ht : 1 ≤ t) (hkr : S_x.card ≤ r_bound) (h3r : 3 * r_bound ≤ rPoly) :
    ((Finset.univ.filter fun ks : Fin t → Fin 3 → Fin rPoly → ZMod p =>
        IsEulerianEdgeSet edgeMap
          (S_x.image fun i => e.symm (feistel3IterPerm rPoly t ks (e i)))).card : ℝ) /
        (Fintype.card (Fin t → Fin 3 → Fin rPoly → ZMod p) : ℝ) ≤
      1 / (((p ^ 2 - r_bound + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
        (1 / 2 : ℝ) * (2 * (2 * (r_bound.choose 2 : ℝ) / p +
          (r_bound.choose 2 : ℝ) / p ^ 2)) ^ t := by
  classical
  let k := S_x.card
  let x := (S_x.orderEmbOfFin rfl).toEmbedding.trans e.toEmbedding
  let E := {y : Fin k ↪ ZMod p × ZMod p |
    IsEulerianEdgeSet edgeMap (Finset.univ.image fun i : Fin k => e.symm (y i))}
  let _ : Nonempty (Fin k ↪ ZMod p × ZMod p) := ⟨x⟩
  let μ := (PMF.uniformOfFintype (Fin t → Fin 3 → Fin rPoly → ZMod p)).map fun ks =>
    x.trans (feistel3IterPerm rPoly t ks).toEmbedding
  let q := PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)
  have hq : (q.toOuterMeasure E).toReal ≤
      1 / (((p ^ 2 - r_bound + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) :=
    uniformTuple_eulerian_prob_le e hcyc hinj hmem hSx_ne hkr
  have hevent := le_of_abs_le (Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist μ q E)
  refine (tuple_event_prob e S_x (IsEulerianEdgeSet edgeMap)
    (feistel3IterPerm rPoly t)).symm.trans_le ?_
  refine (show (μ.toOuterMeasure E).toReal ≤ (q.toOuterMeasure E).toReal + dist μ q by
    linarith).trans (add_le_add hq ?_)
  have hd := feistel3IterPerm_tuple_dist_le rPoly t k ht
    ((Nat.mul_le_mul_left 3 hkr).trans h3r) x
  simp only [ZMod.card] at hd
  refine hd.trans ?_
  have hch : (k.choose 2 : ℝ) ≤ (r_bound.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 hkr
  gcongr

end Cslib.MCSP.SharpMagnification
