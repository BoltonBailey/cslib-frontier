/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CountingBound
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.MachineLearning.UniformLearning.CIKK.Circuit
public import CslibFrontier.MachineLearning.UniformLearning.CIKK.PPoly
import CslibFrontier.Computability.Circuit.Boolean.BinaryCost
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Circuit.Support
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Density
import Mathlib.Data.Fintype.BigOperators

/-!
# Support Compression and Influence-Based Lifting for Circuit Learners

This module proves that every Boolean function of De Morgan circuit complexity at most `s` depends
on at most `s + 1` input coordinates
(`Cslib.MachineLearning.UniformLearning.exists_dependsOn_card_le_of_mem_computableFunctions`),
constructs deterministic heavy-influence coordinate detection samples
(`Cslib.MachineLearning.UniformLearning.exists_heavy_influence_samples`), and builds a
non-adaptive support-compressed wrapper around `cikkLearner` that hashes active high-influence
coordinates into `m₀ = O(s ^ 2)` buckets
(`Cslib.MachineLearning.UniformLearning.cikkCompressedBase`).

The influence-based support-compression and bucket-hashing construction here is original to this
library, built atop the library's `cikkLearner` steps after
[Carmosino, Impagliazzo, Kabanets and Kolokolova, Theorem 5.1, p. 10:19]
[CarmosinoImpagliazzoKabanetsKolokolova2016] and the non-adaptive circuit model
`QueryLearner.HasCircuit` after [Chen et al., Definition 3, p. 12]
[ChenHiraharaOliveiraPichRajgopalSanthanam2020].

Model boundaries and open gaps:
* **Non-uniform detector `xs`.** `exists_heavy_influence_samples` proves the existence of a
  deterministic sample family `xs` by the probabilistic method; `cikkCompressedBase` takes `xs` as
  a fixed parameter rather than sampling it uniformly.
* **Noncomputable learner and per-seed evaluation circuit.** `cikkCompressedBase` is noncomputable;
  `hasCircuit_cikkCompressedBase` produces a per-seed De Morgan evaluation circuit with no depth
  or uniform running-time (`IsOraclePPTOn`) certification (open on
  [#798](https://github.com/cslib-community/cslib-frontier/issues/798) and
  [#4634](https://github.com/cslib-community/cslib-frontier/issues/4634)).
* **Constant confidence on a single slice.** `learns_cikkCompressedBase` gives error `ε / 2` and
  failure at most `3 / 4` (success probability at least `1 / 4`) on a single input length `n` from
  a single dense hard slice `D` on `ℓ` bits; confidence boosting and asymptotic natural-property
  corollaries stay open on
  [#798](https://github.com/cslib-community/cslib-frontier/issues/798) and
  [#4635](https://github.com/cslib-community/cslib-frontier/issues/4635).

## Main definitions

* `Cslib.MachineLearning.UniformLearning.CikkCompressedSeed`: seed record for
  `cikkCompressedBase`, bundling the bucket hash, padding bits, and inner `cikkLearner` seed.
* `Cslib.MachineLearning.UniformLearning.cikkCompressedBase`: single-run non-adaptive
  support-compressed CIKK learner.
* `Cslib.MachineLearning.UniformLearning.cikkCompressedSeed`: seed distribution for
  `cikkCompressedBase`.

## Main results

* `Cslib.MachineLearning.UniformLearning.exists_dependsOn_card_le_of_mem_computableFunctions`:
  every function of De Morgan circuit complexity `≤ s` depends on at most `s + 1` variables.
* `Cslib.MachineLearning.UniformLearning.exists_heavy_influence_samples`: deterministic
  sample set detecting all coordinates of influence `≥ τ` across bounded-size circuits.
* `Cslib.MachineLearning.UniformLearning.hasCircuit_cikkCompressedBase`: non-adaptive
  circuit bound for `cikkCompressedBase`.
* `Cslib.MachineLearning.UniformLearning.learns_cikkCompressedBase`: constant-confidence
  (`1 / 4`) learning guarantee for `cikkCompressedBase`.

## References

* [M. L. Carmosino, R. Impagliazzo, V. Kabanets and A. Kolokolova,
  *Learning Algorithms from Natural Proofs*][CarmosinoImpagliazzoKabanetsKolokolova2016]
* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal and R. Santhanam,
  *Beyond Natural Proofs: Hardness Magnification and Locality*]
  [ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MachineLearning.UniformLearning
open Cslib.Probability Finset

/-! ### Coordinate support bound for De Morgan circuits -/

/-- Every `n`-bit Boolean function of De Morgan circuit complexity `≤ s` depends on at most
`s + 1` input coordinates. -/
theorem exists_dependsOn_card_le_of_mem_computableFunctions {n s : ℕ} {f : BooleanFunction n}
    (hf : f ∈ Boolean.computableFunctions n s) :
    ∃ S : Finset (Fin n), #S ≤ s + 1 ∧ DependsOn f (S : Set (Fin n)) := by
  obtain ⟨c, hc_comp, hc_size⟩ := Boolean.mem_computableFunctions.1 hf
  refine ⟨c.inputSupport, ?_, fun x y hxy => congrFun (hc_comp.dependsOn hxy) 0⟩
  have h1 := c.card_inputSupport_le_cost_binaryCost
  have h2 := c.program.cost_binaryCost_le
  have h3 : c.size = _ := rfl
  omega

/-! ### Hybrid influence bound, collision probability, and heavy-influence detection -/

private theorem uniformError_eq_card_div {n : ℕ} (f g : BooleanFunction n) :
    uniformError f g = (#{x : BitString n | f x ≠ g x} : ℝ) / (Fintype.card (BitString n) : ℝ) := by
  rw [uniformError, hammingDist, BitString.card, Fintype.card_fin]
  push_cast
  have heq : #{x : BitString n | g x ≠ f x} = #{x : BitString n | f x ≠ g x} := by
    congr 1; ext x; simp [ne_comm]
  rw [heq]

private theorem uniformError_tri {n : ℕ} (f g h : BooleanFunction n) :
    uniformError f h ≤ uniformError f g + uniformError g h := by
  simp only [uniformError, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le, add_comm]
  exact hammingDist_triangle h g f

private def restrictCoords {n : ℕ} (f : BooleanFunction n) (T : Finset (Fin n))
    (r : BitString n) : BooleanFunction n :=
  fun x => f fun i => if i ∈ T then x i else r i

private theorem expect_uniformError_restrictCoords_le {n : ℕ} (f : BooleanFunction n)
    (S T : Finset (Fin n)) (hdep : DependsOn f (S : Set (Fin n))) :
    (∑ r : BitString n, uniformError f (restrictCoords f T r)) /
      (Fintype.card (BitString n) : ℝ) ≤
      ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) := by
  classical
  suffices ∀ (U : Finset (Fin n)) (T : Finset (Fin n)), S \ T = U →
      (∑ r : BitString n, uniformError f (restrictCoords f T r)) /
        (Fintype.card (BitString n) : ℝ) ≤
        ∑ i ∈ U, BitString.influence i (fun x => BitString.signVal (f x)) by
    exact this (S \ T) T rfl
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro T hT
    have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.1 hT
    have hzero : ∀ r : BitString n, uniformError f (restrictCoords f T r) = 0 := fun r => by
      have heq : restrictCoords f T r = f := funext fun x =>
        hdep fun i hi => by simp [hsub hi]
      rw [heq, uniformError_self]
    simp [hzero]
  | @insert i₀ U hi₀ ih =>
    intro T hT
    let T' : Finset (Fin n) := insert i₀ T
    have hT' : S \ T' = U := by
      ext j
      simp only [Finset.mem_sdiff, T', Finset.mem_insert, not_or]
      have hmem : j ∈ S \ T ↔ j ∈ insert i₀ U := by rw [hT]
      simp only [Finset.mem_sdiff, Finset.mem_insert] at hmem
      constructor
      · rintro ⟨hjS, hjne, hjT⟩
        rcases hmem.1 ⟨hjS, hjT⟩ with rfl | hjU
        · exact absurd rfl hjne
        · exact hjU
      · intro hjU
        have hjne : j ≠ i₀ := fun h => hi₀ (h ▸ hjU)
        obtain ⟨hjS, hjT⟩ := hmem.2 (Or.inr hjU)
        exact ⟨hjS, hjne, hjT⟩
    have hih := ih T' hT'
    have htri : ∀ r : BitString n,
        uniformError f (restrictCoords f T r) ≤
          uniformError f (restrictCoords f T' r) +
          uniformError (restrictCoords f T' r) (restrictCoords f T r) := fun r =>
      uniformError_tri f (restrictCoords f T' r) (restrictCoords f T r)
    have hstep :
        (∑ r : BitString n, uniformError (restrictCoords f T' r) (restrictCoords f T r)) /
          (Fintype.card (BitString n) : ℝ) ≤
          BitString.influence i₀ (fun x => BitString.signVal (f x)) := by
      have hcard : (0 : ℝ) < Fintype.card (BitString n) := Nat.cast_pos.2 Fintype.card_pos
      have hsum_eq :
          (∑ r : BitString n, uniformError (restrictCoords f T' r) (restrictCoords f T r)) /
            (Fintype.card (BitString n) : ℝ) =
          (#{xr : BitString n × BitString n |
            restrictCoords f T' xr.2 xr.1 ≠ restrictCoords f T xr.2 xr.1} : ℝ) /
            (Fintype.card (BitString n × BitString n) : ℝ) := by
        have h1 : ∑ r : BitString n, uniformError (restrictCoords f T' r) (restrictCoords f T r) =
            (∑ r : BitString n,
              (#{x : BitString n | restrictCoords f T' r x ≠ restrictCoords f T r x} : ℝ)) /
              (Fintype.card (BitString n) : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ => uniformError_eq_card_div _ _
        rw [h1, div_div, Fintype.card_prod, Nat.cast_mul]
        congr 1; norm_cast
        simp_rw [Finset.card_filter]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [hsum_eq, BitString.influence_signVal_eq_dens, Finset.nnratCast_dens]
      let swapFun : BitString n × BitString n → BitString n × BitString n := fun ⟨x, r⟩ =>
        (fun j => if j ∈ T' then x j else r j, fun j => if j ∈ T' then r j else x j)
      have hswap_inv : Function.Involutive swapFun := fun ⟨x, r⟩ => Prod.ext
        (funext fun j => by by_cases hj : j ∈ T' <;> simp [swapFun, hj])
        (funext fun j => by by_cases hj : j ∈ T' <;> simp [swapFun, hj])
      let swap : BitString n × BitString n ≃ BitString n × BitString n := hswap_inv.toPerm
      have hcard_le :
          #{xr : BitString n × BitString n |
            restrictCoords f T' xr.2 xr.1 ≠ restrictCoords f T xr.2 xr.1} ≤
          #{y : BitString n | BitString.derivative i₀ (fun x => BitString.signVal (f x)) y ≠ 0} *
            Fintype.card (BitString n) := by
        have hsub :
            (Finset.univ.filter fun xr : BitString n × BitString n =>
              restrictCoords f T' xr.2 xr.1 ≠ restrictCoords f T xr.2 xr.1).map swap.toEmbedding ⊆
            (Finset.univ.filter fun y : BitString n =>
              BitString.derivative i₀ (fun x => BitString.signVal (f x)) y ≠ 0) ×ˢ
              (Finset.univ : Finset (BitString n)) := by
          intro p hp
          obtain ⟨⟨x, r⟩, hxr, rfl⟩ := Finset.mem_map.1 hp
          have hne : restrictCoords f T' r x ≠ restrictCoords f T r x := (Finset.mem_filter.1 hxr).2
          refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_univ _⟩
          rw [BitString.derivative_signVal_ne_zero_iff]
          have hi0T : i₀ ∉ T :=
            (Finset.mem_sdiff.1 (by rw [hT]; exact Finset.mem_insert_self i₀ U)).2
          have hi0T' : i₀ ∈ T' := Finset.mem_insert_self i₀ T
          have hxr_ne : x i₀ ≠ r i₀ := by
            intro heq
            apply hne
            simp only [restrictCoords]; congr 1; funext j
            by_cases hj : j = i₀
            · subst j; simp [hi0T', hi0T, heq]
            · simp [T', hj]
          have hupd : Function.update (fun j => if j ∈ T' then x j else r j) i₀
              (!(if i₀ ∈ T' then x i₀ else r i₀)) =
              fun j => if j ∈ T then x j else r j := by
            funext j
            by_cases hj : j = i₀
            · subst j
              simp only [Function.update_self, hi0T', hi0T, ↓reduceIte]
              cases hx : x i₀ <;> cases hr : r i₀ <;> simp_all
            · simp [T', hj]
          simpa only [swap, swapFun, Function.Involutive.coe_toPerm, Equiv.coe_toEmbedding,
            hupd, restrictCoords] using hne.symm
        calc #{xr : BitString n × BitString n |
              restrictCoords f T' xr.2 xr.1 ≠ restrictCoords f T xr.2 xr.1}
            = #((Finset.univ.filter fun xr : BitString n × BitString n =>
                restrictCoords f T' xr.2 xr.1 ≠ restrictCoords f T xr.2 xr.1).map
                swap.toEmbedding) := (Finset.card_map _).symm
          _ ≤ #((Finset.univ.filter fun y : BitString n =>
                BitString.derivative i₀ (fun x => BitString.signVal (f x)) y ≠ 0) ×ˢ
                (Finset.univ : Finset (BitString n))) := Finset.card_le_card hsub
          _ = #{y : BitString n |
                BitString.derivative i₀ (fun x => BitString.signVal (f x)) y ≠ 0} *
                Fintype.card (BitString n) := by rw [Finset.card_product, Finset.card_univ]
      rw [Fintype.card_prod, Nat.cast_mul]
      have hcast : (#{xr : BitString n × BitString n |
            restrictCoords f T' xr.2 xr.1 ≠ restrictCoords f T xr.2 xr.1} : ℝ) ≤
          (#{y : BitString n |
            BitString.derivative i₀ (fun x => BitString.signVal (f x)) y ≠ 0} : ℝ) *
            (Fintype.card (BitString n) : ℝ) := by exact_mod_cast hcard_le
      rw [div_le_div_iff₀ (by positivity) hcard]
      nlinarith
    rw [Finset.sum_insert hi₀]
    have hsplit :
        (∑ r : BitString n, uniformError f (restrictCoords f T r)) /
          (Fintype.card (BitString n) : ℝ) ≤
        (∑ r : BitString n, uniformError f (restrictCoords f T' r)) /
          (Fintype.card (BitString n) : ℝ) +
        (∑ r : BitString n, uniformError (restrictCoords f T' r) (restrictCoords f T r)) /
          (Fintype.card (BitString n) : ℝ) := by
      rw [← add_div, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => htri r) (Nat.cast_nonneg _)
    linarith

private theorem card_not_injOn_le {n m₀ J : ℕ} (S : Finset (Fin n)) (hSJ : #S ≤ J) :
    (#{h : Fin n → Fin m₀ | ¬Set.InjOn h (S : Set (Fin n))} : ℝ) * (m₀ : ℝ) ≤
      (J : ℝ) ^ 2 * (Fintype.card (Fin n → Fin m₀) : ℝ) := by
  classical
  let pairs : Finset (Fin n × Fin n) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  have hsub : (Finset.univ.filter fun h : Fin n → Fin m₀ => ¬Set.InjOn h (S : Set (Fin n))) ⊆
      pairs.biUnion fun p => Finset.univ.filter fun h : Fin n → Fin m₀ => h p.1 = h p.2 := by
    intro h hh
    have hnot : ¬Set.InjOn h (S : Set (Fin n)) := (Finset.mem_filter.1 hh).2
    unfold Set.InjOn at hnot
    push Not at hnot
    obtain ⟨u, hu, v, hv, heq, hne⟩ := hnot
    exact Finset.mem_biUnion.2 ⟨(u, v),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, hne⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩⟩
  have hpair_card : ∀ p ∈ pairs,
      #{h : Fin n → Fin m₀ | h p.1 = h p.2} * m₀ = Fintype.card (Fin n → Fin m₀) := by
    intro ⟨u, v⟩ hp
    have huv : u ≠ v := (Finset.mem_filter.1 hp).2
    let e : (Fin n → Fin m₀) ≃ ({i : Fin n // i ≠ v} → Fin m₀) × Fin m₀ :=
      { toFun := fun h => (fun i => h i.val, h v)
        invFun := fun p i => if hi : i = v then p.2 else p.1 ⟨i, hi⟩
        left_inv := fun h => funext fun i => by by_cases hi : i = v <;> simp [hi]
        right_inv := fun ⟨f, y⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (by simp) }
    have h1 : #{h : Fin n → Fin m₀ | h u = h v} =
        Fintype.card ({i : Fin n // i ≠ v} → Fin m₀) := by
      have heq : (Finset.univ.filter fun h : Fin n → Fin m₀ => h u = h v).card =
          Fintype.card {h : Fin n → Fin m₀ // h u = h v} := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
      rw [heq]
      refine Fintype.card_congr
        { toFun := fun ⟨h, _⟩ i => h i.val
          invFun := fun f => ⟨fun i => if hi : i = v then f ⟨u, huv⟩ else f ⟨i, hi⟩,
            by simp [huv]⟩
          left_inv := fun ⟨h, hh⟩ => Subtype.ext (funext fun i => by
            by_cases hi : i = v
            · subst hi; simp [hh]
            · simp [hi])
          right_inv := fun f => funext fun ⟨i, hi⟩ => by simp [hi] }
    rw [h1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  have hnat : #{h : Fin n → Fin m₀ | ¬Set.InjOn h (S : Set (Fin n))} * m₀ ≤
      J ^ 2 * Fintype.card (Fin n → Fin m₀) := by
    calc #{h : Fin n → Fin m₀ | ¬Set.InjOn h (S : Set (Fin n))} * m₀
        ≤ (∑ p ∈ pairs, #{h : Fin n → Fin m₀ | h p.1 = h p.2}) * m₀ :=
          Nat.mul_le_mul_right m₀ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ p ∈ pairs, #{h : Fin n → Fin m₀ | h p.1 = h p.2} * m₀ := Finset.sum_mul _ _ _
      _ = ∑ _p ∈ pairs, Fintype.card (Fin n → Fin m₀) := Finset.sum_congr rfl hpair_card
      _ = #pairs * Fintype.card (Fin n → Fin m₀) := by simp
      _ ≤ J ^ 2 * Fintype.card (Fin n → Fin m₀) := by
          apply Nat.mul_le_mul_right
          calc #pairs ≤ #(S ×ˢ S) := Finset.card_filter_le _ _
            _ = #S * #S := Finset.card_product _ _
            _ ≤ J * J := Nat.mul_le_mul hSJ hSJ
            _ = J ^ 2 := (sq J).symm
  exact_mod_cast hnat

/-- Existence of a deterministic influence-estimation sample set `xs : Fin M → BitString n`
catching every coordinate with influence `≥ τ` for every `f ∈ Boolean.computableFunctions n s`. -/
theorem exists_heavy_influence_samples (n s : ℕ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    let M := ⌈((computableFunctionsLogBound n s : ℝ) + (n : ℝ) + 2) / τ⌉₊
    ∃ xs : Fin M → BitString n,
      ∀ f ∈ Boolean.computableFunctions n s, ∀ i : Fin n,
        τ ≤ BitString.influence i (fun x => BitString.signVal (f x)) →
          ∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t) := by
  classical
  intro M
  let C := Boolean.computableFunctions n s
  have hfin : C.Finite := Set.toFinite C
  let heavy : Finset (BooleanFunction n × Fin n) :=
    (hfin.toFinset ×ˢ Finset.univ).filter fun fi =>
      τ ≤ BitString.influence fi.2 (fun x => BitString.signVal (fi.1 x))
  let Bad : Finset (Fin M → BitString n) :=
    heavy.biUnion fun fi =>
      Finset.univ.filter fun xs : Fin M → BitString n =>
        ∀ t : Fin M, fi.1 (Function.update (xs t) fi.2 (!(xs t fi.2))) = fi.1 (xs t)
  have hBad_lt : (#Bad : ℝ) < (Fintype.card (Fin M → BitString n) : ℝ) := by
    have hcardM : (0 : ℝ) < Fintype.card (Fin M → BitString n) := Nat.cast_pos.2 Fintype.card_pos
    have hM_mul : (computableFunctionsLogBound n s : ℝ) + (n : ℝ) + 2 ≤ τ * (M : ℝ) := by
      have := (div_le_iff₀ hτ0).1 (Nat.le_ceil
        (((computableFunctionsLogBound n s : ℝ) + (n : ℝ) + 2) / τ))
      linarith
    have hexp : (1 - τ) ^ M ≤
        Real.exp (-((computableFunctionsLogBound n s : ℝ) + (n : ℝ) + 2)) :=
      Real.one_sub_pow_le_exp hτ1 (by linarith)
    have hterm : ∀ fi ∈ heavy,
        (#{xs : Fin M → BitString n |
            ∀ t : Fin M, fi.1 (Function.update (xs t) fi.2 (!(xs t fi.2))) = fi.1 (xs t)} : ℝ) /
          (Fintype.card (Fin M → BitString n) : ℝ) ≤ (1 - τ) ^ M := by
      intro ⟨f, i⟩ hfi
      have hinf : τ ≤ BitString.influence i (fun x => BitString.signVal (f x)) :=
        (Finset.mem_filter.1 hfi).2
      have hcard_eq :
          (#{xs : Fin M → BitString n |
              ∀ t : Fin M, f (Function.update (xs t) i (!(xs t i))) = f (xs t)} : ℝ) /
            (Fintype.card (Fin M → BitString n) : ℝ) =
          (1 - BitString.influence i (fun x => BitString.signVal (f x))) ^ M := by
        let Good := {x : BitString n // f (Function.update x i (!x i)) = f x}
        let e : {xs : Fin M → BitString n //
            ∀ t, f (Function.update (xs t) i (!(xs t i))) = f (xs t)} ≃ (Fin M → Good) :=
          { toFun := fun ⟨xs, h⟩ t => ⟨xs t, h t⟩
            invFun := fun h => ⟨fun t => (h t).val, fun t => (h t).property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hnum : #{xs : Fin M → BitString n |
            ∀ t : Fin M, f (Function.update (xs t) i (!(xs t i))) = f (xs t)} =
            (#{x : BitString n | f (Function.update x i (!x i)) = f x}) ^ M := by
          have h1 : #{xs : Fin M → BitString n |
              ∀ t : Fin M, f (Function.update (xs t) i (!(xs t i))) = f (xs t)} =
              Fintype.card {xs : Fin M → BitString n //
                ∀ t, f (Function.update (xs t) i (!(xs t i))) = f (xs t)} := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
          have h2 : #{x : BitString n | f (Function.update x i (!x i)) = f x} =
              Fintype.card Good := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
          rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, h2]
        have hden : Fintype.card (Fin M → BitString n) = (Fintype.card (BitString n)) ^ M := by
          rw [Fintype.card_fun, Fintype.card_fin]
        rw [hnum, hden]; push_cast; rw [← div_pow]; congr 1
        rw [BitString.influence_signVal_eq_dens, Finset.nnratCast_dens]
        have hsplit := Finset.dens_filter_add_dens_filter_not_eq_dens
          (s := (Finset.univ : Finset (BitString n)))
          fun x => BitString.derivative i (fun x => BitString.signVal (f x)) x ≠ 0
        simp only [Finset.dens_univ] at hsplit
        have hcast :
            (Finset.dens {x : BitString n |
              BitString.derivative i (fun x => BitString.signVal (f x)) x ≠ 0} : ℝ) +
            (Finset.dens {x : BitString n |
              ¬(BitString.derivative i (fun x => BitString.signVal (f x)) x ≠ 0)} : ℝ) = 1 := by
          exact_mod_cast hsplit
        have hfilt : (Finset.univ.filter fun x : BitString n =>
            f (Function.update x i (!x i)) = f x) =
            Finset.univ.filter fun x : BitString n =>
              ¬(BitString.derivative i (fun x => BitString.signVal (f x)) x ≠ 0) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            BitString.derivative_signVal_ne_zero_iff, ne_eq, not_not]
        rw [hfilt]
        simp only [Finset.nnratCast_dens] at hcast
        linarith
      rw [hcard_eq]
      have hnn : 0 ≤ 1 - BitString.influence i (fun x => BitString.signVal (f x)) := by
        linarith [BitString.influence_signVal_le_one f i]
      exact pow_le_pow_left₀ hnn (by linarith) M
    have hcard_heavy : (#heavy : ℝ) ≤ (2 : ℝ) ^ (computableFunctionsLogBound n s + n) := by
      have hnat : #heavy ≤ 2 ^ (computableFunctionsLogBound n s + n) :=
        calc #heavy ≤ #(hfin.toFinset ×ˢ (Finset.univ : Finset (Fin n))) :=
              Finset.card_filter_le _ _
          _ = #hfin.toFinset * n := by simp
          _ = C.ncard * n := by rw [← Set.ncard_eq_toFinset_card C hfin]
          _ ≤ 2 ^ computableFunctionsLogBound n s * 2 ^ n :=
              Nat.mul_le_mul (card_computableFunctions_le_two_pow n s) (Nat.lt_two_pow_self).le
          _ = 2 ^ (computableFunctionsLogBound n s + n) := (pow_add _ _ _).symm
      exact_mod_cast hnat
    have h2e : (2 : ℝ) ^ (computableFunctionsLogBound n s + n) ≤
        Real.exp ((computableFunctionsLogBound n s : ℝ) + (n : ℝ)) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (computableFunctionsLogBound n s + n)
          ≤ (Real.exp 1) ^ (computableFunctionsLogBound n s + n) :=
            pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp ((computableFunctionsLogBound n s : ℝ) + (n : ℝ)) := by
            rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    have hlt1 : (#Bad : ℝ) / (Fintype.card (Fin M → BitString n) : ℝ) < 1 := by
      have h1 : (#Bad : ℝ) ≤ ∑ fi ∈ heavy,
          (#{xs : Fin M → BitString n |
            ∀ t : Fin M, fi.1 (Function.update (xs t) fi.2 (!(xs t fi.2))) = fi.1 (xs t)} : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (#Bad : ℝ) / (Fintype.card (Fin M → BitString n) : ℝ)
          ≤ (∑ fi ∈ heavy,
              (#{xs : Fin M → BitString n |
                ∀ t : Fin M, fi.1 (Function.update (xs t) fi.2 (!(xs t fi.2))) =
                  fi.1 (xs t)} : ℝ)) /
              (Fintype.card (Fin M → BitString n) : ℝ) :=
            div_le_div_of_nonneg_right h1 hcardM.le
        _ = ∑ fi ∈ heavy,
              (#{xs : Fin M → BitString n |
                ∀ t : Fin M, fi.1 (Function.update (xs t) fi.2 (!(xs t fi.2))) =
                  fi.1 (xs t)} : ℝ) /
              (Fintype.card (Fin M → BitString n) : ℝ) := Finset.sum_div _ _ _
        _ ≤ ∑ _fi ∈ heavy, (1 - τ) ^ M := Finset.sum_le_sum hterm
        _ = (#heavy : ℝ) * (1 - τ) ^ M := by simp
        _ ≤ (2 : ℝ) ^ (computableFunctionsLogBound n s + n) *
              Real.exp (-((computableFunctionsLogBound n s : ℝ) + (n : ℝ) + 2)) :=
            mul_le_mul hcard_heavy hexp (pow_nonneg (by linarith) M) (by positivity)
        _ ≤ Real.exp ((computableFunctionsLogBound n s : ℝ) + (n : ℝ)) *
              Real.exp (-((computableFunctionsLogBound n s : ℝ) + (n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
        _ = Real.exp (-2) := by rw [← Real.exp_add]; ring_nf
        _ < Real.exp 0 := Real.exp_lt_exp.2 (by norm_num)
        _ = 1 := Real.exp_zero
    exact (div_lt_one hcardM).1 hlt1
  have hex : ∃ xs : Fin M → BitString n, xs ∉ Bad := by
    by_contra hall
    push Not at hall
    have heq : Bad = Finset.univ := Finset.eq_univ_iff_forall.2 hall
    rw [heq, Finset.card_univ] at hBad_lt
    exact lt_irrefl _ hBad_lt
  obtain ⟨xs, hxs⟩ := hex
  refine ⟨xs, fun f hf i hinf => ?_⟩
  by_contra hall
  push Not at hall
  exact hxs (Finset.mem_biUnion.2 ⟨(f, i),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hfin.mem_toFinset.2 hf, Finset.mem_univ i⟩, hinf⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hall⟩⟩)

/-! ### Bucket lifting map and compressed CIKK base learner -/

/-- Bucket lifting map: maps `x : BitString n` to `BitString m₀` by routing each active coordinate
`i` (`inT i = true`) to bucket `h i`, filling empty buckets with `r b`. -/
private def liftInput {n m₀ : ℕ} (h : Fin n → Fin m₀) (inT : BitString n) (r : BitString m₀)
    (x : BitString n) : BitString m₀ :=
  fun b =>
    if ∃ i : Fin n, h i = b ∧ inT i = true then
      decide (∃ i : Fin n, h i = b ∧ inT i = true ∧ x i = true)
    else
      r b

/-- Exact error decomposition for `liftInput`: if `f` depends on `S`, `h` is injective on `S`, and
`inT` is supported inside `S`, then `𝔼 r, uniformError f (g ∘ liftInput h inT r) ≤
uniformError (fun y => f (y ∘ h)) g + ∑ i ∈ S \ T, influence i f`. -/
private theorem expect_uniformError_liftInput_le {n m₀ : ℕ} (f : BooleanFunction n)
    (g : BooleanFunction m₀) (S : Finset (Fin n)) (hdep : DependsOn f (S : Set (Fin n)))
    (h : Fin n → Fin m₀) (hinj : Set.InjOn h (S : Set (Fin n))) (inT : BitString n)
    (hTsub : ∀ i, inT i = true → i ∈ S) :
    let T : Finset (Fin n) := Finset.univ.filter fun i => inT i = true
    (∑ r : BitString m₀, uniformError f (fun x => g (liftInput h inT r x))) /
      (Fintype.card (BitString m₀) : ℝ) ≤
      uniformError (fun y => f (y ∘ h)) g +
        ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) := by
  classical
  intro T
  have hTS : T ⊆ S := fun i hi => hTsub i (Finset.mem_filter.1 hi).2
  have hcomp_eq (r : BitString m₀) (x : BitString n) :
      f (liftInput h inT r x ∘ h) = restrictCoords f T (r ∘ h) x := by
    refine hdep fun i hi => ?_
    simp only [Function.comp_apply, liftInput]
    by_cases hiT : i ∈ T
    · have hinTi : inT i = true := (Finset.mem_filter.1 hiT).2
      have hex : ∃ j : Fin n, h j = h i ∧ inT j = true := ⟨i, rfl, hinTi⟩
      simp only [hiT, hex, ↓reduceIte]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hjh, hjT, hjx⟩
        have hji : j = i := hinj (hTsub j hjT) hi hjh
        rwa [hji] at hjx
      · intro hx; exact ⟨i, rfl, hinTi, hx⟩
    · have hno : ¬∃ j : Fin n, h j = h i ∧ inT j = true := by
        rintro ⟨j, hjh, hjT⟩
        have hji : j = i := hinj (hTsub j hjT) hi hjh
        exact hiT (Finset.mem_filter.2 ⟨Finset.mem_univ _, hji ▸ hjT⟩)
      simp only [hiT, hno, ↓reduceIte]
  have hpush_g :
      (∑ r : BitString m₀, uniformError (fun x => f (liftInput h inT r x ∘ h))
        (fun x => g (liftInput h inT r x))) / (Fintype.card (BitString m₀) : ℝ) =
      uniformError (fun y => f (y ∘ h)) g := by
    let swapFun : BitString n × BitString m₀ → BitString n × BitString m₀ := fun ⟨x, r⟩ =>
      (fun i => if i ∈ T then r (h i) else x i, liftInput h inT r x)
    have hswap_inv : Function.Involutive swapFun := fun ⟨x, r⟩ => by
      refine Prod.ext (funext fun i => ?_) (funext fun b => ?_)
      · by_cases hiT : i ∈ T
        · have hinTi : inT i = true := (Finset.mem_filter.1 hiT).2
          simp only [swapFun, hiT, ↓reduceIte, liftInput]
          have hex : ∃ j : Fin n, h j = h i ∧ inT j = true := ⟨i, rfl, hinTi⟩
          simp only [hex, ↓reduceIte]
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          constructor
          · rintro ⟨j, hjh, hjT, hjx⟩
            have hji : j = i := hinj (hTsub j hjT) (hTS hiT) hjh
            rwa [hji] at hjx
          · intro hx; exact ⟨i, rfl, hinTi, hx⟩
        · simp [swapFun, hiT]
      · simp only [swapFun, liftInput]
        by_cases hex : ∃ i : Fin n, h i = b ∧ inT i = true
        · obtain ⟨i₀, hi0h, hi0T⟩ := hex
          have hi0mem : i₀ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0T⟩
          have hex' : ∃ i : Fin n, h i = b ∧ inT i = true := ⟨i₀, hi0h, hi0T⟩
          simp only [hex', ↓reduceIte]
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          constructor
          · rintro ⟨j, hjh, hjT, hjv⟩
            have hjmem : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hjT⟩
            simp only [hjmem, ↓reduceIte] at hjv
            rwa [hjh] at hjv
          · intro hrb; exact ⟨i₀, hi0h, hi0T, by simp [hi0mem, hi0h, hrb]⟩
        · simp [hex]
    let swapXR : BitString n × BitString m₀ ≃ BitString n × BitString m₀ := hswap_inv.toPerm
    have hcard_eq :
        #{xr : BitString n × BitString m₀ |
          f (liftInput h inT xr.2 xr.1 ∘ h) ≠ g (liftInput h inT xr.2 xr.1)} =
        Fintype.card (BitString n) * #{y : BitString m₀ | f (y ∘ h) ≠ g y} := by
      have h1 : #{xr : BitString n × BitString m₀ |
            f (liftInput h inT xr.2 xr.1 ∘ h) ≠ g (liftInput h inT xr.2 xr.1)} =
          #{xy : BitString n × BitString m₀ | f (xy.2 ∘ h) ≠ g xy.2} := by
        refine Finset.card_equiv swapXR fun ⟨x, r⟩ => ?_
        rw [Finset.mem_filter, Finset.mem_filter]
        simp [swapXR, swapFun]
      rw [h1]
      have hprod : (Finset.univ.filter fun xy : BitString n × BitString m₀ =>
            f (xy.2 ∘ h) ≠ g xy.2) =
          (Finset.univ : Finset (BitString n)) ×ˢ
            (Finset.univ.filter fun y : BitString m₀ => f (y ∘ h) ≠ g y) := by
        ext ⟨x, y⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ]
    have hsum1 :
        (∑ r : BitString m₀, uniformError (fun x => f (liftInput h inT r x ∘ h))
          (fun x => g (liftInput h inT r x))) / (Fintype.card (BitString m₀) : ℝ) =
        (#{xr : BitString n × BitString m₀ |
          f (liftInput h inT xr.2 xr.1 ∘ h) ≠ g (liftInput h inT xr.2 xr.1)} : ℝ) /
          ((Fintype.card (BitString n) : ℝ) * (Fintype.card (BitString m₀) : ℝ)) := by
      have hsub_sum :
          ∑ r : BitString m₀, uniformError (fun x => f (liftInput h inT r x ∘ h))
            (fun x => g (liftInput h inT r x)) =
          (∑ r : BitString m₀, (#{x : BitString n |
            f (liftInput h inT r x ∘ h) ≠ g (liftInput h inT r x)} : ℝ)) /
            (Fintype.card (BitString n) : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => uniformError_eq_card_div _ _
      rw [hsub_sum, div_div]
      congr 1; norm_cast
      simp_rw [Finset.card_filter]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hsum1, hcard_eq, Nat.cast_mul, uniformError_eq_card_div]
    have hn_ne : (Fintype.card (BitString n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hm_ne : (Fintype.card (BitString m₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
  have hpush_r :
      (∑ r : BitString m₀, uniformError f (restrictCoords f T (r ∘ h))) /
        (Fintype.card (BitString m₀) : ℝ) =
      (∑ r' : BitString n, uniformError f (restrictCoords f T r')) /
        (Fintype.card (BitString n) : ℝ) := by
    let hS : Finset (Fin m₀) := S.image h
    have hrestrict_S : ∀ r₁ r₂ : BitString n, (∀ i ∈ S, r₁ i = r₂ i) →
        uniformError f (restrictCoords f T r₁) = uniformError f (restrictCoords f T r₂) := by
      intro r₁ r₂ hr; congr 1; funext x
      refine hdep fun i hi => ?_
      split_ifs <;> simp [hr i hi]
    let eS : S ≃ hS :=
      { toFun := fun i => ⟨h i.val, Finset.mem_image.2 ⟨i.val, i.property, rfl⟩⟩
        invFun := fun b =>
          let ex := Finset.mem_image.1 b.property
          ⟨ex.choose, ex.choose_spec.1⟩
        left_inv := fun ⟨i, hi⟩ => Subtype.ext <| by
          have ex := Finset.mem_image.1 (Finset.mem_image.2 ⟨i, hi, rfl⟩ : h i ∈ hS)
          exact hinj ex.choose_spec.1 hi ex.choose_spec.2
        right_inv := fun ⟨b, hb⟩ => Subtype.ext <| (Finset.mem_image.1 hb).choose_spec.2 }
    let splitM : BitString m₀ ≃ (hS → Bool) × ({b : Fin m₀ // b ∉ hS} → Bool) :=
      { toFun := fun r => (fun b => r b.val, fun b => r b.val)
        invFun := fun p b => if hb : b ∈ hS then p.1 ⟨b, hb⟩ else p.2 ⟨b, hb⟩
        left_inv := fun r => funext fun b => by by_cases hb : b ∈ hS <;> simp [hb]
        right_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun ⟨b, hb⟩ => by simp [hb])
          (funext fun ⟨b, hb⟩ => by simp [hb]) }
    let splitN : BitString n ≃ (S → Bool) × ({i : Fin n // i ∉ S} → Bool) :=
      { toFun := fun r => (fun i => r i.val, fun i => r i.val)
        invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
        left_inv := fun r => funext fun i => by by_cases hi : i ∈ S <;> simp [hi]
        right_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
          (funext fun ⟨i, hi⟩ => by simp [hi]) }
    let valS (u : S → Bool) : ℝ :=
      uniformError f (restrictCoords f T fun i => if hi : i ∈ S then u ⟨i, hi⟩ else false)
    have hLHS :
        (∑ r : BitString m₀, uniformError f (restrictCoords f T (r ∘ h))) /
          (Fintype.card (BitString m₀) : ℝ) =
        (∑ u : S → Bool, valS u) / (Fintype.card (S → Bool) : ℝ) := by
      rw [← Equiv.sum_comp splitM.symm, Fintype.sum_prod_type]
      have hinner : ∀ (u : hS → Bool) (v : {b : Fin m₀ // b ∉ hS} → Bool),
          uniformError f (restrictCoords f T (splitM.symm (u, v) ∘ h)) =
            valS (fun i => u (eS i)) := fun u v =>
        hrestrict_S _ _ fun i hi => by
          have hmem : h i ∈ hS := Finset.mem_image.2 ⟨i, hi, rfl⟩
          simp [splitM, eS, hi, hmem]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Fintype.card_congr splitM, Fintype.card_prod, Nat.cast_mul]
      have hcard_e : Fintype.card (hS → Bool) = Fintype.card (S → Bool) :=
        Fintype.card_congr (Equiv.arrowCongr eS.symm (Equiv.refl Bool))
      have hsum_e : ∑ u : hS → Bool, valS (fun i => u (eS i)) = ∑ u : S → Bool, valS u :=
        Equiv.sum_comp (Equiv.arrowCongr eS.symm (Equiv.refl Bool)) valS
      rw [hsum_e, hcard_e]
      have hne : (Fintype.card ({b : Fin m₀ // b ∉ hS} → Bool) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 Fintype.card_ne_zero
      field_simp
    have hRHS :
        (∑ r' : BitString n, uniformError f (restrictCoords f T r')) /
          (Fintype.card (BitString n) : ℝ) =
        (∑ u : S → Bool, valS u) / (Fintype.card (S → Bool) : ℝ) := by
      rw [← Equiv.sum_comp splitN.symm, Fintype.sum_prod_type]
      have hinner : ∀ (u : S → Bool) (v : {i : Fin n // i ∉ S} → Bool),
          uniformError f (restrictCoords f T (splitN.symm (u, v))) = valS u := fun u v =>
        hrestrict_S _ _ fun i hi => by simp [splitN, hi]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Fintype.card_congr splitN, Fintype.card_prod, Nat.cast_mul]
      have hne : (Fintype.card ({i : Fin n // i ∉ S} → Bool) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 Fintype.card_ne_zero
      field_simp
    rw [hLHS, hRHS]
  have htri : ∀ r : BitString m₀,
      uniformError f (fun x => g (liftInput h inT r x)) ≤
        uniformError (fun x => f (liftInput h inT r x ∘ h)) (fun x => g (liftInput h inT r x)) +
        uniformError f (restrictCoords f T (r ∘ h)) := fun r => by
    have h1 := uniformError_tri f (fun x => f (liftInput h inT r x ∘ h))
      (fun x => g (liftInput h inT r x))
    have h2 : (fun x => f (liftInput h inT r x ∘ h)) = restrictCoords f T (r ∘ h) :=
      funext (hcomp_eq r)
    rw [h2] at h1 ⊢; linarith
  have havg_le :
      (∑ r : BitString m₀, uniformError f (fun x => g (liftInput h inT r x))) /
        (Fintype.card (BitString m₀) : ℝ) ≤
      (∑ r : BitString m₀, uniformError (fun x => f (liftInput h inT r x ∘ h))
        (fun x => g (liftInput h inT r x))) / (Fintype.card (BitString m₀) : ℝ) +
      (∑ r : BitString m₀, uniformError f (restrictCoords f T (r ∘ h))) /
        (Fintype.card (BitString m₀) : ℝ) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => htri r) (Nat.cast_nonneg _)
  calc _ ≤ _ := havg_le
    _ = uniformError (fun y => f (y ∘ h)) g +
          (∑ r' : BitString n, uniformError f (restrictCoords f T r')) /
            (Fintype.card (BitString n) : ℝ) := by rw [hpush_g, hpush_r]
    _ ≤ uniformError (fun y => f (y ∘ h)) g +
          ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) :=
        add_le_add le_rfl (expect_uniformError_restrictCoords_le f S T hdep)

/-- Seed for `cikkCompressedBase`: a bucket hash routing each of the `n` input coordinates into
`m₀` buckets, random padding bits for empty buckets, and an inner seed for `cikkLearner` on `m₀`
bits at confidence parameter `3`. -/
structure CikkCompressedSeed (n m₀ ℓ e' g : ℕ) where
  /-- Bucket hash assigning each input coordinate to one of `m₀` buckets. -/
  hash : Fin n → Fin m₀
  /-- Padding bits used for empty buckets. -/
  pad : BitString m₀
  /-- Inner seed for `cikkLearner m₀ ℓ e' g 3`. -/
  inner : CikkSeedType m₀ ℓ e' g 3

private noncomputable def cikkQueryPts (m₀ ℓ e' g : ℕ) (test : BitString (2 ^ ℓ) → Bool)
    (ω : CikkSeedType m₀ ℓ e' g 3) : List (BitString m₀) :=
  List.ofFn (hasCircuit_cikkLearner_two_pow m₀ ℓ e' g 3 test ω).choose

private theorem eval_cikkLearner_congr {m₀ ℓ e' g : ℕ}
    (test : BitString (2 ^ ℓ) → Bool) (ω : CikkSeedType m₀ ℓ e' g 3)
    {f₁ f₂ : BooleanFunction m₀}
    (h : ∀ y ∈ cikkQueryPts m₀ ℓ e' g test ω, f₁ y = f₂ y) :
    (cikkLearner m₀ ℓ e' g 3 test ω).eval f₁ =
      (cikkLearner m₀ ℓ e' g 3 test ω).eval f₂ := by
  obtain ⟨Fc, _, hFc⟩ := (hasCircuit_cikkLearner_two_pow m₀ ℓ e' g 3 test ω).choose_spec
  funext x
  rw [hFc, hFc]
  congr 2; funext a
  exact h _ (List.mem_ofFn.2 ⟨a, rfl⟩)

/-- Single-run non-adaptive support-compressed CIKK base learner (with inner confidence parameter
`h_inner = 3`, failure `≤ 1 / 8`). -/
noncomputable def cikkCompressedBase {n m₀ M ℓ e' g : ℕ}
    (xs : Fin M → BitString n) (test : BitString (2 ^ ℓ) → Bool) :
    QueryLearner (Fin n) (CikkCompressedSeed n m₀ ℓ e' g) :=
  QueryLearner.ofNonadaptive
    (fun seed =>
      let pts_est : List (BitString n) :=
        List.ofFn xs ++
          (List.finRange M).flatMap fun t =>
            (List.finRange n).map fun i => Function.update (xs t) i (!(xs t i))
      pts_est ++ (cikkQueryPts m₀ ℓ e' g test seed.inner).map (· ∘ seed.hash))
    (fun f seed =>
      let inT : BitString n := fun i =>
        decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t))
      let g_hyp : BooleanFunction m₀ :=
        (cikkLearner m₀ ℓ e' g 3 test seed.inner).eval (fun y => f (y ∘ seed.hash))
      fun x => g_hyp (liftInput seed.hash inT seed.pad x))

/-- Seed distribution for `cikkCompressedBase`. -/
noncomputable def cikkCompressedSeed (n m₀ ℓ e' g : ℕ) [NeZero m₀] :
    PMF (CikkCompressedSeed n m₀ ℓ e' g) :=
  (PMF.uniformOfFintype (Fin n → Fin m₀)).bind fun h =>
    (cikkSeed m₀ ℓ e' g 3).bind fun ω =>
      (PMF.uniformOfFintype (BitString m₀)).map fun r => ⟨h, r, ω⟩

private theorem eval_cikkCompressedBase {n m₀ M ℓ e' g : ℕ}
    (xs : Fin M → BitString n) (test : BitString (2 ^ ℓ) → Bool)
    (f : BooleanFunction n) (seed : CikkCompressedSeed n m₀ ℓ e' g) :
    (cikkCompressedBase (m₀ := m₀) (ℓ := ℓ) (e' := e') (g := g) xs test seed).eval f =
      let inT : BitString n := fun i =>
        decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t))
      let g_hyp : BooleanFunction m₀ :=
        (cikkLearner m₀ ℓ e' g 3 test seed.inner).eval (fun y => f (y ∘ seed.hash))
      fun x => g_hyp (liftInput seed.hash inT seed.pad x) := by
  refine QueryLearner.eval_ofNonadaptive (fun s f₁ f₂ hEq => ?_) f seed
  have h1 : ∀ t : Fin M, f₁ (xs t) = f₂ (xs t) := fun t =>
    hEq (xs t) (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨t, rfl⟩)))
  have h2 : ∀ (t : Fin M) (i : Fin n),
      f₁ (Function.update (xs t) i (!(xs t i))) = f₂ (Function.update (xs t) i (!(xs t i))) :=
    fun t i => hEq _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨t, List.mem_finRange t,
        List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩)))
  have hinT : (fun i : Fin n =>
      decide (∃ t : Fin M, f₁ (Function.update (xs t) i (!(xs t i))) ≠ f₁ (xs t))) =
      (fun i : Fin n =>
        decide (∃ t : Fin M, f₂ (Function.update (xs t) i (!(xs t i))) ≠ f₂ (xs t))) := by
    funext i; simp only [h1, h2]
  have hg : (cikkLearner m₀ ℓ e' g 3 test s.inner).eval (fun y => f₁ (y ∘ s.hash)) =
      (cikkLearner m₀ ℓ e' g 3 test s.inner).eval (fun y => f₂ (y ∘ s.hash)) :=
    eval_cikkLearner_congr test s.inner fun y hy =>
      hEq _ (List.mem_append_right _ (List.mem_map.2 ⟨y, hy, rfl⟩))
  funext x
  simp only [hinT, hg]

private theorem hasCircuit_cikkCompressedBase_of {n m₀ M ℓ e' g qC SC : ℕ}
    (xs : Fin M → BitString n) (test : BitString (2 ^ ℓ) → Bool)
    (hC : (cikkLearner m₀ ℓ e' g 3 test).HasCircuit qC SC) :
    (cikkCompressedBase (m₀ := m₀) (ℓ := ℓ) (e' := e') (g := g) xs test).HasCircuit
      (M + M * n + qC)
      (SC + m₀ * (2 * (n * (M * 6 + 4) + 1) + 5)) := by
  intro ⟨h, r, ω_cikk⟩
  obtain ⟨ptsC, FC, hFC_comp, hFC_eval⟩ := hC ω_cikk
  let pts : Fin (M + M * n + qC) → BitString n :=
    Fin.append
      (Fin.append xs fun p =>
        let ti := finProdFinEquiv.symm p
        Function.update (xs ti.1) ti.2 (!(xs ti.1 ti.2)))
      (fun a => ptsC a ∘ h)
  let ansBase (zx : BitString ((M + M * n + qC) + n)) (t : Fin M) : Bool :=
    zx (Fin.castAdd n (Fin.castAdd qC (Fin.castAdd (M * n) t)))
  let ansFlip (zx : BitString ((M + M * n + qC) + n)) (t : Fin M) (i : Fin n) : Bool :=
    zx (Fin.castAdd n (Fin.castAdd qC (Fin.natAdd M (finProdFinEquiv (t, i)))))
  let inT_fn (i : Fin n) : BooleanFunction ((M + M * n + qC) + n) := fun zx =>
    decide (∃ t ∈ (Finset.univ : Finset (Fin M)), (ansFlip zx t i ^^ ansBase zx t) = true)
  have hinT_comp (i : Fin n) : complexity interpretation (single (inT_fn i)) ≤ M * 5 + 1 := by
    have h := complexity_decide_exists_mem_le (Finset.univ : Finset (Fin M))
      (fun t zx => ansFlip zx t i ^^ ansBase zx t) (c := 4) fun t _ => by
        have h1 : complexity interpretation (single fun zx => ansFlip zx t i) = 0 := by
          have heq : (single fun zx => ansFlip zx t i) =
              fun zx => zx ∘ fun _ : Fin 1 =>
                Fin.castAdd n (Fin.castAdd qC (Fin.natAdd M (finProdFinEquiv (t, i)))) := by
            funext zx o; fin_cases o; rfl
          rw [heq, complexity_wiring]
        have h2 : complexity interpretation (single fun zx => ansBase zx t) = 0 := by
          have heq : (single fun zx => ansBase zx t) =
              fun zx => zx ∘ fun _ : Fin 1 =>
                Fin.castAdd n (Fin.castAdd qC (Fin.castAdd (M * n) t)) := by
            funext zx o; fin_cases o; rfl
          rw [heq, complexity_wiring]
        have hxor := complexity_xor_le (fun zx => ansFlip zx t i) (fun zx => ansBase zx t)
        rw [h1, h2] at hxor
        exact hxor
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  let bucket (b : Fin m₀) : BooleanFunction ((M + M * n + qC) + n) := fun zx =>
    if decide (∃ i ∈ (Finset.univ.filter fun i : Fin n => h i = b), inT_fn i zx = true) then
      decide (∃ i ∈ (Finset.univ.filter fun i : Fin n => h i = b),
        (inT_fn i zx && zx (Fin.natAdd (M + M * n + qC) i)) = true)
    else
      r b
  have hbucket_comp (b : Fin m₀) :
      complexity interpretation (single (bucket b)) ≤ 2 * (n * (M * 6 + 4) + 1) + 5 := by
    let S_b := Finset.univ.filter fun i : Fin n => h i = b
    have hSb : #S_b ≤ n := (Finset.card_le_univ S_b).trans_eq (Fintype.card_fin n)
    have hcond : complexity interpretation (single fun zx =>
        decide (∃ i ∈ S_b, inT_fn i zx = true)) ≤ n * (M * 6 + 4) + 1 := by
      have h1 := complexity_decide_exists_mem_le S_b inT_fn (c := M * 5 + 1) fun i _ => hinT_comp i
      calc _ ≤ #S_b * (M * 5 + 1 + 1) + 1 := h1
        _ ≤ n * (M * 6 + 4) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul hSb (by omega)) 1
    have hthen : complexity interpretation (single fun zx =>
        decide (∃ i ∈ S_b, (inT_fn i zx && zx (Fin.natAdd (M + M * n + qC) i)) = true)) ≤
        n * (M * 6 + 4) + 1 := by
      have h1 := complexity_decide_exists_mem_le S_b
        (fun i zx => inT_fn i zx && zx (Fin.natAdd (M + M * n + qC) i)) (c := M * 5 + 2)
        fun i _ => by
          have hp : complexity interpretation
              (single fun zx : BitString ((M + M * n + qC) + n) =>
                zx (Fin.natAdd (M + M * n + qC) i)) = 0 := by
            have heq : (single fun zx : BitString ((M + M * n + qC) + n) =>
                zx (Fin.natAdd (M + M * n + qC) i)) =
                fun zx => zx ∘ fun _ : Fin 1 => Fin.natAdd (M + M * n + qC) i := by
              funext zx o; fin_cases o; rfl
            rw [heq, complexity_wiring]
          have hand := complexity_and_le (inT_fn i) (fun zx => zx (Fin.natAdd (M + M * n + qC) i))
          rw [hp, add_zero] at hand
          exact hand.trans (Nat.add_le_add_right (hinT_comp i) 1)
      calc _ ≤ #S_b * (M * 5 + 2 + 1) + 1 := h1
        _ ≤ n * (M * 6 + 4) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul hSb (by omega)) 1
    have helse : complexity interpretation
        (single fun _ : BitString ((M + M * n + qC) + n) => r b) ≤ 1 :=
      (Synthesis.const (r b)).complexity_le
    calc complexity interpretation (single (bucket b))
        ≤ complexity interpretation (single fun zx => decide (∃ i ∈ S_b, inT_fn i zx = true)) +
          complexity interpretation (single fun zx =>
            decide (∃ i ∈ S_b, (inT_fn i zx && zx (Fin.natAdd (M + M * n + qC) i)) = true)) +
          complexity interpretation (single fun _ => r b) + 4 :=
          complexity_ite_le _ _ _
      _ ≤ (n * (M * 6 + 4) + 1) + (n * (M * 6 + 4) + 1) + 1 + 4 := by gcongr
      _ = 2 * (n * (M * 6 + 4) + 1) + 5 := by ring
  let Ftot : BooleanFunction ((M + M * n + qC) + n) := fun zx =>
    FC (Fin.append (fun a => zx (Fin.castAdd n (Fin.natAdd (M + M * n) a)))
      (fun b => bucket b zx))
  have hFtot_comp : complexity interpretation (single Ftot) ≤
      SC + m₀ * (2 * (n * (M * 6 + 4) + 1) + 5) := by
    have heq : single Ftot = single FC ∘ fun zx : BitString ((M + M * n + qC) + n) =>
        Fin.append (fun a => zx (Fin.castAdd n (Fin.natAdd (M + M * n) a)))
          (fun b => bucket b zx) := rfl
    rw [heq]
    refine (complexity_comp_le (I := interpretation) _ _).trans ?_
    have hleft : complexity interpretation (fun zx : BitString ((M + M * n + qC) + n) =>
        fun a : Fin qC => zx (Fin.castAdd n (Fin.natAdd (M + M * n) a))) = 0 :=
      complexity_wiring (fun a => Fin.castAdd n (Fin.natAdd (M + M * n) a))
    have hright : complexity interpretation (fun zx : BitString ((M + M * n + qC) + n) =>
        fun b : Fin m₀ => bucket b zx) ≤ m₀ * (2 * (n * (M * 6 + 4) + 1) + 5) := by
      refine (complexity_pi_le (I := interpretation) bucket).trans ?_
      calc _ ≤ ∑ _b : Fin m₀, (2 * (n * (M * 6 + 4) + 1) + 5) :=
            Finset.sum_le_sum fun b _ => hbucket_comp b
        _ = m₀ * (2 * (n * (M * 6 + 4) + 1) + 5) := by simp
    have happ := complexity_append_le (I := interpretation)
      (fun zx : BitString ((M + M * n + qC) + n) =>
        fun a : Fin qC => zx (Fin.castAdd n (Fin.natAdd (M + M * n) a)))
      (fun zx : BitString ((M + M * n + qC) + n) => fun b : Fin m₀ => bucket b zx)
    rw [hleft, zero_add] at happ
    calc _ ≤ m₀ * (2 * (n * (M * 6 + 4) + 1) + 5) + SC :=
      Nat.add_le_add (happ.trans hright) hFC_comp
      _ = SC + m₀ * (2 * (n * (M * 6 + 4) + 1) + 5) := Nat.add_comm _ _
  refine ⟨pts, Ftot, hFtot_comp, fun f x => ?_⟩
  rw [eval_cikkCompressedBase]
  dsimp only
  rw [hFC_eval]
  simp only [Ftot]
  congr 1; funext u
  refine Fin.addCases (fun a => ?_) (fun b => ?_) u
  · simp [pts]
  · simp only [Fin.append_right, bucket, liftInput]
    have hinT_val (i : Fin n) :
        inT_fn i (Fin.append (fun p => f (pts p)) x) =
          decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t)) := by
      rw [Bool.eq_iff_iff]
      simp only [inT_fn, ansFlip, ansBase, Fin.append_left, pts, Fin.append_right,
        Equiv.symm_apply_apply, decide_eq_true_eq, Finset.mem_univ, true_and, bne_iff_ne]
    simp only [hinT_val]
    have hcond_iff :
        (decide (∃ i ∈ Finset.univ.filter fun i => h i = b,
          decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t)) = true) =
          true) ↔
        (∃ i : Fin n, h i = b ∧
          decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t)) = true) := by
      simp
    by_cases h1 : ∃ i : Fin n, h i = b ∧
        decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t)) = true
    · have h2 : decide (∃ i ∈ Finset.univ.filter fun i => h i = b,
          decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t)) = true) =
          true := hcond_iff.2 h1
      simp only [h1, h2, ↓reduceIte]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
    · simp

/-- `cikkCompressedBase` has a small per-seed non-adaptive De Morgan evaluation circuit. -/
theorem hasCircuit_cikkCompressedBase {n m₀ M ℓ e' g : ℕ}
    (xs : Fin M → BitString n) (test : BitString (2 ^ ℓ) → Bool) :
    (cikkCompressedBase (m₀ := m₀) (ℓ := ℓ) (e' := e') (g := g) xs test).HasCircuit
      (M + M * n + 2 ^ (2 * ℓ + 10 * g + 6 * e' + 61))
      (2 ^ (58 * g + 38 * e' + 3 * ℓ + 354) * (complexity interpretation (single test) + 1) +
        m₀ * (2 * (n * (M * 6 + 4) + 1) + 5)) := by
  have h := hasCircuit_cikkCompressedBase_of xs test
    (hasCircuit_cikkLearner_two_pow m₀ ℓ e' g 3 test)
  refine (h.pad (le_of_eq ?_)).mono (le_of_eq ?_)
  · rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, ← pow_add,
      show 2 + (2 * ℓ + 10 * g + 6 * e' + 59) = 2 * ℓ + 10 * g + 6 * e' + 61 by omega]
  · rw [show (3 + 1 : ℕ) ^ 5 = 2 ^ 10 by norm_num, ← pow_add,
      show 10 + (58 * g + 38 * e' + 3 * ℓ + 344) = 58 * g + 38 * e' + 3 * ℓ + 354 by omega]

/-- **Constant-confidence learning guarantee for `cikkCompressedBase`**:
given a fixed heavy-influence detector `xs` catching all coordinates of influence `≥ τ` with
`(s_tgt + 1) * τ ≤ ε / 8`, bucket count `m₀ ≥ 8 * (s_tgt + 1) ^ 2`, inner error
`1 / 2 ^ e' ≤ ε / 8`, and a dense slice `D` useful against `cikkPPolyBound m₀ ℓ e' g s_tgt`,
the noncomputable learner `cikkCompressedBase` learns `Boolean.computableFunctions n s_tgt` up to
error `ε / 2` with failure probability `≤ 3 / 4` (success probability `≥ 1 / 4`). -/
theorem learns_cikkCompressedBase {n m₀ M ℓ e' g s_tgt : ℕ} [NeZero m₀]
    {xs : Fin M → BitString n} {D : Set (BooleanFunction ℓ)} {ε τ : ℝ}
    (hε0 : 0 < ε) (hτ0 : 0 ≤ τ)
    (hm₀_big : 8 * (s_tgt + 1) ^ 2 ≤ m₀)
    (hJτ : ((s_tgt + 1 : ℕ) : ℝ) * τ ≤ ε / 8)
    (he' : (1 : ℝ) / 2 ^ e' ≤ ε / 8)
    (hxs : ∀ f ∈ Boolean.computableFunctions n s_tgt, ∀ i : Fin n,
      τ ≤ BitString.influence i (fun x => BitString.signVal (f x)) →
        ∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t))
    (hdense : 2 ^ 2 ^ ℓ * 2 ^ (ℓ + 1) ≤ 2 ^ g * D.ncard)
    (huse : ∀ F ∈ D, cikkPPolyBound m₀ ℓ e' g s_tgt < complexity interpretation (single F)) :
    (cikkCompressedBase (m₀ := m₀) (ℓ := ℓ) (e' := e') (g := g) xs (truthTableTest D)).Learns
      (cikkCompressedSeed n m₀ ℓ e' g)
      (Boolean.computableFunctions n s_tgt) (ε / 2) (1 - 1 / 4) := by
  classical
  rw [QueryLearner.learns_iff]
  intro f hf
  obtain ⟨S, hSJ, hdep⟩ := exists_dependsOn_card_le_of_mem_computableFunctions hf
  let inT : BitString n := fun i =>
    decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t))
  let T : Finset (Fin n) := Finset.univ.filter fun i => inT i = true
  have hTsub : ∀ i : Fin n, inT i = true → i ∈ S := by
    intro i hi
    by_contra hiS
    have h := of_decide_eq_true hi
    obtain ⟨t, ht⟩ := h
    apply ht
    exact hdep fun j hj => by
      have hji : j ≠ i := fun heq => hiS (heq ▸ hj)
      simp [Function.update_of_ne hji]
  have hinf_sum :
      ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) ≤ ε / 8 := by
    have hlt : ∀ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) ≤ τ := by
      intro i hi
      by_contra hgt
      push Not at hgt
      obtain ⟨t, ht⟩ := hxs f hf i hgt.le
      have hiT : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true ⟨t, ht⟩⟩
      exact (Finset.mem_sdiff.1 hi).2 hiT
    calc ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x))
        ≤ ∑ _i ∈ S \ T, τ := Finset.sum_le_sum hlt
      _ = (#(S \ T) : ℝ) * τ := by simp
      _ ≤ ((s_tgt + 1 : ℕ) : ℝ) * τ := by
          gcongr
          exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hSJ
      _ ≤ ε / 8 := hJτ
  let Ev : Set (CikkCompressedSeed n m₀ ℓ e' g) :=
    {seed | ε / 2 < uniformError f
      ((cikkCompressedBase (m₀ := m₀) (ℓ := ℓ) (e' := e') (g := g)
        xs (truthTableTest D) seed).eval f)}
  let goodH : Set (Fin n → Fin m₀) := {h | Set.InjOn h (S : Set (Fin n))}
  have hbadH : (PMF.uniformOfFintype (Fin n → Fin m₀)).toOuterMeasure goodHᶜ ≤
      ENNReal.ofReal (1 / 8) := by
    rw [ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by norm_num),
      PMF.toOuterMeasure_uniformOfFintype_toReal]
    simp only [goodH, Set.mem_compl_iff, Set.mem_ofPred_eq]
    have hm0_pos : (0 : ℝ) < m₀ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m₀))
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → Fin m₀) := Nat.cast_pos.2 Fintype.card_pos
    have hcoll := card_not_injOn_le (m₀ := m₀) S hSJ
    have hm0_R : 8 * ((s_tgt + 1 : ℕ) : ℝ) ^ 2 ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_big
    rw [div_le_div_iff₀ hcard_pos (by norm_num)]
    nlinarith
  have hinner_learns :=
    learns_cikkLearner_of_lt_complexity (n := m₀) s_tgt e' g 3 hdense huse
  have hstep1 : ∀ h ∈ (PMF.uniformOfFintype (Fin n → Fin m₀)).support, h ∈ goodH →
      ((cikkSeed m₀ ℓ e' g 3).bind fun ω =>
        (PMF.uniformOfFintype (BitString m₀)).map fun r =>
          (⟨h, r, ω⟩ : CikkCompressedSeed n m₀ ℓ e' g)).toOuterMeasure Ev ≤
      ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 2) := by
    intro h _ hh
    let fh : BooleanFunction m₀ := fun y => f (y ∘ h)
    have hfh_comp : complexity interpretation (single fh) ≤ s_tgt := by
      have heq : single fh = single f ∘ fun y : BitString m₀ => y ∘ h := rfl
      rw [heq]
      refine (complexity_comp_le (I := interpretation) _ _).trans ?_
      rw [complexity_wiring, zero_add]
      exact mem_computableFunctions_iff_complexity_le.1 hf
    let goodΩ : Set (CikkSeedType m₀ ℓ e' g 3) :=
      {ω | uniformError fh ((cikkLearner m₀ ℓ e' g 3 (truthTableTest D) ω).eval fh) ≤
        1 / 2 ^ e'}
    have hbadΩ : (cikkSeed m₀ ℓ e' g 3).toOuterMeasure goodΩᶜ ≤ ENNReal.ofReal (1 / 8) := by
      have hcompl : goodΩᶜ =
          {ω | (1 : ℝ) / 2 ^ e' <
            uniformError fh ((cikkLearner m₀ ℓ e' g 3 (truthTableTest D) ω).eval fh)} := by
        ext ω; simp [goodΩ]
      rw [hcompl]
      have h1 := QueryLearner.learns_iff.1 hinner_learns fh hfh_comp
      norm_num at h1 ⊢
      exact h1
    have hstep2 : ∀ ω ∈ (cikkSeed m₀ ℓ e' g 3).support, ω ∈ goodΩ →
        ((PMF.uniformOfFintype (BitString m₀)).map fun r =>
          (⟨h, r, ω⟩ : CikkCompressedSeed n m₀ ℓ e' g)).toOuterMeasure Ev ≤
        ENNReal.ofReal (1 / 2) := by
      intro ω _ hω
      rw [PMF.toOuterMeasure_map_apply]
      let g_hyp : BooleanFunction m₀ :=
        (cikkLearner m₀ ℓ e' g 3 (truthTableTest D) ω).eval fh
      have hpre : (fun r => (⟨h, r, ω⟩ : CikkCompressedSeed n m₀ ℓ e' g)) ⁻¹' Ev =
          {r : BitString m₀ | ε / 2 < uniformError f (fun x => g_hyp (liftInput h inT r x))} := by
        ext r
        simp only [Set.mem_preimage, Ev, Set.mem_ofPred_eq, eval_cikkCompressedBase]
        rfl
      rw [hpre, ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by norm_num),
        PMF.toOuterMeasure_uniformOfFintype_toReal]
      simp only [Set.mem_ofPred_eq]
      have hexp := expect_uniformError_liftInput_le f g_hyp S hdep h hh inT hTsub
      have havg : (∑ r : BitString m₀, uniformError f (fun x => g_hyp (liftInput h inT r x))) /
          (Fintype.card (BitString m₀) : ℝ) ≤ ε / 4 := by
        have hω' : uniformError fh g_hyp ≤ ε / 8 := hω.trans he'
        linarith
      let BadR := Finset.univ.filter fun r : BitString m₀ =>
        ε / 2 < uniformError f (fun x => g_hyp (liftInput h inT r x))
      have hmarkov : (#BadR : ℝ) * (ε / 2) ≤
          ∑ r : BitString m₀, uniformError f (fun x => g_hyp (liftInput h inT r x)) := by
        calc (#BadR : ℝ) * (ε / 2) = ∑ _r ∈ BadR, (ε / 2) := by simp
          _ ≤ ∑ r ∈ BadR, uniformError f (fun x => g_hyp (liftInput h inT r x)) :=
              Finset.sum_le_sum fun r hr => (Finset.mem_filter.1 hr).2.le
          _ ≤ ∑ r : BitString m₀, uniformError f (fun x => g_hyp (liftInput h inT r x)) :=
              Finset.sum_le_univ_sum_of_nonneg fun r => uniformError_nonneg _ _
      have hcard_pos : (0 : ℝ) < Fintype.card (BitString m₀) := Nat.cast_pos.2 Fintype.card_pos
      have hsum_le : ∑ r : BitString m₀, uniformError f (fun x => g_hyp (liftInput h inT r x)) ≤
          (ε / 4) * (Fintype.card (BitString m₀) : ℝ) := (div_le_iff₀ hcard_pos).1 havg
      rw [div_le_div_iff₀ hcard_pos (by norm_num)]
      nlinarith
    exact (PMF.toOuterMeasure_bind_failure_le _ _ goodΩ _ _ hstep2).trans
      (add_le_add hbadΩ le_rfl)
  calc (cikkCompressedSeed n m₀ ℓ e' g).toOuterMeasure Ev
      ≤ (PMF.uniformOfFintype (Fin n → Fin m₀)).toOuterMeasure goodHᶜ +
          (ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 2)) :=
        PMF.toOuterMeasure_bind_failure_le _ _ goodH _ _ hstep1
    _ ≤ ENNReal.ofReal (1 / 8) + (ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 2)) :=
        add_le_add hbadH le_rfl
    _ = ENNReal.ofReal (1 - 1 / 4) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        congr 1; norm_num

end Cslib.MachineLearning.UniformLearning
