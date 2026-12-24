/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.UniformLearning.CIKK.InfluenceRestriction
public import CslibFrontier.MachineLearning.UniformLearning.CIKK.PPoly
public import CslibFrontier.MachineLearning.UniformLearning.NonadaptiveCircuit
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Complexity.Composition
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.MachineLearning.UniformLearning.CIKK.Circuit
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Support Compression and Influence-Based Lifting for Circuit Learners

This module builds a non-adaptive support-compressed wrapper around `cikkLearner` that hashes
active high-influence coordinates into `m₀ = O(s ^ 2)` buckets
(`Cslib.MachineLearning.UniformLearning.cikkCompressedBase`), building atop the coordinate-support
bound, hybrid influence restriction, heavy-influence sample existence, and bucket-lifting error
decomposition in `CslibFrontier.MachineLearning.UniformLearning.CIKK.InfluenceRestriction`.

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
open scoped BigOperators

/-! ### Compressed CIKK base learner -/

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
  congr 2
  funext a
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
        decide (∃ t : Fin M, f₂ (Function.update (xs t) i (!(xs t i))) ≠ f₂ (xs t))) :=
    funext fun i => by simp only [h1, h2]
  have hg : (cikkLearner m₀ ℓ e' g 3 test s.inner).eval (fun y => f₁ (y ∘ s.hash)) =
      (cikkLearner m₀ ℓ e' g 3 test s.inner).eval (fun y => f₂ (y ∘ s.hash)) :=
    eval_cikkLearner_congr test s.inner fun y hy =>
      hEq _ (List.mem_append_right _ (List.mem_map.2 ⟨y, hy, rfl⟩))
  funext x
  simp only [hinT, hg]

/-! ### Non-adaptive circuit bound -/

/-- Circuit-level bucket-lifted coordinate map: given active-coordinate indicator circuits
`inT_fn i` and input-bit wire indices `xWire i` on `N` wires, routes active coordinates through
`h : Fin n → Fin m₀` and fills empty buckets with `r b`. -/
private def liftBucketCircuit {N n m₀ : ℕ} (h : Fin n → Fin m₀) (r : BitString m₀)
    (inT_fn : Fin n → BooleanFunction N) (xWire : Fin n → Fin N) :
    BitString N → BitString m₀ := fun zx b =>
  let S_b := Finset.univ.filter fun i : Fin n => h i = b
  if decide (∃ i ∈ S_b, inT_fn i zx = true) then
    decide (∃ i ∈ S_b, (inT_fn i zx && zx (xWire i)) = true)
  else
    r b

/-- `liftBucketCircuit` evaluates identically to `liftInput` on the wire-evaluated active indicators
and input bits. -/
private theorem liftBucketCircuit_eq_liftInput {N n m₀ : ℕ} (h : Fin n → Fin m₀) (r : BitString m₀)
    (inT_fn : Fin n → BooleanFunction N) (xWire : Fin n → Fin N) (zx : BitString N) :
    liftBucketCircuit h r inT_fn xWire zx =
      liftInput h (fun i => inT_fn i zx) r (fun i => zx (xWire i)) := by
  funext b
  simp only [liftBucketCircuit, liftInput]
  by_cases h1 : ∃ i : Fin n, h i = b ∧ inT_fn i zx = true
  · have h2 : decide (∃ i ∈ Finset.univ.filter fun i => h i = b, inT_fn i zx = true) = true := by
      simpa using h1
    simp only [h1, h2, ↓reduceIte]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
  · simp [h1]

/-- Circuit complexity of `liftBucketCircuit`: if each active-coordinate indicator `inT_fn i` has
complexity at most `c`, then `liftBucketCircuit` has complexity at most
`m₀ * (2 * (n * (c + 3) + 1) + 5)`. -/
private theorem complexity_liftBucketCircuit_le {N n m₀ c : ℕ} (h : Fin n → Fin m₀)
    (r : BitString m₀) (inT_fn : Fin n → BooleanFunction N) (xWire : Fin n → Fin N)
    (hinT : ∀ i, complexity interpretation (single (inT_fn i)) ≤ c) :
    complexity interpretation (liftBucketCircuit h r inT_fn xWire) ≤
      m₀ * (2 * (n * (c + 3) + 1) + 5) := by
  refine (complexity_pi_le (I := interpretation)
    (fun b zx => liftBucketCircuit h r inT_fn xWire zx b)).trans
    ((Finset.sum_le_card_nsmul _ _ (2 * (n * (c + 3) + 1) + 5) fun b _ => ?_).trans_eq (by simp))
  let S_b := Finset.univ.filter fun i : Fin n => h i = b
  have hSb : #S_b ≤ n := (Finset.card_le_univ S_b).trans_eq (Fintype.card_fin n)
  have hcond : complexity interpretation (single fun zx => decide (∃ i ∈ S_b, inT_fn i zx = true)) ≤
      n * (c + 3) + 1 := by
    grw [complexity_decide_exists_mem_le S_b inT_fn (c := c) fun i _ => hinT i, hSb]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 1
  have hthen : complexity interpretation (single fun zx =>
      decide (∃ i ∈ S_b, (inT_fn i zx && zx (xWire i)) = true)) ≤ n * (c + 3) + 1 := by
    refine (complexity_decide_exists_mem_le S_b (fun i zx => inT_fn i zx && zx (xWire i))
      (c := c + 1) fun i _ => ?_).trans ?_
    · grw [complexity_and_le, complexity_single_proj, hinT i]
    · grw [hSb]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 1
  have helse : complexity interpretation (single fun _ : BitString N => r b) ≤ 1 :=
    (Synthesis.const (r b)).complexity_le
  dsimp only [liftBucketCircuit]
  grw [complexity_ite_le, hcond, hthen, helse]
  omega

private theorem hasCircuit_cikkCompressedBase_of {n m₀ M ℓ e' g qC SC : ℕ}
    (xs : Fin M → BitString n) (test : BitString (2 ^ ℓ) → Bool)
    (hC : (cikkLearner m₀ ℓ e' g 3 test).HasCircuit qC SC) :
    (cikkCompressedBase (m₀ := m₀) (ℓ := ℓ) (e' := e') (g := g) xs test).HasCircuit
      (M + M * n + qC)
      (SC + m₀ * (2 * (n * (M * 6 + 4) + 1) + 5)) := by
  intro ⟨h, r, ω_cikk⟩
  obtain ⟨ptsC, FC, hFC_comp, hFC_eval⟩ := hC ω_cikk
  let pts : Fin (M + M * n + qC) → BitString n := Fin.append (Fin.append xs fun p =>
    let ti := finProdFinEquiv.symm p; Function.update (xs ti.1) ti.2 (!(xs ti.1 ti.2)))
    (fun a => ptsC a ∘ h)
  let ansBase (zx : BitString ((M + M * n + qC) + n)) (t : Fin M) : Bool :=
    zx (Fin.castAdd n (Fin.castAdd qC (Fin.castAdd (M * n) t)))
  let ansFlip (zx : BitString ((M + M * n + qC) + n)) (t : Fin M) (i : Fin n) : Bool :=
    zx (Fin.castAdd n (Fin.castAdd qC (Fin.natAdd M (finProdFinEquiv (t, i)))))
  let inT_fn (i : Fin n) : BooleanFunction ((M + M * n + qC) + n) := fun zx =>
    decide (∃ t ∈ (Finset.univ : Finset (Fin M)), (ansFlip zx t i ^^ ansBase zx t) = true)
  have hinT_comp (i : Fin n) : complexity interpretation (single (inT_fn i)) ≤ M * 5 + 1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      complexity_decide_exists_mem_le (Finset.univ : Finset (Fin M))
        (fun t zx => ansFlip zx t i ^^ ansBase zx t) (c := 4) fun t _ => by
          simpa only [ansFlip, ansBase, complexity_single_proj, zero_add] using
            complexity_xor_le (fun zx => ansFlip zx t i) (fun zx => ansBase zx t)
  let bucket := liftBucketCircuit h r inT_fn (Fin.natAdd (M + M * n + qC))
  let Ftot : BooleanFunction ((M + M * n + qC) + n) := fun zx =>
    FC (Fin.append (zx ∘ fun a : Fin qC => Fin.castAdd n (Fin.natAdd (M + M * n) a)) (bucket zx))
  have hFtot_comp : complexity interpretation (single Ftot) ≤
      SC + m₀ * (2 * (n * (M * 6 + 4) + 1) + 5) := by
    have hbucket : complexity interpretation bucket ≤ m₀ * (2 * (n * (M * 6 + 4) + 1) + 5) :=
      (complexity_liftBucketCircuit_le h r inT_fn _ hinT_comp).trans <|
        Nat.mul_le_mul_left m₀ (Nat.add_le_add_right (Nat.mul_le_mul_left 2
          (Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 1)) 5)
    have hcomp : complexity interpretation (single Ftot) ≤
        (complexity interpretation fun zx : BitString ((M + M * n + qC) + n) =>
          Fin.append (zx ∘ fun a : Fin qC => Fin.castAdd n (Fin.natAdd (M + M * n) a))
            (bucket zx)) + complexity interpretation (single FC) :=
      complexity_comp_le (I := interpretation) _ (single FC)
    grw [hcomp, complexity_append_le, complexity_wiring, zero_add, hbucket, hFC_comp]
    omega
  refine ⟨pts, Ftot, hFtot_comp, fun f x => ?_⟩
  rw [eval_cikkCompressedBase]
  dsimp only
  rw [hFC_eval]
  have hinT_val (i : Fin n) :
      inT_fn i (Fin.append (fun p => f (pts p)) x) =
        decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t)) := by
    rw [Bool.eq_iff_iff]
    simp only [inT_fn, ansFlip, ansBase, Fin.append_left, pts, Fin.append_right,
      Equiv.symm_apply_apply, decide_eq_true_eq, Finset.mem_univ, true_and, bne_iff_ne]
  refine congrArg FC (funext (Fin.addCases (fun a => by simp [pts]) (fun b => ?_)))
  simp only [Fin.append_right, bucket, liftBucketCircuit_eq_liftInput, hinT_val]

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

/-! ### Learning guarantee for `cikkCompressedBase` -/

/-- If `xs` detects every coordinate of `f` with influence `≥ τ`, then the total influence outside
the detected set `T` on a support `S` of size `#S ≤ J` is at most `J * τ` (and at most `B` when
`J * τ ≤ B`). -/
private theorem sum_influence_sdiff_le {n M J : ℕ} {f : BooleanFunction n} {S : Finset (Fin n)}
    {xs : Fin M → BitString n} {τ B : ℝ} (hτ0 : 0 ≤ τ) (hSJ : #S ≤ J) (hJτ : (J : ℝ) * τ ≤ B)
    (hxs : ∀ i : Fin n, τ ≤ BitString.influence i (fun x => BitString.signVal (f x)) →
      ∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t)) :
    let T : Finset (Fin n) := Finset.univ.filter fun i =>
      decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t)) = true
    ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) ≤ B := by
  intro T
  have hlt : ∀ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) ≤ τ := by
    intro i hi
    by_contra hgt
    obtain ⟨t, ht⟩ := hxs i (le_of_not_ge hgt)
    exact (Finset.mem_sdiff.1 hi).2
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true ⟨t, ht⟩⟩)
  calc ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x))
      ≤ (#(S \ T) : ℝ) * τ := by simpa using Finset.sum_le_sum hlt
    _ ≤ (J : ℝ) * τ := by
        gcongr
        exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hSJ
    _ ≤ B := hJτ

/-- When `8 * J ^ 2 ≤ m₀` and `#S ≤ J`, a uniform hash `h : Fin n → Fin m₀` fails to be injective
on `S` with probability at most `1 / 8`. -/
private theorem prob_hash_not_injOn_le {n m₀ J : ℕ} [NeZero m₀] (S : Finset (Fin n)) (hSJ : #S ≤ J)
    (hm₀ : 8 * J ^ 2 ≤ m₀) :
    (PMF.uniformOfFintype (Fin n → Fin m₀)).toOuterMeasure
      {h | Set.InjOn h (S : Set (Fin n))}ᶜ ≤ ENNReal.ofReal (1 / 8) := by
  ennreal_to_real
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  have hm0_pos : (0 : ℝ) < m₀ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m₀))
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → Fin m₀) := Nat.cast_pos.2 Fintype.card_pos
  have hcoll := card_not_injOn_le (m₀ := m₀) S hSJ
  have hm0_R : 8 * (J : ℝ) ^ 2 ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
  rw [div_le_div_iff₀ hcard_pos (by norm_num)]
  nlinarith

/-- Markov step for the padding string `r : BitString m₀`: if the expected uniform error of
`g ∘ liftInput h inT r` is at most `ε / 4`, then the probability that the error exceeds `ε / 2` is
at most `1 / 2`. -/
private theorem prob_pad_err_gt_le {n m₀ : ℕ} {f : BooleanFunction n} {g : BooleanFunction m₀}
    {h : Fin n → Fin m₀} {inT : BitString n} {ε : ℝ} (hε0 : 0 < ε)
    (hexp : (𝔼 r : BitString m₀, uniformError f (fun x => g (liftInput h inT r x))) ≤ ε / 4) :
    (PMF.uniformOfFintype (BitString m₀)).toOuterMeasure
      {r | ε / 2 < uniformError f (fun x => g (liftInput h inT r x))} ≤ ENNReal.ofReal (1 / 2) := by
  classical
  let err (r : BitString m₀) : ℝ := uniformError f (fun x => g (liftInput h inT r x))
  ennreal_to_real
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq, ← Finset.nnratCast_dens]
  have hdens_le : (Finset.dens {r : BitString m₀ | ε / 2 < err r} : ℝ) ≤
      (Finset.dens {r : BitString m₀ | ε / 2 ≤ err r} : ℝ) := by
    exact_mod_cast Finset.dens_le_dens
      (s := Finset.univ.filter fun r : BitString m₀ => ε / 2 < err r)
      (t := Finset.univ.filter fun r : BitString m₀ => ε / 2 ≤ err r) fun r hr =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2.le⟩
  have hmarkov :=
    Fintype.mul_dens_filter_le_expect (f := err) (fun r => uniformError_nonneg _ _) (ε / 2)
  have hmul : ε / 2 * (Finset.dens {r : BitString m₀ | ε / 2 < err r} : ℝ) ≤ ε / 4 :=
    ((mul_le_mul_of_nonneg_left hdens_le (by positivity)).trans hmarkov).trans hexp
  nlinarith only [hmul, hε0]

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
  have hTsub : ∀ i : Fin n, inT i = true → i ∈ S := fun i hi => by_contra fun hiS =>
    let ⟨t, ht⟩ := of_decide_eq_true hi
    ht (hdep fun j hj => by simp [Function.update_of_ne (fun heq : j = i => hiS (heq ▸ hj))])
  have hinf_sum := sum_influence_sdiff_le hτ0 hSJ hJτ (hxs f hf)
  let Ev : Set (CikkCompressedSeed n m₀ ℓ e' g) :=
    {seed | ε / 2 < uniformError f
      ((cikkCompressedBase (m₀ := m₀) (ℓ := ℓ) (e' := e') (g := g)
        xs (truthTableTest D) seed).eval f)}
  have hbadH := prob_hash_not_injOn_le (m₀ := m₀) S hSJ hm₀_big
  have hsum : ENNReal.ofReal (1 / 8) + (ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 2)) ≤
      ENNReal.ofReal (1 - 1 / 4) := by
    ennreal_to_real
    linarith
  dsimp only [cikkCompressedSeed]
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) <|
    (PMF.toOuterMeasure_bind_failure_le _ _ {h | Set.InjOn h (S : Set (Fin n))} Ev
      (ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 2)) fun h _ hh => ?_).trans
      ((add_le_add hbadH le_rfl).trans hsum)
  let fh : BooleanFunction m₀ := fun y => f (y ∘ h)
  have hfh_comp : complexity interpretation (single fh) ≤ s_tgt :=
    (complexity_comp_wiring_le (I := interpretation) h (single f)).trans
      (mem_computableFunctions_iff_complexity_le.1 hf)
  let goodΩ : Set (CikkSeedType m₀ ℓ e' g 3) :=
    {ω | uniformError fh ((cikkLearner m₀ ℓ e' g 3 (truthTableTest D) ω).eval fh) ≤ 1 / 2 ^ e'}
  have hbadΩ : (cikkSeed m₀ ℓ e' g 3).toOuterMeasure goodΩᶜ ≤ ENNReal.ofReal (1 / 8) := by
    refine (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by norm_num)).2 ?_
    simpa only [goodΩ, Set.compl_ofPred, not_le, show (1 / 2 ^ 3 : ℝ) = 1 / 8 by norm_num] using
      QueryLearner.learns_iff.1
        (learns_cikkLearner_of_lt_complexity (n := m₀) s_tgt e' g 3 hdense huse) fh hfh_comp
  refine (PMF.toOuterMeasure_bind_failure_le _ _ goodΩ Ev (ENNReal.ofReal (1 / 2))
    fun ω _ hω => ?_).trans (add_le_add hbadΩ le_rfl)
  rw [PMF.toOuterMeasure_map_apply,
    show (fun r => (⟨h, r, ω⟩ : CikkCompressedSeed n m₀ ℓ e' g)) ⁻¹' Ev =
        {r | ε / 2 < uniformError f (fun x =>
          (cikkLearner m₀ ℓ e' g 3 (truthTableTest D) ω).eval fh (liftInput h inT r x))}
      from Set.ext fun r => by
        simp only [Set.mem_preimage, Ev, Set.mem_ofPred_eq, eval_cikkCompressedBase]; rfl]
  exact prob_pad_err_gt_le hε0
    ((expect_uniformError_liftInput_le f _ S hdep h hh inT hTsub).trans
      (by linarith [hω.trans he', hinf_sum]))

end Cslib.MachineLearning.UniformLearning
