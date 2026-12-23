/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.OfWirePrice
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.AdditiveSpectrum
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Blowup
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Fan
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.MidpointTerm
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Random
import CslibFrontier.Foundations.Geometry.CAT0.Completion
import Mathlib.Tactic.Ring

/-!
# Complete CAT(0) extension with all tensor prices

The extension clause of [OpenAI2026EuclideanSpectrum, Theorem 4.3, p. 21] preserves
all prices on the original sites. Our map preserves distances and prices in bits
at every finite placement. A zero array always has price minus infinity.
This applies to pseudometrics before identifying sites at distance zero.
The first clause follows from the CN inequality for prices. Only the existence of
metric midpoints is required, as supplied by geodesicity.

The proof here uses finite sets of sites and finite depths of formal midpoint terms
(`FreeMagma V`). We adjoin each layer by simultaneous localization, preserving the
entire spectral point on the old parties. A single ultrafilter takes both limits.
Finite normalization handles zero rates. The resulting price on terms satisfies the
CN inequality by Theorem C.1 of [AnthropicVPVNP2026] (`isPrice_sq_le_of_mid`).
The joint Lipschitz bound for CN midpoints gives a complete CAT(0) space via
`CompleteCAT0Space.completion`. The transport bound preserves prices there as well.

## Main results

* `completeCAT0Space_of_isPrice_of_midpoints`: curvature from the wire distances.
* `exists_completeCAT0Space_of_spectralSpace`: extend a compatible price system.
* `exists_completeCAT0Space_of_isPrice`: Proposition C.3.
* `exists_completeCAT0Space_of_spectralPoint`: also preserve every nonzero tensor price.
* `pow_le_iff_forall_priceBits_le`: an original criterion for asymptotic restriction
  by comparison in all complete CAT(0) spectral spaces.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Proposition C.3 of the paper; module `Paper.Curvature` (`prop_space`)
* [OpenAI2026EuclideanSpectrum], build/prices.tex, lines 87–116 and 584–607,
  and build/curvature.tex, lines 172–178, at 3344da5
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Curvature

open Finset Filter Topology Cslib.PartyTensor

variable {K : Type} [Field K]

section Space

open Cslib.CAT0 Cslib.Circuits.Arithmetic.Separation.MidpointTerm

variable {V : Type} {w : V → V → ℝ}

/-- Adjoin enough sites to interpret all terms up to depth `n` over a finite placement.
The pullback along the old sites stays equal to the entire initial spectral point. -/
private theorem finite_terms {A : Type} [Fintype A] [DecidableEq A] (F : SpectralPoint K A)
    (u : V → A) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (G : SpectralPoint K B)
      (j : A → B) (z : FreeMagma V → B), G.pull j = F ∧
      (∀ x, z (.of x) = j (u x)) ∧
      ∀ s t, depth (s * t) ≤ n →
        G.wireExponent (z s) (z (s * t)) ≤ G.wireExponent (z s) (z t) / 2 ∧
        G.wireExponent (z t) (z (s * t)) ≤ G.wireExponent (z s) (z t) / 2 := by
  induction n with
  | zero =>
    exact ⟨A, _, _, F, id, u ∘ base, F.pull_id, fun _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨B, _, _, G, j, z, hj, hz, hm⟩ := ih
    obtain ⟨H, _, hb, he⟩ := G.exists_extend_keep (fun _ : Fin 2 => 1 / 2)
      (fun _ => by norm_num) (by norm_num) ![Prod.fst, Prod.snd]
    let g := Sum.map z (Prod.map z z)
    refine ⟨_, _, _, H, Sum.inl ∘ j, g ∘ place n, by rw [← H.pull_comp, he, hj],
      fun x => ?_, fun s t h => ?_⟩
    · simp [g, place, hz]
    have hs : depth s ≤ n := by rw [depth_mul] at h; lia
    have ht : depth t ≤ n := by rw [depth_mul] at h; lia
    have old (a b : B) : H.wireExponent (.inl a) (.inl b) = G.wireExponent a b := by
      rw [← H.pull_wireExponent, he]
    by_cases hst : depth (s * t) ≤ n
    · simpa only [Function.comp_apply, place_of_depth_le hs, place_of_depth_le ht,
        place_of_depth_le hst, g, Sum.map_inl, old] using hm s t hst
    have h1 := hb (.inl (z s)) (.inr (z s, z t))
    have h2 := hb (.inl (z t)) (.inr (z s, z t))
    simp only [Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, id_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, G.wireExponent_self, G.wireExponent_comm (z t) (z s)] at h1 h2
    have hp : place n (s * t) = .inr (s, t) := by rw [place.eq_def, ite_eq_right hst]
    simp only [Function.comp_apply, place_of_depth_le hs, place_of_depth_le ht, hp, g,
      Sum.map_inl, Sum.map_inr, Prod.map_apply, old]
    exact ⟨h1.trans_eq (by ring), h2.trans_eq (by ring)⟩

/-- Preserve all nonzero tensor prices on passage to the completion. -/
private theorem spectral_completion {T : Type} [PseudoMetricSpace T] [DecidableEq T]
    [DecidableEq (UniformSpace.Completion T)] (S : SpectralSpace K T) :
    ∃ Q : SpectralSpace K (UniformSpace.Completion T),
      ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → T) (A : PartyTensor K I)
        (y : ∀ i, A.Index i), A.entry y ≠ 0 →
        Q.toPricedSpace.price (fun i => ↑(z i)) A = S.toPricedSpace.price z A := by
  have hseq (a : UniformSpace.Completion T) :
      ∃ u : ℕ → T, Tendsto (fun n => ((u n : T) : UniformSpace.Completion T)) atTop (𝓝 a) := by
    obtain ⟨u, hu, ha⟩ :=
      mem_closure_iff_seq_limit.1 (UniformSpace.Completion.denseRange_coe (X := T) a)
    choose u' hu' using hu
    exact ⟨u', by simpa only [hu'] using ha⟩
  choose u hu using hseq
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have h (a : UniformSpace.Completion T) :
      Tendsto (fun n => (↑(u a n) : UniformSpace.Completion T)) U (𝓝 a) :=
    (hu a).mono_left (Ultrafilter.of_le _)
  obtain ⟨Q, _, hQ⟩ := SpectralSpace.exists_of_rescaled_family
    (fun _ : ℕ => S) U (fun n a => u a n) (fun _ => 1)
    (fun a b => by simpa only [one_mul, UniformSpace.Completion.dist_eq] using (h a).dist (h b))
  refine ⟨Q, fun {I} _ _ z A y hy => ?_⟩
  refine tendsto_nhds_unique (hQ (fun i => ↑(z i)) A y hy) ?_
  simp only [one_mul]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hzero : Tendsto (fun n => ∑ i, dist (u ↑(z i) n) (z i) *
      Real.log (Fintype.card (A.Index i))) U (𝓝 0) := by
    simpa only [UniformSpace.Completion.dist_eq, dist_self, zero_mul, sum_const_zero] using
      tendsto_finsetSum univ (fun i _ =>
        ((h ↑(z i)).dist (tendsto_const_nhds (x := (↑(z i) : UniformSpace.Completion T)))).mul_const
          (Real.log (Fintype.card (A.Index i))))
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hzero
  rw [Real.dist_eq]
  exact S.toPricedSpace.transport _ _ A hy

/-- Metric midpoints in a wire pseudometric give CN midpoints. -/
private theorem cn_midpoints [PseudoMetricSpace V] (hw : IsPrice K (dist : V → V → ℝ))
    (hm : ∀ x y : V, ∃ m, dist x m ≤ dist x y / 2 ∧ dist y m ≤ dist x y / 2) :
    ∀ x y : V, ∃ m, IsPointAt x y (1 / 2) m := by
  intro x y
  obtain ⟨m, hx, hy⟩ := hm x y
  exact ⟨m, fun z => (isPrice_sq_le_of_mid hw x y m z hx hy (by ring)).trans_eq (by ring)⟩

/-- A complete metric space whose distances are prices and which admits metric
midpoints is CAT(0). This proves the first clause of
[OpenAI2026EuclideanSpectrum, Theorem 4.3, p. 21]. A geodesic provides the midpoint
and a spectral system provides `IsPrice` by exact calibration of its wires. -/
theorem completeCAT0Space_of_isPrice_of_midpoints [MetricSpace V] [CompleteSpace V]
    (hw : IsPrice K (dist : V → V → ℝ))
    (hm : ∀ x y : V, ∃ m, dist x m ≤ dist x y / 2 ∧ dist y m ≤ dist x y / 2) :
    CompleteCAT0Space V where
  exists_mid := cn_midpoints hw hm

/-- Passing to the limit requires only eventual midpoint identities and convergence on
the generators. The triangle inequality bounds every fixed term from a base generator. -/
private theorem term_limit {ι : Type} (U : Ultrafilter ι)
    (D : ι → FreeMagma V → FreeMagma V → ℝ) (hD : ∀ i, IsPrice K (D i))
    (o : V) (ho : ∀ a b, ∀ᶠ i in U, D i (.of a) (.of b) = w a b)
    (hm : ∀ s t, ∀ᶠ i in U, D i s (s * t) ≤ D i s t / 2 ∧ D i t (s * t) ≤ D i s t / 2) :
    ∃ d : FreeMagma V → FreeMagma V → ℝ, IsPrice K d ∧
      (∀ a b, d (.of a) (.of b) = w a b) ∧
      (∀ s t, d s (s * t) ≤ d s t / 2 ∧ d t (s * t) ≤ d s t / 2) ∧
      ∀ s t, Tendsto (fun i => D i s t) U (𝓝 (d s t)) := by
  have bound (s : FreeMagma V) : ∃ r, ∀ᶠ i in U, D i (.of o) s ≤ r := by
    induction s with
    | ih1 x => exact ⟨w o x, (ho o x).mono fun _ h => h.le⟩
    | ih2 s t hs ht =>
      obtain ⟨r, hr⟩ := hs
      obtain ⟨q, hq⟩ := ht
      refine ⟨r + (r + q) / 2, ?_⟩
      filter_upwards [hr, hq, hm s t] with i hi hj hk
      have h := (hD i).triangle s (.of o) t
      rw [(hD i).symm s (.of o)] at h
      exact ((hD i).triangle _ s (s * t)).trans
        (add_le_add hi (hk.1.trans (div_le_div_of_nonneg_right (h.trans (add_le_add hi hj))
          zero_le_two)))
  choose r hr using bound
  have lim (s t) : ∃ x, Tendsto (fun i => D i s t) U (𝓝 x) := by
    obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r s + r t)).ultrafilter_le_nhds
      (U.map fun i => D i s t) (by
        rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
        filter_upwards [hr s, hr t] with i hs ht
        rw [(hD i).symm] at hs
        exact ⟨(hD i).nonneg _ _, ((hD i).triangle _ _ _).trans (add_le_add hs ht)⟩)
    exact ⟨x, hx⟩
  choose d hd using lim
  refine ⟨d, isPrice_of_tendsto hd (Eventually.of_forall hD), fun a b =>
    tendsto_nhds_unique (hd _ _) (tendsto_const_nhds.congr' ((ho a b).mono fun _ h => h.symm)),
    fun s t => ?_, hd⟩
  exact ⟨le_of_tendsto_of_tendsto (hd _ _) ((hd s t).div_const 2) ((hm s t).mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (hd _ _) ((hd s t).div_const 2) ((hm s t).mono fun _ h => h.2)⟩

/-- A spectral system, with arbitrarily many sites, extends to a complete CAT(0)
spectral space preserving the prices of every finite placement. The map preserves all
distances, so is injective when the original distance is a metric. This gives the
extension clause of [OpenAI2026EuclideanSpectrum, Theorem 4.3, p. 21]. -/
theorem exists_completeCAT0Space_of_spectralSpace [m : PseudoMetricSpace V] [DecidableEq V]
    (P : SpectralSpace K V) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X) (_ : DecidableEq X)
      (S : SpectralSpace K X) (f : V → X), (∀ a b, dist (f a) (f b) = dist a b) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (π : I → V) (T : PartyTensor K I),
        S.toPricedSpace.priceBits (f ∘ π) T = P.toPricedSpace.priceBits π T := by
  classical
  rcases isEmpty_or_nonempty V with empty | hv
  · let : MetricSpace V := { m with eq_of_dist_eq_zero := fun {x} => isEmptyElim x }
    have : CompleteCAT0Space V := { exists_mid := fun x => isEmptyElim x }
    exact ⟨V, _, this, _, P, id, fun _ _ => rfl, fun _ _ => rfl⟩
  -- Approximate simultaneously in the finite support and in the midpoint depth.
  obtain ⟨o⟩ := hv
  let J := Finset V × ℕ
  let A (i : J) := insert o i.1
  let u (i : J) (a : V) : A i :=
    if h : a ∈ A i then ⟨a, h⟩ else ⟨o, mem_insert_self _ _⟩
  have hu (i : J) (a : V) (ha : a ∈ i.1) : (u i a).val = a := by
    simp only [u, dite_eq_left (show a ∈ A i from mem_insert_of_mem ha)]
  let v (i : J) := (Subtype.val : A i → V)
  let r (i : J) := P.toPricedSpace.scale (v i)
  have hr (i) : 0 ≤ r i := P.toPricedSpace.scale_nonneg _
  choose B b e G j z hj hz hm using
    fun i : J => finite_terms (P.point (v i)) (u i) i.2
  let (i : J) := b i
  let (i : J) := e i
  let U := Ultrafilter.of (atTop : Filter J)
  let D (i : J) (s t : FreeMagma V) := r i * (G i).wireExponent (z i s) (z i t)
  have hD (i) : IsPrice K (D i) := ((isPrice_wireExponent (G i)).comp (z i)).smul (hr i)
  have generators (a b : V) : ∀ᶠ i in U, D i (.of a) (.of b) = dist a b := by
    apply Ultrafilter.of_le _
    filter_upwards [eventually_ge_atTop (({a, b}, 0) : J)] with i hi
    have hi' : ({a,b} : Finset V) ⊆ i.1 := hi.1
    unfold D
    rw [hz, hz, ← (G i).pull_wireExponent, hj]
    exact (P.toPricedSpace_hasExactWirePrices.wire_eq_dist (v i) _ _).trans
      (congrArg₂ dist (hu i a (hi' (by simp))) (hu i b (hi' (by simp))))
  obtain ⟨d, hd, ho, hmid, hlim⟩ := term_limit U D hD o generators (by
    intro s t
    apply Ultrafilter.of_le _
    filter_upwards [eventually_ge_atTop ((∅, depth (s * t)) : J)] with i hi
    obtain ⟨hs, ht⟩ := hm i s t hi.2
    exact ⟨(mul_le_mul_of_nonneg_left hs (hr i)).trans_eq (mul_div_assoc _ _ _).symm,
      (mul_le_mul_of_nonneg_left ht (hr i)).trans_eq (mul_div_assoc _ _ _).symm⟩)
  let : PseudoMetricSpace (FreeMagma V) :=
    { dist := d, dist_self := hd.self, dist_comm := hd.symm, dist_triangle := hd.triangle }
  let (i : J) := (G i).wirePseudoMetricSpace
  have hn (i : J) : Nonempty (B i) := ⟨z i (.of o)⟩
  choose S hs using fun i => SpectralSpace.exists_of_wireExponent (G i)
  obtain ⟨Q, _, hQ⟩ := SpectralSpace.exists_of_rescaled_family (E := FreeMagma V)
    S U z r hlim
  obtain ⟨R, hR⟩ := spectral_completion Q
  have hc := CompleteCAT0Space.completion (X := FreeMagma V)
    (cn_midpoints hd (fun s t => ⟨s * t, hmid s t⟩))
  refine ⟨_, inferInstance, hc, _, R, fun v => ↑(FreeMagma.of v),
    fun a b => ?_, ?_⟩
  · rw [UniformSpace.Completion.dist_eq]
    exact ho a b
  intro I _ _ π T
  simp only [PricedSpace.priceBits]
  split
  case isFalse => rfl
  next h =>
    obtain ⟨y, hy⟩ := h
    refine congrArg (fun p : ℝ => (↑(p / Real.log 2) : WithBot ℝ)) ?_
    refine (hR (FreeMagma.of ∘ π) T y hy).trans ?_
    refine tendsto_nhds_unique (hQ _ T y hy) (tendsto_const_nhds.congr' ?_)
    apply Ultrafilter.of_le _
    filter_upwards [eventually_ge_atTop ((univ.image π, 0) : J)] with i hi
    have hv : v i ∘ (u i ∘ π) = π :=
      funext fun x => hu i _ (hi.1 (mem_image_of_mem π (mem_univ x)))
    have hj' : z i ∘ (FreeMagma.of ∘ π) = j i ∘ (u i ∘ π) := funext fun x => hz i (π x)
    rw [hs i _ _ _ hy, hj', ← (G i).pull_apply, ← (G i).pull_comp, hj]
    exact ((P.toPricedSpace.price_push (v i) (u i ∘ π) T).trans (by rw [hv])).symm

/-- **Paper: Proposition C.3.** Every price `w` on a set `V` is the pull-back of the metric of a
price space: a complete CAT(0) space whose metric is a price. -/
theorem exists_completeCAT0Space_of_isPrice {V : Type} {w : V → V → ℝ} (hw : IsPrice K w) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X) (f : V → X),
      IsPrice K (fun a b : X => dist a b) ∧ ∀ a b, dist (f a) (f b) = w a b := by
  classical
  let : PseudoMetricSpace V :=
    { dist := w, dist_self := hw.self, dist_comm := hw.symm, dist_triangle := hw.triangle }
  obtain ⟨P⟩ := (SpectralSpace.nonempty_iff_isPrice (K := K) (X := V)).mpr hw
  obtain ⟨X, m, h, _, S, f, hf, _⟩ := exists_completeCAT0Space_of_spectralSpace P
  exact ⟨X, m, h, f, S.toPricedSpace_hasExactWirePrices.isPrice_dist, hf⟩

/-- For a spectral point on finite nonempty parties the complete CAT(0) realization
preserves every wire distance and simultaneously realizes the logarithmic prices
of all tensors with a nonzero entry. -/
theorem exists_completeCAT0Space_of_spectralPoint [Fintype V] [DecidableEq V] [Nonempty V]
    (F : SpectralPoint K V) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X) (_ : DecidableEq X)
      (S : SpectralSpace K X) (f : V → X),
      (∀ a b, dist (f a) (f b) = F.wireExponent a b) ∧
      ∀ (T : PartyTensor K V) (y : ∀ i, T.Index i), T.entry y ≠ 0 →
        S.toPricedSpace.price f T = Real.log (F T) := by
  classical
  let := F.wirePseudoMetricSpace
  obtain ⟨P, hp⟩ := SpectralSpace.exists_of_wireExponent F
  obtain ⟨X, m, h, e, S, f, hf, he⟩ := exists_completeCAT0Space_of_spectralSpace P
  refine ⟨X, m, h, e, S, f, hf, fun T y hy => ?_⟩
  have h := he id T
  simpa only [PricedSpace.priceBits, ite_eq_left (show ∃ x, T.entry x ≠ 0 from ⟨y, hy⟩),
    Function.comp_id, WithBot.coe_eq_coe, div_left_inj₀ (Real.log_pos one_lt_two).ne',
    hp id T y hy, F.congr (antisymmRel_push_id T)] using h

/-- **Asymptotic restriction via complete CAT(0) spaces.** Arbitrarily small exponential
overhead suffices precisely when every placement in every complete CAT(0) spectral space
respects the price inequality. Either tensor may vanish. -/
theorem pow_le_iff_forall_priceBits_le [Fintype V] [DecidableEq V] [Nonempty V]
    {s t : PartyTensor K V} :
    (∀ k : ℕ, ∃ C : ℕ, ∀ r : ℕ, s ^ (k * r) ≤ unit K V (C * 2 ^ r) * t ^ (k * r)) ↔
    ∀ (X : Type) [MetricSpace X] [CompleteCAT0Space X] [DecidableEq X]
      (S : SpectralSpace K X) (z : V → X),
      S.toPricedSpace.priceBits z s ≤ S.toPricedSpace.priceBits z t := by
  classical
  rw [← SpectralPoint.forall_le_iff_pow_le]
  by_cases hs : ∃ x, s.entry x ≠ 0
  · obtain ⟨x, hx⟩ := hs
    have pos (F : SpectralPoint K V) : 0 < F s := one_pos.trans_le (F.toUpperFunctional.one_le hx)
    by_cases ht : ∃ y, t.entry y ≠ 0
    · obtain ⟨y, hy⟩ := ht
      simp only [PricedSpace.priceBits, show ∃ x, s.entry x ≠ 0 from ⟨x, hx⟩,
        show ∃ y, t.entry y ≠ 0 from ⟨y, hy⟩, ite_true, WithBot.coe_le_coe,
        div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)]
      constructor
      · intro h X _ _ _ S z
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (pos _) (h _))
          (S.toPricedSpace.scale_nonneg z)
      · intro h F
        obtain ⟨X, m, c, e, S, z, _, he⟩ := exists_completeCAT0Space_of_spectralPoint F
        have le := h X S z
        rwa [he s x hx, he t y hy, Real.log_le_log_iff (pos _)
          (one_pos.trans_le (F.toUpperFunctional.one_le hy))] at le
    · let F := SpectralPoint.support K V
      obtain ⟨X, m, c, e, S, z, _⟩ := exists_completeCAT0Space_of_spectralPoint F
      refine iff_of_false (fun h => ?_) (fun h => ?_)
      · exact (pos F).not_ge ((h F).trans_eq (F.toUpperFunctional.eq_zero (by simpa using ht)))
      · simpa [PricedSpace.priceBits, show ∃ x, s.entry x ≠ 0 from ⟨x, hx⟩, ht] using h X S z
  · have hz : ∀ x, s.entry x = 0 := by simpa using hs
    exact iff_of_true (fun F => (F.toUpperFunctional.eq_zero hz).le.trans (F.nonneg _))
      (fun _ _ _ _ S z => by rw [(S.toPricedSpace.priceBits_eq_bot_iff z s).mpr hz]; exact bot_le)

end Space

end Cslib.Circuits.Arithmetic.Separation.Curvature
