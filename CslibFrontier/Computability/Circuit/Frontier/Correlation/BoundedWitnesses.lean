/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation
public import CslibFrontier.Computability.Circuit.Frontier.Correlation.CutMultiplicity
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialTail
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Ring

/-!
# Quadratic correlation for circuits from witness tails and scaled sums

Fix `d ≥ 1`. Let a Boolean circuit on `n` visible bits and any number of hidden bits have
fan-in at most two and at most `(1 + 1.80002 / d) n` inner gates. If `a` counts accepting
witnesses and the uniform mean of `(a - 1).choose d` on visible inputs is at most `δ`,
absolute correlation with the nonconstructively chosen `hardForm` is at most
`2 δ + 2^(-n / (1000000 d))` for all sufficiently large `n`. For `d = 1` this charges one
unit per accepting witness after the first on each input. For at most `d` witnesses on
each visible input the charge vanishes.

The circuit graph has cycle rank at most the number of inner gates minus the number of
visible inputs read, plus one. If at least `2.1 n / (1000000 d)` inputs are unread,
their cut already gives the bound. Otherwise a matched-pair layout gives a narrow cut
where the first moment bound on the feasible state counts applies.

A second criterion allows signed weights on witness bits and a product scale on visible
bits. Such a scale factors across every cut, including the one found by the layout.
For example, impose the local tests `aᵢ ∨ (yᵢ = bᵢ)` on disjoint visible pairs `aᵢ, bᵢ`
and hidden bits `yᵢ`, together with a predicate on the visible input alone. Each true `aᵢ`
doubles the number of witnesses on acceptance. Assigning a visible factor of one half to
that value makes every positive count one. The singleton list then gives zero residual
and unit mean square, even for exponentially large raw counts.

## Main results

* `abs_correlation_quadForm_le_of_witnessTail` gives the finite cut bound for this mean.
* `abs_correlation_quadForm_le_of_witnessTailSecondMoment` gives the first/second-moment
  rank/Frobenius finite cut bound without the additive `d + 3` rank-gap loss.
* `abs_correlation_quadForm_le_of_witnessFactorialMoments` replaces that raw second moment
  by low-order factorial moments of the accepting-witness count.
* `abs_correlation_quadForm_le_of_witnessAverageTail` controls those moments from the average
  witness tail itself, with no additional distributional hypothesis.
* `eventually_abs_correlation_hardForm_le_of_witnessTail` gives its gate-count version.
* `eventually_abs_correlation_hardForm_le_of_productResidual` permits product weights on both
  visible and witness bits. It retains the exponential residual if the approximating sign has
  mean square at most `2 ^ (d + 3)`. The mean interpolation error is charged separately.
* `sq_correlation_quadForm_mul_le_of_boundedWitnesses` gives the finite cut obstruction.
* `eventually_abs_correlation_hardForm_le_of_boundedWitnesses` gives the gate bound.

The bounded-ambiguity tradeoff is original to this development.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Filter Matrix Asymptotics Cslib.ForMathlib.Asymptotics

universe v

variable {σ : Signature.{v}} {n k d : ℕ}

/-- Every feasible assignment on the cut is induced by some accepting witness, even when
different witnesses give the same assignment. -/
theorem ncard_feasibleCutStates_le_witnesses (c : Circuit σ (n + k) 1)
    (I : Interpretation σ Bool) (Acc : Set Bool) (L : Set (Compiler.Vertex c))
    (x : Fin n → Bool) :
    ((Compiler.hiddenNetwork c I fun _ => Acc).feasibleCutStates L x).ncard ≤
      {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard := by
  refine (ncard_le_ncard ?_ (toFinite _)).trans (ncard_image_le
    (f := fun y : Fin k → Bool => ((Compiler.graph c).edgeCut L).domRestrict
      (fun e => c.program.trace I (Fin.append x y) e.signal.val)) (toFinite _))
  rintro s ⟨α, hα, rfl⟩
  obtain ⟨y, hy⟩ := (Compiler.satisfies_hiddenNetwork_iff c I (fun _ => Acc)).mp hα
  obtain ⟨ho, rfl⟩ := Compiler.satisfies_iff.mp hy
  exact ⟨y, ho 0, rfl⟩

/-- **Bounded ambiguity at a cut.** At most `d` accepting witnesses per visible input
suffice for the degree-`d` correlation bound, irrespective of the witness length. -/
theorem sq_correlation_quadForm_mul_le_of_boundedWitnesses
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (h : ∀ x, {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard ≤ d)
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2)) :
    let N := Compiler.hiddenNetwork c I fun _ => Acc
    correlation {x | BitString.quadForm Q x} N.accepted ^ 2 *
        2 ^ (Q + Qᵀ).cutRank (N.readIn L) ≤
      ((2 ^ ((Compiler.graph c).edgeCut L).ncard + d).choose d : ℕ) := by
  exact (Compiler.hiddenNetwork c I fun _ => Acc).sq_correlation_quadForm_mul_le_of_cutMultiplicity
    L Q (fun _ => Finset.Icc 1 d) (fun _ => by simp) fun x hx => Finset.mem_Icc.mpr
      ⟨(ncard_pos (toFinite _)).mpr (((Compiler.hiddenNetwork c I fun _ =>
          Acc).nonempty_feasibleCutStates_iff L x).mpr hx),
        (ncard_feasibleCutStates_le_witnesses c I Acc L x).trans (h x)⟩

/-- Transfer a bound on the mean degree-`d` accepting-witness tail to the feasible cut states
of the single-output hidden-witness network. -/
private theorem sum_feasibleCutStates_tail_le (c : Circuit σ (n + k) 1)
    (I : Interpretation σ Bool) (Acc : Set Bool) (L : Set (Compiler.Vertex c)) {δ : ℝ}
    (ht : (∑ x : Fin n → Bool,
      (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n) :
    (∑ x : Fin n → Bool,
      ((((Compiler.hiddenNetwork c I fun _ => Acc).feasibleCutStates L x).ncard - 1).choose d :
        ℝ)) ≤ δ * 2 ^ Fintype.card (Fin n) := by
  rw [Fintype.card_fin]
  refine (Finset.sum_le_sum fun x _ => ?_).trans ht
  gcongr
  exact ncard_feasibleCutStates_le_witnesses c I Acc L x

private theorem accepted_hiddenNetwork_one (c : Circuit σ (n + k) 1)
    (I : Interpretation σ Bool) (Acc : Set Bool) :
    (Compiler.hiddenNetwork c I fun _ => Acc).accepted =
      {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc} := by
  simp only [Compiler.accepted_hiddenNetwork, Fin.forall_fin_one]

/-- A circuit can have arbitrarily many witnesses on some inputs. The average
of the binomial tail on visible inputs pays for all excess feasible cut states. -/
theorem abs_correlation_quadForm_le_of_witnessTail
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x : Fin n → Bool,
      (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n)
    (hgap : (2 : ℝ) ^ ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank ((Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) :
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤ 2 * δ + r := by
  rw [← accepted_hiddenNetwork_one c I Acc]
  exact (Compiler.hiddenNetwork c I fun _ => Acc).abs_correlation_le_of_binomialTail
    L Q hd hr (sum_feasibleCutStates_tail_le c I Acc L ht) hgap

/-- **Circuit-level first/second-moment witness-tail bound.** The first and second moments of
the raw accepting-witness tail dominate the corresponding feasible-cut-state moments. The
rank/Frobenius estimate therefore applies directly to a nondeterministic Boolean circuit. -/
theorem abs_correlation_quadForm_le_of_witnessTailSecondMoment
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hd : 0 < d) {δ τ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x : Fin n → Bool,
      (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n)
    (ht2 : (∑ x : Fin n → Bool,
      (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ) ^ 2) ≤
        τ ^ 2 * 2 ^ n)
    (hgap : (2 : ℝ) ^ ((((Compiler.graph c).edgeCut L).ncard + 1) * d) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank
        ((Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) :
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
        2 * δ + √(1 + 4 * δ + 4 * τ ^ 2) * r := by
  rw [← accepted_hiddenNetwork_one c I Acc]
  refine (Compiler.hiddenNetwork c I fun _ => Acc).abs_correlation_le_of_binomialTailSecondMoment
    L Q hd hr (sum_feasibleCutStates_tail_le c I Acc L ht) ?_ hgap
  rw [Fintype.card_fin]
  refine (Finset.sum_le_sum fun x _ => ?_).trans ht2
  gcongr
  exact ncard_feasibleCutStates_le_witnesses c I Acc L x

/-- **Circuit-level first-moment factorial bound.** Besides the degree-`d` ambiguity tail,
assume a bound on the sum of the first `d` positive factorial moments of the raw accepting-witness
count. This replaces the raw second-moment hypothesis in the Frobenius bound and retains the
smaller rank-gap exponent. -/
theorem abs_correlation_quadForm_le_of_witnessFactorialMoments
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hd : 0 < d) {δ μ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x : Fin n → Bool,
      (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n)
    (hm : (∑ x : Fin n → Bool, ∑ j ∈ Finset.range d,
      (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard.choose
        (j + 1) : ℕ) : ℝ)) ≤ μ * 2 ^ n)
    (hgap : (2 : ℝ) ^ ((((Compiler.graph c).edgeCut L).ncard + 1) * d) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank
        ((Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) :
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
        2 * δ + √(1 + 4 * μ) * r := by
  rw [← accepted_hiddenNetwork_one c I Acc]
  refine (Compiler.hiddenNetwork c I fun _ => Acc).abs_correlation_le_of_binomialFactorialMoments
    L Q hd hr (sum_feasibleCutStates_tail_le c I Acc L ht) ?_ hgap
  rw [Fintype.card_fin]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => ?_).trans hm
  gcongr
  exact ncard_feasibleCutStates_le_witnesses c I Acc L x

/-- **Circuit-level average-tail bound.** A bound on the mean degree-`d` accepting-witness tail
alone controls both the approximation error and all factorial moments used by the
binomial-basis estimate. -/
theorem abs_correlation_quadForm_le_of_witnessAverageTail
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x : Fin n → Bool,
      (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n)
    (hgap : (2 : ℝ) ^ ((((Compiler.graph c).edgeCut L).ncard + 1) * d) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank
        ((Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) :
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
        2 * δ + √(1 + 4 * ((2 : ℝ) ^ d - 1) * (1 + δ)) * r := by
  rw [← accepted_hiddenNetwork_one c I Acc]
  exact (Compiler.hiddenNetwork c I fun _ => Acc).abs_correlation_le_of_binomialAverageTail
    L Q hd hr (sum_feasibleCutStates_tail_le c I Acc L ht) hgap

/-- The matched-pair coefficient leaves room for the ambiguity cost when fewer than
`2.1 γ n` visible coordinates are unread. The graph-size error is uniform in the witness length. -/
private theorem eventually_narrow_layout (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (hγd : (d : ℝ) * γ = 1 / 1000000) :
    ∀ᶠ n : ℕ in atTop, ∀ (V E : Type) [Finite V] [Finite E] (G : Multigraph V E),
      G.toSimpleGraph.Connected → G.Loopless → G.MaxDegreeLE 3 →
      ∀ s r : ℕ, G.cycleRank + r ≤ s + 1 → Nat.card V ≤ 4 * s + 3 →
      (d : ℝ) * (s - (n : ℝ)) ≤ 90001 / 50000 * n → (n : ℝ) - r ≤ 21 / 10 * γ * n →
      ∃ π : Layout V,
        (d : ℝ) + 3 + (((G.width π + 1) * d : ℕ) : ℝ) + γ / 100 * n - ((n / 2 : ℕ) : ℝ) ≤
        -(2 * γ) * n := by
  obtain ⟨C, hC⟩ := layoutBound_pairBound (γ / 1000) (by positivity)
  filter_upwards [eventually_const_le_mul ((d : ℝ) * (C + 1) + 2 * d + 5)
    (show (0 : ℝ) < 1 / 10000000 by norm_num)] with n hbudget
  intro V E _ _ G hconn hloop hdeg s r hcycle hV hsize hread
  obtain ⟨π, hπ⟩ := hC V E G hconn hloop hdeg
  refine ⟨π, ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hs : (s : ℝ) ≤ 3 * n := by
    rcases le_total (s : ℝ) n with h | h
    · linarith
    · cast_nlinarith only [hd, hsize, h]
  have hdβ : (d : ℝ) * G.cycleRank ≤ (90001 / 50000 + 21 / 10000000) * n + d := by
    cast_linarith only [mul_le_mul_of_nonneg_left (by exact_mod_cast hcycle :
        (G.cycleRank : ℝ) + r ≤ s + 1) (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_left hread (Nat.cast_nonneg d), hsize, congrArg (· * (n : ℝ)) hγd]
  have hw : (d : ℝ) * G.width π ≤ 4999977 / 10000000 * n + d * (C + 1) + 1 := by
    unfold Gaussian.PairBound.pairBoundCoefficient at hπ
    cast_linarith only [mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg d), hdβ, hcycle, hV,
      hs, hd, congrArg (· * (G.cycleRank : ℝ)) hγd, congrArg (· * (Nat.card V : ℝ)) hγd]
  have hγ' : γ ≤ 1 / 1000000 := by cast_nlinarith only [hγd, hd, hγ]
  cast_linarith only [hw, show n ≤ 2 * (n / 2) + 1 by omega, hbudget,
    mul_le_mul_of_nonneg_right hγ' hn]

/-- Many unread coordinates already force small correlation, with no ambiguity hypothesis. -/
private theorem small_of_unread {V E : Type} (N : Network Bool (Fin n) V E)
    {γ : ℝ} (hγn : 20 ≤ γ * n) {Q : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hQ : ∀ U : Set (Fin n), U.ncard = n / 2 →
      ((n / 2 : ℕ) : ℝ) ≤ (Q + Qᵀ).cutRank U + γ / 100 * n)
    (h : 21 / 10 * γ * n ≤ ((min N.readᶜ.ncard (n / 2) : ℕ) : ℝ)) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤ (2 : ℝ) ^ (-γ * n) := by
  obtain ⟨D, hD, hc⟩ := exists_subset_card_eq (min_le_left N.readᶜ.ncard (n / 2))
  have hρ := ncard_le_cutRank_add_of_bisection hQ (D := D) (by omega)
  have H : correlation {x | BitString.quadForm Q x} N.accepted ^ 2 *
      2 ^ (Q + Qᵀ).cutRank D ≤ 2 * 2 ^ (0 : ℕ) := by
    simpa using sq_correlation_quadForm_mul_le_of_dependsOn Q N.accepted (D := D)
      (N.dependsOn_read.mono (subset_compl_comm.mp hD))
  refine abs_le_two_rpow_of_sq_le
    ((le_rpow_of_mul_two_pow_le H (r := D.ncard - γ / 100 * n) (by linarith)).trans ?_)
  gcongr
  · norm_num
  · rw [hc]
    cast_linarith

private theorem eventually_small_or_gap (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (n + k) 1), c.FanInAtMost 2 →
      (d : ℝ) * ((c.innerSize : ℝ) - n) ≤ 90001 / 50000 * n →
      let r := (2 : ℝ) ^ (-((1 / 1000000 : ℝ) / d) * n)
      |correlation {x | hardForm n x}
        {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤ r ∨
      ∃ L : Set (Compiler.Vertex c),
        (2 : ℝ) ^ ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3) ≤
          r ^ 2 * 2 ^ (hardMatrix n + (hardMatrix n)ᵀ).cutRank
            ((Compiler.hiddenNetwork c I fun _ => Acc).readIn L) := by
  let γ : ℝ := (1 / 1000000) / d
  have hγ : 0 < γ := by positivity
  have hγd : (d : ℝ) * γ = 1 / 1000000 := by
    have : (d : ℝ) ≠ 0 := by positivity
    dsimp only [γ]
    field_simp
  filter_upwards [eventually_narrow_layout hd hγ hγd,
    Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul isLittleO_hardDeficiency
      (by positivity : 0 < γ / 100),
    eventually_const_le_mul 20 hγ] with n hlayout he hn
  intro k σ I Acc c hfan hsize
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  have hQ (U : Set (Fin n)) (hU : U.ncard = n / 2) :
      ((n / 2 : ℕ) : ℝ) ≤ (hardMatrix n + (hardMatrix n)ᵀ).cutRank U + γ / 100 * n :=
    (half_le_cutRank_hardMatrix_add n U hU).trans (add_le_add_right he _)
  by_cases hm : 21 / 10 * γ * n ≤ ((min N.readᶜ.ncard (n / 2) : ℕ) : ℝ)
  · left
    rw [← accepted_hiddenNetwork_one c I Acc]
    exact small_of_unread N hn hQ hm
  have hhalf : 21 / 10 * γ * n ≤ ((n / 2 : ℕ) : ℝ) := by
    have hg : γ ≤ 1 / 1000000 := by cast_nlinarith only [hγd, hd, hγ]
    cast_linarith only [hn, show n ≤ 2 * (n / 2) + 1 by omega,
      mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg n)]
  have hlt : N.readᶜ.ncard < n / 2 :=
    lt_of_not_ge fun ha => hm (by rw [min_eq_right ha]; exact hhalf)
  rw [min_eq_left hlt.le] at hm
  have hsum : N.readᶜ.ncard + N.read.ncard = n := by
    rw [add_comm, ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcycle := Compiler.cycleRank_add_ncard_read_hiddenNetwork_le c I (fun _ => Acc) hfan
    (Compiler.connected c)
  obtain ⟨π, hπ⟩ := hlayout _ _ (Compiler.graph c) (Compiler.connected c) Compiler.loopless
    (Compiler.maxDegreeLE le_rfl hfan) c.innerSize N.read.ncard
    (by simpa only [Nat.add_one_sub_one, one_mul] using hcycle)
    (Compiler.card_vertex_le hfan) hsize (by cast_linarith only [hm, hsum])
  obtain ⟨t, -, hX⟩ := N.exists_ncard_readIn_initial_eq π
    (Compiler.ncard_readAt_hiddenNetwork_le c I _) (k := n / 2) (by omega)
  refine .inr ⟨π.initial t, ?_⟩
  let G := Compiler.graph c
  let m := (G.width π + 1) * d
  let ρ := (hardMatrix n + (hardMatrix n)ᵀ).cutRank (N.readIn (π.initial t))
  have he : (d : ℝ) + 3 + (m : ℝ) - ρ ≤ -(2 * γ) * n := by
    have hr := hQ _ hX
    unfold m ρ
    linarith only [hπ, hr]
  refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by
    change ((N.edgeCut (π.initial t)).ncard + 1) * d + d + 3 ≤ m + d + 3
    dsimp only [m]
    gcongr
    exact G.ncard_frontier_le_width π t)).trans ?_
  change (2 : ℝ) ^ (m + d + 3) ≤ (2 ^ (-γ * n)) ^ 2 * 2 ^ ρ
  real_log [he]

/-- **Average witness tail at a linear gate budget.** For fixed positive `d` and large
visible length and at most `(1 + 1.80002 / d) n` inner gates, bound absolute correlation
by twice the average binomial tail plus the bounded-ambiguity error. The budget `δ` may
depend on the circuit and the length. -/
theorem eventually_abs_correlation_hardForm_le_of_witnessTail (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (n + k) 1), c.FanInAtMost 2 →
      (d : ℝ) * ((c.innerSize : ℝ) - n) ≤ 90001 / 50000 * n →
      ∀ δ : ℝ,
      (∑ x : Fin n → Bool,
        (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
          δ * 2 ^ n →
      |correlation {x | hardForm n x}
        {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
          2 * δ + (2 : ℝ) ^ (-((1 / 1000000 : ℝ) / d) * n) := by
  filter_upwards [eventually_small_or_gap hd] with n hn
  intro k σ I Acc c hfan hsize δ ht
  rcases hn k σ I Acc c hfan hsize with hs | ⟨L, hgap⟩
  · have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left
      ((Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _).trans ht) (by positivity)
    exact hs.trans (le_add_of_nonneg_left (by positivity))
  exact abs_correlation_quadForm_le_of_witnessTail c I Acc L (hardMatrix n)
    hd (by positivity) ht hgap

private theorem spectrumRankBound_le_two_pow (w d h : ℕ) (hh : h ≤ 1) :
    spectrumRankBound (2 ^ w) h d 0 ≤ 2 ^ ((w + 1) * d) := by
  calc
    _ ≤ spectrumRankBound (2 ^ w) 1 d 0 := by
      unfold spectrumRankBound
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _ ?_
      simp only [Nat.multichoose_eq]
      exact Nat.choose_le_choose _ (Nat.sub_le_sub_right (Nat.add_le_add_right hh _) _)
    _ ≤ (2 ^ w + 1) ^ d := by
      rw [spectrumRankBound_one_zero]
      exact Nat.choose_add_le_add_one_pow _ _
    _ ≤ _ := by
      rw [pow_mul, pow_succ, mul_two]
      gcongr
      exact Nat.one_le_two_pow

open Classical in
/-- A product scale on visible bits has rank at most one across every cut. Interpolate
the scaled signed witness sum on a fixed list and pay only the mean residual on acceptance
and the second moment of the approximating sign. -/
theorem eventually_abs_correlation_hardForm_le_of_productResidual (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (n + k) 1), c.FanInAtMost 2 →
      (d : ℝ) * ((c.innerSize : ℝ) - n) ≤ 90001 / 50000 * n →
      ∀ (w : Fin k → Bool → ℝ) (v : Fin n → Bool → ℝ) (D : Finset ℝ), D.card ≤ d →
      let T := {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}
      let z := fun x => weightedWitnessCount c I (fun _ => Acc) w x * ∏ i, v i (x i)
      let R := fun x => ∏ u ∈ D, (1 - u⁻¹ * z x)
      let P := ∑ x, (1 - 2 * R x) ^ 2
      let p := max 1 (√(P / (2 ^ (d + 3) * 2 ^ n)))
      ∀ δ : ℝ,
        (∑ x, if x ∈ T then |R x| else 0) ≤ δ * 2 ^ n →
        |correlation {x | hardForm n x} T| ≤
          2 * δ + p * (2 : ℝ) ^ (-((1 / 1000000 : ℝ) / d) * n) := by
  filter_upwards [eventually_small_or_gap hd] with n hn
  intro k σ I Acc c hfan hsize w v D hD T z R P p δ herr
  have hp : 1 ≤ p := le_max_left _ _
  let r := (2 : ℝ) ^ (-((1 / 1000000 : ℝ) / d) * n)
  have hmass : P ≤ p ^ 2 * (2 ^ (d + 3) * 2 ^ n) := by
    rw [← div_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_iff.mp (show √(P / (2 ^ (d + 3) * 2 ^ n)) ≤ p from le_max_right _ _)).2
  rcases hn k σ I Acc c hfan hsize with hs | ⟨L, hgap⟩
  · have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left
      ((Finset.sum_nonneg fun _ _ => by split <;> positivity).trans herr) (by positivity)
    exact hs.trans ((le_mul_of_one_le_left (by positivity) hp).trans
      (le_add_of_nonneg_left (by positivity)))
  let X := (Compiler.hiddenNetwork c I fun _ => Acc).readIn L
  let G := Matrix.of fun (i : X → Bool) (j : ↥Xᶜ → Bool) =>
    (∏ a : X, v a (i a)) * ∏ b : ↥Xᶜ, v b (j b)
  have hprod (x : Fin n → Bool) :
      G (X.domRestrict x) (Xᶜ.domRestrict x) = ∏ i, v i (x i) :=
    Fintype.prod_subtype_mul_prod_subtype (· ∈ X) (fun i => v i (x i))
  have H := abs_correlation_quadForm_le_of_witnessResidual c I (fun _ => Acc)
    (a := d) (b := 0) L (hardMatrix n) w G (fun _ => D) (fun _ => ∅)
    (fun _ => hD) (fun _ => le_rfl)
  dsimp only at H
  unfold X at hprod
  simp only [hprod, Finset.prod_empty, mul_one, Fin.forall_fin_one] at H
  refine le_of_mul_le_mul_right (H.trans ?_) (by positivity : (0 : ℝ) < 2 ^ n)
  rw [add_mul, mul_assoc 2]
  refine add_le_add (by gcongr) ?_
  let W := ((Compiler.graph c).edgeCut L).ncard
  let ρ := (hardMatrix n + (hardMatrix n)ᵀ).cutRank X
  have hK : (spectrumRankBound (2 ^ W) G.rank d 0 : ℝ) * 2 ^ (d + 3) ≤ r ^ 2 * 2 ^ ρ := by
    refine le_trans ?_ hgap
    rw [Nat.add_assoc, pow_add (2 : ℝ) _ (d + 3)]
    gcongr
    exact_mod_cast spectrumRankBound_le_two_pow W d _ (Matrix.rank_outer_le_one _ _)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  let K : ℝ := spectrumRankBound (2 ^ W) G.rank d 0
  change K * P * 2 ^ n ≤ (p * r * 2 ^ n) ^ 2 * 2 ^ ρ
  calc
    _ ≤ K * (p ^ 2 * (2 ^ (d + 3) * 2 ^ n)) * 2 ^ n := by gcongr
    _ = K * 2 ^ (d + 3) * (p ^ 2 * (2 ^ n) ^ 2) := by ring
    _ ≤ r ^ 2 * 2 ^ ρ * (p ^ 2 * (2 ^ n) ^ 2) := by gcongr
    _ = _ := by ring

/-- **Bounded-witness gate lower bound.** For each fixed positive `d`, every circuit of
fan-in at most two with at most `(1 + 9/(5d)) n` inner gates and at most `d` accepting
witnesses on each visible input has exponentially small absolute correlation with
`hardForm n`. The witness length is arbitrary and the basis may depend on `n`. For `d = 1`
this gives `2.8 n` gates, and for `d = 2` it gives `1.9 n`. -/
theorem eventually_abs_correlation_hardForm_le_of_boundedWitnesses (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (n + k) 1), c.FanInAtMost 2 →
      (d : ℝ) * ((c.innerSize : ℝ) - n) ≤ 9 / 5 * n →
      (∀ x, {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard ≤ d) →
      |correlation {x | hardForm n x}
        {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
          (2 : ℝ) ^ (-((1 / 1000000 : ℝ) / d) * n) := by
  filter_upwards [eventually_abs_correlation_hardForm_le_of_witnessTail hd] with n hn
  intro k σ I Acc c hfan hsize h
  have ht (x : Fin n → Bool) :
      ({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d = 0 :=
    Nat.choose_eq_zero_of_lt (by have := h x; omega)
  simpa using hn k σ I Acc c hfan (by linarith [Nat.cast_nonneg (α := ℝ) n]) 0 (by simp [ht])

end Cslib.Circuits.Frontier
