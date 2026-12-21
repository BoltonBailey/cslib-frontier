/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.AverageCase
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.Hypergraph.Certificates
public import CslibFrontier.Computability.Circuit.Frontier.LowerBound
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Tactic.LinarithCast

/-!
# Unconditional bounded-fan-in frontier lower bounds via signal hypergraphs

Combining the post-layout Steiner hypergraph compiler
(`CslibFrontier/Computability/Circuit/Frontier/Compiler/Hypergraph/Compiler.lean`), the adaptive
bipartite Gaussian layout theorem
(`CslibFrontier/Computability/Circuit/Frontier/Compiler/Hypergraph/Gaussian.lean`), and the six
verified rational dual-LP certificates
(`CslibFrontier/Computability/Circuit/Frontier/Compiler/Hypergraph/Certificates.lean`) yields
strictly stronger unconditional circuit lower bounds across bounded fan-in `r ≥ 3`:

* For any `HyperDualCert r K₀ a b` with coefficient
  `L = hyperCoeff r a b = (r - 1) (1 - max b (-a)) / ((r + 1) a + b)`:
  - **Arity-weighted & worst-case (`eventually_lt_sum_arity_of_cert`,
    `eventually_lt_mul_multiarySize_of_cert`, `eventually_lt_mul_innerSize_of_cert`):**
    every circuit of fan-in at most `r` deciding a dense rectangle-free family `S_n ⊆ U^n`
    satisfies `∑ k ∈ c.program.multiaryGates, ((arity k + 1) * a + b) > (1 - max b (-a) - ε) * n`,
    and hence `(r - 1) * c.multiarySize > (L - ε) * n` (nullary and unary gates are completely
    free).
  - **Average-case (`eventually_agreement_le_sum_arity_of_cert`,
    `eventually_agreement_le_multiarySize_of_cert`, `eventually_agreement_le_innerSize_of_cert`):**
    below `(1 - max b (-a) - ε) * n` arity-weighted supply (in particular below `(L - ε) * n`
    for `(r - 1) * c.multiarySize`), agreement with a `(K_n, b_n)`-rectangle-biased family is at
    most `1/2 + b_n + exp (-γ * n)` with `γ > 0` uniform over `U`, `S`, `K`, `b`, `σ`, `I`, and
    `Acc`.
  - **Nondeterministic (`eventually_lt_sum_arity_of_nondeterministicDecides_of_cert`,
    `eventually_lt_mul_multiarySize_of_nondeterministicDecides_of_cert`,
    `eventually_lt_mul_innerSize_of_nondeterministicDecides_of_cert`):** when `b ≤ 0` (so
    `max b (-a) ≤ 0`), hiding arbitrary witness inputs preserves the input-supply inequality
    uniformly in the witness length `k`, giving the same arity-weighted and `(L - ε) * n` bounds
    against nondeterministic circuits as well.

Instantiating the verified certificates yields unconditional lower bounds at:
* `r = 3` (Slepian + star-cone): `2 s > (4.4199 - ε) n`, worst-case, average-case, and
  nondeterministic (improving `4n` in
  `CslibFrontier/Computability/Circuit/Frontier/BoundedFanIn.lean`; `cert_r3_sheppard` in
  `Certificates.lean` also gives a Slepian-free `4.4011n` certificate via the parametric theorems);
* `r = 4` (Sheppard + star-cone): `3 s > (4.4792 - ε) n`, worst-case, average-case, and
  nondeterministic;
* `r = 8` (Slepian + star-cone): `7 s > (4.6666 - ε) n`, worst-case, average-case, and
  nondeterministic;
* `r = 16` (Slepian + star-cone): `15 s > (4.9798 - ε) n`, worst-case and average-case;
* `r = 64` (Slepian): `63 s > (6.0012 - ε) n`, worst-case and average-case.

## Main results

* `Cslib.Circuits.Frontier.Hypergraph.eventually_lt_sum_arity_of_cert`,
  `Cslib.Circuits.Frontier.Hypergraph.eventually_lt_mul_multiarySize_of_cert`,
  `Cslib.Circuits.Frontier.Hypergraph.eventually_lt_mul_innerSize_of_cert`: arity-weighted and
  uniform worst-case lower bounds from any `HyperDualCert`.
* `Cslib.Circuits.Frontier.Hypergraph.eventually_agreement_le_sum_arity_of_cert`,
  `Cslib.Circuits.Frontier.Hypergraph.eventually_agreement_le_multiarySize_of_cert`,
  `Cslib.Circuits.Frontier.Hypergraph.eventually_agreement_le_innerSize_of_cert`: arity-weighted
  and uniform average-case correlation bounds from any `HyperDualCert`.
* `eventually_lt_sum_arity_of_nondeterministicDecides_of_cert`,
  `eventually_lt_mul_multiarySize_of_nondeterministicDecides_of_cert`,
  `eventually_lt_mul_innerSize_of_nondeterministicDecides_of_cert`: arity-weighted and uniform
  nondeterministic lower bounds from any `HyperDualCert` with `b ≤ 0`.
-/

public section

namespace Cslib.Circuits.Frontier.Hypergraph

open Filter Asymptotics Cslib.ForMathlib.Asymptotics Real Set Cslib.Circuits
  Cslib.Circuits.Frontier

universe u v

/-! ### Rescaled demand-and-supply algebra for `HyperDualCert` -/

/-- The rescaled error `(3 r + 2) / (1 - c_n) + max (3 / (1 - c_n)) |c_n| * L` charged for a
`log_q K` budget `L`. -/
private noncomputable def errTerm (r : ℕ) (a b : ℚ) (L : ℝ) : ℝ :=
  (3 * (r : ℝ) + 2) / (1 - max (b : ℝ) (-a)) +
    max (3 / (1 - max (b : ℝ) (-a))) |max (b : ℝ) (-a)| * L

/-- The coefficient `κ` of `log (v + 1)` and vertex-budget multiplier in the rescaled demand. -/
private noncomputable def kappa (a b : ℚ) : ℝ :=
  max (max 1 ((4 + 1 / Real.log 2) / (1 - max (b : ℝ) (-a)))) (1 / (a : ℝ))

/-- The error term is nonnegative and dominates both the input-supply loss `|c_n| * L` and the
constant demand terms `(3 r + 2 + 3 L) / (1 - c_n)`. -/
private theorem errTerm_bounds {r K₀ : ℕ} {a b : ℚ} (hcert : HyperDualCert r K₀ a b) {L : ℝ}
    (hL : 0 ≤ L) :
    0 ≤ errTerm r a b L ∧
      |max (b : ℝ) (-a)| * L ≤ errTerm r a b L ∧
      3 * (r : ℝ) + 2 + 3 * L ≤ (1 - max (b : ℝ) (-a)) * errTerm r a b L := by
  have h1c : 0 < 1 - max (b : ℝ) (-a) := by cast_linarith [hcert.hnum]
  unfold errTerm
  set c := max (b : ℝ) (-a)
  set M := max (3 / (1 - c)) |c|
  have h3 : 3 ≤ (1 - c) * M := (div_le_iff₀' h1c).mp (le_max_left _ _)
  have hc : |c| ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (abs_nonneg c).trans hc
  have hr : 0 ≤ (3 * (r : ℝ) + 2) / (1 - c) := by positivity
  have hrc : (1 - c) * ((3 * (r : ℝ) + 2) / (1 - c)) = 3 * r + 2 := mul_div_cancel₀ _ h1c.ne'
  exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_right hc hL],
    by linarith [mul_le_mul_of_nonneg_right h3 hL]⟩

private theorem isLittleO_errTerm (r : ℕ) (a b : ℚ) {f : ℕ → ℝ}
    (hf : f =o[atTop] fun n => (n : ℝ)) :
    (fun n => errTerm r a b (f n)) =o[atTop] fun n => (n : ℝ) :=
  (isLittleO_const_id_atTop _).natCast_atTop.add (hf.const_mul_left _)

private theorem logb_le_kappa_mul_log {a b : ℚ} {q v : ℝ} (hc : 0 < 1 - max (b : ℝ) (-a))
    (hq : 2 ≤ q) (hv : 0 ≤ v) :
    Real.logb q (v + 1) ≤ (1 - max (b : ℝ) (-a)) * (kappa a b * Real.log (v + 1)) := by
  have h : 4 + 1 / Real.log 2 ≤ (1 - max (b : ℝ) (-a)) * kappa a b :=
    (div_le_iff₀' hc).mp ((le_max_right _ _).trans (le_max_left _ _))
  rw [← mul_assoc]
  exact (logb_le_mul_log hq (by linarith)).trans
    (mul_le_mul_of_nonneg_right h (Real.log_nonneg (by linarith)))

/-- A graph with `v ≤ g + 1` vertices fits the budget `κ (n + (s_gate + n) + 1)` whenever
`a * g ≤ s_gate` and `0 < a`. -/
private theorem le_kappa_mul {a b : ℚ} {g s_gate v n : ℝ} (ha : (0 : ℝ) < a) (hg : 0 ≤ g)
    (hn : 0 ≤ n) (hgs : (a : ℝ) * g ≤ s_gate) (hv : v ≤ g + 1) :
    v ≤ kappa a b * (n + (s_gate + n) + 1) := by
  have hκ1 : 1 ≤ kappa a b := (le_max_left _ _).trans (le_max_left _ _)
  have hκa : 1 ≤ (a : ℝ) * kappa a b := (div_le_iff₀' ha).mp (le_max_right _ _)
  have hs_nn : 0 ≤ s_gate := (mul_nonneg ha.le hg).trans hgs
  nlinarith

/-- Arity-weighted gate supply bounds from `sum_card_hyperEdge_le_sum_arity`: positivity per
multiary gate, domination of the pin-charged supply, and uniform fan-in-`r` upper bound. -/
private theorem sum_arity_supply_bounds {σ : Signature.{v}} {n r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) (c : Circuit σ n 1) :
    let G : ℝ := ∑ k ∈ c.program.multiaryGates,
      (((σ.Arity (c.program.lines k).op + 1 : ℕ) : ℝ) * a + b)
    (a : ℝ) * c.multiarySize ≤ G ∧
      (∑ w : LiveSignal c, ((hyperEdge c w).card : ℝ)) * a +
        (b : ℝ) * Fintype.card (LiveGate c) ≤ G + a ∧
      (c.FanInAtMost r → G ≤ (((r + 1 : ℕ) : ℝ) * a + b) * c.multiarySize) := by
  intro G
  have hterm_ge (k : Fin c.size) (hk : k ∈ c.program.multiaryGates) :
      (a : ℝ) ≤ ((σ.Arity (c.program.lines k).op + 1 : ℕ) : ℝ) * a + b := by
    cast_nlinarith [hcert.ha, hcert.h2, Program.mem_multiaryGates.mp hk]
  refine ⟨?_, ?_, fun hfan => ?_⟩
  · simpa only [Finset.sum_const, nsmul_eq_mul, Circuit.multiarySize,
      mul_comm (c.program.multiaryGates.card : ℝ)] using Finset.sum_le_sum hterm_ge
  · have hpin : (∑ w : LiveSignal c, ((hyperEdge c w).card : ℝ)) ≤
        (∑ g : LiveGate c, ((σ.Arity (c.program.lines g.val).op + 1 : ℕ) : ℝ)) + 1 := by
      exact_mod_cast sum_card_hyperEdge_le_sum_arity c
    have hlive : (∑ g : LiveGate c,
        (((σ.Arity (c.program.lines g.val).op + 1 : ℕ) : ℝ) * a + b)) ≤ G := by
      rw [Finset.sum_coe_sort (liveGates c) fun k =>
        (((σ.Arity (c.program.lines k).op + 1 : ℕ) : ℝ) * a + b)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => (mem_liveGates_iff.mp hk).mem_multiaryGates)
        fun k hk _ => (Rat.cast_nonneg.mpr hcert.ha.le).trans (hterm_ge k hk)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm (Fintype.card (LiveGate c) : ℝ)] at hlive
    linarith [mul_le_mul_of_nonneg_right hpin (Rat.cast_nonneg.mpr hcert.ha.le)]
  · refine (Finset.sum_le_sum (g := fun _ => (((r + 1 : ℕ) : ℝ) * a + b)) fun k _ => ?_).trans_eq
      (by simp only [Finset.sum_const, nsmul_eq_mul, Circuit.multiarySize, mul_comm])
    cast_nlinarith [hcert.ha, Program.fanInAtMost_iff.mp hfan k]

private theorem hyperCoeff_mul_denom {r K₀ : ℕ} {a b : ℚ} (hcert : HyperDualCert r K₀ a b) :
    (hyperCoeff r a b : ℝ) * (((r + 1 : ℕ) : ℝ) * a + b) =
      ((r : ℝ) - 1) * (1 - max (b : ℝ) (-a)) := by
  have hne : (a : ℝ) * ((r : ℝ) + 1) + b ≠ 0 := by cast_linarith [hcert.hdenom]
  unfold hyperCoeff
  push_cast
  field_simp [hne]

private theorem natCast_le_logb_of_pow_lt {q u K : ℕ} (hq : 1 < q) (h : q ^ u < K) :
    (u : ℝ) ≤ Real.logb q K := by
  rw [Real.le_logb_iff_rpow_le (by exact_mod_cast hq)
    (by exact_mod_cast (Nat.zero_le _).trans_lt h), Real.rpow_natCast]
  exact_mod_cast h.le

/-- Deterministic input-count bound: when the unread inputs carry fewer than `K` assignments,
`c_n * |LiveInput c| ≤ c_n * n + |c_n| * log_q K` regardless of the sign of `c_n`. -/
private theorem input_supply_le_of_unread_lt {U : Type u} [Finite U] [Nontrivial U]
    {σ : Signature.{v}} {n K : ℕ} (c : Circuit σ n 1) (I : Interpretation σ U) (Acc : Set U)
    (lay : Layout (HyperNode c)) (c_n : ℝ)
    (hu : Nat.card U ^ (hyperNetwork c I Acc lay).readᶜ.ncard < K) :
    c_n * (Fintype.card (LiveInput c) : ℝ) ≤ c_n * n + |c_n| * Real.logb (Nat.card U) K := by
  set u := (hyperNetwork c I Acc lay).readᶜ.ncard
  have hsum : (hyperNetwork c I Acc lay).read.ncard + u = Nat.card (Fin n) :=
    ncard_add_ncard_compl _
  rw [read_hyperNetwork, ncard_coe_finset, ← Fintype.card_coe, Nat.card_fin] at hsum
  cast_nlinarith [neg_abs_le c_n, abs_nonneg c_n, natCast_le_logb_of_pow_lt Finite.one_lt_card hu]

/-- Hidden post-layout Steiner network for a nondeterministic circuit `c : Circuit σ (n + k) 1`. -/
private noncomputable def hiddenHyperNetwork {U : Type u} {σ : Signature.{v}} {n k : ℕ}
    (c : Circuit σ (n + k) 1) (I : Interpretation σ U) (Acc : Set U)
    (lay : Layout (HyperNode c)) : Network U (Fin n) (HyperNode c) (SteinerEdge c) :=
  ((hyperNetwork c I Acc lay).reindex finSumFinEquiv.symm).hide

private theorem accepted_hiddenHyperNetwork {U : Type u} [Nonempty U] {σ : Signature.{v}}
    {n k : ℕ} (c : Circuit σ (n + k) 1) (I : Interpretation σ U) (Acc : Set U)
    (lay : Layout (HyperNode c)) :
    (hiddenHyperNetwork c I Acc lay).accepted =
      {x | ∃ y : Fin k → U, c.eval I (Fin.append x y) 0 ∈ Acc} := by
  ext x
  simp only [hiddenHyperNetwork, Network.accepted_hide, Network.accepted_reindex,
    accepted_hyperNetwork, mem_ofPred_eq]
  refine exists_congr fun y => Eq.to_iff <| congrArg (c.eval I · 0 ∈ Acc) ?_
  rw [← Fin.append_comp_sumElim, Function.comp_assoc]
  exact congrArg (Fin.append x y ∘ ·) finSumFinEquiv.self_comp_symm

/-- Nondeterministic input-count bound when `c_n ≤ 0`: hiding the `k` witness inputs can only
decrease the number of read inputs below `|LiveInput c|`, so `n - log_q K ≤ |LiveInput c|`
multiplied by `c_n ≤ 0` yields `c_n * |LiveInput c| ≤ c_n * n + |c_n| * log_q K`. -/
private theorem input_supply_le_of_hidden_unread_lt {U : Type u} [Finite U] [Nontrivial U]
    {σ : Signature.{v}} {n k K : ℕ} (c : Circuit σ (n + k) 1) (I : Interpretation σ U)
    (Acc : Set U) (lay : Layout (HyperNode c)) {c_n : ℝ} (hc_n : c_n ≤ 0)
    (hu : Nat.card U ^ (hiddenHyperNetwork c I Acc lay).readᶜ.ncard < K) :
    c_n * (Fintype.card (LiveInput c) : ℝ) ≤ c_n * n + |c_n| * Real.logb (Nat.card U) K := by
  set H := hiddenHyperNetwork c I Acc lay
  have hsum : H.read.ncard + H.readᶜ.ncard = n := by
    simpa [Nat.card_fin] using ncard_add_ncard_compl H.read
  have hread_le : H.read.ncard ≤ Fintype.card (LiveInput c) := by
    have h1 := (Network.ncard_read_hide_le
      ((hyperNetwork c I Acc lay).reindex finSumFinEquiv.symm)).trans
      (Network.ncard_read_reindex (hyperNetwork c I Acc lay) finSumFinEquiv.symm).le
    rwa [read_hyperNetwork, ncard_coe_finset, ← Fintype.card_coe] at h1
  rw [abs_of_nonpos hc_n]
  cast_nlinarith [natCast_le_logb_of_pow_lt Finite.one_lt_card hu]

/-- Rescaled supply inequality turning a hypergraph width bound into the `Demand` supply shape on
`w̃ = (w - c_n * n) / (1 - c_n)` and `s̃ = s_gate + n`. -/
private theorem rescaled_hyperSupply_le {r K₀ : ℕ} {a b : ℚ} (hcert : HyperDualCert r K₀ a b)
    {η : ℝ} (hη : 0 < η) (C : ℝ) (n : ℕ) {s_gate : ℝ} (v : ℕ) (w : ℝ) {e_val logK : ℝ}
    (hs : 0 ≤ s_gate) (he_nn : 0 ≤ e_val) (he_in : |max (b : ℝ) (-a)| * logK ≤ e_val)
    (hw : w ≤ s_gate + (max (b : ℝ) (-a) * n + |max (b : ℝ) (-a)| * logK) +
      (η * (1 - max (b : ℝ) (-a))) * v + C) :
    let c_n := max (b : ℝ) (-a)
    (w - c_n * n) / (1 - c_n) ≤
      (1 / (1 - c_n) + η) * ((s_gate + n) - n + e_val) + η * v + C / (1 - c_n) := by
  have h1c : 0 < 1 - max (b : ℝ) (-a) := by cast_linarith [hcert.hnum]
  dsimp only
  set c_n := max (b : ℝ) (-a)
  rw [div_le_iff₀ h1c]
  nlinarith [div_mul_cancel₀ C h1c.ne', one_div_mul_cancel h1c.ne',
    mul_nonneg (mul_nonneg h1c.le hη.le) (add_nonneg hs he_nn)]

/-- Shared asymptotic demand-vs-supply engine for both deterministic and nondeterministic
arity-weighted hypergraph lower bounds. -/
private theorem eventually_lt_of_hyperSupply {U : Type u} [Finite U] [Nontrivial U]
    {S : ∀ n, Set (Fin n → U)} {K : ℕ → ℕ} {r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ > 0, ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (g inp v w : ℕ) (s_gate : ℝ),
      (a : ℝ) * g ≤ s_gate → v ≤ g + 1 →
      (w : ℝ) ≤ s_gate + max (b : ℝ) (-a) * inp + ξ * v + C →
      max (b : ℝ) (-a) * (inp : ℝ) ≤
        max (b : ℝ) (-a) * n + |max (b : ℝ) (-a)| * Real.logb (Nat.card U) (K n) →
      Real.logb (Nat.card U) (S n).ncard ≤
        (w : ℝ) + ((2 * (r + 1) : ℕ) : ℝ) + r + 3 * Real.logb (Nat.card U) (K n) +
          Real.logb (Nat.card U) ((v : ℝ) + 1) →
      (1 - max (b : ℝ) (-a) - ε) * n < s_gate := by
  have h1c_n : 0 < 1 - max (b : ℝ) (-a) := by cast_linarith [hcert.hnum]
  have ha_pos : (0 : ℝ) < a := Rat.cast_pos.mpr hcert.ha
  set c_n := max (b : ℝ) (-a)
  set A := 1 / (1 - c_n)
  have hA : 0 < A := one_div_pos.mpr h1c_n
  have hA_inv : 1 / A = 1 - c_n := one_div_one_div (1 - c_n)
  set q := Nat.card U
  have hq1 : (1 : ℝ) < q := by exact_mod_cast Finite.one_lt_card
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Finite.one_lt_card (α := U))
  set e : ℕ → ℝ := fun n =>
    ((n : ℝ) - Real.logb q (S n).ncard) / (1 - c_n) + errTerm r a b (Real.logb q (K n))
  have he : e =o[atTop] fun n => (n : ℝ) :=
    (((isLittleO_sub_logb_ncard hSK.isLittleO_deficit).const_mul_left (1 / (1 - c_n))).congr_left
      fun n => by ring).add (isLittleO_errTerm r a b (IsLittleO.logb hSK.isLittleO_log q))
  have hκ0 : 0 ≤ kappa a b := zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨η₀, hη₀, H⟩ := eventually_lt_of_demand hA hκ0 hε
  refine ⟨η₀ * (1 - c_n), mul_pos hη₀ h1c_n, fun C => ?_⟩
  filter_upwards [H η₀ hη₀ le_rfl (C / (1 - c_n)) e he, hSK.eventually_rectangleFree,
    eventually_card_mul_sq_le_ncard hSK] with n hn hfreen hbign
  intro g inp v w s_gate hgs hvg hw hinp hdemand
  have hs_nn : 0 ≤ s_gate := (mul_nonneg ha_pos.le g.cast_nonneg).trans hgs
  have hSne : (S n).Nonempty := (ncard_pos (toFinite _)).mp
    ((Nat.mul_pos Nat.card_pos (pow_pos hfreen.pos 2)).trans_le hbign)
  have hX : 0 ≤ ((n : ℝ) - Real.logb q (S n).ncard) / (1 - c_n) :=
    div_nonneg (by linarith [logb_ncard_le_self hSne]) h1c_n.le
  obtain ⟨hE_nn, hE_in, hE_ge⟩ :=
    errTerm_bounds hcert (Real.logb_nonneg (b := q) (x := K n) hq1 (Nat.one_le_cast.mpr hfreen.pos))
  have hsupply := rescaled_hyperSupply_le hcert hη₀ C n v w hs_nn (add_nonneg hX hE_nn)
    (hE_in.trans (le_add_of_nonneg_left hX)) (by linarith [hw, hinp])
  have hdem : (n : ℝ) ≤ ((w : ℝ) - c_n * n) / (1 - c_n) + e n + kappa a b * Real.log (v + 1) := by
    refine le_of_mul_le_mul_left ?_ h1c_n
    have hW := mul_div_cancel₀ ((w : ℝ) - c_n * n) h1c_n.ne'
    have hX' := mul_div_cancel₀ ((n : ℝ) - Real.logb q (S n).ncard) h1c_n.ne'
    cast_linarith [hdemand, logb_le_kappa_mul_log h1c_n hq2 (Nat.cast_nonneg (α := ℝ) v)]
  have hres := hn _ v _ (by positivity) (by positivity)
    (le_kappa_mul ha_pos g.cast_nonneg n.cast_nonneg hgs (by exact_mod_cast hvg)) hdem hsupply
  rw [hA_inv] at hres
  linarith

private theorem lt_mul_multiarySize_of_lt_sum_arity {σ : Signature.{v}} {n m r K₀ : ℕ}
    {a b : ℚ} (hcert : HyperDualCert r K₀ a b) {c : Circuit σ m 1} (hfan : c.FanInAtMost r)
    {ε : ℝ} (h : (1 - max (b : ℝ) (-a) - ε * (((r + 1 : ℕ) : ℝ) * a + b) / ((r : ℝ) - 1)) * n <
      ∑ k ∈ c.program.multiaryGates,
        (((σ.Arity (c.program.lines k).op + 1 : ℕ) : ℝ) * a + b)) :
    ((hyperCoeff r a b : ℝ) - ε) * n < ((r : ℝ) - 1) * c.multiarySize := by
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by cast_linarith [hcert.hr]
  have hlt := h.trans_le ((sum_arity_supply_bounds hcert c).2.2 hfan)
  cast_nlinarith [hcert.hdenom, mul_lt_mul_of_pos_left hlt hr1,
    mul_div_cancel₀ (ε * (((r + 1 : ℕ) : ℝ) * a + b)) hr1.ne', hyperCoeff_mul_denom hcert]

/-! ### General worst-case, average-case, and nondeterministic meta-theorems -/

/-- **Arity-weighted worst-case hypergraph frontier lower bound.** From any verified
`HyperDualCert r K₀ a b`, every circuit of fan-in at most `r` deciding a dense rectangle-free
family `S_n ⊆ U^n` satisfies
`∑ k ∈ c.program.multiaryGates, ((arity k + 1) * a + b) > (1 - max b (-a) - ε) * n`
for all large `n` (charging each multiary gate by its actual arity rather than `r`; nullary and
unary gates are completely free). -/
theorem eventually_lt_sum_arity_of_cert {U : Type u} [Finite U] [Nontrivial U]
    {S : ∀ n, Set (Fin n → U)} {K : ℕ → ℕ} {r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost r → c.Decides I Acc (S n) →
        (1 - max (b : ℝ) (-a) - ε) * n <
          ∑ k ∈ c.program.multiaryGates,
            (((σ.Arity (c.program.lines k).op + 1 : ℕ) : ℝ) * a + b) := by
  obtain ⟨ξ, hξ, H⟩ := eventually_lt_of_hyperSupply hcert hSK hε
  obtain ⟨C, hC⟩ := exists_layout_hyperWidth_le_pins hcert hξ
  filter_upwards [H (C + a), hSK.eventually_rectangleFree, eventually_card_mul_sq_le_ncard hSK] with
    n hn hfreen hbign σ I Acc c hfan hS
  obtain ⟨lay, hlay⟩ := hC c hfan
  set N := hyperNetwork c I Acc lay
  have hacc : N.accepted = S n :=
    Set.ext fun x => by simpa only [N, accepted_hyperNetwork, mem_ofPred_eq] using (hS x).symm
  rw [← hacc] at hfreen hbign
  have hmr : max r 1 = r := max_eq_left (Nat.one_le_of_lt hcert.hr)
  have hdem := N.logb_ncard_accepted_le hfreen hbign lay (w := hyperWidth c lay)
    (d := 2 * (r + 1)) (m := r) (width_hyperNetwork c I Acc lay).le
    (maxDegreeLE_hyperNetwork hfan I Acc lay)
    (fun u => hmr ▸ ncard_readAt_hyperNetwork_le hfan I Acc lay u)
  rw [hacc] at hdem
  obtain ⟨hG_ge, hG_pins, _⟩ := sum_arity_supply_bounds hcert c
  exact hn c.multiarySize (Fintype.card (LiveInput c)) (Nat.card (HyperNode c))
    (hyperWidth c lay) _ hG_ge (card_hyperNode_le c) (by linarith [hlay, hG_pins])
    (input_supply_le_of_unread_lt c I Acc lay _ (hfreen.pow_ncard_compl_lt N.dependsOn_read hbign))
    hdem

/-- **Worst-case hypergraph frontier lower bound (charging only multiary gates).** From any
verified `HyperDualCert r K₀ a b`, every circuit of fan-in at most `r` deciding a dense
rectangle-free family `S_n ⊆ U^n` has `(r - 1) * c.multiarySize > (hyperCoeff r a b - ε) * n`
for all large `n` (constant and unary gates are completely free). -/
theorem eventually_lt_mul_multiarySize_of_cert {U : Type u} [Finite U] [Nontrivial U]
    {S : ∀ n, Set (Fin n → U)} {K : ℕ → ℕ} {r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost r → c.Decides I Acc (S n) →
        ((hyperCoeff r a b : ℝ) - ε) * n < ((r : ℝ) - 1) * c.multiarySize := by
  have hc_s : 0 < (((r + 1 : ℕ) : ℝ) * a + b) := by exact_mod_cast hcert.hdenom
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by cast_linarith [hcert.hr]
  exact (eventually_lt_sum_arity_of_cert.{u, v} hcert hSK (by positivity)).mono
    fun _ hn σ I Acc c hfan hS =>
      lt_mul_multiarySize_of_lt_sum_arity hcert hfan (hn σ I Acc c hfan hS)

/-- **Worst-case hypergraph frontier lower bound (`innerSize`).** -/
theorem eventually_lt_mul_innerSize_of_cert {U : Type u} [Finite U] [Nontrivial U]
    {S : ∀ n, Set (Fin n → U)} {K : ℕ → ℕ} {r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost r → c.Decides I Acc (S n) →
        ((hyperCoeff r a b : ℝ) - ε) * n < ((r : ℝ) - 1) * c.innerSize :=
  (eventually_lt_mul_multiarySize_of_cert.{u, v} hcert hSK hε).mono fun _ hn σ I Acc c hfan hS =>
    (hn σ I Acc c hfan hS).trans_le (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr c.multiarySize_le_innerSize)
      (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.one_le_of_lt hcert.hr))))

/-- **Arity-weighted nondeterministic hypergraph frontier lower bound.** Whenever `b ≤ 0` (so
`max b (-a) ≤ 0`), every nondeterministic circuit `c : Circuit σ (n + k) 1` of fan-in at most `r`
with any number `k` of witness inputs deciding `S_n` satisfies
`∑ g ∈ c.program.multiaryGates, ((arity g + 1) * a + b) > (1 - max b (-a) - ε) * n`
for all large `n`. -/
theorem eventually_lt_sum_arity_of_nondeterministicDecides_of_cert
    {U : Type u} [Finite U] [Nontrivial U] {S : ∀ n, Set (Fin n → U)} {K : ℕ → ℕ}
    {r K₀ : ℕ} {a b : ℚ} (hcert : HyperDualCert r K₀ a b) (hb : b ≤ 0)
    (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ (n + k) 1), c.FanInAtMost r → c.NondeterministicDecides I Acc (S n) →
        (1 - max (b : ℝ) (-a) - ε) * n <
          ∑ g ∈ c.program.multiaryGates,
            (((σ.Arity (c.program.lines g).op + 1 : ℕ) : ℝ) * a + b) := by
  obtain ⟨ξ, hξ, H⟩ := eventually_lt_of_hyperSupply hcert hSK hε
  obtain ⟨C, hC⟩ := exists_layout_hyperWidth_le_pins hcert hξ
  have hc_n_le : max (b : ℝ) (-a) ≤ 0 :=
    max_le (Rat.cast_nonpos.mpr hb) (neg_nonpos.mpr (Rat.cast_nonneg.mpr hcert.ha.le))
  filter_upwards [H (C + a), hSK.eventually_rectangleFree, eventually_card_mul_sq_le_ncard hSK] with
    n hn hfreen hbign k σ I Acc c hfan hS
  obtain ⟨lay, hlay⟩ := hC c hfan
  set N := hiddenHyperNetwork c I Acc lay
  have hacc : N.accepted = S n :=
    Set.ext fun x => by
      simpa only [N, accepted_hiddenHyperNetwork, mem_ofPred_eq] using (hS x).symm
  rw [← hacc] at hfreen hbign
  have hmr : max r 1 = r := max_eq_left (Nat.one_le_of_lt hcert.hr)
  have hreadAt (u : HyperNode c) : (N.readAt u).ncard ≤ r :=
    (Network.ncard_readAt_hide_le _ u).trans
      ((Network.ncard_readAt_reindex _ _ u).trans_le
        (hmr ▸ ncard_readAt_hyperNetwork_le hfan I Acc lay u))
  have hdem := N.logb_ncard_accepted_le hfreen hbign lay (w := hyperWidth c lay)
    (d := 2 * (r + 1)) (m := r) (width_hyperNetwork c I Acc lay).le
    (maxDegreeLE_hyperNetwork hfan I Acc lay) hreadAt
  rw [hacc] at hdem
  obtain ⟨hG_ge, hG_pins, _⟩ := sum_arity_supply_bounds hcert c
  exact hn c.multiarySize (Fintype.card (LiveInput c)) (Nat.card (HyperNode c))
    (hyperWidth c lay) _ hG_ge (card_hyperNode_le c) (by linarith [hlay, hG_pins])
    (input_supply_le_of_hidden_unread_lt c I Acc lay hc_n_le
      (hfreen.pow_ncard_compl_lt N.dependsOn_read hbign)) hdem

/-- **Nondeterministic hypergraph frontier lower bound (charging only multiary gates).** Whenever
`b ≤ 0` (so `max b (-a) ≤ 0`), every nondeterministic circuit `c : Circuit σ (n + k) 1` of fan-in
at most `r` with any number `k` of witness inputs deciding `S_n` satisfies
`(r - 1) * c.multiarySize > (hyperCoeff r a b - ε) * n` for all large `n`. -/
theorem eventually_lt_mul_multiarySize_of_nondeterministicDecides_of_cert
    {U : Type u} [Finite U] [Nontrivial U] {S : ∀ n, Set (Fin n → U)} {K : ℕ → ℕ}
    {r K₀ : ℕ} {a b : ℚ} (hcert : HyperDualCert r K₀ a b) (hb : b ≤ 0)
    (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ (n + k) 1), c.FanInAtMost r → c.NondeterministicDecides I Acc (S n) →
        ((hyperCoeff r a b : ℝ) - ε) * n < ((r : ℝ) - 1) * c.multiarySize := by
  have hc_s : 0 < (((r + 1 : ℕ) : ℝ) * a + b) := by exact_mod_cast hcert.hdenom
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by cast_linarith [hcert.hr]
  exact (eventually_lt_sum_arity_of_nondeterministicDecides_of_cert.{u, v} hcert hb hSK
    (by positivity)).mono fun _ hn k σ I Acc c hfan hS =>
      lt_mul_multiarySize_of_lt_sum_arity hcert hfan (hn k σ I Acc c hfan hS)

/-- **Nondeterministic hypergraph frontier lower bound (`innerSize`).** -/
theorem eventually_lt_mul_innerSize_of_nondeterministicDecides_of_cert
    {U : Type u} [Finite U] [Nontrivial U] {S : ∀ n, Set (Fin n → U)} {K : ℕ → ℕ}
    {r K₀ : ℕ} {a b : ℚ} (hcert : HyperDualCert r K₀ a b) (hb : b ≤ 0)
    (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ (n + k) 1), c.FanInAtMost r → c.NondeterministicDecides I Acc (S n) →
        ((hyperCoeff r a b : ℝ) - ε) * n < ((r : ℝ) - 1) * c.innerSize :=
  (eventually_lt_mul_multiarySize_of_nondeterministicDecides_of_cert.{u, v} hcert hb hSK hε).mono
    fun _ hn k σ I Acc c hfan hS => (hn k σ I Acc c hfan hS).trans_le
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr c.multiarySize_le_innerSize)
        (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.one_le_of_lt hcert.hr))))

/-- Agreement bound from a residual `R` bounding the bias of every accepting set. -/
private theorem agreement_le_of_forall_bias {U : Type u} [Finite U] [Nonempty U] {n : ℕ}
    {S : Set (Fin n → U)} {f : (Fin n → U) → U} {β R : ℝ}
    (h : ∀ A : Set U, |signedCount S {x | f x ∈ A}| ≤ 2 * β * {x | f x ∈ A}.ncard + R)
    (Acc : Set U) : agreement S {x | f x ∈ Acc} ≤ 1 / 2 + β + R / (Nat.card U : ℝ) ^ n := by
  have h' := agreement_le (h Acc) (h Accᶜ)
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, ← two_mul, mul_div_mul_left _ _ two_ne_zero,
    add_div, mul_div_cancel_left₀ _ two_ne_zero] at h'
  exact h'

/-- Single-circuit agreement bound for a narrow hypergraph layout. -/
private theorem agreement_le_of_hyperLayout {U : Type u} [Finite U] [Nontrivial U]
    {σ : Signature.{v}} {n K r : ℕ} (hr : 1 ≤ r) (c : Circuit σ n 1) (hfan : c.FanInAtMost r)
    (I : Interpretation σ U) (Acc : Set U) {S : Set (Fin n → U)} {b_bias : ℝ}
    (hS : RectangleBias S K b_bias) (hb : 0 ≤ b_bias) (lay : Layout (HyperNode c))
    (hu : Nat.card U ^ (hyperNetwork c I Acc lay).readᶜ.ncard < K) :
    agreement S {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b_bias +
      ((K ^ 3 * (Nat.card (HyperNode c) + 1) *
        Nat.card U ^ (hyperWidth c lay + (3 * r + 2)) : ℕ) : ℝ) / (Nat.card U : ℝ) ^ n := by
  set q := Nat.card U
  set V := Nat.card (HyperNode c)
  set w := hyperWidth c lay
  have bound (A : Set U) :
      |signedCount S {x | c.eval I x 0 ∈ A}| ≤
        2 * b_bias * {x | c.eval I x 0 ∈ A}.ncard +
          (((K - 1) ^ 2 * (V * q ^ (w + (3 * r + 2)) +
            q ^ (hyperNetwork c I Acc lay).readᶜ.ncard) : ℕ) : ℝ) := by
    have h := (hyperNetwork c I A lay).abs_signedCount_accepted_le lay
      (fun _ _ _ => satisfies_unique c I A lay) hb hS (w := w) (d := 2 * (r + 1)) (m := r)
      (width_hyperNetwork c I A lay).le (maxDegreeLE_hyperNetwork hfan I A lay)
      (fun u => max_eq_left hr ▸ ncard_readAt_hyperNetwork_le hfan I A lay u)
    rwa [accepted_hyperNetwork, read_hyperNetwork, ← read_hyperNetwork (Acc := Acc),
      show w + 2 * (r + 1) + r = w + (3 * r + 2) by omega] at h
  have hres : (K - 1) ^ 2 * (V * q ^ (w + (3 * r + 2)) +
      q ^ (hyperNetwork c I Acc lay).readᶜ.ncard) ≤ K ^ 3 * (V + 1) * q ^ (w + (3 * r + 2)) := by
    have hq1 : 1 ≤ q ^ (w + (3 * r + 2)) := Nat.one_le_pow _ _ Nat.card_pos
    calc _ ≤ K ^ 2 * (V * K * q ^ (w + (3 * r + 2)) + K * q ^ (w + (3 * r + 2))) := by
          gcongr
          · exact Nat.sub_le K 1
          · exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hu)
          · exact hu.le.trans (Nat.le_mul_of_pos_right _ hq1)
      _ = K ^ 3 * (V + 1) * q ^ (w + (3 * r + 2)) := by ring
  refine (agreement_le_of_forall_bias bound Acc).trans ?_
  gcongr

/-- Narrow-unread branch of the average-case hypergraph bound at a fixed input length `n`. -/
private theorem agreement_le_of_unread_lt_step {U : Type u} [Finite U] [Nontrivial U]
    {σ : Signature.{v}} {n K' r K₀ : ℕ} {a b : ℚ} (hcert : HyperDualCert r K₀ a b)
    {ε η C b_bias γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hK' : 1 ≤ K')
    (c : Circuit σ n 1) (hfan : c.FanInAtMost r) (I : Interpretation σ U) (Acc : Set U)
    {S : Set (Fin n → U)} (hS : RectangleBias S K' b_bias) (hb_nn : 0 ≤ b_bias)
    (lay : Layout (HyperNode c))
    (hlay : (hyperWidth c lay : ℝ) ≤
      (∑ w : LiveSignal c, ((hyperEdge c w).card : ℝ)) * a +
        (b : ℝ) * Fintype.card (LiveGate c) +
        max (b : ℝ) (-a) * Fintype.card (LiveInput c) +
        (η * (1 - max (b : ℝ) (-a))) * Nat.card (HyperNode c) + C)
    (hu : Nat.card U ^ (hyperNetwork c I Acc lay).readᶜ.ncard < K')
    (hsize : (∑ k ∈ c.program.multiaryGates,
      (((σ.Arity (c.program.lines k).op + 1 : ℕ) : ℝ) * a + b)) ≤
        (1 - max (b : ℝ) (-a) - ε) * n)
    (hγ_le : γ / Real.log 2 ≤ ε / 2)
    (hn : ∀ s v w : ℝ, 0 ≤ s → 0 ≤ v → v ≤ kappa a b * (n + s + 1) →
      s ≤ (1 + (1 - max (b : ℝ) (-a)) - ε) * n →
      w ≤ (1 / (1 - max (b : ℝ) (-a)) + η) * (s - n + errTerm r a b (Real.logb (Nat.card U) K')) +
        η * v + (C + a) / (1 - max (b : ℝ) (-a)) →
      w + errTerm r a b (Real.logb (Nat.card U) K') +
        kappa a b * Real.log (v + 1) < (1 - (1 / (1 - max (b : ℝ) (-a))) * ε / 2) * n) :
    agreement S {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b_bias + Real.exp (-(γ * n)) := by
  have h1c_n : 0 < 1 - max (b : ℝ) (-a) := by cast_linarith [hcert.hnum]
  have ha_pos : (0 : ℝ) < a := Rat.cast_pos.mpr hcert.ha
  set c_n := max (b : ℝ) (-a)
  set q := Nat.card U
  have hq1 : (1 : ℝ) < q := mod_cast Finite.one_lt_card
  have hq2 : (2 : ℝ) ≤ q := mod_cast (Finite.one_lt_card (α := U))
  have hq0 : 0 < q := Nat.card_pos
  have hK_pos : (0 : ℝ) < K' := by positivity
  obtain ⟨he_nn, he_in, he_ge⟩ :=
    errTerm_bounds hcert (Real.logb_nonneg hq1 (Nat.one_le_cast.mpr hK'))
  obtain ⟨hG_ge, hG_pins, _⟩ := sum_arity_supply_bounds hcert c
  have hG_nn := (mul_nonneg ha_pos.le (Nat.cast_nonneg (α := ℝ) c.multiarySize)).trans hG_ge
  set V := Nat.card (HyperNode c)
  set w := hyperWidth c lay
  have hmargin := hn (_ + n) V _ (by positivity) (by positivity)
    (le_kappa_mul ha_pos (Nat.cast_nonneg _) n.cast_nonneg hG_ge
      (by exact_mod_cast card_hyperNode_le c)) (by linarith)
    (rescaled_hyperSupply_le hcert hη (C + a) n V w hG_nn he_nn he_in
      (by linarith [hlay, hG_pins, input_supply_le_of_unread_lt c I Acc lay c_n hu]))
  have hlogR : Real.logb q ((K' ^ 3 * (V + 1) * q ^ (w + (3 * r + 2)) : ℕ) : ℝ) ≤
      (1 - γ / Real.log 2) * n := by
    push_cast
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one hq1]
    have hmul : (1 - c_n) * ((1 - 1 / (1 - c_n) * ε / 2) * n) = (1 - c_n - ε / 2) * n := by
      field_simp [h1c_n.ne']
    cast_linarith [mul_div_cancel₀ ((w : ℝ) - c_n * n) h1c_n.ne',
      mul_lt_mul_of_pos_left hmargin h1c_n, mul_le_mul_of_nonneg_right hγ_le n.cast_nonneg,
      logb_le_kappa_mul_log h1c_n hq2 (Nat.cast_nonneg (α := ℝ) V)]
  have hexp := div_pow_le_exp hq2 (by positivity) (by positivity) hlogR
  linarith [agreement_le_of_hyperLayout (Nat.one_le_of_lt hcert.hr) c hfan I Acc hS hb_nn lay hu,
    div_mul_cancel₀ γ (Real.log_pos one_lt_two).ne' ▸ hexp]

/-- **Arity-weighted average-case hypergraph frontier lower bound.** From any verified
`HyperDualCert r K₀ a b` and `ε > 0`, there is an exponent `γ > 0` (uniform over the alphabet
`U`, target family `S`, rectangle threshold `K`, bias `b_bias`, basis `σ`, interpretation `I`, and
accepting set `Acc`) such that every circuit of fan-in at most `r` with arity-weighted gate supply
at most `(1 - max b (-a) - ε) * n` agrees with `S_n` on at most `1 / 2 + b_bias n + exp (-γ * n)`
of all inputs in `U^n`. -/
theorem eventually_agreement_le_sum_arity_of_cert {r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (S : ∀ n, Set (Fin n → U))
      (K : ℕ → ℕ) (b_bias : ℕ → ℝ), (∀ᶠ n in atTop, RectangleBias (S n) (K n) (b_bias n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
        (c : Circuit σ n 1), c.FanInAtMost r →
          (∑ k ∈ c.program.multiaryGates,
            (((σ.Arity (c.program.lines k).op + 1 : ℕ) : ℝ) * a + b)) ≤
              (1 - max (b : ℝ) (-a) - ε) * n →
          agreement (S n) {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b_bias n + Real.exp (-(γ * n)) := by
  have h1c_n : 0 < 1 - max (b : ℝ) (-a) := by cast_linarith [hcert.hnum]
  set c_n := max (b : ℝ) (-a)
  obtain ⟨η, hη, H⟩ := eventually_add_lt_of_le (one_div_pos.mpr h1c_n)
    (zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _)) : 0 ≤ kappa a b) hε
  obtain ⟨C, hC⟩ := exists_layout_hyperWidth_le_pins hcert (ξ := η * (1 - c_n)) (mul_pos hη h1c_n)
  set μ := min (ε / 2) (1 / 2)
  have hμ : 0 < μ := lt_min (by positivity) (by norm_num)
  have hγ : 0 < μ * Real.log 2 := by positivity
  refine ⟨μ * Real.log 2, hγ, fun U _ _ S K b_bias hbias hK => ?_⟩
  set q := Nat.card U
  have hq0 : 0 < q := Nat.card_pos
  have hq1 : (1 : ℝ) < q := by exact_mod_cast Finite.one_lt_card (α := U)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast Finite.one_lt_card (α := U)
  set K' : ℕ → ℕ := fun n => max (K n) 2
  have hlogbK := isLittleO_logb_max_two hK q
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 + 2 * Real.logb q (K' n) ≤ (1 - 1 / 2) * n :=
    Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul
      ((isLittleO_const_id_atTop 1).natCast_atTop.add (hlogbK.const_mul_left 2))
      (by norm_num : (0 : ℝ) < 1 - 1 / 2)
  filter_upwards [H ((C + a) / (1 - c_n)) (fun n => errTerm r a b (Real.logb q (K' n)))
    (isLittleO_errTerm r a b hlogbK), hbias, hsmall] with n hn hbiasn hsmalln σ I Acc c hfan hsize
  obtain ⟨lay, hlay⟩ := hC c hfan
  have hK'2 : 2 ≤ K' n := le_max_right _ _
  have hK'1 : 1 ≤ K' n := Nat.one_le_of_lt hK'2
  have hS : RectangleBias (S n) (K' n) (b_bias n) := hbiasn.mono (le_max_left _ _)
  have hb_nn : 0 ≤ b_bias n := hS.nonneg <| by
    simpa [Nat.card_eq_fintype_card] using
      le_pow_half_of_logb (Finite.one_lt_card (α := U)) hK'1 hsmalln
  by_cases hu : K' n ≤ q ^ (hyperNetwork c I Acc lay).readᶜ.ncard
  · have hbound (A_set : Set U) := by
      simpa only [accepted_hyperNetwork] using hS.abs_signedCount_le_of_dependsOn hb_nn
        (hyperNetwork c I A_set lay).dependsOn_read hK'1
        (by simpa only [read_hyperNetwork] using hu)
    have hlogR : Real.logb q ((q * K' n ^ 2 : ℕ) : ℝ) ≤ (1 - μ) * n := by
      push_cast
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one hq1]
      cast_linarith [mul_le_mul_of_nonneg_right (min_le_right (ε / 2) (1 / 2)) n.cast_nonneg]
    exact (agreement_le_of_forall_bias hbound Acc).trans (by
      linarith [div_pow_le_exp hq2 (by positivity) hμ.le hlogR])
  · exact agreement_le_of_unread_lt_step hcert hη hγ hK'1 c hfan I Acc hS hb_nn lay
      hlay (not_le.mp hu) hsize
      ((mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne').trans_le (min_le_left _ _))
      (by simpa only [one_div_one_div] using hn)

/-- **Average-case hypergraph frontier lower bound (charging only multiary gates).** From any
verified `HyperDualCert r K₀ a b` and `ε > 0`, there is an exponent `γ > 0` (uniform over the
alphabet `U`, target family `S`, rectangle threshold `K`, bias `b_bias`, basis `σ`,
interpretation `I`, and accepting set `Acc`) such that every circuit of fan-in at most `r` with
`(r - 1) * c.multiarySize ≤ (hyperCoeff r a b - ε) * n` agrees with `S_n` on at most
`1 / 2 + b_bias n + exp (-γ * n)` of all inputs in `U^n`. -/
theorem eventually_agreement_le_multiarySize_of_cert {r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (S : ∀ n, Set (Fin n → U))
      (K : ℕ → ℕ) (b_bias : ℕ → ℝ), (∀ᶠ n in atTop, RectangleBias (S n) (K n) (b_bias n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
        (c : Circuit σ n 1), c.FanInAtMost r →
          ((r : ℝ) - 1) * c.multiarySize ≤ ((hyperCoeff r a b : ℝ) - ε) * n →
          agreement (S n) {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b_bias n + Real.exp (-(γ * n)) := by
  have hc_s : 0 < (((r + 1 : ℕ) : ℝ) * a + b) := by exact_mod_cast hcert.hdenom
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by cast_linarith [hcert.hr]
  set ε' := ε * (((r + 1 : ℕ) : ℝ) * a + b) / ((r : ℝ) - 1)
  obtain ⟨γ, hγ, H⟩ :=
    eventually_agreement_le_sum_arity_of_cert.{u, v} hcert (ε := ε') (by positivity)
  refine ⟨γ, hγ, fun U _ _ S K b_bias hbias hK => (H U S K b_bias hbias hK).mono
    fun n hn σ I Acc c hfan hs =>
      hn σ I Acc c hfan (((sum_arity_supply_bounds hcert c).2.2 hfan).trans ?_)⟩
  nlinarith [mul_le_mul_of_nonneg_left hs hc_s.le,
    mul_div_cancel₀ (ε * (((r + 1 : ℕ) : ℝ) * a + b)) hr1.ne',
    hyperCoeff_mul_denom hcert]

/-- **Average-case hypergraph frontier lower bound (`innerSize`).** -/
theorem eventually_agreement_le_innerSize_of_cert {r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (S : ∀ n, Set (Fin n → U))
      (K : ℕ → ℕ) (b_bias : ℕ → ℝ), (∀ᶠ n in atTop, RectangleBias (S n) (K n) (b_bias n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
        (c : Circuit σ n 1), c.FanInAtMost r →
          ((r : ℝ) - 1) * c.innerSize ≤ ((hyperCoeff r a b : ℝ) - ε) * n →
          agreement (S n) {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b_bias n + Real.exp (-(γ * n)) := by
  obtain ⟨γ, hγ, H⟩ := eventually_agreement_le_multiarySize_of_cert.{u, v} hcert hε
  exact ⟨γ, hγ, fun U _ _ S K b_bias hbias hK => (H U S K b_bias hbias hK).mono
    fun n hn σ I Acc c hfan hs => hn σ I Acc c hfan
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr c.multiarySize_le_innerSize)
        (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.one_le_of_lt hcert.hr)))).trans hs)⟩

/-! ### Monotonicity wrappers for rational certificate constants -/

private theorem lt_of_le_coeff {L H m_r ε x : ℝ} {r n : ℕ} (hL : L ≤ H)
    (hm_r : (r : ℝ) - 1 = m_r) (h : (H - ε) * n < ((r : ℝ) - 1) * x) : (L - ε) * n < m_r * x :=
  hm_r ▸ (mul_le_mul_of_nonneg_right (sub_le_sub_right hL ε) n.cast_nonneg).trans_lt h

private theorem eventually_lt_multiary_of_le_coeff {U : Type u} [Finite U] [Nontrivial U]
    {S : ∀ n, Set (Fin n → U)} {K : ℕ → ℕ} {r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) {L m_r : ℝ} (hL : L ≤ (hyperCoeff r a b : ℝ))
    (hm_r : (r : ℝ) - 1 = m_r) (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost r → c.Decides I Acc (S n) →
        (L - ε) * n < m_r * c.multiarySize :=
  (eventually_lt_mul_multiarySize_of_cert.{u, v} hcert hSK hε).mono
    fun _ hn σ I Acc c hfan hS => lt_of_le_coeff hL hm_r (hn σ I Acc c hfan hS)

private theorem eventually_lt_inner_of_le_coeff {U : Type u} [Finite U] [Nontrivial U]
    {S : ∀ n, Set (Fin n → U)} {K : ℕ → ℕ} {r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) {L m_r : ℝ} (hL : L ≤ (hyperCoeff r a b : ℝ))
    (hm_r : (r : ℝ) - 1 = m_r) (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost r → c.Decides I Acc (S n) →
        (L - ε) * n < m_r * c.innerSize :=
  (eventually_lt_mul_innerSize_of_cert.{u, v} hcert hSK hε).mono
    fun _ hn σ I Acc c hfan hS => lt_of_le_coeff hL hm_r (hn σ I Acc c hfan hS)

private theorem eventually_lt_nondet_multiary_of_le_coeff {U : Type u} [Finite U] [Nontrivial U]
    {S : ∀ n, Set (Fin n → U)} {K : ℕ → ℕ} {r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) (hb : b ≤ 0) {L m_r : ℝ} (hL : L ≤ (hyperCoeff r a b : ℝ))
    (hm_r : (r : ℝ) - 1 = m_r) (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ (n + k) 1), c.FanInAtMost r → c.NondeterministicDecides I Acc (S n) →
        (L - ε) * n < m_r * c.multiarySize :=
  (eventually_lt_mul_multiarySize_of_nondeterministicDecides_of_cert.{u, v} hcert hb hSK hε).mono
    fun _ hn k σ I Acc c hfan hS => lt_of_le_coeff hL hm_r (hn k σ I Acc c hfan hS)

private theorem eventually_lt_nondet_inner_of_le_coeff {U : Type u} [Finite U] [Nontrivial U]
    {S : ∀ n, Set (Fin n → U)} {K : ℕ → ℕ} {r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) (hb : b ≤ 0) {L m_r : ℝ} (hL : L ≤ (hyperCoeff r a b : ℝ))
    (hm_r : (r : ℝ) - 1 = m_r) (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ (n + k) 1), c.FanInAtMost r → c.NondeterministicDecides I Acc (S n) →
        (L - ε) * n < m_r * c.innerSize :=
  (eventually_lt_mul_innerSize_of_nondeterministicDecides_of_cert.{u, v} hcert hb hSK hε).mono
    fun _ hn k σ I Acc c hfan hS => lt_of_le_coeff hL hm_r (hn k σ I Acc c hfan hS)

private theorem eventually_agreement_multiary_of_le_coeff {r K₀ : ℕ} {a b : ℚ}
    (hcert : HyperDualCert r K₀ a b) {L m_r : ℝ} (hL : L ≤ (hyperCoeff r a b : ℝ))
    (hm_r : (r : ℝ) - 1 = m_r) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (S : ∀ n, Set (Fin n → U))
      (K : ℕ → ℕ) (b_bias : ℕ → ℝ), (∀ᶠ n in atTop, RectangleBias (S n) (K n) (b_bias n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
        (c : Circuit σ n 1), c.FanInAtMost r → m_r * c.multiarySize ≤ (L - ε) * n →
          agreement (S n) {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b_bias n + Real.exp (-(γ * n)) := by
  obtain ⟨γ, hγ, H⟩ := eventually_agreement_le_multiarySize_of_cert.{u, v} hcert hε
  exact ⟨γ, hγ, fun U _ _ S K b_bias hbias hK => (H U S K b_bias hbias hK).mono
    fun n hn σ I Acc c hfan hs => hn σ I Acc c hfan
      ((hm_r ▸ hs).trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hL ε) n.cast_nonneg))⟩

/-! ### Unconditional bounded-fan-in lower bounds (`r ∈ {3, 4, 8, 16, 64}`) -/

section ConcreteBounds

variable {U : Type u} [Finite U] [Nontrivial U] {S : ∀ n, Set (Fin n → U)} {K : ℕ → ℕ}

/-! #### Fan-in `r = 3` (Slepian + star-cone: `4.4199n`) -/

/-- **Strongest unconditional worst-case lower bound for fan-in at most `3`:**
`2 * c.multiarySize > (44199 / 10000 - ε) * n` (improving `4n` in `BoundedFanIn`). -/
theorem eventually_44199_lt_two_mul_multiarySize (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost 3 → c.Decides I Acc (S n) →
        (44199 / 10000 - ε) * n < 2 * c.multiarySize :=
  eventually_lt_multiary_of_le_coeff cert_r3_slepian
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Strongest unconditional `innerSize` lower bound for fan-in at most `3`:**
`2 * c.innerSize > (44199 / 10000 - ε) * n`. -/
theorem eventually_44199_lt_two_mul_innerSize (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost 3 → c.Decides I Acc (S n) →
        (44199 / 10000 - ε) * n < 2 * c.innerSize :=
  eventually_lt_inner_of_le_coeff cert_r3_slepian
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Strongest unconditional nondeterministic lower bound for fan-in at most `3`:**
`2 * c.multiarySize > (44199 / 10000 - ε) * n`. -/
theorem eventually_44199_lt_two_mul_multiarySize_nondeterministic
    (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ (n + k) 1), c.FanInAtMost 3 → c.NondeterministicDecides I Acc (S n) →
        (44199 / 10000 - ε) * n < 2 * c.multiarySize :=
  eventually_lt_nondet_multiary_of_le_coeff cert_r3_slepian (by norm_num)
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Strongest unconditional nondeterministic `innerSize` lower bound for fan-in at most `3`:**
`2 * c.innerSize > (44199 / 10000 - ε) * n`. -/
theorem eventually_44199_lt_two_mul_innerSize_nondeterministic
    (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ (n + k) 1), c.FanInAtMost 3 → c.NondeterministicDecides I Acc (S n) →
        (44199 / 10000 - ε) * n < 2 * c.innerSize :=
  eventually_lt_nondet_inner_of_le_coeff cert_r3_slepian (by norm_num)
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Strongest unconditional average-case bound for fan-in at most `3` (`44199 / 10000`).** -/
theorem eventually_agreement_le_44199_two_mul_multiarySize {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (S : ∀ n, Set (Fin n → U))
      (K : ℕ → ℕ) (b_bias : ℕ → ℝ), (∀ᶠ n in atTop, RectangleBias (S n) (K n) (b_bias n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
        (c : Circuit σ n 1), c.FanInAtMost 3 → 2 * (c.multiarySize : ℝ) ≤ (44199 / 10000 - ε) * n →
          agreement (S n) {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b_bias n + Real.exp (-(γ * n)) :=
  eventually_agreement_multiary_of_le_coeff cert_r3_slepian
    (by norm_num [hyperCoeff]) (by norm_num) hε

/-- Average-case `innerSize` bound (`44199 / 10000`) for fan-in at most `3`. -/
theorem eventually_agreement_le_44199_two_mul_innerSize {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (S : ∀ n, Set (Fin n → U))
      (K : ℕ → ℕ) (b_bias : ℕ → ℝ), (∀ᶠ n in atTop, RectangleBias (S n) (K n) (b_bias n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
        (c : Circuit σ n 1), c.FanInAtMost 3 → 2 * (c.innerSize : ℝ) ≤ (44199 / 10000 - ε) * n →
          agreement (S n) {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b_bias n + Real.exp (-(γ * n)) := by
  obtain ⟨γ, hγ, H⟩ := eventually_agreement_le_44199_two_mul_multiarySize.{u, v} hε
  exact ⟨γ, hγ, fun U _ _ S K b_bias hbias hK => (H U S K b_bias hbias hK).mono
    fun _ hn σ I Acc c hfan hs => hn σ I Acc c hfan ((mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr c.multiarySize_le_innerSize) zero_le_two).trans hs)⟩

/-! #### Fan-in `r = 4` (Sheppard + star-cone: `4.4792n`) -/

/-- **Unconditional worst-case lower bound for fan-in at most `4`:**
`3 * c.multiarySize > (44792 / 10000 - ε) * n`. -/
theorem eventually_44792_lt_three_mul_multiarySize (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost 4 → c.Decides I Acc (S n) →
        (44792 / 10000 - ε) * n < 3 * c.multiarySize :=
  eventually_lt_multiary_of_le_coeff cert_r4_sheppard
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Unconditional `innerSize` lower bound for fan-in at most `4`:**
`3 * c.innerSize > (44792 / 10000 - ε) * n`. -/
theorem eventually_44792_lt_three_mul_innerSize (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost 4 → c.Decides I Acc (S n) →
        (44792 / 10000 - ε) * n < 3 * c.innerSize :=
  eventually_lt_inner_of_le_coeff cert_r4_sheppard
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Unconditional nondeterministic lower bound for fan-in at most `4`:**
`3 * c.multiarySize > (44792 / 10000 - ε) * n`. -/
theorem eventually_44792_lt_three_mul_multiarySize_nondeterministic
    (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ (n + k) 1), c.FanInAtMost 4 → c.NondeterministicDecides I Acc (S n) →
        (44792 / 10000 - ε) * n < 3 * c.multiarySize :=
  eventually_lt_nondet_multiary_of_le_coeff cert_r4_sheppard (by norm_num)
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Unconditional nondeterministic `innerSize` lower bound for fan-in at most `4`:**
`3 * c.innerSize > (44792 / 10000 - ε) * n`. -/
theorem eventually_44792_lt_three_mul_innerSize_nondeterministic
    (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ (n + k) 1), c.FanInAtMost 4 → c.NondeterministicDecides I Acc (S n) →
        (44792 / 10000 - ε) * n < 3 * c.innerSize :=
  eventually_lt_nondet_inner_of_le_coeff cert_r4_sheppard (by norm_num)
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Unconditional average-case bound for fan-in at most `4` (`44792 / 10000`).** -/
theorem eventually_agreement_le_44792_three_mul_multiarySize {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (S : ∀ n, Set (Fin n → U))
      (K : ℕ → ℕ) (b_bias : ℕ → ℝ), (∀ᶠ n in atTop, RectangleBias (S n) (K n) (b_bias n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
        (c : Circuit σ n 1), c.FanInAtMost 4 → 3 * (c.multiarySize : ℝ) ≤ (44792 / 10000 - ε) * n →
          agreement (S n) {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b_bias n + Real.exp (-(γ * n)) :=
  eventually_agreement_multiary_of_le_coeff cert_r4_sheppard
    (by norm_num [hyperCoeff]) (by norm_num) hε

/-! #### Fan-in `r = 8` (Slepian + star-cone: `4.6666n`) -/

/-- **Unconditional worst-case lower bound for fan-in at most `8`:**
`7 * c.multiarySize > (46666 / 10000 - ε) * n`. -/
theorem eventually_46666_lt_seven_mul_multiarySize (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost 8 → c.Decides I Acc (S n) →
        (46666 / 10000 - ε) * n < 7 * c.multiarySize :=
  eventually_lt_multiary_of_le_coeff cert_r8_slepian
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Unconditional `innerSize` lower bound for fan-in at most `8`:**
`7 * c.innerSize > (46666 / 10000 - ε) * n`. -/
theorem eventually_46666_lt_seven_mul_innerSize (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost 8 → c.Decides I Acc (S n) →
        (46666 / 10000 - ε) * n < 7 * c.innerSize :=
  eventually_lt_inner_of_le_coeff cert_r8_slepian
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Unconditional nondeterministic lower bound for fan-in at most `8` (`b = 0`):**
`7 * c.multiarySize > (46666 / 10000 - ε) * n`. -/
theorem eventually_46666_lt_seven_mul_multiarySize_nondeterministic
    (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ (n + k) 1), c.FanInAtMost 8 → c.NondeterministicDecides I Acc (S n) →
        (46666 / 10000 - ε) * n < 7 * c.multiarySize :=
  eventually_lt_nondet_multiary_of_le_coeff cert_r8_slepian le_rfl
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Unconditional nondeterministic `innerSize` lower bound for fan-in at most `8`:**
`7 * c.innerSize > (46666 / 10000 - ε) * n`. -/
theorem eventually_46666_lt_seven_mul_innerSize_nondeterministic
    (hSK : DenseRectangleFree S K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ (n + k) 1), c.FanInAtMost 8 → c.NondeterministicDecides I Acc (S n) →
        (46666 / 10000 - ε) * n < 7 * c.innerSize :=
  eventually_lt_nondet_inner_of_le_coeff cert_r8_slepian le_rfl
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Unconditional average-case bound for fan-in at most `8` (`46666 / 10000`).** -/
theorem eventually_agreement_le_46666_seven_mul_multiarySize {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (S : ∀ n, Set (Fin n → U))
      (K : ℕ → ℕ) (b_bias : ℕ → ℝ), (∀ᶠ n in atTop, RectangleBias (S n) (K n) (b_bias n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
        (c : Circuit σ n 1), c.FanInAtMost 8 → 7 * (c.multiarySize : ℝ) ≤ (46666 / 10000 - ε) * n →
          agreement (S n) {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b_bias n + Real.exp (-(γ * n)) :=
  eventually_agreement_multiary_of_le_coeff cert_r8_slepian
    (by norm_num [hyperCoeff]) (by norm_num) hε

/-! #### Fan-in `r = 16` (Slepian + star-cone: `4.9798n`) -/

/-- **Unconditional worst-case lower bound for fan-in at most `16`:**
`15 * c.multiarySize > (49798 / 10000 - ε) * n`. -/
theorem eventually_49798_lt_fifteen_mul_multiarySize (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost 16 → c.Decides I Acc (S n) →
        (49798 / 10000 - ε) * n < 15 * c.multiarySize :=
  eventually_lt_multiary_of_le_coeff cert_r16_slepian
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Unconditional `innerSize` lower bound for fan-in at most `16`:**
`15 * c.innerSize > (49798 / 10000 - ε) * n`. -/
theorem eventually_49798_lt_fifteen_mul_innerSize (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost 16 → c.Decides I Acc (S n) →
        (49798 / 10000 - ε) * n < 15 * c.innerSize :=
  eventually_lt_inner_of_le_coeff cert_r16_slepian
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Unconditional average-case bound for fan-in at most `16` (`49798 / 10000`).** -/
theorem eventually_agreement_le_49798_fifteen_mul_multiarySize {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (S : ∀ n, Set (Fin n → U))
      (K : ℕ → ℕ) (b_bias : ℕ → ℝ), (∀ᶠ n in atTop, RectangleBias (S n) (K n) (b_bias n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
        (c : Circuit σ n 1), c.FanInAtMost 16 →
          15 * (c.multiarySize : ℝ) ≤ (49798 / 10000 - ε) * n →
          agreement (S n) {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b_bias n + Real.exp (-(γ * n)) :=
  eventually_agreement_multiary_of_le_coeff cert_r16_slepian
    (by norm_num [hyperCoeff]) (by norm_num) hε

/-! #### Fan-in `r = 64` (Slepian: `6.0012n`) -/

/-- **Unconditional worst-case lower bound for fan-in at most `64`:**
`63 * c.multiarySize > (60012 / 10000 - ε) * n` (breaking `6n`!). -/
theorem eventually_60012_lt_sixtyThree_mul_multiarySize (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost 64 → c.Decides I Acc (S n) →
        (60012 / 10000 - ε) * n < 63 * c.multiarySize :=
  eventually_lt_multiary_of_le_coeff cert_r64_slepian
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Unconditional `innerSize` lower bound for fan-in at most `64`:**
`63 * c.innerSize > (60012 / 10000 - ε) * n`. -/
theorem eventually_60012_lt_sixtyThree_mul_innerSize (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
      (c : Circuit σ n 1), c.FanInAtMost 64 → c.Decides I Acc (S n) →
        (60012 / 10000 - ε) * n < 63 * c.innerSize :=
  eventually_lt_inner_of_le_coeff cert_r64_slepian
    (by norm_num [hyperCoeff]) (by norm_num) hSK hε

/-- **Unconditional average-case bound for fan-in at most `64` (`60012 / 10000`).** -/
theorem eventually_agreement_le_60012_sixtyThree_mul_multiarySize {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (S : ∀ n, Set (Fin n → U))
      (K : ℕ → ℕ) (b_bias : ℕ → ℝ), (∀ᶠ n in atTop, RectangleBias (S n) (K n) (b_bias n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (Acc : Set U)
        (c : Circuit σ n 1), c.FanInAtMost 64 →
          63 * (c.multiarySize : ℝ) ≤ (60012 / 10000 - ε) * n →
          agreement (S n) {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b_bias n + Real.exp (-(γ * n)) :=
  eventually_agreement_multiary_of_le_coeff cert_r64_slepian
    (by norm_num [hyperCoeff]) (by norm_num) hε

end ConcreteBounds

end Cslib.Circuits.Frontier.Hypergraph
