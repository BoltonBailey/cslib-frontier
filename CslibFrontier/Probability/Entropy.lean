/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Conditioning
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Finite Shannon entropy

Entropy is measured in bits. Conditional entropy is the joint entropy minus the entropy of the
observed first component. For a joint distribution presented as a marginal and a conditional
kernel, this is exactly the average entropy of the kernel. Both descriptions use ordinary PMFs.

The deterministic chain rule accounts for all the entropy of a source after exposing a function
and then a predicate. This is the entropy accounting used in the OWF-to-PRG construction; an
entropy identity alone makes no claim about computational indistinguishability.

## Main definitions

* `Cslib.Probability.PMF.surprisal`: information content of a supported outcome in bits.
* `Cslib.Probability.PMF.entropy`: finite Shannon entropy.
* `Cslib.Probability.PMF.conditionalEntropy`: remaining entropy after an observation.

## Main results

* `Cslib.Probability.PMF.entropy_bind_pair`, `.entropy_bind_sigma`: joint entropy decompositions.
* `Cslib.Probability.PMF.conditionalEntropy_eq_sum`: average of conditional entropies.
* `Cslib.Probability.PMF.conditionalEntropy_map_fst_ge`: forgetting observations increases entropy.
* `Cslib.Probability.PMF.entropy_chain_rule_deterministic`,
  `.conditionalEntropy_le_add_conditionalEntropy`: deterministic chain rule and conditional entropy
  subadditivity along an intermediate observation.

## References

* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*][Holenstein2006], Sections 3.3 and 5.
  Section 5 uses `H(g(W)) + H(P(W) | g(W)) + H(W | g(W), P(W)) = H(W)` to count output bits.

Adapted from Probability/Entropy.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the shared PMF and conditioning APIs.
-/

public section

namespace Cslib.Probability.PMF

variable {α β γ : Type*}

/-- Information content of an outcome, in bits. For finite entropy sums we assign zero at null
outcomes, which are never sampled. Identities requiring positive mass explicitly require support
membership. -/
@[expose] noncomputable def surprisal (p : PMF α) (a : α) : ℝ := -Real.logb 2 (p a).toReal

/-- Information content is nonnegative, including the chosen value at null outcomes. -/
theorem surprisal_nonneg (p : PMF α) (a : α) : 0 ≤ surprisal p a :=
  neg_nonneg.mpr (Real.logb_nonpos (by norm_num) ENNReal.toReal_nonneg (toReal_apply_le_one p a))

/-- A lower bound on the outcome's probability bounds its information content. -/
theorem surprisal_le_of_mass_ge (p : PMF α) (a : α) {bound : ℝ}
    (hmass : (2 : ℝ) ^ (-bound) ≤ (p a).toReal) : surprisal p a ≤ bound := by
  have hpos : 0 < (p a).toReal := lt_of_lt_of_le (by positivity) hmass
  rwa [surprisal, neg_le, Real.le_logb_iff_rpow_le (by norm_num) hpos]

/-- On the support, an upper information bound is exactly a lower probability bound. -/
theorem surprisal_le_iff_mass_ge (p : PMF α) (a : α) (ha : a ∈ p.support) {bound : ℝ} :
    surprisal p a ≤ bound ↔ (2 : ℝ) ^ (-bound) ≤ (p a).toReal := by
  rw [surprisal, neg_le, Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
    (ENNReal.toReal_pos ha (PMF.apply_ne_top _ _))]

/-- A supported outcome with zero surprisal carries probability `1`. -/
theorem apply_eq_one_of_surprisal_eq_zero (p : PMF α) {a : α}
    (ha : a ∈ p.support) (h0 : surprisal p a = 0) : p a = 1 := by
  refine (ENNReal.toReal_eq_one_iff (p a)).1 ((toReal_apply_le_one p a).antisymm ?_)
  simpa using (surprisal_le_iff_mass_ge p a ha (bound := 0)).1 h0.le

/-- Shannon entropy of a finite distribution, in bits. Zero masses contribute zero. -/
noncomputable def entropy [Finite α] (p : PMF α) : ℝ :=
  let := Fintype.ofFinite α
  (∑ a, Real.negMulLog (p a).toReal) / Real.log 2

/-- The finite sum formula does not depend on the choice of enumeration. -/
theorem entropy_eq_sum [Fintype α] (p : PMF α) :
    entropy p = (∑ a, Real.negMulLog (p a).toReal) / Real.log 2 := by
  rw [entropy, Subsingleton.elim (Fintype.ofFinite α) ‹Fintype α›]

/-- Entropy is the expected information content `-log₂ p(a)`. -/
theorem entropy_eq_sum_surprisal [Fintype α] (p : PMF α) :
    entropy p = ∑ a, (p a).toReal * surprisal p a := by
  simp only [entropy_eq_sum, Finset.sum_div, Real.negMulLog, surprisal, Real.logb,
    neg_div, neg_mul, mul_neg, mul_div_assoc]

/-- Finite entropy is nonnegative. -/
theorem entropy_nonneg [Finite α] (p : PMF α) : 0 ≤ entropy p := by
  let := Fintype.ofFinite α
  rw [entropy_eq_sum_surprisal]
  exact Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (surprisal_nonneg p a)

/-- A deterministic value carries no entropy. -/
@[simp] theorem entropy_pure [Finite α] (a : α) : entropy (PMF.pure a) = 0 := by
  classical
  simp [entropy, PMF.pure_apply, apply_ite]

/-- A distribution supported on at most one value carries no entropy. -/
theorem entropy_eq_zero_of_subsingleton_support [Finite α] (p : PMF α)
    (h : p.support.Subsingleton) : entropy p = 0 := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  rw [← PMF.bind_pure p, bind_congr_on_support p _ _ fun _ hb => congrArg PMF.pure (h hb ha),
    PMF.bind_const, entropy_pure]

/-- A uniform sample has the logarithm of its cardinality as entropy. -/
@[simp] theorem entropy_uniform [Fintype α] [Nonempty α] :
    entropy (PMF.uniformOfFintype α) = Real.logb 2 (Fintype.card α) := by
  simp [entropy_eq_sum, PMF.uniformOfFintype_apply, Real.negMulLog, Real.log_inv, Real.logb,
    Fintype.card_ne_zero]

/-- Uniform sampling maximizes entropy on a fixed finite type. -/
theorem entropy_le_log_card [Fintype α] (p : PMF α) :
    entropy p ≤ Real.logb 2 (Fintype.card α) := by
  let : Nonempty α := ⟨p.support_nonempty.choose⟩
  have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : α => (Fintype.card α : ℝ)⁻¹) (p := fun a => (p a).toReal)
    (fun _ _ => by positivity) (by simp [Fintype.card_ne_zero]) (fun _ _ => ENNReal.toReal_nonneg)
  rw [entropy_eq_sum, Real.logb, div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)]
  exact (mul_le_mul_iff_right₀ (a := (Fintype.card α : ℝ)⁻¹) (by positivity)).1 <| by
    simpa [smul_eq_mul, ← Finset.mul_sum, sum_toReal, Real.negMulLog, Real.log_inv] using h

/-- Entropy of a deterministic observation, averaged over its original source. -/
theorem entropy_map_eq_sum [Fintype α] [Finite β] (p : PMF α) (f : α → β) :
    entropy (p.map f) = ∑ a, (p a).toReal * surprisal (p.map f) (f a) := by
  let := Fintype.ofFinite β
  rw [entropy_eq_sum_surprisal, sum_map_mul]

/-- A deterministic observation cannot increase entropy. -/
theorem entropy_map_le [Finite α] [Finite β] (p : PMF α) (f : α → β) :
    entropy (p.map f) ≤ entropy p := by
  let := Fintype.ofFinite α
  rw [entropy_map_eq_sum, entropy_eq_sum_surprisal]
  refine Finset.sum_le_sum fun a _ => (ENNReal.toReal_nonneg (a := p a)).eq_or_lt.elim
    (fun h => by simp [← h]) fun hpos => mul_le_mul_of_nonneg_left (neg_le_neg
      (Real.logb_le_logb_of_le one_lt_two hpos
        (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_map_apply p f a)))) hpos.le

/-- Re-encoding preserves entropy when distinct supported outcomes remain distinct. -/
theorem entropy_map_of_injOn [Finite α] [Finite β] (p : PMF α) {f : α → β}
    (hf : Set.InjOn f p.support) : entropy (p.map f) = entropy p := by
  let : Nonempty α := ⟨p.support_nonempty.choose⟩
  exact (entropy_map_le p f).antisymm <| by
    simpa only [PMF.map_comp, map_congr_on_support p (Function.invFunOn f p.support ∘ f) id
      fun _ ha => hf.leftInvOn_invFunOn ha, PMF.map_id] using
      entropy_map_le (p.map f) (Function.invFunOn f p.support)

/-- Injective re-encoding preserves entropy. -/
theorem entropy_map_of_injective [Finite α] [Finite β] (p : PMF α) {f : α → β}
    (hf : Function.Injective f) : entropy (p.map f) = entropy p :=
  entropy_map_of_injOn p hf.injOn

/-- Mixing finite distributions cannot lower their average entropy. -/
theorem sum_mul_entropy_le_entropy_bind [Fintype α] [Finite β]
    (p : PMF α) (kernel : α → PMF β) :
    (∑ a, (p a).toReal * entropy (kernel a)) ≤ entropy (p.bind kernel) := by
  let := Fintype.ofFinite β
  simp only [entropy_eq_sum, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_comm.trans_le <| Finset.sum_le_sum fun b _ => by
    simpa only [smul_eq_mul, bind_apply_toReal] using Real.concaveOn_negMulLog.le_map_sum
      (p := fun a => (kernel a b).toReal) (fun _ _ => ENNReal.toReal_nonneg) (sum_toReal p)
      fun _ _ => ENNReal.toReal_nonneg) (by positivity)

/-- Entropy also decomposes when the second sample's alphabet depends on the first. -/
theorem entropy_bind_sigma {β : α → Type*} [Fintype α] [∀ a, Finite (β a)]
    (p : PMF α) (kernel : (a : α) → PMF (β a)) :
    entropy (p.bind (fun a => (kernel a).map (Sigma.mk a))) =
      entropy p + ∑ a, (p a).toReal * entropy (kernel a) := by
  let (a : α) := Fintype.ofFinite (β a)
  simp only [entropy_eq_sum, Fintype.sum_sigma, bind_sigma_apply, ENNReal.toReal_mul,
    Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_toReal,
    one_mul, add_div, Finset.sum_div, mul_div_assoc]

/-- The joint entropy is the marginal entropy plus the average conditional entropy. -/
theorem entropy_bind_pair [Fintype α] [Finite β] (p : PMF α) (kernel : α → PMF β) :
    entropy (p.bind (fun a => (kernel a).map (a, ·))) =
      entropy p + ∑ a, (p a).toReal * entropy (kernel a) := by
  rw [← entropy_bind_sigma p kernel,
    ← entropy_map_of_injective _ (Equiv.sigmaEquivProd α β).injective]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Equiv.sigmaEquivProd_apply]

/-- Independent sources add their entropies. -/
theorem entropy_prod [Finite α] [Finite β] (p : PMF α) (q : PMF β) :
    entropy (p.bind (fun a => q.map (a, ·))) = entropy p + entropy q := by
  let := Fintype.ofFinite α
  rw [entropy_bind_pair, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Entropy of the second component given the first, in bits. -/
@[expose] noncomputable def conditionalEntropy [Finite α] [Finite β] (joint : PMF (α × β)) : ℝ :=
  entropy joint - entropy (joint.map Prod.fst)

/-- Conditioning leaves nonnegative entropy. -/
theorem conditionalEntropy_nonneg [Finite α] [Finite β] (joint : PMF (α × β)) :
    0 ≤ conditionalEntropy joint := sub_nonneg.mpr (entropy_map_le joint Prod.fst)

/-- A constant observation reveals nothing about the sampled value. -/
@[simp] theorem conditionalEntropy_map_const [Finite α] [Finite β] (p : PMF β) (a : α) :
    conditionalEntropy (p.map (a, ·)) = entropy p := by
  simp [conditionalEntropy, entropy_map_of_injective p (Prod.mk_right_injective a),
    PMF.map_comp, show Prod.fst ∘ (a, ·) = Function.const β a from rfl, PMF.map_const]

/-- The difference-of-entropies definition equals the usual average of conditional entropies. -/
theorem conditionalEntropy_bind_pair [Fintype α] [Finite β]
    (p : PMF α) (kernel : α → PMF β) :
    conditionalEntropy (p.bind (fun a => (kernel a).map (a, ·))) =
      ∑ a, (p a).toReal * entropy (kernel a) := by
  simp [conditionalEntropy, entropy_bind_pair]

/-- When a branch index is public, its remaining conditional entropy is the average over
branches. The observed alphabet may depend on the index, as with variable-length hashes. -/
theorem conditionalEntropy_bind_sigma {β : α → Type*}
    [Fintype α] [∀ a, Finite (β a)] [Finite γ]
    (p : PMF α) (kernel : (a : α) → PMF (β a × γ)) :
    conditionalEntropy (p.bind (fun a => (kernel a).map
      (fun pair => ((⟨a, pair.1⟩ : Sigma β), pair.2)))) =
        ∑ a, (p a).toReal * conditionalEntropy (kernel a) := by
  have h := entropy_map_of_injective (p.bind fun a => (kernel a).map (Sigma.mk a))
    (Equiv.sigmaProdDistrib β γ).symm.injective
  have hfst := entropy_bind_sigma p fun a => (kernel a).map Prod.fst
  simp only [conditionalEntropy, PMF.map_bind, PMF.map_comp, Function.comp_def,
    Equiv.sigmaProdDistrib_symm_apply, entropy_bind_sigma] at h hfst ⊢
  simp only [h, hfst, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]

/-- For any joint law, conditional entropy averages the normalized conditional distributions. -/
theorem conditionalEntropy_eq_sum [Fintype α] [Finite β] (joint : PMF (α × β)) :
    conditionalEntropy joint =
      ∑ a, ((joint.map Prod.fst) a).toReal * entropy (conditionalSnd joint a) := by
  simpa only [bind_conditionalSnd] using
    conditionalEntropy_bind_pair (joint.map Prod.fst) (conditionalSnd joint)

/-- Observing a function of the input leaves at least the average entropy of the output kernel.
The observation may merge inputs, including inputs whose conditional laws differ. -/
theorem conditionalEntropy_observe_ge [Fintype α] [Finite β] [Finite γ]
    (p : PMF α) (kernel : α → PMF β) (observe : α → γ) :
    (∑ a, (p a).toReal * entropy (kernel a)) ≤
      conditionalEntropy (p.bind (fun a => (kernel a).map (observe a, ·))) := by
  let := Fintype.ofFinite γ
  rw [← sum_conditionalSnd_map p observe fun _ a => entropy (kernel a),
    ← sum_map_mul p observe fun c =>
      ∑ a, (conditionalSnd (p.map fun x => (observe x, x)) c a).toReal * entropy (kernel a)]
  refine (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (sum_mul_entropy_le_entropy_bind _ kernel) ENNReal.toReal_nonneg).trans_eq ?_
  rw [← conditionalEntropy_bind_pair]
  exact congrArg conditionalEntropy <| by
    simpa only [PMF.map_comp, Function.comp_def, PMF.map_bind, PMF.bind_bind, PMF.bind_map] using
      congrArg (·.bind fun pair => (kernel pair.2).map (pair.1, ·))
        (bind_conditionalSnd (p.map fun a => (observe a, a)))

/-- Replacing the observation by a function of it can only increase conditional entropy. -/
theorem conditionalEntropy_map_fst_ge [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β)) (observe : α → γ) :
    conditionalEntropy joint ≤
      conditionalEntropy (joint.map (fun pair => (observe pair.1, pair.2))) := by
  let := Fintype.ofFinite α
  conv_rhs => rw [← bind_conditionalSnd joint]
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, ← conditionalEntropy_eq_sum] using
    conditionalEntropy_observe_ge (joint.map Prod.fst) (conditionalSnd joint) observe

/-- Conditional entropy is the expected information content of the hidden value after its
observation. Null observations are automatically weighted by zero. -/
theorem conditionalEntropy_eq_sum_surprisal [Fintype α] [Fintype β]
    (joint : PMF (α × β)) :
    conditionalEntropy joint =
      ∑ pair, (joint pair).toReal * surprisal (conditionalSnd joint pair.1) pair.2 := by
  simp only [conditionalEntropy_eq_sum, Fintype.sum_prod_type, entropy_eq_sum_surprisal,
    Finset.mul_sum, ← mul_assoc, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]

/-- When `H(Y | X) = 0`, every supported pair `(a, b)` has the same mass as its first marginal. -/
theorem conditionalEntropy_eq_zero_apply_eq_fst [Finite α] [Finite β]
    (joint : PMF (α × β)) (h0 : conditionalEntropy joint = 0)
    {a : α} {b : β} (hmem : (a, b) ∈ joint.support) :
    joint (a, b) = (joint.map Prod.fst) a := by
  rcases And.intro (nonempty_fintype α) (nonempty_fintype β) with ⟨⟨_⟩, ⟨_⟩⟩
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg (surprisal_nonneg _ _)).1
    (conditionalEntropy_eq_sum_surprisal joint ▸ h0) (a, b) (Finset.mem_univ _)
  rw [← marginal_mul_conditionalSnd, apply_eq_one_of_surprisal_eq_zero _
    ((mem_support_conditionalSnd_iff joint a
      ((PMF.mem_support_map_iff ..).2 ⟨(a, b), hmem, rfl⟩) b).2 hmem)
    ((mul_eq_zero.1 hterm).resolve_left (ENNReal.toReal_pos hmem (joint.apply_ne_top _)).ne'),
    mul_one]

/-- Side information leaves at most the logarithm of the unobserved alphabet's size. -/
theorem conditionalEntropy_le_log_card [Finite α] [Fintype β] (joint : PMF (α × β)) :
    conditionalEntropy joint ≤ Real.logb 2 (Fintype.card β) := by
  let := Fintype.ofFinite α
  simpa only [conditionalEntropy_eq_sum] using sum_mul_le _ _ _ fun _ => entropy_le_log_card _

/-- A bit has at most one bit of conditional entropy. -/
theorem conditionalEntropy_bool_le_one [Finite α] (joint : PMF (α × Bool)) :
    conditionalEntropy joint ≤ 1 := by
  simpa using conditionalEntropy_le_log_card joint

/-- If an observation determines a value except on bad observations, its remaining entropy is
at most the bad probability times the logarithm of the value's alphabet size. -/
theorem conditionalEntropy_map_le_of_determined [Fintype α] [Finite β] [Fintype γ]
    (p : PMF α) (observe : α → β) (value : α → γ) (bad : β → Prop) [DecidablePred bad]
    (hdetermined : ∀ x y, ¬bad (observe x) → observe x = observe y → value x = value y) :
    conditionalEntropy (p.map (fun x => (observe x, value x))) ≤
      ∑ x, (p x).toReal * (if bad (observe x) then Real.logb 2 (Fintype.card γ) else 0) := by
  let := Fintype.ofFinite β
  set joint := p.map fun x => (observe x, value x)
  rw [← sum_map_mul p observe (fun b => if bad b then Real.logb 2 (Fintype.card γ) else 0),
    show p.map observe = joint.map Prod.fst by simp only [joint, PMF.map_comp, Function.comp_def],
    conditionalEntropy_eq_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  split_ifs with hbad
  · exact mul_le_mul_of_nonneg_left (entropy_le_log_card _) ENNReal.toReal_nonneg
  · refine (eq_or_ne ((joint.map Prod.fst) b) 0).elim (fun hb => by simp [hb]) fun hb => ?_
    rw [entropy_eq_zero_of_subsingleton_support _ fun _ hz _ hw => ?_, mul_zero]
    simp only [mem_support_conditionalSnd_iff joint b hb, joint, PMF.mem_support_map_iff,
      Prod.mk.injEq] at hz hw
    rcases And.intro hz hw with ⟨⟨x, -, rfl, rfl⟩, ⟨y, -, hy, rfl⟩⟩
    exact hdetermined x y hbad hy.symm

open Classical in
/-- Entropy can remain only when the observation has more than one possible preimage. -/
theorem conditionalEntropy_map_le_collision [Fintype α] [Finite β] [Fintype γ]
    (p : PMF α) (observe : α → β) (value : α → γ) :
    conditionalEntropy (p.map (fun x => (observe x, value x))) ≤
      ∑ x, (p x).toReal *
        (if ∃ y, y ≠ x ∧ observe y = observe x then Real.logb 2 (Fintype.card γ) else 0) := by
  let bad (b : β) := ¬Set.Subsingleton {x | observe x = b}
  have hbad (x : α) : bad (observe x) ↔ ∃ y, y ≠ x ∧ observe y = observe x := by
    simpa only [bad, Set.not_subsingleton_iff, Set.mem_ofPred_eq, and_comm] using
      Set.nontrivial_iff_exists_ne (s := {y | observe y = observe x}) rfl
  simpa only [hbad] using conditionalEntropy_map_le_of_determined p observe value bad
    fun x y hgood hxy => congrArg value (not_not.1 hgood rfl hxy.symm)

/-- Exposing a function, then another observation, accounts for all the source entropy. -/
theorem entropy_chain_rule_deterministic [Finite α] [Finite β] [Finite γ]
    (p : PMF α) (f : α → β) (g : α → γ) :
    entropy (p.map f) + conditionalEntropy (p.map (fun a => (f a, g a))) +
      conditionalEntropy (p.map (fun a => ((f a, g a), a))) = entropy p := by
  simp only [conditionalEntropy, PMF.map_comp, Function.comp_def,
    entropy_map_of_injective p (f := fun a => ((f a, g a), a)) fun _ _ => congrArg Prod.snd]
  ring

/-- Conditional entropy subadditivity along an intermediate revelation `mid`:
`H(tgt | obs) ≤ H(mid | obs) + H(tgt | obs, mid)`. -/
theorem conditionalEntropy_le_add_conditionalEntropy {Ω Obs Mid Tgt : Type*}
    [Finite Obs] [Finite Mid] [Finite Tgt]
    (p : PMF Ω) (obs : Ω → Obs) (mid : Ω → Mid) (tgt : Ω → Tgt) :
    conditionalEntropy (p.map fun ω => (obs ω, tgt ω)) ≤
      conditionalEntropy (p.map fun ω => (obs ω, mid ω)) +
        conditionalEntropy (p.map fun ω => ((obs ω, mid ω), tgt ω)) := by
  have hle := entropy_map_le (p.map fun ω => ((obs ω, mid ω), tgt ω)) fun x => (x.1.1, x.2)
  simp only [conditionalEntropy, _root_.PMF.map_comp, Function.comp_def] at hle ⊢
  linarith

/-- Two deterministic maps with identical fibers induce distributions of equal Shannon entropy. -/
theorem entropy_map_eq_of_eq_iff {Ω : Type*} [Finite α] [Finite β]
    (ν : PMF Ω) (f : Ω → α) (g : Ω → β)
    (h : ∀ ω₁ ω₂, f ω₁ = f ω₂ ↔ g ω₁ = g ω₂) :
    entropy (ν.map f) = entropy (ν.map g) := by
  let : Nonempty Ω := ⟨ν.support_nonempty.choose⟩
  refine le_antisymm ?_ ?_
  · simpa only [PMF.map_comp, Function.comp_def, fun ω => (h _ _).2 (Function.invFun_eq ⟨ω, rfl⟩)]
      using entropy_map_le (ν.map g) (f ∘ Function.invFun g)
  · simpa only [PMF.map_comp, Function.comp_def, fun ω => (h _ _).1 (Function.invFun_eq ⟨ω, rfl⟩)]
      using entropy_map_le (ν.map f) (g ∘ Function.invFun f)

end Cslib.Probability.PMF
