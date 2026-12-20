/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.Shearer
import CslibFrontier.Probability.Uniform

/-!
# Information capacity of finite channels

## Main definitions

* `channelJoint` pairs a channel input with its output. `infoCapacity` is the supremum of
  their mutual information in bits over all priors for one use. Operational achievability
  for the binary symmetric channel is treated separately by `Cslib.BitString.IsAchievableRate`.
* `IsWeaklySymmetric` requires row permutations and uniform output under uniform input.
* `additiveChannel` adds independent noise on the right. The group may be nonabelian.
* `piChannel` draws the outputs independently given the input vector.

## Main results

* `infoCapacity_of_isWeaklySymmetric` and `infoCapacity_additiveChannel` give exact capacities.
* `infoCapacity_piChannel` adds capacities even when the input prior may correlate coordinates.
* `entropy_sub_infoCapacity_le_conditionalEntropy` bounds equivocation for any hidden variable.

## References

* [Cover and Thomas, 2nd ed.][CoverThomas2006], §§7.1–7.2, Theorem 7.2.1 and §7.9
  Lemma 7.9.2, equations (7.94)–(7.97), here allowing different channels.
* [Shannon][Shannon1948], Part II, §16, after Fig. 12 is introduced. Equal row and column
  multisets there imply the two symmetry conditions used here.
* [Polyanskiy and Wu][PolyanskiyWu2025], 16 August 2024 prepublication version, Theorem 6.1(a),
  Proposition 19.10 and §19.4, (19.19). We use the single-letter expression from Proposition
  19.10. Definition 19.6 treats the asymptotic normalized liminf for channel sequences.
-/

public section

namespace Cslib.Probability.PMF

noncomputable section

variable {α β γ : Type*}

/-- Joint law of a prior and the result of passing its sample through a channel. -/
@[expose] def channelJoint (μ : PMF α) (W : α → PMF β) : PMF (α × β) :=
  μ.bind fun a => (W a).map (a, ·)

section Capacity

variable [Finite α] [Finite β]

/-- Single-use information capacity in bits. On an empty input alphabet the empty
supremum in the reals is zero. -/
def infoCapacity (W : α → PMF β) : ℝ :=
  sSup {r : ℝ | ∃ μ : PMF α, mutualInfo (channelJoint μ W) = r}

/-- Every input law yields at most the channel's information capacity. -/
theorem mutualInfo_channelJoint_le_infoCapacity (μ : PMF α) (W : α → PMF β) :
    mutualInfo (channelJoint μ W) ≤ infoCapacity W := by
  let := Fintype.ofFinite β
  refine le_csSup ⟨Real.logb 2 (Fintype.card β), ?_⟩ ⟨μ, rfl⟩
  rintro _ ⟨p, rfl⟩
  exact (mutualInfo_le_entropy_map_snd _).trans (entropy_le_log_card _)

/-- Information capacity is nonnegative. -/
theorem infoCapacity_nonneg (W : α → PMF β) : 0 ≤ infoCapacity W := by
  apply Real.sSup_nonneg
  rintro _ ⟨μ, rfl⟩
  exact mutualInfo_nonneg _

/-- To bound capacity from above it suffices to bound every input law. -/
theorem infoCapacity_le [Nonempty α] {W : α → PMF β} {c : ℝ}
    (h : ∀ μ, mutualInfo (channelJoint μ W) ≤ c) : infoCapacity W ≤ c := by
  refine csSup_le ⟨_, PMF.pure (Classical.arbitrary α), rfl⟩ ?_
  rintro _ ⟨μ, rfl⟩
  exact h μ

/-- An output alphabet of size `m` carries at most `log₂ m` bits. -/
theorem infoCapacity_le_log_card_output {Y : Type*} [Fintype Y] (W : α → PMF Y) :
    infoCapacity W ≤ Real.logb 2 (Fintype.card Y) :=
  Real.sSup_le (by
    rintro _ ⟨μ, rfl⟩
    exact (mutualInfo_le_entropy_map_snd _).trans (entropy_le_log_card _)) (by
      rcases Fintype.card Y with _ | n
      · simp
      · exact Real.logb_nonneg one_lt_two (by simp))

/-- An upper bound attained by one prior is the information capacity. -/
theorem infoCapacity_eq_of_isGreatest {W : α → PMF β} (μ : PMF α) {c : ℝ}
    (upper : ∀ p, mutualInfo (channelJoint p W) ≤ c)
    (attains : mutualInfo (channelJoint μ W) = c) : infoCapacity W = c := by
  let : Nonempty α := ⟨μ.support_nonempty.choose⟩
  exact le_antisymm (infoCapacity_le upper)
    (attains ▸ mutualInfo_channelJoint_le_infoCapacity μ W)

/-- A channel reveals at most its capacity about any variable correlated with its input. -/
theorem mutualInfo_bind_fst_le_infoCapacity [Finite γ] (p : PMF (α × β)) (W : α → PMF γ) :
    mutualInfo (p.bind fun z => (W z.1).map (·, z.2)) ≤ infoCapacity W := by
  let q := channelJoint (p.map Prod.fst) W
  have h := mutualInfo_bind_fst_le q (conditionalSnd p)
  rw [← mutualInfo_map_swap (_ : PMF (β × γ))] at h
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.swap_prod_mk] at h
  rw [← bind_conditionalSnd_after_channel p W]
  exact h.trans (mutualInfo_channelJoint_le_infoCapacity _ _)

/-- Original data-processing corollary. For a ciphertext-key law `p`, observing the ciphertext
through `W` leaves at least the key entropy minus the single-use capacity in bits. -/
theorem entropy_sub_infoCapacity_le_conditionalEntropy [Finite γ]
    (p : PMF (α × β)) (W : α → PMF γ) :
    entropy (p.map Prod.snd) - infoCapacity W ≤
      conditionalEntropy (p.bind fun z => (W z.1).map (·, z.2)) := by
  have h := mutualInfo_bind_fst_le_infoCapacity p W
  rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, map_snd_bind_fst] at h
  exact sub_le_comm.mp h

/-- When every row has entropy `h`, the conditional output entropy is independent of the prior. -/
theorem conditionalEntropy_channelJoint_of_const_entropy (μ : PMF α) {W : α → PMF β}
    {h : ℝ} (rows : ∀ a, entropy (W a) = h) :
    conditionalEntropy (channelJoint μ W) = h := by
  let := Fintype.ofFinite α
  simp only [channelJoint, conditionalEntropy_bind_pair, rows, sum_toReal_mul_const]

/-- For constant row entropy the only dependence on the prior is the output entropy. -/
theorem mutualInfo_channelJoint_of_const_entropy {W : α → PMF β} {h : ℝ}
    (rows : ∀ a, entropy (W a) = h) (μ : PMF α) :
    mutualInfo (channelJoint μ W) = entropy (μ.bind W) - h := by
  rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
    conditionalEntropy_channelJoint_of_const_entropy μ rows, channelJoint, map_snd_bind_pair]

/-- Each prior obeys the output log-cardinality bound minus the common row entropy. -/
theorem mutualInfo_channelJoint_le_of_const_entropy {Y : Type*} [Fintype Y]
    (μ : PMF α) {W : α → PMF Y} {h : ℝ} (rows : ∀ a, entropy (W a) = h) :
    mutualInfo (channelJoint μ W) ≤ Real.logb 2 (Fintype.card Y) - h := by
  rw [mutualInfo_channelJoint_of_const_entropy rows]
  exact sub_le_sub (entropy_le_log_card _) le_rfl

end Capacity

section Symmetry

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {W : α → PMF β}

/-- Weak symmetry in the sense of Cover and Thomas. The probability of output `b` under
uniform input is its column sum divided by the input cardinality. Thus uniform output
expresses equal column sums. Row permutations imply equal entropies, a weaker condition
that suffices for the capacity calculation. -/
structure IsWeaklySymmetric (W : α → PMF β) : Prop where
  /-- Every row is a relabeling of any other row. -/
  rows : ∀ a a', ∃ e : Equiv.Perm β, (W a).map e = W a'
  /-- The uniform prior induces the uniform output law. -/
  uniform : (uniformOfFintype α).bind W = uniformOfFintype β

/-- Equal row entropies and a uniform output under uniform input suffice for the capacity
formula, even without row permutations. -/
theorem infoCapacity_of_const_entropy {h : ℝ} (rows : ∀ a, entropy (W a) = h)
    (uniform : (uniformOfFintype α).bind W = uniformOfFintype β) :
    infoCapacity W = Real.logb 2 (Fintype.card β) - h := by
  apply infoCapacity_eq_of_isGreatest (uniformOfFintype α)
  · exact fun μ => mutualInfo_channelJoint_le_of_const_entropy μ rows
  · rw [mutualInfo_channelJoint_of_const_entropy rows, uniform, entropy_uniform]

/-- All rows of a weakly symmetric channel have the entropy of any reference row. -/
theorem IsWeaklySymmetric.entropy_eq (hw : IsWeaklySymmetric W) (a a' : α) :
    entropy (W a) = entropy (W a') := by
  obtain ⟨e, he⟩ := hw.rows a a'
  rw [← he, entropy_map_of_injective _ e.injective]

/-- The uniform prior attains capacity on a weakly symmetric channel. -/
theorem IsWeaklySymmetric.mutualInfo_uniform (hw : IsWeaklySymmetric W) :
    mutualInfo (channelJoint (uniformOfFintype α) W) = infoCapacity W := by
  have rows := fun a => hw.entropy_eq a (Classical.arbitrary α)
  rw [mutualInfo_channelJoint_of_const_entropy rows, hw.uniform, entropy_uniform,
    infoCapacity_of_const_entropy rows hw.uniform]

/-- The weakly symmetric channel formula of [Cover and Thomas][CoverThomas2006],
Theorem 7.2.1. Any row can be used to compute the subtracted entropy. -/
theorem infoCapacity_of_isWeaklySymmetric (hw : IsWeaklySymmetric W) (a : α) :
    infoCapacity W = Real.logb 2 (Fintype.card β) - entropy (W a) :=
  infoCapacity_of_const_entropy (fun b => hw.entropy_eq b a) hw.uniform

end Symmetry

section Additive

variable {G : Type*}

/-- Add independent noise on the right of the input. -/
@[expose] def additiveChannel [Add G] (ν : PMF G) (g : G) : PMF G := ν.map (g + ·)

/-- Left translation of the input gives the same left translation of the output. -/
theorem additiveChannel_add [AddSemigroup G] (ν : PMF G) (d g : G) :
    additiveChannel ν (d + g) = (additiveChannel ν g).map (d + ·) := by
  simp only [additiveChannel, PMF.map_comp, Function.comp_def, add_assoc]

variable [AddGroup G] (ν : PMF G)

/-- A fixed input only relabels the noise. -/
theorem entropy_additiveChannel [Finite G] (g : G) :
    entropy (additiveChannel ν g) = entropy ν :=
  entropy_map_of_injective ν (Equiv.addLeft g).injective

variable [Fintype G]

/-- Uniform inputs remain uniform under independent additive noise. -/
theorem uniformOfFintype_bind_additiveChannel :
    (uniformOfFintype G).bind (additiveChannel ν) = uniformOfFintype G := by
  refine (PMF.bind_comm (uniformOfFintype G) ν (fun g d => PMF.pure (g + d))).trans ?_
  refine Eq.trans ?_ (PMF.bind_const ν (uniformOfFintype G))
  exact congrArg ν.bind (funext uniformOfFintype_map_add_right)

/-- Translations witness weak symmetry for every noise law. -/
theorem isWeaklySymmetric_additiveChannel : IsWeaklySymmetric (additiveChannel ν) where
  rows g g' := ⟨Equiv.addLeft (g' - g), by
    change (additiveChannel ν g).map ((g' - g) + ·) = _
    rw [← additiveChannel_add, sub_add_cancel]⟩
  uniform := uniformOfFintype_bind_additiveChannel ν

/-- The capacity of an additive channel is the entropy deficit of its noise. -/
theorem infoCapacity_additiveChannel :
    infoCapacity (additiveChannel ν) = Real.logb 2 (Fintype.card G) - entropy ν := by
  rw [infoCapacity_of_isWeaklySymmetric (isWeaklySymmetric_additiveChannel ν) 0,
    entropy_additiveChannel]

/-- Independent copies of an additive channel have total capacity linear in block length,
including the empty block. -/
theorem infoCapacity_additiveChannel_pi (ι : Type*) [Fintype ι] :
    infoCapacity (additiveChannel (pi fun _ : ι => ν)) =
      Fintype.card ι * (Real.logb 2 (Fintype.card G) - entropy ν) := by
  classical
  rw [infoCapacity_additiveChannel, Fintype.card_fun, Nat.cast_pow, Real.logb_pow,
    entropy_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub]

end Additive

section Product

variable {ι : Type*} [Fintype ι] {X Y : ι → Type*} [∀ i, Finite (Y i)]

/-- A memoryless channel with possibly different alphabets and laws at each coordinate. -/
@[expose] def piChannel (W : ∀ i, X i → PMF (Y i)) (x : ∀ i, X i) : PMF (∀ i, Y i) :=
  pi fun i => W i (x i)

/-- Independent coordinate noises give exactly the additive channel on the product. -/
theorem piChannel_additiveChannel {G : ι → Type*} [∀ i, Add (G i)]
    [∀ i, Finite (G i)] (ν : ∀ i, PMF (G i)) :
    piChannel (fun i => additiveChannel (ν i)) = additiveChannel (pi ν) := by
  funext x
  exact pi_map ν fun i => (x i + ·)

variable [∀ i, Finite (X i)] (W : ∀ i, X i → PMF (Y i))

private theorem conditionalEntropy_piChannel (μ : PMF (∀ i, X i)) :
    conditionalEntropy (channelJoint μ (piChannel W)) =
      ∑ i, conditionalEntropy (channelJoint (μ.map fun x => x i) (W i)) := by
  classical
  let (i : ι) := Fintype.ofFinite (X i)
  simp only [channelJoint, conditionalEntropy_bind_pair, piChannel, entropy_pi,
    Finset.mul_sum, sum_map_mul]
  exact Finset.sum_comm

/-- [Polyanskiy and Wu][PolyanskiyWu2025], Theorem 6.1(a), inequality (6.1).
The input coordinates may be dependent. -/
theorem mutualInfo_piChannel_le_sum (μ : PMF (∀ i, X i)) :
    mutualInfo (channelJoint μ (piChannel W)) ≤
      ∑ i, mutualInfo (channelJoint (μ.map fun x => x i) (W i)) := by
  simp only [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
    conditionalEntropy_piChannel, Finset.sum_sub_distrib]
  refine sub_le_sub ?_ le_rfl
  have h := entropy_le_sum_entropy_map_eval (μ.bind (piChannel W))
  simp only [channelJoint, map_snd_bind_pair]
  simp only [piChannel, PMF.map_bind, pi_map_eval,
    PMF.bind_map, Function.comp_def] at h ⊢
  exact h

/-- Independent inputs attain equality in the memoryless inequality. -/
theorem mutualInfo_piChannel_pi (p : ∀ i, PMF (X i)) :
    mutualInfo (channelJoint (pi p) (piChannel W)) =
      ∑ i, mutualInfo (channelJoint (p i) (W i)) := by
  simp only [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
    conditionalEntropy_piChannel, pi_map_eval, Finset.sum_sub_distrib]
  simp only [channelJoint, map_snd_bind_pair, piChannel, ← pi_bind, entropy_pi]

/-- Even a correlated input cannot exceed the sum of single-coordinate capacities. -/
theorem mutualInfo_piChannel_le_sum_infoCapacity (μ : PMF (∀ i, X i)) :
    mutualInfo (channelJoint μ (piChannel W)) ≤ ∑ i, infoCapacity (W i) :=
  (mutualInfo_piChannel_le_sum W μ).trans
    (Finset.sum_le_sum fun _ _ => mutualInfo_channelJoint_le_infoCapacity _ _)

/-- Finite-alphabet tensorization, the first assertion of Proposition 19.10 in
[Polyanskiy and Wu][PolyanskiyWu2025]. Each input alphabet must admit a prior. -/
theorem infoCapacity_piChannel [∀ i, Nonempty (X i)] :
    infoCapacity (piChannel W) = ∑ i, infoCapacity (W i) := by
  classical
  refine le_antisymm (infoCapacity_le (mutualInfo_piChannel_le_sum_infoCapacity W)) ?_
  -- Take one supremum at a time, without assuming any maximizing prior exists.
  suffices aux : ∀ (s : Finset ι) (c : ℝ),
      (∀ p : ∀ i, PMF (X i), ∑ i ∈ s, mutualInfo (channelJoint (p i) (W i)) ≤ c) →
        ∑ i ∈ s, infoCapacity (W i) ≤ c by
    apply aux
    intro p
    rw [← mutualInfo_piChannel_pi]
    exact mutualInfo_channelJoint_le_infoCapacity _ _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c h
    simpa only [Finset.sum_empty] using h (fun i => PMF.pure (Classical.arbitrary (X i)))
  | @insert i s hi ih =>
    intro c h
    rw [Finset.sum_insert hi, add_comm, ← le_sub_iff_add_le]
    apply ih
    intro p
    rw [le_sub_comm]
    apply infoCapacity_le
    intro μ
    rw [le_sub_iff_add_le]
    have bound := h (Function.update p i μ)
    rw [Finset.sum_insert hi, Function.update_self] at bound
    refine le_of_eq_of_le (congrArg (_ + ·) (Finset.sum_congr rfl ?_)) bound
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

end Product

end

end Cslib.Probability.PMF
