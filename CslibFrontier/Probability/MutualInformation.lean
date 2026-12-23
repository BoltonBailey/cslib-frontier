/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Map

/-!
# Mutual information and conditional mutual information

For a joint law of two finite random variables, the mutual information
`I(A; B) = H(A) + H(B) - H(A, B)` (`mutualInfo`) measures how much one reveals about the other, in
bits. For a joint law of three, listed with the conditioning variable first, the conditional
mutual information `I(A; B | C) = H(C, A) + H(C, B) - H(C, A, B) - H(C)` (`condMutualInfo`)
measures the same given `C` [Cover and Thomas, Sections 2.4 and 2.5][CoverThomas2006]. Both are
nonnegative: the first is subadditivity of entropy, the second says conditioning on more
cannot increase entropy.

Random variables are usually functions of an outcome drawn from `ν : PMF Ω`, and the lemmas take
the form `mutualInfo (ν.map fun ω => (A ω, B ω))`. In this form:

* Re-encoding a variable injectively on the support of `ν` changes nothing
  (`entropy_map_eq_of_comp`, `mutualInfo_map_congr`, `mutualInfo_map_prodMap`,
  `condMutualInfo_map_congr`).
* The chain rule splits `I((C, A); B) = I(C; B) + I(A; B | C)`
  (`mutualInfo_map_prodMk_eq_add`). Revealing an observation `B = k ∘ T` splits
  `I(A; T | C) = I(A; B | C) + E_b I(A; T | C, B = b)` (`condMutualInfo_map_eq_add_sum`,
  `mutualInfo_map_eq_add_sum`); conditioning on `B = b` is `conditionalSnd`.
* `I(A; T | C)` vanishes when `T` is determined by `C` (`condMutualInfo_map_eq_zero_of_determined`)
  and when the joint law of `(C, A, B)` factors as `f (c, a) * g (c, b)`
  (`condMutualInfo_eq_zero_of_apply_eq_mul`). Independent components carry no mutual information
  (`mutualInfo_bind_map_prodMk`).

## Main definitions

* `Cslib.Probability.PMF.mutualInfo`: mutual information of a joint law.
* `Cslib.Probability.PMF.condMutualInfo`: conditional mutual information, conditioning variable
  first.

## Main results

* `Cslib.Probability.PMF.mutualInfo_nonneg`, `Cslib.Probability.PMF.condMutualInfo_nonneg`,
  `Cslib.Probability.PMF.mutualInfo_le_entropy_map_snd`,
  `Cslib.Probability.PMF.condMutualInfo_le_conditionalEntropy_fst`,
  `Cslib.Probability.PMF.condMutualInfo_le_conditionalEntropy_snd`: basic bounds.
* `Cslib.Probability.PMF.mutualInfo_map_prodMk_eq_add`,
  `Cslib.Probability.PMF.condMutualInfo_map_eq_add_sum`,
  `Cslib.Probability.PMF.mutualInfo_map_eq_add_sum`: chain rules.
* `Cslib.Probability.PMF.condMutualInfo_map_le_mutualInfo`: `I(A; B | C) ≤ I((C, A); B)`.
* `Cslib.Probability.PMF.condMutualInfo_eq_zero_of_apply_eq_mul`,
  `Cslib.Probability.PMF.condMutualInfo_map_eq_zero_of_determined`,
  `Cslib.Probability.PMF.mutualInfo_bind_map_prodMk`: vanishing criteria;
  `Cslib.Probability.PMF.mutualInfo_eq_zero_iff`: `I(A; B) = 0` exactly for independent pairs.
* `Cslib.Probability.PMF.mutualInfo_bind_eq_entropy_map`: a channel that depends on its input
  only through a statistic its output determines carries exactly that statistic, `I(A; B) = H(f A)`.

## Implementation notes

The entropy chain rule `entropy_map_prodMk_eq_add_sum` supplies the chain rules below.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], Sections 2.4
  (mutual information) and 2.5 (chain rules, conditional mutual information).
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α β γ δ τ τ' Ω : Type*}

/-- The **mutual information** `I(A; B) = H(A) + H(B) - H(A, B)` of a joint law, in bits. -/
noncomputable def mutualInfo [Finite α] [Finite β] (joint : PMF (α × β)) : ℝ :=
  entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint

/-- The **conditional mutual information** `I(A; B | C) = H(C, A) + H(C, B) - H(C, A, B) - H(C)`
of a joint law of `(C, A, B)`, in bits. -/
noncomputable def condMutualInfo [Finite γ] [Finite α] [Finite β] (joint : PMF (γ × α × β)) : ℝ :=
  entropy (joint.map (Prod.map id Prod.fst)) + entropy (joint.map (Prod.map id Prod.snd)) -
    entropy joint - entropy (joint.map Prod.fst)

theorem mutualInfo_nonneg [Finite α] [Finite β] (joint : PMF (α × β)) :
    0 ≤ mutualInfo joint :=
  sub_nonneg.2 (entropy_le_entropy_map_fst_add_entropy_map_snd joint)

/-- `I(A; B) = H(B) - H(B | A)`: the mutual information is the entropy of `B` that `A` removes. -/
theorem mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy [Finite α] [Finite β]
    (joint : PMF (α × β)) :
    mutualInfo joint = entropy (joint.map Prod.snd) - conditionalEntropy joint := by
  rw [mutualInfo, conditionalEntropy, sub_sub_eq_add_sub, add_comm]

theorem mutualInfo_le_entropy_map_snd [Finite α] [Finite β] (joint : PMF (α × β)) :
    mutualInfo joint ≤ entropy (joint.map Prod.snd) := by
  rw [mutualInfo]
  linarith [entropy_map_le joint Prod.fst]

/-- The mutual information vanishes exactly for independent pairs, whose joint law is the product
of its marginals. -/
theorem mutualInfo_eq_zero_iff [Finite α] [Finite β] (joint : PMF (α × β)) :
    mutualInfo joint = 0 ↔
      joint = (joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·) := by
  rw [← entropy_eq_entropy_map_fst_add_entropy_map_snd_iff, mutualInfo, sub_eq_zero, eq_comm]

/-- Pointwise product factorization for a pair with zero mutual information. -/
theorem mutualInfo_eq_zero_apply_eq_mul [Finite α] [Finite β]
    (joint : PMF (α × β)) (h0 : mutualInfo joint = 0) (a : α) (b : β) :
    joint (a, b) = (joint.map Prod.fst) a * (joint.map Prod.snd) b :=
  (congrArg (· (a, b)) ((mutualInfo_eq_zero_iff joint).1 h0)).trans (bind_map_prodMk_apply ..)

/-- Entropy does not see an injective re-encoding `G = e ∘ F` that holds on the support. -/
theorem entropy_map_eq_of_comp [Finite α] [Finite β] (ν : PMF Ω) {F : Ω → α} {G : Ω → β}
    {e : α → β} (he : Function.Injective e) (h : ∀ ω ∈ ν.support, G ω = e (F ω)) :
    entropy (ν.map G) = entropy (ν.map F) := by
  rw [map_congr_on_support ν G (e ∘ F) h, ← PMF.map_comp]
  exact entropy_map_of_injective _ he

theorem mutualInfo_map [Finite α] [Finite β] (ν : PMF Ω) (A : Ω → α) (B : Ω → β) :
    mutualInfo (ν.map fun ω => (A ω, B ω)) =
      entropy (ν.map A) + entropy (ν.map B) - entropy (ν.map fun ω => (A ω, B ω)) := by
  simp only [mutualInfo, PMF.map_comp, Function.comp_def]

theorem condMutualInfo_map [Finite γ] [Finite α] [Finite β] (ν : PMF Ω) (C : Ω → γ)
    (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) =
      entropy (ν.map fun ω => (C ω, A ω)) + entropy (ν.map fun ω => (C ω, B ω)) -
        entropy (ν.map fun ω => (C ω, A ω, B ω)) - entropy (ν.map C) := by
  simp only [condMutualInfo, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]

/-- `I(A; B | C) = H(A | C) - H(A | C, B)`. -/
theorem condMutualInfo_eq_sub [Finite γ] [Finite α] [Finite β] (J : PMF (γ × α × β)) :
    condMutualInfo J = conditionalEntropy (J.map fun (c, a, _) => (c, a)) -
      conditionalEntropy (J.map fun (c, a, b) => ((c, b), a)) := by
  simp only [condMutualInfo, conditionalEntropy, PMF.map_comp, Function.comp_def, Prod.map_def,
    id_eq, entropy_map_of_injective J (f := fun (c, a, b) => ((c, b), a)) fun _ _ => by grind]
  ring

/-- Conditional mutual information is nonnegative: conditioning on `A` as well as `C` cannot
increase the entropy of `B`. -/
theorem condMutualInfo_nonneg [Finite γ] [Finite α] [Finite β] (joint : PMF (γ × α × β)) :
    0 ≤ condMutualInfo joint :=
  condMutualInfo_eq_sub joint ▸ sub_nonneg.2 <| by
    simpa only [PMF.map_comp, Function.comp_def] using
      conditionalEntropy_map_fst_ge (joint.map fun (c, a, b) => ((c, b), a)) Prod.fst

/-- `I(A; B | C) ≤ H(A | C)`. -/
theorem condMutualInfo_le_conditionalEntropy_fst [Finite γ] [Finite α] [Finite β]
    (joint : PMF (γ × α × β)) :
    condMutualInfo joint ≤ conditionalEntropy (joint.map (Prod.map id Prod.fst)) :=
  condMutualInfo_eq_sub joint ▸ sub_le_self _ (conditionalEntropy_nonneg _)

/-- `I(A; B | C) ≤ H(B | C)`. -/
theorem condMutualInfo_le_conditionalEntropy_snd [Finite γ] [Finite α] [Finite β]
    (joint : PMF (γ × α × β)) :
    condMutualInfo joint ≤ conditionalEntropy (joint.map (Prod.map id Prod.snd)) := by
  rw [condMutualInfo, conditionalEntropy, PMF.map_comp,
    show Prod.fst ∘ Prod.map id Prod.snd = Prod.fst from rfl]
  linarith only [entropy_map_le joint (Prod.map id Prod.fst)]

/-- Revealing `B`, the joint entropy of `(B, F)` splits into that of `B` and the average entropy
of `F` given each value of `B`. -/
theorem entropy_map_prodMk_eq_add_sum [Fintype γ] [Finite α] (ν : PMF Ω) (B : Ω → γ)
    (F : Ω → α) :
    entropy (ν.map fun ω => (B ω, F ω)) = entropy (ν.map B) +
      ∑ c, ((ν.map B) c).toReal *
        entropy ((conditionalSnd (ν.map fun ω => (B ω, ω)) c).map F) := by
  have h := conditionalEntropy_eq_sum (ν.map fun ω => (B ω, F ω))
  rw [conditionalEntropy, PMF.map_comp, show Prod.fst ∘ (fun ω => (B ω, F ω)) = B from rfl] at h
  linarith [h, Finset.sum_congr (s₁ := Finset.univ) rfl fun c _ =>
    congrArg (((ν.map B) c).toReal * entropy ·) (map_conditionalSnd_eq ν B F c)]

private theorem toReal_map_apply_ne_zero (p : PMF α) (F : α → β) (b : β) {a : α}
    (ha : p a ≠ 0) (hb : F a = b) : ((p.map F) b).toReal ≠ 0 :=
  ENNReal.toReal_ne_zero.2 ⟨(PMF.mem_support_map_iff F p b).2 ⟨a, ha, hb⟩, PMF.apply_ne_top _ _⟩

/-- `I(A; B | C) = 0` when the joint law of `(C, A, B)` factors as `f (c, a) * g (c, b)`: given
`C`, the variables `A` and `B` are independent. -/
theorem condMutualInfo_eq_zero_of_apply_eq_mul [Finite γ] [Finite α] [Finite β]
    (joint : PMF (γ × α × β)) (f : γ → α → ℝ≥0∞) (g : γ → β → ℝ≥0∞)
    (h : ∀ c a b, joint (c, a, b) = f c a * g c b) : condMutualInfo joint = 0 := by
  classical
  rcases And.intro (nonempty_fintype γ)
    (And.intro (nonempty_fintype α) (nonempty_fintype β)) with ⟨⟨_⟩, ⟨_⟩, ⟨_⟩⟩
  have hid (c : γ) (a : α) (b : β) : joint (c, a, b) * joint.map Prod.fst c =
      joint.map (Prod.map id Prod.fst) (c, a) * joint.map (Prod.map id Prod.snd) (c, b) := by
    simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Prod.map_apply, id_eq,
      Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, h, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [condMutualInfo, entropy_map_eq_sum, entropy_map_eq_sum, entropy_eq_sum_surprisal,
    entropy_map_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun ⟨c, a, b⟩ _ => (eq_or_ne (joint (c, a, b)) 0).elim
    (fun hm => by simp [hm]) fun hm => ?_
  have hlog := congrArg (Real.logb 2 ∘ ENNReal.toReal) (hid c a b)
  simp only [surprisal, Function.comp_apply, ENNReal.toReal_mul, Real.logb_mul
    (ENNReal.toReal_ne_zero.2 ⟨hm, joint.apply_ne_top _⟩)
    (toReal_map_apply_ne_zero joint Prod.fst c hm rfl),
    Real.logb_mul (toReal_map_apply_ne_zero joint (Prod.map id Prod.fst) (c, a) hm rfl)
      (toReal_map_apply_ne_zero joint (Prod.map id Prod.snd) (c, b) hm rfl),
    Prod.map_apply, id_eq] at hlog ⊢
  linear_combination (joint (c, a, b)).toReal * hlog

/-- If `T` is determined by `C` on the support, it carries no information about `A` given `C`. -/
theorem condMutualInfo_map_eq_zero_of_determined [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (T : Ω → β) (k : γ → β)
    (h : ∀ ω ∈ ν.support, T ω = k (C ω)) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, T ω)) = 0 := by
  rw [condMutualInfo_map,
    entropy_map_eq_of_comp ν (F := C) (e := fun c => (c, k c)) (fun _ _ => by grind)
      fun ω hω => by rw [h ω hω],
    entropy_map_eq_of_comp ν (F := fun ω => (C ω, A ω)) (e := fun ca => (ca.1, ca.2, k ca.1))
      (fun _ _ => by grind) fun ω hω => by rw [h ω hω]]
  ring

/-- Injective re-encoding of the last variable on the support does not change conditional
mutual information. -/
theorem condMutualInfo_map_congr [Finite γ] [Finite α] [Finite τ] [Finite τ']
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) {T : Ω → τ} {T' : Ω → τ'} {e : τ → τ'}
    (he : Function.Injective e) (h : ∀ ω ∈ ν.support, T' ω = e (T ω)) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, T' ω)) =
      condMutualInfo (ν.map fun ω => (C ω, A ω, T ω)) := by
  rw [condMutualInfo_map, condMutualInfo_map,
    entropy_map_eq_of_comp ν (F := fun ω => (C ω, T ω)) (e := Prod.map id e)
      (Function.injective_id.prodMap he) fun ω hω => by simp only [Prod.map_apply, id_eq, h ω hω],
    entropy_map_eq_of_comp ν (F := fun ω => (C ω, A ω, T ω)) (e := Prod.map id (Prod.map id e))
      (Function.injective_id.prodMap (Function.injective_id.prodMap he))
      fun ω hω => by simp only [Prod.map_apply, id_eq, h ω hω]]

/-- Injective re-encoding of the second variable on the support does not change mutual
information. -/
theorem mutualInfo_map_congr [Finite α] [Finite τ] [Finite τ']
    (ν : PMF Ω) (A : Ω → α) {T : Ω → τ} {T' : Ω → τ'} {e : τ → τ'}
    (he : Function.Injective e) (h : ∀ ω ∈ ν.support, T' ω = e (T ω)) :
    mutualInfo (ν.map fun ω => (A ω, T' ω)) = mutualInfo (ν.map fun ω => (A ω, T ω)) := by
  rw [mutualInfo_map, mutualInfo_map, entropy_map_eq_of_comp ν (F := T) he h,
    entropy_map_eq_of_comp ν (F := fun ω => (A ω, T ω)) (e := Prod.map id e)
      (Function.injective_id.prodMap he) fun ω hω => by simp only [Prod.map_apply, id_eq, h ω hω]]

/-- Injective re-encoding of both components of a joint law does not change mutual information. -/
theorem mutualInfo_map_prodMap {α' β' : Type*} [Finite α] [Finite α'] [Finite β] [Finite β']
    (joint : PMF (α × β)) {e₁ : α → α'} {e₂ : β → β'}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) :
    mutualInfo (joint.map (Prod.map e₁ e₂)) = mutualInfo joint := by
  rw [mutualInfo, mutualInfo, PMF.map_comp, PMF.map_comp,
    entropy_map_eq_of_comp joint (F := Prod.fst) he₁ fun _ _ => by rfl,
    entropy_map_eq_of_comp joint (F := Prod.snd) he₂ fun _ _ => by rfl,
    entropy_map_of_injective _ (he₁.prodMap he₂)]

/-- Reassociating a triple of observables does not change Shannon entropy. -/
theorem entropy_map_pair_assoc {δ : Type*} [Finite α] [Finite β] [Finite δ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → δ) :
    entropy (ν.map fun ω => ((A ω, B ω), C ω)) =
      entropy (ν.map fun ω => (A ω, (B ω, C ω))) :=
  entropy_map_eq_of_comp ν (e := (Equiv.prodAssoc α β δ).symm)
    (Equiv.prodAssoc α β δ).symm.injective (fun _ _ => rfl)

/-- Swapping the two parts of the first variable does not change mutual information. -/
theorem mutualInfo_map_swap_left [Finite α] [Finite β] [Finite γ] (ν : PMF Ω) (A : Ω → α)
    (B : Ω → β) (T : Ω → γ) :
    mutualInfo (ν.map fun ω => ((B ω, A ω), T ω)) =
      mutualInfo (ν.map fun ω => ((A ω, B ω), T ω)) := by
  simpa only [PMF.map_comp, Function.comp_def, Prod.map_apply, Prod.swap_prod_mk, id_eq] using
    mutualInfo_map_prodMap (ν.map fun ω => ((A ω, B ω), T ω)) Prod.swap_injective fun _ _ h => h

/-- **Chain rule**: `I((C, A); B) = I(C; B) + I(A; B | C)`. -/
theorem mutualInfo_map_prodMk_eq_add [Finite γ] [Finite α] [Finite β] (ν : PMF Ω)
    (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    mutualInfo (ν.map fun ω => ((C ω, A ω), B ω)) =
      mutualInfo (ν.map fun ω => (C ω, B ω)) +
        condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) := by
  rw [mutualInfo_map, mutualInfo_map, condMutualInfo_map, entropy_map_pair_assoc]
  ring

/-- `I(A; B | C) ≤ I((C, A); B)`. -/
theorem condMutualInfo_map_le_mutualInfo [Finite γ] [Finite α] [Finite β] (ν : PMF Ω)
    (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) ≤
      mutualInfo (ν.map fun ω => ((C ω, A ω), B ω)) :=
  mutualInfo_map_prodMk_eq_add ν C A B ▸ le_add_of_nonneg_left (mutualInfo_nonneg _)

/-- **Chain rule** for `I(A; T)` through an observation `B = k ∘ T`:
`I(A; T) = I(A; B) + E_b I(A; T | B = b)`. -/
theorem mutualInfo_map_eq_add_sum [Fintype δ] [Finite α] [Finite τ]
    (ν : PMF Ω) (A : Ω → α) (T : Ω → τ) (B : Ω → δ) (k : τ → δ)
    (hB : ∀ ω, B ω = k (T ω)) :
    mutualInfo (ν.map fun ω => (A ω, T ω)) =
      mutualInfo (ν.map fun ω => (A ω, B ω)) +
        ∑ b, ((ν.map B) b).toReal *
          mutualInfo ((conditionalSnd (ν.map fun ω => (B ω, ω)) b).map
            fun ω => (A ω, T ω)) := by
  simp only [mutualInfo_map, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [entropy_map_prodMk_eq_add_sum ν B A, entropy_map_prodMk_eq_add_sum ν B T,
    entropy_map_prodMk_eq_add_sum ν B fun ω => (A ω, T ω),
    entropy_map_eq_of_comp ν (F := T) (G := fun ω => (B ω, T ω)) (e := fun t => (k t, t))
      (fun _ _ => congrArg Prod.snd) fun ω _ => by rw [hB],
    entropy_map_eq_of_comp ν (F := fun ω => (A ω, T ω)) (G := fun ω => (B ω, A ω, T ω))
      (e := fun t => (k t.2, t)) (fun _ _ => congrArg Prod.snd) fun ω _ => by rw [hB],
    entropy_map_eq_of_comp ν (F := fun ω => (A ω, B ω)) (G := fun ω => (B ω, A ω))
      (e := Prod.swap) Prod.swap_injective fun _ _ => rfl]

/-- **Chain rule** through an observation `B = k ∘ T`:
`I(A; T | C) = I(A; B | C) + E_b I(A; T | C, B = b)`. -/
theorem condMutualInfo_map_eq_add_sum [Fintype δ] [Finite γ] [Finite α] [Finite τ]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (T : Ω → τ) (B : Ω → δ) (k : τ → δ)
    (hB : ∀ ω, B ω = k (T ω)) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, T ω)) =
      condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) +
        ∑ b, ((ν.map B) b).toReal *
          condMutualInfo ((conditionalSnd (ν.map fun ω => (B ω, ω)) b).map
            fun ω => (C ω, A ω, T ω)) := by
  -- Subtract the information about `C` from that about the pair `(C, A)`.
  have hCA := mutualInfo_map_eq_add_sum ν (fun ω => (C ω, A ω)) T B k hB
  simp only [mutualInfo_map_prodMk_eq_add, mul_add, Finset.sum_add_distrib] at hCA
  linarith [mutualInfo_map_eq_add_sum ν C T B k hB]

/-- Independent components carry no mutual information. -/
theorem mutualInfo_bind_map_prodMk [Finite α] [Finite β] (p : PMF α) (q : PMF β) :
    mutualInfo (p.bind fun a => q.map (a, ·)) = 0 := by
  rw [mutualInfo, map_fst_bind_pair, entropy_prod]
  simp [PMF.map_bind, PMF.map_comp, Function.comp_def,
    show q.map (fun x => x) = q from PMF.map_id q, PMF.bind_const]

/-- **Information through a statistic.** Let a channel `ch` depend on its input `a` only through
a statistic `f a`, and let its output determine that statistic. Then the output carries exactly the
information in the statistic: `I(A; B) = H(f A)`. -/
theorem mutualInfo_bind_eq_entropy_map [Finite α] [Finite β] [Finite γ] (p : PMF α)
    (ch : α → PMF β) (f : α → γ) (g : β → γ) (hch : ∀ a a', f a = f a' → ch a = ch a')
    (hg : ∀ a, ∀ b ∈ (ch a).support, g b = f a) :
    mutualInfo (p.bind fun a => (ch a).map (a, ·)) = entropy (p.map f) := by
  classical
  set J := p.bind fun a => (ch a).map (a, ·) with hJ
  have hsupp : ∀ ω ∈ J.support, g ω.2 = f ω.1 := by
    rintro ⟨a, b⟩ hω
    rw [PMF.mem_support_iff, hJ, bind_map_prodMk_apply, mul_ne_zero_iff] at hω
    exact hg a b ((PMF.mem_support_iff _ _).2 hω.2)
  -- the statistic `f a` adds nothing to `a`
  have h1 : mutualInfo J = mutualInfo (J.map fun ω => ((f ω.1, ω.1), ω.2)) := by
    have := mutualInfo_map_prodMap J (e₁ := fun a => (f a, a)) (e₂ := id)
      (fun a a' h => (Prod.mk.inj h).2) Function.injective_id
    rw [← this]; rfl
  rw [h1, mutualInfo_map_prodMk_eq_add]
  -- given the statistic, the input and the output are independent
  have h2 : condMutualInfo (J.map fun ω => (f ω.1, ω.1, ω.2)) = 0 := by
    refine condMutualInfo_eq_zero_of_apply_eq_mul _ (fun q a => if f a = q then p a else 0)
      (fun q b => if h : ∃ a, f a = q then ch h.choose b else 0) fun q a b => ?_
    have hinj : Function.Injective fun ω : α × β => (f ω.1, ω.1, ω.2) :=
      fun ω ω' h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2
    by_cases hq : f a = q
    · subst hq
      have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
      rw [show ((f a, a, b) : γ × α × β) = (fun ω : α × β => (f ω.1, ω.1, ω.2)) (a, b) from rfl,
        map_apply_of_injective _ hinj, hJ, bind_map_prodMk_apply, ite_eq_left rfl, dite_eq_left hex,
        hch _ _ hex.choose_spec.symm]
    · rw [ite_eq_right hq, zero_mul, PMF.map_apply]
      refine tsum_eq_zero_iff.2 fun ω => ite_eq_right fun h => hq ?_
      have := Prod.mk.inj h; rw [this.1, (Prod.mk.inj this.2).1]
  -- the output determines the statistic
  have h3 : mutualInfo (J.map fun ω => (f ω.1, ω.2)) = entropy (p.map f) := by
    rw [mutualInfo_map, entropy_map_eq_of_comp J (F := fun ω => ω.2) (e := fun b => (g b, b))
      (fun b b' h => (Prod.mk.inj h).2) fun ω hω => by rw [hsupp ω hω]]
    have : J.map (fun ω => f ω.1) = p.map f := by
      rw [show (fun ω : α × β => f ω.1) = f ∘ Prod.fst from rfl, ← PMF.map_comp, hJ,
        map_fst_bind_pair]
    rw [this]; ring
  rw [h2, h3, add_zero]

end Cslib.Probability.PMF
