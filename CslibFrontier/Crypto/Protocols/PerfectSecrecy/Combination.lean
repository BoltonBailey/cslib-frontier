/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Equivocation
import CslibFrontier.Probability.Entropy.Continuity
import CslibFrontier.Probability.MutualInformation.DataProcessing

/-!
# Products and weighted sums of encryption schemes

[Shannon1949Secrecy], §6, combines secrecy systems in two ways. The *product* enciphers with one
scheme and then enciphers the cryptogram with a second scheme, under independent keys. The
*weighted sum* picks one of several schemes at random, and the choice is part of the key.

The *message equivocation* `H(M | C)` and the *key equivocation* `H(K | C)` are the entropies in
bits that remain once the ciphertext is seen. They are written as the `conditionalEntropy` of
`(jointDist msgDist).map Prod.swap` and of `jointKeyCiphertextDist msgDist`, whose first component
is the ciphertext. These are the equivocations of [Shannon1949Secrecy], §11, pp. 685–686.

A product passes the first ciphertext through a random channel, so data processing gives
Theorem 8. The joint laws of a weighted sum are mixtures of those of its parts, so Theorem 9 is
the bound on the conditional entropy of a mixture.

## Main definitions

* `EncScheme.product`: the product of two schemes.
* `EncScheme.weightedSum`: the weighted sum of a family of schemes, which may have different key
  types.

## Main results

* `EncScheme.msgEquivocation_le_product`: Theorem 8. A second encipherment does not decrease the
  message equivocation.
* `EncScheme.sum_mul_msgEquivocation_le_weightedSum`, `EncScheme.msgEquivocation_weightedSum_le`,
  `EncScheme.sum_mul_keyEquivocation_le_weightedSum`, `EncScheme.keyEquivocation_weightedSum_le`:
  Theorem 9, for the message and for the key. The equivocation of a weighted sum lies between
  `∑ pᵢ Hᵢ` and `∑ pᵢ Hᵢ + H(p)`.

## Differences from [Shannon1949Secrecy]

* Shannon's systems encipher deterministically. Here encryption may use fresh randomness.
* Theorem 9 also states that its limits are the best possible. That part is not proved here.
* Shannon sometimes merges keys that give the same transformation (pp. 671–672). Here the
  key of a weighted sum always records the choice of scheme, as in his definition on p. 670.

## References

* [C. E. Shannon, *Communication Theory of Secrecy Systems*][Shannon1949Secrecy], §6, §11 and §12.
-/

public section

namespace Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme

open Cslib.Probability.PMF

universe u

variable {M K C : Type u}

section Product

variable {L D : Type u} (S : EncScheme M K C) (T : EncScheme C L D)

/-- **The product of two schemes** ([Shannon1949Secrecy], §6, p. 671): encipher with `S`, then
encipher the ciphertext with `T`, under independent keys. Shannon writes the system applied first
on the right, so this is his `TS`. -/
@[expose] noncomputable def product : EncScheme M (K × L) D where
  gen := S.gen.bind fun k => T.gen.map (k, ·)
  enc k m := (S.enc k.1 m).bind (T.enc k.2)
  dec k d := S.dec k.1 (T.dec k.2 d)
  correct k hk m d hd := by
    obtain ⟨k₁, hk₁, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hk
    obtain ⟨k₂, hk₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    obtain ⟨c, hc, hd⟩ := (PMF.mem_support_bind_iff _ _ _).mp hd
    rw [T.correct k₂ hk₂ c d hd]
    exact S.correct k₁ hk₁ m c hc

/-- The second scheme enciphers the ciphertext of the first. -/
theorem ciphertextDist_product (m : M) :
    (S.product T).ciphertextDist m = (S.ciphertextDist m).bind T.ciphertextDist := by
  change (S.gen.bind fun k => T.gen.map (k, ·)).bind
      (fun k => (S.enc k.1 m).bind (T.enc k.2)) =
    (S.gen.bind fun k => S.enc k m).bind fun c => T.gen.bind fun l => T.enc l c
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  exact congrArg S.gen.bind (funext fun k => PMF.bind_comm _ _ _)

/-- **A second encipherment does not decrease the message equivocation**
([Shannon1949Secrecy], §12, Theorem 8, p. 688). -/
theorem msgEquivocation_le_product [Finite M] [Finite C] [Finite D] (msgDist : PMF M) :
    conditionalEntropy ((S.jointDist msgDist).map Prod.swap) ≤
      conditionalEntropy (((S.product T).jointDist msgDist).map Prod.swap) := by
  refine (conditionalEntropy_bind_fst_ge _ T.ciphertextDist).trans_eq (congrArg _ ?_)
  change ((msgDist.bind fun m => (S.ciphertextDist m).map (m, ·)).map Prod.swap).bind _ =
    (msgDist.bind fun m => ((S.product T).ciphertextDist m).map (m, ·)).map Prod.swap
  simp only [ciphertextDist_product, PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, Prod.swap_prod_mk]

end Product

section WeightedSum

variable {ι : Type u} {κ : ι → Type u} (w : PMF ι) (S : ∀ i, EncScheme M (κ i) C)

/-- **The weighted sum of a family of schemes** ([Shannon1949Secrecy], §6, pp. 670–671): choose
scheme `i` with probability `w i`, then a key of that scheme. The key records both choices, even
when two schemes share a transformation. -/
@[expose] noncomputable def weightedSum : EncScheme M (Σ i, κ i) C where
  gen := w.bind fun i => (S i).gen.map (Sigma.mk i)
  enc k m := (S k.1).enc k.2 m
  dec k c := (S k.1).dec k.2 c
  correct k hk m c hc := by
    obtain ⟨i, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hk
    obtain ⟨k', hk', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    exact (S i).correct k' hk' m c hc

/-- The ciphertext law of a weighted sum is the mixture of the ciphertext laws. -/
theorem ciphertextDist_weightedSum (m : M) :
    (weightedSum w S).ciphertextDist m = w.bind fun i => (S i).ciphertextDist m := by
  change (w.bind fun i => (S i).gen.map (Sigma.mk i)).bind (fun k => (S k.1).enc k.2 m) =
    w.bind fun i => (S i).gen.bind fun k => (S i).enc k m
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- The message-ciphertext law of a weighted sum is the mixture of those laws. -/
theorem jointDist_weightedSum (msgDist : PMF M) :
    (weightedSum w S).jointDist msgDist = w.bind fun i => (S i).jointDist msgDist := by
  change (msgDist.bind fun m => ((weightedSum w S).ciphertextDist m).map (m, ·)) =
    w.bind fun i => msgDist.bind fun m => ((S i).ciphertextDist m).map (m, ·)
  simp only [ciphertextDist_weightedSum, PMF.map_bind]
  exact PMF.bind_comm _ _ _

/-- The ciphertext-key law of a weighted sum is the mixture of those laws, with each key tagged
by its scheme. -/
theorem jointKeyCiphertextDist_weightedSum (msgDist : PMF M) :
    (weightedSum w S).jointKeyCiphertextDist msgDist =
      w.bind fun i => ((S i).jointKeyCiphertextDist msgDist).map (Prod.map id (Sigma.mk i)) := by
  simp only [jointKeyCiphertextDist, weightedSum, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
    PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
  exact PMF.bind_comm _ _ _

variable [Fintype ι] [Finite M] [Finite C] (msgDist : PMF M)

/-- **Message equivocation of a weighted sum, lower bound** ([Shannon1949Secrecy], §12,
Theorem 9, p. 688): it is at least the average of the message equivocations. -/
theorem sum_mul_msgEquivocation_le_weightedSum :
    ∑ i, (w i).toReal * conditionalEntropy (((S i).jointDist msgDist).map Prod.swap) ≤
      conditionalEntropy (((weightedSum w S).jointDist msgDist).map Prod.swap) := by
  rw [jointDist_weightedSum, PMF.map_bind]
  exact sum_mul_conditionalEntropy_le_conditionalEntropy_bind w _

/-- **Message equivocation of a weighted sum, upper bound** ([Shannon1949Secrecy], §12,
Theorem 9, p. 688): it exceeds the average by at most the entropy of the choice of scheme. -/
theorem msgEquivocation_weightedSum_le :
    conditionalEntropy (((weightedSum w S).jointDist msgDist).map Prod.swap) ≤
      ∑ i, (w i).toReal * conditionalEntropy (((S i).jointDist msgDist).map Prod.swap) +
        entropy w := by
  rw [jointDist_weightedSum, PMF.map_bind]
  exact conditionalEntropy_bind_le w _

omit [Finite M]
variable [∀ i, Finite (κ i)]

omit [Fintype ι] in
/-- Tagging the key with its scheme does not change the key equivocation. -/
private theorem conditionalEntropy_map_sigmaMk [Finite ι] (i : ι) (p : PMF (C × κ i)) :
    conditionalEntropy (p.map (Prod.map id (Sigma.mk i))) = conditionalEntropy p := by
  rw [conditionalEntropy, conditionalEntropy, PMF.map_comp,
    show Prod.fst ∘ Prod.map id (Sigma.mk i) = Prod.fst from rfl,
    entropy_map_of_injective p (Function.injective_id.prodMap sigma_mk_injective)]

/-- **Key equivocation of a weighted sum, lower bound** ([Shannon1949Secrecy], §12, Theorem 9,
p. 688): it is at least the average of the key equivocations. -/
theorem sum_mul_keyEquivocation_le_weightedSum :
    ∑ i, (w i).toReal * conditionalEntropy ((S i).jointKeyCiphertextDist msgDist) ≤
      conditionalEntropy ((weightedSum w S).jointKeyCiphertextDist msgDist) := by
  simpa only [jointKeyCiphertextDist_weightedSum, conditionalEntropy_map_sigmaMk] using
    sum_mul_conditionalEntropy_le_conditionalEntropy_bind w fun i =>
      ((S i).jointKeyCiphertextDist msgDist).map (Prod.map id (Sigma.mk i))

/-- **Key equivocation of a weighted sum, upper bound** ([Shannon1949Secrecy], §12, Theorem 9,
p. 688): it exceeds the average by at most the entropy of the choice of scheme. -/
theorem keyEquivocation_weightedSum_le :
    conditionalEntropy ((weightedSum w S).jointKeyCiphertextDist msgDist) ≤
      ∑ i, (w i).toReal * conditionalEntropy ((S i).jointKeyCiphertextDist msgDist) +
        entropy w := by
  simpa only [jointKeyCiphertextDist_weightedSum, conditionalEntropy_map_sigmaMk] using
    conditionalEntropy_bind_le w fun i =>
      ((S i).jointKeyCiphertextDist msgDist).map (Prod.map id (Sigma.mk i))

end WeightedSum

end Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme
