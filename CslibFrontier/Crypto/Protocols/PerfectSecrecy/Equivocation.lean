/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.ENat.Lattice
public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Algebra.Order.Chebyshev

/-!
# Key equivocation for finite encryption schemes

The key and message are independent. Encryption may use fresh randomness. All entropies
are in bits and the observation is the first component of each conditional law.

## Main definitions

* `EncScheme.jointKeyCiphertextDist` retains the sampled key alongside the ciphertext.
* `consistentKeys` and `spuriousKeyCount` describe the finite plaintext support, and
  `EncScheme.expectedSpuriousKeyCount` averages the extra keys over uniform inputs.
* `consistentMessages` and `spuriousMessageCount` count the meaningful messages instead.
* `EncScheme.unicityDistance` is the first length with no expected extra keys, or infinity.

## Main results

* `EncScheme.perfectlySecret_iff_mutualInfo_eq_zero` characterizes perfect secrecy.
* `EncScheme.msgEquivocation_of_perfectlySecret`: a perfectly secret scheme leaves
  `H(M | C) = H(M)`.
* `EncScheme.msgEquivocation_le_keyEquivocation`: `H(M | C) ≤ H(K | C)` in any finite scheme
  ([StinsonPaterson2019], Exercise 3.14).
* `EncScheme.entropy_le_entropy_gen` bounds message entropy for perfectly secret schemes,
  for any ciphertext type.
* `EncScheme.le_keyEquivocation` bounds key uncertainty, with equality for pure encryption
  in `EncScheme.keyEquivocation_ofPure`. The separate chain rule
  `EncScheme.keyEquivocation_eq_add` locates key uncertainty given message and ciphertext.
* Apply `conditionalEntropy_map_fst_ge` to `scheme.jointKeyCiphertextDist msgDist` for a
  deterministic observation. For random channels, `mutualInfo_bind_fst_le` and
  `conditionalEntropy_bind_fst_ge` apply directly to the same law.
* `EncScheme.keyError_pos` rules out zero error below the joint entropy budget.
* `EncScheme.le_expectedSpuriousKeyCount` bounds the expected number of extra keys.
* `EncScheme.sum_marginal_spuriousKeyCount_lt_le` (Hellman's Theorem 3) bounds the probability
  of few extra keys, and `spuriousMessageCount_le` puts the extra messages below the extra keys.
* `EncScheme.unicityDistance_eq_coe_iff` and `EncScheme.unicityDistance_eq_top_iff`
  characterize the unicity distance.

The randomized, Fano and finite counting bounds are original applications of the finite
PMF calculus. They concern a single encryption of a whole message.

## References

* [C. E. Shannon, *Communication Theory of Secrecy Systems*][Shannon1949Secrecy], §12.
* [D. R. Stinson and M. B. Paterson, *Cryptography: Theory and Practice*][StinsonPaterson2019],
  fourth edition, §3.5.
* [M. E. Hellman, *An Extension of the Shannon Theory Approach to Cryptography*][Hellman1977],
  Theorems 2 and 3.
-/

public section

namespace Cslib.Crypto.Protocols.PerfectSecrecy
namespace EncScheme

open Cslib.Probability.PMF

universe u
variable {M K C : Type u} (scheme : EncScheme M K C) (msgDist : PMF M)

/-- Draw the message and key independently, then retain the ciphertext and key in that order. -/
@[expose] noncomputable def jointKeyCiphertextDist : PMF (C × K) :=
  msgDist.bind fun m => scheme.gen.bind fun k => (scheme.enc k m).map (·, k)

/-- The probability of a ciphertext-key pair: the key probability times the probability that
encryption under that key of a fresh message gives the ciphertext. -/
theorem jointKeyCiphertextDist_apply (c : C) (k : K) :
    scheme.jointKeyCiphertextDist msgDist (c, k) =
      scheme.gen k * (msgDist.bind fun m => scheme.enc k m) c := by
  have he : scheme.jointKeyCiphertextDist msgDist =
      (scheme.gen.bind fun k => (msgDist.bind fun m => scheme.enc k m).map (k, ·)).map
        Prod.swap := by
    simp only [jointKeyCiphertextDist, PMF.map_bind, PMF.map_comp]
    exact PMF.bind_comm _ _ _
  rw [he, show ((c, k) : C × K) = Prod.swap (k, c) from rfl,
    map_apply_of_injective _ Prod.swap_injective, bind_map_prodMk_apply]

/-- The observed ciphertext has the scheme's usual marginal law. -/
@[simp] theorem jointKeyCiphertextDist_map_fst :
    (scheme.jointKeyCiphertextDist msgDist).map Prod.fst =
      scheme.marginalCiphertextDist msgDist := by
  simp only [jointKeyCiphertextDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
  exact congrArg msgDist.bind (funext fun m =>
    congrArg scheme.gen.bind (funext fun k => PMF.map_id (scheme.enc k m)))

/-- Forgetting the ciphertext recovers the key law. -/
@[simp] theorem jointKeyCiphertextDist_map_snd :
    (scheme.jointKeyCiphertextDist msgDist).map Prod.snd = scheme.gen := by
  simp only [jointKeyCiphertextDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
  exact (congrArg msgDist.bind (funext fun m => (bind_map_const scheme.gen
    (fun k => scheme.enc k m) id).trans (PMF.map_id _))).trans (PMF.bind_const _ _)

private theorem map_decrypt {A : Type*} (f : M → C → K → A) :
    (scheme.jointKeyCiphertextDist msgDist).map (fun z => f (scheme.dec z.2 z.1) z.1 z.2) =
      msgDist.bind fun m => scheme.gen.bind fun k => (scheme.enc k m).map fun c => f m c k := by
  simp only [jointKeyCiphertextDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg msgDist.bind (funext fun m => bind_congr_on_support _ _ _ fun k hk => ?_)
  exact map_congr_on_support _ _ _ fun c hc => by rw [scheme.correct k hk m c hc]

/-- Decryption recovers the independent key and message, even for randomized encryption. -/
theorem jointKeyCiphertextDist_map_decrypt :
    (scheme.jointKeyCiphertextDist msgDist).map (fun z => (z.2, scheme.dec z.2 z.1)) =
      scheme.gen.bind fun k => msgDist.map (k, ·) := by
  rw [scheme.map_decrypt msgDist (fun m _ k => (k, m)), PMF.bind_comm]
  exact congrArg scheme.gen.bind (funext fun k =>
    bind_map_const msgDist (scheme.enc k) (k, ·))

/-- Decryption with the sampled key recovers the message-ciphertext law. -/
theorem jointKeyCiphertextDist_map_message :
    (scheme.jointKeyCiphertextDist msgDist).map (fun z => (scheme.dec z.2 z.1, z.1)) =
      scheme.jointDist msgDist := by
  rw [scheme.map_decrypt msgDist (fun m c _ => (m, c))]
  exact congrArg msgDist.bind (funext fun m =>
    (PMF.map_bind scheme.gen (fun k => scheme.enc k m) (m, ·)).symm)

private theorem jointDist_map_fst : (scheme.jointDist msgDist).map Prod.fst = msgDist :=
  map_fst_bind_pair msgDist scheme.ciphertextDist

private theorem jointDist_map_snd :
    (scheme.jointDist msgDist).map Prod.snd = scheme.marginalCiphertextDist msgDist :=
  map_snd_bind_pair msgDist scheme.ciphertextDist

variable [Finite M]

section FiniteCiphertext
variable [Finite C]

/-- Perfect secrecy is zero message-ciphertext information for every prior. -/
theorem perfectlySecret_iff_mutualInfo_eq_zero :
    scheme.PerfectlySecret ↔ ∀ p : PMF M, mutualInfo (scheme.jointDist p) = 0 := by
  simp only [perfectlySecret_iff_indep, mutualInfo_eq_zero_iff, jointDist_map_fst,
    jointDist_map_snd, PMF.ext_iff, Prod.forall, bind_map_prodMk_apply]

/-- **A perfectly secret scheme leaves the message equivocation at the message entropy**:
`H(M | C) = H(M)` for every prior. -/
theorem msgEquivocation_of_perfectlySecret (h : scheme.PerfectlySecret) :
    conditionalEntropy ((scheme.jointDist msgDist).map Prod.swap) = entropy msgDist := by
  have h0 := scheme.perfectlySecret_iff_mutualInfo_eq_zero.mp h msgDist
  have h1 := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy
    ((scheme.jointDist msgDist).map Prod.swap)
  rw [mutualInfo_map_swap, h0, PMF.map_comp,
    show (Prod.snd ∘ Prod.swap : M × C → M) = Prod.fst from rfl, jointDist_map_fst] at h1
  linarith

section FiniteKey
variable [Finite K]

/-- The residual uncertainty given *both* message and ciphertext adds to message
equivocation to give key equivocation. The message is recovered using the sampled key. -/
theorem keyEquivocation_eq_add :
    conditionalEntropy (scheme.jointKeyCiphertextDist msgDist) =
      conditionalEntropy ((scheme.jointDist msgDist).map Prod.swap) +
      conditionalEntropy ((scheme.jointKeyCiphertextDist msgDist).map
        fun z => ((scheme.dec z.2 z.1, z.1), z.2)) := by
  let j := scheme.jointKeyCiphertextDist msgDist
  let f : C × K → (M × C) × K := fun z => ((scheme.dec z.2 z.1, z.1), z.2)
  have hinj : Function.Injective f :=
    Function.LeftInverse.injective (g := fun ⟨(_, c), k⟩ => (c, k)) fun _ => rfl
  have hm : (j.map f).map Prod.fst = scheme.jointDist msgDist :=
    (PMF.map_comp ..).trans (scheme.jointKeyCiphertextDist_map_message msgDist)
  have hc : ((scheme.jointDist msgDist).map Prod.swap).map Prod.fst =
      scheme.marginalCiphertextDist msgDist :=
    (PMF.map_comp ..).trans (scheme.jointDist_map_snd msgDist)
  unfold conditionalEntropy
  rw [hm, hc, entropy_map_of_injective j hinj, entropy_map_of_injective _ Prod.swap_injective,
    jointKeyCiphertextDist_map_fst]
  unfold j
  ring

/-- **Key equivocation is at least message equivocation**: in any finite encryption scheme, even
one with randomized encryption, `H(M | C) ≤ H(K | C)` ([StinsonPaterson2019], Exercise 3.14,
p. 81). The difference is `H(K | M, C)` (`keyEquivocation_eq_add`). -/
theorem msgEquivocation_le_keyEquivocation :
    conditionalEntropy ((scheme.jointDist msgDist).map Prod.swap) ≤
      conditionalEntropy (scheme.jointKeyCiphertextDist msgDist) := by
  rw [scheme.keyEquivocation_eq_add msgDist]
  exact le_add_of_nonneg_right (conditionalEntropy_nonneg _)

private theorem entropy_le_entropy_gen_of_finite (h : scheme.PerfectlySecret) :
    entropy msgDist ≤ entropy scheme.gen := by
  have hind := (mutualInfo_eq_zero_iff _).mp
    ((scheme.perfectlySecret_iff_mutualInfo_eq_zero.mp h) msgDist)
  have h₁ := entropy_map_le (scheme.jointKeyCiphertextDist msgDist)
    (fun z => (scheme.dec z.2 z.1, z.1))
  have h₂ := entropy_le_entropy_map_fst_add_entropy_map_snd
    (scheme.jointKeyCiphertextDist msgDist)
  rw [jointDist_map_fst, jointDist_map_snd] at hind
  rw [jointKeyCiphertextDist_map_message, hind, entropy_prod] at h₁
  rw [jointKeyCiphertextDist_map_fst, jointKeyCiphertextDist_map_snd] at h₂
  linarith

/-- Lower bound on key uncertainty for randomized encryption. The pair of ciphertext and key
determines the original key and message, while the converse can fail. -/
theorem le_keyEquivocation :
    entropy scheme.gen + entropy msgDist - entropy (scheme.marginalCiphertextDist msgDist) ≤
      conditionalEntropy (scheme.jointKeyCiphertextDist msgDist) := by
  have h := entropy_map_le (scheme.jointKeyCiphertextDist msgDist)
    (fun z => (z.2, scheme.dec z.2 z.1))
  rw [jointKeyCiphertextDist_map_decrypt, entropy_prod] at h
  rw [conditionalEntropy, jointKeyCiphertextDist_map_fst]
  exact sub_le_sub h le_rfl

/-- For deterministic encryption the key and ciphertext also follow from key and message.
This is the key identity in [Shannon1949Secrecy], §12, p. 687, and Theorem 3.10 in
[StinsonPaterson2019], §3.5, p. 75, with finite alphabets and
arbitrary independent priors. Several keys may fit one message-ciphertext pair. -/
theorem keyEquivocation_ofPure (gen : PMF K) (enc : K → M → C) (dec : K → C → M)
    (h : ∀ k, Function.LeftInverse (dec k) (enc k)) :
    conditionalEntropy ((ofPure gen enc dec h).jointKeyCiphertextDist msgDist) =
      entropy gen + entropy msgDist -
        entropy ((ofPure gen enc dec h).marginalCiphertextDist msgDist) := by
  refine le_antisymm ?_ ((ofPure gen enc dec h).le_keyEquivocation msgDist)
  rw [conditionalEntropy, jointKeyCiphertextDist_map_fst]
  refine sub_le_sub ?_ le_rfl
  have he : (ofPure gen enc dec h).jointKeyCiphertextDist msgDist =
      (msgDist.bind fun m => gen.map (m, ·)).map (fun z => (enc z.2 z.1, z.2)) := by
    simp only [jointKeyCiphertextDist, ofPure, PMF.pure_map, PMF.map_bind, PMF.map_comp]
    rfl
  rw [he, add_comm, ← entropy_prod]
  exact entropy_map_le _ _

/-- A noisy transcription retains at least the original lower bound on key uncertainty. -/
theorem le_keyEquivocation_channel {D : Type*} [Finite D] (channel : C → PMF D) :
    entropy scheme.gen + entropy msgDist - entropy (scheme.marginalCiphertextDist msgDist) ≤
      conditionalEntropy ((scheme.jointKeyCiphertextDist msgDist).bind fun z =>
        (channel z.1).map (·, z.2)) :=
  (scheme.le_keyEquivocation msgDist).trans (conditionalEntropy_bind_fst_ge _ channel)

end FiniteKey

section Fano

variable [Fintype K]

/-- Sharp Fano bound for the probability that a deterministic estimate misses the key.
The binary entropy term is converted from nats to bits. -/
theorem keyEquivocationBudget_le_fano (g : C → K) :
    let pe := ((scheme.jointKeyCiphertextDist msgDist).toOuterMeasure {z | g z.1 ≠ z.2}).toReal
    entropy scheme.gen + entropy msgDist - entropy (scheme.marginalCiphertextDist msgDist) ≤
      Real.binEntropy pe / Real.log 2 + pe * Real.logb 2 (Fintype.card K - 1) :=
  (scheme.le_keyEquivocation msgDist).trans
    (conditionalEntropy_le_binEntropy_add_mul_logb _ g)

/-- The weaker form charges one bit for the error indicator. -/
theorem keyEquivocationBudget_sub_one_le (g : C → K) :
    entropy scheme.gen + entropy msgDist - entropy (scheme.marginalCiphertextDist msgDist) - 1 ≤
      ((scheme.jointKeyCiphertextDist msgDist).toOuterMeasure {z | g z.1 ≠ z.2}).toReal *
        Real.logb 2 (Fintype.card K) :=
  sub_le_iff_le_add'.mpr ((scheme.le_keyEquivocation msgDist).trans
    (conditionalEntropy_le_one_add_mul_logb _ g))

end Fano
end FiniteCiphertext

/-- Replace each ciphertext by its table of decryptions under all keys. The table lives in the
finite type `K → M` and still determines the message for every key in the support. -/
private noncomputable def decryptionTable : EncScheme M K (K → M) where
  gen := scheme.gen
  enc k m := (scheme.enc k m).map fun c k' => scheme.dec k' c
  dec k t := t k
  correct k hk m t ht := by
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    exact scheme.correct k hk m c hc

omit [Finite M] in
private theorem perfectlySecret_decryptionTable (h : scheme.PerfectlySecret) :
    scheme.decryptionTable.PerfectlySecret := by
  rw [perfectlySecret_iff_ciphertextIndist] at h ⊢
  intro m₀ m₁
  have he (m : M) : scheme.decryptionTable.ciphertextDist m =
      (scheme.ciphertextDist m).map fun c k' => scheme.dec k' c := by
    simp only [ciphertextDist, decryptionTable]
    exact (PMF.map_bind _ _ _).symm
  rw [he, he, h m₀ m₁]

/-- Under perfect secrecy, the key must carry at least as much entropy as the message.
The ciphertext type may be infinite: the proof passes to the finite table of decryptions. -/
theorem entropy_le_entropy_gen [Finite K] (h : scheme.PerfectlySecret) :
    entropy msgDist ≤ entropy scheme.gen :=
  scheme.decryptionTable.entropy_le_entropy_gen_of_finite msgDist
    (scheme.perfectlySecret_decryptionTable h)

/-- A cardinality bound on the entropy of any perfectly concealed prior. -/
theorem entropy_le_log_card_key [Fintype K] (h : scheme.PerfectlySecret) :
    entropy msgDist ≤ Real.logb 2 (Fintype.card K) :=
  (scheme.entropy_le_entropy_gen msgDist h).trans (entropy_le_log_card _)

/-- The ciphertext alphabet can account for at most its log cardinality in bits. -/
theorem log_card_le_keyEquivocation [Finite K] [Fintype C] :
    entropy scheme.gen + entropy msgDist - Real.logb 2 (Fintype.card C) ≤
      conditionalEntropy (scheme.jointKeyCiphertextDist msgDist) :=
  (sub_le_sub le_rfl (entropy_le_log_card _)).trans (scheme.le_keyEquivocation msgDist)

section Words

variable {A : Type u} [Fintype A] {n : ℕ} (cipher : EncScheme M K (Fin n → A))

/-- A word of length `n` conveys at most `n * log₂ |A|` bits, with no independence
hypothesis on its letters. -/
theorem word_le_keyEquivocation [Finite K] :
    entropy cipher.gen + entropy msgDist - n * Real.logb 2 (Fintype.card A) ≤
      conditionalEntropy (cipher.jointKeyCiphertextDist msgDist) := by
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow] using
    cipher.log_card_le_keyEquivocation msgDist

section
variable [Fintype K]

/-- Finite-length Fano bound on the key error probability for a word observation. -/
theorem word_keyEquivocationBudget_le_fano (g : (Fin n → A) → K) :
    let pe := ((cipher.jointKeyCiphertextDist msgDist).toOuterMeasure {z | g z.1 ≠ z.2}).toReal
    entropy cipher.gen + entropy msgDist - n * Real.logb 2 (Fintype.card A) ≤
      Real.binEntropy pe / Real.log 2 + pe * Real.logb 2 (Fintype.card K - 1) :=
  (cipher.word_le_keyEquivocation msgDist).trans
    (conditionalEntropy_le_binEntropy_add_mul_logb _ g)

/-- A linear error bound using only the word length and alphabet size. -/
theorem word_keyEquivocationBudget_sub_one_le (g : (Fin n → A) → K) :
    entropy cipher.gen + entropy msgDist - n * Real.logb 2 (Fintype.card A) - 1 ≤
      ((cipher.jointKeyCiphertextDist msgDist).toOuterMeasure {z | g z.1 ≠ z.2}).toReal *
        Real.logb 2 (Fintype.card K) :=
  sub_le_iff_le_add'.mpr ((cipher.word_le_keyEquivocation msgDist).trans
    (conditionalEntropy_le_one_add_mul_logb _ g))

end

/-- Below the joint entropy budget every estimate errs with positive probability.
At zero error the binary entropy vanishes, so no extra bit of slack is needed. -/
theorem keyError_pos [Finite K] (g : (Fin n → A) → K)
    (h : n * Real.logb 2 (Fintype.card A) < entropy cipher.gen + entropy msgDist) :
    0 < ((cipher.jointKeyCiphertextDist msgDist).toOuterMeasure {z | g z.1 ≠ z.2}).toReal := by
  let := Fintype.ofFinite K
  refine lt_of_le_of_ne ENNReal.toReal_nonneg fun he => ?_
  have hf := cipher.word_keyEquivocationBudget_le_fano msgDist g
  dsimp only at hf
  rw [← he, Real.binEntropy_zero, zero_div, zero_mul, add_zero] at hf
  exact (sub_pos.mpr h).not_ge hf

end Words

end EncScheme

open Cslib.Probability.PMF

universe u
variable {M K C : Type u} [Fintype K] (enc : K → M → C) (L : Finset M) (c : C)

/-- Keys compatible with a ciphertext and a finite plaintext support, as in
[StinsonPaterson2019], §3.5, pp. 77–78. -/
noncomputable def consistentKeys : Finset K := open Classical in
  Finset.univ.filter fun k => ∃ m ∈ L, enc k m = c

/-- Membership depends only on whether some permitted message encrypts to the observation. -/
@[simp] theorem mem_consistentKeys (k : K) :
    k ∈ consistentKeys enc L c ↔ ∃ m ∈ L, enc k m = c := by
  classical
  simp [consistentKeys]

/-- All compatible keys except the true one. The count is zero for impossible observations. -/
noncomputable def spuriousKeyCount : ℕ := (consistentKeys enc L c).card - 1

/-- Truncated subtraction also covers an empty fiber. -/
@[simp] theorem spuriousKeyCount_eq :
    spuriousKeyCount enc L c = (consistentKeys enc L c).card - 1 := by rfl

/-- The meaningful messages that some key enciphers as `c`. -/
noncomputable def consistentMessages : Finset M := open Classical in
  L.filter fun m => ∃ k, enc k m = c

@[simp] theorem mem_consistentMessages (m : M) :
    m ∈ consistentMessages enc L c ↔ m ∈ L ∧ ∃ k, enc k m = c := by
  classical
  simp [consistentMessages]

/-- All meaningful messages compatible with `c` except the true one: Hellman's `n_m`. -/
noncomputable def spuriousMessageCount : ℕ := (consistentMessages enc L c).card - 1

@[simp] theorem spuriousMessageCount_eq :
    spuriousMessageCount enc L c = (consistentMessages enc L c).card - 1 := by rfl

/-- When each key enciphers injectively, no more messages than keys are compatible with a
cryptogram. -/
theorem card_consistentMessages_le (h : ∀ k, Function.Injective (enc k)) :
    (consistentMessages enc L c).card ≤ (consistentKeys enc L c).card := by
  classical
  have key (m : consistentMessages enc L c) : ∃ k, enc k m.val = c :=
    ((mem_consistentMessages _ _ _ _).1 m.property).2
  let f : consistentMessages enc L c → consistentKeys enc L c := fun m =>
    ⟨Classical.choose (key m), (mem_consistentKeys _ _ _ _).2
      ⟨m.val, ((mem_consistentMessages _ _ _ _).1 m.property).1, Classical.choose_spec (key m)⟩⟩
  have hf : Function.Injective f := by
    intro m m' hmm
    have hk : Classical.choose (key m) = Classical.choose (key m') := congrArg Subtype.val hmm
    apply Subtype.ext
    apply h (Classical.choose (key m))
    rw [Classical.choose_spec (key m)]
    rw [hk, Classical.choose_spec (key m')]
  have := Fintype.card_le_of_injective f hf
  rwa [Fintype.card_coe, Fintype.card_coe] at this

/-- **There are at most as many spurious messages as spurious keys** [Hellman, §I,
p. 290][Hellman1977]. -/
theorem spuriousMessageCount_le (h : ∀ k, Function.Injective (enc k)) :
    spuriousMessageCount enc L c ≤ spuriousKeyCount enc L c := by
  rw [spuriousMessageCount_eq, spuriousKeyCount_eq]
  exact Nat.sub_le_sub_right (card_consistentMessages_le enc L c h) 1

namespace EncScheme

variable [Nonempty K] (dec : K → C → M) (h : ∀ k, Function.LeftInverse (dec k) (enc k))
  (hL : L.Nonempty)

/-- For uniform keys and messages, the number of compatible keys is the ciphertext mass
times the size of the input space. Correctness permits at most one message per key. -/
theorem card_consistentKeys_eq :
    ((consistentKeys enc L c).card : ℝ) =
      (((ofPure (uniformOfFintype K) enc dec h).marginalCiphertextDist
        (uniformOfFinset L hL)) c).toReal * (Fintype.card K * (L.card : ℝ)) := by
  classical
  have law : (ofPure (uniformOfFintype K) enc dec h).marginalCiphertextDist
      (uniformOfFinset L hL) =
      (uniformOfFintype K).bind fun k => (uniformOfFinset L hL).map (enc k) := by
    simp only [marginalCiphertextDist, ciphertextDist_ofPure]
    exact PMF.bind_comm _ _ fun m k => PMF.pure (enc k m)
  have mass (k : K) : (((uniformOfFinset L hL).map (enc k)) c).toReal * L.card =
      if k ∈ consistentKeys enc L c then (1 : ℝ) else 0 := by
    split
    next hk =>
      obtain ⟨m, hm, rfl⟩ := (mem_consistentKeys _ _ _ _).mp hk
      rw [map_apply_of_injective _ (h k).injective, uniformOfFinset_apply_toReal,
        ite_eq_left hm, inv_mul_cancel₀ (by exact_mod_cast hL.card_pos.ne')]
    next hk =>
      have hz : c ∉ ((uniformOfFinset L hL).map (enc k)).support := by
        simpa only [PMF.mem_support_map_iff, mem_support_uniformOfFinset_iff,
          mem_consistentKeys] using hk
      rw [(PMF.apply_eq_zero_iff _ _).mpr hz, ENNReal.toReal_zero, zero_mul]
  rw [law, uniformOfFintype_bind_apply_toReal, ← mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero), Finset.sum_mul]
  simp only [mass]
  simp [consistentKeys]

variable [Fintype C]

/-- Finite counting bound under uniform independent inputs. Weighting by ciphertext
probability gives a second moment, bounded below by Cauchy–Schwarz. -/
theorem le_expected_consistentKeys :
    (Fintype.card K : ℝ) * L.card / Fintype.card C ≤
      ∑ c, (((ofPure (uniformOfFintype K) enc dec h).marginalCiphertextDist
        (uniformOfFinset L hL)) c).toReal * (consistentKeys enc L c).card := by
  let p := (ofPure (uniformOfFintype K) enc dec h).marginalCiphertextDist
    (uniformOfFinset L hL)
  have : Nonempty C := p.support_nonempty.to_subtype.map Subtype.val
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun c => (p c).toReal)
  rw [sum_toReal, one_pow, Finset.card_univ, mul_comm] at hsq
  have hdiv := (div_le_iff₀ (by positivity : 0 < (Fintype.card C : ℝ))).mpr hsq
  calc
    _ = (1 / (Fintype.card C : ℝ)) * (Fintype.card K * (L.card : ℝ)) := by ring
    _ ≤ (∑ c, (p c).toReal ^ 2) * (Fintype.card K * (L.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [card_consistentKeys_eq enc L c dec h hL, sq, mul_assoc]

/-- Expected number of spurious keys for a uniform key on `K` and a uniform message on `L`:
the spurious-key count averaged over the ciphertext law. -/
@[expose] noncomputable def expectedSpuriousKeyCount : ℝ :=
  ∑ c, (((ofPure (uniformOfFintype K) enc dec h).marginalCiphertextDist
    (uniformOfFinset L hL)) c).toReal * spuriousKeyCount enc L c

/-- A non-asymptotic finite-support analogue of the redundancy estimate in
[StinsonPaterson2019], §3.5, Theorem 3.11, p. 79. The message is uniform on `L` and the key
uniform on `K`. It requires neither equal alphabet sizes nor a language entropy rate
approximation. It is Hellman's Theorem 2 [Hellman, Theorem 2, eq. (17), p. 292][Hellman1977]:
there each meaningful message has probability `2^(−RN)` and each key `2^(−H(K))`, so with
`|L| = 2^(RN)`, `|K| = 2^H(K)`, `|C| = 2^(R₀N)` and `D = R₀ − R` the bound reads
`n̄ₖ ≥ 2^(H(K) − ND) − 1`. -/
theorem le_expectedSpuriousKeyCount :
    (Fintype.card K : ℝ) * L.card / Fintype.card C - 1 ≤
      expectedSpuriousKeyCount enc L dec h hL := by
  let p := (ofPure (uniformOfFintype K) enc dec h).marginalCiphertextDist
    (uniformOfFinset L hL)
  refine (sub_le_sub (le_expected_consistentKeys enc L dec h hL) le_rfl).trans ?_
  rw [← sum_toReal p, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  change (p c).toReal * _ - (p c).toReal ≤ (p c).toReal * _
  rw [← mul_sub_one, spuriousKeyCount_eq]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  cases (consistentKeys enc L c).card <;> simp

/-- **Hellman's Theorem 3** [Hellman, Theorem 3, eq. (22), p. 292][Hellman1977]: for a uniform key
on `K` and a uniform message on `L`, the cryptogram has fewer than `m` spurious keys with
probability at most `m |C| / (|K| |L|)`. A cryptogram with `l` compatible keys has probability
`l / (|K| |L|)`, so those with `l ≤ m` carry at most `m / (|K| |L|)` each. In Hellman's notation,
with `|L| = 2^(RN)`, `|K| = 2^H(K)`, `|C| = 2^(R₀N)` and `D = R₀ − R`, this is
`Pr(n_k ≤ m − 1) ≤ m / 2^(H(K) − ND)`. -/
theorem sum_marginal_spuriousKeyCount_lt_le (m : ℕ) :
    ∑ c ∈ Finset.univ.filter (fun c => spuriousKeyCount enc L c < m),
        (((ofPure (uniformOfFintype K) enc dec h).marginalCiphertextDist
          (uniformOfFinset L hL)) c).toReal ≤
      m * Fintype.card C / (Fintype.card K * L.card) := by
  have hKL : (0 : ℝ) < Fintype.card K * L.card := by
    have := hL.card_pos
    positivity
  have hterm : ∀ c ∈ Finset.univ.filter (fun c => spuriousKeyCount enc L c < m),
      (((ofPure (uniformOfFintype K) enc dec h).marginalCiphertextDist
        (uniformOfFinset L hL)) c).toReal ≤ m / (Fintype.card K * L.card) := by
    intro c hc
    rw [Finset.mem_filter, spuriousKeyCount_eq] at hc
    have hle : ((consistentKeys enc L c).card : ℝ) ≤ m := by exact_mod_cast (by omega)
    have heq := card_consistentKeys_eq enc L c dec h hL
    rw [le_div_iff₀ hKL, ← heq]
    exact hle
  calc _ ≤ ∑ _c ∈ Finset.univ.filter (fun c => spuriousKeyCount enc L c < m),
        (m : ℝ) / (Fintype.card K * L.card) := Finset.sum_le_sum hterm
    _ ≤ ∑ _c : C, (m : ℝ) / (Fintype.card K * L.card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Necessary finite-length condition for unicity. At any length with zero expected
spurious keys, including the first such length if it exists, the ciphertext space must
accommodate all key-message pairs. See [StinsonPaterson2019], Definition 3.8, p. 79. -/
theorem card_mul_le_pow_of_unicity {A : Type u} [Fintype A] {n : ℕ}
    (e : K → M → Fin n → A) (d : K → (Fin n → A) → M)
    (hd : ∀ k, Function.LeftInverse (d k) (e k))
    (hz : expectedSpuriousKeyCount e L d hd hL = 0) :
    Fintype.card K * L.card ≤ Fintype.card A ^ n := by
  have bound := le_expectedSpuriousKeyCount e L d hd hL
  rw [hz, sub_nonpos, Fintype.card_fun, Fintype.card_fin] at bound
  have : Nonempty (Fin n → A) :=
    ⟨e (Classical.arbitrary K) (Classical.choose hL)⟩
  have hp : 0 < (Fintype.card A ^ n : ℕ) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_pos (α := Fin n → A)
  exact_mod_cast (div_le_one (by exact_mod_cast hp : (0 : ℝ) < ↑(Fintype.card A ^ n))).mp bound

section Family

variable {P : ℕ → Type u} {A : Type u} [Fintype A]
  (E : ∀ n, K → P n → Fin n → A) (D : ∀ n, K → (Fin n → A) → P n)
  (correct : ∀ n k, Function.LeftInverse (D n k) (E n k))
  (language : ∀ n, Finset (P n)) (hne : ∀ n, (language n).Nonempty)

/-- First length with zero expected spurious keys, or infinity if none exists.
This specializes [StinsonPaterson2019], Definition 3.8, p. 79, to uniform keys and a
uniform plaintext on each finite language. Length zero is included. No monotonicity
or consistency between the laws at different lengths is required. -/
@[expose] noncomputable def unicityDistance : ℕ∞ :=
  ⨅ (n : ℕ) (_ : expectedSpuriousKeyCount (E n) (language n) (D n) (correct n) (hne n) = 0),
    (n : ℕ∞)

/-- Any length with zero expected spurious keys bounds the first such length above. -/
theorem unicityDistance_le {n : ℕ}
    (hz : expectedSpuriousKeyCount (E n) (language n) (D n) (correct n) (hne n) = 0) :
    unicityDistance E D correct language hne ≤ n :=
  iInf₂_le n hz

/-- Lower bounds on the unicity distance are lower bounds on every length with zero expected
spurious keys. -/
theorem le_unicityDistance_iff {N : ℕ∞} :
    N ≤ unicityDistance E D correct language hne ↔
      ∀ n : ℕ, expectedSpuriousKeyCount (E n) (language n) (D n) (correct n) (hne n) = 0 →
        N ≤ n :=
  le_iInf₂_iff

/-- The unicity distance is infinite exactly when no length has zero expected spurious keys. -/
theorem unicityDistance_eq_top_iff :
    unicityDistance E D correct language hne = ⊤ ↔
      ∀ n : ℕ, expectedSpuriousKeyCount (E n) (language n) (D n) (correct n) (hne n) ≠ 0 := by
  simp [unicityDistance, iInf_eq_top]

/-- A finite unicity distance is the first length with zero expected spurious keys. -/
theorem unicityDistance_eq_coe_iff {n : ℕ} :
    unicityDistance E D correct language hne = n ↔
      expectedSpuriousKeyCount (E n) (language n) (D n) (correct n) (hne n) = 0 ∧
        ∀ m < n, expectedSpuriousKeyCount (E m) (language m) (D m) (correct m) (hne m) ≠ 0 := by
  classical
  by_cases hex : ∃ m, expectedSpuriousKeyCount (E m) (language m) (D m) (correct m) (hne m) = 0
  · have hfind : unicityDistance E D correct language hne = (Nat.find hex : ℕ∞) :=
      le_antisymm (unicityDistance_le E D correct language hne (Nat.find_spec hex))
        ((le_unicityDistance_iff E D correct language hne).mpr fun m hm =>
          Nat.cast_le.mpr (Nat.find_min' hex hm))
    rw [hfind, Nat.cast_inj, Nat.find_eq_iff]
  · simp only [not_exists] at hex
    rw [(unicityDistance_eq_top_iff E D correct language hne).mpr hex]
    simpa using fun h => absurd h (hex n)

/-- No length below `N` can give unicity if each has more input pairs than ciphertexts.
Taking `N = ⊤` covers families that never attain unicity. -/
theorem le_unicityDistance {N : ℕ∞}
    (hshort : ∀ n : ℕ, (n : ℕ∞) < N →
      Fintype.card A ^ n < Fintype.card K * (language n).card) :
    N ≤ unicityDistance E D correct language hne :=
  (le_unicityDistance_iff E D correct language hne).mpr fun n hz => le_of_not_gt fun hn =>
    (hshort n hn).not_ge
      (card_mul_le_pow_of_unicity (language n) (hne n) (E n) (D n) (correct n) hz)

end Family

end EncScheme
end Cslib.Crypto.Protocols.PerfectSecrecy
