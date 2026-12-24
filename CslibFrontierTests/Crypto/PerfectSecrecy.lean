/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Affine
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Coincidence
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Combination
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Equivocation
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Hill
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Leakage
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Pure
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.ShannonCiphers
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Vigenere
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad

/-!
# Characterizations of perfect security and Boneh–Shoup §2.1 ciphers: checked instances

Checks for the perfect secrecy characterizations, Shannon ciphers and key equivocation.
* counting criterion (`N_c = 2`, `N_c = 1` on `otp` and additive OTP over `ZMod 6`, failure on
  the identity cipher);
* necessity of both cardinality equalities in Stinson–Paterson Theorem 3.4;
* necessity of full support in Theorem 2.4 (`idCipher` under point-mass vs. uniform message law);
* concrete evaluation and sharpness boundaries for the variable-length one-time pad (`0 < L`
  sharp) and the substitution cipher (`2 ≤ L` and `Nontrivial α` both sharp).
* entropic secrecy and key ambiguity, including randomized encryption, impossible
  observations and the zero and infinite endpoints of unicity distance.
* the one-bit pad as a weighted sum of two fixed substitutions, which attains the upper bound of
  Shannon's Theorem 9.
* Shannon's pure ciphers: the public equations of the pure-cipher vocabulary work from another
  module; the Caesar shifts of `ZMod 3` are a pure system with distinct maps and
  cryptograms of positive probability, so Theorems 4 and 5 apply; and with a map written twice, a
  pure system fails Theorem 5's condition, so distinct maps cannot be dropped.
* the Vigenère cipher: an evaluation of `vigenereWord`; and over `Unit`, with a keyword shorter
  than the message, it is still perfectly secret, so `Nontrivial G` cannot be dropped from
  `vigenereScheme_perfectlySecret_iff`.
* the Vigenère's coincidences: counts at a shift and collisions of `0101`; at a shift the period
  does not divide, a cryptogram can lose the plaintext's coincidences, so
  `coincidencesAt_vigenereWord_of_dvd` needs `p ∣ s`; the count over all keys of period 2 on
  `ZMod 2`; and under the uniform distribution `M_g` reaches the collision probability at every
  shift, so the equality case of `sum_iid_mul_mutualIndex_eq_iff` can hold at a wrong shift.
* the affine cipher: an evaluation of `affine` over `ZMod 26`, and the key `(3, 5)` recovered from
  two letters by `affineSolve`.
* the Hill cipher: Stinson–Paterson's Example 2.5, `july` enciphered as `DELW`; and with blocks of
  no letters it is perfectly secret, so `0 < m` cannot be dropped from
  `hillScheme_not_perfectlySecret`.
* what the classical ciphers leak: evaluations of `periodDiff`, `pattern` and `letterCounts`;
  the Permutation Cipher over a one-letter alphabet leaks nothing; and
  the Caesar cipher on uniform words of three letters over `ZMod 2` leaks exactly two bits, so the
  Vigenère bound `(L - p) log₂ |G|` is reached and is not zero.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PerfectSecrecy

open Cslib Cslib.Probability.PMF Cslib.Crypto.Protocols.PerfectSecrecy

/-! ### The counting criterion and the identity cipher -/

/-- A cipher with `N_c = 2`: the key is two bits and only the first is used, so for each message
two keys give each ciphertext. -/
example : (EncScheme.ofPure (uniformOfFintype (Bool × Bool))
    (fun k (m : Bool) => xor k.1 m) (fun k c => xor k.1 c)
    (fun k m => by cases k.1 <;> cases m <;> rfl)).CiphertextIndist :=
  (EncScheme.ciphertextIndist_ofPure_uniformOfFintype_iff _ _ _).mpr fun c => ⟨2, fun m => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; revert m c; decide⟩

/-- The one-time pad `otp` through the criterion `N_c = 1`, with the key `c ⊕ m`. -/
example (l : ℕ) : (otp l).CiphertextIndist :=
  EncScheme.ciphertextIndist_ofPure_uniformOfFintype_of_existsUnique _ _ _ fun m c =>
    ⟨c ^^^ m, by simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero],
      fun k (hk : k ^^^ m = c) => by
        subst hk; simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]⟩

/-- The identity cipher on one bit, with a single key. -/
private noncomputable def idCipher : EncScheme Bool Unit Bool :=
  .ofPure (uniformOfFintype Unit) (fun _ m => m) (fun _ c => c) fun _ _ => rfl

private theorem idCipher_ciphertextDist (m : Bool) : idCipher.ciphertextDist m = PMF.pure m :=
  (EncScheme.ciphertextDist_ofPure ..).trans (PMF.map_const _ m)

private theorem not_ciphertextIndist_idCipher : ¬ idCipher.CiphertextIndist := fun h => by
  simpa [idCipher_ciphertextDist] using DFunLike.congr_fun (h false true) false

/-- The counting criterion rejects `idCipher`: `true` encrypts to `true` under one key and `false`
under none. -/
example : ¬ idCipher.CiphertextIndist := by
  rw [idCipher, EncScheme.ciphertextIndist_ofPure_uniformOfFintype_iff]
  rintro h
  obtain ⟨N, hN⟩ := h true
  have h₁ := hN true
  have h₂ := hN false
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h₁ h₂
  exact absurd (h₁.trans h₂.symm) (by decide)

/-- Theorem 2.3 contrapositively: `{true}` separates `true` from `false` under `idCipher`. -/
example : ¬ idCipher.CiphertextIndist := fun h => by
  have := (EncScheme.ciphertextIndist_iff_forall_toOuterMeasure _).mp h {true} true false
  simp [idCipher_ciphertextDist] at this

/-! ### Cardinalities in Stinson–Paterson Theorem 3.4 -/

/-- With `|K| = 4 > |C| = |M| = 2`, a key bit that encryption ignores can be constant: the scheme
is perfectly secret and its key is not uniform, so `|K| = |C|` cannot be dropped. -/
example : ∃ gen : PMF (Bool × Bool), gen ≠ uniformOfFintype (Bool × Bool) ∧
    (EncScheme.ofPure gen (fun k (m : Bool) => xor k.1 m) (fun k c => xor k.1 c)
      (fun k m => by cases k.1 <;> cases m <;> rfl)).PerfectlySecret := by
  refine ⟨(uniformOfFintype Bool).map (·, false), fun h => ?_,
    (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun m₀ m₁ => ?_⟩
  · have := (PMF.mem_support_iff _ _).mpr (h ▸ by simp :
      (uniformOfFintype Bool).map (·, false) (true, true) ≠ 0)
    simp at this
  · have hpad := (EncScheme.perfectlySecret_ofPure_iff_of_card_eq (M := Bool) (C := Bool) rfl rfl
      (uniformOfFintype Bool) xor xor (by decide)).mpr
        ⟨rfl, by simp only [ExistsUnique]; decide⟩
    simpa [EncScheme.ciphertextDist_ofPure, PMF.map_comp, Function.comp_def] using
      (EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hpad m₀ m₁

/-- With `|M| = 1 < |K| = |C| = 2`, every key law is perfectly secret, so `|M| = |C|` cannot be
dropped. -/
example (gen : PMF Bool) : (EncScheme.ofPure gen (fun k (_ : Unit) => k) (fun _ _ => ())
    (fun _ _ => rfl)).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun _ _ => rfl

/-! ### Full support in Theorem 2.4 -/

/-- Under the point-mass message law at `false`, message and ciphertext of `idCipher` are
independent even though `idCipher` is not perfectly secure: full support cannot be dropped. -/
example (m c : Bool) : idCipher.jointDist (PMF.pure false) (m, c) =
    PMF.pure false m * idCipher.marginalCiphertextDist (PMF.pure false) c := by
  have hmarg : idCipher.marginalCiphertextDist (PMF.pure false) = PMF.pure false :=
    (PMF.pure_bind false idCipher.ciphertextDist).trans (idCipher_ciphertextDist false)
  rw [EncScheme.jointDist_eq, hmarg, idCipher_ciphertextDist]
  cases m <;> cases c <;> simp

/-- Under the uniform message law on `Bool` (full support), message and ciphertext of `idCipher`
are dependent. -/
example : ¬ ∀ m c, idCipher.jointDist (uniformOfFintype Bool) (m, c) =
    uniformOfFintype Bool m * idCipher.marginalCiphertextDist (uniformOfFintype Bool) c :=
  mt (EncScheme.ciphertextIndist_iff_jointDist_eq_mul _ _ fun m => by simp).mpr
    not_ciphertextIndist_idCipher

/-! ### Boneh–Shoup §2.1 example ciphers and sharpness boundaries -/

/-- Over `ZMod 6` every ciphertext of `additiveOTP` has probability `1/6`, and `N_c = 1` holds. -/
example (m c : ZMod 6) :
    (additiveOTP (ZMod 6)).ciphertextDist m c = 1 / 6 ∧
      (additiveOTP (ZMod 6)).CiphertextIndist :=
  ⟨by rw [additiveOTP_ciphertextDist_eq_uniform, uniformOfFintype_apply, ZMod.card, one_div,
        Nat.cast_ofNat],
    EncScheme.ciphertextIndist_ofPure_uniformOfFintype_of_existsUnique _ _ _ fun m' c' =>
      ⟨-m' + c', by simp, fun k hk => by rw [← hk]; simp⟩⟩

/-- Key `101`, word `11`: `varXor` encrypts to `01` and decrypts back to `11`. -/
example : (varXor 3 ![true, false, true] ⟨[true, true], by simp⟩).val = [false, true] ∧
    varXor 3 ![true, false, true] ⟨[false, true], by simp⟩ = ⟨[true, true], by simp⟩ := by
  have h : (⟨[false, true], by simp⟩ : {w : List Bool // w.length ≤ 3}) =
      varXor 3 ![true, false, true] ⟨[true, true], by simp⟩ :=
    Subtype.ext (by rw [coe_varXor]; decide)
  exact ⟨by rw [coe_varXor]; decide, by rw [h, varXor_varXor]⟩

/-- For `L ≥ 1`, a 1-bit ciphertext has probability `1/2` under a 1-bit message; with `L = 0`
key bits the cipher is perfectly secure (`0 < L` cannot be dropped). -/
example (L : ℕ) (hL : 1 ≤ L) (b c : Bool) :
    (variableLengthOTP L).ciphertextDist ⟨[b], by simpa using hL⟩ ⟨[c], by simpa using hL⟩ =
        1 / 2 ∧
      (variableLengthOTP 0).CiphertextIndist := by
  refine ⟨?_, (variableLengthOTP_ciphertextIndist_iff 0).mpr rfl⟩
  rw [← map_apply_of_injective _ Subtype.val_injective, variableLengthOTP_ciphertextDist_map_val,
    List.length_singleton, BitString.uniformList_succ, BitString.uniformList_zero]
  simp only [PMF.pure_map]
  change ((uniformOfFintype Bool).bind (PMF.pure ∘ fun bit => [bit])) [c] = 1 / 2
  rw [PMF.bind_pure_comp, map_apply_of_injective _ (fun _ _ h => List.singleton_injective h),
    uniformOfFintype_apply, Fintype.card_bool, one_div, Nat.cast_ofNat]

/-- Substitution cipher: `00` never encrypts to `01` on `Fin 2`, while length `1` (`Bool`) and a
1-letter alphabet (`Unit`) are perfectly secure (`2 ≤ L` and `Nontrivial α` cannot be dropped). -/
example : (substitutionCipher (Fin 2) 2).ciphertextDist (fun _ => 0) ![0, 1] = 0 ∧
    (substitutionCipher Bool 1).CiphertextIndist ∧
    (substitutionCipher Unit 2).CiphertextIndist := by
  refine ⟨?_, ?_, fun m₀ m₁ => by rw [Subsingleton.elim m₀ m₁]⟩
  · rw [PMF.apply_eq_zero_iff]
    intro hc
    have := (substitutionCipher_apply_eq_iff hc 0 1).mpr rfl
    simp at this
  · refine (EncScheme.ciphertextIndist_ofPure_uniformOfFintype_iff _ _ _).mpr fun c =>
      ⟨1, fun m => ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; revert m c; decide

/-! ### Entropy and finite ambiguity -/

/-- All priors work for the additive pad. -/
example (p : PMF (ZMod 6)) : mutualInfo ((additiveOTP (ZMod 6)).jointDist p) = 0 :=
  (EncScheme.perfectlySecret_iff_mutualInfo_eq_zero _).mp (additiveOTP_perfectlySecret _) p

/-- A two-letter substitution cipher fails the all-priors criterion. -/
example : ¬ ∀ p, mutualInfo ((substitutionCipher Bool 2).jointDist p) = 0 :=
  mt (EncScheme.perfectlySecret_iff_mutualInfo_eq_zero _).mpr
    (not_perfectlySecret_substitutionCipher (by decide))

/-- One random key bit is completely unused. Even the message-ciphertext pair leaves
one bit of key uncertainty, which cannot be added again to the deterministic identity. -/
example :
    let s := EncScheme.ofPure (uniformOfFintype Bool) (fun _ (m : Unit) => m)
      (fun _ c => c) (fun _ _ => rfl)
    let j := s.jointKeyCiphertextDist (PMF.pure ())
    conditionalEntropy j = 1 ∧
      conditionalEntropy (j.map fun z => ((s.dec z.2 z.1, z.1), z.2)) = 1 := by
  intro s j
  have h := s.keyEquivocation_eq_add (PMF.pure ())
  have hmsg : conditionalEntropy ((s.jointDist (PMF.pure ())).map Prod.swap) = 0 := by
    unfold conditionalEntropy
    rw [entropy_eq_zero_of_subsingleton_support _ Set.subsingleton_of_subsingleton,
      entropy_eq_zero_of_subsingleton_support _ Set.subsingleton_of_subsingleton, sub_zero]
  have hj : conditionalEntropy j = 1 := by
    unfold j s
    rw [EncScheme.keyEquivocation_ofPure, entropy_uniform, Fintype.card_bool, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num), entropy_pure,
      entropy_eq_zero_of_subsingleton_support _ Set.subsingleton_of_subsingleton]
    ring
  rw [hmsg, zero_add] at h
  exact ⟨hj, h.symm.trans hj⟩

/-- Encryption can append an independent coin. With a constant message and key the
randomized lower bound is strictly below the actual key equivocation. -/
example :
    let s : EncScheme Unit Unit Bool :=
      ⟨PMF.pure (), fun _ _ => uniformOfFintype Bool, fun _ _ => (), fun _ _ _ _ _ => rfl⟩
    let p := PMF.pure ()
    entropy s.gen + entropy p - entropy (s.marginalCiphertextDist p) <
      conditionalEntropy (s.jointKeyCiphertextDist p) := by
  intro s p
  have hc : s.marginalCiphertextDist p = uniformOfFintype Bool := by
    change p.bind (fun _ => s.gen.bind fun _ => uniformOfFintype Bool) = _
    rw [PMF.bind_const, PMF.bind_const]
  refine lt_of_lt_of_le ?_ (conditionalEntropy_nonneg _)
  rw [hc, entropy_uniform, Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  change entropy (PMF.pure ()) + entropy (PMF.pure ()) - 1 < 0
  norm_num

/-- A zero-length word leaves positive error even at the one-bit boundary. -/
example (g : (Fin 0 → Bool) → Equiv.Perm Bool) :
    0 < (((substitutionCipher Bool 0).jointKeyCiphertextDist
      (PMF.pure fun _ => false)).toOuterMeasure {z | g z.1 ≠ z.2}).toReal := by
  apply EncScheme.keyError_pos
  simp only [substitutionCipher, EncScheme.ofPure, entropy_uniform, entropy_pure,
    Fintype.card_perm, Fintype.card_bool]
  norm_num [Real.logb_self_eq_one, Nat.factorial]

/-- With two keys and a constant plaintext, an impossible ciphertext has no extra
keys, while the supported one has exactly one. -/
example : spuriousKeyCount (fun (_ : Bool) (m : Bool) => m) {false} true = 0 ∧
    spuriousKeyCount (fun (_ : Bool) (m : Bool) => m) {false} false = 1 := by
  have he (c : Bool) : consistentKeys (fun (_ : Bool) (m : Bool) => m) {false} c =
      if c then ∅ else Finset.univ := by
    ext k
    cases c <;> simp
  simp [spuriousKeyCount_eq, he]

/-- The finite bound is positive for the same unused bit under full message support. -/
example :
    1 ≤ EncScheme.expectedSpuriousKeyCount (fun (_ : Bool) (m : Bool) => m) Finset.univ
      (fun _ c => c) (fun _ _ => rfl) Finset.univ_nonempty := by
  have h := EncScheme.le_expectedSpuriousKeyCount (fun (_ : Bool) (m : Bool) => m)
    Finset.univ (fun _ c => c) (fun _ _ => rfl) Finset.univ_nonempty
  norm_num only [Finset.card_univ, Fintype.card_bool] at h
  exact h

/-- Hellman's Theorem 3 with `m = 0` is trivial, and with the identity key on one bit the
cryptogram has no spurious key: `m = 1` gives the whole mass, at most `1 · 2 / (1 · 2)`. -/
example :
    ∑ c ∈ Finset.univ.filter (fun c => spuriousKeyCount (fun (_ : Unit) (m : Bool) => m)
        Finset.univ c < 1),
      (((EncScheme.ofPure (Cslib.Probability.PMF.uniformOfFintype Unit)
        (fun (_ : Unit) (m : Bool) => m) (fun _ c => c) (fun _ _ => rfl)).marginalCiphertextDist
          (Cslib.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)) c).toReal ≤
      1 := by
  have h := EncScheme.sum_marginal_spuriousKeyCount_lt_le (fun (_ : Unit) (m : Bool) => m)
    Finset.univ (fun _ c => c) (fun _ _ => rfl) Finset.univ_nonempty 1
  norm_num only [Finset.card_univ, Fintype.card_bool, Fintype.card_unit] at h
  exact h

/-- With the identity cipher on one bit, no message is spurious. -/
example : spuriousMessageCount (fun (_ : Unit) (m : Bool) => m) Finset.univ false = 0 := by
  have := spuriousMessageCount_le (fun (_ : Unit) (m : Bool) => m) Finset.univ false
    fun _ => Function.injective_id
  have hk : spuriousKeyCount (fun (_ : Unit) (m : Bool) => m) Finset.univ false = 0 := by
    rw [spuriousKeyCount_eq]
    have : (consistentKeys (fun (_ : Unit) (m : Bool) => m) Finset.univ false).card ≤ 1 :=
      Finset.card_le_univ _ |>.trans (by simp)
    omega
  omega

/-- Two keys and a singleton alphabet give no finite unicity distance. -/
example :
    EncScheme.unicityDistance (P := fun _ => Unit) (A := Unit)
      (fun _ (_ : Bool) _ _ => ()) (fun _ _ _ => ()) (fun _ _ _ => rfl)
      (fun _ => {()}) (fun _ => Finset.singleton_nonempty _) = ⊤ := by
  apply top_unique
  apply EncScheme.le_unicityDistance
  intro n _
  simp

/-- With just one key, even length zero has no extra keys. -/
example :
    EncScheme.unicityDistance (P := fun _ => Unit) (A := Unit)
      (fun _ (_ : Unit) _ _ => ()) (fun _ _ _ => ()) (fun _ _ _ => rfl)
      (fun _ => {()}) (fun _ => Finset.singleton_nonempty _) = 0 := by
  refine le_antisymm ?_ bot_le
  refine EncScheme.unicityDistance_le (n := 0) _ _ _ _ _ ?_
  refine Finset.sum_eq_zero fun c _ => ?_
  have hcard := Finset.card_le_univ (consistentKeys (fun (_ : Unit) (_ : Unit) (_ : Fin 0) =>
    ()) {()} c)
  rw [spuriousKeyCount_eq, Nat.sub_eq_zero_of_le (by simpa using hcard), Nat.cast_zero, mul_zero]

/-! ### Weighted sums -/

/-- The fair weighted sum of the two fixed substitutions on one bit is the one-time pad. Each
substitution alone has no message equivocation and the sum has one bit, the entropy of the choice,
so the term `H(p)` in the upper bound of Shannon's Theorem 9 cannot be dropped. -/
example :
    let S (i : Bool) := EncScheme.ofPure (PMF.pure ()) (fun _ m => xor i m) (fun _ c => xor i c)
      (fun _ m => by simp)
    let p := uniformOfFintype Bool
    (∀ i, conditionalEntropy (((S i).jointDist p).map Prod.swap) = 0) ∧
      conditionalEntropy (((EncScheme.weightedSum p S).jointDist p).map Prod.swap) = 1 := by
  intro S p
  have hp : entropy p = 1 := by
    rw [entropy_uniform, Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  have hS (i m : Bool) : (S i).ciphertextDist m = PMF.pure (xor i m) :=
    (EncScheme.ciphertextDist_ofPure ..).trans (PMF.pure_map _ _)
  refine ⟨fun i => ?_, ?_⟩
  · have hj : ((S i).jointDist p).map Prod.swap = p.map fun m => (xor i m, m) := by
      change (p.bind fun m => ((S i).ciphertextDist m).map (m, ·)).map Prod.swap = _
      simp only [hS, PMF.pure_map, PMF.map_bind]
      exact PMF.bind_pure_comp _ _
    rw [hj, conditionalEntropy, PMF.map_comp, entropy_map_of_injective, entropy_map_of_injective,
      sub_self]
    · exact fun a b h => by simpa using h
    · exact fun a b h => congrArg Prod.snd h
  · have hc (m : Bool) : (EncScheme.weightedSum p S).ciphertextDist m = p := by
      rw [EncScheme.ciphertextDist_weightedSum]
      simp only [hS]
      ext c
      rw [PMF.bind_apply, tsum_bool]
      cases c <;> cases m <;> simp [p]
    have hj : ((EncScheme.weightedSum p S).jointDist p).map Prod.swap =
        p.bind fun c => p.map (c, ·) := by
      change (p.bind fun m => ((EncScheme.weightedSum p S).ciphertextDist m).map (m, ·)).map
        Prod.swap = _
      simp only [hc, PMF.map_bind, PMF.map_comp]
      exact PMF.bind_comm _ _ _
    rw [hj, conditionalEntropy_bind_pair, ← Finset.sum_mul, sum_toReal, one_mul, hp]

/-! ### Shannon's pure ciphers -/

/-- The Caesar shifts of `ZMod 3`. -/
private abbrev caesar3 (k : ZMod 3) : Equiv.Perm (ZMod 3) := Equiv.addRight k

/-- The Caesar shifts of `ZMod 3` under a uniform key are a pure system with distinct maps. -/
example : IsPureSystem (uniformOfFintype (ZMod 3)) caesar3 ∧ Function.Injective caesar3 :=
  ⟨⟨rfl, isPure_of_closed (by decide) (by decide)⟩, by decide⟩

/-- The public equations of `IsPure`, `encDec`, `prodSystem` and `cryptogramClass` can be used
from another module. -/
example (i j : ZMod 3) (m : ZMod 3) :
    IsPure caesar3 ∧ encDec caesar3 i j m = m + i - j ∧
      prodSystem caesar3 caesar3 (i, j) m = m + i + j ∧ caesar3 i m ∈ cryptogramClass caesar3 m :=
  ⟨isPure_iff.2 fun i j k => ⟨k - j + i, by ext x; simp; ring⟩, by simp; ring, by simp,
    mem_cryptogramClass.2 ⟨i, rfl⟩⟩

/-- Theorem 4 is not vacuous: every Caesar cryptogram of a message has positive probability when
that message is sent. -/
example (i m : ZMod 3) : caesar3 i m ∈
    ((EncScheme.ofEquiv (uniformOfFintype (ZMod 3)) caesar3).marginalCiphertextDist
      (PMF.pure m)).support := by
  change caesar3 i m ∈ ((PMF.pure m).bind fun m =>
    (EncScheme.ofEquiv (uniformOfFintype (ZMod 3)) caesar3).ciphertextDist m).support
  rw [PMF.pure_bind, EncScheme.ciphertextDist_ofEquiv, PMF.mem_support_map_iff]
  exact ⟨i, mem_support_uniformOfFintype i, rfl⟩

/-- Distinct maps are needed in Theorem 5. With keys `0`, `1`, `2`, the identity written for `0`
and `1` and the swap for `2`, the system is pure, but `T₂ T₀⁻¹` moves the identity's probability
`2/3` to the swap. -/
example : ∃ T : Fin 3 → Equiv.Perm Bool, IsPureSystem (uniformOfFintype (Fin 3)) T ∧
    ¬∀ i j, ((uniformOfFintype (Fin 3)).map T).map (fun e => e.trans ((T j).symm.trans (T i))) =
      (uniformOfFintype (Fin 3)).map T := by
  refine ⟨fun k => if k = 2 then Equiv.swap true false else 1,
    ⟨rfl, isPure_of_closed (by decide) (by decide)⟩, fun h => ?_⟩
  have h1 := congrArg (fun p : PMF (Equiv.Perm Bool) => p (Equiv.swap true false)) (h 2 0)
  simp only [PMF.map_comp, uniformOfFintype_map_apply, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_fin, Nat.cast_ofNat] at h1
  have h3 : (3 : ENNReal) ≠ 0 := by norm_num
  rw [ENNReal.div_eq_div_iff h3 (by norm_num) h3 (by norm_num)] at h1
  norm_cast at h1

/-- The Caesar shifts of `ZMod 3` have a single residue class, so by
`EncScheme.mutualInfo_jointDist_ofEquiv_le` the ciphertext carries no information about the
message, whatever the prior. -/
example (msgDist : PMF (ZMod 3)) :
    mutualInfo ((EncScheme.ofEquiv (uniformOfFintype (ZMod 3)) caesar3).jointDist msgDist) = 0 := by
  have hT : IsPure caesar3 := isPure_iff.2 fun i j k => ⟨k - j + i, by ext x; simp; ring⟩
  have hone : Nat.card (MulAction.orbitRel.Quotient (messageGroup hT) (ZMod 3)) = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Quotient.inductionOn₂ a b fun m m' =>
      Quotient.sound ⟨⟨encDec caesar3 (m - m') 0, (mem_messageGroup hT).2 ⟨_, _, rfl⟩⟩, ?_⟩⟩,
      ⟨Quotient.mk _ 0⟩⟩
    change encDec caesar3 (m - m') 0 m' = m
    rw [encDec_apply]
    simp only [caesar3, Equiv.coe_addRight, Equiv.addRight_symm]
    ring
  refine le_antisymm ?_ (mutualInfo_nonneg _)
  simpa [hone] using EncScheme.mutualInfo_jointDist_ofEquiv_le hT (by decide) msgDist

/-- `cryptogramClass_eq_or_disjoint` takes its second branch: under the identity cipher on `Bool`
the two cryptogram classes are disjoint. -/
example : Disjoint (cryptogramClass (fun _ : Unit => Equiv.refl Bool) false)
    (cryptogramClass (fun _ : Unit => Equiv.refl Bool) true) := by
  refine ((cryptogramClass_eq_or_disjoint (T := fun _ : Unit => Equiv.refl Bool)
    (isPure_iff.2 fun _ _ _ => ⟨(), by ext x; simp⟩) false true).resolve_left fun h => ?_)
  have := h ▸ mem_cryptogramClass.2 ⟨(), rfl⟩
  simp [mem_cryptogramClass] at this

/-- The nonzero-leakage regime: the identity cipher on `Bool` has two residue classes, one per
message, so by `EncScheme.conditionalEntropy_jointDist_swap_ofEquiv` the ciphertext leaves no
uncertainty about the message, whatever the prior. -/
example (msgDist : PMF Bool) : conditionalEntropy
    (((EncScheme.ofEquiv (uniformOfFintype Unit) fun _ => Equiv.refl Bool).jointDist
      msgDist).map Prod.swap) = 0 := by
  have hT : IsPure (fun _ : Unit => Equiv.refl Bool) :=
    isPure_iff.2 fun _ _ _ => ⟨(), by ext x; simp⟩
  rw [EncScheme.conditionalEntropy_jointDist_swap_ofEquiv hT (fun _ _ _ => rfl),
    entropy_map_of_injective _ fun m m' h => ?_, sub_self]
  obtain ⟨⟨g, hg⟩, rfl⟩ := Quotient.exact h.symm
  obtain ⟨i, j, rfl⟩ := (mem_messageGroup hT).1 hg
  simp

/-! ### The Vigenère cipher -/

/-- The keyword `1 2` over `ZMod 3` on the all-zero message of three letters gives `1 2 1`: the
keyword repeats from position `2`. -/
example : vigenereWord (ZMod 3) 3 2 ![1, 2] 0 = ![1, 2, 1] := by decide

/-- Over `Unit` there is only one message, so the Vigenère cipher with a keyword of one letter on
two-letter messages is perfectly secret although `2 > 1`: `Nontrivial G` cannot be dropped. -/
example : (vigenereScheme Unit 2 1).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  intro m₀ m₁
  rw [Subsingleton.elim m₀ m₁]

/-! ### Coincidences of the Vigenère cipher -/

/-- `0101` against itself shifted by two agrees in both columns, and shifted by one in none. -/
example : coincidencesAt 2 (![0, 1, 0, 1] : Fin 4 → ZMod 3) = 2 ∧
    coincidencesAt 1 (![0, 1, 0, 1] : Fin 4 → ZMod 3) = 0 := by
  decide

/-- Its collisions are its coincidences over the shifts 1, 2 and 3: `2 + 0 + 0`. -/
example : collisionCount (![0, 1, 0, 1] : Fin 4 → ZMod 3) = 2 := by
  decide

/-- Under the key `(0, 1)` the message `000` becomes `010`, with no coincidence at the shift 1
against the message's two: at a shift the period does not divide, the plaintext's coincidences
are not kept, so `coincidencesAt_vigenereWord_of_dvd` needs `p ∣ s`. -/
example : coincidencesAt 1 (vigenereWord (ZMod 2) 3 2 ![0, 1] 0) = 0 ∧
    coincidencesAt 1 (0 : Fin 3 → ZMod 2) = 2 := by
  decide

/-- Over the four keys of period 2 on `ZMod 2`, the message `000` has `(3 − 1) · 2 = 4`
coincidences at the shift 1, as `sum_coincidencesAt_vigenereWord` says. -/
example : ∑ k : Fin 2 → ZMod 2, coincidencesAt 1 (vigenereWord (ZMod 2) 3 2 k 0) = 4 := by
  decide

/-- Under the uniform distribution on `ZMod 3` every shift `g` reaches the collision probability,
so `M_g` can reach it at a wrong shift when `μ` has that symmetry. -/
example (k g : ZMod 3) :
    ∑ x, (iid (uniformOfFintype (ZMod 3)) 2 x).toReal *
        mutualIndex (uniformOfFintype (ZMod 3)) (fun i => x i + k) g =
      collisionProbability (uniformOfFintype (ZMod 3)) :=
  (sum_iid_mul_mutualIndex_eq_iff _ two_pos k g).2 fun a => by
    simp only [uniformOfFintype_apply]

/-! ### Involutory Hill keys by determinant -/

/-- `!![1, 1; 0, 25]` has determinant `-1` and trace `0` over `ZMod 26`, so it is its own inverse,
as `mul_self_eq_one_iff_trace_eq_zero` says. -/
example : (!![1, 1; 0, 25] : Matrix (Fin 2) (Fin 2) (ZMod 26)) *
    !![1, 1; 0, 25] = 1 := by
  decide

/-- The trace condition is needed: `!![0, 1; 1, 1]` has determinant `-1` and trace `1`, and its
square is not `1`. -/
example : (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 26)) * !![0, 1; 1, 1] ≠ 1 := by
  decide

/-- `!![12, 13; 13, 12]` is one of Sinkov's seven involutory keys of determinant `1`. -/
example : (!![12, 13; 13, 12] : Matrix (Fin 2) (Fin 2) (ZMod 26)) ∈ involutoryDetOne :=
  (mul_self_eq_one_and_det_eq_one_iff _).1 ⟨by decide, by rw [Matrix.det_fin_two_of]; decide⟩

/-! ### Coincidences at a cyclic shift -/

/-- `0011` turned by two against itself agrees nowhere, and by one in two places (positions 0 and
2): with the turn `0` (four) and the turn `3` (two) the total over all turns is
`crossCollisionCount = 2² + 2² = 8`, Bauer's Kappa-Chi. -/
example : cyclicCoincidencesAt 2 (![0, 0, 1, 1] : Fin 4 → ZMod 2) ![0, 0, 1, 1] = 0 ∧
    cyclicCoincidencesAt 1 (![0, 0, 1, 1] : Fin 4 → ZMod 2) ![0, 0, 1, 1] = 2 ∧
    ∑ r, cyclicCoincidencesAt r (![0, 0, 1, 1] : Fin 4 → ZMod 2) ![0, 0, 1, 1] = 8 := by
  decide

/-- At the turns `1, 2, 3` the same word has `2 + 0 + 2 = 4` coincidences, twice its two
collisions, Bauer's Kappa-Phi. -/
example : collisionCount (![0, 0, 1, 1] : Fin 4 → ZMod 2) = 2 ∧
    ∑ r ∈ Finset.univ.erase 0, cyclicCoincidencesAt r (![0, 0, 1, 1] : Fin 4 → ZMod 2)
      ![0, 0, 1, 1] = 4 := by
  decide

/-- The collision probability of the uniform distribution on two points is `1/2`, computed from
the definition. -/
example : collisionProbability (uniformOfFintype (ZMod 2)) = 1 / 2 := by
  rw [collisionProbability_eq_sum]
  simp only [uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num

/-- A point mass on two points is not uniform: its collision probability is `1`, while the
uniform distribution's is `1/2`. -/
example : _root_.PMF.pure (0 : ZMod 2) ≠ uniformOfFintype (ZMod 2) := by
  intro h
  have h1 := (collisionProbability_eq_one_iff (_root_.PMF.pure (0 : ZMod 2))).2 ⟨0, rfl⟩
  rw [(collisionProbability_eq_inv_card_iff _).2 h, ZMod.card] at h1
  norm_num at h1

/-- Of the `2! · 2! = 4` keys of two alphabets on two letters, the two that send `0` in the
first column and `0` in the second to the same letter. -/
example : (Finset.univ.filter fun k : Fin 2 → Equiv.Perm (Fin 2) => k 0 0 = k 1 0).card = 2 := by
  have h := card_mul_card_apply_eq_apply (p := 2) (c := 0) (c' := 1) (by decide) (0 : Fin 2) 0
  simp only [Fintype.card_fin, Fintype.card_pi, Fintype.card_perm, Finset.prod_const,
    Finset.card_univ, Nat.factorial_two] at h
  omega

/-- A uniform distribution on two points is not a point mass: its collision probability is not
`1`. -/
example : ¬∃ a, uniformOfFintype (ZMod 2) = _root_.PMF.pure a := by
  rw [← collisionProbability_eq_one_iff, collisionProbability_uniform, ZMod.card]
  norm_num

/-! ### The affine cipher -/

/-- The key `(3, 5)` over `ZMod 26` takes `7` to `3 · 7 + 5 = 26 = 0`. -/
example : affine (ZMod.unitOfCoprime 3 (by decide) : (ZMod 26)ˣ) 5 7 = 0 := by decide

/-- The key `(3, 5)` takes `3` to `14` and `0` to `5`; the difference `3 − 0 = 3` is a unit
(`3 · 9 = 27 = 1`), so the attack gives the key back. -/
example : affineSolve (3 : ZMod 26) 14 5 (ZMod.unitOfCoprime 3 (by decide)) = (3, 5) := by
  decide +kernel

/-! ### The Hill cipher -/

/-- The key of [StinsonPaterson2019], Example 2.5 (p. 29): `K = [[11, 8], [3, 7]]` over `ℤ₂₆`, with
inverse `[[7, 18], [23, 11]]`. -/
private def exampleKey : GL (Fin 2) (ZMod 26) where
  val := !![11, 8; 3, 7]
  inv := !![7, 18; 23, 11]
  val_inv := by decide
  inv_val := by decide

/-- `ju = (9, 20)` is enciphered as `DE = (3, 4)` ([StinsonPaterson2019], Example 2.5). -/
example : hillPerm exampleKey ![9, 20] = ![3, 4] := by decide

/-- `ly = (11, 24)` is enciphered as `LW = (11, 22)` ([StinsonPaterson2019], Example 2.5). -/
example : hillPerm exampleKey ![11, 24] = ![11, 22] := by decide

/-- With blocks of no letters there is only one message, so the Hill cipher is perfectly secret:
`0 < m` cannot be dropped from `hillScheme_not_perfectlySecret`. -/
example : (hillScheme (ZMod 2) 0).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  intro m₀ m₁
  rw [Subsingleton.elim m₀ m₁]

/-! ### What the classical ciphers leak -/

/-- The differences one step apart of `0 1 0` over `ZMod 3` are `1 − 0 = 1` and `0 − 1 = 2`. -/
example : periodDiff (G := ZMod 3) (L := 3) 1 ![0, 1, 0] = ![1, 2] := by decide

/-- In `0 1 0` the first and last positions carry the same letter, the first two do not. -/
example : pattern (L := 3) ![(0 : Fin 2), 1, 0] 0 2 = true ∧
    pattern (L := 3) ![(0 : Fin 2), 1, 0] 0 1 = false := by decide

/-- `true false true` has the letter `true` twice and `false` once. -/
example : (letterCounts (L := 3) ![true, false, true] true : ℕ) = 2 ∧
    (letterCounts (L := 3) ![true, false, true] false : ℕ) = 1 := by decide

/-- Over a one-letter alphabet every word has the same letter counts, so the Permutation Cipher
leaks nothing, whatever the prior. -/
example (msgDist : PMF (Fin 3 → Unit)) :
    mutualInfo ((transpositionScheme Unit 3).jointDist msgDist) = 0 := by
  refine le_antisymm ((transpositionScheme_mutualInfo_le_card msgDist).trans_eq ?_)
    (mutualInfo_nonneg _)
  rw [show (Finset.univ.image (letterCounts (α := Unit) (L := 3))).card = 1 by decide,
    Nat.cast_one, Real.logb_one]

/-- The Caesar cipher on uniformly random words of three letters over `ZMod 2` leaks exactly the
two differences between consecutive letters, two bits: the leakage is not zero. -/
example : mutualInfo ((vigenereScheme (ZMod 2) 3 1).jointDist
    (uniformOfFintype (Fin 3 → ZMod 2))) = 2 := by
  rw [caesar_mutualInfo_uniform, ZMod.card]
  norm_num

/-- `true false true` has one letter that occurs once and one that occurs twice, and none absent. -/
example : (countProfile (L := 3) ![true, false, true] 1 : ℕ) = 1 ∧
    (countProfile (L := 3) ![true, false, true] 2 : ℕ) = 1 ∧
    (countProfile (L := 3) ![true, false, true] 0 : ℕ) = 0 := by decide

/-- Written in two columns, `0 0 1 1` has no repeat within a column: its first two positions carry
the same letter, but in different columns. -/
example : columnPattern (L := 4) 2 ![(0 : Fin 2), 0, 1, 1] 0 1 = false ∧
    columnPattern (L := 4) 2 ![(0 : Fin 2), 0, 1, 1] 0 2 = false ∧
    columnPattern (L := 4) 2 ![(0 : Fin 2), 0, 1, 1] 1 1 = true := by decide

/-- A substitution followed by a transposition on two-letter words over two letters can leak one
bit, whether the two letters are the same: the leakage is not zero. -/
example : ∃ msgDist : PMF (Fin 2 → Bool),
    mutualInfo ((substTranspositionScheme Bool 2).jointDist msgDist) = 1 := by
  obtain ⟨msgDist, h⟩ := exists_substTranspositionScheme_mutualInfo_eq (α := Bool) (L := 2)
  refine ⟨msgDist, h.trans ?_⟩
  rw [show (Finset.univ.image (countProfile (α := Bool) (L := 2))).card = 2 by decide]
  norm_num

/-- With as many independent alphabets as letters, each column has one position, so the periodic
cipher leaks nothing, whatever the prior. -/
example (msgDist : PMF (Fin 2 → Bool)) :
    mutualInfo ((periodicScheme Bool 2 2).jointDist msgDist) = 0 := by
  refine le_antisymm ((periodicScheme_mutualInfo_le msgDist).trans_eq ?_) (mutualInfo_nonneg _)
  rw [show (Finset.univ.image (columnPattern (α := Bool) (L := 2) 2)).card = 1 by decide,
    Nat.cast_one, Real.logb_one]

/-- Stinson–Paterson's Exercise 3.16 over `ℤ₂₆`: with keys and plaintexts equiprobable, the key
equivocation is `log₂ 312`. -/
example : conditionalEntropy ((affineScheme (ZMod 26)).jointKeyCiphertextDist
    (uniformOfFintype (ZMod 26))) = Real.logb 2 312 := by
  rw [affineScheme_keyEquivocation_zmod_uniform, show Nat.totient 26 = 12 by decide]
  norm_num

/-- What a known plaintext leaves of an affine key over `ℤ₂₆`: `log₂ 12` bits, one of the twelve
multipliers. -/
example (msgDist : PMF (ZMod 26)) :
    conditionalEntropy (((affineScheme (ZMod 26)).jointKeyCiphertextDist msgDist).map
      fun z => (((affineScheme (ZMod 26)).dec z.2 z.1, z.1), z.2)) = Real.logb 2 12 := by
  rw [affineScheme_residualKeyEquivocation_zmod, show Nat.totient 26 = 12 by decide]
  norm_num

/-- Exercise 3.14's bound applies to any finite scheme, here a shift cipher on `ZMod 2` with any key
law. -/
example (gen : PMF (ZMod 2)) :
    conditionalEntropy (((EncScheme.ofEquiv gen fun k => Equiv.addRight k).jointDist
      (PMF.pure (0 : ZMod 2))).map Prod.swap) ≤
      conditionalEntropy ((EncScheme.ofEquiv gen fun k => Equiv.addRight k).jointKeyCiphertextDist
        (PMF.pure (0 : ZMod 2))) :=
  EncScheme.msgEquivocation_le_keyEquivocation _ _

end CslibFrontierTests.Crypto.PerfectSecrecy
