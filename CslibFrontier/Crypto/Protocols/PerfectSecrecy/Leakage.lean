/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Pure
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Vigenere
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Uniform

/-!
# What a classical cipher leaks

A cipher whose ciphertext law depends on the message only through a statistic, and whose ciphertext
determines that statistic, leaks exactly the statistic: the mutual information between message and
ciphertext is its entropy (`Cslib.Probability.PMF.mutualInfo_bind_eq_entropy_map`). For a pure
cipher the statistic is the residue class of [Shannon1949Secrecy], §7, and for the classical
ciphers it is a familiar invariant of the text.

## Main definitions

* `periodDiff p m`: the differences `mᵢ₊ₚ - mᵢ` of a word.
* `pattern m`: which positions of a word carry the same letter.
* `transpositionScheme α L`: the Permutation Cipher on words of `L` letters with a uniformly random
  permutation of the positions ([StinsonPaterson2019], Cryptosystem 2.6, p. 33).
* `letterCounts m`: how often each letter occurs in a word.
* `countProfile m`: for each `n`, how many letters occur `n` times in a word.
* `substTranspositionScheme α L`: a uniformly random simple substitution followed by a uniformly
  random transposition.
* `columnPattern p m`: which positions of the same column carry the same letter when a word is
  written in `p` columns.
* `periodicScheme α L p`: a periodic cipher with `p` independent uniformly random alphabets
  (Shannon's multiple mixed alphabet substitution, [Shannon1949Secrecy], §4, p. 668).

## Main results

* `exists_mutualInfo_jointDist_ofEquiv_eq`: the most a pure cipher with a uniform key can leak,
  `log₂` of the number of residue classes, is reached by some prior on messages.
* `perfectlySecret_ofEquiv_iff`: such a cipher is perfectly secret exactly when there is one
  residue class.
* `vigenereScheme_mutualInfo`: the Vigenère cipher with a uniform keyword of length `p` on messages
  of `L` letters leaks exactly the differences `mᵢ₊ₚ - mᵢ`, for every prior on messages. For
  `L ≤ p` there are no differences and it leaks nothing, which is its perfect secrecy.
* `vigenereScheme_mutualInfo_le`, `vigenereScheme_mutualInfo_uniform`: so it leaks at most
  `(L - p) log₂ |G|` bits, and exactly that much when the messages are uniformly random.
* `caesar_mutualInfo`, `caesar_mutualInfo_uniform`: with `p = 1`, the Caesar cipher leaks the
  differences between consecutive letters, `(L - 1) log₂ |G|` bits of uniform messages.
* `substitutionCipher_mutualInfo`: a uniformly random simple substitution leaks exactly the
  pattern of the message, which letters repeat where ([Shannon1949Secrecy], §1, p. 659, and §7,
  p. 677, name this residue class). `substitutionCipher_mutualInfo_le` and
  `exists_substitutionCipher_mutualInfo_eq`: at most `log₂` of the number of patterns, and some
  prior reaches it.
* `transpositionScheme_mutualInfo`, `transpositionScheme_mutualInfo_le`: a uniformly random
  transposition leaks exactly the letter counts, at most `|α| log₂ (L + 1)` bits.
  `transpositionScheme_mutualInfo_le_card` and `exists_transpositionScheme_mutualInfo_eq`: at most
  `log₂` of the number of letter counts, and some prior reaches it.
* `substTranspositionScheme_mutualInfo`: a substitution followed by a transposition leaks exactly
  the count profile of the message, its letter counts up to renaming the letters.
* `periodicScheme_mutualInfo`: a periodic cipher with independent alphabets leaks exactly the
  column pattern of the message.
* `exists_substTranspositionScheme_mutualInfo_eq`, `exists_periodicScheme_mutualInfo_eq`: and
  some prior reaches `log₂` of the number of count profiles or column patterns.
* `exists_perm_apply_eq_of_iff`: two words over any index set that repeat letters in the same
  places differ by a permutation of the alphabet.

None of these is stated in the sources as an identity or a bound, but Shannon says those for the
Vigenère, the Caesar, simple substitution and transposition informally. A cryptogram tells the enemy
only its residue class ([Shannon1949Secrecy], §1, p. 659; for transposition, §7, p. 678). The class
is the pattern for simple substitution, which "leaves precisely that information which is
cryptanalytically pertinent"; the first differences for the Caesar; the differences of letters `d`
apart for the Vigenère of period `d`; and, for transposition of period `d`, the arrangements that
keep each letter in its block and letters `d` apart at distance `d`, which on one block are all its
rearrangements (§7, p. 677). Transposition keeps the letter frequencies, which give no information
about the key (§15, p. 694; §23, p. 708). Shannon describes the multiple mixed alphabet
substitution, "a set of `l` simple substitutions which are used in sequence" (§4, p. 668), lists the
mixed alphabet Vigenère "(all with each key equally likely)" among the ciphers homogeneous in the
key (§7, p. 673), with "each of `d` alphabets mixed independently and used sequentially" (§15,
p. 698). He gives a substitution followed by a transposition as an example of product encipherment,
which "is often used" (§6, p. 671), notes that substitution and transposition commute (§6, p. 672),
and that the product of two pure ciphers which commute is pure (§7, p. 674, Theorem 2). He gives the
residue class of neither cipher.

## References

* [C. E. Shannon, *Communication Theory of Secrecy Systems*][Shannon1949Secrecy], §1, §4, §6,
  §7, §15 and §23.
* [D. R. Stinson, M. B. Paterson, *Cryptography: Theory and Practice*][StinsonPaterson2019],
  §2.1.6.
-/

public section

namespace Cslib.Crypto.Protocols.PerfectSecrecy

open Cslib.Probability.PMF

universe u

section Pure

variable {K M C : Type u} [Fintype K] [Nonempty K] [Finite M] [Nonempty M] [Finite C]
  {T : K → M ≃ C}

/-- **The most a pure cipher can leak is reached.** Some prior on messages makes the ciphertext
carry `log₂` of the number of residue classes: one message of each class, drawn uniformly. -/
theorem exists_mutualInfo_jointDist_ofEquiv_eq (hT : IsPure T) (hinj : Function.Injective T) :
    ∃ msgDist : PMF M, mutualInfo ((EncScheme.ofEquiv (uniformOfFintype K) T).jointDist msgDist) =
      Real.logb 2 (Nat.card (MulAction.orbitRel.Quotient (messageGroup hT) M)) := by
  classical
  have := Fintype.ofFinite M
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient (messageGroup hT) M)
  obtain ⟨msgDist, h⟩ := exists_entropy_map_eq_logb_card_image
    (Quotient.mk (MulAction.orbitRel (messageGroup hT) M))
  refine ⟨msgDist, ?_⟩
  rw [EncScheme.mutualInfo_jointDist_ofEquiv hT hinj, h, Nat.card_eq_fintype_card,
    Finset.image_univ_of_surjective Quotient.mk_surjective, Finset.card_univ]

omit [Nonempty M] [Finite C] in
/-- **Perfect secrecy is the case of one residue class.** A pure cipher with distinct maps and a
uniform key is perfectly secret exactly when all messages are in one residue class. -/
theorem perfectlySecret_ofEquiv_iff (hT : IsPure T) (hinj : Function.Injective T) :
    (EncScheme.ofEquiv (uniformOfFintype K) T).PerfectlySecret ↔
      Subsingleton (MulAction.orbitRel.Quotient (messageGroup hT) M) := by
  have : Finite C := Finite.of_equiv M (T (Classical.arbitrary K))
  rcases isEmpty_or_nonempty M with hM | hM
  · have : IsEmpty (MulAction.orbitRel.Quotient (messageGroup hT) M) :=
      ⟨fun q => Quotient.inductionOn q isEmptyElim⟩
    exact iff_of_true (fun msgDist => isEmptyElim msgDist.support_nonempty.some) inferInstance
  rw [EncScheme.perfectlySecret_iff_mutualInfo_eq_zero]
  refine ⟨fun h => ?_, fun _ msgDist => le_antisymm ?_ (mutualInfo_nonneg _)⟩
  · obtain ⟨msgDist, hm⟩ := exists_mutualInfo_jointDist_ofEquiv_eq hT hinj
    rw [h msgDist, eq_comm, Real.logb_eq_zero] at hm
    have : Nat.card (MulAction.orbitRel.Quotient (messageGroup hT) M) = 1 := by
      have : Nonempty (MulAction.orbitRel.Quotient (messageGroup hT) M) :=
        ⟨Quotient.mk _ (Classical.arbitrary M)⟩
      have := Finite.card_pos (α := MulAction.orbitRel.Quotient (messageGroup hT) M)
      rcases hm with h | h | h | h | h | h <;> norm_num at h
      · omega
      · exact_mod_cast h
      · have : (0 : ℝ) < _ := Nat.cast_pos.2 this
        linarith
    exact (Finite.card_le_one_iff_subsingleton).1 this.le
  · refine (EncScheme.mutualInfo_jointDist_ofEquiv_le hT hinj msgDist).trans_eq ?_
    rw [Nat.card_of_subsingleton (Quotient.mk _ (Classical.arbitrary M)), Nat.cast_one,
      Real.logb_one]

end Pure

section Vigenere

variable {G : Type u} [AddCommGroup G] {L p : ℕ} [NeZero p]

/-- The differences `mᵢ₊ₚ - mᵢ` between letters a period apart: all that the Vigenère cipher with
a keyword of length `p` leaves of the message. -/
@[expose] def periodDiff (p : ℕ) (m : Fin L → G) : Fin (L - p) → G :=
  fun i => m ⟨i + p, by omega⟩ - m ⟨i, by omega⟩

/-- The Vigenère ciphertext has the differences of its message. -/
theorem periodDiff_vigenereWord (k : Fin p → G) (m : Fin L → G) :
    periodDiff p (vigenereWord G L p k m) = periodDiff p m := by
  funext i
  have : (Fin.ofNat p (i + p) : Fin p) = Fin.ofNat p i := Fin.ext (by simp)
  simp only [periodDiff, vigenereWord, this]
  abel

/-- Two messages with the same differences differ by a sequence of period `p`. -/
private theorem sub_eq_sub_mod_of_periodDiff_eq {m m' : Fin L → G}
    (h : periodDiff p m = periodDiff p m') :
    ∀ i (hi : i < L), m' ⟨i, hi⟩ - m ⟨i, hi⟩ =
      m' ⟨i % p, (Nat.mod_le i p).trans_lt hi⟩ - m ⟨i % p, (Nat.mod_le i p).trans_lt hi⟩ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases hip : i < p
    · simp only [Nat.mod_eq_of_lt hip]
    · have hle : p ≤ i := Nat.le_of_not_lt hip
      have hd := congrFun h ⟨i - p, by omega⟩
      simp only [periodDiff, Nat.sub_add_cancel hle] at hd
      have hmod : i % p = (i - p) % p := by
        conv_lhs => rw [← Nat.sub_add_cancel hle]
        exact Nat.add_mod_right _ _
      have e : (⟨i % p, (Nat.mod_le i p).trans_lt hi⟩ : Fin L) =
          ⟨(i - p) % p, (Nat.mod_le _ p).trans_lt (by omega)⟩ := Fin.ext hmod
      have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
      rw [sub_eq_sub_iff_sub_eq_sub] at hd
      rw [e, ← ih (i - p) (by omega) (by omega), ← neg_sub (m _), hd, neg_sub]

/-- The differences as an additive homomorphism. -/
private def periodDiffHom (G : Type u) [AddCommGroup G] (L p : ℕ) :
    (Fin L → G) →+ (Fin (L - p) → G) where
  toFun := periodDiff p
  map_zero' := by funext i; simp [periodDiff]
  map_add' m m' := by funext i; simp only [periodDiff, Pi.add_apply]; abel

/-- A message with prescribed differences: zero on the first `p` letters, then each letter the
one a period back plus its difference. -/
private def liftDiff (d : Fin (L - p) → G) (i : ℕ) : G :=
  if h : 0 < p ∧ p ≤ i ∧ i - p < L - p then liftDiff d (i - p) + d ⟨i - p, h.2.2⟩ else 0
decreasing_by omega

/-- Every sequence of differences comes from a message. -/
theorem periodDiff_surjective : Function.Surjective (periodDiff (G := G) (L := L) p) := by
  intro d
  refine ⟨fun i => liftDiff d i, funext fun i => ?_⟩
  have h : 0 < p ∧ p ≤ (i : ℕ) + p ∧ (i : ℕ) + p - p < L - p :=
    ⟨NeZero.pos p, by omega, by simp⟩
  simp only [periodDiff]
  rw [liftDiff, dite_eq_left h]
  simp

variable [Fintype G]

/-- Messages with the same differences have the same ciphertext law. -/
theorem vigenereScheme_ciphertextDist_eq {m m' : Fin L → G} (h : periodDiff p m = periodDiff p m') :
    (vigenereScheme G L p).ciphertextDist m = (vigenereScheme G L p).ciphertextDist m' := by
  set s : Fin p → G := fun j => if hj : j.val < L then m' ⟨j, hj⟩ - m ⟨j, hj⟩ else 0
  rw [vigenereScheme, EncScheme.ciphertextDist_ofPure, EncScheme.ciphertextDist_ofPure]
  ext c
  rw [uniformOfFintype_map_apply, uniformOfFintype_map_apply]
  congr 2
  have key (k : Fin p → G) : vigenereWord G L p (k - s) m' = vigenereWord G L p k m := by
    funext i
    have hi := sub_eq_sub_mod_of_periodDiff_eq h i i.isLt
    have hlt : (i : ℕ) % p < L := (Nat.mod_le _ p).trans_lt i.isLt
    simp only [vigenereWord, Pi.sub_apply, s, Fin.val_ofNat, hlt, ↓reduceDIte]
    simp only [Fin.eta] at hi
    rw [← hi]
    abel
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.subRight s) fun k => by
    simp only [Equiv.subRight_apply, key])

/-- **The Vigenère leaks exactly the differences a period apart.** With a uniform keyword of length
`p`, for every prior on messages of `L` letters, the ciphertext carries exactly the entropy of the
differences `mᵢ₊ₚ - mᵢ`. -/
theorem vigenereScheme_mutualInfo (msgDist : PMF (Fin L → G)) :
    mutualInfo ((vigenereScheme G L p).jointDist msgDist) =
      entropy (msgDist.map (periodDiff p)) := by
  refine mutualInfo_bind_eq_entropy_map msgDist _ _ (periodDiff p)
    (fun m m' h => vigenereScheme_ciphertextDist_eq h) (fun m c hc => ?_)
  rw [vigenereScheme, EncScheme.ciphertextDist_ofPure, PMF.mem_support_map_iff] at hc
  obtain ⟨k, -, rfl⟩ := hc
  exact periodDiff_vigenereWord k m

/-- So the Vigenère leaks at most `(L - p) log₂ |G|` bits, and nothing when `L ≤ p`. -/
theorem vigenereScheme_mutualInfo_le (msgDist : PMF (Fin L → G)) :
    mutualInfo ((vigenereScheme G L p).jointDist msgDist) ≤
      (L - p : ℕ) * Real.logb 2 (Fintype.card G) := by
  rw [vigenereScheme_mutualInfo]
  refine (entropy_le_log_card _).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]

/-- **The bound is reached.** With uniformly random messages the Vigenère leaks exactly
`(L - p) log₂ |G|` bits. -/
theorem vigenereScheme_mutualInfo_uniform :
    mutualInfo ((vigenereScheme G L p).jointDist (uniformOfFintype (Fin L → G))) =
      (L - p : ℕ) * Real.logb 2 (Fintype.card G) := by
  have : Nonempty G := ⟨0⟩
  rw [vigenereScheme_mutualInfo, show periodDiff p = ⇑(periodDiffHom G L p) from rfl,
    uniformOfFintype_map_addHom _ periodDiff_surjective, entropy_uniform, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Real.logb_pow]

/-- **The Caesar cipher leaks exactly the differences between consecutive letters.** It is the
Vigenère with a keyword of one letter. -/
theorem caesar_mutualInfo (msgDist : PMF (Fin L → G)) :
    mutualInfo ((vigenereScheme G L 1).jointDist msgDist) =
      entropy (msgDist.map (periodDiff 1)) :=
  vigenereScheme_mutualInfo msgDist

/-- So the Caesar cipher leaks `(L - 1) log₂ |G|` bits of uniformly random messages, and that is
the most it leaks of any. -/
theorem caesar_mutualInfo_uniform :
    mutualInfo ((vigenereScheme G L 1).jointDist (uniformOfFintype (Fin L → G))) =
      (L - 1 : ℕ) * Real.logb 2 (Fintype.card G) :=
  vigenereScheme_mutualInfo_uniform

end Vigenere

section Substitution

variable {α : Type u} [DecidableEq α] {L : ℕ}

/-- The **pattern** of a word: which of its positions carry the same letter. -/
@[expose] def pattern (m : Fin L → α) : Fin L → Fin L → Bool := fun i j => decide (m i = m j)

/-- Two words over any index set that repeat letters in the same places differ by a permutation of
the alphabet. `exists_perm_apply_eq_of_pattern_eq` is the case of words `Fin L → α`. -/
theorem exists_perm_apply_eq_of_iff {ι α : Type*} [Finite α] {m m' : ι → α}
    (hp : ∀ i j, m i = m j ↔ m' i = m' j) : ∃ τ : Equiv.Perm α, ∀ i, τ (m i) = m' i := by
  classical
  have := Fintype.ofFinite α
  let f : α → α := fun a => if ha : ∃ i, m i = a then m' ha.choose else a
  have hf (i : ι) : f (m i) = m' i := by
    have ha : ∃ j, m j = m i := ⟨i, rfl⟩
    simp only [f, ha, ↓reduceDIte]
    exact (hp _ _).1 ha.choose_spec
  have hinj : Set.InjOn f (Set.range m) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rw [hf, hf] at hij
    exact (hp i j).2 hij
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (t := Finset.univ)
    (by simp) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  exact ⟨g.trans (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _), fun i => by
    simp [hg (m i) ⟨i, rfl⟩, hf]⟩

/-- Words with the same pattern differ by a permutation of the alphabet. -/
theorem exists_perm_apply_eq_of_pattern_eq [Finite α] {m m' : Fin L → α}
    (h : pattern m = pattern m') : ∃ τ : Equiv.Perm α, ∀ i, τ (m i) = m' i :=
  exists_perm_apply_eq_of_iff fun i j => by
    simpa [pattern] using congrFun (congrFun h i) j

/-- A substitution keeps the pattern. -/
theorem pattern_comp (k : Equiv.Perm α) (m : Fin L → α) : pattern (k ∘ m) = pattern m := by
  funext i j
  simp [pattern]

variable [Fintype α]

/-- Words with the same pattern have the same ciphertext law under the substitution cipher. -/
theorem substitutionCipher_ciphertextDist_eq {m m' : Fin L → α} (h : pattern m = pattern m') :
    (substitutionCipher α L).ciphertextDist m = (substitutionCipher α L).ciphertextDist m' := by
  obtain ⟨τ, hτ⟩ := exists_perm_apply_eq_of_pattern_eq h
  rw [substitutionCipher, EncScheme.ciphertextDist_ofPure, EncScheme.ciphertextDist_ofPure]
  ext c
  rw [uniformOfFintype_map_apply, uniformOfFintype_map_apply]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight τ⁻¹) fun k => ?_)
  have : (k * τ⁻¹) ∘ m' = k ∘ m := by
    funext i
    simp [← hτ i]
  simp only [Equiv.coe_mulRight, this]

/-- **Simple substitution leaks exactly the pattern** ([Shannon1949Secrecy], §1, p. 659: "the
residue class consists of all messages with the same pattern of letter repetitions as the
intercepted cryptogram"; §7, p. 677). With a uniformly random substitution, for every prior on
words, the ciphertext carries exactly the entropy of the pattern of the message. -/
theorem substitutionCipher_mutualInfo (msgDist : PMF (Fin L → α)) :
    mutualInfo ((substitutionCipher α L).jointDist msgDist) = entropy (msgDist.map pattern) := by
  refine mutualInfo_bind_eq_entropy_map msgDist _ _ pattern
    (fun m m' h => substitutionCipher_ciphertextDist_eq h) (fun m c hc => ?_)
  rw [substitutionCipher, EncScheme.ciphertextDist_ofPure, PMF.mem_support_map_iff] at hc
  obtain ⟨k, -, rfl⟩ := hc
  exact pattern_comp k m

/-- So simple substitution leaks at most `log₂` of the number of patterns of `L` letters. -/
theorem substitutionCipher_mutualInfo_le (msgDist : PMF (Fin L → α)) :
    mutualInfo ((substitutionCipher α L).jointDist msgDist) ≤
      Real.logb 2 (Finset.univ.image (pattern (α := α) (L := L))).card := by
  rw [substitutionCipher_mutualInfo]
  exact entropy_map_le_logb_card_image _ _

/-- **The bound is reached**, by a prior with one word of each pattern. Uniformly random words need
not reach it: over three letters, a uniformly random word of three letters has the pattern of
`aaa` with probability `1/9` and that of `abc` with probability `2/9`. -/
theorem exists_substitutionCipher_mutualInfo_eq [Nonempty α] :
    ∃ msgDist : PMF (Fin L → α), mutualInfo ((substitutionCipher α L).jointDist msgDist) =
      Real.logb 2 (Finset.univ.image (pattern (α := α) (L := L))).card := by
  obtain ⟨msgDist, h⟩ := exists_entropy_map_eq_logb_card_image (pattern (α := α) (L := L))
  exact ⟨msgDist, (substitutionCipher_mutualInfo msgDist).trans h⟩

end Substitution

section LetterCounts

variable {α : Type u} [DecidableEq α] {L : ℕ}

/-- The **letter counts** of a word: how often each letter occurs, out of at most `L`. -/
@[expose] def letterCounts (m : Fin L → α) : α → Fin (L + 1) := fun a =>
  ⟨Fintype.card {i // m i = a}, Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq
    (Fintype.card_fin L))⟩

/-- Words with the same letter counts are rearrangements of each other. -/
theorem exists_perm_comp_eq_of_letterCounts_eq {m m' : Fin L → α}
    (h : letterCounts m = letterCounts m') : ∃ τ : Equiv.Perm (Fin L), m' ∘ τ = m := by
  have hc (a : α) : Fintype.card {i // m i = a} = Fintype.card {i // m' i = a} :=
    Fin.ext_iff.1 (congrFun h a)
  exact ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hc a),
    funext (Equiv.ofFiberEquiv_map _)⟩

/-- A transposition keeps the letter counts. -/
theorem letterCounts_comp (σ : Equiv.Perm (Fin L)) (m : Fin L → α) :
    letterCounts (m ∘ σ) = letterCounts m := by
  funext a
  exact Fin.ext (Fintype.card_congr
    (σ.subtypeEquiv (p := fun i => m (σ i) = a) (q := fun j => m j = a) fun _ => Iff.rfl))

end LetterCounts

section Transposition

variable (α : Type) [DecidableEq α] (L : ℕ)

/-- The **Permutation Cipher** on words of `L` letters ([StinsonPaterson2019], Cryptosystem 2.6,
p. 33): the key is a permutation `σ` of the positions, and position `i` of the ciphertext carries
letter `σ i` of the message, the book's `(x_{π(1)}, …, x_{π(m)})`. The key is drawn uniformly at
random, which the book does not specify. -/
@[expose] noncomputable def transpositionScheme :
    EncScheme (Fin L → α) (Equiv.Perm (Fin L)) (Fin L → α) :=
  .ofPure (uniformOfFintype _) (fun σ m => m ∘ σ) (fun (σ : Equiv.Perm (Fin L)) c => c ∘ σ.symm)
    fun σ m => by
      funext i; simp

variable {α L}

/-- Words with the same letter counts have the same ciphertext law under transposition. -/
theorem transpositionScheme_ciphertextDist_eq {m m' : Fin L → α}
    (h : letterCounts m = letterCounts m') :
    (transpositionScheme α L).ciphertextDist m = (transpositionScheme α L).ciphertextDist m' := by
  obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_letterCounts_eq h
  rw [transpositionScheme, EncScheme.ciphertextDist_ofPure, EncScheme.ciphertextDist_ofPure]
  ext c
  rw [uniformOfFintype_map_apply, uniformOfFintype_map_apply]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft τ) fun k => ?_)
  have : m' ∘ ⇑(τ * k) = m ∘ k := by rw [← hτ]; rfl
  simp only [Equiv.coe_mulLeft, this]

/-- **Transposition leaks exactly the letter counts.** With a uniformly random permutation of the
positions, for every prior on words, the ciphertext carries exactly the entropy of the letter
counts of the message. -/
theorem transpositionScheme_mutualInfo [Finite α] (msgDist : PMF (Fin L → α)) :
    mutualInfo ((transpositionScheme α L).jointDist msgDist) =
      entropy (msgDist.map letterCounts) := by
  refine mutualInfo_bind_eq_entropy_map msgDist _ _ letterCounts
    (fun m m' h => transpositionScheme_ciphertextDist_eq h) (fun m c hc => ?_)
  rw [transpositionScheme, EncScheme.ciphertextDist_ofPure, PMF.mem_support_map_iff] at hc
  obtain ⟨k, -, rfl⟩ := hc
  exact letterCounts_comp k m

omit [DecidableEq α] in
/-- So a transposition of `L` letters leaks at most `|α| log₂ (L + 1)` bits: logarithmically in the
length of the message. -/
theorem transpositionScheme_mutualInfo_le [Fintype α] (msgDist : PMF (Fin L → α)) :
    mutualInfo ((transpositionScheme α L).jointDist msgDist) ≤
      Fintype.card α * Real.logb 2 (L + 1) := by
  classical
  rw [transpositionScheme_mutualInfo]
  refine (entropy_le_log_card _).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow, Nat.cast_add_one]

/-- More exactly, a transposition leaks at most `log₂` of the number of letter counts that words
of `L` letters have. -/
theorem transpositionScheme_mutualInfo_le_card [Fintype α] (msgDist : PMF (Fin L → α)) :
    mutualInfo ((transpositionScheme α L).jointDist msgDist) ≤
      Real.logb 2 (Finset.univ.image (letterCounts (α := α) (L := L))).card := by
  rw [transpositionScheme_mutualInfo]
  exact entropy_map_le_logb_card_image _ _

/-- **The bound is reached**, by a prior with one word of each letter count. -/
theorem exists_transpositionScheme_mutualInfo_eq [Fintype α] [Nonempty α] :
    ∃ msgDist : PMF (Fin L → α), mutualInfo ((transpositionScheme α L).jointDist msgDist) =
      Real.logb 2 (Finset.univ.image (letterCounts (α := α) (L := L))).card := by
  obtain ⟨msgDist, h⟩ := exists_entropy_map_eq_logb_card_image (letterCounts (α := α) (L := L))
  exact ⟨msgDist, (transpositionScheme_mutualInfo msgDist).trans h⟩

end Transposition

section SubstTransposition

variable {α : Type} [DecidableEq α] [Fintype α] {L : ℕ}

omit [Fintype α] in
/-- Renaming the letters renames the letter counts. -/
theorem letterCounts_perm_comp_apply (k : Equiv.Perm α) (m : Fin L → α) (a : α) :
    letterCounts (k ∘ m) (k a) = letterCounts m a := by
  refine Fin.ext ?_
  change Fintype.card {i // k (m i) = k a} = Fintype.card {i // m i = a}
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => k.apply_eq_iff_eq)

/-- The **count profile** of a word: for each `n`, how many letters of the alphabet occur `n` times
in it. It is the word's letter counts up to renaming the letters: the frequency count of a
cryptogram, sorted. -/
@[expose] def countProfile (m : Fin L → α) : Fin (L + 1) → Fin (Fintype.card α + 1) := fun n =>
  ⟨Fintype.card {a // letterCounts m a = n}, Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩

/-- A substitution followed by a transposition keeps the count profile. -/
theorem countProfile_comp (k : Equiv.Perm α) (σ : Equiv.Perm (Fin L)) (m : Fin L → α) :
    countProfile (k ∘ m ∘ σ) = countProfile m := by
  funext n
  refine Fin.ext (Fintype.card_congr (Equiv.subtypeEquiv k.symm fun a => ?_))
  change letterCounts ((k ∘ m) ∘ σ) a = n ↔ _
  rw [letterCounts_comp, ← letterCounts_perm_comp_apply k m (k.symm a), Equiv.apply_symm_apply]

/-- Words with the same count profile differ by a substitution and a transposition. -/
theorem exists_perm_of_countProfile_eq {m m' : Fin L → α}
    (h : countProfile m = countProfile m') :
    ∃ (k : Equiv.Perm α) (τ : Equiv.Perm (Fin L)), m' ∘ τ = k ∘ m := by
  have hc (n : Fin (L + 1)) : Fintype.card {a // letterCounts m a = n} =
      Fintype.card {a // letterCounts m' a = n} := Fin.ext_iff.1 (congrFun h n)
  let k : Equiv.Perm α := Equiv.ofFiberEquiv fun n => Fintype.equivOfCardEq (hc n)
  have hk : letterCounts (k ∘ m) = letterCounts m' := by
    funext b
    rw [← k.apply_symm_apply b, letterCounts_perm_comp_apply]
    exact (Equiv.ofFiberEquiv_map _ _).symm
  obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_letterCounts_eq hk
  exact ⟨k, τ, hτ⟩

variable (α L) in
/-- **Substitution then transposition** on words of `L` letters: the key is a permutation `k` of
the alphabet and one `σ` of the positions, and the ciphertext is `k ∘ m ∘ σ`, Shannon's example
of product encipherment, which "is often used" ([Shannon1949Secrecy], §6, p. 671). The key is
drawn uniformly at random. -/
@[expose] noncomputable def substTranspositionScheme :
    EncScheme (Fin L → α) (Equiv.Perm α × Equiv.Perm (Fin L)) (Fin L → α) :=
  .ofPure (uniformOfFintype _) (fun kσ m => kσ.1 ∘ m ∘ kσ.2)
    (fun kσ c => kσ.1.symm ∘ c ∘ kσ.2.symm) fun kσ m => by
      funext i; simp

/-- Words with the same count profile have the same ciphertext law. -/
theorem substTranspositionScheme_ciphertextDist_eq {m m' : Fin L → α}
    (h : countProfile m = countProfile m') :
    (substTranspositionScheme α L).ciphertextDist m =
      (substTranspositionScheme α L).ciphertextDist m' := by
  obtain ⟨k₀, τ, hτ⟩ := exists_perm_of_countProfile_eq h
  rw [substTranspositionScheme, EncScheme.ciphertextDist_ofPure,
    EncScheme.ciphertextDist_ofPure]
  ext c
  rw [uniformOfFintype_map_apply, uniformOfFintype_map_apply]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquiv
    ((Equiv.mulRight k₀⁻¹).prodCongr (Equiv.mulLeft τ)) fun x => ?_)
  have : (x.1 * k₀⁻¹) ∘ m' ∘ ⇑(τ * x.2) = x.1 ∘ m ∘ x.2 := by
    funext i
    simp only [Function.comp_apply, Equiv.Perm.coe_mul]
    rw [show m' (τ (x.2 i)) = k₀ (m (x.2 i)) from congrFun hτ (x.2 i)]
    simp
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_mulRight, Equiv.coe_mulLeft, this]

/-- **A substituted transposition leaks exactly the count profile.** With a uniformly random
substitution and transposition, for every prior on words, the ciphertext carries exactly the
entropy of how many letters occur once, twice, and so on in the message. -/
theorem substTranspositionScheme_mutualInfo (msgDist : PMF (Fin L → α)) :
    mutualInfo ((substTranspositionScheme α L).jointDist msgDist) =
      entropy (msgDist.map countProfile) := by
  refine mutualInfo_bind_eq_entropy_map msgDist _ _ countProfile
    (fun m m' h => substTranspositionScheme_ciphertextDist_eq h) (fun m c hc => ?_)
  rw [substTranspositionScheme, EncScheme.ciphertextDist_ofPure, PMF.mem_support_map_iff] at hc
  obtain ⟨k, -, rfl⟩ := hc
  exact countProfile_comp k.1 k.2 m

/-- So a substituted transposition leaks at most `log₂` of the number of count profiles. -/
theorem substTranspositionScheme_mutualInfo_le (msgDist : PMF (Fin L → α)) :
    mutualInfo ((substTranspositionScheme α L).jointDist msgDist) ≤
      Real.logb 2 (Finset.univ.image (countProfile (α := α) (L := L))).card := by
  rw [substTranspositionScheme_mutualInfo]
  exact entropy_map_le_logb_card_image _ _

/-- **The bound is reached**, by a prior with one word of each count profile. -/
theorem exists_substTranspositionScheme_mutualInfo_eq [Nonempty α] :
    ∃ msgDist : PMF (Fin L → α), mutualInfo ((substTranspositionScheme α L).jointDist msgDist) =
      Real.logb 2 (Finset.univ.image (countProfile (α := α) (L := L))).card := by
  obtain ⟨msgDist, h⟩ := exists_entropy_map_eq_logb_card_image (countProfile (α := α) (L := L))
  exact ⟨msgDist, (substTranspositionScheme_mutualInfo msgDist).trans h⟩

end SubstTransposition

section Periodic

variable {α : Type u} [DecidableEq α] [Fintype α] {L p : ℕ} [NeZero p]

/-- The column of position `i` when a word is written in `p` columns. -/
@[expose] def column (p : ℕ) [NeZero p] (i : Fin L) : Fin p :=
  ⟨i % p, Nat.mod_lt _ (Nat.pos_of_neZero p)⟩

/-- The **column pattern** of a word written in `p` columns: which positions of the same column
carry the same letter. -/
@[expose] def columnPattern (p : ℕ) [NeZero p] (m : Fin L → α) : Fin L → Fin L → Bool :=
  fun i j => decide (column p i = column p j ∧ m i = m j)

variable (α L p) in
/-- The **periodic cipher with independent alphabets**: the key is a permutation of the alphabet
for each of the `p` columns, and position `i` is enciphered by the alphabet of its column:
Shannon's multiple mixed alphabet substitution, "a set of `l` simple substitutions which are used
in sequence" ([Shannon1949Secrecy], §4, p. 668). The key is drawn uniformly at random, so the
alphabets are independent. -/
@[expose] noncomputable def periodicScheme :
    EncScheme (Fin L → α) (Fin p → Equiv.Perm α) (Fin L → α) :=
  .ofPure (uniformOfFintype _) (fun k m i => k (column p i) (m i))
    (fun k c i => (k (column p i)).symm (c i)) fun k m => by
      funext i; simp

omit [Fintype α] in
/-- A periodic cipher keeps the column pattern. -/
theorem columnPattern_enc (k : Fin p → Equiv.Perm α) (m : Fin L → α) :
    columnPattern p (fun i => k (column p i) (m i)) = columnPattern p m := by
  funext i j
  by_cases h : column p i = column p j <;> simp [columnPattern, h]

omit [Fintype α] in
/-- Words with the same column pattern differ by a permutation of the alphabet in each column. -/
theorem exists_perm_of_columnPattern_eq [Finite α] {m m' : Fin L → α}
    (h : columnPattern p m = columnPattern p m') :
    ∃ τ : Fin p → Equiv.Perm α, ∀ i, τ (column p i) (m i) = m' i := by
  have hp (r : Fin p) (i j : {i : Fin L // column p i = r}) :
      m i = m j ↔ m' i = m' j := by
    have := congrFun (congrFun h i) j
    simpa [columnPattern, i.property, j.property] using this
  choose τ hτ using fun r => exists_perm_apply_eq_of_iff
    (m := fun i : {i : Fin L // column p i = r} => m i)
    (m' := fun i : {i : Fin L // column p i = r} => m' i) (hp r)
  exact ⟨τ, fun i => hτ (column p i) ⟨i, rfl⟩⟩

/-- Words with the same column pattern have the same ciphertext law. -/
theorem periodicScheme_ciphertextDist_eq {m m' : Fin L → α}
    (h : columnPattern p m = columnPattern p m') :
    (periodicScheme α L p).ciphertextDist m = (periodicScheme α L p).ciphertextDist m' := by
  obtain ⟨τ, hτ⟩ := exists_perm_of_columnPattern_eq h
  rw [periodicScheme, EncScheme.ciphertextDist_ofPure, EncScheme.ciphertextDist_ofPure]
  ext c
  rw [uniformOfFintype_map_apply, uniformOfFintype_map_apply]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.piCongrRight fun r => Equiv.mulRight (τ r)⁻¹) fun k => ?_)
  have : (fun i => (k (column p i) * (τ (column p i))⁻¹) (m' i)) =
      fun i => k (column p i) (m i) := by
    funext i
    rw [← hτ i]
    simp
  change _ ↔ (fun i => (k (column p i) * (τ (column p i))⁻¹) (m' i)) = c
  rw [this]

/-- **A periodic cipher with independent alphabets leaks exactly the column pattern.** With a
uniformly random permutation of the alphabet for each of the `p` columns, for every prior on
words, the ciphertext carries exactly the entropy of the pattern of each column of the message.
-/
theorem periodicScheme_mutualInfo (msgDist : PMF (Fin L → α)) :
    mutualInfo ((periodicScheme α L p).jointDist msgDist) =
      entropy (msgDist.map (columnPattern p)) := by
  refine mutualInfo_bind_eq_entropy_map msgDist _ _ (columnPattern p)
    (fun m m' h => periodicScheme_ciphertextDist_eq h) (fun m c hc => ?_)
  rw [periodicScheme, EncScheme.ciphertextDist_ofPure, PMF.mem_support_map_iff] at hc
  obtain ⟨k, -, rfl⟩ := hc
  exact columnPattern_enc k m

/-- So a periodic cipher with independent alphabets leaks at most `log₂` of the number of column
patterns. -/
theorem periodicScheme_mutualInfo_le (msgDist : PMF (Fin L → α)) :
    mutualInfo ((periodicScheme α L p).jointDist msgDist) ≤
      Real.logb 2 (Finset.univ.image (columnPattern (α := α) (L := L) p)).card := by
  rw [periodicScheme_mutualInfo]
  exact entropy_map_le_logb_card_image _ _

/-- **The bound is reached**, by a prior with one word of each column pattern. -/
theorem exists_periodicScheme_mutualInfo_eq [Nonempty α] :
    ∃ msgDist : PMF (Fin L → α), mutualInfo ((periodicScheme α L p).jointDist msgDist) =
      Real.logb 2 (Finset.univ.image (columnPattern (α := α) (L := L) p)).card := by
  obtain ⟨msgDist, h⟩ := exists_entropy_map_eq_logb_card_image
    (columnPattern (α := α) (L := L) p)
  exact ⟨msgDist, (periodicScheme_mutualInfo msgDist).trans h⟩

end Periodic

end Cslib.Crypto.Protocols.PerfectSecrecy
