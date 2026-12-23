/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.ShannonCiphers
import CslibFrontier.Probability.PMF.Uniform

/-!
# Perfect secrecy of the Vigenère cipher

The Vigenère cipher with keyword length `p` enciphers the letter at position `i` by adding the
keyword letter at position `i mod p`. Stinson and Paterson remark that it "is unconditionally
secure if the key is used to encrypt only one element of plaintext (which consists of `m`
alphabetic characters)" ([StinsonPaterson2019], §3.1, p. 62, with `m` for the keyword length).
Here the cipher is defined on messages of `L` letters from any finite additive commutative group
`G`, with a uniformly random keyword `Fin p → G`, as the deterministic scheme
`EncScheme.ofPure`. It is perfectly secret exactly when `L ≤ p`.

## Main definitions

* `vigenereWord`, `vigenereWordDec`: enciphering and deciphering an `L`-letter message with a
  keyword of length `p`, `cᵢ = mᵢ + k (i mod p)`. The position `i mod p` is `Fin.ofNat p i`.
* `vigenereScheme`: the cipher with a uniformly random keyword, as an `EncScheme`.

## Main results

* `vigenereScheme_self`: with `p = L` the cipher is `additiveOTP` on `Fin L → G`.
* `vigenereScheme_ciphertextIndist`: for `L ≤ p` every message has the same ciphertext law.
* `not_ciphertextIndist_vigenereScheme`: for `p < L` and at least two letters, it does not.
* `vigenereScheme_perfectlySecret_iff`: the cipher is perfectly secret exactly when `L ≤ p`.

## Differences from [StinsonPaterson2019]

* The book's remark is the case `L = p`, over `ℤ₂₆`. Here `L ≤ p` is allowed, a message shorter
  than the keyword leaving its last letters unused, and the alphabet is any finite additive
  commutative group.
* The book gives no proof of the remark; it follows from Theorem 3.4 (§3.3, pp. 68–69) with
  `|K| = |P| = |C| = 26^m`.
* The book does not state the converse. In §3.1 (p. 62) it recalls that the Shift, Substitution
  and Vigenère Ciphers are not computationally secure "against a ciphertext-only attack (given a
  sufficient amount of ciphertext)", and §2.2.3 gives the Vigenère's cryptanalysis.
  `not_ciphertextIndist_vigenereScheme` shows that perfect secrecy already fails one letter past
  the keyword.

## References

* [D. R. Stinson and M. B. Paterson, *Cryptography: Theory and Practice*][StinsonPaterson2019],
  4th edition, §3.1, p. 62
-/

public section

namespace Cslib.Crypto.Protocols.PerfectSecrecy

open Cslib.Probability.PMF

universe u

variable (G : Type u) [AddCommGroup G] (L p : ℕ) [NeZero p]

/-- The Vigenère cipher on a message of `L` letters with a keyword of length `p`:
`cᵢ = mᵢ + k (i mod p)`. -/
@[expose] def vigenereWord (k : Fin p → G) (m : Fin L → G) : Fin L → G :=
  fun i => m i + k (Fin.ofNat p i)

/-- Deciphering `vigenereWord`: `mᵢ = cᵢ - k (i mod p)`. -/
@[expose] def vigenereWordDec (k : Fin p → G) (c : Fin L → G) : Fin L → G :=
  fun i => c i - k (Fin.ofNat p i)

theorem vigenereWordDec_vigenereWord (k : Fin p → G) (m : Fin L → G) :
    vigenereWordDec G L p k (vigenereWord G L p k m) = m := by
  funext i; simp [vigenereWord, vigenereWordDec]

variable [Fintype G]

/-- The Vigenère cipher with a uniformly random keyword of length `p` on messages of `L` letters,
as a deterministic encryption scheme. -/
@[expose] noncomputable def vigenereScheme : EncScheme (Fin L → G) (Fin p → G) (Fin L → G) :=
  .ofPure (uniformOfFintype _) (vigenereWord G L p) (vigenereWordDec G L p)
    (vigenereWordDec_vigenereWord G L p)

/-- **With a keyword as long as the message, the Vigenère cipher is the additive one-time pad**
on `Fin L → G`. -/
theorem vigenereScheme_self [NeZero L] : vigenereScheme G L L = additiveOTP (Fin L → G) := by
  unfold vigenereScheme additiveOTP
  congr <;> funext k m i <;> simp [vigenereWord, vigenereWordDec]

variable {G L p}

/-- The keyword shift that turns the message `m` into the all-zero message: `m` spread over the
first `L` keyword letters. -/
private def msgShift (m : Fin L → G) : Fin p → G := fun j => if h : j.val < L then m ⟨j, h⟩ else 0

omit [Fintype G] in
private theorem vigenereWord_add_msgShift (h : L ≤ p) (k : Fin p → G) (m : Fin L → G) :
    vigenereWord G L p (k + msgShift m) 0 = vigenereWord G L p k m := by
  funext i
  have hk : Fin.ofNat p i = ⟨i.val, lt_of_lt_of_le i.isLt h⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt h)])
  simp only [vigenereWord, Pi.add_apply, Pi.zero_apply, zero_add, hk, msgShift, i.isLt, ↓reduceDIte]
  exact add_comm _ _

/-- **A keyword at least as long as the message gives perfect secrecy**: for `L ≤ p` every
message has the same ciphertext law. -/
theorem vigenereScheme_ciphertextIndist (h : L ≤ p) : (vigenereScheme G L p).CiphertextIndist := by
  rw [vigenereScheme, EncScheme.ciphertextIndist_ofPure_uniformOfFintype_iff]
  intro c
  refine ⟨Nat.card {k // vigenereWord G L p k 0 = c}, fun m => Nat.card_congr ?_⟩
  exact Equiv.subtypeEquiv (Equiv.addRight (msgShift m)) fun k => by
    simp [vigenereWord_add_msgShift h]

/-- **A keyword shorter than the message does not.** For `p < L` and at least two letters, the
all-zero message and the message that is zero except at position `p` have different ciphertext
laws: under the first, the ciphertext always has the same letter at positions `0` and `p`. -/
theorem not_ciphertextIndist_vigenereScheme [Nontrivial G] (h : p < L) :
    ¬ (vigenereScheme G L p).CiphertextIndist := by
  intro hind
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  have hp := Nat.pos_of_neZero p
  let i₀ : Fin L := ⟨0, by omega⟩
  let ip : Fin L := ⟨p, h⟩
  let m₁ : Fin L → G := Pi.single ip g
  have hc : (0 : Fin L → G) ∈ ((vigenereScheme G L p).ciphertextDist 0).support := by
    rw [vigenereScheme, EncScheme.ciphertextDist_ofPure, PMF.mem_support_map_iff]
    exact ⟨0, mem_support_uniformOfFintype _, by funext i; simp [vigenereWord]⟩
  rw [hind 0 m₁, vigenereScheme, EncScheme.ciphertextDist_ofPure, PMF.mem_support_map_iff] at hc
  obtain ⟨k, -, hk⟩ := hc
  have h0 := congrFun hk i₀
  have hpk := congrFun hk ip
  have hne : i₀ ≠ ip := by simp [i₀, ip, Fin.ext_iff]; omega
  have hkey : (Fin.ofNat p ip : Fin p) = Fin.ofNat p i₀ := Fin.ext (by simp [i₀, ip])
  simp only [vigenereWord, m₁, Pi.single_eq_of_ne hne, zero_add, Pi.zero_apply] at h0
  simp only [vigenereWord, m₁, Pi.single_eq_same, hkey, h0, add_zero, Pi.zero_apply] at hpk
  exact hg hpk

/-- **The Vigenère cipher is perfectly secret exactly when its keyword is at least as long as the
message**, over an alphabet of at least two letters. -/
theorem vigenereScheme_perfectlySecret_iff [Nontrivial G] :
    (vigenereScheme G L p).PerfectlySecret ↔ L ≤ p := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  exact ⟨fun hs => not_lt.mp fun h => not_ciphertextIndist_vigenereScheme h hs,
    vigenereScheme_ciphertextIndist⟩

end Cslib.Crypto.Protocols.PerfectSecrecy
