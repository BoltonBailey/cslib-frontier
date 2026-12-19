/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TLog.MerkleLog.Tree

/-!
# Append-Only RFC 6962 Merkle Logs: Inclusion and Consistency Proofs

This module formalizes RFC 6962 recursive Merkle audit path (`PATH`) and consistency proof
(`PROOF`/`SUBPROOF`) generators ([RFC6962], Sections 2.1.1–2.1.2), the iterative bottom-up
`(fn, sn)` inclusion and consistency verification algorithms of Certificate Transparency v2.0
([RFC9162], Sections 2.1.3.2 & 2.1.4.2, with inclusion proofs also profiled by [C2SPTLogProof]),
and explicit deterministic collision extraction reducing inclusion forgery and log equivocation to
hash collisions. Unpadded RFC 6962 `MTH`, domain separation, tree-root collision extraction, and
`c2sp.org/tlog-tiles` height-`tileHeight` subtree tiling are defined in and re-exported from
`CslibFrontier.Crypto.Protocols.TLog.MerkleLog.Tree`.

**Model and scope.** All operations are parameterized by an arbitrary digest type `D`, a hash
function `H : List UInt8 → D`, and a digest serialization `toBytes : D → List UInt8`. Inclusion
completeness and tiling equivalence require no assumptions on `H` or `toBytes`; consistency
verification checks that every proof digest matches `(toBytes secondRoot).length` (mirroring
RFC 6962 / RFC 9162 fixed-width hash nodes and `Cslib.Crypto.merkleVerify`), so consistency
completeness assumes constant serialized digest length on `H`-outputs. Soundness (explicit
collision extraction) assumes `DigestPairInjective H toBytes`, which holds both under global
pair-concatenation injectivity (`DigestPairInjective.of_injective_append`) and whenever `toBytes`
is injective and `H`-outputs have fixed serialized byte length
(`DigestPairInjective.of_fixed_length`, directly covering exact RFC 6962 `0x01 || l || r`). This
module states deterministic completeness and collision extraction; asymptotic uniform strict-PPT
probabilistic security games and reductions to `Cslib.Crypto.CollisionResistantForOn` live in
`CslibFrontier.Crypto.Protocols.TLog.Security`. Textual/HTTP serialization formats (base64, tile
URL paths, signed checkpoints, and witness cosignatures) are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.TLog.inclusionProof`, `Cslib.Crypto.Protocols.TLog.foldInclusion`,
  `Cslib.Crypto.Protocols.TLog.verifyInclusion`: RFC 6962 Section 2.1.1 inclusion proof generation
  (`PATH`) and [RFC9162] Section 2.1.3.2 / [C2SPTLogProof] bottom-up inclusion verification.
* `Cslib.Crypto.Protocols.TLog.consistencySubproof`,
  `Cslib.Crypto.Protocols.TLog.consistencyProof`, `Cslib.Crypto.Protocols.TLog.foldConsistency`,
  `Cslib.Crypto.Protocols.TLog.evalConsistency`, `Cslib.Crypto.Protocols.TLog.verifyConsistency`:
  RFC 6962 Section 2.1.2 append-only consistency proof generation (`SUBPROOF`/`PROOF`) and
  [RFC9162] Section 2.1.4.2 bottom-up consistency verification.
* `Cslib.Crypto.Protocols.TLog.extractInclusionCollision`,
  `Cslib.Crypto.Protocols.TLog.extractConsistencySubproofCollision`,
  `Cslib.Crypto.Protocols.TLog.extractConsistencyRootCollision`,
  `Cslib.Crypto.Protocols.TLog.extractConsistencyCollision`: explicit deterministic hash-collision
  extractors for forged inclusion openings and inconsistent log extensions.

## Main results

* `Cslib.Crypto.Protocols.TLog.inclusionProof_eq`,
  `Cslib.Crypto.Protocols.TLog.consistencySubproof_eq`,
  `Cslib.Crypto.Protocols.TLog.extractInclusionCollision_eq`,
  `Cslib.Crypto.Protocols.TLog.extractConsistencySubproofCollision_eq`,
  `Cslib.Crypto.Protocols.TLog.extractConsistencyRootCollision_eq`,
  `Cslib.Crypto.Protocols.TLog.extractConsistencyCollision_eq`: public unfolding equations.
* `Cslib.Crypto.Protocols.TLog.foldInclusion_eq_map_snd_foldConsistency`: exact projection identity
  relating `foldInclusion` and `foldConsistency`.
* `Cslib.Crypto.Protocols.TLog.verifyInclusion_inclusionProof`: completeness of RFC 6962
  inclusion proofs for every log and valid leaf index.
* `Cslib.Crypto.Protocols.TLog.verifyConsistency_consistencyProof`: completeness of RFC 6962
  append-only consistency proofs for every log and prefix size `0 < first ≤ leaves.length` under
  constant serialized digest length on `H`-outputs.
* `Cslib.Crypto.Protocols.TLog.extractInclusionCollision_spec`: any accepted inclusion proof for a
  different leaf `leaf' ≠ leaves[index]` explicitly yields an `H`-collision.
* `Cslib.Crypto.Protocols.TLog.extractConsistencyRootCollision_spec`,
  `Cslib.Crypto.Protocols.TLog.extractConsistencyCollision_spec`: any accepted consistency proof
  against a disagreeing prefix root or non-prefix log `L₁ ≠ L₂.take L₁.length` explicitly yields
  an `H`-collision.

## References

* [B. Laurie, A. Langley, E. Kasper, *Certificate Transparency*, RFC 6962][RFC6962],
  Sections 2.1, 2.1.1, 2.1.2, and 2.1.3.
* [B. Laurie, E. Messeri, R. Stradling, *Certificate Transparency Version 2.0*,
  RFC 9162][RFC9162], Sections 2.1.3.2 and 2.1.4.2.
* [Community Cryptography Specification Project, *Tiled Transparency Logs*][C2SPTLogTiles],
  "Merkle Tree" and "Partial Tiles".
* [Community Cryptography Specification Project, *Transparency Log Proofs*][C2SPTLogProof],
  "Format" and "Verifying a tlog proof".
-/

public section

namespace Cslib.Crypto.Protocols.TLog

private theorem largestPowerOfTwoLt_of_gt {m n : ℕ} (hmn : m < n)
    (hkm : largestPowerOfTwoLt n < m) : largestPowerOfTwoLt m = largestPowerOfTwoLt n := by
  have h2 : 2 ≤ n := by omega
  have h2k : n ≤ 2 * largestPowerOfTwoLt n := le_two_mul_largestPowerOfTwoLt h2
  rw [largestPowerOfTwoLt_eq_two_pow_log h2] at hkm h2k ⊢
  exact largestPowerOfTwoLt_eq_of_pow hkm (by omega)

private theorem mth_take_split_of_gt {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {leaves : List (List UInt8)} {m : ℕ} (hmn : m < leaves.length)
    (hkm : largestPowerOfTwoLt leaves.length < m) :
    mth H toBytes (leaves.take m) =
      nodeHash H toBytes
        (mth H toBytes (leaves.take (largestPowerOfTwoLt leaves.length)))
        (mth H toBytes ((leaves.drop (largestPowerOfTwoLt leaves.length)).take
          (m - largestPowerOfTwoLt leaves.length))) := by
  have hk_pos : 0 < largestPowerOfTwoLt leaves.length := largestPowerOfTwoLt_pos (by omega)
  have htake_len : (leaves.take m).length = m := by
    rw [List.length_take]
    omega
  rw [mth_of_two_le H toBytes (by omega), htake_len, largestPowerOfTwoLt_of_gt hmn hkm,
    List.take_take, Nat.min_eq_left hkm.le, List.drop_take]

/-! ### Bit-stepping helpers shared by inclusion and consistency verification -/

private def halveStep (P : ℕ → Prop) [DecidablePred P] (x : ℕ × ℕ) : ℕ × ℕ :=
  if P x.1 then (x.1 / 2, x.2 / 2) else x

private def shiftTrailingZeros (fn sn : ℕ) : ℕ × ℕ :=
  (halveStep (fun n => n ≠ 0 ∧ n % 2 = 0))^[fn] (fn, sn)

private def shiftTrailingOnes (fn sn : ℕ) : ℕ × ℕ :=
  (halveStep (fun n => n % 2 = 1))^[fn] (fn, sn)

private theorem halveStep_iterate_eq_of_le (P : ℕ → Prop) [DecidablePred P] (h0 : ¬ P 0) :
    ∀ (f₁ f₂ a b : ℕ), a ≤ f₁ → a ≤ f₂ →
      (halveStep P)^[f₁] (a, b) = (halveStep P)^[f₂] (a, b)
  | 0, f₂, a, b, h₁, _ => by
    obtain rfl : a = 0 := by omega
    exact (Function.iterate_fixed (by simp [halveStep, h0]) f₂).symm
  | f₁ + 1, 0, a, b, _, h₂ => by
    obtain rfl : a = 0 := by omega
    exact Function.iterate_fixed (by simp [halveStep, h0]) (f₁ + 1)
  | f₁ + 1, f₂ + 1, a, b, h₁, h₂ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases hc : P a
    · have hstep : halveStep P (a, b) = (a / 2, b / 2) := ite_eq_left hc
      rw [hstep]
      exact halveStep_iterate_eq_of_le P h0 f₁ f₂ (a / 2) (b / 2) (by omega) (by omega)
    · have hfix : halveStep P (a, b) = (a, b) := ite_eq_right hc
      rw [hfix, Function.iterate_fixed hfix f₁, Function.iterate_fixed hfix f₂]

private theorem halveStep_iterate_eq (P : ℕ → Prop) [DecidablePred P] (h0 : ¬ P 0) (fn sn : ℕ) :
    (halveStep P)^[fn] (fn, sn) =
      if P fn then (halveStep P)^[fn / 2] (fn / 2, sn / 2) else (fn, sn) := by
  cases fn with
  | zero => simp [h0]
  | succ f =>
    rw [Function.iterate_succ_apply]
    by_cases hc : P (f + 1)
    · have hstep : halveStep P (f + 1, sn) = ((f + 1) / 2, sn / 2) := ite_eq_left hc
      rw [hstep, ite_eq_left hc]
      exact halveStep_iterate_eq_of_le P h0 f ((f + 1) / 2) _ _ (by omega) le_rfl
    · have hfix : halveStep P (f + 1, sn) = (f + 1, sn) := ite_eq_right hc
      rw [hfix, ite_eq_right hc, Function.iterate_fixed hfix f]

private theorem shiftTrailingZeros_eq (fn sn : ℕ) :
    shiftTrailingZeros fn sn =
      if fn ≠ 0 ∧ fn % 2 = 0 then shiftTrailingZeros (fn / 2) (sn / 2) else (fn, sn) :=
  halveStep_iterate_eq (fun n => n ≠ 0 ∧ n % 2 = 0) (by decide) fn sn

private theorem shiftTrailingOnes_eq (fn sn : ℕ) :
    shiftTrailingOnes fn sn =
      if fn % 2 = 1 then shiftTrailingOnes (fn / 2) (sn / 2) else (fn, sn) :=
  halveStep_iterate_eq (fun n => n % 2 = 1) (by decide) fn sn

private theorem halveStep_add_two_pow {P : ℕ → Prop} [DecidablePred P] (h0 : ¬ P 0)
    {I : ℕ → ℕ → Prop} (hI0 : ∀ a, ¬ I 0 a)
    (hper : ∀ k a, I (k + 1) a → (P (2 ^ (k + 1) + a) ↔ P a))
    (hIstep : ∀ k a, I (k + 1) a → P a → I k (a / 2))
    {j fn sn : ℕ} (hI : I j fn) (hlt : fn < 2 ^ j) (hsn : sn < 2 ^ j) :
    let shift := fun a b => (halveStep P)^[a] (a, b)
    let p := shift fn sn
    ∃ t < j, shift (2 ^ j + fn) (2 ^ j + sn) =
        (2 ^ (j - t) + p.1, 2 ^ (j - t) + p.2) ∧
      p.1 < 2 ^ (j - t) ∧ p.2 < 2 ^ (j - t) := by
  induction j generalizing fn sn with
  | zero => exact absurd hI (hI0 fn)
  | succ j ih =>
    by_cases hP : P fn
    · have hP' : P (2 ^ (j + 1) + fn) := (hper j fn hI).mpr hP
      have hdiv : ∀ x, (2 ^ (j + 1) + x) / 2 = 2 ^ j + x / 2 := fun x => by
        rw [Nat.pow_succ]
        omega
      have hstep_fn : (halveStep P)^[fn] (fn, sn) =
          (halveStep P)^[fn / 2] (fn / 2, sn / 2) := by
        rw [halveStep_iterate_eq P h0, ite_eq_left hP]
      have hstep_sum : (halveStep P)^[2 ^ (j + 1) + fn] (2 ^ (j + 1) + fn, 2 ^ (j + 1) + sn) =
          (halveStep P)^[2 ^ j + fn / 2] (2 ^ j + fn / 2, 2 ^ j + sn / 2) := by
        rw [halveStep_iterate_eq P h0, ite_eq_left hP', hdiv, hdiv]
      obtain ⟨t, ht, hrec, h1, h2⟩ := ih (sn := sn / 2) (hIstep j fn hI hP)
        (by rw [Nat.pow_succ] at hlt; omega) (by rw [Nat.pow_succ] at hsn; omega)
      refine ⟨t + 1, by omega, ?_, ?_, ?_⟩
      · simpa only [hstep_sum, hstep_fn, Nat.succ_sub_succ_eq_sub] using hrec
      · simpa only [hstep_fn, Nat.succ_sub_succ_eq_sub] using h1
      · simpa only [hstep_fn, Nat.succ_sub_succ_eq_sub] using h2
    · have hP' : ¬ P (2 ^ (j + 1) + fn) := mt (hper j fn hI).mp hP
      have hfix_fn : (halveStep P)^[fn] (fn, sn) = (fn, sn) := by
        rw [halveStep_iterate_eq P h0, ite_eq_right hP]
      have hfix_sum : (halveStep P)^[2 ^ (j + 1) + fn] (2 ^ (j + 1) + fn, 2 ^ (j + 1) + sn) =
          (2 ^ (j + 1) + fn, 2 ^ (j + 1) + sn) := by
        rw [halveStep_iterate_eq P h0, ite_eq_right hP']
      exact ⟨0, Nat.succ_pos j, by simp only [Nat.sub_zero, hfix_sum, hfix_fn],
        by simpa only [Nat.sub_zero, hfix_fn] using hlt,
        by simpa only [Nat.sub_zero, hfix_fn] using hsn⟩

private theorem shiftTrailingZeros_snd_le (fn sn : ℕ) : (shiftTrailingZeros fn sn).2 ≤ sn := by
  induction fn using Nat.strong_induction_on generalizing sn with
  | ind fn ih =>
    rw [shiftTrailingZeros_eq]
    split_ifs with h
    · exact (ih (fn / 2) (by omega) (sn / 2)).trans (Nat.div_le_self sn 2)
    · exact le_rfl

private theorem shiftTrailingZeros_self_eq (n : ℕ) :
    (shiftTrailingZeros n n).1 = (shiftTrailingZeros n n).2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [shiftTrailingZeros_eq]
    split_ifs with h
    · exact ih (n / 2) (by omega)
    · rfl

private theorem shiftTrailingZeros_of_odd {fn sn : ℕ} (h : fn % 2 = 1) :
    shiftTrailingZeros fn sn = (fn, sn) := by
  rw [shiftTrailingZeros_eq]
  simp only [h, one_ne_zero, and_false, ↓reduceIte]

private theorem shiftTrailingZeros_two_pow (j : ℕ) :
    shiftTrailingZeros (2 ^ j) (2 ^ j) = (1, 1) := by
  induction j with
  | zero =>
    rw [Nat.pow_zero, shiftTrailingZeros_eq]
    simp
  | succ j ih =>
    rw [shiftTrailingZeros_eq]
    have hpos : 2 ^ (j + 1) ≠ 0 := (Nat.two_pow_pos _).ne'
    have heven : 2 ^ (j + 1) % 2 = 0 := by
      rw [Nat.pow_succ]
      omega
    have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by
      rw [Nat.pow_succ]
      omega
    simp only [hpos, ne_eq, not_false_eq_true, heven, and_self, ↓reduceIte, hdiv, ih]

private theorem shiftTrailingZeros_add_two_pow {j fn sn : ℕ} (hpos : 0 < fn) (hlt : fn < 2 ^ j)
    (hsn : sn < 2 ^ j) :
    let p := shiftTrailingZeros fn sn
    ∃ t < j, shiftTrailingZeros (2 ^ j + fn) (2 ^ j + sn) =
        (2 ^ (j - t) + p.1, 2 ^ (j - t) + p.2) ∧
      p.1 < 2 ^ (j - t) ∧ p.2 < 2 ^ (j - t) :=
  halveStep_add_two_pow (P := fun n => n ≠ 0 ∧ n % 2 = 0) (by decide)
    (I := fun k a => 0 < a ∧ a < 2 ^ k)
    (fun _ h => by simp only [Nat.pow_zero] at h; omega)
    (fun k a ha => by rw [Nat.pow_succ]; omega)
    (fun k a ha hP => by rw [Nat.pow_succ] at ha; omega)
    ⟨hpos, hlt⟩ hlt hsn

private theorem shiftTrailingOnes_of_even {fn sn : ℕ} (h : fn % 2 = 0) :
    shiftTrailingOnes fn sn = (fn, sn) := by
  rw [shiftTrailingOnes_eq]
  simp only [h, zero_ne_one, ↓reduceIte]

private theorem shiftTrailingOnes_lt {fn sn : ℕ} (h : fn < sn) :
    (shiftTrailingOnes fn sn).1 < (shiftTrailingOnes fn sn).2 := by
  induction fn using Nat.strong_induction_on generalizing sn with
  | ind fn ih =>
    rw [shiftTrailingOnes_eq]
    split_ifs with hmod
    · exact ih (fn / 2) (by omega) (by omega)
    · exact h

private theorem shiftTrailingOnes_pow_sub_one {j r : ℕ} (hr : r < 2 ^ j) :
    shiftTrailingOnes (2 ^ j - 1) (2 ^ j + r) = (0, 1) := by
  induction j generalizing r with
  | zero =>
    obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
    exact shiftTrailingOnes_of_even rfl
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [shiftTrailingOnes_eq, ite_eq_left (by rw [Nat.pow_succ]; omega : (2 ^ (j + 1) - 1) % 2 = 1),
      show (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 by rw [Nat.pow_succ]; omega,
      show (2 ^ (j + 1) + r) / 2 = 2 ^ j + r / 2 by rw [Nat.pow_succ]; omega]
    exact ih (by rw [Nat.pow_succ] at hr; omega)

private theorem shiftTrailingOnes_lt_two_pow {j fn sn : ℕ} (hfn : fn < 2 ^ j - 1)
    (hlo : 2 ^ j ≤ sn) (hhi : sn < 2 ^ (j + 1)) :
    let p := shiftTrailingOnes fn (2 ^ j - 1)
    let q := shiftTrailingOnes fn sn
    ∃ t < j, p = (fn / 2 ^ t, 2 ^ (j - t) - 1) ∧ q = (fn / 2 ^ t, sn / 2 ^ t) ∧
      fn / 2 ^ t < 2 ^ (j - t) ∧ 2 ^ (j - t) ≤ sn / 2 ^ t ∧ sn / 2 ^ t < 2 ^ (j - t + 1) := by
  induction j generalizing fn sn with
  | zero => simp at hfn
  | succ j ih =>
    by_cases hmod : fn % 2 = 1
    · have hdivk : (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 := by
        have := Nat.one_le_two_pow (n := j)
        rw [Nat.pow_succ]
        omega
      obtain ⟨t, ht, hp, hq, h1, h2, h3⟩ := ih (fn := fn / 2) (sn := sn / 2)
        (by rw [Nat.pow_succ] at hfn; omega) (by rw [Nat.pow_succ] at hlo; omega)
        (by rw [Nat.pow_succ, Nat.pow_succ] at hhi; omega)
      refine ⟨t + 1, by omega, ?_⟩
      rw [shiftTrailingOnes_eq fn (2 ^ (j + 1) - 1), shiftTrailingOnes_eq fn sn,
        ite_eq_left hmod, ite_eq_left hmod, hdivk]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact ⟨hp, hq, h1, h2, by rwa [Nat.pow_succ'] at h3⟩
    · refine ⟨0, Nat.succ_pos j, ?_⟩
      simp only [Nat.sub_zero, Nat.pow_zero, Nat.div_one,
        shiftTrailingOnes_of_even (by omega : fn % 2 = 0)]
      exact ⟨trivial, trivial, by omega, hlo, hhi⟩

private theorem shiftTrailingOnes_add_two_pow {j fn sn : ℕ} (hfn : fn < 2 ^ j - 1)
    (hsn : sn < 2 ^ j) :
    let p := shiftTrailingOnes fn sn
    ∃ t < j, shiftTrailingOnes (2 ^ j + fn) (2 ^ j + sn) =
      (2 ^ (j - t) + p.1, 2 ^ (j - t) + p.2) ∧ p.1 < 2 ^ (j - t) ∧ p.2 < 2 ^ (j - t) :=
  halveStep_add_two_pow (P := fun n => n % 2 = 1) (by decide)
    (I := fun k a => a < 2 ^ k - 1)
    (fun _ h => by simp only [Nat.pow_zero] at h; omega)
    (fun k a _ => by rw [Nat.pow_succ]; omega)
    (fun k a ha _ => by rw [Nat.pow_succ] at ha; have := Nat.one_le_two_pow (n := k); omega)
    hfn (by omega) hsn

/-- Direction sequence (`true` = sibling on the left, `false` = sibling on the right) generated
by the Certificate Transparency v2.0 ([RFC9162], Sections 2.1.3.2 & 2.1.4.2) bottom-up `(fn, sn)`
bit-stepping machine. -/
private def pathDirs (fn sn : ℕ) : List Bool :=
  if sn = 0 then
    []
  else if fn % 2 = 1 ∨ fn = sn then
    let p := shiftTrailingZeros fn sn
    true :: pathDirs (p.1 / 2) (p.2 / 2)
  else
    false :: pathDirs (fn / 2) (sn / 2)
termination_by sn
decreasing_by
  · have hle := shiftTrailingZeros_snd_le fn sn
    omega
  · omega

private theorem pathDirs_zero_right (fn : ℕ) : pathDirs fn 0 = [] := by
  rw [pathDirs]
  simp

private theorem pathDirs_ne_nil_of_pos {fn sn : ℕ} (h : 0 < sn) : pathDirs fn sn ≠ [] := by
  rw [pathDirs]
  have hne : sn ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  split_ifs <;> exact List.cons_ne_nil _ _

private theorem pathDirs_lt_two_pow {j fn sn : ℕ} (hfn : fn < 2 ^ j)
    (hlo : 2 ^ j ≤ sn) (hhi : sn < 2 ^ (j + 1)) :
    pathDirs fn sn = pathDirs fn (2 ^ j - 1) ++ [false] := by
  induction j generalizing fn sn with
  | zero =>
    have hfn0 : fn = 0 := by
      simp at hfn
      omega
    have hsn1 : sn = 1 := by
      simp at hlo hhi
      omega
    subst hfn0 hsn1
    rw [pathDirs]
    simp [pathDirs_zero_right]
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hsn_ne : sn ≠ 0 := by omega
    have hk_ne : 2 ^ (j + 1) - 1 ≠ 0 := by
      rw [Nat.pow_succ]
      omega
    have hdivk : (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 := by
      rw [Nat.pow_succ]
      omega
    have hfn_ne_sn : fn ≠ sn := by omega
    have hfn_ne_k : fn % 2 = 0 → fn ≠ 2 ^ (j + 1) - 1 := by
      intro heven
      rw [Nat.pow_succ]
      omega
    conv_lhs => rw [pathDirs]
    conv_rhs => rw [pathDirs]
    simp only [hsn_ne, hk_ne, ↓reduceIte]
    by_cases hmod : fn % 2 = 1
    · simp only [hmod, true_or, ↓reduceIte, shiftTrailingZeros_of_odd hmod, hdivk, List.cons_append]
      congr 1
      exact ih (by rw [Nat.pow_succ] at hfn; omega) (by rw [Nat.pow_succ] at hlo; omega)
        (by rw [Nat.pow_succ, Nat.pow_succ] at hhi; omega)
    · have heven : fn % 2 = 0 := by omega
      have hne_k := hfn_ne_k heven
      simp only [hmod, hfn_ne_sn, hne_k, or_self, ↓reduceIte, hdivk, List.cons_append]
      congr 1
      exact ih (by rw [Nat.pow_succ] at hfn; omega) (by rw [Nat.pow_succ] at hlo; omega)
        (by rw [Nat.pow_succ, Nat.pow_succ] at hhi; omega)

private theorem pathDirs_add_two_pow {j fn sn : ℕ} (hle : fn ≤ sn) (hsn : sn < 2 ^ j) :
    pathDirs (2 ^ j + fn) (2 ^ j + sn) = pathDirs fn sn ++ [true] := by
  have hdiv : ∀ k x, (2 ^ (k + 1) + x) / 2 = 2 ^ k + x / 2 := fun k x => by
    rw [Nat.pow_succ]
    omega
  induction j using Nat.strong_induction_on generalizing fn sn with
  | ind j ih =>
    by_cases hsn0 : sn = 0
    · subst hsn0
      obtain rfl : fn = 0 := by omega
      rw [pathDirs]
      simp only [Nat.add_zero, (Nat.two_pow_pos j).ne', ↓reduceIte, or_true,
        shiftTrailingZeros_two_pow, show (1 : ℕ) / 2 = 0 from rfl, pathDirs_zero_right,
        List.nil_append]
    · cases j with
      | zero =>
        simp only [Nat.pow_zero] at hsn
        omega
      | succ j' =>
        have hmod_eq : (2 ^ (j' + 1) + fn) % 2 = fn % 2 := by
          rw [Nat.pow_succ]
          omega
        conv_lhs => rw [pathDirs]
        conv_rhs => rw [pathDirs]
        simp only [show 2 ^ (j' + 1) + sn ≠ 0 by omega, hsn0, ↓reduceIte, hmod_eq,
          Nat.add_left_cancel_iff]
        by_cases hcond : fn % 2 = 1 ∨ fn = sn
        · simp only [hcond, ↓reduceIte, List.cons_append]
          congr 1
          by_cases hodd : fn % 2 = 1
          · simp only [shiftTrailingZeros_of_odd hodd,
              shiftTrailingZeros_of_odd (by omega : (2 ^ (j' + 1) + fn) % 2 = 1), hdiv]
            exact ih j' (by omega) (by omega) (by rw [Nat.pow_succ] at hsn; omega)
          · have hfn_eq_sn : fn = sn := by omega
            obtain ⟨t, ht, hst, _, h2⟩ := shiftTrailingZeros_add_two_pow (j := j' + 1)
              (fn := fn) (sn := sn) (by omega) (by omega) hsn
            have hsub_eq : j' + 1 - t = (j' - t) + 1 := by omega
            have hst_eq : (shiftTrailingZeros fn sn).1 = (shiftTrailingZeros fn sn).2 :=
              hfn_eq_sn ▸ shiftTrailingZeros_self_eq sn
            rw [hst, hsub_eq, hdiv, hdiv]
            exact ih (j' - t) (by omega) (by omega)
              (by rw [hsub_eq, Nat.pow_succ] at h2; omega)
        · simp only [hcond, ↓reduceIte, hdiv, List.cons_append]
          congr 1
          exact ih j' (by omega) (by omega) (by rw [Nat.pow_succ] at hsn; omega)

private theorem pathDirs_of_lt_largestPowerOfTwoLt {index n : ℕ} (h2 : 2 ≤ n)
    (hik : index < largestPowerOfTwoLt n) :
    pathDirs index (n - 1) = pathDirs index (largestPowerOfTwoLt n - 1) ++ [false] := by
  have hk_eq := largestPowerOfTwoLt_eq_two_pow_log h2
  have hlt := largestPowerOfTwoLt_lt (n := n) (by omega)
  have h2k := le_two_mul_largestPowerOfTwoLt h2
  have h := pathDirs_lt_two_pow (j := Nat.log 2 (n - 1)) (fn := index) (sn := n - 1)
    (by omega) (by omega) (by rw [Nat.pow_succ']; omega)
  simpa only [← hk_eq] using h

private theorem pathDirs_of_ge_largestPowerOfTwoLt {index n : ℕ} (h2 : 2 ≤ n)
    (hki : largestPowerOfTwoLt n ≤ index) (hi : index < n) :
    pathDirs index (n - 1) =
      pathDirs (index - largestPowerOfTwoLt n) (n - largestPowerOfTwoLt n - 1) ++ [true] := by
  have hk_eq := largestPowerOfTwoLt_eq_two_pow_log h2
  have h2k := le_two_mul_largestPowerOfTwoLt h2
  have h := pathDirs_add_two_pow (j := Nat.log 2 (n - 1))
    (fn := index - largestPowerOfTwoLt n) (sn := n - largestPowerOfTwoLt n - 1)
    (by omega) (by omega)
  have h1 : 2 ^ Nat.log 2 (n - 1) + (index - largestPowerOfTwoLt n) = index := by omega
  have h2' : 2 ^ Nat.log 2 (n - 1) + (n - largestPowerOfTwoLt n - 1) = n - 1 := by omega
  rwa [h1, h2'] at h

/-! ### Inclusion proofs (RFC 6962 Section 2.1.1 and `c2sp.org/tlog-proof`) -/

/-- RFC 6962 Section 2.1.1 Merkle audit path (inclusion proof) for leaf `index` in `leaves`,
ordered from the leaf's sibling up to the root's child sibling. Returns `[]` when
`leaves.length ≤ 1` or `leaves.length ≤ index`. -/
@[expose] def inclusionProof {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) (index : ℕ) : List D :=
  Nat.rec (motive := fun _ => List (List UInt8) → ℕ → List D)
    (fun _ _ => [])
    (fun _ ih l i =>
      if l.length ≤ 1 ∨ l.length ≤ i then
        []
      else
        let k := largestPowerOfTwoLt l.length
        if i < k then
          ih (l.take k) i ++ [mth H toBytes (l.drop k)]
        else
          ih (l.drop k) (i - k) ++ [mth H toBytes (l.take k)])
    leaves.length leaves index

private def inclusionProofFuel {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ℕ → List (List UInt8) → ℕ → List D
  | 0, _, _ => []
  | fuel + 1, l, i =>
    if l.length ≤ 1 ∨ l.length ≤ i then
      []
    else
      let k := largestPowerOfTwoLt l.length
      if i < k then
        inclusionProofFuel H toBytes fuel (l.take k) i ++ [mth H toBytes (l.drop k)]
      else
        inclusionProofFuel H toBytes fuel (l.drop k) (i - k) ++ [mth H toBytes (l.take k)]

private theorem inclusionProof_eq_fuel {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) (index : ℕ) :
    inclusionProof H toBytes leaves index =
      inclusionProofFuel H toBytes leaves.length leaves index := by
  unfold inclusionProof
  generalize leaves.length = fuel
  induction fuel generalizing leaves index with
  | zero => rfl
  | succ f ih =>
    change (if leaves.length ≤ 1 ∨ leaves.length ≤ index then [] else _) =
      inclusionProofFuel H toBytes (f + 1) leaves index
    rw [inclusionProofFuel]
    split_ifs <;> simp [ih]

private theorem inclusionProofFuel_eq_of_le {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (f₁ f₂ : ℕ) (l : List (List UInt8)) (i : ℕ), l.length ≤ f₁ → l.length ≤ f₂ →
      inclusionProofFuel H toBytes f₁ l i = inclusionProofFuel H toBytes f₂ l i
  | 0, f₂, l, i, h₁, _ => by
    have h0 : l.length ≤ 1 := by omega
    cases f₂ with
    | zero => rfl
    | succ f₂ => simp [inclusionProofFuel, h0]
  | f₁ + 1, 0, l, i, _, h₂ => by
    have h0 : l.length ≤ 1 := by omega
    simp [inclusionProofFuel, h0]
  | f₁ + 1, f₂ + 1, l, i, h₁, h₂ => by
    simp only [inclusionProofFuel]
    split_ifs with hbad hik
    · rfl
    · have hlt := largestPowerOfTwoLt_lt (n := l.length) (by omega)
      congr 1
      exact inclusionProofFuel_eq_of_le H toBytes f₁ f₂ _ _
        (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
    · have hpos := largestPowerOfTwoLt_pos (n := l.length) (by omega)
      congr 1
      exact inclusionProofFuel_eq_of_le H toBytes f₁ f₂ _ _
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)

/-- Recursive unfolding equation for RFC 6962 Section 2.1.1 `inclusionProof`, matching the
`PATH(index, leaves)` specification. -/
theorem inclusionProof_eq {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) (index : ℕ) :
    inclusionProof H toBytes leaves index =
      if leaves.length ≤ 1 ∨ leaves.length ≤ index then
        []
      else
        let k := largestPowerOfTwoLt leaves.length
        if index < k then
          inclusionProof H toBytes (leaves.take k) index ++ [mth H toBytes (leaves.drop k)]
        else
          inclusionProof H toBytes (leaves.drop k) (index - k) ++
            [mth H toBytes (leaves.take k)] := by
  by_cases hbad : leaves.length ≤ 1 ∨ leaves.length ≤ index
  · rw [ite_eq_left hbad, inclusionProof_eq_fuel]
    cases hn : leaves.length with
    | zero => rfl
    | succ f =>
      rw [inclusionProofFuel, ite_eq_left (by omega)]
  · rw [ite_eq_right hbad, inclusionProof_eq_fuel]
    obtain ⟨f, hf⟩ : ∃ f, leaves.length = f + 1 := ⟨leaves.length - 1, by omega⟩
    rw [hf, inclusionProofFuel,
      ite_eq_right (by omega : ¬ (leaves.length ≤ 1 ∨ leaves.length ≤ index))]
    dsimp only
    rw [← hf]
    by_cases hik : index < largestPowerOfTwoLt leaves.length
    · simp only [hik, ↓reduceIte, inclusionProof_eq_fuel]
      have hlt := largestPowerOfTwoLt_lt (n := leaves.length) (by omega)
      congr 1
      exact inclusionProofFuel_eq_of_le H toBytes f _ _ _
        (by rw [List.length_take]; omega) le_rfl
    · simp only [hik, ↓reduceIte, inclusionProof_eq_fuel]
      have hpos := largestPowerOfTwoLt_pos (n := leaves.length) (by omega)
      congr 1
      exact inclusionProofFuel_eq_of_le H toBytes f _ _ _
        (by rw [List.length_drop]; omega) le_rfl

/-- Bottom-up RFC 9162 Section 2.1.3.2 `(fn, sn)` inclusion proof fold returning the candidate
Merkle root (or `none` on malformed proof length). -/
@[expose] def foldInclusion {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ℕ → ℕ → D → List D → Option D
  | _, sn, r, [] => if sn = 0 then some r else none
  | fn, sn, r, p :: rest =>
    if sn = 0 then
      none
    else if fn % 2 = 1 ∨ fn = sn then
      let q := (fun x : ℕ × ℕ =>
        if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[fn] (fn, sn)
      foldInclusion H toBytes (q.1 / 2) (q.2 / 2) (nodeHash H toBytes p r) rest
    else
      foldInclusion H toBytes (fn / 2) (sn / 2) (nodeHash H toBytes r p) rest

/-- Verify a Merkle inclusion proof binding `leaf` at zero-based position `index` in a log of
`size` entries to `root`, using the bottom-up `(fn, sn)` verification algorithm of Certificate
Transparency v2.0 ([RFC9162], Section 2.1.3.2) and [C2SPTLogProof]. -/
@[expose] def verifyInclusion {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (index size : ℕ) (leaf : List UInt8) (proof : List D)
    (root : D) : Bool :=
  if size ≤ index then
    false
  else
    foldInclusion H toBytes index (size - 1) (leafHash H leaf) proof == some root

/-- Inclusion verification rejects any index out of bounds (`size ≤ index`), including `size = 0`.
-/
@[simp, scoped grind =]
theorem verifyInclusion_of_le {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) {index size : ℕ} (h : size ≤ index)
    (leaf : List UInt8) (proof : List D) (root : D) :
    verifyInclusion H toBytes index size leaf proof root = false := by
  simp only [verifyInclusion, h, ↓reduceIte]

/-- Bottom-up RFC 9162 Section 2.1.4.2 `(fn, sn)` consistency-subproof fold. -/
@[expose] def foldConsistency {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ℕ → ℕ → D → D → List D → Option (D × D)
  | _, sn, fr, sr, [] => if sn = 0 then some (fr, sr) else none
  | fn, sn, fr, sr, c :: rest =>
    if sn = 0 then
      none
    else if fn % 2 = 1 ∨ fn = sn then
      let q := (fun x : ℕ × ℕ =>
        if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[fn] (fn, sn)
      foldConsistency H toBytes (q.1 / 2) (q.2 / 2)
        (nodeHash H toBytes c fr) (nodeHash H toBytes c sr) rest
    else
      foldConsistency H toBytes (fn / 2) (sn / 2) fr (nodeHash H toBytes sr c) rest

/-- `foldInclusion` is identically the second-component projection of `foldConsistency` for any
first-root accumulator `fr`. -/
theorem foldInclusion_eq_map_snd_foldConsistency {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (fn sn : ℕ) (fr sr : D) (proof : List D) :
    foldInclusion H toBytes fn sn sr proof =
      (foldConsistency H toBytes fn sn fr sr proof).map Prod.snd := by
  induction proof generalizing fn sn fr sr with
  | nil =>
    simp only [foldInclusion, foldConsistency]
    split_ifs <;> rfl
  | cons p rest ih =>
    simp only [foldInclusion, foldConsistency]
    by_cases h0 : sn = 0
    · simp [h0]
    · by_cases h1 : fn % 2 = 1 ∨ fn = sn
      · simp only [h0, h1, ↓reduceIte]
        exact ih _ _ _ _
      · simp only [h0, h1, ↓reduceIte]
        exact ih _ _ _ _

/-- Any second-root output of `foldConsistency` is either the initial `sr` or an `H`-output. -/
theorem foldConsistency_snd_mem_or_hash {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (proof : List D) (fn sn : ℕ) (fr sr : D) {a b : D}
    (h : foldConsistency H toBytes fn sn fr sr proof = some (a, b)) :
    b = sr ∨ ∃ w, b = H w := by
  induction proof generalizing fn sn fr sr with
  | nil =>
    simp only [foldConsistency] at h
    split_ifs at h
    cases h
    exact Or.inl rfl
  | cons c rest ih =>
    simp only [foldConsistency] at h
    split_ifs at h <;> exact (ih _ _ _ _ h).elim (fun e => Or.inr ⟨_, e⟩) Or.inr

private def foldConsistencyWithDirs {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) : D → D → List Bool → List D → Option (D × D)
  | fr, sr, [], [] => some (fr, sr)
  | fr, sr, true :: ds, c :: cs =>
    foldConsistencyWithDirs H toBytes (nodeHash H toBytes c fr) (nodeHash H toBytes c sr) ds cs
  | fr, sr, false :: ds, c :: cs =>
    foldConsistencyWithDirs H toBytes fr (nodeHash H toBytes sr c) ds cs
  | _, _, _, _ => none

private theorem foldConsistency_eq_foldConsistencyWithDirs {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (fn sn : ℕ) (fr sr : D) (proof : List D) :
    foldConsistency H toBytes fn sn fr sr proof =
      foldConsistencyWithDirs H toBytes fr sr (pathDirs fn sn) proof := by
  induction proof generalizing fn sn fr sr with
  | nil =>
    rw [foldConsistency, pathDirs]
    split_ifs <;> rfl
  | cons c rest ih =>
    rw [foldConsistency, pathDirs]
    split_ifs with h0 hcond
    · rfl
    · exact ih _ _ _ _
    · exact ih _ _ _ _

private theorem foldConsistencyWithDirs_append_singleton {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (fr sr : D) (ds : List Bool) (b : Bool) (cs : List D) (sib : D) :
    foldConsistencyWithDirs H toBytes fr sr (ds ++ [b]) (cs ++ [sib]) =
      (foldConsistencyWithDirs H toBytes fr sr ds cs).map
        (fun p => if b then (nodeHash H toBytes sib p.1, nodeHash H toBytes sib p.2)
          else (p.1, nodeHash H toBytes p.2 sib)) := by
  induction ds generalizing fr sr cs with
  | nil =>
    cases cs with
    | nil => cases b <;> rfl
    | cons c cs' => cases b <;> simp [foldConsistencyWithDirs]
  | cons d ds' ih =>
    cases cs with
    | nil => cases d <;> simp [foldConsistencyWithDirs]
    | cons c cs' => cases d <;> exact ih _ _ cs'

private theorem foldConsistencyWithDirs_nil_of_ne_nil {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (fr sr : D) {ds : List Bool} (h : ds ≠ []) :
    foldConsistencyWithDirs H toBytes fr sr ds [] = none := by
  cases ds with
  | nil => exact absurd rfl h
  | cons d _ => cases d <;> rfl

private def foldWithDirs {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (r : D) (ds : List Bool) (ps : List D) : Option D :=
  (foldConsistencyWithDirs H toBytes r r ds ps).map Prod.snd

private theorem foldInclusion_eq_foldWithDirs {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (fn sn : ℕ) (r : D) (proof : List D) :
    foldInclusion H toBytes fn sn r proof = foldWithDirs H toBytes r (pathDirs fn sn) proof := by
  rw [foldInclusion_eq_map_snd_foldConsistency, foldConsistency_eq_foldConsistencyWithDirs,
    foldWithDirs]

private theorem foldWithDirs_append_singleton {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (r : D) (ds : List Bool) (b : Bool) (ps : List D) (sib : D) :
    foldWithDirs H toBytes r (ds ++ [b]) (ps ++ [sib]) =
      (foldWithDirs H toBytes r ds ps).map
        (fun acc => if b then nodeHash H toBytes sib acc else nodeHash H toBytes acc sib) := by
  simp only [foldWithDirs, foldConsistencyWithDirs_append_singleton, Option.map_map]
  congr 1
  funext p
  cases b <;> rfl

private theorem foldInclusion_inclusionProof {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) {index : ℕ}
    (hi : index < leaves.length) :
    foldInclusion H toBytes index (leaves.length - 1) (leafHash H leaves[index])
      (inclusionProof H toBytes leaves index) = some (mth H toBytes leaves) := by
  induction hn : leaves.length using Nat.strong_induction_on generalizing leaves index with
  | ind n ih =>
    by_cases h1 : n ≤ 1
    · match leaves with
      | [x] =>
        have hi0 : index = 0 := by
          simp at hi
          omega
        subst hi0
        have hn1 : n = 1 := by simpa using hn.symm
        subst hn1
        rw [inclusionProof_eq]
        simp [foldInclusion]
      | [] => simp at hi
      | _ :: _ :: _ =>
        simp at hn
        omega
    · have h2 : 2 ≤ n := by omega
      let k := largestPowerOfTwoLt n
      have hpos : 0 < k := largestPowerOfTwoLt_pos h2
      have hlt : k < n := largestPowerOfTwoLt_lt (by omega)
      have hnot : ¬ (leaves.length ≤ 1 ∨ leaves.length ≤ index) := by omega
      rw [inclusionProof_eq, ite_eq_right hnot, mth_of_two_le H toBytes (by omega)]
      simp only [hn, foldInclusion_eq_foldWithDirs]
      by_cases hik : index < k
      · rw [ite_eq_left hik, pathDirs_of_lt_largestPowerOfTwoLt h2 hik,
          foldWithDirs_append_singleton, ← foldInclusion_eq_foldWithDirs]
        have hlen_l : (leaves.take k).length = k := by
          rw [List.length_take, hn]
          omega
        have hget : leaves[index] = (leaves.take k)[index]'(by omega) := by
          simp [List.getElem_take]
        have hrec := ih k hlt (leaves.take k) (index := index) (by omega) hlen_l
        dsimp only [k] at hrec
        rw [hget, hrec]
        rfl
      · rw [ite_eq_right hik, pathDirs_of_ge_largestPowerOfTwoLt h2 (by omega) (by omega),
          foldWithDirs_append_singleton, ← foldInclusion_eq_foldWithDirs]
        have hlen_r : (leaves.drop k).length = n - k := by
          rw [List.length_drop, hn]
        have hget : leaves[index] = (leaves.drop k)[index - k]'(by omega) := by
          simp only [List.getElem_drop]
          congr 1
          omega
        have hrec := ih (n - k) (by omega) (leaves.drop k) (index := index - k) (by omega) hlen_r
        dsimp only [k] at hrec
        rw [hget, hrec]
        rfl

/-- **Completeness of inclusion proofs** ([RFC6962], Section 2.1.1; [C2SPTLogProof]): for every
log `leaves` and valid index `index < leaves.length`, `inclusionProof` verifies against
`mth leaves`. -/
theorem verifyInclusion_inclusionProof {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) {index : ℕ}
    (hi : index < leaves.length) :
    verifyInclusion H toBytes index leaves.length leaves[index]
      (inclusionProof H toBytes leaves index) (mth H toBytes leaves) = true := by
  have hnot : ¬ leaves.length ≤ index := by omega
  unfold verifyInclusion
  simp only [hnot, ↓reduceIte, beq_iff_eq]
  exact foldInclusion_inclusionProof H toBytes leaves hi

/-! ### Append-only consistency proofs (RFC 6962 Section 2.1.2) -/

/-- RFC 6962 Section 2.1.2 recursive consistency subproof `SUBPROOF(first, leaves, complete)`.
When `complete = true`, `mth (leaves.take first)` is already known to the verifier and omitted at
the base case `first = leaves.length`. -/
@[expose] def consistencySubproof {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (first : ℕ) (leaves : List (List UInt8)) (complete : Bool) : List D :=
  Nat.rec (motive := fun _ => ℕ → List (List UInt8) → Bool → List D)
    (fun _ _ _ => [])
    (fun _ ih m l b =>
      if m = 0 ∨ l.length < m then
        []
      else if m = l.length then
        if b then [] else [mth H toBytes l]
      else
        let k := largestPowerOfTwoLt l.length
        if m ≤ k then
          ih m (l.take k) b ++ [mth H toBytes (l.drop k)]
        else
          ih (m - k) (l.drop k) false ++ [mth H toBytes (l.take k)])
    leaves.length first leaves complete

private def consistencySubproofFuel {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ℕ → ℕ → List (List UInt8) → Bool → List D
  | 0, _, _, _ => []
  | fuel + 1, m, l, b =>
    if m = 0 ∨ l.length < m then
      []
    else if m = l.length then
      if b then [] else [mth H toBytes l]
    else
      let k := largestPowerOfTwoLt l.length
      if m ≤ k then
        consistencySubproofFuel H toBytes fuel m (l.take k) b ++ [mth H toBytes (l.drop k)]
      else
        consistencySubproofFuel H toBytes fuel (m - k) (l.drop k) false ++
          [mth H toBytes (l.take k)]

private theorem consistencySubproof_eq_fuel {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (first : ℕ) (leaves : List (List UInt8)) (complete : Bool) :
    consistencySubproof H toBytes first leaves complete =
      consistencySubproofFuel H toBytes leaves.length first leaves complete := by
  unfold consistencySubproof
  generalize leaves.length = fuel
  induction fuel generalizing first leaves complete with
  | zero => rfl
  | succ f ih =>
    change (if first = 0 ∨ leaves.length < first then [] else _) =
      consistencySubproofFuel H toBytes (f + 1) first leaves complete
    rw [consistencySubproofFuel]
    split_ifs <;> simp [ih]

private theorem consistencySubproofFuel_eq_of_le {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (f₁ f₂ m : ℕ) (l : List (List UInt8)) (b : Bool), l.length ≤ f₁ → l.length ≤ f₂ →
      consistencySubproofFuel H toBytes f₁ m l b = consistencySubproofFuel H toBytes f₂ m l b
  | 0, f₂, m, l, b, h₁, _ => by
    have hl0 : l.length = 0 := by omega
    cases f₂ with
    | zero => rfl
    | succ f₂ =>
      simp only [consistencySubproofFuel, hl0]
      have hbad : m = 0 ∨ 0 < m := by omega
      simp [hbad]
  | f₁ + 1, 0, m, l, b, _, h₂ => by
    have hl0 : l.length = 0 := by omega
    simp only [consistencySubproofFuel, hl0]
    have hbad : m = 0 ∨ 0 < m := by omega
    simp [hbad]
  | f₁ + 1, f₂ + 1, m, l, b, h₁, h₂ => by
    simp only [consistencySubproofFuel]
    by_cases hbad : m = 0 ∨ l.length < m
    · simp only [hbad, ↓reduceIte]
    · simp only [hbad, ↓reduceIte]
      by_cases heq : m = l.length
      · simp only [heq, ↓reduceIte]
      · simp only [heq, ↓reduceIte]
        have h2 : 2 ≤ l.length := by omega
        have hlt := largestPowerOfTwoLt_lt (n := l.length) (by omega)
        have hpos := largestPowerOfTwoLt_pos h2
        by_cases hmk : m ≤ largestPowerOfTwoLt l.length
        · simp only [hmk, ↓reduceIte]
          congr 1
          exact consistencySubproofFuel_eq_of_le H toBytes f₁ f₂ _ _ _
            (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
        · simp only [hmk, ↓reduceIte]
          congr 1
          exact consistencySubproofFuel_eq_of_le H toBytes f₁ f₂ _ _ _
            (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)

/-- Recursive unfolding equation for RFC 6962 Section 2.1.2 `consistencySubproof`, matching the
`SUBPROOF(first, leaves, complete)` specification. -/
theorem consistencySubproof_eq {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (first : ℕ) (leaves : List (List UInt8)) (complete : Bool) :
    consistencySubproof H toBytes first leaves complete =
      if first = 0 ∨ leaves.length < first then
        []
      else if first = leaves.length then
        if complete then [] else [mth H toBytes leaves]
      else
        let k := largestPowerOfTwoLt leaves.length
        if first ≤ k then
          consistencySubproof H toBytes first (leaves.take k) complete ++
            [mth H toBytes (leaves.drop k)]
        else
          consistencySubproof H toBytes (first - k) (leaves.drop k) false ++
            [mth H toBytes (leaves.take k)] := by
  by_cases hbad : first = 0 ∨ leaves.length < first
  · rw [ite_eq_left hbad, consistencySubproof_eq_fuel]
    cases hn : leaves.length with
    | zero => rfl
    | succ f => rw [consistencySubproofFuel, ite_eq_left hbad]
  · by_cases heq : first = leaves.length
    · rw [ite_eq_right hbad, ite_eq_left heq, consistencySubproof_eq_fuel]
      obtain ⟨f, hf⟩ : ∃ f, leaves.length = f + 1 := ⟨leaves.length - 1, by omega⟩
      rw [hf, consistencySubproofFuel, ite_eq_right hbad, ite_eq_left heq]
    · rw [ite_eq_right hbad, ite_eq_right heq, consistencySubproof_eq_fuel]
      obtain ⟨f, hf⟩ : ∃ f, leaves.length = f + 1 := ⟨leaves.length - 1, by omega⟩
      rw [hf, consistencySubproofFuel,
        ite_eq_right (by omega : ¬ (first = 0 ∨ leaves.length < first)),
        ite_eq_right (by omega : ¬ first = leaves.length)]
      dsimp only
      rw [← hf]
      by_cases hmk : first ≤ largestPowerOfTwoLt leaves.length
      · simp only [hmk, ↓reduceIte, consistencySubproof_eq_fuel]
        have hlt := largestPowerOfTwoLt_lt (n := leaves.length) (by omega)
        congr 1
        exact consistencySubproofFuel_eq_of_le H toBytes f _ _ _ _
          (by rw [List.length_take]; omega) le_rfl
      · simp only [hmk, ↓reduceIte, consistencySubproof_eq_fuel]
        have hpos := largestPowerOfTwoLt_pos (n := leaves.length) (by omega)
        congr 1
        exact consistencySubproofFuel_eq_of_le H toBytes f _ _ _ _
          (by rw [List.length_drop]; omega) le_rfl

/-- RFC 6962 Section 2.1.2 Merkle consistency proof `PROOF(first, leaves)` certifying that the
first `first` entries of `leaves` form a prefix of `leaves`. -/
@[expose] def consistencyProof {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) (first : ℕ) : List D :=
  consistencySubproof H toBytes first leaves true

/-- Verify a Merkle consistency proof certifying that a log of size `first` with root `firstRoot`
is an append-only prefix of a log of size `second` with root `secondRoot` (`0 < first ≤ second`),
using the bottom-up `(fn, sn)` verification algorithm of Certificate Transparency v2.0
([RFC9162], Section 2.1.4.2) and checking that every proof digest matches
`(toBytes secondRoot).length` (mirroring RFC 6962 / RFC 9162 fixed-width hash nodes and
`Cslib.Crypto.merkleVerify`). -/
@[expose] def verifyConsistency {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (first second : ℕ) (firstRoot secondRoot : D)
    (proof : List D) : Bool :=
  if first = 0 ∨ second < first then
    false
  else if first = second then
    proof.isEmpty && (firstRoot == secondRoot)
  else
    proof.all (fun c => (toBytes c).length == (toBytes secondRoot).length) &&
      let proof' := if isPowerOfTwo first then firstRoot :: proof else proof
      match proof' with
      | [] => false
      | c :: rest =>
        let p := (fun x : ℕ × ℕ =>
          if x.1 % 2 = 1 then (x.1 / 2, x.2 / 2) else x)^[first - 1] (first - 1, second - 1)
        foldConsistency H toBytes p.1 p.2 c c rest == some (firstRoot, secondRoot)

/-- Consistency verification requires `first > 0`. -/
@[simp, scoped grind =]
theorem verifyConsistency_zero_left {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (second : ℕ) (firstRoot secondRoot : D) (proof : List D) :
    verifyConsistency H toBytes 0 second firstRoot secondRoot proof = false := by
  simp [verifyConsistency]

/-- Consistency verification rejects `second < first`. -/
@[simp, scoped grind =]
theorem verifyConsistency_of_lt {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) {first second : ℕ} (h : second < first)
    (firstRoot secondRoot : D) (proof : List D) :
    verifyConsistency H toBytes first second firstRoot secondRoot proof = false := by
  simp [verifyConsistency, h]

/-- Equal-size consistency (`first = second > 0`) accepts iff `proof` is empty and
`firstRoot = secondRoot`. -/
@[simp, scoped grind =]
theorem verifyConsistency_self {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) {n : ℕ} (hpos : 0 < n) (r₁ r₂ : D) (proof : List D) :
    verifyConsistency H toBytes n n r₁ r₂ proof = (proof.isEmpty && decide (r₁ = r₂)) := by
  have hne : n ≠ 0 := by omega
  simp [verifyConsistency, hne, BEq.beq]

/-- Bottom-up RFC 9162 Section 2.1.4.2 `(fn, sn)` consistency-subproof evaluator returning the
reconstructed `(firstRoot, secondRoot)` pair (or `none` on malformed proof). -/
@[expose] def evalConsistency {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (first second : ℕ) (complete : Bool) (firstRoot : D) (proof : List D) : Option (D × D) :=
  if first = 0 ∨ second < first then
    none
  else if first = second then
    if complete then match proof with | [] => some (firstRoot, firstRoot) | _ => none
    else match proof with | [c] => some (c, c) | _ => none
  else
    let proof' := if complete && isPowerOfTwo first then firstRoot :: proof else proof
    match proof' with
    | [] => none
    | c :: rest =>
      let p := (fun x : ℕ × ℕ =>
        if x.1 % 2 = 1 then (x.1 / 2, x.2 / 2) else x)^[first - 1] (first - 1, second - 1)
      foldConsistency H toBytes p.1 p.2 c c rest

private theorem evalConsistency_of_lt {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {first second : ℕ} (h1 : ¬ (first = 0 ∨ second < first)) (h2 : first ≠ second)
    (complete : Bool) (firstRoot : D) (proof : List D) :
    evalConsistency H toBytes first second complete firstRoot proof =
      match (if complete && isPowerOfTwo first then firstRoot :: proof else proof) with
      | [] => none
      | c :: rest =>
        foldConsistencyWithDirs H toBytes c c
          (pathDirs (shiftTrailingOnes (first - 1) (second - 1)).1
            (shiftTrailingOnes (first - 1) (second - 1)).2) rest := by
  unfold evalConsistency
  simp only [h1, h2, ↓reduceIte]
  cases (if (complete && isPowerOfTwo first) = true then firstRoot :: proof else proof) with
  | nil => rfl
  | cons c rest =>
    exact foldConsistency_eq_foldConsistencyWithDirs H toBytes _ _ c c rest

private theorem verifyConsistency_eq_true_iff {D : Type*} [DecidableEq D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) (first second : ℕ)
    (firstRoot secondRoot : D) (proof : List D) :
    verifyConsistency H toBytes first second firstRoot secondRoot proof = true ↔
      (∀ c ∈ proof, (toBytes c).length = (toBytes secondRoot).length) ∧
      evalConsistency H toBytes first second true firstRoot proof =
        some (firstRoot, secondRoot) := by
  unfold verifyConsistency evalConsistency
  by_cases h1 : first = 0 ∨ second < first
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : first = second
    · simp only [h2, ↓reduceIte]
      cases proof with
      | nil =>
        simp only [List.isEmpty_nil, Bool.true_and, beq_iff_eq, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, Option.some.injEq, Prod.mk.injEq, true_and]
      | cons _ _ => simp
    · simp only [h2, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.true_and]
      refine and_congr_right fun _ => ?_
      cases (if isPowerOfTwo first = true then firstRoot :: proof else proof) <;> simp

private theorem evalConsistency_split_le_eq {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) {m n j : ℕ} (hmn : m < n) (hk : largestPowerOfTwoLt n = 2 ^ j)
    (heq : m = 2 ^ j) (hhi : n - 1 < 2 ^ (j + 1)) (complete : Bool) (firstRoot : D)
    (ps : List D) (sib : D) :
    evalConsistency H toBytes m n complete firstRoot (ps ++ [sib]) =
      (evalConsistency H toBytes m (largestPowerOfTwoLt n) complete firstRoot ps).map
        (fun p => (p.1, nodeHash H toBytes p.2 sib)) := by
  have hm : 0 < m := heq ▸ Nat.two_pow_pos j
  have hpow : isPowerOfTwo m = true := isPowerOfTwo_eq_true_iff.mpr ⟨j, heq⟩
  have hshift : shiftTrailingOnes (m - 1) (n - 1) = (0, 1) := by
    rw [heq, show n - 1 = 2 ^ j + (n - 1 - 2 ^ j) by omega]
    exact shiftTrailingOnes_pow_sub_one (by rw [Nat.pow_succ'] at hhi; omega)
  have hdirs : pathDirs 0 1 = [false] := by
    rw [pathDirs]
    simp [pathDirs_zero_right]
  have h4 : largestPowerOfTwoLt n = m := by omega
  rw [evalConsistency_of_lt H toBytes (by omega) (by omega), h4]
  unfold evalConsistency
  simp only [show ¬ (m = 0 ∨ m < m) by omega, hpow, hshift, hdirs, ↓reduceIte]
  cases complete <;> rcases ps with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp [foldConsistencyWithDirs]

private theorem evalConsistency_split_le {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (hmk : m ≤ largestPowerOfTwoLt n) (complete : Bool) (firstRoot : D)
    (ps : List D) (sib : D) :
    evalConsistency H toBytes m n complete firstRoot (ps ++ [sib]) =
      (evalConsistency H toBytes m (largestPowerOfTwoLt n) complete firstRoot ps).map
        (fun p => (p.1, nodeHash H toBytes p.2 sib)) := by
  have h2 : 2 ≤ n := by omega
  let j := Nat.log 2 (n - 1)
  have hk_eq : largestPowerOfTwoLt n = 2 ^ j := largestPowerOfTwoLt_eq_two_pow_log h2
  have hlo : 2 ^ j ≤ n - 1 := by
    have := largestPowerOfTwoLt_lt (by omega : 1 ≤ n)
    omega
  have hhi : n - 1 < 2 ^ (j + 1) := by
    have := le_two_mul_largestPowerOfTwoLt h2
    rw [Nat.pow_succ']
    omega
  by_cases heq : m = 2 ^ j
  · exact evalConsistency_split_le_eq H toBytes hmn hk_eq heq hhi complete firstRoot ps sib
  · rw [evalConsistency_of_lt H toBytes (by omega) (by omega),
      evalConsistency_of_lt H toBytes (by omega) (by omega)]
    obtain ⟨t, _, hp, hq, h1, h2', h3⟩ := shiftTrailingOnes_lt_two_pow (j := j)
      (fn := m - 1) (sn := n - 1) (by omega) hlo hhi
    have hdirs : pathDirs (shiftTrailingOnes (m - 1) (n - 1)).1
        (shiftTrailingOnes (m - 1) (n - 1)).2 =
        pathDirs (shiftTrailingOnes (m - 1) (largestPowerOfTwoLt n - 1)).1
          (shiftTrailingOnes (m - 1) (largestPowerOfTwoLt n - 1)).2 ++ [false] := by
      rw [hk_eq, hp, hq]
      exact pathDirs_lt_two_pow h1 h2' h3
    by_cases hcb : (complete && isPowerOfTwo m) = true
    · simp only [hcb, ↓reduceIte, hdirs, foldConsistencyWithDirs_append_singleton,
        Bool.false_eq_true]
    · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      cases ps with
      | nil =>
        have hsn_pos : 0 < (shiftTrailingOnes (m - 1) (largestPowerOfTwoLt n - 1)).2 :=
          Nat.zero_lt_of_lt (shiftTrailingOnes_lt (by omega))
        simpa only [List.nil_append, hdirs, Option.map_none] using
          foldConsistencyWithDirs_nil_of_ne_nil H toBytes sib sib
            (by simp [pathDirs_ne_nil_of_pos hsn_pos])
      | cons c cs =>
        simp only [List.cons_append, hdirs, foldConsistencyWithDirs_append_singleton,
          Bool.false_eq_true, ↓reduceIte]

private theorem evalConsistency_split_gt {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) {m n : ℕ} (hmn : m < n)
    (hkm : largestPowerOfTwoLt n < m) (complete : Bool) (firstRoot : D)
    (ps : List D) (sib : D) :
    evalConsistency H toBytes m n complete firstRoot (ps ++ [sib]) =
      (evalConsistency H toBytes (m - largestPowerOfTwoLt n)
          (n - largestPowerOfTwoLt n) false firstRoot ps).map
        (fun p => (nodeHash H toBytes sib p.1, nodeHash H toBytes sib p.2)) := by
  have h2 : 2 ≤ n := by omega
  let k := largestPowerOfTwoLt n
  let j := Nat.log 2 (n - 1)
  have hk_eq : k = 2 ^ j := largestPowerOfTwoLt_eq_two_pow_log h2
  have h2k : n ≤ 2 * k := le_two_mul_largestPowerOfTwoLt h2
  have hnot_pow : isPowerOfTwo m = false := by
    rw [Bool.eq_false_iff]
    intro hpow
    obtain ⟨a, ha⟩ := isPowerOfTwo_eq_true_iff.mp hpow
    by_cases hlt_a : j < a
    · have hge : 2 ^ (j + 1) ≤ 2 ^ a := Nat.pow_le_pow_right Nat.two_pos (by omega)
      rw [Nat.pow_succ'] at hge
      omega
    · have hle : 2 ^ a ≤ 2 ^ j := Nat.pow_le_pow_right Nat.two_pos (by omega)
      omega
  rw [evalConsistency_of_lt H toBytes (by omega) (by omega),
    evalConsistency_of_lt H toBytes (by omega) (by omega)]
  simp only [hnot_pow, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨t, _, hst, _, h2'⟩ := shiftTrailingOnes_add_two_pow (j := j)
    (fn := m - k - 1) (sn := n - k - 1) (by omega) (by omega)
  have hdirs : pathDirs (shiftTrailingOnes (m - 1) (n - 1)).1
      (shiftTrailingOnes (m - 1) (n - 1)).2 =
      pathDirs (shiftTrailingOnes (m - k - 1) (n - k - 1)).1
        (shiftTrailingOnes (m - k - 1) (n - k - 1)).2 ++ [true] := by
    have hm1 : m - 1 = 2 ^ j + (m - k - 1) := by omega
    have hn1 : n - 1 = 2 ^ j + (n - k - 1) := by omega
    rw [hm1, hn1, hst]
    have hlt_p := shiftTrailingOnes_lt (fn := m - k - 1) (sn := n - k - 1) (by omega)
    exact pathDirs_add_two_pow (by omega) h2'
  cases ps with
  | nil =>
    have hsn_pos : 0 < (shiftTrailingOnes (m - k - 1) (n - k - 1)).2 := by
      have := shiftTrailingOnes_lt (fn := m - k - 1) (sn := n - k - 1) (by omega)
      omega
    simp only [List.nil_append]
    rw [hdirs]
    exact foldConsistencyWithDirs_nil_of_ne_nil H toBytes sib sib
      (by simp [pathDirs_ne_nil_of_pos hsn_pos])
  | cons c cs =>
    simp only [List.cons_append]
    rw [hdirs, foldConsistencyWithDirs_append_singleton]
    simp only [↓reduceIte]
    rfl

private theorem evalConsistency_nil_of_lt {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (complete : Bool) (firstRoot : D) :
    evalConsistency H toBytes m n complete firstRoot [] = none := by
  rw [evalConsistency_of_lt H toBytes (by omega) (by omega)]
  by_cases hcb : (complete && isPowerOfTwo m) = true
  · simp only [hcb, ↓reduceIte]
    have hsn_pos : 0 < (shiftTrailingOnes (m - 1) (n - 1)).2 := by
      have := shiftTrailingOnes_lt (fn := m - 1) (sn := n - 1) (by omega)
      omega
    exact foldConsistencyWithDirs_nil_of_ne_nil H toBytes firstRoot firstRoot
      (pathDirs_ne_nil_of_pos hsn_pos)
  · simp [hcb]

private theorem evalConsistency_consistencySubproof {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) {first : ℕ} (complete : Bool)
    (hpos : 0 < first) (hle : first ≤ leaves.length) (firstRoot : D)
    (hroot : complete = true → firstRoot = mth H toBytes (leaves.take first)) :
    evalConsistency H toBytes first leaves.length complete firstRoot
      (consistencySubproof H toBytes first leaves complete) =
        some (mth H toBytes (leaves.take first), mth H toBytes leaves) := by
  induction hn : leaves.length using Nat.strong_induction_on
      generalizing leaves first complete firstRoot with
  | ind n ih =>
    rw [consistencySubproof_eq, ite_eq_right (by omega)]
    by_cases heq : first = leaves.length
    · rw [ite_eq_left heq]
      unfold evalConsistency
      have heq' : first = n := by omega
      rw [ite_eq_right (by omega), ite_eq_left heq']
      have htake : leaves.take first = leaves := by rw [heq, List.take_length]
      cases complete
      · simp [htake]
      · have hr := hroot rfl
        rw [htake] at hr
        simp [htake, hr]
    · rw [ite_eq_right heq]
      have h2 : 2 ≤ n := by omega
      let k := largestPowerOfTwoLt n
      have hk_pos : 0 < k := largestPowerOfTwoLt_pos h2
      have hk_lt : k < n := largestPowerOfTwoLt_lt (by omega)
      rw [mth_of_two_le H toBytes (leaves := leaves) (by omega)]
      simp only [hn]
      by_cases hmk : first ≤ k
      · rw [ite_eq_left hmk, evalConsistency_split_le H toBytes hpos (by omega) hmk]
        have hlen_l : (leaves.take k).length = k := by
          rw [List.length_take, hn]
          omega
        have htake_l : (leaves.take k).take first = leaves.take first := by
          rw [List.take_take, Nat.min_eq_left hmk]
        have hsub := ih k hk_lt (leaves.take k) (first := first) complete hpos (by omega) firstRoot
          (fun hc => by rw [htake_l]; exact hroot hc) hlen_l
        rw [hsub]
        simp only [Option.map_some, htake_l]
        rfl
      · rw [ite_eq_right hmk, evalConsistency_split_gt H toBytes (by omega) (by omega)]
        have hlen_r : (leaves.drop k).length = n - k := by rw [List.length_drop, hn]
        have hsub := ih (n - k) (by omega) (leaves.drop k) (first := first - k) false (by omega)
          (by omega) firstRoot (by simp) hlen_r
        rw [hsub]
        simp only [Option.map_some]
        congr 2
        have hkm' : largestPowerOfTwoLt leaves.length < first := by
          rw [hn]
          omega
        simpa only [hn] using
          (mth_take_split_of_gt H toBytes (leaves := leaves) (m := first) (by omega) hkm').symm

private theorem mem_consistencySubproofFuel_exists_hash {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ fuel first leaves complete {c : D},
      c ∈ consistencySubproofFuel H toBytes fuel first leaves complete → ∃ w, H w = c
  | 0, _, _, _, _, hc => by simp [consistencySubproofFuel] at hc
  | fuel + 1, first, leaves, complete, c, hc => by
    unfold consistencySubproofFuel at hc
    dsimp only at hc
    split_ifs at hc
    · simp at hc
    · simp at hc
    · simp only [List.mem_singleton] at hc
      exact ⟨_, hc ▸ hash_mthInput H toBytes leaves⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact mem_consistencySubproofFuel_exists_hash H toBytes fuel _ _ _ hc
      · exact ⟨_, (List.mem_singleton.mp hc) ▸ hash_mthInput H toBytes _⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact mem_consistencySubproofFuel_exists_hash H toBytes fuel _ _ _ hc
      · exact ⟨_, (List.mem_singleton.mp hc) ▸ hash_mthInput H toBytes _⟩

/-- **Completeness of consistency proofs** ([RFC6962], Section 2.1.2): for every log `leaves` and
prefix size `0 < first ≤ leaves.length`, whenever every `H`-output has the same serialized byte
length, `consistencyProof` verifies `mth (leaves.take first)` against `mth leaves`. -/
theorem verifyConsistency_consistencyProof {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (hlen : ∃ ℓ, ∀ x, (toBytes (H x)).length = ℓ)
    (leaves : List (List UInt8)) {first : ℕ}
    (hpos : 0 < first) (hle : first ≤ leaves.length) :
    verifyConsistency H toBytes first leaves.length
      (mth H toBytes (leaves.take first)) (mth H toBytes leaves)
      (consistencyProof H toBytes leaves first) = true := by
  obtain ⟨ℓ, hℓ⟩ := hlen
  rw [verifyConsistency_eq_true_iff, consistencyProof]
  refine ⟨fun c hc => ?_,
    evalConsistency_consistencySubproof H toBytes leaves true hpos hle _ (fun _ => rfl)⟩
  rw [consistencySubproof_eq_fuel] at hc
  obtain ⟨w, rfl⟩ := mem_consistencySubproofFuel_exists_hash H toBytes _ _ _ _ hc
  rw [hℓ w, ← hash_mthInput H toBytes leaves, hℓ]

/-! ### Soundness via explicit deterministic collision extraction -/

private theorem exists_append_singleton {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ ps x, l = ps ++ [x] := by
  obtain ⟨ps, x, hpf⟩ := (List.eq_nil_or_concat l).resolve_left h
  exact ⟨ps, x, by rwa [List.concat_eq_append] at hpf⟩

private theorem mth_len_match {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (L : List (List UInt8)) : ∃ w, (toBytes (mth H toBytes L)).length = (toBytes (H w)).length :=
  ⟨mthInput H toBytes L, congrArg (List.length ∘ toBytes) (hash_mthInput H toBytes L).symm⟩

private theorem collision_ite_step {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {l₁ r₁ l₂ r₂ : D} {alt : Option (List UInt8 × List UInt8)}
    (hmatch :
      (∃ x, (toBytes l₁).length = (toBytes (H x)).length) ∧
        (∃ y, (toBytes l₂).length = (toBytes (H y)).length) ∨
      (∃ x, (toBytes r₁).length = (toBytes (H x)).length) ∧
        (∃ y, (toBytes r₂).length = (toBytes (H y)).length))
    (hH : nodeHash H toBytes l₁ r₁ = nodeHash H toBytes l₂ r₂)
    (hrec : l₁ = l₂ → r₁ = r₂ → ∃ a b, alt = some (a, b) ∧ a ≠ b ∧ H a = H b) :
    ∃ a b,
      (if nodeHashInput toBytes l₁ r₁ ≠ nodeHashInput toBytes l₂ r₂ then
        if H (nodeHashInput toBytes l₁ r₁) = H (nodeHashInput toBytes l₂ r₂) then
          some (nodeHashInput toBytes l₁ r₁, nodeHashInput toBytes l₂ r₂)
        else none
      else alt) = some (a, b) ∧ a ≠ b ∧ H a = H b := by
  by_cases huv : nodeHashInput toBytes l₁ r₁ ≠ nodeHashInput toBytes l₂ r₂
  · rw [nodeHash, nodeHash] at hH
    exact ⟨_, _, by rw [ite_eq_left huv, ite_eq_left hH], huv, hH⟩
  · rw [ite_eq_right huv]
    obtain ⟨hl, hr⟩ := hpair.nodeHashInput_inj hmatch (not_not.mp huv)
    exact hrec hl hr

private def extractInclusionCollisionFuel {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ℕ → List (List UInt8) → ℕ → List UInt8 → List D → Option (List UInt8 × List UInt8)
  | 0, _, _, _, _ => none
  | fuel + 1, leaves, index, leaf', proof =>
    if leaves.length ≤ index then none
    else
      match leaves with
      | [] => none
      | [x] =>
        if leaf' ≠ x ∧ leafHash H leaf' = leafHash H x then
          some (leafHashInput leaf', leafHashInput x)
        else none
      | x :: y :: restLeaves =>
        let l := x :: y :: restLeaves
        let k := largestPowerOfTwoLt l.length
        match proof.reverse with
        | [] => none
        | sib :: revRest =>
          let ps := revRest.reverse
          let v := nodeHashInput toBytes (mth H toBytes (l.take k)) (mth H toBytes (l.drop k))
          if index < k then
            match foldInclusion H toBytes index (k - 1) (leafHash H leaf') ps with
            | none => none
            | some l' =>
              let u := nodeHashInput toBytes l' sib
              if u ≠ v then if H u = H v then some (u, v) else none
              else extractInclusionCollisionFuel H toBytes fuel (l.take k) index leaf' ps
          else
            match foldInclusion H toBytes (index - k) (l.length - k - 1) (leafHash H leaf') ps with
            | none => none
            | some r' =>
              let u := nodeHashInput toBytes sib r'
              if u ≠ v then if H u = H v then some (u, v) else none
              else extractInclusionCollisionFuel H toBytes fuel (l.drop k) (index - k) leaf' ps

private theorem extractInclusionCollisionFuel_eq_of_le {D : Type*} [DecidableEq D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ∀ (f₁ f₂ : ℕ) (leaves : List (List UInt8)) (index : ℕ) (leaf' : List UInt8) (proof : List D),
      leaves.length ≤ f₁ → leaves.length ≤ f₂ →
      extractInclusionCollisionFuel H toBytes f₁ leaves index leaf' proof =
        extractInclusionCollisionFuel H toBytes f₂ leaves index leaf' proof
  | 0, f₂, leaves, index, leaf', proof, h₁, _ => by
    have hnil : leaves = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    cases f₂ <;> simp [extractInclusionCollisionFuel]
  | f₁ + 1, 0, leaves, index, leaf', proof, _, h₂ => by
    have hnil : leaves = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [extractInclusionCollisionFuel]
  | f₁ + 1, f₂ + 1, leaves, index, leaf', proof, h₁, h₂ => by
    unfold extractInclusionCollisionFuel
    by_cases hle : leaves.length ≤ index
    · simp only [hle, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      match leaves with
      | [] => rfl
      | [_] => rfl
      | x :: y :: restLeaves =>
        dsimp only
        have hlen : 2 ≤ (x :: y :: restLeaves).length := by simp
        have hlt := largestPowerOfTwoLt_lt (n := (x :: y :: restLeaves).length) (by omega)
        have hpos := largestPowerOfTwoLt_pos hlen
        cases proof.reverse with
        | nil => rfl
        | cons sib revRest =>
          dsimp only
          by_cases hik : index < largestPowerOfTwoLt (x :: y :: restLeaves).length
          · rw [ite_eq_left hik, ite_eq_left hik]
            cases foldInclusion H toBytes index _ _ _ with
            | none => rfl
            | some l' =>
              dsimp only
              split_ifs <;> first
                | rfl
                | exact extractInclusionCollisionFuel_eq_of_le H toBytes f₁ f₂ _ _ _ _
                    (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
          · rw [ite_eq_right hik, ite_eq_right hik]
            cases foldInclusion H toBytes _ _ _ _ with
            | none => rfl
            | some r' =>
              dsimp only
              split_ifs <;> first
                | rfl
                | exact extractInclusionCollisionFuel_eq_of_le H toBytes f₁ f₂ _ _ _ _
                    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)

/-- Deterministically extract a hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from a verified
inclusion proof opening `leaves[index]` to a different byte string `leaf' ≠ leaves[index]`. -/
def extractInclusionCollision {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) (index : ℕ)
    (leaf' : List UInt8) (proof : List D) : Option (List UInt8 × List UInt8) :=
  extractInclusionCollisionFuel H toBytes leaves.length leaves index leaf' proof

/-- One-step recursive unfolding equation for `extractInclusionCollision`. -/
theorem extractInclusionCollision_eq {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) (index : ℕ)
    (leaf' : List UInt8) (proof : List D) :
    extractInclusionCollision H toBytes leaves index leaf' proof =
      if leaves.length ≤ index then none
      else match leaves with
        | [] => none
        | [x] =>
          if leaf' ≠ x ∧ leafHash H leaf' = leafHash H x then
            some (leafHashInput leaf', leafHashInput x)
          else none
        | x :: y :: restLeaves =>
          let l := x :: y :: restLeaves
          let k := largestPowerOfTwoLt l.length
          match proof.reverse with
          | [] => none
          | sib :: revRest =>
            let ps := revRest.reverse
            let v := nodeHashInput toBytes (mth H toBytes (l.take k)) (mth H toBytes (l.drop k))
            if index < k then
              match foldInclusion H toBytes index (k - 1) (leafHash H leaf') ps with
              | none => none
              | some l' =>
                let u := nodeHashInput toBytes l' sib
                if u ≠ v then if H u = H v then some (u, v) else none
                else extractInclusionCollision H toBytes (l.take k) index leaf' ps
            else
              match foldInclusion H toBytes (index - k) (l.length - k - 1)
                  (leafHash H leaf') ps with
              | none => none
              | some r' =>
                let u := nodeHashInput toBytes sib r'
                if u ≠ v then if H u = H v then some (u, v) else none
                else extractInclusionCollision H toBytes (l.drop k) (index - k) leaf' ps := by
  simp only [extractInclusionCollision]
  match leaves with
  | [] => simp [extractInclusionCollisionFuel]
  | [x] =>
    simp [extractInclusionCollisionFuel]
  | x :: y :: restLeaves =>
    conv_lhs => rw [List.length_cons, extractInclusionCollisionFuel]
    by_cases hle : (x :: y :: restLeaves).length ≤ index
    · simp only [hle, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      have hlt := largestPowerOfTwoLt_lt (by simp : 1 ≤ (x :: y :: restLeaves).length)
      have hpos := largestPowerOfTwoLt_pos (by simp : 2 ≤ (x :: y :: restLeaves).length)
      cases proof.reverse with
      | nil => rfl
      | cons sib revRest =>
        dsimp only
        by_cases hik : index < largestPowerOfTwoLt (x :: y :: restLeaves).length
        · rw [ite_eq_left hik, ite_eq_left hik]
          cases foldInclusion H toBytes index _ _ _ with
          | none => rfl
          | some l' =>
            dsimp only
            split_ifs <;> first
              | rfl
              | exact extractInclusionCollisionFuel_eq_of_le H toBytes _ _ _ _ _ _
                  (by
                    rw [List.length_take]
                    simp only [List.length_cons] at hlt ⊢
                    omega) le_rfl
        · rw [ite_eq_right hik, ite_eq_right hik]
          cases foldInclusion H toBytes _ _ _ _ with
          | none => rfl
          | some r' =>
            dsimp only
            split_ifs <;> first
              | rfl
              | exact extractInclusionCollisionFuel_eq_of_le H toBytes _ _ _ _ _ _
                  (by
                    rw [List.length_drop]
                    simp only [List.length_cons] at hpos ⊢
                    omega) le_rfl

private theorem foldInclusion_len_match {D : Type*} {H : List UInt8 → D}
    {toBytes : D → List UInt8} {fn sn : ℕ} {leaf' : List UInt8} {ps : List D} {res : D}
    (h : foldInclusion H toBytes fn sn (leafHash H leaf') ps = some res) :
    ∃ w, (toBytes res).length = (toBytes (H w)).length := by
  rw [foldInclusion_eq_map_snd_foldConsistency (fr := leafHash H leaf'),
    Option.map_eq_some_iff] at h
  obtain ⟨⟨_, _⟩, hfc, rfl⟩ := h
  exact (foldConsistency_snd_mem_or_hash H toBytes ps fn sn _ _ hfc).elim
    (fun e => ⟨leafHashInput leaf', by rw [e]; rfl⟩) fun ⟨w, hw⟩ => ⟨w, by rw [hw]⟩

/-- **Soundness of inclusion proofs** ([RFC6962], Section 2.1.1; [C2SPTLogProof]): given any
accepted inclusion proof opening `leaves[index]` to `leaf' ≠ leaves[index]` against `mth leaves`,
`extractInclusionCollision` explicitly constructs a collision `(u, v)` of `H`. -/
theorem extractInclusionCollision_spec {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {leaves : List (List UInt8)} {index : ℕ} (hi : index < leaves.length)
    {leaf' : List UInt8} {proof : List D}
    (hver : verifyInclusion H toBytes index leaves.length leaf' proof
      (mth H toBytes leaves) = true)
    (hne : leaf' ≠ leaves[index]) :
    ∃ u v, extractInclusionCollision H toBytes leaves index leaf' proof = some (u, v) ∧
      u ≠ v ∧ H u = H v := by
  unfold verifyInclusion at hver
  rw [ite_eq_right (by omega), beq_iff_eq] at hver
  induction hn : leaves.length using Nat.strong_induction_on generalizing leaves index proof with
  | ind n ih =>
    rw [extractInclusionCollision_eq, ite_eq_right (by omega)]
    match leaves with
    | [] => simp at hi
    | [x] =>
      obtain rfl : index = 0 := Nat.lt_one_iff.mp hi
      simp only [List.getElem_cons_zero] at hne
      cases proof with
      | nil =>
        simp only [List.length_singleton, Nat.sub_self, foldInclusion, ↓reduceIte,
          Option.some.injEq, mth_singleton] at hver
        exact ⟨leafHashInput leaf', leafHashInput x, by simp [hne, hver],
          leafHashInput_injective.ne hne, hver⟩
      | cons _ _ => simp [foldInclusion] at hver
    | x :: y :: restLeaves =>
      have h2 : 2 ≤ n := hn ▸ Nat.le_add_left 2 restLeaves.length
      have hne_proof : proof ≠ [] := fun hnil => by
        subst hnil
        simp [foldInclusion, hn, show n - 1 ≠ 0 by omega] at hver
      obtain ⟨ps, sib, rfl⟩ := exists_append_singleton hne_proof
      simp only [hn, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.reverse_reverse]
      rw [mth_of_two_le H toBytes (leaves := x :: y :: restLeaves) (by omega)] at hver
      simp only [hn, foldInclusion_eq_foldWithDirs] at hver
      set k := largestPowerOfTwoLt n with hk_def
      have hk_pos : 0 < k := largestPowerOfTwoLt_pos h2
      have hk_lt : k < n := largestPowerOfTwoLt_lt (by omega)
      by_cases hik : index < k
      · rw [ite_eq_left hik]
        rw [pathDirs_of_lt_largestPowerOfTwoLt h2 hik, foldWithDirs_append_singleton,
          ← foldInclusion_eq_foldWithDirs, ← hk_def] at hver
        obtain ⟨l', hsub, hH⟩ := Option.map_eq_some_iff.mp hver
        simp only [Bool.false_eq_true, ↓reduceIte] at hH
        rw [hsub]
        refine collision_ite_step hpair
          (Or.inl ⟨foldInclusion_len_match hsub, mth_len_match H toBytes _⟩) hH fun hl'_eq _ => ?_
        have hlen_l : ((x :: y :: restLeaves).take k).length = k :=
          (List.length_take ..).trans (Nat.min_eq_left (by omega))
        exact ih k hk_lt (by omega) (by rw [hlen_l, hsub, hl'_eq])
          (by simpa [List.getElem_take] using hne) hlen_l
      · rw [ite_eq_right hik]
        rw [pathDirs_of_ge_largestPowerOfTwoLt h2 (by omega) (by omega),
          foldWithDirs_append_singleton, ← foldInclusion_eq_foldWithDirs, ← hk_def] at hver
        obtain ⟨r', hsub, hH⟩ := Option.map_eq_some_iff.mp hver
        simp only [↓reduceIte] at hH
        rw [hsub]
        refine collision_ite_step hpair
          (Or.inr ⟨foldInclusion_len_match hsub, mth_len_match H toBytes _⟩) hH fun _ hr'_eq => ?_
        have hlen_r : ((x :: y :: restLeaves).drop k).length = n - k :=
          (List.length_drop ..).trans (congrArg (· - k) hn)
        exact ih (n - k) (by omega) (by omega) (by rw [hlen_r, hsub, hr'_eq])
          (by simpa [List.getElem_drop, show k + (index - k) = index by omega] using hne) hlen_r

private def extractConsistencySubproofCollisionFuel {D : Type*} [DecidableEq D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ℕ → ℕ → List (List UInt8) → Bool → D → List D → Option (List UInt8 × List UInt8)
  | 0, _, _, _, _, _ => none
  | fuel + 1, first, leaves, complete, firstRoot, proof =>
    if first = 0 ∨ leaves.length ≤ first then none
    else
      let k := largestPowerOfTwoLt leaves.length
      match proof.reverse with
      | [] => none
      | sib :: revRest =>
        let ps := revRest.reverse
        let v := nodeHashInput toBytes (mth H toBytes (leaves.take k))
          (mth H toBytes (leaves.drop k))
        if first ≤ k then
          match evalConsistency H toBytes first k complete firstRoot ps with
          | none => none
          | some (_, s') =>
            let u := nodeHashInput toBytes s' sib
            if u ≠ v then if H u = H v then some (u, v) else none
            else extractConsistencySubproofCollisionFuel H toBytes fuel first (leaves.take k)
              complete firstRoot ps
        else
          match evalConsistency H toBytes (first - k) (leaves.length - k) false
              firstRoot ps with
          | none => none
          | some (_, s') =>
            let u := nodeHashInput toBytes sib s'
            if u ≠ v then if H u = H v then some (u, v) else none
            else extractConsistencySubproofCollisionFuel H toBytes fuel (first - k)
              (leaves.drop k) false firstRoot ps

private theorem extractConsistencySubproofCollisionFuel_eq_of_le {D : Type*} [DecidableEq D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ∀ (f₁ f₂ first : ℕ) (leaves : List (List UInt8)) (complete : Bool)
      (firstRoot : D) (proof : List D), leaves.length ≤ f₁ → leaves.length ≤ f₂ →
      extractConsistencySubproofCollisionFuel H toBytes f₁ first leaves complete firstRoot proof =
        extractConsistencySubproofCollisionFuel H toBytes f₂ first leaves complete firstRoot proof
  | 0, f₂, first, leaves, complete, firstRoot, proof, h₁, _ => by
    have hl0 : leaves.length = 0 := by omega
    cases f₂ with
    | zero => rfl
    | succ f₂ =>
      unfold extractConsistencySubproofCollisionFuel
      simp [hl0]
  | f₁ + 1, 0, first, leaves, complete, firstRoot, proof, _, h₂ => by
    have hl0 : leaves.length = 0 := by omega
    unfold extractConsistencySubproofCollisionFuel
    simp [hl0]
  | f₁ + 1, f₂ + 1, first, leaves, complete, firstRoot, proof, h₁, h₂ => by
    unfold extractConsistencySubproofCollisionFuel
    by_cases hbad : first = 0 ∨ leaves.length ≤ first
    · simp only [hbad, ↓reduceIte]
    · simp only [hbad, ↓reduceIte]
      have h2 : 2 ≤ leaves.length := by omega
      have hlt := largestPowerOfTwoLt_lt (by omega : 1 ≤ leaves.length)
      have hpos := largestPowerOfTwoLt_pos h2
      cases proof.reverse with
      | nil => rfl
      | cons sib revRest =>
        dsimp only
        by_cases hmk : first ≤ largestPowerOfTwoLt leaves.length
        · simp only [hmk, ↓reduceIte]
          cases evalConsistency H toBytes first _ complete firstRoot _ with
          | none => rfl
          | some p =>
            dsimp only
            split_ifs <;> first
              | rfl
              | exact extractConsistencySubproofCollisionFuel_eq_of_le H toBytes f₁ f₂
                  _ _ _ _ _ (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
        · simp only [hmk, ↓reduceIte]
          cases evalConsistency H toBytes _ _ false firstRoot _ with
          | none => rfl
          | some p =>
            dsimp only
            split_ifs <;> first
              | rfl
              | exact extractConsistencySubproofCollisionFuel_eq_of_le H toBytes f₁ f₂
                  _ _ _ _ _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)

/-- Deterministically extract a hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from a verified
consistency subproof (`complete = true` for top-level roots, `complete = false` for internal
right-subtree recursive calls). -/
def extractConsistencySubproofCollision {D : Type*} [DecidableEq D]
    (H : List UInt8 → D) (toBytes : D → List UInt8)
    (first : ℕ) (leaves : List (List UInt8)) (complete : Bool)
    (firstRoot : D) (proof : List D) : Option (List UInt8 × List UInt8) :=
  extractConsistencySubproofCollisionFuel H toBytes leaves.length first leaves complete
    firstRoot proof

/-- One-step recursive unfolding equation for `extractConsistencySubproofCollision`. -/
theorem extractConsistencySubproofCollision_eq {D : Type*} [DecidableEq D]
    (H : List UInt8 → D) (toBytes : D → List UInt8)
    (first : ℕ) (leaves : List (List UInt8)) (complete : Bool)
    (firstRoot : D) (proof : List D) :
    extractConsistencySubproofCollision H toBytes first leaves complete firstRoot proof =
      if first = 0 ∨ leaves.length ≤ first then none
      else
        let k := largestPowerOfTwoLt leaves.length
        match proof.reverse with
        | [] => none
        | sib :: revRest =>
          let ps := revRest.reverse
          let v := nodeHashInput toBytes (mth H toBytes (leaves.take k))
            (mth H toBytes (leaves.drop k))
          if first ≤ k then
            match evalConsistency H toBytes first k complete firstRoot ps with
            | none => none
            | some (_, s') =>
              let u := nodeHashInput toBytes s' sib
              if u ≠ v then if H u = H v then some (u, v) else none
              else extractConsistencySubproofCollision H toBytes first (leaves.take k)
                complete firstRoot ps
          else
            match evalConsistency H toBytes (first - k) (leaves.length - k) false firstRoot ps with
            | none => none
            | some (_, s') =>
              let u := nodeHashInput toBytes sib s'
              if u ≠ v then if H u = H v then some (u, v) else none
              else extractConsistencySubproofCollision H toBytes (first - k) (leaves.drop k)
                false firstRoot ps := by
  simp only [extractConsistencySubproofCollision]
  cases leaves with
  | nil => simp [extractConsistencySubproofCollisionFuel]
  | cons x tl =>
    conv_lhs => rw [List.length_cons, extractConsistencySubproofCollisionFuel]
    by_cases hbad : first = 0 ∨ (x :: tl).length ≤ first
    · simp only [hbad, ↓reduceIte]
    · simp only [hbad, ↓reduceIte]
      have hlen : 2 ≤ (x :: tl).length := by
        simp only [List.length_cons] at hbad ⊢
        omega
      have hlt := largestPowerOfTwoLt_lt (by omega : 1 ≤ (x :: tl).length)
      have hpos := largestPowerOfTwoLt_pos hlen
      cases proof.reverse with
      | nil => rfl
      | cons sib revRest =>
        dsimp only
        by_cases hmk : first ≤ largestPowerOfTwoLt (x :: tl).length
        · rw [ite_eq_left hmk, ite_eq_left hmk]
          cases evalConsistency H toBytes first _ complete firstRoot _ with
          | none => rfl
          | some p =>
            dsimp only
            split_ifs <;> first
              | rfl
              | exact extractConsistencySubproofCollisionFuel_eq_of_le H toBytes _ _ _ _ _ _ _
                  (by
                    rw [List.length_take]
                    simp only [List.length_cons] at hlt ⊢
                    omega) le_rfl
        · rw [ite_eq_right hmk, ite_eq_right hmk]
          cases evalConsistency H toBytes _ _ false firstRoot _ with
          | none => rfl
          | some p =>
            dsimp only
            split_ifs <;> first
              | rfl
              | exact extractConsistencySubproofCollisionFuel_eq_of_le H toBytes _ _ _ _ _ _ _
                  (by
                    rw [List.length_drop]
                    simp only [List.length_cons] at hpos ⊢
                    omega) le_rfl

private theorem evalConsistency_eq_of_eq {D : Type*} {H : List UInt8 → D}
    {toBytes : D → List UInt8} {n : ℕ} {complete : Bool} {firstRoot f s : D} {proof : List D}
    (heval : evalConsistency H toBytes n n complete firstRoot proof = some (f, s)) :
    f = s := by
  unfold evalConsistency at heval
  by_cases h0 : n = 0
  · simp [h0] at heval
  · simp only [show ¬ (n = 0 ∨ n < n) by omega, ↓reduceIte] at heval
    cases complete <;> rcases proof with _ | ⟨c, _ | ⟨_, _⟩⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at heval <;> cases heval <;> rfl

private theorem extractConsistencySubproofCollision_spec {D : Type*} [DecidableEq D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {first : ℕ} {leaves : List (List UInt8)} {complete : Bool}
    {firstRoot f : D} {proof : List D}
    (hproof : ∀ c ∈ proof, ∃ w, (toBytes c).length = (toBytes (H w)).length)
    (heval : evalConsistency H toBytes first leaves.length complete firstRoot proof =
      some (f, mth H toBytes leaves))
    (hne : f ≠ mth H toBytes (leaves.take first)) :
    ∃ u v, extractConsistencySubproofCollision H toBytes first leaves complete firstRoot proof =
      some (u, v) ∧ u ≠ v ∧ H u = H v := by
  induction hn : leaves.length using Nat.strong_induction_on
      generalizing leaves first complete firstRoot f proof with
  | ind n ih =>
    have hvalid : 0 < first ∧ first ≤ n := by
      by_contra hbad
      unfold evalConsistency at heval
      simp [show first = 0 ∨ leaves.length < first by omega] at heval
    by_cases heq : first = n
    · subst heq
      rw [hn] at heval
      exact absurd (evalConsistency_eq_of_eq heval)
        (by rwa [show leaves.take first = leaves by rw [← hn, List.take_length]] at hne)
    · have hmn : first < n := by omega
      have hne_proof : proof ≠ [] := fun hnil => by
        subst hnil
        rw [hn, evalConsistency_nil_of_lt H toBytes hvalid.1 hmn] at heval
        simp at heval
      obtain ⟨ps, sib, rfl⟩ := exists_append_singleton hne_proof
      have hsib : ∃ w, (toBytes sib).length = (toBytes (H w)).length := hproof sib (by simp)
      have hps : ∀ c ∈ ps, ∃ w, (toBytes c).length = (toBytes (H w)).length :=
        fun c hc => hproof c (by simp [hc])
      rw [extractConsistencySubproofCollision_eq, ite_eq_right (by omega)]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.reverse_reverse, hn]
      rw [mth_of_two_le H toBytes (leaves := leaves) (by omega), hn] at heval
      set k := largestPowerOfTwoLt n with hk_def
      have hk_pos : 0 < k := largestPowerOfTwoLt_pos (by omega)
      have hk_lt : k < n := largestPowerOfTwoLt_lt (by omega)
      by_cases hmk : first ≤ k
      · rw [ite_eq_left hmk]
        rw [evalConsistency_split_le H toBytes hvalid.1 hmn hmk, ← hk_def] at heval
        obtain ⟨⟨p1, p2⟩, hsub, hp⟩ := Option.map_eq_some_iff.mp heval
        obtain ⟨hf, hs⟩ : p1 = f ∧ nodeHash H toBytes p2 sib = _ := Prod.mk.inj hp
        rw [hsub]
        refine collision_ite_step hpair (Or.inr ⟨hsib, mth_len_match H toBytes _⟩) hs
          fun hs_eq _ => ?_
        have hlen_l : (leaves.take k).length = k :=
          (List.length_take ..).trans (Nat.min_eq_left (by omega))
        exact ih k hk_lt hps (by rw [hlen_l, hsub, hs_eq])
          (by simpa only [List.take_take, Nat.min_eq_left hmk, hf] using hne) hlen_l
      · rw [ite_eq_right hmk]
        rw [evalConsistency_split_gt H toBytes hmn (by omega), ← hk_def] at heval
        obtain ⟨⟨p1, p2⟩, hsub, hp⟩ := Option.map_eq_some_iff.mp heval
        obtain ⟨hf, hs⟩ : nodeHash H toBytes sib p1 = f ∧ nodeHash H toBytes sib p2 = _ :=
          Prod.mk.inj hp
        rw [hsub]
        refine collision_ite_step hpair (Or.inl ⟨hsib, mth_len_match H toBytes _⟩) hs
          fun hsib_eq hs_eq => ?_
        have hlen_r : (leaves.drop k).length = n - k := by rw [List.length_drop, hn]
        have hne_p1 : p1 ≠ mth H toBytes ((leaves.drop k).take (first - k)) := fun hp1 =>
          hne (by
            rw [← hf, hsib_eq, hp1]
            simpa only [hn] using
              (mth_take_split_of_gt H toBytes (leaves := leaves) (m := first)
                (by omega) (hn.symm ▸ (by omega : k < first))).symm)
        exact ih (n - k) (by omega) hps (by rw [hlen_r, hsub, hs_eq]) hne_p1 hlen_r

/-- Deterministically extract a hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from a verified
consistency proof between a claimed prefix root `firstRoot ≠ mth (L₂.take first)` and `mth L₂`. -/
def extractConsistencyRootCollision {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₂ : List (List UInt8)) (first : ℕ) (firstRoot : D)
    (proof : List D) : Option (List UInt8 × List UInt8) :=
  extractConsistencySubproofCollision H toBytes first L₂ true firstRoot proof

/-- Unfolding `extractConsistencyRootCollision` into `extractConsistencySubproofCollision`. -/
theorem extractConsistencyRootCollision_eq {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₂ : List (List UInt8)) (first : ℕ) (firstRoot : D)
    (proof : List D) :
    extractConsistencyRootCollision H toBytes L₂ first firstRoot proof =
      extractConsistencySubproofCollision H toBytes first L₂ true firstRoot proof := by
  rfl

/-- **Root-level soundness of consistency proofs**: if a consistency proof from `(first, firstRoot)`
to `(L₂.length, mth L₂)` verifies while `firstRoot ≠ mth (L₂.take first)`, then
`extractConsistencyRootCollision` explicitly constructs an `H`-collision. -/
theorem extractConsistencyRootCollision_spec {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {L₂ : List (List UInt8)} {first : ℕ} {firstRoot : D} {proof : List D}
    (hver : verifyConsistency H toBytes first L₂.length firstRoot (mth H toBytes L₂) proof = true)
    (hne : firstRoot ≠ mth H toBytes (L₂.take first)) :
    ∃ u v, extractConsistencyRootCollision H toBytes L₂ first firstRoot proof = some (u, v) ∧
      u ≠ v ∧ H u = H v := by
  obtain ⟨hlen, heval⟩ :=
    (verifyConsistency_eq_true_iff H toBytes first L₂.length firstRoot _ proof).mp hver
  exact extractConsistencySubproofCollision_spec hpair
    (fun c hc => ⟨mthInput H toBytes L₂, (hlen c hc).trans
      (congrArg (List.length ∘ toBytes) (hash_mthInput H toBytes L₂).symm)⟩)
    heval hne

/-- Deterministically extract a hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from a verified
consistency proof between two logs `L₁` and `L₂` where `L₁` is not a prefix of `L₂`. -/
def extractConsistencyCollision {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₁ L₂ : List (List UInt8)) (proof : List D) :
    Option (List UInt8 × List UInt8) :=
  if mth H toBytes L₁ = mth H toBytes (L₂.take L₁.length) then
    extractMthCollision H toBytes L₁ (L₂.take L₁.length)
  else
    extractConsistencyRootCollision H toBytes L₂ L₁.length (mth H toBytes L₁) proof

/-- Unfolding equation for `extractConsistencyCollision`. -/
theorem extractConsistencyCollision_eq {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₁ L₂ : List (List UInt8)) (proof : List D) :
    extractConsistencyCollision H toBytes L₁ L₂ proof =
      if mth H toBytes L₁ = mth H toBytes (L₂.take L₁.length) then
        extractMthCollision H toBytes L₁ (L₂.take L₁.length)
      else
        extractConsistencyRootCollision H toBytes L₂ L₁.length (mth H toBytes L₁) proof := by
  rfl

/-- **Append-only consistency soundness** ([RFC6962], Section 2.1.2): if `verifyConsistency` accepts
a proof from `(L₁.length, mth L₁)` to `(L₂.length, mth L₂)` while `L₁ ≠ L₂.take L₁.length`, then
`extractConsistencyCollision` explicitly constructs an `H`-collision. -/
theorem extractConsistencyCollision_spec {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {L₁ L₂ : List (List UInt8)} {proof : List D}
    (hver : verifyConsistency H toBytes L₁.length L₂.length
      (mth H toBytes L₁) (mth H toBytes L₂) proof = true)
    (hne : L₁ ≠ L₂.take L₁.length) :
    ∃ u v, extractConsistencyCollision H toBytes L₁ L₂ proof = some (u, v) ∧
      u ≠ v ∧ H u = H v := by
  rw [extractConsistencyCollision]
  by_cases hroot : mth H toBytes L₁ = mth H toBytes (L₂.take L₁.length)
  · rw [ite_eq_left hroot]
    exact extractMthCollision_spec hpair hne hroot
  · rw [ite_eq_right hroot]
    exact extractConsistencyRootCollision_spec hpair hver hroot

/-! ### Checked concrete witnesses -/

section Witnesses

-- Simple computable 1-byte hash (`D = UInt8`, `toBytes b = [b]`) for executable witnesses.
private def witnessHash (xs : List UInt8) : UInt8 :=
  xs.foldl (fun acc b => acc * 31 + b + 1) 7

private def witnessLeaves5 : List (List UInt8) :=
  [[0x10], [0x20], [0x30], [0x40], [0x50]]

private def witnessLeaves7 : List (List UInt8) :=
  [[0x10], [0x20], [0x30], [0x40], [0x50], [0x60], [0x70]]

-- Non-power-of-two inclusion proof lengths and round-trips (`n = 5` and `n = 7`, RFC 6962 §2.1.3).
private example :
    (inclusionProof witnessHash (fun b => [b]) witnessLeaves7 0).length = 3 ∧
    (inclusionProof witnessHash (fun b => [b]) witnessLeaves7 6).length = 2 ∧
    verifyInclusion witnessHash (fun b => [b]) 4 5 [0x50]
      (inclusionProof witnessHash (fun b => [b]) witnessLeaves5 4)
      (mth witnessHash (fun b => [b]) witnessLeaves5) = true ∧
    verifyInclusion witnessHash (fun b => [b]) 6 7 [0x70]
      (inclusionProof witnessHash (fun b => [b]) witnessLeaves7 6)
      (mth witnessHash (fun b => [b]) witnessLeaves7) = true := by
  decide

-- Negative inclusion boundaries: wrong leaf, out-of-range index, empty tree, extra proof element.
private example :
    verifyInclusion witnessHash (fun b => [b]) 6 7 [0x71]
      (inclusionProof witnessHash (fun b => [b]) witnessLeaves7 6)
      (mth witnessHash (fun b => [b]) witnessLeaves7) = false ∧
    verifyInclusion witnessHash (fun b => [b]) 7 7 [0x70] []
      (mth witnessHash (fun b => [b]) witnessLeaves7) = false ∧
    verifyInclusion witnessHash (fun b => [b]) 0 0 [] [] (witnessHash []) = false ∧
    verifyInclusion witnessHash (fun b => [b]) 6 7 [0x70]
      (inclusionProof witnessHash (fun b => [b]) witnessLeaves7 6 ++ [0])
      (mth witnessHash (fun b => [b]) witnessLeaves7) = false := by
  decide

-- Consistency proof lengths & round-trips for `(3, 7)`, `(4, 7)`, `(6, 7)`, `(7, 7)`
-- (RFC 6962 §2.1.3).
private example :
    (consistencyProof witnessHash (fun b => [b]) witnessLeaves7 3).length = 4 ∧
    (consistencyProof witnessHash (fun b => [b]) witnessLeaves7 4).length = 1 ∧
    (consistencyProof witnessHash (fun b => [b]) witnessLeaves7 6).length = 3 ∧
    (consistencyProof witnessHash (fun b => [b]) witnessLeaves7 7).length = 0 ∧
    verifyConsistency witnessHash (fun b => [b]) 3 7
      (mth witnessHash (fun b => [b]) (witnessLeaves7.take 3))
      (mth witnessHash (fun b => [b]) witnessLeaves7)
      (consistencyProof witnessHash (fun b => [b]) witnessLeaves7 3) = true ∧
    verifyConsistency witnessHash (fun b => [b]) 4 7
      (mth witnessHash (fun b => [b]) (witnessLeaves7.take 4))
      (mth witnessHash (fun b => [b]) witnessLeaves7)
      (consistencyProof witnessHash (fun b => [b]) witnessLeaves7 4) = true ∧
    verifyConsistency witnessHash (fun b => [b]) 6 7
      (mth witnessHash (fun b => [b]) (witnessLeaves7.take 6))
      (mth witnessHash (fun b => [b]) witnessLeaves7)
      (consistencyProof witnessHash (fun b => [b]) witnessLeaves7 6) = true := by
  decide

-- Consistency negative boundaries: `first = 0`, `first > second`, extra proof element,
-- truncated proof, and non-empty proof when `first = second`.
private example :
    verifyConsistency witnessHash (fun b => [b]) 0 7 (witnessHash [])
      (mth witnessHash (fun b => [b]) witnessLeaves7) [] = false ∧
    verifyConsistency witnessHash (fun b => [b]) 7 6
      (mth witnessHash (fun b => [b]) witnessLeaves7)
      (mth witnessHash (fun b => [b]) (witnessLeaves7.take 6)) [] = false ∧
    verifyConsistency witnessHash (fun b => [b]) 3 7
      (mth witnessHash (fun b => [b]) (witnessLeaves7.take 3))
      (mth witnessHash (fun b => [b]) witnessLeaves7)
      (consistencyProof witnessHash (fun b => [b]) witnessLeaves7 3 ++ [0]) = false ∧
    verifyConsistency witnessHash (fun b => [b]) 3 7
      (mth witnessHash (fun b => [b]) (witnessLeaves7.take 3))
      (mth witnessHash (fun b => [b]) witnessLeaves7)
      (consistencyProof witnessHash (fun b => [b]) witnessLeaves7 3).tail = false ∧
    verifyConsistency witnessHash (fun b => [b]) 7 7
      (mth witnessHash (fun b => [b]) witnessLeaves7)
      (mth witnessHash (fun b => [b]) witnessLeaves7) [0] = false ∧
    verifyConsistency (fun _ : List UInt8 => ([0x00, 0x00] : List UInt8)) id 1 2
      [0x00, 0x00] [0x00, 0x00] [[0x00]] = false := by
  decide

-- Spec-compliant `c2sp.org/tlog-tiles` partial tiles and multi-level root reconstruction:
-- partial tiles are NEVER hashed into higher levels (`s = 7, H = 2, l = 1` has width 1, not 2),
-- tile hashes are prefix-immutable under append, and `s = 70000` / `s = 256` match the spec widths.
private example :
    tiledMth witnessHash (fun b => [b]) 1 witnessLeaves5 =
      mth witnessHash (fun b => [b]) witnessLeaves5 ∧
    tiledMth witnessHash (fun b => [b]) 2 witnessLeaves7 =
      mth witnessHash (fun b => [b]) witnessLeaves7 ∧
    tiledMth witnessHash (fun b => [b]) 2 [] = mth witnessHash (fun b => [b]) [] ∧
    (tileHashes witnessHash (fun b => [b]) 2 witnessLeaves7 0 0).length = 4 ∧
    (tileHashes witnessHash (fun b => [b]) 2 witnessLeaves7 0 1).length = 3 ∧
    (tileHashes witnessHash (fun b => [b]) 2 witnessLeaves7 1 0).length = 1 ∧
    (tileHashes witnessHash (fun b => [b]) 2 witnessLeaves5 0 1).isPrefixOf
      (tileHashes witnessHash (fun b => [b]) 2 witnessLeaves7 0 1) = true ∧
    (70000 / 2 ^ (0 * 8)) % 2 ^ 8 = 112 ∧
    (70000 / 2 ^ (1 * 8)) % 2 ^ 8 = 17 ∧
    (70000 / 2 ^ (2 * 8)) % 2 ^ 8 = 1 ∧
    (256 / 2 ^ (0 * 8)) % 2 ^ 8 = 0 ∧
    (256 / 2 ^ (1 * 8)) % 2 ^ 8 = 1 := by
  decide

-- Explicit collision extraction: `extractInclusionCollision`, direct
-- `extractConsistencyRootCollision` (`first = 4`, `firstRoot = 1 ≠ 0`, `proof = [0]` under
-- constant `H = 0`), and `extractConsistencyCollision` under a node-colliding hash.
private example :
    let H0 : List UInt8 → UInt8 := fun _ => 0
    let pInc := inclusionProof H0 (fun b => [b]) witnessLeaves5 2
    let Hnode : List UInt8 → UInt8 := fun xs =>
      if xs.head? = some 0x00 then witnessHash xs else 0
    let L₁ : List (List UInt8) := [[0x10]]
    let L₂ : List (List UInt8) := [[0x20], [0x30]]
    let pNode : List UInt8 := [leafHash Hnode [0x30]]
    (match extractInclusionCollision H0 (fun b => [b]) witnessLeaves5 2 [0x99] pInc with
      | some (u, v) => u != v && H0 u == H0 v
      | none => false) = true ∧
    verifyConsistency H0 (fun b => [b]) 4 5 1 0 [0] = true ∧
    (match extractConsistencyRootCollision H0 (fun b => [b]) witnessLeaves5 4 1 [0] with
      | some (u, v) => u != v && H0 u == H0 v
      | none => false) = true ∧
    verifyConsistency Hnode (fun b => [b]) 1 2
      (mth Hnode (fun b => [b]) L₁) (mth Hnode (fun b => [b]) L₂) pNode = true ∧
    (match extractConsistencyCollision Hnode (fun b => [b]) L₁ L₂ pNode with
      | some (u, v) => u != v && Hnode u == Hnode v
      | none => false) = true := by
  decide

end Witnesses

end Cslib.Crypto.Protocols.TLog
