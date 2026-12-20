/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Fin
import CslibFrontier.Probability.PMF.Marginal

/-!
# Naor–Shamir Visual Cryptography

This module formalizes Moni Naor and Adi Shamir's `(2, n)` and `(k, k)` visual secret sharing
constructions ([NaorShamir1994], 14-page author's copy: Definition 2.1, §3, and §4.2), where
shares are Boolean transparency grids sampled by randomly permuting the columns of two `n × m`
basis matrices `S0` (white pixel) and `S1` (black pixel), and reconstruction proceeds purely by
bitwise OR stacking of transparencies (`stackRow`, `stackWeight`) without computation:

1. **General model (`VisualScheme`, `IsThresholdVisualScheme`):**
   - `VisualScheme.shareDist b` applies a uniform random column permutation `π : Equiv.Perm (Fin m)`
     to `S0` (`b = false`) or `S1` (`b = true`).
   - `stackWeight Q (permuteCols M π) = stackWeight Q M` (`stackWeight_permuteCols`), so contrast
     bounds `(h, l)` with `l < h` hold deterministically for every share permutation
     (`IsThresholdVisualScheme.thresholdDecode_eq`).
   - `visualSecurity_of_colPerm`: exhibiting a single column permutation `σ` that sends `S0` to `S1`
     on the rows of `U` implies identical marginal `PMF` share distributions on `U` for `false`
     and `true`.
2. **Verified `(2, n)` family (`twoNScheme`, including `(2, 2)` at `n = 2`):**
   `m = n` subpixels with contrast `l = 1 < h = 2` (relative contrast `1 / n`, and `1 / 2` for
   `(2, 2)`) for every `2 ≤ n` (`twoNScheme_isThreshold`).
3. **Verified `(k, k)` Naor–Shamir family (`kkScheme` for `k = k' + 1`):**
   `m = 2 ^ k'` subpixels whose columns encode even-weight (`S0`) vs odd-weight (`S1`) subsets of
   `Fin (k' + 1)`, achieving contrast `l = 2 ^ k' - 1 < h = 2 ^ k'` and perfect security against
   every proper subset `U` (`kkScheme_isThreshold`).

## Scope

This module formalizes single-pixel `(k, n)` basis-matrix visual cryptography with contrast `(h, l)`
and perfect `PMF` security on forbidden row subsets. Unlike
`Cslib.Crypto.Protocols.SecretSharing.AccessScheme` (which reconstructs an exact element of `Key`
via an active decoder), visual cryptography restricts decoding to monotone Boolean OR-stacking
followed by visual weight thresholding (`l < h`). General monotone access structures beyond `(2, n)`
and `(k, k)`, multi-pixel image composition, and adaptive/cheating extensions are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.VisualScheme`: basis-matrix pair `(S0, S1)`.
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.permuteCols`,
  `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.VisualScheme.shareDist`: column permutation
  and randomized share distribution.
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.stackRow`,
  `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.stackWeight`: OR-superposition and its
  Hamming weight.
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.IsThresholdVisualScheme`: `(k, l, h)`
  threshold contrast and perfect visual security predicate (`[NaorShamir1994]`, Definition 2.1).
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.twoNScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.kkScheme`: canonical `(2, n)` and `(k, k)`
  constructions (`[NaorShamir1994]`, §3 and §4.2).

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.stackWeight_permuteCols`: permutation
  invariance of OR-stacked Hamming weight.
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.IsThresholdVisualScheme.thresholdDecode_eq`:
  deterministic threshold recovery for any qualified coalition and share permutation.
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.visualSecurity_of_colPerm`: column-permutation
  witness lemma for perfect visual security.
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.twoNScheme_isThreshold`: `(2, n)` (`2 ≤ n`,
  including `(2, 2)`) visual cryptography scheme (`[NaorShamir1994]`, §3).
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.kkScheme_isThreshold`: `(k' + 1, k' + 1)`
  visual cryptography scheme (`[NaorShamir1994]`, §4.2, Lemma 4.2).

## References

* [M. Naor, A. Shamir, *Visual Cryptography*][NaorShamir1994], Definition 2.1, §3, and §4.2
  (Construction 2 and Lemma 4.2; 14-page author's copy, LNCS 950 pagination unverified).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.VisualCrypto

open Cslib.Probability

/-- A visual cryptography basis-matrix pair `S0` (white) and `S1` (black) for `n` participants
and pixel expansion `m`. -/
structure VisualScheme (n m : ℕ) where
  /-- Basis matrix of subpixels for a white (`false`) pixel. -/
  S0 : Matrix (Fin n) (Fin m) Bool
  /-- Basis matrix of subpixels for a black (`true`) pixel. -/
  S1 : Matrix (Fin n) (Fin m) Bool

/-- Permute the columns of a Boolean transparency matrix `M` by `π : Equiv.Perm (Fin m)`. -/
@[expose]
def permuteCols {n m : ℕ} (M : Matrix (Fin n) (Fin m) Bool) (π : Equiv.Perm (Fin m)) :
    Matrix (Fin n) (Fin m) Bool :=
  fun i j => M i (π j)

/-- The randomized share-matrix distribution of `C` on pixel `b : Bool`, obtained by applying a
uniformly random column permutation to `S0` (`false`) or `S1` (`true`). -/
noncomputable def VisualScheme.shareDist {n m : ℕ} (C : VisualScheme n m) (b : Bool) :
    PMF (Matrix (Fin n) (Fin m) Bool) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
    (fun π => permuteCols (if b then C.S1 else C.S0) π)

/-- Superimpose (OR-stack) the transparencies of coalition `Q` at subpixel column `j`. -/
@[expose]
def stackRow {n m : ℕ} (Q : Finset (Fin n)) (M : Matrix (Fin n) (Fin m) Bool) (j : Fin m) :
    Bool :=
  decide (∃ i ∈ Q, M i j = true)

/-- The Hamming weight (number of black subpixels) of the OR-superposition of coalition `Q`. -/
@[expose]
def stackWeight {n m : ℕ} (Q : Finset (Fin n)) (M : Matrix (Fin n) (Fin m) Bool) : ℕ :=
  (Finset.univ.filter (fun j => stackRow Q M j = true)).card

/-- Specification of a `(k, n)` threshold visual cryptography scheme ([NaorShamir1994],
Definition 2.1, 14-page author's copy): `h` corresponds to the paper's black threshold `d`, and `l`
corresponds to `d - α * m` (conditions 1–2 are `white_le` and `black_ge`, condition 3 is
`secure`). Accepted deviations from Definition 2.1: (a) basis collections are fixed to all column
permutations of `S0` and `S1`; (b) `white_le` and `black_ge` quantify over all coalitions `Q` with
`k ≤ Q.card` rather than `Q.card = k`; (c) equal sub-collection frequencies are formalized via
`PMF.map` under uniform column permutations. Intended for `k ≤ n` (when `n < k`, `white_le` and
`black_ge` hold vacuously because `Q.card ≤ n < k`). -/
structure IsThresholdVisualScheme {n m : ℕ} (C : VisualScheme n m) (k l h : ℕ) : Prop where
  /-- Strict visual contrast gap between white (`≤ l`) and black (`≥ h`) pixels. -/
  contrast_lt : l < h
  /-- Every qualified coalition stacking `S0` has at most `l` black subpixels. -/
  white_le : ∀ Q : Finset (Fin n), k ≤ Q.card → stackWeight Q C.S0 ≤ l
  /-- Every qualified coalition stacking `S1` has at least `h` black subpixels. -/
  black_ge : ∀ Q : Finset (Fin n), k ≤ Q.card → h ≤ stackWeight Q C.S1
  /-- Every forbidden coalition sees the exact same `PMF` share distribution for `false` and
  `true`. -/
  secure : ∀ U : Finset (Fin n), U.card < k →
    (C.shareDist false).map (fun M (u : U) => M u.val) =
      (C.shareDist true).map (fun M (u : U) => M u.val)

/-- Column permutations preserve the stacked Hamming weight of any coalition `Q`. -/
theorem stackWeight_permuteCols {n m : ℕ} (Q : Finset (Fin n)) (M : Matrix (Fin n) (Fin m) Bool)
    (π : Equiv.Perm (Fin m)) :
    stackWeight Q (permuteCols M π) = stackWeight Q M := by
  unfold stackWeight
  refine Finset.card_bijective π π.bijective fun j => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Thresholding the stacked weight at `h` recovers the encrypted bit `b` deterministically for
every qualified coalition `Q` and every share permutation `π`. -/
theorem IsThresholdVisualScheme.thresholdDecode_eq {n m k l h : ℕ} {C : VisualScheme n m}
    (hC : IsThresholdVisualScheme C k l h) {Q : Finset (Fin n)} (hQ : k ≤ Q.card) (b : Bool)
    (π : Equiv.Perm (Fin m)) :
    decide (h ≤ stackWeight Q (permuteCols (if b then C.S1 else C.S0) π)) = b := by
  cases b
  · simpa [stackWeight_permuteCols] using lt_of_le_of_lt (hC.white_le Q hQ) hC.contrast_lt
  · simpa [stackWeight_permuteCols] using hC.black_ge Q hQ

/-- **Column-permutation security lemma:** if a permutation `σ : Equiv.Perm (Fin m)` aligns the
rows of `U` in `C.S0` with those in `C.S1`, then `C` has identical marginal `PMF` share
distributions on `U` for `false` and `true`. -/
theorem visualSecurity_of_colPerm {n m : ℕ} {C : VisualScheme n m} {U : Finset (Fin n)}
    (σ : Equiv.Perm (Fin m)) (hσ : ∀ (u : U) (j : Fin m), C.S0 u.val (σ j) = C.S1 u.val j) :
    (C.shareDist false).map (fun M (u : U) => M u.val) =
      (C.shareDist true).map (fun M (u : U) => M u.val) := by
  rw [VisualScheme.shareDist, VisualScheme.shareDist,
    PMF.map_map_eq_map _ (k := fun π (u : U) => permuteCols C.S0 π u.val) fun _ => rfl]
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.mulLeft σ)]
  exact (PMF.map_map_eq_map _ fun π => funext fun u => funext fun j => hσ u (π j)).trans
    (PMF.map_map_eq_map _ fun _ => rfl).symm

section TwoOfN

/-- The canonical `(2, n)` visual cryptography scheme ([NaorShamir1994], §3, 14-page author's
copy; `m = n`, specializing to `(2, 2)` when `n = 2`): `S0` places `true` in column `0` of every
row, while `S1` is the identity matrix. -/
@[expose]
def twoNScheme (n : ℕ) : VisualScheme n n where
  S0 := fun _ j => decide (j.val = 0)
  S1 := fun i j => decide (i.val = j.val)

/-- Formalizes [NaorShamir1994], §3 (14-page author's copy): for every `n ≥ 2`, `twoNScheme n`
is a `(2, n)` threshold visual cryptography scheme with `l = 1 < h = 2` (relative contrast `1 / n`,
and `1 / 2` for `(2, 2)`). -/
theorem twoNScheme_isThreshold {n : ℕ} (hn : 2 ≤ n) :
    IsThresholdVisualScheme (twoNScheme n) 2 1 2 where
  contrast_lt := by decide
  white_le Q _ := (Finset.card_le_card (t := {⟨0, by omega⟩}) fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, stackRow, twoNScheme,
      decide_eq_true_eq, Finset.mem_singleton, Fin.ext_iff] at hj ⊢
    grind).trans_eq (Finset.card_singleton _)
  black_ge Q hQ := by
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Q.card)
    refine (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun j hj => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, stackRow, twoNScheme, decide_eq_true_eq] at hj ⊢
    grind
  secure U hU := by
    rcases U.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · exact visualSecurity_of_colPerm (Equiv.refl _)
        fun u _ => absurd u.property (Finset.notMem_empty _)
    · let z : Fin n := ⟨0, by omega⟩
      refine visualSecurity_of_colPerm (Equiv.swap z i₀) fun u j => ?_
      have hu : u.val = i₀ := Finset.card_le_one.mp (by omega) _ u.property _ hi₀
      simp [twoNScheme, hu, ← Fin.ext_iff, show (0 : ℕ) = z.val from rfl,
        ← (Equiv.swap z i₀).eq_symm_apply, eq_comm]

end TwoOfN

section KOfK

/-- The canonical `(k, k)` Naor–Shamir visual cryptography scheme ([NaorShamir1994], §4.2,
Construction 2, 14-page author's copy) for `k = k' + 1` participants with pixel expansion
`m = 2 ^ k'` (`r = (2 ^ k')!` permutations): columns of `S0` (resp. `S1`) encode all even-weight
(resp. odd-weight) binary vectors of length `k' + 1`. -/
@[expose]
def kkScheme (k' : ℕ) : VisualScheme (k' + 1) (2 ^ k') :=
  let parity (j : Fin (2 ^ k')) : Bool :=
    decide ((Finset.univ.filter (fun r : Fin k' => j.val.testBit r.val = true)).card % 2 = 1)
  { S0 := fun i j => if _ : i.val < k' then j.val.testBit i.val else parity j
    S1 := fun i j => if _ : i.val < k' then j.val.testBit i.val else !(parity j) }

private def flipCol {k' : ℕ} (r₀ : Fin k') (j : Fin (2 ^ k')) : Fin (2 ^ k') :=
  (BitVec.ofFin j ^^^ ((1#k') <<< r₀.val)).toFin

private lemma flipCol_involutive {k' : ℕ} (r₀ : Fin k') : Function.Involutive (flipCol r₀) :=
  fun _ => by
    rw [flipCol, flipCol, BitVec.ofFin_toFin, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero, BitVec.toFin_ofFin]

private def flipColPerm {k' : ℕ} (r₀ : Fin k') : Equiv.Perm (Fin (2 ^ k')) :=
  (flipCol_involutive r₀).toPerm

private lemma flipCol_testBit {k' : ℕ} (r₀ r : Fin k') (j : Fin (2 ^ k')) :
    (flipCol r₀ j).val.testBit r.val =
      if r = r₀ then !(j.val.testBit r.val) else j.val.testBit r.val := by
  rw [← BitVec.getLsbD_ofFin (flipCol r₀ j), ← BitVec.getLsbD_ofFin j, flipCol,
    BitVec.ofFin_toFin, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  grind [Fin.ext_iff, r.isLt]

private lemma kkScheme_last_flipCol {k' : ℕ} (r₀ : Fin k') (j : Fin (2 ^ k')) :
    (kkScheme k').S0 (Fin.last k') (flipCol r₀ j) = (kkScheme k').S1 (Fin.last k') j := by
  simp only [kkScheme, Fin.val_last, lt_irrefl, ↓reduceDIte]
  set S := Finset.univ.filter fun r : Fin k' => j.val.testBit r.val = true
  set S' := Finset.univ.filter fun r : Fin k' => (flipCol r₀ j).val.testBit r.val = true
  rw [← decide_not, decide_eq_decide]
  by_cases hr₀ : r₀ ∈ S
  · have hS' : S' = S.erase r₀ := Finset.ext fun r => by grind [flipCol_testBit]
    have := hS' ▸ Finset.card_erase_add_one hr₀
    omega
  · have hS' : S' = insert r₀ S := Finset.ext fun r => by grind [flipCol_testBit]
    have := hS' ▸ Finset.card_insert_of_notMem hr₀
    omega

private lemma kkScheme_secure (k' : ℕ) :
    ∀ U : Finset (Fin (k' + 1)), U.card < k' + 1 →
      ((kkScheme k').shareDist false).map (fun M (u : U) => M u.val) =
        ((kkScheme k').shareDist true).map (fun M (u : U) => M u.val) := by
  intro U hU
  obtain ⟨miss, _, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := U) (t := Finset.univ) (by simpa using hU)
  by_cases hlt : miss.val < k'
  · refine visualSecurity_of_colPerm (flipColPerm ⟨miss.val, hlt⟩) fun u j => ?_
    have hune : u.val ≠ miss := fun h => hmiss (h ▸ u.property)
    by_cases hu : u.val.val < k'
    · simpa [kkScheme, hu, flipColPerm, show (⟨u.val.val, hu⟩ : Fin k') ≠ ⟨miss.val, hlt⟩ by
        grind [Fin.ext_iff]] using flipCol_testBit ⟨miss.val, hlt⟩ ⟨u.val.val, hu⟩ j
    · simpa [show u.val = Fin.last k' by grind [Fin.ext_iff], flipColPerm] using
        kkScheme_last_flipCol ⟨miss.val, hlt⟩ j
  · exact visualSecurity_of_colPerm (Equiv.refl _) fun u j => by
      simp [kkScheme, show u.val.val < k' by grind [Fin.ext_iff]]

/-- Formalizes [NaorShamir1994], §4.2, Lemma 4.2 (14-page author's copy; `m = 2 ^ k'`,
`α = 1 / 2 ^ k'`, `k = k' + 1`): for every `k' : ℕ`, `kkScheme k'` is a `(k' + 1, k' + 1)`
threshold visual cryptography scheme with `l = 2 ^ k' - 1 < h = 2 ^ k'` and perfect security on
every proper subset `U` (`U.card < k' + 1`). -/
theorem kkScheme_isThreshold (k' : ℕ) :
    IsThresholdVisualScheme (kkScheme k') (k' + 1) (2 ^ k' - 1) (2 ^ k') where
  contrast_lt := Nat.sub_lt (Nat.two_pow_pos k') Nat.one_pos
  white_le Q _ := by
    rw [stackWeight]
    simpa [Finset.card_erase_of_mem] using
      Finset.card_le_card (t := Finset.univ.erase (⟨0, Nat.two_pow_pos k'⟩ : Fin (2 ^ k')))
        fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, stackRow, decide_eq_true_eq,
            Finset.mem_erase, and_true] at hj ⊢
          rintro rfl
          obtain ⟨i, _, hi⟩ := hj
          simp [kkScheme] at hi
  black_ge Q hQ := by
    have hQuniv : Q = Finset.univ :=
      Finset.eq_univ_of_card Q (le_antisymm (Finset.card_le_univ Q) (by simpa using hQ))
    rw [stackWeight, hQuniv, Finset.filter_true_of_mem fun j _ => ?_, Finset.card_fin]
    rw [stackRow, decide_eq_true_eq]
    by_cases hex : ∃ r : Fin k', j.val.testBit r.val = true
    · obtain ⟨r, hr⟩ := hex
      exact ⟨r.castSucc, Finset.mem_univ _, by simp [kkScheme, r.isLt, hr]⟩
    · exact ⟨Fin.last k', Finset.mem_univ _, by
        simp [kkScheme, Finset.filter_eq_empty_iff.mpr fun r _ h => hex ⟨r, h⟩]⟩
  secure := kkScheme_secure k'

end KOfK

end Cslib.Crypto.Protocols.SecretSharing.VisualCrypto
