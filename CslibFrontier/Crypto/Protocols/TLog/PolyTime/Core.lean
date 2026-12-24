/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Crypto.Protocols.TLog.MerkleLog
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Core Polynomial-Time Certificates for RFC 6962 Transparency Logs

This module provides the byte-string-to-bit-string bridge (reusing
`Turing.MultiTapeTM.encUInt8List`) and core uniform polynomial-time certificates
(`Turing.MultiTapeTM.ComputableInPolyTime`) for RFC 6962 transparency-log primitives
(`CslibFrontier.Crypto.Protocols.TLog.MerkleLog`):

* `Cslib.Crypto.Protocols.TLog.byteHash`: byte-string hash induced by a parameterized bit-string
  hash family `H : Param → List Bool → D` via `Turing.MultiTapeTM.encUInt8List`.
* Composable `ComputableInPolyTime` certificates for `leafHashInput`, `nodeHashInput`, `byteHash`,
  `mth` (over explicit leaf lists `encList encUInt8List`), and succinct binary-indexed (`encNat`)
  `foldInclusion` and `evalConsistency`.

## Main definitions

* `Cslib.Crypto.Protocols.TLog.encByteCollisionOption`: optional byte-string collision-pair
  encoding (`encSilentOption (encProd encUInt8List encUInt8List)`).
* `Cslib.Crypto.Protocols.TLog.byteHash`: byte-string hash induced by a bit-string hash family.

## Main results

* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_shiftRightWhileEven_encNat`,
  `Cslib.Crypto.Protocols.TLog.computableInPolyTime_shiftRightWhileEven`: polynomial-time
  certificates for iterated even right-shifting on binary pairs (`encProd encNat encNat`) and
  unary pairs (`encProd encUnary encUnary`).
* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_mth`: iterative adjacent-pair polynomial-time
  certificate for unpadded RFC 6962 `mth` on explicit leaf lists (`encList encUInt8List`).
* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_foldInclusion`,
  `Cslib.Crypto.Protocols.TLog.computableInPolyTime_evalConsistency`: uniform polynomial-time
  certificates for RFC 6962 inclusion and consistency proof folds with binary-encoded (`encNat`)
  leaf indices and tree sizes.
-/

public section

namespace Cslib.Crypto.Protocols.TLog

open Cslib.Crypto Turing.MultiTapeTM

/-! ### Byte-string hash and collision-pair bridge over `encUInt8List` -/

/-- Encoding of an optional extracted byte-string hash-collision pair: `none` as `[]` and
`some (u, v)` as `true :: encProd encUInt8List encUInt8List (u, v)`. -/
abbrev encByteCollisionOption : Option (List UInt8 × List UInt8) ↪ List Bool :=
  encSilentOption (encProd encUInt8List encUInt8List)

/-- Serialize an optional extracted byte-string hash collision `(u, v)` into a bit-string pair for
`Cslib.Crypto.collisionGameFor` (`none ↦ ([], [])`). -/
@[expose] def unwrapCollisionPair (opt : Option (List UInt8 × List UInt8)) :
    List Bool × List Bool :=
  opt.elim ([], []) fun uv => (encUInt8List uv.1, encUInt8List uv.2)

/-- `unwrapCollisionPair` is computable in polynomial time from `encByteCollisionOption` to
`encProd encBits encBits`. -/
@[program_certificate]
theorem computableInPolyTime_unwrapCollisionPair :
    ComputableInPolyTime unwrapCollisionPair
      encByteCollisionOption (encProd encBits encBits) := by
  have _ : ComputableInPolyTime (fun xs : List UInt8 => encUInt8List xs) encUInt8List encBits :=
    ComputableInPolyTime.encoding_comp .id'
  realize_ppt [unwrapCollisionPair]

/-- Byte-string hash induced by a parameterized bit-string hash family `H` via
`Turing.MultiTapeTM.encUInt8List`. -/
@[expose] def byteHash {Param D : Type*} (H : Param → List Bool → D) (d : Param)
    (xs : List UInt8) : D :=
  H d (encUInt8List xs)

/-- Domain-separated RFC 6962 leaf preimage formatting (`0x00 || leaf`) is computable in polynomial
time. -/
@[program_certificate]
theorem computableInPolyTime_leafHashInput {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List UInt8} (hf : ComputableInPolyTime f encIn encUInt8List) :
    ComputableInPolyTime (fun x => leafHashInput (f x)) encIn encUInt8List :=
  ComputableInPolyTime.uint8List_cons' (.const (0x00 : UInt8)) hf

/-- Domain-separated RFC 6962 internal-node preimage formatting (`0x01 || toBytes l || toBytes r`)
is computable in polynomial time whenever `toBytes` is. -/
@[program_certificate]
theorem computableInPolyTime_nodeHashInput {γ D : Type} {encIn : γ ↪ List Bool}
    {encD : D ↪ List Bool} {toBytes : D → List UInt8}
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {l r : γ → D}
    (hl : ComputableInPolyTime l encIn encD)
    (hr : ComputableInPolyTime r encIn encD) :
    ComputableInPolyTime (fun x => nodeHashInput toBytes (l x) (r x)) encIn encUInt8List :=
  ComputableInPolyTime.uint8List_cons' (.const (0x01 : UInt8))
    (ComputableInPolyTime.uint8List_append' (htoBytes.comp hl) (htoBytes.comp hr))

/-- Evaluating `byteHash H` is computable in polynomial time whenever `H` is. -/
@[program_certificate]
theorem computableInPolyTime_byteHash {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    {d : γ → Param} {xs : γ → List UInt8}
    (hd : ComputableInPolyTime d encIn encParam)
    (hxs : ComputableInPolyTime xs encIn encUInt8List) :
    ComputableInPolyTime (fun x => byteHash H (d x) (xs x)) encIn encD :=
  hH.comp (hd.prod (ComputableInPolyTime.encoding_comp hxs))

private theorem computableInPolyTime_leafHash {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    {d : γ → Param} {xs : γ → List UInt8}
    (hd : ComputableInPolyTime d encIn encParam)
    (hxs : ComputableInPolyTime xs encIn encUInt8List) :
    ComputableInPolyTime (fun x => leafHash (byteHash H (d x)) (xs x)) encIn encD :=
  computableInPolyTime_byteHash hH hd (computableInPolyTime_leafHashInput hxs)

private theorem computableInPolyTime_nodeHash {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {l r : γ → D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hl : ComputableInPolyTime l encIn encD)
    (hr : ComputableInPolyTime r encIn encD) :
    ComputableInPolyTime (fun x => nodeHash (byteHash H (d x)) toBytes (l x) (r x)) encIn encD :=
  computableInPolyTime_byteHash hH hd (computableInPolyTime_nodeHashInput htoBytes hl hr)

/-! ### Bit-stepping certificates -/

@[local fun_prop]
private theorem computableInPolyTime_isPowerOfTwo :
    ComputableInPolyTime isPowerOfTwo encNat encBool := by
  have hpow : ComputableInPolyTime (fun n : ℕ => 2 ^ (n.size - 1)) encNat encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_sub.comp (ComputableInPolyTime.binary_size.prod (.const 1)))
  exact ((by realize_ppt : ComputableInPolyTime
    (fun n : ℕ => n != 0 && (n == 2 ^ (n.size - 1))) encNat encBool)).of_enc_eq
    fun n => by simp only [isPowerOfTwo, Nat.log2_eq_size_sub_one]

private theorem halve_iterate_eq_of_lt_two_pow (P : ℕ → Bool) :
    ∀ (k m : ℕ) (x : ℕ × ℕ), x.1 < 2 ^ k → x.2 < 2 ^ k → k ≤ m →
      (fun y : ℕ × ℕ => if P y.1 then (y.1 / 2, y.2 / 2) else y)^[m] x =
        (fun y : ℕ × ℕ => if P y.1 then (y.1 / 2, y.2 / 2) else y)^[k] x
  | 0, m, ⟨fn, sn⟩, hlt1, hlt2, _ => by
    have hfn : fn = 0 := by simpa using hlt1
    have hsn : sn = 0 := by simpa using hlt2
    subst hfn hsn
    exact Function.iterate_fixed (by simp) m
  | _ + 1, 0, _, _, _, hle => by omega
  | k + 1, m + 1, x, hlt1, hlt2, hle => by
    let step : ℕ × ℕ → ℕ × ℕ := fun y => if P y.1 then (y.1 / 2, y.2 / 2) else y
    change step^[m + 1] x = step^[k + 1] x
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases hPx : P x.1 = true
    · have hstep : step x = (x.1 / 2, x.2 / 2) := ite_eq_left hPx
      rw [hstep]
      exact halve_iterate_eq_of_lt_two_pow P k m (x.1 / 2, x.2 / 2)
        (Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ'] using hlt1))
        (Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ'] using hlt2)) (by omega)
    · have hfix : step x = x := ite_eq_right hPx
      rw [hfix, Function.iterate_fixed hfix m, Function.iterate_fixed hfix k]

/-- Iterated simultaneous halving of a binary pair `(fn, sn)` (`encProd encNat encNat`) while
predicate `P fn` holds is computable in polynomial time whenever `P` is, since after at most
`min fn (fn.size + sn.size)` halving steps the pair reaches `(0, 0)` or a fixed point. -/
private theorem computableInPolyTime_halveIterate (P : ℕ → Bool)
    (hP : ComputableInPolyTime P encNat encBool) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (fun x : ℕ × ℕ => if P x.1 then (x.1 / 2, x.2 / 2) else x)^[p.1] (p.1, p.2))
      (encProd encNat encNat) (encProd encNat encNat) := by
  have hM : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.size + p.2.size)
      (encProd encNat encNat) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.binary_size.comp (.fst encNat encNat))
      (ComputableInPolyTime.binary_size.comp (.snd encNat encNat))
  have hcount : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 (p.1.size + p.2.size))
      (encProd encNat encNat) encUnary :=
    (ComputableInPolyTime.binary_min_unary' hM (.fst encNat encNat)).of_enc_eq fun p =>
      congrArg encUnary (Nat.min_comm _ _)
  have hiter := (ComputableInPolyTime.iterate_spec
    (encIn := encProd encNat encNat) (encState := encProd encNat encNat)
    (count := fun p => min p.1 (p.1.size + p.2.size)) (init := fun p => p)
    (step := fun x => if P x.1 then (x.1 / 2, x.2 / 2) else x)
    hcount .id' (by realize_ppt)
    (fun p _ x => x.1 ≤ p.1 ∧ x.2 ≤ p.2) (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun _ _ _ _ hx => by
      split_ifs
      · exact ⟨(Nat.div_le_self _ _).trans hx.1, (Nat.div_le_self _ _).trans hx.2⟩
      · exact hx)
    (size := fun p => (encProd encNat encNat p).length) .self
    (fun p _ x _ hx => by
      have h1 := length_encNat_mono hx.1
      have h2 := length_encNat_mono hx.2
      simp only [length_encProd]
      omega)).1
  refine hiter.of_enc_eq fun p => congrArg (encProd encNat encNat) ?_
  rcases le_total p.1 (p.1.size + p.2.size) with hle | hle
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right hle]
    exact halve_iterate_eq_of_lt_two_pow P (p.1.size + p.2.size) p.1 p
      ((Nat.lt_size_self p.1).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_right _ _)))
      ((Nat.lt_size_self p.2).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_left _ _)))
      hle

/-- Iterated conditional halving never increases either coordinate of `(fn, sn)`. -/
theorem halve_fst_snd_le (P : ℕ → Bool) (k fn sn : ℕ) :
    ((fun x : ℕ × ℕ => if P x.1 then (x.1 / 2, x.2 / 2) else x)^[k] (fn, sn)).1 ≤ fn ∧
      ((fun x : ℕ × ℕ => if P x.1 then (x.1 / 2, x.2 / 2) else x)^[k] (fn, sn)).2 ≤ sn := by
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    split_ifs
    · exact ⟨(Nat.div_le_self _ _).trans ih.1, (Nat.div_le_self _ _).trans ih.2⟩
    · exact ih

/-- Iterated simultaneous right-shifting of a binary pair `(fn, sn)` (`encProd encNat encNat`)
while `fn` is positive and even is computable in polynomial time. -/
theorem computableInPolyTime_shiftRightWhileEven_encNat :
    ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (fun x : ℕ × ℕ =>
          if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[p.1] (p.1, p.2))
      (encProd encNat encNat) (encProd encNat encNat) :=
  (computableInPolyTime_halveIterate (fun n => n != 0 && n % 2 == 0)
    (by realize_ppt)).of_enc_eq fun _ => by
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]

/-- Unary-pair specialization of `computableInPolyTime_shiftRightWhileEven_encNat`: iterated
simultaneous right-shifting on `encProd encUnary encUnary` is computable in polynomial time in the
unary length `fn + sn` (pseudo-polynomial in binary bit-length). -/
theorem computableInPolyTime_shiftRightWhileEven :
    ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (fun x : ℕ × ℕ =>
          if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[p.1] (p.1, p.2))
      (encProd encUnary encUnary) (encProd encUnary encUnary) := by
  have hbin := computableInPolyTime_shiftRightWhileEven_encNat.comp
    ((ComputableInPolyTime.unary_to_binary.comp (.fst encUnary encUnary)).prod
      (ComputableInPolyTime.unary_to_binary.comp (.snd encUnary encUnary)))
  exact ((ComputableInPolyTime.binary_to_unary_bounded hbin.fst' (.fst encUnary encUnary)
    fun p => by
      dsimp only [Function.comp_apply]
      simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using
        (halve_fst_snd_le (fun n => n != 0 && n % 2 == 0) p.1 p.1 p.2).1).prod
    (ComputableInPolyTime.binary_to_unary_bounded hbin.snd' (.snd encUnary encUnary)
      fun p => by
        dsimp only [Function.comp_apply]
        simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using
          (halve_fst_snd_le (fun n => n != 0 && n % 2 == 0) p.1 p.1 p.2).2)).of_enc_eq
    fun _ => rfl

/-! ### Iterative adjacent-pair certificate for unpadded RFC 6962 `mth` -/

private def pairUp {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (hs : List D) : List D :=
  (List.range ((hs.length + 1) / 2)).map fun i =>
    if 2 * i + 1 < hs.length then
      nodeHash H toBytes (hs.getD (2 * i) (H [])) (hs.getD (2 * i + 1) (H []))
    else
      hs.getD (2 * i) (H [])

private theorem length_pairUp {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (hs : List D) : (pairUp H toBytes hs).length = (hs.length + 1) / 2 := by
  simp [pairUp]

private theorem pairUp_append_of_even {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {l₁ l₂ : List D} (heven : l₁.length % 2 = 0) :
    pairUp H toBytes (l₁ ++ l₂) = pairUp H toBytes l₁ ++ pairUp H toBytes l₂ := by
  apply List.ext_getElem
  · simp only [List.length_append, length_pairUp]
    omega
  · intro i h1 h2
    simp only [pairUp, List.length_append, List.length_map, List.length_range] at h1 h2 ⊢
    by_cases hi : i < (l₁.length + 1) / 2
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_map, List.getElem_range,
        List.getElem_map, List.getElem_range]
      have h2i : 2 * i + 1 < l₁.length := by omega
      have h2i' : 2 * i + 1 < l₁.length + l₂.length := by omega
      simp only [h2i, h2i', ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : 2 * i < l₁.length),
        List.getElem?_append_left h2i]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range,
        List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range]
      have hge1 : l₁.length ≤ 2 * i := by omega
      have hge2 : l₁.length ≤ 2 * i + 1 := by omega
      have hsub1 : 2 * i - l₁.length = 2 * (i - (l₁.length + 1) / 2) := by omega
      have hsub2 : 2 * i + 1 - l₁.length = 2 * (i - (l₁.length + 1) / 2) + 1 := by omega
      have hiff : 2 * i + 1 < l₁.length + l₂.length ↔
          2 * (i - (l₁.length + 1) / 2) + 1 < l₂.length := by omega
      simp only [hiff, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hge1, List.getElem?_append_right hge2, hsub1, hsub2]

private theorem largestPowerOfTwoLt_pairUp {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) {hs : List D} (h3 : 3 ≤ hs.length) :
    largestPowerOfTwoLt (pairUp H toBytes hs).length = largestPowerOfTwoLt hs.length / 2 := by
  have hk_eq := largestPowerOfTwoLt_eq_two_pow_log (by omega : 2 ≤ hs.length)
  have hlog : 1 ≤ Nat.log 2 (hs.length - 1) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 (hs.length - 1) = j + 1 :=
    ⟨Nat.log 2 (hs.length - 1) - 1, by omega⟩
  have hk_lt := largestPowerOfTwoLt_lt (by omega : 1 ≤ hs.length)
  have h2k := le_two_mul_largestPowerOfTwoLt (by omega : 2 ≤ hs.length)
  have hkj : largestPowerOfTwoLt hs.length / 2 = 2 ^ j := by
    rw [hk_eq, hj, Nat.pow_succ]
    omega
  rw [hkj]
  refine largestPowerOfTwoLt_eq_of_pow ?_ ?_
  · rw [length_pairUp]
    rw [hk_eq, hj, Nat.pow_succ] at hk_lt
    omega
  · rw [length_pairUp]
    rw [hk_eq, hj, Nat.pow_succ] at h2k
    omega

private theorem mthFromHashes_pairUp {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (hs : List D) : mthFromHashes H toBytes (pairUp H toBytes hs) = mthFromHashes H toBytes hs := by
  induction hn : hs.length using Nat.strong_induction_on generalizing hs with
  | ind n ih =>
    by_cases hle2 : hs.length ≤ 2
    · rcases hs with _ | ⟨d₁, _ | ⟨d₂, _ | _⟩⟩
      · simp [pairUp]
      · simp [pairUp]
      · conv_rhs => rw [mthFromHashes_of_two_le H toBytes (by simp)]
        have hp : pairUp H toBytes [d₁, d₂] = [nodeHash H toBytes d₁ d₂] := by simp [pairUp]
        have hk : largestPowerOfTwoLt ([d₁, d₂] : List D).length = 1 := by
          simp [largestPowerOfTwoLt]
        rw [hp, hk]
        rfl
      · simp at hle2
    · have h3 : 3 ≤ hs.length := by omega
      have hk_eq := largestPowerOfTwoLt_eq_two_pow_log (by omega : 2 ≤ hs.length)
      have hlog : 1 ≤ Nat.log 2 (hs.length - 1) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
      have hk_even : largestPowerOfTwoLt hs.length % 2 = 0 := by
        obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 (hs.length - 1) = j + 1 :=
          ⟨Nat.log 2 (hs.length - 1) - 1, by omega⟩
        rw [hk_eq, hj, Nat.pow_succ]
        omega
      have hk_lt := largestPowerOfTwoLt_lt (by omega : 1 ≤ hs.length)
      have htake_len : (hs.take (largestPowerOfTwoLt hs.length)).length =
          largestPowerOfTwoLt hs.length :=
        (List.length_take ..).trans (Nat.min_eq_left hk_lt.le)
      have hsplit : pairUp H toBytes hs =
          pairUp H toBytes (hs.take (largestPowerOfTwoLt hs.length)) ++
            pairUp H toBytes (hs.drop (largestPowerOfTwoLt hs.length)) := by
        conv_lhs => rw [← List.take_append_drop (largestPowerOfTwoLt hs.length) hs]
        exact pairUp_append_of_even H toBytes (by simpa only [htake_len] using hk_even)
      conv_lhs => rw [mthFromHashes_of_two_le H toBytes (by rw [length_pairUp]; omega)]
      conv_rhs => rw [mthFromHashes_of_two_le H toBytes (by omega)]
      rw [largestPowerOfTwoLt_pairUp H toBytes h3, hsplit,
        List.take_append_of_le_length (by rw [length_pairUp, htake_len]; omega),
        List.take_of_length_le (by rw [length_pairUp, htake_len]; omega),
        List.drop_append_of_le_length (by rw [length_pairUp, htake_len]; omega),
        List.drop_of_length_le (by rw [length_pairUp, htake_len]; omega), List.nil_append]
      congr 1
      · exact ih (largestPowerOfTwoLt hs.length) (hn ▸ hk_lt)
          (hs.take (largestPowerOfTwoLt hs.length)) htake_len
      · have hpos := largestPowerOfTwoLt_pos (by omega : 2 ≤ hs.length)
        exact ih (hs.length - largestPowerOfTwoLt hs.length) (by omega)
          (hs.drop (largestPowerOfTwoLt hs.length)) (List.length_drop ..)

private theorem pairUp_iterate_headD {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (hs : List D) :
    ((pairUp H toBytes)^[hs.length] hs).headD (H []) = mthFromHashes H toBytes hs := by
  have hinv : ∀ i,
      mthFromHashes H toBytes ((pairUp H toBytes)^[i] hs) = mthFromHashes H toBytes hs ∧
      (((pairUp H toBytes)^[i] hs).length + i ≤ hs.length ∨
        ((pairUp H toBytes)^[i] hs).length ≤ 1) := by
    intro i
    induction i with
    | zero => exact ⟨rfl, Or.inl (by simp)⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(mthFromHashes_pairUp H toBytes _).trans ih.1, ?_⟩
      rw [length_pairUp]
      rcases ih.2 with hle | h1
      · by_cases hge2 : 2 ≤ ((pairUp H toBytes)^[i] hs).length
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  obtain ⟨hmth, hlen⟩ := hinv hs.length
  have hle1 : ((pairUp H toBytes)^[hs.length] hs).length ≤ 1 := by omega
  match hcur : (pairUp H toBytes)^[hs.length] hs with
  | [] =>
    rw [hcur] at hmth
    simpa [mthFromHashes] using hmth
  | [r] =>
    rw [hcur] at hmth
    simpa [mthFromHashes] using hmth
  | _ :: _ :: _ =>
    rw [hcur] at hle1
    simp at hle1

private theorem mem_pairUp_exists {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {hs : List D} {y : D} (hy : y ∈ pairUp H toBytes hs) :
    y ∈ hs ∨ ∃ u, y = H u := by
  simp only [pairUp, List.mem_map, List.mem_range] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  split_ifs with hlt
  · exact Or.inr ⟨_, rfl⟩
  · have h2i : 2 * i < hs.length := by omega
    rw [List.getD_eq_getElem _ _ h2i]
    exact Or.inl (List.getElem_mem h2i)

private structure PairUpIn (Param D : Type) where
  param : Param
  hs : List D

private enc_structure encPairUpIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : PairUpIn Param D where
  param : encParam, hs : (encList encD)

private theorem computableInPolyTime_pairUp {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime (fun p : PairUpIn Param D => pairUp (byteHash H p.param) toBytes p.hs)
      (encPairUpIn Param encParam D encD) (encList encD) := by
  have hlen : ComputableInPolyTime (fun p : PairUpIn Param D => (p.hs.length + 1) / 2)
      (encPairUpIn Param encParam D encD) encUnary := by realize_ppt
  have hd : ComputableInPolyTime (fun q : PairUpIn Param D × ℕ => q.1.param)
      (encProd (encPairUpIn Param encParam D encD) encUnary) encParam := by realize_ppt
  have hnil : ComputableInPolyTime (fun q : PairUpIn Param D × ℕ => byteHash H q.1.param [])
      (encProd (encPairUpIn Param encParam D encD) encUnary) encD :=
    computableInPolyTime_byteHash hH hd (.const [])
  have hleft : ComputableInPolyTime
      (fun q : PairUpIn Param D × ℕ => q.1.hs.getD (2 * q.2) (byteHash H q.1.param []))
      (encProd (encPairUpIn Param encParam D encD) encUnary) encD :=
    ComputableInPolyTime.listGetD_dyn (by realize_ppt) (by realize_ppt) hnil
  have hright : ComputableInPolyTime
      (fun q : PairUpIn Param D × ℕ => q.1.hs.getD (2 * q.2 + 1) (byteHash H q.1.param []))
      (encProd (encPairUpIn Param encParam D encD) encUnary) encD :=
    ComputableInPolyTime.listGetD_dyn (by realize_ppt) (by realize_ppt) hnil
  have hnode := computableInPolyTime_nodeHash hH htoBytes hd hleft hright
  have hcond : ComputableInPolyTime
      (fun q : PairUpIn Param D × ℕ => decide (2 * q.2 + 1 < q.1.hs.length))
      (encProd (encPairUpIn Param encParam D encD) encUnary) encBool := by realize_ppt
  have hbody : ComputableInPolyTime
      (fun q : PairUpIn Param D × ℕ =>
        if 2 * q.2 + 1 < q.1.hs.length then
          nodeHash (byteHash H q.1.param) toBytes (q.1.hs.getD (2 * q.2) (byteHash H q.1.param []))
            (q.1.hs.getD (2 * q.2 + 1) (byteHash H q.1.param []))
        else q.1.hs.getD (2 * q.2) (byteHash H q.1.param []))
      (encProd (encPairUpIn Param encParam D encD) encUnary) encD :=
    (hcond.ite hnode hleft).of_enc_eq fun q => by simp only [decide_eq_true_eq]
  exact ComputableInPolyTime.listTabulate hlen hbody

private theorem computableInPolyTime_mth_pair {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime (fun p : Param × List (List UInt8) => mth (byteHash H p.1) toBytes p.2)
      (encProd encParam (encList encUInt8List)) encD := by
  obtain ⟨poly, hpoly⟩ := hDlen
  have hleaf : ComputableInPolyTime
      (fun p : Param × List UInt8 => leafHash (byteHash H p.1) p.2)
      (encProd encParam encUInt8List) encD :=
    computableInPolyTime_leafHash hH (.fst _ _) (.snd _ _)
  have hpairUp : ComputableInPolyTime
      (fun p : Param × List D => pairUp (byteHash H p.1) toBytes p.2)
      (encProd encParam (encList encD)) (encList encD) :=
    (computableInPolyTime_pairUp hH htoBytes).comp
      (encPairUpIn_mk_polyTime Param encParam D encD (.fst _ _) (.snd _ _))
  have hnil : ComputableInPolyTime (fun p : Param × List (List UInt8) => byteHash H p.1 [])
      (encProd encParam (encList encUInt8List)) encD :=
    computableInPolyTime_byteHash hH (.fst _ _) (.const [])
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encProd encParam (encList encUInt8List))
    (encPar := encParam) (encState := encList encD)
    (par := fun p => p.1) (count := fun p => p.2.length)
    (init := fun p => p.2.map (leafHash (byteHash H p.1)))
    (step := fun d hs => pairUp (byteHash H d) toBytes hs)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hpairUp
    (fun p _ hs => hs.length ≤ p.2.length ∧
      ∀ y ∈ hs, (encD y).length ≤ poly.eval (encParam p.1).length)
    (fun p => ⟨by simp, fun y hy => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact hpoly p.1 _⟩)
    (fun p _ hs _ hinv => ⟨by
      rw [length_pairUp]
      omega, fun y hy => by
      rcases mem_pairUp_exists (byteHash H p.1) toBytes hy with hmem | ⟨_, rfl⟩
      · exact hinv.2 y hmem
      · exact hpoly p.1 _⟩)
    (size := fun p => p.2.length * (2 * poly.eval (encParam p.1).length + 1))
    (by
      have hpolyB : PolyBounded (fun p : Param × List (List UInt8) =>
          (encProd encParam (encList encUInt8List) p).length)
          (fun p => poly.eval (encParam p.1).length) :=
        PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval poly)
          (by growth_poly)
      growth_poly [hpolyB])
    (fun p _ hs _ hinv => length_encList_le_mul encD hinv.1 hinv.2)).1
  exact (ComputableInPolyTime.listHeadDWithInput hiter hnil).of_enc_eq fun p => by
    have := pairUp_iterate_headD (byteHash H p.1) toBytes (p.2.map (leafHash (byteHash H p.1)))
    simp only [List.length_map] at this
    exact congrArg encD this.symm

/-- Unpadded RFC 6962 `mth` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`.
-/
@[program_certificate]
theorem computableInPolyTime_mth {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {leaves : γ → List (List UInt8)}
    (hd : ComputableInPolyTime d encIn encParam)
    (hleaves : ComputableInPolyTime leaves encIn (encList encUInt8List)) :
    ComputableInPolyTime (fun x => mth (byteHash H (d x)) toBytes (leaves x)) encIn encD :=
  (computableInPolyTime_mth_pair hH hDlen htoBytes).comp (hd.prod hleaves)

/-! ### Certificates for `foldInclusion` and `evalConsistency` -/

private structure ConsFoldState (D : Type) where
  fn : ℕ
  sn : ℕ
  fr : D
  sr : D

private enc_structure encConsFoldState (D : Type) (encD : D ↪ List Bool) :
    ConsFoldState D where
  fn : encNat, sn : encNat, fr : encD, sr : encD

private def consFoldStep {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (st : Option (ConsFoldState D)) (c : D) : Option (ConsFoldState D) :=
  match st with
  | none => none
  | some s =>
    if s.sn = 0 then none
    else if s.fn % 2 = 1 ∨ s.fn = s.sn then
      let q := (fun x : ℕ × ℕ =>
        if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[s.fn] (s.fn, s.sn)
      some ⟨q.1 / 2, q.2 / 2, nodeHash H toBytes c s.fr, nodeHash H toBytes c s.sr⟩
    else
      some ⟨s.fn / 2, s.sn / 2, s.fr, nodeHash H toBytes s.sr c⟩

private theorem foldConsistency_eq_foldl {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (proof : List D) (fn sn : ℕ) (fr sr : D) :
    foldConsistency H toBytes fn sn fr sr proof =
      (proof.foldl (consFoldStep H toBytes) (some ⟨fn, sn, fr, sr⟩)).bind
        fun s => if s.sn = 0 then some (s.fr, s.sr) else none := by
  induction proof generalizing fn sn fr sr with
  | nil => rfl
  | cons c rest ih =>
    simp only [foldConsistency, List.foldl_cons, consFoldStep]
    split_ifs with h0 hcond
    · have hnone : ∀ l : List D, l.foldl (consFoldStep H toBytes) none = none := by
        intro l
        induction l with
        | nil => rfl
        | cons _ _ ih' => exact ih'
      rw [hnone]
      rfl
    · exact ih _ _ _ _
    · exact ih _ _ _ _

private structure ConsFoldStepIn (Param D : Type) where
  param : Param
  st : Option (ConsFoldState D)
  elem : D

private enc_structure encConsFoldStepIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : ConsFoldStepIn Param D where
  param : encParam, st : (encSilentOption (encConsFoldState D encD)), elem : encD

private theorem computableInPolyTime_consFoldStep {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : (Param × Option (ConsFoldState D)) × D =>
        consFoldStep (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam (encSilentOption (encConsFoldState D encD))) encD)
      (encSilentOption (encConsFoldState D encD)) := by
  have hshift := computableInPolyTime_shiftRightWhileEven_encNat
  have hnodeL1 : ComputableInPolyTime
      (fun q : ConsFoldStepIn Param D × ConsFoldState D =>
        nodeHash (byteHash H q.1.param) toBytes q.1.elem q.2.fr)
      (encProd (encConsFoldStepIn Param encParam D encD) (encConsFoldState D encD)) encD :=
    computableInPolyTime_nodeHash hH htoBytes (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hnodeL2 : ComputableInPolyTime
      (fun q : ConsFoldStepIn Param D × ConsFoldState D =>
        nodeHash (byteHash H q.1.param) toBytes q.1.elem q.2.sr)
      (encProd (encConsFoldStepIn Param encParam D encD) (encConsFoldState D encD)) encD :=
    computableInPolyTime_nodeHash hH htoBytes (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hnodeR : ComputableInPolyTime
      (fun q : ConsFoldStepIn Param D × ConsFoldState D =>
        nodeHash (byteHash H q.1.param) toBytes q.2.sr q.1.elem)
      (encProd (encConsFoldStepIn Param encParam D encD) (encConsFoldState D encD)) encD :=
    computableInPolyTime_nodeHash hH htoBytes (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hbody : ComputableInPolyTime
      (fun x : ConsFoldStepIn Param D =>
        x.st.elim none fun s =>
          if s.sn = 0 then none
          else if s.fn % 2 = 1 ∨ s.fn = s.sn then
            let q := (fun y : ℕ × ℕ =>
              if y.1 ≠ 0 ∧ y.1 % 2 = 0 then (y.1 / 2, y.2 / 2) else y)^[s.fn] (s.fn, s.sn)
            some ⟨q.1 / 2, q.2 / 2, nodeHash (byteHash H x.param) toBytes x.elem s.fr,
              nodeHash (byteHash H x.param) toBytes x.elem s.sr⟩
          else
            some ⟨s.fn / 2, s.sn / 2, s.fr, nodeHash (byteHash H x.param) toBytes s.sr x.elem⟩)
      (encConsFoldStepIn Param encParam D encD) (encSilentOption (encConsFoldState D encD)) := by
    realize_ppt
  have hreassoc : ComputableInPolyTime
      (fun q : (Param × Option (ConsFoldState D)) × D =>
        match q with | ((d, st), e) => (⟨d, st, e⟩ : ConsFoldStepIn Param D))
      (encProd (encProd encParam (encSilentOption (encConsFoldState D encD))) encD)
      (encConsFoldStepIn Param encParam D encD) :=
    encConsFoldStepIn_mk_polyTime Param encParam D encD
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) (.snd _ _)
  exact (hbody.comp hreassoc).of_enc_eq fun ⟨⟨_, st⟩, _⟩ => by cases st <;> rfl

private structure ConsFoldIn (Param D : Type) where
  param : Param
  fn : ℕ
  sn : ℕ
  fr : D
  sr : D
  proof : List D

private enc_structure encConsFoldIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : ConsFoldIn Param D where
  param : encParam, fn : encNat, sn : encNat, fr : encD, sr : encD, proof : (encList encD)

private theorem computableInPolyTime_foldConsistency {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : ConsFoldIn Param D =>
        foldConsistency (byteHash H x.param) toBytes x.fn x.sn x.fr x.sr x.proof)
      (encConsFoldIn Param encParam D encD) (encSilentOption (encProd encD encD)) := by
  obtain ⟨poly, hpoly⟩ := hDlen
  let B (x : ConsFoldIn Param D) :=
    (encD x.fr).length + (encD x.sr).length + poly.eval (encParam x.param).length
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encIn := encConsFoldIn Param encParam D encD) (encA := encD) (encL := encList encD)
    (encP := encParam) (encB := encSilentOption (encConsFoldState D encD))
    (par := fun x => x.param) (list := fun x => x.proof)
    (init := fun x => some ⟨x.fn, x.sn, x.fr, x.sr⟩)
    (step := fun d st c => consFoldStep (byteHash H d) toBytes st c)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_consFoldStep hH htoBytes)
    (fun x st => ∀ s, st = some s → s.fn ≤ x.fn ∧ s.sn ≤ x.sn ∧
      (encD s.fr).length ≤ B x ∧ (encD s.sr).length ≤ B x)
    (fun x _ hs => by
      cases hs
      exact ⟨le_rfl, le_rfl,
        (Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
        (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)⟩)
    (fun x st _ _ hinv s hs => by
      cases st with
      | none => simp [consFoldStep] at hs
      | some s₀ =>
        obtain ⟨h1, h2, h3, _⟩ := hinv s₀ rfl
        have hb : ∀ u, (encD (H x.param u)).length ≤ B x :=
          fun u => (hpoly x.param u).trans (Nat.le_add_left _ _)
        simp only [consFoldStep] at hs
        split_ifs at hs with h0 hcond
        · cases hs
          have hq := halve_fst_snd_le (fun n => n != 0 && n % 2 == 0) s₀.fn s₀.fn s₀.sn
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq
          exact ⟨(Nat.div_le_self _ _).trans (hq.1.trans h1),
            (Nat.div_le_self _ _).trans (hq.2.trans h2), hb _, hb _⟩
        · cases hs
          exact ⟨(Nat.div_le_self _ _).trans h1, (Nat.div_le_self _ _).trans h2, h3, hb _⟩)
    (size := fun x => 2 * (encNat x.fn).length + 2 * (encNat x.sn).length + 3 * B x + 4)
    (by
      dsimp only [B]
      growth_poly [PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly) (by growth_poly)])
    (fun x st hinv => length_encOption_le (encConsFoldState D encD) fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hinv s hs
      have hfn := length_encNat_mono h1
      have hsn := length_encNat_mono h2
      simp only [encConsFoldState_apply, length_encProd]
      omega)
  exact ((by realize_ppt : ComputableInPolyTime
    (fun x : ConsFoldIn Param D =>
      (x.proof.foldl (consFoldStep (byteHash H x.param) toBytes)
        (some ⟨x.fn, x.sn, x.fr, x.sr⟩)).elim none
          fun s => if s.sn = 0 then some (s.fr, s.sr) else none)
    (encConsFoldIn Param encParam D encD) (encSilentOption (encProd encD encD)))).of_enc_eq
    fun x => by
      rw [foldConsistency_eq_foldl]
      cases x.proof.foldl (consFoldStep (byteHash H x.param) toBytes)
        (some ⟨x.fn, x.sn, x.fr, x.sr⟩) <;> rfl

/-- RFC 6962 inclusion-proof folding (`foldInclusion`) on binary-encoded (`encNat`) index and bound
counters `(fn, sn)` is computable in polynomial time. -/
@[program_certificate]
theorem computableInPolyTime_foldInclusion {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {fn sn : γ → ℕ} {root : γ → D} {proof : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hfn : ComputableInPolyTime fn encIn encNat)
    (hsn : ComputableInPolyTime sn encIn encNat)
    (hroot : ComputableInPolyTime root encIn encD)
    (hproof : ComputableInPolyTime proof encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => foldInclusion (byteHash H (d x)) toBytes (fn x) (sn x) (root x) (proof x))
      encIn (encSilentOption encD) := by
  have hfold := (computableInPolyTime_foldConsistency hH hDlen htoBytes).comp
    (encConsFoldIn_mk_polyTime Param encParam D encD hd hfn hsn hroot hroot hproof)
  have hmap : ComputableInPolyTime
      (fun x => (foldConsistency (byteHash H (d x)) toBytes (fn x) (sn x) (root x) (root x)
        (proof x)).elim none fun p => some p.2)
      encIn (encSilentOption encD) := by
    have := hfold
    realize_ppt
  exact hmap.of_enc_eq fun x => by
    rw [foldInclusion_eq_map_snd_foldConsistency (fr := root x)]
    cases foldConsistency (byteHash H (d x)) toBytes (fn x) (sn x) (root x) (root x) (proof x) <;>
      rfl

private structure EvalConsIn (Param D : Type) where
  param : Param
  first : ℕ
  second : ℕ
  complete : Bool
  firstRoot : D
  proof : List D

private enc_structure encEvalConsIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : EvalConsIn Param D where
  param : encParam, first : encNat, second : encNat, complete : encBool,
  firstRoot : encD, proof : (encList encD)

private def evalConsBranch {Param D : Type} (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (x : EvalConsIn Param D) : Option (D × D) :=
  let proof' := if x.complete && isPowerOfTwo x.first then x.firstRoot :: x.proof else x.proof
  if proof'.length = 0 then none
  else
    let c := proof'.headD x.firstRoot
    let p := (fun y : ℕ × ℕ => if y.1 % 2 = 1 then (y.1 / 2, y.2 / 2) else y)^[x.first - 1]
      (x.first - 1, x.second - 1)
    foldConsistency (byteHash H x.param) toBytes p.1 p.2 c c proof'.tail

private theorem computableInPolyTime_evalConsBranch {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime (evalConsBranch H toBytes)
      (encEvalConsIn Param encParam D encD) (encSilentOption (encProd encD encD)) := by
  have hfold := computableInPolyTime_foldConsistency (encParam := encParam) (encD := encD)
    hH hDlen htoBytes
  have hshift : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (fun x : ℕ × ℕ => if x.1 % 2 = 1 then (x.1 / 2, x.2 / 2) else x)^[p.1] (p.1, p.2))
      (encProd encNat encNat) (encProd encNat encNat) :=
    (computableInPolyTime_halveIterate (fun n => n % 2 == 1) (by realize_ppt)).of_enc_eq
      fun _ => by simp only [beq_iff_eq]
  have hfoldIn : ComputableInPolyTime
      (fun x : EvalConsIn Param D =>
        let proof' :=
          if x.complete && isPowerOfTwo x.first then x.firstRoot :: x.proof else x.proof
        let c := proof'.headD x.firstRoot
        let p := (fun y : ℕ × ℕ => if y.1 % 2 = 1 then (y.1 / 2, y.2 / 2) else y)^[x.first - 1]
          (x.first - 1, x.second - 1)
        foldConsistency (byteHash H x.param) toBytes p.1 p.2 c c proof'.tail)
      (encEvalConsIn Param encParam D encD) (encSilentOption (encProd encD encD)) :=
    hfold.comp (by
      realize_ppt : ComputableInPolyTime
        (fun x : EvalConsIn Param D =>
          let proof' :=
            if x.complete && isPowerOfTwo x.first then x.firstRoot :: x.proof else x.proof
          let c := proof'.headD x.firstRoot
          let p := (fun y : ℕ × ℕ => if y.1 % 2 = 1 then (y.1 / 2, y.2 / 2) else y)^[x.first - 1]
            (x.first - 1, x.second - 1)
          (⟨x.param, p.1, p.2, c, c, proof'.tail⟩ : ConsFoldIn Param D))
        (encEvalConsIn Param encParam D encD) (encConsFoldIn Param encParam D encD))
  have hcond : ComputableInPolyTime
      (fun x : EvalConsIn Param D =>
        decide ((if x.complete && isPowerOfTwo x.first then x.firstRoot :: x.proof
          else x.proof).length = 0))
      (encEvalConsIn Param encParam D encD) encBool := by realize_ppt
  exact (hcond.ite (.const none) hfoldIn).of_enc_eq fun x => by
    simp only [evalConsBranch, decide_eq_true_eq]

private theorem computableInPolyTime_evalConsistency_struct {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : EvalConsIn Param D =>
        evalConsistency (byteHash H x.param) toBytes x.first x.second x.complete x.firstRoot
          x.proof)
      (encEvalConsIn Param encParam D encD) (encSilentOption (encProd encD encD)) := by
  have hbranch := computableInPolyTime_evalConsBranch (encParam := encParam) (encD := encD)
    hH hDlen htoBytes
  have hcomp : ComputableInPolyTime
      (fun x : EvalConsIn Param D =>
        if x.first = 0 ∨ x.second < x.first then none
        else if x.first = x.second then
          if x.complete then
            if x.proof.length = 0 then some (x.firstRoot, x.firstRoot) else none
          else
            if x.proof.length = 1 then
              let c := x.proof.headD x.firstRoot
              some (c, c)
            else none
        else evalConsBranch H toBytes x)
      (encEvalConsIn Param encParam D encD) (encSilentOption (encProd encD encD)) := by
    realize_ppt
  refine hcomp.of_enc_eq fun x => congrArg (encSilentOption (encProd encD encD)) ?_
  unfold evalConsistency evalConsBranch
  by_cases h1 : x.first = 0 ∨ x.second < x.first
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : x.first = x.second
    · simp only [h2, ↓reduceIte]
      cases x.complete <;> rcases x.proof with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp
    · simp only [h2, ↓reduceIte]
      cases hpf : (if (x.complete && isPowerOfTwo x.first) = true
        then x.firstRoot :: x.proof else x.proof) <;> simp

/-- RFC 6962 consistency-subproof evaluation (`evalConsistency`) on binary-encoded (`encNat`) tree
sizes `(first, second)` is computable in polynomial time. -/
@[program_certificate]
theorem computableInPolyTime_evalConsistency {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {first second : γ → ℕ} {complete : γ → Bool}
    {firstRoot : γ → D} {proof : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hfirst : ComputableInPolyTime first encIn encNat)
    (hsecond : ComputableInPolyTime second encIn encNat)
    (hcomplete : ComputableInPolyTime complete encIn encBool)
    (hfirstRoot : ComputableInPolyTime firstRoot encIn encD)
    (hproof : ComputableInPolyTime proof encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => evalConsistency (byteHash H (d x)) toBytes (first x) (second x) (complete x)
        (firstRoot x) (proof x))
      encIn (encSilentOption (encProd encD encD)) :=
  (computableInPolyTime_evalConsistency_struct hH hDlen htoBytes).comp
    (encEvalConsIn_mk_polyTime Param encParam D encD hd hfirst hsecond hcomplete hfirstRoot hproof)

/-! ### Non-vacuity and boundary witnesses for binary `encNat` certificates -/

private structure BinaryVerifyWitnessIn where
  tag : Bool
  first : ℕ
  second : ℕ
  digest : List UInt8
  proof : List (List UInt8)

private enc_structure encBinaryVerifyWitnessIn : BinaryVerifyWitnessIn where
  tag : encBool, first : encNat, second : encNat, digest : encUInt8List,
  proof : (encList encUInt8List)

-- Positive witness: succinct binary-encoded `(first, second)` evaluation certificates without any
-- leaf list, plus 1-digest acceptance at exponential binary size `2 ^ k`.
private example :
    let H : Bool → List Bool → List UInt8 :=
      fun tag bs => [if bs.headD tag then 0x01 else 0x00]
    ComputableInPolyTime
      (fun q : BinaryVerifyWitnessIn =>
        foldInclusion (byteHash H q.tag) id q.first (q.second - 1)
          (leafHash (byteHash H q.tag) q.digest) q.proof)
      encBinaryVerifyWitnessIn (encSilentOption encUInt8List) ∧
    ComputableInPolyTime
      (fun q : BinaryVerifyWitnessIn =>
        evalConsistency (byteHash H q.tag) id q.first q.second true q.digest q.proof)
      encBinaryVerifyWitnessIn (encSilentOption (encProd encUInt8List encUInt8List)) ∧
    (∀ (k : ℕ) (tag : Bool) (r sib : List UInt8),
      (encNat (2 ^ k)).length = k + 1 ∧
      foldInclusion (byteHash H tag) id (2 ^ k) (2 ^ k) r [sib] =
        some (nodeHash (byteHash H tag) id sib r)) := by
  intro H
  have hH : ComputableInPolyTime (fun p : Bool × List Bool => H p.1 p.2)
      (encProd encBool encBits) encUInt8List := by realize_ppt
  have hDlen : ∃ poly : Polynomial ℕ,
      ∀ d x, (encUInt8List (H d x)).length ≤ poly.eval (encBool d).length :=
    ⟨Polynomial.C 8, fun d x => by cases x.headD d <;> simp [H]⟩
  refine ⟨computableInPolyTime_foldInclusion hH hDlen .id' (by realize_ppt) (by realize_ppt)
      (by realize_ppt)
      (computableInPolyTime_byteHash hH (by realize_ppt)
        (computableInPolyTime_leafHashInput (by realize_ppt)))
      (by realize_ppt),
    computableInPolyTime_evalConsistency hH hDlen .id' (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (.const true) (by realize_ppt) (by realize_ppt), ?_⟩
  intro k tag r sib
  have hsz : (encNat (2 ^ k)).length = k + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len,
      Nat.size_eq_log_two_add_one (Nat.two_pow_pos k).ne', Nat.log_pow Nat.one_lt_two]
  refine ⟨hsz, ?_⟩
  have hstep :
      (fun x : ℕ × ℕ => if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x) =
      (fun x : ℕ × ℕ => if (x.1 != 0 && x.1 % 2 == 0) then (x.1 / 2, x.2 / 2) else x) := by
    funext x
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  have hshift :
      (fun x : ℕ × ℕ =>
        if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[2 ^ k] (2 ^ k, 2 ^ k) =
        (1, 1) := by
    have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self k)
    rw [hstep, halve_iterate_eq_of_lt_two_pow (fun n => n != 0 && n % 2 == 0) (k + 1) (2 ^ k)
      (2 ^ k, 2 ^ k) hlt hlt (Nat.succ_le_of_lt Nat.lt_two_pow_self)]
    clear hsz hstep hlt
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply]
      have hcond : ((2 ^ (j + 1) != 0) && (2 ^ (j + 1) % 2 == 0)) = true := by
        rw [Nat.pow_succ]
        simp
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [Nat.pow_succ]; omega
      simpa only [hcond, ↓reduceIte, hdiv] using ih
  have hne0 : 2 ^ k ≠ 0 := (Nat.two_pow_pos k).ne'
  simp only [foldInclusion, hne0, or_true, ↓reduceIte, hshift]

-- Negative and boundary witness: binary `encNat` cannot be converted to `encUnary` in polynomial
-- time (so unary-hypothesis certificates cannot accept binary `2 ^ k` inputs), and both
-- `foldInclusion` and `evalConsistency` reject malformed proof lengths at binary size `2 ^ k`.
private example :
    ¬ ComputableInPolyTime (fun n : ℕ => n) encNat encUnary ∧
    ¬ ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (fun x : ℕ × ℕ =>
          if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[p.1] (p.1, p.2))
      (encProd encNat encNat) (encProd encUnary encUnary) ∧
    (∀ (k : ℕ) (H' : List UInt8 → List UInt8) (r sib₁ sib₂ : List UInt8),
      foldInclusion H' id (2 ^ k) (2 ^ k) r [] = none ∧
      foldInclusion H' id 0 0 r [sib₁] = none ∧
      evalConsistency H' id (2 ^ k) (2 ^ (k + 1)) false r [] = none ∧
      evalConsistency H' id (2 ^ (k + 1)) (2 ^ k) true r [sib₁, sib₂] = none) := by
  have hno : ¬ ComputableInPolyTime (fun n : ℕ => n) encNat encUnary := fun h => by
    obtain ⟨bound, hbound, hle⟩ := h.polyBounded_length
    have hb2 : Cslib.PolynomiallyBounded (fun m : ℕ => bound (m + 2)) :=
      hbound.comp (by fun_prop : Cslib.PolynomiallyBounded (fun m : ℕ => m + 2))
    obtain ⟨N, hN⟩ := hb2.eventually_lt_two_pow.exists
    have hlen := hle (2 ^ (N + 1))
    have hsz : (encNat (2 ^ (N + 1))).length = N + 2 := by
      rw [encNat_apply, Nat.size_eq_bits_len,
        Nat.size_eq_log_two_add_one (Nat.two_pow_pos _).ne', Nat.log_pow Nat.one_lt_two]
    simp only [encUnary_apply, List.length_replicate, hsz] at hlen
    have : 2 * 2 ^ N = 2 ^ (N + 1) := by rw [Nat.pow_succ']
    omega
  refine ⟨hno, fun hsh => hno ?_, fun k H' r sib₁ sib₂ => ?_⟩
  · exact (hsh.comp ((ComputableInPolyTime.const 1).prod .id')).snd'.of_enc_eq fun _ => rfl
  · have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self k)
    have hne_eq : 2 ^ k ≠ 2 ^ (k + 1) := hlt.ne
    exact ⟨by simp [foldInclusion], by simp [foldInclusion],
      by simp [evalConsistency, Nat.not_lt.mpr hlt.le, hne_eq],
      by simp [evalConsistency, hlt]⟩

end Cslib.Crypto.Protocols.TLog
