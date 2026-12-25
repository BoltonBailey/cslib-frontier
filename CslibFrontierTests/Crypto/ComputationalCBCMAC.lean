/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Crypto.Computational.CBCMAC
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Crypto.Computational.PseudorandomFunction.LastBlockMask
import CslibFrontier.Crypto.Negligible.Dyadic

/-!
# Ordinary-Import Client Tests for Computational CBC-MAC and Length-Prepended CBC-MAC

Exercises `CslibFrontier.Crypto.Computational.CBCMAC` through an ordinary `module` import (without
`import all`):

1. Concrete kernel-checked (`decide` / `rfl`) evaluations of `cbcMacFamily`, `prependLengthWord`,
   `lengthPrependedCbcMacFamily`, `ofFn_blockCountBlock`, `cbcFixedBlockMAC`, and
   `lengthPrependedBlockMAC`, plus subtle model-boundary witnesses (malformed-length rejection,
   repeated identical oracle queries under `IsPrefixFreeOn`, and `directReplyPrefixFreeAdv`
   relying on `n`-bit valid oracle replies without defensive `List.take n` truncation).
2. Explicit `IsOraclePPT` certificates and concrete non-vacuous numerical advantage bounds at
   `n = 16` for an adaptive 2-query prefix-free distinguisher on `cbcMacFamily` and for
   variable-length PRF and `SUFCMA` MAC security of `lengthPrependedCbcMacFamily`.
3. Asymptotic compositions from an arbitrary `PseudorandomFunction` for
   `PrefixFreePseudorandomFunctionOn`, `PseudorandomFunctionOn`, `PseudorandomFunctionOver`,
   `MACSUFCMAOn`, `MACEUFCMAOn` (via `macSufCmaOn_iff_macEufCmaOn`), and `MACScheme.SUFCMA` /
   `MACScheme.EUFCMA`.
4. Client instantiations of the 1-to-2-block length-extension attack (`cbcExtensionForger`,
   `not_macSufCmaOn_cbcMacFamily`, `not_prfOn_cbcMacFamily`).
-/

public section

namespace CslibFrontierTests.Crypto.ComputationalCBCMAC

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.PRF (boundedBlockWordValid nonemptyBlockWordValid
  nonemptyBlockWordValid_spec)
open scoped NNReal

/-! ### 1. Concrete Word-Level Evaluations and Model Boundaries -/

/-- Toy length-preserving block family `F_k(x) = ¬(k ⊕ x)` with `F_k(0^n) = ¬k`. -/
def xnorFamily (key query : List Bool) : List Bool :=
  List.zipWith (fun k q => !(xor k q)) key query

theorem length_xnorFamily (key query : List Bool) (h : query.length = key.length) :
    (xnorFamily key query).length = key.length := by
  simp [xnorFamily, h]

-- Single-block and 2-block evaluations of `cbcMacFamily` at `n = 2`.
example : cbcMacFamily xnorFamily [true, false] [false, false] = [false, true] := by decide

example :
    cbcMacFamily xnorFamily [true, false] [false, false, false, true] = [false, true] := by
  decide

-- An aligned suffix preserves equal nonempty tags, while an unaligned suffix fails closed to `[]`
-- on both sides.
example :
    cbcMacFamily xnorFamily [true, false] ([false, false] ++ [true, true]) =
      cbcMacFamily xnorFamily [true, false] ([false, false, false, true] ++ [true, true]) ∧
    cbcMacFamily xnorFamily [true, false] ([false, false] ++ [true, true, false]) = [] ∧
    cbcMacFamily xnorFamily [true, false] ([false, false] ++ [true, true, false]) =
      cbcMacFamily xnorFamily [true, false] ([false, false, false, true] ++ [true, true, false]) :=
  ⟨cbcMacFamily_append_congr xnorFamily (by decide) (by decide) (by decide),
    by decide,
    cbcMacFamily_append_congr xnorFamily (by decide) (by decide) (by decide)⟩

-- Only the final block is masked. Extra mask bits are ignored.
example : PRF.xorLastBlockWord 2 [true, false, true] [true, true, false, true] =
    [true, true, true, true] := by decide

-- The same-cap construction is secure on nonempty aligned CBC-MAC inputs.
example {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
        (nonemptyBlockWordValid id (fun _ => 2)) PRF.xorLastBlockWord (cbcMacFamily F) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (nonemptyBlockWordValid id (fun _ => 2)) id A n))
      (IsOraclePPT (Operation := Unit) encBool) :=
  (hF.prefixFreePRF_cbcMac (.const 2)).xorLastBlockWord_indistinguishable
    .id' (.const 2) .id' negligible_inv_two_pow

-- Empty-message (`0`-block) and 1-block evaluations of `prependLengthWord` and
-- `lengthPrependedCbcMacFamily` at `n = 2`: `[]` prepends `0^2 = [false, false]`, while a 1-block
-- message prepends `lowBits 2 1 = [true, false]`.
example : prependLengthWord 2 [] = [false, false] := by decide

example : prependLengthWord 2 [false, true] = [true, false, false, true] := by decide

example : lengthPrependedCbcMacFamily xnorFamily [true, false] [] = [false, true] := by decide

example : lengthPrependedCbcMacFamily xnorFamily [true, false] [false, false] = [true, false] := by
  decide

-- Exact bit-level agreement between `prependLengthWord` and `LengthPrependedCBCMAC`'s typed
-- `blockCountBlock` at `n = 4, L = 7, k = 5` (`5 = 1 + 4`, little-endian
-- `[true, false, true, false]`).
example :
    List.ofFn (blockCountBlock (n := 4) (L := 7) (by decide) ⟨5, by decide⟩) =
      [true, false, true, false] := by
  rw [ofFn_blockCountBlock]
  decide

-- `cbcFixedBlockMAC` and `lengthPrependedBlockMAC` sign and verify honest fixed-block tags
-- (`k n = 0` authenticates `[]`).
example :
    let hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => xnorFamily p.1 p.2)
        (encProd encBits encBits) encBits := by unfold xnorFamily; polytime
    let M := cbcFixedBlockMAC (fun _ => 2) (ComputableInPolyTime.const 2) xnorFamily hpoly
    M.sign [true, false] [false, false, false, true] = pure [false, true] ∧
      M.verify [true, false] [false, false, false, true] [false, true] = true := by
  dsimp only
  rw [cbcFixedBlockMAC_sign, cbcFixedBlockMAC_verify]
  exact ⟨congrArg pure (by decide), by decide⟩

example :
    let hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => xnorFamily p.1 p.2)
        (encProd encBits encBits) encBits := by unfold xnorFamily; polytime
    let M := lengthPrependedBlockMAC (fun _ => 0) (ComputableInPolyTime.const 0) xnorFamily hpoly
    M.sign [true, false] [] = pure [false, true] ∧
      M.verify [true, false] [] [false, true] = true := by
  dsimp only
  rw [lengthPrependedBlockMAC_sign, lengthPrependedBlockMAC_verify]
  exact ⟨congrArg pure (by decide), by decide⟩

-- Negative regressions for short messages, trailing partial blocks, length extension, and
-- nonempty messages under the empty key.
example :
    let hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => xnorFamily p.1 p.2)
        (encProd encBits encBits) encBits := by unfold xnorFamily; polytime
    let M1 := cbcFixedBlockMAC (fun _ => 1) (ComputableInPolyTime.const 1) xnorFamily hpoly
    let L1 := lengthPrependedBlockMAC (fun _ => 1) (ComputableInPolyTime.const 1) xnorFamily hpoly
    cbcMacFamily xnorFamily [true, false] [true] = [] ∧
      M1.verify [true, false] [true] [false, false] = false ∧
      M1.verify [true, false] [] [false, false] = false ∧
      cbcMacFamily xnorFamily [true, false] ([false, false] ++ [true]) = [] ∧
      lengthPrependedCbcMacFamily xnorFamily [true, false] ([false, false] ++ [true]) = [] ∧
      M1.verify [true, false] ([false, false] ++ [true]) [false, true] = false ∧
      L1.verify [true, false] ([false, false] ++ [true]) [true, false] = false ∧
      M1.verify [true, false] [false, false] [false, true] = true ∧
      M1.verify [true, false] ([false, false] ++ [false, true]) [false, true] = false ∧
      M1.verify [] [true] [] = false ∧
      L1.verify [] [true] [] = false := by
  dsimp only
  simp only [cbcFixedBlockMAC_verify, lengthPrependedBlockMAC_verify]
  decide

-- Universal rejection of short nonempty messages (`0 < msg.length < sk.length`) across all
-- block families and schedules, and of all short messages (`msg.length < sk.length`) when
-- `0 < ℓ sk.length`.
example (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (sk msg tag : List Bool) (hpos : 0 < msg.length) (hshort : msg.length < sk.length) :
    cbcMacFamily family sk msg = [] ∧
      (cbcFixedBlockMAC ℓ hℓ family hpoly).sign sk msg = pure [] ∧
      (cbcFixedBlockMAC ℓ hℓ family hpoly).verify sk msg tag = false := by
  have hndvd : ¬ sk.length ∣ msg.length := Nat.not_dvd_of_pos_of_lt hpos hshort
  have hne : msg.length ≠ ℓ sk.length * sk.length := fun h =>
    hndvd (h ▸ dvd_mul_left _ _)
  refine ⟨cbcMacFamily_eq_nil_of_not_dvd family sk hndvd, ?_, ?_⟩
  · simp [cbcFixedBlockMAC_sign, prfOracle, hne]
  · simp [cbcFixedBlockMAC_verify, hne]

example (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (sk msg tag : List Bool) (hpos : 0 < ℓ sk.length) (hshort : msg.length < sk.length) :
    (cbcFixedBlockMAC ℓ hℓ family hpoly).sign sk msg = pure [] ∧
      (cbcFixedBlockMAC ℓ hℓ family hpoly).verify sk msg tag = false := by
  have hlt : msg.length < ℓ sk.length * sk.length :=
    hshort.trans_le (Nat.le_mul_of_pos_left _ hpos)
  have hne : msg.length ≠ ℓ sk.length * sk.length := Nat.ne_of_lt hlt
  exact ⟨by simp [cbcFixedBlockMAC_sign, prfOracle, hne],
    by simp [cbcFixedBlockMAC_verify, hne]⟩

-- Universal rejection of trailing partial blocks (`0 < pad.length < sk.length`) across both
-- word evaluators and both fixed-block MACs, separating `msg ++ pad` from `msg` for every
-- length-preserving block family.
example (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (sk msg pad tag : List Bool) (halign : sk.length ∣ msg.length)
    (hpadPos : 0 < pad.length) (hpadLt : pad.length < sk.length) :
    cbcMacWord family sk.length sk (msg ++ pad) = [] ∧
      lengthPrependedCbcMacWord family sk.length sk (msg ++ pad) = [] ∧
      cbcMacFamily family sk (msg ++ pad) ≠ cbcMacFamily family sk msg ∧
      lengthPrependedCbcMacFamily family sk (msg ++ pad) ≠
        lengthPrependedCbcMacFamily family sk msg ∧
      (cbcFixedBlockMAC ℓ hℓ family hpoly).verify sk (msg ++ pad) tag = false ∧
      (lengthPrependedBlockMAC ℓ hℓ family hpoly).verify sk (msg ++ pad) tag = false := by
  have hn : 0 < sk.length := lt_trans hpadPos hpadLt
  have hndvd : ¬ sk.length ∣ (msg ++ pad).length := by
    rw [List.length_append, Nat.dvd_add_right halign]
    exact Nat.not_dvd_of_pos_of_lt hpadPos hpadLt
  have hne : (msg ++ pad).length ≠ ℓ sk.length * sk.length := fun h =>
    hndvd (h ▸ dvd_mul_left _ _)
  have hcbcNil := cbcMacWord_eq_nil_of_not_dvd family sk hndvd
  have hlpWordNil := lengthPrependedCbcMacWord_eq_nil_of_not_dvd family sk hndvd
  have hlpNil := lengthPrependedCbcMacFamily_eq_nil_of_not_dvd family sk hndvd
  have hcbcNe : cbcMacFamily family sk (msg ++ pad) ≠ cbcMacFamily family sk msg := fun h => by
    have hl := congrArg List.length h
    rw [cbcMacFamily, hcbcNil, length_cbcMacFamily hlen sk msg halign] at hl
    simp only [List.length_nil] at hl
    omega
  have hlpNe : lengthPrependedCbcMacFamily family sk (msg ++ pad) ≠
      lengthPrependedCbcMacFamily family sk msg := fun h => by
    have hl := congrArg List.length h
    rw [hlpNil, length_lengthPrependedCbcMacFamily hlen sk msg halign] at hl
    simp only [List.length_nil] at hl
    omega
  exact ⟨hcbcNil, hlpWordNil, hcbcNe, hlpNe,
    by simp only [cbcFixedBlockMAC_verify, beq_false_of_ne hne, Bool.false_and],
    by simp only [lengthPrependedBlockMAC_verify, beq_false_of_ne hne, Bool.false_and]⟩

-- Universal rejection of 1-to-2-block length-extension forgeries on `cbcFixedBlockMAC` when
-- `ℓ sk.length = 1`.
example (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (sk : List Bool) (hskPos : 0 < sk.length) (h1 : ℓ sk.length = 1) :
    let m₀ := List.replicate sk.length false
    let tag := cbcMacFamily family sk m₀
    (cbcFixedBlockMAC ℓ hℓ family hpoly).verify sk m₀ tag = true ∧
      (cbcFixedBlockMAC ℓ hℓ family hpoly).verify sk (m₀ ++ tag) tag = false := by
  intro m₀ tag
  have htagLen : tag.length = sk.length :=
    length_cbcMacFamily hlen sk m₀ (by simp [m₀])
  have hne : (m₀ ++ tag).length ≠ ℓ sk.length * sk.length := by
    simp only [List.length_append, htagLen, h1, m₀, List.length_replicate, one_mul]
    omega
  exact ⟨by simp [cbcFixedBlockMAC_verify, h1, m₀, tag],
    by simp only [cbcFixedBlockMAC_verify, beq_false_of_ne hne, Bool.false_and]⟩

-- Universal rejection of nonempty messages under the empty key `sk = []` across both MACs.
example (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (msg tag : List Bool) (hne : msg ≠ []) :
    (cbcFixedBlockMAC ℓ hℓ family hpoly).sign [] msg = pure [] ∧
      (cbcFixedBlockMAC ℓ hℓ family hpoly).verify [] msg tag = false ∧
      (lengthPrependedBlockMAC ℓ hℓ family hpoly).sign [] msg = pure [] ∧
      (lengthPrependedBlockMAC ℓ hℓ family hpoly).verify [] msg tag = false := by
  have hlenNe : msg.length ≠ 0 := List.length_pos_of_ne_nil hne |>.ne'
  exact ⟨by simp [cbcFixedBlockMAC_sign, prfOracle, hlenNe],
    by simp [cbcFixedBlockMAC_verify, hlenNe],
    by simp [lengthPrependedBlockMAC_sign, prfOracle, hlenNe],
    by simp [lengthPrependedBlockMAC_verify, hlenNe]⟩

-- Subtle boundary 1: malformed (non-block-aligned or overlong or empty-for-basic-CBC) oracle
-- queries return `[]` without invoking the keyed family or recording a MAC query.
example : nonemptyBlockWordValid id (fun _ => 2) 2 [] = false := by decide
example : nonemptyBlockWordValid id (fun _ => 2) 2 [true] = false := by decide
example :
    nonemptyBlockWordValid id (fun _ => 2) 2 [true, false, true, false, true, false] =
      false := by decide
example : boundedBlockWordValid id (fun _ => 2) 2 [] = true := by decide
example : boundedBlockWordValid id (fun _ => 2) 2 [true] = false := by decide

example : boundedBlockWordValid id (fun _ => 2) 0 [true] = false := by decide
example : nonemptyBlockWordValid id (fun _ => 2) 0 [] = false := by decide
example : nonemptyBlockWordValid id (fun _ => 2) 2 [true, false] = true := by decide

example :
    macSigningOracleOn (boundedBlockWordValid id (fun _ => 2))
      (lengthPrependedCbcMacFamily xnorFamily)
      2 [true, false] ((), [true]) [] = pure ([], []) := by
  simp [macSigningOracleOn, macChannelSigningOracleOn, boundedBlockWordValid, id_eq]

example : cbcMacQuery (fun _ => 2) 2 ((), []) = pure [] := by
  simp [cbcMacQuery, nonemptyBlockWordValid, boundedBlockWordValid, id_eq]

example : cbcMacQuery (fun _ => 2) 2 ((), [true]) = pure [] := by
  simp [cbcMacQuery, nonemptyBlockWordValid, boundedBlockWordValid, id_eq]

example : lengthPrependedQuery (fun _ => 2) 2 ((), [true]) = pure [] := by
  simp [lengthPrependedQuery, boundedBlockWordValid, id_eq]

-- Subtle boundary 2: [BonehShoup2023] Definition 4.5 allows repeated *identical* queries (`x = y`)
-- in a prefix-free distinguisher (`WordPrefixFree` and `IsPrefixFreeOn` only forbid `x ≠ y` with
-- `x <+: y`).
/-- Two-query distinguisher that queries the same valid 1-block message `1^n` twice and checks
consistency of the two returned tags. -/
def repeatSameBlockAdv : OracleDistinguisher := fun n _ => do
  let tag1 ← List.take n <$> ProbOracleComp.query ((), List.replicate n true)
  let tag2 ← List.take n <$> ProbOracleComp.query ((), List.replicate n true)
  return tag1 == tag2

theorem isPrefixFreeOn_repeatSameBlockAdv (n : ℕ) :
    IsPrefixFreeOn (nonemptyBlockWordValid id (fun _ => 2) n) n (repeatSameBlockAdv n []) := by
  intro oracle _ _ res hres x hx _ y hy _ hxy _
  have hstep : repeatSameBlockAdv n [] =
      .liftBind (.inr ((), List.replicate n true)) (fun raw1 =>
        .liftBind (.inr ((), List.replicate n true)) (fun raw2 =>
          .pure ((raw1.take n) == (raw2.take n)))) := by
    simp only [repeatSameBlockAdv, ProbOracleComp.query, OracleComp.query,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    rfl
  rw [hstep] at hres
  simp only [wordQueryRunDist, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hres
  obtain ⟨_, ⟨_, rfl, rfl⟩, rfl⟩ := hres
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact hxy rfl

-- Subtle boundary 3: `IsPrefixFreeOn valid outLen` constrains valid oracle replies to have length
-- `outLen`, admitting distinguishers that use a returned `n`-bit block directly (with only a loose
-- `2 * n` PPT cap rather than defensive `List.take n` truncation) to form a 3-block query
-- `tag1 ++ 0^n ++ 1^n` when `tag1 != 0^n`.
/-- Adaptive distinguisher that embeds a valid `n`-bit reply `tag1 ≠ 0^n` directly as the first
block of its second query `tag1 ++ 0^n ++ 1^n` without `List.take n` truncation. -/
def directReplyPrefixFreeAdv : OracleDistinguisher := fun n _ => do
  let tag1 ← List.take (2 * n) <$> ProbOracleComp.query ((), List.replicate n false)
  let tag2 ← List.take n <$>
    ProbOracleComp.query ((),
      if tag1 == List.replicate n false then
        List.replicate n false
      else
        tag1 ++ List.replicate n false ++ List.replicate n true)
  return tag2.headD false

theorem isOraclePPT_directReplyPrefixFreeAdv : IsOraclePPT encBool directReplyPrefixFreeAdv := by
  let EIn := encProd encUnary encBits
  have hq1 : IsOraclePPTOn EIn encBits
      (fun p : ℕ × List Bool =>
        List.take (2 * p.1) <$> ProbOracleComp.query ((), List.replicate p.1 false)) :=
    IsOraclePPTOn.query_take () (by dsimp only [EIn]; polytime) (by dsimp only [EIn]; polytime)
  let EPost := encProd EIn encBits
  have hnPost : ComputableInPolyTime (fun x : (ℕ × List Bool) × List Bool => x.1.1)
      EPost encUnary := by dsimp only [EPost, EIn]; fun_prop
  have hmsg2 : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Bool =>
        if x.2 == List.replicate x.1.1 false then
          List.replicate x.1.1 false
        else
          x.2 ++ List.replicate x.1.1 false ++ List.replicate x.1.1 true)
      EPost encBits := by
    dsimp only [EPost, EIn]
    polytime
  have hq2 : IsOraclePPTOn EPost encBool
      (fun x : (ℕ × List Bool) × List Bool =>
        (fun tag2 : List Bool => tag2.headD false) <$>
          (List.take x.1.1 <$>
            ProbOracleComp.query ((),
              if x.2 == List.replicate x.1.1 false then
                List.replicate x.1.1 false
              else
                x.2 ++ List.replicate x.1.1 false ++ List.replicate x.1.1 true))) :=
    (IsOraclePPTOn.query_take () hmsg2 hnPost).map (by polytime)
  exact (hq1.bind_with hq2).isOraclePPT

theorem isPrefixFreeOn_directReplyPrefixFreeAdv (n : ℕ) :
    IsPrefixFreeOn (nonemptyBlockWordValid id (fun _ => 3) n)
      n (directReplyPrefixFreeAdv n []) := by
  intro oracle _ horacleLen res hres x hx hxVal y hy _ hxy hpre
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hpos, _, hcap⟩ := nonemptyBlockWordValid_spec.mp hxVal
    simp only [id_eq, Nat.mul_zero] at hcap
    exact (Nat.not_le_of_gt hpos hcap).elim
  · have hstep : directReplyPrefixFreeAdv n [] =
        .liftBind (.inr ((), List.replicate n false)) (fun raw1 =>
          let tag1 := raw1.take (2 * n)
          .liftBind (.inr ((),
              if tag1 == List.replicate n false then
                List.replicate n false
              else
                tag1 ++ List.replicate n false ++ List.replicate n true))
            (fun raw2 => .pure ((raw2.take n).headD false))) := by
      simp only [directReplyPrefixFreeAdv, ProbOracleComp.query, OracleComp.query,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rfl
    rw [hstep] at hres
    simp only [wordQueryRunDist, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hres
    obtain ⟨_, ⟨_, rfl, rfl⟩, rfl⟩ := hres
    have hval0 : nonemptyBlockWordValid id (fun _ => 3) n (List.replicate n false) = true := by
      simp only [nonemptyBlockWordValid_spec, id_eq, List.length_replicate]
      exact ⟨hn, dvd_refl n, by omega⟩
    have hrawLen : (oracle (List.replicate n false)).length = n := horacleLen _ hval0
    let tag1 := (oracle (List.replicate n false)).take (2 * n)
    have htagLen : tag1.length = n := by
      dsimp only [tag1]
      rw [List.take_of_length_le (by omega), hrawLen]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    by_cases hbeq : (tag1 == List.replicate n false) = true
    · simp only [tag1, hbeq, ↓reduceIte] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact hxy rfl
    · have hneTag : tag1 ≠ List.replicate n false := fun h => hbeq (beq_iff_eq.mpr h)
      simp only [tag1, Bool.eq_false_iff.mpr hbeq, Bool.false_eq_true, ↓reduceIte] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · rw [hy, List.append_assoc] at hpre
        obtain ⟨rest, hEq⟩ := hpre
        have htakeEq := congrArg (List.take n) hEq
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
          List.take_append_of_le_length htagLen.ge, List.take_of_length_le htagLen.le] at htakeEq
        exact hneTag htakeEq.symm
      · rw [hx] at hpre
        have hlen := hpre.length_le
        simp only [List.length_append, List.length_replicate] at hlen
        omega
      · exact hxy (hx.trans hy.symm)

theorem isPrefixFreeOraclePPT_directReplyPrefixFreeAdv :
    IsPrefixFreeOraclePPT (nonemptyBlockWordValid id (fun _ => 3)) id directReplyPrefixFreeAdv :=
  ⟨isOraclePPT_directReplyPrefixFreeAdv, isPrefixFreeOn_directReplyPrefixFreeAdv⟩

-- Against a wrong-length oracle `fun _ => []` at `n = 1`, `directReplyPrefixFreeAdv 1 []` issues
-- `[false]` then `[false, true]`, which is not prefix-free on
-- `nonemptyBlockWordValid id (fun _ => 3) 1`.
example :
    ∃ res ∈ (wordQueryRunDist (fun _ => []) (directReplyPrefixFreeAdv 1 [])).support,
      ¬ WordPrefixFree (nonemptyBlockWordValid id (fun _ => 3) 1) res.2 := by
  refine ⟨(false, [[false], [false, true]]), ?_, ?_⟩
  · have hstep : directReplyPrefixFreeAdv 1 [] =
        .liftBind (.inr ((), [false])) (fun raw1 =>
          let tag1 := raw1.take 2
          .liftBind (.inr ((),
              if tag1 == [false] then [false] else tag1 ++ [false] ++ [true]))
            (fun raw2 => .pure ((raw2.take 1).headD false))) := by
      simp only [directReplyPrefixFreeAdv, Nat.mul_one, List.replicate, ProbOracleComp.query,
        OracleComp.query, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rfl
    rw [hstep]
    simp [wordQueryRunDist]
  · intro hpf
    exact hpf [false] (by simp) (by decide) [false, true] (by simp) (by decide) (by decide)
      ⟨[true], rfl⟩

/-! ### 2. Adaptive Prefix-Free Distinguisher, Certified Reductions, and Concrete Bounds -/

/-- Adaptive 2-query word distinguisher: queries the 1-block message `1^n`, inspects the first tag
bit, and adaptively queries the 2-block message `0^n ++ 1^n` (when `true`) or `0^n ++ 0^n` (when
`false`). At every `n ≥ 1`, the first query starts with `true` while the second starts with
`false`, so neither is a prefix of the other; at `n = 0`, `nonemptyBlockWordValid id` rejects all
queries. -/
def adaptivePrefixFreeAdv : OracleDistinguisher := fun n _ => do
  let tag1 ← List.take n <$> ProbOracleComp.query ((), List.replicate n true)
  let tag2 ← List.take n <$>
    ProbOracleComp.query ((),
      if tag1.headD false then
        List.replicate n false ++ List.replicate n true
      else
        List.replicate (2 * n) false)
  return tag2.headD false

theorem isOraclePPT_adaptivePrefixFreeAdv : IsOraclePPT encBool adaptivePrefixFreeAdv := by
  let EIn := encProd encUnary encBits
  have hq1 : IsOraclePPTOn EIn encBits
      (fun p : ℕ × List Bool =>
        List.take p.1 <$> ProbOracleComp.query ((), List.replicate p.1 true)) :=
    IsOraclePPTOn.query_take () (by dsimp only [EIn]; polytime) (by dsimp only [EIn]; fun_prop)
  let EPost := encProd EIn encBits
  have hnPost : ComputableInPolyTime (fun x : (ℕ × List Bool) × List Bool => x.1.1)
      EPost encUnary := by dsimp only [EPost, EIn]; fun_prop
  have hmsg2 : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Bool =>
        if x.2.headD false then
          List.replicate x.1.1 false ++ List.replicate x.1.1 true
        else
          List.replicate (2 * x.1.1) false)
      EPost encBits := by
    dsimp only [EPost, EIn]
    polytime
  have hq2 : IsOraclePPTOn EPost encBool
      (fun x : (ℕ × List Bool) × List Bool =>
        (fun tag2 : List Bool => tag2.headD false) <$>
          (List.take x.1.1 <$>
            ProbOracleComp.query ((),
              if x.2.headD false then
                List.replicate x.1.1 false ++ List.replicate x.1.1 true
              else
                List.replicate (2 * x.1.1) false))) :=
    (IsOraclePPTOn.query_take () hmsg2 hnPost).map (by polytime)
  exact (hq1.bind_with hq2).isOraclePPT

theorem isQueryBounded_adaptivePrefixFreeAdv (n : ℕ) :
    (adaptivePrefixFreeAdv n []).IsQueryBounded 2 := by
  unfold adaptivePrefixFreeAdv
  have h1 : (List.take n <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), List.replicate n true)).IsQueryBounded 1 := by
    unfold ProbOracleComp.IsQueryBounded
    rw [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.isCostBounded_query _ _
  change OracleComp.IsCostBounded _ _ (1 + 1)
  refine h1.bind fun _ => ?_
  rw [bind_pure_comp, OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.isCostBounded_query _ _

private theorem head_replicate_true_ne_false {n : ℕ} (hn : 0 < n) (tail : List Bool) :
    ¬ (List.replicate n true).IsPrefix (List.replicate n false ++ tail) := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  rintro ⟨rest, hEq⟩
  simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hEq
  exact Bool.false_ne_true hEq.1.symm

theorem isPrefixFreeOn_adaptivePrefixFreeAdv (n : ℕ) :
    IsPrefixFreeOn (nonemptyBlockWordValid id (fun _ => 2) n) n (adaptivePrefixFreeAdv n []) := by
  intro oracle _ _ res hres x hx hxVal y hy _ hxy hpre
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hpos, _, hcap⟩ := nonemptyBlockWordValid_spec.mp hxVal
    simp only [id_eq, Nat.mul_zero] at hcap
    exact (Nat.not_le_of_gt hpos hcap).elim
  · have hstep1 : adaptivePrefixFreeAdv n [] =
        .liftBind (.inr ((), List.replicate n true)) (fun raw1 =>
          .liftBind (.inr ((),
              if (raw1.take n).headD false then
                List.replicate n false ++ List.replicate n true
              else
                List.replicate (2 * n) false))
            (fun raw2 => .pure ((raw2.take n).headD false))) := by
      simp only [adaptivePrefixFreeAdv, ProbOracleComp.query, OracleComp.query,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rfl
    rw [hstep1] at hres
    simp only [wordQueryRunDist, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hres
    obtain ⟨_, ⟨_, rfl, rfl⟩, rfl⟩ := hres
    let msg2 := if ((oracle (List.replicate n true)).take n).headD false then
        List.replicate n false ++ List.replicate n true
      else
        List.replicate (2 * n) false
    have hmsg2 : msg2 = List.replicate n false ++
        (if ((oracle (List.replicate n true)).take n).headD false then
          List.replicate n true
        else
          List.replicate n false) := by
      dsimp only [msg2]
      split_ifs
      · rfl
      · rw [Nat.two_mul, List.replicate_add]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · change y = msg2 at hy
      rw [hy, hmsg2] at hpre
      exact head_replicate_true_ne_false hn _ hpre
    · change x = msg2 at hx
      rw [hx, hmsg2] at hpre
      have hlen : (List.replicate n false ++ _).length ≤ (List.replicate n true).length :=
        hpre.length_le
      simp only [List.length_append, List.length_replicate] at hlen
      split_ifs at hlen <;> simp only [List.length_replicate] at hlen <;> omega
    · exact hxy (hx.trans hy.symm)

theorem isPrefixFreeOraclePPT_adaptivePrefixFreeAdv :
    IsPrefixFreeOraclePPT (nonemptyBlockWordValid id (fun _ => 2)) id adaptivePrefixFreeAdv :=
  ⟨isOraclePPT_adaptivePrefixFreeAdv, isPrefixFreeOn_adaptivePrefixFreeAdv⟩

-- Certified reductions preserve `IsOraclePPT` with no assumptions on constructed objects.
example : IsOraclePPT encBool
    (cbcMacToPrfDistinguisher (fun _ => 2) adaptivePrefixFreeAdv) :=
  isOraclePPT_cbcMacToPrfDistinguisher (ComputableInPolyTime.const 2)
    isOraclePPT_adaptivePrefixFreeAdv

example : IsOraclePPT encBool
    (lengthPrependedToPrfDistinguisher (fun n => n + 1) adaptivePrefixFreeAdv) :=
  isOraclePPT_lengthPrependedToPrfDistinguisher (by polytime)
    isOraclePPT_adaptivePrefixFreeAdv

-- Non-vacuous concrete prefix-free CBC-MAC bound at `n = 16, Q = 2, ℓ = 2` (`16 / 65536 < 1`).
example {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length) :
    Game.advantage
        (ProbComp.eval
          (prfRealGameOn (nonemptyBlockWordValid id (fun _ => 2)) (cbcMacFamily family)
            adaptivePrefixFreeAdv 16))
        (ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid id (fun _ => 2))
          id adaptivePrefixFreeAdv 16)) ≤
      Game.advantage
        (ProbComp.eval
          (prfRealGame id family
            (cbcMacToPrfDistinguisher (fun _ => 2) adaptivePrefixFreeAdv) 16))
        (ProbComp.eval
          (prfIdealGame id id
            (cbcMacToPrfDistinguisher (fun _ => 2) adaptivePrefixFreeAdv) 16)) +
      (2 : ℝ≥0) ^ 2 * (2 : ℝ≥0) ^ 2 / (2 * 2 ^ 16) ∧
    (2 : ℝ≥0) ^ 2 * (2 : ℝ≥0) ^ 2 / (2 * 2 ^ 16) < 1 :=
  ⟨advantage_cbcMac_le hlen (fun _ => 2) adaptivePrefixFreeAdv
      (isQueryBounded_adaptivePrefixFreeAdv 16)
      (isPrefixFreeOn_adaptivePrefixFreeAdv 16),
    by norm_num⟩

-- Non-vacuous concrete length-prepended CBC-MAC PRF bound at `n = 16, Q = 2, L = 3`
-- (`64 / 65536 < 1`).
example {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length) :
    Game.advantage
        (ProbComp.eval
          (prfRealGameOn (boundedBlockWordValid id (fun _ => 3))
            (lengthPrependedCbcMacFamily family)
            adaptivePrefixFreeAdv 16))
        (ProbComp.eval
          (prfIdealGameOn (boundedBlockWordValid id (fun _ => 3)) id adaptivePrefixFreeAdv 16)) ≤
      Game.advantage
        (ProbComp.eval
          (prfRealGame id family
            (lengthPrependedToPrfDistinguisher (fun _ => 3) adaptivePrefixFreeAdv) 16))
        (ProbComp.eval
          (prfIdealGame id id
            (lengthPrependedToPrfDistinguisher (fun _ => 3) adaptivePrefixFreeAdv) 16)) +
      (2 : ℝ≥0) ^ 2 * ((3 : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ 16) ∧
    (2 : ℝ≥0) ^ 2 * ((3 : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ 16) < 1 :=
  ⟨advantage_lengthPrependedCbcMac_le hlen (fun _ => 3) adaptivePrefixFreeAdv (by decide)
      (isQueryBounded_adaptivePrefixFreeAdv 16),
    by norm_num⟩

/-! ### 3. Asymptotic PRF and MAC Security Instantiations -/

-- Prefix-free CBC-MAC security specialized to both `adaptivePrefixFreeAdv` and
-- `directReplyPrefixFreeAdv`.
example {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) :
    Negligible (fun n => Game.advantage
      (ProbComp.eval
        (prfRealGameOn (nonemptyBlockWordValid id (fun _ => 2)) (cbcMacFamily family)
          adaptivePrefixFreeAdv n))
      (ProbComp.eval
        (prfIdealGameOn (nonemptyBlockWordValid id (fun _ => 2)) id adaptivePrefixFreeAdv n))) ∧
    Negligible (fun n => Game.advantage
      (ProbComp.eval
        (prfRealGameOn (nonemptyBlockWordValid id (fun _ => 3)) (cbcMacFamily family)
          directReplyPrefixFreeAdv n))
      (ProbComp.eval
        (prfIdealGameOn (nonemptyBlockWordValid id (fun _ => 3)) id directReplyPrefixFreeAdv n))) :=
  ⟨(hF.prefixFreePRF_cbcMac (ComputableInPolyTime.const 2)).secure
      adaptivePrefixFreeAdv isPrefixFreeOraclePPT_adaptivePrefixFreeAdv,
    (hF.prefixFreePRF_cbcMac (ComputableInPolyTime.const 3)).secure
      directReplyPrefixFreeAdv isPrefixFreeOraclePPT_directReplyPrefixFreeAdv⟩

-- Variable-length PRF, SUFCMA, and EUFCMA (via `macSufCmaOn_iff_macEufCmaOn`) security for
-- length-prepended CBC-MAC up to `n + 1` blocks.
example {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) :
    PseudorandomFunctionOn (boundedBlockWordValid id (fun n => n + 1)) id
      (lengthPrependedCbcMacFamily family) ∧
    MACSUFCMAOn (boundedBlockWordValid id (fun n => n + 1)) (lengthPrependedCbcMacFamily family) ∧
    MACEUFCMAOn (boundedBlockWordValid id (fun n => n + 1))
      (lengthPrependedCbcMacFamily family) := by
  have hL : ComputableInPolyTime (fun n => n + 1) encUnary encUnary := by polytime
  have hsuf := hF.macSufCmaOn_lengthPrependedCbcMac hL
  exact ⟨hF.prfOn_lengthPrependedCbcMac hL, hsuf, (macSufCmaOn_iff_macEufCmaOn _ _).mp hsuf⟩

-- The length prefix handles empty messages at positive width, including cap zero.
example :
    PRF.positiveBlockDomain id (boundedBlockWordValid id id) 0 [] = false ∧
    PRF.positiveBlockDomain id (boundedBlockWordValid id (fun _ => 0)) 2 [] = true ∧
    PRF.positiveBlockDomain id (boundedBlockWordValid id (fun _ => 0)) 2 [false, false] = false ∧
    PRF.positiveBlockDomain id (boundedBlockWordValid id (fun _ => 2)) 1 [false, false] = true := by
  decide

example {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F) :
    PseudorandomFunctionOn (PRF.positiveBlockDomain id (boundedBlockWordValid id (fun _ => 2))) id
      (lengthPrependedCbcMacFamily F) ∧
    (lengthPrependedCbcMacFamily F [false, true] []).length = 2 := by
  have hBlock := hF.prefixFreePRF_cbcMac (ℓ := fun _ => 2 + 1) (by polytime)
  have hcap : ∀ᶠ n in Filter.atTop, 0 < id n → 2 < 2 ^ id n :=
    (Filter.eventually_ge_atTop 2).mono fun n hn _ =>
      hn.trans_lt Nat.lt_two_pow_self
  have hPRF := hBlock.precompose_prependLengthWord .id' hcap
  exact ⟨hPRF, hPRF.length_eq [false, true] [] (by decide)⟩

-- A bitwise client restricts the length-prepended CBC-MAC guard to nonempty block words and
-- checks the accepted and rejected domains through an ordinary import.
example {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F) :
    (lengthPrependedCbcMacFamily F [false, true] (BitString.pad10star 2 [true])).length = 2 ∧
      PRF.boundedBitWordValid id id 0 [] = false := by
  have hBlock : PseudorandomFunctionOn (PRF.boundedBlockWordValid id (· + 1)) id
      (lengthPrependedCbcMacFamily F) :=
    hF.prfOn_lengthPrependedCbcMac (by polytime)
  have hNonempty : PseudorandomFunctionOn (PRF.nonemptyBlockWordValid id (· + 1)) id
      (lengthPrependedCbcMacFamily F) :=
    hBlock.restrict (PRF.computableInPolyTime_nonemptyBlockWordValid .id' (by polytime))
      (fun _ _ h => (Bool.and_eq_true_iff.mp h).2)
  have hBit := hNonempty.toBitwise (maxBlocks := id) .id' .id'
  exact ⟨hBit.length_eq [false, true] [true] (by decide), by decide⟩

-- `toBitwise` accepts a PRF defined only on nonempty block words (rejecting `[]` in the block
-- domain) while still accepting `[]` in the derived bit-word domain via `pad10star`.
example {F : List Bool → List Bool → List Bool}
    (hBlock : PseudorandomFunctionOn (PRF.nonemptyBlockWordValid id (· + 1)) id F) :
    PRF.nonemptyBlockWordValid id (· + 1) 2 [] = false ∧
      PRF.boundedBitWordValid id id 2 [] = true ∧
      (F [false, true] (BitString.pad10star 2 [])).length = 2 := by
  have hBit := hBlock.toBitwise (maxBlocks := id) .id' .id'
  exact ⟨by decide, by decide, hBit.length_eq [false, true] [] (by decide)⟩

-- Fixed-block `MACScheme.SUFCMA` and `.eufCma` for positive block counts and for 0-block
-- length-prepended CBC-MAC.
example {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family)
    (hℓ : ComputableInPolyTime (fun n => n + 1) encUnary encUnary) :
    (cbcFixedBlockMAC (fun n => n + 1) hℓ family hF.polyTime).SUFCMA ∧
    (cbcFixedBlockMAC (fun n => n + 1) hℓ family hF.polyTime).EUFCMA ∧
    (lengthPrependedBlockMAC (fun _ => 0) (ComputableInPolyTime.const 0)
      family hF.polyTime).SUFCMA := by
  have hsuf := hF.sufCma_cbcFixedBlockMAC hℓ (fun n => Nat.succ_pos n)
  exact ⟨hsuf, hsuf.eufCma,
    hF.sufCma_lengthPrependedBlockMAC (ComputableInPolyTime.const 0)⟩

/-! ### 4. Necessity of Prefix-Freeness / Length-Prepending: Variable-Length Forgery -/

-- Concrete instantiation on `xnorFamily` at `n = 2`: `cbcExtensionForger` wins with probability `1`
-- and unmodified `cbcMacFamily` fails `MACSUFCMAOn`, `MACEUFCMAOn`, and `PseudorandomFunctionOn`.
example :
    ProbComp.eval
      (macSufCmaGameOn (nonemptyBlockWordValid id (fun _ => 2)) (cbcMacFamily xnorFamily)
        cbcExtensionForger 2) = PMF.pure true :=
  eval_macSufCmaGameOn_cbcMacFamily_cbcExtensionForger (by decide)
    (fun sk hsk => by rw [length_xnorFamily sk _ (by simp [hsk]), hsk])

example :
    ¬ MACSUFCMAOn (nonemptyBlockWordValid id (fun _ => 2)) (cbcMacFamily xnorFamily) ∧
    ¬ MACEUFCMAOn (nonemptyBlockWordValid id (fun _ => 2)) (cbcMacFamily xnorFamily) ∧
    ¬ PseudorandomFunctionOn (nonemptyBlockWordValid id (fun _ => 2))
      id (cbcMacFamily xnorFamily) := by
  have hnsuf := not_macSufCmaOn_cbcMacFamily xnorFamily
  exact ⟨hnsuf, fun heuf => hnsuf ((macSufCmaOn_iff_macEufCmaOn _ _).mpr heuf),
    not_prfOn_cbcMacFamily xnorFamily⟩

end CslibFrontierTests.Crypto.ComputationalCBCMAC
