/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Uniform
public import CslibFrontier.Crypto.Primitives.Curves.ShortWeierstrassRaw
public import CslibFrontier.Crypto.Primitives.Curves.ShortWeierstrassSEC1
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.NominalGroup
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shared Helpers for Concrete Short-Weierstrass `NominalGroup` Adapters

This module provides curve-independent building blocks shared by the concrete NIST P-256 and
NIST P-384 `NominalGroup` and `EncodedGapDH` adapters ([ConnollyBarnes2026], Section 3.1.1;
[ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and 6.1.3):

* **Computable uniform nonzero-scalar sampling**: `sampleNonzeroZMod` (avoiding `Fintype`
  enumeration on 256/384-bit `ZMod` moduli), complementing `FixedBytes.sample` /
  `FixedBytes.sampleList` in `CslibFrontier.Crypto.Primitives.ByteString.Uniform`.
* **Unified `k`-chunk big-endian rejection sampling**: `tryScalarChunk`, `rejectSampleChunks`, and
  `rejectSample k m n` (instantiated at `k = 1, m = 48` for P-384 and `k = 4, m = 32` for P-256),
  with exact failure probability `((256 ^ m - (n - 1)) / 256 ^ m) ^ k` (`rejectSample_pmf_none`)
  and `CloseTo` closeness to `some <$> sampleNonzeroZMod n` (`closeTo_rejectSample`).
* **Strict uncompressed SEC 1 subgroup decoding and prime-order lawfulness**:
  `deserializeUncompressedSubgroup` and `lawful_primeOrderNominalGroup` for prime-order
  short-Weierstrass curves wired directly into `NominalGroup` with `validElem := (· ≠ 0)` and
  `NominalGroup.Lawful.of_mulAction`.
* **Polymorphic polynomial-time `x`-coordinate lifting**: `liftXCoordRaw` together with
  `computableInPolyTime_liftXCoordRaw`, `liftXCoordRaw_isOnShortWeierstrassRaw`,
  `liftXCoordRaw_complete_shortWeierstrass`, and `liftXCoordRaw_sound_shortWeierstrass` for
  `SharedSecretEncoding.PreimageSpec.ofNegPair` (`k = 2`).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.sampleNonzeroZMod`: computable uniform
  nonzero `ZMod` sampler.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.tryScalarChunk`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.rejectSampleChunks`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.rejectSample`: `k`-chunk big-endian
  rejection-sampling scalar derivation ([ConnollyBarnes2026], Section 3.1.1).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.deserializeUncompressedSubgroup`: strict
  uncompressed SEC 1 non-identity decoder into a cofactor-1 subgroup.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.liftXCoordRaw`: polymorphic polynomial-time
  big-endian `x`-coordinate lifter for `p ≡ 3 (mod 4)` short-Weierstrass curves.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.eval_sampleNonzeroZMod_apply`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mem_support_sampleNonzeroZMod_iff`:
  exact point-mass and support laws for nonzero-scalar sampling.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.rejectSample_pmf_none`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.closeTo_rejectSample`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.ratio_lt_inv_two_pow`: exact `k`-chunk
  rejection probability and `CloseTo` closeness to uniform nonzero scalars.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.lawful_primeOrderNominalGroup`:
  `NominalGroup.Lawful` builder for prime-order additive groups.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.computableInPolyTime_liftXCoordRaw`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.liftXCoordRaw_isOnShortWeierstrassRaw`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.liftXCoordRaw_complete_shortWeierstrass`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.liftXCoordRaw_sound_shortWeierstrass`:
  polymorphic polynomial-time certificate and `k = 2` completeness/soundness for `x`-coordinate
  lifting.

## References

* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation Mechanisms*][ConnollyBarnes2026],
  Section 3.1.1.
* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and 6.1.3.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete

open Cslib Cslib.Crypto Cslib.Crypto.ShortWeierstrassRaw Cslib.Crypto.ShortWeierstrassSEC1
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Computable Uniform Nonzero-Scalar Sampler -/

/-- Computable uniform sampler for nonzero scalars in `ZMod n` (`1 ≤ k < n`), built directly from
`ProbComp.unifFin (n - 2)` so large moduli never enumerate `ZMod.fintype`. -/
@[expose] def sampleNonzeroZMod (n : ℕ) : ProbComp (ZMod n) :=
  (fun i : Fin (n - 2 + 1) => ((i.val + 1 : ℕ) : ZMod n)) <$> ProbComp.unifFin (n - 2)

private theorem natCast_succ_ne_zero {n : ℕ} {i : Fin (n - 2 + 1)} (hn : 1 < n) :
    ((i.val + 1 : ℕ) : ZMod n) ≠ 0 := by
  have _ : NeZero n := ⟨by omega⟩
  intro hz
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

/-- Exact point-mass probability of `sampleNonzeroZMod n` on `ZMod n` (for `1 < n`):
`0` at `0` and `(n - 1)⁻¹` on every nonzero scalar. -/
theorem eval_sampleNonzeroZMod_apply {n : ℕ} (hn : 1 < n) (k : ZMod n) :
    (ProbComp.eval (sampleNonzeroZMod n) k).toNNReal =
      if k = 0 then 0 else ((n - 1 : ℕ) : ℝ≥0)⁻¹ := by
  have _ : NeZero n := ⟨by omega⟩
  have henn : ProbComp.eval (sampleNonzeroZMod n) k =
      if k = 0 then 0 else ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [sampleNonzeroZMod, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply,
      PMF.uniformOfFintype_apply, Fintype.card_fin]
    split_ifs with hk
    · subst hk
      exact tsum_eq_zero_iff.mpr fun i => ite_eq_right_iff.mpr fun h =>
        absurd h.symm (natCast_succ_ne_zero hn)
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero k).mp hk)
      have hklt : k.val < n := ZMod.val_lt k
      let i₀ : Fin (n - 2 + 1) := ⟨k.val - 1, by omega⟩
      rw [tsum_eq_single i₀]
      · have hi₀ : k = ((i₀.val + 1 : ℕ) : ZMod n) := by
          simp only [i₀, Nat.sub_add_cancel hkpos, ZMod.natCast_zmod_val]
        rw [ite_eq_left_iff.mpr (fun h => absurd hi₀ h), show n - 2 + 1 = n - 1 by omega]
      · intro i hi
        refine ite_eq_right_iff.mpr fun heq => absurd (Fin.ext ?_) hi
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (by omega)] at hval
        dsimp only [i₀]
        omega
  rw [henn]
  split_ifs
  · rfl
  · ennreal_to_nnreal

/-- The support of `sampleNonzeroZMod n` consists of all nonzero elements of `ZMod n`
(for `1 < n`). -/
theorem mem_support_sampleNonzeroZMod_iff {n : ℕ} (hn : 1 < n) (k : ZMod n) :
    k ∈ (ProbComp.eval (sampleNonzeroZMod n)).support ↔ k ≠ 0 := by
  rw [PMF.mem_support_iff, ← ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    eval_sampleNonzeroZMod_apply hn]
  split_ifs with hk
  · simp [hk]
  · exact ⟨fun _ => hk, fun _ =>
      ENNReal.coe_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))⟩

/-! ### Unified `k`-Chunk Big-Endian Rejection Sampling and `CloseTo` Bounds -/

/-- Parse a byte chunk as a big-endian scalar in `ZMod n`, accepting iff `0 < os2ip chunk < n`. -/
@[expose] def tryScalarChunk (n : ℕ) (chunk : List Byte) : Option (ZMod n) :=
  let s := os2ip chunk
  if 0 < s ∧ s < n then some (s : ZMod n) else none

/-- Every scalar accepted by `tryScalarChunk n` is nonzero in `ZMod n`. -/
theorem tryScalarChunk_ne_zero {n : ℕ} {chunk : List Byte} {k : ZMod n}
    (h : tryScalarChunk n chunk = some k) : k ≠ 0 := by
  dsimp only [tryScalarChunk] at h
  split_ifs at h with hr
  cases h
  have _ : NeZero n := ⟨by omega⟩
  intro hz
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hr.2, ZMod.val_zero] at hval
  omega

/-- `tryScalarChunk n chunk` fails iff `os2ip chunk = 0` or `n ≤ os2ip chunk`. -/
@[simp, scoped grind =] theorem tryScalarChunk_eq_none_iff (n : ℕ) (chunk : List Byte) :
    tryScalarChunk n chunk = none ↔ os2ip chunk = 0 ∨ n ≤ os2ip chunk := by
  dsimp only [tryScalarChunk]
  split_ifs with hr <;> simp <;> omega

/-- Exact fiber characterization of `tryScalarChunk n` on `m`-byte fixed arrays (`1 < n ≤ 256 ^ m`).
-/
theorem tryScalarChunk_fixedBytes_eq_some_iff {m n : ℕ} (hn : 1 < n) (hle : n ≤ 256 ^ m)
    (b : FixedBytes m) (k : ZMod n) :
    tryScalarChunk n b.toList = some k ↔ k ≠ 0 ∧ b = natToFixedBytesBE m k.val := by
  have _ : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    have hk := tryScalarChunk_ne_zero h
    dsimp only [tryScalarChunk] at h
    split_ifs at h with hr
    cases h
    refine ⟨hk, FixedBytes.toList_injective ?_⟩
    have hval : ((os2ip b.toList : ZMod n).val) = os2ip b.toList := ZMod.val_natCast_of_lt hr.2
    have hblt : os2ip b.toList < 256 ^ m := by
      simpa [FixedBytes.length_toList] using os2ip_lt_pow b.toList
    apply os2ip_injective_of_length_eq
      ((FixedBytes.length_toList _).trans (FixedBytes.length_toList _).symm)
    rw [hval, os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hblt]
  · rintro ⟨hk, rfl⟩
    have hkpos : 0 < k.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero k).mp hk)
    have hklt : k.val < n := ZMod.val_lt k
    have hos : os2ip (natToFixedBytesBE m k.val).toList = k.val := by
      rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt (lt_of_lt_of_le hklt hle)]
    simp only [tryScalarChunk, hos, hkpos, hklt, and_self, ↓reduceIte, ZMod.natCast_zmod_val]

private theorem pmf_tryScalarChunk_some {m n : ℕ} (hn : 1 < n) (hle : n ≤ 256 ^ m) (k : ZMod n) :
    ((PMF.uniformOfFintype (FixedBytes m)).map (fun b => tryScalarChunk n b.toList)) (some k) =
      if k = 0 then 0 else ((256 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply]
  split_ifs with hk
  · subst hk
    refine tsum_eq_zero_iff.mpr fun b => ?_
    simp only [ite_eq_right_iff]
    intro h
    exact absurd rfl (tryScalarChunk_ne_zero h.symm)
  · rw [tsum_eq_single (natToFixedBytesBE m k.val)]
    · have hself : some k = tryScalarChunk n (natToFixedBytesBE m k.val).toList :=
        ((tryScalarChunk_fixedBytes_eq_some_iff hn hle _ k).mpr ⟨hk, rfl⟩).symm
      simp only [hself, ↓reduceIte, PMF.uniformOfFintype_apply, FixedBytes.card, Nat.pow_mul]
    · intro b hb
      simp only [ite_eq_right_iff]
      intro h
      exact absurd ((tryScalarChunk_fixedBytes_eq_some_iff hn hle b k).mp h.symm).2 hb

private theorem pmf_tryScalarChunk_none {m n : ℕ} (hle : n ≤ 256 ^ m) :
    ((PMF.uniformOfFintype (FixedBytes m)).map (fun b => tryScalarChunk n b.toList)) none =
      ((256 ^ m - (n - 1) : ℕ) : ℝ≥0∞) / ((256 ^ m : ℕ) : ℝ≥0∞) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  have hunif : ∀ b : FixedBytes m,
      PMF.uniformOfFintype (FixedBytes m) b = ((256 ^ m : ℕ) : ℝ≥0∞)⁻¹ := fun b => by
    simp [PMF.uniformOfFintype_apply]
  have hcard : (Finset.univ.filter fun b : FixedBytes m => tryScalarChunk n b.toList = none).card =
      256 ^ m - (n - 1) := by
    rw [show 256 ^ m = 2 ^ (8 * m) from (Nat.pow_mul 2 8 m).symm]
    exact FixedBytes.card_filter_reject_os2ip hle _ (fun b => tryScalarChunk_eq_none_iff n b.toList)
  simp only [hunif, eq_comm (a := (none : Option (ZMod n)))]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, hcard]

/-- Recursive `k`-chunk big-endian rejection sampling over consecutive `m`-byte slices (without
top-level length check; see `rejectSample`). -/
@[expose] def rejectSampleChunks (k m n : ℕ) (seed : List Byte) : Option (ZMod n) :=
  match k with
  | 0 => none
  | k + 1 =>
    (tryScalarChunk n (seed.take m)).orElse fun _ => rejectSampleChunks k m n (seed.drop m)

/-- `k`-chunk big-endian rejection sampling from a `k * m`-byte seed into `ZMod n \ {0}`
([ConnollyBarnes2026], Section 3.1.1: `k = 1, m = 48` for P-384; `k = 4, m = 32` for P-256).
Tries the `k` consecutive `m`-byte chunks in order and returns the first scalar in `1 .. n - 1`,
or `none` if all `k` fail or the seed length is not `k * m`. -/
@[expose] def rejectSample (k m n : ℕ) (seed : List Byte) : Option (ZMod n) :=
  if seed.length == k * m then rejectSampleChunks k m n seed else none

private theorem rejectSampleChunks_ne_zero : ∀ {k m n : ℕ} {seed : List Byte} {x : ZMod n},
    rejectSampleChunks k m n seed = some x → x ≠ 0
  | 0, _, _, _, _, h => by cases h
  | k + 1, m, n, seed, x, h => by
    dsimp only [rejectSampleChunks] at h
    cases h0 : tryScalarChunk n (seed.take m) with
    | some a =>
      rw [h0] at h
      cases h
      exact tryScalarChunk_ne_zero h0
    | none =>
      rw [h0] at h
      exact rejectSampleChunks_ne_zero h

/-- Every scalar returned by `rejectSample k m n` is nonzero in `ZMod n`. -/
theorem rejectSample_ne_zero {k m n : ℕ} {seed : List Byte} {x : ZMod n}
    (h : rejectSample k m n seed = some x) : x ≠ 0 := by
  dsimp only [rejectSample] at h
  split_ifs at h
  exact rejectSampleChunks_ne_zero h

/-- `rejectSample k m n` accepts only seeds of exact length `k * m`. -/
theorem length_of_rejectSample_eq_some {k m n : ℕ} {seed : List Byte} {x : ZMod n}
    (h : rejectSample k m n seed = some x) : seed.length = k * m := by
  dsimp only [rejectSample] at h
  split_ifs at h with hlen
  exact beq_iff_eq.mp hlen

/-- Single-chunk `rejectSample 1 m n` agrees with `tryScalarChunk n` on `m`-byte seeds. -/
theorem rejectSample_one_apply {m n : ℕ} {seed : List Byte} (hlen : seed.length = m) :
    rejectSample 1 m n seed = tryScalarChunk n seed := by
  simp only [rejectSample, one_mul, hlen, beq_self_eq_true, ↓reduceIte, rejectSampleChunks,
    List.take_of_length_le hlen.le]
  cases tryScalarChunk n seed <;> rfl

private noncomputable def orElsePMF {α : Type*} (μ ν : PMF (Option α)) : PMF (Option α) :=
  μ.bind fun a => ν.map fun b => a.orElse fun _ => b

private theorem orElsePMF_none {α : Type*} (μ ν : PMF (Option α)) :
    orElsePMF μ ν none = μ none * ν none := by
  rw [orElsePMF, PMF.bind_apply, tsum_eq_single none]
  · rw [PMF.map_apply, tsum_eq_single none]
    · simp
    · intro b hb
      cases b with
      | none => exact absurd rfl hb
      | some _ => simp
  · intro a ha
    cases a with
    | none => exact absurd rfl ha
    | some _ => simp [PMF.map_apply]

private theorem orElsePMF_some {α : Type*} (μ ν : PMF (Option α)) (x : α) :
    orElsePMF μ ν (some x) = μ (some x) + μ none * ν (some x) := by
  rw [orElsePMF, PMF.bind_apply]
  have h1 : ∀ a : Option α, a ≠ none → a ≠ some x →
      μ a * (ν.map fun b => a.orElse fun _ => b) (some x) = 0 := by
    intro a hnone hsome
    cases a with
    | none => exact absurd rfl hnone
    | some y =>
      have hyx : y ≠ x := fun h => hsome (congrArg some h)
      simp [PMF.map_apply, Ne.symm hyx]
  rw [tsum_eq_add_tsum_ite none]
  rw [tsum_eq_single (some x)]
  · have hnone_term : (ν.map fun b => (none : Option α).orElse fun _ => b) (some x) =
        ν (some x) := by
      simp [PMF.map_apply]
    have hsome_term : (ν.map fun b => (some x).orElse fun _ => b) (some x) = 1 := by
      simp [PMF.map_apply, PMF.tsum_coe]
    simp only [reduceCtorEq, ↓reduceIte, hnone_term, hsome_term, mul_one, add_comm]
  · intro a ha
    by_cases h0 : a = none
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte, h1 a h0 ha]

private def splitHeadEquiv (k m : ℕ) :
    FixedBytes ((k + 1) * m) ≃ FixedBytes m × FixedBytes (k * m) where
  toFun b := (fun i => b ⟨i.val, by nlinarith [i.isLt]⟩,
    fun i => b ⟨m + i.val, by nlinarith [i.isLt]⟩)
  invFun q i := if h : i.val < m then q.1 ⟨i.val, h⟩ else q.2 ⟨i.val - m, by
    have hi : i.val < k * m + m := (Nat.succ_mul k m) ▸ i.isLt
    omega⟩
  left_inv b := by
    funext i
    dsimp only
    split_ifs
    · rfl
    · congr 1
      ext
      dsimp
      omega
  right_inv := by
    rintro ⟨q₁, q₂⟩
    refine Prod.ext (funext fun i => by simp [i.isLt]) (funext fun i => ?_)
    have hnot : ¬(m + i.val < m) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    ext
    dsimp
    omega

private theorem splitHead_chunks (k m : ℕ) (b : FixedBytes ((k + 1) * m)) :
    b.toList.take m = (splitHeadEquiv k m b).1.toList ∧
      b.toList.drop m = (splitHeadEquiv k m b).2.toList := by
  refine ⟨List.ext_getElem
      (by
        simp only [List.length_take, FixedBytes.length_toList, inf_eq_left]
        rw [Nat.succ_mul]
        omega)
      fun i hi _ => ?_,
    List.ext_getElem
      (by
        simp only [List.length_drop, FixedBytes.length_toList]
        rw [Nat.succ_mul]
        omega)
      fun i hi _ => ?_⟩
  · simp [FixedBytes.toList, splitHeadEquiv]
  · simp [FixedBytes.toList, splitHeadEquiv]

private noncomputable def iterOrElsePMF {α : Type*} (μ : PMF (Option α)) : ℕ → PMF (Option α)
  | 0 => PMF.pure none
  | k + 1 => orElsePMF μ (iterOrElsePMF μ k)

private theorem eval_rejectSample_eq_iter (k m n : ℕ) :
    ProbComp.eval (rejectSample k m n <$> FixedBytes.sampleList (k * m)) =
      iterOrElsePMF
        ((PMF.uniformOfFintype (FixedBytes m)).map fun b => tryScalarChunk n b.toList) k := by
  set μ₁ := (PMF.uniformOfFintype (FixedBytes m)).map fun b => tryScalarChunk n b.toList
  have hchunks : ∀ k : ℕ,
      (PMF.uniformOfFintype (FixedBytes (k * m))).map (fun b => rejectSampleChunks k m n b.toList) =
        iterOrElsePMF μ₁ k := by
    intro k
    induction k with
    | zero =>
      ext x
      simp [iterOrElsePMF, rejectSampleChunks, PMF.map_apply, PMF.uniformOfFintype_apply]
    | succ k ih =>
      dsimp only [iterOrElsePMF]
      rw [← ih]
      simp only [orElsePMF, μ₁, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
      relabel_uniform (splitHeadEquiv k m) with b
      obtain ⟨htake, hdrop⟩ := splitHead_chunks k m b
      simp only [rejectSampleChunks, htake, hdrop]
  rw [ProbComp.eval_map, FixedBytes.eval_sampleList, PMF.map_comp, ← hchunks k]
  congr 1
  funext b
  simp only [Function.comp_apply, rejectSample, FixedBytes.length_toList, beq_self_eq_true,
    ↓reduceIte]

private theorem iterOrElsePMF_none {α : Type*} (μ : PMF (Option α)) :
    ∀ k : ℕ, iterOrElsePMF μ k none = (μ none) ^ k
  | 0 => by simp [iterOrElsePMF]
  | k + 1 => by rw [iterOrElsePMF, orElsePMF_none, iterOrElsePMF_none μ k, pow_succ']

/-- Exact rejection probability of `k`-chunk rejection sampling `rejectSample k m n` on a uniform
`k * m`-byte seed: `((256 ^ m - (n - 1)) / 256 ^ m) ^ k`. -/
theorem rejectSample_pmf_none {k m n : ℕ} (hle : n ≤ 256 ^ m) :
    ((ProbComp.eval (rejectSample k m n <$> FixedBytes.sampleList (k * m))) none).toNNReal =
      (((256 ^ m - (n - 1) : ℕ) : ℝ≥0) / ((256 ^ m : ℕ) : ℝ≥0)) ^ k := by
  rw [eval_rejectSample_eq_iter, iterOrElsePMF_none, pmf_tryScalarChunk_none hle]
  ennreal_to_nnreal

/-- If `a < 2 ^ (b - k)` with `k ≤ b`, then `a / 2 ^ b < 2 ^ (-k)` in `ℝ≥0`. -/
theorem ratio_lt_inv_two_pow {a b k : ℕ} (hk : k ≤ b) (hlt : a < 2 ^ (b - k)) :
    ((a : ℝ≥0) / ((2 ^ b : ℕ) : ℝ≥0)) < ((2 : ℝ≥0) ^ k)⁻¹ := by
  have hb : ((2 ^ b : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ k * (2 : ℝ≥0) ^ (b - k) := by
    conv_lhs => rw [show b = k + (b - k) by omega]
    rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_lt_iff₀ (by positivity), hb, inv_mul_cancel_left₀ (by positivity)]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ≥0)).mpr hlt

private theorem closeTo_of_le_some_and_none {n : ℕ} (hn : 1 < n)
    {μ : PMF (Option (ZMod n))} {ε : ℝ≥0} (h0 : μ (some 0) = 0)
    (hk : ∀ k : ZMod n, k ≠ 0 → μ (some k) ≤ ((n - 1 : ℕ) : ℝ≥0∞)⁻¹) (hnone : μ none ≤ ε) :
    CloseTo μ (ProbComp.eval (some <$> sampleNonzeroZMod n)) ε := by
  have hc := CloseTo.of_le_off_event (μ := μ)
    (ν := ProbComp.eval (some <$> sampleNonzeroZMod n)) {none} fun a ha => by
      cases a with
      | none => exact absurd rfl ha
      | some k =>
        rw [ProbComp.eval_map, PMF.map_apply, tsum_eq_single k (fun _ hx => by simp [Ne.symm hx])]
        simp only [↓reduceIte]
        rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top (ProbComp.eval (sampleNonzeroZMod n)) k),
          eval_sampleNonzeroZMod_apply hn]
        split_ifs with hz
        · subst hz
          simp [h0]
        · rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega)), ENNReal.coe_natCast]
          exact hk k hz
  rw [PMF.toOuterMeasure_apply_singleton] at hc
  exact hc.mono hnone

private theorem chunk_step_eq_inv {m n : ℕ} (hn : 1 < n) (hle : n ≤ 256 ^ m) :
    ((256 ^ m : ℕ) : ℝ≥0∞)⁻¹ +
      (((256 ^ m - (n - 1) : ℕ) : ℝ≥0∞) / ((256 ^ m : ℕ) : ℝ≥0∞)) *
        ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ = ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hm_ne : ((n - 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h256_ne : ((256 ^ m : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hcast : ∀ a : ℕ, ((a : ℝ≥0∞)) = ((a : ℝ≥0) : ℝ≥0∞) := fun _ => rfl
  rw [hcast (256 ^ m), hcast (256 ^ m - (n - 1)), hcast (n - 1), ← ENNReal.coe_inv h256_ne,
    ← ENNReal.coe_div h256_ne, ← ENNReal.coe_inv hm_ne, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    ENNReal.coe_inj]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [add_mul, mul_assoc, inv_mul_cancel₀ hm_ne, mul_one, mul_comm ((256 ^ m : ℕ) : ℝ≥0)⁻¹,
    ← div_eq_mul_inv, ← add_div, ← Nat.cast_add, add_comm, Nat.sub_add_cancel (by omega),
    div_self h256_ne]

/-- Unified `k`-chunk big-endian rejection sampling on `k * m`-byte seeds is statistically close
to `some <$> sampleNonzeroZMod n` within any `ε ≥ ((256 ^ m - (n - 1)) / 256 ^ m) ^ k`. -/
theorem closeTo_rejectSample {k m n : ℕ} (hn : 1 < n) (hle : n ≤ 256 ^ m)
    {ε : ℝ≥0} (hε : (((256 ^ m - (n - 1) : ℕ) : ℝ≥0) / ((256 ^ m : ℕ) : ℝ≥0)) ^ k ≤ ε) :
    CloseTo (ProbComp.eval (rejectSample k m n <$> FixedBytes.sampleList (k * m)))
      (ProbComp.eval (some <$> sampleNonzeroZMod n)) ε := by
  rw [eval_rejectSample_eq_iter]
  set μ₁ := (PMF.uniformOfFintype (FixedBytes m)).map fun b => tryScalarChunk n b.toList
  have h0 : ∀ j : ℕ, iterOrElsePMF μ₁ j (some 0) = 0 := fun j => by
    induction j with
    | zero => simp [iterOrElsePMF]
    | succ j ih => simp [iterOrElsePMF, orElsePMF_some, ih, μ₁, pmf_tryScalarChunk_some hn hle 0]
  have hle_some : ∀ (j : ℕ) (x : ZMod n), x ≠ 0 →
      iterOrElsePMF μ₁ j (some x) ≤ ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ := fun j => by
    induction j with
    | zero => intro _ _; simp [iterOrElsePMF]
    | succ j ih =>
      intro x hx
      rw [iterOrElsePMF, orElsePMF_some, pmf_tryScalarChunk_some hn hle x,
        ite_eq_right_iff.mpr (fun h => absurd h hx), pmf_tryScalarChunk_none hle]
      exact (add_le_add_right (mul_le_mul_right (ih x hx) _) _).trans
        (chunk_step_eq_inv hn hle).le
  refine closeTo_of_le_some_and_none hn (h0 k) (hle_some k) ?_
  rw [iterOrElsePMF_none, pmf_tryScalarChunk_none hle]
  exact (show (((256 ^ m - (n - 1) : ℕ) : ℝ≥0∞) / ((256 ^ m : ℕ) : ℝ≥0∞)) ^ k =
    (((((256 ^ m - (n - 1) : ℕ) : ℝ≥0) / ((256 ^ m : ℕ) : ℝ≥0)) ^ k : ℝ≥0) : ℝ≥0∞) by simp) ▸
    ENNReal.coe_le_coe.mpr hε

/-! ### Strict Uncompressed SEC 1 Subgroup Decoding and Prime-Order Lawfulness -/

/-- Strict `(2 * coordLen + 1)`-byte uncompressed SEC 1 decoder into a cofactor-1 subgroup
`AddSubgroup.zmultiples G`: requires the uncompressed `0x04` tag and exact length
`2 * coordLen + 1`, rejecting wrong lengths (including `[0x00]` and compressed encodings),
non-canonical coordinates, off-curve points, and the point at infinity `0`. -/
@[expose] def deserializeUncompressedSubgroup (coordLen : ℕ) {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (hmem : ∀ P, P ∈ AddSubgroup.zmultiples G) (bs : List Byte) :
    Option (AddSubgroup.zmultiples G) :=
  if bs.length == 2 * coordLen + 1 && bs.head? == some 0x04 then
    match ShortWeierstrassSEC1.decodeSEC1 coordLen bs with
    | none => none
    | some P => if P = 0 then none else some ⟨P, hmem P⟩
  else none

/-- Every non-identity subgroup element has a `(2 * coordLen + 1)`-byte uncompressed SEC 1
encoding. -/
theorem encodeUncompressed_length_of_ne_zero (coordLen : ℕ) {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    {e : AddSubgroup.zmultiples G} (he : e ≠ 0) :
    (ShortWeierstrassSEC1.encodeUncompressed coordLen e.val).length = 2 * coordLen + 1 := by
  have hne : e.val ≠ 0 := fun h => he (Subtype.ext h)
  simp only [ShortWeierstrassSEC1.encodeUncompressed_length, hne, ↓reduceIte]

/-- `deserializeUncompressedSubgroup` is a left inverse of `encodeUncompressed` on non-identity
subgroup elements. -/
theorem deserializeUncompressedSubgroup_encodeUncompressed (coordLen : ℕ) {p : ℕ} [Fact p.Prime]
    (hple : p ≤ 256 ^ coordLen) {a b : ZMod p}
    {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (hmem : ∀ P, P ∈ AddSubgroup.zmultiples G) {e : AddSubgroup.zmultiples G} (he : e ≠ 0) :
    deserializeUncompressedSubgroup coordLen hmem
      (ShortWeierstrassSEC1.encodeUncompressed coordLen e.val) = some e := by
  have hne : e.val ≠ 0 := fun h => he (Subtype.ext h)
  have hhead : (ShortWeierstrassSEC1.encodeUncompressed coordLen e.val).head? = some 0x04 := by
    cases h : e.val with
    | zero => exact absurd h hne
    | some _ _ _ => rfl
  simp only [deserializeUncompressedSubgroup, encodeUncompressed_length_of_ne_zero coordLen he,
    hhead, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    ShortWeierstrassSEC1.decodeSEC1_encodeUncompressed coordLen hple, hne]

/-- Every element returned by `deserializeUncompressedSubgroup` is nonzero (`validElem`). -/
theorem deserializeUncompressedSubgroup_ne_zero {coordLen p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    {hmem : ∀ P, P ∈ AddSubgroup.zmultiples G} {bs : List Byte} {e : AddSubgroup.zmultiples G}
    (h : deserializeUncompressedSubgroup coordLen hmem bs = some e) : e ≠ 0 := by
  dsimp only [deserializeUncompressedSubgroup] at h
  split_ifs at h
  cases hdec : ShortWeierstrassSEC1.decodeSEC1 coordLen bs with
  | none =>
    rw [hdec] at h
    cases h
  | some P =>
    rw [hdec] at h
    dsimp only at h
    split_ifs at h with h0
    cases h
    exact fun heq => h0 (congrArg Subtype.val heq)

/-- `deserializeUncompressedSubgroup` accepts only `(2 * coordLen + 1)`-byte wire strings. -/
theorem length_of_deserializeUncompressedSubgroup_eq_some {coordLen p : ℕ} [Fact p.Prime]
    {a b : ZMod p} {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    {hmem : ∀ P, P ∈ AddSubgroup.zmultiples G} {bs : List Byte} {e : AddSubgroup.zmultiples G}
    (h : deserializeUncompressedSubgroup coordLen hmem bs = some e) :
    bs.length = 2 * coordLen + 1 := by
  dsimp only [deserializeUncompressedSubgroup] at h
  split_ifs at h with hcond
  exact beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hcond).1

/-- Construct `NominalGroup.Lawful` for a prime-order additive group `E` with `ZMod n` action,
`validElem := (· ≠ 0)`, `validScalar := (· ≠ 0)`, and `sampleScalar := sampleNonzeroZMod n`. -/
theorem lawful_primeOrderNominalGroup {E : Type} {n : ℕ} [AddCommGroup E] [Fact n.Prime]
    [Module (ZMod n) E]
    {NG : NominalGroup E (ZMod n) (List Byte) (List Byte) (List Byte)}
    (hgen : NG.generator ≠ 0)
    (hdes_ser : ∀ e, e ≠ 0 → NG.deserializeElement (NG.serializeElement e) = some e)
    (hdes_ne : ∀ bs e, NG.deserializeElement bs = some e → e ≠ 0)
    (hexp : ∀ e x, NG.expElem e x = x • e)
    (hsamp : NG.sampleScalar = sampleNonzeroZMod n)
    (hrand : ∀ seed x, NG.randomScalar seed = some x → x ≠ 0)
    (hss_ne : ∀ e, e ≠ 0 → NG.elementToSharedSecret e ≠ none)
    (hvalS : ∀ x, NG.validScalar x ↔ x ≠ 0)
    (hvalE : ∀ e, NG.validElem e ↔ e ≠ 0) :
    NG.Lawful := by
  refine NominalGroup.Lawful.of_mulAction (R := ZMod n) hexp
    (fun e he => hdes_ser e ((hvalE e).mp he))
    (fun bs e h => (hvalE e).mpr (hdes_ne bs e h))
    (fun _ hx => (hvalE _).mpr (smul_ne_zero ((hvalS _).mp hx) hgen))
    (fun x hx => (hvalS x).mpr
      ((mem_support_sampleNonzeroZMod_iff (Fact.out : n.Prime).one_lt x).mp (hsamp ▸ hx)))
    (fun seed x h => (hvalS x).mpr (hrand seed x h))
    (fun x y hx hy => ?_)
  have hne : (y * x) • NG.generator ≠ 0 :=
    smul_ne_zero (mul_ne_zero ((hvalS y).mp hy) ((hvalS x).mp hx)) hgen
  cases h : NG.elementToSharedSecret ((y * x) • NG.generator) with
  | none => exact absurd h (hss_ne _ hne)
  | some _ => rfl

/-! ### Polymorphic Polynomial-Time `x`-Coordinate Lifter (`k = 2`) -/

/-- Polymorphic big-endian `x`-coordinate lifter for cofactor-1 `p ≡ 3 (mod 4)` short-Weierstrass
curves: given an `8 * byteLen`-bit big-endian `x`-coordinate, computes
`rhs = (x³ + aNat * x + bNat) % p`, extracts candidate `y = Nat.powMod rhs ((p + 1) / 4) p`,
verifies `y² % p = rhs`, and returns `some (encRawPoint ℕ encNat (some ⟨x, y⟩))`. -/
@[expose] def liftXCoordRaw (byteLen p aNat bNat : ℕ) (q : Unit × List Bool) : Option (List Bool) :=
  let z := q.2
  if z.length == 8 * byteLen then
    let xNat := Cslib.BitString.binaryValue z
    if xNat < p then
      let rhs := (xNat * xNat * xNat + aNat * xNat + bNat) % p
      let yNat := Nat.powMod rhs (sqrtExp3Mod4 p) p
      if yNat * yNat % p == rhs then
        some (encRawPoint ℕ encNat (some ⟨xNat, yNat⟩))
      else none
    else none
  else none

private theorem liftXCoordRaw_eq_ite (byteLen p aNat bNat : ℕ) (q : Unit × List Bool) :
    let x := Cslib.BitString.binaryValue q.2
    let rhs := (x * x * x + aNat * x + bNat) % p
    let y := Nat.powMod rhs (sqrtExp3Mod4 p) p
    let w := encRawPoint ℕ encNat (some ⟨x, y⟩)
    liftXCoordRaw byteLen p aNat bNat q =
      if ((q.2.length == 8 * byteLen) && decide (x < p) && (y * y % p == rhs))
      then some w else none := by
  intro x rhs y w
  dsimp only [liftXCoordRaw]
  change (if (q.2.length == 8 * byteLen) = true then
      if x < p then
        if (y * y % p == rhs) = true then some w else none
      else none
    else none) = _
  split_ifs <;> grind

/-- `liftXCoordRaw byteLen p aNat bNat` is computable in polynomial time whenever `0 < p`. -/
theorem computableInPolyTime_liftXCoordRaw (byteLen : ℕ) {p : ℕ} (hp : 0 < p) (aNat bNat : ℕ) :
    ComputableInPolyTime (liftXCoordRaw byteLen p aNat bNat)
      (encProd encUnit encBits) (encSilentOption encBits) := by
  let xFn : Unit × List Bool → ℕ := fun q => Cslib.BitString.binaryValue q.2
  let rhsFn : Unit × List Bool → ℕ := fun q =>
    (xFn q * xFn q * xFn q + aNat * xFn q + bNat) % p
  let yFn : Unit × List Bool → ℕ := fun q => Nat.powMod (rhsFn q) (sqrtExp3Mod4 p) p
  let wFn : Unit × List Bool → List Bool := fun q => encRawPoint ℕ encNat (some ⟨xFn q, yFn q⟩)
  have hx : ComputableInPolyTime xFn (encProd encUnit encBits) encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp (by realize_ppt)
  have hrhs : ComputableInPolyTime rhsFn (encProd encUnit encBits) encNat := by
    have _ : ComputableInPolyTime (fun _ : Unit × List Bool => p)
        (encProd encUnit encBits) encNat := .const p
    have _ : ComputableInPolyTime (fun _ : Unit × List Bool => aNat)
        (encProd encUnit encBits) encNat := .const aNat
    have _ : ComputableInPolyTime (fun _ : Unit × List Bool => bNat)
        (encProd encUnit encBits) encNat := .const bNat
    realize_ppt [rhsFn]
  have hy : ComputableInPolyTime yFn (encProd encUnit encBits) encNat :=
    (ComputableInPolyTime.binary_powMod hrhs (.const (sqrtExp3Mod4 p)) (.const p)
      fun _ => hp).of_enc_eq fun q => congrArg encNat (by simp [yFn, Nat.powMod_def])
  have hw : ComputableInPolyTime wFn (encProd encUnit encBits) encBits := by
    have hpt : ComputableInPolyTime
        (fun q : Unit × List Bool => (some ⟨xFn q, yFn q⟩ : Option (RawAffine ℕ)))
        (encProd encUnit encBits) (encRawPoint ℕ encNat) := by
      have _ := hx
      have _ := hy
      realize_ppt
    exact hpt.of_enc_eq fun _ => rfl
  have hcond : ComputableInPolyTime
      (fun q : Unit × List Bool =>
        (q.2.length == 8 * byteLen) && decide (xFn q < p) && (yFn q * yFn q % p == rhsFn q))
      (encProd encUnit encBits) encBool := by
    have _ := hx
    have _ := hrhs
    have _ := hy
    have _ : ComputableInPolyTime (fun _ : Unit × List Bool => 8 * byteLen)
        (encProd encUnit encBits) encUnary := .const (8 * byteLen)
    have _ : ComputableInPolyTime (fun _ : Unit × List Bool => p)
        (encProd encUnit encBits) encNat := .const p
    realize_ppt
  have hres : ComputableInPolyTime
      (fun q : Unit × List Bool =>
        if ((q.2.length == 8 * byteLen) && decide (xFn q < p) && (yFn q * yFn q % p == rhsFn q))
        then some (wFn q) else none)
      (encProd encUnit encBits) (encSilentOption encBits) := by
    have _ := hcond
    have _ := hw
    realize_ppt
  exact hres.of_enc_eq fun q =>
    congrArg (encSilentOption encBits) (liftXCoordRaw_eq_ite byteLen p aNat bNat q)

/-- Exact characterization of `liftXCoordRaw byteLen p aNat bNat ((), z) = some w`. -/
theorem liftXCoordRaw_eq_some_iff {byteLen p aNat bNat : ℕ} {z w : List Bool} :
    liftXCoordRaw byteLen p aNat bNat ((), z) = some w ↔
      z.length = 8 * byteLen ∧
      Cslib.BitString.binaryValue z < p ∧
      let x := Cslib.BitString.binaryValue z
      let rhs := (x * x * x + aNat * x + bNat) % p
      let y := Nat.powMod rhs (sqrtExp3Mod4 p) p
      y * y % p = rhs ∧ w = encRawPoint ℕ encNat (some ⟨x, y⟩) := by
  rw [liftXCoordRaw_eq_ite]
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Option.some.injEq]
  grind

/-- Every word produced by `liftXCoordRaw` satisfies `isOnShortWeierstrassRaw`. -/
theorem liftXCoordRaw_isOnShortWeierstrassRaw {byteLen p aNat bNat : ℕ}
    {z w : List Bool} (h : liftXCoordRaw byteLen p aNat bNat ((), z) = some w) :
    isOnShortWeierstrassRaw p aNat bNat ((), w) = true := by
  obtain ⟨_, hxlt, hyEq, rfl⟩ := liftXCoordRaw_eq_some_iff.mp h
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) hxlt
  have hylt : Nat.powMod
      ((Cslib.BitString.binaryValue z * Cslib.BitString.binaryValue z *
          Cslib.BitString.binaryValue z + aNat * Cslib.BitString.binaryValue z + bNat) % p)
      (sqrtExp3Mod4 p) p < p := by
    rw [Nat.powMod_def]
    exact Nat.mod_lt _ hp
  simp only [isOnShortWeierstrassRaw, (decRawPoint Decoder.nat).decode_enc, beq_self_eq_true,
    Bool.true_and, decide_eq_true_eq]
  exact ⟨hxlt, hylt, hyEq⟩

/-- Polymorphic completeness of `liftXCoordRaw` for any `p ≡ 3 (mod 4)` short-Weierstrass curve
`y² = x³ + a x + b` over `ZMod p` with `p ≤ 256 ^ byteLen`. -/
theorem liftXCoordRaw_complete_shortWeierstrass {byteLen p aNat bNat : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hp_le : p ≤ 256 ^ byteLen) {a b : ZMod p}
    (ha : a = (aNat : ZMod p)) (hb : b = (bNat : ZMod p))
    {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (P : AddSubgroup.zmultiples G) (z : List Bool)
    (h : (ShortWeierstrassSEC1.encodeXCoord byteLen P.val).map bytesToBitsBE = some z) :
    ∃ Q : AddSubgroup.zmultiples G,
      liftXCoordRaw byteLen p aNat bNat ((), z) =
        some (encRawPoint ℕ encNat
          (ShortWeierstrassRaw.toRaw (W := ⟨0, 0, 0, a, b⟩) ZMod.val Q.val)) ∧
      (P = Q ∨ P = -Q) := by
  rcases P with ⟨pt, hPmem⟩
  cases pt with
  | zero => simp only [encodeXCoord, Option.map_none, reduceCtorEq] at h
  | some x y hns =>
    simp only [encodeXCoord, Option.map_some, Option.some.injEq] at h
    have hxlt256 : x.val < 256 ^ byteLen := lt_of_lt_of_le (ZMod.val_lt x) hp_le
    obtain ⟨hzlen, hzval⟩ := (bytesToBitsBE_natToFixedBytesBE_eq_iff hxlt256 z).mp h
    let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, a, b⟩
    have heq : y ^ 2 = x ^ 3 + (aNat : ZMod p) * x + (bNat : ZMod p) := by
      have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
      simpa only [W, ha, hb, zero_mul, add_zero] using h1
    set rhs := (x.val * x.val * x.val + aNat * x.val + bNat) % p
    have hrhs_cast : ((x.val * x.val * x.val + aNat * x.val + bNat : ℕ) : ZMod p) =
        x ^ 3 + (aNat : ZMod p) * x + (bNat : ZMod p) := by
      simp [pow_succ]
    have hrhs_val : (x ^ 3 + (aNat : ZMod p) * x + (bNat : ZMod p)).val = rhs := by
      rw [← hrhs_cast, ZMod.val_natCast]
    set yNat := Nat.powMod rhs (sqrtExp3Mod4 p) p
    have hyNat_lt : yNat < p := by
      rw [show yNat = rhs ^ sqrtExp3Mod4 p % p from Nat.powMod_def ..]
      exact Nat.mod_lt _ (Fact.out : p.Prime).pos
    have hysq : ((yNat : ZMod p)) ^ 2 = x ^ 3 + (aNat : ZMod p) * x + (bNat : ZMod p) := by
      have hsq := sqrt3Mod4_sq_of_isSquare hp3 ⟨y, by rw [← pow_two, heq]⟩
      rw [sqrt3Mod4, hrhs_val] at hsq
      exact hsq
    have hy_pm : (yNat : ZMod p) = y ∨ (yNat : ZMod p) = -y :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (hysq.trans heq.symm)
    have hqns : W.toAffine.Nonsingular x (yNat : ZMod p) := by
      rcases hy_pm with h1 | h2
      · exact h1 ▸ hns
      · have hnegY : W.toAffine.negY x y = -y := by simp [W, WeierstrassCurve.Affine.negY]
        rw [h2, ← hnegY]
        exact (WeierstrassCurve.Affine.nonsingular_neg x y).mpr hns
    let qPt : W.toAffine.Point := .some x (yNat : ZMod p) hqns
    have hpm : (.some x y hns : W.toAffine.Point) = qPt ∨
        (.some x y hns : W.toAffine.Point) = -qPt := by
      rcases hy_pm with h1 | h2
      · left
        rw [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨rfl, h1.symm⟩
      · right
        rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨rfl, by simp [W, WeierstrassCurve.Affine.negY, h2]⟩
    have hqmem : qPt ∈ AddSubgroup.zmultiples G :=
      hpm.elim (fun h1 => h1 ▸ hPmem) fun h2 =>
        (show -(.some x y hns : W.toAffine.Point) = qPt by rw [h2, neg_neg]) ▸ neg_mem hPmem
    refine ⟨⟨qPt, hqmem⟩, liftXCoordRaw_eq_some_iff.mpr ⟨hzlen, ?_, ?_, ?_⟩,
      hpm.imp Subtype.ext Subtype.ext⟩
    · rw [hzval]
      exact ZMod.val_lt x
    · rw [hzval, ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ← sq, hysq, ← hrhs_cast]
    · simp only [qPt, ShortWeierstrassRaw.toRaw_some, ZMod.val_natCast_of_lt hyNat_lt, hzval]
      rfl

/-- Polymorphic soundness of `liftXCoordRaw` for any short-Weierstrass curve over `ZMod p`. -/
theorem liftXCoordRaw_sound_shortWeierstrass {byteLen p aNat bNat : ℕ} [Fact p.Prime]
    {a b : ZMod p} {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (Q : AddSubgroup.zmultiples G) (z : List Bool)
    (h : liftXCoordRaw byteLen p aNat bNat ((), z) =
      some (encRawPoint ℕ encNat
        (ShortWeierstrassRaw.toRaw (W := ⟨0, 0, 0, a, b⟩) ZMod.val Q.val))) :
    (ShortWeierstrassSEC1.encodeXCoord byteLen Q.val).map bytesToBitsBE = some z ∧
      (ShortWeierstrassSEC1.encodeXCoord byteLen (-Q).val).map bytesToBitsBE = some z := by
  obtain ⟨hzlen, _, _, henc⟩ := liftXCoordRaw_eq_some_iff.mp h
  have hraw : ShortWeierstrassRaw.toRaw (W := ⟨0, 0, 0, a, b⟩) ZMod.val Q.val =
      some ⟨Cslib.BitString.binaryValue z, _⟩ := (encRawPoint ℕ encNat).injective henc
  rcases Q with ⟨pt, hQmem⟩
  cases pt with
  | zero => simp [ShortWeierstrassRaw.toRaw] at hraw
  | some x y hns =>
    simp only [ShortWeierstrassRaw.toRaw_some, Option.some.injEq, RawAffine.mk.injEq] at hraw
    have hxlt256 : x.val < 256 ^ byteLen := by
      rw [hraw.1, show (256 : ℕ) ^ byteLen = 2 ^ (8 * byteLen) by rw [Nat.pow_mul], ← hzlen]
      exact Cslib.BitString.binaryValue_lt_two_pow z
    have hbits : bytesToBitsBE (natToFixedBytesBE byteLen x.val).toList = z :=
      (bytesToBitsBE_natToFixedBytesBE_eq_iff hxlt256 z).mpr ⟨hzlen, hraw.1.symm⟩
    have hQ : (ShortWeierstrassSEC1.encodeXCoord byteLen
        (.some x y hns : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point)).map
        bytesToBitsBE = some z := by
      simp only [encodeXCoord, Option.map_some, hbits]
    refine ⟨hQ, ?_⟩
    simpa only [AddSubgroup.coe_neg, encodeXCoord_neg] using hQ

end Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
