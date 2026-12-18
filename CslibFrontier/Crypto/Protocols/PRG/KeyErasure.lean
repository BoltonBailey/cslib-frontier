/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Fast-key-erasure CSPRNGs and `c2sp.org/chacha8rand`

This module formalizes Bernstein's fast-key-erasure iterated PRG construction ([Bernstein2017]) and
instantiates it with the exact buffer-refill, constant-subtraction, 4-way block-interleaving, and
rekeying layout of `c2sp.org/chacha8rand` ([C2SPChaCha8Rand], Description, lines 19–43).

## Overview

1. **Layer-A finite-type fast-key-erasure engine:**
   Given a single-iteration step `G : K → K × Out`, `iterKeyErasure G t k₀` iterates `t` times,
   immediately overwriting the internal key `kᵢ` with `kᵢ₊₁` on every refill and emitting the
   output block `outᵢ`. The forward-security (backtracking-resistance) generator
   `forwardGenerator G t : PRG.Generator K (K × (Fin t → Out))` exposes **both** the compromised
   final key `k_t` and all `t` historical output blocks `(out_0, ..., out_{t-1})`.
   - `advantage_forwardGenerator_le_sum` proves the `t`-step hybrid bound for arbitrary finite
     types `(K, Out)` and arbitrary `PMF`-kernel distinguishers: replacing steps `0, ..., t - 1`
     from `G(U_K)` to `(U_K, U_Out)` telescopes from `(forwardGenerator G t).realExperiment D` to
     `PRG.Generator.idealExperiment D` (uniform independent `(k_t, outs)`).
   - `advantage_multiBlockGenerator_eq_forward` and `advantage_multiBlockGenerator_le_sum` derive
     standard multi-block PRG indistinguishability as a corollary by dropping the compromised
     final key `k_t`.
   - `Cslib.Crypto.PRG.Generator.advantage_comp_equiv` (in
     `CslibFrontier.Crypto.Primitives.PRG.Game`) shows that composing a generator with a bijection
     preserves distinguishing advantage with zero loss.

2. **Certified uniform strict-PPT asymptotic forward security:**
   On bit-list words (`List Bool`), `wordIterKeyErasure step keyLen t seed` iterates a
   polynomial-time step `step : List Bool → List Bool` mapping an `n`-bit key to an
   `(n + outLen n)`-bit word (`nextKey ++ outBlock`), outputting `k_t ++ out_0 ++ ... ++ out_{t-1}`.
   - `computableInPolyTime_wordIterKeyErasure` certifies deterministic polynomial-time evaluation
     via bounded-state iteration.
   - `wordForwardHybridDistinguisher` samples a hybrid index via `ProbComp.sampleDyadicIndex` and
     is certified uniform strict PPT (`isPPT_wordForwardHybridDistinguisher`).
   - `advantage_wordForwardKeyErasure_eq` proves the exact dyadic-range hybrid identity, yielding
     the certified asymptotic forward-security theorem
     `computationallyIndistinguishable_wordForwardKeyErasure`, its multi-block PRG corollary
     `computationallyIndistinguishable_wordMultiBlockKeyErasure`, and the stretching PRG
     constructor `pseudorandomGenerator_wordForwardKeyErasure`.

3. **Concrete `c2sp.org/chacha8rand` refill and key-erasure instantiation:**
   Each iteration of `ChaCha8Rand` ([C2SPChaCha8Rand], Description, lines 19–43) takes a 32-byte
   seed (`ChaCha8RandKey`, 8 little-endian 32-bit words) into 16 ChaCha8 blocks with counters
   `0..15` (`ChaCha8RandRawStream`, 256 words / 1024 bytes), subtracts the four ChaCha constants
   (`0x61707865`, `0x3320646e`, `0x79622d32`, `0x6b206574`) at words `0..3` and the block counter
   `i` at word `12` of each block `i`, applies the 4-way SIMD block-interleaving permutation across
   each 4-block group, and splits the resulting 1024 bytes into 992 bytes of RNG output
   (`ChaCha8RandChunk`, first 248 words) and 32 bytes for the next seed (last 8 words).
   - `chacha8RandPostProcessEquiv` and `chacha8RandPostProcessBytesEquiv` prove that the full
     post-processing pipeline is an exact bijection (`Equiv`) at both word and byte granularity,
     so uniform 16-block / 1024-byte output induces uniform independent `(nextKey, outputChunk)`
     (`map_chacha8RandPostProcessEquiv_uniform`, `map_chacha8RandPostProcessBytesEquiv_uniform`).
   - `chacha8RandSubConstants_add_initState` verifies the specification's remark (line 43) that
     subtracting the constants and block counter from a zero-nonce ChaCha8 block equals skipping
     the final state addition on the constant, nonce, and counter words.
   - `advantage_chacha8RandRefill_eq`, `advantage_chacha8RandRefillBytes_eq`,
     `advantage_chacha8RandForward_le_sum`, and `advantage_chacha8RandMultiBlock_le_sum` transfer
     Layer-A forward security and multi-block PRG security directly to iterated `ChaCha8Rand` with
     zero gap from single-iteration 16-block ChaCha8 stream pseudorandomness.

## Scope

This is an original formalization of the fast-key-erasure hybrid reduction and `ChaCha8Rand`
post-processing bijection; it does not claim an unconditional cryptanalytic proof of 8-round
ChaCha8 pseudorandomness, nor does it model the deferred-erasure 33-byte state-compression mode
([C2SPChaCha8Rand], Design rationale, line 51).

## Main definitions

* `Cslib.Crypto.Protocols.PRG.iterKeyErasure`: generic `t`-step fast-key-erasure iteration.
* `Cslib.Crypto.Protocols.PRG.forwardGenerator`: forward-security (backtracking-resistance)
  generator exposing the final compromised key `k_t` and all `t` output blocks.
* `Cslib.Crypto.Protocols.PRG.multiBlockGenerator`: multi-block PRG exposing only the `t` output
  blocks.
* `Cslib.Crypto.Protocols.PRG.forwardStepMap`: deterministic single-step hybrid splicing map.
* `Cslib.Crypto.Protocols.PRG.wordKeyErasureStep`,
  `Cslib.Crypto.Protocols.PRG.wordIterKeyErasure`: bit-list fast-key-erasure step and iteration.
* `Cslib.Crypto.Protocols.PRG.wordForwardHybridDistinguisher`: certified uniform strict-PPT
  dyadic-index hybrid distinguisher.
* `Cslib.Crypto.Protocols.PRG.ChaCha8RandKey`,
  `Cslib.Crypto.Protocols.PRG.ChaCha8RandChunk`,
  `Cslib.Crypto.Protocols.PRG.ChaCha8RandRawStream`: word-level `ChaCha8Rand` types (32, 992,
  and 1024 bytes).
* `Cslib.Crypto.Protocols.PRG.chacha8RandOffset`,
  `Cslib.Crypto.Protocols.PRG.chacha8InitState`,
  `Cslib.Crypto.Protocols.PRG.chacha8KeyOnlyState`: `ChaCha8Rand` subtraction offsets and initial
  state masks.
* `Cslib.Crypto.Protocols.PRG.chacha8RandSubConstantsEquiv`,
  `Cslib.Crypto.Protocols.PRG.chacha8RandInterleaveIndexEquiv`,
  `Cslib.Crypto.Protocols.PRG.chacha8RandInterleaveEquiv`,
  `Cslib.Crypto.Protocols.PRG.chacha8RandSplitEquiv`,
  `Cslib.Crypto.Protocols.PRG.chacha8RandPostProcessEquiv`,
  `Cslib.Crypto.Protocols.PRG.chacha8RandPostProcessBytesEquiv`: exact bijections for every stage
  of `ChaCha8Rand` post-processing and byte-level splitting.
* `Cslib.Crypto.Protocols.PRG.chacha8RandRefill`: single-iteration `ChaCha8Rand` refill generator.

## Main results

* `Cslib.Crypto.Protocols.PRG.advantage_forwardGenerator_zero`,
  `Cslib.Crypto.Protocols.PRG.advantage_forwardGenerator_le_sum`: Layer-A finite-type
  forward-security (backtracking-resistance) hybrid theorem.
* `Cslib.Crypto.Protocols.PRG.advantage_multiBlockGenerator_eq_forward`,
  `Cslib.Crypto.Protocols.PRG.advantage_multiBlockGenerator_le_sum`: multi-block PRG
  indistinguishability as a corollary of forward security.
* `Cslib.Crypto.Protocols.PRG.length_wordIterKeyErasure`,
  `Cslib.Crypto.Protocols.PRG.computableInPolyTime_wordIterKeyErasure`,
  `Cslib.Crypto.Protocols.PRG.isPPT_wordForwardHybridDistinguisher`: length and uniform strict-PPT
  certificates for bit-list key erasure and its hybrid reduction.
* `Cslib.Crypto.Protocols.PRG.advantage_wordForwardKeyErasure_eq`,
  `Cslib.Crypto.Protocols.PRG.computationallyIndistinguishable_wordForwardKeyErasure`,
  `Cslib.Crypto.Protocols.PRG.computationallyIndistinguishable_wordMultiBlockKeyErasure`,
  `Cslib.Crypto.Protocols.PRG.pseudorandomGenerator_wordForwardKeyErasure`: certified asymptotic
  uniform strict-PPT forward security and multi-block PRG theorems.
* `Cslib.Crypto.Protocols.PRG.chacha8RandSubConstants_add_initState`: subtracting public constants
  and counters equals skipping their final state additions.
* `Cslib.Crypto.Protocols.PRG.map_chacha8RandPostProcessEquiv_uniform`,
  `Cslib.Crypto.Protocols.PRG.map_chacha8RandPostProcessBytesEquiv_uniform`,
  `Cslib.Crypto.Protocols.PRG.isExpanding_chacha8RandRefill`,
  `Cslib.Crypto.Protocols.PRG.advantage_chacha8RandRefill_eq`,
  `Cslib.Crypto.Protocols.PRG.advantage_chacha8RandRefillBytes_eq`,
  `Cslib.Crypto.Protocols.PRG.advantage_chacha8RandForward_le_sum`,
  `Cslib.Crypto.Protocols.PRG.advantage_chacha8RandMultiBlock_le_sum`: exact uniformity,
  expansion, zero-loss refill transfer (word- and byte-level), and `t`-iteration forward and
  multi-block security of `ChaCha8Rand`.

## References

* [D. J. Bernstein, *Fast-key-erasure random-number generators*][Bernstein2017].
* [F. Valsorda, *ChaCha8Rand: Fast cryptographic random number generator*][C2SPChaCha8Rand],
  Community Cryptography Specification Project (C2SP), Description (lines 19–43) and Sample output
  (lines 57–155).
-/

public section

namespace Cslib.Crypto.Protocols.PRG

open Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Layer-A finite-type fast-key-erasure engine -/

section FiniteLayer

variable {K Out : Type*}

/-- Iterate a fast-key-erasure step `G : K → K × Out` for `t` refills from initial seed `k`:
each refill replaces the key immediately with `(G k).1` and emits `(G k).2`, returning the final
post-erasure key `k_t` together with all `t` emitted output blocks `(out_0, ..., out_{t-1})`. -/
@[expose] def iterKeyErasure (G : K → K × Out) : (t : ℕ) → K → K × (Fin t → Out)
  | 0, k => (k, Fin.elim0)
  | t + 1, k =>
    let step := G k
    let rest := iterKeyErasure G t step.1
    (rest.1, Fin.cons step.2 rest.2)

/-- Zero fast-key-erasure steps leave the initial key intact and emit no output blocks. -/
@[simp, scoped grind =]
theorem iterKeyErasure_zero (G : K → K × Out) (k : K) :
    iterKeyErasure G 0 k = (k, Fin.elim0) := rfl

/-- One step of fast-key-erasure applies `G`, immediately advances the key, and prepends the
emitted output block. -/
@[simp, scoped grind =]
theorem iterKeyErasure_succ (G : K → K × Out) (t : ℕ) (k : K) :
    iterKeyErasure G (t + 1) k =
      ((iterKeyErasure G t (G k).1).1, Fin.cons (G k).2 (iterKeyErasure G t (G k).1).2) := rfl

/-- The final key after `t + 1` refills is the final key after `t` refills from `(G k).1`. -/
@[scoped grind =]
theorem iterKeyErasure_fst_succ (G : K → K × Out) (t : ℕ) (k : K) :
    (iterKeyErasure G (t + 1) k).1 = (iterKeyErasure G t (G k).1).1 := rfl

/-- Output block `0` of `t + 1` refills is `(G k).2`. -/
@[scoped grind =]
theorem iterKeyErasure_snd_succ_zero (G : K → K × Out) (t : ℕ) (k : K) :
    (iterKeyErasure G (t + 1) k).2 0 = (G k).2 := rfl

/-- Output block `i + 1` of `t + 1` refills is output block `i` after advancing to `(G k).1`. -/
@[scoped grind =]
theorem iterKeyErasure_snd_succ_succ (G : K → K × Out) (t : ℕ) (k : K) (i : Fin t) :
    (iterKeyErasure G (t + 1) k).2 i.succ = (iterKeyErasure G t (G k).1).2 i := rfl

/-- The forward-security (backtracking-resistance) generator for `t` fast-key-erasure refills:
from a uniform seed `k₀ : K`, it outputs both the compromised final state `k_t` and all `t`
previously emitted output blocks. Its real and ideal experiments in `Cslib.Crypto.PRG.Generator`
are the forward-security distinguishing game. -/
@[expose] def forwardGenerator (G : Cslib.Crypto.PRG.Generator K (K × Out)) (t : ℕ) :
    Cslib.Crypto.PRG.Generator K (K × (Fin t → Out)) :=
  ⟨iterKeyErasure G t⟩

/-- Applying `forwardGenerator G t` evaluates `iterKeyErasure G t`. -/
@[simp, scoped grind =]
theorem forwardGenerator_apply (G : Cslib.Crypto.PRG.Generator K (K × Out)) (t : ℕ) (k : K) :
    (forwardGenerator G t) k = iterKeyErasure G t k := rfl

/-- The multi-block PRG for `t` fast-key-erasure refills: outputs only the `t` emitted blocks
`(out_0, ..., out_{t-1})`, discarding the final internal key `k_t`. -/
@[expose] def multiBlockGenerator (G : Cslib.Crypto.PRG.Generator K (K × Out)) (t : ℕ) :
    Cslib.Crypto.PRG.Generator K (Fin t → Out) :=
  ⟨fun k => (iterKeyErasure G t k).2⟩

/-- Applying `multiBlockGenerator G t` returns the `t` emitted output blocks of
`iterKeyErasure G t`. -/
@[simp, scoped grind =]
theorem multiBlockGenerator_apply (G : Cslib.Crypto.PRG.Generator K (K × Out)) (t : ℕ) (k : K) :
    (multiBlockGenerator G t) k = (iterKeyErasure G t k).2 := rfl

/-- Deterministic single-step splicing map for the `i`-th forward-security hybrid: given a uniform
prefix buffer `u : Fin t → Out` and a single-step challenge `stepOut = (k', y)`, copy `u j` at
indices `j < i`, place `y` at index `i`, and run `t - (i + 1)` honest refills from `k'` to fill
indices `j > i` and produce the exposed final key `k_t`. -/
@[expose] def forwardStepMap (G : K → K × Out) {t : ℕ} (i : Fin t) (u : Fin t → Out)
    (stepOut : K × Out) : K × (Fin t → Out) :=
  let tail := iterKeyErasure G (t - (i.val + 1)) stepOut.1
  (tail.1, fun j =>
    if h₁ : j.val < i.val then u j
    else if h₂ : j.val = i.val then stepOut.2
    else tail.2 ⟨j.val - (i.val + 1), by omega⟩)

/-- Rewrite `iterKeyErasure` across an equality of step counts without dependent casts. -/
private theorem iterKeyErasure_congr_steps (G : K → K × Out) {m n : ℕ} (h : m = n) (k : K) :
    (iterKeyErasure G m k).1 = (iterKeyErasure G n k).1 ∧
      ∀ (i : Fin m) (hi : i.val < n),
        (iterKeyErasure G m k).2 i = (iterKeyErasure G n k).2 ⟨i.val, hi⟩ := by
  subst h
  exact ⟨rfl, fun _ _ => rfl⟩

/-- The `j`-th forward-security hybrid distribution over `K × (Fin t → Out)`: the first `j` output
blocks come from a uniform `u : Fin t → Out`, while the remaining `t - j` blocks and the exposed
final key `k_t` are generated honestly from a fresh uniform intermediate key `k_j`. -/
private noncomputable def forwardHybridDist [Fintype K] [Nonempty K] [Fintype Out] [Nonempty Out]
    (G : K → K × Out) (t j : ℕ) : PMF (K × (Fin t → Out)) :=
  (PMF.uniformOfFintype (Fin t → Out)).bind fun u =>
    (PMF.uniformOfFintype K).map fun k =>
      let tail := iterKeyErasure G (t - j) k
      (tail.1, fun i => if h : i.val < j then u i else tail.2 ⟨i.val - j, by omega⟩)

private theorem forwardHybridDist_zero [Fintype K] [Nonempty K] [Fintype Out] [Nonempty Out]
    (G : Cslib.Crypto.PRG.Generator K (K × Out)) (t : ℕ) :
    forwardHybridDist G t 0 = (forwardGenerator G t).outputDist := by
  have hfun (u : Fin t → Out) (k : K) :
      ((iterKeyErasure G (t - 0) k).1,
        fun i : Fin t => if h : i.val < 0 then u i
          else (iterKeyErasure G (t - 0) k).2 ⟨i.val - 0, by omega⟩) =
        iterKeyErasure G t k := by
    rcases iterKeyErasure_congr_steps G (Nat.sub_zero t) k with ⟨hfst, hsnd⟩
    ext
    · exact hfst
    · rename_i i
      simp only [Nat.not_lt_zero, ↓reduceDIte]
      exact hsnd ⟨i.val - 0, by omega⟩ (by simp)
  simp only [forwardHybridDist, hfun, PMF.bind_const, forwardGenerator,
    Cslib.Crypto.PRG.Generator.outputDist, Cslib.Crypto.PRG.Generator.coe_mk]

private theorem forwardHybridDist_self [Fintype K] [Nonempty K] [Fintype Out] [Nonempty Out]
    (G : K → K × Out) (t : ℕ) :
    forwardHybridDist G t t = PMF.uniformOfFintype (K × (Fin t → Out)) := by
  have hfun (u : Fin t → Out) (k : K) :
      ((iterKeyErasure G (t - t) k).1,
        fun i : Fin t => if h : i.val < t then u i
          else (iterKeyErasure G (t - t) k).2 ⟨i.val - t, by omega⟩) =
        (k, u) := by
    rcases iterKeyErasure_congr_steps G (Nat.sub_self t) k with ⟨hfst, _⟩
    ext
    · simpa [iterKeyErasure_zero] using hfst
    · rename_i i
      simp only [i.isLt, ↓reduceDIte]
  simp only [forwardHybridDist, hfun, ← PMF.uniformOfFintype_prod, PMF.map, Function.comp_def]
  exact PMF.bind_comm _ _ _

private theorem realExperiment_forwardStepMap [Fintype K] [Nonempty K] [Fintype Out] [Nonempty Out]
    (G : Cslib.Crypto.PRG.Generator K (K × Out)) (t : ℕ) (i : Fin t)
    (D : Cslib.Crypto.PRG.Adversary (K × (Fin t → Out))) :
    G.realExperiment (fun p =>
        (PMF.uniformOfFintype (Fin t → Out)).bind fun u => D (forwardStepMap G i u p)) =
      (forwardHybridDist G t i.val).bind D := by
  simp only [Cslib.Crypto.PRG.Generator.realExperiment, Cslib.Crypto.PRG.Generator.outputDist,
    forwardHybridDist, pmf_norm]
  pmf_swap with u k
  congr 1
  rcases iterKeyErasure_congr_steps G (show t - i.val = (t - (i.val + 1)) + 1 by omega) k with
    ⟨hfst, hsnd⟩
  ext
  · simpa [forwardStepMap, iterKeyErasure_fst_succ] using hfst.symm
  · rename_i j
    simp only [forwardStepMap]
    split_ifs with h₁ h₂
    · rfl
    · rw [hsnd ⟨j.val - i.val, by omega⟩ (by omega),
        show (⟨j.val - i.val, by omega⟩ : Fin ((t - (i.val + 1)) + 1)) = 0 from
          Fin.ext (by simp; omega),
        iterKeyErasure_snd_succ_zero]
    · rw [hsnd ⟨j.val - i.val, by omega⟩ (by omega),
        show (⟨j.val - i.val, by omega⟩ : Fin ((t - (i.val + 1)) + 1)) =
          Fin.succ ⟨j.val - (i.val + 1), by omega⟩ from Fin.ext (by simp; omega),
        iterKeyErasure_snd_succ_succ]

private theorem idealExperiment_forwardStepMap [Fintype K] [Nonempty K] [Fintype Out] [Nonempty Out]
    (G : K → K × Out) (t : ℕ) (i : Fin t)
    (D : Cslib.Crypto.PRG.Adversary (K × (Fin t → Out))) :
    Cslib.Crypto.PRG.Generator.idealExperiment (fun p =>
        (PMF.uniformOfFintype (Fin t → Out)).bind fun u => D (forwardStepMap G i u p)) =
      (forwardHybridDist G t (i.val + 1)).bind D := by
  let F (k' : K) (u : Fin t → Out) : Game :=
    let tail := iterKeyErasure G (t - (i.val + 1)) k'
    D (tail.1, fun j =>
      if h : j.val < i.val + 1 then u j else tail.2 ⟨j.val - (i.val + 1), by omega⟩)
  have hupd (k' : K) (y : Out) (u : Fin t → Out) :
      D (forwardStepMap G i u (k', y)) = F k' (Function.update u i y) := by
    congr 1
    ext
    · rfl
    · rename_i j
      simp only [forwardStepMap]
      by_cases h₁ : j.val < i.val
      · simp only [h₁, show j.val < i.val + 1 by omega, ↓reduceDIte]
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by omega))]
      · by_cases h₂ : j.val = i.val
        · obtain rfl : j = i := Fin.ext h₂
          simp
        · simp only [h₁, h₂, show ¬(j.val < i.val + 1) by omega, ↓reduceDIte]
  simp only [Cslib.Crypto.PRG.Generator.idealExperiment, ← PMF.uniformOfFintype_prod,
    pmf_norm, hupd]
  simp only [(PMF.bind_uniformOfFintype_update i (F _)).symm]
  rw [PMF.bind_comm]
  simp only [forwardHybridDist, F, pmf_norm]

/-- Zero refills expose only the uniform seed itself, so forward-security advantage is zero. -/
@[simp] theorem advantage_forwardGenerator_zero
    [Fintype K] [Nonempty K] [Fintype Out]
    (G : Cslib.Crypto.PRG.Generator K (K × Out))
    (D : Cslib.Crypto.PRG.Adversary (K × (Fin 0 → Out))) :
    (forwardGenerator G 0).advantage D = 0 := by
  have hout : (forwardGenerator G 0).outputDist = PMF.uniformOfFintype (K × (Fin 0 → Out)) := by
    have hfun : (fun k : K => (forwardGenerator G 0) k) =
        (Equiv.prodUnique K (Fin 0 → Out)).symm :=
      funext fun _ => Prod.ext rfl (Subsingleton.elim _ _)
    simp only [Cslib.Crypto.PRG.Generator.outputDist, hfun, PMF.uniformOfFintype_map_equiv]
  simp [Cslib.Crypto.PRG.Generator.advantage, Cslib.Crypto.PRG.Generator.realExperiment,
    Cslib.Crypto.PRG.Generator.idealExperiment, hout]

/-- **Layer-A forward-security (backtracking-resistance) hybrid theorem.** For any finite key and
output types `(K, Out)`, any single-iteration step `G : PRG.Generator K (K × Out)`, any refill
count `t : ℕ`, and any distinguisher `D` that receives **both** the compromised final key `k_t`
and all `t` historical output blocks, the forward-security advantage is at most the sum of `t`
single-step PRG advantages of `G` against the spliced hybrid distinguishers. -/
theorem advantage_forwardGenerator_le_sum
    [Fintype K] [Nonempty K] [Fintype Out] [Nonempty Out]
    (G : Cslib.Crypto.PRG.Generator K (K × Out)) (t : ℕ)
    (D : Cslib.Crypto.PRG.Adversary (K × (Fin t → Out))) :
    (forwardGenerator G t).advantage D ≤
      ∑ i : Fin t, G.advantage (fun p =>
        (PMF.uniformOfFintype (Fin t → Out)).bind fun u => D (forwardStepMap G i u p)) := by
  let games : ℕ → Game := fun j => (forwardHybridDist G t j).bind D
  have hhyb := Game.advantage_hybrid_le_sum games t
  have h0 : games 0 = (forwardGenerator G t).realExperiment D := by
    simp only [games, forwardHybridDist_zero, Cslib.Crypto.PRG.Generator.realExperiment]
  have ht : games t = Cslib.Crypto.PRG.Generator.idealExperiment D := by
    simp only [games, forwardHybridDist_self, Cslib.Crypto.PRG.Generator.idealExperiment]
  rw [h0, ht] at hhyb
  rw [Cslib.Crypto.PRG.Generator.advantage_eq_game]
  have hcoe : (Game.advantage ((forwardGenerator G t).realExperiment D)
        (Cslib.Crypto.PRG.Generator.idealExperiment D) : ℝ) ≤
      ∑ i ∈ Finset.range t, (Game.advantage (games i) (games (i + 1)) : ℝ) := by
    exact_mod_cast hhyb
  refine hcoe.trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Cslib.Crypto.PRG.Generator.advantage_eq_game, realExperiment_forwardStepMap,
    idealExperiment_forwardStepMap]

/-- **Forward security implies multi-block PRG security:** marginalizing out the exposed final key
`k_t` equates the multi-block PRG distinguishing advantage of `D` with the forward-security
advantage of `fun p => D p.2`. -/
theorem advantage_multiBlockGenerator_eq_forward
    [Fintype K] [Nonempty K] [Fintype Out] [Nonempty Out]
    (G : Cslib.Crypto.PRG.Generator K (K × Out)) (t : ℕ)
    (D : Cslib.Crypto.PRG.Adversary (Fin t → Out)) :
    (multiBlockGenerator G t).advantage D =
      (forwardGenerator G t).advantage (fun p => D p.2) := by
  have hreal : (multiBlockGenerator G t).realExperiment D =
      (forwardGenerator G t).realExperiment (fun p => D p.2) := by
    simp only [Cslib.Crypto.PRG.Generator.realExperiment, Cslib.Crypto.PRG.Generator.outputDist,
      multiBlockGenerator, forwardGenerator, Cslib.Crypto.PRG.Generator.coe_mk, PMF.bind_map,
      Function.comp_def]
  have hideal : Cslib.Crypto.PRG.Generator.idealExperiment D =
      Cslib.Crypto.PRG.Generator.idealExperiment (fun p : K × (Fin t → Out) => D p.2) := by
    simp only [Cslib.Crypto.PRG.Generator.idealExperiment]
    rw [← PMF.uniformOfFintype_prod_map_snd (α := K), PMF.bind_map]
    rfl
  simp only [Cslib.Crypto.PRG.Generator.advantage, hreal, hideal]

/-- **Multi-block PRG hybrid bound (corollary of forward security).** -/
theorem advantage_multiBlockGenerator_le_sum
    [Fintype K] [Nonempty K] [Fintype Out] [Nonempty Out]
    (G : Cslib.Crypto.PRG.Generator K (K × Out)) (t : ℕ)
    (D : Cslib.Crypto.PRG.Adversary (Fin t → Out)) :
    (multiBlockGenerator G t).advantage D ≤
      ∑ i : Fin t, G.advantage (fun p =>
        (PMF.uniformOfFintype (Fin t → Out)).bind fun u => D (forwardStepMap G i u p).2) := by
  rw [advantage_multiBlockGenerator_eq_forward]
  exact advantage_forwardGenerator_le_sum G t (fun p => D p.2)

end FiniteLayer

/-! ### Section 2: Certified uniform strict-PPT asymptotic forward security -/

section AsymptoticWordLayer

/-- One state transition of the bit-list fast-key-erasure loop: given `(key, emittedOutputs)`,
evaluate `step key`, overwrite the key with the `keyLen`-bit prefix, and append the remaining
output block to `emittedOutputs`. -/
@[expose] def wordKeyErasureStep (step : List Bool → List Bool) (keyLen : ℕ)
    (state : List Bool × List Bool) : List Bool × List Bool :=
  let y := step state.1
  (y.take keyLen, state.2 ++ y.drop keyLen)

/-- Expanding one bit-list fast-key-erasure state transition. -/
@[simp, scoped grind =]
theorem wordKeyErasureStep_apply (step : List Bool → List Bool) (keyLen : ℕ)
    (state : List Bool × List Bool) :
    wordKeyErasureStep step keyLen state =
      ((step state.1).take keyLen, state.2 ++ (step state.1).drop keyLen) := rfl

/-- Run `t` bit-list fast-key-erasure refills from `seed`, returning the exposed final key `k_t`
concatenated with all `t` emitted output blocks (`k_t ++ out_0 ++ ... ++ out_{t-1}`). -/
@[expose] def wordIterKeyErasure (step : List Bool → List Bool) (keyLen t : ℕ)
    (seed : List Bool) : List Bool :=
  let res := (wordKeyErasureStep step keyLen)^[t] (seed, [])
  res.1 ++ res.2

/-- Zero bit-list fast-key-erasure refills return the seed unchanged. -/
@[simp, scoped grind =]
theorem wordIterKeyErasure_zero (step : List Bool → List Bool) (keyLen : ℕ) (seed : List Bool) :
    wordIterKeyErasure step keyLen 0 seed = seed := by
  simp [wordIterKeyErasure]

/-- Accumulator prefix equivariance for `wordKeyErasureStep^[t]`. -/
private theorem wordKeyErasureStep_iterate_append (step : List Bool → List Bool) (keyLen : ℕ) :
    ∀ (t : ℕ) (k acc : List Bool),
      (wordKeyErasureStep step keyLen)^[t] (k, acc) =
        (((wordKeyErasureStep step keyLen)^[t] (k, [])).1,
          acc ++ ((wordKeyErasureStep step keyLen)^[t] (k, [])).2)
  | 0, k, acc => by simp
  | t + 1, k, acc => by
    simp only [Function.iterate_succ_apply, wordKeyErasureStep, List.nil_append]
    rw [wordKeyErasureStep_iterate_append step keyLen t ((step k).take keyLen)
        (acc ++ (step k).drop keyLen),
      wordKeyErasureStep_iterate_append step keyLen t ((step k).take keyLen) ((step k).drop keyLen),
      List.append_assoc]

private theorem length_wordKeyErasureStep_iterate {step : List Bool → List Bool} {keyLen outW : ℕ}
    (hlen : ∀ w : List Bool, w.length = keyLen → (step w).length = keyLen + outW) :
    ∀ (t : ℕ) {k : List Bool}, k.length = keyLen →
      ((wordKeyErasureStep step keyLen)^[t] (k, [])).1.length = keyLen ∧
        ((wordKeyErasureStep step keyLen)^[t] (k, [])).2.length = t * outW
  | 0, k, hk => by simp [hk]
  | t + 1, k, hk => by
    simp only [Function.iterate_succ_apply, wordKeyErasureStep, List.nil_append]
    rw [wordKeyErasureStep_iterate_append]
    have hstep : (step k).length = keyLen + outW := hlen k hk
    have htake : ((step k).take keyLen).length = keyLen := by simp [hstep]
    have hdrop : ((step k).drop keyLen).length = outW := by simp [hstep]
    rcases length_wordKeyErasureStep_iterate hlen t htake with ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [List.length_append, hdrop, h2, Nat.succ_mul, Nat.add_comm]

/-- Exact bit length of `wordIterKeyErasure` when `step` maps every `keyLen`-bit key to a
`(keyLen + outW)`-bit word. -/
theorem length_wordIterKeyErasure {step : List Bool → List Bool} {keyLen outW : ℕ}
    (hlen : ∀ w : List Bool, w.length = keyLen → (step w).length = keyLen + outW)
    (t : ℕ) {seed : List Bool} (hseed : seed.length = keyLen) :
    (wordIterKeyErasure step keyLen t seed).length = keyLen + t * outW := by
  rcases length_wordKeyErasureStep_iterate hlen t hseed with ⟨h1, h2⟩
  simp only [wordIterKeyErasure, List.length_append, h1, h2]

private theorem wordKeyErasureStep_iterate_size_bound {step : List Bool → List Bool} {c d : ℕ}
    (hstepLen : ∀ w : List Bool, (step w).length ≤ c * (w.length + 1) ^ d) (keyLen : ℕ) :
    ∀ (i : ℕ) (seed : List Bool),
      ((wordKeyErasureStep step keyLen)^[i] (seed, [])).1.length ≤ max seed.length keyLen ∧
        ((wordKeyErasureStep step keyLen)^[i] (seed, [])).2.length ≤
          i * (c * (max seed.length keyLen + 1) ^ d)
  | 0, seed => by simp
  | i + 1, seed => by
    simp only [Function.iterate_succ_apply']
    rcases wordKeyErasureStep_iterate_size_bound hstepLen keyLen i seed with ⟨h1, h2⟩
    dsimp only [wordKeyErasureStep]
    refine ⟨(List.length_take_le keyLen _).trans (le_max_right _ _), ?_⟩
    have hcur : (step ((wordKeyErasureStep step keyLen)^[i] (seed, [])).1).length ≤
        c * (max seed.length keyLen + 1) ^ d := by
      refine (hstepLen _).trans ?_
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) d)
    have hdrop : ((step ((wordKeyErasureStep step keyLen)^[i] (seed, [])).1).drop keyLen).length ≤
        c * (max seed.length keyLen + 1) ^ d :=
      (List.length_drop).trans_le ((Nat.sub_le _ _).trans hcur)
    rw [List.length_append, Nat.succ_mul]
    exact Nat.add_le_add h2 hdrop

/-- Polynomial-time certificate for iterating `wordKeyErasureStep` with unary parameters. -/
private theorem computableInPolyTime_wordKeyErasureStep_iterate {α : Type}
    {encIn : α ↪ List Bool} {step : List Bool → List Bool}
    {keyLen count : α → ℕ} {seed : α → List Bool}
    (hstep : ComputableInPolyTime step encBits encBits)
    (hkeyLen : ComputableInPolyTime keyLen encIn encUnary)
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hseed : ComputableInPolyTime seed encIn encBits) :
    ComputableInPolyTime
      (fun x => (wordKeyErasureStep step (keyLen x))^[count x] (seed x, []))
      encIn (encProd encBits encBits) := by
  have hstepP : ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool) => wordKeyErasureStep step p.1 p.2)
      (encProd encUnary (encProd encBits encBits)) (encProd encBits encBits) := by
    unfold wordKeyErasureStep
    fun_prop
  have hinit : ComputableInPolyTime (fun x => (seed x, ([] : List Bool)))
      encIn (encProd encBits encBits) := by
    fun_prop
  obtain ⟨c, d, hstepLen⟩ := hstep.polyBounded_length.exists_le
  have hstepLen' (w : List Bool) : (step w).length ≤ c * (w.length + 1) ^ d := by
    simpa [encBits] using hstepLen w
  let M : α → ℕ := fun x => (seed x).length + keyLen x
  let B : α → ℕ := fun x => 2 * M x + 1 + count x * (c * (M x + 1) ^ d)
  have hB : PolyBounded (fun x => (encIn x).length) B := by
    dsimp only [B, M]
    growth_poly
  refine ComputableInPolyTime.iterateWith (encPar := encUnary)
    (encState := encProd encBits encBits) hkeyLen hcount hinit hstepP hB fun x i hi => ?_
  rcases wordKeyErasureStep_iterate_size_bound hstepLen' (keyLen x) i (seed x) with ⟨h1, h2⟩
  have hmax : max (seed x).length (keyLen x) ≤ M x :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have h1' : ((wordKeyErasureStep step (keyLen x))^[i] (seed x, [])).1.length ≤ M x :=
    h1.trans hmax
  have h2' : ((wordKeyErasureStep step (keyLen x))^[i] (seed x, [])).2.length ≤
      count x * (c * (M x + 1) ^ d) := by
    refine h2.trans (Nat.mul_le_mul hi ?_)
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hmax 1) d)
  simp only [length_encProd, encBits_apply]
  dsimp only [B]
  omega

/-- Deterministic polynomial-time certificate for `wordIterKeyErasure`. -/
theorem computableInPolyTime_wordIterKeyErasure {α : Type} {encIn : α ↪ List Bool}
    {step : List Bool → List Bool} {keyLen count : α → ℕ} {seed : α → List Bool}
    (hstep : ComputableInPolyTime step encBits encBits)
    (hkeyLen : ComputableInPolyTime keyLen encIn encUnary)
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hseed : ComputableInPolyTime seed encIn encBits) :
    ComputableInPolyTime
      (fun x => wordIterKeyErasure step (keyLen x) (count x) (seed x)) encIn encBits := by
  have hiter := computableInPolyTime_wordKeyErasureStep_iterate hstep hkeyLen hcount hseed
  have happ : ComputableInPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2)
      (encProd encBits encBits) encBits := by fun_prop
  exact happ.comp hiter

/-- Uniform single-sample hybrid distinguisher against `step`: draws a dyadic-padded refill index
`i ← sampleDyadicIndex (count n)`, samples `i * outLen n` uniform prefix bits, splits the
challenge into `(nextKey, block)`, runs the remaining `count n - (i + 1)` key-erasure refills from
`nextKey`, and runs `D` on `k_t ++ pre ++ block ++ suf`. -/
@[expose] noncomputable def wordForwardHybridDistinguisher
    (step : List Bool → List Bool) (outLen count : ℕ → ℕ)
    (D : Distinguisher) : Distinguisher :=
  fun n challenge => do
    let i ← ProbComp.sampleDyadicIndex (count n)
    if i < count n then
      let pre ← BitString.sampleList (i * outLen n)
      let tail := (wordKeyErasureStep step n)^[count n - (i + 1)] (challenge.take n, [])
      D n (tail.1 ++ pre ++ challenge.drop n ++ tail.2)
    else
      pure false

/-- Uniform strict-PPT efficiency certificate for `wordForwardHybridDistinguisher`. -/
theorem isPPT_wordForwardHybridDistinguisher
    {step : List Bool → List Bool} {outLen count : ℕ → ℕ} {D : Distinguisher}
    (hstep : ComputableInPolyTime step encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hD : IsPPT encBool D) :
    IsPPT encBool (wordForwardHybridDistinguisher step outLen count D) := by
  have hiter : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ =>
        (wordKeyErasureStep step p.1.1)^[count p.1.1 - (p.2 + 1)] (p.1.2.take p.1.1, []))
      (encProd (encProd encUnary encBits) encUnary) (encProd encBits encBits) :=
    computableInPolyTime_wordKeyErasureStep_iterate hstep
      (by fun_prop) (by fun_prop) (by fun_prop)
  have hbody : IsPPTOn (encProd (encProd encUnary encBits) encUnary) encBool
      (fun p => do
        let pre ← BitString.sampleList (p.2 * outLen p.1.1)
        let tail := (wordKeyErasureStep step p.1.1)^[count p.1.1 - (p.2 + 1)]
          (p.1.2.take p.1.1, [])
        D p.1.1 (tail.1 ++ pre ++ p.1.2.drop p.1.1 ++ tail.2)) := by
    have hD' := hD.on
    have hmul : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.2 * outLen p.1.1)
        (encProd (encProd encUnary encBits) encUnary) encUnary := by fun_prop
    have hpre := Probability.isPPTOn_sampleList.preprocess hmul
    have harg : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × ℕ) × List Bool =>
          let tail := (wordKeyErasureStep step q.1.1.1)^[count q.1.1.1 - (q.1.2 + 1)]
            (q.1.1.2.take q.1.1.1, [])
          (q.1.1.1, tail.1 ++ q.2 ++ q.1.1.2.drop q.1.1.1 ++ tail.2))
        (encProd (encProd (encProd encUnary encBits) encUnary) encBits)
        (encProd encUnary encBits) := by
      have hiter' : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × ℕ) × List Bool =>
            (wordKeyErasureStep step q.1.1.1)^[count q.1.1.1 - (q.1.2 + 1)]
              (q.1.1.2.take q.1.1.1, []))
          (encProd (encProd (encProd encUnary encBits) encUnary) encBits)
          (encProd encBits encBits) :=
        hiter.comp (ComputableInPolyTime.fst _ _)
      fun_prop
    exact hpre.bind_with (hD'.preprocess harg)
  realize_ppt [wordForwardHybridDistinguisher]

/-- The `j`-th bit-list forward-security hybrid distribution: `j * outLen n` uniform prefix bits,
and the remaining `t - j` refills plus exposed final key `k_t` generated from a fresh uniform
`n`-bit key `k_j`. -/
private noncomputable def wordForwardHybrid (step : List Bool → List Bool) (outLen : ℕ → ℕ)
    (t n j : ℕ) : PMF (List Bool) :=
  (BitString.uniformList (j * outLen n)).bind fun pre =>
    (BitString.uniformList n).map fun k =>
      let tail := (wordKeyErasureStep step n)^[t - j] (k, [])
      tail.1 ++ pre ++ tail.2

private theorem wordForwardHybrid_zero (step : List Bool → List Bool) (outLen : ℕ → ℕ) (t n : ℕ) :
    wordForwardHybrid step outLen t n 0 =
      (BitString.uniformList n).map (wordIterKeyErasure step n t) := by
  simp only [wordForwardHybrid, Nat.zero_mul, BitString.uniformList_zero, PMF.pure_bind,
    Nat.sub_zero, List.append_nil]
  rfl

private theorem wordForwardHybrid_self (step : List Bool → List Bool) (outLen : ℕ → ℕ) (t n : ℕ) :
    wordForwardHybrid step outLen t n t = BitString.uniformList (n + t * outLen n) := by
  simp only [wordForwardHybrid, Nat.sub_self, Function.iterate_zero_apply, List.append_nil,
    BitString.uniformList_add, PMF.map, Function.comp_def]
  exact PMF.bind_comm _ _ _

private theorem eval_wordForwardHybrid_real (step : List Bool → List Bool) (outLen : ℕ → ℕ)
    (t n i : ℕ) (hi : i < t) (D : Distinguisher) :
    ProbComp.eval (do
        let seed ← BitString.sampleList n
        let challenge := step seed
        let pre ← BitString.sampleList (i * outLen n)
        let tail := (wordKeyErasureStep step n)^[t - (i + 1)] (challenge.take n, [])
        D n (tail.1 ++ pre ++ challenge.drop n ++ tail.2)) =
      distinguishingGame (wordForwardHybrid step outLen t n i) (D n) := by
  simp only [BitString.eval_sampleList, distinguishingGame_eq_bind, wordForwardHybrid, pmf_norm]
  pmf_swap with pre k
  have hsub : t - i = (t - (i + 1)) + 1 := by omega
  rw [hsub, Function.iterate_succ_apply]
  dsimp only [wordKeyErasureStep]
  rw [List.nil_append,
    wordKeyErasureStep_iterate_append step n (t - (i + 1)) ((step k).take n) ((step k).drop n),
    List.append_assoc, List.append_assoc]

private theorem eval_wordForwardHybrid_ideal (step : List Bool → List Bool) (outLen : ℕ → ℕ)
    (t n i : ℕ) (D : Distinguisher) :
    ProbComp.eval (do
        let challenge ← BitString.sampleList (n + outLen n)
        let pre ← BitString.sampleList (i * outLen n)
        let tail := (wordKeyErasureStep step n)^[t - (i + 1)] (challenge.take n, [])
        D n (tail.1 ++ pre ++ challenge.drop n ++ tail.2)) =
      distinguishingGame (wordForwardHybrid step outLen t n (i + 1)) (D n) := by
  let F (k' pre : List Bool) : Game :=
    let tail := (wordKeyErasureStep step n)^[t - (i + 1)] (k', [])
    ProbComp.eval (D n (tail.1 ++ (pre ++ tail.2)))
  simp only [BitString.eval_sampleList, distinguishingGame_eq_bind, wordForwardHybrid, pmf_norm,
    List.append_assoc]
  have hsplit := BitString.uniformList_bind_split n (outLen n) (fun k' y =>
    (BitString.uniformList (i * outLen n)).bind fun pre => F k' (pre ++ y))
  simp only [F, List.append_assoc] at hsplit
  rw [hsplit]
  have hcomb (k' : List Bool) :
      (BitString.uniformList (outLen n)).bind (fun y =>
        (BitString.uniformList (i * outLen n)).bind fun pre => F k' (pre ++ y)) =
      (BitString.uniformList ((i + 1) * outLen n)).bind (F k') := by
    rw [Nat.succ_mul, BitString.uniformList_add]
    pmf_swap
  simp only [F, List.append_assoc] at hcomb
  simp only [hcomb]
  pmf_swap

/-- Pull the dyadic hybrid index outside any challenge source `source` fed into
`wordForwardHybridDistinguisher`. -/
private theorem eval_bind_wordForwardHybridDistinguisher
    (step : List Bool → List Bool) (outLen count : ℕ → ℕ) (D : Distinguisher) (n : ℕ)
    (source : ProbComp (List Bool)) :
    ProbComp.eval (source >>= wordForwardHybridDistinguisher step outLen count D n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (count n)))).bind fun i =>
        if i.val < count n then
          ProbComp.eval (do
            let challenge ← source
            let pre ← BitString.sampleList (i.val * outLen n)
            let tail := (wordKeyErasureStep step n)^[count n - (i.val + 1)] (challenge.take n, [])
            D n (tail.1 ++ pre ++ challenge.drop n ++ tail.2))
        else PMF.pure false := by
  unfold wordForwardHybridDistinguisher
  simpa only [PMF.monad_bind_eq_bind] using
    ProbComp.eval_bind_sampleDyadicIndex_guard source (count n)
      (fun i challenge => do
        let pre ← BitString.sampleList (i * outLen n)
        let tail := (wordKeyErasureStep step n)^[count n - (i + 1)] (challenge.take n, [])
        D n (tail.1 ++ pre ++ challenge.drop n ++ tail.2))
      false

/-- **Exact dyadic-range hybrid identity for bit-list fast-key-erasure forward security.** For
every step function `step`, block width `outLen`, refill count `count`, distinguisher `D`, and
security parameter `n` (including `count n = 0`), the forward-security advantage equals
`dyadicSize (count n)` times the single-step PRG advantage of `wordForwardHybridDistinguisher`. -/
theorem advantage_wordForwardKeyErasure_eq
    (step : List Bool → List Bool) (outLen count : ℕ → ℕ) (D : Distinguisher) (n : ℕ) :
    Game.advantage
        (distinguishingGame ((BitString.uniformList n).map (wordIterKeyErasure step n (count n)))
          (D n))
        (distinguishingGame (BitString.uniformList (n + count n * outLen n)) (D n)) =
      (dyadicSize (count n) : ℝ≥0) *
        Game.advantage
          (ProbComp.eval (prgRealGame step (wordForwardHybridDistinguisher step outLen count D) n))
          (ProbComp.eval (prgIdealGame (fun k => k + outLen k)
            (wordForwardHybridDistinguisher step outLen count D) n)) := by
  let games : ℕ → Game := fun j =>
    distinguishingGame (wordForwardHybrid step outLen (count n) n j) (D n)
  have havg := Game.advantage_hybrid_average games (count n) (dyadicSize (count n))
    (lt_dyadicSize (count n)).le
  have hreal :
      ProbComp.eval (prgRealGame step (wordForwardHybridDistinguisher step outLen count D) n) =
        (PMF.uniformOfFintype (Fin (dyadicSize (count n)))).bind fun i =>
          if i.val < count n then games i.val else PMF.pure false := by
    have hsrc :
        prgRealGame step (wordForwardHybridDistinguisher step outLen count D) n =
          ((BitString.sampleList n >>= fun s => pure (step s)) >>=
            wordForwardHybridDistinguisher step outLen count D n) := by
      simp [prgRealGame]
    rw [hsrc, eval_bind_wordForwardHybridDistinguisher]
    congr 1 with i : 1
    split_ifs with hi
    · simpa [games] using eval_wordForwardHybrid_real step outLen (count n) n i.val hi D
    · rfl
  have hideal :
      ProbComp.eval (prgIdealGame (fun k => k + outLen k)
          (wordForwardHybridDistinguisher step outLen count D) n) =
        (PMF.uniformOfFintype (Fin (dyadicSize (count n)))).bind fun i =>
          if i.val < count n then games (i.val + 1) else PMF.pure false := by
    rw [prgIdealGame, eval_bind_wordForwardHybridDistinguisher]
    congr 1 with i : 1
    split_ifs with hi
    · simpa [games] using eval_wordForwardHybrid_ideal step outLen (count n) n i.val D
    · rfl
  simpa only [games, wordForwardHybrid_zero, wordForwardHybrid_self, hreal, hideal] using havg

/-- **Asymptotic uniform strict-PPT forward security (backtracking resistance):** if `step` is a
`PseudorandomGenerator` mapping `n`-bit keys to `(n + outLen n)`-bit `(nextKey ++ block)` words
and `count` is a unary polynomial-time refill count, then exposing **both** the final key `k_t`
and all `count n` historical output blocks is computationally indistinguishable from a uniform
`(n + count n * outLen n)`-bit string. -/
theorem computationallyIndistinguishable_wordForwardKeyErasure
    {step : List Bool → List Bool} {outLen count : ℕ → ℕ}
    (hG : PseudorandomGenerator step (fun n => n + outLen n))
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList n).map (wordIterKeyErasure step n (count n)))
      (fun n => BitString.uniformList (n + count n * outLen n)) := by
  have houtLen : ComputableInPolyTime outLen encUnary encUnary := by
    have hlen : ComputableInPolyTime (fun n => n + outLen n) encUnary encUnary :=
      hG.polyTime_length
    have hsub : ComputableInPolyTime (fun n => (n + outLen n) - n) encUnary encUnary := by
      fun_prop
    simpa only [Nat.add_sub_cancel_left] using hsub
  have hpolyDyadic : PolynomiallyBounded (fun n => dyadicSize (count n)) :=
    (ComputableInPolyTime.unary_dyadicSize.comp hcount).polynomiallyBounded
  intro D hD
  have hredPPT : IsPPT encBool (wordForwardHybridDistinguisher step outLen count D) :=
    isPPT_wordForwardHybridDistinguisher hG.polyTime houtLen hcount hD
  have hredNeg := hG.indistinguishable (wordForwardHybridDistinguisher step outLen count D) hredPPT
  have hmul := hredNeg.polynomiallyBounded_mul hpolyDyadic
  refine hmul.congr fun n => ?_
  rw [advantage_wordForwardKeyErasure_eq step outLen count D n, eval_prgRealGame,
    eval_prgIdealGame, mul_comm]

/-- **Asymptotic uniform strict-PPT multi-block PRG security (corollary of forward security):**
discarding the final key `k_t` leaves `count n` output blocks computationally indistinguishable
from a uniform `(count n * outLen n)`-bit string. -/
theorem computationallyIndistinguishable_wordMultiBlockKeyErasure
    {step : List Bool → List Bool} {outLen count : ℕ → ℕ}
    (hG : PseudorandomGenerator step (fun n => n + outLen n))
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList n).map
        (fun s => (wordIterKeyErasure step n (count n) s).drop n))
      (fun n => BitString.uniformList (count n * outLen n)) := by
  have hfwd := (computationallyIndistinguishable_wordForwardKeyErasure hG hcount).map
    (f := fun n w => w.drop n) (by fun_prop)
  simpa only [PMF.map_comp, Function.comp_def, BitString.uniformList_drop] using hfwd

/-- Iterating a `PseudorandomGenerator` with `count n ≥ 1` fast-key-erasure refills produces a
strictly stretching uniform `PseudorandomGenerator` of output length `n + count n * outLen n`. -/
theorem pseudorandomGenerator_wordForwardKeyErasure
    {step : List Bool → List Bool} {outLen count : ℕ → ℕ}
    (hG : PseudorandomGenerator step (fun n => n + outLen n))
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hpos : ∀ n, 1 ≤ count n) :
    PseudorandomGenerator (fun seed => wordIterKeyErasure step seed.length (count seed.length) seed)
      (fun n => n + count n * outLen n) := by
  refine PseudorandomGenerator.of_indistinguishable ?_ ?_ ?_ ?_
  · exact computableInPolyTime_wordIterKeyErasure hG.polyTime (by fun_prop)
      (hcount.comp (by fun_prop)) (by fun_prop)
  · intro word
    exact length_wordIterKeyErasure (fun w hw => by rw [hG.length_eq, hw]) (count word.length) rfl
  · intro n
    have houtPos : 0 < outLen n := by have := hG.stretch n; omega
    have hmul : 0 < count n * outLen n := Nat.mul_pos (hpos n) houtPos
    omega
  · have hEq :
        generatorEnsemble (fun seed => wordIterKeyErasure step seed.length (count seed.length) seed)
          = fun n => (BitString.uniformList n).map (wordIterKeyErasure step n (count n)) := by
      funext n
      simp only [generatorEnsemble]
      refine PMF.map_congr_on_support _ _ _ fun seed hseed => ?_
      rw [BitString.length_of_mem_support_uniformList hseed]
    rw [hEq]
    exact computationallyIndistinguishable_wordForwardKeyErasure hG hcount

end AsymptoticWordLayer

/-! ### Section 3: Concrete `c2sp.org/chacha8rand` refill and key-erasure instantiation -/

section ChaCha8Rand

/-- The 32-byte seed / key of `c2sp.org/chacha8rand`, represented as 8 little-endian 32-bit
words ([C2SPChaCha8Rand], Description, line 19). -/
abbrev ChaCha8RandKey := Fin 8 → BitVec 32

/-- One 992-byte RNG output chunk produced per refill iteration of `c2sp.org/chacha8rand`,
represented as 248 little-endian 32-bit words ([C2SPChaCha8Rand], Description, line 19). -/
abbrev ChaCha8RandChunk := Fin 248 → BitVec 32

/-- The raw 1024-byte (16-block, counters `0..15`) ChaCha8 keystream per refill iteration of
`c2sp.org/chacha8rand`, indexed by `(block : Fin 16, word : Fin 16)`
([C2SPChaCha8Rand], Description, line 21). -/
abbrev ChaCha8RandRawStream := Fin 16 → Fin 16 → BitVec 32

/-- Public constant / counter word subtracted at `(blk, pos)` of the 16-block ChaCha8 output:
`0x61707865`, `0x3320646e`, `0x79622d32`, `0x6b206574` at words `0, 1, 2, 3`, the block counter
`blk` at word `12`, and `0` elsewhere ([C2SPChaCha8Rand], Description, lines 25–30). -/
@[expose] def chacha8RandOffset (blk pos : Fin 16) : BitVec 32 :=
  match pos.val with
  | 0 => 0x61707865#32
  | 1 => 0x3320646e#32
  | 2 => 0x79622d32#32
  | 3 => 0x6b206574#32
  | 12 => BitVec.ofNat 32 blk.val
  | _ => 0#32

/-- Initial 16-word ChaCha8 state for key `key`, block counter `blk`, and zero 96-bit nonce
([C2SPChaCha8Rand], Description, lines 21, 43). -/
@[expose] def chacha8InitState (key : ChaCha8RandKey) (blk : Fin 16) (pos : Fin 16) : BitVec 32 :=
  if h₁ : 4 ≤ pos.val ∧ pos.val < 12 then
    key ⟨pos.val - 4, by omega⟩
  else
    chacha8RandOffset blk pos

/-- Key-only state mask retaining words `4..11` (the 256-bit key) and zeroing the constant,
counter, and nonce words ([C2SPChaCha8Rand], Description, line 43). -/
@[expose] def chacha8KeyOnlyState (key : ChaCha8RandKey) (pos : Fin 16) : BitVec 32 :=
  if h : 4 ≤ pos.val ∧ pos.val < 12 then
    key ⟨pos.val - 4, by omega⟩
  else
    0#32

/-- Step 1 of `ChaCha8Rand` post-processing as an explicit bijection: subtracting the public
ChaCha constants and per-block counter from each block ([C2SPChaCha8Rand], lines 25–30). -/
@[expose] def chacha8RandSubConstantsEquiv : ChaCha8RandRawStream ≃ ChaCha8RandRawStream where
  toFun stream blk pos := stream blk pos - chacha8RandOffset blk pos
  invFun stream blk pos := stream blk pos + chacha8RandOffset blk pos
  left_inv stream := by funext blk pos; exact BitVec.sub_add_cancel _ _
  right_inv stream := by funext blk pos; exact BitVec.add_sub_cancel _ _

/-- Spec remark verification ([C2SPChaCha8Rand], line 43): subtracting the public constants and
block counter from a zero-nonce ChaCha8 block (`core + initState`) equals adding only the key
words (`core + keyOnlyState`). -/
theorem chacha8RandSubConstants_add_initState (key : ChaCha8RandKey)
    (core : ChaCha8RandRawStream) :
    chacha8RandSubConstantsEquiv (fun blk pos => core blk pos + chacha8InitState key blk pos) =
      fun blk pos => core blk pos + chacha8KeyOnlyState key pos := by
  funext blk pos
  simp only [chacha8RandSubConstantsEquiv, Equiv.coe_fn_mk, chacha8InitState, chacha8KeyOnlyState]
  split_ifs with h
  · have hzero : chacha8RandOffset blk pos = 0#32 := by
      rcases pos with ⟨p, hp⟩
      rcases h with ⟨h4, h12⟩
      interval_cases p <;> rfl
    simp [hzero]
  · simp [BitVec.add_sub_cancel]

/-- Index bijection of the 4-way SIMD block-interleaving permutation ([C2SPChaCha8Rand],
lines 32–38): for each 4-block group `g = blk / 4`, word `w` of lane `blk % 4` maps to flat word
index `64 * g + 4 * w + lane`. -/
@[expose] def chacha8RandInterleaveIndexEquiv : (Fin 16 × Fin 16) ≃ Fin 256 where
  toFun p := ⟨64 * (p.1.val / 4) + 4 * p.2.val + p.1.val % 4, by omega⟩
  invFun idx := (⟨4 * (idx.val / 64) + idx.val % 4, by omega⟩, ⟨(idx.val % 64) / 4, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨b, hb⟩, ⟨w, hw⟩⟩
    ext <;> dsimp <;> omega
  right_inv idx := by
    rcases idx with ⟨i, hi⟩
    ext
    dsimp
    omega

/-- Step 2 of `ChaCha8Rand` post-processing as an explicit bijection: 4-way interleaving across
each sequence of four blocks ([C2SPChaCha8Rand], lines 32–38). -/
@[expose] def chacha8RandInterleaveEquiv : ChaCha8RandRawStream ≃ (Fin 256 → BitVec 32) where
  toFun stream idx :=
    let p := chacha8RandInterleaveIndexEquiv.symm idx
    stream p.1 p.2
  invFun words blk pos := words (chacha8RandInterleaveIndexEquiv (blk, pos))
  left_inv stream := by
    funext blk pos
    simp
  right_inv words := by
    funext idx
    simp

/-- Step 3 of `ChaCha8Rand` post-processing as an explicit bijection: splitting the 256 interleaved
words (1024 bytes) into the last 8 words (32-byte `next_input`) and the first 248 words (992-byte
RNG `output`) ([C2SPChaCha8Rand], lines 39–40). -/
@[expose] def chacha8RandSplitEquiv :
    (Fin 256 → BitVec 32) ≃ ChaCha8RandKey × ChaCha8RandChunk where
  toFun words := (fun j => words ⟨248 + j.val, by omega⟩, fun i => words ⟨i.val, by omega⟩)
  invFun p idx :=
    if h : idx.val < 248 then p.2 ⟨idx.val, h⟩ else p.1 ⟨idx.val - 248, by omega⟩
  left_inv words := by
    funext idx
    by_cases h : idx.val < 248
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      exact congrArg words (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨nextKey, chunk⟩
    refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
    · simp only [show ¬(248 + j.val < 248) by omega, ↓reduceDIte]
      exact congrArg nextKey (Fin.ext (by dsimp; omega))
    · simp only [i.isLt, ↓reduceDIte]

/-- The complete `c2sp.org/chacha8rand` post-processing pipeline as a single exact bijection
between the 16-block (1024-byte) ChaCha8 output and `(nextKey, outputChunk)`
([C2SPChaCha8Rand], lines 25–40). -/
@[expose] def chacha8RandPostProcessEquiv :
    ChaCha8RandRawStream ≃ ChaCha8RandKey × ChaCha8RandChunk :=
  (chacha8RandSubConstantsEquiv.trans chacha8RandInterleaveEquiv).trans chacha8RandSplitEquiv

/-- Byte-level exact bijection for the full `c2sp.org/chacha8rand` post-processing and `992 + 32`
byte split: `FixedBytes 1024 ≃ FixedBytes 32 × FixedBytes 992`. -/
@[expose] def chacha8RandPostProcessBytesEquiv :
    FixedBytes 1024 ≃ FixedBytes 32 × FixedBytes 992 :=
  let word32Equiv : BitVec 32 ≃ FixedBytes 4 :=
    { toFun := fun w => natToFixedBytesLE 4 w.toNat
      invFun := fun b => BitVec.ofNat 32 (fixedBytesToNatLE b)
      left_inv := fun w => by
        apply BitVec.eq_of_toNat_eq
        have hw : w.toNat < 2 ^ (8 * 4) := w.isLt
        simp only [BitVec.toNat_ofNat, fixedBytesToNatLE_natToFixedBytesLE hw]
        exact Nat.mod_eq_of_lt w.isLt
      right_inv := fun b => by
        have hb : fixedBytesToNatLE b < 2 ^ (8 * 4) := fixedBytesToNatLE_lt b
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, natToFixedBytesLE_fixedBytesToNatLE] }
  let wordsEquiv (k : ℕ) : (Fin k → BitVec 32) ≃ FixedBytes (k * 4) :=
    (Equiv.arrowCongr (Equiv.refl (Fin k)) word32Equiv).trans
      (blocksEquiv (m := k) (k := 4)).symm
  let rawEquiv : FixedBytes 1024 ≃ ChaCha8RandRawStream :=
    (wordsEquiv 256).symm.trans (blocksEquiv (m := 16) (k := 16))
  (rawEquiv.trans chacha8RandPostProcessEquiv).trans
    (Equiv.prodCongr (wordsEquiv 8) (wordsEquiv 248))

/-- Uniform 16-block (1024-byte) ChaCha8 output induces uniform independent `(nextKey, outputChunk)`
under `chacha8RandPostProcessEquiv`. -/
theorem map_chacha8RandPostProcessEquiv_uniform :
    (PMF.uniformOfFintype ChaCha8RandRawStream).map chacha8RandPostProcessEquiv =
      (PMF.uniformOfFintype ChaCha8RandKey).bind fun nextKey =>
        (PMF.uniformOfFintype ChaCha8RandChunk).map (nextKey, ·) := by
  rw [PMF.uniformOfFintype_map_equiv chacha8RandPostProcessEquiv, PMF.uniformOfFintype_prod]

/-- Uniform 1024-byte raw ChaCha8 output induces uniform independent 32-byte `nextKey` and
992-byte `outputChunk` under `chacha8RandPostProcessBytesEquiv`. -/
theorem map_chacha8RandPostProcessBytesEquiv_uniform :
    (PMF.uniformOfFintype (FixedBytes 1024)).map chacha8RandPostProcessBytesEquiv =
      (PMF.uniformOfFintype (FixedBytes 32)).bind fun nextKey =>
        (PMF.uniformOfFintype (FixedBytes 992)).map (nextKey, ·) := by
  rw [PMF.uniformOfFintype_map_equiv chacha8RandPostProcessBytesEquiv, PMF.uniformOfFintype_prod]

/-- One refill iteration of `c2sp.org/chacha8rand` parameterized by an underlying 16-block ChaCha8
stream generator `rawStream : PRG.Generator ChaCha8RandKey ChaCha8RandRawStream`. -/
@[expose] def chacha8RandRefill
    (rawStream : Cslib.Crypto.PRG.Generator ChaCha8RandKey ChaCha8RandRawStream) :
    Cslib.Crypto.PRG.Generator ChaCha8RandKey (ChaCha8RandKey × ChaCha8RandChunk) :=
  ⟨fun key => chacha8RandPostProcessEquiv (rawStream key)⟩

/-- Applying `chacha8RandRefill rawStream` post-processes the raw 16-block ChaCha8 output. -/
@[simp, scoped grind =]
theorem chacha8RandRefill_apply
    (rawStream : Cslib.Crypto.PRG.Generator ChaCha8RandKey ChaCha8RandRawStream)
    (key : ChaCha8RandKey) :
    (chacha8RandRefill rawStream) key = chacha8RandPostProcessEquiv (rawStream key) := rfl

/-- Each `ChaCha8Rand` refill expands a 256-bit seed into an 8192-bit `(nextKey, outputChunk)`
pair (`2 ^ 256 < 2 ^ 8192`). -/
theorem isExpanding_chacha8RandRefill
    (rawStream : Cslib.Crypto.PRG.Generator ChaCha8RandKey ChaCha8RandRawStream) :
    (chacha8RandRefill rawStream).IsExpanding := by
  rw [Cslib.Crypto.PRG.Generator.IsExpanding, Fintype.card_prod]
  refine lt_mul_of_one_lt_right Fintype.card_pos ?_
  exact Fintype.one_lt_card_iff.mpr ⟨fun _ => 0#32, fun _ => 1#32, fun h => by
    have h0 := congrFun h 0
    revert h0
    decide⟩

/-- Single-iteration `ChaCha8Rand` distinguishing advantage equals the raw 16-block ChaCha8 stream
distinguishing advantage with zero loss. -/
theorem advantage_chacha8RandRefill_eq
    (rawStream : Cslib.Crypto.PRG.Generator ChaCha8RandKey ChaCha8RandRawStream)
    (D : Cslib.Crypto.PRG.Adversary (ChaCha8RandKey × ChaCha8RandChunk)) :
    (chacha8RandRefill rawStream).advantage D =
      rawStream.advantage (fun raw => D (chacha8RandPostProcessEquiv raw)) :=
  Cslib.Crypto.PRG.Generator.advantage_comp_equiv rawStream chacha8RandPostProcessEquiv D

/-- Byte-level single-iteration `ChaCha8Rand` distinguishing advantage equals the raw 1024-byte
ChaCha8 stream distinguishing advantage with zero loss. -/
theorem advantage_chacha8RandRefillBytes_eq
    (rawStream : Cslib.Crypto.PRG.Generator (FixedBytes 32) (FixedBytes 1024))
    (D : Cslib.Crypto.PRG.Adversary (FixedBytes 32 × FixedBytes 992)) :
    (Cslib.Crypto.PRG.Generator.mk
        (fun key => chacha8RandPostProcessBytesEquiv (rawStream key))).advantage D =
      rawStream.advantage (fun raw => D (chacha8RandPostProcessBytesEquiv raw)) :=
  Cslib.Crypto.PRG.Generator.advantage_comp_equiv rawStream chacha8RandPostProcessBytesEquiv D

/-- **`ChaCha8Rand` `t`-iteration forward security (backtracking resistance):** exposing the
compromised final 32-byte seed `k_t` and all `t` emitted 992-byte output chunks reduces directly
with zero post-processing loss to `t` single-key 16-block ChaCha8 stream distinguishing games. -/
theorem advantage_chacha8RandForward_le_sum
    (rawStream : Cslib.Crypto.PRG.Generator ChaCha8RandKey ChaCha8RandRawStream) (t : ℕ)
    (D : Cslib.Crypto.PRG.Adversary (ChaCha8RandKey × (Fin t → ChaCha8RandChunk))) :
    (forwardGenerator (chacha8RandRefill rawStream) t).advantage D ≤
      ∑ i : Fin t, rawStream.advantage (fun raw =>
        (PMF.uniformOfFintype (Fin t → ChaCha8RandChunk)).bind fun u =>
          D (forwardStepMap (chacha8RandRefill rawStream) i u
            (chacha8RandPostProcessEquiv raw))) := by
  refine (advantage_forwardGenerator_le_sum (chacha8RandRefill rawStream) t D).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact advantage_chacha8RandRefill_eq rawStream _

/-- **`ChaCha8Rand` `t`-iteration multi-block PRG security:** `t` emitted 992-byte output chunks
reduce to `t` single-key 16-block ChaCha8 stream distinguishing games. -/
theorem advantage_chacha8RandMultiBlock_le_sum
    (rawStream : Cslib.Crypto.PRG.Generator ChaCha8RandKey ChaCha8RandRawStream) (t : ℕ)
    (D : Cslib.Crypto.PRG.Adversary (Fin t → ChaCha8RandChunk)) :
    (multiBlockGenerator (chacha8RandRefill rawStream) t).advantage D ≤
      ∑ i : Fin t, rawStream.advantage (fun raw =>
        (PMF.uniformOfFintype (Fin t → ChaCha8RandChunk)).bind fun u =>
          D (forwardStepMap (chacha8RandRefill rawStream) i u
            (chacha8RandPostProcessEquiv raw)).2) := by
  rw [advantage_multiBlockGenerator_eq_forward]
  exact advantage_chacha8RandForward_le_sum rawStream t (fun p => D p.2)

end ChaCha8Rand

/-! ### Non-vacuity and concrete specification boundary witnesses -/

section Witnesses

/-- Concrete toy evaluation witness (`K = Bool`, `Out = Bool`, `t = 2`): verifies exact
`iterKeyErasure` state chaining and `forwardStepMap` splicing on `G b = (!b, b)`. -/
private example :
    let G : Bool → Bool × Bool := fun b => (!b, b)
    (iterKeyErasure G 2 true).1 = true ∧
    (iterKeyErasure G 2 true).2 0 = true ∧
    (iterKeyErasure G 2 true).2 1 = false ∧
    (forwardStepMap G (t := 2) ⟨1, by decide⟩ (fun _ => false) (true, true)).1 = true ∧
    (forwardStepMap G (t := 2) ⟨1, by decide⟩ (fun _ => false) (true, true)).2 0 = false ∧
    (forwardStepMap G (t := 2) ⟨1, by decide⟩ (fun _ => false) (true, true)).2 1 = true := by
  decide

/-- Concrete quantitative forward-security regime witness (`K = Bool`, `Out = Bool`, `t = 2`):
for `G b = (!b, b)` and `D (k, outs) = if k = outs 0 then U_Bool else pure false`, the forward
distinguishing advantage is `1 / 4 > 0` and equals the hybrid sum bound `1 / 4 + 0 = 1 / 4 < 1`
from `advantage_forwardGenerator_le_sum`. -/
private example :
    let G : Cslib.Crypto.PRG.Generator Bool (Bool × Bool) := ⟨fun b => (!b, b)⟩
    let D : Cslib.Crypto.PRG.Adversary (Bool × (Fin 2 → Bool)) :=
      fun p => if p.1 = p.2 0 then PMF.uniformOfFintype Bool else PMF.pure false
    (forwardGenerator G 2).advantage D = 1 / 4 ∧
      (∑ i : Fin 2, G.advantage (fun p =>
        (PMF.uniformOfFintype (Fin 2 → Bool)).bind fun u =>
          D (forwardStepMap G i u p))) = 1 / 4 := by
  intro G D
  have hsum (b : Bool) :
      (∑ x : Fin 2 → Bool,
          (if x 0 = b then PMF.uniformOfFintype Bool else PMF.pure false) true) = 1 := by
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp]
    cases b <;>
      simp [Fintype.sum_prod_type, PMF.uniformOfFintype_apply, ENNReal.inv_two_add_inv_two]
  have h0 : (forwardGenerator G 2).advantage D = 1 / 4 := by
    simp [G, D, Cslib.Crypto.PRG.Generator.advantage, Cslib.Crypto.PRG.Generator.realExperiment,
      Cslib.Crypto.PRG.Generator.idealExperiment, Cslib.Crypto.PRG.Generator.outputDist,
      PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Fintype.card_pi,
      ← Finset.mul_sum, hsum]
    norm_num
  have hs :
      (∑ i : Fin 2, G.advantage (fun p =>
        (PMF.uniformOfFintype (Fin 2 → Bool)).bind fun u =>
          D (forwardStepMap G i u p))) = 1 / 4 := by
    have hne : (4 : ENNReal) * 2⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
    simp [G, D, forwardStepMap, Cslib.Crypto.PRG.Generator.advantage,
      Cslib.Crypto.PRG.Generator.realExperiment, Cslib.Crypto.PRG.Generator.idealExperiment,
      Cslib.Crypto.PRG.Generator.outputDist, PMF.bind_apply, PMF.uniformOfFintype_apply,
      Fin.sum_univ_two, Fintype.sum_prod_type, Fintype.card_pi, ← Finset.mul_sum, hsum,
      ENNReal.toReal_mul, ENNReal.toReal_add hne hne]
    norm_num
  exact ⟨h0, hs⟩

/-- Concrete `c2sp.org/chacha8rand` interleaving and split boundary check: verifies exact word
positions for blocks `0..3` and that words `14` and `15` of blocks `12..15` occupy flat words
`248..255` (the 32-byte `next_input`). -/
private example :
    (chacha8RandInterleaveIndexEquiv (0, 0)).val = 0 ∧
    (chacha8RandInterleaveIndexEquiv (1, 0)).val = 1 ∧
    (chacha8RandInterleaveIndexEquiv (0, 1)).val = 4 ∧
    (chacha8RandInterleaveIndexEquiv (12, 14)).val = 248 ∧
    (chacha8RandInterleaveIndexEquiv (15, 15)).val = 255 ∧
    chacha8RandOffset 0 0 = 0x61707865#32 ∧
    chacha8RandOffset 15 12 = 15#32 ∧
    (chacha8RandPostProcessEquiv (fun blk pos =>
      if blk = 12 ∧ pos = 14 then 0x12345678#32 else 0#32)).1 0 = 0x12345678#32 ∧
    (chacha8RandPostProcessEquiv (fun blk pos =>
      if blk = 0 ∧ pos = 0 then 0x61707865#32 else 0#32)).2 0 = 0#32 := by
  decide

/-- Concrete bit-list `wordIterKeyErasure` witness showing `n + t * outLen` output length and
key-erasure chaining (`t = 3`, `keyLen = 2`, `outLen = 1`). -/
private example :
    let step : List Bool → List Bool := fun k => k.map (!·) ++ [k.headD false]
    wordIterKeyErasure step 2 3 [true, false] = [false, true, true, false, true] ∧
    (wordIterKeyErasure step 2 3 [true, false]).length = 2 + 3 * 1 := by
  decide

/-- Concrete byte-level `chacha8RandPostProcessBytesEquiv` boundary check: verifies little-endian
constant subtraction on bytes `0..3` (`0x61707865` = `[0x65, 0x78, 0x70, 0x61]`) and that bytes
`824..827` (block 12, word 14) map into `nextKey` bytes `0..3`. -/
private example :
    let raw1 : FixedBytes 1024 := fun idx =>
      match idx.val with
      | 0 => 0x65 | 1 => 0x78 | 2 => 0x70 | 3 => 0x61
      | 824 => 0x78 | 825 => 0x56 | 826 => 0x34 | 827 => 0x12
      | _ => 0
    (chacha8RandPostProcessBytesEquiv raw1).2 0 = 0 ∧
    (chacha8RandPostProcessBytesEquiv raw1).2 1 = 0 ∧
    (chacha8RandPostProcessBytesEquiv raw1).2 2 = 0 ∧
    (chacha8RandPostProcessBytesEquiv raw1).2 3 = 0 ∧
    (chacha8RandPostProcessBytesEquiv raw1).1 0 = 0x78 ∧
    (chacha8RandPostProcessBytesEquiv raw1).1 1 = 0x56 ∧
    (chacha8RandPostProcessBytesEquiv raw1).1 2 = 0x34 ∧
    (chacha8RandPostProcessBytesEquiv raw1).1 3 = 0x12 := by
  decide

private structure TestChaChaState where
  w0 : BitVec 32
  w1 : BitVec 32
  w2 : BitVec 32
  w3 : BitVec 32
  w4 : BitVec 32
  w5 : BitVec 32
  w6 : BitVec 32
  w7 : BitVec 32
  w8 : BitVec 32
  w9 : BitVec 32
  w10 : BitVec 32
  w11 : BitVec 32
  w12 : BitVec 32
  w13 : BitVec 32
  w14 : BitVec 32
  w15 : BitVec 32

private def testChaChaQR (a b c d : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := a + b
  let d := (d ^^^ a).rotateLeft 16
  let c := c + d
  let b := (b ^^^ c).rotateLeft 12
  let a := a + b
  let d := (d ^^^ a).rotateLeft 8
  let c := c + d
  let b := (b ^^^ c).rotateLeft 7
  (a, b, c, d)

private def testChaChaDoubleRound (s : TestChaChaState) : TestChaChaState :=
  let (w0, w4, w8, w12) := testChaChaQR s.w0 s.w4 s.w8 s.w12
  let (w1, w5, w9, w13) := testChaChaQR s.w1 s.w5 s.w9 s.w13
  let (w2, w6, w10, w14) := testChaChaQR s.w2 s.w6 s.w10 s.w14
  let (w3, w7, w11, w15) := testChaChaQR s.w3 s.w7 s.w11 s.w15
  let (w0, w5, w10, w15) := testChaChaQR w0 w5 w10 w15
  let (w1, w6, w11, w12) := testChaChaQR w1 w6 w11 w12
  let (w2, w7, w8, w13) := testChaChaQR w2 w7 w8 w13
  let (w3, w4, w9, w14) := testChaChaQR w3 w4 w9 w14
  ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩

private def testChaCha8RawBlock (key : ChaCha8RandKey) (blk : Fin 16) : Fin 16 → BitVec 32 :=
  let init := chacha8InitState key blk
  let s0 : TestChaChaState :=
    ⟨init 0, init 1, init 2, init 3, init 4, init 5, init 6, init 7,
     init 8, init 9, init 10, init 11, init 12, init 13, init 14, init 15⟩
  let s := testChaChaDoubleRound (testChaChaDoubleRound
    (testChaChaDoubleRound (testChaChaDoubleRound s0)))
  fun pos =>
    (match pos.val with
      | 0 => s.w0 | 1 => s.w1 | 2 => s.w2 | 3 => s.w3
      | 4 => s.w4 | 5 => s.w5 | 6 => s.w6 | 7 => s.w7
      | 8 => s.w8 | 9 => s.w9 | 10 => s.w10 | 11 => s.w11
      | 12 => s.w12 | 13 => s.w13 | 14 => s.w14 | _ => s.w15) + init pos

/-- End-to-end official `c2sp.org/chacha8rand` test-vector check ([C2SPChaCha8Rand], Sample output,
lines 59–93) for ASCII seed `"ABCDEFGHIJKLMNOPQRSTUVWXYZ123456"`: verifies chunk 0 words `0..1`
(stream-order hex bytes `a516463d 06b673b7`, line 62; little-endian `BitVec 32` words
`0x3d4616a5#32`, `0xb773b606#32`) and post-key-erasure chunk 1 words `0..1` (stream-order hex bytes
`87045ee0 72df415f`, line 93; little-endian `BitVec 32` words `0xe05e0487#32`, `0x5f41df72#32`)
through `iterKeyErasure` and `chacha8RandRefill`. -/
private example :
    let key0 : ChaCha8RandKey := fun i =>
      match i.val with
      | 0 => 0x44434241#32 | 1 => 0x48474645#32 | 2 => 0x4c4b4a49#32 | 3 => 0x504f4e4d#32
      | 4 => 0x54535251#32 | 5 => 0x58575655#32 | 6 => 0x32315a59#32 | _ => 0x36353433#32
    let step := chacha8RandRefill ⟨testChaCha8RawBlock⟩
    let res := iterKeyErasure step 2 key0
    res.2 0 0 = 0x3d4616a5#32 ∧
    res.2 0 1 = 0xb773b606#32 ∧
    res.2 1 0 = 0xe05e0487#32 ∧
    res.2 1 1 = 0x5f41df72#32 := by
  let key0 : ChaCha8RandKey := fun i =>
    match i.val with
    | 0 => 0x44434241#32 | 1 => 0x48474645#32 | 2 => 0x4c4b4a49#32 | 3 => 0x504f4e4d#32
    | 4 => 0x54535251#32 | 5 => 0x58575655#32 | 6 => 0x32315a59#32 | _ => 0x36353433#32
  let key1 : ChaCha8RandKey := fun i =>
    match i.val with
    | 0 => 2886604094#32 | 1 => 1328835400#32 | 2 => 1386766609#32 | 3 => 1956263373#32
    | 4 => 1331203186#32 | 5 => 3742391708#32 | 6 => 300560886#32 | _ => 2861172248#32
  have hk1 : (chacha8RandRefill ⟨testChaCha8RawBlock⟩ key0).1 = key1 := by
    funext i
    fin_cases i <;> decide
  refine ⟨by decide, by decide, ?_, ?_⟩
  · change (iterKeyErasure (chacha8RandRefill ⟨testChaCha8RawBlock⟩) 2 key0).2 (Fin.succ 0) 0 = _
    rw [iterKeyErasure_snd_succ_succ, iterKeyErasure_snd_succ_zero, hk1]
    decide
  · change (iterKeyErasure (chacha8RandRefill ⟨testChaCha8RawBlock⟩) 2 key0).2 (Fin.succ 0) 1 = _
    rw [iterKeyErasure_snd_succ_succ, iterKeyErasure_snd_succ_zero, hk1]
    decide

end Witnesses

end Cslib.Crypto.Protocols.PRG
