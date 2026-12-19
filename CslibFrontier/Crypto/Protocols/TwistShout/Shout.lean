/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.RbrKnowledge.Basic
public import CslibFrontier.Crypto.Protocols.TwistShout.OneHot
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Computability.Interactive.ProverOracle
import CslibFrontier.Computability.Interactive.RbrKnowledge
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.FieldTheory.Finite.Basic -- shake: keep
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Shout Read-Only Lookup Polynomial IOP (`TwistShout.Shout`)

This module is an original formalization of a **`d`-dimensional Shout read-only lookup /
batch-evaluation PIOP** motivated by Setty, Thaler, and Zhu ([SettyThalerZhu2025], IACR ePrint
2025/105; ePrint PDF not inspected locally, not a primary-source checked `register_result` claim —
see `https://github.com/cslib-community/cslib-frontier/issues/18396`), built directly over
`Cslib.Interactive.Sumcheck`, `Cslib.Interactive.Verifier.RbrKnowledgeSound`,
`Cslib.Interactive.withProverOracle`, and `CslibFrontier.Crypto.Protocols.TwistShout.OneHot`.

## Protocol overview

For a finite field `F`, tensor dimension `d`, chunk bit-width `c` (chunk size `2^c`, total table
size `K = 2^(d * c)`), and cycle bit-width `t` (`T = 2^t` lookups), a public lookup statement
`inst : ShoutInstance F d c t` specifies a public lookup table `inst.table : AddrIdx d c → F` and
claimed lookup outputs `inst.rv : CycleIdx t → F`. A witness address sequence
`addr : CycleIdx t → AddrIdx d c` satisfies `inst.Valid addr` iff `inst.rv j = inst.table (addr j)`
for every cycle `j ∈ {0, 1}^t`.

The Shout PIOP (`shoutPIOP`) proceeds in three components:
0. **Chunk multilinear oracles**: the prover sends `d` chunk indicator tables
   `chunks : ChunkTable F d c t` behind `chunkMleOracleInterface F d c t` (honestly
   `honestChunkTable addr`), restricting verifier access to multilinear evaluation queries.
1. **Batched one-hot check (`oneHotCheckCore`)**: checks Booleanity and Hamming-weight-1 of all `d`
   chunk tables with combined RBR error `(5 * c + 5 * t + 2) / |F|`, certifying `AllChunksOneHot`
   whenever `2 ^ c ≤ ringChar F`.
2. **4-stage read-checking and tensor virtualization (`shoutReadCore`)**: cycle zero-check
   (`t / |F|`), `d * c`-round degree-2 read sumcheck (`2 * (d * c) / |F|`), zero-error
   virtualization split handling `T̃(rK) = 0`, and `t`-round degree-(d+1) virtualization sumcheck
   (`(d + 1) * t / |F|`).
3. **Final oracle check**: verifier makes `3 * d` evaluation queries to
   `chunkMleOracleInterface F d c t` (at the Booleanity, Hamming, and virtualization points) and
   checks all three algebraic targets.

## Scope and model boundary

* **Ideal polynomial-oracle model**: prover chunk tables are accessed through the ideal multilinear
  oracle `chunkMleOracleInterface F d c t` (`3 * d` evaluation queries), giving straight-line
  transcript extraction; cryptographic polynomial commitment compilation is outside this module.
* **Algebraic semantics, no runtime claim**: `T̃` and `rṽ` are evaluated directly via
  `noncomputable` `multilinearExtension` without formalizing sublinear prover or verifier runtime.
* **No ZK or Fiat–Shamir**: models the plain-model public-coin PIOP without zero-knowledge
  blinding or ROM/Fiat–Shamir transformation.
* **Source scope**: motivated by `[SettyThalerZhu2025]` and tracked in
  `https://github.com/cslib-community/cslib-frontier/issues/18396`; the ePrint PDF was gated by an
  anti-bot challenge and not inspected locally, so no `register_result` claim is made.

## Main definitions

* `ShoutInstance`, `ShoutInstance.Valid`, `ShoutReadConsistent`: read-only lookup statement,
  validity relation, and tensor-address read-consistency invariant.
* `ShoutVirtParam`, `shoutReadSpec`, `ShoutReadEnd`, `shoutReadTarget`,
  `shoutReadCoreVerifier`, `shoutReadCore`, `shoutReadCoreRbrError`: 4-stage read-checking and
  tensor virtualization core reduction.
* `shoutBodySpec`, `shoutSpec`, `ShoutBodyEnd`, `shoutVerifier`, `shoutPIOP`, `shoutExtractor`,
  `shoutRbrError` (with `shoutPIOP_verifier_eq`): end-to-end `d`-dimensional Shout PIOP,
  witness-independent verifier, straight-line extractor, and per-challenge soundness profile.

## Main results

* `shoutReadConsistent_honestChunkTable`, `shout_valid_of_invariants`, `shout_exists_valid_iff`:
  algebraic equivalence between valid lookup witnesses and one-hot read-consistent chunk tables.
* `shoutReadCore_verifier_eq`, `sum_shoutReadCoreRbrError`, `shoutReadCore_complete`,
  `shoutReadCore_rbrSound`: witness independence, completeness, and `(2 * (d * c) + (d + 2) * t) /
  |F|` round-by-round soundness of `shoutReadCore`.
* `sum_shoutRbrError`, `shoutPIOP_complete`, `shoutPIOP_rbrKnowledgeSound`,
  `shoutPIOP_knowledgeSound`, `shoutPIOP_knowledgeSound_le`, `shoutPIOP_rbrSound`,
  `shoutPIOP_sound_le`: perfect completeness, straight-line round-by-round knowledge soundness,
  and real-valued soundness bound `(2 * (d * c) + 5 * c + (d + 7) * t + 2 : ℝ) / Fintype.card F`
  whenever `2 ^ c ≤ ringChar F`.

## References

* S. Setty, J. Thaler, and M. Zhu, *Twist and Shout: Faster memory checking arguments via one-hot
  addressing and increments* ([SettyThalerZhu2025], IACR ePrint 2025/105).
-/

public section

namespace Cslib.Crypto.Protocols.TwistShout

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Shout Lookup Statement and Algebraic Equivalence -/

section ShoutAlgebra

/-- A public Shout read-only lookup statement over `F`: a table of size `2^(d*c)` and a vector of
`2^t` claimed lookup outputs. -/
structure ShoutInstance (F : Type) (d c t : ℕ) where
  /-- Read-only lookup table `T : {0, 1}^(d*c) → F`. -/
  table : AddrIdx d c → F
  /-- Claimed lookup outputs `rv : {0, 1}^t → F`. -/
  rv : CycleIdx t → F

variable {F : Type} {d c t : ℕ}

/-- Lookup validity relation: witness address sequence `addr` realizes every claimed read value
`inst.rv j = inst.table (addr j)`. -/
@[expose] def ShoutInstance.Valid (inst : ShoutInstance F d c t)
    (addr : CycleIdx t → AddrIdx d c) : Prop :=
  ∀ j : CycleIdx t, inst.rv j = inst.table (addr j)

/-- Read-consistency algebraic invariant for `d`-chunk tables: at every cycle `j`, the claimed read
value equals the inner product of the virtual tensor indicator `tensorAddr chunks · j` with
`inst.table`. -/
@[expose] def ShoutReadConsistent [CommSemiring F] (inst : ShoutInstance F d c t)
    (chunks : ChunkTable F d c t) : Prop :=
  ∀ j : CycleIdx t, inst.rv j = ∑ k : AddrIdx d c, tensorAddr chunks k j * inst.table k

/-- Honest chunk tables for a valid lookup witness satisfy `ShoutReadConsistent`. -/
theorem shoutReadConsistent_honestChunkTable [CommSemiring F] {inst : ShoutInstance F d c t}
    {addr : CycleIdx t → AddrIdx d c} (hval : inst.Valid addr) :
    ShoutReadConsistent inst (honestChunkTable addr) := by
  intro j
  rw [hval j]
  symm
  simpa only [tensorAddr_honestChunkTable] using
    IsOneHot.sum_mul ⟨Pi.single_eq_same (M := fun _ => F) (addr j) (1 : F),
      fun _ hne => Pi.single_eq_of_ne (M := fun _ => F) hne (1 : F)⟩ inst.table

/-- **Shout algebraic soundness**: any one-hot `d`-chunk table satisfying `ShoutReadConsistent`
yields a valid lookup witness via `extractTensorAddr`. -/
theorem shout_valid_of_invariants [CommSemiring F] [Nontrivial F] {inst : ShoutInstance F d c t}
    {chunks : ChunkTable F d c t} (hone : AllChunksOneHot chunks)
    (hread : ShoutReadConsistent inst chunks) :
    inst.Valid (extractTensorAddr chunks) := by
  intro j
  rw [hread j, sum_tensorAddr_mul hone j inst.table]

/-- Existence of a valid lookup address sequence is equivalent to existence of one-hot
read-consistent `d`-chunk indicator tables. -/
theorem shout_exists_valid_iff [CommSemiring F] [Nontrivial F] (inst : ShoutInstance F d c t) :
    (∃ addr, inst.Valid addr) ↔
      ∃ chunks : ChunkTable F d c t, AllChunksOneHot chunks ∧ ShoutReadConsistent inst chunks := by
  constructor
  · rintro ⟨addr, hval⟩
    exact ⟨honestChunkTable addr, allChunksOneHot_honestChunkTable addr,
      shoutReadConsistent_honestChunkTable hval⟩
  · rintro ⟨chunks, hone, hread⟩
    exact ⟨extractTensorAddr chunks, shout_valid_of_invariants hone hread⟩

end ShoutAlgebra

/-! ### Section 2: 4-Stage Shout Read-Checking and Virtualization Core (`shoutReadCore`) -/

section ShoutReadCore

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d c t : ℕ}

private structure ShoutReadParam (F : Type) (d c t : ℕ) where
  inst : ShoutInstance F d c t
  cyclePoint : Fin t → F

/-- Parameters carried into the Shout tensor virtualization sumcheck: the cycle point `rJ` and
read-sumcheck address point `rK`. -/
structure ShoutVirtParam (F : Type) (d c t : ℕ) where
  /-- Random cycle challenge `rJ ∈ F^t`. -/
  cyclePoint : Fin t → F
  /-- Random address challenge `rK ∈ F^(d*c)`. -/
  addrPoint : Fin (d * c) → F

private abbrev shoutCycleSpec (F : Type) (t : ℕ) : Spec := [.verifier (Fin t → F)]

private abbrev shoutVirtSplitSpec (F : Type) : Spec := [.prover F (OracleInterface.full F)]

/-- Complete round specification of `shoutReadCore`: cycle challenge, `d*c`-round read sumcheck,
virtualization split, and `t`-round tensor virtualization sumcheck. -/
abbrev shoutReadSpec (F : Type) [Semiring F] (d c t : ℕ) : Spec :=
  ([.verifier (Fin t → F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) (d * c)) ++
    ([.prover F (OracleInterface.full F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) t)

private abbrev ShoutReadStart (F : Type) (d c t : ℕ) : Type :=
  Σ _ : ShoutReadParam F d c t, Sumcheck.Claim F 0

private abbrev ShoutReadMid (F : Type) (d c t : ℕ) : Type :=
  Σ _ : ShoutReadParam F d c t, Sumcheck.Claim F (d * c)

private abbrev ShoutVirtStart (F : Type) (d c t : ℕ) : Type :=
  Σ _ : ShoutVirtParam F d c t, Sumcheck.Claim F 0

/-- Output statement of `shoutReadCore`: virtualization parameters and final sumcheck claim at
`rJ' : Fin t → F`. -/
abbrev ShoutReadEnd (F : Type) (d c t : ℕ) : Type :=
  Σ _ : ShoutVirtParam F d c t, Sumcheck.Claim F t

private noncomputable def shoutReadPoly (chunks : ChunkTable F d c t)
    (param : ShoutReadParam F d c t) : MvPolynomial (Fin (d * c)) F :=
  multilinearExtension (fun k => param.inst.table (block k)) *
    multilinearExtension (fun k =>
      eval param.cyclePoint (multilinearExtension fun j => tensorAddr chunks (block k) j))

private noncomputable def shoutVirtPoly (chunks : ChunkTable F d c t)
    (param : ShoutVirtParam F d c t) : MvPolynomial (Fin t) F :=
  eqPoly param.cyclePoint *
    ∏ i : Fin d, multilinearExtension fun j =>
      eval (block param.addrPoint i) (multilinearExtension fun ki => chunks i ki j)

/-- Final evaluation target of `shoutReadCore` in terms of the `d` chunk MLE evaluations at
`(block param.addrPoint i, claim.challenges)`. -/
@[expose] noncomputable def shoutReadTarget (chunks : ChunkTable F d c t)
    (out : ShoutReadEnd F d c t) : Prop :=
  let ⟨param, claim⟩ := out
  eval claim.challenges (eqPoly param.cyclePoint) *
    ∏ i : Fin d, eval (Fin.append (block param.addrPoint i) claim.challenges)
      (multilinearExtension fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) =
    claim.value

omit [Fintype F] [DecidableEq F] in
private lemma degreeOf_shoutReadPoly_le (chunks : ChunkTable F d c t)
    (param : ShoutReadParam F d c t) (v : Fin (d * c)) :
    (shoutReadPoly chunks param).degreeOf v ≤ 2 := by
  have hT := degreeOf_multilinearExtension_le_one (fun k => param.inst.table (block k)) v
  have hRa := degreeOf_multilinearExtension_le_one
    (fun k => eval param.cyclePoint
      (multilinearExtension fun j => tensorAddr chunks (block k) j)) v
  exact (degreeOf_mul_le v _ _).trans (by omega)

omit [Fintype F] [DecidableEq F] in
private lemma degreeOf_shoutVirtPoly_le (chunks : ChunkTable F d c t)
    (param : ShoutVirtParam F d c t) (v : Fin t) :
    (shoutVirtPoly chunks param).degreeOf v ≤ d + 1 := by
  have heq := degreeOf_eqPoly_le_one param.cyclePoint v
  have hprod : (∏ i : Fin d, multilinearExtension fun j =>
      eval (block param.addrPoint i) (multilinearExtension fun ki => chunks i ki j)).degreeOf
        v ≤ d := by
    refine (MvPolynomial.degreeOf_prod_le v _ _).trans ?_
    calc ∑ i : Fin d, (multilinearExtension fun j =>
            eval (block param.addrPoint i)
              (multilinearExtension fun ki => chunks i ki j)).degreeOf v
        ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ => degreeOf_multilinearExtension_le_one _ v
      _ = d := by simp
  exact (degreeOf_mul_le v _ _).trans (by omega)

omit [Fintype F] [DecidableEq F] in
private lemma partialSum_shoutReadPoly_zero (chunks : ChunkTable F d c t)
    (param : ShoutReadParam F d c t) (r0 : Fin 0 → F) :
    Sumcheck.partialSum (shoutReadPoly chunks param) r0 =
      eval param.cyclePoint (multilinearExtension fun j =>
        ∑ k : AddrIdx d c, tensorAddr chunks k j * param.inst.table k) := by
  rw [Subsingleton.elim r0 Fin.elim0, Sumcheck.partialSum_zero_eq_sum,
    eval_multilinearExtension_eq_sum_eqPoly]
  simp only [shoutReadPoly, map_mul, eval_multilinearExtension]
  rw [← (blocksEquiv (α := Bool) (m := d) (k := c)).symm.sum_comp]
  simp only [block_blocksEquiv_symm, eval_multilinearExtension_eq_sum_eqPoly, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

omit [Fintype F] [DecidableEq F] in
private lemma partialSum_shoutVirtPoly_zero (chunks : ChunkTable F d c t)
    (param : ShoutVirtParam F d c t) (r0 : Fin 0 → F) :
    Sumcheck.partialSum (shoutVirtPoly chunks param) r0 =
      eval (Fin.append param.addrPoint param.cyclePoint)
        (multilinearExtension fun z : BitString (d * c + t) =>
          tensorAddr chunks (block (fstBits z)) (sndBits z)) := by
  rw [Subsingleton.elim r0 Fin.elim0, Sumcheck.partialSum_zero_eq_sum]
  have hpt : param.addrPoint = blocksEquiv.symm (block param.addrPoint) :=
    (blocksEquiv_symm_block param.addrPoint).symm
  rw [hpt, eval_mle_tensorAddr_eq_sum_cycle]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [shoutVirtPoly, map_mul, map_prod, eval_multilinearExtension]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_multilinearExtension_curry_left, eval_multilinearExtension]
  simp only [fstBits_append, sndBits_append]

omit [Fintype F] [DecidableEq F] in
private lemma eval_shoutVirtPoly_eq (chunks : ChunkTable F d c t)
    (param : ShoutVirtParam F d c t) (rJ' : Fin t → F) :
    eval rJ' (shoutVirtPoly chunks param) =
      eval rJ' (eqPoly param.cyclePoint) *
        ∏ i : Fin d, eval (Fin.append (block param.addrPoint i) rJ')
          (multilinearExtension fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) := by
  simp only [shoutVirtPoly, map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_multilinearExtension_curry_left]
  simp only [fstBits_append, sndBits_append]

private noncomputable def shoutCycleStep (F : Type) [Field F] [Fintype F] (d c t : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (shoutCycleSpec F t)
      (ShoutInstance F d c t) Unit (ShoutReadStart F d c t) Unit where
  prover inst _ :=
    pure (show (Fin t → F) → ProbOracleComp OracleSpec.empty (ShoutReadStart F d c t × Unit) from
      fun rJ => pure (⟨⟨inst, rJ⟩, ⟨Fin.elim0, eval rJ (multilinearExtension inst.rv)⟩⟩, ()))
  verifier :=
    { samplers := (ProbComp.uniform (Fin t → F), ())
      decide := fun inst ⟨rJ, _⟩ =>
        pure (some ⟨⟨inst, rJ⟩, ⟨Fin.elim0, eval rJ (multilinearExtension inst.rv)⟩⟩) }

omit [DecidableEq F] in
private theorem shoutCycleStep_complete (chunks : ChunkTable F d c t) :
    (shoutCycleStep F d c t).Complete World.plain
      (fun inst _ => ShoutReadConsistent inst chunks)
      (fun x _ => x.2 ∈ language (Sumcheck.rel (shoutReadPoly chunks x.1) 0)) 0 := by
  intro inst _ hread
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [shoutCycleStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun rJ => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ⟨rfl, ⟨(), ?_⟩⟩
  change Sumcheck.partialSum (shoutReadPoly chunks ⟨inst, rJ⟩) Fin.elim0 =
    eval rJ (multilinearExtension inst.rv)
  rw [partialSum_shoutReadPoly_zero]
  congr 2
  funext j
  exact (hread j).symm

omit [DecidableEq F] in
private theorem shoutCycleStep_rbrSound (chunks : ChunkTable F d c t) :
    (shoutCycleStep F d c t).verifier.RbrSound
      {inst | ShoutReadConsistent inst chunks}
      {x | x.2 ∈ language (Sumcheck.rel (shoutReadPoly chunks x.1) 0)}
      ((t : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun inst p => match p with
    | none => ShoutReadConsistent inst chunks
    | some (rJ, _) =>
        Sumcheck.partialSum (shoutReadPoly chunks ⟨inst, rJ⟩) Fin.elim0 =
          eval rJ (multilinearExtension inst.rv),
    fun _ hnr h => hnr h, fun inst => ⟨fun hnr => ?_, fun rJ hS ⟨y, hy, hout⟩ => ?_⟩⟩
  · let diff : CycleIdx t → F :=
      fun j => (∑ k : AddrIdx d c, tensorAddr chunks k j * inst.table k) - inst.rv j
    have hne : multilinearExtension diff ≠ 0 := by
      intro h0
      apply hnr
      intro j
      exact (sub_eq_zero.mp ((multilinearExtension_eq_zero_iff diff).mp h0 j)).symm
    have hset : {rJ : Fin t → F |
          Sumcheck.partialSum (shoutReadPoly chunks ⟨inst, rJ⟩) Fin.elim0 =
            eval rJ (multilinearExtension inst.rv)} =
        {rJ | eval rJ (multilinearExtension diff) = 0} := by
      ext rJ
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, partialSum_shoutReadPoly_zero, ← sub_eq_zero]
      have hsub : eval rJ (multilinearExtension diff) =
          eval rJ (multilinearExtension fun j =>
            ∑ k : AddrIdx d c, tensorAddr chunks k j * inst.table k) -
          eval rJ (multilinearExtension inst.rv) := by
        simp only [diff, eval_multilinearExtension_eq_sum_eqPoly, sub_mul, Finset.sum_sub_distrib]
      rw [hsub]
    rw [hset]
    exact Sumcheck.toOuterMeasure_eval_eq_zero_le hne
      ((totalDegree_multilinearExtension_le _).trans_eq (Fintype.card_fin t))
  · obtain rfl := Option.some.inj hout
    obtain ⟨_, hrel⟩ := hy
    exact hS hrel

private noncomputable abbrev shoutVirtSplitAccepts (x : ShoutReadMid F d c t) (vRa : F) : Prop :=
  let ⟨param, claim⟩ := x
  claim.value =
    eval claim.challenges (multilinearExtension fun k => param.inst.table (block k)) * vRa

private noncomputable def shoutVirtSplitVerifier (F : Type) [Field F] [DecidableEq F]
    (d c t : ℕ) :
    Verifier OracleSpec.empty (shoutVirtSplitSpec F)
      (ShoutReadMid F d c t) (ShoutVirtStart F d c t) where
  samplers := ()
  decide := fun x _ => do
    let vRa ← OracleComp.query
      (spec := OracleSpec.empty ⊕ₒ msgSpec (shoutVirtSplitSpec F)) (.inr (.inl ()))
    return if shoutVirtSplitAccepts x vRa
      then some ⟨⟨x.1.cyclePoint, x.2.challenges⟩, ⟨Fin.elim0, vRa⟩⟩
      else none

private noncomputable def shoutVirtSplitStep (chunks : ChunkTable F d c t) :
    Reduction OracleSpec.empty OracleSpec.empty (shoutVirtSplitSpec F)
      (ShoutReadMid F d c t) Unit (ShoutVirtStart F d c t) Unit where
  prover x _ :=
    let ⟨param, claim⟩ := x
    let vRa := eval (Fin.append claim.challenges param.cyclePoint)
      (multilinearExtension fun z : BitString (d * c + t) =>
        tensorAddr chunks (block (fstBits z)) (sndBits z))
    pure (show ProbOracleComp OracleSpec.empty (F × (ShoutVirtStart F d c t × Unit)) from
      pure (vRa, (⟨⟨param.cyclePoint, claim.challenges⟩, ⟨Fin.elim0, vRa⟩⟩, ())))
  verifier := shoutVirtSplitVerifier F d c t

omit [Fintype F] [DecidableEq F] in
private lemma eval_shoutReadPoly_eq (chunks : ChunkTable F d c t)
    (param : ShoutReadParam F d c t) (rK : Fin (d * c) → F) :
    eval rK (shoutReadPoly chunks param) =
      eval rK (multilinearExtension fun k => param.inst.table (block k)) *
        eval (Fin.append rK param.cyclePoint)
          (multilinearExtension fun z : BitString (d * c + t) =>
            tensorAddr chunks (block (fstBits z)) (sndBits z)) := by
  simp only [shoutReadPoly, map_mul]
  congr 1
  rw [eval_multilinearExtension_curry_right]
  simp only [fstBits_append, sndBits_append]

omit [Fintype F] in
private theorem shoutVirtSplitStep_complete (chunks : ChunkTable F d c t) :
    (shoutVirtSplitStep chunks).Complete World.plain
      (fun x _ => x.2 ∈ language (Sumcheck.rel (shoutReadPoly chunks x.1) (d * c)))
      (fun y _ => y.2 ∈ language (Sumcheck.rel (shoutVirtPoly chunks y.1) 0)) 0 := by
  rintro ⟨param, claim⟩ _ ⟨_, hrel⟩
  rw [Sumcheck.rel, Sumcheck.partialSum_self, eval_shoutReadPoly_eq] at hrel
  let vRa := eval (Fin.append claim.challenges param.cyclePoint)
    (multilinearExtension fun z : BitString (d * c + t) =>
      tensorAddr chunks (block (fstBits z)) (sndBits z))
  have hacc : shoutVirtSplitAccepts ⟨param, claim⟩ vRa := hrel.symm
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [shoutVirtSplitStep, shoutVirtSplitVerifier, runStrategy, plainLaw_bind,
    plainLaw_pure, PMF.pure_bind]
  refine le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨ite_eq_left hacc, ⟨(), ?_⟩⟩
  exact partialSum_shoutVirtPoly_zero chunks ⟨param.cyclePoint, claim.challenges⟩ Fin.elim0

omit [Fintype F] in
private theorem shoutVirtSplitStep_rbrSound (chunks : ChunkTable F d c t) :
    (shoutVirtSplitVerifier F d c t).RbrSound
      {x | x.2 ∈ language (Sumcheck.rel (shoutReadPoly chunks x.1) (d * c))}
      {y | y.2 ∈ language (Sumcheck.rel (shoutVirtPoly chunks y.1) 0)} () := by
  refine ⟨fun x _ => x.2 ∈ language (Sumcheck.rel (shoutReadPoly chunks x.1) (d * c)),
    fun _ hx h => hx h, fun x => ⟨fun hS _ h => hS h, fun vRa hS ⟨y, ⟨_, hy⟩, hout⟩ => ?_⟩⟩
  rcases x with ⟨param, claim⟩
  change (if shoutVirtSplitAccepts ⟨param, claim⟩ vRa
      then some ⟨⟨param.cyclePoint, claim.challenges⟩, ⟨Fin.elim0, vRa⟩⟩ else none) = some y
    at hout
  split_ifs at hout with hacc
  obtain rfl := Option.some.inj hout
  rw [Sumcheck.rel, partialSum_shoutVirtPoly_zero] at hy
  apply hS
  refine ⟨(), ?_⟩
  rw [Sumcheck.rel, Sumcheck.partialSum_self, eval_shoutReadPoly_eq, hy]
  exact hacc.symm

/-- Witness-independent verifier for `shoutReadCore`. -/
noncomputable def shoutReadCoreVerifier (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (d c t : ℕ) :
    Verifier OracleSpec.empty (shoutReadSpec F d c t)
      (ShoutInstance F d c t) (ShoutReadEnd F d c t) :=
  ((shoutCycleStep F d c t).verifier.append
    (Sumcheck.bundleVerifier F (ShoutReadParam F d c t) 2 (d * c))).append
    ((shoutVirtSplitVerifier F d c t).append
      (Sumcheck.bundleVerifier F (ShoutVirtParam F d c t) (d + 1) t))

/-- 4-stage Shout read-checking and tensor virtualization reduction. -/
noncomputable def shoutReadCore (chunks : ChunkTable F d c t) :
    Reduction OracleSpec.empty OracleSpec.empty (shoutReadSpec F d c t)
      (ShoutInstance F d c t) Unit (ShoutReadEnd F d c t) Unit :=
  ((shoutCycleStep F d c t).append (Sumcheck.bundleRounds 2 (shoutReadPoly chunks) (d * c))).append
    ((shoutVirtSplitStep chunks).append (Sumcheck.bundleRounds (d + 1) (shoutVirtPoly chunks) t))

/-- The verifier of `shoutReadCore chunks` is identically `shoutReadCoreVerifier F d c t`. -/
theorem shoutReadCore_verifier_eq (chunks : ChunkTable F d c t) :
    (shoutReadCore chunks).verifier = shoutReadCoreVerifier F d c t := by
  simp only [shoutReadCore, shoutReadCoreVerifier, Reduction.append, shoutVirtSplitStep,
    Sumcheck.bundleRounds_verifier]

/-- Per-challenge round-by-round soundness error profile of `shoutReadCore`. -/
noncomputable def shoutReadCoreRbrError (F : Type) [Field F] [Fintype F]
    (d c t : ℕ) : PerChallenge (fun _ => ℝ≥0∞) (shoutReadSpec F d c t) :=
  PerChallenge.append _ _
    (PerChallenge.append _ _
      ((t : ℝ≥0∞) / Fintype.card F, ())
      (PerChallenge.iterate (fun _ => ((2 : ℝ≥0∞) / Fintype.card F, ())) (d * c)))
    (PerChallenge.append _ _ ()
      (PerChallenge.iterate (fun _ => (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F, ())) t))

omit [DecidableEq F] in
/-- Total per-challenge soundness error of `shoutReadCore`:
`(2 * (d * c) + (d + 2) * t) / |F|`. -/
theorem sum_shoutReadCoreRbrError :
    PerChallenge.sum (shoutReadSpec F d c t) (shoutReadCoreRbrError F d c t) =
      ((2 * (d * c) + (d + 2) * t : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [shoutReadCoreRbrError, PerChallenge.sum_append, PerChallenge.sum_iterate,
    PerChallenge.sum, add_zero, zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
  ring

omit [Fintype F] [DecidableEq F] in
private lemma mem_shoutReadEnd_iff (chunks : ChunkTable F d c t) (out : ShoutReadEnd F d c t) :
    out.2 ∈ language (Sumcheck.rel (shoutVirtPoly chunks out.1) t) ↔
      shoutReadTarget chunks out := by
  rcases out with ⟨param, claim⟩
  simp only [language, Sumcheck.rel, Sumcheck.partialSum_self, Set.mem_ofPred_eq,
    eval_shoutVirtPoly_eq, shoutReadTarget, exists_const]

/-- Perfect completeness of `shoutReadCore`. -/
theorem shoutReadCore_complete (chunks : ChunkTable F d c t) :
    (shoutReadCore chunks).Complete World.plain
      (fun inst _ => ShoutReadConsistent inst chunks)
      (fun out _ => shoutReadTarget chunks out) 0 := by
  have h2 := Sumcheck.bundleRounds_complete 2 (le_rfl (a := d * c)) (shoutReadPoly chunks)
    (degreeOf_shoutReadPoly_le chunks)
  have h4 := Sumcheck.bundleRounds_complete (d + 1) (le_rfl (a := t)) (shoutVirtPoly chunks)
    (degreeOf_shoutVirtPoly_le chunks)
  have hAll : (shoutReadCore chunks).Complete World.plain
      (fun inst _ => ShoutReadConsistent inst chunks)
      (fun out _ => out.2 ∈ language (Sumcheck.rel (shoutVirtPoly chunks out.1) t)) 0 := by
    unfold shoutReadCore
    simpa only [add_zero] using
      ((shoutCycleStep_complete chunks).append h2).append
        ((shoutVirtSplitStep_complete chunks).append h4)
  simpa only [mem_shoutReadEnd_iff] using hAll

/-- Round-by-round soundness of `shoutReadCoreVerifier F d c t`. -/
theorem shoutReadCore_rbrSound (chunks : ChunkTable F d c t) :
    (shoutReadCoreVerifier F d c t).RbrSound
      {inst | ShoutReadConsistent inst chunks}
      {out | shoutReadTarget chunks out}
      (shoutReadCoreRbrError F d c t) := by
  have h2 := Sumcheck.bundleRounds_rbrSound 2 (le_rfl (a := d * c)) (shoutReadPoly chunks)
    (degreeOf_shoutReadPoly_le chunks)
  have h4 := Sumcheck.bundleRounds_rbrSound (d + 1) (le_rfl (a := t)) (shoutVirtPoly chunks)
    (degreeOf_shoutVirtPoly_le chunks)
  have hAll : (shoutReadCoreVerifier F d c t).RbrSound
      {inst | ShoutReadConsistent inst chunks}
      {out | out.2 ∈ language (Sumcheck.rel (shoutVirtPoly chunks out.1) t)}
      (shoutReadCoreRbrError F d c t) := by
    rw [← shoutReadCore_verifier_eq chunks]
    exact ((shoutCycleStep_rbrSound chunks).append h2).append
      ((shoutVirtSplitStep_rbrSound chunks).append h4)
  have hlang : {out : ShoutReadEnd F d c t |
        out.2 ∈ language (Sumcheck.rel (shoutVirtPoly chunks out.1) t)} =
      {out | shoutReadTarget chunks out} :=
    Set.ext (mem_shoutReadEnd_iff chunks)
  rwa [← hlang]

end ShoutReadCore

/-! ### Section 3: End-to-End Shout PIOP with Straight-Line RBR Knowledge Soundness -/

section ShoutPIOP

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d c t : ℕ}

/-- Round specification of the Shout body (after Round-0 chunk multilinear oracles): one-hot check
followed by 4-stage read-checking and tensor virtualization. -/
abbrev shoutBodySpec (F : Type) [Semiring F] (d c t : ℕ) : Spec :=
  oneHotCheckSpec F d c t ++ shoutReadSpec F d c t

/-- Complete round specification of `shoutPIOP`: Round 0 sends the `d` chunk indicator tables
behind `chunkMleOracleInterface F d c t`, followed by `shoutBodySpec`. -/
noncomputable abbrev shoutSpec (F : Type) [CommRing F] (d c t : ℕ) : Spec :=
  .prover (ChunkTable F d c t) (chunkMleOracleInterface F d c t) :: shoutBodySpec F d c t

/-- Output statement of the Shout body: one-hot evaluation targets paired with the read
virtualization evaluation target. -/
abbrev ShoutBodyEnd (F : Type) (d c t : ℕ) : Type :=
  OneHotCheckEnd F d c t × ShoutReadEnd F d c t

private def ShoutBodyRel (chunks : ChunkTable F d c t) (inst : ShoutInstance F d c t) : Prop :=
  AllChunksOneHot chunks ∧ ShoutReadConsistent inst chunks

private noncomputable def shoutBodyTarget (chunks : ChunkTable F d c t)
    (out : ShoutBodyEnd F d c t) : Prop :=
  oneHotCheckTarget chunks out.1 ∧ shoutReadTarget chunks out.2

private def shoutPairUnitStep (F : Type) (d c t : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty []
      (ShoutInstance F d c t) Unit ((Unit × Unit) × ShoutInstance F d c t)
      ((Unit × Unit) × Unit) where
  prover inst _ := pure ((((), ()), inst), (((), ()), ()))
  verifier :=
    { samplers := ()
      decide := fun inst _ => pure (some (((), ()), inst)) }

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem shoutPairUnitStep_complete (P : Prop) (Q : ShoutInstance F d c t → Prop) :
    (shoutPairUnitStep F d c t).Complete World.plain
      (fun inst _ => P ∧ Q inst)
      (relProd (fun (_ : Unit × Unit) (_ : Unit × Unit) => P)
        (fun (inst : ShoutInstance F d c t) (_ : Unit) => Q inst)) 0 := by
  intro inst _ ⟨hP, hQ⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [shoutPairUnitStep, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨rfl, ⟨hP, hQ⟩⟩

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem shoutPairUnitStep_rbrSound (P : Prop) (Q : ShoutInstance F d c t → Prop) :
    (shoutPairUnitStep F d c t).verifier.RbrSound
      {inst | P ∧ Q inst}
      ({_u : Unit × Unit | P} ×ˢ {inst | Q inst}) () := by
  refine ⟨fun inst _ => P ∧ Q inst, fun _ hx h => hx h, fun inst hS ⟨y, hy, hout⟩ => ?_⟩
  obtain rfl := Option.some.inj hout
  exact hS hy

private noncomputable def shoutBodyVerifier (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (d c t : ℕ) :
    Verifier OracleSpec.empty (shoutBodySpec F d c t)
      (ShoutInstance F d c t) (ShoutBodyEnd F d c t) :=
  (shoutPairUnitStep F d c t).verifier.append
    ((oneHotCheckCoreVerifier F d c t).seqProd (shoutReadCoreVerifier F d c t))

private noncomputable def shoutBody (chunks : ChunkTable F d c t) :
    Reduction OracleSpec.empty OracleSpec.empty (shoutBodySpec F d c t)
      (ShoutInstance F d c t) Unit (ShoutBodyEnd F d c t) ((Unit × Unit) × Unit) :=
  (shoutPairUnitStep F d c t).append ((oneHotCheckCore chunks).seqProd (shoutReadCore chunks))

private theorem shoutBody_verifier_eq (chunks : ChunkTable F d c t) :
    (shoutBody chunks).verifier = shoutBodyVerifier F d c t := by
  simp only [shoutBody, shoutBodyVerifier, Reduction.append, Reduction.seqProd, Verifier.seqProd,
    Reduction.liftFirst, Reduction.liftSecond,
    oneHotCheckCore_verifier_eq, shoutReadCore_verifier_eq]

private lemma chunkRespEq (F : Type) [CommRing F] (d c t : ℕ)
    (q : (chunkMleOracleInterface F d c t).Query) :
    (chunkMleOracleInterface F d c t).Response q = F :=
  rfl

private def mkChunkQuery {F : Type} [CommRing F] {d c t : ℕ}
    (i : Fin d) (pt : Fin (c + t) → F) : (chunkMleOracleInterface F d c t).Query :=
  ChunkQuery.mk i pt

private noncomputable def shoutOracleCheck (out : ShoutBodyEnd F d c t) :
    OracleComp (OracleSpec.empty ⊕ₒ msgSpec (shoutSpec F d c t)) Bool := do
  let ⟨⟨⟨boolParam, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨virtParam, readClaim⟩⟩ := out
  let I := chunkMleOracleInterface F d c t
  let evalBool ← queryOracleFin (bodySpec := shoutBodySpec F d c t) (Resp := F) I
    (chunkRespEq F d c t) d fun i => mkChunkQuery i boolClaim.challenges
  let evalHam ← queryOracleFin (bodySpec := shoutBodySpec F d c t) (Resp := F) I
    (chunkRespEq F d c t) d fun i =>
      mkChunkQuery i (Fin.append hamClaim.challenges hamParam.cyclePoint)
  let evalRead ← queryOracleFin (bodySpec := shoutBodySpec F d c t) (Resp := F) I
    (chunkRespEq F d c t) d fun i =>
      mkChunkQuery i (Fin.append (block virtParam.addrPoint i) readClaim.challenges)
  let okBool : Bool :=
    decide (eval boolClaim.challenges (eqPoly boolParam.point) *
      ∑ i : Fin d, boolParam.weights i * (evalBool i * (evalBool i - 1)) = boolClaim.value)
  let okHam : Bool :=
    decide (∑ i : Fin d, hamParam.weights i * evalHam i = hamClaim.value)
  let okRead : Bool :=
    decide (eval readClaim.challenges (eqPoly virtParam.cyclePoint) *
      ∏ i : Fin d, evalRead i = readClaim.value)
  return okBool && okHam && okRead

omit [Fintype F] [DecidableEq F] in
private lemma cast_chunkAnswer (chunks : ChunkTable F d c t) (i : Fin d) (pt : Fin (c + t) → F) :
    cast (chunkRespEq F d c t (mkChunkQuery i pt))
      ((chunkMleOracleInterface F d c t).answer chunks (mkChunkQuery i pt)) =
    eval pt (multilinearExtension fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) :=
  rfl

omit [Fintype F] in
private lemma interpret_shoutOracleCheck_iff (chunks : ChunkTable F d c t)
    (τ : Transcript (shoutBodySpec F d c t)) (out : ShoutBodyEnd F d c t) :
    (OracleComp.interpret (m := Id)
        (answerProverOracle (chunkMleOracleInterface F d c t) chunks τ)
        (shoutOracleCheck out)).run = true ↔
      shoutBodyTarget chunks out := by
  rcases out with ⟨⟨⟨boolParam, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨virtParam, readClaim⟩⟩
  unfold shoutOracleCheck
  dsimp only
  rw [OracleComp.interpret_bind (m := Id),
    interpret_queryOracleFin (chunkMleOracleInterface F d c t) (Resp := F)
      (chunkRespEq F d c t) chunks τ d]
  rw [Id.run_bind, OracleComp.interpret_bind (m := Id),
    interpret_queryOracleFin (chunkMleOracleInterface F d c t) (Resp := F)
      (chunkRespEq F d c t) chunks τ d]
  rw [Id.run_bind, OracleComp.interpret_bind (m := Id),
    interpret_queryOracleFin (chunkMleOracleInterface F d c t) (Resp := F)
      (chunkRespEq F d c t) chunks τ d]
  rw [Id.run_bind, OracleComp.interpret_pure (m := Id), Id.run_pure]
  simp only [Id.run, cast_chunkAnswer, Bool.and_eq_true,
    shoutBodyTarget, oneHotCheckTarget, boolCheckTarget, hammingCheckTarget,
    shoutReadTarget, and_assoc]
  exact and_congr decide_eq_true_iff (and_congr decide_eq_true_iff decide_eq_true_iff)

/-- **The `d`-dimensional Shout read-only lookup PIOP verifier**. -/
noncomputable def shoutVerifier (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (d c t : ℕ) :
    Verifier OracleSpec.empty (shoutSpec F d c t) (ShoutInstance F d c t) Unit :=
  withProverOracleVerifier (chunkMleOracleInterface F d c t) id
    (shoutBodyVerifier F d c t) shoutOracleCheck

/-- **The `d`-dimensional Shout read-only lookup PIOP**. -/
noncomputable def shoutPIOP (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (d c t : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (shoutSpec F d c t)
      (ShoutInstance F d c t) (CycleIdx t → AddrIdx d c) Unit Unit :=
  withProverOracle (chunkMleOracleInterface F d c t)
    (fun _ addr => honestChunkTable addr) id
    shoutBody (shoutBodyVerifier F d c t) shoutOracleCheck

/-- The verifier of `shoutPIOP F d c t` is identically `shoutVerifier F d c t`. -/
theorem shoutPIOP_verifier_eq :
    (shoutPIOP F d c t).verifier = shoutVerifier F d c t :=
  withProverOracle_verifier_eq _ _ _ _ _ _

/-- Straight-line witness extractor for `shoutPIOP`: reads the Round-0 chunk tables from the
transcript and extracts the unique active address at each cycle via `extractTensorAddr`. -/
@[expose] noncomputable def shoutExtractor (F : Type) [CommRing F] (d c t : ℕ) :
    ShoutInstance F d c t → Transcript (shoutSpec F d c t) → Unit →
      (CycleIdx t → AddrIdx d c) :=
  fun _ τ _ => extractTensorAddr τ.1

/-- Per-challenge round-by-round soundness error profile of `shoutPIOP`. -/
noncomputable def shoutRbrError (F : Type) [Field F] [Fintype F] (d c t : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (shoutSpec F d c t) :=
  PerChallenge.append (oneHotCheckSpec F d c t) (shoutReadSpec F d c t)
    (oneHotCheckCoreRbrError F d c t) (shoutReadCoreRbrError F d c t)

omit [DecidableEq F] in
/-- Total per-challenge soundness error of `shoutPIOP`:
`(2 * (d * c) + 5 * c + (d + 7) * t + 2) / |F|`. -/
theorem sum_shoutRbrError :
    PerChallenge.sum (shoutSpec F d c t) (shoutRbrError F d c t) =
      ((2 * (d * c) + 5 * c + (d + 7) * t + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  change PerChallenge.sum (shoutBodySpec F d c t) (shoutRbrError F d c t) = _
  simp only [shoutRbrError, PerChallenge.sum_append,
    sum_oneHotCheckCoreRbrError, sum_shoutReadCoreRbrError]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
  ring

/-- **Perfect completeness of `shoutPIOP`**: every valid lookup address sequence convinces
`shoutVerifier` with probability `1` (failure probability `0`). -/
theorem shoutPIOP_complete :
    (shoutPIOP F d c t).Complete World.plain ShoutInstance.Valid Accept 0 := by
  refine withProverOracle_complete (chunkMleOracleInterface F d c t)
    (fun _ addr => honestChunkTable addr) id shoutBody (shoutBodyVerifier F d c t)
    shoutBody_verifier_eq shoutOracleCheck ShoutInstance.Valid ShoutBodyRel shoutBodyTarget
    (fun _ _ hval =>
      ⟨allChunksOneHot_honestChunkTable _, shoutReadConsistent_honestChunkTable hval⟩)
    (fun chunks τ out htgt => (interpret_shoutOracleCheck_iff chunks τ out).mpr htgt)
    (fun chunks => ?_)
  have h1 := shoutPairUnitStep_complete (F := F) (d := d) (c := c) (t := t)
    (AllChunksOneHot chunks) (fun inst => ShoutReadConsistent inst chunks)
  have h2 := (oneHotCheckCore_complete chunks).seqProd (shoutReadCore_complete chunks)
  have h12 := h1.append h2
  simp only [add_zero] at h12
  exact h12

/-- **Straight-line round-by-round knowledge soundness of `shoutVerifier`**: whenever
`2 ^ c ≤ ringChar F`, `shoutExtractor` extracts a valid lookup address sequence for every
accepting execution outside the per-challenge error profile `shoutRbrError`. -/
theorem shoutPIOP_rbrKnowledgeSound (hchar : 2 ^ c ≤ ringChar F) :
    (shoutVerifier F d c t).RbrKnowledgeSound ShoutInstance.Valid Accept
      (shoutExtractor F d c t) (shoutRbrError F d c t) := by
  refine withProverOracle_rbrKnowledgeSound (chunkMleOracleInterface F d c t) id
    (shoutBodyVerifier F d c t) shoutOracleCheck ShoutInstance.Valid ShoutBodyRel shoutBodyTarget
    extractTensorAddr
    (fun _ _ hrel => shout_valid_of_invariants hrel.1 hrel.2)
    (fun chunks τ out hchk => (interpret_shoutOracleCheck_iff chunks τ out).mp hchk)
    (fun chunks => ?_)
  have h1 := shoutPairUnitStep_rbrSound (F := F) (d := d) (c := c) (t := t)
    (AllChunksOneHot chunks) (fun inst => ShoutReadConsistent inst chunks)
  have h2 := (oneHotCheckCore_rbrSound hchar chunks).seqProd (shoutReadCore_rbrSound chunks)
  have hout : ({out : OneHotCheckEnd F d c t | oneHotCheckTarget chunks out} ×ˢ
        {out : ShoutReadEnd F d c t | shoutReadTarget chunks out}) =
      {out | shoutBodyTarget chunks out} := by
    ext ⟨_, _⟩
    rfl
  unfold shoutBodyVerifier shoutRbrError
  simpa only [ShoutBodyRel, hout, PerChallenge.append] using h1.append h2

/-- `ℝ≥0∞` straight-line knowledge soundness of `shoutVerifier`. -/
theorem shoutPIOP_knowledgeSound (hchar : 2 ^ c ≤ ringChar F) :
    (shoutVerifier F d c t).KnowledgeSound ShoutInstance.Valid Accept
      (shoutExtractor F d c t)
      (((2 * (d * c) + 5 * c + (d + 7) * t + 2 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  rw [← sum_shoutRbrError (F := F) (d := d) (c := c) (t := t)]
  exact (shoutPIOP_rbrKnowledgeSound hchar).toKnowledgeSound

/-- Real-valued straight-line knowledge soundness bound for `shoutVerifier`: against every
plain-model prover strategy, accepting without `shoutExtractor` recovering a valid lookup witness
occurs with probability at most `(2 * (d * c) + 5 * c + (d + 7) * t + 2 : ℝ) / Fintype.card F`. -/
theorem shoutPIOP_knowledgeSound_le (hchar : 2 ^ c ≤ ringChar F)
    (inst : ShoutInstance F d c t)
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (shoutSpec F d c t) Unit)) :
    ((World.plain.eval ((shoutVerifier F d c t).execute inst P)).toOuterMeasure
      {r | r.output = some () ∧
        ¬ inst.Valid (shoutExtractor F d c t inst r.transcript ())}).toReal ≤
      (2 * (d * c) + 5 * c + (d + 7) * t + 2 : ℝ) / Fintype.card F := by
  have hks := shoutPIOP_knowledgeSound hchar inst P
  have hset : {r : Execution (shoutSpec F d c t) Unit Unit |
        r.output = some () ∧ ¬ inst.Valid (shoutExtractor F d c t inst r.transcript ())} =
      {r | (∃ x', r.output = some x' ∧ Accept x' r.result) ∧
        ¬ inst.Valid (shoutExtractor F d c t inst r.transcript r.result)} := by
    ext r
    simp only [Set.mem_ofPred_eq, Accept, and_true]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨(), h1⟩, h2⟩, fun ⟨⟨⟨⟩, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
  rw [hset]
  ennreal_to_real at hks
  exact hks.trans_eq (by push_cast; rfl)

/-- Round-by-round language soundness of `shoutVerifier`. -/
theorem shoutPIOP_rbrSound (hchar : 2 ^ c ≤ ringChar F) :
    (shoutVerifier F d c t).RbrSound (language ShoutInstance.Valid) Set.univ
      (shoutRbrError F d c t) := by
  have h := (shoutPIOP_rbrKnowledgeSound (F := F) (d := d) (c := c) (t := t) hchar).toRbrSound
  have huniv : language (Accept : Unit → Unit → Prop) = Set.univ := by
    ext ⟨⟩
    exact ⟨fun _ => trivial, fun _ => ⟨(), trivial⟩⟩
  rwa [huniv] at h

/-- Real-valued language soundness bound for `shoutVerifier`: if no lookup address sequence
realizes `inst.rv` from `inst.table`, every plain-model prover convinces `shoutVerifier` with
probability at most `(2 * (d * c) + 5 * c + (d + 7) * t + 2 : ℝ) / Fintype.card F`. -/
theorem shoutPIOP_sound_le (hchar : 2 ^ c ≤ ringChar F)
    {inst : ShoutInstance F d c t} (hInvalid : ¬ ∃ addr, inst.Valid addr) {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (shoutSpec F d c t) α)) :
    ((World.plain.eval ((shoutVerifier F d c t).execute inst P)).toOuterMeasure
      {r | r.output = some ()}).toReal ≤
      (2 * (d * c) + 5 * c + (d + 7) * t + 2 : ℝ) / Fintype.card F := by
  have hsnd := (shoutPIOP_rbrSound hchar).sound inst hInvalid α P
  rw [sum_shoutRbrError] at hsnd
  have hset : {r : Execution (shoutSpec F d c t) Unit α | r.output = some ()} =
      {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} := by
    ext r
    exact ⟨fun h => ⟨(), trivial, h⟩, fun ⟨⟨⟩, _, h⟩ => h⟩
  rw [hset]
  ennreal_to_real at hsnd
  exact hsnd.trans_eq (by push_cast; rfl)

end ShoutPIOP

/-! ### Section 4: Concrete Non-Vacuity Witness (`ZMod 37`) -/

/- Concrete `2`-dimensional Shout lookup witness (`d = 2`, `c = 1`, `t = 2`) over `ZMod 37`:
* Table `T = [3, 5, 11, 17]` with valid 4-cycle lookup outputs `[11, 3, 17, 5]` satisfies
  `ShoutInstance.Valid`, `shoutPIOP_complete`, and `shoutPIOP_knowledgeSound_le` (`≤ 29 / 37`).
* An invalid instance claiming output `1` (absent from `T`) satisfies `¬ ∃ addr, instBad.Valid addr`
  and `shoutPIOP_sound_le` with nontrivial soundness error `29 / 37 < 1`. -/
private example :
    have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    let table : AddrIdx 2 1 → ZMod 37 := fun k =>
      match k 0 0, k 1 0 with
      | false, false => 3
      | false, true  => 5
      | true,  false => 11
      | true,  true  => 17
    let addr : CycleIdx 2 → AddrIdx 2 1 := fun j =>
      match j 0, j 1 with
      | false, false => ![fun _ => true,  fun _ => false]
      | false, true  => ![fun _ => false, fun _ => false]
      | true,  false => ![fun _ => true,  fun _ => true]
      | true,  true  => ![fun _ => false, fun _ => true]
    let instValid : ShoutInstance (ZMod 37) 2 1 2 :=
      { table := table
        rv := fun j =>
          match j 0, j 1 with
          | false, false => 11
          | false, true  => 3
          | true,  false => 17
          | true,  true  => 5 }
    let instBad : ShoutInstance (ZMod 37) 2 1 2 := { table := table, rv := fun _ => 1 }
    instValid.Valid addr ∧ (¬ ∃ a, instBad.Valid a) ∧
      (shoutPIOP (ZMod 37) 2 1 2).Complete World.plain ShoutInstance.Valid Accept 0 ∧
      (∀ P : ProbOracleComp OracleSpec.empty
          (ProverStrategy (ProbOracleComp OracleSpec.empty) (shoutSpec (ZMod 37) 2 1 2) Unit),
        ((World.plain.eval ((shoutVerifier (ZMod 37) 2 1 2).execute instValid P)).toOuterMeasure
          {r | r.output = some () ∧
            ¬ instValid.Valid (shoutExtractor (ZMod 37) 2 1 2 instValid r.transcript ())}).toReal ≤
          (29 : ℝ) / 37) ∧
      (∀ {α : Type} (P : ProbOracleComp OracleSpec.empty
          (ProverStrategy (ProbOracleComp OracleSpec.empty) (shoutSpec (ZMod 37) 2 1 2) α)),
        ((World.plain.eval ((shoutVerifier (ZMod 37) 2 1 2).execute instBad P)).toOuterMeasure
          {r | r.output = some ()}).toReal ≤ (29 : ℝ) / 37) ∧
      ((29 : ℝ) / 37 < 1) := by
  intro _ table addr instValid instBad
  have hchar : 2 ^ 1 ≤ ringChar (ZMod 37) := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  have hValid : instValid.Valid addr := by
    intro j
    fin_cases j <;> decide
  have hBad : ¬ ∃ a, instBad.Valid a := by
    rintro ⟨a, ha⟩
    have h0 := ha ![false, false]
    have hne : ∀ k : AddrIdx 2 1, (1 : ZMod 37) ≠ table k := by decide
    exact hne (a ![false, false]) h0
  refine ⟨hValid, hBad, shoutPIOP_complete, fun P => ?_, fun P => ?_, by norm_num⟩
  · have h := shoutPIOP_knowledgeSound_le (F := ZMod 37) (d := 2) (c := 1) (t := 2)
      hchar instValid P
    refine h.trans_eq ?_
    rw [ZMod.card 37]
    norm_num
  · have h := shoutPIOP_sound_le (F := ZMod 37) (d := 2) (c := 1) (t := 2) hchar hBad P
    refine h.trans_eq ?_
    rw [ZMod.card 37]
    norm_num

end Cslib.Crypto.Protocols.TwistShout
