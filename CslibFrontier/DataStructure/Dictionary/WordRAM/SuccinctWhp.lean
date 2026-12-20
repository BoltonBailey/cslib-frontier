/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSeedCheckProg.InitFast
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg
public import CslibFrontier.DataStructure.WordRAM.Randomized.HighProbability
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhp.Exec
import CslibFrontier.DataStructure.WordRAM.SubroutineHelpers
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.WramOmega

/-!
# Fixed-Capacity Succinct Dynamic Dictionary with High-Probability `O_c(1)` Operations

This module packages the fixed-capacity succinct dynamic dictionary (`insert`, `delete`, `query`)
with high-probability `O_c(1)` worst-case operation time over `Cslib.WordRAM.Basis.exact` and
`Cslib.WordRAM.Basis.standard` as a reusable
`Cslib.DataStructure.WordRAM.Randomized.HighProbStateTransitionImpl` certificate
(`Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.impl` and `implStandard`) for
`Cslib.DataStructure.Dictionary.Dynamic.spec U V n_max`, adapting the partition hash table
architecture of [Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA 2024, Sections 2.2 and
3–5, pp. 363–373; author copy pp. 3–7][BenderFarachColtonKuszmaulKuszmaul2024].

## Mathematical guarantees, model, and adaptations vs. SOSA 2024

For any failure-probability exponent `0 < c`, capacity `n_max ≤ U`, word width `0 < w`, and
addressable universe/value/footprint bounds `Fits w U`, `Fits w V`, and
`Fits w (base + whpSpace c U V w n_max)`:

1. **Succinct `1 · OPT + O_c(n_max log log n_max)` space (`whpSpace_le_succinctWords`)**:
   the allocated Word-RAM block occupies `whpSpace c U V w n_max` machine words, bounded across all
   `w` and `n_max ≤ U` by `Dynamic.succinctWords (whpSpaceFactor c) whpSpaceConst U V w n_max`
   (`⌈(OPT(U, V, n_max) + whpSpaceFactor c · n_max · logLogFactor n_max) / w⌉ + 160` words).
2. **Self-contained `O(n_max)` randomized initialization (`initTime_impl_le`)**:
   when `whpThreshold c ≤ n_max`, `initSetupCode` samples two independent uniform Thorup
   bit-packed double-tabulation seeds (`BitPackedDoubleTabulation.resampleCode`, [Thorup2013])
   directly into `[base + offHashBkt, base + offQuotWhp c w n_max)` and initializes the fast
   front-yard/backyard/SWAR B+-tree metadata in `O(n_max)` deterministic worst-case instructions
   (`≤ initTimeLinearFactor * n_max + initTimeLinearConst`); below `whpThreshold c`, initialization
   requires `0` random draws and `3` `allocSpan` instructions.
3. **Worst-case `O_c(1)` operations with probability `≥ 1 - (max n_max 1)⁻¹ ^ c`
   (`reachable_step_whp`, `seq_whp`, `poly_seq_whp`)**:
   on any oblivious operation sequence `ops : List (Dynamic.Op U)` satisfying
   `ValidHistory (Dictionary.empty U) ops` (chosen independently of the internal hash seeds):
   * **Zero-error correctness**: *every* execution path (including rare `¬IsFastStepHit` fallback
     branches handled via `fastToCsrGenProg` and `fallbackAndHealGenProg`) produces the exact
     specification transcript `((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).2`,
     preserves `Rep`, and leaves caller memory outside `[base, base + whpSpace c U V w n_max)`
     untouched (`Modifies`).
   * **Per-operation high-probability bound (`reachable_step_whp`)**: after *any* valid oblivious
     prefix `ops` (of arbitrary length), the next valid operation `o` halts in clocked `evalRand`
     within `worstCaseTimeWhp c + 1` instructions (`O_c(1)`, independent of `U`, `V`, `w`, `n_max`,
     `base`, and `ops.length`) with probability at least `1 - (max n_max 1 : ℝ≥0∞)⁻¹ ^ c`.
   * **Whole-sequence and polynomial-horizon bounds (`seq_whp`, `poly_seq_whp`)**: across `ops`,
     every operation runs within `worstCaseTimeWhp c` body instructions with probability at least
     `1 - ops.length * (max n_max 1 : ℝ≥0∞)⁻¹ ^ c`; instantiating at exponent `c + c₀` covers any
     polynomial sequence `ops.length ≤ max n_max 1 ^ c₀` with failure probability at most
     `(max n_max 1 : ℝ≥0∞)⁻¹ ^ c`.
4. **Adaptations relative to SOSA 2024 Sections 3–5**:
   * **Fixed capacity**: `n_max` is fixed without table resizing (SOSA 2024 Section 6 adds
     resizing).
   * **Key-value payloads and general universes**: supports arbitrary key universe `n_max ≤ U < 2^w`
     and value payloads `< V < 2^w` via one-round Feistel quotienting, whereas SOSA 2024 Sections
     3–5 state a key-only membership dictionary on `w = Θ(log n)`-bit keys.
   * **Explicit seeded tabulation vs. random-oracle hashing**: SOSA 2024 Section 2.1 assumes
     zero-space oracle access to fully random hash functions; here both bucket and fingerprint hash
     families are explicitly sampled and stored inside `whpSpace c U V w n_max` via salted
     bit-packed double tabulation [Thorup2013], and below the `c`-only threshold `whpThreshold c`
     (`bMinWhp c = Θ(c^6)`) operations use a deterministic bit-packed array in `O_c(1)` time.
   * **High-probability vs. deterministic query time**: SOSA 2024 (Theorem 1.1, Lemma 4.3 on PDF
     p. 5, and Section 5 on PDF pp. 6–7) achieves deterministic worst-case `O(1)` queries alongside
     w.h.p. `O(1)` updates by resampling colliding bucket fingerprints from its random hash oracle
     until injective. Because `SuccinctWhp` samples a static seed pair once during `initSetupCode`
     (`0` runtime `rand` calls) and routes rare bad seeds to deterministic `CsrState` (`O(n_max)`
     scan), `query` here runs in `O_c(1)` worst-case time with high probability
     `≥ 1 - (max n_max 1 : ℝ≥0∞)⁻¹ ^ c` (`reachable_step_whp`) rather than deterministic
     worst-case `O(1)` on bad seeds.
   * **Width independence (`not_readsWidth_subroutineCode`)**: none of `initFresh`, `initClear`, or
     `code` inspects the ambient word width `w` (`¬ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.rWhp`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.worstCaseTimeWhp`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.initSetupSteps`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.initSetupRandCalls`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.initTimeLinearFactor`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.initTimeLinearConst`:
  parameter-free register budget `rWhp`, `c`-only worst-case operation instruction budget
  `worstCaseTimeWhp c`, and initialization instruction / RNG-call budgets.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.opCode`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.initSetupCode`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.subroutineCode`:
  native Word-RAM operation body, self-contained initializer, and `SubroutineCode .exact rWhp 0`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.GhostRep`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.Rep`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.encode`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.argMatch`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.decode`:
  coupled Word-RAM representation invariants and ABI register conventions.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.impl`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.implStandard`:
  `HighProbStateTransitionImpl` certificates over `Basis.exact` and `Basis.standard`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.subroutineCode_size_pos`:
  the operation body and fresh initializer of `subroutineCode` are nonempty, so neither compiles
  to a bare `halt` stub.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.not_readsWidth_subroutineCode`:
  width independence (`¬ReadsWidth`) of `initFresh`, `initClear`, and `code`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.initTime_impl_le`:
  explicit `O(n_max)` deterministic upper bound on `(impl ...).initTime`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.seq_whp`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.poly_seq_whp`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.reachable_step_whp`:
  headline whole-sequence, polynomial-horizon, and arbitrary-prefix per-operation high-probability
  theorems.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul,
  *Modern Hashing Made Simple*, Sections 2.2 and 3–5][BenderFarachColtonKuszmaulKuszmaul2024]
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.WordRAM.Randomized.HighProbStateTransitionImpl
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.Probability
open scoped ENNReal

/-! ## Section 1: Parameter-Free Register Bank `rWhp`, Emitted Code, Cost Budgets, and ABI -/

attribute [local wram_arith] smallSpaceWhp offSmallPres offSmallKeys offSmallVals
  offQuotWhp offHashFp offHashBkt bktHashWords fpHashWords

/-- Parameter-free total register count `132 + scratchWhp` (`0..11` for
`BitPackedDoubleTabulation.resampleCode`, `16..26` for persistent control and ABI registers,
`32..131` for `WhpCoreParams` / `WhpParams`, and `132..` for `Realizes` scratch). -/
noncomputable def rWhp : ℕ :=
  132 + scratchWhp

/-- Bump-pointer frontier register `17` (`sReg 17`). -/
noncomputable def frontierReg : Fin rWhp := sReg 17

/-- Nominal output register `24` for `SubroutineCode.output`. -/
noncomputable def outReg : Fin rWhp := sReg 24

/-- Output `Option ℕ` presence-tag register `25` (`0` = `none`, `1` = `some`). -/
noncomputable def resTagReg : Fin rWhp := sReg 25

/-- Output `Option ℕ` value-payload register `26`. -/
noncomputable def resValReg : Fin rWhp := sReg 26

/-- Unified `initSetup` code across both `< whpThreshold c` (`.op (.const zeroReg 0)`, since zeroed
memory already represents `emptySmallState`) and `≥ whpThreshold c` (`initLargeCode`). -/
noncomputable def initSetupCode (c U V w n_max : ℕ) : Code .exact rWhp :=
  if n_max < whpThreshold c then .op (.const zeroReg 0) else initLargeCode c U V w n_max

/-- Complete per-operation Word-RAM body: loads the 100 static `WhpParams` words into `whpParamReg`
and executes the compiled `stepCode` (`whpStepPureGenProg`). -/
noncomputable def opCode (c U V w n_max : ℕ) : Code .exact rWhp :=
  .seq (loadWhpParamsCode c U V w n_max) stepCode

/-- Canonical `SubroutineCode` for the fixed-capacity high-probability succinct dynamic dictionary
on `rWhp` registers. -/
noncomputable def subroutineCode (c U V w n_max : ℕ) :
    SubroutineCode .exact rWhp 0 where
  allocSpan := allocSpanConst baseReg frontierReg curReg (whpSpace c U V w n_max)
  initSetup := initSetupCode c U V w n_max
  code := opCode c U V w n_max
  frontierReg := frontierReg
  baseReg := baseReg
  initParams := Fin.elim0
  curReg := curReg
  zeroReg := zeroReg
  oneReg := oneReg
  incCur := .exactBin .add curReg curReg oneReg
  input r := decide (r.val = 21 ∨ r.val = 22 ∨ r.val = 23)
  output := outReg

/-- The operation and fresh initialization both emit instructions before the final halt. -/
theorem subroutineCode_size_pos (c U V w n_max : ℕ) :
    0 < (subroutineCode c U V w n_max).code.size ∧
      0 < (subroutineCode c U V w n_max).initFresh.size := by
  constructor
  · change 0 < (loadWhpParamsCode c U V w n_max).size + stepCode.size
    rw [loadWhpParamsCode, size_loadVecUpTo]
    exact Nat.add_pos_left (by decide : 0 < 100) _
  · exact Nat.add_pos_left (by decide : 0 < 3) _

/-- Width independence (`¬ReadsWidth`) of all emitted programs in `subroutineCode c U V w n_max`:
none of `initFresh`, `initClear`, or `code` inspects the ambient word width `w`. -/
theorem not_readsWidth_subroutineCode (c U V w n_max : ℕ) :
    ¬(subroutineCode c U V w n_max).initFresh.ReadsWidth ∧
    ¬(subroutineCode c U V w n_max).initClear.ReadsWidth ∧
    ¬(subroutineCode c U V w n_max).code.ReadsWidth := by
  have hinit : ¬(initSetupCode c U V w n_max).ReadsWidth := by
    by_cases h : n_max < whpThreshold c
    · simp [initSetupCode, h, Code.ReadsWidth, Op.ReadsWidth]
    · simp only [initSetupCode, h, ↓reduceIte]
      exact not_readsWidth_initLargeCode c U V w n_max
  have hop : ¬(opCode c U V w n_max).ReadsWidth := not_readsWidth_opCodeBody c U V w n_max
  simp [SubroutineCode.initFresh, SubroutineCode.initClear, SubroutineCode.zeroFillCode,
    subroutineCode, allocSpanConst, Code.ReadsWidth, Op.ReadsWidth, Op.exactBin, hinit, hop]

/-- `c`-only deterministic worst-case instruction budget for a single dictionary operation
(`100` parameter-load instructions plus the `Realizes` instruction budget for
`whpFastBranchCost c`). -/
noncomputable def worstCaseTimeWhp (c : ℕ) : ℕ :=
  100 + realizes_whpStepPureGen.factor * (whpFastBranchCost c + 1)

/-- Deterministic worst-case instruction budget for `initSetupCode c U V w n_max`. -/
@[expose] noncomputable def initSetupSteps (c w n_max : ℕ) : ℕ :=
  if n_max < whpThreshold c then 1
  else
    2 + BitPackedDoubleTabulation.resampleSteps w (cTabWhp c) (dTabWhp c)
          (bCharWhp n_max) (bWhp n_max) +
    2 + BitPackedDoubleTabulation.resampleSteps w (cTabWhp c) (dTabWhp c)
          (bCharWhp n_max) (fpBitsWhp n_max) +
    68 + realizes_initFastGen.factor * (initFastCostWhp n_max + 1)

/-- Worst-case random word draws (`unifFin`) made by `initSetupCode c U V w n_max`. -/
@[expose] def initSetupRandCalls (c w n_max : ℕ) : ℕ :=
  if n_max < whpThreshold c then 0
  else
    (1 + (BitPackedDoubleTabulation.topWords w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) +
          BitPackedDoubleTabulation.botWords w (dTabWhp c) (bCharWhp n_max) (bWhp n_max))) +
    (1 + (BitPackedDoubleTabulation.topWords w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) +
          BitPackedDoubleTabulation.botWords w (dTabWhp c) (bCharWhp n_max) (fpBitsWhp n_max)))

/-- Parameter-free slope on `n_max` in `initTime_impl_le`. -/
noncomputable def initTimeLinearFactor : ℕ :=
  8 * realizes_initFastGen.factor + 20

/-- Parameter-free additive constant in `initTime_impl_le`. -/
noncomputable def initTimeLinearConst : ℕ :=
  6 * realizes_initFastGen.factor + 135

/-- Trajectory-coupled representation invariant at `base` for oblivious operation history `ops`,
seed `θ : SeedWhp c U n_max`, abstract dictionary state `s_abs`, and machine state `x`. -/
def GhostRep (c U V w n_max base : ℕ) (ops : List (Dynamic.Op U))
    (θ : SeedWhp c U n_max) (s_abs : Dictionary.State U) (x : Data rWhp) : Prop :=
  x.Bounded w ∧
  x.regs baseReg = base ∧
  x.regs frontierReg = base + whpSpace c U V w n_max ∧
  WhpMemRep base c U V w n_max θ (whpRunPure c U n_max θ ops) x.mem ∧
  ValidWhpState c U V n_max θ (whpRunPure c U n_max θ ops) s_abs ∧
  s_abs = ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 ∧
  (Dynamic.spec U V n_max).ValidHistory (Dictionary.empty U) ops

/-- Existential state-level representation invariant exposed by `(impl ...).rep`. -/
def Rep (c U V w n_max base : ℕ) (θ : SeedWhp c U n_max)
    (s_abs : Dictionary.State U) (x : Data rWhp) : Prop :=
  ∃ ops : List (Dynamic.Op U), GhostRep c U V w n_max base ops θ s_abs x

/-- Standalone register encoding for `Dynamic.Op U` matching `encodeOpWhp`:
* `.query u`: `tagReg = 0`, `argUReg = u.val`, `argVReg = 0`
* `.insert u v`: `tagReg = 1`, `argUReg = u.val`, `argVReg = v`
* `.delete u`: `tagReg = 2`, `argUReg = u.val`, `argVReg = 0` -/
noncomputable def encode {U : ℕ} : Dynamic.Op U → Fin rWhp → ℕ
  | .query u, r =>
    if r.val = 21 then 0
    else if r.val = 22 then u.val
    else 0
  | .insert u v, r =>
    if r.val = 21 then 1
    else if r.val = 22 then u.val
    else if r.val = 23 then v
    else 0
  | .delete u, r =>
    if r.val = 21 then 2
    else if r.val = 22 then u.val
    else 0

/-- Argument-matching predicate tying `(tagReg, (argUReg, argVReg))` to `encodeOpWhp o`. -/
noncomputable def argMatch {U : ℕ} (o : Dynamic.Op U) (regs : Fin rWhp → ℕ) : Prop :=
  encodeOpWhp o = (regs tagReg, (regs argUReg, regs argVReg))

/-- Output decoder reading `Option ℕ` from `(resTagReg, resValReg)` for `.query` and `()` for
`.insert`/`.delete`. -/
@[expose] noncomputable def decode {U : ℕ} :
    (o : Dynamic.Op U) → (Fin rWhp → ℕ) → Option o.Result
  | .query _, regs =>
    if regs resTagReg = 0 then some none
    else some (some (regs resValReg))
  | .insert _ _, _ => some ()
  | .delete _, _ => some ()

private theorem input_sReg_eq_false {c U V w n_max : ℕ} {i : Fin 132}
    (h1 : i ≠ 21) (h2 : i ≠ 22) (h3 : i ≠ 23) :
    (subroutineCode c U V w n_max).input (sReg i) = false := by
  have h1' : i.val ≠ 21 := fun h => h1 (Fin.ext h)
  have h2' : i.val ≠ 22 := fun h => h2 (Fin.ext h)
  have h3' : i.val ≠ 23 := fun h => h3 (Fin.ext h)
  simp only [subroutineCode, sReg, Fin.val_castLE, h1', h2', h3', or_self, decide_false]

/-- Output registers `resTagReg` and `resValReg` are disjoint from `subroutineCode.input`. -/
@[simp] theorem input_resRegs_eq_false (c U V w n_max : ℕ) :
    (subroutineCode c U V w n_max).input resTagReg = false ∧
    (subroutineCode c U V w n_max).input resValReg = false :=
  ⟨input_sReg_eq_false (by decide) (by decide) (by decide),
   input_sReg_eq_false (by decide) (by decide) (by decide)⟩

private theorem thirtyTwo_le_whpSpace (c U V w n_max : ℕ) :
    32 ≤ whpSpace c U V w n_max := by
  unfold whpSpace
  split_ifs <;> wram_omega

/-! ## Section 2: `HighProbStateTransitionImpl` Packaging and Headline Theorems -/

private theorem impl_arguments_fit {c U V w n_max base : ℕ}
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + whpSpace c U V w n_max))
    {s : Dictionary.State U} {o : Dynamic.Op U} (hval : (Dynamic.spec U V n_max).valid s o)
    {i : Fin rWhp} (hi : (subroutineCode c U V w n_max).input i = true) :
    Fits w (encode o i) := by
  have := thirtyTwo_le_whpSpace c U V w n_max
  dsimp only [subroutineCode] at hi
  rcases of_decide_eq_true hi with hi | hi | hi <;> cases o with
  | insert u v =>
    have := hval.2
    simp only [encode, hi]
    split_ifs <;> fits
  | _ =>
    simp only [encode, hi]
    split_ifs <;> fits

private theorem impl_rep_supported {c U V w n_max base : ℕ} (hw : 0 < w)
    {ops : List (Dynamic.Op U)} {θ : SeedWhp c U n_max} {s : Dictionary.State U}
    {x x' : Data rWhp}
    (hregs : ∀ i, (subroutineCode c U V w n_max).input i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (whpSpace c U V w n_max)).footprint, x'.mem a = x.mem a)
    (hx'_bdd : x'.Bounded w) (hrep : GhostRep c U V w n_max base ops θ s x) :
    GhostRep c U V w n_max base ops θ s x' := by
  rcases hrep with ⟨_, hbase, hfr, hrep_mem, hv_st, hs_eq, hvh⟩
  have hbase' : x'.regs baseReg = base :=
    (hregs baseReg (input_sReg_eq_false (by decide) (by decide) (by decide))).trans hbase
  have hfr' : x'.regs frontierReg = base + whpSpace c U V w n_max :=
    (hregs frontierReg (input_sReg_eq_false (by decide) (by decide) (by decide))).trans hfr
  exact ⟨hx'_bdd, hbase', hfr', WhpMemRep.congr_footprint hw hmem hrep_mem, hv_st, hs_eq, hvh⟩

private theorem impl_step_exec_failure_le {c U V n_max : ℕ} (hnU : n_max ≤ U)
    {ops : List (Dynamic.Op U)} {o : Dynamic.Op U}
    (hvh_snoc : (Dynamic.spec U V n_max).ValidHistory (Dictionary.empty U) (ops ++ [o]))
    {ν : PMF (SeedWhp c U n_max × Data rWhp)}
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ 1 * seedLawWhp c U n_max θ)
    (detStep : SeedWhp c U n_max × Data rWhp → Data rWhp × ℕ)
    (hfast : ∀ p ∈ ν.support, IsFastStepHit c U n_max ops o p.1 →
      (detStep p).2 ≤ worstCaseTimeWhp c) :
    (ν.bind fun p => PMF.pure ((p.1, (detStep p).1), (detStep p).2)).toOuterMeasure
        {q | worstCaseTimeWhp c < q.2} ≤ (max n_max 1 : ℝ≥0∞)⁻¹ ^ c := by
  classical
  have hbind_le :
      (ν.bind fun p => PMF.pure ((p.1, (detStep p).1), (detStep p).2)).toOuterMeasure
          {q | worstCaseTimeWhp c < q.2} ≤
        (ν.map Prod.fst).toOuterMeasure {θ | ¬ IsFastStepHit c U n_max ops o θ} := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine Cslib.Probability.PMF.tsum_mul_mono_support ν fun p hp => ?_
    rw [PMF.toOuterMeasure_pure_apply]
    by_cases hlt : worstCaseTimeWhp c < (detStep p).2
    · have hnot_hit : ¬ IsFastStepHit c U n_max ops o p.1 := fun hhit => by
        have := hfast p hp hhit
        omega
      simp [hlt, hnot_hit]
    · simp [hlt]
  have hseed_le :
      (ν.map Prod.fst).toOuterMeasure {θ | ¬ IsFastStepHit c U n_max ops o θ} ≤
        (seedLawWhp c U n_max).toOuterMeasure {θ | ¬ IsFastStepHit c U n_max ops o θ} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun θ => ?_
    have hs := hseed θ
    rw [one_mul] at hs
    exact Set.indicator_le_indicator' fun _ => hs
  exact (hbind_le.trans hseed_le).trans (toOuterMeasure_not_isFastStepHit_le hnU hvh_snoc)

private theorem impl_step_exec {c U V w n_max base : ℕ}
    (hc : 0 < c) (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + whpSpace c U V w n_max))
    {s : Dictionary.State U} {ops : List (Dynamic.Op U)} {o : Dynamic.Op U}
    {ν : PMF (SeedWhp c U n_max × Data rWhp)}
    (hval_op : (Dynamic.spec U V n_max).valid s o)
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ 1 * seedLawWhp c U n_max θ)
    (hsupp : ∀ p ∈ ν.support,
      GhostRep c U V w n_max base ops p.1 s p.2 ∧ argMatch o p.2.regs) :
    ∃ (m_step : SeedWhp c U n_max × Data rWhp → ProbComp (Data rWhp × ℕ))
      (μ_step : SeedWhp c U n_max × Data rWhp → PMF ((SeedWhp c U n_max × Data rWhp) × ℕ)),
      (∀ p ∈ ν.support,
        ExecRand w (subroutineCode c U V w n_max).code p.2 (m_step p) ∧
        (μ_step p).map (fun q => (stepData q, q.2)) = (m_step p).eval ∧
        ∀ q ∈ (μ_step p).support,
          decode o (stepData q).regs = some ((Dynamic.spec U V n_max).stepFn s o).2 ∧
          GhostRep c U V w n_max base (ops ++ [o]) (stepSeed q)
            ((Dynamic.spec U V n_max).stepFn s o).1 (stepData q) ∧
          Modifies (Block.mk base (whpSpace c U V w n_max)).footprint
            p.2.mem (stepData q).mem) ∧
      (∀ θ', (((ν.bind μ_step).map Prod.fst).map Prod.fst) θ' ≤ 1 * seedLawWhp c U n_max θ') ∧
      (ν.bind μ_step).toOuterMeasure {q | worstCaseTimeWhp c < q.2} ≤
        (max n_max 1 : ℝ≥0∞)⁻¹ ^ c := by
  classical
  obtain ⟨p₀, hp₀⟩ := ν.support_nonempty
  have hs_eq₀ := (hsupp p₀ hp₀).1.2.2.2.2.2.1
  have hvh₀ := (hsupp p₀ hp₀).1.2.2.2.2.2.2
  have hvh_snoc : (Dynamic.spec U V n_max).ValidHistory (Dictionary.empty U) (ops ++ [o]) :=
    ((Dynamic.spec U V n_max).validHistory_append _ ops [o]).mpr
      ⟨hvh₀, hs_eq₀ ▸ hval_op, trivial⟩
  let detStep (p : SeedWhp c U n_max × Data rWhp) : Data rWhp × ℕ :=
    if hp : p ∈ ν.support then
      Classical.choose (exec_opCode hc hw hnU hU hV hfit (hsupp p hp).1 hval_op (hsupp p hp).2)
    else (p.2, 0)
  let m_step (p : SeedWhp c U n_max × Data rWhp) : ProbComp (Data rWhp × ℕ) :=
    pure (detStep p)
  let μ_step (p : SeedWhp c U n_max × Data rWhp) :
      PMF ((SeedWhp c U n_max × Data rWhp) × ℕ) :=
    PMF.pure ((p.1, (detStep p).1), (detStep p).2)
  refine ⟨m_step, μ_step, ?_, ?_, ?_⟩
  · intro p hp
    have hspec := Classical.choose_spec
      (exec_opCode hc hw hnU hU hV hfit (hsupp p hp).1 hval_op (hsupp p hp).2)
    have hd_eq : detStep p = Classical.choose
        (exec_opCode hc hw hnU hU hV hfit (hsupp p hp).1 hval_op (hsupp p hp).2) :=
      dite_eq_left hp
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [m_step]
      rw [hd_eq]
      exact hspec.1.execRand
    · dsimp only [μ_step, m_step]
      rw [ProbComp.eval_pure, PMF.pure_map]
    · intro q hq
      dsimp only [μ_step] at hq
      rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      dsimp only [stepData, stepSeed]
      rw [hd_eq]
      refine ⟨?_, hspec.2.2.1, hspec.2.2.2.1⟩
      cases o with
      | query u =>
        exact (apply_ite some _ _ _).symm.trans (congrArg some (hspec.2.1 u rfl))
      | insert _ _ => rfl
      | delete _ => rfl
  · intro θ'
    have hmap_eq : (((ν.bind μ_step).map Prod.fst).map Prod.fst) = ν.map Prod.fst := by
      rw [PMF.map_comp, PMF.map_bind]
      dsimp only [μ_step]
      simp only [PMF.pure_map]
      rfl
    rw [hmap_eq]
    exact hseed θ'
  · refine impl_step_exec_failure_le hnU hvh_snoc hseed detStep fun p hp hhit => ?_
    have hspec := Classical.choose_spec
      (exec_opCode hc hw hnU hU hV hfit (hsupp p hp).1 hval_op (hsupp p hp).2)
    rw [show detStep p = _ from dite_eq_left hp]
    exact hspec.2.2.2.2 hhit

/-- Reusable `HighProbStateTransitionImpl` certificate over `Basis.exact` for the fixed-capacity
succinct dynamic dictionary (`Dynamic.spec U V n_max`). -/
@[expose] noncomputable def impl {c U V w n_max base : ℕ}
    (hc : 0 < c) (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + whpSpace c U V w n_max)) :
    HighProbStateTransitionImpl (subroutineCode c U V w n_max)
      (Dynamic.spec U V n_max) w base Fin.elim0 (Dictionary.empty U) :=
  HighProbStateTransitionImpl.ofFnGhost
    (Ghost := List (Dynamic.Op U))
    (ghostInit := [])
    (ghostStep := fun ops o => ops ++ [o])
    (Seed := SeedWhp c U n_max)
    (seedLaw := seedLawWhp c U n_max)
    (seedSlack := 1)
    (seedSlack_ne_top := by simp)
    (space := whpSpace c U V w n_max)
    (spanTime := 3)
    (setupTime := initSetupSteps c w n_max)
    (setupRandCalls := initSetupRandCalls c w n_max)
    (worstCaseTime := worstCaseTimeWhp c)
    (failureProb := (max n_max 1 : ℝ≥0∞)⁻¹ ^ c)
    (ghostRep := GhostRep c U V w n_max base)
    (encode := encode)
    (argMatch := argMatch)
    (decode := decode)
    (bounded := by exact fun h => h.1)
    (arguments_fit := by exact fun _ hval _ hi => impl_arguments_fit hU hV hfit hval hi)
    (encode_matches := fun o _ => by
      cases o <;>
        simp [argMatch, encode, encodeOpWhp, subroutineCode, tagReg, argUReg, argVReg, sReg])
    (rep_supported := by
      exact fun hregs hmem hx'_bdd hrep => impl_rep_supported hw hregs hmem hx'_bdd hrep)
    (clear_nodup := by
      change (List.map sReg [18, 19, 20, 16, 17]).Nodup
      exact (List.nodup_map_iff sReg_injective).mpr (by decide))
    (params_not_clear := fun j => Fin.elim0 j)
    (incCur_eval := fun h1 hfit_inc => by exact incCurAdd_eval h1 hfit_inc)
    (span_exec := fun _ hfr hpar => by
      exact execWithin_allocSpanConst hfit hfr hpar
        (hbf := sReg_injective.ne (by decide)) (hbt := sReg_injective.ne (by decide))
        (hft := sReg_injective.ne (by decide)) (hpar := fun j => Fin.elim0 j))
    (setup_exec := by
      exact fun hx₁ hbase hfr _ hz => setup_exec_whp hc hw hnU hU hV hfit hx₁ hbase hfr hz)
    (step_exec := by
      exact fun _ _ _ hval hseed hsupp => impl_step_exec hc hw hnU hU hV hfit hval hseed hsupp)

/-- Reusable `HighProbStateTransitionImpl` certificate over `Basis.standard` for the fixed-capacity
succinct dynamic dictionary (`Dynamic.spec U V n_max`). -/
@[expose] noncomputable def implStandard {c U V w n_max base : ℕ}
    (hc : 0 < c) (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + whpSpace c U V w n_max)) :
    HighProbStateTransitionImpl (subroutineCode c U V w n_max).toStandard
      (Dynamic.spec U V n_max) w base Fin.elim0 (Dictionary.empty U) :=
  (impl hc hw hnU hU hV hfit).toStandard

private theorem packedWords_le_bits_add_two {N k w : ℕ} (hw : 0 < w) :
    packedWords N k w ≤ N * k + 2 := by
  unfold packedWords
  have hmul : N * k ≤ w * (N * k) := Nat.le_mul_of_pos_left _ hw
  have hdiv : (N * k + w - 1) / w ≤ N * k := (Nat.div_le_iff_le_mul_add_pred hw).2 (by omega)
  omega

/-- Explicit `O(n_max)` deterministic upper bound on fresh initialization instructions:
`(impl ...).initTime ≤ initTimeLinearFactor * n_max + initTimeLinearConst`. -/
theorem initTime_impl_le {c U V w n_max base : ℕ}
    (hc : 0 < c) (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + whpSpace c U V w n_max)) :
    (impl hc hw hnU hU hV hfit).initTime = 3 + initSetupSteps c w n_max ∧
    3 + initSetupSteps c w n_max ≤ initTimeLinearFactor * n_max + initTimeLinearConst := by
  refine ⟨rfl, ?_⟩
  unfold initSetupSteps initTimeLinearFactor initTimeLinearConst
  split_ifs with hsm
  · omega
  · have hth : whpThreshold c ≤ n_max := Nat.le_of_not_lt hsm
    obtain ⟨htb1, htb2, htb3, _, _, _⟩ := sublinear_table_bits_le hth
    have hM_le : numBucketsWhp n_max ≤ n_max :=
      numBucketsWhp_le ((whpThreshold_pos c).trans_le hth)
    have hps_le : poolSizeWhp n_max ≤ n_max := Nat.sub_le _ _
    have htw : BitPackedDoubleTabulation.topWords w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) ≤
        n_max + 2 :=
      (packedWords_le_bits_add_two hw).trans (Nat.add_le_add_right htb1 2)
    have hbw1 : BitPackedDoubleTabulation.botWords w (dTabWhp c) (bCharWhp n_max) (bWhp n_max) ≤
        n_max + 2 :=
      (packedWords_le_bits_add_two hw).trans (Nat.add_le_add_right htb2 2)
    have hbw2 : BitPackedDoubleTabulation.botWords w (dTabWhp c) (bCharWhp n_max)
        (fpBitsWhp n_max) ≤ n_max + 2 :=
      (packedWords_le_bits_add_two hw).trans (Nat.add_le_add_right htb3 2)
    have hcost_le : initFastCostWhp n_max + 1 ≤ 8 * n_max + 6 := by
      unfold initFastCostWhp; omega
    have hmul_le : realizes_initFastGen.factor * (initFastCostWhp n_max + 1) ≤
        realizes_initFastGen.factor * (8 * n_max + 6) :=
      Nat.mul_le_mul_left _ hcost_le
    have hr1 : BitPackedDoubleTabulation.resampleSteps w (cTabWhp c) (dTabWhp c)
        (bCharWhp n_max) (bWhp n_max) ≤ 10 * n_max + 30 := by
      unfold BitPackedDoubleTabulation.resampleSteps; omega
    have hr2 : BitPackedDoubleTabulation.resampleSteps w (cTabWhp c) (dTabWhp c)
        (bCharWhp n_max) (fpBitsWhp n_max) ≤ 10 * n_max + 30 := by
      unfold BitPackedDoubleTabulation.resampleSteps; omega
    nlinarith

private theorem execWhpSteps_modifies {B : Basis} {r_ds n_par : ℕ}
    {P : SubroutineCode B r_ds n_par} {D : StateTransitionSpec}
    {w base : ℕ} {params : Fin n_par → ℕ} {s₀ : D.State}
    {C : HighProbStateTransitionImpl P D w base params s₀}
    {out : Fin r_ds} {ops : List D.Op}
    {τ τ_final : PMF (WhpSeqOutcome C.Seed D r_ds)} {m₀ : ℕ → ℕ}
    (hex : C.ExecWhpSteps out ops τ τ_final)
    (hinit : ∀ tr ∈ τ.support, Modifies (Block.mk base C.space).footprint m₀ tr.current.data.mem) :
    ∀ tr ∈ τ_final.support, Modifies (Block.mk base C.space).footprint m₀ tr.current.data.mem := by
  induction hex with
  | nil _ => exact hinit
  | @cons o os τ τ_final m_op μ_step hstep _ ih =>
    refine ih fun tr' htr' => ?_
    supp_cases htr' with ⟨tr, htr, p, hp, rfl⟩
    have ht_cur : tr.current ∈ (τ.map WhpSeqOutcome.current).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨tr, htr, rfl⟩
    exact (hinit tr htr).trans_self ((hstep tr.current ht_cur).2.2.2.2 p hp).2.2.2.2

/-- **Headline whole-sequence with-high-probability theorem (`seq_whp`)**:
Starting from zeroed memory on `[base, base + whpSpace c U V w n_max)`, fresh initialization halts
within `(impl ...).initTime + 1` instructions, and across any valid oblivious operation sequence
`ops : List (Dynamic.Op U)` (`ValidHistory (Dictionary.empty U) ops`):
1. every supported branch produces the exact specification state and transcript
   `((Dynamic.spec U V n_max).run (Dictionary.empty U) ops)`, maintains `Rep`, and leaves caller
   memory outside `[base, base + whpSpace c U V w n_max)` untouched (`Modifies`);
2. with probability at least `1 - ops.length * (max n_max 1 : ℝ≥0∞)⁻¹ ^ c`, **every single
   operation** in `ops` executes within `worstCaseTimeWhp c` (`O_c(1)`) deterministic worst-case
   instructions. -/
theorem seq_whp {c U V w n_max base : ℕ}
    (hc : 0 < c) (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + whpSpace c U V w n_max))
    {x : Data rWhp} (ops : List (Dynamic.Op U))
    (hx : x.Bounded w) (hfr : x.regs frontierReg = base)
    (hz : ∀ a ∈ (Block.mk base (whpSpace c U V w n_max)).footprint, x.mem a = 0)
    (hv : (Dynamic.spec U V n_max).ValidHistory (Dictionary.empty U) ops) :
    let C := impl hc hw hnU hU hV hfit
    ∃ (ν₀ : PMF (SeedWhp c U n_max × Data rWhp))
      (τ_final : PMF (WhpSeqOutcome (SeedWhp c U n_max) (Dynamic.spec U V n_max) rWhp)),
      RandHaltsWithin w ((subroutineCode c U V w n_max).initFresh.program outReg) ⟨0, x⟩
        (C.initTime + 1) ∧
      evalRand w ((subroutineCode c U V w n_max).initFresh.program outReg) (C.initTime + 1) ⟨0, x⟩ =
        ν₀.map (fun p => RandCfg.halted (p.2.regs outReg) p.2) ∧
      (∀ p ∈ ν₀.support,
        p.2.Bounded w ∧
        p.2.regs frontierReg = base + whpSpace c U V w n_max ∧
        Rep c U V w n_max base p.1 (Dictionary.empty U) p.2 ∧
        Modifies (Block.mk base (whpSpace c U V w n_max)).footprint x.mem p.2.mem) ∧
      C.ExecWhpSteps outReg ops
        (ν₀.map fun p => WhpSeqOutcome.ofCoupled ⟨p.1, Dictionary.empty U, p.2⟩) τ_final ∧
      (∀ tr ∈ τ_final.support,
        tr.current.state = ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 ∧
        tr.transcript = ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).2 ∧
        Rep c U V w n_max base tr.current.seed
          ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 tr.current.data ∧
        Modifies (Block.mk base (whpSpace c U V w n_max)).footprint x.mem tr.current.data.mem) ∧
      τ_final.toOuterMeasure {tr | worstCaseTimeWhp c < tr.maxSteps} ≤
        (ops.length : ℝ≥0∞) * (max n_max 1 : ℝ≥0∞)⁻¹ ^ c ∧
      1 - (ops.length : ℝ≥0∞) * (max n_max 1 : ℝ≥0∞)⁻¹ ^ c ≤
        τ_final.toOuterMeasure
          {tr | tr.maxSteps ≤ worstCaseTimeWhp c ∧
            tr.transcript = ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).2} := by
  intro C
  obtain ⟨ν₀, τ_final, ⟨hhalts, heval₀, hsupp₀⟩, hex, hsupp_fin, hfail, hsucc⟩ :=
    C.seq_whp_ofFn outReg ops hx hfr (fun j => Fin.elim0 j) hz hv
  have hmod_fin := execWhpSteps_modifies hex (m₀ := x.mem) fun tr htr => by
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htr
    exact (hsupp₀ p hp).2.2.2
  exact ⟨ν₀, τ_final, hhalts, heval₀, hsupp₀, hex, fun tr htr =>
    let ⟨hst, htrans, hrep⟩ := hsupp_fin tr htr
    ⟨hst, htrans, hrep, hmod_fin tr htr⟩, hfail, hsucc⟩

/-- **Polynomial-horizon whole-sequence corollary (`poly_seq_whp`)**:
Instantiating the dictionary at exponent `c + c₀` (`0 < c`) guarantees that starting from `⟨0, x⟩`,
fresh initialization produces `ν₀` in `(impl ...).initTime + 1` steps, every supported trajectory
yields the exact specification state and transcript while preserving caller memory (`Modifies`),
and across any valid oblivious sequence `ops` of polynomial length `ops.length ≤ max n_max 1 ^ c₀`,
every operation in `ops` executes within `worstCaseTimeWhp (c + c₀)` (`O_{c, c₀}(1)`) worst-case
instructions with probability at least `1 - (max n_max 1 : ℝ≥0∞)⁻¹ ^ c`. -/
theorem poly_seq_whp {c c₀ U V w n_max base : ℕ}
    (hc : 0 < c) (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + whpSpace (c + c₀) U V w n_max))
    {x : Data rWhp} (ops : List (Dynamic.Op U))
    (hlen : ops.length ≤ max n_max 1 ^ c₀)
    (hx : x.Bounded w) (hfr : x.regs frontierReg = base)
    (hz : ∀ a ∈ (Block.mk base (whpSpace (c + c₀) U V w n_max)).footprint, x.mem a = 0)
    (hv : (Dynamic.spec U V n_max).ValidHistory (Dictionary.empty U) ops) :
    let C := impl (Nat.add_pos_left hc c₀) hw hnU hU hV hfit
    ∃ (ν₀ : PMF (SeedWhp (c + c₀) U n_max × Data rWhp))
      (τ_final : PMF (WhpSeqOutcome (SeedWhp (c + c₀) U n_max) (Dynamic.spec U V n_max) rWhp)),
      RandHaltsWithin w ((subroutineCode (c + c₀) U V w n_max).initFresh.program outReg) ⟨0, x⟩
        (C.initTime + 1) ∧
      evalRand w ((subroutineCode (c + c₀) U V w n_max).initFresh.program outReg)
        (C.initTime + 1) ⟨0, x⟩ =
        ν₀.map (fun p => RandCfg.halted (p.2.regs outReg) p.2) ∧
      (∀ p ∈ ν₀.support,
        p.2.Bounded w ∧
        p.2.regs frontierReg = base + whpSpace (c + c₀) U V w n_max ∧
        Rep (c + c₀) U V w n_max base p.1 (Dictionary.empty U) p.2 ∧
        Modifies (Block.mk base (whpSpace (c + c₀) U V w n_max)).footprint x.mem p.2.mem) ∧
      C.ExecWhpSteps outReg ops
        (ν₀.map fun p => WhpSeqOutcome.ofCoupled ⟨p.1, Dictionary.empty U, p.2⟩) τ_final ∧
      (∀ tr ∈ τ_final.support,
        tr.current.state = ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 ∧
        tr.transcript = ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).2 ∧
        Rep (c + c₀) U V w n_max base tr.current.seed
          ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 tr.current.data ∧
        Modifies (Block.mk base (whpSpace (c + c₀) U V w n_max)).footprint x.mem
          tr.current.data.mem) ∧
      τ_final.toOuterMeasure {tr | worstCaseTimeWhp (c + c₀) < tr.maxSteps} ≤
        (max n_max 1 : ℝ≥0∞)⁻¹ ^ c ∧
      1 - (max n_max 1 : ℝ≥0∞)⁻¹ ^ c ≤
        τ_final.toOuterMeasure
          {tr | tr.maxSteps ≤ worstCaseTimeWhp (c + c₀) ∧
            tr.transcript = ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).2} := by
  intro C
  obtain ⟨ν₀, τ_final, hhalts, heval₀, hsupp₀, hex, hsupp_fin, hfail, _⟩ :=
    seq_whp (Nat.add_pos_left hc c₀) hw hnU hU hV hfit ops hx hfr hz hv
  have hfail_poly : τ_final.toOuterMeasure {tr | worstCaseTimeWhp (c + c₀) < tr.maxSteps} ≤
      (max n_max 1 : ℝ≥0∞)⁻¹ ^ c := by
    have hcast : ((max n_max 1 : ℕ) : ℝ≥0∞) = max (n_max : ℝ≥0∞) 1 := by
      simpa only [Nat.cast_one] using
        Monotone.map_max (fun _ _ => Nat.cast_le.2) (a := n_max) (b := 1)
    have hp := C.poly_seq_failureProb_le hlen (c := c) (by
      change (max (n_max : ℝ≥0∞) 1)⁻¹ ^ (c + c₀) ≤ _
      rw [hcast])
    exact hfail.trans (by rwa [hcast] at hp)
  have hcompl := Cslib.Probability.PMF.one_sub_le_toOuterMeasure_compl τ_final _ hfail_poly
  refine ⟨ν₀, τ_final, hhalts, heval₀, hsupp₀, hex, hsupp_fin, hfail_poly, hcompl.trans ?_⟩
  exact τ_final.toOuterMeasure_mono fun tr ⟨hle, htr⟩ => ⟨not_lt.mp hle, (hsupp_fin tr htr).2.1⟩

/-- **Headline per-operation with-high-probability theorem after an arbitrary-length prefix
(`reachable_step_whp`)**:
Starting from `⟨0, x⟩` via fresh initialization (`ν₀`) and executing *any* valid oblivious prefix
`ops` (regardless of `ops.length`) to `τ_pref`, preparing the next admissible operation `o` and
running `(subroutineCode c U V w n_max).code.program outReg` halts in clocked `evalRand` within
`worstCaseTimeWhp c + 1` instructions (`O_c(1)`) with probability at least
`1 - (max n_max 1 : ℝ≥0∞)⁻¹ ^ c`, decoding the exact specification result, preserving `Rep`, and
leaving caller memory outside `[base, base + whpSpace c U V w n_max)` untouched relative to both the
prefix state and the caller's initial memory `x.mem` (`Modifies`). -/
theorem reachable_step_whp {c U V w n_max base : ℕ}
    (hc : 0 < c) (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + whpSpace c U V w n_max))
    {x : Data rWhp} (ops : List (Dynamic.Op U)) (o : Dynamic.Op U)
    (hx : x.Bounded w) (hfr : x.regs frontierReg = base)
    (hz : ∀ a ∈ (Block.mk base (whpSpace c U V w n_max)).footprint, x.mem a = 0)
    (hv : (Dynamic.spec U V n_max).ValidHistory (Dictionary.empty U) ops)
    (hvo : (Dynamic.spec U V n_max).valid ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1
      o) :
    let C := impl hc hw hnU hU hV hfit
    ∃ (ν₀ : PMF (SeedWhp c U n_max × Data rWhp))
      (τ_pref : PMF (WhpSeqOutcome (SeedWhp c U n_max) (Dynamic.spec U V n_max) rWhp)),
      RandHaltsWithin w ((subroutineCode c U V w n_max).initFresh.program outReg) ⟨0, x⟩
        (C.initTime + 1) ∧
      evalRand w ((subroutineCode c U V w n_max).initFresh.program outReg) (C.initTime + 1) ⟨0, x⟩ =
        ν₀.map (fun p => RandCfg.halted (p.2.regs outReg) p.2) ∧
      (∀ p ∈ ν₀.support,
        p.2.Bounded w ∧
        p.2.regs frontierReg = base + whpSpace c U V w n_max ∧
        Rep c U V w n_max base p.1 (Dictionary.empty U) p.2 ∧
        Modifies (Block.mk base (whpSpace c U V w n_max)).footprint x.mem p.2.mem) ∧
      C.ExecWhpSteps outReg ops
        (ν₀.map fun p => WhpSeqOutcome.ofCoupled ⟨p.1, Dictionary.empty U, p.2⟩) τ_pref ∧
      (∀ tr ∈ τ_pref.support,
        tr.current.state = ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 ∧
        tr.transcript = ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).2 ∧
        Rep c U V w n_max base tr.current.seed
          ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 tr.current.data ∧
        Modifies (Block.mk base (whpSpace c U V w n_max)).footprint x.mem tr.current.data.mem) ∧
      1 - (max n_max 1 : ℝ≥0∞)⁻¹ ^ c ≤
        ((τ_pref.map fun tr => (tr.current.seed, tr.current.data)).bind fun p =>
          evalRand w ((subroutineCode c U V w n_max).code.program outReg)
            (worstCaseTimeWhp c + 1) ⟨0, C.prepare o p.2⟩).toOuterMeasure
          {cfg | ∃ (p q : SeedWhp c U n_max × Data rWhp),
            p ∈ (τ_pref.map fun tr => (tr.current.seed, tr.current.data)).support ∧
            cfg = .halted (q.2.regs outReg) q.2 ∧
            decode o q.2.regs =
              some ((Dynamic.spec U V n_max).stepFn
                ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 o).2 ∧
            Rep c U V w n_max base q.1
              ((Dynamic.spec U V n_max).stepFn
                ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 o).1 q.2 ∧
            q.2.Bounded w ∧
            Modifies (Block.mk base (whpSpace c U V w n_max)).footprint p.2.mem q.2.mem ∧
            Modifies (Block.mk base (whpSpace c U V w n_max)).footprint x.mem q.2.mem} := by
  intro C
  have hv_rel : (Dynamic.spec U V n_max).ValidOpSeq (Dictionary.empty U) ops :=
    ((Dynamic.spec U V n_max).validOpSeq_iff_validHistory (Dictionary.empty U) ops).mpr hv
  obtain ⟨ν₀, τ_pref, ⟨hhalts₀, heval₀, hsupp₀⟩, hex, hrep_pref, hseed_pref, _, _⟩ :=
    C.seq_whp outReg ops hx hfr (fun j => Fin.elim0 j) hz hv_rel
  have htr_eq := hex.transcript_eq_ofFn (s := Dictionary.empty U) (acc := []) fun tr htr => by
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htr
    exact ⟨rfl, rfl⟩
  have hmod_pref := execWhpSteps_modifies hex (m₀ := x.mem) fun tr htr => by
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htr
    exact (hsupp₀ p hp).2.2.2
  let ν_cur : PMF (SeedWhp c U n_max × Data rWhp) :=
    τ_pref.map fun tr => (tr.current.seed, tr.current.data)
  have hseed_cur : ∀ θ, (ν_cur.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ := fun θ => by
    have heq : ν_cur.map Prod.fst =
        (τ_pref.map WhpSeqOutcome.current).map SeedCoupled.CoupledState.seed := by
      simp only [ν_cur, PMF.map_comp]; rfl
    exact heq ▸ hseed_pref θ
  have hrep_cur : ∀ p ∈ ν_cur.support,
      C.ghostRep (C.ghostRun C.ghostInit ops) p.1
        ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 p.2 := fun p hp => by
    obtain ⟨tr, htr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact (htr_eq tr htr).1 ▸ hrep_pref tr htr
  have hstep := C.step_whp_ofFn outReg o ν_cur hvo hseed_cur hrep_cur
  refine ⟨ν₀, τ_pref, hhalts₀, heval₀, hsupp₀, hex, fun tr htr => ?_,
    hstep.trans (MeasureTheory.measure_mono fun cfg hcfg => ?_)⟩
  · obtain ⟨hs_tr, htrans_tr⟩ := htr_eq tr htr
    rw [List.nil_append] at htrans_tr
    exact ⟨hs_tr, htrans_tr, ⟨C.ghostRun C.ghostInit ops, hs_tr ▸ hrep_pref tr htr⟩,
      hmod_pref tr htr⟩
  · obtain ⟨p, q, hp, rfl, hdec, hgrep, hbdd, hmod_pq⟩ := hcfg
    obtain ⟨tr, htr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact ⟨(tr.current.seed, tr.current.data), q, hp, rfl, hdec, ⟨_, hgrep⟩, hbdd, hmod_pq,
      (hmod_pref tr htr).trans_self hmod_pq⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
