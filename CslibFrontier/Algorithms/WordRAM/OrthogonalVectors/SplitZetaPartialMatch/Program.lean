/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.QueryExpand
import CslibFrontier.Algorithms.WordRAM.Yates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split-Ternary-Zeta `#PartialMatch` Word-RAM Programs, `pmToOV` Bridge, and Subquadratic Bounds

Assembles the shared preprocessing (`TernaryYates`) and query-expansion (`QueryExpand`) phases into
the parameterized and autonomous width-blind deterministic `Basis.standard` Word-RAM `#PartialMatch`
solvers, proves exactness and streaming `MultiTapeTM` complexity of the `2d`-coordinate reduction
`pmToOV`, and establishes the quantitative subquadratic runtime bound for `d ≤ c log₂ N`
(`c < log₃ 6 ≈ 1.6309`).

## Main results

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.orthogonal_pmEmbed_iff`,
  `sharpPartialMatch_eq_sharpOV_pmToOV`, `pmToOV_mem_OV_iff`, `dim_pmToOV_le`: exactness and
  dimension bound of `pmToOV`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_computableInO_pmToOV`: single-pass streaming
  `MultiTapeTM` bound for `pmToOV`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.splitZeta_optimal_time_le_rpow`,
  `splitZeta_exponent_lt_two`: explicit `O((d + 2) · N ^ max 1 (1 + c - log_3 2))` subquadratic
  bound for `c < log_3 6`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpPartialMatch_splitZeta_program`:
  parameterized width-blind deterministic `Program .standard` computing `sharpPartialMatch`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpPartialMatch_subquad_program`:
  autonomous width-blind deterministic `Program .standard` computing `sharpPartialMatch` with
  on-chip optimal split selection.

## Implementation notes

* Both top-level solvers delegate to the shared core `splitZetaCoreProg`, differing only in the
  flat header layout (`[d, d₁, n, q]` at data offset `5` vs. `[d, n, q]` with on-chip `optSplitProg`
  at data offset `4`).
* All top-level safety predicates (`SplitCoreSafe`, `SplitZetaFlatSafe`, `SplitZetaAutoSafe`) are
  `Prop`-valued `structure`s with named fields, eliminating nested `∧`-projection chains in
  `realize` proofs.
* Keeping the `pmToOV` reduction theorems, quantitative bounds, and split-ternary-zeta Word-RAM
  solvers in one module allows downstream result-registry entries to cite them from a single
  defining module.
-/

public section

namespace Cslib.Algorithms.WordRAM.OrthogonalVectors

open Cslib.Complexity Cslib.WordRAM

attribute [local wram_arith] PartialMatchInstance.wordBound PartialMatchInstance.FitsWidth
  PartialMatchInstance.autoWordBound PartialMatchInstance.AutoFitsWidth

section SplitZetaProgramImpl

open Cslib.BitString Cslib.DataStructure Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.FramedLoop
open Cslib.Algorithms.WordRAM
open Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal

/-! ### Shared `splitZetaCoreProg` and its exact realization -/

private structure SplitCoreArgs where
  d : ℕ
  d1 : ℕ
  n : ℕ
  q : ℕ
  dataBase : ℕ

private word_enc_structure encSplitCoreArgs : SplitCoreArgs where
  d : wordWords, d1 : wordWords, n : wordWords, q : wordWords, dataBase : wordWords

private instance : WordEncoding SplitCoreArgs := ⟨5, encSplitCoreArgs⟩

private def splitZetaCoreProg (a : SplitCoreArgs) : Memory.Prog ℕ := do
  let d1 ← pure (min a.d1 a.d)
  let d2 ← pure (a.d - d1)
  let pow3D1 ← powProg (3, d1)
  let pow2D2 ← Yates.pow2Prog d2
  let tableSize ← pure (pow3D1 * pow2D2)
  let baseG ← Memory.alloc tableSize
  let bufBase ← Memory.allocDirty pow2D2
  let outLen ← pure (a.q + 1)
  let outBase ← Memory.allocDirty outLen
  forRangeProg pmScatterBody ⟨a.d, d1, d2, a.dataBase, pow2D2, baseG⟩ a.n
  let third ← pure (tableSize / 3)
  let _ ← iterate pmTernOuterStep ⟨baseG, third⟩ d1 pow2D2
  Memory.write outBase a.q
  let qDataBase ← pure (a.dataBase + a.n * a.d)
  forRangeProg pmQueryBody
    ⟨a.d, d1, d2, qDataBase, pow2D2, baseG, bufBase, outBase⟩ a.q
  pure outBase

private abbrev coreD1 (a : SplitCoreArgs) : ℕ := min a.d1 a.d
private abbrev coreD2 (a : SplitCoreArgs) : ℕ := a.d - coreD1 a

private abbrev corePow3 (a : SplitCoreArgs) (s : Memory.State) : ℕ :=
  (Memory.spec 0).clientResult s (powProg (3, coreD1 a))

private abbrev coreS1 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState s (powProg (3, coreD1 a))

private abbrev corePow2 (a : SplitCoreArgs) (s : Memory.State) : ℕ :=
  (Memory.spec 0).clientResult (coreS1 a s) (Yates.pow2Prog (coreD2 a))

private abbrev coreS2 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (coreS1 a s) (Yates.pow2Prog (coreD2 a))

private abbrev coreTableSize (a : SplitCoreArgs) (s : Memory.State) : ℕ :=
  corePow3 a s * corePow2 a s

private abbrev coreBaseG (a : SplitCoreArgs) (s : Memory.State) : ℕ :=
  (coreS2 a s).frontier

private abbrev coreS3 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  ⟨clear (coreS2 a s).mem (coreBaseG a s) (coreTableSize a s),
    coreBaseG a s + coreTableSize a s⟩

private abbrev coreBufBase (a : SplitCoreArgs) (s : Memory.State) : ℕ :=
  (coreS3 a s).frontier

private abbrev coreOutBase (a : SplitCoreArgs) (s : Memory.State) : ℕ :=
  coreBufBase a s + corePow2 a s

private abbrev coreS5 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  ⟨(coreS3 a s).mem, coreOutBase a s + (a.q + 1)⟩

private abbrev coreS6 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (coreS5 a s)
    (forRangeProg pmScatterBody
      ⟨a.d, coreD1 a, coreD2 a, a.dataBase, corePow2 a s, coreBaseG a s⟩ a.n)

private abbrev coreS7 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (coreS6 a s)
    (iterate pmTernOuterStep ⟨coreBaseG a s, coreTableSize a s / 3⟩ (coreD1 a) (corePow2 a s))

private abbrev coreS8 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  ⟨Function.update (coreS7 a s).mem (coreOutBase a s) a.q, (coreS7 a s).frontier⟩

private structure SplitCoreSafe (w : ℕ) (a : SplitCoreArgs) (s : Memory.State) : Prop where
  fitsThree : Fits w 3
  pow3Safe : PowProgSafe w (3, coreD1 a) s
  pow2Safe : Yates.Pow2ProgSafe w (coreD2 a) (coreS1 a s)
  tableSizeFits : Fits w (coreTableSize a s)
  outLenFits : Fits w (a.q + 1)
  scatterSafe : forRangeSafe pmScatterBody PMScatterBodySafe w
    ⟨a.d, coreD1 a, coreD2 a, a.dataBase, corePow2 a s, coreBaseG a s⟩ a.n (coreS5 a s)
  yatesSafe : iterationSafe pmTernOuterStep PMTernOuterStepSafe w
    ⟨coreBaseG a s, coreTableSize a s / 3⟩ (coreD1 a) (corePow2 a s) (coreS6 a s)
  qDataBaseFits : Fits w (a.dataBase + a.n * a.d)
  querySafe : forRangeSafe pmQueryBody PMQueryBodySafe w
    ⟨a.d, coreD1 a, coreD2 a, a.dataBase + a.n * a.d, corePow2 a s,
      coreBaseG a s, coreBufBase a s, coreOutBase a s⟩ a.q (coreS8 a s)

private theorem splitZetaCoreProg_realizes :
    Realizes .exact splitZetaCoreProg encSplitCoreArgs wordWords
      SplitCoreSafe (fun a _ => a.d) := by
  unfold splitZetaCoreProg
  realize [powProg_realizes, Yates.pow2Prog_realizes,
    forRangeProg_pmScatterBody_realizes, pmTernOuterStep_realizes,
    forRangeProg_pmQueryBody_realizes]
  all_goals
    first
    | exact min_le_right _ _ | exact h.fitsThree | exact h.pow3Safe | exact h.pow2Safe
    | exact h.tableSizeFits | exact h.outLenFits | exact h.scatterSafe
    | exact iterationSafe_imp h.yatesSafe (fun _ => rfl) (fun _ _ hs => hs)
    | exact h.qDataBaseFits | exact h.querySafe | omega | simp [iterationWork_zero]

/-! ### Budget bound and core `FramedTriple` specification -/

private theorem splitZetaCoreProg_spec (I : PartialMatchInstance) (hdr : List ℕ) (d1 : ℕ)
    (hd1 : d1 ≤ pmEffectiveDim I) {w : ℕ} (hhdr : hdr.length ≤ 7)
    (hfr0 : (Memory.State.init (hdr ++
      (I.db.flatMap fun x => (List.range (pmEffectiveDim I)).map fun k => (x.getD k false).toNat) ++
      (I.queries.flatMap fun u => (List.range (pmEffectiveDim I)).map fun k =>
        match u.getD k .star with | .zero => 0 | .one => 1 | .star => 2))).frontier =
      1 + hdr.length + (I.db.length + I.queries.length) * pmEffectiveDim I)
    (hfit_raw : Fits w (8 * (3 ^ d1 * 2 ^ (pmEffectiveDim I - d1) +
      (I.db.length + I.queries.length + 1) * (pmEffectiveDim I + 2) + 32))) :
    let d := pmEffectiveDim I
    let s₀ := Memory.State.init (hdr ++
      (I.db.flatMap fun x => (List.range d).map fun k => (x.getD k false).toNat) ++
      (I.queries.flatMap fun u => (List.range d).map fun k =>
        match u.getD k .star with | .zero => 0 | .one => 1 | .star => 2))
    SplitCoreSafe w ⟨d, d1, I.db.length, I.queries.length, 1 + hdr.length⟩ s₀ ∧
      Memory.FramedTriple w s₀
        (splitZetaCoreProg ⟨d, d1, I.db.length, I.queries.length, 1 + hdr.length⟩)
        (8 * (I.db.length * (d + 1) + (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) +
          I.queries.length * (d + 2 ^ (d - d1) + 1) + 1))
        Set.univ fun r t =>
          outputList t.mem r = sharpPartialMatch I ∧
            Fits w (r + (sharpPartialMatch I).length) := by
  intro d s₀
  set d2 := d - d1
  set tableSize := 3 ^ d1 * 2 ^ d2
  set dataBase := 1 + hdr.length
  obtain ⟨hmem_db, hmem_q⟩ := Internal.init_mem_flatBlock hdr I.db I.queries d
    (fun x r => (x.getD r false).toNat)
    (fun u r => match u.getD r .star with | .zero => 0 | .one => 1 | .star => 2)
  have hp2_le_tbl : 2 ^ d2 ≤ tableSize := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have hp3_le_tbl : 3 ^ d1 ≤ tableSize := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  let baseG := s₀.frontier
  let outBase := baseG + tableSize + 2 ^ d2
  have hwb_exp : (I.db.length + I.queries.length + 1) * (d + 2) =
      (I.db.length + I.queries.length) * d + 2 * (I.db.length + I.queries.length) + d + 2 := by ring
  have hfit_allocOut : Fits w (outBase + (I.queries.length + 1)) := by
    dsimp only [outBase, baseG]
    fits [hfr0, hwb_exp]
  have hfit_3 : Fits w 3 := by fits
  obtain ⟨hp1_safe, hp1⟩ := powProg_spec (w := w) 3 d1 (by decide) s₀ (by wram_omega) (by fits)
  obtain ⟨hp2_safe, hp2⟩ := Yates.pow2Prog_spec (w := w) d2 s₀ (by fits)
  have hp1_post := by simpa only [clientResult_width, clientState_width] using hp1.post
  have hp2_post := by simpa only [clientResult_width, clientState_width] using hp2.post
  obtain ⟨hsc_safe, hyt_safe, hsc, hyt, hs₇_fr, hs₇_G, hs₇_lo⟩ :=
    pmScatter_ternYates_spec I d1 dataBase baseG s₀
      ⟨clear s₀.mem baseG tableSize, outBase + (I.queries.length + 1)⟩ hd1 rfl
      (by wram_omega) hfr0 hmem_db hfit_3 (by fits) (by fits [hwb_exp])
  obtain ⟨hq_safe, hq_ft⟩ := pmQuery_spec I d1 dataBase baseG (baseG + tableSize) outBase hd1
    ⟨Function.update _ outBase I.queries.length, _⟩ rfl rfl hs₇_fr
    (Function.update_self _ _ _) hfr0.ge
    (fun j hj k hk => by
      have hlt_G : dataBase + I.db.length * d + j * d + k < baseG := by
        nlinarith [hfr0, Nat.mul_comm j d ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj hk]
      exact ((Function.update_of_ne (by omega) _ _).trans (hs₇_lo _ hlt_G)).trans
        ((hmem_q j hj k hk).trans (by cases I.queries[j].getD k .star <;> rfl)))
    (fun idx hidx => (Function.update_of_ne (by wram_omega) _ _).trans (hs₇_G idx hidx))
    hfit_3 hfit_allocOut (by fits [hwb_exp])
  obtain ⟨_, t_end, -, -, hq_eq, -, ht_out0, ht_elem⟩ := hq_ft.exists_eq
  refine ⟨?_, ?_⟩
  · constructor
    all_goals
      try simp only [coreS8, coreS7, coreS6, coreS5, coreOutBase, coreBufBase, coreBaseG,
        coreTableSize, coreS2, corePow2, coreS1, corePow3, coreD2, coreD1,
        min_eq_left (b := d) hd1, d2, hp1_post.1, hp1_post.2, hp2_post.1, hp2_post.2]
      first
      | exact hfit_3 | exact hp1_safe | exact hp2_safe | exact hsc_safe
      | exact hyt_safe | exact hq_safe | fits [hwb_exp]
  simp only [splitZetaCoreProg, pure_bind, min_eq_left (b := d) hd1]
  refine Memory.FramedTriple.mono (hQ := fun _ _ => id)
    (c := d1 + tableSize + 4 + (d + 3) * I.db.length + (1 + 3 * (tableSize / 3)) * d1 +
      4 * (d + 2 ^ d2 + 1) * I.queries.length) ?_ ?_
  · dsimp only [d, d2, tableSize] at hp1 hp2 hsc hyt hq_eq ⊢
    framed_walk
    exact ⟨outputList_eq_of_mem_getD (by simpa [sharpPartialMatch, outBase] using ht_out0)
      (fun j hj => ht_elem j (by simpa [sharpPartialMatch] using hj)),
      by simpa only [sharpPartialMatch, List.length_map] using
        hfit_allocOut.of_le (Nat.add_le_add_left (Nat.le_succ _) outBase)⟩
  · rw [mul_assoc (d1 + 1)]
    change _ ≤ 8 * (I.db.length * (d + 1) + (d1 + 1) * tableSize +
      I.queries.length * (d + 2 ^ d2 + 1) + 1)
    nlinarith [Nat.mul_div_le tableSize 3,
      show 1 ≤ tableSize from Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos d2)]

/-! ### Flat and autonomous top-level wrappers -/

private structure FlatHeader where
  d : ℕ
  d1 : ℕ
  n : ℕ
  q : ℕ

private word_enc_structure encFlatHeader : FlatHeader where
  d : wordWords, d1 : wordWords, n : wordWords, q : wordWords

private instance : WordEncoding FlatHeader := ⟨4, encFlatHeader⟩

private def splitZetaFlatProg (hdr : FlatHeader) : Memory.Prog ℕ :=
  splitZetaCoreProg ⟨hdr.d, hdr.d1, hdr.n, hdr.q, 5⟩

private structure SplitZetaFlatSafe (w : ℕ) (hdr : FlatHeader) (s : Memory.State) : Prop where
  fitsFive : Fits w 5
  coreSafe : SplitCoreSafe w ⟨hdr.d, hdr.d1, hdr.n, hdr.q, 5⟩ s

private theorem splitZetaFlatProg_realizes :
    Realizes .exact splitZetaFlatProg encFlatHeader wordWords
      SplitZetaFlatSafe (fun hdr _ => hdr.d) := by
  unfold splitZetaFlatProg
  realize [splitZetaCoreProg_realizes]
  · exact h.fitsFive
  · exact h.coreSafe

private def splitZetaAutoProg (hdr : OVHeader) : Memory.Prog ℕ := do
  let d1 ← optSplitProg (hdr.d, hdr.nB)
  splitZetaCoreProg ⟨hdr.d, d1, hdr.nA, hdr.nB, 4⟩

private structure SplitZetaAutoSafe (w : ℕ) (hdr : OVHeader) (s : Memory.State) : Prop where
  fitsFour : Fits w 4
  optSplitSafe : OptSplitProgSafe w (hdr.d, hdr.nB) s
  coreSafe : SplitCoreSafe w
    ⟨hdr.d, (Memory.spec 0).clientResult s (optSplitProg (hdr.d, hdr.nB)), hdr.nA, hdr.nB, 4⟩
    ((Memory.spec 0).clientState s (optSplitProg (hdr.d, hdr.nB)))

private theorem splitZetaAutoProg_realizes :
    Realizes .exact splitZetaAutoProg encOVHeader wordWords
      SplitZetaAutoSafe (fun hdr _ => hdr.d) := by
  unfold splitZetaAutoProg
  realize [optSplitProg_realizes, splitZetaCoreProg_realizes]
  · exact h.optSplitSafe
  · exact h.fitsFour
  · exact h.coreSafe

private theorem dim_le_splitZeta_table {d d1 : ℕ} (hd1 : d1 ≤ d) :
    d ≤ (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) := by
  have htbl : 1 ≤ 3 ^ d1 * 2 ^ (d - d1) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
  have h2 : d - d1 < 3 ^ d1 * 2 ^ (d - d1) :=
    Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have : d1 + (d - d1) = d := Nat.add_sub_of_le hd1
  rw [mul_assoc (d1 + 1)]
  nlinarith

end SplitZetaProgramImpl

/-- **Native width-blind deterministic `Basis.standard` Word-RAM `#PartialMatch` solver**
at caller-chosen split `d₁ = min splitDim (pmEffectiveDim I)`, running in
`C * (|db| * (d + 1) + (d₁ + 1) * 3 ^ d₁ * 2 ^ (d - d₁) + |queries| * (d + 2 ^ (d - d₁) + 1) + 1)`
instructions (`¬prog.ReadsWidth`, `prog.IsRandFree`). -/
theorem exists_sharpPartialMatch_splitZeta_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ (p : PartialMatchInstance × ℕ) => p.1.encodeFlat p.2)
        (fun p _ =>
          C * (p.1.db.length * (pmEffectiveDim p.1 + 1) +
            (min p.2 (pmEffectiveDim p.1) + 1) * 3 ^ min p.2 (pmEffectiveDim p.1) *
              2 ^ (pmEffectiveDim p.1 - min p.2 (pmEffectiveDim p.1)) +
            p.1.queries.length *
              (pmEffectiveDim p.1 + 2 ^ (pmEffectiveDim p.1 - min p.2 (pmEffectiveDim p.1)) + 1) +
            1))
        (fun p w => p.1.FitsWidth p.2 w)
        (fun p => sharpPartialMatch p.1) := by
  obtain ⟨r, C₀, prog, hnw, hrf, hcomp⟩ := Internal.exists_standard_list_program_of_realizes
    splitZetaFlatProg_realizes
    (fun p : PartialMatchInstance × ℕ =>
      (⟨pmEffectiveDim p.1, min p.2 (pmEffectiveDim p.1), p.1.db.length, p.1.queries.length⟩ :
        FlatHeader))
    (fun p => p.1.encodeFlat p.2) (fun p w => p.1.FitsWidth p.2 w)
    (fun p =>
      8 * (p.1.db.length * (pmEffectiveDim p.1 + 1) +
        (min p.2 (pmEffectiveDim p.1) + 1) * 3 ^ min p.2 (pmEffectiveDim p.1) *
          2 ^ (pmEffectiveDim p.1 - min p.2 (pmEffectiveDim p.1)) +
        p.1.queries.length *
          (pmEffectiveDim p.1 + 2 ^ (pmEffectiveDim p.1 - min p.2 (pmEffectiveDim p.1)) + 1) + 1))
    (fun p => sharpPartialMatch p.1)
    (fun p j => by fin_cases j <;> rfl) (fun p => by simp [PartialMatchInstance.encodeFlat])
    (fun p {w} hfit => by
      rw [PartialMatchInstance.length_encodeFlat]
      have hmul : (p.1.db.length + p.1.queries.length) * pmEffectiveDim p.1 ≤
          (p.1.db.length + p.1.queries.length + 1) * (pmEffectiveDim p.1 + 2) := by nlinarith
      wram_omega)
    (fun _ => by omega)
    (fun p => by
      have := dim_le_splitZeta_table (min_le_right p.2 (pmEffectiveDim p.1))
      dsimp only
      omega)
    (fun p {w} {_} hfit hS => by
      subst hS
      have hspec := splitZetaCoreProg_spec p.1
        [pmEffectiveDim p.1, min p.2 (pmEffectiveDim p.1), p.1.db.length, p.1.queries.length]
        (min p.2 (pmEffectiveDim p.1)) (min_le_right _ _) (by simp)
        (by
          change (Cslib.DataStructure.Memory.State.init (p.1.encodeFlat p.2)).frontier = _
          simp only [Cslib.DataStructure.Memory.State.init, p.1.length_encodeFlat,
            List.length_cons, List.length_nil]
          omega)
        hfit
      exact ⟨⟨by wram_omega, hspec.1⟩, hspec.2⟩)
  exact ⟨r, 8 * C₀, prog, hnw, hrf,
    hcomp.mono (fun _ _ => by rw [mul_left_comm, ← mul_assoc]) fun _ _ h => h⟩

/-- **Autonomous native width-blind deterministic `Basis.standard` Word-RAM `#PartialMatch`
solver:** computes `d₁ = I.optimalSplitDim = min d ⌊log_3 (max 1 |queries|)⌋` on-chip from
`I.encodeAutoFlat` without caller-supplied split advice, running in
`C * (|db| * (d + 1) + (d₁ + 1) * 3 ^ d₁ * 2 ^ (d - d₁) + |queries| * (d + 2 ^ (d - d₁) + 1) + 1)`
instructions. -/
theorem exists_sharpPartialMatch_subquad_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => I.encodeAutoFlat)
        (fun I _ =>
          C * (I.db.length * (pmEffectiveDim I + 1) +
            (I.optimalSplitDim + 1) * 3 ^ I.optimalSplitDim *
              2 ^ (pmEffectiveDim I - I.optimalSplitDim) +
            I.queries.length *
              (pmEffectiveDim I + 2 ^ (pmEffectiveDim I - I.optimalSplitDim) + 1) + 1))
        PartialMatchInstance.AutoFitsWidth
        sharpPartialMatch := by
  obtain ⟨r, C₀, prog, hnw, hrf, hcomp⟩ := Internal.exists_standard_list_program_of_realizes
    splitZetaAutoProg_realizes
    (fun I : PartialMatchInstance =>
      (⟨pmEffectiveDim I, I.db.length, I.queries.length⟩ : Internal.OVHeader))
    PartialMatchInstance.encodeAutoFlat PartialMatchInstance.AutoFitsWidth
    (fun I =>
      10 * (I.db.length * (pmEffectiveDim I + 1) +
        (I.optimalSplitDim + 1) * 3 ^ I.optimalSplitDim *
          2 ^ (pmEffectiveDim I - I.optimalSplitDim) +
        I.queries.length *
          (pmEffectiveDim I + 2 ^ (pmEffectiveDim I - I.optimalSplitDim) + 1) + 1))
    sharpPartialMatch
    (fun I j => by fin_cases j <;> rfl) (fun I => by simp [PartialMatchInstance.encodeAutoFlat])
    (fun I {w} hfit => by
      rw [PartialMatchInstance.length_encodeAutoFlat]
      have hmul : (I.db.length + I.queries.length) * pmEffectiveDim I ≤
          (I.db.length + I.queries.length + 1) * (pmEffectiveDim I + 2) := by nlinarith
      wram_omega)
    (fun _ => by omega)
    (fun I => by
      have := dim_le_splitZeta_table (d := pmEffectiveDim I) (d1 := I.optimalSplitDim)
        (min_le_left _ _)
      dsimp only
      omega)
    (fun I {w} {_} hfit hS => by
      subst hS
      set d := pmEffectiveDim I
      set s₀ := Cslib.DataStructure.Memory.State.init I.encodeAutoFlat
      have hfr0 : s₀.frontier = 4 + (I.db.length + I.queries.length) * d := by
        simp only [s₀, d, Cslib.DataStructure.Memory.State.init, I.length_encodeAutoFlat]
        omega
      have hwb_lin : d + I.queries.length ≤ (I.db.length + I.queries.length + 1) * (d + 2) := by
        nlinarith
      obtain ⟨hopt_safe, hopt_ft⟩ := Internal.optSplitProg_spec (w := w) d I.queries.length s₀
        (by omega) (by wram_omega) (by wram_omega)
      have hopt_post := hopt_ft.post
      rw [Cslib.WordRAM.Realization.clientResult_width,
        Cslib.WordRAM.Realization.clientState_width] at hopt_post
      obtain ⟨hcore_safe, hcore_ft⟩ := splitZetaCoreProg_spec I [d, I.db.length, I.queries.length]
        I.optimalSplitDim (min_le_left _ _) (by simp) hfr0 hfit
      change SplitCoreSafe w
        ⟨d, I.optimalSplitDim, I.db.length, I.queries.length, 4⟩ s₀ at hcore_safe
      refine ⟨⟨by wram_omega, hopt_safe, by
        simpa only [hopt_post.1, hopt_post.2, PartialMatchInstance.optimalSplitDim] using
          hcore_safe⟩, ?_⟩
      unfold splitZetaAutoProg
      refine (Cslib.DataStructure.Memory.FramedTriple.call_eq
        (k := fun d1 => splitZetaCoreProg ⟨d, d1, I.db.length, I.queries.length, 4⟩)
        hopt_ft (Set.subset_univ _) hcore_ft).mono ?_ fun _ _ => id
      have := dim_le_splitZeta_table (d := d) (d1 := I.optimalSplitDim) (min_le_left _ _)
      dsimp only [d] at this ⊢
      omega)
  exact ⟨r, 10 * C₀, prog, hnw, hrf,
    hcomp.mono (fun _ _ => by rw [mul_left_comm, ← mul_assoc]) fun _ _ h => h⟩


/-! ## 1. `pmToOV` exactness, dimension bound, and streaming `MultiTapeTM` complexity -/

section DimDoubling

open Turing.MultiTapeTM

private theorem length_pmEmbedPoint (d : ℕ) (x : List Bool) :
    (pmEmbedPoint d x).length = 2 * d := by
  simp [pmEmbedPoint, List.length_flatMap, List.map_const', mul_comm]

private theorem length_pmEmbedQuery (d : ℕ) (u : List WildcardSym) :
    (pmEmbedQuery d u).length = 2 * d := by
  rw [pmEmbedQuery, List.length_flatMap,
    List.map_congr_left (g := fun _ => 2) fun k _ => by cases u.getD k .star <;> rfl]
  simp [mul_comm]

private theorem orthogonal_append_iff {a₁ a₂ b₁ b₂ : List Bool} (hlen : a₁.length = b₁.length) :
    OV.Orthogonal (a₁ ++ a₂) (b₁ ++ b₂) ↔ OV.Orthogonal a₁ b₁ ∧ OV.Orthogonal a₂ b₂ := by
  have hget (l₁ l₂ : List Bool) (i : ℕ) : (l₁ ++ l₂).getD i false =
      if i < l₁.length then l₁.getD i false else l₂.getD (i - l₁.length) false := by
    split_ifs with h
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (not_lt.mp h)]
  refine ⟨fun h => ⟨fun i => ?_, fun j => ?_⟩, fun ⟨h₁, h₂⟩ i => ?_⟩
  · by_cases hi : i < a₁.length
    · simpa only [hget, hi, hlen ▸ hi, ↓reduceIte] using h i
    · exact Or.inl (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)])
  · simpa only [hget, Nat.not_lt.mpr (Nat.le_add_right _ _), hlen, Nat.add_sub_cancel_left,
      ↓reduceIte] using h (a₁.length + j)
  · simp only [hget, ← hlen]
    split_ifs with hi
    · exact h₁ i
    · exact h₂ (i - a₁.length)

private theorem orthogonal_pair_iff (b : Bool) (s : WildcardSym) :
    OV.Orthogonal [!b, b]
      (match s with | .zero => [false, true] | .one => [true, false] | .star => [false, false]) ↔
      (match s with | .zero => b = false | .one => b = true | .star => True) := by
  cases b <;> cases s <;> decide

private theorem orthogonal_pmEmbed_iff_lt (d : ℕ) (x : List Bool) (u : List WildcardSym) :
    OV.Orthogonal (pmEmbedPoint d x) (pmEmbedQuery d u) ↔
      ∀ i < d, match u.getD i .star with
        | .zero => x.getD i false = false
        | .one => x.getD i false = true
        | .star => True := by
  induction d with
  | zero => simp [pmEmbedPoint, pmEmbedQuery, OV.Orthogonal]
  | succ d ih =>
    have hq : pmEmbedQuery (d + 1) u = pmEmbedQuery d u ++
        (match u.getD d .star with
          | .zero => [false, true] | .one => [true, false] | .star => [false, false]) := by
      simp only [pmEmbedQuery, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rfl
    rw [show pmEmbedPoint (d + 1) x = pmEmbedPoint d x ++ [!x.getD d false, x.getD d false] by
        simp [pmEmbedPoint, List.range_succ], hq,
      orthogonal_append_iff ((length_pmEmbedPoint d x).trans (length_pmEmbedQuery d u).symm),
      orthogonal_pair_iff, ih, Nat.forall_lt_succ_right]

/-- **Pointwise exactness of the `2d`-coordinate embedding.** Whenever `u.length ≤ d`, the embedded
vectors `pmEmbedPoint d x` and `pmEmbedQuery d u` are orthogonal iff `MatchesWildcard x u`. -/
theorem orthogonal_pmEmbed_iff {d : ℕ} {x : List Bool} {u : List WildcardSym}
    (hu : u.length ≤ d) :
    OV.Orthogonal (pmEmbedPoint d x) (pmEmbedQuery d u) ↔ MatchesWildcard x u := by
  rw [orthogonal_pmEmbed_iff_lt]
  refine ⟨fun h i hi => h i (lt_of_lt_of_le hi hu), fun h i _ => ?_⟩
  rcases lt_or_ge i u.length with hi | hi
  · exact h i hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
    trivial

/-- **Exactness of `pmToOV` for per-query counting (`#PartialMatch = #OV ∘ pmToOV`).** -/
theorem sharpPartialMatch_eq_sharpOV_pmToOV (I : PartialMatchInstance) :
    sharpPartialMatch I = sharpOV (pmToOV I) := by
  simp only [sharpPartialMatch, sharpOV, pmToOV, List.map_map]
  refine List.map_congr_left fun u hu => ?_
  rw [Function.comp_apply, List.countP_map]
  exact List.countP_congr fun _ _ => by
    simp only [Function.comp_apply, decide_eq_true_eq]
    exact (orthogonal_pmEmbed_iff
      ((le_listMax (f := List.length) hu).trans (le_max_right _ _))).symm

/-- **Exactness of `pmToOV` for decision membership (`pmToOV I ∈ OV ↔ I ∈ PartialMatch`).** -/
theorem pmToOV_mem_OV_iff (I : PartialMatchInstance) :
    pmToOV I ∈ OV ↔ I ∈ PartialMatch := by
  simp only [OV, PartialMatch, pmToOV, Set.mem_ofPred_eq, List.mem_map]
  refine ⟨fun ⟨_, ⟨x, hx, h1⟩, _, ⟨u, hu, h2⟩, horth⟩ =>
      ⟨x, hx, u, hu, (orthogonal_pmEmbed_iff ((le_listMax (f := List.length) hu).trans
        (le_max_right _ _))).mp (h1 ▸ h2 ▸ horth)⟩,
    fun ⟨x, hx, u, hu, hm⟩ =>
      ⟨_, ⟨x, hx, rfl⟩, _, ⟨u, hu, rfl⟩, (orthogonal_pmEmbed_iff
        ((le_listMax (f := List.length) hu).trans (le_max_right _ _))).mpr hm⟩⟩

/-- **Dimension bound for `pmToOV`:** `OV.dim (pmToOV I) ≤ 2 * pmEffectiveDim I`. -/
theorem dim_pmToOV_le (I : PartialMatchInstance) :
    OV.dim (pmToOV I) ≤ 2 * pmEffectiveDim I := by
  refine listMax_le fun v hv => ?_
  rcases List.mem_append.mp hv with hv | hv <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv <;>
    simp only [length_pmEmbedPoint, length_pmEmbedQuery] <;>
    exact Nat.mul_le_mul_left 2 (le_max_right _ _)

end DimDoubling

section StreamingTM

open Turing.MultiTapeTM

variable {α : Type}

private theorem foldl_max_eq_max_listMax (f : α → ℕ) (l : List α) (s : ℕ) :
    l.foldl (fun m a => max m (f a)) s = max s (listMax f l) := by
  induction l generalizing s with
  | nil => simp [listMax]
  | cons _ t ih =>
    simp only [List.foldl_cons, listMax, List.map_cons, List.foldr_cons]
    rw [ih, ← max_assoc]
    rfl

private theorem listMax_take_le (f : α → ℕ) (l : List α) (j : ℕ) :
    listMax f (l.take j) ≤ listMax f l :=
  listMax_le fun _ ha => le_listMax (List.mem_of_mem_take ha)

private theorem length_encWildcardSym (s : WildcardSym) : (encWildcardSym s).length = 2 := by
  cases s <;> rfl

private theorem length_encList_encWildcardSym (u : List WildcardSym) :
    (encList encWildcardSym u).length = 5 * u.length := by
  induction u with
  | nil => rfl
  | cons s t ih =>
    simp only [encList_cons, List.length_append, List.length_cons, length_delimit,
      length_encWildcardSym, ih]
    omega

/-- Shared streaming `MultiTapeTM` fold computing `listMax f (proj I)` in unary whenever each
element's encoding has length at most `c * f a` and `f` is polynomial-time computable in unary. -/
private theorem exists_computableInO_listMax_proj {encA : α ↪ List Bool} (f : α → ℕ) (c : ℕ)
    (hc : 1 ≤ c) (hf : ComputableInPolyTime f encA encUnary)
    (henc : ∀ a, (encA a).length ≤ c * f a)
    (proj : PartialMatchInstance → List α)
    (hproj : ComputableInOWithOutput proj encPartialMatchInstance (encList encA)
      (fun I => (encPartialMatchInstance I).length)
      (fun I => (encPartialMatchInstance I).length))
    (hbound : ∀ I, listMax f (proj I) ≤ pmDataDim I) :
    ∃ D : ℕ, ComputableInOWithOutput (fun I => listMax f (proj I)) encPartialMatchInstance encUnary
      (fun I => 2 * (encPartialMatchInstance I).length +
        c ^ D * ((proj I).length + 1) * (pmDataDim I + 1) ^ D)
      (fun I => (encPartialMatchInstance I).length + c ^ D * (pmDataDim I + 1) ^ D) := by
  have hnext : ComputableInPolyTime (fun p : ℕ × α => max p.1 (f p.2))
      (encProd encUnary encA) encUnary :=
    ComputableInPolyTime.unary_max.comp
      (.prod (ComputableInPolyTime.fst _ _) (hf.comp (ComputableInPolyTime.snd _ _)))
  obtain ⟨D, hfold⟩ := ComputableInOWithOutput.streamFold_pair_final
    (encA := encA) (encS := encUnary) (encOut := encUnary)
    hnext (ComputableInPolyTime.of_eq (f := _root_.id) fun _ => rfl)
    (lMax := fun p => p.1 + c * listMax f p.2)
    (fun p j _ => by
      simp only [streamState, encUnary_apply, List.length_replicate, foldl_max_eq_max_listMax]
      have := listMax_take_le f p.2 j
      have := Nat.le_mul_of_pos_left (listMax f p.2) hc
      omega)
    (fun p j hj => by
      have := le_listMax (f := f) (List.getElem_mem hj)
      have := henc p.2[j]
      nlinarith)
  have hpow (I : PartialMatchInstance) :
      (0 + c * listMax f (proj I) + 1) ^ D ≤ c ^ D * (pmDataDim I + 1) ^ D := by
    have := hbound I
    exact (Nat.pow_le_pow_left (by nlinarith) D).trans (Nat.mul_pow c (pmDataDim I + 1) D).le
  refine ⟨D, ((hfold.comp ((ComputableInOWithOutput.constZero 0).prod hproj)).of_enc_eq
    fun I => by simp [Function.comp_apply, foldl_max_eq_max_listMax]).mono 1
      (fun I => by
        dsimp only [Function.comp_apply]
        nlinarith [hpow I])
      (fun I => by
        dsimp only [Function.comp_apply]
        linarith [hpow I])⟩

private theorem computableInPolyTime_pmEmbedPoint :
    ComputableInPolyTime (fun p : ℕ × List Bool => pmEmbedPoint p.1 p.2)
      (encProd encUnary encBits) encBits :=
  ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.of_finite (fun b : Bool => [!b, b])).comp
      (ComputableInPolyTime.bitsGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) false))

private theorem computableInPolyTime_pmEmbedQuery :
    ComputableInPolyTime (fun p : ℕ × List WildcardSym => pmEmbedQuery p.1 p.2)
      (encProd encUnary (encList encWildcardSym)) encBits :=
  ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.of_finite fun s : WildcardSym => match s with
      | .zero => [false, true] | .one => [true, false] | .star => [false, false]).comp
      (ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) .star))

/-- Streaming `MultiTapeTM` computation of `pmDataDim I` in unary. -/
private theorem exists_computableInO_pmDataDim :
    ∃ D₁ D₂ D₃ : ℕ,
      ComputableInOWithOutput pmDataDim encPartialMatchInstance encUnary
        (fun I =>
          (2 * (encPartialMatchInstance I).length +
            1 ^ D₁ * (I.db.length + 1) * (pmDataDim I + 1) ^ D₁) +
          (2 * (encPartialMatchInstance I).length +
            5 ^ D₂ * (I.queries.length + 1) * (pmDataDim I + 1) ^ D₂) +
          ((encProd encUnary encUnary
            (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃)
        (fun I =>
          ((encPartialMatchInstance I).length + 1 ^ D₁ * (pmDataDim I + 1) ^ D₁) +
          ((encPartialMatchInstance I).length + 5 ^ D₂ * (pmDataDim I + 1) ^ D₂) +
          ((encProd encUnary encUnary
            (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃) := by
  obtain ⟨D₁, hmax_db⟩ := exists_computableInO_listMax_proj (encA := encBits) List.length 1 le_rfl
    ComputableInPolyTime.length_bits (fun x => by simp) PartialMatchInstance.db
    encPartialMatchInstance_db_inO (fun I => le_max_left _ _)
  obtain ⟨D₂, hmax_q⟩ := exists_computableInO_listMax_proj (encA := encList encWildcardSym)
    List.length 5 (by omega) (ComputableInPolyTime.length_list encWildcardSym)
    (fun u => by rw [length_encList_encWildcardSym]) PartialMatchInstance.queries
    encPartialMatchInstance_queries_inO (fun I => le_max_right _ _)
  obtain ⟨D₃, _, hmax_deg⟩ := ComputableInPolyTime.unary_max.exists_degree
  exact ⟨D₁, D₂, D₃, hmax_deg.inO.comp (hmax_db.prod hmax_q)⟩

private theorem pmToOV_bound_common (D₁ D₂ D₃ D₄ D₅ : ℕ) (I : PartialMatchInstance) :
    (2 * (encPartialMatchInstance I).length +
      1 ^ D₁ * (I.db.length + 1) * (pmDataDim I + 1) ^ D₁) +
      (2 * (encPartialMatchInstance I).length +
        5 ^ D₂ * (I.queries.length + 1) * (pmDataDim I + 1) ^ D₂) +
      ((encProd encUnary encUnary
        (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃ +
      (encPartialMatchInstance I).length +
      ((encProd encUnary (encList encBits) (pmDataDim I, I.db)).length +
        (I.db.length + 1) * ((encUnary (pmDataDim I)).length +
          listMax (fun x => (encBits x).length) I.db + 1) ^ D₄) +
      ((2 * (encPartialMatchInstance I).length +
        1 ^ D₁ * (I.db.length + 1) * (pmDataDim I + 1) ^ D₁) +
        (2 * (encPartialMatchInstance I).length +
          5 ^ D₂ * (I.queries.length + 1) * (pmDataDim I + 1) ^ D₂) +
        ((encProd encUnary encUnary
          (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃ +
        (encPartialMatchInstance I).length +
        ((encProd encUnary encWildcardQueries (pmDataDim I, I.queries)).length +
          (I.queries.length + 1) * ((encUnary (pmDataDim I)).length +
            listMax (fun u => (encList encWildcardSym u).length) I.queries + 1) ^ D₅)) ≤
      (20 + (2 * 5 ^ D₂ + 2 * 4 ^ D₃ + 2 ^ D₄ + 6 ^ D₅)) *
        ((encPartialMatchInstance I).length +
          (I.db.length + I.queries.length + 1) *
            (pmDataDim I + 1) ^ (D₁ + D₂ + D₃ + D₄ + D₅ + 1) + 1) := by
  set E := D₁ + D₂ + D₃ + D₄ + D₅ + 1
  set P := (pmDataDim I + 1) ^ E
  set N1 := I.db.length + I.queries.length + 1
  set M := N1 * P
  set L := (encPartialMatchInstance I).length
  have hpow_le {k : ℕ} (hk : k ≤ E) : (pmDataDim I + 1) ^ k ≤ P :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hk
  have hmul_pow {c k m n : ℕ} (hk : k ≤ E) (hm : m ≤ N1) (hn : n ≤ c * (pmDataDim I + 1)) :
      m * n ^ k ≤ c ^ k * M :=
    (Nat.mul_le_mul hm ((Nat.pow_le_pow_left hn k).trans
      ((Nat.mul_pow ..).le.trans (Nat.mul_le_mul_left _ (hpow_le hk))))).trans_eq (by ring)
  have hp1 : 1 ^ D₁ * (I.db.length + 1) * (pmDataDim I + 1) ^ D₁ ≤ M := by
    simpa only [one_pow, one_mul] using Nat.mul_le_mul (by omega) (hpow_le (by omega))
  have hp2 : 5 ^ D₂ * (I.queries.length + 1) * (pmDataDim I + 1) ^ D₂ ≤ 5 ^ D₂ * M :=
    (mul_assoc ..).trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (hpow_le (by omega))))
  have hp3 : ((encProd encUnary encUnary
        (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃ ≤
        4 ^ D₃ * M := by
    simpa only [one_mul] using hmul_pow (c := 4) (k := D₃) (m := 1) (by omega) (by omega) (by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      have : listMax List.length I.db ≤ pmDataDim I := le_max_left _ _
      have : listMax List.length I.queries ≤ pmDataDim I := le_max_right _ _
      omega)
  have hp4 : (I.db.length + 1) * ((encUnary (pmDataDim I)).length +
        listMax (fun x => (encBits x).length) I.db + 1) ^ D₄ ≤ 2 ^ D₄ * M := by
    simp only [encUnary_apply, List.length_replicate]
    have : listMax (fun x => (encBits x).length) I.db ≤ pmDataDim I :=
      listMax_le fun _ hx => (le_listMax (f := List.length) hx).trans (le_max_left _ _)
    exact hmul_pow (c := 2) (by omega) (by omega) (by omega)
  have hp5 : (I.queries.length + 1) * ((encUnary (pmDataDim I)).length +
        listMax (fun u => (encList encWildcardSym u).length) I.queries + 1) ^ D₅ ≤ 6 ^ D₅ * M := by
    simp only [encUnary_apply, List.length_replicate]
    have : listMax (fun u => (encList encWildcardSym u).length) I.queries ≤ 5 * pmDataDim I :=
      listMax_le fun u hu => length_encList_encWildcardSym u ▸
        Nat.mul_le_mul_left 5 ((le_listMax (f := List.length) hu).trans (le_max_right _ _))
    exact hmul_pow (c := 6) (by omega) (by omega) (by omega)
  have hpair_len {β : Type} (encB : β ↪ List Bool) (b : β) (hb : (encB b).length ≤ L) :
      (encProd encUnary encB (pmDataDim I, b)).length ≤ 2 * M + L := by
    have : pmDataDim I + 1 ≤ M :=
      (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left P (by omega))
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega
  have hdb_len := hpair_len (encList encBits) I.db (encPartialMatchInstance_db_length_le I)
  have hq_len := hpair_len encWildcardQueries I.queries
    (encPartialMatchInstance_queries_length_le I)
  have hKL := Nat.mul_le_mul_right L
    (Nat.le_add_right 20 (2 * 5 ^ D₂ + 2 * 4 ^ D₃ + 2 ^ D₄ + 6 ^ D₅))
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_add_right (L + M) 1))
  conv_rhs =>
    rw [mul_add, show (20 + (2 * 5 ^ D₂ + 2 * 4 ^ D₃ + 2 ^ D₄ + 6 ^ D₅)) * M =
      20 * M + 2 * (5 ^ D₂ * M) + 2 * (4 ^ D₃ * M) + 2 ^ D₄ * M + 6 ^ D₅ * M by ring]
  omega

/-- **Streaming `MultiTapeTM` complexity of `pmToOV`:** computable in time and space
`O(|encPartialMatchInstance I| + (|I.db| + |I.queries| + 1) · (pmDataDim I + 1) ^ e)`. -/
theorem exists_computableInO_pmToOV :
    ∃ e : ℕ, ComputableInOWithOutput pmToOV encPartialMatchInstance encOV
      (fun I => (encPartialMatchInstance I).length +
        (I.db.length + I.queries.length + 1) * (pmDataDim I + 1) ^ e)
      (fun I => (encPartialMatchInstance I).length +
        (I.db.length + I.queries.length + 1) * (pmDataDim I + 1) ^ e) := by
  obtain ⟨D₁, D₂, D₃, hdim_raw⟩ := exists_computableInO_pmDataDim
  obtain ⟨D₄, hmap_db⟩ := computableInO_streamMapWith _ computableInPolyTime_pmEmbedPoint
  obtain ⟨D₅, hmap_q⟩ := computableInO_streamMapWith _ computableInPolyTime_pmEmbedQuery
  have hfull := encOV_mk_inO (hmap_db.comp (hdim_raw.prod encPartialMatchInstance_db_inO))
    (hmap_q.comp (hdim_raw.prod encPartialMatchInstance_queries_inO))
  refine ⟨D₁ + D₂ + D₃ + D₄ + D₅ + 1,
    hfull.mono (20 + (2 * 5 ^ D₂ + 2 * 4 ^ D₃ + 2 ^ D₄ + 6 ^ D₅))
      (pmToOV_bound_common D₁ D₂ D₃ D₄ D₅) fun I =>
      le_trans ?_ (pmToOV_bound_common D₁ D₂ D₃ D₄ D₅ I)⟩
  dsimp only [Function.comp_apply, encWildcardQueries, pmDataDim]
  have h1 := Nat.le_mul_of_pos_left ((pmDataDim I + 1) ^ D₁) (Nat.succ_pos I.db.length)
  have h2 := Nat.mul_le_mul_left (5 ^ D₂)
    (Nat.le_mul_of_pos_left ((pmDataDim I + 1) ^ D₂) (Nat.succ_pos I.queries.length))
  simp only [pmDataDim, one_pow, one_mul, mul_assoc] at h1 h2 ⊢
  linarith

end StreamingTM

/-! ## 2. Quantitative subquadratic bounds -/

section QuantitativeBounds

/-- **Quantitative subquadratic runtime bound at `optimalSplitDim`:** whenever
`(pmEffectiveDim I : ℝ) ≤ c * Real.logb 2 ((I.db.length + I.queries.length + 2 : ℕ) : ℝ)`, the
optimal-split work factor is at most `6 * (pmEffectiveDim I + 2) * ⌈N ^ max 1 (1 + c - log_3 2)⌉₊`
where `N = |I.db| + |I.queries| + 2`. -/
theorem splitZeta_optimal_time_le_rpow (I : PartialMatchInstance) {c : ℝ}
    (hd : (pmEffectiveDim I : ℝ) ≤
      c * Real.logb 2 ((I.db.length + I.queries.length + 2 : ℕ) : ℝ)) :
    I.db.length * (pmEffectiveDim I + 1) +
        (I.optimalSplitDim + 1) * 3 ^ I.optimalSplitDim *
          2 ^ (pmEffectiveDim I - I.optimalSplitDim) +
        I.queries.length *
          (pmEffectiveDim I + 2 ^ (pmEffectiveDim I - I.optimalSplitDim) + 1) + 1 ≤
      6 * (pmEffectiveDim I + 2) *
        ⌈((I.db.length + I.queries.length + 2 : ℕ) : ℝ) ^
          max (1 : ℝ) (1 + c - Real.logb 3 2)⌉₊ := by
  set d := pmEffectiveDim I
  set q := I.queries.length
  set n := I.db.length
  set d1 := I.optimalSplitDim
  set N := n + q + 2
  set M : ℕ := ⌈(N : ℝ) ^ max (1 : ℝ) (1 + c - Real.logb 3 2)⌉₊
  have hd1_le_d : d1 ≤ d := min_le_left _ _
  have hN_le_M : N ≤ M := Internal.nat_le_ceil_rpow_of_one_le (by omega) (le_max_left _ _)
  have h3d1_le_N : 3 ^ d1 ≤ N :=
    ((Nat.pow_le_pow_right (by decide) (min_le_right _ _)).trans
      (Nat.pow_log_le_self 3 (by positivity))).trans (by omega)
  have htbl_le_M : 3 ^ d1 * 2 ^ (d - d1) ≤ M := by
    have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have h3log : (d1 : ℝ) * Real.log 3 ≤ Real.log N := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity)
        (by exact_mod_cast h3d1_le_N : (3 : ℝ) ^ d1 ≤ N)
    have h2log : (d : ℝ) * Real.log 2 ≤ c * Real.log N := by
      rw [Real.logb, mul_div_assoc'] at hd
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).mp hd
    have hreal : ((3 ^ d1 * 2 ^ (d - d1) : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 + c - Real.logb 3 2) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.logb,
        ← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Nat.cast_sub hd1_le_d, Real.log_rpow (by positivity)]
      refine le_of_mul_le_mul_right ?_ hlog3
      have : (1 + c - Real.log 2 / Real.log 3) * Real.log N * Real.log 3 =
          ((1 + c) * Real.log 3 - Real.log 2) * Real.log N := by field_simp
      nlinarith [Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 3),
        mul_le_mul_of_nonneg_right h2log hlog3.le]
    exact Nat.cast_le.mp ((hreal.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ N)) (le_max_right _ _))).trans (Nat.le_ceil _))
  have hq_pow_le : q * 2 ^ (d - d1) ≤ 3 * M := by
    rcases le_or_gt d (Nat.log 3 (max 1 q)) with hle | hgt
    · rw [show d1 = d from min_eq_left hle, Nat.sub_self, pow_zero, mul_one]
      omega
    · have hlt3 : max 1 q < 3 * 3 ^ d1 := by
        rw [← pow_succ', show d1 = Nat.log 3 (max 1 q) from min_eq_right hgt.le]
        exact Nat.lt_pow_succ_log_self (by decide) _
      have : q * 2 ^ (d - d1) ≤ 3 * (3 ^ d1 * 2 ^ (d - d1)) :=
        (Nat.mul_le_mul_right _ (by omega)).trans_eq (mul_assoc ..)
      omega
  dsimp only [N] at hN_le_M
  rw [mul_assoc (d1 + 1)]
  nlinarith

/-- **Strict subquadraticity threshold (`c < log_3 6 ≈ 1.63093`):** for every dimension constant
`c < Real.logb 3 6`, the split-zeta exponent `max 1 (1 + c - Real.logb 3 2)` is strictly below
`2`. -/
theorem splitZeta_exponent_lt_two {c : ℝ} (hc : c < Real.logb 3 6) :
    max (1 : ℝ) (1 + c - Real.logb 3 2) < 2 := by
  rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num)] at hc
  exact max_lt (by norm_num) (by linarith)

end QuantitativeBounds

end Cslib.Algorithms.WordRAM.OrthogonalVectors
