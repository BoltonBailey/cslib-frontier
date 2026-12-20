/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Complexity.FineGrained.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Complexity.FineGrained.CountingTreeBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Analysis.SublinearEnvelope
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# `#k-SAT` exponents, `#ETH`, and `#SETH`

This module develops the exact-counting rate theory for `#k-SAT`, measuring counters with the
function-time notions `Cslib.Complexity.ComputableInExpTime` and `ComputableInSubexpTime` of
`CslibFrontier.Computability.Complexity.FineGrained.FunctionRates`:

* `Cslib.Complexity.SharpKSAT k` counts the satisfying assignments of width-`≤ k` formulas and
  returns `0` outside that syntax (`SharpKSAT 3 = SharpThreeSAT`).
* `Cslib.Complexity.sharpSatExponent k` is the counting exponent `s^#_k`: the infimum of the
  `δ ≥ 0` for which `SharpKSAT k` is computable within time `2 ^ (δ * n)` times a polynomial in `L`.
* `Cslib.Complexity.SharpETH` (`#ETH`) and `Cslib.Complexity.SharpSETH` (`#SETH`) are the counting
  analogues of `ETH` and `SETH` [CyganEtAl2015].

Because `SharpKSAT k φ ≤ 2 ^ φ.numVars`, its binary output has length linear in `L`, so any
polynomial-time predicate on the count transfers a counting rate `δ` to a decision rate `δ` without
exponent loss (`DecidableInExpTime.of_computableInExpTime_polyBounded`,
`DecidableInExpTime.KSAT_of_SharpKSAT`). Hence `satExponent k ≤ sharpSatExponent k ≤ 1` for every
`k`, `SharpETH ↔ 0 < sharpSatExponent 3`, `SharpSETH ↔ Tendsto sharpSatExponent atTop (𝓝 1)`, and
clause-measured counting rates transfer to variable-measured counting rates through disjoint
counting sparsification (`exists_computableInExpTime_SharpKSAT_numVars_of_length`,
`SharpETH_iff_not_computableInSubexpTime_length`). In addition, `SETH → ETH` (`SETH.eth`) follows
unconditionally via `toThreeSAT` clause-splitting and `3`-SAT sparsification, and
`unrestrictedSatExponent` distinguishes unbounded-width `SAT` from fixed-width
`⨆ k, satExponent k`.

## Main definitions

* `Cslib.Complexity.SharpKSAT`, `Cslib.Complexity.sharpSatExponent`,
  `Cslib.Complexity.unrestrictedSatExponent`: `#k-SAT`, its exponent, and the unrestricted `SAT`
  exponent.
* `Cslib.Complexity.SharpETH`, `Cslib.Complexity.SharpSETH`: the counting exponential time
  hypotheses.

## Main results

* `Cslib.Complexity.DecidableInExpTime.KSAT_of_SharpKSAT`: exact-rate decision from counting.
* `Cslib.Complexity.SharpSAT_computableInExpTime_one`,
  `Cslib.Complexity.SharpKSAT_computableInExpTime_one`: exhaustive counting in time `2 ^ n · poly`.
* `Cslib.Complexity.sharpSatExponent_nonneg`, `Cslib.Complexity.sharpSatExponent_le_one`,
  `Cslib.Complexity.sharpSatExponent_mono`, `Cslib.Complexity.satExponent_le_sharpSatExponent`:
  `0 ≤ s_k ≤ s^#_k ≤ 1` and monotonicity in `k`.
* `Cslib.Complexity.SETH_iff_iSup_ge_three_eq_one`,
  `Cslib.Complexity.SharpSETH_iff_iSup_ge_three_eq_one`, `Cslib.Complexity.SETH.eth`: finite-prefix
  suprema and `SETH → ETH`.
* `Cslib.Complexity.SharpETH_iff_sharpSatExponent_pos`,
  `Cslib.Complexity.SharpSETH_iff_tendsto`,
  `Cslib.Complexity.SharpETH_iff_not_computableInSubexpTime_length`: exponent and clause-rate
  characterizations.

## References

* [R. Impagliazzo, R. Paturi, *On the complexity of k-SAT*][ImpagliazzoPaturi2001]
* [R. Impagliazzo, R. Paturi, F. Zane, *Which problems have strongly exponential
  complexity?*][ImpagliazzoPaturiZane2001]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing Turing.MultiTapeTM Filter Topology

/-! ### `#k-SAT` and exhaustive model counting -/

/-- `#k-SAT`: the number of satisfying assignments of `φ` on its occurring variables when every
clause of `φ` has length at most `k`, and `0` otherwise. -/
@[expose] def SharpKSAT (k : ℕ) (φ : CNF ℕ) : ℕ :=
  if φ.all (fun c => decide (c.length ≤ k)) then SharpSAT φ else 0

/-- At width `3`, `SharpKSAT 3` is `SharpThreeSAT`. -/
@[simp] theorem SharpKSAT_three : SharpKSAT 3 = SharpThreeSAT := rfl

/-- `SharpKSAT k` never exceeds `SharpSAT`. -/
theorem SharpKSAT_le_SharpSAT (k : ℕ) (φ : CNF ℕ) : SharpKSAT k φ ≤ SharpSAT φ := by
  unfold SharpKSAT
  split_ifs <;> omega

/-- `SharpKSAT k φ` is at most `2 ^ φ.numVars`. -/
theorem SharpKSAT_le_two_pow_numVars (k : ℕ) (φ : CNF ℕ) : SharpKSAT k φ ≤ 2 ^ φ.numVars :=
  (SharpKSAT_le_SharpSAT k φ).trans (CNF.modelCount_le_two_pow_numVars φ)

/-- A formula lies in `KSAT k` iff its guarded model count `SharpKSAT k φ` is positive. -/
theorem mem_KSAT_iff_pos_SharpKSAT {k : ℕ} {φ : CNF ℕ} :
    φ ∈ KSAT k ↔ 0 < SharpKSAT k φ := by
  simp only [KSAT, Set.mem_ofPred_eq, SharpKSAT]
  split_ifs with hw <;> simp_all [SharpSAT, CNF.modelCount_pos_iff]

/-- On width-`≤ k` formulas, `SharpKSAT k φ` equals `φ.modelCount`. -/
theorem SharpKSAT_of_width {k : ℕ} {φ : CNF ℕ} (h : ∀ c ∈ φ, c.length ≤ k) :
    SharpKSAT k φ = φ.modelCount := by
  simp [SharpKSAT, SharpSAT, List.all_eq_true.mpr fun c hc => decide_eq_true (h c hc)]

/-- Outside clause width `k`, `SharpKSAT k φ` returns `0`. -/
theorem SharpKSAT_of_not_width {k : ℕ} {φ : CNF ℕ} (h : ¬∀ c ∈ φ, c.length ≤ k) :
    SharpKSAT k φ = 0 := by
  simp [SharpKSAT, h]

/-- Guarding a `#k'-SAT` count by the width test of `k ≤ k'` gives the `#k-SAT` count. -/
theorem ite_all_length_le_SharpKSAT {k k' : ℕ} (hk : k ≤ k') (φ : CNF ℕ) :
    (if φ.all (fun c => decide (c.length ≤ k)) then SharpKSAT k' φ else 0) = SharpKSAT k φ := by
  unfold SharpKSAT
  split_ifs with h₁ h₂ <;> try rfl
  exact absurd (List.all_eq_true.mpr fun c hc => decide_eq_true
    ((decide_eq_true_eq.mp (List.all_eq_true.mp h₁ c hc)).trans hk)) h₂

/-- The binary encoding of `SharpSAT φ` has length bounded linearly in `(encCNF φ).length`. -/
theorem polyBounded_length_encNat_SharpSAT :
    PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) (fun φ => (encNat (SharpSAT φ)).length) := by
  dsimp only [SharpSAT]
  growth_poly [fun φ : CNF ℕ => φ.numVars_le_length_vars.trans (SAT.length_vars_le φ),
    fun φ : CNF ℕ => (length_encNat_mono (CNF.modelCount_le_two_pow_numVars φ)).trans_eq
      (length_encNat_two_pow _)]

/-- The binary encoding of `SharpKSAT k φ` has length bounded linearly in `(encCNF φ).length`. -/
theorem polyBounded_length_encNat_SharpKSAT (k : ℕ) :
    PolyBounded (fun φ : CNF ℕ => (encCNF φ).length)
      (fun φ => (encNat (SharpKSAT k φ)).length) :=
  polyBounded_length_encNat_SharpSAT.mono fun φ => length_encNat_mono (SharpKSAT_le_SharpSAT k φ)

namespace BruteForceCount

/-- State of exhaustive model counting over the `2 ^ |distinctVars|` numbered assignments. -/
structure State where
  /-- Input formula being counted. -/
  formula : CNF ℕ
  /-- Cached duplicate-free list of occurring variables (`formula.distinctVars`). -/
  varsList : List ℕ
  /-- Current assignment index in `0, …, 2 ^ |varsList|`. -/
  index : ℕ
  /-- Running count of satisfying assignments among indices `< index`. -/
  acc : ℕ
  deriving Inhabited

/-- Framed encoding of `BruteForceCount.State`. -/
enc_structure encState : State where
  formula : encCNF, varsList : (encList encNat), index : encNat, acc : encNat

/-- Initial state before testing any numbered assignment. -/
@[expose] def init (φ : CNF ℕ) : State :=
  { formula := φ, varsList := φ.distinctVars, index := 0, acc := 0 }

/-- Test `bitsAssignment s.varsList s.index` and advance `s.index`. -/
@[expose] def step (s : State) : State :=
  { formula := s.formula
    varsList := s.varsList
    index := s.index + 1
    acc := if s.formula.eval (bitsAssignment s.varsList s.index) then s.acc + 1 else s.acc }

/-- Total number of assignments `2 ^ φ.distinctVars.length` to inspect. -/
@[expose] def rounds (φ : CNF ℕ) : ℕ := 2 ^ φ.distinctVars.length

/-- Exhaustive model counter returning the accumulated count after `rounds φ` steps. -/
@[expose] def count (φ : CNF ℕ) : ℕ := ((step)^[rounds φ] (init φ)).acc

private theorem iterate_step_init (φ : CNF ℕ) (m : ℕ) :
    (step)^[m] (init φ) =
      { formula := φ
        varsList := φ.distinctVars
        index := m
        acc := (List.range m).countP fun r => φ.eval (bitsAssignment φ.distinctVars r) } := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, step, List.range_succ, List.countP_append]
    cases h : φ.eval (bitsAssignment φ.distinctVars m) <;> simp [h]

private theorem toNat_ofBoolListLE_bitsAssignment {vs : List ℕ} (hnd : vs.Nodup) {i : ℕ}
    (hi : i < 2 ^ vs.length) :
    (BitVec.ofBoolListLE (vs.map (bitsAssignment vs i))).toNat = i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < vs.length
  · rw [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
      bitsAssignment, List.Nodup.idxOf_getElem hnd j hj]
  · have hpow : 2 ^ vs.length ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (((BitVec.isLt _).trans_eq (by simp)).trans_le hpow),
      Nat.testBit_lt_two_pow (hi.trans_le hpow)]

/-- Exhaustive enumeration of `bitsAssignment φ.distinctVars` computes `φ.modelCount`. -/
theorem count_eq_modelCount (φ : CNF ℕ) : count φ = φ.modelCount := by
  rw [count, iterate_step_init, rounds, List.countP_range_eq_card_filter]
  symm
  set vs := φ.distinctVars
  have hbit (σ : ℕ → Bool) {v : ℕ} (hv : v ∈ φ.vars) :
      (BitVec.ofBoolListLE (vs.map σ)).toNat.testBit (vs.idxOf v) = σ v := by
    simp [vs, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
      CNF.mem_distinctVars.mpr hv]
  refine CNF.modelCount_eq_card_filter
    (fun σ => (⟨(BitVec.ofBoolListLE (vs.map σ)).toNat,
      (BitVec.isLt _).trans_eq (by simp)⟩ : Fin (2 ^ vs.length)))
    (fun i => φ.eval (bitsAssignment vs i.val) = true)
    (fun σ τ _ _ => ⟨fun h v hv => by
        simpa [hbit σ hv, hbit τ hv] using
          congrArg (fun n => n.testBit (vs.idxOf v)) (Fin.mk.inj h),
      fun h => Fin.ext (congrArg (fun l => (BitVec.ofBoolListLE l).toNat)
        (List.map_congr_left fun v hv => h v (CNF.mem_distinctVars.mp hv)))⟩)
    (fun i => ⟨fun hi => ⟨bitsAssignment vs i.val, hi,
        Fin.ext (toNat_ofBoolListLE_bitsAssignment φ.nodup_distinctVars i.isLt)⟩,
      fun ⟨σ, hσ, heq⟩ => heq ▸ (CNF.eval_congr fun v hv => hbit σ hv).trans hσ⟩)

private theorem computableInPolyTime_init : ComputableInPolyTime init encCNF encState := by
  polytime [init]

private theorem computableInPolyTime_rounds : ComputableInPolyTime rounds encCNF encNat := by
  polytime [rounds]

private theorem computableInPolyTime_step : ComputableInPolyTime step encState encState := by
  have : ComputableInPolyTime
      (fun s : State => s.formula.eval (bitsAssignment s.varsList s.index)) encState encBool :=
    computableInPolyTime_eval_bitsAssignment.comp (encIn := encState)
      (g := fun s : State => ((s.formula, s.varsList), s.index)) (by polytime)
  polytime [step]

end BruteForceCount

/-- **`#SAT` by exhaustive counting:** `SharpSAT` (for arbitrary unbounded clause width) is
computable within time `2 ^ n` times a polynomial in the encoded formula length, where
`n = φ.numVars`. -/
theorem SharpSAT_computableInExpTime_one :
    ComputableInExpTime SharpSAT encCNF encNat CNF.numVars 1 := by
  open BruteForceCount in
  obtain ⟨di, _, hi⟩ := computableInPolyTime_init.exists_degree
  obtain ⟨dn, _, hn⟩ := computableInPolyTime_rounds.exists_degree
  obtain ⟨ds, _, hs⟩ := computableInPolyTime_step.exists_degree
  obtain ⟨ci, di_len, hi_len⟩ := computableInPolyTime_init.polyBounded_length.exists_le
  let stateBound (φ : CNF ℕ) : ℕ :=
    2 * ci * ((encCNF φ).length + 1) ^ di_len + 4 * φ.numVars + 16
  have hstate (φ : CNF ℕ) (m : ℕ) (hm : m ≤ rounds φ) :
      (encState ((BruteForceCount.step)^[m] (init φ))).length ≤ stateBound φ := by
    rw [iterate_step_init]
    have hinit := hi_len φ
    have hm_len : (encNat m).length ≤ φ.numVars + 1 := by
      simpa only [rounds, φ.length_distinctVars, length_encNat_two_pow] using length_encNat_mono hm
    have hacc_len : (encNat ((List.range m).countP fun r =>
        φ.eval (bitsAssignment φ.distinctVars r))).length ≤ φ.numVars + 1 :=
      (length_encNat_mono (List.countP_le_length.trans (by simp))).trans hm_len
    have hbase : (encCNF φ).length + (encList encNat φ.distinctVars).length ≤
        (encState (init φ)).length := by enc_len [init, encState_apply]
    enc_len [encState_apply, encStateFields, stateBound, Nat.mul_assoc]
  have hit := ComputableInOWithOutput.iterate hn.inO hi.inO hs.inO
    (fun φ m hm => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate φ m hm) 1) ds)
    (fun φ m hm => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate φ m hm) 1) ds) hstate
  obtain ⟨da, _, ha⟩ := (encState_acc_polyTime ComputableInPolyTime.id').exists_degree
  have hcountO := (ha.inO.comp hit).of_enc_eq (g := SharpSAT) fun φ =>
    congrArg encNat (count_eq_modelCount φ).symm
  have hB_poly : PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) stateBound := by
    dsimp only [stateBound]
    growth_poly [fun φ : CNF ℕ => φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)]
  let P (φ : CNF ℕ) : ℕ :=
    (stateBound φ + 1) ^ ds + stateBound φ + ((encNat (rounds φ)).length + 1) ^ 2
  obtain ⟨c, e, hbound⟩ := exists_le_mul_two_pow_of_polyBounded
    (size := fun φ => (encCNF φ).length) (P := P)
    (Q := fun φ => ((encCNF φ).length + 1) ^ dn + ((encCNF φ).length + 1) ^ di +
      (stateBound φ + 1) ^ da)
    (by dsimp only [P]; growth_poly [computableInPolyTime_rounds]) (by growth_poly)
    (μ := CNF.numVars) (T := fun φ => (((encCNF φ).length + 1) ^ dn + ((encCNF φ).length + 1) ^ di +
      (rounds φ + 1) * P φ) +
      ((encState ((BruteForceCount.step)^[rounds φ] (init φ))).length + 1) ^ da)
    fun φ => by
      have hfin := Nat.pow_le_pow_left (Nat.add_le_add_right (hstate φ (rounds φ) le_rfl) 1) da
      have : rounds φ = 2 ^ φ.numVars := by rw [rounds, φ.length_distinctVars]
      nlinarith
  refine ComputableInExpTime.of_computableInO hcountO c e fun φ => ?_
  rw [one_mul, Real.rpow_natCast, ← mul_assoc]
  exact_mod_cast hbound φ

/-- **`#k-SAT` by exhaustive counting:** for every width `k`, `SharpKSAT k` is computable within
time `2 ^ n` times a polynomial in the encoded formula length. -/
theorem SharpKSAT_computableInExpTime_one (k : ℕ) :
    ComputableInExpTime (SharpKSAT k) encCNF encNat CNF.numVars 1 :=
  SharpSAT_computableInExpTime_one.ite_polyTime zero_le_one
    (computableInPolyTime_all_length_le k) (ComputableInPolyTime.const 0)

/-! ### Decision-from-counting and width transfers -/

/-- Any `#k-SAT` counter at exponential rate `δ ≥ 0` decides `k`-SAT at the exact same rate `δ`. -/
theorem DecidableInExpTime.KSAT_of_SharpKSAT {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ComputableInExpTime (SharpKSAT k) encCNF encNat CNF.numVars δ) :
    DecidableInExpTime (KSAT k) encCNF CNF.numVars δ := by
  convert DecidableInExpTime.of_computableInExpTime_polyBounded hδ h
    (polyBounded_length_encNat_SharpKSAT k) ComputableInPolyTime.binary_pos using 1
  ext φ
  simp only [Set.mem_ofPred_eq, decide_eq_true_eq, mem_KSAT_iff_pos_SharpKSAT]

/-- Subexponential `#k-SAT` counting gives subexponential `k`-SAT decision. -/
theorem DecidableInSubexpTime.KSAT_of_SharpKSAT {k : ℕ}
    (h : ComputableInSubexpTime (SharpKSAT k) encCNF encNat CNF.numVars) :
    DecidableInSubexpTime (KSAT k) encCNF CNF.numVars :=
  fun δ hδ => DecidableInExpTime.KSAT_of_SharpKSAT hδ.le (h δ hδ)

/-- A counter for `#k'-SAT` gives a counter for `#k-SAT` whenever `k ≤ k'`. -/
theorem ComputableInExpTime.SharpKSAT_of_le {k k' : ℕ} (hk : k ≤ k') {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ComputableInExpTime (SharpKSAT k') encCNF encNat CNF.numVars δ) :
    ComputableInExpTime (SharpKSAT k) encCNF encNat CNF.numVars δ := by
  simpa only [ite_all_length_le_SharpKSAT hk] using
    h.ite_polyTime hδ (computableInPolyTime_all_length_le k) (ComputableInPolyTime.const 0)

/-! ### The `#k-SAT` exponent `sharpSatExponent`, `SharpETH`, and `SharpSETH` -/

/-- The counting exponent `s^#_k` of `#k-SAT`: the infimum (`Cslib.rateExponent`) of the `δ ≥ 0` for
which `SharpKSAT k` is computable within time `2 ^ (δ * n)` times a polynomial in the encoded
formula length, where `n = φ.numVars`. -/
@[expose] noncomputable def sharpSatExponent (k : ℕ) : ℝ :=
  rateExponent (ComputableInExpTime (SharpKSAT k) encCNF encNat CNF.numVars)

/-- **`#ETH` (the counting exponential time hypothesis):** for some `δ > 0`, `#3-SAT`
(`SharpThreeSAT`) is not computable within time `2 ^ (δ * n)` times any polynomial in the encoded
formula length. -/
@[expose] def SharpETH : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ¬ComputableInExpTime SharpThreeSAT encCNF encNat CNF.numVars δ

/-- **`#SETH` (the strong counting exponential time hypothesis):** for every `ε > 0` there is a
width `k` such that `#k-SAT` (`SharpKSAT k`) is not computable within time `2 ^ ((1 - ε) * n)`
times any polynomial in the encoded formula length. -/
@[expose] def SharpSETH : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
    ¬ComputableInExpTime (SharpKSAT k) encCNF encNat CNF.numVars (1 - ε)

/-- The counting exponent of `#k-SAT` is nonnegative. -/
theorem sharpSatExponent_nonneg (k : ℕ) : 0 ≤ sharpSatExponent k :=
  rateExponent_nonneg _

/-- **Exhaustive counting bound:** `sharpSatExponent k ≤ 1` for every `k`. -/
theorem sharpSatExponent_le_one (k : ℕ) : sharpSatExponent k ≤ 1 :=
  rateExponent_le_one (SharpKSAT_computableInExpTime_one k)

/-- `sharpSatExponent k` is at most every attainable counting rate `δ ≥ 0`. -/
theorem sharpSatExponent_le {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ComputableInExpTime (SharpKSAT k) encCNF encNat CNF.numVars δ) :
    sharpSatExponent k ≤ δ :=
  rateExponent_le hδ h

/-- Below `sharpSatExponent k` there is no `#k-SAT` counter. -/
theorem not_computableInExpTime_of_lt_sharpSatExponent {k : ℕ} {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : δ < sharpSatExponent k) :
    ¬ComputableInExpTime (SharpKSAT k) encCNF encNat CNF.numVars δ :=
  not_of_lt_rateExponent hδ₀ hδ

/-- An unattainable rate `δ` bounds `sharpSatExponent k` from below. -/
theorem le_sharpSatExponent_of_not_computableInExpTime {k : ℕ} {δ : ℝ}
    (h : ¬ComputableInExpTime (SharpKSAT k) encCNF encNat CNF.numVars δ) :
    δ ≤ sharpSatExponent k :=
  le_rateExponent (fun _ _ hle h => h.mono hle) (SharpKSAT_computableInExpTime_one k) h

/-- `sharpSatExponent` is monotone in the clause width `k`. -/
theorem sharpSatExponent_mono : Monotone sharpSatExponent := fun _ k' hk =>
  rateExponent_le_rateExponent (SharpKSAT_computableInExpTime_one k') fun _ hδ h =>
    h.SharpKSAT_of_le hk hδ

/-- **Decision vs. counting exponent:** `satExponent k ≤ sharpSatExponent k` for every `k`. -/
theorem satExponent_le_sharpSatExponent (k : ℕ) : satExponent k ≤ sharpSatExponent k :=
  rateExponent_le_rateExponent (SharpKSAT_computableInExpTime_one k) fun _ hδ h =>
    DecidableInExpTime.KSAT_of_SharpKSAT hδ h

/-- `#ETH` holds iff `#3-SAT` is not computable in subexponential time in `numVars`. -/
theorem SharpETH_iff_not_computableInSubexpTime :
    SharpETH ↔ ¬ComputableInSubexpTime SharpThreeSAT encCNF encNat CNF.numVars := by
  simp only [SharpETH, ComputableInSubexpTime, not_forall, exists_prop]

/-- **`#ETH` in terms of the counting exponent:** `SharpETH ↔ 0 < sharpSatExponent 3`. -/
theorem SharpETH_iff_sharpSatExponent_pos : SharpETH ↔ 0 < sharpSatExponent 3 :=
  (rateExponent_pos_iff (fun _ _ hle h => h.mono hle) (SharpKSAT_computableInExpTime_one 3)).symm

/-- `sharpSatExponent k = 0` iff `SharpKSAT k` is computable in subexponential time. -/
theorem sharpSatExponent_eq_zero_iff_computableInSubexpTime {k : ℕ} :
    sharpSatExponent k = 0 ↔ ComputableInSubexpTime (SharpKSAT k) encCNF encNat CNF.numVars :=
  rateExponent_eq_zero_iff (fun _ _ hle h => h.mono hle) (SharpKSAT_computableInExpTime_one k)

/-- **`#SETH` in terms of the counting exponents:** `SharpSETH ↔ sharpSatExponent k → 1`. -/
theorem SharpSETH_iff_tendsto : SharpSETH ↔ Tendsto sharpSatExponent atTop (𝓝 1) :=
  (tendsto_rateExponent_iff
    (P := fun k => ComputableInExpTime (SharpKSAT k) encCNF encNat CNF.numVars)
    (fun _ _ _ hle h => h.mono hle) SharpKSAT_computableInExpTime_one sharpSatExponent_mono).symm

/-- Decision hardness implies counting hardness (`ETH → SharpETH`); note both hypotheses are
refuted in this library, while the contrapositive transfer `DecidableInSubexpTime.KSAT_of_SharpKSAT`
is unconditional. -/
theorem ETH.sharpETH (h : ETH) : SharpETH :=
  SharpETH_iff_sharpSatExponent_pos.mpr
    ((ETH_iff_satExponent_pos.mp h).trans_le (satExponent_le_sharpSatExponent 3))

/-- Strong decision hardness implies strong counting hardness (`SETH → SharpSETH`); the underlying
fixed-width transfer `DecidableInExpTime.KSAT_of_SharpKSAT` is unconditional. -/
theorem SETH.sharpSETH (h : SETH) : SharpSETH :=
  SharpSETH_iff_tendsto.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le (SETH_iff_tendsto.1 h)
    tendsto_const_nhds satExponent_le_sharpSatExponent sharpSatExponent_le_one

/-! ### Finite-prefix suprema, `SETH → ETH`, and unrestricted `SAT` -/

/-- Dropping any finite prefix `k < K` leaves `⨆ k, satExponent k` unchanged. -/
theorem iSup_ge_satExponent_eq_iSup (K : ℕ) :
    (⨆ k : {k : ℕ // K ≤ k}, satExponent k.val) = ⨆ k : ℕ, satExponent k :=
  iSup_ge_eq_iSup_of_monotone satExponent_mono satExponent_le_one K

/-- `SETH` holds iff `⨆ k : ℕ, satExponent k = 1`. -/
theorem SETH_iff_iSup_eq_one : SETH ↔ (⨆ k : ℕ, satExponent k) = 1 :=
  SETH_iff_tendsto.trans
    (tendsto_atTop_nhds_one_iff_iSup_eq_one satExponent_mono satExponent_le_one)

/-- `SETH` holds iff `⨆ k ≥ 3, satExponent k = 1`. -/
theorem SETH_iff_iSup_ge_three_eq_one :
    SETH ↔ (⨆ k : {k : ℕ // 3 ≤ k}, satExponent k.val) = 1 := by
  rw [iSup_ge_satExponent_eq_iSup 3, SETH_iff_iSup_eq_one]

/-- Dropping any finite prefix `k < K` leaves `⨆ k, sharpSatExponent k` unchanged. -/
theorem iSup_ge_sharpSatExponent_eq_iSup (K : ℕ) :
    (⨆ k : {k : ℕ // K ≤ k}, sharpSatExponent k.val) = ⨆ k : ℕ, sharpSatExponent k :=
  iSup_ge_eq_iSup_of_monotone sharpSatExponent_mono sharpSatExponent_le_one K

/-- `SharpSETH` holds iff `⨆ k : ℕ, sharpSatExponent k = 1`. -/
theorem SharpSETH_iff_iSup_eq_one : SharpSETH ↔ (⨆ k : ℕ, sharpSatExponent k) = 1 :=
  SharpSETH_iff_tendsto.trans
    (tendsto_atTop_nhds_one_iff_iSup_eq_one sharpSatExponent_mono sharpSatExponent_le_one)

/-- `SharpSETH` holds iff `⨆ k ≥ 3, sharpSatExponent k = 1`. -/
theorem SharpSETH_iff_iSup_ge_three_eq_one :
    SharpSETH ↔ (⨆ k : {k : ℕ // 3 ≤ k}, sharpSatExponent k.val) = 1 := by
  rw [iSup_ge_sharpSatExponent_eq_iSup 3, SharpSETH_iff_iSup_eq_one]

/-- Clause-splitting reduction (`toThreeSAT`) transfers subexponential clause-count decidability of
`ThreeSAT` to `KSAT k` for every fixed width `k` (each width-`≤ k` clause splits into at most
`max 1 k` width-`≤ 3` clauses). -/
theorem DecidableInSubexpTime.KSAT_length_of_ThreeSAT_length (k : ℕ)
    (h3 : DecidableInSubexpTime ThreeSAT encCNF List.length) :
    DecidableInSubexpTime (KSAT k) encCNF List.length := by
  refine h3.of_reduction
    (ComputableInPolyTime.ite' (computableInPolyTime_all_length_le k)
      computableInPolyTime_toThreeSAT (ComputableInPolyTime.const [[]]))
    (fun φ => ?_) (c := max 1 k) fun φ => ?_
  · split_ifs with hw
    · simp_all [KSAT, SAT, mem_ThreeSAT_toThreeSAT_iff]
    · simp_all [KSAT, ThreeSAT, CNF.Satisfiable]
  · split_ifs with hw
    · rw [toThreeSAT, CNF.relabel, List.length_map, CNF.length_to3CNF]
      have hsum : (φ.map fun c => max 1 (c.length - 2)).sum ≤ φ.length * max 1 k :=
        List.sum_map_le_length_mul fun c hc => max_le_max_left 1 ((Nat.sub_le c.length 2).trans
          (decide_eq_true_eq.mp (List.all_eq_true.mp hw c hc)))
      exact hsum.trans ((Nat.mul_comm _ _).trans_le (Nat.le_add_right _ _))
    · simp [le_trans (le_max_left 1 k) (Nat.le_add_left _ _)]

/-- **Strong ETH implies ETH (`SETH → ETH`)** via clause-splitting (`toThreeSAT`) and IPZ
sparsification (`DecidableInSubexpTime.numVars_of_length`), without invoking the native counting
refutation: if `ThreeSAT` is decidable in subexponential time in variables, then it is decidable in
subexponential time in clauses, hence every fixed-width `KSAT k` is decidable in subexponential
time in clauses and (by sparsification) in variables, contradicting `SETH`. -/
theorem SETH.eth (h : SETH) : ETH := by
  rw [ETH_iff_not_decidableInSubexpTime_length]
  intro h3_len
  obtain ⟨k, hk⟩ := h (1 / 2) (by norm_num)
  exact hk <| (by norm_num : (1 : ℝ) / 2 = 1 - 1 / 2) ▸
    (DecidableInSubexpTime.KSAT_length_of_ThreeSAT_length k h3_len).numVars_of_length
      (1 / 2) (by norm_num)

/-- **Unrestricted `SAT` exponent**: infimum of `δ ≥ 0` such that `SAT` (with unbounded clause
width) is decidable within time `2 ^ (δ * n) * poly(L)`. Unlike `SETH`, which takes `⨆ k, s_k` over
fixed clause widths, `unrestrictedSatExponent` requires a single machine per `δ` handling arbitrary
clause widths simultaneously. -/
@[expose] noncomputable def unrestrictedSatExponent : ℝ :=
  rateExponent (DecidableInExpTime SAT encCNF CNF.numVars)

theorem unrestrictedSatExponent_nonneg : 0 ≤ unrestrictedSatExponent :=
  rateExponent_nonneg _

theorem unrestrictedSatExponent_le_one : unrestrictedSatExponent ≤ 1 :=
  rateExponent_le_one SAT_decidableInExpTime_one

/-- Every fixed-width exponent `satExponent k` is bounded above by `unrestrictedSatExponent`. -/
theorem satExponent_le_unrestrictedSatExponent (k : ℕ) :
    satExponent k ≤ unrestrictedSatExponent :=
  rateExponent_le_rateExponent SAT_decidableInExpTime_one fun _ hδ h => by
    rw [KSAT_eq_inter k (KSAT_subset_SAT k) le_rfl]
    exact h.inter (computableInPolyTime_all_length_le k) hδ

/-- `⨆ k, satExponent k ≤ unrestrictedSatExponent`. -/
theorem iSup_satExponent_le_unrestrictedSatExponent :
    (⨆ k : ℕ, satExponent k) ≤ unrestrictedSatExponent :=
  ciSup_le satExponent_le_unrestrictedSatExponent

/-! ### Clause-measured vs. variable-measured counting rates (counting sparsification) -/

/-- **From variables to clauses for `#k-SAT`.** Because a width-`≤ k` formula with `m` clauses has
at most `k * m` variables, a `#k-SAT` counter at variable rate `δ ≥ 0` runs at clause rate
`k * δ`. -/
theorem ComputableInExpTime.SharpKSAT_length_of_numVars {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ComputableInExpTime (SharpKSAT k) encCNF encNat CNF.numVars δ) :
    ComputableInExpTime (SharpKSAT k) encCNF encNat List.length (k * δ) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨e', hite⟩ := h.ite_polyTime_of_le (computableInPolyTime_all_length_le k)
    (ComputableInPolyTime.const 0) (y := fun φ => k * δ * φ.length)
    (fun _ => by positivity) fun φ hφ => by
      cast_nlinarith [CNF.numVars_le_mul_length (by simpa using hφ)]
  exact ⟨e', by simpa only [ite_all_length_le_SharpKSAT le_rfl] using hite⟩

/-- Subexponential `#k-SAT` counting in `numVars` gives subexponential counting in `length`. -/
theorem ComputableInSubexpTime.SharpKSAT_length_of_numVars {k : ℕ}
    (h : ComputableInSubexpTime (SharpKSAT k) encCNF encNat CNF.numVars) :
    ComputableInSubexpTime (SharpKSAT k) encCNF encNat List.length := fun δ hδ =>
  ((h (δ / (k + 1)) (by positivity)).SharpKSAT_length_of_numVars (by positivity)).mono
    (natCast_mul_div_add_one_le hδ.le k)

/-- **From clauses to variables via disjoint counting sparsification.** For every width `k` and
every `ε > 0`, there is a constant `c` such that any `#k-SAT` counter within time
`2 ^ (δ * m) · poly(L)` (`δ ≥ 0`, `m = φ.length`) yields a `#k-SAT` counter within time
`2 ^ ((ε + c * δ) * n) · poly(L)` (`n = φ.numVars`). -/
theorem exists_computableInExpTime_SharpKSAT_numVars_of_length (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ∀ δ : ℝ, 0 ≤ δ →
      ComputableInExpTime (SharpKSAT k) encCNF encNat List.length δ →
      ComputableInExpTime (SharpKSAT k) encCNF encNat CNF.numVars (ε + c * δ) := by
  open CountingSparsify ClauseSet.Sparsification in
  set K : ℕ := max k 1
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / ε)
  have hB1 : 1 ≤ B := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < 1 / ε).trans hB)
  have hBε : 1 / (B : ℝ) ≤ ε := (one_div_le (by positivity : (0 : ℝ) < B) hε).mpr hB.le
  set M : ℕ := countingThresholdBase K B
  refine ⟨occBound K M, fun δ hδ ⟨e, h⟩ => ?_⟩
  obtain ⟨t, c, hgO, ht⟩ := h.exists_computableInO
  obtain ⟨T, C₀, E, hsearchO, hT⟩ :=
    exists_computableInO_search_countingThresholdBase (le_max_right k 1) (le_max_left k 1) hB1 hgO
      (fun ψ _ _ => SharpKSAT_le_two_pow_numVars k ψ) hδ ht
  rw [show search M K k B (SharpKSAT k) = SharpKSAT k from funext fun φ =>
    search_eq_ite_modelCount ((by decide : 1 ≤ 2).trans (two_le_countingThresholdBase K B))
      (le_max_right k 1) (two_le_countingThresholdBase K B) (le_max_left k 1)
      (countingTreeBound_countingThresholdBase (le_max_right k 1) hB1)
      (fun ψ hw _ => SharpKSAT_of_width hw) φ] at hsearchO
  refine (ComputableInExpTime.of_computableInO
    (δ := 1 / B + occBound K M * δ) hsearchO (2 * C₀ + 1) E fun φ => ?_).mono (by linarith)
  cast_nlinarith [hT φ, one_le_two_rpow_mul_pow (L := (encCNF φ).length) (e := E)
    (by positivity : 0 ≤ (1 / (B : ℝ) + occBound K M * δ) * φ.numVars)]

/-- Subexponential `#k-SAT` counting in clause count `length` gives subexponential counting in
variable count `numVars`. -/
theorem ComputableInSubexpTime.SharpKSAT_numVars_of_length {k : ℕ}
    (h : ComputableInSubexpTime (SharpKSAT k) encCNF encNat List.length) :
    ComputableInSubexpTime (SharpKSAT k) encCNF encNat CNF.numVars := fun δ hδ => by
  obtain ⟨c, hc⟩ := exists_computableInExpTime_SharpKSAT_numVars_of_length k (half_pos hδ)
  refine (hc _ (by positivity) (h (δ / 2 / (c + 1)) (by positivity))).mono ?_
  linarith [natCast_mul_div_add_one_le (half_pos hδ).le c]

/-- **`#ETH` in terms of clauses:** `SharpETH` holds iff `#3-SAT` is not computable in
subexponential time in the number of clauses. -/
theorem SharpETH_iff_not_computableInSubexpTime_length :
    SharpETH ↔ ¬ComputableInSubexpTime SharpThreeSAT encCNF encNat List.length := by
  rw [SharpETH_iff_not_computableInSubexpTime, ← SharpKSAT_three]
  exact ⟨fun h hlen => h hlen.SharpKSAT_numVars_of_length,
    fun h hnum => h hnum.SharpKSAT_length_of_numVars⟩

end Cslib.Complexity
