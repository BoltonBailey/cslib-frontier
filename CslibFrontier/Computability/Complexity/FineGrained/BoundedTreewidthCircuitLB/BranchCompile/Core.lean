/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.PackedLayout
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import Mathlib.Tactic.Linarith

/-!
# Core definitions, wire substitution, and branch-family lifting for `BranchCompile`

Internal module for
`CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.BranchCompile`.
Defines the wire-substitution primitives, carry/range/switch unit-clause families, unified clause
and switch branch builders, and `allBranchCNFsFromTemplates`, together with their bit-level
substitution semantics (`WireModeRel`), width/variable bounds (`BoundedCNF`), and unified
three-copy / branch-family lifting lemmas (`threeCopyBranch_sat_iff`, `branchFamily_unsat_iff`).
-/

namespace Cslib.Complexity.BoundedTreewidthCircuitLB.BranchCompileInternal

open Cslib.Logic.PL Cslib.BitonicSort Cslib.Complexity.CookLevin.Quasilinear

@[expose] public section

/-! ### Wire-level substitution primitives and branch CNF builders -/

/-- Whether wire `w` of an `r`-bit witness input is constant under `(mode, param)`. -/
def wireIsConst (τ r mode param w : ℕ) : Bool :=
  decide (w < r) &&
    let k := r - 1 - w
    (decide (τ ≤ k) || (mode == 0) || ((mode == 2) && decide (k ≤ param)) ||
      ((mode == 4) && (k == param)))

/-- Constant bit value assigned to wire `w` when `wireIsConst τ r mode param w = true`. -/
def wireConstVal (τ r mode param high constLow w : ℕ) : Bool :=
  let k := r - 1 - w
  if τ ≤ k then high.testBit (k - τ)
  else if mode == 0 then constLow.testBit k
  else if mode == 2 then k == param
  else false

/-- Whether the branch variable representing wire `w` must be negated (partner bit-flip mode). -/
def wireFlip (τ r mode param w : ℕ) : Bool :=
  decide (w < r) &&
    let k := r - 1 - w
    (decide (k < τ) && (mode == 3) && (k == param))

/-- Branch variable index assigned to non-constant wire `w` in literal copy `copyIdx`. -/
def wireVar (τ r copyIdx cutLen w : ℕ) : ℕ :=
  if w < r then r - 1 - w else τ + copyIdx * cutLen + (w - r)

/-- Substitute constants, polarity flips, and variable renamings into a single clause. -/
def substClauseBy (isC cVal flipF : ℕ → Bool) (varF : ℕ → ℕ) (cl : Clause ℕ) : CNF ℕ :=
  if cl.any fun lit => isC lit.1 && (cVal lit.1 == lit.2) then []
  else [cl.flatMap fun lit =>
    if isC lit.1 then [] else [(varF lit.1, lit.2 ^^ flipF lit.1)]]

/-- Instantiate `cnfF` (`sign = true`) or `cnfT` (`sign = false`) for literal copy `copyIdx`. -/
def substLitCopy (τ r copyIdx cutLen : ℕ) (cnfF cnfT : CNF ℕ)
    (mode param high constLow : ℕ) (sign : Bool) : CNF ℕ :=
  (if sign then cnfF else cnfT).flatMap
    (substClauseBy (wireIsConst τ r mode param) (wireConstVal τ r mode param high constLow)
      (wireFlip τ r mode param) (wireVar τ r copyIdx cutLen))

/-- Unit clauses constraining bits `0, …, p - 1` to `true` and bit `p` to `false`. -/
def carryUnits (p : ℕ) : CNF ℕ :=
  ((List.range p).map fun k => [(k, true)]) ++ [[(p, false)]]

/-- Unit clauses for the `d`-th branch (`0 ≤ d ≤ τ`) enforcing `a ≤ t` on `τ`-bit indices `t`. -/
def geUnits (τ a d : ℕ) : CNF ℕ :=
  if d = τ then (List.range τ).map fun k => [(k, a.testBit k)]
  else if a.testBit d then [[]]
  else [(d, true)] :: (List.range (τ - (d + 1))).map fun i => [(d + 1 + i, a.testBit (d + 1 + i))]

/-- Record-field index for a non-index bit `b ≥ Λ.τ` of layer-0 payload `Λ.pay0 j w b`. -/
def pay0Field (Λ : Layout) (j b : ℕ) : ℕ :=
  if b < Λ.τ + Λ.W then Λ.offPos j + (b - Λ.τ)
  else if b < Λ.τ + Λ.W + 2 then Λ.offTape j + (b - (Λ.τ + Λ.W))
  else Λ.offTape j + 6 + (b - (Λ.τ + Λ.W + 2))

/-- Flat clause index for family index `famIdx`, instance `inst`, gate `gIdx`, and clause `s`. -/
def blockClauseIdxAt (Λ : Layout) (R famIdx inst gIdx s : ℕ) : ℕ :=
  4 * Λ.count .switch + (((famIdx * Λ.MAXI + inst) * Λ.G R + gIdx) * 4 + s)

/-- Map `true ↦ 0` (`vTT`) and `false ↦ 8` (`vFF`) for layer-0 constant high words. -/
def cond08 (b : Bool) : ℕ := if b then 0 else 8

/-- Substitution mode for a clause literal under fixed (`shifted = false`) or shifted mode. -/
def clauseLitMode (shifted : Bool) (high₀ low₀ : ℕ) : ℕ :=
  if !shifted || decide (high₀ % 8 = 0) then 0 else if low₀ = 0 then 1 else 2

/-- Three-copy substitution body for a 3-literal clause `cl`. -/
def clauseBranchBody (τ r N cutLen : ℕ) (cnfF cnfT : CNF ℕ) (shifted : Bool) (p : ℕ)
    (cl : Clause ℕ) : CNF ℕ :=
  let litCopy (c : ℕ) : CNF ℕ :=
    let l := cl.getD c (0, true)
    let low₀ := l.1 % N
    let high₀ := l.1 / N
    substLitCopy τ r c cutLen cnfF cnfT (clauseLitMode shifted high₀ low₀) p high₀ low₀ l.2
  litCopy 0 ++ litCopy 1 ++ litCopy 2

/-- Branch CNF for a 3-literal clause `cl`, fixed (`shifted = false`) or shifted. -/
def clauseBranchCNF (τ r N cutLen : ℕ) (cnfF cnfT units : CNF ℕ) (shifted : Bool) (p : ℕ)
    (cl : Clause ℕ) : CNF ℕ :=
  units ++ clauseBranchBody τ r N cutLen cnfF cnfT shifted p cl

/-- Unit clause fixing bit `b` of `t` to `bBit` when compiling a layer-0 index-bit switch gate. -/
def switchUnits (τ ℓ b : ℕ) (bBit : Bool) : CNF ℕ :=
  if ℓ = 0 ∧ b < τ then [[(b, bBit)]] else []

/-- Middle-literal substitution mode for switch-gate clause `(ℓ, b, s)`. -/
def switchMidMode (τ ℓ b s : ℕ) : ℕ :=
  if ℓ = 0 ∧ b < τ then 0 else if decide (2 ≤ s) then 1 else 3

/-- Middle-literal substitution parameter for switch-gate clause `(ℓ, s)`. -/
def switchMidParam (Λ : Layout) (ℓ s : ℕ) : ℕ :=
  if decide (2 ≤ s) then 0 else Λ.expo ℓ

/-- Middle-literal substitution high word for switch-gate clause `(j, ℓ, b, s, bBit)`. -/
def switchMidHigh (Λ : Layout) (j ℓ b s : ℕ) (bBit : Bool) : ℕ :=
  if ℓ = 0 ∧ b < Λ.τ then
    cond08 ((decide (2 ≤ s) && bBit) ||
      (!decide (2 ≤ s) && (bBit ^^ decide (b = Λ.expo ℓ))))
  else if ℓ = 0 then 1 + 8 * pay0Field Λ j b
  else 2 + 8 * ((j * Λ.L + (ℓ - 1)) * Λ.P + b)

/-- Unified three-copy substitution body for switch-gate clause `(j, ℓ, b, s, bBit)`. -/
def switchBody (Λ : Layout) (r cutLen : ℕ) (cnfF cnfT : CNF ℕ)
    (j ℓ b s : ℕ) (bBit : Bool) : CNF ℕ :=
  let mk (c mode param high : ℕ) (sign : Bool) : CNF ℕ :=
    substLitCopy Λ.τ r c cutLen cnfF cnfT mode param high 0 sign
  mk 0 4 (Λ.expo ℓ) (3 + 8 * (j * Λ.L + ℓ)) (decide (2 ≤ s)) ++
    mk 1 (switchMidMode Λ.τ ℓ b s) (switchMidParam Λ ℓ s)
      (switchMidHigh Λ j ℓ b s bBit) (decide (s = 1 ∨ 3 ≤ s)) ++
    mk 2 1 0 (2 + 8 * ((j * Λ.L + ℓ) * Λ.P + b)) (!decide (s = 1 ∨ 3 ≤ s))

/-- Full branch CNF for switch-gate clause `(j, ℓ, b, s)` with optional layer-0 bit guess `bBit`. -/
def switchBranchCNF (Λ : Layout) (r cutLen : ℕ) (cnfF cnfT : CNF ℕ)
    (j ℓ b s : ℕ) (bBit : Bool) : CNF ℕ :=
  switchUnits Λ.τ ℓ b bBit ++ switchBody Λ r cutLen cnfF cnfT j ℓ b s bBit

/-- `(famIdx, inst)` pairs compiled individually as fixed clauses. -/
def fixedInstPairs (Λ : Layout) (n : ℕ) : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0)] ++ ((List.range n).map fun t => (4, t)) ++
    ((List.range Λ.k).map fun j => (6, j * Λ.N))

/-- `(famIdx, inst₀)` template pairs compiled across `0 ≤ t < Λ.N - 1` via carry branching. -/
def shiftedInstPairs (Λ : Layout) : List (ℕ × ℕ) :=
  [(3, 0)] ++ ((List.range Λ.k).map fun j => (5, j)) ++
    ((List.range Λ.k).map fun j => (6, j * Λ.N + 1))

/-- Branch CNFs for individually compiled fixed instances. -/
def fixedBranchCNFs (spec : PackedSpec) (x : List Bool) (cnfF cnfT : CNF ℕ)
    (cutLen : ℕ) : List (CNF ℕ) :=
  let Λ := spec.layout x
  let R := spec.D.pairs.length
  (fixedInstPairs Λ x.length).flatMap fun fi =>
    (List.range (Λ.G R)).flatMap fun gIdx =>
      (List.range 4).map fun s =>
        clauseBranchCNF Λ.τ (packedWidthR Λ R) Λ.N cutLen cnfF cnfT [] false 0
          (packedClauseAt Λ spec.D (x[·]?) (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s))

/-- Branch CNFs for carry-branched shifted families (`step`, `workMove`, `t + 1` `sorted`). -/
def shiftedBranchCNFs (spec : PackedSpec) (x : List Bool) (cnfF cnfT : CNF ℕ)
    (cutLen : ℕ) : List (CNF ℕ) :=
  let Λ := spec.layout x
  let R := spec.D.pairs.length
  (shiftedInstPairs Λ).flatMap fun fi =>
    (List.range (Λ.G R)).flatMap fun gIdx =>
      (List.range 4).flatMap fun s =>
        let cl₀ := packedClauseAt Λ spec.D (fun _ => none)
          (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s)
        (List.range Λ.τ).map fun p =>
          clauseBranchCNF Λ.τ (packedWidthR Λ R) Λ.N cutLen cnfF cnfT (carryUnits p) true p cl₀

/-- Branch CNFs for blank `inSym` positions (`x.length ≤ t < Λ.N`) via `geUnits`. -/
def inSymGeBranchCNFs (spec : PackedSpec) (x : List Bool) (cnfF cnfT : CNF ℕ)
    (cutLen : ℕ) : List (CNF ℕ) :=
  let Λ := spec.layout x
  let R := spec.D.pairs.length
  (List.range (Λ.G R)).flatMap fun gIdx =>
    (List.range 4).flatMap fun s =>
      let cl₀ := packedClauseAt Λ spec.D (fun _ => none) (blockClauseIdxAt Λ R 4 0 gIdx s)
      (List.range (Λ.τ + 1)).map fun d =>
        clauseBranchCNF Λ.τ (packedWidthR Λ R) Λ.N cutLen cnfF cnfT (geUnits Λ.τ x.length d) true
          0 cl₀

/-- Branch CNFs for all Bitonic switching-layer gates. -/
def switchBranchCNFs (spec : PackedSpec) (x : List Bool) (cnfF cnfT : CNF ℕ)
    (cutLen : ℕ) : List (CNF ℕ) :=
  let Λ := spec.layout x
  let r := packedWidthR Λ spec.D.pairs.length
  (List.range Λ.k).flatMap fun j =>
    (List.range Λ.L).flatMap fun ℓ =>
      (List.range Λ.P).flatMap fun b =>
        (List.range 4).flatMap fun s =>
          if ℓ = 0 ∧ b < Λ.τ then
            [switchBranchCNF Λ r cutLen cnfF cnfT j ℓ b s false,
             switchBranchCNF Λ r cutLen cnfF cnfT j ℓ b s true]
          else [switchBranchCNF Λ r cutLen cnfF cnfT j ℓ b s false]

/-- Full template-level branching CNF compiler combining all four clause families. -/
def allBranchCNFsFromTemplates (spec : PackedSpec) (x : List Bool) (cnfF cnfT : CNF ℕ)
    (cutLen : ℕ) : List (CNF ℕ) :=
  fixedBranchCNFs spec x cnfF cnfT cutLen ++
    shiftedBranchCNFs spec x cnfF cnfT cutLen ++
    inSymGeBranchCNFs spec x cnfF cnfT cutLen ++
    switchBranchCNFs spec x cnfF cnfT cutLen

/-- A CNF has clause width at most `K` and all variable indices strictly below `B`. -/
def BoundedCNF (K B : ℕ) (φ : CNF ℕ) : Prop :=
  (∀ cl ∈ φ, cl.length ≤ K) ∧ (∀ cl ∈ φ, ∀ lit ∈ cl, lit.1 < B)

/-- Semantic contract connecting substitution mode `(mode, param, constLow)` on index `t` to the
resulting low-`τ`-bit value `lowVal`. -/
def WireModeRel (τ t mode param constLow lowVal : ℕ) : Prop :=
  (mode = 0 ∧ lowVal = constLow ∧ constLow < 2 ^ τ) ∨
  (mode = 1 ∧ lowVal = t) ∨
  (mode = 2 ∧ lowVal = t + 1 ∧ param < τ ∧ (∀ j < param, t.testBit j = true) ∧
    t.testBit param = false) ∨
  (mode = 3 ∧ lowVal = partner param t ∧ param < τ) ∨
  (mode = 4 ∧ lowVal = low param t ∧ param < τ)

/-- Bundled cut-bounded circuit CNF templates `(cnfF, cnfT)` realizing a Boolean function `evalW`
on `r`-bit inputs with `cutLen` auxiliary cut variables. -/
structure CutTemplate (r cutLen : ℕ) where
  /-- CNF template asserting `evalW y = false`. -/
  cnfF : CNF ℕ
  /-- CNF template asserting `evalW y = true`. -/
  cnfT : CNF ℕ
  /-- Boolean function represented by the template pair. -/
  evalW : Cslib.BitString r → Bool
  /-- Every literal in `cnfF` has variable index `< r + cutLen`. -/
  varsF : ∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < r + cutLen
  /-- Every literal in `cnfT` has variable index `< r + cutLen`. -/
  varsT : ∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < r + cutLen
  /-- Existential characterization of `evalW y = target` via `cnfF` and `cnfT`. -/
  eval_iff : ∀ (y : Cslib.BitString r) (target : Bool), evalW y = target ↔
    ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
      (fun w => if hw : w < r then y ⟨w, hw⟩
        else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) = true

/-- Evaluation of `T.evalW` on the big-endian `r`-bit encoding of `v : ℕ`. -/
def CutTemplate.evalNat {r cutLen : ℕ} (T : CutTemplate r cutLen) (v : ℕ) : Bool :=
  T.evalW fun i => v.testBit (r - 1 - i.val)

end

public section

/-! ### Bit-level helpers -/

/-- Little-endian `τ`-bit natural number encoded by the first `τ` variables of `σ`. -/
def bitsNat (τ : ℕ) (σ : ℕ → Bool) : ℕ :=
  (Cslib.BitString.equivFin τ fun i : Fin τ => σ i.val).val

/-- Combined branch assignment placing the `τ` bits of `t` on `[0, τ)` and three cut-witness
copies `zs 0, zs 1, zs 2` on consecutive `cutLen`-blocks starting at `τ`. -/
def combineBranchAssign (τ cutLen t : ℕ) (zs : Fin 3 → Fin cutLen → Bool) (v : ℕ) : Bool :=
  if v < τ then t.testBit v
  else if h : v - τ < 3 * cutLen then
    have hcut : 0 < cutLen := by omega
    zs ⟨(v - τ) / cutLen, (Nat.div_lt_iff_lt_mul hcut).2 h⟩ ⟨(v - τ) % cutLen, Nat.mod_lt _ hcut⟩
  else false

/-- Bit `k` of `partner e w` is `w.testBit k` flipped iff `k = e`. -/
theorem testBit_partner (e w k : ℕ) :
    (partner e w).testBit k = (w.testBit k ^^ decide (k = e)) := by
  unfold partner
  split_ifs with hb
  · rw [Nat.testBit_sub_two_pow hb k]
    by_cases hke : k = e <;> simp [hke, hb]
  · have hset : (w + 2 ^ e).testBit e = true := by
      rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Bool.eq_false_iff.mpr hb]
      rfl
    have hsub := Nat.testBit_sub_two_pow hset k
    rw [Nat.add_sub_cancel] at hsub
    by_cases hke : k = e <;> simp_all

private theorem testBit_low_eq (e w k : ℕ) :
    (low e w).testBit k = (w.testBit k && decide (k ≠ e)) := by
  unfold low
  split_ifs with hb
  · exact Nat.testBit_sub_two_pow hb k
  · by_cases hke : k = e <;> simp [hke, Bool.eq_false_iff.mpr hb]

/-- `bitsNat τ σ` is strictly below `2 ^ τ`. -/
theorem bitsNat_lt (τ : ℕ) (σ : ℕ → Bool) : bitsNat τ σ < 2 ^ τ :=
  (Cslib.BitString.equivFin τ _).isLt

/-- For `k < τ`, bit `k` of `bitsNat τ σ` equals `σ k`. -/
theorem testBit_bitsNat {τ k : ℕ} (σ : ℕ → Bool) (hk : k < τ) :
    (bitsNat τ σ).testBit k = σ k :=
  Cslib.BitString.testBit_equivFin (fun i : Fin τ => σ i.val) ⟨k, hk⟩

/-! ### Bounded CNF invariant and substitution bounds -/

private theorem BoundedCNF.append {K B : ℕ} {a b : CNF ℕ}
    (ha : BoundedCNF K B a) (hb : BoundedCNF K B b) : BoundedCNF K B (a ++ b) :=
  ⟨fun cl h => (List.mem_append.mp h).elim (ha.1 cl) (hb.1 cl),
   fun cl h => (List.mem_append.mp h).elim (ha.2 cl) (hb.2 cl)⟩

private theorem BoundedCNF.numVars_le {K B : ℕ} {φ : CNF ℕ} (h : BoundedCNF K B φ) :
    φ.numVars ≤ B := by
  rw [← CNF.length_distinctVars, ← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)]
  refine (Finset.card_le_card fun v hv => Finset.mem_range.mpr ?_).trans_eq (Finset.card_range _)
  obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
  obtain ⟨cl, hcl, hlit'⟩ := List.mem_flatten.mp hlit
  exact h.2 cl hcl lit hlit'

private theorem eval_substCNFBy (isC cVal flipF : ℕ → Bool) (varF : ℕ → ℕ)
    (φ : CNF ℕ) (σ : ℕ → Bool) :
    CNF.eval σ (φ.flatMap (substClauseBy isC cVal flipF varF)) =
      φ.eval fun w => if isC w then cVal w else σ (varF w) ^^ flipF w := by
  rw [Bool.eq_iff_iff, CNF.eval_flatMap_eq_true_iff, CNF.eval_eq_true_iff]
  refine forall₂_congr fun cl _ => ?_
  unfold substClauseBy
  split_ifs with hany
  · simp only [CNF.eval_nil, true_iff, Clause.eval_eq_true_iff]
    obtain ⟨lit, hlit, hsat⟩ := List.any_eq_true.mp hany
    rw [Bool.and_eq_true, beq_iff_eq] at hsat
    exact ⟨lit, hlit, by simp [hsat.1, hsat.2]⟩
  · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_eq_true_iff,
      List.mem_flatMap]
    have hlit_iff (lit : ℕ × Bool) (hlit : lit ∈ cl) :
        (∃ a ∈ (if isC lit.1 then [] else [(varF lit.1, lit.2 ^^ flipF lit.1)]), σ a.1 = a.2) ↔
          (if isC lit.1 then cVal lit.1 else σ (varF lit.1) ^^ flipF lit.1) = lit.2 := by
      by_cases hc : isC lit.1 = true
      · simp only [hc, ↓reduceIte, List.not_mem_nil, false_and, exists_false, false_iff]
        exact fun heq => hany (List.any_eq_true.mpr ⟨lit, hlit, by simp [hc, heq]⟩)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, exists_eq_left]
        cases σ (varF lit.1) <;> cases lit.2 <;> cases flipF lit.1 <;> simp
    exact ⟨fun ⟨a, ⟨lit, hlit, ha⟩, hσ⟩ => ⟨lit, hlit, (hlit_iff lit hlit).mp ⟨a, ha, hσ⟩⟩,
      fun ⟨lit, hlit, hσ⟩ => let ⟨a, ha, hσa⟩ := (hlit_iff lit hlit).mpr hσ
        ⟨a, ⟨lit, hlit, ha⟩, hσa⟩⟩

private theorem substCNFBy_bounded (isC cVal flipF : ℕ → Bool) (varF : ℕ → ℕ)
    {φ : CNF ℕ} {K B : ℕ} (hK : ∀ cl ∈ φ, cl.length ≤ K)
    (hB : ∀ cl ∈ φ, ∀ lit ∈ cl, isC lit.1 = false → varF lit.1 < B) :
    BoundedCNF K B (φ.flatMap (substClauseBy isC cVal flipF varF)) := by
  have hflat_le (cl : Clause ℕ) : (cl.flatMap fun lit =>
      if isC lit.1 then [] else [(varF lit.1, lit.2 ^^ flipF lit.1)]).length ≤ cl.length := by
    induction cl with
    | nil => simp
    | cons lit rest ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> omega
  have hcl {cl₀ cl} (hcl₀ : cl₀ ∈ φ) (h : cl ∈ substClauseBy isC cVal flipF varF cl₀) :
      cl.length ≤ K ∧ ∀ lit ∈ cl, lit.1 < B := by
    unfold substClauseBy at h
    split_ifs at h
    · exact nomatch h
    · obtain rfl := List.mem_singleton.mp h
      refine ⟨(hflat_le cl₀).trans (hK cl₀ hcl₀), fun _ hlit => ?_⟩
      obtain ⟨lit₀, hlit₀, hm⟩ := List.mem_flatMap.mp hlit
      split_ifs at hm with hc
      · exact nomatch hm
      · exact (List.mem_singleton.mp hm) ▸ hB cl₀ hcl₀ lit₀ hlit₀ (Bool.eq_false_iff.mpr hc)
  exact ⟨fun _ h => let ⟨_, hcl₀, hm⟩ := List.mem_flatMap.mp h; (hcl hcl₀ hm).1,
    fun _ h => let ⟨_, hcl₀, hm⟩ := List.mem_flatMap.mp h; (hcl hcl₀ hm).2⟩

private theorem substLitCopy_bounded {τ r copyIdx cutLen K : ℕ} {cnfF cnfT : CNF ℕ}
    (hcopy : copyIdx < 3) (hF : BoundedCNF K (r + cutLen) cnfF)
    (hT : BoundedCNF K (r + cutLen) cnfT) (mode param high constLow : ℕ) (sign : Bool) :
    BoundedCNF K (τ + 3 * cutLen)
      (substLitCopy τ r copyIdx cutLen cnfF cnfT mode param high constLow sign) := by
  have hsrc : BoundedCNF K (r + cutLen) (if sign then cnfF else cnfT) := by
    cases sign <;> assumption
  refine substCNFBy_bounded _ _ _ _ hsrc.1 fun cl hcl lit hlit hnc => ?_
  have hlt := hsrc.2 cl hcl lit hlit
  unfold wireVar
  split_ifs with hwr
  · unfold wireIsConst at hnc
    simp only [hwr, decide_true, Bool.true_and, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hnc
    omega
  · have hdiff : lit.1 - r < cutLen := by omega
    nlinarith

/-- Clause-width and variable-count bounds for a unit prefix followed by three `substLitCopy`
blocks. -/
theorem width_vars_units_threeCopies {τ r cutLen K : ℕ} {cnfF cnfT u : CNF ℕ}
    {m0 p0 h0 c0 m1 p1 h1 c1 m2 p2 h2 c2 : ℕ} {s0 s1 s2 : Bool}
    (hF : BoundedCNF K (r + cutLen) cnfF) (hT : BoundedCNF K (r + cutLen) cnfT)
    (hu : BoundedCNF K τ u) :
    let φ := u ++ (substLitCopy τ r 0 cutLen cnfF cnfT m0 p0 h0 c0 s0 ++
      substLitCopy τ r 1 cutLen cnfF cnfT m1 p1 h1 c1 s1 ++
      substLitCopy τ r 2 cutLen cnfF cnfT m2 p2 h2 c2 s2)
    (∀ cl ∈ φ, cl.length ≤ K) ∧ φ.numVars ≤ τ + 3 * cutLen := by
  have hu' : BoundedCNF K (τ + 3 * cutLen) u :=
    ⟨hu.1, fun cl hcl lit hlit => (hu.2 cl hcl lit hlit).trans_le (Nat.le_add_right _ _)⟩
  have h := hu'.append
    (((substLitCopy_bounded (copyIdx := 0) (by decide) hF hT m0 p0 h0 c0 s0).append
      (substLitCopy_bounded (copyIdx := 1) (by decide) hF hT m1 p1 h1 c1 s1)).append
      (substLitCopy_bounded (copyIdx := 2) (by decide) hF hT m2 p2 h2 c2 s2))
  exact ⟨h.1, h.numVars_le⟩

/-! ### Wire substitution semantics -/

private theorem lowVal_lt_of_wireModeRel {τ t mode param constLow lowVal : ℕ}
    (ht : t < 2 ^ τ) (hm : WireModeRel τ t mode param constLow lowVal) : lowVal < 2 ^ τ := by
  rcases hm with ⟨_, rfl, hc⟩ | ⟨_, rfl⟩ | ⟨_, rfl, hp, _, hfp⟩ | ⟨_, rfl, hp⟩ | ⟨_, rfl, hp⟩
  · exact hc
  · exact ht
  · have hne : t ≠ 2 ^ τ - 1 := fun heq => by
      rw [heq, Nat.testBit_two_pow_sub_one, decide_eq_true hp] at hfp
      exact Bool.false_ne_true hfp.symm
    have := Nat.one_le_two_pow (n := τ)
    omega
  · exact partner_lt hp ht
  · exact (low_le param t).trans_lt ht

private theorem wireSubst_eq {τ r copyIdx cutLen t mode param high constLow lowVal : ℕ}
    (ht : t < 2 ^ τ) (hm : WireModeRel τ t mode param constLow lowVal)
    (σ : ℕ → Bool) (hσ : ∀ k < τ, σ k = t.testBit k)
    (z : Fin cutLen → Bool) (hz : ∀ i : Fin cutLen, σ (τ + copyIdx * cutLen + i.val) = z i)
    {w : ℕ} (hw : w < r + cutLen) :
    (if wireIsConst τ r mode param w then wireConstVal τ r mode param high constLow w
      else σ (wireVar τ r copyIdx cutLen w) ^^ wireFlip τ r mode param w) =
    (if _ : w < r then (lowVal + 2 ^ τ * high).testBit (r - 1 - w)
      else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) := by
  have hlow_lt := lowVal_lt_of_wireModeRel ht hm
  by_cases hwr : w < r
  · simp only [hwr, ↓reduceDIte, Nat.testBit_add_two_pow_mul hlow_lt]
    set k := r - 1 - w with hk_def
    have hk_eq : r - 1 - w = k := hk_def.symm
    simp only [wireIsConst, wireConstVal, wireFlip, wireVar, hwr, decide_true, Bool.true_and, hk_eq]
    by_cases hkτ : τ ≤ k
    · simp [hkτ, show ¬ k < τ by omega]
    · have hklt : k < τ := by omega
      simp only [hkτ, hklt, decide_false, decide_true, Bool.false_or, Bool.true_and, ↓reduceIte]
      rcases hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hp, hones, hfp⟩ |
        ⟨rfl, rfl, hp⟩ | ⟨rfl, rfl, hp⟩
      · simp
      · simp [hσ k hklt]
      · rw [Nat.testBit_add_one_of_lowest hfp hones k]
        by_cases hkp : k ≤ param
        · by_cases hke : k = param
          · simp [hke, hfp]
          · simp [hkp, beq_eq_false_iff_ne.mpr hke, hones k (by omega)]
        · simp [hkp, hσ k hklt]
      · rw [testBit_partner]
        by_cases hke : k = param
        · simp [hke, hσ param hp]
        · simp [hke, beq_eq_false_iff_ne.mpr hke, hσ k hklt]
      · rw [testBit_low_eq]
        by_cases hke : k = param <;> simp [hke, hσ k hklt]
  · have hwc : w - r < cutLen := by omega
    simp [wireIsConst, wireFlip, wireVar, hwr, hwc, hz ⟨w - r, hwc⟩]

/-! ### Unit-clause bounds, soundness, and completeness -/

private theorem bounded_unit {K B v : ℕ} {b : Bool} (hK : 1 ≤ K) (hv : v < B) :
    BoundedCNF K B [[(v, b)]] :=
  ⟨by simp [hK], by simp only [List.mem_singleton, forall_eq, hv]⟩

private theorem bounded_unitMap {K B m : ℕ} {f : ℕ → ℕ} {g : ℕ → Bool}
    (hK : 1 ≤ K) (hf : ∀ i < m, f i < B) :
    BoundedCNF K B ((List.range m).map fun i => [(f i, g i)]) := by
  refine ⟨fun _ hcl => ?_, fun _ hcl _ hlit => ?_⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcl
    simpa using hK
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcl
    exact (List.mem_singleton.mp hlit) ▸ hf i (List.mem_range.mp hi)

private theorem eval_unitMap_iff (m : ℕ) (f : ℕ → ℕ) (g : ℕ → Bool) (σ : ℕ → Bool) :
    CNF.eval σ ((List.range m).map fun i => [(f i, g i)]) = true ↔ ∀ i < m, σ (f i) = g i := by
  simp [CNF.eval_map_eq_true_iff]

/-- Clause-width and variable-range bounds for `carryUnits p`. -/
theorem carryUnits_bounded {K τ p : ℕ} (hK : 1 ≤ K) (hp : p < τ) :
    BoundedCNF K τ (carryUnits p) :=
  (bounded_unitMap (f := id) (g := fun _ => true) hK fun _ hk => hk.trans hp).append
    (bounded_unit hK hp)

/-- Exact evaluation characterization of `carryUnits p`. -/
theorem eval_carryUnits_iff (p : ℕ) (σ : ℕ → Bool) :
    (carryUnits p).eval σ = true ↔ (∀ k < p, σ k = true) ∧ σ p = false := by
  simp [carryUnits, CNF.eval_append, eval_unitMap_iff]

/-- Clause-width and variable-range bounds for `geUnits τ a d`. -/
theorem geUnits_bounded {K τ a d : ℕ} (hK : 1 ≤ K) (hd : d < τ + 1) :
    BoundedCNF K τ (geUnits τ a d) := by
  unfold geUnits
  split_ifs with hdτ ha
  · exact bounded_unitMap hK fun _ hk => hk
  · simp [BoundedCNF]
  · exact (bounded_unit (b := true) hK (by omega)).append
      (bounded_unitMap (B := τ) (m := τ - (d + 1)) (f := fun i => d + 1 + i)
        (g := fun i => a.testBit (d + 1 + i)) hK fun _ hi => by omega)

/-- Clause-width and variable-range bounds for `switchUnits τ ℓ b bBit`. -/
theorem switchUnits_bounded {K τ ℓ b : ℕ} {bBit : Bool} (hK : 1 ≤ K) :
    BoundedCNF K τ (switchUnits τ ℓ b bBit) := by
  unfold switchUnits
  split_ifs with h0b
  · exact bounded_unit hK h0b.2
  · simp [BoundedCNF]

private theorem testBit_eq_of_agree {τ a t k : ℕ} (ha : a < 2 ^ τ) (ht : t < 2 ^ τ)
    (h : k < τ → a.testBit k = t.testBit k) : a.testBit k = t.testBit k :=
  if hk : k < τ then h hk else by
    rw [Nat.testBit_eq_false_of_lt_two_pow ha (by omega),
      Nat.testBit_eq_false_of_lt_two_pow ht (by omega)]

/-- Soundness of `geUnits τ a d`: any satisfying assignment matching the low `τ` bits of `t`
obeys `a ≤ t`. -/
theorem eval_geUnits_sound {τ a d t : ℕ} (ha : a < 2 ^ τ)
    (hd : d < τ + 1) {σ : ℕ → Bool} (hσ : ∀ k < τ, σ k = t.testBit k)
    (hev : (geUnits τ a d).eval σ = true) : a ≤ t := by
  rcases lt_or_ge t (2 ^ τ) with ht | hge
  · unfold geUnits at hev
    split_ifs at hev with hdτ had
    · rw [eval_unitMap_iff] at hev
      exact (Nat.eq_of_testBit_eq fun k => testBit_eq_of_agree ha ht fun hk => by
        rw [← hσ k hk, hev k hk]).le
    · simp at hev
    · rw [CNF.eval_cons, Bool.and_eq_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
        Literal.eval_eq_true_iff, eval_unitMap_iff] at hev
      refine (Nat.lt_of_testBit d (Bool.eq_false_iff.mpr had)
        (hσ d (by omega) ▸ hev.1) fun k hdk =>
          testBit_eq_of_agree ha ht fun hkτ => ?_).le
      have hki := hev.2 (k - (d + 1)) (by omega)
      rw [show d + 1 + (k - (d + 1)) = k by omega, hσ k hkτ] at hki
      exact hki.symm
  · exact (ha.trans_le hge).le

/-- Completeness of `geUnits τ a`: whenever `a ≤ t < 2 ^ τ`, some branch `d ≤ τ` is satisfied. -/
theorem exists_eval_geUnits_of_le {τ a t : ℕ} (ht : t < 2 ^ τ)
    (hle : a ≤ t) : ∃ d < τ + 1, ∀ σ : ℕ → Bool, (∀ k < τ, σ k = t.testBit k) →
      (geUnits τ a d).eval σ = true := by
  by_cases heq : a = t
  · refine ⟨τ, by omega, fun σ hσ => ?_⟩
    simpa [geUnits, eval_unitMap_iff, heq] using hσ
  · obtain ⟨hd_lt, hd_ne, hhi_eq⟩ := Cslib.BitString.highestDiff_spec (hle.trans_lt ht) ht heq
    set d := Cslib.BitString.highestDiff τ a t
    have hbits : a.testBit d = false ∧ t.testBit d = true := by
      cases ha_d : a.testBit d <;> cases ht_d : t.testBit d <;>
        first
        | exact ⟨rfl, rfl⟩
        | exact absurd (ha_d.trans ht_d.symm) hd_ne
        | exact absurd (Nat.lt_of_testBit d ht_d ha_d fun k hdk => (hhi_eq k hdk).symm) (by omega)
    refine ⟨d, by omega, fun σ hσ => ?_⟩
    simp only [geUnits, Nat.ne_of_lt hd_lt, ↓reduceIte, hbits.1, Bool.false_eq_true, CNF.eval_cons,
      Bool.and_eq_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff,
      eval_unitMap_iff]
    exact ⟨by rw [hσ d hd_lt, hbits.2], fun i hi => by
      rw [hσ (d + 1 + i) (by omega)]
      exact (hhi_eq (d + 1 + i) (by omega)).symm⟩

/-! ### Unified three-copy and branch-family lifting -/

private theorem combineBranchAssign_lt {τ cutLen t : ℕ} (zs : Fin 3 → Fin cutLen → Bool)
    {k : ℕ} (hk : k < τ) :
    combineBranchAssign τ cutLen t zs k = t.testBit k := by
  simp [combineBranchAssign, hk]

private theorem combineBranchAssign_copy {τ cutLen t : ℕ} (zs : Fin 3 → Fin cutLen → Bool)
    (c : Fin 3) (i : Fin cutLen) :
    combineBranchAssign τ cutLen t zs (τ + c.val * cutLen + i.val) = zs c i := by
  have hlt3 : c.val * cutLen + i.val < 3 * cutLen := by
    have := c.isLt
    have := i.isLt
    nlinarith
  simp only [combineBranchAssign, show ¬ τ + c.val * cutLen + i.val < τ by omega, ↓reduceIte,
    show τ + c.val * cutLen + i.val - τ = c.val * cutLen + i.val by omega, hlt3, ↓reduceDIte,
    Nat.mul_add_div_of_lt c.val i.isLt, Nat.mul_add_mod_of_lt i.isLt, Fin.eta]

private theorem eval_substLitCopy_iff {τ r copyIdx cutLen t mode param high constLow lowVal : ℕ}
    (T : CutTemplate r cutLen) (ht : t < 2 ^ τ)
    (hm : WireModeRel τ t mode param constLow lowVal) (sign : Bool) :
    let φ := substLitCopy τ r copyIdx cutLen T.cnfF T.cnfT mode param high constLow sign
    (∀ σ : ℕ → Bool, (∀ k < τ, σ k = t.testBit k) → φ.eval σ = true →
      T.evalNat (lowVal + 2 ^ τ * high) = !sign) ∧
    (T.evalNat (lowVal + 2 ^ τ * high) = !sign →
      ∃ z : Fin cutLen → Bool, ∀ σ : ℕ → Bool, (∀ k < τ, σ k = t.testBit k) →
        (∀ i : Fin cutLen, σ (τ + copyIdx * cutLen + i.val) = z i) → φ.eval σ = true) := by
  have hsrc_eq : (if sign then T.cnfF else T.cnfT) = (if !sign then T.cnfT else T.cnfF) := by
    cases sign <;> rfl
  have hsrc_vars : ∀ cl ∈ (if !sign then T.cnfT else T.cnfF), ∀ lit ∈ cl, lit.1 < r + cutLen := by
    cases sign <;> first | exact T.varsT | exact T.varsF
  have hev_eq (σ : ℕ → Bool) (z : Fin cutLen → Bool) (hσ : ∀ k < τ, σ k = t.testBit k)
      (hσz : ∀ i : Fin cutLen, σ (τ + copyIdx * cutLen + i.val) = z i) :
      (substLitCopy τ r copyIdx cutLen T.cnfF T.cnfT mode param high constLow sign).eval σ =
      (if !sign then T.cnfT else T.cnfF).eval
        (fun w => if _ : w < r then (lowVal + 2 ^ τ * high).testBit (r - 1 - w)
          else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) := by
    rw [substLitCopy, hsrc_eq, eval_substCNFBy]
    refine CNF.eval_congr fun w hw => ?_
    obtain ⟨cl, hcl, s, hws⟩ := CNF.mem_vars.1 hw
    exact wireSubst_eq ht hm σ hσ z hσz (hsrc_vars cl hcl (w, s) hws)
  exact ⟨fun σ hσ hsat => (T.eval_iff _ _).mpr ⟨fun i => σ (τ + copyIdx * cutLen + i.val),
      (hev_eq σ _ hσ fun _ => rfl).symm.trans hsat⟩,
    fun hW => let ⟨z, hz⟩ := (T.eval_iff _ _).mp hW
      ⟨z, fun σ hσ hσz => (hev_eq σ z hσ hσz).trans hz⟩⟩

/-- Unified soundness and completeness for any three-literal branch body `φ0 ++ φ1 ++ φ2` at a
single index `t < 2 ^ τ`. -/
theorem threeCopyBranch_sat_iff {τ r cutLen t : ℕ} (T : CutTemplate r cutLen)
    (ht : t < 2 ^ τ) {m0 p0 h0 c0 lv0 m1 p1 h1 c1 lv1 m2 p2 h2 c2 lv2 : ℕ}
    {s0 s1 s2 : Bool}
    (hr0 : WireModeRel τ t m0 p0 c0 lv0) (hr1 : WireModeRel τ t m1 p1 c1 lv1)
    (hr2 : WireModeRel τ t m2 p2 c2 lv2) :
    let φ0 := substLitCopy τ r 0 cutLen T.cnfF T.cnfT m0 p0 h0 c0 s0
    let φ1 := substLitCopy τ r 1 cutLen T.cnfF T.cnfT m1 p1 h1 c1 s1
    let φ2 := substLitCopy τ r 2 cutLen T.cnfF T.cnfT m2 p2 h2 c2 s2
    (∀ σ : ℕ → Bool, (∀ k < τ, σ k = t.testBit k) →
      CNF.eval σ (φ0 ++ φ1 ++ φ2) = true →
      Clause.eval T.evalNat [(lv0 + 2 ^ τ * h0, s0), (lv1 + 2 ^ τ * h1, s1),
        (lv2 + 2 ^ τ * h2, s2)] = false) ∧
    (Clause.eval T.evalNat [(lv0 + 2 ^ τ * h0, s0), (lv1 + 2 ^ τ * h1, s1),
        (lv2 + 2 ^ τ * h2, s2)] = false →
      ∃ zs : Fin 3 → Fin cutLen → Bool,
        CNF.eval (combineBranchAssign τ cutLen t zs) (φ0 ++ φ1 ++ φ2) = true) := by
  intro φ0 φ1 φ2
  have hnot (a b : Bool) : (¬ a = b) ↔ a = !b := by cases a <;> cases b <;> decide
  have hcl_iff : Clause.eval T.evalNat [(lv0 + 2 ^ τ * h0, s0), (lv1 + 2 ^ τ * h1, s1),
        (lv2 + 2 ^ τ * h2, s2)] = false ↔
      T.evalNat (lv0 + 2 ^ τ * h0) = !s0 ∧ T.evalNat (lv1 + 2 ^ τ * h1) = !s1 ∧
        T.evalNat (lv2 + 2 ^ τ * h2) = !s2 := by
    simp [Clause.eval_cons, Clause.eval_nil, hnot]
  refine ⟨fun σ hσ hsat => ?_, fun hfalse => ?_⟩
  · simp only [CNF.eval_append, Bool.and_eq_true] at hsat
    obtain ⟨⟨hs0, hs1⟩, hs2⟩ := hsat
    exact hcl_iff.mpr ⟨(eval_substLitCopy_iff T ht hr0 s0).1 σ hσ hs0,
      (eval_substLitCopy_iff T ht hr1 s1).1 σ hσ hs1,
      (eval_substLitCopy_iff T ht hr2 s2).1 σ hσ hs2⟩
  · obtain ⟨h0', h1', h2'⟩ := hcl_iff.mp hfalse
    obtain ⟨z0, hz0⟩ := (eval_substLitCopy_iff T ht hr0 s0).2 h0'
    obtain ⟨z1, hz1⟩ := (eval_substLitCopy_iff T ht hr1 s1).2 h1'
    obtain ⟨z2, hz2⟩ := (eval_substLitCopy_iff T ht hr2 s2).2 h2'
    refine ⟨![z0, z1, z2], ?_⟩
    simp only [CNF.eval_append, Bool.and_eq_true]
    exact ⟨⟨hz0 _ (fun _ hk => combineBranchAssign_lt _ hk) (combineBranchAssign_copy _ 0),
      hz1 _ (fun _ hk => combineBranchAssign_lt _ hk) (combineBranchAssign_copy _ 1)⟩,
      hz2 _ (fun _ hk => combineBranchAssign_lt _ hk) (combineBranchAssign_copy _ 2)⟩

/-- Lift a per-index three-copy body equivalence across a finite branch family
`units b ++ body b`. -/
theorem branchFamily_unsat_iff {α : Type} {τ cutLen : ℕ} {bs : List α}
    {P : ℕ → Prop} {Q : α → ℕ → Prop} {evalCl : ℕ → Bool} {units body : α → CNF ℕ}
    (hsound : ∀ b ∈ bs, ∀ σ : ℕ → Bool, (units b).eval σ = true →
      P (bitsNat τ σ) ∧ Q b (bitsNat τ σ))
    (hcomp : ∀ t < 2 ^ τ, P t → ∃ b ∈ bs, Q b t ∧
      ∀ σ : ℕ → Bool, (∀ k < τ, σ k = t.testBit k) → (units b).eval σ = true)
    (hbody : ∀ b ∈ bs, ∀ t < 2 ^ τ, Q b t →
      (∀ σ : ℕ → Bool, (∀ k < τ, σ k = t.testBit k) → (body b).eval σ = true → evalCl t = false) ∧
      (evalCl t = false → ∃ zs : Fin 3 → Fin cutLen → Bool,
        (body b).eval (combineBranchAssign τ cutLen t zs) = true)) :
    (∀ t < 2 ^ τ, P t → evalCl t = true) ↔ ∀ b ∈ bs, ¬ (units b ++ body b).Satisfiable := by
  refine ⟨fun hall b hb ⟨σ, hsat⟩ => ?_, fun hunsat t ht hPt => ?_⟩
  · rw [CNF.eval_append, Bool.and_eq_true] at hsat
    obtain ⟨hPt, hQt⟩ := hsound b hb σ hsat.1
    have hf := (hbody b hb (bitsNat τ σ) (bitsNat_lt τ σ) hQt).1 σ
      (fun _ hk => (testBit_bitsNat σ hk).symm) hsat.2
    exact Bool.false_ne_true ((hall _ (bitsNat_lt τ σ) hPt).symm.trans hf).symm
  · by_contra hne
    obtain ⟨b, hb, hQt, hunits⟩ := hcomp t ht hPt
    obtain ⟨zs, hsat⟩ := (hbody b hb t ht hQt).2 (Bool.eq_false_iff.mpr hne)
    exact hunsat b hb ⟨combineBranchAssign τ cutLen t zs, by
      rw [CNF.eval_append, Bool.and_eq_true]
      exact ⟨hunits _ fun _ hk => combineBranchAssign_lt zs hk, hsat⟩⟩

end

end Cslib.Complexity.BoundedTreewidthCircuitLB.BranchCompileInternal
