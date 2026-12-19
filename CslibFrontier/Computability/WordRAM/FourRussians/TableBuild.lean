/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Compile
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.FourRussians.TableBuildPrefix
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.UpdateSimp

/-!
# Multi-Table Runtime Bank Constructor (`buildBankCode`)

Implements the Layout-B runtime bank specification and two-pass bank builder for Four-Russians
lowering on the standard Word RAM within certified frontier-bounded instruction counts.

## Main definitions

* `Cslib.WordRAM.FourRussians.BankSpec`: computable runtime table specification packing `cMax`,
  `rSplit`, `w₀`, `isCompat`, `slack`, and the `CompatibleAt` witness programs `prog t`, together
  with `BankSpec.bank`, `BankSpec.extraWords`, `BankSpec.buildScr`, and `BankSpec.buildTime`.
* `Cslib.WordRAM.FourRussians.buildBankCode`: two-pass runtime constructor populating `env` and all
  `qTab` sub-tables of `BankSpec.bank` starting at `tabBase = rTabBase`.

## Main results

* `Cslib.WordRAM.FourRussians.BankSpec.extraWords_le_buildTime`: total runtime extra words are
  bounded by `BankSpec.buildTime`.
* `Cslib.WordRAM.FourRussians.BankSpec.bank_ok`: Layout-B bank well-formedness under `Fits w` and
  per-table capacity bounds.
* `Cslib.WordRAM.FourRussians.buildBankCode_not_readsWidth`,
  `Cslib.WordRAM.FourRussians.buildBankCode_execBounded`: width independence and frontier-bounded
  construction of `BankSpec.bank` within `BankSpec.buildTime Lc Lf` instructions.
-/

public section

namespace Cslib.WordRAM.FourRussians

attribute [local grind =] Cslib.WordRAM.Data.set_regs_self Cslib.WordRAM.Data.set_regs_of_ne

/-! ## Computable Bank Specification (`BankSpec`) -/

/-- Computable specification for constructing a bank of `qTab` Four-Russians prefix tables at
runtime using `StorageBackend.wordAligned`. -/
structure BankSpec (qTab : ℕ) where
  /-- Shared exponent bound `cMax ≥ 2` across all sub-table evaluators. -/
  cMax : ℕ
  /-- Lower bound `2 ≤ cMax`. -/
  hc2 : 2 ≤ cMax
  /-- Splitting divisor `rSplit ≥ 1` for friendly capacities. -/
  rSplit : ℕ
  /-- Width threshold `w₀ > rSplit` and above all per-table slacks. -/
  w₀ : ℕ
  /-- Lower bound `1 ≤ rSplit`. -/
  hr1 : 1 ≤ rSplit
  /-- Strict bound `rSplit < w₀`. -/
  hrw : rSplit < w₀
  /-- Whether sub-table `t` tracks `Lc` (`true`) or `Lf` (`false`). -/
  isCompat : Fin qTab → Bool
  /-- Constant additive slack for each sub-table. -/
  slack : Fin qTab → ℕ
  /-- Each slack is strictly below `w₀`. -/
  hsl : ∀ t, slack t < w₀
  /-- Target `BitOp` implemented by each sub-table. -/
  subOps : Fin qTab → BitOp
  /-- Number of registers used by evaluator program `prog t`. -/
  nRegs : Fin qTab → ℕ
  /-- Standard Word-RAM evaluator program for `subOps t`. -/
  prog : (t : Fin qTab) → Program .standard (nRegs t)
  /-- Evaluators do not read the machine word width. -/
  hnw : ∀ t, ¬(prog t).ReadsWidth
  /-- Witness certificate matching `CompatibleAt cMax (subOps t)`. -/
  hrun : ∀ t k (x : Fin (2 ^ k)), ∃ time ≤ 2 ^ (cMax * (k + 1)),
    Executes (cMax * (k + 1)) (prog t) (.init [k, x.val]) (subOps t k x) time

namespace BankSpec

variable {qTab : ℕ} (B : BankSpec qTab)

/-- Capacity `kMax` of sub-table `t` given `(Lc, Lf)`. -/
@[expose] def cap (Lc Lf : ℕ) (t : Fin qTab) : ℕ :=
  if B.isCompat t then Lc else Lf / B.rSplit + B.slack t

/-- Word offset of sub-table `t` relative to `tabBase`. -/
@[expose] def tableOffset (Lc Lf : ℕ) (t : Fin qTab) : ℕ :=
  ∑ s : Fin qTab, if s.val < t.val then 2 ^ (B.cap Lc Lf s + 1) else 0

/-- Total memory words occupied by all `qTab` lookup tables. -/
@[expose] def tableWords (Lc Lf : ℕ) : ℕ :=
  ∑ t : Fin qTab, 2 ^ (B.cap Lc Lf t + 1)

/-- Maximum evaluation scratch slice size across all `qTab` sub-tables. -/
@[expose] def scrWords (Lc Lf : ℕ) : ℕ :=
  Finset.univ.sup fun t : Fin qTab => 2 ^ (B.cMax * (B.cap Lc Lf t + 1))

/-- Total runtime extra memory `[tabBase, tabBase + extraWords)` used by table build. -/
@[expose] def extraWords (Lc Lf : ℕ) : ℕ :=
  B.tableWords Lc Lf + B.scrWords Lc Lf

/-- Physical `TableBank` at Layout B starting at `tabBase` and word width `w`. -/
@[expose] def bank (tabBase w Lc Lf : ℕ) : TableBank StorageBackend.wordAligned qTab where
  layouts t :=
    ⟨tabBase + B.tableOffset Lc Lf t, 2 ^ (B.cap Lc Lf t + 1), B.cMax * (B.cap Lc Lf t + 1), w⟩
  caps := B.cap Lc Lf
  ops := B.subOps
  tableEnd := tabBase + B.tableWords Lc Lf

/-- Layout of sub-table `t` in `B.bank tabBase w Lc Lf`. -/
theorem bank_layouts (tabBase w Lc Lf : ℕ) (t : Fin qTab) :
    (B.bank tabBase w Lc Lf).layouts t =
      ⟨tabBase + B.tableOffset Lc Lf t, 2 ^ (B.cap Lc Lf t + 1), B.cMax * (B.cap Lc Lf t + 1), w⟩ :=
  rfl

/-- Table-region end address of `B.bank tabBase w Lc Lf`. -/
@[simp]
theorem bank_tableEnd (tabBase w Lc Lf : ℕ) :
    (B.bank tabBase w Lc Lf).tableEnd = tabBase + B.tableWords Lc Lf := rfl

/-- Number of scratch registers required by `buildBankCode`. -/
@[expose] def buildScr : ℕ :=
  Finset.univ.sup B.nRegs + 16

/-- Per-specification constant factor for table construction cost. -/
@[expose] def buildCostConst : ℕ :=
  6 * Finset.univ.sup (fun t : Fin qTab => (B.prog t).length) +
    Finset.univ.sup B.nRegs + 32 * qTab + 96

/-- Instruction upper bound for `buildBankCode`. -/
@[expose] def buildTime (Lc Lf : ℕ) : ℕ :=
  B.buildCostConst *
      (∑ t : Fin qTab, 2 ^ (B.cap Lc Lf t + 1) * 2 ^ (B.cMax * (B.cap Lc Lf t + 1))) +
    B.buildCostConst

private theorem prefixSum_add_le {n : ℕ} (f : Fin n → ℕ) (a : Fin n) {b : ℕ} (hab : a.val < b) :
    (∑ s : Fin n, if s.val < a.val then f s else 0) + f a ≤
      ∑ s : Fin n, if s.val < b then f s else 0 := by
  have h1 := Finset.sum_erase_add Finset.univ (fun s => if s.val < a.val then f s else 0)
    (Finset.mem_univ a)
  have h2 := Finset.sum_erase_add Finset.univ (fun s => if s.val < b then f s else 0)
    (Finset.mem_univ a)
  have hsub : ∑ s ∈ Finset.univ.erase a, (if s.val < a.val then f s else 0) ≤
      ∑ s ∈ Finset.univ.erase a, (if s.val < b then f s else 0) :=
    Finset.sum_le_sum fun s _ => by
      split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | omega
  have hta : ¬a.val < a.val := Nat.lt_irrefl a.val
  have htb : a.val < b := hab
  simp only [hta, ↓reduceIte, add_zero] at h1
  simp only [htb, ↓reduceIte] at h2
  rw [← h1, ← h2]
  exact Nat.add_le_add_right hsub _

theorem tableOffset_add_le (Lc Lf : ℕ) (t : Fin qTab) :
    B.tableOffset Lc Lf t + 2 ^ (B.cap Lc Lf t + 1) ≤ B.tableWords Lc Lf := by
  have h := prefixSum_add_le (fun s => 2 ^ (B.cap Lc Lf s + 1)) t t.isLt
  simpa only [tableOffset, tableWords, Fin.isLt, ↓reduceIte] using h

/-- Strict monotonicity of `B.tableOffset` between sub-tables `s` and `t` with `s.val < t.val`. -/
theorem tableOffset_add_le_of_lt (Lc Lf : ℕ) {s t : Fin qTab} (hst : s.val < t.val) :
    B.tableOffset Lc Lf s + 2 ^ (B.cap Lc Lf s + 1) ≤ B.tableOffset Lc Lf t :=
  prefixSum_add_le (fun u => 2 ^ (B.cap Lc Lf u + 1)) s hst

/-- Scratch slice size at prefix `k ≤ B.cap Lc Lf t` is bounded by `B.scrWords` and
`B.extraWords`. -/
theorem scrSlice_le_extraWords (Lc Lf : ℕ) {t : Fin qTab} {k : ℕ} (hk : k ≤ B.cap Lc Lf t) :
    2 ^ (B.cMax * (k + 1)) ≤ B.scrWords Lc Lf ∧
      B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ B.extraWords Lc Lf := by
  have hle : 2 ^ (B.cMax * (k + 1)) ≤ B.scrWords Lc Lf :=
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))).trans
      (Finset.le_sup (f := fun s : Fin qTab => 2 ^ (B.cMax * (B.cap Lc Lf s + 1)))
        (Finset.mem_univ t))
  exact ⟨hle, Nat.add_le_add_left hle _⟩

/-- Total runtime extra words never exceed the table-construction instruction bound `buildTime`. -/
theorem extraWords_le_buildTime (Lc Lf : ℕ) : B.extraWords Lc Lf ≤ B.buildTime Lc Lf := by
  let S := ∑ t : Fin qTab, 2 ^ (B.cap Lc Lf t + 1) * 2 ^ (B.cMax * (B.cap Lc Lf t + 1))
  have htab : B.tableWords Lc Lf ≤ S :=
    Finset.sum_le_sum fun t _ => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hscr : B.scrWords Lc Lf ≤ S :=
    Finset.sup_le fun t _ => (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
      (Finset.single_le_sum (f := fun s : Fin qTab =>
        2 ^ (B.cap Lc Lf s + 1) * 2 ^ (B.cMax * (B.cap Lc Lf s + 1)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
  have h2S : 2 * S ≤ B.buildCostConst * S :=
    Nat.mul_le_mul_right S (Nat.le_trans (by decide : 2 ≤ 96) (Nat.le_add_left 96 _))
  dsimp only [extraWords, buildTime, S] at h2S ⊢
  omega

theorem bank_ok (tabBase w Lc Lf : ℕ) (hfit : Fits w (tabBase + B.tableWords Lc Lf))
    (hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) ≤ w) :
    (B.bank tabBase w Lc Lf).Ok w := by
  refine ⟨hfit, fun t => ?_⟩
  have hct := hcap t
  have hc2 : 2 ≤ B.cMax := B.hc2
  have hle := B.tableOffset_add_le Lc Lf t
  simp only [bank, StorageBackend.wordAligned_ok]
  exact ⟨trivial, ⟨by nlinarith, hct, by omega⟩, trivial, by nlinarith⟩

end BankSpec

attribute [scoped grind =] BankSpec.extraWords BankSpec.bank_tableEnd

scoped grind_pattern BankSpec.tableOffset_add_le => B.tableOffset Lc Lf t


/-! ## Multi-Table Runtime Bank Constructor (`buildBankCode`) -/

private theorem buildScr_lt {qTab : ℕ} (B : BankSpec qTab) {k : ℕ} (hk : k < 6) :
    k < B.buildScr := by
  dsimp [BankSpec.buildScr]
  omega

/-- Compute sub-table `t`'s runtime capacity bound `B.cap Lc Lf t` into `rDst`. -/
@[expose] def bankCapCode {qTab r : ℕ} (B : BankSpec qTab) (t : Fin qTab)
    (rDst rLc rLf rTmp1 rTmp2 : Fin r) : Code .standard r :=
  if B.isCompat t then .op (.copy rDst rLc)
  else
    .seq (.op (.const rTmp1 B.rSplit))
      (.seq (.op (.bin .div rDst rLf rTmp1))
        (.seq (.op (.const rTmp2 (B.slack t))) (.op (.bin .add rDst rDst rTmp2))))

/-- `bankCapCode` does not inspect the machine word width. -/
theorem bankCapCode_not_readsWidth {qTab r : ℕ} (B : BankSpec qTab) (t : Fin qTab)
    (rDst rLc rLf rTmp1 rTmp2 : Fin r) :
    ¬(bankCapCode B t rDst rLc rLf rTmp1 rTmp2).ReadsWidth := by
  dsimp only [bankCapCode]
  split_ifs <;> simp [Code.ReadsWidth, Op.ReadsWidth, Op.bin]

private def pass1TailCode {qTab r : ℕ} (B : BankSpec qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (rW : Fin r) (scr : Fin B.buildScr → Fin r)
    (t : Fin qTab) : Code .standard r :=
  let s0 := scr ⟨0, buildScr_lt B (by decide)⟩
  let s1 := scr ⟨1, buildScr_lt B (by decide)⟩
  let s2 := scr ⟨2, buildScr_lt B (by decide)⟩
  let s3 := scr ⟨3, buildScr_lt B (by decide)⟩
  let s4 := scr ⟨4, buildScr_lt B (by decide)⟩
  let s5 := scr ⟨5, buildScr_lt B (by decide)⟩
  let e0 := env ⟨4 * t.val + 0, by omega⟩
  let e1 := env ⟨4 * t.val + 1, by omega⟩
  let e2 := env ⟨4 * t.val + 2, by omega⟩
  let e3 := env ⟨4 * t.val + 3, by omega⟩
  .seq (.op (.bin .add s4 s1 s3))
    (.seq (.op (.bin .shiftLeft s2 s3 s4))
      (.seq (.op (.copy e0 s0))
        (.seq (.op (.copy e1 s2))
          (.seq (.op (.const s5 B.cMax))
            (.seq (.op (.bin .mul s4 s5 s4))
              (.seq (.op (.copy e2 s4))
                (.seq (.op (.copy e3 rW)) (.op (.bin .add s0 s0 s2)))))))))

/-- Pass-1 step for sub-table `t`: populate its 4-word `TableBank.env` slice and advance offset. -/
private def buildBankPass1Step {qTab r : ℕ} (B : BankSpec qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (rLc rLf rW : Fin r) (scr : Fin B.buildScr → Fin r)
    (t : Fin qTab) : Code .standard r :=
  .seq (bankCapCode B t (scr ⟨1, buildScr_lt B (by decide)⟩) rLc rLf
      (scr ⟨4, buildScr_lt B (by decide)⟩) (scr ⟨5, buildScr_lt B (by decide)⟩))
    (pass1TailCode B env rW scr t)

/-- Pass-1 recursion populating `env` metadata for the first `m` sub-tables of `B`. -/
private def buildBankPass1Aux {qTab r : ℕ} (B : BankSpec qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (rLc rLf rW : Fin r) (scr : Fin B.buildScr → Fin r) :
    (m : ℕ) → m ≤ qTab → Code .standard r
  | 0, _ => .skip
  | m + 1, hm => .seq (buildBankPass1Aux B env rLc rLf rW scr m (by omega))
      (buildBankPass1Step B env rLc rLf rW scr ⟨m, hm⟩)

/-- Pass 1 of `buildBankCode`: populate `env` layout metadata for all `qTab` sub-tables. -/
def buildBankPass1Code {qTab r : ℕ} (B : BankSpec qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (rTabBase rLc rLf rW : Fin r)
    (scr : Fin B.buildScr → Fin r) : Code .standard r :=
  let s0 := scr ⟨0, buildScr_lt B (by decide)⟩
  let s3 := scr ⟨3, buildScr_lt B (by decide)⟩
  .seq (.op (.const s3 1))
    (.seq (.op (.copy s0 rTabBase))
      (.seq (buildBankPass1Aux B env rLc rLf rW scr qTab le_rfl)
        (.op (.copy (env ⟨4 * qTab, by omega⟩) s0))))

/-- Inject sub-table `t`'s evaluator register frame `Fin (B.nRegs t + 16)` into `B.buildScr`. -/
@[expose] def bankEmb {qTab : ℕ} (B : BankSpec qTab) (t : Fin qTab) :
    Fin (B.nRegs t + 16) → Fin B.buildScr := fun j =>
  ⟨j.val, lt_of_lt_of_le j.isLt (by
    have := Finset.le_sup (f := B.nRegs) (Finset.mem_univ t)
    dsimp [BankSpec.buildScr]
    omega)⟩

/-- Embedding `bankEmb B t` from per-table registers into shared scratch registers is injective. -/
theorem bankEmb_injective {qTab : ℕ} (B : BankSpec qTab) (t : Fin qTab) :
    Function.Injective (bankEmb B t) := fun _ _ hab =>
  Fin.ext (by simpa only [bankEmb] using congrArg Fin.val hab)

private def pass2SetupCode {qTab r : ℕ} (B : BankSpec qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (scr : Fin B.buildScr → Fin r)
    (t : Fin qTab) : Code .standard r :=
  let emb := scr ∘ bankEmb B t
  let rScrBase := emb (Fin.natAdd (B.nRegs t) 3)
  let rAddr := emb (Fin.natAdd (B.nRegs t) 4)
  let rTabBase := emb (Fin.natAdd (B.nRegs t) 5)
  let eTab := env ⟨4 * t.val + 0, by omega⟩
  let eEnd := env ⟨4 * qTab, by omega⟩
  .seq (.op (.copy rScrBase eEnd))
    (.seq (.op (.copy rTabBase eTab)) (.op (.const rAddr 0)))

/-- Pass-2 step for sub-table `t`: build its prefix table at the layout base stored in `env`. -/
private def buildBankPass2Step {qTab r : ℕ} (B : BankSpec qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (rLc rLf : Fin r) (scr : Fin B.buildScr → Fin r)
    (t : Fin qTab) : Code .standard r :=
  let emb := scr ∘ bankEmb B t
  .seq (.seq (bankCapCode B t (emb (Fin.natAdd (B.nRegs t) 6)) rLc rLf
        (emb (Fin.natAdd (B.nRegs t) 4)) (emb (Fin.natAdd (B.nRegs t) 7)))
      (pass2SetupCode B env scr t))
    ((buildPrefixTableCode (B.prog t) B.cMax).rename emb)

/-- Pass-2 recursion constructing prefix tables for the first `m` sub-tables of `B`. -/
private def buildBankPass2Aux {qTab r : ℕ} (B : BankSpec qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (rLc rLf : Fin r) (scr : Fin B.buildScr → Fin r) :
    (m : ℕ) → m ≤ qTab → Code .standard r
  | 0, _ => .skip
  | m + 1, hm => .seq (buildBankPass2Aux B env rLc rLf scr m (by omega))
      (buildBankPass2Step B env rLc rLf scr ⟨m, hm⟩)

/-- Construct all `qTab` sub-tables and populate `env` (`4 * qTab + 1` layout words) in Layout B
starting at `tabBase = rTabBase`, without reading the machine word width. -/
def buildBankCode {qTab r : ℕ} (B : BankSpec qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (rTabBase rLc rLf rW : Fin r)
    (scr : Fin B.buildScr → Fin r) : Code .standard r :=
  .seq (buildBankPass1Code B env rTabBase rLc rLf rW scr)
    (buildBankPass2Aux B env rLc rLf scr qTab le_rfl)

/-- `buildBankCode` does not inspect the physical word width `w`. -/
theorem buildBankCode_not_readsWidth {qTab r : ℕ} (B : BankSpec qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (rTabBase rLc rLf rW : Fin r)
    (scr : Fin B.buildScr → Fin r) :
    ¬(buildBankCode B env rTabBase rLc rLf rW scr).ReadsWidth := by
  have hp1 : ∀ m hm, ¬(buildBankPass1Aux B env rLc rLf rW scr m hm).ReadsWidth := by
    intro m hm
    induction m with
    | zero => exact id
    | succ m ih =>
      simp only [buildBankPass1Aux, buildBankPass1Step, pass1TailCode, Code.ReadsWidth,
        Op.ReadsWidth, Op.bin, not_or]
      simp [ih _, bankCapCode_not_readsWidth B ⟨m, hm⟩ _ _ _ _ _]
  have hp2 : ∀ m hm, ¬(buildBankPass2Aux B env rLc rLf scr m hm).ReadsWidth := by
    intro m hm
    induction m with
    | zero => exact id
    | succ m ih =>
      simp only [buildBankPass2Aux, buildBankPass2Step, pass2SetupCode, Code.ReadsWidth,
        Op.ReadsWidth, not_or]
      exact ⟨ih _, ⟨bankCapCode_not_readsWidth B ⟨m, hm⟩ _ _ _ _ _, id, id, id⟩,
        mt (Code.readsWidth_rename _ _).mp
          (buildPrefixTableCode_not_readsWidth _ (B.hnw ⟨m, hm⟩))⟩
  simp only [buildBankCode, buildBankPass1Code, Code.ReadsWidth, Op.ReadsWidth, not_or]
  exact ⟨⟨id, id, hp1 qTab le_rfl, id⟩, hp2 qTab le_rfl⟩

/-- Execute `bankCapCode` to compute `B.cap Lc Lf t` into `rDst` within `4` bounded instructions. -/
theorem bankCapCode_execBounded {qTab r w L Lc Lf : ℕ} (B : BankSpec qTab)
    (t : Fin qTab) (rDst rLc rLf rTmp1 rTmp2 : Fin r)
    (hw0 : B.w₀ ≤ w) (h13 : rDst ≠ rTmp2) (ht1Lf : rTmp1 ≠ rLf)
    {x : Data r} (hxLc : x.regs rLc = Lc) (hxLf : x.regs rLf = Lf)
    (hfit : Fits w (B.cap Lc Lf t)) :
    ∃ y, ExecBounded w L (bankCapCode B t rDst rLc rLf rTmp1 rTmp2) x y 4 ∧
      y.mem = x.mem ∧ y.regs rDst = B.cap Lc Lf t ∧
      ∀ reg, reg ≠ rDst → reg ≠ rTmp1 → reg ≠ rTmp2 → y.regs reg = x.regs reg := by
  dsimp only [bankCapCode]
  by_cases hc : B.isCompat t = true
  · simp only [hc, ↓reduceIte]
    exact ⟨x.set rDst Lc, (hxLc ▸ ExecBounded.copy).mono (by omega), rfl,
      by simp [Data.set, BankSpec.cap, hc],
      fun reg h _ _ => by simp [Data.set, Function.update_of_ne h]⟩
  · simp only [hc, ↓reduceIte, Bool.false_eq_true]
    have hc_eq : B.cap Lc Lf t = Lf / B.rSplit + B.slack t := by simp [BankSpec.cap, hc]
    have hr_lt : Fits w B.rSplit :=
      B.hrw.trans_le (hw0.trans_lt (Nat.lt_two_pow_self : _ < 2 ^ _)).le
    have hs_lt : Fits w (B.slack t) :=
      (B.hsl t).trans_le (hw0.trans_lt (Nat.lt_two_pow_self : _ < 2 ^ _)).le
    have hd_lt : Fits w (Lf / B.rSplit) :=
      (Nat.le_add_right _ (B.slack t)).trans_lt (hc_eq ▸ hfit)
    have hstep : ∃ y, ExecWithin w
        (.seq (.op (.const rTmp1 B.rSplit))
          (.seq (.op (.bin .div rDst rLf rTmp1))
            (.seq (.op (.const rTmp2 (B.slack t))) (.op (.bin .add rDst rDst rTmp2)))))
        x y 4 ∧ y = (((x.set rTmp1 B.rSplit).set rDst (Lf / B.rSplit)).set rTmp2
          (B.slack t)).set rDst (Lf / B.rSplit + B.slack t) := by
      wram_exec [hxLf, hc_eq, ht1Lf.symm, h13]
      rfl
    obtain ⟨y, hy, rfl⟩ := hstep
    exact ⟨_, ExecBounded.of_execWithin_regOnly (by simp [IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hy,
      rfl, by wram_simp [hc_eq], fun reg h1 h2 h3 => by update_simp⟩

private def bankPass1Inv {qTab r : ℕ} (B : BankSpec qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (scr : Fin B.buildScr → Fin r)
    (tabBase w Lc Lf : ℕ) (initRegs : Fin r → ℕ) (initMem : ℕ → ℕ) (m : ℕ)
    (y : Data r) : Prop :=
  y.mem = initMem ∧
  y.regs (scr ⟨0, buildScr_lt B (by decide)⟩) =
    tabBase + (∑ s : Fin qTab, if s.val < m then 2 ^ (B.cap Lc Lf s + 1) else 0) ∧
  y.regs (scr ⟨3, buildScr_lt B (by decide)⟩) = 1 ∧
  (∀ t : Fin qTab, t.val < m → ∀ j : Fin 4,
    y.regs (env ⟨4 * t.val + j.val, by omega⟩) =
      tableLayoutWords ((B.bank tabBase w Lc Lf).layouts t) j) ∧
  ∀ reg, (∀ u, env u ≠ reg) → (∀ j, scr j ≠ reg) → y.regs reg = initRegs reg

/-- Split the indicator prefix sum up to `m + 1` into the sum up to `m` plus the `m`-th term. -/
theorem prefixSum_step {qTab : ℕ} (f : Fin qTab → ℕ) (m : ℕ) (hm : m < qTab) :
    (∑ s : Fin qTab, if s.val < m + 1 then f s else 0) =
      (∑ s : Fin qTab, if s.val < m then f s else 0) + f ⟨m, hm⟩ := by
  let t : Fin qTab := ⟨m, hm⟩
  have h1 := Finset.sum_erase_add Finset.univ (fun s => if s.val < m + 1 then f s else 0)
    (Finset.mem_univ t)
  have h2 := Finset.sum_erase_add Finset.univ (fun s => if s.val < m then f s else 0)
    (Finset.mem_univ t)
  have heq : ∑ s ∈ Finset.univ.erase t, (if s.val < m + 1 then f s else 0) =
      ∑ s ∈ Finset.univ.erase t, (if s.val < m then f s else 0) :=
    Finset.sum_congr rfl fun s hs => by
      have hne : s.val ≠ m := Fin.val_ne_of_ne (Finset.mem_erase.mp hs).1
      split_ifs <;> first | rfl | omega
  have htm1 : t.val < m + 1 := Nat.lt_succ_self m
  have htm : ¬t.val < m := Nat.lt_irrefl m
  simp only [htm1, ↓reduceIte] at h1
  simp only [htm, ↓reduceIte, add_zero] at h2
  rw [← h1, ← h2, heq]

private theorem scr_idx_ne {n r : ℕ} {scr : Fin n → Fin r} (hscr : Function.Injective scr)
    {a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) : scr ⟨a, ha⟩ ≠ scr ⟨b, hb⟩ :=
  hscr.ne (Fin.ne_of_val_ne hne)

private theorem pass1TailCode_execBounded {qTab r w L Lc Lf m : ℕ}
    (B : BankSpec qTab) (env : Fin (4 * qTab + 1) → Fin r) (rW : Fin r)
    (scr : Fin B.buildScr → Fin r) (hm : m < qTab) (hfit_c : Fits w B.cMax)
    (hfit_cap1 : Fits w (B.cap Lc Lf ⟨m, hm⟩ + 1))
    (hfit_num : Fits w (2 ^ (B.cap Lc Lf ⟨m, hm⟩ + 1)))
    (hfit_eb : Fits w (B.cMax * (B.cap Lc Lf ⟨m, hm⟩ + 1)))
    {off : ℕ} (hfit_off : Fits w (off + 2 ^ (B.cap Lc Lf ⟨m, hm⟩ + 1)))
    (henv : Function.Injective env) (hscr : Function.Injective scr)
    (hdis_es : ∀ u j, env u ≠ scr j) (hdis_ew : ∀ u, env u ≠ rW) (hdis_sw : ∀ j, scr j ≠ rW)
    {z0 : Data r} (hz0_s0 : z0.regs (scr ⟨0, buildScr_lt B (by decide)⟩) = off)
    (hz0_s1 : z0.regs (scr ⟨1, buildScr_lt B (by decide)⟩) = B.cap Lc Lf ⟨m, hm⟩)
    (hz0_s3 : z0.regs (scr ⟨3, buildScr_lt B (by decide)⟩) = 1) (hz0_w : z0.regs rW = w) :
    ∃ z9, ExecBounded w L (pass1TailCode B env rW scr ⟨m, hm⟩) z0 z9 9 ∧
      z9.mem = z0.mem ∧
      z9.regs (scr ⟨0, buildScr_lt B (by decide)⟩) = off + 2 ^ (B.cap Lc Lf ⟨m, hm⟩ + 1) ∧
      z9.regs (scr ⟨3, buildScr_lt B (by decide)⟩) = 1 ∧
      z9.regs (env ⟨4 * m + 0, by omega⟩) = off ∧
      z9.regs (env ⟨4 * m + 1, by omega⟩) = 2 ^ (B.cap Lc Lf ⟨m, hm⟩ + 1) ∧
      z9.regs (env ⟨4 * m + 2, by omega⟩) = B.cMax * (B.cap Lc Lf ⟨m, hm⟩ + 1) ∧
      z9.regs (env ⟨4 * m + 3, by omega⟩) = w ∧
      ∀ reg, (∀ a : Fin B.buildScr, a.val = 0 ∨ a.val = 2 ∨ a.val = 4 ∨ a.val = 5 → scr a ≠ reg) →
        (∀ k : Fin 4, env ⟨4 * m + k.val, by omega⟩ ≠ reg) → z9.regs reg = z0.regs reg := by
  let s0 := scr ⟨0, buildScr_lt B (by decide)⟩
  let s2 := scr ⟨2, buildScr_lt B (by decide)⟩
  let s3 := scr ⟨3, buildScr_lt B (by decide)⟩
  let s4 := scr ⟨4, buildScr_lt B (by decide)⟩
  let s5 := scr ⟨5, buildScr_lt B (by decide)⟩
  let e0 := env ⟨4 * m + 0, by omega⟩
  let e1 := env ⟨4 * m + 1, by omega⟩
  let e2 := env ⟨4 * m + 2, by omega⟩
  let e3 := env ⟨4 * m + 3, by omega⟩
  have hs : ∀ {a b : ℕ} (ha : a < B.buildScr) (hb : b < B.buildScr), a ≠ b →
      scr ⟨a, ha⟩ ≠ scr ⟨b, hb⟩ := fun ha hb h => scr_idx_ne hscr ha hb h
  have ⟨h32, h34, he20, he23, he30, he01⟩ :
      s3 ≠ s2 ∧ s3 ≠ s4 ∧ e2 ≠ s0 ∧ e2 ≠ e3 ∧ e3 ≠ s0 ∧ e0 ≠ e1 :=
    ⟨hs _ _ (by decide), hs _ _ (by decide), hdis_es _ _, henv.ne (by simp), hdis_es _ _,
      henv.ne (by simp)⟩
  have hse : ∀ j u, scr j ≠ env u := fun j u => (hdis_es u j).symm
  have hwe : ∀ u, rW ≠ env u := fun u => (hdis_ew u).symm
  have hws : ∀ j, rW ≠ scr j := fun j => (hdis_sw j).symm
  let z1 := z0.set s4 (B.cap Lc Lf ⟨m, hm⟩ + 1)
  let z2 := z1.set s2 (2 ^ (B.cap Lc Lf ⟨m, hm⟩ + 1))
  let z3 := z2.set e0 off
  let z4 := z3.set e1 (2 ^ (B.cap Lc Lf ⟨m, hm⟩ + 1))
  have hz4_keep : ∀ reg, s2 ≠ reg → s4 ≠ reg → e0 ≠ reg → e1 ≠ reg → z4.regs reg = z0.regs reg :=
    fun reg h2r h4r he0r he1r => by update_simp
  let z5 := z4.set s5 B.cMax
  let z6 := z5.set s4 (B.cMax * (B.cap Lc Lf ⟨m, hm⟩ + 1))
  let z7 := z6.set e2 (B.cMax * (B.cap Lc Lf ⟨m, hm⟩ + 1))
  let z8 := z7.set e3 w
  let z9 := z8.set s0 (off + 2 ^ (B.cap Lc Lf ⟨m, hm⟩ + 1))
  have hz9_keep : ∀ reg, s0 ≠ reg → s4 ≠ reg → s5 ≠ reg → e2 ≠ reg → e3 ≠ reg →
      z9.regs reg = z4.regs reg := fun reg h0r h4r h5r he2r he3r => by update_simp
  have hstep : ∃ y, ExecWithin w (pass1TailCode B env rW scr ⟨m, hm⟩) z0 y 9 ∧ y = z9 := by
    wram_exec [pass1TailCode, hz0_s0, hz0_s1, hz0_s3, hz0_w, Nat.shiftLeft_eq, one_mul]
    rfl
  obtain ⟨_, hy, rfl⟩ := hstep
  refine ⟨z9, ExecBounded.of_execWithin_regOnly (by
      simp [IsRegOnlyCode, IsRegOnlyOp, Op.bin, pass1TailCode]) hy,
    rfl,
    by update_simp,
    (hz9_keep s3 (hs _ _ (by decide)) h34.symm (hs _ _ (by decide)) (hdis_es _ _)
      (hdis_es _ _)).trans
      ((hz4_keep s3 h32.symm h34.symm (hdis_es _ _) (hdis_es _ _)).trans hz0_s3),
    (hz9_keep e0 (hdis_es _ _).symm (hdis_es _ _).symm (hdis_es _ _).symm
      (henv.ne (by simp)) (henv.ne (by simp))).trans (by update_simp),
    (hz9_keep e1 (hdis_es _ _).symm (hdis_es _ _).symm (hdis_es _ _).symm
      (henv.ne (by simp)) (henv.ne (by simp))).trans (by update_simp),
    by update_simp,
    by update_simp,
    fun reg hrs hre => (hz9_keep reg (hrs ⟨0, buildScr_lt B (by decide)⟩ (Or.inl rfl))
      (hrs ⟨4, buildScr_lt B (by decide)⟩ (Or.inr (Or.inr (Or.inl rfl))))
      (hrs ⟨5, buildScr_lt B (by decide)⟩ (Or.inr (Or.inr (Or.inr rfl)))) (hre 2) (hre 3)).trans
      (hz4_keep reg (hrs ⟨2, buildScr_lt B (by decide)⟩ (Or.inr (Or.inl rfl)))
        (hrs ⟨4, buildScr_lt B (by decide)⟩ (Or.inr (Or.inr (Or.inl rfl)))) (hre 0) (hre 1))⟩

private theorem pass1_step_env_ok {qTab r w Lc Lf m : ℕ}
    (B : BankSpec qTab) (env : Fin (4 * qTab + 1) → Fin r) (scr : Fin B.buildScr → Fin r)
    (hm : m < qTab) (tabBase off : ℕ) (henv : Function.Injective env)
    (hdis_es : ∀ u j, env u ≠ scr j) {z0 z9 : Data r}
    (hy_env : ∀ t : Fin qTab, t.val < m → ∀ j : Fin 4,
      z0.regs (env ⟨4 * t.val + j.val, by omega⟩) =
        tableLayoutWords ((B.bank tabBase w Lc Lf).layouts t) j)
    (hz9_e0 : z9.regs (env ⟨4 * m + 0, by omega⟩) = off)
    (hz9_e1 : z9.regs (env ⟨4 * m + 1, by omega⟩) = 2 ^ (B.cap Lc Lf ⟨m, hm⟩ + 1))
    (hz9_e2 : z9.regs (env ⟨4 * m + 2, by omega⟩) = B.cMax * (B.cap Lc Lf ⟨m, hm⟩ + 1))
    (hz9_e3 : z9.regs (env ⟨4 * m + 3, by omega⟩) = w)
    (hoff : off = tabBase + B.tableOffset Lc Lf ⟨m, hm⟩)
    (hkeep : ∀ reg, (∀ a : Fin B.buildScr, a.val = 0 ∨ a.val = 2 ∨ a.val = 4 ∨ a.val = 5 →
        scr a ≠ reg) → (∀ k : Fin 4, env ⟨4 * m + k.val, by omega⟩ ≠ reg) →
      z9.regs reg = z0.regs reg) :
    ∀ t' : Fin qTab, t'.val < m + 1 → ∀ j : Fin 4,
      z9.regs (env ⟨4 * t'.val + j.val, by omega⟩) =
        tableLayoutWords ((B.bank tabBase w Lc Lf).layouts t') j := by
  let t : Fin qTab := ⟨m, hm⟩
  intro t' ht' j
  rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | heq
  · rw [hkeep _ (fun _ _ => (hdis_es _ _).symm) (fun k h => by
      have := congrArg Fin.val (henv h)
      simp at this
      omega)]
    exact hy_env t' hlt j
  · obtain rfl : t' = t := Fin.ext heq
    fin_cases j
    · exact hz9_e0.trans hoff
    · exact hz9_e1
    · exact hz9_e2
    · exact hz9_e3

private theorem buildBankPass1_step_execBounded {qTab r w L tabBase Lc Lf m : ℕ}
    (B : BankSpec qTab) (env : Fin (4 * qTab + 1) → Fin r) (rTabBase rLc rLf rW : Fin r)
    (scr : Fin B.buildScr → Fin r) (hm : m < qTab)
    (hw0 : B.w₀ ≤ w) (hfit_tot : Fits w (tabBase + B.tableWords Lc Lf))
    (hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w)
    (henv : Function.Injective env) (hscr : Function.Injective scr)
    (hdis_es : ∀ u j, env u ≠ scr j)
    (hdis_ei : ∀ u, env u ≠ rTabBase ∧ env u ≠ rLc ∧ env u ≠ rLf ∧ env u ≠ rW)
    (hdis_si : ∀ j, scr j ≠ rTabBase ∧ scr j ≠ rLc ∧ scr j ≠ rLf ∧ scr j ≠ rW)
    {initRegs : Fin r → ℕ} {initMem : ℕ → ℕ} (hx_lc : initRegs rLc = Lc)
    (hx_lf : initRegs rLf = Lf) (hx_w : initRegs rW = w) {y : Data r}
    (hy : bankPass1Inv B env scr tabBase w Lc Lf initRegs initMem m y) :
    ∃ z, ExecBounded w L (buildBankPass1Step B env rLc rLf rW scr ⟨m, hm⟩) y z 13 ∧
      bankPass1Inv B env scr tabBase w Lc Lf initRegs initMem (m + 1) z := by
  let t : Fin qTab := ⟨m, hm⟩
  rcases hy with ⟨hm_eq, hy_s0, hy_s3, hy_env, hy_pres⟩
  have hy_lc : y.regs rLc = Lc :=
    (hy_pres _ (fun u => (hdis_ei u).2.1) (fun j => (hdis_si j).2.1)).trans hx_lc
  have hy_lf : y.regs rLf = Lf :=
    (hy_pres _ (fun u => (hdis_ei u).2.2.1) (fun j => (hdis_si j).2.2.1)).trans hx_lf
  have hy_w : y.regs rW = w :=
    (hy_pres _ (fun u => (hdis_ei u).2.2.2) (fun j => (hdis_si j).2.2.2)).trans hx_w
  have hpow_le : (∑ s : Fin qTab, if s.val < m then 2 ^ (B.cap Lc Lf s + 1) else 0) +
      2 ^ (B.cap Lc Lf t + 1) ≤ B.tableWords Lc Lf := by
    rw [← prefixSum_step _ m hm]
    exact Finset.sum_le_sum fun s _ => by split_ifs <;> simp
  have hc_lt := hcap t
  have hc2 := B.hc2
  have hoff : tabBase + (∑ s : Fin qTab, if s.val < m then 2 ^ (B.cap Lc Lf s + 1) else 0) +
      2 ^ (B.cap Lc Lf t + 1) ≤ tabBase + B.tableWords Lc Lf := by omega
  have hfit_num : Fits w (2 ^ (B.cap Lc Lf t + 1)) :=
    (Nat.le_add_left _ _ |>.trans hoff).trans_lt hfit_tot
  obtain ⟨z0, hz0, hz0_mem, hz0_s1, hz0_pres⟩ := bankCapCode_execBounded (L := L)
    B t (scr ⟨1, buildScr_lt B (by decide)⟩) rLc rLf
    (scr ⟨4, buildScr_lt B (by decide)⟩) (scr ⟨5, buildScr_lt B (by decide)⟩) hw0
    (scr_idx_ne hscr _ _ (by decide)) (hdis_si ⟨4, buildScr_lt B (by decide)⟩).2.2.1 hy_lc hy_lf
    ((by nlinarith : B.cap Lc Lf t < w).trans (Nat.lt_two_pow_self : _ < 2 ^ _))
  have hz0_keep : ∀ reg, (∀ a : Fin B.buildScr, a.val = 1 ∨ a.val = 4 ∨ a.val = 5 → scr a ≠ reg) →
      z0.regs reg = y.regs reg := fun reg h => hz0_pres reg
    (h ⟨1, buildScr_lt B (by decide)⟩ (Or.inl rfl)).symm
    (h ⟨4, buildScr_lt B (by decide)⟩ (Or.inr (Or.inl rfl))).symm
    (h ⟨5, buildScr_lt B (by decide)⟩ (Or.inr (Or.inr rfl))).symm
  obtain ⟨z9, hz9, hz9_m, hz9_s0, hz9_s3, hz9_e0, hz9_e1, hz9_e2, hz9_e3, hz9_keep⟩ :=
    pass1TailCode_execBounded (L := L) B env rW scr hm
      ((by nlinarith : B.cMax < w).trans (Nat.lt_two_pow_self : _ < 2 ^ _))
      ((by nlinarith : B.cap Lc Lf t + 1 < w).trans (Nat.lt_two_pow_self : _ < 2 ^ _))
      hfit_num (hc_lt.trans (Nat.lt_two_pow_self : _ < 2 ^ _)) (hoff.trans_lt hfit_tot)
      henv hscr hdis_es (fun u => (hdis_ei u).2.2.2) (fun j => (hdis_si j).2.2.2)
      ((hz0_keep _ fun _ _ => scr_idx_ne hscr _ _ (by omega)).trans hy_s0) hz0_s1
      ((hz0_keep _ fun _ _ => scr_idx_ne hscr _ _ (by omega)).trans hy_s3)
      ((hz0_keep rW fun a _ => (hdis_si a).2.2.2).trans hy_w)
  have htop : ∀ reg, (∀ a : Fin B.buildScr, scr a ≠ reg) →
      (∀ u, env u ≠ reg) → z9.regs reg = y.regs reg := fun reg hrs hre =>
    (hz9_keep reg (fun _ _ => hrs _) (fun _ => hre _)).trans (hz0_keep reg fun _ _ => hrs _)
  refine ⟨z9, (hz0.seq hz9).mono (by omega), hz9_m.trans (hz0_mem.trans hm_eq),
    by
      rw [hz9_s0, prefixSum_step _ m hm]
      omega,
    hz9_s3,
    pass1_step_env_ok B env scr hm tabBase _ henv hdis_es
      (fun t' ht' j => (hz0_keep _ fun _ _ => (hdis_es _ _).symm).trans (hy_env t' ht' j))
      hz9_e0 hz9_e1 hz9_e2 hz9_e3 rfl hz9_keep,
    fun reg hre hrs => (htop reg hrs hre).trans (hy_pres reg hre hrs)⟩

private theorem pass1_init_inv {qTab r w tabBase Lc Lf : ℕ}
    (B : BankSpec qTab) (env : Fin (4 * qTab + 1) → Fin r) (scr : Fin B.buildScr → Fin r)
    (hscr : Function.Injective scr) (x : Data r) :
    let s0 := scr ⟨0, buildScr_lt B (by decide)⟩
    let s3 := scr ⟨3, buildScr_lt B (by decide)⟩
    bankPass1Inv B env scr tabBase w Lc Lf x.regs x.mem 0 ((x.set s3 1).set s0 tabBase) := by
  dsimp only
  have hs_ne : scr ⟨0, buildScr_lt B (by decide)⟩ ≠ scr ⟨3, buildScr_lt B (by decide)⟩ :=
    scr_idx_ne hscr _ _ (by decide)
  refine ⟨rfl, by simp [Data.set], by grind, fun t ht => absurd ht (Nat.not_lt_zero _),
    fun reg _ hrs => by
      have := hrs ⟨0, buildScr_lt B (by decide)⟩
      have := hrs ⟨3, buildScr_lt B (by decide)⟩
      grind⟩

/-- `buildBankPass1Code` does not inspect the physical word width `w`. -/
theorem buildBankPass1Code_not_readsWidth {qTab r : ℕ} (B : BankSpec qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (rTabBase rLc rLf rW : Fin r)
    (scr : Fin B.buildScr → Fin r) :
    ¬(buildBankPass1Code B env rTabBase rLc rLf rW scr).ReadsWidth :=
  fun h => buildBankCode_not_readsWidth B env rTabBase rLc rLf rW scr (Or.inl h)

/-- Execute pass 1 of `buildBankCode`, populating `env` layout metadata within `13 * qTab + 3`
bounded instructions. -/
theorem buildBankPass1_execBounded {qTab r w L tabBase Lc Lf : ℕ}
    (B : BankSpec qTab) (env : Fin (4 * qTab + 1) → Fin r) (rTabBase rLc rLf rW : Fin r)
    (scr : Fin B.buildScr → Fin r) (hw0 : B.w₀ ≤ w)
    (hfit_tot : Fits w (tabBase + B.tableWords Lc Lf))
    (hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w)
    (henv : Function.Injective env) (hscr : Function.Injective scr)
    (hdis_es : ∀ u j, env u ≠ scr j)
    (hdis_ei : ∀ u, env u ≠ rTabBase ∧ env u ≠ rLc ∧ env u ≠ rLf ∧ env u ≠ rW)
    (hdis_si : ∀ j, scr j ≠ rTabBase ∧ scr j ≠ rLc ∧ scr j ≠ rLf ∧ scr j ≠ rW)
    {x : Data r} (hx_tb : x.regs rTabBase = tabBase) (hx_lc : x.regs rLc = Lc)
    (hx_lf : x.regs rLf = Lf) (hx_w : x.regs rW = w) :
    ∃ y, ExecBounded w L (buildBankPass1Code B env rTabBase rLc rLf rW scr) x y
        (13 * qTab + 3) ∧
      y.mem = x.mem ∧ y.regs ∘ env = (B.bank tabBase w Lc Lf).env ∧
      ∀ reg, (∀ u, env u ≠ reg) → (∀ j, scr j ≠ reg) → y.regs reg = x.regs reg := by
  let i0 : Fin B.buildScr := ⟨0, buildScr_lt B (by decide)⟩
  let i3 : Fin B.buildScr := ⟨3, buildScr_lt B (by decide)⟩
  let s0 := scr i0
  let s3 := scr i3
  have hw : 1 ≤ w := (B.hr1.trans_lt B.hrw).le.trans hw0
  have h1 : ExecBounded (B := .standard) w L (.op (.const s3 1)) x (x.set s3 1) 1 :=
    .const (fits_one (by omega))
  let y0 := (x.set s3 1).set s0 tabBase
  have h2_eq : (x.set s3 1).regs rTabBase = tabBase := by
    rw [Data.set_regs, Function.update_of_ne (hdis_si i3).1.symm, hx_tb]
  have h2 : ExecBounded (B := .standard) w L (.op (.copy s0 rTabBase)) (x.set s3 1) y0 1 := by
    dsimp only [y0]
    rw [← h2_eq]
    exact ExecBounded.copy
  have hI0 := pass1_init_inv B env scr hscr (tabBase := tabBase) (w := w) (Lc := Lc) (Lf := Lf) x
  have hloop : ∀ m (hm : m ≤ qTab), ∃ z,
      ExecBounded w L (buildBankPass1Aux B env rLc rLf rW scr m hm) y0 z (13 * m) ∧
      bankPass1Inv B env scr tabBase w Lc Lf x.regs x.mem m z := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨y0, ExecBoundedExact.skip.within, hI0⟩
    | succ m ih =>
      intro hm
      obtain ⟨z1, hz1, hI1⟩ := ih (by omega)
      obtain ⟨z2, hz2, hI2⟩ := buildBankPass1_step_execBounded B env rTabBase rLc rLf rW scr hm
        hw0 hfit_tot hcap henv hscr hdis_es hdis_ei hdis_si hx_lc hx_lf hx_w hI1
      exact ⟨z2, (hz1.seq hz2).mono (by omega), hI2⟩
  obtain ⟨z, hz, hm_eq, hz_s0, _, hz_env, hz_pres⟩ := hloop qTab le_rfl
  let uEnd : Fin (4 * qTab + 1) := ⟨4 * qTab, by omega⟩
  let y := z.set (env uEnd) (tabBase + B.tableWords Lc Lf)
  have hfin_eq : z.regs s0 = tabBase + B.tableWords Lc Lf := by
    simpa [BankSpec.tableWords] using hz_s0
  have hfin : ExecBounded (B := .standard) w L (.op (.copy (env uEnd) s0)) z y 1 := by
    dsimp only [y]
    rw [← hfin_eq]
    exact ExecBounded.copy
  refine ⟨y, (h1.seq (h2.seq (hz.seq hfin))).mono (by omega), hm_eq, funext fun u => ?_,
    fun reg hre hrs => by
      rw [Data.set_regs, Function.update_of_ne (hre uEnd).symm, hz_pres reg hre hrs]⟩
  refine Fin.addCases (fun u0 => ?_) (fun u1 => ?_) u
  · have hne : env (Fin.castAdd 1 u0) ≠ env uEnd :=
      henv.ne (Fin.ne_of_val_ne (Nat.ne_of_lt u0.isLt))
    simp only [Function.comp_apply, TableBank.env, Fin.addCases_left, y, Data.set_regs,
      Function.update_of_ne hne]
    rw [show (Fin.castAdd 1 u0 : Fin (4 * qTab + 1)) = ⟨4 * (u0.val / 4) + u0.val % 4, by omega⟩
      from Fin.ext (by grind)]
    exact hz_env ⟨u0.val / 4, by omega⟩ (by omega) ⟨u0.val % 4, by omega⟩
  · rw [Fin.eq_zero u1, Function.comp_apply, TableBank.env_end, BankSpec.bank_tableEnd,
      show Fin.natAdd (4 * qTab) (0 : Fin 1) = uEnd from Fin.ext rfl]
    simp [y]

private def bankPass2Inv {qTab r : ℕ} (B : BankSpec qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (scr : Fin B.buildScr → Fin r)
    (tabBase w Lc Lf : ℕ) (initRegs : Fin r → ℕ) (initMem : ℕ → ℕ) (m : ℕ)
    (y : Data r) : Prop :=
  (∀ t : Fin qTab, t.val < m → ∀ k (x₀ : Fin (2 ^ k)), k ≤ B.cap Lc Lf t →
    StorageBackend.wordAligned.read ((B.bank tabBase w Lc Lf).layouts t) y.mem
      (prefixIndex k x₀.val) = B.subOps t k x₀) ∧
  (∀ a, tabBase + B.tableWords Lc Lf ≤ a → a < tabBase + B.extraWords Lc Lf → y.mem a = 0) ∧
  (∀ a, a < tabBase ∨ tabBase + B.extraWords Lc Lf ≤ a → y.mem a = initMem a) ∧
  y.regs ∘ env = (B.bank tabBase w Lc Lf).env ∧
  ∀ reg, (∀ u, env u ≠ reg) → (∀ j, scr j ≠ reg) → y.regs reg = initRegs reg

private theorem pass2_setupRegs_env_reads {qTab r w tabBase Lc Lf : ℕ}
    (B : BankSpec qTab) (t : Fin qTab) (env : Fin (4 * qTab + 1) → Fin r)
    (scr : Fin B.buildScr → Fin r) (hdis_es : ∀ u j, env u ≠ scr j)
    {y z0 : Data r} (hy_env : y.regs ∘ env = (B.bank tabBase w Lc Lf).env)
    (hz0_pres : ∀ reg, reg ≠ scr (bankEmb B t (Fin.natAdd (B.nRegs t) 6)) →
      reg ≠ scr (bankEmb B t (Fin.natAdd (B.nRegs t) 4)) →
      reg ≠ scr (bankEmb B t (Fin.natAdd (B.nRegs t) 7)) → z0.regs reg = y.regs reg) :
    z0.regs (env ⟨4 * qTab, by omega⟩) = tabBase + B.tableWords Lc Lf ∧
      z0.regs (env ⟨4 * t.val + 0, by omega⟩) = tabBase + B.tableOffset Lc Lf t := by
  let uTab : Fin (4 * qTab + 1) := ⟨4 * t.val + 0, by omega⟩
  let uEnd : Fin (4 * qTab + 1) := ⟨4 * qTab, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [hz0_pres (env uEnd) (hdis_es uEnd _) (hdis_es uEnd _) (hdis_es uEnd _),
      show uEnd = Fin.natAdd (4 * qTab) (0 : Fin 1) from Fin.ext (by simp [uEnd])]
    simpa using congrFun hy_env (Fin.natAdd (4 * qTab) 0)
  · rw [hz0_pres (env uTab) (hdis_es uTab _) (hdis_es uTab _) (hdis_es uTab _),
      show uTab = Fin.castAdd 1 ⟨4 * t.val + (0 : Fin 4).val, by omega⟩ from
        Fin.ext (by simp [uTab])]
    exact (congrFun hy_env (Fin.castAdd 1 ⟨4 * t.val + (0 : Fin 4).val, by omega⟩)).trans (by
      simp only [TableBank.env_layout, BankSpec.bank_layouts]
      rfl)

private theorem pass2_setupRegs_execBounded {qTab r w tabBase Lc Lf : ℕ}
    (B : BankSpec qTab) (t : Fin qTab) (env : Fin (4 * qTab + 1) → Fin r)
    (rTabBase rLc rLf rW : Fin r) (scr : Fin B.buildScr → Fin r)
    (hw0 : B.w₀ ≤ w) (hcap_lt : B.cap Lc Lf t < w)
    (hscr : Function.Injective scr) (hdis_es : ∀ u j, env u ≠ scr j)
    (hdis_si : ∀ j, scr j ≠ rTabBase ∧ scr j ≠ rLc ∧ scr j ≠ rLf ∧ scr j ≠ rW)
    {y : Data r} (hy_env : y.regs ∘ env = (B.bank tabBase w Lc Lf).env)
    (hy_lc : y.regs rLc = Lc) (hy_lf : y.regs rLf = Lf) :
    let emb := scr ∘ bankEmb B t
    let rScrBase := emb (Fin.natAdd (B.nRegs t) 3)
    let rAddr := emb (Fin.natAdd (B.nRegs t) 4)
    let rTab := emb (Fin.natAdd (B.nRegs t) 5)
    let rKMax := emb (Fin.natAdd (B.nRegs t) 6)
    let rTmp := emb (Fin.natAdd (B.nRegs t) 7)
    ∃ z3, ExecBounded w (tabBase + B.extraWords Lc Lf)
        (.seq (bankCapCode B t rKMax rLc rLf rAddr rTmp) (pass2SetupCode B env scr t)) y z3 7 ∧
      z3.mem = y.mem ∧ z3.regs rScrBase = tabBase + B.tableWords Lc Lf ∧ z3.regs rAddr = 0 ∧
      z3.regs rTab = tabBase + B.tableOffset Lc Lf t ∧ z3.regs rKMax = B.cap Lc Lf t ∧
      ∀ reg, (∀ j, scr j ≠ reg) → z3.regs reg = y.regs reg := by
  let emb := scr ∘ bankEmb B t
  let rScrBase := emb (Fin.natAdd (B.nRegs t) 3)
  let rAddr := emb (Fin.natAdd (B.nRegs t) 4)
  let rTab := emb (Fin.natAdd (B.nRegs t) 5)
  let rKMax := emb (Fin.natAdd (B.nRegs t) 6)
  let rTmp := emb (Fin.natAdd (B.nRegs t) 7)
  let eTab := env ⟨4 * t.val + 0, by omega⟩
  let eEnd := env ⟨4 * qTab, by omega⟩
  have hemb_inj := hscr.comp (bankEmb_injective B t)
  let i3 := bankEmb B t (Fin.natAdd (B.nRegs t) 3)
  let i4 := bankEmb B t (Fin.natAdd (B.nRegs t) 4)
  let uTab : Fin (4 * qTab + 1) := ⟨4 * t.val + 0, by omega⟩
  obtain ⟨z0, hz0, hz0_mem, hz0_k, hz0_pres⟩ := bankCapCode_execBounded
    (L := tabBase + B.extraWords Lc Lf) B t rKMax rLc rLf rAddr
    rTmp hw0 (hemb_inj.ne (by simp [Fin.ext_iff])) (hdis_si i4).2.2.1 hy_lc hy_lf
    (hcap_lt.trans (Nat.lt_two_pow_self : _ < 2 ^ _))
  obtain ⟨hz0_eEnd, hz0_eTab⟩ := pass2_setupRegs_env_reads B t env scr hdis_es hy_env hz0_pres
  have hemb_ne : ∀ {a b : Fin 16}, a ≠ b →
      emb (Fin.natAdd (B.nRegs t) a) ≠ emb (Fin.natAdd (B.nRegs t) b) := fun h =>
    hemb_inj.ne (mt (fun hab => Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))) h)
  have ⟨h35, h34, h54, h63, h64, h65⟩ :
      rScrBase ≠ rTab ∧ rScrBase ≠ rAddr ∧ rTab ≠ rAddr ∧
      rKMax ≠ rScrBase ∧ rKMax ≠ rAddr ∧ rKMax ≠ rTab :=
    ⟨hemb_ne (by decide), hemb_ne (by decide), hemb_ne (by decide),
      hemb_ne (by decide), hemb_ne (by decide), hemb_ne (by decide)⟩
  let z3 := ((z0.set rScrBase (tabBase + B.tableWords Lc Lf)).set rTab
    (tabBase + B.tableOffset Lc Lf t)).set rAddr 0
  have hsetup : ∃ y, ExecWithin w (pass2SetupCode B env scr t) z0 y 3 ∧ y = z3 := by
    wram_exec [pass2SetupCode, hz0_eEnd]
    have hne : eTab ≠ rScrBase := hdis_es uTab i3
    have hval : Function.update z0.regs rScrBase (tabBase + B.tableWords Lc Lf) eTab =
        tabBase + B.tableOffset Lc Lf t :=
      (by update_simp :
        Function.update z0.regs rScrBase (tabBase + B.tableWords Lc Lf) eTab = z0.regs eTab).trans
        hz0_eTab
    exact congrArg (fun v => ((z0.set rScrBase (tabBase + B.tableWords Lc Lf)).set rTab v).set
      rAddr 0) hval
  obtain ⟨_, hsetup, rfl⟩ := hsetup
  have hsetup_bd : ExecBounded w (tabBase + B.extraWords Lc Lf)
      (pass2SetupCode B env scr t) z0 z3 3 :=
    ExecBounded.of_execWithin_regOnly (by simp [IsRegOnlyCode, IsRegOnlyOp, pass2SetupCode]) hsetup
  refine ⟨z3, (hz0.seq hsetup_bd).mono (by omega), hz0_mem,
    by update_simp,
    by update_simp,
    by update_simp,
    by update_simp using hz0_k,
    fun reg hrs => ?_⟩
  have hi3 : rScrBase ≠ reg := hrs i3
  have hi4 : rAddr ≠ reg := hrs i4
  have hi5 : rTab ≠ reg := hrs (bankEmb B t (Fin.natAdd (B.nRegs t) 5))
  update_simp
  exact hz0_pres reg (hrs (bankEmb B t (Fin.natAdd (B.nRegs t) 6))).symm hi4.symm
    (hrs (bankEmb B t (Fin.natAdd (B.nRegs t) 7))).symm

private theorem pass2_step_rep_mem {qTab : ℕ} (B : BankSpec qTab) {w tabBase Lc Lf m : ℕ}
    (hm : m < qTab) {initMem z3Mem yIMem zMem yMem : ℕ → ℕ}
    (hz_mem : zMem = yIMem) (hz3_mem : z3Mem = yMem)
    (hyI_tab : ∀ k (x₀ : Fin (2 ^ k)), k ≤ B.cap Lc Lf ⟨m, hm⟩ →
      yIMem (tabBase + B.tableOffset Lc Lf ⟨m, hm⟩ + prefixIndex k x₀.val) = B.subOps ⟨m, hm⟩ k x₀)
    (hyI_zero : ∀ a, tabBase + B.tableWords Lc Lf ≤ a →
      a < tabBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (B.cap Lc Lf ⟨m, hm⟩ + 1)) → yIMem a = 0)
    (hyI_mem : ∀ a,
      ¬(tabBase + B.tableOffset Lc Lf ⟨m, hm⟩ ≤ a ∧
        a < tabBase + B.tableOffset Lc Lf ⟨m, hm⟩ + 2 ^ (B.cap Lc Lf ⟨m, hm⟩ + 1)) →
      ¬(tabBase + B.tableWords Lc Lf ≤ a ∧
        a < tabBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (B.cap Lc Lf ⟨m, hm⟩ + 1))) →
      yIMem a = z3Mem a)
    (hy_rep : ∀ t' : Fin qTab, t'.val < m → ∀ k (x₀ : Fin (2 ^ k)), k ≤ B.cap Lc Lf t' →
      StorageBackend.wordAligned.read ((B.bank tabBase w Lc Lf).layouts t') yMem
        (prefixIndex k x₀.val) = B.subOps t' k x₀)
    (hy_zero : ∀ a, tabBase + B.tableWords Lc Lf ≤ a → a < tabBase + B.extraWords Lc Lf →
      yMem a = 0)
    (hy_out : ∀ a, a < tabBase ∨ tabBase + B.extraWords Lc Lf ≤ a → yMem a = initMem a)
    (hscr_le : tabBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (B.cap Lc Lf ⟨m, hm⟩ + 1)) ≤
      tabBase + B.extraWords Lc Lf) :
    (∀ t' : Fin qTab, t'.val < m + 1 → ∀ k (x₀ : Fin (2 ^ k)), k ≤ B.cap Lc Lf t' →
      StorageBackend.wordAligned.read ((B.bank tabBase w Lc Lf).layouts t') zMem
        (prefixIndex k x₀.val) = B.subOps t' k x₀) ∧
    (∀ a, tabBase + B.tableWords Lc Lf ≤ a → a < tabBase + B.extraWords Lc Lf → zMem a = 0) ∧
    (∀ a, a < tabBase ∨ tabBase + B.extraWords Lc Lf ≤ a → zMem a = initMem a) := by
  refine ⟨fun t' ht' k x₀ hk => ?_, fun a ha1 ha2 => ?_, fun a ha => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | heq
    · have hpi := prefixIndex_lt hk x₀.isLt
      have hrep := hy_rep t' hlt k x₀ hk
      have hmem := hyI_mem (tabBase + B.tableOffset Lc Lf t' + prefixIndex k x₀.val)
      simp only [BankSpec.bank_layouts, StorageBackend.wordAligned_read] at hrep ⊢
      grind [B.tableOffset_add_le_of_lt Lc Lf (t := ⟨m, hm⟩) hlt]
    · obtain rfl : t' = ⟨m, hm⟩ := Fin.ext heq
      have := hyI_tab k x₀ hk
      simp only [BankSpec.bank_layouts, StorageBackend.wordAligned_read]
      grind
  · by_cases ha_in : a < tabBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (B.cap Lc Lf ⟨m, hm⟩ + 1))
    · exact hz_mem ▸ hyI_zero a ha1 ha_in
    · have := hyI_mem a
      have := hy_zero a ha1 ha2
      grind
  · have := hyI_mem a
    have := hy_out a ha
    grind

private theorem buildBankPass2_step_execBounded {qTab r w tabBase Lc Lf m : ℕ}
    (B : BankSpec qTab) (env : Fin (4 * qTab + 1) → Fin r) (rTabBase rLc rLf rW : Fin r)
    (scr : Fin B.buildScr → Fin r) (hm : m < qTab)
    (hw0 : B.w₀ ≤ w) (hfit_ext : Fits w (tabBase + B.extraWords Lc Lf))
    (hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w)
    (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hscr : Function.Injective scr) (hdis_es : ∀ u j, env u ≠ scr j)
    (hdis_ei : ∀ u, env u ≠ rTabBase ∧ env u ≠ rLc ∧ env u ≠ rLf ∧ env u ≠ rW)
    (hdis_si : ∀ j, scr j ≠ rTabBase ∧ scr j ≠ rLc ∧ scr j ≠ rLf ∧ scr j ≠ rW)
    {initRegs : Fin r → ℕ} {initMem : ℕ → ℕ} (hx_lc : initRegs rLc = Lc)
    (hx_lf : initRegs rLf = Lf) {y : Data r}
    (hy : bankPass2Inv B env scr tabBase w Lc Lf initRegs initMem m y) :
    let t : Fin qTab := ⟨m, hm⟩
    ∃ z, ExecBounded w (tabBase + B.extraWords Lc Lf) (buildBankPass2Step B env rLc rLf scr t) y z
        ((6 * (B.prog t).length + B.nRegs t + 56) *
          ((2 ^ (B.cap Lc Lf t + 1) - 1) * 2 ^ (B.cMax * (B.cap Lc Lf t + 1))) + 19) ∧
      bankPass2Inv B env scr tabBase w Lc Lf initRegs initMem (m + 1) z := by
  let t : Fin qTab := ⟨m, hm⟩
  let emb := scr ∘ bankEmb B t
  rcases hy with ⟨hy_rep, hy_zero, hy_out, hy_env, hy_pres⟩
  have hy_lc : y.regs rLc = Lc :=
    (hy_pres _ (fun u => (hdis_ei u).2.1) (fun j => (hdis_si j).2.1)).trans hx_lc
  have hy_lf : y.regs rLf = Lf :=
    (hy_pres _ (fun u => (hdis_ei u).2.2.1) (fun j => (hdis_si j).2.2.1)).trans hx_lf
  have hc_lt := hcap t
  have hc2 := B.hc2
  have hemb_inj := hscr.comp (bankEmb_injective B t)
  obtain ⟨z3, hz3, hz3_mem, hz3_scr, _, hz3_tab, hz3_k, hz3_pres⟩ :=
    pass2_setupRegs_execBounded B t env rTabBase rLc rLf rW scr hw0 (by nlinarith) hscr
      hdis_es hdis_si hy_env hy_lc hy_lf
  let xInner : Data (B.nRegs t + 16) := ⟨z3.regs ∘ emb, z3.mem⟩
  have hscr_le : tabBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (B.cap Lc Lf t + 1)) ≤
      tabBase + B.extraWords Lc Lf := by
    have := (B.scrSlice_le_extraWords Lc Lf (t := t) le_rfl).2
    omega
  obtain ⟨yInner, hyInner, hyI_tab, _, hyI_zero, hyI_mem, _, _, _, _⟩ :=
    buildPrefixTableCode_execBounded (B.hnw t) hc2 (hprog t)
      (by grind [Fits]) (by grind) (hscr_le.trans_lt hfit_ext).le hscr_le
      (Or.inl (by grind)) (fun k x₀ _ => B.hrun t k x₀) (x := xInner) hz3_scr hz3_tab
      hz3_k fun a ha1 ha2 => hz3_mem ▸ hy_zero a ha1 (ha2.trans_le hscr_le)
  let z := yInner.extend emb z3
  have hz : ExecBounded w (tabBase + B.extraWords Lc Lf)
      ((buildPrefixTableCode (B.prog t) B.cMax).rename emb) z3 z _ :=
    hyInner.rename hemb_inj
  have hz_mem : z.mem = yInner.mem := Data.extend_mem emb yInner z3
  have hsub : ∀ reg, (∀ j, scr j ≠ reg) → z.regs reg = y.regs reg := fun reg hrs =>
    (Data.extend_regs_of_forall_ne yInner z3 reg fun i h => hrs _ h).trans (hz3_pres reg hrs)
  dsimp only [t] at *
  obtain ⟨hrep', hzero', hout'⟩ := pass2_step_rep_mem B hm hz_mem hz3_mem hyI_tab hyI_zero hyI_mem
    hy_rep hy_zero hy_out hscr_le
  refine ⟨z, (hz3.seq hz).mono (by omega), hrep', hzero', hout',
    funext fun u => (hsub _ (fun j => (hdis_es u j).symm)).trans (congrFun hy_env u),
    fun reg hre hrs => (hsub reg hrs).trans (hy_pres reg hre hrs)⟩

private theorem buildBankPass2_execBounded {qTab r w tabBase Lc Lf : ℕ}
    (B : BankSpec qTab) (env : Fin (4 * qTab + 1) → Fin r) (rTabBase rLc rLf rW : Fin r)
    (scr : Fin B.buildScr → Fin r)
    (hw0 : B.w₀ ≤ w) (hfit_ext : Fits w (tabBase + B.extraWords Lc Lf))
    (hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w) (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hscr : Function.Injective scr) (hdis_es : ∀ u j, env u ≠ scr j)
    (hdis_ei : ∀ u, env u ≠ rTabBase ∧ env u ≠ rLc ∧ env u ≠ rLf ∧ env u ≠ rW)
    (hdis_si : ∀ j, scr j ≠ rTabBase ∧ scr j ≠ rLc ∧ scr j ≠ rLf ∧ scr j ≠ rW)
    {initRegs : Fin r → ℕ} {initMem : ℕ → ℕ} (hx_lc : initRegs rLc = Lc)
    (hx_lf : initRegs rLf = Lf) {x : Data r}
    (hx : bankPass2Inv B env scr tabBase w Lc Lf initRegs initMem 0 x) :
    ∃ y, ExecBounded w (tabBase + B.extraWords Lc Lf)
        (buildBankPass2Aux B env rLc rLf scr qTab le_rfl) x y
        (∑ t : Fin qTab, ((6 * (B.prog t).length + B.nRegs t + 56) *
          ((2 ^ (B.cap Lc Lf t + 1) - 1) * 2 ^ (B.cMax * (B.cap Lc Lf t + 1))) + 19)) ∧
      bankPass2Inv B env scr tabBase w Lc Lf initRegs initMem qTab y := by
  have hloop : ∀ m (hm : m ≤ qTab), ∃ y, ExecBounded w (tabBase + B.extraWords Lc Lf)
      (buildBankPass2Aux B env rLc rLf scr m hm) x y
      (∑ t : Fin qTab, if t.val < m then ((6 * (B.prog t).length + B.nRegs t + 56) *
        ((2 ^ (B.cap Lc Lf t + 1) - 1) * 2 ^ (B.cMax * (B.cap Lc Lf t + 1))) + 19) else 0) ∧
      bankPass2Inv B env scr tabBase w Lc Lf initRegs initMem m y := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      exact ⟨x, ExecBoundedExact.skip.within, hx⟩
    | succ m ih =>
      intro hm
      obtain ⟨y1, hy1, hI1⟩ := ih (by omega)
      obtain ⟨y2, hy2, hI2⟩ := buildBankPass2_step_execBounded B env rTabBase rLc rLf rW scr hm
        hw0 hfit_ext hcap hprog hscr hdis_es hdis_ei hdis_si hx_lc hx_lf hI1
      refine ⟨y2, (hy1.seq hy2).mono ?_, hI2⟩
      rw [prefixSum_step _ m hm]
  obtain ⟨y, hy, hIy⟩ := hloop qTab le_rfl
  exact ⟨y, hy.mono (by simp), hIy⟩

/-- Execute `buildBankCode` in Layout B within `B.buildTime Lc Lf` instructions, populating `env`
and all `qTab` sub-tables of `B.bank tabBase w Lc Lf`, preserving memory outside
`[tabBase, tabBase + extraWords)` and leaving evaluation scratch `[tabBase + tableWords,
tabBase + extraWords)` zeroed. Admits evaluator lengths `(B.prog t).length ≤ 2 ^ w`. -/
theorem buildBankCode_execBounded {qTab r w tabBase Lc Lf : ℕ}
    (B : BankSpec qTab) (env : Fin (4 * qTab + 1) → Fin r) (rTabBase rLc rLf rW : Fin r)
    (scr : Fin B.buildScr → Fin r) (hw0 : B.w₀ ≤ w)
    (hfit_ext : Fits w (tabBase + B.extraWords Lc Lf))
    (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (henv : Function.Injective env) (hscr : Function.Injective scr)
    (hdis_es : ∀ u j, env u ≠ scr j)
    (hdis_ei : ∀ u, env u ≠ rTabBase ∧ env u ≠ rLc ∧ env u ≠ rLf ∧ env u ≠ rW)
    (hdis_si : ∀ j, scr j ≠ rTabBase ∧ scr j ≠ rLc ∧ scr j ≠ rLf ∧ scr j ≠ rW)
    {x : Data r} (hx_tb : x.regs rTabBase = tabBase) (hx_lc : x.regs rLc = Lc)
    (hx_lf : x.regs rLf = Lf) (hx_w : x.regs rW = w)
    (hx_zero : ∀ a, tabBase + B.tableWords Lc Lf ≤ a → a < tabBase + B.extraWords Lc Lf →
      x.mem a = 0) :
    ∃ y, ExecBounded w (tabBase + B.extraWords Lc Lf)
        (buildBankCode B env rTabBase rLc rLf rW scr) x y (B.buildTime Lc Lf) ∧
      y.regs ∘ env = (B.bank tabBase w Lc Lf).env ∧ (B.bank tabBase w Lc Lf).Rep y.mem ∧
      (∀ a, tabBase + B.tableWords Lc Lf ≤ a → a < tabBase + B.extraWords Lc Lf → y.mem a = 0) ∧
      (∀ a, a < tabBase ∨ tabBase + B.extraWords Lc Lf ≤ a → y.mem a = x.mem a) ∧
      y.regs rTabBase = tabBase ∧ y.regs rLc = Lc ∧ y.regs rLf = Lf ∧ y.regs rW = w ∧
      ∀ reg, (∀ u, env u ≠ reg) → (∀ j, scr j ≠ reg) → y.regs reg = x.regs reg := by
  have hfit_tot : Fits w (tabBase + B.tableWords Lc Lf) :=
    (Nat.add_le_add_left (Nat.le_add_right _ _) tabBase).trans_lt hfit_ext
  have hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w := fun t => by
    have hpow : 2 ^ (B.cMax * (B.cap Lc Lf t + 1)) < 2 ^ w := by
      have := (B.scrSlice_le_extraWords Lc Lf (t := t) le_rfl).2
      have hfit : tabBase + B.extraWords Lc Lf < 2 ^ w := hfit_ext
      omega
    exact (Nat.pow_lt_pow_iff_right (by omega)).mp hpow
  obtain ⟨y1, hy1, hm1, henv1, hpres1⟩ :=
    buildBankPass1_execBounded (L := tabBase + B.extraWords Lc Lf) B env rTabBase rLc rLf rW scr
      hw0 hfit_tot hcap henv hscr hdis_es hdis_ei hdis_si hx_tb hx_lc hx_lf hx_w
  have hI0 : bankPass2Inv B env scr tabBase w Lc Lf x.regs x.mem 0 y1 :=
    ⟨fun t ht => absurd ht (Nat.not_lt_zero _), fun a h1 h2 => hm1.symm ▸ hx_zero a h1 h2,
      fun _ _ => hm1.symm ▸ rfl, henv1, hpres1⟩
  obtain ⟨y2, hy2, hrep, hzero2, hout2, henv2, hpres2⟩ :=
    buildBankPass2_execBounded B env rTabBase rLc rLf rW scr hw0 hfit_ext hcap hprog hscr hdis_es
      hdis_ei hdis_si hx_lc hx_lf hI0
  have htime : 13 * qTab + 3 + (∑ t : Fin qTab, ((6 * (B.prog t).length + B.nRegs t + 56) *
      ((2 ^ (B.cap Lc Lf t + 1) - 1) * 2 ^ (B.cMax * (B.cap Lc Lf t + 1))) + 19)) ≤
      B.buildTime Lc Lf := by
    have hsum1 : (∑ t : Fin qTab, (6 * (B.prog t).length + B.nRegs t + 56) *
        ((2 ^ (B.cap Lc Lf t + 1) - 1) * 2 ^ (B.cMax * (B.cap Lc Lf t + 1)))) ≤
        B.buildCostConst * (∑ t : Fin qTab,
          2 ^ (B.cap Lc Lf t + 1) * 2 ^ (B.cMax * (B.cap Lc Lf t + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      have := Finset.le_sup (f := fun s : Fin qTab => (B.prog s).length) (Finset.mem_univ t)
      have := Finset.le_sup (f := B.nRegs) (Finset.mem_univ t)
      have hsub : (2 ^ (B.cap Lc Lf t + 1) - 1) * 2 ^ (B.cMax * (B.cap Lc Lf t + 1)) ≤
          2 ^ (B.cap Lc Lf t + 1) * 2 ^ (B.cMax * (B.cap Lc Lf t + 1)) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
      have hcost : 6 * (B.prog t).length + B.nRegs t + 56 ≤ B.buildCostConst := by
        dsimp [BankSpec.buildCostConst]
        omega
      exact Nat.mul_le_mul hcost hsub
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul] at *
    dsimp [BankSpec.buildTime, BankSpec.buildCostConst] at *
    nlinarith
  exact ⟨y2, (hy1.seq hy2).mono htime, henv2, fun t k x₀ hk => hrep t t.isLt k x₀ hk,
    hzero2, hout2,
    (hpres2 _ (fun u => (hdis_ei u).1) (fun j => (hdis_si j).1)).trans hx_tb,
    (hpres2 _ (fun u => (hdis_ei u).2.1) (fun j => (hdis_si j).2.1)).trans hx_lc,
    (hpres2 _ (fun u => (hdis_ei u).2.2.1) (fun j => (hdis_si j).2.2.1)).trans hx_lf,
    (hpres2 _ (fun u => (hdis_ei u).2.2.2) (fun j => (hdis_si j).2.2.2)).trans hx_w,
    hpres2⟩

/-- `TableBank.Rep` holds whenever memory in `[tabBase, tabBase + tableWords)` agrees. -/
theorem bank_rep_preserves_outside {qTab : ℕ} {B : BankSpec qTab} {tabBase w Lc Lf : ℕ}
    {mem mem' : ℕ → ℕ} (hrep : (B.bank tabBase w Lc Lf).Rep mem)
    (hpres : ∀ a, tabBase ≤ a → a < tabBase + B.tableWords Lc Lf → mem' a = mem a) :
    (B.bank tabBase w Lc Lf).Rep mem' := fun t k arg hk => by
  have hp := prefixIndex_lt (kMax := B.cap Lc Lf t) hk arg.isLt
  have hmem := hpres (tabBase + B.tableOffset Lc Lf t + prefixIndex k arg.val)
  have h := hrep t k arg hk
  simp only [BankSpec.bank_layouts, StorageBackend.wordAligned_read] at h ⊢
  grind

/-- Scratch capacity bound implied by `Fits w (B.scrWords Lc Lf)`. -/
theorem BankSpec.cMax_mul_cap_add_one_lt_of_fits_scr {qTab w : ℕ} (B : BankSpec qTab)
    {Lc Lf : ℕ} (h : Fits w (B.scrWords Lc Lf)) (t : Fin qTab) :
    B.cMax * (B.cap Lc Lf t + 1) < w :=
  (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    ((Finset.le_sup (f := fun s => 2 ^ (B.cMax * (B.cap Lc Lf s + 1)))
      (Finset.mem_univ t)).trans_lt h)

end Cslib.WordRAM.FourRussians
