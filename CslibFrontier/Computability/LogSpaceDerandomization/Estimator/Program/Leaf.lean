/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.PortDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compile
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Line
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Contribution
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Copy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# The contribution of a descriptor as a digit procedure

The leaf of the increment sum of a group (`DescriptorRead.incrementDigits`,
`Turing.CounterProgram.WithCalls.Digits.SumHyp`) answers the contribution digits of a descriptor
(`Desc.contributionDigits`). Its fields are decoded into global registers; this file assembles
the procedures that read them:

* the gated term (`gatedTerm_digitProc`, `contributionDigits_digitProc`): the endpoint test
  (`Turing.CounterProgram.WithCalls.Digits.gateBody`) and the coefficient
  `Desc.scaleNum / Desc.scaleDen` with the sign `Desc.negativeTerm`
  (`Turing.CounterProgram.WithCalls.Digits.termBody`) around the value operand;
* the value operand: where the endpoint test passes, the visit prelude passes
  (`Desc.visitPrelude_of_encodedEndpoint`), and the operand is the line of the descriptor
  (`Desc.portDigits_of_visit`), chosen by the kind of the descriptor
  (`lineDispatch_digitProc`, by `Turing.CounterProgram.WithCalls.Digits.rangeBody` at `0`);
* the lines of exact kind (`exactLine_digitProc`: the test of a base entry
  `Turing.CounterProgram.WithCalls.Digits.baseTestBody` on the count of the base port, then
  `Turing.CounterProgram.WithCalls.Digits.unitVarBody`), of product kind
  (`productLine_digitProc`: `Turing.CounterProgram.WithCalls.Digits.scaleBody` with the midpoint
  constant over the product of the two rows), of copy kind (`copyLine_digitProc`, by the compiled
  copies of `copyDigits_digitProc`) and of the other kinds (`otherLine_digitProc`: a gated row
  read).

The count of the base port, the product of the two rows, the endpoint test, and the rows and
detectors read by the lines enter as procedures.

## Main results

* `gatedTerm_digitProc`, `contributionDigits_digitProc`: the gated term answers the contribution
  digits.
* `lineDispatch_digitProc`: the line chosen by the kind.
* `exactLine_digitProc`, `productLine_digitProc`, `copyLine_digitProc`, `otherLine_digitProc`:
  the lines of each kind.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing.CounterProgram Turing.CounterProgram.WithCalls
open Turing.CounterProgram.WithCalls.Digits Turing.MultiTapeTM

namespace Desc

variable {m : ℕ}

/-- A descriptor with an endpoint passes the visit prelude. -/
theorem visitPrelude_of_encodedEndpoint (D : Desc m) {port : ℕ → ℕ → Option ℕ}
    {p : EstimatorParams} {τ : RowTaskData m} {rounds N M d P : ℕ} {σ : EnvData 3}
    {lookup : RowCallData m → ℕ → Option ℕ} {x y : ℕ}
    (h : D.encodedEndpoint port p τ rounds N M d P σ lookup x = some y) :
    ∃ v, D.visitPrelude p τ M d P σ x = some v := by
  unfold encodedEndpoint at h
  cases hv : D.visitPrelude p τ M d P σ x with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some v => exact ⟨v, rfl⟩

/-- At a visit, the value operand is the line of the descriptor. -/
theorem portDigits_of_visit (D : Desc m) {read : DescriptorRead m} {c : ℕ} {p : EstimatorParams}
    {τ : RowTaskData m} {rounds N M d P : ℕ} {σ : EnvData 3} {x : ℕ} {v : DescVisitData}
    (h : D.visitPrelude p τ M d P σ x = some v) :
    D.portDigits read c p τ rounds N M d P σ x = D.lineDigits read c τ rounds N d P v x := by
  rw [portDigits, h, Option.elim_some]

/-- The line of an exact descriptor. -/
theorem lineDigits_of_exact (D : Desc m) (read : DescriptorRead m) (c : ℕ) (τ : RowTaskData m)
    (rounds N d P : ℕ) (v : DescVisitData) (x : ℕ) (h : D.kind = .exact) :
    D.lineDigits read c τ rounds N d P v x =
      exactBinDigit c (D.exponent τ.frame.a d) (read.baseCount x (D.left % N)) := by
  rw [lineDigits, h]

/-- The line of a copy descriptor. -/
theorem lineDigits_of_copy (D : Desc m) (read : DescriptorRead m) (c : ℕ) (τ : RowTaskData m)
    (rounds N d P : ℕ) (v : DescVisitData) (x : ℕ) {i j : Fin (m + 1)} (h : D.kind = .copy i j) :
    D.lineDigits read c τ rounds N d P v x =
      let r : RowCallData m :=
        ⟨τ.copy P (D.exponent τ.frame.a d) i j, v.tableBudget, v.environment, D.left % N⟩
      copyDigits (decide (i = 0)) rounds (read.row r (x / (m + 1)))
        fun l => read.vector (r.sourceDetectorCall l) (x / (m + 1)) := by
  rw [lineDigits, h]

end Desc

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### The gated term -/

/-- **A gated term.** Let `self` ask the test `tst` of `T` and then the term `a` (`termBody`),
whose operand `a.opnd` answers normalized digits `z` where `T` holds, and whose global registers
hold the numerator `num`, the denominator `den` and the sign flag of `neg`. Then `self` answers the
digits of `termExpr (neg g) (num g) (den g)` on `z g` where `T` holds, and zero elsewhere. -/
theorem gatedTerm_digitProc {self tst : ℕ} {a : TermIdx} {pl J J' D b B V n : ℕ}
    {Ok : List ℕ → Prop} {T : List ℕ → Bool} {z : List ℕ → ℕ → Dig} {neg : List ℕ → Bool}
    {num den : List ℕ → ℕ}
    (hself : P.body self = gateBody tst a.self) (htst : TestProc P w W G pl tst Ok T J' n)
    (hterm : P.body a.self = termBody a) (hneg : P.body a.neg = negBody a.mul)
    (hmul : P.body a.mul = prodBody pl a.cst a.opnd)
    (hcst : P.body a.cst = constVarBody pl a.num a.den)
    (hpl : pl ≠ a.num ∧ pl ≠ a.den ∧ pl ≠ a.flag)
    (hz : DigitProc P w W G pl a.opnd (fun g => Ok g ∧ T g) (fun g t => (z g t).val) J D b)
    (hzv : ∀ g, Ok g → T g → |streamVal fun t => (z g t).val| ≤ 1)
    (hregs : ∀ g, Ok g → T g → g.getD a.num 0 = num g ∧ g.getD a.den 0 = den g ∧
      g.getD a.flag 0 = if neg g then 1 else 0)
    (hq : ∀ g, Ok g → T g → 0 < den g ∧ num g ≤ den g ∧ den g ≤ V)
    (hWV : 3 * (2 * (encNat V).length + 1) ≤ W) (hD : 8 ≤ D)
    (hW : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hJ : J' + 16 ≤ J) :
    DigitProc P w W G pl self Ok (fun g t =>
      (if T g then (termExpr (neg g) (num g) (den g)).digits (fun _ => z g) t else zeroDig).val)
      J' D (max (b + 16 * D + 2008) n + 4) := by
  have hM := add_1024_le_two_pow hB
  have hWJ : 3 * (2 * (encNat (max J V)).length + 1) ≤ W := by
    rcases le_total J V with h | h
    · rwa [max_eq_right h]
    · have := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow (a := J) (p := B) (by omega)
      rw [max_eq_left h]
      omega
  have ht := termBody_digitProc (Ok := fun g => Ok g ∧ T g) (J' := J') (V := max J V) hterm hneg
    hmul hcst hpl hz (fun g _ => isSignedStream_val (z g)) (fun g hg => hzv g hg.1 hg.2)
    (fun g hg => by
      obtain ⟨h1, h2, h3⟩ := hregs g hg.1 hg.2
      obtain ⟨q1, q2, q3⟩ := hq g hg.1 hg.2
      have hVm := le_max_right J V
      refine ⟨h2 ▸ q1, h1 ▸ h2 ▸ q2, h2 ▸ q3.trans hVm, ?_⟩
      rw [h3]
      split <;> omega)
    (le_max_left _ _) hWJ hD hW hB hJ
  have ht' : DigitProc P w W G pl a.self (fun g => Ok g ∧ T g)
      (fun g t => ((termExpr (neg g) (num g) (den g)).digits (fun _ => z g) t).val) J' D
      (b + 16 * D + 2008) := ht.congr fun g hg => by
    funext t
    obtain ⟨h1, h2, h3⟩ := hregs g hg.1 hg.2
    rw [termExpr_digits_val (hq g hg.1 hg.2).2.1 (z g) (hzv g hg.1 hg.2) t]
    simp only [termX, h1, h2, h3]
    cases neg g <;> simp
  have h12 : (encNat 12).length = 4 := by decide
  refine (gateBody_digitProc hself htst ht' (fun g _ _ => isSignedStream_val _)
    (by omega)).congr fun g _ => ?_
  funext t
  split <;> simp [zeroDig]

/-- **The contribution of a descriptor** is answered by the gated term with the endpoint test,
the coefficient `Desc.scaleNum / Desc.scaleDen` with the sign `Desc.negativeTerm`, and the value
operand `Desc.portDigits`, for the descriptor `dsc g` decoded from the global registers. -/
theorem contributionDigits_digitProc {m : ℕ} {self tst : ℕ} {a : TermIdx} {pl J J' D b B V n : ℕ}
    {Ok : List ℕ → Prop} (dsc : List ℕ → Desc m) (read : DescriptorRead m)
    (p : EstimatorParams) (τ : RowTaskData m) (rounds N M d P' ζBits c margin : ℕ)
    (σ : EnvData 3) (x y : ℕ) (ν : Fin 2)
    (hself : P.body self = gateBody tst a.self)
    (htst : TestProc P w W G pl tst Ok (fun g => decide ((dsc g).encodedEndpoint read.basePort p
      τ rounds N M d P' σ read.position x = some y ∧ ν = (dsc g).kind.signal)) J' n)
    (hterm : P.body a.self = termBody a) (hneg : P.body a.neg = negBody a.mul)
    (hmul : P.body a.mul = prodBody pl a.cst a.opnd)
    (hcst : P.body a.cst = constVarBody pl a.num a.den)
    (hpl : pl ≠ a.num ∧ pl ≠ a.den ∧ pl ≠ a.flag)
    (hz : DigitProc P w W G pl a.opnd (fun g => Ok g ∧ (dsc g).encodedEndpoint read.basePort p
        τ rounds N M d P' σ read.position x = some y ∧ ν = (dsc g).kind.signal)
      (fun g t => ((dsc g).portDigits read c p τ rounds N M d P' σ x t).val) J D b)
    (hzv : ∀ g, Ok g → (dsc g).encodedEndpoint read.basePort p τ rounds N M d P' σ
      read.position x = some y → ν = (dsc g).kind.signal →
      |streamVal fun t => ((dsc g).portDigits read c p τ rounds N M d P' σ x t).val| ≤ 1)
    (hregs : ∀ g, Ok g → (dsc g).encodedEndpoint read.basePort p τ rounds N M d P' σ
      read.position x = some y → ν = (dsc g).kind.signal →
      g.getD a.num 0 = (dsc g).scaleNum P' τ.frame.a d ∧
      g.getD a.den 0 = (dsc g).scaleDen ζBits margin P' τ.frame.a p.walk M d ∧
      g.getD a.flag 0 = if (dsc g).negativeTerm τ.frame.a d then 1 else 0)
    (hq : ∀ g, Ok g → (dsc g).encodedEndpoint read.basePort p τ rounds N M d P' σ
      read.position x = some y → ν = (dsc g).kind.signal →
      0 < (dsc g).scaleDen ζBits margin P' τ.frame.a p.walk M d ∧
      (dsc g).scaleNum P' τ.frame.a d ≤ (dsc g).scaleDen ζBits margin P' τ.frame.a p.walk M d ∧
      (dsc g).scaleDen ζBits margin P' τ.frame.a p.walk M d ≤ V)
    (hWV : 3 * (2 * (encNat V).length + 1) ≤ W) (hD : 8 ≤ D)
    (hW : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hJ : J' + 16 ≤ J) :
    DigitProc P w W G pl self Ok (fun g t => ((dsc g).contributionDigits read p τ rounds N M d P'
      ζBits c margin σ x y ν t).val) J' D (max (b + 16 * D + 2008) n + 4) := by
  refine (gatedTerm_digitProc hself htst hterm hneg hmul hcst hpl
    (hz.of_imp fun g hg => ⟨hg.1, of_decide_eq_true hg.2⟩)
    (fun g hg hT => hzv g hg (of_decide_eq_true hT).1 (of_decide_eq_true hT).2)
    (fun g hg hT => hregs g hg (of_decide_eq_true hT).1 (of_decide_eq_true hT).2)
    (fun g hg hT => hq g hg (of_decide_eq_true hT).1 (of_decide_eq_true hT).2) hWV hD hW hB
    hJ).congr fun g _ => ?_
  funext t
  by_cases h : (dsc g).encodedEndpoint read.basePort p τ rounds N M d P' σ read.position x =
      some y ∧ ν = (dsc g).kind.signal
  · rw [Desc.contributionDigits, ite_eq_left h, ite_eq_left (decide_eq_true h)]
  · rw [Desc.contributionDigits, ite_eq_right h, ite_eq_right (fun h' => h (of_decide_eq_true h'))]

/-! ### The line chosen by the kind -/

/-- **The line chosen by the kind.** Three branches on the global registers `fe`, `fp` and `fc`,
which flag the exact, the product and the copy kinds, choose among the procedures `de`, `dp`,
`dc` and `dr` of the exact, the product, the copy and the other kinds. If each answers the
digits `x` for its kinds, the root `self` answers `x`. -/
theorem lineDispatch_digitProc {m : ℕ} {self s₁ s₂ fe fp fc de dp dc dr pl J D b : ℕ}
    {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ} (κ : List ℕ → DescKind (Fin (m + 1)))
    (hself : P.body self = rangeBody fe 0 s₁ de) (h₁ : P.body s₁ = rangeBody fp 0 s₂ dp)
    (h₂ : P.body s₂ = rangeBody fc 0 dr dc) (hpl : pl ≠ fe ∧ pl ≠ fp ∧ pl ≠ fc)
    (hflags : ∀ g, Ok g → g.getD fe 0 = (if κ g = .exact then 1 else 0) ∧
      g.getD fp 0 = (if κ g = .product then 1 else 0) ∧
      g.getD fc 0 = (if (κ g).isCopy then 1 else 0))
    (he : DigitProc P w W G pl de (fun g => Ok g ∧ κ g = .exact) x J D b)
    (hp : DigitProc P w W G pl dp (fun g => Ok g ∧ κ g = .product) x J D b)
    (hc : DigitProc P w W G pl dc (fun g => Ok g ∧ (κ g).isCopy) x J D b)
    (hr : DigitProc P w W G pl dr
      (fun g => Ok g ∧ κ g ≠ .exact ∧ κ g ≠ .product ∧ (κ g).isCopy = false) x J D b)
    (hx : ∀ g, Ok g → IsSignedStream (x g)) (hW : 2 * (encNat 12).length + 1 ≤ W) :
    DigitProc P w W G pl self Ok x J D (b + 12) := by
  have hf1 : ∀ g, Ok g → ∀ f ∈ [fe, fp, fc], g.getD f 0 ≤ 12 := fun g hg f hf => by
    obtain ⟨h1, h2, h3⟩ := hflags g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [h1]
      split <;> omega
    · rw [h2]
      split <;> omega
    · rw [h3]
      split <;> omega
  have k₂ : DigitProc P w W G pl s₂
      (fun g => (Ok g ∧ g.getD fe 0 ≤ 0) ∧ g.getD fp 0 ≤ 0) x J D (b + 4) :=
    rangeBody_digitProc h₂ hpl.2.2
      (hr.of_imp fun g hg => by
        obtain ⟨h1, h2, h3⟩ := hflags g hg.1.1.1
        refine ⟨hg.1.1.1, ?_, ?_, ?_⟩
        · intro h
          rw [h1, ite_eq_left h] at hg
          exact absurd hg.1.1.2 (by omega)
        · intro h
          rw [h2, ite_eq_left h] at hg
          exact absurd hg.1.2 (by omega)
        · cases hk : (κ g).isCopy
          · rfl
          · rw [h3, hk, ite_eq_left rfl] at hg
            exact absurd hg.2 (by omega))
      (hc.of_imp fun g hg => by
        obtain ⟨-, -, h3⟩ := hflags g hg.1.1.1
        refine ⟨hg.1.1.1, ?_⟩
        cases hk : (κ g).isCopy
        · rw [h3, hk] at hg
          exact absurd hg.2 (by simp)
        · rfl)
      (fun g hg => hx g hg.1.1) (fun g hg => hf1 g hg.1.1 fc (by simp)) le_rfl hW
  have k₁ : DigitProc P w W G pl s₁ (fun g => Ok g ∧ g.getD fe 0 ≤ 0) x J D (b + 4 + 4) :=
    rangeBody_digitProc h₁ hpl.2.1 k₂
      ((hp.mono (Nat.le_add_right b 4)).of_imp fun g hg => by
        obtain ⟨-, h2, -⟩ := hflags g hg.1.1
        refine ⟨hg.1.1, ?_⟩
        by_contra h
        rw [h2, ite_eq_right h] at hg
        exact absurd hg.2 (by simp))
      (fun g hg => hx g hg.1) (fun g hg => hf1 g hg.1 fp (by simp)) le_rfl hW
  exact (rangeBody_digitProc hself hpl.1 k₁
    ((he.mono (by omega)).of_imp fun g hg => by
      obtain ⟨h1, -, -⟩ := hflags g hg.1
      refine ⟨hg.1, ?_⟩
      by_contra h
      rw [h1, ite_eq_right h] at hg
      exact absurd hg.2 (by simp))
    hx (fun g hg => hf1 g hg fe (by simp)) le_rfl hW).mono (by omega)

/-! ### Exact lines -/

/-- **An exact line** asks the test of a base entry (`baseTestBody`) on the count `n g` of the
base port, answered by `cnt`, and the exponent `k g` in the global register `fk`, and then the
single digit (`unitVarBody`) with the flag `fe` set, at the place `pr`, which is `c` or `c - 3`
by the exponent. -/
theorem exactLine_digitProc {self tst u cnt pl fe fk pr c J D nc V : ℕ} {Ok : List ℕ → Prop}
    {k n : List ℕ → ℕ} (hself : P.body self = gateBody tst u)
    (htst : P.body tst = baseTestBody cnt fk) (hu : P.body u = unitVarBody pl fe pr)
    (hcnt : ValProc P w W G pl cnt Ok n J nc) (hpl : pl ≠ fe ∧ pl ≠ fk ∧ pl ≠ pr)
    (hregs : ∀ g, Ok g → g.getD fe 0 = 1 ∧ g.getD fk 0 = k g ∧
      g.getD pr 0 = if k g = 0 then c else c - 3)
    (hV : ∀ g, Ok g → n g ≤ V ∧ k g ≤ V) (hc : c ≤ V) (hJ : J ≤ V) (h7 : 7 ≤ V)
    (hWV : 2 * (2 * (encNat V).length + 1) ≤ W) :
    DigitProc P w W G pl self Ok (fun g t => (exactBinDigit c (k g) (n g) t).val) J D
      (nc + 5) := by
  have ht := baseTestBody_testProc htst hcnt hpl.2.1
    (fun g hg => ⟨(hV g hg).1, (hregs g hg).2.1 ▸ (hV g hg).2⟩) hWV
  have hd := unitVarBody_digitProc (P := P) (w := w) (D := D) (b := 0)
    (Ok := fun g => Ok g ∧ decide (g.getD fk 0 < 2 ∧ g.getD fk 0 + n g = 2) = true) hu
    ⟨hpl.1, hpl.2.2⟩
    (fun g hg => by
      obtain ⟨h1, -, h3⟩ := hregs g hg.1
      rw [h1, h3]
      constructor
      · omega
      · split <;> omega) hJ h7
    (fun g hg j hj => by
      obtain ⟨_, hr, -⟩ := hcnt g hg.1 j hj _ rfl
      exact hr.fits_start.1) hWV
  have h12 : (encNat 12).length = 4 := by decide
  have h7' : (encNat 7).length ≤ (encNat V).length := length_encNat_mono h7
  have h7l : (encNat 7).length = 3 := by decide
  refine ((gateBody_digitProc hself ht hd (fun g _ _ t => by
    simp only [unitVarX]; split <;> simp [IsSignedDigit]) (by omega)).mono
    (by omega)).congr fun g hg => ?_
  funext t
  obtain ⟨h1, h2, h3⟩ := hregs g hg
  rw [exactBinDigit_val]
  simp only [unitVarX, h1, h2, h3, List.getD_cons_zero, List.getD_cons_succ]
  by_cases hk0 : k g = 0 <;> by_cases hk1 : k g = 1 <;> split <;> simp_all <;> omega

/-! ### Product lines -/

/-- **A product line** scales (`scaleBody`) the product of a left row and a right row at a
position, answered by `a.opnd` (the product port), with the midpoint constant
`P' ^ 4 / (2 ^ l * sideData P' l) ^ 4` from the global registers and the shift `c + 1`: it
answers the product digits (`productDigits`) at the position, or zero if there is none. -/
theorem productLine_digitProc {a : ScaleIdx} {pl c P' l J J' D b B V : ℕ} {Ok : List ℕ → Prop}
    {pos : List ℕ → Option ℕ} {left : List ℕ → ℕ → Dig} {right : List ℕ → ℕ → ℕ → Dig}
    (hself : P.body a.self = clipBody pl a.avg (c + 1))
    (havg : P.body a.avg = avgBody pl a.mul a.zero) (hzero : P.body a.zero = constBody pl 0 1)
    (hmul : P.body a.mul = prodBody pl a.cst a.opnd)
    (hcst : P.body a.cst = constVarBody pl a.num a.den) (hpl : pl ≠ a.num ∧ pl ≠ a.den)
    (hy : DigitProc P w W G pl a.opnd Ok (fun g t => (((pos g).map fun z =>
      NumExpr.digits (fun b => if b then right g z else left g) (.mul (.leaf false) (.leaf true))
        t).getD zeroDig).val) J D b)
    (hvL : ∀ g z, Ok g → pos g = some z → |streamVal fun t => (left g t).val| ≤ 1)
    (hvR : ∀ g z, Ok g → pos g = some z → |streamVal fun t => (right g z t).val| ≤ 1)
    (hq : ∀ g, Ok g → g.getD a.num 0 = P' ^ 4 ∧ g.getD a.den 0 = (2 ^ l * sideData P' l) ^ 4)
    (hden : 0 < 2 ^ l * sideData P' l) (hmid : P' ^ 4 ≤ (2 ^ l * sideData P' l) ^ 4)
    (hV : (2 ^ l * sideData P' l) ^ 4 ≤ V)
    (hWV : 3 * (2 * (encNat V).length + 1) ≤ W) (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W)
    (hB : J / 4 + 24 ≤ B) (hJ : J' + c + 27 ≤ J) :
    DigitProc P w W G pl a.self Ok (fun g t => (((pos g).map fun z =>
      productDigits c P' l (left g) (right g z)).getD (fun _ => zeroDig) t).val) J' D
      (b + (c + 27) * D + 2182) := by
  have hmv : ∀ g, Ok g → ∀ z, pos g = some z → |streamVal fun t => (NumExpr.digits
      (fun b => if b then right g z else left g) (.mul (.leaf false) (.leaf true)) t).val| ≤ 1 :=
    fun g hg z hz => by
      have hv : (NumExpr.mul (.leaf false) (.leaf true) : NumExpr Bool).Valid
          fun i => streamVal fun j => ((if i then right g z else left g) j).val :=
        ⟨by simpa [NumExpr.Valid] using hvL g z hg hz,
          by simpa [NumExpr.Valid] using hvR g z hg hz⟩
      rw [NumExpr.streamVal_digits _ hv]
      exact NumExpr.abs_eval_le_one hv
  have hs := scaleBody_digitProc (J' := J') hself havg hzero hmul hcst hpl hy
    (fun g _ => isSignedStream_val _)
    (fun g hg => by
      rcases hp : pos g with _ | z
      · simp [zeroDig, streamVal]
      · exact hmv g hg z hp)
    (fun g hg => by
      obtain ⟨h1, h2⟩ := hq g hg
      rw [h1, h2]
      exact ⟨by positivity, hmid, hV⟩) hWV hD hWB hB (by omega)
  refine (hs.mono (by rw [show c + 1 + 26 = c + 27 by omega])).congr fun g hg => ?_
  funext t
  obtain ⟨h1, h2⟩ := hq g hg
  rcases hp : pos g with _ | z
  · rw [scaleX_of_eq_zero a (c + 1) (funext fun t => by simp [hp, zeroDig])]
    simp [zeroDig]
  · simp only [Option.map_some, Option.getD_some]
    rw [show (productDigits c P' l (left g) (right g z) t).val = _ from
      digits_scale_val _ hmid _ (hmv g hg z hp) (c + 1) t]
    simp only [scaleX, h1, h2, hp, Option.map_some, Option.getD_some]

/-! ### Lines of the other kinds -/

/-- The line of a descriptor of another kind than exact, product and copy reads the row of its
first row task, if there is one. -/
theorem Desc.lineDigits_of_other {m : ℕ} (D : Desc m) (read : DescriptorRead m) (c : ℕ)
    (τ : RowTaskData m) (rounds N d P' : ℕ) (v : DescVisitData) (x : ℕ)
    (he : D.kind ≠ .exact) (hp : D.kind ≠ .product) (hc : D.kind.isCopy = false) :
    D.lineDigits read c τ rounds N d P' v x =
      (D.kind.firstRowTask τ rounds P' (D.exponent τ.frame.a d)).elim (fun _ => zeroDig)
        fun task => read.row ⟨task, v.tableBudget, v.environment, D.left % N⟩ x := by
  rw [lineDigits]
  cases hk : D.kind <;> simp_all [DescKind.isCopy]

/-- **A line of another kind** asks the test `tst` whether the first row task `task g` exists,
and then the row procedure `dr`, which answers the row `row g` of that task. -/
theorem otherLine_digitProc {m self tst dr pl J D b n : ℕ} {Ok : List ℕ → Prop}
    {task : List ℕ → Option (RowTaskData m)} {row : List ℕ → RowTaskData m → ℕ → Dig}
    (hself : P.body self = gateBody tst dr)
    (htst : TestProc P w W G pl tst Ok (fun g => (task g).isSome) J n)
    (hdr : DigitProc P w W G pl dr (fun g => Ok g ∧ (task g).isSome)
      (fun g t => ((task g).elim (fun _ => zeroDig) (row g) t).val) J D b)
    (hW12 : 2 * (encNat 12).length + 1 ≤ W) :
    DigitProc P w W G pl self Ok (fun g t => ((task g).elim (fun _ => zeroDig) (row g) t).val)
      J D (max b n + 4) :=
  (gateBody_digitProc hself htst hdr (fun g _ _ => isSignedStream_val _) hW12).congr
    fun g _ => funext fun t => by
      rcases task g with _ | r <;> simp [zeroDig]

/-! ### Copy lines -/

/-- **A copy line** branches on the global register `fz`, which flags the copies other than the
primary one, between the two compiled copy expressions, with the value leaves answered by `lv`
and the detector leaves `l` by `ld l`. -/
theorem copyLine_digitProc {self fz pl J J' D b B lv : ℕ} {ix₀ ix₁ : List ℕ → ℕ}
    {ld : ℕ → ℕ} {Ok : List ℕ → Prop} {value : List ℕ → ℕ → Dig}
    {detector : List ℕ → ℕ → ℕ → Dig} {primary : List ℕ → Bool} (rounds : ℕ)
    (hself : P.body self = rangeBody fz 0 (ix₀ []) (ix₁ []))
    (h₀ : Compiled P pl ix₀ (fun o => o.elim lv ld) [] (copyExpr true rounds))
    (h₁ : Compiled P pl ix₁ (fun o => o.elim lv ld) [] (copyExpr false rounds))
    (hfz : ∀ g, Ok g → g.getD fz 0 = if primary g then 0 else 1) (hpl : pl ≠ fz)
    (hvalue : DigitProc P w W G pl lv Ok (fun g t => (value g t).val) J D b)
    (hdet : ∀ l < rounds, DigitProc P w W G pl (ld l) (fun g => Ok g ∧ primary g = false)
      (fun g t => (detector g l t).val) J D b)
    (hvn : ∀ g, Ok g → |streamVal fun t => (value g t).val| ≤ 1)
    (hdn : ∀ g, Ok g → primary g = false → ∀ l < rounds,
      |streamVal fun t => (detector g l t).val| ≤ 1)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B)
    (hJ : J' + max (exprNeed (copyExpr true rounds)) (exprNeed (copyExpr false rounds)) ≤ J) :
    DigitProc P w W G pl self Ok
      (fun g t => (copyDigits (primary g) rounds (value g) (detector g) t).val) J' D
      (b + max (exprCost D (copyExpr true rounds)) (exprCost D (copyExpr false rounds)) + 4) := by
  have hp₀ : ∀ g, Ok g → g.getD fz 0 ≤ 0 → primary g = true := fun g hg h => by
    rw [hfz g hg] at h; cases hq : primary g <;> simp_all
  have hp₁ : ∀ g, Ok g → 0 < g.getD fz 0 → primary g = false := fun g hg h => by
    rw [hfz g hg] at h; cases hq : primary g <;> simp_all
  have c₀ := copyDigits_digitProc (Ok := fun g => Ok g ∧ g.getD fz 0 ≤ 0) (detector := detector)
    true rounds h₀ (hvalue.of_imp fun g hg => hg.1) (fun h => absurd h (by simp))
    (fun g hg => hvn g hg.1) (fun h => absurd h (by simp)) hD hWB hB (J' := J') (by omega)
  have c₁ := copyDigits_digitProc (Ok := fun g => Ok g ∧ 0 < g.getD fz 0) (detector := detector)
    false rounds h₁ (hvalue.of_imp fun g hg => hg.1)
    (fun _ l hl => (hdet l hl).of_imp fun g hg => ⟨hg.1, hp₁ g hg.1 hg.2⟩)
    (fun g hg => hvn g hg.1) (fun _ g hg l hl => hdn g hg.1 (hp₁ g hg.1 hg.2) l hl) hD hWB hB
    (J' := J') (by omega)
  have hfV : ∀ g, Ok g → g.getD fz 0 ≤ 12 := fun g hg => by rw [hfz g hg]; split <;> omega
  have h12 : (encNat 12).length = 4 := by decide
  refine rangeBody_digitProc hself hpl
    ((c₀.mono (by omega)).congr fun g hg => by rw [hp₀ g hg.1 hg.2])
    ((c₁.mono (by omega)).congr fun g hg => by rw [hp₁ g hg.1 hg.2])
    (fun g _ => isSignedStream_val _) hfV le_rfl (by omega)

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
