/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedDescentTour
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowReads
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.CodeHorner
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms

/-!
# The start test of the capped descent, by port

The tour of the capped move of a row starts its descent at a port `i` of the source cursor `x`
only if the port is exposed (`capAdmits`): its final position `y` exists and the exposure test
holds for the entry of the final row at `y` and the rank of the final row at `x`. As stated, the
test needs `x` and `y` at once, so a program would hold one of them, a value of `Θ(log P)` bits,
across the deep computation of the other. This file states the test **by port**, at the source
cursor alone: the entry at `y` is the first signal at the endpoint of the retained ordinal `i`,
read at `x` (`entryOperandRead`), which is zero when `i` has no position, and the threshold of
the test is positive, so that a port without a position fails it.

The thresholds of the exposure test become comparisons of the Horner values of the codes of the
digits (`Turing.CounterProgram.WithCalls.Digits.codeHorner`) with constants, since
`concreteParams.θ = 1 / 2048` (`FourthRootHierarchyParams.concreteParams_θ`).

## Main definitions

* `startTestBody`: the start test by port, as a procedure.

## Main results

* `startTest_triple`: the start test as a procedure (`startTestBody`) on two digit procedures.
* `startTest_capAdmits`: with the entry operand and final rank procedures of the row-call
  interface (`EntryOperandProc`, `FinalRankProc`), the procedure computes `capAdmits`.

## Space

The frame of the procedure has nine local registers: the result, the two codes of a place, the
source bit (then the countdown of the places), the two Horner values below `2 ^ (precision + 5)`,
the port, and the saved place and port registers. With `s` a bound on the widths of the port, the
saved registers and `precision + 5`, its width is at most `9 * (2 * s + 1)`: `O(s)` bits. The
place and port registers are saved and restored only on the scan branch, so their bounds, like
the premises of the scan itself (the digit procedures, `2 ≤ D`, the cutoff `precision + 1 ≤ J`,
distinct place and port registers and `precision + 5 ≤ s`), are needed only there; the rejections
need only the source test, the port and the returned source bit below `2 ^ s`. The procedure
requires two budgets: the frame of the source test plus the budget of the source test, and the
scan
`D * (precision + 1) + (α * M + c₀) + 5 * (2 * s + 1) + 13`, where `α * M + c₀` is the budget of
the digit procedures at the budget `M` of the root row. No term depends on the rank of the row, and
no endpoint is held.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib Cslib.SignedDigitStream NormalizedMoments
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

variable {P : ℕ} [Fact P.Prime]

section ByPort

variable (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin precision : ℕ)

open Classical in
/-- **The start test by port.** The start test of the exposed ports of a row admits the port `i`
at the cursor `x` exactly when `i < N`, the cursor is a source of the row, `i` is below the
capacity of the first group, and the exposure test holds for the prefixes of the entry operand of
`i` and of the final rank, both read at `x`. -/
private theorem capAdmits_eq_read (r : DescentRow P) (x i : ℕ) :
    capAdmits read p N ζBits ηBits c margin precision r x i = decide (i < N ∧
      r.task.frame.X (copyBase P concreteParams) r.env (x : ZMod P) ∧
      i < compatibleCapacity concreteParams.K 1 0 ∧
      CorrectionAdmits concreteParams.θ
        ((2 : ℝ) ^ (c + 4 + margin + 3) * streamPrefix (fun t =>
          (entryOperandRead P read p N ζBits ηBits c margin (r.call i) (x : ZMod P).val t).val)
          precision)
        ((2 : ℝ) ^ (c + 4 + margin + 3) * streamPrefix (fun t =>
          (finalRankRead P read p N ζBits ηBits c margin (r.call i) (x : ZMod P).val t).val)
          precision)) := by
  rw [capAdmits, decide_eq_decide]
  simp only [capExposed, PortSystem.Exposed, DescentRow.call]
  rw [← encodedRank_eq_finalRankRead read p N ζBits ηBits c margin precision r.task r.budget
    r.env i (x : ZMod P)]
  constructor
  · rintro ⟨hi, y, hcut, -, hadm⟩
    unfold capCut at hcut
    split_ifs at hcut with hc
    refine ⟨hi, hc.1, hc.2, ?_⟩
    rwa [← encodedEntry_eq_entryOperandRead read p N ζBits ηBits c margin precision r.task
      r.budget r.env i _ y hcut]
  · rintro ⟨hi, hX, hc, hadm⟩
    cases hp : encodedPos read p N ζBits ηBits c margin r.task r.budget r.env (x : ZMod P) i with
    | none =>
      exfalso
      simp only [entryOperandRead_ofTask, RetentionInputDigits.firstRankOperand, hp,
        Option.elim_none, zeroDig] at hadm
      have hθ := concreteParams.θ_pos
      have := hadm.1
      simp only [streamPrefix, Int.cast_zero, zero_div, Finset.sum_const_zero, mul_zero] at this
      linarith
    | some y =>
      refine ⟨hi, y, ?_, hX, ?_⟩
      · unfold capCut
        simp only [hX, hc, and_self, ↓reduceIte]
        exact hp
      · rwa [encodedEntry_eq_entryOperandRead read p N ζBits ηBits c margin precision r.task
          r.budget r.env i _ y hp]

end ByPort

/-! ### The thresholds on integers -/

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD

/-- The sum of the offsets of `n` codes. -/
private abbrev codeOffset (n : ℕ) : ℕ := 6 * (2 ^ n - 1)

/-- **The rescaled prefix**: `2 ^ K` times the prefix through the place `K`, scaled by `2 ^ E`, is
`2 ^ E` times the Horner value of the codes less their offsets. -/
private theorem two_pow_mul_prefix {x : ℕ → ℤ} (hx : IsSignedStream x) (K E : ℕ) :
    (2 : ℝ) ^ K * ((2 : ℝ) ^ E * streamPrefix x K) =
      2 ^ E * ((codeHorner x (K + 1) : ℝ) - codeOffset (K + 1)) := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (intPrefix_eq_codeHorner hx K)
  push_cast at h
  rw [streamPrefix_eq_intPrefix_div, h]
  push_cast [codeOffset, Nat.cast_sub Nat.one_le_two_pow]
  field_simp
  ring

/-- The entry threshold of the exposure test, on the codes of the digits. -/
private theorem entry_admits_iff {x : ℕ → ℤ} (hx : IsSignedStream x) (K E : ℕ) :
    3 * concreteParams.θ / 8 < (2 : ℝ) ^ E * streamPrefix x K ↔
      3 * 2 ^ K + 16384 * 2 ^ E * codeOffset (K + 1) < 16384 * 2 ^ E * codeHorner x (K + 1) := by
  have h := two_pow_mul_prefix hx K E
  rw [concreteParams_θ, ← mul_lt_mul_iff_right₀ (show (0 : ℝ) < 16384 * 2 ^ K by positivity),
    ← Nat.cast_lt (α := ℝ)]
  push_cast [codeOffset] at h ⊢
  constructor <;> intro h' <;> linarith

/-- The rank threshold of the exposure test, on the codes of the digits. -/
private theorem rank_admits_iff {x : ℕ → ℤ} (hx : IsSignedStream x) (K E : ℕ) :
    (2 : ℝ) ^ E * streamPrefix x K < concreteParams.θ / 200 ↔
      409600 * 2 ^ E * codeHorner x (K + 1) < 2 ^ K + 409600 * 2 ^ E * codeOffset (K + 1) := by
  have h := two_pow_mul_prefix hx K E
  rw [concreteParams_θ, ← mul_lt_mul_iff_right₀ (show (0 : ℝ) < 409600 * 2 ^ K by positivity),
    ← Nat.cast_lt (α := ℝ)]
  push_cast [codeOffset] at h ⊢
  constructor <;> intro h' <;> linarith

/-! ### The start test as a procedure -/

/-- One place of the start test: the codes of the entry and rank digits (local registers `1` and
`2`) are added to the numbers in local registers `4` and `5` by Horner's rule modulo `m`. -/
private def startStep (m : ℕ) : Stmt :=
  .seq (.assign 4 (.mod (.add (.mul (.const 2) (.reg 4)) (.reg 1)) (.const m)))
    (.assign 5 (.mod (.add (.mul (.const 2) (.reg 5)) (.reg 2)) (.const m)))

/-- The decision of the start test: local register `0`, which holds `0`, becomes `1` exactly when
`c₁ < a * u` and `b * v < c₂` for the numbers `u` and `v` in local registers `4` and `5`. -/
private def startDecide (a b c₁ c₂ : ℕ) : Stmt :=
  .ite (.const c₁) (.mul (.const a) (.reg 4))
    (.ite (.mul (.const b) (.reg 5)) (.const c₂) (.assign 0 (.const 1)) .skip) .skip

/-- The scan of the start test, with the port in local register `6`: save the place and port
registers, put the port in the port register, scan the places `0, …, K` of the entry and rank
digit procedures, restore the registers and apply the thresholds of the exposure test, scaled by
`2 ^ E`, to the numbers of the codes. -/
private def startScan (pl entry rank port K E : ℕ) : Stmt :=
  .seq (.load 7 pl) <| .seq (.load 8 port) <| .seq (.store port (.reg 6)) <|
  .seq (.store pl (.const 0)) <| .seq (.assign 3 (.const (K + 1))) <|
  .seq (scanLoop pl entry rank (startStep (2 ^ (K + 5)))) <|
  .seq (.store pl (.reg 7)) <| .seq (.store port (.reg 8)) <|
  startDecide (16384 * 2 ^ E) (409600 * 2 ^ E) (3 * 2 ^ K + 16384 * 2 ^ E * (6 * (2 ^ (K + 1) - 1)))
    (2 ^ K + 409600 * 2 ^ E * (6 * (2 ^ (K + 1) - 1)))

/-- **The start test by port, as a procedure.** Called with a port `i`, it asks the source test
`src`, compares `i` with `bound`, and scans the entry operand of `i` and the final rank at the
cursor, both through the place `K`, with the thresholds of the exposure test scaled by `2 ^ E`.
It holds the port, two numbers below `2 ^ (K + 5)` and the saved place and port registers; the
endpoint of `i` is never a value of the procedure. -/
def startTestBody (src entry rank pl port bound K E : ℕ) : Stmt :=
  .seq (.assign 6 (.reg 0)) <| .seq (.assign 0 (.const 0)) <| .seq (.call 3 src []) <|
  .ite (.reg 3) (.const 1) .skip <|
  .ite (.reg 6) (.const bound) (startScan pl entry rank port K E) .skip

/-- The modulus `2 ^ (K + 5)` of the scan exceeds the bound `12 * 2 ^ (K + 1)` of the Horner
values (`codeHorner_add_le`). -/
private theorem twelve_mul_lt (K : ℕ) : 12 * 2 ^ (K + 1) < 2 ^ (K + 5) := by
  have := Nat.two_pow_pos K
  simp only [pow_succ]
  omega

/-- The state of the scan: Horner's rule modulo `m` on the first two registers. -/
private def startFold (m : ℕ) (_ c₁ c₂ : ℕ) (st : List ℕ) : List ℕ :=
  let st' := write st 0 ((2 * st.getD 0 0 + c₁) % m)
  write st' 1 ((2 * st'.getD 1 0 + c₂) % m)

private theorem scanFold_startFold (m : ℕ) (x y : ℕ → ℤ) (t : List ℕ) (n : ℕ) :
    scanFold (startFold m) (fun t => code (x t)) (fun t => code (y t)) 0 n (0 :: 0 :: t) =
      codeHorner x n % m :: codeHorner y n % m :: t := by
  induction n with
  | zero => simp [scanFold, codeHorner]
  | succ n ih =>
    rw [scanFold_succ', ih, zero_add]
    simp only [startFold, write, List.getD_cons_zero, List.getD_cons_succ, List.tail_cons,
      List.headD_cons, codeHorner_succ_mod]

section Proc

attribute [local simp] List.getD_cons_zero List.getD_cons_succ

variable {Q : WithCalls} {w : List Bool} {W G : ℕ}

/-- The decision of the start test ends with the indicator of both thresholds in local
register `0`. -/
private theorem startDecide_runs {a b c₁ c₂ r₁ r₂ r₃ u v n : ℕ} {g t : List ℕ}
    (h₀ : Fits W G (g, 0 :: r₁ :: r₂ :: r₃ :: u :: v :: t))
    (h₁ : Fits W G (g, 1 :: r₁ :: r₂ :: r₃ :: u :: v :: t)) :
    Q.Runs w W G (startDecide a b c₁ c₂) (g, 0 :: r₁ :: r₂ :: r₃ :: u :: v :: t) n
      (g, (if c₁ < a * u ∧ b * v < c₂ then 1 else 0) :: r₁ :: r₂ :: r₃ :: u :: v :: t) := by
  by_cases hu : c₁ < a * u
  · by_cases hv : b * v < c₂
    · exact runs_of_end_eq (.ite_lt (by simpa [Expr.eval]) (.ite_lt (by simpa [Expr.eval])
        (runs_assign_eq h₀ h₁ rfl))) (by simp [hu, hv])
    · exact runs_of_end_eq (.ite_lt (by simpa [Expr.eval]) (.ite_ge (by simpa [Expr.eval] using hv)
        (.skip h₀))) (by simp [hv])
  · exact runs_of_end_eq (.ite_ge (by simpa [Expr.eval] using hu) (.skip h₀)) (by simp [hu])

/-- **The loop of the start test.** On the digits of the signed streams `x g₁` and `y g₁`, the scan
of the places `0, …, K` with the step `startStep` ends with the numbers of the codes of both
prefixes (Horner's rule) in local registers `4` and `5`. The countdown in local register `3` is
consumed, from `K + 1` to `0`, and the registers `t` after them are kept. -/
private theorem startLoop_runs {entry rank pl K J D b s nA : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} (he : DigitProc Q w W G pl entry Ok x J D b)
    (hr : DigitProc Q w W G pl rank Ok y J D b) (hD : 2 ≤ D) (hKJ : K + 1 ≤ J) {g₁ t : List ℕ}
    (hOk : Ok g₁) (hx : IsSignedStream (x g₁)) (hy : IsSignedStream (y g₁)) (hs : K + 5 ≤ s)
    (ht : Small 3 s t) (hW : 9 * (2 * s + 1) ≤ W)
    (hnS : D * (K + 1) + b + 5 * (2 * s + 1) + 13 ≤ nA) :
    Q.Runs w W G (scanLoop pl entry rank (startStep (2 ^ (K + 5))))
      (write g₁ pl 0, 0 :: 0 :: 0 :: (K + 1) :: 0 :: 0 :: t) nA
      (write g₁ pl (K + 1), 0 :: 0 :: 0 :: 0 :: codeHorner (x g₁) (K + 1) ::
        codeHorner (y g₁) (K + 1) :: t) := by
  have hm : 2 ^ (K + 5) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have h12 := twelve_mul_lt K
  have h1 := Nat.one_le_two_pow (n := K + 1)
  have hK := Nat.lt_two_pow_self (n := K + 1)
  have hv {v : ℕ} : v % 2 ^ (K + 5) < 2 ^ s := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le hm
  have hsm {a c₁ c₂ r : ℕ} {st : List ℕ} (h : Small 5 s st) (ha : a ≤ K + 1) (h₁ : c₁ ≤ 12)
      (h₂ : c₂ ≤ 12) (hr : r ≤ K + 1) : Small 9 s (a :: c₁ :: c₂ :: r :: st) :=
    ⟨Nat.add_le_add_right h.1 4, by
      simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, h.2⟩⟩
  have hscan := scanLoop_runs (Inv := Small 5 s) (f := startFold (2 ^ (K + 5)))
    (step := startStep (2 ^ (K + 5)))
    (Ws := 5 * (2 * s + 1)) (N := nA) (n := K + 1) (he.le hKJ) (hr.le hKJ) hD hOk hx hy
    (fun _ _ _ _ _ h ha h₁ h₂ hr' => (hsm h ha h₁ h₂ hr').width_le.trans hW)
    (fun _ h => h.width_le)
    (fun _ _ _ _ _ _ h => (h.write (i := 0) (by norm_num) hv).write (i := 1) (by norm_num) hv)
    (fun j c₁ c₂ r st n hj h h₁ h₂ hr' => by
      have hf {l : List ℕ} (hl : Small 9 s l) : Fits W G (write g₁ pl j, l) :=
        fits_of_small hW (he.width_write_le hOk (by omega)) hl
      have h₀ := hsm h (Nat.zero_le _) h₁ h₂ hr'
      exact .seq (.assign (hf h₀) (hf (h₀.write (i := 4) (by norm_num) hv)))
        (.assign (hf (h₀.write (i := 4) (by norm_num) hv)) (hf ((h₀.write (i := 4) (by norm_num)
          hv).write (i := 5) (by norm_num) hv)))) (j := 0) (st := 0 :: 0 :: t) (by omega)
    ⟨Nat.add_le_add_right ht.1 2, by
      simp only [List.forall_mem_cons]; exact ⟨Nat.two_pow_pos s, Nat.two_pow_pos s, ht.2⟩⟩
    (by rwa [zero_add])
  rw [scanFold_startFold,
    Nat.mod_eq_of_lt (((Nat.le_add_right _ _).trans (codeHorner_add_le hx _)).trans_lt h12),
    Nat.mod_eq_of_lt (((Nat.le_add_right _ _).trans (codeHorner_add_le hy _)).trans_lt h12)]
    at hscan
  simpa using hscan

/-- **The start test procedure.** Let `entry` and `rank` answer the digits of the signed streams
`x` and `y` (`Turing.CounterProgram.WithCalls.Digits.DigitProc`) at the global registers `g` with
the port `i` in the register `port`, and let `src` return the bit `xb ≤ 1` and keep the global
registers. Then the start test, called with `i`, returns `1` exactly when `xb = 1`, `i < bound`,
and the prefixes of `x` and `y` through the place `K`, scaled by `2 ^ E`, pass the thresholds of
the exposure test; it restores the global registers. Its frame has nine local registers below
`2 ^ s`. Its budget covers the source test plus its frame (`hnX`) and, when the scan is reached,
the scan `D * (K + 1) + b + 5 * (2 * s + 1) + 13`. The rejections need only the source test, the
port and the returned bit below `2 ^ s`; the premises of the scan (`hscan`), from the digit
procedures, `2 ≤ D`, `K + 1 ≤ J` and `K + 5 ≤ s` to the place and port registers, are needed
only when the source bit is `1` and `i < bound`. -/
theorem startTest_triple {src entry rank pl port bound K E J D b : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} {g : List ℕ} {i xb nX nA s : ℕ} (hxb : xb ≤ 1)
    (hsrc : Q.Triple w W G nX (· = (g, [])) (Q.body src)
      fun z => z.1 = g ∧ z.2.getD 0 0 = xb)
    (hxs : xb < 2 ^ s) (hi : i < 2 ^ s) (hW : 9 * (2 * s + 1) ≤ W)
    (hnX : width [0, 0, 0, 0, 0, 0, i] + 1 + nX ≤ nA)
    (hscan : xb = 1 → i < bound → DigitProc Q w W G pl entry Ok x J D b ∧
      DigitProc Q w W G pl rank Ok y J D b ∧ 2 ≤ D ∧ K + 1 ≤ J ∧ pl ≠ port ∧ K + 5 ≤ s ∧
      pl < g.length ∧ port < g.length ∧ Ok (write g port i) ∧
      IsSignedStream (x (write g port i)) ∧ IsSignedStream (y (write g port i)) ∧
      g.getD pl 0 < 2 ^ s ∧ g.getD port 0 < 2 ^ s ∧ width (write g port i) ≤ G ∧
      D * (K + 1) + b + 5 * (2 * s + 1) + 13 ≤ nA) :
    Q.Triple w W G nA (· = (g, [i])) (startTestBody src entry rank pl port bound K E) fun z =>
      z.1 = g ∧ z.2.getD 0 0 = if xb = 1 ∧ i < bound ∧
        3 * 2 ^ K + 16384 * 2 ^ E * (6 * (2 ^ (K + 1) - 1)) <
          16384 * 2 ^ E * codeHorner (x (write g port i)) (K + 1) ∧
        409600 * 2 ^ E * codeHorner (y (write g port i)) (K + 1) <
          2 ^ K + 409600 * 2 ^ E * (6 * (2 ^ (K + 1) - 1)) then 1 else 0 := by
  rintro _ rfl
  obtain ⟨⟨g₂, r₂⟩, hr₂, hg₂, hv₂⟩ := hsrc _ rfl
  simp only at hg₂ hv₂
  subst g₂
  have hg : width g ≤ G := hr₂.fits_start.1
  have hf {g' : List ℕ} (hg' : width g' ≤ G) {r : List ℕ} (hl : r.length ≤ 9)
      (hr : ∀ v ∈ r, v < 2 ^ s) : Fits W G (g', r) := fits_of_small hW hg' ⟨hl, hr⟩
  have hA : Q.Runs w W G (.assign 6 (.reg 0)) (g, [i]) nA (g, [i, 0, 0, 0, 0, 0, i]) :=
    runs_assign_eq (hf hg (by simp) (by bound_entries)) (hf hg (by simp) (by bound_entries)) rfl
  have hB : Q.Runs w W G (.assign 0 (.const 0)) (g, [i, 0, 0, 0, 0, 0, i]) nA
      (g, [0, 0, 0, 0, 0, 0, i]) :=
    runs_assign_eq (hf hg (by simp) (by bound_entries)) (hf hg (by simp) (by bound_entries)) rfl
  have hC : Q.Runs w W G (.call 3 src []) (g, [0, 0, 0, 0, 0, 0, i]) nA
      (g, [0, 0, 0, xb, 0, 0, i]) :=
    runs_of_end_eq (.call (hf hg (by simp) (by bound_entries)) hr₂ (by
      rw [hv₂]; exact hf (r := [0, 0, 0, xb, 0, 0, i]) hg (by simp) (by bound_entries)) hnX)
      (by rw [hv₂]; rfl)
  unfold startTestBody
  rcases Nat.lt_or_ge xb 1 with h0 | h1
  · obtain rfl : xb = 0 := by omega
    exact ⟨_, .seq hA (.seq hB (.seq hC (.ite_lt (by simp [Expr.eval])
      (.skip (hf hg (by simp) (by bound_entries)))))), rfl, by simp⟩
  obtain rfl : xb = 1 := by omega
  rcases Nat.lt_or_ge i bound with hb | hb
  swap
  · exact ⟨_, .seq hA (.seq hB (.seq hC (.ite_ge (by simp [Expr.eval]) (.ite_ge
      (by simpa [Expr.eval] using hb) (.skip (hf hg (by simp) (by bound_entries))))))), rfl,
      by simp [Nat.not_lt.mpr hb]⟩
  obtain ⟨he, hr, hD, hKJ, hpp, hs, hpl, hport, hOk, hx, hy, hp₀, ho₀, hg₁, hnS⟩ := hscan rfl hb
  have hm := (twelve_mul_lt K).trans_le (Nat.pow_le_pow_right (by norm_num) hs)
  have hK := Nat.lt_two_pow_self (n := K + 1)
  have hHe := codeHorner_add_le hx (K + 1)
  have hHr := codeHorner_add_le hy (K + 1)
  have hback₁ : write (write (write g port i) pl (K + 1)) pl (g.getD pl 0) = write g port i := by
    rw [write_write, ← getD_write_ne (r := g) (v := i) hpp,
      write_getD_self (by rw [length_write_of_lt hport]; exact hpl)]
  have hback : write (write g port i) port (g.getD port 0) = g := by
    rw [write_write, write_getD_self hport]
  refine ⟨_, .seq hA (.seq hB (.seq hC (.ite_ge (by simp [Expr.eval]) (.ite_lt
    (by simpa [Expr.eval] using hb) (.seq (.load ?_ ?_) (.seq (.load ?_ ?_) (.seq (.store ?_ ?_)
    (.seq (.store ?_ ?_) (.seq (.assign ?_ ?_) (.seq (runs_of_start_eq (startLoop_runs he hr hD
      hKJ hOk hx hy hs (t := [i, g.getD pl 0, g.getD port 0]) ⟨by simp, by bound_entries⟩ hW
      hnS) ?_)
    (.seq (.store ?_ ?_) (.seq (.store ?_ ?_) (startDecide_runs ?_ ?_))))))))))))), ?_, ?_⟩
  all_goals try simp only [write, Expr.eval, List.headD_cons, List.tail_cons, List.tail_nil,
    List.getD_cons_zero, List.getD_cons_succ, hback₁, hback]
  all_goals first
    | refine hf hg (by simp) ?_
    | refine hf hg₁ (by simp) ?_
    | refine hf (he.width_write_le hOk (by omega)) (by simp) ?_
    | simp [hb]
  all_goals simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  all_goals and_intros <;> first | assumption | omega

open Classical in
/-- **The start test of the capped descent, as a procedure.** Let `de` and `dr` be the entry
operand and final rank procedures of W8 (`EntryOperandProc`, `FinalRankProc`), and let `src`
return the source test of the root row at the cursor `x`. When the cursor is a source and the port
`i` is in range, let the scan premises hold (the procedures `de` and `dr`, `2 ≤ D`,
`precision + 1 ≤ J`, `pl ≠ A.port`, `precision + 5 ≤ s`) and let the global registers `g` with
`i` in the port argument register store the call of the root row at port `i`
(`A.call … = root.call i`) and the cursor `x`. Then `startTestBody`, called with `i`, returns the
start test `capAdmits root x i` of the tour of the capped move, and restores the global
registers. The procedure holds no endpoint: the entry at the endpoint of `i` is read by ordinal
at `x`. Its frame has nine local registers below `2 ^ s`; the rejections need only the source
test, the port and the returned bit below `2 ^ s`. Its budget covers the source test plus its
frame and, on the scan branch,
`D * (precision + 1) + (α * M + c₀) + 5 * (2 * s + 1) + 13` at the budget `M` of the root row. -/
theorem startTest_capAdmits {Q : WithCalls} {w : List Bool} {W G pl de dr src : ℕ}
    {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx} {read : DescriptorRead concreteParams.m}
    {p : EstimatorParams} {J D α c₀ N ζBits ηBits c margin precision : ℕ}
    {g : List ℕ} (root : DescentRow P) {x i nX nA s : ℕ}
    (hsrc : Q.Triple w W G nX (· = (g, [])) (Q.body src) fun z => z.1 = g ∧
      z.2.getD 0 0 = (decide (root.task.frame.X (copyBase P concreteParams) root.env
        (x : ZMod P))).toNat)
    (hxs : (decide (root.task.frame.X (copyBase P concreteParams) root.env
      (x : ZMod P))).toNat < 2 ^ s) (hi : i < 2 ^ s) (hW : 9 * (2 * s + 1) ≤ W)
    (hnX : width [0, 0, 0, 0, 0, 0, i] + 1 + nX ≤ nA)
    (hscan : root.task.frame.X (copyBase P concreteParams) root.env (x : ZMod P) →
      i < min N (compatibleCapacity concreteParams.K 1 0) →
      EntryOperandProc P Q w W G pl de Ok Y A read p J D α c₀ N ζBits ηBits c margin ∧
      FinalRankProc P Q w W G pl dr Ok Y A read p J D α c₀ N ζBits ηBits c margin ∧
      2 ≤ D ∧ precision + 1 ≤ J ∧ pl ≠ A.port ∧ precision + 5 ≤ s ∧ pl < g.length ∧
      A.port < g.length ∧ Ok (write g A.port i) ∧
      A.call concreteParams.m Y (write g A.port i) = root.call i ∧
      Y.curAt (write g A.port i) = (x : ZMod P).val ∧ g.getD pl 0 < 2 ^ s ∧
      g.getD A.port 0 < 2 ^ s ∧ width (write g A.port i) ≤ G ∧
      D * (precision + 1) + (α * root.budget + c₀) + 5 * (2 * s + 1) + 13 ≤ nA) :
    Q.Triple w W G nA (· = (g, [i]))
      (startTestBody src de dr pl A.port (min N (compatibleCapacity concreteParams.K 1 0))
        precision (c + 4 + margin + 3)) fun z =>
      z.1 = g ∧ z.2.getD 0 0 =
        (capAdmits read p N ζBits ηBits c margin precision root x i).toNat := by
  have hM {g' : List ℕ} (hcall : A.call concreteParams.m Y g' = root.call i) :
      g'.getD A.budget 0 = root.budget := by
    have := congrArg RowCallData.clock hcall
    simpa [RowArgIdx.call, RowCall.ofArgs, DescentRow.call] using this
  refine (startTest_triple (Ok := fun g => Ok g ∧ g.getD A.budget 0 = root.budget) (J := J)
    (D := D) (b := α * root.budget + c₀)
    (x := fun g t => (entryOperandRead P read p N ζBits ηBits c margin
      (A.call concreteParams.m Y g) (Y.curAt g) t).val)
    (y := fun g t => (finalRankRead P read p N ζBits ηBits c margin
      (A.call concreteParams.m Y g) (Y.curAt g) t).val)
    (Bool.toNat_le _) hsrc hxs hi hW hnX fun hX hb => ?_).conseq
    (fun _ h => h) fun z ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩
  · obtain ⟨he, hr, hD, hKJ, hpp, hs, hpl, hport, hOk, hcall, -, hp₀, ho₀, hg₁, hnS⟩ :=
      hscan (by simpa using hX) hb
    exact ⟨he root.budget, hr root.budget, hD, hKJ, hpp, hs, hpl, hport, ⟨hOk, hM hcall⟩,
      isSignedStream_val _, isSignedStream_val _, hp₀, ho₀, hg₁, hnS⟩
  rw [h₂, capAdmits_eq_read]
  by_cases hX : root.task.frame.X (copyBase P concreteParams) root.env (x : ZMod P)
  · by_cases hb : i < min N (compatibleCapacity concreteParams.K 1 0)
    · obtain ⟨-, -, -, -, -, -, -, -, -, hcall, hcur, -⟩ := hscan hX hb
      rw [lt_min_iff] at hb
      rw [hcall, hcur]
      simp only [CorrectionAdmits, entry_admits_iff (isSignedStream_val _),
        rank_admits_iff (isSignedStream_val _)]
      simp [hX, hb.1, hb.2, Bool.toNat, Bool.decide_and]
    · rw [lt_min_iff, not_and_or] at hb
      rcases hb with hb | hb <;> simp [hX, hb]
  · simp [hX]

end Proc

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
