/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTriple
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Elementary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Digit procedures of counter programs with calls

A *digit procedure* answers the digits of a signed-digit stream
(`Cslib.SignedDigitStream.IsSignedStream`) one at a time: started with the requested place in a
global register, the *place register*, it returns the code `d + 6 ∈ [0, 12]` of the digit `d` at
that place and leaves the global registers as it found them
(`Turing.CounterProgram.WithCalls.Digits.DigitProc`). Its budget is `D * place + b`: the term
`D * place` pays for the registers that wait while it asks digits of its operands at larger
places, the constant `b` for everything else.

The procedures of stream arithmetic call the digit procedures of their operands at a bounded
lookahead and keep only constant-size state in their frames. Their common shape is a *scan*
(`Turing.CounterProgram.WithCalls.Digits.scanLoop`): it moves the place register over a range of
places, asks the digits of two operands at each place and updates a state of fixed size by a
statement without calls. The number of places that remain is the only frame register that grows
with the place; its width is paid by the term `D * place`, since the place register is that much
lower than the end of the range (`Turing.CounterProgram.WithCalls.Digits.scanLoop_runs`).

Procedures are given as functions of the numbers of the procedures they call and of the place
register, so they can be placed in any program: a theorem about a procedure assumes the bodies
at its own numbers and the digit procedures at the numbers it calls.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.code`: the code of a signed digit.
* `Turing.CounterProgram.WithCalls.Digits.DigitProc`: a procedure answers the digits of a stream.
* `Turing.CounterProgram.WithCalls.Digits.scanLoop`,
  `Turing.CounterProgram.WithCalls.Digits.scanFold`: the scan over a range of places, and the
  state that it computes.
* `Turing.CounterProgram.WithCalls.Digits.windowVal`,
  `Turing.CounterProgram.WithCalls.Digits.decodeCode`: the digits of a window as an integer, and
  the code of a digit decoded from residues modulo `16`.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.DigitProc.runs_call`: a call of a digit procedure, and
  `Turing.CounterProgram.WithCalls.Digits.DigitProc.width_write_le`: the global registers of a
  digit request fit.
* `Turing.CounterProgram.WithCalls.Digits.DigitProc.of_holdsAt`,
  `Turing.CounterProgram.WithCalls.Digits.DigitProc.holdsAt`: digit procedures and procedure
  specifications (`Turing.CounterProgram.WithCalls.Spec`).
* `Turing.CounterProgram.WithCalls.Digits.scanLoop_runs`: the run of a scan and its budget.
* `Turing.CounterProgram.WithCalls.Digits.intPrefix_emod_eq_windowVal_emod`: modulo `2 ^ m`, a
  prefix depends only on a window of `m` digits. The window `windowVal` is the Horner form of
  `Cslib.SignedDigitStream.windowPrefix`
  (`Turing.CounterProgram.WithCalls.Digits.windowVal_succ_eq_windowPrefix`).
* `Turing.CounterProgram.WithCalls.Digits.code_diffDigit`: decoding a difference digit from
  residues modulo `16`.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

/-! ### Codes of digits and registers -/

/-- The code `d + 6` of a signed digit `d`, in `[0, 12]`. -/
@[expose] def code (d : ℤ) : ℕ := (d + 6).toNat

theorem code_le {d : ℤ} (hd : IsSignedDigit d) : code d ≤ 12 := by
  have := isSignedDigit_iff_le.1 hd
  simp only [code]
  omega

/-- A code fits a register of `s` bits for `16 ≤ 2 ^ s`. -/
theorem code_lt_two_pow {d : ℤ} (hd : IsSignedDigit d) {s : ℕ} (hs : 16 ≤ 2 ^ s) :
    code d < 2 ^ s := by
  have := code_le hd
  omega

theorem code_cast {d : ℤ} (hd : IsSignedDigit d) : (code d : ℤ) = d + 6 := by
  have := isSignedDigit_iff_le.1 hd
  simp only [code]
  omega

/-! ### Digit procedures -/

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- `DigitProc P w W G pl d Ok x J D b`: procedure `d` answers the digits of the streams `x g`
at the places up to `J`. For global registers `g` with `Ok g` and a place `j ≤ J`, started with
the global registers `g` with `j` in the place register `pl` and no arguments, it returns
`code (x g j)` and ends with the same global registers, within the budget `D * j + b`. -/
@[expose] def DigitProc (P : WithCalls) (w : List Bool) (W G pl d : ℕ) (Ok : List ℕ → Prop)
    (x : List ℕ → ℕ → ℤ) (J D b : ℕ) : Prop :=
  ∀ g, Ok g → ∀ j ≤ J, P.Triple w W G (D * j + b) (· = (write g pl j, [])) (P.body d)
    fun y => y.1 = write g pl j ∧ y.2.getD 0 0 = code (x g j)

namespace DigitProc

variable {pl d J D b : ℕ} {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ}

/-- The global registers of a digit request fit: a digit procedure runs from them. -/
theorem width_write_le (h : DigitProc P w W G pl d Ok x J D b) {g : List ℕ} (hg : Ok g) {j : ℕ}
    (hj : j ≤ J) : width (write g pl j) ≤ G :=
  let ⟨_, hr, _⟩ := h g hg j hj _ rfl
  hr.fits_start.1

/-- A call of a digit procedure stores the code of the digit at the current place. -/
theorem runs_call (h : DigitProc P w W G pl d Ok x J D b) {g r : List ℕ} (hg : Ok g) {j i n : ℕ}
    (hj : j ≤ J) (hr : width r ≤ W) (hr' : width (write r i (code (x g j))) ≤ W)
    (hn : width r + 1 + (D * j + b) ≤ n) :
    P.Runs w W G (.call i d []) (write g pl j, r) n (write g pl j, write r i (code (x g j))) := by
  have hG := h.width_write_le hg hj
  obtain ⟨⟨g', r'⟩, hrun, hg', hv⟩ := h g hg j hj _ rfl
  dsimp only at hg' hv
  subst hg'
  rw [← hv]
  exact .call ⟨hG, hr⟩ hrun (hv ▸ ⟨hG, hr'⟩) hn

/-- A larger budget. -/
theorem mono {b' : ℕ} (h : DigitProc P w W G pl d Ok x J D b) (hb : b ≤ b') :
    DigitProc P w W G pl d Ok x J D b' := fun g hg j hj =>
  (h g hg j hj).mono (by omega)

/-- Fewer places. -/
theorem le {J' : ℕ} (h : DigitProc P w W G pl d Ok x J D b) (hJ : J' ≤ J) :
    DigitProc P w W G pl d Ok x J' D b := fun g hg j hj =>
  h g hg j (hj.trans hJ)

/-- **From specifications**: a procedure that meets a specification
(`Turing.CounterProgram.WithCalls.Spec.HoldsAt`) at the starts of digit requests, whose
precondition holds there, whose budget is at most `D * j + b` and whose postcondition gives the
digit and the global registers back, answers the digits. -/
theorem of_holdsAt {S : Spec} (hS : ∀ g, Ok g → ∀ j ≤ J, S.HoldsAt P w W G d (write g pl j) [])
    (hpre : ∀ g, Ok g → ∀ j ≤ J, S.pre d (write g pl j) [])
    (hneed : ∀ g, Ok g → ∀ j ≤ J, S.need d (write g pl j) [] ≤ D * j + b)
    (hpost : ∀ g, Ok g → ∀ j ≤ J, ∀ g' v, S.post d (write g pl j) [] g' v →
      g' = write g pl j ∧ v = code (x g j)) :
    DigitProc P w W G pl d Ok x J D b := fun g hg j hj =>
  ((hS g hg j hj (hpre g hg j hj)).mono (hneed g hg j hj)).conseq (fun _ h => h)
    fun _ hy => hpost g hg j hj _ _ hy

/-- **To specifications**: a digit procedure meets every specification whose precondition
admits only digit requests, with a budget of at least `D * j + b` and a postcondition that the
digit and the restored global registers satisfy. -/
theorem holdsAt (h : DigitProc P w W G pl d Ok x J D b) {S : Spec}
    (hpre : ∀ g' args, S.pre d g' args → ∃ g j, Ok g ∧ j ≤ J ∧ g' = write g pl j ∧ args = [] ∧
      D * j + b ≤ S.need d g' args ∧ S.post d g' args g' (code (x g j)))
    (g' args : List ℕ) : S.HoldsAt P w W G d g' args := by
  intro hp
  obtain ⟨g, j, hg, hj, rfl, rfl, hn, hq⟩ := hpre _ _ hp
  refine ((h g hg j hj).mono hn).conseq (fun _ h => h) ?_
  rintro ⟨g'', r⟩ ⟨rfl, hv⟩
  dsimp only at hv ⊢
  rwa [hv]

end DigitProc

/-! ### Scans -/

theorem runs_of_start_eq {s : Stmt} {x x' y : List ℕ × List ℕ} {n : ℕ}
    (h : P.Runs w W G s x n y) (hx : x' = x) : P.Runs w W G s x' n y :=
  hx ▸ h

theorem runs_of_end_eq {s : Stmt} {x y y' : List ℕ × List ℕ} {n : ℕ}
    (h : P.Runs w W G s x n y) (hy : y = y') : P.Runs w W G s x n y' :=
  hy ▸ h

/-- An assignment to an explicit end state. -/
theorem runs_assign_eq {i : ℕ} {e : Expr} {g r r' : List ℕ} {n : ℕ} (h₁ : Fits W G (g, r))
    (h₂ : Fits W G (g, r')) (h : write r i (e.eval r) = r') :
    P.Runs w W G (.assign i e) (g, r) n (g, r') := h ▸ .assign h₁ (h ▸ h₂)

/-- A load to an explicit end state. -/
theorem runs_load_eq {i j : ℕ} {g r r' : List ℕ} {n : ℕ} (h₁ : Fits W G (g, r))
    (h₂ : Fits W G (g, r')) (h : write r i (g.getD j 0) = r') :
    P.Runs w W G (.load i j) (g, r) n (g, r') := h ▸ .load h₁ (h ▸ h₂)

/-- A store to an explicit end state. -/
theorem runs_store_eq {j : ℕ} {e : Expr} {g g' r : List ℕ} {n : ℕ} (h₁ : Fits W G (g, r))
    (h₂ : Fits W G (g', r)) (h : write g j (e.eval r) = g') :
    P.Runs w W G (.store j e) (g, r) n (g', r) := h ▸ .store h₁ (h ▸ h₂)

/-- One step of a scan: ask the digits of `d₁` and `d₂` at the place into local registers `1` and
`2`, run `step`, move the place register `pl` up by one and count down local register `3`. -/
@[expose] def scanStep (pl d₁ d₂ : ℕ) (step : Stmt) : Stmt :=
  .seq (.call 1 d₁ []) <| .seq (.call 2 d₂ []) <| .seq step <| .seq (.load 0 pl) <|
  .seq (.store pl (.add (.reg 0) (.const 1))) <| .seq (.assign 0 (.const 0)) <|
  .seq (.assign 1 (.const 0)) <| .seq (.assign 2 (.const 0))
    (.assign 3 (.sub (.reg 3) (.const 1)))

/-- **A scan**: repeat `scanStep` while local register `3`, the number of places that remain, is
positive. The local registers from `4` on hold the state. -/
@[expose] def scanLoop (pl d₁ d₂ : ℕ) (step : Stmt) : Stmt :=
  .loop (.const 0) (.reg 3) (scanStep pl d₁ d₂ step)

/-- The state after a scan over `n` places from the place `j`, where the step takes the codes
`e₁ i`, `e₂ i` at the place `i` and the state `st` to `f i (e₁ i) (e₂ i) st`. -/
@[expose] def scanFold (f : ℕ → ℕ → ℕ → List ℕ → List ℕ) (e₁ e₂ : ℕ → ℕ) :
    ℕ → ℕ → List ℕ → List ℕ
  | _, 0, st => st
  | j, n + 1, st => scanFold f e₁ e₂ (j + 1) n (f j (e₁ j) (e₂ j) st)

theorem scanFold_inv {f : ℕ → ℕ → ℕ → List ℕ → List ℕ} {e₁ e₂ : ℕ → ℕ} {Inv : List ℕ → Prop}
    (hInv : ∀ i c₁ c₂ st, c₁ ≤ 12 → c₂ ≤ 12 → Inv st → Inv (f i c₁ c₂ st))
    (he₁ : ∀ i, e₁ i ≤ 12) (he₂ : ∀ i, e₂ i ≤ 12) {st : List ℕ} (hst : Inv st) :
    ∀ j n, Inv (scanFold f e₁ e₂ j n st) := by
  intro j n
  induction n generalizing j st with
  | zero => exact hst
  | succ n ih => exact ih (hInv _ _ _ _ (he₁ j) (he₂ j) hst) _

theorem scanFold_succ' (f : ℕ → ℕ → ℕ → List ℕ → List ℕ) (e₁ e₂ : ℕ → ℕ) (j n : ℕ)
    (st : List ℕ) : scanFold f e₁ e₂ j (n + 1) st =
      f (j + n) (e₁ (j + n)) (e₂ (j + n)) (scanFold f e₁ e₂ j n st) := by
  induction n generalizing j st with
  | zero => rfl
  | succ n ih => rw [scanFold, ih, scanFold, Nat.add_right_comm, Nat.add_assoc]

/-- **The run of a scan.** If the operands `d₁`, `d₂` answer the digits of `x`, `y` and the step
takes the state `st` with the codes `c₁`, `c₂` in local registers `1`, `2` at the place `i` to
`f i c₁ c₂ st`, then
the scan over `n` places from the place `j` ends at the place `j + n` with the state
`scanFold f _ _ j n st`. It needs the budget `D * (j + n) + b + Ws + 13`, where `Ws` bounds the
width of the state: the count of the remaining places is paid by `D` per place. -/
theorem scanLoop_runs {pl d₁ d₂ J D b Ws : ℕ} {step : Stmt}
    {f : ℕ → ℕ → ℕ → List ℕ → List ℕ}
    {Inv : List ℕ → Prop} {Ok : List ℕ → Prop} {x y : List ℕ → ℕ → ℤ}
    (hd₁ : DigitProc P w W G pl d₁ Ok x J D b) (hd₂ : DigitProc P w W G pl d₂ Ok y J D b)
    (hD : 2 ≤ D) {g : List ℕ} (hg : Ok g) (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g))
    (hW : ∀ a c₁ c₂ r st, Inv st → a ≤ J → c₁ ≤ 12 → c₂ ≤ 12 → r ≤ J →
      width (a :: c₁ :: c₂ :: r :: st) ≤ W)
    (hWs : ∀ st, Inv st → width st ≤ Ws)
    (hInv : ∀ i c₁ c₂ st, c₁ ≤ 12 → c₂ ≤ 12 → Inv st → Inv (f i c₁ c₂ st))
    (hstep : ∀ i c₁ c₂ r st n, i < J → Inv st → c₁ ≤ 12 → c₂ ≤ 12 → r ≤ J →
      P.Runs w W G step (write g pl i, 0 :: c₁ :: c₂ :: r :: st) n
        (write g pl i, 0 :: c₁ :: c₂ :: r :: f i c₁ c₂ st))
    {n N : ℕ} :
    ∀ {j : ℕ} {st : List ℕ}, j + n ≤ J → Inv st → D * (j + n) + b + Ws + 13 ≤ N →
    P.Runs w W G (scanLoop pl d₁ d₂ step) (write g pl j, 0 :: 0 :: 0 :: n :: st) N
      (write g pl (j + n), 0 :: 0 :: 0 :: 0 :: scanFold f (fun i => code (x g i))
        (fun i => code (y g i)) j n st) := by
  have hG : ∀ j ≤ J, width (write g pl j) ≤ G := fun j hj => hd₁.width_write_le hg hj
  induction n with
  | zero =>
    intro j st hj hst _
    exact .loop_ge ⟨hG j (by omega), hW 0 0 0 0 st hst (by omega) (by omega) (by omega) (by omega)⟩
      (by simp [Expr.eval])
  | succ n ih =>
    intro j st hj hst hN
    have hc₁ := code_le (hx j)
    have hc₂ := code_le (hy j)
    have hw₀ : width (0 :: 0 :: 0 :: (n + 1) :: st) ≤ 2 * (n + 1) + 4 + Ws := by
      have h₁ := MultiTapeTM.length_encNat_le_self (n + 1)
      have := hWs st hst
      simp only [encNat_apply] at h₁
      simp only [width_cons, encNat_apply, Nat.zero_bits, List.length_nil]
      omega
    have hDn : D * (j + (n + 1)) = D * j + D * (n + 1) := by ring
    have hDn' := Nat.mul_le_mul_right (n + 1) hD
    have hwn : width (0 :: 0 :: 0 :: (n + 1) :: st) + 1 + (D * j + b) ≤ N := by omega
    have hwn' : width (0 :: code (x g j) :: 0 :: (n + 1) :: st) + 1 + (D * j + b) ≤ N := by
      have h₁ := length_encNat_le_of_lt_two_pow (p := 4) (a := code (x g j)) (by omega)
      have h₂ := MultiTapeTM.length_encNat_le_self (n + 1)
      have := hWs st hst
      simp only [encNat_apply] at h₁ h₂
      simp only [width_cons, encNat_apply, Nat.zero_bits, List.length_nil]
      omega
    have h₁ := hd₁.runs_call (i := 1) (r := 0 :: 0 :: 0 :: (n + 1) :: st) hg (by omega)
      (hW _ _ _ _ _ hst (by omega) (by omega) (by omega) (by omega))
      (by simp only [write, List.headD, List.tail]
          exact hW _ _ _ _ _ hst (by omega) hc₁ (by omega) (by omega)) hwn
    have h₂ := hd₂.runs_call (i := 2) (r := 0 :: code (x g j) :: 0 :: (n + 1) :: st) hg
      (by omega) (hW _ _ _ _ _ hst (by omega) hc₁ (by omega) (by omega))
      (by simp only [write, List.headD, List.tail]
          exact hW _ _ _ _ _ hst (by omega) hc₁ hc₂ (by omega)) hwn'
    simp only [write, List.headD, List.tail] at h₁ h₂
    have hs := hstep j _ _ (n + 1) st N (by omega) hst hc₁ hc₂ (by omega)
    have hst' := hInv j _ _ st hc₁ hc₂ hst
    have hDn₁ : D * (j + 1 + n) = D * j + D * (n + 1) := by ring
    have hrest := ih (j := j + 1) (by omega) hst' (by omega)
    rw [show j + 1 + n = j + (n + 1) by omega] at hrest
    refine .loop_lt (by simp [Expr.eval]) (.seq h₁ (.seq h₂ (.seq hs (.seq (.load ?_ ?_)
      (.seq (.store ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
        (.assign ?_ ?_))))))))) (runs_of_start_eq hrest ?_)
    all_goals try simp only [write, List.headD, List.tail, Expr.eval, List.getD_cons_zero,
      List.getD_cons_succ, getD_write_self, write_write, Nat.add_sub_cancel]
    all_goals first
      | exact ⟨hG _ (by omega), hW _ _ _ _ _ hst' (by omega) hc₁ hc₂ (by omega)⟩
      | exact ⟨hG _ (by omega), hW _ _ _ _ _ hst' (by omega) (by omega) hc₂ (by omega)⟩
      | exact ⟨hG _ (by omega), hW _ _ _ _ _ hst' (by omega) (by omega) (by omega) (by omega)⟩

/-! ### Windows of prefixes and the decoding of a digit -/

/-- The integer `∑_{i < n} x (lo + i) * 2 ^ (n - 1 - i)` of the `n` digits from the place `lo`. -/
@[expose] def windowVal (x : ℕ → ℤ) (lo : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => 2 * windowVal x lo n + x (lo + n)

theorem windowVal_add (x : ℕ → ℤ) (lo n : ℕ) :
    windowVal x 0 (lo + n) = windowVal x 0 lo * 2 ^ n + windowVal x lo n := by
  induction n with
  | zero => simp [windowVal]
  | succ n ih =>
    rw [← Nat.add_assoc, windowVal, ih, windowVal, zero_add, pow_succ]
    ring

/-- `windowVal` is the Horner form of `Cslib.SignedDigitStream.windowPrefix`, as a scan computes
it place by place. -/
theorem windowVal_succ_eq_windowPrefix (x : ℕ → ℤ) (lo n : ℕ) :
    windowVal x lo (n + 1) = windowPrefix x lo (lo + n) := by
  induction n with
  | zero => simp [windowVal, windowPrefix]
  | succ n ih =>
    rw [windowVal, ih, windowPrefix, windowPrefix, ← Nat.add_assoc,
      Finset.sum_Ico_succ_top (show lo ≤ lo + n + 1 by omega)
        (fun j => x j * 2 ^ (lo + n + 1 - j)), Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [show lo + n + 1 - j = (lo + n - j) + 1 by omega, pow_succ]
    ring

theorem intPrefix_eq_windowVal (x : ℕ → ℤ) (K : ℕ) : intPrefix x K = windowVal x 0 (K + 1) := by
  rw [windowVal_succ_eq_windowPrefix, zero_add, intPrefix, windowPrefix, Finset.range_eq_Ico]

/-- Modulo `2 ^ m`, a prefix depends only on a window of at least `m` digits that ends at its
last place. -/
theorem intPrefix_emod_eq_windowVal_emod (x : ℕ → ℤ) {K lo n m : ℕ} (hK : lo + n = K + 1)
    (hn : lo = 0 ∨ m ≤ n) : intPrefix x K % 2 ^ m = windowVal x lo n % 2 ^ m := by
  rw [intPrefix_eq_windowVal, ← hK, windowVal_add]
  rcases hn with rfl | hn
  · simp [windowVal]
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, ← mul_assoc, mul_comm _ ((2 : ℤ) ^ m), mul_assoc, Int.mul_add_emod_self_left]

/-- The code of the digit `m₁ - 2 * m₀` modulo `16`, or of `m₁` at the place `t = 0`. -/
@[expose] def decodeCode (m₁ m₀ t : ℕ) : ℕ := ((m₁ + 32 - 2 * m₀ * (1 - (1 - t))) % 16 + 6) % 16

theorem decodeCode_lt (m₁ m₀ t : ℕ) : decodeCode m₁ m₀ t < 16 := Nat.mod_lt _ (by omega)

theorem decodeCode_congr {m₁ m₀ m₁' m₀' t : ℕ} (h₁ : m₁ = m₁') (h₀ : t ≠ 0 → m₀ = m₀') :
    decodeCode m₁ m₀ t = decodeCode m₁' m₀' t := by
  subst h₁
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [decodeCode]
  · rw [h₀ ht.ne']

/-- **Decoding a digit** from residues modulo `16` (`Cslib.SignedDigitStream.decodeDiffResidue`):
the code of a signed difference digit of `N` at the place `t` from `N t % 16` and
`N (t - 1) % 16`. -/
theorem code_diffDigit {N : ℕ → ℤ} {t : ℕ} (hd : IsSignedDigit (diffDigit N t)) :
    code (diffDigit N t) = decodeCode (N t % 16).toNat (N (t - 1) % 16).toNat t := by
  have := isSignedDigit_iff_le.1 hd
  cases t with
  | zero => simp only [diffDigit, decodeCode, code] at *; omega
  | succ t =>
    have h₁ : 1 - (1 - (t + 1)) = 1 := by omega
    simp only [diffDigit, decodeCode, code, Nat.add_sub_cancel, h₁, mul_one] at *
    omega

/-- The expression of `decodeCode` on local registers `1`, `2` and `0`. -/
@[expose] def decodeExpr : Expr :=
  .mod (.add (.mod (.sub (.add (.reg 1) (.const 32)) (.mul (.mul (.const 2) (.reg 2))
    (.sub (.const 1) (.sub (.const 1) (.reg 0))))) (.const 16)) (.const 6)) (.const 16)

@[simp] theorem eval_decodeExpr (t m₁ m₀ : ℕ) (r : List ℕ) :
    decodeExpr.eval (t :: m₁ :: m₀ :: r) = decodeCode m₁ m₀ t := rfl

/-- Local registers fit if there are at most `12` and they are at most `J + 1023`. -/
theorem fits_of_le {M J : ℕ} (hW : 12 * (2 * M + 1) ≤ W) (hM : J + 1024 ≤ 2 ^ M) {g r : List ℕ}
    (hg : width g ≤ G) (hl : r.length ≤ 12) (hr : ∀ v ∈ r, v ≤ J + 1023) : Fits W G (g, r) :=
  ⟨hg, (Small.width_le ⟨hl, fun v hv => by have := hr v hv; omega⟩).trans hW⟩

/-- Prove the bounds `∀ v ∈ r, …` on the registers of an explicit list by `omega`. -/
scoped macro (name := boundEntries) "bound_entries" : tactic =>
  `(tactic| (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, IsEmpty.forall_iff] <;> omega))

/-- `Room W G pl J g`: the global registers `g` with any place up to `J` in the place register and
at most `12` local registers of values at most `J + 1023` fit the widths `W` and `G`. -/
@[expose] def Room (W G pl J : ℕ) (g : List ℕ) : Prop :=
  ∀ j ≤ J, ∀ r : List ℕ, r.length ≤ 12 → (∀ v ∈ r, v ≤ J + 1023) → Fits W G (write g pl j, r)

theorem room_of_le {pl J M : ℕ} {g : List ℕ} (hW : 12 * (2 * M + 1) ≤ W) (hM : J + 1024 ≤ 2 ^ M)
    (hG : ∀ j ≤ J, width (write g pl j) ≤ G) : Room W G pl J g :=
  fun j hj _ hl hr => fits_of_le hW hM (hG j hj) hl hr

/-- Start a scan at the place `t` in the place register `pl` over the places
`t - back, …, t + ahead - 1`: move the place register to `t - back`, put the number of places in
local register `3` and zeros in the local registers up to `m + 4`. -/
@[expose] def scanInit (pl m back ahead : ℕ) : Stmt :=
  .seq (.assign (m + 4) (.const 0)) <| .seq (.load 0 pl) <|
  .seq (.assign 3 (.sub (.add (.reg 0) (.const ahead)) (.sub (.reg 0) (.const back)))) <|
  .seq (.store pl (.sub (.reg 0) (.const back))) (.assign 0 (.const 0))

theorem scanInit_runs {pl m back ahead J t n : ℕ} {g : List ℕ} (hR : Room W G pl J g)
    (ht : t + ahead ≤ J) (hm : m ≤ 7) :
    P.Runs w W G (scanInit pl m back ahead) (write g pl t, []) n
      (write g pl (t - back), 0 :: 0 :: 0 :: (t + ahead - (t - back)) :: write [] m 0) := by
  have h0 : ∀ v ∈ write [] m 0, v = 0 := forall_mem_write (by simp) rfl rfl
  have hl : (write [] m 0).length = m + 1 := by simp [length_write]
  have hb : ∀ a b c d : ℕ, a ≤ J → b ≤ J → c ≤ J → d ≤ J →
      Fits W G (write g pl (t - back), a :: b :: c :: d :: write [] m 0) ∧
      Fits W G (write g pl t, a :: b :: c :: d :: write [] m 0) := fun a b c d ha hb hc hd => by
    refine ⟨hR _ (by omega) _ (by simp [hl]; omega) ?_, hR _ (by omega) _ (by simp [hl]; omega) ?_⟩
    all_goals
      simp only [List.forall_mem_cons]
      exact ⟨by omega, by omega, by omega, by omega, fun v hv => by rw [h0 v hv]; omega⟩
  refine runs_of_end_eq (.seq (.assign (hR t (by omega) [] (by simp) (by simp)) ?_)
    (.seq (.load ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.store ?_ ?_) (.assign ?_ ?_))))) ?_
  all_goals simp only [write, List.headD, List.tail_nil, List.tail_cons, getD_write_self,
    Expr.eval, List.getD_cons_zero, write_write]
  all_goals first
    | exact (hb _ _ _ _ (by omega) (by omega) (by omega) (by omega)).1
    | exact (hb _ _ _ _ (by omega) (by omega) (by omega) (by omega)).2

/-- End a scan that started at the place `t` and ends at the place `t + ahead`: move the place
register back to `t` and put `t` in local register `0`. -/
@[expose] def scanExit (pl ahead : ℕ) : Stmt :=
  .seq (.load 0 pl) <| .seq (.store pl (.sub (.reg 0) (.const ahead)))
    (.assign 0 (.sub (.reg 0) (.const ahead)))

theorem scanExit_runs {pl ahead J t n : ℕ} {g st : List ℕ} (hR : Room W G pl J g)
    (ht : t + ahead ≤ J) (hst : st.length ≤ 8) (hst' : ∀ v ∈ st, v ≤ J + 1023) :
    P.Runs w W G (scanExit pl ahead) (write g pl (t + ahead), 0 :: 0 :: 0 :: 0 :: st) n
      (write g pl t, t :: 0 :: 0 :: 0 :: st) := by
  have hb : ∀ a j, a ≤ J → j ≤ J → Fits W G (write g pl j, a :: 0 :: 0 :: 0 :: st) :=
    fun a j ha hj => hR j hj _ (by simp; omega) (by
      simp only [List.forall_mem_cons]
      exact ⟨by omega, by omega, by omega, by omega, hst'⟩)
  refine runs_of_end_eq (.seq (.load (hb 0 _ (by omega) ht) ?_) (.seq (.store ?_ ?_)
    (.assign ?_ ?_))) ?_
  all_goals simp only [write, List.tail_cons, getD_write_self, Expr.eval,
    List.getD_cons_zero, write_write, Nat.add_sub_cancel]
  all_goals exact hb _ _ (by omega) (by omega)

end Turing.CounterProgram.WithCalls.Digits
