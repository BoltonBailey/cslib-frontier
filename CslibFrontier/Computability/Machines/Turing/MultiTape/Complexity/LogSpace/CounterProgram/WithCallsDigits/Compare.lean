/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Elementary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import Mathlib.Tactic.IntervalCases

/-!
# Prefix comparison, maximum, minimum and clipping as digit procedures

Operations on signed-digit streams that depend on the order of whole prefixes, as procedures of
counter programs with calls. Each scans the places from `0` on: the 27-state comparison automaton
`Cslib.SignedDigitStream.cmpPrefix` and the prefixes modulo `512` are the only state, so the
frames keep a constant number of registers of constant size apart from the count of the
remaining places (`Turing.CounterProgram.WithCalls.Digits.scanLoop_runs`). A request at the place
`t` costs `D * t` plus a constant.

* The comparison of the prefixes of two streams through the place `K`
  (`Turing.CounterProgram.WithCalls.Digits.cmpBody_runs`).
* The maximum and the minimum, the difference digits of `Cslib.SignedDigitStream.maxApprox` and
  `Cslib.SignedDigitStream.minApprox`: the residue modulo `16` at the place `t` is that of the
  prefix of the larger (smaller) operand through `t + 4`, chosen by the comparison
  (`Turing.CounterProgram.WithCalls.Digits.selBody_digitProc`).
* The shift by `2 ^ v` for `v : ℕ` and clipping to `[-1, 1]`, the difference digits of
  `Cslib.SignedDigitStream.shiftClipApprox`: the prefix through `t + v + 4` is compared with
  `± 2 ^ (t + 4)` by the comparison automaton against the stream with the single digit `1` at
  the place `v` (`Turing.CounterProgram.WithCalls.Digits.clipBody_digitProc`).

## Main results

* `Turing.CounterProgram.WithCalls.Digits.cmpBody_runs`: the comparison.
* `Turing.CounterProgram.WithCalls.Digits.selBody_digitProc`: maximum and minimum.
* `Turing.CounterProgram.WithCalls.Digits.clipBody_digitProc`: shift and clip.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### Scans from the place `0` -/

/-- Start a scan at the place `0` over the places `0, …, t + ahead - 1` for a request at the place
`t`, with zeros in the local registers up to `m + 4`. -/
@[expose] def zeroInit (pl m ahead : ℕ) : Stmt :=
  .seq (.assign (m + 4) (.const 0)) <| .seq (.load 0 pl) <|
  .seq (.assign 3 (.add (.reg 0) (.const ahead))) <|
  .seq (.store pl (.const 0)) (.assign 0 (.const 0))

theorem zeroInit_runs {pl m ahead J t n : ℕ} {g : List ℕ} (hR : Room W G pl J g)
    (ht : t + ahead ≤ J) (hm : m ≤ 7) :
    P.Runs w W G (zeroInit pl m ahead) (write g pl t, []) n
      (write g pl 0, 0 :: 0 :: 0 :: (t + ahead) :: write [] m 0) := by
  have h0 : ∀ v ∈ write [] m 0, v = 0 := forall_mem_write (by simp) rfl rfl
  have hl : (write [] m 0).length = m + 1 := by simp [length_write]
  have hb : ∀ j ≤ J, ∀ a b c d : ℕ, a ≤ J → b ≤ J → c ≤ J → d ≤ J →
      Fits W G (write g pl j, a :: b :: c :: d :: write [] m 0) := fun j hj a b c d ha hb hc hd =>
    hR _ hj _ (by simp [hl]; omega) (by
      simp only [List.forall_mem_cons]
      exact ⟨by omega, by omega, by omega, by omega, fun v hv => by rw [h0 v hv]; omega⟩)
  refine runs_of_end_eq (.seq (.assign (hR t (by omega) [] (by simp) (by simp)) ?_)
    (.seq (.load ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.store ?_ ?_) (.assign ?_ ?_))))) ?_
  all_goals simp only [write, List.headD, List.tail_nil, List.tail_cons, getD_write_self,
    Expr.eval, List.getD_cons_zero, write_write]
  all_goals first
    | exact hb _ (by omega) _ _ _ _ (by omega) (by omega) (by omega) (by omega)

/-- **A scan from the place `0`** for a request at the place `t`: start, set up the state, scan the
places `0, …, t + ahead - 1` and move the place register back to `t`, which ends in local
register `0`. -/
@[expose] def zeroScan (pl m ahead : ℕ) (setup : Stmt) (d₁ d₂ : ℕ) (step : Stmt) : Stmt :=
  .seq (zeroInit pl m ahead) (.seq setup (.seq (scanLoop pl d₁ d₂ step) (scanExit pl ahead)))

/-- The run of `zeroScan`. -/
theorem zeroScan_runs {pl d₁ d₂ J D b Ws m ahead t N : ℕ} {setup step : Stmt}
    {f : ℕ → ℕ → ℕ → List ℕ → List ℕ} {Inv : List ℕ → Prop} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} {st₀ : List ℕ}
    (hd₁ : DigitProc P w W G pl d₁ Ok x J D b) (hd₂ : DigitProc P w W G pl d₂ Ok y J D b)
    (hD : 2 ≤ D) {g : List ℕ} (hg : Ok g) (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g))
    (hR : Room W G pl J g)
    (hInvL : ∀ st, Inv st → st.length ≤ 8 ∧ ∀ v ∈ st, v ≤ 1023)
    (hWs : ∀ st, Inv st → width st ≤ Ws)
    (hInv : ∀ i c₁ c₂ st, c₁ ≤ 12 → c₂ ≤ 12 → Inv st → Inv (f i c₁ c₂ st))
    (hstep : ∀ i c₁ c₂ r st n, i < J → Inv st → c₁ ≤ 12 → c₂ ≤ 12 → r ≤ J →
      P.Runs w W G step (write g pl i, 0 :: c₁ :: c₂ :: r :: st) n
        (write g pl i, 0 :: c₁ :: c₂ :: r :: f i c₁ c₂ st))
    (hm : m ≤ 7)
    (hsetup : P.Runs w W G setup (write g pl 0, 0 :: 0 :: 0 :: (t + ahead) :: write [] m 0) N
      (write g pl 0, 0 :: 0 :: 0 :: (t + ahead) :: st₀))
    (hst₀ : Inv st₀) (ht : t + ahead ≤ J) (hN : D * (t + ahead) + b + Ws + 13 ≤ N) :
    P.Runs w W G (zeroScan pl m ahead setup d₁ d₂ step) (write g pl t, []) N
      (write g pl t, t :: 0 :: 0 :: 0 :: scanFold f (fun i => code (x g i))
        (fun i => code (y g i)) 0 (t + ahead) st₀) := by
  have hscan := scanLoop_runs (Inv := Inv) (Ws := Ws) (f := f) (step := step) hd₁ hd₂ hD hg hx hy
    (fun a c₁ c₂ r st hst ha hc₁ hc₂ hr => by
      have := hInvL st hst
      exact (hR 0 (by omega) _ (by simp; omega) (by
        simp only [List.forall_mem_cons]
        exact ⟨by omega, by omega, by omega, by omega, fun v hv => by
          have := this.2 v hv; omega⟩)).2)
    hWs hInv hstep (n := t + ahead) (N := N) (j := 0) (st := st₀) (by omega) hst₀
    (by simpa using hN)
  rw [Nat.zero_add] at hscan
  have hF := hInvL _ (scanFold_inv hInv (fun i => code_le (hx i)) (fun i => code_le (hy i)) hst₀
    0 (t + ahead))
  exact .seq (zeroInit_runs hR ht hm) (.seq hsetup (.seq hscan
    (scanExit_runs hR ht (by omega) fun v hv => by have := hF.2 v hv; omega)))

/-- `zeroScan_runs` for a state of six registers below `512`, the state of the maximum, the
minimum and the shift and clip: the update and the step are stated on the six entries. -/
theorem zeroScan_runs_six {pl d₁ d₂ J D b m ahead t N : ℕ} {setup step : Stmt}
    {f : ℕ → ℕ → ℕ → List ℕ → List ℕ} {Ok : List ℕ → Prop} {x y : List ℕ → ℕ → ℤ}
    {st₀ : List ℕ}
    (hd₁ : DigitProc P w W G pl d₁ Ok x J D b) (hd₂ : DigitProc P w W G pl d₂ Ok y J D b)
    (hD : 2 ≤ D) {g : List ℕ} (hg : Ok g) (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g))
    (hR : Room W G pl J g)
    (hInv : ∀ i c₁ c₂ s₀ s₁ s₂ s₃ s₄ s₅, c₁ ≤ 12 → c₂ ≤ 12 →
      (∀ v ∈ [s₀, s₁, s₂, s₃, s₄, s₅], v ≤ 511) → (f i c₁ c₂ [s₀, s₁, s₂, s₃, s₄, s₅]).length = 6 ∧
        ∀ v ∈ f i c₁ c₂ [s₀, s₁, s₂, s₃, s₄, s₅], v ≤ 511)
    (hstep : ∀ i c₁ c₂ r s₀ s₁ s₂ s₃ s₄ s₅ n, i < J → (∀ v ∈ [s₀, s₁, s₂, s₃, s₄, s₅], v ≤ 511) →
      c₁ ≤ 12 → c₂ ≤ 12 → r ≤ J →
      P.Runs w W G step (write g pl i, 0 :: c₁ :: c₂ :: r :: [s₀, s₁, s₂, s₃, s₄, s₅]) n
        (write g pl i, 0 :: c₁ :: c₂ :: r :: f i c₁ c₂ [s₀, s₁, s₂, s₃, s₄, s₅]))
    (hm : m ≤ 7)
    (hsetup : P.Runs w W G setup (write g pl 0, 0 :: 0 :: 0 :: (t + ahead) :: write [] m 0) N
      (write g pl 0, 0 :: 0 :: 0 :: (t + ahead) :: st₀))
    (hst₀ : st₀.length = 6 ∧ ∀ v ∈ st₀, v ≤ 511) (ht : t + ahead ≤ J)
    (hN : D * (t + ahead) + b + 127 ≤ N) :
    P.Runs w W G (zeroScan pl m ahead setup d₁ d₂ step) (write g pl t, []) N
      (write g pl t, t :: 0 :: 0 :: 0 :: scanFold f (fun i => code (x g i))
        (fun i => code (y g i)) 0 (t + ahead) st₀) :=
  zeroScan_runs (Inv := fun st => st.length = 6 ∧ ∀ v ∈ st, v ≤ 511) (Ws := 114) hd₁ hd₂ hD hg hx
    hy hR (fun _ hst => ⟨by omega, fun v hv => by have := hst.2 v hv; omega⟩)
    (fun _ hst => (Small.width_le (c := 6) (s := 9) ⟨hst.1.le, fun v hv => by
      have := hst.2 v hv; omega⟩).trans (by omega))
    (fun i c₁ c₂ st h₁ h₂ ⟨hl, hb⟩ => match st, hl, hb with
      | [_, _, _, _, _, _], _, hb => hInv i c₁ c₂ _ _ _ _ _ _ h₁ h₂ hb)
    (fun i c₁ c₂ r st n hi ⟨hl, hb⟩ h₁ h₂ hr => match st, hl, hb with
      | [_, _, _, _, _, _], _, hb => hstep i c₁ c₂ r _ _ _ _ _ _ n hi hb h₁ h₂ hr)
    hm hsetup hst₀ ht hN

/-! ### The comparison automaton on codes -/

/-- The comparison state after `n` places: `0` before the place `0`, then the steps
`Cslib.SignedDigitStream.cmpStep`. -/
@[expose] def cmpAt (x y : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => cmpStep (cmpAt x y n) (x n - y n)

theorem cmpAt_succ (x y : ℕ → ℤ) (K : ℕ) : cmpAt x y (K + 1) = cmpPrefix x y K := by
  induction K with
  | zero => rfl
  | succ K ih => rw [cmpAt, ih, cmpPrefix]

theorem cmpAt_mem (x y : ℕ → ℤ) (n : ℕ) : -13 ≤ cmpAt x y n ∧ cmpAt x y n ≤ 13 := by
  cases n with
  | zero => simp [cmpAt]
  | succ n => exact cmpStep_mem_Icc _ _

/-- The step of the comparison automaton on the code `s = p + 13` of its state and the codes of
two digits. -/
@[expose] def cmpCode (s c₁ c₂ : ℕ) : ℕ :=
  (2 * s + c₁ - (c₂ + 13)) - (2 * s + c₁ - (c₂ + 13) - 26)

theorem cmpCode_eq {p d₁ d₂ : ℤ} (h₁ : IsSignedDigit d₁) (h₂ : IsSignedDigit d₂) :
    cmpCode (p + 13).toNat (code d₁) (code d₂) = (cmpStep p (d₁ - d₂) + 13).toNat := by
  have := isSignedDigit_iff_le.1 h₁
  have := isSignedDigit_iff_le.1 h₂
  simp only [cmpCode, cmpStep, code]
  omega

theorem cmpCode_le (s c₁ c₂ : ℕ) : cmpCode s c₁ c₂ ≤ 26 := by
  unfold cmpCode
  omega

/-- `cmpCode` as an expression. -/
@[expose] def cmpExpr (s c₁ c₂ : Expr) : Expr :=
  .sub (.sub (.add (.mul (.const 2) s) c₁) (.add c₂ (.const 13)))
    (.sub (.sub (.add (.mul (.const 2) s) c₁) (.add c₂ (.const 13))) (.const 26))

@[simp] theorem eval_cmpExpr (r : List ℕ) (s c₁ c₂ : Expr) :
    (cmpExpr s c₁ c₂).eval r = cmpCode (s.eval r) (c₁.eval r) (c₂.eval r) := rfl

/-- The code of the comparison state after `n` places. -/
theorem cmpCode_cmpAt {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y) (n : ℕ) :
    cmpCode (cmpAt x y n + 13).toNat (code (x n)) (code (y n)) = (cmpAt x y (n + 1) + 13).toNat :=
  cmpCode_eq (hx n) (hy n)

/-! ### The comparison of prefixes -/

/-- The state update of the comparison. -/
private def cmpF (_ c₁ c₂ : ℕ) (st : List ℕ) : List ℕ := [cmpCode (st.getD 0 0) c₁ c₂]

private theorem scanFold_cmpF {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y) :
    ∀ n, scanFold cmpF (fun i => code (x i)) (fun i => code (y i)) 0 n [13] =
      [(cmpAt x y n + 13).toNat]
  | 0 => rfl
  | n + 1 => by
    rw [scanFold_succ', scanFold_cmpF hx hy n, Nat.zero_add]
    simp only [cmpF, List.getD_cons_zero, cmpCode_cmpAt hx hy]

/-- The comparison of the prefixes through the place `K` at the place register: scan the places
`0, …, K` with the comparison automaton and answer the code of its state. -/
@[expose] def cmpBody (pl d₁ d₂ : ℕ) : Stmt :=
  .seq (zeroScan pl 0 1 (.assign 4 (.const 13)) d₁ d₂
    (.assign 4 (cmpExpr (.reg 4) (.reg 1) (.reg 2)))) (.assign 0 (.reg 4))

/-- **The comparison of prefixes.** Started with the place `K` in the place register, the
comparison answers `cmpPrefix x y K + 13 ∈ [0, 26]` (`Cslib.SignedDigitStream.cmpPrefix`), within
the budget `D * K + (b + D + 24)`. -/
theorem cmpBody_runs {p pl d₁ d₂ J D b M : ℕ} {Ok : List ℕ → Prop} {x y : List ℕ → ℕ → ℤ}
    (hp : P.body p = cmpBody pl d₁ d₂) (hd₁ : DigitProc P w W G pl d₁ Ok x J D b)
    (hd₂ : DigitProc P w W G pl d₂ Ok y J D b) (hD : 2 ≤ D) (hM : J + 1024 ≤ 2 ^ M)
    (hW : 12 * (2 * M + 1) ≤ W) {g : List ℕ} (hg : Ok g) (hx : IsSignedStream (x g))
    (hy : IsSignedStream (y g)) {K : ℕ} (hK : K + 1 ≤ J) :
    P.Triple w W G (D * K + (b + D + 24)) (· = (write g pl K, [])) (P.body p)
      fun y' => y'.1 = write g pl K ∧ y'.2.getD 0 0 = (cmpPrefix (x g) (y g) K + 13).toNat := by
  rintro _ rfl
  rw [hp]
  have hR : Room W G pl J g := room_of_le hW hM fun j hj => hd₁.width_write_le hg hj
  have hrun := zeroScan_runs (Inv := fun st => ∃ s, st = [s] ∧ s ≤ 26) (Ws := 11) (f := cmpF)
    (setup := .assign 4 (.const 13)) (step := .assign 4 (cmpExpr (.reg 4) (.reg 1) (.reg 2)))
    (m := 0) (ahead := 1) (t := K) (st₀ := [13]) (N := D * K + (b + D + 24)) hd₁ hd₂ hD hg
    hx hy hR
    (fun st ⟨s, hs, hs'⟩ => by subst hs; exact ⟨by simp, by simp; omega⟩)
    (fun st ⟨s, hs, hs'⟩ => by
      subst hs
      exact (Small.width_le (c := 1) (s := 5) ⟨by simp, by simp; omega⟩).trans (by omega))
    (fun _ _ _ _ _ _ _ => ⟨_, rfl, cmpCode_le _ _ _⟩)
    (fun i c₁ c₂ r st n hi ⟨s, hs, hs'⟩ hc₁ hc₂ hr => by
      subst hs
      have := cmpCode_le s c₁ c₂
      refine runs_of_end_eq (.assign ?_ ?_) ?_
      all_goals try simp only [write, List.headD, List.tail_cons, Expr.eval, List.getD_cons_zero,
        List.getD_cons_succ, eval_cmpExpr]
      all_goals first
        | rfl
        | exact hR i hi.le _ (by simp) (by bound_entries))
    (by norm_num) (by
      refine runs_of_end_eq (.assign ?_ ?_) ?_
      all_goals simp only [write, List.headD, List.tail_cons, Expr.eval, List.tail_nil]
      all_goals exact hR 0 (by omega) _ (by simp) (by bound_entries)) ⟨13, rfl, by omega⟩ hK
    (by have : D * (K + 1) = D * K + D := by ring
        omega)
  rw [scanFold_cmpF hx hy, cmpAt_succ] at hrun
  have hc := cmpPrefix_mem_Icc (x g) (y g) K
  refine ⟨_, .seq hrun (.assign ?_ ?_), rfl, rfl⟩
  all_goals try simp only [write, List.tail_cons, Expr.eval, List.getD_cons_zero,
    List.getD_cons_succ]
  all_goals exact hR K (by omega) _ (by simp) (by have := hc.2; bound_entries)

/-! ### Maximum and minimum -/

/-- The integer approximations of the maximum (`isMax`) or the minimum. -/
@[expose] def selApprox (isMax : Bool) (x y : ℕ → ℤ) : ℕ → ℤ :=
  if isMax then maxApprox x y else minApprox x y

/-- The bit that chooses the first operand, from the code `s` of the comparison state. -/
@[expose] def selBit (isMax : Bool) (s : Expr) : Expr :=
  if isMax then .sub (.const 1) (.sub (.const 13) s) else .sub (.const 1) (.sub s (.const 13))

/-- The residue modulo `16` of the floor of `1 / 16` of the chosen prefix, from the code of the
comparison state and the prefixes modulo `512`. -/
@[expose] def selExpr (isMax : Bool) (s a c : Expr) : Expr :=
  .div (.mod (.add (.mul a (selBit isMax s)) (.mul c (.sub (.const 1) (selBit isMax s))))
    (.const 256)) (.const 16)

theorem eval_selExpr {isMax : Bool} {r : List ℕ} {s a c : Expr} {p I₁ I₂ : ℤ}
    (hs : s.eval r = (p + 13).toNat) (ha : a.eval r = (I₁ % 512).toNat)
    (hc : c.eval r = (I₂ % 512).toNat) :
    (selExpr isMax s a c).eval r = (((if (if isMax then 0 ≤ p else p ≤ 0) then I₁ else I₂) / 16)
      % 16).toNat := by
  have key : ∀ a b c : ℕ, c ≤ 1 → a * c + b * (1 - c) = if c = 1 then a else b := by
    intro a b c hc
    interval_cases c <;> simp
  cases isMax <;> simp only [selExpr, selBit, Expr.eval, hs, ha, hc, Bool.false_eq_true,
    ↓reduceIte] <;> rw [key] <;> first | omega | (split_ifs <;> omega)

/-- The state update of the maximum and the minimum: the comparison state and the prefixes
modulo `512`, each with its value at the place before. -/
private def selF (_ c₁ c₂ : ℕ) (st : List ℕ) : List ℕ :=
  [cmpCode (st.getD 0 0) c₁ c₂, st.getD 0 0, (2 * st.getD 2 0 + c₁ + 506) % 512,
    (2 * st.getD 3 0 + c₂ + 506) % 512, st.getD 2 0, st.getD 3 0]

/-- A prefix of `n` digits modulo `512`. -/
private def pre512 (x : ℕ → ℤ) (n : ℕ) : ℕ := (windowVal x 0 n % 512).toNat

private theorem pre512_succ (x : ℕ → ℤ) (K : ℕ) :
    pre512 x (K + 1) = (intPrefix x K % 512).toNat := by
  have := intPrefix_emod_eq_windowVal_emod x (K := K) (lo := 0) (n := K + 1) (m := 9) (by omega)
    (.inl rfl)
  norm_num at this
  rw [pre512, this]

private theorem scanFold_selF {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y) :
    ∀ n, scanFold selF (fun i => code (x i)) (fun i => code (y i)) 0 n [13, 13, 0, 0, 0, 0] =
      [(cmpAt x y n + 13).toNat, (cmpAt x y (n - 1) + 13).toNat, pre512 x n, pre512 y n,
        pre512 x (n - 1), pre512 y (n - 1)]
  | 0 => rfl
  | n + 1 => by
    rw [scanFold_succ', scanFold_selF hx hy n, Nat.zero_add, Nat.add_sub_cancel]
    have h₁ := code_cast (hx n)
    have h₂ := code_cast (hy n)
    simp only [selF, List.getD_cons_zero, List.getD_cons_succ, cmpCode_cmpAt hx hy,
      List.cons.injEq, and_true, true_and]
    simp only [pre512, windowVal, zero_add]
    omega

/-- The maximum (`isMax`) or the minimum: scan the places `0, …, t + 4` and decode the digit
from the prefixes of the chosen operand at `t + 4` and `t + 3`. -/
@[expose] def selBody (pl d₁ d₂ : ℕ) (isMax : Bool) : Stmt :=
  .seq (zeroScan pl 5 5 (.seq (.assign 4 (.const 13)) (.assign 5 (.const 13))) d₁ d₂
    (.seq (.assign 5 (.reg 4)) <| .seq (.assign 4 (cmpExpr (.reg 4) (.reg 1) (.reg 2))) <|
      .seq (.assign 8 (.reg 6)) <|
      .seq (.assign 6 (.mod (.add (.add (.mul (.const 2) (.reg 6)) (.reg 1)) (.const 506))
        (.const 512))) <| .seq (.assign 9 (.reg 7))
      (.assign 7 (.mod (.add (.add (.mul (.const 2) (.reg 7)) (.reg 2)) (.const 506))
        (.const 512))))) <|
  .seq (.assign 1 (selExpr isMax (.reg 4) (.reg 6) (.reg 7))) <|
  .seq (.assign 2 (selExpr isMax (.reg 5) (.reg 8) (.reg 9))) (.assign 0 decodeExpr)

theorem selApprox_emod (isMax : Bool) (x y : ℕ → ℤ) (t : ℕ) :
    selApprox isMax x y t = (if (if isMax then 0 ≤ cmpPrefix x y (t + 4) else
      cmpPrefix x y (t + 4) ≤ 0) then intPrefix x (t + 4) else intPrefix y (t + 4)) / 16 := by
  cases isMax <;> simp only [selApprox, maxApprox, minApprox, Bool.false_eq_true, ↓reduceIte]

/-- **The maximum and the minimum** (`isMax`) answer the digits of `max x y` and `min x y`, the
difference digits of `Cslib.SignedDigitStream.maxApprox` and `Cslib.SignedDigitStream.minApprox`,
at the places up to `J' ≤ J - 5`, if the operands answer normalized streams at the places up to
`J`. The budget is `D * t + (b + 5 D + 127)`. -/
theorem selBody_digitProc {p pl d₁ d₂ J J' D b M : ℕ} (isMax : Bool) {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ}
    (hp : P.body p = selBody pl d₁ d₂ isMax) (hd₁ : DigitProc P w W G pl d₁ Ok x J D b)
    (hd₂ : DigitProc P w W G pl d₂ Ok y J D b) (hx : ∀ g, Ok g → IsSignedStream (x g))
    (hy : ∀ g, Ok g → IsSignedStream (y g)) (hvx : ∀ g, Ok g → |streamVal (x g)| ≤ 1)
    (hvy : ∀ g, Ok g → |streamVal (y g)| ≤ 1) (hD : 2 ≤ D) (hM : J + 1024 ≤ 2 ^ M)
    (hW : 12 * (2 * M + 1) ≤ W) (hJ : J' + 5 ≤ J) :
    DigitProc P w W G pl p Ok (fun g => diffDigit (selApprox isMax (x g) (y g))) J' D
      (b + 5 * D + 127) := by
  intro g hg t ht _ rfl
  rw [hp]
  have hR : Room W G pl J g := room_of_le hW hM fun j hj => hd₁.width_write_le hg hj
  have hrun := zeroScan_runs_six (f := selF) (m := 5) (ahead := 5) (t := t)
    (st₀ := [13, 13, 0, 0, 0, 0]) (N := D * t + (b + 5 * D + 127))
    (setup := .seq (.assign 4 (.const 13)) (.assign 5 (.const 13)))
    (step := .seq (.assign 5 (.reg 4)) <| .seq (.assign 4 (cmpExpr (.reg 4) (.reg 1) (.reg 2))) <|
      .seq (.assign 8 (.reg 6)) <|
      .seq (.assign 6 (.mod (.add (.add (.mul (.const 2) (.reg 6)) (.reg 1)) (.const 506))
        (.const 512))) <| .seq (.assign 9 (.reg 7))
      (.assign 7 (.mod (.add (.add (.mul (.const 2) (.reg 7)) (.reg 2)) (.const 506))
        (.const 512))))
    hd₁ hd₂ hD hg (hx g hg) (hy g hg) hR
    (fun _ c₁ c₂ s₀ _ _ _ _ _ _ _ hb => by
      have := cmpCode_le s₀ c₁ c₂
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] at hb
      exact ⟨rfl, by simp only [selF, List.getD_cons_zero, List.getD_cons_succ]; bound_entries⟩)
    (fun i c₁ c₂ r s₀ _ _ _ _ _ n hi hb hc₁ hc₂ hr => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] at hb
      have := cmpCode_le s₀ c₁ c₂
      refine runs_of_end_eq (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
        (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_) (.assign ?_ ?_)))))) ?_
      all_goals try simp only [write, List.headD, List.tail_cons, Expr.eval,
        List.getD_cons_zero, List.getD_cons_succ, eval_cmpExpr, selF]
      all_goals exact hR i hi.le _ (by simp) (by bound_entries))
    (by norm_num)
    (by
      refine runs_of_end_eq (.seq (.assign ?_ ?_) (.assign ?_ ?_)) ?_
      all_goals simp only [write, List.headD, List.tail_cons, Expr.eval, List.tail_nil]
      all_goals exact hR 0 (by omega) _ (by simp) (by bound_entries))
    ⟨rfl, by bound_entries⟩ (by omega)
    (by have : D * (t + 5) = D * t + 5 * D := by ring
        omega)
  set S := [(cmpPrefix (x g) (y g) (t + 4) + 13).toNat, (cmpPrefix (x g) (y g) (t + 3) + 13).toNat,
    (intPrefix (x g) (t + 4) % 512).toNat, (intPrefix (y g) (t + 4) % 512).toNat,
    (intPrefix (x g) (t + 3) % 512).toNat, (intPrefix (y g) (t + 3) % 512).toNat] with hS
  rw [scanFold_selF (hx g hg) (hy g hg), show t + 5 - 1 = t + 3 + 1 by omega,
    show t + 5 = t + 4 + 1 by omega] at hrun
  simp only [cmpAt_succ, pre512_succ, ← hS] at hrun
  have hs₀ := cmpAt_mem (x g) (y g) (t + 4 + 1)
  have hs₁ := cmpAt_mem (x g) (y g) (t + 3 + 1)
  rw [cmpAt_succ] at hs₀ hs₁
  have e₁ := eval_selExpr (isMax := isMax) (s := .reg 4) (a := .reg 6) (c := .reg 7)
    (r := t :: 0 :: 0 :: 0 :: S) rfl rfl rfl
  rw [← selApprox_emod] at e₁
  have e₂ := fun v => eval_selExpr (isMax := isMax) (s := .reg 5) (a := .reg 8) (c := .reg 9)
    (r := write (t :: 0 :: 0 :: 0 :: S) 1 v) rfl rfl rfl
  have hdig : IsSignedDigit (diffDigit (selApprox isMax (x g) (y g)) t) := by
    have h₁ := abs_le.1 (hvx g hg)
    have h₂ := abs_le.1 (hvy g hg)
    cases isMax
    · exact diffDigit_isSignedStream (abs_le.2 ⟨le_min h₁.1 h₂.1, (min_le_left _ _).trans h₁.2⟩)
        (minApprox_isScaledApprox (hx g hg) (hy g hg)) t
    · exact diffDigit_isSignedStream (abs_le.2 ⟨h₁.1.trans (le_max_left _ _), max_le h₁.2 h₂.2⟩)
        (maxApprox_isScaledApprox (hx g hg) (hy g hg)) t
  refine ⟨_, .seq hrun (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_) (.assign ?_ ?_))), rfl, ?_⟩
  iterate 5
    refine hR t (by omega) _ (Nat.le_of_ble_eq_true rfl) ?_
    try simp only [e₂]
    try simp only [write, List.headD, List.tail_cons, e₁]
    simp only [hS]
    bound_entries
  · refine hR t (by omega) _ (Nat.le_of_ble_eq_true rfl) ?_
    simp only [e₂]
    simp only [write, List.headD, List.tail_cons, e₁, eval_decodeExpr]
    simp only [hS, List.forall_mem_cons]
    exact ⟨(decodeCode_lt _ _ _).le.trans (by omega), by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by simp⟩
  · rw [getD_write_self, code_diffDigit hdig]
    simp only [e₂]
    simp only [write, List.headD, List.tail_cons, e₁, eval_decodeExpr]
    exact decodeCode_congr rfl fun ht0 => by rw [selApprox_emod, show t - 1 + 4 = t + 3 by omega]

/-! ### Shift and clip -/

/-- The stream with the digit `s` at the place `v` and `0` elsewhere. -/
@[expose] def unitAt (v : ℕ) (s : ℤ) (i : ℕ) : ℤ := if i = v then s else 0

theorem unitAt_isSignedStream (v : ℕ) {s : ℤ} (hs : |s| ≤ 6) : IsSignedStream (unitAt v s) :=
  fun i => by
    unfold unitAt IsSignedDigit
    split_ifs
    · exact hs
    · simp

theorem intPrefix_unitAt {v K : ℕ} (s : ℤ) (h : v ≤ K) :
    intPrefix (unitAt v s) K = s * 2 ^ (K - v) := by
  simp [intPrefix, unitAt, ite_mul, Finset.mem_range, Nat.lt_succ_of_le h]

/-- `1` at `c` and `0` elsewhere. -/
@[expose] def eqInd (i c : ℕ) : ℕ := 1 - ((i - c) + (c - i))

theorem eqInd_eq (i c : ℕ) : eqInd i c = if i = c then 1 else 0 := by
  unfold eqInd
  split_ifs <;> omega

/-- `eqInd` as an expression. -/
@[expose] def eqExpr (e : Expr) (c : ℕ) : Expr :=
  .sub (.const 1) (.add (.sub e (.const c)) (.sub (.const c) e))

@[simp] theorem eval_eqExpr (r : List ℕ) (e : Expr) (c : ℕ) :
    (eqExpr e c).eval r = eqInd (e.eval r) c := rfl

theorem code_unitAt (v i : ℕ) : code (unitAt v 1 i) = 6 + eqInd i v ∧
    code (unitAt v (-1) i) = 6 - eqInd i v := by
  simp only [code, unitAt, eqInd_eq]
  split_ifs <;> simp

/-- `2 ^ e % 16` as an expression. -/
@[expose] def pow16Expr (e : Expr) : Expr :=
  .add (.add (eqExpr e 0) (.mul (.const 2) (eqExpr e 1)))
    (.add (.mul (.const 4) (eqExpr e 2)) (.mul (.const 8) (eqExpr e 3)))

theorem eval_pow16Expr (r : List ℕ) (e : Expr) : (pow16Expr e).eval r = 2 ^ e.eval r % 16 := by
  simp only [pow16Expr, Expr.eval, eval_eqExpr, eqInd_eq]
  generalize e.eval r = n
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have : 2 ^ (4 + k) % 16 = 0 := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 from rfl, Nat.mul_mod_right]
    rw [this]
    split_ifs <;> omega

/-- The residue of the shift and clip from the codes `s⁺`, `s⁻` of the comparisons with
`2 ^ (t + 4)` and `-2 ^ (t + 4)`, the prefix modulo `256`, and `2 ^ t % 16`. -/
@[expose] def clipExpr (sp sm a q : Expr) : Expr :=
  .add (.add (.mul (.sub (.sub sp (.const 13)) (.sub sp (.const 14))) q)
    (.mul (.sub (.sub (.const 13) sm) (.sub (.const 12) sm))
      (.mod (.sub (.const 16) q) (.const 16))))
    (.mul (.sub (.sub (.const 1) (.sub (.sub sp (.const 13)) (.sub sp (.const 14))))
      (.sub (.sub (.const 13) sm) (.sub (.const 12) sm))) (.div a (.const 16)))

theorem eval_clipExpr {r : List ℕ} {sp sm a q : Expr} {p₁ p₂ I : ℤ} {Q : ℕ}
    (h : ¬ (1 ≤ p₁ ∧ p₂ ≤ -1))
    (hsp : sp.eval r = (p₁ + 13).toNat) (hsm : sm.eval r = (p₂ + 13).toNat)
    (ha : a.eval r = (I % 256).toNat) (hq : q.eval r = Q % 16) :
    (clipExpr sp sm a q).eval r = if 1 ≤ p₁ then Q % 16 else if p₂ ≤ -1 then (16 - Q % 16) % 16
      else (I % 256).toNat / 16 := by
  simp only [clipExpr, Expr.eval, hsp, hsm, ha, hq]
  by_cases h₁ : 1 ≤ p₁
  · simp only [h₁, ↓reduceIte]
    rw [show (p₁ + 13).toNat - 13 - ((p₁ + 13).toNat - 14) = 1 by omega,
      show 13 - (p₂ + 13).toNat - (12 - (p₂ + 13).toNat) = 0 by omega]
    simp
  · simp only [h₁, ↓reduceIte]
    rw [show (p₁ + 13).toNat - 13 - ((p₁ + 13).toNat - 14) = 0 by omega]
    by_cases h₂ : p₂ ≤ -1
    · simp only [h₂, ↓reduceIte]
      rw [show 13 - (p₂ + 13).toNat - (12 - (p₂ + 13).toNat) = 1 by omega]
      simp
    · simp only [h₂, ↓reduceIte]
      rw [show 13 - (p₂ + 13).toNat - (12 - (p₂ + 13).toNat) = 0 by omega]
      simp

/-- The residue modulo `16` of the shift and clip by `v` at `t`, from the comparisons of the
prefix through `t + v + 4` with the prefixes of `±2 ^ (-v)`. -/
theorem shiftClipApprox_emod {x : ℕ → ℤ} (hx : IsSignedStream x) (v t : ℕ) :
    (shiftClipApprox v x t % 16).toNat =
      if 1 ≤ cmpPrefix x (unitAt v 1) (t + v + 4) then 2 ^ t % 16
      else if cmpPrefix x (unitAt v (-1)) (t + v + 4) ≤ -1 then (16 - 2 ^ t % 16) % 16
      else (intPrefix x (t + v + 4) % 256).toNat / 16 := by
  have h₁ := unitAt_isSignedStream v (s := 1) (by norm_num)
  have h₂ := unitAt_isSignedStream v (s := -1) (by norm_num)
  rw [cmpPrefix_eq_clamp_sub hx h₁, cmpPrefix_eq_clamp_sub hx h₂,
    intPrefix_unitAt _ (by omega), intPrefix_unitAt _ (by omega),
    show t + v + 4 - v = t + 4 by omega]
  unfold shiftClipApprox
  simp only [show ¬((t : ℤ) + (v : ℤ) + 4 < 0) by omega, ↓reduceIte]
  rw [show ((t : ℤ) + (v : ℤ) + 4).toNat = t + v + 4 by omega, pow_add]
  have hQ : ((2 : ℤ) ^ t) = ((2 ^ t : ℕ) : ℤ) := by norm_cast
  simp only [hQ]
  generalize 2 ^ t = Q
  generalize intPrefix x (t + v + 4) = I
  norm_num
  split_ifs <;> omega

private theorem not_clip_both {x : ℕ → ℤ} (hx : IsSignedStream x) {v K : ℕ} (h : v ≤ K) :
    ¬(1 ≤ cmpPrefix x (unitAt v 1) K ∧ cmpPrefix x (unitAt v (-1)) K ≤ -1) := by
  rw [cmpPrefix_eq_clamp_sub hx (unitAt_isSignedStream v (by norm_num)),
    cmpPrefix_eq_clamp_sub hx (unitAt_isSignedStream v (by norm_num)), intPrefix_unitAt _ h,
    intPrefix_unitAt _ h]
  have : (0 : ℤ) < 2 ^ (K - v) := by positivity
  omega

/-- The state update of the shift and clip by `v`: the comparison states with `2 ^ (-v)` and
`-2 ^ (-v)`, their values at the place before, and the prefix modulo `256` with its value at the
place before. -/
private def clipF (v i c₁ _ : ℕ) (st : List ℕ) : List ℕ :=
  [cmpCode (st.getD 0 0) c₁ (6 + eqInd i v), cmpCode (st.getD 1 0) c₁ (6 - eqInd i v),
    st.getD 0 0, st.getD 1 0, (2 * st.getD 4 0 + c₁ + 250) % 256, st.getD 4 0]

/-- A prefix of `n` digits modulo `256`. -/
private def pre256 (x : ℕ → ℤ) (n : ℕ) : ℕ := (windowVal x 0 n % 256).toNat

private theorem pre256_succ (x : ℕ → ℤ) (K : ℕ) :
    pre256 x (K + 1) = (intPrefix x K % 256).toNat := by
  have := intPrefix_emod_eq_windowVal_emod x (K := K) (lo := 0) (n := K + 1) (m := 8) (by omega)
    (.inl rfl)
  norm_num at this
  rw [pre256, this]

private theorem scanFold_clipF {x : ℕ → ℤ} (hx : IsSignedStream x) (v : ℕ) {c₂ : ℕ → ℕ} :
    ∀ n, scanFold (clipF v) (fun i => code (x i)) c₂ 0 n [13, 13, 13, 13, 0, 0] =
      [(cmpAt x (unitAt v 1) n + 13).toNat, (cmpAt x (unitAt v (-1)) n + 13).toNat,
        (cmpAt x (unitAt v 1) (n - 1) + 13).toNat, (cmpAt x (unitAt v (-1)) (n - 1) + 13).toNat,
        pre256 x n, pre256 x (n - 1)]
  | 0 => rfl
  | n + 1 => by
    rw [scanFold_succ', scanFold_clipF hx v n, Nat.zero_add, Nat.add_sub_cancel]
    have h₁ := code_cast (hx n)
    have hu := code_unitAt v n
    simp only [clipF, List.getD_cons_zero, List.getD_cons_succ, ← hu.1, ← hu.2,
      cmpCode_cmpAt hx (unitAt_isSignedStream v (s := 1) (by norm_num)),
      cmpCode_cmpAt hx (unitAt_isSignedStream v (s := -1) (by norm_num)),
      List.cons.injEq, and_true, true_and]
    simp only [pre256, windowVal, zero_add]
    omega

/-- The step of the shift and clip by `v`. -/
@[expose] def clipStep (pl v : ℕ) : Stmt :=
  .seq (.assign 6 (.reg 4)) <| .seq (.assign 7 (.reg 5)) <| .seq (.assign 9 (.reg 8)) <|
  .seq (.load 0 pl) <|
  .seq (.assign 4 (cmpExpr (.reg 4) (.reg 1) (.add (.const 6) (eqExpr (.reg 0) v)))) <|
  .seq (.assign 5 (cmpExpr (.reg 5) (.reg 1) (.sub (.const 6) (eqExpr (.reg 0) v)))) <|
  .seq (.assign 8 (.mod (.add (.add (.mul (.const 2) (.reg 8)) (.reg 1)) (.const 250))
    (.const 256))) (.assign 0 (.const 0))

/-- The setup of the shift and clip: the comparison states start at `0`. -/
@[expose] def clipSetup : Stmt :=
  .seq (.assign 4 (.const 13)) <| .seq (.assign 5 (.const 13)) <|
  .seq (.assign 6 (.const 13)) (.assign 7 (.const 13))

/-- The shift and clip by `v`: scan the places `0, …, t + v + 4` of the operand (both calls of the
scan go to it), compare the prefix with the prefixes of `±2 ^ (-v)`, and decode the digit. -/
@[expose] def clipBody (pl d v : ℕ) : Stmt :=
  .seq (zeroScan pl 5 (v + 5) clipSetup d d (clipStep pl v)) <|
  .seq (.assign 1 (clipExpr (.reg 4) (.reg 5) (.reg 8) (pow16Expr (.reg 0)))) <|
  .seq (.assign 2 (clipExpr (.reg 6) (.reg 7) (.reg 9) (pow16Expr (.sub (.reg 0) (.const 1)))))
    (.assign 0 decodeExpr)

/-- **The shift and clip** by `v` answers the digits of `max (-1) (min 1 (2 ^ v * x))`, the
difference digits of `Cslib.SignedDigitStream.shiftClipApprox`, at the places up to
`J' ≤ J - v - 5`, if the operand answers a stream at the places up to `J`. The budget
is `D * t + (b + (v + 5) D + 127)`. -/
theorem clipBody_digitProc {p pl d v J J' D b M : ℕ} {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ}
    (hp : P.body p = clipBody pl d v) (hd : DigitProc P w W G pl d Ok x J D b)
    (hx : ∀ g, Ok g → IsSignedStream (x g)) (hD : 2 ≤ D) (hM : J + 1024 ≤ 2 ^ M)
    (hW : 12 * (2 * M + 1) ≤ W) (hJ : J' + v + 5 ≤ J) :
    DigitProc P w W G pl p Ok (fun g => diffDigit (shiftClipApprox v (x g))) J' D
      (b + (v + 5) * D + 127) := by
  intro g hg t ht _ rfl
  rw [hp]
  have hR : Room W G pl J g := room_of_le hW hM fun j hj => hd.width_write_le hg hj
  have hrun := zeroScan_runs_six (f := clipF v) (m := 5) (ahead := v + 5) (t := t)
    (st₀ := [13, 13, 13, 13, 0, 0]) (N := D * t + (b + (v + 5) * D + 127)) (setup := clipSetup)
    (step := clipStep pl v) hd hd hD hg (hx g hg) (hx g hg) hR
    (fun i c₁ _ s₀ s₁ _ _ _ _ _ _ hb => by
      have := cmpCode_le s₀ c₁ (6 + eqInd i v)
      have := cmpCode_le s₁ c₁ (6 - eqInd i v)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] at hb
      exact ⟨rfl, by simp only [clipF, List.getD_cons_zero, List.getD_cons_succ]; bound_entries⟩)
    (fun i c₁ c₂ r s₀ s₁ _ _ _ _ n hi hb hc₁ hc₂ hr => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] at hb
      have := cmpCode_le s₀ c₁ (6 + eqInd i v)
      have := cmpCode_le s₁ c₁ (6 - eqInd i v)
      have hgi : (write g pl i).getD pl 0 = i := getD_write_self _ _ _
      refine runs_of_end_eq (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
        (.seq (.load ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
        (.seq (.assign ?_ ?_) (.assign ?_ ?_)))))))) ?_
      all_goals try simp only [write, List.headD, List.tail_cons, Expr.eval, hgi,
        List.getD_cons_zero, List.getD_cons_succ, eval_cmpExpr, eval_eqExpr, clipF]
      all_goals exact hR i hi.le _ (by simp) (by bound_entries))
    (by norm_num)
    (by
      refine runs_of_end_eq (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
        (.assign ?_ ?_)))) ?_
      all_goals simp only [write, List.headD, List.tail_cons, Expr.eval, List.tail_nil]
      all_goals exact hR 0 (by omega) _ (by simp) (by bound_entries))
    ⟨rfl, by bound_entries⟩ (by omega)
    (by have : D * (t + (v + 5)) = D * t + (v + 5) * D := by ring
        omega)
  set S := [(cmpPrefix (x g) (unitAt v 1) (t + v + 4) + 13).toNat,
    (cmpPrefix (x g) (unitAt v (-1)) (t + v + 4) + 13).toNat,
    (cmpPrefix (x g) (unitAt v 1) (t + v + 3) + 13).toNat,
    (cmpPrefix (x g) (unitAt v (-1)) (t + v + 3) + 13).toNat,
    (intPrefix (x g) (t + v + 4) % 256).toNat, (intPrefix (x g) (t + v + 3) % 256).toNat] with hS
  rw [scanFold_clipF (hx g hg) v, show t + (v + 5) - 1 = t + v + 3 + 1 by omega,
    show t + (v + 5) = t + v + 4 + 1 by omega] at hrun
  simp only [cmpAt_succ, pre256_succ, ← hS] at hrun
  have hm := fun K => cmpAt_mem (x g) (unitAt v 1) (K + 1)
  have hm' := fun K => cmpAt_mem (x g) (unitAt v (-1)) (K + 1)
  simp only [cmpAt_succ] at hm hm'
  have e₁ := eval_clipExpr (r := t :: 0 :: 0 :: 0 :: S) (sp := .reg 4) (sm := .reg 5) (a := .reg 8)
    (q := pow16Expr (.reg 0)) (Q := 2 ^ t) (not_clip_both (hx g hg) (by omega))
    rfl rfl rfl (eval_pow16Expr _ _)
  rw [← shiftClipApprox_emod (hx g hg)] at e₁
  have e₂ := fun u => eval_clipExpr (r := write (t :: 0 :: 0 :: 0 :: S) 1 u) (sp := .reg 6)
    (sm := .reg 7) (a := .reg 9) (q := pow16Expr (.sub (.reg 0) (.const 1))) (Q := 2 ^ (t - 1))
    (not_clip_both (hx g hg) (by omega)) rfl rfl rfl (eval_pow16Expr _ _)
  have hdig : IsSignedDigit (diffDigit (shiftClipApprox v (x g)) t) :=
    diffDigit_isSignedStream (abs_shiftClipVal_le_one v _)
      (shiftClipApprox_isScaledApprox v (hx g hg)) t
  have := hm (t + v + 4)
  have := hm (t + v + 3)
  have := hm' (t + v + 4)
  have := hm' (t + v + 3)
  have : (if 1 ≤ cmpPrefix (x g) (unitAt v 1) (t + v + 3) then 2 ^ (t - 1) % 16
      else if cmpPrefix (x g) (unitAt v (-1)) (t + v + 3) ≤ -1 then (16 - 2 ^ (t - 1) % 16) % 16
      else (intPrefix (x g) (t + v + 3) % 256).toNat / 16) ≤ 15 := by
    split_ifs <;> omega
  refine ⟨_, .seq hrun (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_) (.assign ?_ ?_))), rfl, ?_⟩
  iterate 5
    refine hR t (by omega) _ (Nat.le_of_ble_eq_true rfl) ?_
    try simp only [e₂]
    try simp only [write, List.headD, List.tail_cons, e₁]
    simp only [hS]
    have := Nat.mod_lt (2 ^ t) (by norm_num : 16 > 0)
    have := Nat.mod_lt (2 ^ (t - 1)) (by norm_num : 16 > 0)
    have := Int.emod_nonneg (shiftClipApprox v (x g) t) (by norm_num : (16 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (shiftClipApprox v (x g) t) (by norm_num : (0 : ℤ) < 16)
    bound_entries
  · refine hR t (by omega) _ (Nat.le_of_ble_eq_true rfl) ?_
    simp only [e₂]
    simp only [write, List.headD, List.tail_cons, e₁, eval_decodeExpr]
    simp only [hS, List.forall_mem_cons]
    have := Nat.mod_lt (2 ^ (t - 1)) (by norm_num : 16 > 0)
    have := Int.emod_nonneg (shiftClipApprox v (x g) t) (by norm_num : (16 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (shiftClipApprox v (x g) t) (by norm_num : (0 : ℤ) < 16)
    exact ⟨(decodeCode_lt _ _ _).le.trans (by omega), by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by simp⟩
  · rw [getD_write_self, code_diffDigit hdig]
    simp only [e₂]
    simp only [write, List.headD, List.tail_cons, e₁, eval_decodeExpr]
    exact decodeCode_congr rfl fun ht0 => by
      rw [shiftClipApprox_emod (hx g hg), show t - 1 + v + 4 = t + v + 3 by omega]

end Turing.CounterProgram.WithCalls.Digits
