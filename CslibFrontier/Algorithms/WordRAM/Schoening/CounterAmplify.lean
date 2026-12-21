/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.Schoening.Counter
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
public import CslibFrontier.Probability.PMF.RepeatUntil

/-!
# Generic multiword-counter one-sided amplification on the randomized word RAM

Factors the generic multiword-counter amplification loop and three-stage program composition shared
across randomized word RAM SAT algorithms (`Schoening`, `PPZ`, and `PPSZ`) without pulling in any
algorithm-specific trial body or trial-count arithmetic.

Given a binary counter decrement routine (`decCode`, typically `decCounter` or a renamed copy), a
randomized trial branch (`trialBranch`), and a caller-chosen loop invariant `Inv`,
`Cslib.Algorithms.WordRAM.Schoening.counterAmpLoop_law` proves that
`Cslib.Algorithms.WordRAM.Schoening.counterAmpLoop` has acceptance law
`Cslib.Probability.PMF.repeatUntil μ ok j` in `j * (Ttrial + 26) + 9 * ds.count 0 + 28`
instructions, amortizing the multiword counter decrements against the counter's zero digits.
`Cslib.Algorithms.WordRAM.Schoening.ampProgram_spec_of_stages` then composes deterministic setup
and trial-count stages with `flag ← one` and the loop into a compiled word RAM program
specification.

## Main definitions

* `Cslib.Algorithms.WordRAM.Schoening.setFlagFromOut`: branch updating `flag` from `out`.
* `Cslib.Algorithms.WordRAM.Schoening.counterAmpBody`,
  `Cslib.Algorithms.WordRAM.Schoening.counterAmpLoop`: generic multiword-counter amplification loop
  body and loop.
* `Cslib.Algorithms.WordRAM.Schoening.CounterAmpState`: loop-head state invariant pairing a caller
  invariant `Inv` with the binary counter digits and control registers.

## Main results

* `Cslib.Algorithms.WordRAM.Schoening.setFlagFromOut_exec`: exact `3`-instruction execution of
  `setFlagFromOut`.
* `Cslib.Algorithms.WordRAM.Schoening.counterAmpLoop_law`: exact `repeatUntil μ ok j` acceptance
  law and amortized instruction/randomness bounds for `counterAmpLoop`.
* `Cslib.Algorithms.WordRAM.Schoening.ampProgram_spec_of_stages`: three-stage compiled one-sided
  amplification program specification.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.Schoening

open Cslib.WordRAM Cslib.WordRAM.Block Cslib.Probability.PMF

/-- Set `flag` to `0` when `out = one` and to `1` otherwise. -/
def setFlagFromOut {B : Basis} {r : ℕ} (zero one flag out : Fin r) : Code B r :=
  .branch (.eq out one) (.op (.copy flag zero)) (.op (.copy flag one))

/-- Setting `flag` from `out`: with `zero = 0`, `one = 1`, and `out = if b then 1 else 0`,
`setFlagFromOut` sets `flag` to `if b then 0 else 1` in `3` instructions, leaving memory and all
other registers unchanged. -/
theorem setFlagFromOut_exec {B : Basis} {r w : ℕ} {zero one flag out : Fin r} {x : Data r}
    {b : Bool} (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hout : x.regs out = if b then 1 else 0) :
    ExecWithin w (setFlagFromOut (B := B) zero one flag out) x
      (x.set flag (if b then 0 else 1)) 3 := by
  unfold setFlagFromOut
  cases b with
  | true =>
    simpa only [↓reduceIte, hz] using
      (ExecWithin.branch_pos (B := B) (w := w) (cond := .eq out one)
        (by simp [Cond.holds_eq, hout, ho])
        (ExecWithin.copy (B := B) (w := w) (d := flag) (s := zero) (x := x))).mono (by omega)
  | false =>
    simpa only [Bool.false_eq_true, ↓reduceIte, ho] using
      ExecWithin.branch_neg (B := B) (w := w) (cond := .eq out one)
        (by simp [Cond.holds_eq, hout, ho])
        (ExecWithin.copy (B := B) (w := w) (d := flag) (s := one) (x := x))

/-- The body of a multiword-counter amplification loop: decrement the counter; stop (`flag ← zero`)
if it was zero, and otherwise run `trialBranch`. -/
def counterAmpBody {B : Basis} {r : ℕ} (decCode : Code B r) (found zero flag : Fin r)
    (trialBranch : Code B r) : Code B r :=
  .seq decCode (.branch (.eq found zero) (.op (.copy flag zero)) trialBranch)

/-- A multiword-counter amplification loop: run `counterAmpBody` while `zero < flag`. -/
def counterAmpLoop {B : Basis} {r : ℕ} (decCode : Code B r) (found zero flag : Fin r)
    (trialBranch : Code B r) : Code B r :=
  .loop (.lt zero flag) (counterAmpBody decCode found zero flag trialBranch)

/-- The loop-head state of a multiword-counter amplification loop: the caller's invariant `Inv`
holds, the binary digits `ds` of the remaining trial count are stored at address `base`, `zero = 0`,
`one = 1`, `flag = 1`, and `out = 0`. -/
structure CounterAmpState {r : ℕ} (zero one bBase bLen flag out : Fin r) (Inv : Data r → Prop)
    (base : ℕ) (ds : List ℕ) (x : Data r) : Prop where
  inv : Inv x
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  bBase_eq : x.regs bBase = base
  bLen_eq : x.regs bLen = ds.length
  digits : HoldsList base ds x.mem
  binary : ∀ d ∈ ds, d ≤ 1
  flag_eq : x.regs flag = 1
  out_eq : x.regs out = 0

/-- **A multiword-counter amplification loop** from a binary counter of value `j` has the law
`repeatUntil μ ok j`. Each trial costs `Ttrial + 26` instructions, amortized: the decrements are
paid for by the zero digits of the counter. -/
theorem counterAmpLoop_law {B : Basis} {r w Ttrial Rtrial base : ℕ} {α : Type}
    {zero one found bBase bLen flag out : Fin r}
    {decCode trialBranch : Code B r} {Inv Post : Data r → Prop}
    {obs : Data r → α} {ok : α → Bool} {μ : PMF α}
    (hdp_z : decCode.Preserves zero) (hdp_b : decCode.Preserves bBase)
    (hdp_l : decCode.Preserves bLen) (hdp_o : decCode.Preserves out)
    (hdec : ∀ ds (x : Data r), x.regs zero = 0 → x.regs one = 1 → x.regs bLen = ds.length →
      HoldsList (x.regs bBase) ds x.mem → Fits w (x.regs bBase + ds.length) →
      ∃ y, ExecWithin w decCode x y (9 * decSteps ds + 4) ∧
        HoldsList (x.regs bBase) (decDigits ds) y.mem ∧
        y.regs found = (if ∀ d ∈ ds, d = 0 then 0 else 1) ∧
        ∀ a < x.regs bBase, y.mem a = x.mem a)
    (hinv_dec : ∀ x y T, Inv x → ExecWithin w decCode x y T →
      (∀ a < base, y.mem a = x.mem a) → Inv y)
    (htrial : ∀ len y₁, Inv y₁ → y₁.regs bBase = base → y₁.regs bLen = len →
      ExecRandLaw w trialBranch y₁
        (fun y => Inv y ∧ (∀ a, base ≤ a → y.mem a = y₁.mem a) ∧
          y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs bBase = base ∧ y.regs bLen = len ∧
          y.regs out = (if ok (obs y) then 1 else 0) ∧
          y.regs flag = (if ok (obs y) then 0 else 1))
        Ttrial Rtrial obs μ)
    (hfail : ∀ y, Inv y → y.regs out = 0 → Post (y.set flag 0))
    (hsucc : ∀ y, Inv y → ok (obs y) = true → y.regs out = 1 → Post y) :
    ∀ (j : ℕ) (ds : List ℕ) (x : Data r),
      CounterAmpState zero one bBase bLen flag out Inv base ds x →
      Nat.ofDigits 2 ds = j → Fits w (base + ds.length) →
      ExecRandLaw w (counterAmpLoop decCode found zero flag trialBranch) x Post
        (j * (Ttrial + 26) + 9 * ds.count 0 + 28) (j * Rtrial)
        (fun y => decide (y.regs out = 1)) (repeatUntil μ ok j)
  | 0, ds, x, hx, hv, hfit => by
    have hfo : flag ≠ out :=
      fun h => Nat.one_ne_zero (hx.flag_eq.symm.trans ((congrArg x.regs h).trans hx.out_eq))
    have hz : ∀ d ∈ ds, d = 0 := (ofDigits_two_eq_zero_iff ds).mp hv
    have hc : (Cond.lt zero flag).Holds x := by simp [Cond.holds_lt, hx.zero_eq, hx.flag_eq]
    obtain ⟨y₁, hy₁, -, hf₁, hm₁⟩ := hdec ds x hx.zero_eq hx.one_eq hx.bLen_eq
      (hx.bBase_eq ▸ hx.digits) (hx.bBase_eq ▸ hfit)
    rw [hx.bBase_eq] at hm₁
    replace hf₁ : y₁.regs found = 0 := by rw [hf₁, ite_eq_left hz]
    have hz₁ : y₁.regs zero = 0 := (hy₁.regs_eq hdp_z).trans hx.zero_eq
    have ho₁ : y₁.regs out = 0 := (hy₁.regs_eq hdp_o).trans hx.out_eq
    have hbody : ExecWithin w (counterAmpBody decCode found zero flag trialBranch) x
        (y₁.set flag 0) (9 * decSteps ds + 4 + 2) :=
      hy₁.seq (ExecWithin.branch_pos (by simp [Cond.holds_eq, hf₁, hz₁])
        (by simpa only [hz₁] using
          ExecWithin.copy (B := B) (w := w) (d := flag) (s := zero) (x := y₁)))
    have hout : (y₁.set flag 0).regs out = 0 := by
      simp [Data.set_regs, Function.update_of_ne hfo.symm, ho₁]
    have h := ExecRandLaw.of_execWithin (f := fun y => decide (y.regs out = 1))
      (ExecWithin.loop_iter hc hbody (ExecWithin.loop_exit (by simp [Cond.holds_lt])))
      (hfail y₁ (hinv_dec x y₁ _ hx.inv hy₁ hm₁) ho₁)
    exact (h.congr_law (by simp [hout])).mono (fun _ h => h)
      (by linarith [decSteps_add_count_le ds]) (by simp)
  | j + 1, ds, x, hx, hv, hfit => by
    have hnz : ¬∀ d ∈ ds, d = 0 :=
      fun h => Nat.succ_ne_zero j (hv.symm.trans ((ofDigits_two_eq_zero_iff ds).mpr h))
    have hc : (Cond.lt zero flag).Holds x := by simp [Cond.holds_lt, hx.zero_eq, hx.flag_eq]
    obtain ⟨y₁, hy₁, hh₁, hf₁, hm₁⟩ := hdec ds x hx.zero_eq hx.one_eq hx.bLen_eq
      (hx.bBase_eq ▸ hx.digits) (hx.bBase_eq ▸ hfit)
    rw [hx.bBase_eq] at hh₁ hm₁
    replace hf₁ : y₁.regs found = 1 := by rw [hf₁, ite_eq_right hnz]
    have hv₁ : Nat.ofDigits 2 (decDigits ds) = j := by
      linarith [ofDigits_decDigits hx.binary (j.succ_pos.trans_eq hv.symm)]
    have hz₁ : y₁.regs zero = 0 := (hy₁.regs_eq hdp_z).trans hx.zero_eq
    have hb₁ : y₁.regs bBase = base := (hy₁.regs_eq hdp_b).trans hx.bBase_eq
    have hl₁ : y₁.regs bLen = ds.length := (hy₁.regs_eq hdp_l).trans hx.bLen_eq
    have hbody := ExecRandLaw.seq_det hy₁
      (ExecRandLaw.branch_neg (cond := .eq found zero) (pos := .op (.copy flag zero))
        (by simp [Cond.holds_eq, hf₁, hz₁])
        (htrial ds.length y₁ (hinv_dec x y₁ _ hx.inv hy₁ hm₁) hb₁ hl₁))
    have h := ExecRandLaw.loop_iter
      (κ := fun a => if ok a then PMF.pure true else repeatUntil μ ok j)
      (T₂ := j * (Ttrial + 26) + 9 * (decDigits ds).count 0 + 28) (R₂ := j * Rtrial)
      hc hbody fun y ⟨hinv, hmem, hyz, hyo₁, hyb, hyl, hyo, hyf⟩ => by
        by_cases he : ok (obs y) = true
        · simp only [he, ↓reduceIte] at hyo hyf ⊢
          refine ((ExecRandLaw.loop_exit (w := w)
            (body := counterAmpBody decCode found zero flag trialBranch)
            (f := fun y => decide (y.regs out = 1)) (by simp [Cond.holds_lt, hyz, hyf])
            (hsucc y hinv he hyo)).congr_law (by simp [hyo])).mono
            (fun _ h => h) (by omega) (Nat.zero_le _)
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at hyo hyf ⊢
          exact counterAmpLoop_law hdp_z hdp_b hdp_l hdp_o hdec hinv_dec htrial hfail
            hsucc j (decDigits ds) y
            ⟨hinv, hyz, hyo₁, hyb, by rw [hyl, length_decDigits],
              hh₁.frame fun a ha _ => hmem a ha, decDigits_digit_le hx.binary, hyf, hyo⟩
            hv₁ (length_decDigits ds ▸ hfit)
    refine (h.congr_law rfl).mono (fun _ h => h) ?_ ?_
    · linarith [decSteps_add_count_le ds, Nat.add_mul j 1 (Ttrial + 26)]
    · linarith [Nat.add_mul j 1 Rtrial]

/-- **Compiled three-stage one-sided amplification program.** Given deterministic setup and
trial-count stages followed by `flag ← one` and a randomized amplification loop `loop` whose
postcondition guarantees `out = 0` or `out = 1 ∧ Good y` and whose acceptance bit has law `μ`, the
compiled program halts within any budget `T' ≥ Tsetup + Tcount + Tloop + 2`, makes at most
`Rcalls` `rand` calls, only halts with `0` or with `1` certifying `Good`, and has acceptance law
`μ`. -/
theorem ampProgram_spec_of_stages {B : Basis} {r w Tsetup Tcount Tloop T' Rcalls : ℕ}
    {setup count loop : Code B r} {one flag out : Fin r}
    {inp : List ℕ} {y₀ y₁ : Data r} {Post Good : Data r → Prop} {μ : PMF Bool}
    (hsetup : ExecWithin w setup (.init inp) y₀ Tsetup)
    (hcount : ExecWithin w count y₀ y₁ Tcount)
    (hone : y₁.regs one = 1)
    (hloop : ExecRandLaw w loop (y₁.set flag 1) Post Tloop Rcalls
      (fun y => decide (y.regs out = 1)) μ)
    (hgood : ∀ y, Post y → y.regs out = 0 ∨ (y.regs out = 1 ∧ Good y))
    (hT : Tsetup + Tcount + Tloop + 2 ≤ T') :
    RandHaltsWithin w
      ((Code.seq setup (Code.seq count (Code.seq (.op (.copy flag one)) loop))).program out)
      (.init inp) T' ∧
    RandCallsBounded w
      ((Code.seq setup (Code.seq count (Code.seq (.op (.copy flag one)) loop))).program out)
      (.init inp) T' Rcalls ∧
    (∀ cfg ∈ (runRand w
        ((Code.seq setup (Code.seq count (Code.seq (.op (.copy flag one)) loop))).program out)
        T' (.running (.init inp))).support,
      ∃ v d, cfg = .halted v d ∧ (v = 0 ∨ (v = 1 ∧ Good d))) ∧
    (evalRand w
      ((Code.seq setup (Code.seq count (Code.seq (.op (.copy flag one)) loop))).program out)
      T' (.init inp)).map RandCfg.accepts = μ := by
  have hfl : ExecWithin w (.op (.copy flag one) : Code B r) y₁ (y₁.set flag 1) 1 := by
    simpa only [hone] using ExecWithin.copy (B := B) (w := w) (d := flag) (s := one) (x := y₁)
  have hall :=
    ExecRandLaw.seq_det hsetup (ExecRandLaw.seq_det hcount (ExecRandLaw.seq_det hfl hloop))
  obtain ⟨hhalt, hcalls, hpost, hlaw⟩ :=
    hall.program out (T' := T') (by omega) RandCfg.accepts fun _ _ => rfl
  exact ⟨hhalt, hcalls, fun cfg hcfg =>
    let ⟨d, hcfg', hd⟩ := hpost cfg hcfg
    ⟨d.regs out, d, hcfg', hgood d hd⟩, hlaw⟩

end Cslib.Algorithms.WordRAM.Schoening
