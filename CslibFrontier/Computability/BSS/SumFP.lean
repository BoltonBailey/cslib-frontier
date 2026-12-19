/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.Machine
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle
public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.GroupTheory.Perm.Fin
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Ring

/-!
# Explicit uniform BSS witnesses for `permFamily` and `hcFamily` in `SumFP_BSS`

Constructs explicit uniform `O(n²)` Blum–Shub–Smale register machines (`Cslib.BSS.ryserBSSMachine`
and `Cslib.BSS.hcBSSMachine`) placing the permanent family `permFamily K` and the Hamiltonian-cycle
family `hcFamily K` in Bürgisser's uniform Boolean-sum counting class `SumFP_BSS K` over every
field `K` ([Burgisser2000]).

## Main definitions

* `Cslib.Circuits.Arithmetic.PolynomialFamily.toFieldFuncFamily`: canonical coercion of a
  `PolynomialFamily K` to a `FieldFuncFamily K`.
* `Cslib.BSS.ryserBSSMachine`, `Cslib.BSS.hcBSSMachine`: explicit uniform `O(n²)` BSS witness
  machines for Ryser's permanent formula and the Hamiltonian-cycle polynomial.

## Main results

* `Cslib.BSS.permFamily_mem_SumFP_BSS`: `(permFamily K).toFieldFuncFamily ∈ SumFP_BSS K`.
* `Cslib.BSS.hcFamily_mem_SumFP_BSS`: `(hcFamily K).toFieldFuncFamily ∈ SumFP_BSS K`.

## References

* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
  (Boolean-sum counting class `∑·FP_K`)
-/

public section

namespace Cslib.BSS

open Cslib.Circuits.Arithmetic MvPolynomial Finset

universe u

/-- Canonical coercion of a polynomial family `f : PolynomialFamily K` to its pointwise
`FieldFuncFamily K`. -/
@[expose] noncomputable def
    _root_.Cslib.Circuits.Arithmetic.PolynomialFamily.toFieldFuncFamily
    {K : Type u} [CommSemiring K]
    (f : PolynomialFamily K) : FieldFuncFamily K where
  dim := f.vars
  eval n x := MvPolynomial.eval x (f.poly n)

/-! ### Shared execution, tape, and loop combinators for uniform `SumFP_BSS` witnesses -/

private theorem mem_SumFP_BSS_of_sq_witness {K : Type u} [Field K]
    (poly : ∀ n, MvPolynomial (Fin (n * n)) K) (M : BSSMachine K) (c : ℕ)
    (v : ∀ n, (Fin (n * n) → K) → (Fin (n * n) → Bool) → K)
    (hrun : ∀ n (x : Fin (n * n) → K) (e : Fin (n * n) → Bool),
      M.run (c * (n * n + 1)) (Fin.append x (boolToField e)) = .halted (v n x e))
    (hsum : ∀ n (x : Fin (n * n) → K),
      MvPolynomial.eval x (poly n) = ∑ e : Fin (n * n) → Bool, v n x e) :
    (⟨fun n => n * n, poly⟩ : PolynomialFamily K).toFieldFuncFamily ∈ SumFP_BSS K := by
  refine ⟨PolynomiallyBounded.id.mul PolynomiallyBounded.id, Polynomial.X, M,
    fun m => c * (m + 1), PolynomiallyBounded.of_forall_le c 1 (fun _ => by simp),
    fun n x => ?_⟩
  exact sumFP_witness_of_eq Polynomial.eval_X ⟨v n x, hrun n x, hsum n x⟩

private theorem reachIn_idxZero_pair {K : Type u} [Field K] {nw ni : ℕ}
    {prog : List (BSSInstr K nw ni EqBranch)} {pc : ℕ} {r₁ r₂ : Fin ni}
    {work : Fin nw → K} {tape : ℕ → K} {idx : Fin ni → ℕ}
    (hp0 : prog[pc]? = some (.idxZero r₁)) (hp1 : prog[pc + 1]? = some (.idxZero r₂)) :
    (⟨nw, ni, prog⟩ : BSSMachine K).ReachIn 2 ⟨pc, work, tape, idx⟩
      ⟨pc + 2, work, tape, Function.update (Function.update idx r₁ 0) r₂ 0⟩ :=
  ⟨_, BSSMachine.step_of_eq hp0 rfl, _, BSSMachine.step_of_eq hp1 rfl, rfl⟩

private theorem runFrom_one_halted_of_eq {K : Type u} [Field K] {nw ni : ℕ}
    {prog : List (BSSInstr K nw ni EqBranch)} {st : BSSState K nw ni} {out : Fin nw}
    (hp : prog[st.pc]? = some (.halt out)) :
    (⟨nw, ni, prog⟩ : BSSMachine K).runFrom 1 st = .halted (st.work out) := by
  rw [BSSMachine.runFrom, BSSMachine.step_of_eq_halted hp rfl]

private theorem step_idxBranchEq_true {K : Type u} [Field K] {nw ni pc target : ℕ}
    {prog : List (BSSInstr K nw ni EqBranch)} {a b : Fin ni} {w : Fin nw → K} {tape : ℕ → K}
    {idx : Fin ni → ℕ} (hp : prog[pc]? = some (.idxBranchEq a b target)) (heq : idx a = idx b) :
    BSSMachine.step ⟨nw, ni, prog⟩ ⟨pc, w, tape, idx⟩ = .next ⟨target, w, tape, idx⟩ :=
  BSSMachine.step_of_eq hp (by simp [BSSInstr.exec, heq])

private theorem step_idxBranchEq_false {K : Type u} [Field K] {nw ni pc target : ℕ}
    {prog : List (BSSInstr K nw ni EqBranch)} {a b : Fin ni} {w : Fin nw → K} {tape : ℕ → K}
    {idx : Fin ni → ℕ} (hp : prog[pc]? = some (.idxBranchEq a b target)) (hne : idx a ≠ idx b) :
    BSSMachine.step ⟨nw, ni, prog⟩ ⟨pc, w, tape, idx⟩ = .next ⟨pc + 1, w, tape, idx⟩ :=
  BSSMachine.step_of_eq hp (by simp [BSSInstr.exec, hne])

private theorem step_branchZero_true {K : Type u} [Field K] {nw ni pc target : ℕ}
    {prog : List (BSSInstr K nw ni EqBranch)} {a : Fin nw} {w : Fin nw → K} {tape : ℕ → K}
    {idx : Fin ni → ℕ} (hp : prog[pc]? = some (.branch .zero a target)) (hz : w a = 0) :
    BSSMachine.step ⟨nw, ni, prog⟩ ⟨pc, w, tape, idx⟩ = .next ⟨target, w, tape, idx⟩ :=
  BSSMachine.step_of_eq hp (by simp [BSSInstr.exec, hz])

private theorem step_branchZero_false {K : Type u} [Field K] {nw ni pc target : ℕ}
    {prog : List (BSSInstr K nw ni EqBranch)} {a : Fin nw} {w : Fin nw → K} {tape : ℕ → K}
    {idx : Fin ni → ℕ} (hp : prog[pc]? = some (.branch .zero a target)) (hnz : w a ≠ 0) :
    BSSMachine.step ⟨nw, ni, prog⟩ ⟨pc, w, tape, idx⟩ = .next ⟨pc + 1, w, tape, idx⟩ :=
  BSSMachine.step_of_eq hp (by simp [BSSInstr.exec, hnz])

private theorem bss_forLoop {K : Type u} [Field K] {nw ni : ℕ}
    (prog : List (BSSInstr K nw ni EqBranch)) (lo hi pcStart stepBound : ℕ) (hlo : lo ≤ hi)
    (tape : ℕ → K) (Inv : ℕ → (Fin nw → K) → (Fin ni → ℕ) → Prop)
    (hstep : ∀ k, lo ≤ k → k < hi → ∀ w idx, Inv k w idx →
      ∃ t ≤ stepBound, ∃ w' idx',
        (⟨nw, ni, prog⟩ : BSSMachine K).ReachIn t ⟨pcStart, w, tape, idx⟩
          ⟨pcStart, w', tape, idx'⟩ ∧ Inv (k + 1) w' idx')
    (w : Fin nw → K) (idx : Fin ni → ℕ) (hinit : Inv lo w idx) :
    ∃ t ≤ stepBound * (hi - lo), ∃ w' idx', Inv hi w' idx' ∧
      (⟨nw, ni, prog⟩ : BSSMachine K).ReachIn t ⟨pcStart, w, tape, idx⟩
        ⟨pcStart, w', tape, idx'⟩ := by
  have go : ∀ k, lo ≤ k → k ≤ hi → ∀ w idx, Inv k w idx →
      ∃ t ≤ stepBound * (hi - k), ∃ w' idx', Inv hi w' idx' ∧
        (⟨nw, ni, prog⟩ : BSSMachine K).ReachIn t ⟨pcStart, w, tape, idx⟩
          ⟨pcStart, w', tape, idx'⟩ := by
    intro k hlk hk
    induction hrem : hi - k generalizing k with
    | zero =>
      intro w idx hinv
      obtain rfl : k = hi := by omega
      exact ⟨0, Nat.zero_le _, w, idx, hinv, rfl⟩
    | succ r ih =>
      intro w idx hinv
      obtain ⟨t1, ht1, w1, idx1, hr1, hinv1⟩ := hstep k hlk (by omega) w idx hinv
      obtain ⟨t2, ht2, w', idx', hinv', hr2⟩ :=
        ih (k + 1) (by omega) (by omega) (by omega) w1 idx1 hinv1
      have hmul : stepBound * (r + 1) = stepBound * r + stepBound := Nat.mul_succ stepBound r
      exact ⟨t1 + t2, by omega, w', idx', hinv', hr1.trans hr2⟩
  exact go lo le_rfl hlo w idx hinit

private theorem bss_forLoop_exit {K : Type u} [Field K] {nw ni : ℕ}
    (prog : List (BSSInstr K nw ni EqBranch)) (lo hi pcStart pcExit stepBound : ℕ) (hlo : lo ≤ hi)
    (tape : ℕ → K) (Inv : ℕ → (Fin nw → K) → (Fin ni → ℕ) → Prop)
    (hdone : ∀ w idx, Inv hi w idx →
      BSSMachine.step ⟨nw, ni, prog⟩ ⟨pcStart, w, tape, idx⟩ = .next ⟨pcExit, w, tape, idx⟩)
    (hstep : ∀ k, lo ≤ k → k < hi → ∀ w idx, Inv k w idx →
      ∃ t ≤ stepBound, ∃ w' idx',
        (⟨nw, ni, prog⟩ : BSSMachine K).ReachIn t ⟨pcStart, w, tape, idx⟩
          ⟨pcStart, w', tape, idx'⟩ ∧ Inv (k + 1) w' idx')
    (w : Fin nw → K) (idx : Fin ni → ℕ) (hinit : Inv lo w idx) :
    ∃ t ≤ stepBound * (hi - lo) + 1, ∃ w' idx', Inv hi w' idx' ∧
      (⟨nw, ni, prog⟩ : BSSMachine K).ReachIn t ⟨pcStart, w, tape, idx⟩
        ⟨pcExit, w', tape, idx'⟩ := by
  obtain ⟨t, ht, w', idx', hinv', hr⟩ := bss_forLoop prog lo hi pcStart stepBound hlo tape Inv
    hstep w idx hinit
  exact ⟨t + 1, by omega, w', idx', hinv', hr.trans ⟨_, hdone w' idx' hinv', rfl⟩⟩

private theorem initState_tape_sq {K : Type u} [Zero K] [One K] {M : BSSMachine K} {m : ℕ}
    (x : Fin (m * m) → K) (e : Fin (m * m) → Bool) :
    let st0 := M.initState (Fin.append x (boolToField e))
    (∀ j : Fin (m * m), st0.tape (m * m + j.val) = boolToField e j) ∧
    (∀ i u : Fin m,
      st0.tape (m * m + i.val * m + u.val) = if e (finProdFinEquiv (i, u)) then 1 else 0) ∧
    (∀ u v : Fin m, st0.tape (u.val * m + v.val) = x (finProdFinEquiv (u, v))) := by
  intro st0
  have he (j : Fin (m * m)) : st0.tape (m * m + j.val) = boolToField e j := by
    have h : (⟨m * m + j.val, Nat.add_lt_add_left j.isLt _⟩ : Fin (m * m + m * m)) =
        Fin.natAdd (m * m) j := Fin.ext rfl
    simp only [st0, BSSMachine.initState, Nat.add_lt_add_left j.isLt, ↓reduceDIte, h,
      Fin.append_right]
  refine ⟨he, fun i u => ?_, fun u v => ?_⟩
  · rw [Nat.add_assoc]
    simpa only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.mul_comm, Nat.add_comm, boolToField] using
      he (finProdFinEquiv (i, u))
  · have hlt : u.val * m + v.val < m * m + m * m := by nlinarith [u.isLt, v.isLt]
    have h : (⟨u.val * m + v.val, hlt⟩ : Fin (m * m + m * m)) =
        Fin.castAdd (m * m) (finProdFinEquiv (u, v)) :=
      Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
    simp only [st0, BSSMachine.initState, hlt, ↓reduceDIte, h, Fin.append_left]

private theorem bss_findN_init {K : Type u} [Field K] {nw ni : ℕ}
    {prog : List (BSSInstr K nw ni EqBranch)} {r0 r1 r2 r5 : Fin ni}
    (hr0 : r0.val = 0) (hdist : r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r5 ∧ r1 ≠ r2 ∧ r1 ≠ r5 ∧ r2 ≠ r5)
    (hp0 : prog[0]? = some (.idxAdd r5 r2 r2)) (hp1 : prog[1]? = some (.idxBranchEq r5 r0 7))
    (hp2 : prog[2]? = some (.idxAdd r2 r2 r1)) (hp3 : prog[3]? = some (.idxAdd r2 r2 r1))
    (hp4 : prog[4]? = some (.idxInc r2)) (hp5 : prog[5]? = some (.idxInc r1))
    (hp6 : prog[6]? = some (.goto 0)) {n : ℕ} (x : Fin (n * n) → K) (e : Fin (n * n) → Bool) :
    let st0 : BSSState K nw ni :=
      (⟨nw, ni, prog⟩ : BSSMachine K).initState (Fin.append x (boolToField e))
    ∃ t ≤ 7 * n + 2, ∃ idx' : Fin ni → ℕ,
      idx' r0 = n * n + n * n ∧ idx' r1 = n ∧ idx' r2 = n * n ∧
      (⟨nw, ni, prog⟩ : BSSMachine K).ReachIn t st0 ⟨7, st0.work, st0.tape, idx'⟩ := by
  intro st0
  rcases hdist with ⟨h01, h02, h05, h12, h15, h25⟩
  have h1ne : r1.val ≠ 0 := fun h => h01 (Fin.ext (hr0.trans h.symm))
  have h2ne : r2.val ≠ 0 := fun h => h02 (Fin.ext (hr0.trans h.symm))
  let Inv (k : ℕ) (w : Fin nw → K) (f : Fin ni → ℕ) : Prop :=
    w = st0.work ∧ f r0 = n * n + n * n ∧ f r1 = k ∧ f r2 = k * k
  obtain ⟨t, ht, w', idx1, ⟨hw', hf0, hf1, hf2⟩, hr⟩ := bss_forLoop prog 0 n 0 7 (Nat.zero_le n)
    st0.tape Inv
    (fun k _ hlt w f hinv => by
      rcases hinv with ⟨rfl, f0, f1, f2⟩
      have hne : k * k + k * k ≠ n * n + n * n := by nlinarith
      refine ⟨7, le_rfl, st0.work, _,
        ⟨_, BSSMachine.step_of_eq hp0 rfl,
         _, step_idxBranchEq_false hp1 (by simp [h05, f0, f2, hne]),
         _, BSSMachine.step_of_eq hp2 rfl, _, BSSMachine.step_of_eq hp3 rfl,
         _, BSSMachine.step_of_eq hp4 rfl, _, BSSMachine.step_of_eq hp5 rfl,
         _, BSSMachine.step_of_eq hp6 rfl, rfl⟩, ?_⟩
      refine ⟨rfl, by simp [h01, h02, h05, f0], by simp [h12, h15, f1], ?_⟩
      update_simp
      rw [f1, f2]
      ring)
    st0.work st0.idx
    ⟨rfl, by simp [st0, BSSMachine.initState, hr0],
      by simp [st0, BSSMachine.initState, h1ne], by simp [st0, BSSMachine.initState, h2ne]⟩
  subst hw'
  refine ⟨t + 2, by omega, Function.update idx1 r5 (idx1 r2 + idx1 r2),
    by simp [h05, hf0], by simp [h15, hf1], by simp [h25, hf2],
    hr.trans
      ⟨_, BSSMachine.step_of_eq hp0 rfl,
       _, step_idxBranchEq_true hp1 (by simp [h05, hf0, hf2]), rfl⟩⟩

section UniformSumFPMachines

/-! #### 6.1 Uniform Ryser witness machine (`permFamily K ∈ SumFP_BSS K`) -/

/-- Explicit uniform `BSSMachine K` evaluating the padded Ryser inner witness on input
`(X, e) : Fin (n * n + n * n) → K` in `O(n²)` steps with zero divisions: outputs
`(∏_{n ≤ j < n²} (1 - e j)) * (∏_{j < n} (2 * e j - 1)) * ∏_{i < n} ∑_{j < n} e j * X (i, j)`,
which equals `0` if any padding bit `e_j` (`n ≤ j < n²`) is `1` and the Ryser witness otherwise.
Work registers (`Fin 4`): `0 = acc`, `1 = rowSum`, `2 = term`, `3 = tmp`.
Index registers (`Fin 7`): `0 = N`, `1 = n`, `2 = sq`, `3 = i`, `4 = j`, `5 = ptr`, `6 = rowBase`.
-/
@[expose] def ryserBSSMachine (K : Type u) [Ring K] : BSSMachine K where
  numWork := 4
  numIdx := 7
  prog := [
    -- Phase 1 (0..6): recover `n` and `sq = n * n` from `N = n * n + n * n`.
    .idxAdd 5 2 2,        -- 0: ptr := sq + sq
    .idxBranchEq 5 0 7,   -- 1: if ptr = N goto 7
    .idxAdd 2 2 1,        -- 2: sq := sq + n
    .idxAdd 2 2 1,        -- 3: sq := sq + n
    .idxInc 2,            -- 4: sq := sq + 1
    .idxInc 1,            -- 5: n := n + 1
    .goto 0,              -- 6
    -- Phase 1b (7..16): acc := ∏_{n ≤ j < sq} (1 - tape[sq + j])
    .constLoad 0 1,       -- 7: acc := 1
    .idxCopy 4 1,         -- 8: j := n
    .idxBranchEq 4 2 17,  -- 9: if j = sq goto 17
    .idxAdd 5 2 4,        -- 10: ptr := sq + j
    .load 2 5,            -- 11: term := tape[sq + j]
    .constLoad 3 1,       -- 12: tmp := 1
    .arith .sub 2 3 2,    -- 13: term := 1 - term
    .arith .mul 0 0 2,    -- 14: acc := acc * term
    .idxInc 4,            -- 15: j := j + 1
    .goto 9,              -- 16
    -- Phase 2 (17..27): acc *= ∏_{j < n} (2 * tape[sq + j] - 1)
    .idxZero 4,           -- 17: j := 0
    .idxBranchEq 4 1 28,  -- 18: if j = n goto 28
    .idxAdd 5 2 4,        -- 19: ptr := sq + j
    .load 2 5,            -- 20: term := tape[sq + j]
    .constLoad 3 2,       -- 21: tmp := 2
    .arith .mul 2 3 2,    -- 22: term := 2 * term
    .constLoad 3 1,       -- 23: tmp := 1
    .arith .sub 2 2 3,    -- 24: term := term - 1
    .arith .mul 0 0 2,    -- 25: acc := acc * term
    .idxInc 4,            -- 26: j := j + 1
    .goto 18,             -- 27
    -- Phase 3 (28..46): for i = 0..n-1, acc *= ∑_{j < n} tape[sq + j] * tape[i * n + j]
    .idxZero 3,           -- 28: i := 0
    .idxZero 6,           -- 29: rowBase := 0
    .idxBranchEq 3 1 46,  -- 30: if i = n goto 46
    .constLoad 1 0,       -- 31: rowSum := 0
    .idxZero 4,           -- 32: j := 0
    .idxBranchEq 4 1 42,  -- 33: if j = n goto 42
    .idxAdd 5 2 4,        -- 34: ptr := sq + j
    .load 2 5,            -- 35: term := tape[sq + j]
    .idxAdd 5 6 4,        -- 36: ptr := rowBase + j
    .load 3 5,            -- 37: tmp := tape[rowBase + j]
    .arith .mul 2 2 3,    -- 38: term := term * tmp
    .arith .add 1 1 2,    -- 39: rowSum := rowSum + term
    .idxInc 4,            -- 40: j := j + 1
    .goto 33,             -- 41
    .arith .mul 0 0 1,    -- 42: acc := acc * rowSum
    .idxAdd 6 6 1,        -- 43: rowBase := rowBase + n
    .idxInc 3,            -- 44: i := i + 1
    .goto 30,             -- 45
    .halt 0               -- 46: halt acc
  ]

private theorem ryser_signLoop {K : Type u} [Field K] (n : ℕ) (tape : ℕ → K)
    (work : Fin 4 → K) (idx : Fin 7 → ℕ)
    (h1 : idx 1 = n) (h2 : idx 2 = n * n) :
    ∃ t ≤ 8 * (n * n - n) + 10 * n + 5, ∃ (work' : Fin 4 → K) (idx' : Fin 7 → ℕ),
      work' 0 = (∏ j ∈ Finset.Ico n (n * n), (1 - tape (n * n + j))) *
        ∏ j ∈ Finset.range n, (2 * tape (n * n + j) - 1) ∧
      idx' 1 = n ∧ idx' 2 = n * n ∧
      (ryserBSSMachine K).ReachIn t ⟨7, work, tape, idx⟩ ⟨28, work', tape, idx'⟩ := by
  set w0 : Fin 4 → K := Function.update work 0 1
  set idx0 : Fin 7 → ℕ := Function.update idx 4 (idx 1)
  obtain ⟨t1, ht1, w1, idx1, ⟨hw1, h1_1, h1_2, _⟩, hpad⟩ :=
    bss_forLoop_exit (nw := 4) (ni := 7) (ryserBSSMachine K).prog n (n * n) 9 17 8 (by nlinarith)
      tape (fun k w f => w 0 = ∏ j ∈ Finset.Ico n k, (1 - tape (n * n + j)) ∧
        f 1 = n ∧ f 2 = n * n ∧ f 4 = k)
      (fun w f ⟨_, _, f2, f4⟩ => step_idxBranchEq_true rfl (by rw [f2, f4]))
      (fun k hnk hlt w f ⟨hw, f1, f2, f4⟩ => by
        refine ⟨8, le_rfl, _, _,
          ⟨_, step_idxBranchEq_false rfl (by grind),
           _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
           _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
           _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
           _, BSSMachine.step_of_eq rfl rfl, rfl⟩,
          ?_, by simp [f1, f2, f4]⟩
        have hIco : Finset.Ico n (k + 1) = insert k (Finset.Ico n k) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hIco, Finset.prod_insert (by simp), mul_comm, ← hw]
        simp [f2, f4])
      w0 idx0 (by simp [w0, idx0, h1, h2])
  obtain ⟨t2, ht2, w2, idx3, ⟨hw2, h2_1, h2_2, _⟩, hsign⟩ :=
    bss_forLoop_exit (nw := 4) (ni := 7) (ryserBSSMachine K).prog 0 n 18 28 10 (Nat.zero_le n) tape
      (fun k w f => w 0 = w1 0 * ∏ j ∈ Finset.range k, (2 * tape (n * n + j) - 1) ∧
        f 1 = n ∧ f 2 = n * n ∧ f 4 = k)
      (fun w f ⟨_, f1, _, f4⟩ => step_idxBranchEq_true rfl (by rw [f1, f4]))
      (fun k _ hlt w f ⟨hw, f1, f2, f4⟩ => by
        refine ⟨10, le_rfl, _, _,
          ⟨_, step_idxBranchEq_false rfl (by grind),
           _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
           _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
           _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
           _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
           _, BSSMachine.step_of_eq rfl rfl, rfl⟩,
          ?_, by simp [f1, f2, f4]⟩
        rw [Finset.prod_range_succ, ← mul_assoc, ← hw]
        simp [f2, f4])
      w1 (Function.update idx1 4 0) (by simp [h1_1, h1_2])
  have hsetup : (ryserBSSMachine K).ReachIn 2 ⟨7, work, tape, idx⟩ ⟨9, w0, tape, idx0⟩ :=
    ⟨_, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩
  have hzero4 : (ryserBSSMachine K).ReachIn 1 ⟨17, w1, tape, idx1⟩
      ⟨18, w1, tape, Function.update idx1 (4 : Fin 7) 0⟩ :=
    ⟨_, BSSMachine.step_of_eq rfl rfl, rfl⟩
  exact ⟨2 + t1 + 1 + t2, by omega, w2, idx3, by rw [hw2, hw1], h2_1, h2_2,
    ((hsetup.trans hpad).trans hzero4).trans hsign⟩

private theorem ryser_outerLoop {K : Type u} [Field K] (n : ℕ) (tape : ℕ → K)
    (work : Fin 4 → K) (idx : Fin 7 → ℕ)
    (h1 : idx 1 = n) (h2 : idx 2 = n * n) (h3 : idx 3 = 0) (h6 : idx 6 = 0) :
    ∃ t ≤ (9 * n + 8) * n + 1, ∃ (work' : Fin 4 → K) (idx' : Fin 7 → ℕ),
      work' 0 = work 0 *
        ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range n, tape (n * n + j) * tape (i * n + j) ∧
      (ryserBSSMachine K).ReachIn t ⟨30, work, tape, idx⟩ ⟨46, work', tape, idx'⟩ := by
  obtain ⟨t, ht, work', idx', ⟨hw', _⟩, hr⟩ :=
    bss_forLoop_exit (nw := 4) (ni := 7) (ryserBSSMachine K).prog 0 n 30 46 (9 * n + 8)
      (Nat.zero_le n) tape
      (fun k w f => w 0 = work 0 * ∏ i ∈ Finset.range k,
        ∑ j ∈ Finset.range n, tape (n * n + j) * tape (i * n + j) ∧
        f 1 = n ∧ f 2 = n * n ∧ f 3 = k ∧ f 6 = k * n)
      (fun w f ⟨_, f1, _, f3, _⟩ => step_idxBranchEq_true rfl (by rw [f1, f3]))
      (fun i _ hlt w f ⟨hw, f1, f2, f3, f6⟩ => by
        set w0 : Fin 4 → K := Function.update w 1 0
        set f0 : Fin 7 → ℕ := Function.update f 4 0
        have hpre : (ryserBSSMachine K).ReachIn 3 ⟨30, w, tape, f⟩ ⟨33, w0, tape, f0⟩ :=
          ⟨_, step_idxBranchEq_false rfl (by grind),
           _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩
        obtain ⟨ti, hti, w1, idx1, ⟨hw10, hw11, f1', f2', f3', _, f6'⟩, hinner⟩ :=
          bss_forLoop_exit (nw := 4) (ni := 7) (ryserBSSMachine K).prog 0 n 33 42 9 (Nat.zero_le n)
            tape (fun j w' g => w' 0 = w 0 ∧
              w' 1 = ∑ u ∈ Finset.range j, tape (n * n + u) * tape (i * n + u) ∧
              g 1 = n ∧ g 2 = n * n ∧ g 3 = i ∧ g 4 = j ∧ g 6 = i * n)
            (fun w' g ⟨_, _, g1, _, _, g4, _⟩ => step_idxBranchEq_true rfl (by rw [g1, g4]))
            (fun j _ hj w' g ⟨gw0, gw1, g1, g2, g3, g4, g6⟩ => by
              refine ⟨9, le_rfl, _, _,
                ⟨_, step_idxBranchEq_false rfl (by grind),
                 _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
                 _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
                 _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
                 _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩,
                by simp [gw0], ?_, by simp [g1, g2, g3, g4, g6]⟩
              rw [Finset.sum_range_succ, ← gw1]
              simp [g2, g4, g6])
            w0 f0 (by simp [w0, f0, f1, f2, f3, f6])
        refine ⟨3 + ti + 4, by omega, _, _,
          (hpre.trans hinner).trans
            ⟨_, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
             _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩,
          ?_, by simp [f1'], by simp [f2'], by simp [f3'], ?_⟩
        · rw [Finset.prod_range_succ, ← mul_assoc, ← hw]
          simp [hw10, hw11]
        · update_simp
          rw [f6', f1']
          ring)
      work idx ⟨by simp, h1, h2, h3, by simpa using h6⟩
  exact ⟨t, by simpa only [Nat.sub_zero] using ht, work', idx', hw', hr⟩

/-- **Uniform BSS membership of the permanent in Bürgisser's `∑·FP_K`:** over every field `K`,
`(permFamily K).toFieldFuncFamily ∈ SumFP_BSS K`, witnessed by the explicit uniform `O(n²)`-time
machine `ryserBSSMachine K` with polynomial witness length `w = X` (`n²` bits, multiplicatively
zero-checked on padding indices `n ≤ j < n²`). -/
theorem permFamily_mem_SumFP_BSS (K : Type u) [Field K] :
    (permFamily K).toFieldFuncFamily ∈ SumFP_BSS K := by
  refine mem_SumFP_BSS_of_sq_witness (fun n => (genericMatrix K n).permanent)
    (ryserBSSMachine K) 80 (fun n x e =>
      if ∀ j : Fin (n * n), n ≤ j.val → e j = false then
        (∏ j : Fin n, (2 * boolToField e ⟨j.val, by nlinarith [j.isLt]⟩ - 1)) *
          ∏ i : Fin n, ∑ j : Fin n,
            boolToField e ⟨j.val, by nlinarith [j.isLt]⟩ * x (finProdFinEquiv (i, j))
      else 0) (fun n x e => ?_) (fun n x => ?_)
  · set st0 : BSSState K 4 7 := (ryserBSSMachine K).initState (Fin.append x (boolToField e))
    obtain ⟨t1, ht1, idx1, _, h1_1, h1_2, hfind⟩ :=
      bss_findN_init (nw := 4) (ni := 7) (prog := (ryserBSSMachine K).prog)
        (r0 := 0) (r1 := 1) (r2 := 2) (r5 := 5) rfl (by decide) rfl rfl rfl rfl rfl rfl rfl x e
    obtain ⟨t2, ht2, w2, idx3, hw20, h3_1, h3_2, hsign⟩ :=
      ryser_signLoop n st0.tape st0.work idx1 h1_1 h1_2
    obtain ⟨t3, ht3, w3, _, hw30, houter⟩ :=
      ryser_outerLoop n st0.tape w2 (Function.update (Function.update idx3 3 0) 6 0)
        (by simp [h3_1]) (by simp [h3_2]) (by simp) (by simp)
    obtain ⟨htape_e, _, htape_x⟩ := initState_tape_sq (M := ryserBSSMachine K) x e
    refine (BSSMachine.runFrom_halted_mono
      ((BSSMachine.runFrom_add_of_reachIn
        (((hfind.trans hsign).trans (reachIn_idxZero_pair rfl rfl)).trans houter)).trans
        (runFrom_one_halted_of_eq rfl))
      (by nlinarith [Nat.sub_le (n * n) n])).trans (congrArg BSSOutcome.halted ?_)
    dsimp only
    rw [hw30, hw20]
    dsimp only [st0]
    split_ifs with hpad
    · rw [Finset.prod_eq_one fun j hj => by
          simp [htape_e ⟨j, (Finset.mem_Ico.1 hj).2⟩, boolToField,
            hpad ⟨j, (Finset.mem_Ico.1 hj).2⟩ (Finset.mem_Ico.1 hj).1],
        one_mul]
      simp only [← Fin.prod_univ_eq_prod_range, ← Fin.sum_univ_eq_sum_range]
      congr 1
      · exact Finset.prod_congr rfl fun j _ => by rw [htape_e ⟨j.val, by nlinarith [j.isLt]⟩]
      · exact Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [htape_e ⟨j.val, by nlinarith [j.isLt]⟩, htape_x i j]
    · obtain ⟨j, hj, hne⟩ : ∃ j : Fin (n * n), n ≤ j.val ∧ e j ≠ false := by simpa using hpad
      rw [Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨hj, j.isLt⟩)
          (by simp [htape_e j, boolToField, Bool.eq_true_of_not_eq_false hne]),
        zero_mul, zero_mul]
  · rw [← booleanSum_ryserPoly (R := K) n, booleanSum, map_sum, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun e _ j => if hj : j.val < n then e ⟨j.val, hj⟩ else false)
      (fun e _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
        simp [show ¬ j.val < n by omega]⟩)
      (fun e₁ _ e₂ _ h => funext fun j => by
        simpa [j.isLt] using congrFun h ⟨j.val, by nlinarith [j.isLt]⟩)
      (fun e he => ⟨fun j => e ⟨j.val, by nlinarith [j.isLt]⟩, Finset.mem_univ _, funext fun j => by
        by_cases hj : j.val < n
        · simp [hj]
        · simp [hj, (Finset.mem_filter.1 he).2 j (by omega)]⟩)
      (fun e _ => by
        simp only [ryserPoly, map_mul, map_prod, map_sub, map_ofNat, map_one, map_sum,
          projection_X, booleanAssignment, Fin.append_right, Fin.append_left, Sum.elim_inr,
          Sum.elim_inl, eval_X, eval_C, Fin.is_lt, ↓reduceDIte, boolToField, Bool.cond_eq_ite])

/-! #### 6.2 Uniform Hamiltonian-cycle witness machine (`hcFamily K ∈ SumFP_BSS K`) -/

/-- Explicit uniform `BSSMachine K` evaluating the Hamiltonian-cycle permutation-table witness on
input `(X, e) : Fin (n * n + n * n) → K` in `O(n²)` steps over **every** field `K` (including
characteristic `2`, using integer counters rather than field-characteristic sums).
Work registers (`Fin 2`): `0 = acc`, `1 = tmp`.
Index registers (`Fin 10`): `0 = N`, `1 = n`, `2 = sq`, `3 = i`, `4 = u`, `5 = ptr`, `6 = base`,
`7 = cnt/v`, `8 = one`, `9 = aux`. -/
@[expose] def hcBSSMachine (K : Type u) [Ring K] : BSSMachine K where
  numWork := 2
  numIdx := 10
  prog := [
    -- Phase 1 (0..6): recover `n`, `sq = n * n` from `N = sq + sq`
    .idxAdd 5 2 2,        -- 0: ptr := sq + sq
    .idxBranchEq 5 0 7,   -- 1: if ptr = N goto 7
    .idxAdd 2 2 1,        -- 2: sq := sq + n
    .idxAdd 2 2 1,        -- 3: sq := sq + n
    .idxInc 2,            -- 4: sq := sq + 1
    .idxInc 1,            -- 5: n := n + 1
    .goto 0,              -- 6
    -- Setup & n = 0 & e(0,0) check (7..12)
    .constLoad 0 1,       -- 7: acc := 1
    .idxZero 8,           -- 8: one := 0
    .idxBranchEq 1 8 81,  -- 9: if n = 0 goto 81 (halt 0 with acc = 1)
    .idxInc 8,            -- 10: one := 1
    .load 1 2,            -- 11: tmp := tape[sq] = e(0, 0)
    .branch .zero 1 79,   -- 12: if tmp = 0 goto 79 (haltZero)
    -- Phase 2 (13..30): verify every row i < n has exactly one u < n with e(i, u) ≠ 0
    .idxZero 3,           -- 13: i := 0
    .idxZero 6,           -- 14: base := 0
    .idxBranchEq 3 1 31,  -- 15: if i = n goto 31
    .idxZero 7,           -- 16: cnt := 0
    .idxZero 4,           -- 17: u := 0
    .idxBranchEq 4 1 26,  -- 18: if u = n goto 26
    .idxAdd 5 2 6,        -- 19: ptr := sq + base
    .idxAdd 5 5 4,        -- 20: ptr := sq + base + u
    .load 1 5,            -- 21: tmp := tape[ptr]
    .branch .zero 1 24,   -- 22: if tmp = 0 goto 24
    .idxInc 7,            -- 23: cnt := cnt + 1
    .idxInc 4,            -- 24: u := u + 1
    .goto 18,             -- 25
    .idxBranchEq 7 8 28,  -- 26: if cnt = 1 goto 28
    .goto 79,             -- 27: goto haltZero
    .idxAdd 6 6 1,        -- 28: base := base + n
    .idxInc 3,            -- 29: i := i + 1
    .goto 15,             -- 30
    -- Phase 3 (31..48): verify every col u < n has exactly one i < n with e(i, u) ≠ 0
    .idxZero 4,           -- 31: u := 0
    .idxBranchEq 4 1 49,  -- 32: if u = n goto 49
    .idxZero 7,           -- 33: cnt := 0
    .idxZero 3,           -- 34: i := 0
    .idxZero 6,           -- 35: base := 0
    .idxBranchEq 3 1 45,  -- 36: if i = n goto 45
    .idxAdd 5 2 6,        -- 37: ptr := sq + base
    .idxAdd 5 5 4,        -- 38: ptr := sq + base + u
    .load 1 5,            -- 39: tmp := tape[ptr]
    .branch .zero 1 42,   -- 40: if tmp = 0 goto 42
    .idxInc 7,            -- 41: cnt := cnt + 1
    .idxAdd 6 6 1,        -- 42: base := base + n
    .idxInc 3,            -- 43: i := i + 1
    .goto 36,             -- 44
    .idxBranchEq 7 8 47,  -- 45: if cnt = 1 goto 47
    .goto 79,             -- 46: goto haltZero
    .idxInc 4,            -- 47: u := u + 1
    .goto 32,             -- 48
    -- Phase 4 (49..78): multiply edges X(π i, π (finRotate n i)) for i = 0..n-1
    .idxZero 3,           -- 49: i := 0
    .idxZero 6,           -- 50: base := 0
    .idxBranchEq 3 1 81,  -- 51: if i = n goto 81 (halt acc)
    .idxZero 4,           -- 52: u := 0
    .idxZero 9,           -- 53: aux := 0 (= u * n)
    .idxAdd 5 2 6,        -- 54: ptr := sq + base
    .idxAdd 5 5 4,        -- 55: ptr := sq + base + u
    .load 1 5,            -- 56: tmp := tape[ptr]
    .branch .zero 1 59,   -- 57: if tmp = 0 goto 59
    .goto 62,             -- 58: found u!
    .idxInc 4,            -- 59: u := u + 1
    .idxAdd 9 9 1,        -- 60: aux := aux + n
    .goto 54,             -- 61
    .idxInc 3,            -- 62: i := i + 1
    .idxAdd 6 6 1,        -- 63: base := base + n
    .idxBranchEq 3 1 66,  -- 64: if i = n goto 66
    .goto 67,             -- 65
    .idxZero 6,           -- 66: base := 0 (wrap to position 0)
    .idxZero 7,           -- 67: v := 0
    .idxAdd 5 2 6,        -- 68: ptr := sq + base
    .idxAdd 5 5 7,        -- 69: ptr := sq + base + v
    .load 1 5,            -- 70: tmp := tape[ptr]
    .branch .zero 1 73,   -- 71: if tmp = 0 goto 73
    .goto 75,             -- 72: found v!
    .idxInc 7,            -- 73: v := v + 1
    .goto 68,             -- 74
    .idxAdd 5 9 7,        -- 75: ptr := aux + v (= u * n + v)
    .load 1 5,            -- 76: tmp := tape[ptr]
    .arith .mul 0 0 1,    -- 77: acc := acc * tmp
    .goto 51,             -- 78
    -- HaltZero (79..80) and HaltAcc (81)
    .constLoad 0 0,       -- 79: acc := 0
    .halt 0,              -- 80
    .halt 0               -- 81
  ]

private abbrev hcProg (K : Type u) [Ring K] : List (BSSInstr K 2 10 EqBranch) :=
  (hcBSSMachine K).prog

private def hcOrderBits (n : ℕ) (π : Equiv.Perm (Fin n)) : Fin (n * n) → Bool :=
  fun q => decide (π (finProdFinEquiv.symm q).1 = (finProdFinEquiv.symm q).2)

private theorem hcOrderBits_injective (n : ℕ) : Function.Injective (hcOrderBits n) := by
  intro π π' h
  exact Equiv.ext fun i => Eq.symm (of_decide_eq_true <| by
    simpa only [hcOrderBits, Equiv.symm_apply_apply, decide_true] using
      (congrFun h (finProdFinEquiv (i, π i))).symm)

private theorem hc_load_entry {K : Type u} [Field K] {pc : ℕ} {r : Fin 10} (hr5 : r ≠ 5)
    (hp0 : (hcProg K)[pc]? = some (.idxAdd 5 2 6))
    (hp1 : (hcProg K)[pc + 1]? = some (.idxAdd 5 5 r))
    (hp2 : (hcProg K)[pc + 2]? = some (.load 1 5))
    (work : Fin 2 → K) (tape : ℕ → K) (idx : Fin 10 → ℕ) :
    BSSMachine.ReachIn ⟨2, 10, hcProg K⟩ 3 ⟨pc, work, tape, idx⟩
      ⟨pc + 3, Function.update work 1 (tape (idx 2 + idx 6 + idx r)), tape,
        Function.update idx 5 (idx 2 + idx 6 + idx r)⟩ := by
  set idx2 : Fin 10 → ℕ := Function.update idx 5 (idx 2 + idx 6 + idx r)
  exact ⟨_, BSSMachine.step_of_eq hp0 rfl, ⟨pc + 2, work, tape, idx2⟩,
    BSSMachine.step_of_eq hp1 (by simp [BSSInstr.exec, idx2, Function.update_of_ne hr5]),
    _, BSSMachine.step_of_eq hp2 (by simp only [BSSInstr.exec, idx2, Function.update_self]), rfl⟩

private theorem hc_checkLoop {K : Type u} [Field K] (n pcStart pcExit stepBound : ℕ)
    (tape : ℕ → K) (Inv : ℕ → (Fin 10 → ℕ) → Prop) (P : ℕ → Prop)
    (hdone : ∀ (w : Fin 2 → K) (idx : Fin 10 → ℕ), Inv n idx →
      (hcBSSMachine K).step ⟨pcStart, w, tape, idx⟩ = .next ⟨pcExit, w, tape, idx⟩)
    (hstep : ∀ k < n, ∀ (w : Fin 2 → K) (idx : Fin 10 → ℕ), Inv k idx →
      (P k → ∃ t ≤ stepBound, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        (hcBSSMachine K).ReachIn t ⟨pcStart, w, tape, idx⟩ ⟨pcStart, w', tape, idx'⟩ ∧
        w' 0 = w 0 ∧ Inv (k + 1) idx') ∧
      (¬ P k → ∃ t ≤ stepBound + 2, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        (hcBSSMachine K).ReachIn t ⟨pcStart, w, tape, idx⟩ ⟨79, w', tape, idx'⟩))
    (work : Fin 2 → K) (idx : Fin 10 → ℕ) (hinit : Inv 0 idx) :
    ((∀ i < n, P i) → ∃ t ≤ stepBound * n + 1, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        w' 0 = work 0 ∧ Inv n idx' ∧
        (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨pcExit, w', tape, idx'⟩) ∧
    ((∃ i < n, ¬ P i) → ∃ t ≤ stepBound * n + 2, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨79, w', tape, idx'⟩) := by
  classical
  refine ⟨fun hall => ?_, fun hex => ?_⟩
  · obtain ⟨t, ht, w', idx', ⟨hw', hinv'⟩, hr⟩ :=
      bss_forLoop_exit (hcProg K) 0 n pcStart pcExit stepBound (Nat.zero_le n) tape
        (fun k w f => w 0 = work 0 ∧ Inv k f) (fun w f ⟨_, hinv⟩ => hdone w f hinv)
        (fun k _ hlt w f ⟨hw, hinv⟩ => by
          obtain ⟨ts, hts, w1, idx1, hrs, hw1, hinv1⟩ := (hstep k hlt w f hinv).1 (hall k hlt)
          exact ⟨ts, hts, w1, idx1, hrs, hw1.trans hw, hinv1⟩)
        work idx ⟨rfl, hinit⟩
    exact ⟨t, by omega, w', idx', hw', hinv', hr⟩
  · let k₀ := Nat.find hex
    have hk₀ : k₀ < n ∧ ¬ P k₀ := Nat.find_spec hex
    obtain ⟨t1, ht1, w1, idx1, ⟨_, hinv1⟩, hr1⟩ :=
      bss_forLoop (hcProg K) 0 k₀ pcStart stepBound (Nat.zero_le _) tape
        (fun k w f => w 0 = work 0 ∧ Inv k f)
        (fun k _ hlt w f ⟨hw, hinv⟩ => by
          have hPk : P k := by_contra fun hnp => Nat.find_min hex hlt ⟨by omega, hnp⟩
          obtain ⟨ts, hts, w', idx', hrs, hw', hinv'⟩ := (hstep k (by omega) w f hinv).1 hPk
          exact ⟨ts, hts, w', idx', hrs, hw'.trans hw, hinv'⟩)
        work idx ⟨rfl, hinit⟩
    obtain ⟨t2, ht2, wf, idxf, hrf⟩ := (hstep k₀ hk₀.1 w1 idx1 hinv1).2 hk₀.2
    simp only [Nat.sub_zero] at ht1
    have hmul := Nat.mul_le_mul_left stepBound (Nat.succ_le_of_lt hk₀.1)
    rw [Nat.mul_succ] at hmul
    exact ⟨t1 + t2, by omega, wf, idxf, hr1.trans hrf⟩

private def hcGridInv (n r c rowOff : ℕ) (f : Fin 10 → ℕ) : Prop :=
  f 1 = n ∧ f 2 = n * n ∧ f 3 = r ∧ f 4 = c ∧ f 6 = rowOff ∧ f 8 = 1

private theorem hcGridInv_of_ne7 {n r c rowOff v : ℕ} {f g : Fin 10 → ℕ}
    (hf : hcGridInv n r c rowOff f) (hg : ∀ j : Fin 10, j ≠ 7 → g j = Function.update f 5 v j) :
    hcGridInv n r c rowOff g := by
  rcases hf with ⟨h1, h2, h3, h4, h6, h8⟩
  simp [hcGridInv, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide),
    hg 6 (by decide), hg 8 (by decide), h1, h2, h3, h4, h6, h8]

private theorem hc_count_loop {K : Type u} [Field K] [DecidableEq K]
    (n pcStart pcExit postSteps : ℕ) (rLoop : Fin 10) (tape : ℕ → K) (addr : ℕ → ℕ)
    (Inv : ℕ → (Fin 10 → ℕ) → Prop)
    (hInv_eq : ∀ k idx, Inv k idx → idx 1 = n ∧ idx rLoop = k ∧ idx 2 + idx 6 + idx 4 = addr k)
    (hpost : ∀ k < n, ∀ (work : Fin 2 → K) (idx idxB : Fin 10 → ℕ),
      Inv k idx → (∀ r : Fin 10, r ≠ 7 → idxB r = Function.update idx 5 (addr k) r) →
      ∃ idxN : Fin 10 → ℕ,
        BSSMachine.ReachIn ⟨2, 10, hcProg K⟩ postSteps
          ⟨pcStart + 6, work, tape, idxB⟩ ⟨pcStart, work, tape, idxN⟩ ∧
        Inv (k + 1) idxN ∧ idxN 7 = idxB 7)
    (hp_br : (hcProg K)[pcStart]? = some (.idxBranchEq rLoop 1 pcExit))
    (hp_l0 : (hcProg K)[pcStart + 1]? = some (.idxAdd 5 2 6))
    (hp_l1 : (hcProg K)[pcStart + 2]? = some (.idxAdd 5 5 4))
    (hp_l2 : (hcProg K)[pcStart + 3]? = some (.load 1 5))
    (hp_b0 : (hcProg K)[pcStart + 4]? = some (.branch .zero 1 (pcStart + 6)))
    (hp_b1 : (hcProg K)[pcStart + 5]? = some (.idxInc 7))
    (work : Fin 2 → K) (idx : Fin 10 → ℕ) (hinit : Inv 0 idx) (h7 : idx 7 = 0) :
    ∃ t ≤ (postSteps + 6) * n + 1, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
      w' 0 = work 0 ∧ Inv n idx' ∧ idx' 7 = #{u ∈ Finset.range n | tape (addr u) ≠ 0} ∧
      (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨pcExit, w', tape, idx'⟩ := by
  classical
  obtain ⟨t, ht, w', idx', ⟨hw', hinv', h7'⟩, hr⟩ :=
    bss_forLoop_exit (hcProg K) 0 n pcStart pcExit (postSteps + 6) (Nat.zero_le n) tape
      (fun k w f => w 0 = work 0 ∧ Inv k f ∧ f 7 = #{u ∈ Finset.range k | tape (addr u) ≠ 0})
      (fun w f ⟨_, hinv, _⟩ => by
        obtain ⟨f1, fr, _⟩ := hInv_eq n f hinv
        exact step_idxBranchEq_true hp_br (by rw [f1, fr]))
      (fun k _ hlt w f ⟨hw, hinv, f7⟩ => by
        obtain ⟨f1, fr, haddr⟩ := hInv_eq k f hinv
        have hbr0 : (hcBSSMachine K).ReachIn 1 ⟨pcStart, w, tape, f⟩ ⟨pcStart + 1, w, tape, f⟩ :=
          ⟨_, step_idxBranchEq_false hp_br (by grind), rfl⟩
        have hload := hc_load_entry (K := K) (pc := pcStart + 1) (r := 4) (by decide)
          hp_l0 hp_l1 hp_l2 w tape f
        rw [haddr] at hload
        set w1 : Fin 2 → K := Function.update w 1 (tape (addr k))
        set idx2 : Fin 10 → ℕ := Function.update f 5 (addr k)
        have hbr : ∃ tb ≤ 2, ∃ idxB : Fin 10 → ℕ,
            (∀ r : Fin 10, r ≠ 7 → idxB r = idx2 r) ∧
            idxB 7 = f 7 + (if tape (addr k) = 0 then 0 else 1) ∧
            (hcBSSMachine K).ReachIn tb ⟨pcStart + 4, w1, tape, idx2⟩
              ⟨pcStart + 6, w1, tape, idxB⟩ := by
          by_cases hz : tape (addr k) = 0
          · exact ⟨1, by omega, idx2, fun _ _ => rfl, by simp [idx2, hz],
              ⟨_, step_branchZero_true hp_b0 (by simp [w1, hz]), rfl⟩⟩
          · exact ⟨2, le_rfl, Function.update idx2 7 (idx2 7 + 1),
              fun r hr => Function.update_of_ne hr _ _, by simp [idx2, hz],
              ⟨_, step_branchZero_false hp_b0 (by simp [w1, hz]),
               _, BSSMachine.step_of_eq hp_b1 rfl, rfl⟩⟩
        obtain ⟨tb, htb, idxB, hb_ne, hb7, hbr_r⟩ := hbr
        obtain ⟨idxN, hpost_r, hInvN, hN7⟩ := hpost k hlt w1 f idxB hinv hb_ne
        refine ⟨1 + 3 + tb + postSteps, by omega, w1, idxN,
          ((hbr0.trans hload).trans hbr_r).trans hpost_r, by simp [w1, hw], hInvN, ?_⟩
        rw [hN7, hb7, f7, Finset.range_add_one, Finset.filter_insert]
        split_ifs <;> simp_all)
      work idx ⟨rfl, hinit, by simpa using h7⟩
  exact ⟨t, by simpa only [Nat.sub_zero] using ht, w', idx', hw', hinv', h7', hr⟩

private theorem hc_branch_count_one {K : Type u} [Field K] {pcCheck pcNext pre tc tOk cnt : ℕ}
    (B : ℕ) {w0 w1 : Fin 2 → K} {tape : ℕ → K} {idx0 idx1 idx2 : Fin 10 → ℕ}
    {Inv : (Fin 10 → ℕ) → Prop}
    (hp_br : (hcProg K)[pcCheck]? = some (.idxBranchEq 7 8 (pcCheck + 2)))
    (hp_fail : (hcProg K)[pcCheck + 1]? = some (.goto 79))
    (hreach : (hcBSSMachine K).ReachIn (pre + tc) ⟨pcNext, w0, tape, idx0⟩
      ⟨pcCheck, w1, tape, idx1⟩)
    (h7 : idx1 7 = cnt) (h8 : idx1 8 = 1) (hw0 : w1 0 = w0 0)
    (hok : (hcBSSMachine K).ReachIn tOk ⟨pcCheck + 2, w1, tape, idx1⟩ ⟨pcNext, w1, tape, idx2⟩)
    (hInv : Inv idx2) (hBok : pre + tc + 1 + tOk ≤ B) :
    (cnt = 1 → ∃ t ≤ B, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        (hcBSSMachine K).ReachIn t ⟨pcNext, w0, tape, idx0⟩ ⟨pcNext, w', tape, idx'⟩ ∧
        w' 0 = w0 0 ∧ Inv idx') ∧
    (cnt ≠ 1 → ∃ t ≤ B + 2, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        (hcBSSMachine K).ReachIn t ⟨pcNext, w0, tape, idx0⟩ ⟨79, w', tape, idx'⟩) :=
  ⟨fun hk1 => ⟨pre + tc + 1 + tOk, hBok, w1, idx2,
      (hreach.trans (b := 1) ⟨_, step_idxBranchEq_true hp_br (by rw [h7, hk1, h8]), rfl⟩).trans
        hok, hw0, hInv⟩,
   fun hk1 => ⟨pre + tc + 2, by omega, w1, idx1,
      hreach.trans
        ⟨_, step_idxBranchEq_false hp_br (by grind),
         _, BSSMachine.step_of_eq hp_fail rfl, rfl⟩⟩⟩

private theorem hc_rowLoop {K : Type u} [Field K] [DecidableEq K] (n : ℕ) (tape : ℕ → K)
    (work : Fin 2 → K) (idx : Fin 10 → ℕ)
    (h1 : idx 1 = n) (h2 : idx 2 = n * n) (h3 : idx 3 = 0) (h6 : idx 6 = 0) (h8 : idx 8 = 1) :
    ((∀ i < n, #{u ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1) →
      ∃ t ≤ (8 * n + 8) * n + 1, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ), w' 0 = work 0 ∧
        (idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 3 = n ∧ idx' 6 = n * n ∧ idx' 8 = 1) ∧
        (hcBSSMachine K).ReachIn t ⟨15, work, tape, idx⟩ ⟨31, w', tape, idx'⟩) ∧
    ((∃ i < n, #{u ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} ≠ 1) →
      ∃ t ≤ (8 * n + 8) * n + 2, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        (hcBSSMachine K).ReachIn t ⟨15, work, tape, idx⟩ ⟨79, w', tape, idx'⟩) := by
  let Inv (k : ℕ) (f : Fin 10 → ℕ) : Prop :=
    f 1 = n ∧ f 2 = n * n ∧ f 3 = k ∧ f 6 = k * n ∧ f 8 = 1
  exact hc_checkLoop n 15 31 (8 * n + 8) tape Inv
    (fun i => #{u ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1)
    (fun w f ⟨f1, _, f3, _, _⟩ => step_idxBranchEq_true rfl (by rw [f1, f3]))
    (fun k hlt w f ⟨f1, f2, f3, f6, f8⟩ => by
      set idx2 : Fin 10 → ℕ := Function.update (Function.update f 7 0) 4 0
      have hpre : (hcBSSMachine K).ReachIn 3 ⟨15, w, tape, f⟩ ⟨18, w, tape, idx2⟩ :=
        ⟨_, step_idxBranchEq_false rfl (by grind),
         _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩
      obtain ⟨tc, htc, w1, idx3, hw0, ⟨f1', f2', f3', _, f6', f8'⟩, h7', hcnt⟩ :=
        hc_count_loop n 18 26 2 4 tape (fun u => n * n + k * n + u)
          (fun j => hcGridInv n k j (k * n))
          (fun _ _ ⟨g1, g2, _, g4, g6, _⟩ => ⟨g1, g4, by rw [g2, g6, g4]⟩)
          (fun j _ w' g idxB hg hb => by
            rcases hcGridInv_of_ne7 hg hb with ⟨g1, g2, g3, g4, g6, g8⟩
            exact ⟨_, ⟨_, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩,
              by simp [hcGridInv, g1, g2, g3, g4, g6, g8], by simp⟩)
          rfl rfl rfl rfl rfl rfl w idx2 (by simp [hcGridInv, idx2, f1, f2, f3, f6, f8])
          (by simp [idx2])
      set idxN : Fin 10 → ℕ :=
        Function.update (Function.update idx3 6 (idx3 6 + idx3 1)) 3
          (Function.update idx3 6 (idx3 6 + idx3 1) 3 + 1)
      refine hc_branch_count_one (pcCheck := 26) (tOk := 3) (8 * n + 8) (idx2 := idxN)
        (Inv := Inv (k + 1)) rfl rfl (hpre.trans hcnt) h7' f8' hw0
        ⟨_, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
         _, BSSMachine.step_of_eq rfl rfl, rfl⟩
        ⟨by simp [idxN, f1'], by simp [idxN, f2'], by simp [idxN, f3'], ?_, by simp [idxN, f8']⟩
        (by omega)
      dsimp only [idxN]
      update_simp
      rw [f6', f1']
      ring)
    work idx ⟨h1, h2, h3, by simpa using h6, h8⟩

private theorem hc_colLoop {K : Type u} [Field K] [DecidableEq K] (n : ℕ) (tape : ℕ → K)
    (work : Fin 2 → K) (idx : Fin 10 → ℕ)
    (h1 : idx 1 = n) (h2 : idx 2 = n * n) (h4 : idx 4 = 0) (h8 : idx 8 = 1) :
    ((∀ u < n, #{i ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1) →
      ∃ t ≤ (9 * n + 9) * n + 1, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        w' 0 = work 0 ∧ (idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 4 = n ∧ idx' 8 = 1) ∧
        (hcBSSMachine K).ReachIn t ⟨32, work, tape, idx⟩ ⟨49, w', tape, idx'⟩) ∧
    ((∃ u < n, #{i ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} ≠ 1) →
      ∃ t ≤ (9 * n + 9) * n + 2, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        (hcBSSMachine K).ReachIn t ⟨32, work, tape, idx⟩ ⟨79, w', tape, idx'⟩) := by
  let Inv (k : ℕ) (f : Fin 10 → ℕ) : Prop := f 1 = n ∧ f 2 = n * n ∧ f 4 = k ∧ f 8 = 1
  exact hc_checkLoop n 32 49 (9 * n + 9) tape Inv
    (fun u => #{i ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1)
    (fun w f ⟨f1, _, f4, _⟩ => step_idxBranchEq_true rfl (by rw [f1, f4]))
    (fun k hlt w f ⟨f1, f2, f4, f8⟩ => by
      set idx3 : Fin 10 → ℕ := Function.update (Function.update (Function.update f 7 0) 3 0) 6 0
      have hpre : (hcBSSMachine K).ReachIn 4 ⟨32, w, tape, f⟩ ⟨36, w, tape, idx3⟩ :=
        ⟨_, step_idxBranchEq_false rfl (by grind),
         _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
         _, BSSMachine.step_of_eq rfl rfl, rfl⟩
      obtain ⟨tc, htc, w1, idx4, hw0, ⟨f1', f2', _, f4', _, f8'⟩, h7', hcnt⟩ :=
        hc_count_loop n 36 45 3 3 tape (fun i => n * n + i * n + k)
          (fun j => hcGridInv n j k (j * n))
          (fun _ _ ⟨g1, g2, g3, g4, g6, _⟩ => ⟨g1, g3, by rw [g2, g6, g4]⟩)
          (fun j _ w' g idxB hg hb => by
            rcases hcGridInv_of_ne7 hg hb with ⟨g1, g2, g3, g4, g6, g8⟩
            refine ⟨_,
              ⟨_, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
               _, BSSMachine.step_of_eq rfl rfl, rfl⟩,
              ⟨by simp [g1], by simp [g2], by simp [g3], by simp [g4], ?_, by simp [g8]⟩, by simp⟩
            update_simp
            rw [g6, g1]
            ring)
          rfl rfl rfl rfl rfl rfl w idx3 (by simp [hcGridInv, idx3, f1, f2, f4, f8])
          (by simp [idx3])
      set idxN : Fin 10 → ℕ := Function.update idx4 4 (idx4 4 + 1)
      exact hc_branch_count_one (pcCheck := 45) (tOk := 2) (9 * n + 9) (idx2 := idxN)
        (Inv := Inv (k + 1)) rfl rfl (hpre.trans hcnt) h7' f8' hw0
        ⟨_, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩
        (by simp [Inv, idxN, f1', f2', f4', f8']) (by omega))
    work idx ⟨h1, h2, h4, h8⟩

private theorem hc_find_loop {K : Type u} [Field K]
    (n b target pcStart pcExit missSteps : ℕ) (r : Fin 10) (hr5 : r ≠ 5) (tape : ℕ → K)
    (Inv : ℕ → (Fin 10 → ℕ) → Prop)
    (hzero : ∀ u < target, tape (n * n + b + u) = 0) (hnz : tape (n * n + b + target) ≠ 0)
    (hp_l0 : (hcProg K)[pcStart]? = some (.idxAdd 5 2 6))
    (hp_l1 : (hcProg K)[pcStart + 1]? = some (.idxAdd 5 5 r))
    (hp_l2 : (hcProg K)[pcStart + 2]? = some (.load 1 5))
    (hp_br : (hcProg K)[pcStart + 3]? = some (.branch .zero 1 (pcStart + 5)))
    (hp_hit : (hcProg K)[pcStart + 4]? = some (.goto pcExit))
    (hInv_eq : ∀ u f, Inv u f → f 2 = n * n ∧ f 6 = b ∧ f r = u)
    (hInv_5 : ∀ u f v, Inv u f → Inv u (Function.update f 5 v))
    (hmiss : ∀ u < target, ∀ (w : Fin 2 → K) (f : Fin 10 → ℕ), Inv u f →
      ∃ f' : Fin 10 → ℕ,
        BSSMachine.ReachIn ⟨2, 10, hcProg K⟩ missSteps
          ⟨pcStart + 5, w, tape, Function.update f 5 (n * n + b + u)⟩
          ⟨pcStart, w, tape, f'⟩ ∧ Inv (u + 1) f')
    (work : Fin 2 → K) (idx : Fin 10 → ℕ) (hinit : Inv 0 idx) :
    ∃ t ≤ (missSteps + 4) * target + 5, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
      w' 0 = work 0 ∧ Inv target idx' ∧
      (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨pcExit, w', tape, idx'⟩ := by
  obtain ⟨t, ht, w1, idx1, ⟨hw1, hinv1⟩, hr⟩ :=
    bss_forLoop (hcProg K) 0 target pcStart (missSteps + 4) (Nat.zero_le _) tape
      (fun u w f => w 0 = work 0 ∧ Inv u f)
      (fun u _ hlt w f ⟨hw, hinv⟩ => by
        obtain ⟨f2, f6, fr⟩ := hInv_eq u f hinv
        have hload := hc_load_entry (K := K) (pc := pcStart) (r := r) hr5 hp_l0 hp_l1 hp_l2
          w tape f
        rw [f2, f6, fr] at hload
        set w' : Fin 2 → K := Function.update w 1 (tape (n * n + b + u))
        set f0 : Fin 10 → ℕ := Function.update f 5 (n * n + b + u)
        obtain ⟨f', hmiss_r, hinv'⟩ := hmiss u hlt w' f hinv
        have hbr : BSSMachine.ReachIn ⟨2, 10, hcProg K⟩ 1
            ⟨pcStart + 3, w', tape, f0⟩ ⟨pcStart + 5, w', tape, f0⟩ :=
          ⟨_, step_branchZero_true hp_br (by simp [w', hzero u hlt]), rfl⟩
        exact ⟨3 + 1 + missSteps, by omega, w', f', (hload.trans hbr).trans hmiss_r,
          by simp [w', hw], hinv'⟩)
      work idx ⟨rfl, hinit⟩
  obtain ⟨f2, f6, fr⟩ := hInv_eq target idx1 hinv1
  have hload := hc_load_entry (K := K) (pc := pcStart) (r := r) hr5 hp_l0 hp_l1 hp_l2 w1 tape idx1
  rw [f2, f6, fr] at hload
  set wf : Fin 2 → K := Function.update w1 1 (tape (n * n + b + target))
  set idxf : Fin 10 → ℕ := Function.update idx1 5 (n * n + b + target)
  have htail : BSSMachine.ReachIn ⟨2, 10, hcProg K⟩ 2
      ⟨pcStart + 3, wf, tape, idxf⟩ ⟨pcExit, wf, tape, idxf⟩ :=
    ⟨_, step_branchZero_false hp_br (by simp [wf, hnz]), _, BSSMachine.step_of_eq hp_hit rfl, rfl⟩
  simp only [Nat.sub_zero] at ht
  exact ⟨t + (3 + 2), by omega, wf, idxf, by simp [wf, hw1], hInv_5 target idx1 _ hinv1,
    (hr.trans hload).trans htail⟩

private theorem hc_edgeLoop_wrap {K : Type u} [Field K] {k m : ℕ} (hlt : m < k + 1)
    (w1 : Fin 2 → K) (tape : ℕ → K) (idx3 : Fin 10 → ℕ)
    (h1' : idx3 1 = k + 1) (h2' : idx3 2 = (k + 1) * (k + 1)) (h3'' : idx3 3 = m)
    (h6' : idx3 6 = m * (k + 1)) :
    let mi : Fin (k + 1) := ⟨m, hlt⟩
    ∃ idx4 : Fin 10 → ℕ,
      BSSMachine.ReachIn ⟨2, 10, hcProg K⟩ 5 ⟨62, w1, tape, idx3⟩ ⟨68, w1, tape, idx4⟩ ∧
      idx4 1 = k + 1 ∧ idx4 2 = (k + 1) * (k + 1) ∧ idx4 3 = m + 1 ∧
      idx4 6 = (finRotate (k + 1) mi).val * (k + 1) ∧ idx4 7 = 0 ∧ idx4 9 = idx3 9 := by
  intro mi
  set idxA : Fin 10 → ℕ := Function.update (Function.update idx3 3 (idx3 3 + 1)) 6
    (Function.update idx3 3 (idx3 3 + 1) 6 + Function.update idx3 3 (idx3 3 + 1) 1)
  have h62_64 : BSSMachine.ReachIn ⟨2, 10, hcProg K⟩ 2 ⟨62, w1, tape, idx3⟩ ⟨64, w1, tape, idxA⟩ :=
    ⟨_, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩
  have hbranch : ∃ idxB : Fin 10 → ℕ,
      BSSMachine.ReachIn ⟨2, 10, hcProg K⟩ 3 ⟨64, w1, tape, idxA⟩ ⟨68, w1, tape, idxB⟩ ∧
      (∀ r : Fin 10, r ≠ 6 → r ≠ 7 → idxB r = idxA r) ∧
      idxB 6 = (finRotate (k + 1) mi).val * (k + 1) ∧ idxB 7 = 0 := by
    by_cases hwrap : m + 1 = k + 1
    · refine ⟨Function.update (Function.update idxA 6 0) 7 0,
        ⟨_, step_idxBranchEq_true rfl (by simp [idxA, h3'', h1', hwrap]),
         _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩,
        fun r h6 h7 => by simp [h6, h7], ?_, by simp⟩
      rw [val_finRotate mi, ite_eq_left hwrap]
      simp
    · refine ⟨Function.update idxA 7 0,
        ⟨_, step_idxBranchEq_false rfl (by simp [idxA, h3'', h1', show m ≠ k by omega]),
         _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩,
        fun r _ h7 => by simp [h7], ?_, by simp⟩
      rw [val_finRotate mi, ite_eq_right hwrap]
      dsimp only [idxA]
      update_simp
      rw [h6', h1']
      ring
  obtain ⟨idxB, h64, hne, hB6, hB7⟩ := hbranch
  exact ⟨idxB, h62_64.trans h64,
    by simp [hne 1 (by decide) (by decide), idxA, h1'],
    by simp [hne 2 (by decide) (by decide), idxA, h2'],
    by simp [hne 3 (by decide) (by decide), idxA, h3''],
    hB6, hB7, by simp [hne 9 (by decide) (by decide), idxA]⟩

private theorem hc_edgeLoop {K : Type u} [Field K] {k : ℕ} (π : Equiv.Perm (Fin (k + 1)))
    (tape : ℕ → K)
    (htape : ∀ (i u : Fin (k + 1)),
      tape ((k + 1) * (k + 1) + i.val * (k + 1) + u.val) = if π i = u then 1 else 0)
    (work : Fin 2 → K) (idx : Fin 10 → ℕ)
    (h1 : idx 1 = k + 1) (h2 : idx 2 = (k + 1) * (k + 1)) (h3 : idx 3 = 0) (h6 : idx 6 = 0) :
    ∃ t ≤ (13 * (k + 1) + 25) * (k + 1) + 1, ∃ (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
      w' 0 = work 0 *
        ∏ i : Fin (k + 1), tape ((π i).val * (k + 1) + (π (finRotate (k + 1) i)).val) ∧
      (hcBSSMachine K).ReachIn t ⟨51, work, tape, idx⟩ ⟨81, w', tape, idx'⟩ := by
  classical
  have hrow_spec (j : Fin (k + 1)) :
      (∀ u < (π j).val, tape ((k + 1) * (k + 1) + j.val * (k + 1) + u) = 0) ∧
      tape ((k + 1) * (k + 1) + j.val * (k + 1) + (π j).val) ≠ 0 :=
    ⟨fun u hu => by
      simpa [show π j ≠ ⟨u, hu.trans (π j).isLt⟩ from fun he => hu.ne' (congrArg Fin.val he)]
        using htape j ⟨u, hu.trans (π j).isLt⟩,
     by simp [htape j (π j)]⟩
  obtain ⟨t, ht, w', idx', ⟨hw', _⟩, hr⟩ :=
    bss_forLoop_exit (hcProg K) 0 (k + 1) 51 81 (13 * (k + 1) + 25) (Nat.zero_le _) tape
      (fun m w f => w 0 = work 0 * ∏ i : Fin (k + 1) with i.val < m,
          tape ((π i).val * (k + 1) + (π (finRotate (k + 1) i)).val) ∧
        f 1 = k + 1 ∧ f 2 = (k + 1) * (k + 1) ∧ f 3 = m ∧ (m < k + 1 → f 6 = m * (k + 1)))
      (fun w f ⟨_, f1, _, f3, _⟩ => step_idxBranchEq_true rfl (by rw [f1, f3]))
      (fun m _ hlt w f ⟨hw, f1, f2, f3, f6⟩ => by
        set mi : Fin (k + 1) := ⟨m, hlt⟩
        set idx2 : Fin 10 → ℕ := Function.update (Function.update f 4 0) 9 0
        have hpre : (hcBSSMachine K).ReachIn 3 ⟨51, w, tape, f⟩ ⟨54, w, tape, idx2⟩ :=
          ⟨_, step_idxBranchEq_false rfl (by grind),
           _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩
        obtain ⟨tu, htu, w1, idx3, hw10, ⟨h1', h2', h3', _, h6', h9'⟩, hfu⟩ :=
          hc_find_loop (k + 1) (m * (k + 1)) (π mi).val 54 62 3 4 (by decide) tape
            (fun j g => g 1 = k + 1 ∧ g 2 = (k + 1) * (k + 1) ∧ g 3 = m ∧
              g 4 = j ∧ g 6 = m * (k + 1) ∧ g 9 = j * (k + 1))
            (hrow_spec mi).1 (hrow_spec mi).2 rfl rfl rfl rfl rfl
            (fun _ _ ⟨_, g2, _, g4, g6, _⟩ => ⟨g2, g6, g4⟩)
            (fun _ _ _ ⟨g1, g2, g3, g4, g6, g9⟩ => by simp [g1, g2, g3, g4, g6, g9])
            (fun j _ w' g ⟨g1, g2, g3, g4, g6, g9⟩ => by
              refine ⟨_,
                ⟨_, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
                 _, BSSMachine.step_of_eq rfl rfl, rfl⟩,
                by simp [g1], by simp [g2], by simp [g3], by simp [g4], by simp [g6], ?_⟩
              update_simp
              rw [g9, g1]
              ring)
            w idx2 (by simp [idx2, f1, f2, f3, f6 hlt])
        obtain ⟨idx4, hmid, h4_1, h4_2, h4_3, h4_6, h4_7, h4_9⟩ :=
          hc_edgeLoop_wrap hlt w1 tape idx3 h1' h2' h3' h6'
        obtain ⟨tv, htv, w2, idx5, hw20, ⟨h5_1, h5_2, h5_3, h5_6, h5_7, h5_9⟩, hfv⟩ :=
          hc_find_loop (k + 1) ((finRotate (k + 1) mi).val * (k + 1))
            (π (finRotate (k + 1) mi)).val 68 75 2 7 (by decide) tape
            (fun j g => g 1 = k + 1 ∧ g 2 = (k + 1) * (k + 1) ∧ g 3 = m + 1 ∧
              g 6 = (finRotate (k + 1) mi).val * (k + 1) ∧ g 7 = j ∧ g 9 = (π mi).val * (k + 1))
            (hrow_spec (finRotate (k + 1) mi)).1 (hrow_spec (finRotate (k + 1) mi)).2
            rfl rfl rfl rfl rfl
            (fun _ _ ⟨_, g2, _, g6, g7, _⟩ => ⟨g2, g6, g7⟩)
            (fun _ _ _ ⟨g1, g2, g3, g6, g7, g9⟩ => by simp [g1, g2, g3, g6, g7, g9])
            (fun j _ w' g ⟨g1, g2, g3, g6, g7, g9⟩ =>
              ⟨_, ⟨_, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩,
                by simp [g1, g2, g3, g6, g7, g9]⟩)
            w1 idx4 ⟨h4_1, h4_2, h4_3, h4_6, h4_7, h4_9.trans h9'⟩
        have : (π mi).val < k + 1 ∧ (π (finRotate (k + 1) mi)).val < k + 1 :=
          ⟨(π mi).isLt, (π _).isLt⟩
        refine ⟨3 + tu + 5 + tv + 4, by omega, _, _,
          ((((hpre.trans hfu).trans hmid).trans hfv).trans
            ⟨_, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
             _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩),
          ?_, by simp [h5_1], by simp [h5_2], by simp [h5_3], fun hlt1 => ?_⟩
        · have hfilt : (Finset.univ.filter fun i : Fin (k + 1) => i.val < m + 1) =
              insert mi (Finset.univ.filter fun i : Fin (k + 1) => i.val < m) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, mi]
            omega
          rw [hfilt, Finset.prod_insert (by simp [mi]), mul_left_comm, ← hw]
          simp [hw20, hw10, h5_9, h5_7, mul_comm]
        · update_simp
          rw [h5_6, val_finRotate mi]
          dsimp only [mi]
          rw [ite_eq_right (by omega)])
      work idx ⟨by simp, h1, h2, h3, fun _ => by simpa using h6⟩
  refine ⟨t, by simpa only [Nat.sub_zero] using ht, w', idx', ?_, hr⟩
  simpa only [Fin.is_lt, Finset.filter_true] using hw'

private theorem hc_bool_bijection {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (tape : ℕ → K) (e : Fin (n * n) → Bool)
    (htape : ∀ i u : Fin n,
      tape (n * n + i.val * n + u.val) = if e (finProdFinEquiv (i, u)) then 1 else 0)
    (hrow : ∀ i < n, #{u ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1)
    (hcol : ∀ u < n, #{i ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1) :
    ∃ π : Equiv.Perm (Fin n), hcOrderBits n π = e := by
  classical
  have toFinCard {f : ℕ → K} {p : Fin n → Bool}
      (hf : ∀ t : Fin n, f t.val = if p t then (1 : K) else 0)
      (hcard : #{t ∈ Finset.range n | f t ≠ 0} = 1) :
      #{t : Fin n | p t = true} = 1 := by
    rw [← hcard, Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hf t]
    cases p t <;> simp
  have hrow' (i : Fin n) := toFinCard (htape i) (hrow i.val i.isLt)
  have hcol' (u : Fin n) := toFinCard (fun i => htape i u) (hcol u.val u.isLt)
  have hex (i : Fin n) : ∃! u : Fin n, e (finProdFinEquiv (i, u)) = true := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hrow' i)
    have hmem : ∀ v, v ∈ Finset.univ.filter (fun t => e (finProdFinEquiv (i, t)) = true) ↔ v = u :=
      fun v => by rw [hu, Finset.mem_singleton]
    exact ⟨u, (Finset.mem_filter.mp ((hmem u).2 rfl)).2,
      fun v hv => (hmem v).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)⟩
  choose f hf huniq using hex
  have hinj : Function.Injective f := fun i j hij => by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hcol' (f i))
    exact (Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hf i⟩)).trans
      (Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij ▸ hf j⟩)).symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), funext fun q => ?_⟩
  obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Bool.eq_iff_iff]
  simp only [hcOrderBits, Equiv.symm_apply_apply, decide_eq_true_iff, Equiv.ofBijective_apply]
  exact ⟨fun hu => hu ▸ hf i, fun hu => (huniq i u hu).symm⟩

private noncomputable def hcWitnessVal {K : Type u} [Field K] :
    ∀ (n : ℕ), (Fin (n * n) → K) → (Fin (n * n) → Bool) → K
  | 0, _, _ => 1
  | k + 1, x, e =>
      @dite _ (∃ π : Equiv.Perm (Fin (k + 1)), hcOrderBits (k + 1) π = e ∧ π 0 = 0)
        (Classical.propDecidable _)
        (fun h => ∏ i : Fin (k + 1),
          x (finProdFinEquiv (h.choose i, h.choose (finRotate (k + 1) i))))
        (fun _ => 0)

private theorem hc_card_one_of_unique {K : Type u} [Zero K] [DecidableEq K] {m : ℕ}
    (f : ℕ → K) (t : Fin m) (hft : ∀ j : Fin m, f j.val ≠ 0 ↔ j = t) :
    #{j ∈ Finset.range m | f j ≠ 0} = 1 := by
  have hfilt : (Finset.range m).filter (fun j => f j ≠ 0) = {t.val} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨hj, hnz⟩ => congrArg Fin.val ((hft ⟨j, hj⟩).mp hnz),
      fun h => h ▸ ⟨t.isLt, (hft t).mpr rfl⟩⟩
  rw [hfilt, Finset.card_singleton]

private theorem hc_run_init {K : Type u} [Field K] {n : ℕ}
    (x : Fin (n * n) → K) (e : Fin (n * n) → Bool) :
    let st0 : BSSState K 2 10 := (hcBSSMachine K).initState (Fin.append x (boolToField e))
    ∃ t ≤ 7 * n + 4, ∃ idx2 : Fin 10 → ℕ,
      idx2 1 = n ∧ idx2 2 = n * n ∧ idx2 8 = 0 ∧
      (hcBSSMachine K).ReachIn t st0
        ⟨9, Function.update st0.work (0 : Fin 2) 1, st0.tape, idx2⟩ := by
  intro st0
  obtain ⟨t, ht, idx1, _, h1_1, h1_2, hfind⟩ :=
    bss_findN_init (nw := 2) (ni := 10) (prog := hcProg K)
      (r0 := 0) (r1 := 1) (r2 := 2) (r5 := 5) rfl (by decide) rfl rfl rfl rfl rfl rfl rfl x e
  exact ⟨t + 2, by omega, Function.update idx1 8 0, by simp [h1_1], by simp [h1_2], by simp,
    hfind.trans ⟨_, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩⟩

private theorem hc_run_succ_haltZero {K : Type u} [Field K] {k t : ℕ}
    (x : Fin ((k + 1) * (k + 1)) → K) (e : Fin ((k + 1) * (k + 1)) → Bool)
    (hnotex : ¬ ∃ π : Equiv.Perm (Fin (k + 1)), hcOrderBits (k + 1) π = e ∧ π 0 = 0)
    {wf : Fin 2 → K} {idxf : Fin 10 → ℕ}
    (hreach : let st0 := (hcBSSMachine K).initState (Fin.append x (boolToField e))
      (hcBSSMachine K).ReachIn t st0 ⟨79, wf, st0.tape, idxf⟩)
    (ht : t + 2 ≤ 60 * (k + 1 + 1) ^ 2) :
    (hcBSSMachine K).run (60 * (k + 1 + 1) ^ 2) (Fin.append x (boolToField e)) =
      .halted (hcWitnessVal (k + 1) x e) := by
  rw [hcWitnessVal, dite_eq_right hnotex]
  refine BSSMachine.runFrom_halted_mono ((BSSMachine.runFrom_add_of_reachIn (b := 1)
    (hreach.trans (b := 1) ⟨_, BSSMachine.step_of_eq rfl rfl, rfl⟩)).trans ?_) (by omega)
  exact (runFrom_one_halted_of_eq rfl).trans (congrArg BSSOutcome.halted (Function.update_self ..))

private theorem hc_run_succ {K : Type u} [Field K] {k : ℕ}
    (x : Fin ((k + 1) * (k + 1)) → K) (e : Fin ((k + 1) * (k + 1)) → Bool) :
    (hcBSSMachine K).run (60 * (k + 1 + 1) ^ 2) (Fin.append x (boolToField e)) =
      .halted (hcWitnessVal (k + 1) x e) := by
  classical
  let m := k + 1
  have hbound : (7 * (k + 1) + 4) + ((8 * m + 8) * m + 1) + ((9 * m + 9) * m + 2) +
      ((13 * (k + 1) + 25) * (k + 1) + 1) + 12 ≤ 60 * (k + 1 + 1) ^ 2 := by
    dsimp only [m]
    nlinarith only
  set st0 : BSSState K 2 10 := (hcBSSMachine K).initState (Fin.append x (boolToField e))
  obtain ⟨ti, hti, idx2, h1_1, h1_2, h2_8, hinit⟩ := hc_run_init x e
  set w1 : Fin 2 → K := Function.update st0.work 0 1
  set idx3 : Fin 10 → ℕ := Function.update idx2 8 1
  set w2 : Fin 2 → K := Function.update w1 1 (st0.tape (m * m))
  have h9_12 : (hcBSSMachine K).ReachIn 3 ⟨9, w1, st0.tape, idx2⟩ ⟨12, w2, st0.tape, idx3⟩ :=
    ⟨_, step_idxBranchEq_false rfl (by grind),
     ⟨11, w1, st0.tape, idx3⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx3, h2_8]),
     ⟨12, w2, st0.tape, idx3⟩,
     BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w2, idx3, h1_2, m]), rfl⟩
  obtain ⟨_, htape_e, htape_x⟩ := initState_tape_sq (M := hcBSSMachine K) x e
  have htape_perm {π : Equiv.Perm (Fin m)} (hπ : hcOrderBits m π = e) (i u : Fin m) :
      st0.tape (m * m + i.val * m + u.val) = if π i = u then 1 else 0 := by
    rw [htape_e i u, ← hπ]
    simp [hcOrderBits]
  have h00 : st0.tape (m * m) = if e (finProdFinEquiv (0, 0)) then 1 else 0 := by
    simpa only [Fin.val_zero, zero_mul, add_zero] using htape_e 0 0
  by_cases he00 : e (finProdFinEquiv (0, 0)) = false
  · refine hc_run_succ_haltZero x e (fun ⟨π, hπ, hπ0⟩ => ?_)
      ((hinit.trans h9_12).trans (b := 1)
        ⟨_, step_branchZero_true rfl (by simp [w2, h00, he00]), rfl⟩) (by omega)
    have := congrFun hπ (finProdFinEquiv (0, 0))
    simp [hcOrderBits, hπ0, he00] at this
  · have he00_t : e (finProdFinEquiv (0, 0)) = true := Bool.eq_true_of_not_eq_false he00
    have hpre := (hinit.trans h9_12).trans
      ((BSSMachine.ReachIn.trans (a := 1)
        ⟨_, step_branchZero_false rfl (by simp [w2, h00, he00_t]), rfl⟩)
        (reachIn_idxZero_pair rfl rfl))
    obtain ⟨hrowOk, hrowFail⟩ := hc_rowLoop m st0.tape w2
      (Function.update (Function.update idx3 3 0) 6 0)
      (by simp [idx3, h1_1, m]) (by simp [idx3, h1_2, m]) (by simp) (by simp) (by simp [idx3])
    by_cases hrows : ∀ i < m, #{u ∈ Finset.range m | st0.tape (m * m + i * m + u) ≠ 0} = 1
    · obtain ⟨tr, htr, w3, idx6, hw30, ⟨h6_1, h6_2, _, _, h6_8⟩, hrow_r⟩ := hrowOk hrows
      have h31 : (hcBSSMachine K).ReachIn 1 ⟨31, w3, st0.tape, idx6⟩
          ⟨32, w3, st0.tape, Function.update idx6 (4 : Fin 10) 0⟩ :=
        ⟨_, BSSMachine.step_of_eq rfl rfl, rfl⟩
      obtain ⟨hcolOk, hcolFail⟩ := hc_colLoop m st0.tape w3 (Function.update idx6 4 0)
        (by simp [h6_1]) (by simp [h6_2]) (by simp) (by simp [h6_8])
      by_cases hcols : ∀ u < m, #{i ∈ Finset.range m | st0.tape (m * m + i * m + u) ≠ 0} = 1
      · obtain ⟨tc, htc, w4, idx8, hw40, ⟨h8_1, h8_2, _, _⟩, hcol_r⟩ := hcolOk hcols
        obtain ⟨π, hπ⟩ := hc_bool_bijection st0.tape e htape_e hrows hcols
        have hπ0 : π 0 = 0 := by
          simpa only [hcOrderBits, Equiv.symm_apply_apply, he00_t, decide_eq_true_eq] using
            congrFun hπ (finProdFinEquiv (0, 0))
        obtain ⟨te, hte, w5, _, hw50, hedge_r⟩ :=
          hc_edgeLoop π st0.tape (htape_perm hπ) w4 (Function.update (Function.update idx8 3 0) 6 0)
            (by simp [h8_1, m]) (by simp [h8_2, m]) (by simp) (by simp)
        have hhex : ∃ π', hcOrderBits (k + 1) π' = e ∧ π' 0 = 0 := ⟨π, hπ, hπ0⟩
        have hval : w5 0 = hcWitnessVal (k + 1) x e := by
          rw [hw50, hw40, hw30, show w2 0 = 1 by simp [w2, w1], one_mul, hcWitnessVal,
            dite_eq_left hhex, hcOrderBits_injective (k + 1) (hhex.choose_spec.1.trans hπ.symm)]
          exact Finset.prod_congr rfl fun i _ => htape_x (π i) (π (finRotate (k + 1) i))
        rw [← hval]
        exact BSSMachine.runFrom_halted_mono ((BSSMachine.runFrom_add_of_reachIn
          (((((hpre.trans hrow_r).trans h31).trans hcol_r).trans
            (reachIn_idxZero_pair rfl rfl)).trans hedge_r)).trans
          (runFrom_one_halted_of_eq rfl)) (by omega)
      · push Not at hcols
        obtain ⟨tf, htf, _, _, hcol_f⟩ := hcolFail hcols
        refine hc_run_succ_haltZero x e (fun ⟨π, hπ, _⟩ => ?_)
          (((hpre.trans hrow_r).trans h31).trans hcol_f) (by omega)
        rcases hcols with ⟨u, hu, hne1⟩
        exact hne1 (hc_card_one_of_unique _ (π.symm ⟨u, hu⟩) fun i => by
          simp [htape_perm hπ i ⟨u, hu⟩, Equiv.eq_symm_apply])
    · push Not at hrows
      obtain ⟨tf, htf, _, _, hrow_f⟩ := hrowFail hrows
      refine hc_run_succ_haltZero x e (fun ⟨π, hπ, _⟩ => ?_) (hpre.trans hrow_f) (by omega)
      rcases hrows with ⟨i, hi, hne1⟩
      exact hne1 (hc_card_one_of_unique _ (π ⟨i, hi⟩) fun u => by
        simp [htape_perm hπ ⟨i, hi⟩ u, eq_comm])

private theorem hcFamily_sum_witness {K : Type u} [Field K] (n : ℕ) (x : Fin (n * n) → K) :
    ∑ e : Fin (n * n) → Bool, hcWitnessVal n x e = MvPolynomial.eval x ((hcFamily K).poly n) := by
  classical
  dsimp only [hcFamily]
  cases n with
  | zero =>
    have : IsEmpty (Fin (0 * 0)) := ⟨fun i => i.elim0⟩
    rw [Matrix.hamiltonianCycleSum, Finset.sum_eq_single_of_mem 1
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Set.bijOn_univ.2 (Equiv.bijective _),
        fun i => i.elim0⟩) fun σ _ hne => absurd (Subsingleton.elim _ _) hne]
    simp [hcWitnessVal]
  | succ k =>
    rw [RingHom.map_hamiltonianCycleSum, Matrix.hamiltonianCycleSum_eq_sum_orders]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ _),
      Finset.sum_image (hcOrderBits_injective (k + 1)).injOn]
    · refine Finset.sum_congr rfl fun π hπ => ?_
      have hex : ∃ π', hcOrderBits (k + 1) π' = hcOrderBits (k + 1) π ∧ π' 0 = 0 :=
        ⟨π, rfl, (Finset.mem_filter.mp hπ).2⟩
      simp only [hcWitnessVal, hex, ↓reduceDIte, hcOrderBits_injective (k + 1) hex.choose_spec.1]
      exact Finset.prod_congr rfl fun i _ => by simp [genericMatrix]
    · intro e _ he
      have hnotex : ¬ ∃ π, hcOrderBits (k + 1) π = e ∧ π 0 = 0 := by
        rintro ⟨π, rfl, hπ0⟩
        exact he (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ0⟩))
      simp [hcWitnessVal, hnotex]

/-- **Uniform BSS membership of the Hamiltonian cycle polynomial in Bürgisser's `∑·FP_K`:** over
**every** field `K` (including characteristic `2`!), `(hcFamily K).toFieldFuncFamily ∈ SumFP_BSS K`,
witnessed by the explicit uniform `O(n²)`-time machine `hcBSSMachine K` summing over `n²` Boolean
permutation-table bits. -/
theorem hcFamily_mem_SumFP_BSS (K : Type u) [Field K] :
    (hcFamily K).toFieldFuncFamily ∈ SumFP_BSS K := by
  refine mem_SumFP_BSS_of_sq_witness (fun n => (genericMatrix K n).hamiltonianCycleSum)
    (hcBSSMachine K) 120 hcWitnessVal (fun n x e => ?_) (fun n x => (hcFamily_sum_witness n x).symm)
  have hle : 60 * (n + 1) ^ 2 ≤ 120 * (n * n + 1) := by cases n <;> nlinarith only
  cases n with
  | zero =>
    obtain ⟨ti, hti, idx2, h1, _, h8, hinit⟩ := hc_run_init x e
    refine BSSMachine.runFrom_halted_mono ((BSSMachine.runFrom_add_of_reachIn (b := 1)
      (hinit.trans (b := 1) ⟨_, step_idxBranchEq_true rfl (by rw [h1, h8]), rfl⟩)).trans ?_)
      (by omega)
    exact (runFrom_one_halted_of_eq rfl).trans
      (congrArg BSSOutcome.halted (Function.update_self ..))
  | succ k => exact BSSMachine.runFrom_halted_mono (hc_run_succ x e) hle

end UniformSumFPMachines

end Cslib.BSS
