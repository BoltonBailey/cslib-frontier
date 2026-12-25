/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compare
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
public import CslibFrontier.Foundations.Data.Finset.KthLargest

/-!
# The parts of the rank procedure

The pieces of the rank procedure that do not depend on its witness search. The rank procedure,
added later, is a digit procedure for a digit of the zero-padded `k`-th largest of `n` streams.
Its operands are one digit procedure that reads the index `i` from a global register `ia`.

* The swap (`Turing.CounterProgram.WithCalls.Digits.swapBody`) asks such an operand at the index
  in a second global register `ib`. The comparison automaton
  (`Turing.CounterProgram.WithCalls.Digits.cmpBody`) asks its first operand through `ia` and its
  second through the swap.
* The positive-part scan (`Turing.CounterProgram.WithCalls.Digits.posBody`) answers the positive
  part of a prefix modulo `256`, from one comparison scan against the zero stream.
* The call at two indices (`Turing.CounterProgram.WithCalls.Digits.callAt`) asks a procedure with
  the indices and the place taken from the frame of the rank procedure, and gives the global
  registers their values back.
* The witness test (`Turing.CounterProgram.WithCalls.Digits.rankWitness`) on the codes of the
  comparisons of `x i` with every `x v`: the first witness gives the `k`-th largest prefix modulo
  `256`, and two of these residues give the code of a digit of the zero-padded `k`-th largest.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.swapBody`: the operand at the index in a second global
  register.
* `Turing.CounterProgram.WithCalls.Digits.posBody`: the positive part of a prefix modulo `256`.
* `Turing.CounterProgram.WithCalls.Digits.callAt`: a call at two indices.
* `Turing.CounterProgram.WithCalls.Digits.rankWitness`: the witness test.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.swapBody_digitProc`: the swap answers the operand at the
  second index.
* `Turing.CounterProgram.WithCalls.Digits.posBody_runs`: the positive part of a prefix.
* `Turing.CounterProgram.WithCalls.Digits.callAt_runs`: the call stores the answer and restores
  the global registers.
* `Turing.CounterProgram.WithCalls.Digits.rankWitness_residue`: the `k`-th largest prefix modulo
  `256` from the first witness, or `0` without one.
* `Turing.CounterProgram.WithCalls.Digits.code_diffDigit_zeroPaddedRankApprox`: the code of a
  digit of the zero-padded `k`-th largest from two residues.
-/


public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### The operand at a second index -/

/-- The operand at the index in global register `ib`, for an operand `d` that reads its index
from global register `ia`: put the value of `ib` into `ia`, ask `d`, and put the old value of `ia`
back. -/
@[expose] def swapBody (ia ib d : ℕ) : Stmt :=
  .seq (.load 1 ia) <| .seq (.load 2 ib) <| .seq (.store ia (.reg 2)) <|
  .seq (.call 0 d []) (.store ia (.reg 1))

/-- **The operand at a second index.** If `d` answers the streams `x g` and reads its index from
global register `ia`, the swap answers `x` at the global registers with the value of `ib` in
`ia`. The global registers have at most `L` entries below `2 ^ M`. -/
theorem swapBody_digitProc {e ia ib d pl J D b L M : ℕ} {Ok : List ℕ → Prop}
    {x : List ℕ → ℕ → ℤ} (he : P.body e = swapBody ia ib d)
    (hd : DigitProc P w W G pl d Ok x J D b) (hx : ∀ g, Ok g → IsSignedStream (x g))
    (hia : ia ≠ pl) (hib : ib ≠ pl) (hpl : pl < L) (hJ : J + 16 ≤ 2 ^ M)
    (hW : 3 * (2 * M + 1) ≤ W) (hG : L * (2 * M + 1) ≤ G) :
    DigitProc P w W G pl e
      (fun g => ia < g.length ∧ Small L M g ∧ Ok (write g ia (g.getD ib 0)))
      (fun g => x (write g ia (g.getD ib 0))) J D (b + 3 * (2 * M + 1) + 1) := by
  intro g ⟨hlen, hsm, hok⟩ j hj _ rfl
  rw [he]
  set a := g.getD ia 0
  set c := g.getD ib 0
  set v := code (x (write g ia c) j)
  have hv : v < 2 ^ M := by have := code_le (hx _ hok j); omega
  have ha : a < 2 ^ M := hsm.getD_lt ia
  have hc : c < 2 ^ M := hsm.getD_lt ib
  have hpj : Small L M (write g pl j) := hsm.write hpl (by omega)
  have hpc : Small L M (write (write g ia c) pl j) :=
    (hsm.write (lt_of_lt_of_le hlen hsm.1) hc).write hpl (by omega)
  have hsl : ∀ r : List ℕ, Small 3 M r → width r ≤ W := fun r hr => hr.width_le.trans hW
  have hs₁ : Small 3 M [0, a] := ⟨by simp, by simp [ha]⟩
  have hs₂ : Small 3 M [0, a, c] := ⟨by simp, by simp [ha, hc]⟩
  have hs₃ : Small 3 M [v, a, c] := ⟨by simp, by simp [ha, hc, hv]⟩
  have hcall := hd.runs_call (i := 0) (r := [0, a, c]) (n := D * j + (b + 3 * (2 * M + 1) + 1))
    hok hj (hsl _ hs₂) (hsl _ hs₃) (by have := hs₂.width_le; omega)
  have hgj : width (write g pl j) ≤ G := hpj.width_le.trans hG
  have hgc : width (write (write g ia c) pl j) ≤ G := hpc.width_le.trans hG
  refine ⟨_, .seq (runs_load_eq (r' := [0, a]) ⟨hgj, by simp⟩ ⟨hgj, hsl _ hs₁⟩ ?_)
    (.seq (runs_load_eq (r' := [0, a, c]) ⟨hgj, hsl _ hs₁⟩ ⟨hgj, hsl _ hs₂⟩ ?_)
    (.seq (runs_store_eq ⟨hgj, hsl _ hs₂⟩ ⟨hgc, hsl _ hs₂⟩ ?_) (.seq hcall
    (runs_store_eq ⟨hgc, hsl _ hs₃⟩ ⟨hgj, hsl _ hs₃⟩ ?_)))), rfl, rfl⟩
  · rw [getD_write_ne hia]; rfl
  · rw [getD_write_ne hib]; rfl
  · simp only [Expr.eval_reg, List.getD_cons_succ, List.getD_cons_zero]
    exact write_comm _ (Ne.symm hia) _ _
  · simp only [Expr.eval_reg, write, List.tail_cons, List.getD_cons_succ, List.getD_cons_zero]
    rw [write_comm _ (Ne.symm hia), write_write, write_getD_self hlen]

/-! ### The positive part of a prefix modulo `256` -/

/-- The state update of `posBody`: the comparison state against the zero stream and the prefix
modulo `256`. -/
private def posF (_ c₁ _ : ℕ) (st : List ℕ) : List ℕ :=
  [cmpCode (st.getD 0 0) c₁ 6, (2 * st.getD 1 0 + c₁ + 250) % 256]

private theorem scanFold_posF {x : ℕ → ℤ} (hx : IsSignedStream x) {c₂ : ℕ → ℕ} :
    ∀ n, scanFold posF (fun i => code (x i)) c₂ 0 n [13, 0] =
      [(cmpAt x (fun _ => 0) n + 13).toNat, (windowVal x 0 n % 256).toNat]
  | 0 => rfl
  | n + 1 => by
    rw [scanFold_succ', scanFold_posF hx n, Nat.zero_add]
    have h₁ := code_cast (hx n)
    simp only [posF, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true]
    refine ⟨cmpCode_cmpAt hx isSignedStream_zero n, ?_⟩
    simp only [windowVal, zero_add]
    omega

/-- The positive part modulo `256` of the prefix through the place `K` at the place register:
scan the places `0, …, K` with the comparison automaton against the zero stream and the prefix
modulo `256`, and answer the residue if the comparison is not negative, else `0`. -/
@[expose] def posBody (pl d : ℕ) : Stmt :=
  .seq (zeroScan pl 1 1 (.assign 4 (.const 13)) d d
    (.seq (.assign 4 (cmpExpr (.reg 4) (.reg 1) (.const 6)))
      (.assign 5 (.mod (.add (.add (.mul (.const 2) (.reg 5)) (.reg 1)) (.const 250))
        (.const 256)))))
    (.assign 0 (.mul (.reg 5) (.sub (.const 1) (.sub (.const 13) (.reg 4)))))

/-- **The positive part of a prefix.** Started with the place `K` in the place register,
`posBody` answers `max 0 p % 256` for the prefix `p = intPrefix (x g) K`, within the budget
`D * K + (b + D + 47)`. -/
theorem posBody_runs {p pl d J D b M : ℕ} {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ}
    (hp : P.body p = posBody pl d) (hd : DigitProc P w W G pl d Ok x J D b) (hD : 2 ≤ D)
    (hM : J + 1024 ≤ 2 ^ M) (hW : 12 * (2 * M + 1) ≤ W) {g : List ℕ} (hg : Ok g)
    (hx : IsSignedStream (x g)) {K : ℕ} (hK : K + 1 ≤ J) :
    P.Triple w W G (D * K + (b + D + 47)) (· = (write g pl K, [])) (P.body p)
      fun y => y.1 = write g pl K ∧ y.2.getD 0 0 = (max 0 (intPrefix (x g) K) % 256).toNat := by
  rintro _ rfl
  rw [hp]
  have hR : Room W G pl J g := room_of_le hW hM fun j hj => hd.width_write_le hg hj
  have hrun := zeroScan_runs (Inv := fun st => ∃ s a, st = [s, a] ∧ s ≤ 26 ∧ a ≤ 255) (Ws := 34)
    (f := posF) (setup := .assign 4 (.const 13))
    (step := .seq (.assign 4 (cmpExpr (.reg 4) (.reg 1) (.const 6)))
      (.assign 5 (.mod (.add (.add (.mul (.const 2) (.reg 5)) (.reg 1)) (.const 250))
        (.const 256))))
    (m := 1) (ahead := 1) (t := K) (st₀ := [13, 0]) (N := D * K + (b + D + 47)) hd hd hD hg
    hx hx hR
    (fun st ⟨s, a, hs, hs', ha⟩ => by subst hs; exact ⟨by simp, by simp; omega⟩)
    (fun st ⟨s, a, hs, hs', ha⟩ => by
      subst hs
      exact (Small.width_le (c := 2) (s := 8) ⟨by simp, by simp; omega⟩).trans (by omega))
    (fun _ c₁ _ _ _ _ _ => ⟨_, _, rfl, cmpCode_le _ _ _, by omega⟩)
    (fun i c₁ c₂ r st n hi ⟨s, a, hs, hs', ha⟩ hc₁ hc₂ hr => by
      subst hs
      have := cmpCode_le s c₁ 6
      refine runs_of_end_eq (.seq (.assign ?_ ?_) (.assign ?_ ?_)) ?_
      all_goals try simp only [write, List.headD, List.tail_cons, Expr.eval, List.getD_cons_zero,
        List.getD_cons_succ, eval_cmpExpr, posF]
      all_goals exact hR i hi.le _ (by simp) (by bound_entries))
    (by norm_num) (by
      refine runs_of_end_eq (.assign ?_ ?_) ?_
      all_goals simp only [write, List.headD, List.tail_cons, Expr.eval, List.tail_nil]
      all_goals exact hR 0 (by omega) _ (by simp) (by bound_entries)) ⟨13, 0, rfl, by omega,
        by omega⟩ hK
    (by have : D * (K + 1) = D * K + D := by ring
        omega)
  rw [scanFold_posF hx, cmpAt_succ, ← intPrefix_eq_windowVal] at hrun
  have hc := cmpPrefix_mem_Icc (x g) (fun _ => 0) K
  have hcmp := cmpPrefix_eq_clamp_sub hx isSignedStream_zero K
  have h0 : intPrefix (fun _ => (0 : ℤ)) K = 0 := by simp [intPrefix]
  rw [h0, sub_zero] at hcmp
  refine ⟨_, .seq hrun (.assign ?_ ?_), rfl, ?_⟩
  all_goals try simp only [write, List.tail_cons, Expr.eval, List.getD_cons_zero,
    List.getD_cons_succ]
  · exact hR K (by omega) _ (by simp) (by have := hc.2; bound_entries)
  · exact hR K (by omega) _ (by simp) (by
      have := hc.2
      have := Int.emod_nonneg (intPrefix (x g) K) (by norm_num : (256 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (intPrefix (x g) K) (by norm_num : (0 : ℤ) < 256)
      refine List.forall_mem_cons.2 ⟨(Nat.mul_le_mul_left _
        (show 1 - (13 - (cmpPrefix (x g) (fun _ => 0) K + 13).toNat) ≤ 1 by omega)).trans
          (by omega), by bound_entries⟩)
  · rcases le_or_gt 0 (intPrefix (x g) K) with h | h
    · rw [max_eq_right h, show 13 - (cmpPrefix (x g) (fun _ => 0) K + 13).toNat = 0 by omega]
      simp
    · rw [max_eq_left h.le, show 1 - (13 - (cmpPrefix (x g) (fun _ => 0) K + 13).toNat) = 0 by
        omega]
      simp

/-! ### A call at two indices -/

/-- Ask procedure `q` into local register `R` with the indices in local registers `ra`, `rb` in
the index registers `ia`, `ib` and the place in local register `4` in the place register, and
give these global registers their values back from local registers `14`, `15` and `1`. -/
@[expose] def callAt (pl ia ib ra rb R q : ℕ) : Stmt :=
  .seq (.store ia (.reg ra)) <| .seq (.store ib (.reg rb)) <| .seq (.store pl (.reg 4)) <|
  .seq (.call R q []) <| .seq (.store pl (.reg 1)) <| .seq (.store ia (.reg 14))
    (.store ib (.reg 15))

private theorem write_pl_out {g : List ℕ} {pl ia ib : ℕ} (ha : pl ≠ ia) (hb : pl ≠ ib)
    (t i v K : ℕ) : write (write (write (write g pl t) ia i) ib v) pl K =
      write (write (write g ia i) ib v) pl K := by
  rw [write_comm g ha, write_comm _ hb, write_write]

private theorem write_restore {g : List ℕ} {ia ib : ℕ} (hab : ia ≠ ib) (ha : ia < g.length)
    (hb : ib < g.length) (a v : ℕ) :
    write (write (write (write g ia a) ib v) ia (g.getD ia 0)) ib (g.getD ib 0) = g := by
  rw [write_comm _ (Ne.symm hab), write_write, write_write, write_getD_self ha,
    write_getD_self hb]

/-- **A call at two indices.** If procedure `q` answers `v` at the global registers `g` with the
indices `a`, `a'` in `ia`, `ib` and the place `K`, `callAt` stores `v` in local register `R` and
ends with the global registers it started with. -/
theorem callAt_runs {q pl ia ib ra rb R t K a a' v nq N L M : ℕ} {g rr r' : List ℕ}
    (hq : P.Runs w W G (P.body q) (write (write (write g ia a) ib a') pl K, []) nq
      (write (write (write g ia a) ib a') pl K, r')) (hv : r'.getD 0 0 = v)
    (hn : 16 * (2 * M + 1) + 1 + nq ≤ N) (hla : ia < g.length) (hlb : ib < g.length)
    (hsg : Small L M g) (hia : ia ≠ pl) (hib : ib ≠ pl) (hab : ia ≠ ib) (hpl : pl < L)
    (hW : 16 * (2 * M + 1) ≤ W) (hG : L * (2 * M + 1) ≤ G) (hrs : Small 16 M rr)
    (h1 : rr.getD 1 0 = t) (h4 : rr.getD 4 0 = K) (hra : rr.getD ra 0 = a)
    (hrb : rr.getD rb 0 = a') (h14 : rr.getD 14 0 = g.getD ia 0)
    (h15 : rr.getD 15 0 = g.getD ib 0) (hvM : v < 2 ^ M) (hR : R < 16)
    (hR' : R ≠ 1 ∧ R ≠ 14 ∧ R ≠ 15) :
    P.Runs w W G (callAt pl ia ib ra rb R q) (write g pl t, rr) N (write g pl t, write rr R v) := by
  have ha : a < 2 ^ M := hra ▸ hrs.getD_lt ra
  have ha' : a' < 2 ^ M := hrb ▸ hrs.getD_lt rb
  have hK : K < 2 ^ M := h4 ▸ hrs.getD_lt 4
  have ht : t < 2 ^ M := h1 ▸ hrs.getD_lt 1
  have hiaL : ia < L := lt_of_lt_of_le hla hsg.1
  have hibL : ib < L := lt_of_lt_of_le hlb hsg.1
  set gc := write (write g ia a) ib a' with hgc
  have hF : ∀ g₁ r₁, Small L M g₁ → Small 16 M r₁ → Fits W G (g₁, r₁) :=
    fun _ _ h₁ h₂ => ⟨h₁.width_le.trans hG, h₂.width_le.trans hW⟩
  have s0 : Small L M (write g pl t) := hsg.write hpl ht
  have s1 : Small L M (write (write g pl t) ia a) := s0.write hiaL ha
  have s2 : Small L M (write (write (write g pl t) ia a) ib a') := s1.write hibL ha'
  have sc : Small L M gc := (hsg.write hiaL ha).write hibL ha'
  have s3 : Small L M (write gc pl K) := sc.write hpl hK
  have s4 : Small L M (write gc pl t) := sc.write hpl ht
  have s5 : Small L M (write (write gc pl t) ia (g.getD ia 0)) := s4.write hiaL (hsg.getD_lt ia)
  have r1 : Small 16 M (write rr R (r'.getD 0 0)) := hrs.write hR (hv ▸ hvM)
  have hl : ia < (write g pl t).length ∧ ib < (write g pl t).length := by
    simp only [length_write]; omega
  have hback : write gc pl t = write (write (write g pl t) ia a) ib a' := by
    rw [← write_pl_out (Ne.symm hia) (Ne.symm hib) t a a' t]
    have hpt : (write (write (write g pl t) ia a) ib a').getD pl 0 = t := by
      rw [getD_write_ne (Ne.symm hib), getD_write_ne (Ne.symm hia), getD_write_self]
    refine (congrArg (write _ pl) hpt.symm).trans (write_getD_self ?_)
    simp only [length_write]; omega
  have hwr := hrs.width_le
  refine hv ▸ .seq (runs_store_eq (hF _ _ s0 hrs) (hF _ _ s1 hrs) ?_)
    (.seq (runs_store_eq (hF _ _ s1 hrs) (hF _ _ s2 hrs) ?_)
    (.seq (runs_store_eq (hF _ _ s2 hrs) (hF _ _ s3 hrs) ?_)
    (.seq (Runs.call (hF _ _ s3 hrs) hq (hF _ _ s3 r1) (by omega))
    (.seq (runs_store_eq (hF _ _ s3 r1) (hF _ _ s4 r1) ?_)
    (.seq (runs_store_eq (hF _ _ s4 r1) (hF _ _ s5 r1) ?_)
    (runs_store_eq (hF _ _ s5 r1) (hF _ _ s0 r1) ?_))))))
  · rw [Expr.eval_reg, hra]
  · rw [Expr.eval_reg, hrb]
  · rw [Expr.eval_reg, h4]
    exact write_pl_out (Ne.symm hia) (Ne.symm hib) t a a' K
  · rw [Expr.eval_reg, getD_write_ne hR'.1.symm, h1, write_write]
  · rw [Expr.eval_reg, getD_write_ne hR'.2.1.symm, h14]
  · rw [Expr.eval_reg, getD_write_ne hR'.2.2.symm, h15, hback,
      ← getD_write_ne (r := g) (v := t) hia, ← getD_write_ne (r := g) (v := t) hib]
    exact write_restore hab hl.1 hl.2 a a'

/-! ### Witnesses of the `k`-th largest prefix -/

/-- The witness test that the later rank procedure runs at the index `i`, on the codes of the
comparisons at the place `K`: at least `k` codes of comparisons of `x i` with `x v`, `v < n`, are
below `14` (the prefix of `x v` is at least that of `x i`), and fewer than `k` are below `13` (it
is larger). -/
@[expose] def rankWitness (x : ℕ → ℕ → ℤ) (n k K i : ℕ) : Bool :=
  decide (k ≤ (List.range n).countP (fun v => decide ((cmpPrefix (x i) (x v) K + 13).toNat < 14)) ∧
    (List.range n).countP (fun v => decide ((cmpPrefix (x i) (x v) K + 13).toNat < 13)) < k)

open Finset in
/-- **The positive part of the `k`-th largest prefix** modulo `256` from the first witness, or
`0` without one. -/
theorem rankWitness_residue {x : ℕ → ℕ → ℤ} {n k : ℕ} (hx : ∀ i < n, IsSignedStream (x i))
    (hk : 0 < k) (K : ℕ) :
    (if ((List.range n).find? (rankWitness x n k K)).getD n < n then
      (max 0 (intPrefix (x (((List.range n).find? (rankWitness x n k K)).getD n)) K) % 256).toNat
      else 0) =
      (Finset.kthLargest k (Finset.range n) (fun i => intPrefix (x i) K) % 256).toNat := by
  have hcnt : ∀ i < n, ∀ q ∈ ({13, 14} : Finset ℕ),
      (List.range n).countP (fun v => decide ((cmpPrefix (x i) (x v) K + 13).toNat < q)) =
        #{v ∈ Finset.range n | intPrefix (x i) K + 14 ≤ intPrefix (x v) K + q} := by
    intro i hi q hq
    rw [card_def, filter_val, range_val, Multiset.range, Multiset.filter_coe, Multiset.coe_card,
      ← List.countP_eq_length_filter]
    refine List.countP_congr fun v hv => ?_
    have hv' := List.mem_range.mp hv
    rw [cmpPrefix_eq_clamp_sub (hx i hi) (hx v hv')]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    simp only [decide_eq_true_eq]
    rcases hq with rfl | rfl <;> omega
  cases h : (List.range n).find? (rankWitness x n k K) with
  | some a =>
    have ha := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hw := List.find?_some h
    simp only [Option.getD_some, ha, ↓reduceIte, rankWitness, decide_eq_true_eq] at hw ⊢
    rw [hcnt a ha 14 (by simp), hcnt a ha 13 (by simp)] at hw
    rw [Cslib.ForMathlib.Finset.kthLargest_eq_max_of_witness (x := a)
      (by convert hw.1 using 3; push_cast; omega) (by convert hw.2 using 3; push_cast; omega)]
  | none =>
    simp only [Option.getD_none, lt_irrefl, ↓reduceIte]
    rw [Cslib.ForMathlib.Finset.kthLargest_eq_zero_of_forall_not_witness hk fun i hi h₁ => ?_]
    · rfl
    have hi' := Finset.mem_range.mp hi
    have hw := List.find?_eq_none.mp h i (List.mem_range.mpr hi')
    simp only [rankWitness, decide_eq_true_eq, not_and, not_lt] at hw
    rw [hcnt i hi' 14 (by simp), hcnt i hi' 13 (by simp)] at hw
    convert hw (by convert h₁ using 3; push_cast; omega) using 3
    push_cast
    omega

/-- **The code of a rank digit** from the positive parts modulo `256` of the `k`-th largest
prefixes through `t + 4` and `t + 3`. -/
theorem code_diffDigit_zeroPaddedRankApprox {x : ℕ → ℕ → ℤ} {n k t : ℕ}
    (hx : ∀ i < n, IsSignedStream (x i)) (hvx : ∀ i < n, streamVal (x i) ≤ 1) :
    code (diffDigit (zeroPaddedRankApprox k (Finset.range n) x) t) = decodeCode
      ((Finset.kthLargest k (Finset.range n) (fun i => intPrefix (x i) (t + 4)) % 256).toNat / 16)
      ((Finset.kthLargest k (Finset.range n) (fun i => intPrefix (x i) (t + 3)) % 256).toNat / 16)
      t := by
  have hdig : IsSignedDigit (diffDigit (zeroPaddedRankApprox k (Finset.range n) x) t) :=
    diffDigit_isSignedStream (z := Finset.kthLargest k (Finset.range n) fun i => streamVal (x i))
      (by
        rw [abs_of_nonneg Finset.kthLargest_nonneg]
        exact Finset.kthLargest_le zero_le_one fun i hi => hvx i (Finset.mem_range.mp hi))
      (zeroPaddedRankApprox_isScaledApprox k _ fun i hi => hx i (Finset.mem_range.mp hi)) t
  have h16 : ∀ z : ℤ, (z % 256).toNat / 16 = (z / 16 % 16).toNat := fun z => by omega
  rw [code_diffDigit hdig]
  refine decodeCode_congr (h16 _).symm fun ht0 => ?_
  rw [zeroPaddedRankApprox, show t - 1 + 4 = t + 3 by omega, h16]

end Turing.CounterProgram.WithCalls.Digits
