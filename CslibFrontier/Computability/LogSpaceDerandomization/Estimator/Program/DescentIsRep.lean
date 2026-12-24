/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentCandCode
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStep
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateList
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.Range

/-!
# The representative test of a candidate as a scan

The route of a group keeps a candidate `c` only if it is a representative
(`Cslib.RowCompression.IsRep`): it has a position, and no smaller candidate has the same one. The
positions are too large to keep in a frame, so the test only asks two procedures about them: one
tells whether a candidate has a position, the other whether two candidates with positions have the
same one. The test scans the candidates below `c` with the bounded search
(`Turing.CounterProgram.WithCalls.Stmt.search`); its frame holds only candidate numbers and their
codes.

A candidate `c` of a group whose list before the group has length `N` is passed by its code
`PositionDescent.candCode N c` (DescentCandCode), and a procedure receives the codes of two
candidates as one pair.

The frame of the test holds `c`, `N`, a candidate below `c`, two codes and their pair. Two
separate assumptions bound it: the diagonal pairs of the codes of the candidates up to `c` are
below `2 ^ s`, which bounds the codes, their pairs and the candidates
(`Cslib.ForMathlib.Nat.pair_lt_of_diag`, `PositionDescent.lt_two_pow_of_candCode_diag`); and
`N < 2 ^ s`, which the codes do not imply.

## Main definitions

* `PositionDescent.RepCalls`: the procedures that the test asks about positions.
* `PositionDescent.isRepBody`: the representative test, on `[c, N]`.

## Main results

* `PositionDescent.isRep_triple`: the test returns `1` exactly for a representative and keeps
  the global registers.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Cslib.RowCompression

attribute [-simp] List.getD_eq_getElem?_getD

namespace PositionDescent

section Body

variable (a : DescentIdx) (reach same : ℕ)

/-- Whether the candidate in register `6` has the position of the candidate with the code in
register `2`, into register `7`: its code goes to register `3`, procedure `reach` tells whether it
has a position, and procedure `same` compares the two. -/
private def repStep : Stmt :=
  .seq (.assign 3 (candCodeE (.reg 6) (.reg 1))) <| .seq (.prim 7 a.pair [.reg 3, .reg 3]) <|
  .seq (.call 7 reach [.reg 7, .const 0, .const 0]) <|
    .ite (.const 0) (.reg 7) (.seq (.prim 7 a.pair [.reg 3, .reg 2]) (.call 7 same [.reg 7]))
      .skip

/-- **The representative test**, on `[c, N]`: `1` if the candidate `c` of a group with an old list
of length `N` has a position and no candidate below `c` has the same one, `0` otherwise. Register
`4` holds whether `c` has a position, and the search for a smaller candidate with the same
position runs in registers `5` (the result), `6` (the candidate) and `7` (the test). -/
def isRepBody : Stmt :=
  .seq (.assign 2 (candCodeE (.reg 0) (.reg 1))) <| .seq (.prim 3 a.pair [.reg 2, .reg 2]) <|
  .seq (.call 4 reach [.reg 3, .const 0, .const 0]) <|
    .ite (.const 0) (.reg 4)
      (.seq (.search 5 6 7 (.reg 0) (repStep a reach same))
        (.assign 0 (.sub (.const 1) (.sub (.reg 0) (.reg 5)))))
      (.assign 0 (.const 0))

end Body

/-- The bounded search over a prefix `k ≤ m`, with the default `m`, returns at most `m`: the
bound `List.find?_range_getD_le` for the default `k`, moved to the default `m`. -/
private theorem find_range_getD_le_of_le (T : ℕ → Bool) {k m : ℕ} (hk : k ≤ m) :
    ((List.range k).find? T).getD m ≤ m := by
  have hle := List.find?_range_getD_le k T
  cases h : (List.range k).find? T with
  | none => exact le_rfl
  | some j =>
    rw [h, Option.getD_some] at hle
    exact hle.trans hk

variable {P : WithCalls} {w : List Bool} {W G n s : ℕ} {a : DescentIdx} {S : Spec}
  {reach same nR nS : ℕ} {ι : Type*} [DecidableEq ι] {pos : ℕ → Option ι} {g : List ℕ}
  {c N : ℕ}

/-- The two procedures that the test calls, at the global registers `g` for the candidates up to
`c` of a group with an old list of length `N`: `reach` on the pair of the codes of a candidate
returns whether it has a position, and `same` on the pair of the codes of `j` and `c`, both with
positions, returns whether the positions are equal. Both keep the global registers. -/
structure RepCalls [DecidableEq ι] (S : Spec) (P : WithCalls) (w : List Bool)
    (W G reach same nR nS : ℕ) (pos : ℕ → Option ι) (g : List ℕ) (c N : ℕ) : Prop where
  reach : ∀ j ≤ c, S.Call P w W G reach g
    [Nat.pair (candCode N j) (candCode N j), 0, 0] nR fun g' v =>
      g' = g ∧ v = (decide (pos j ≠ none)).toNat
  same : pos c ≠ none → ∀ j < c, pos j ≠ none → S.Call P w W G same g
    [Nat.pair (candCode N j) (candCode N c)] nS fun g' v =>
      g' = g ∧ v = (decide (pos j = pos c)).toNat

/-- The registers of the scan before the test of the candidate `k`. -/
private def ScanRegs (s c N : ℕ) (r : List ℕ) : Prop :=
  Small 16 s r ∧ r.getD 0 0 = c ∧ r.getD 1 0 = N ∧ r.getD 2 0 = candCode N c

/-- Ask `reach` whether the candidate `j ≤ c` with its code in register `i` has a position: the
pair of the code with itself goes to register `i'`, and the answer to register `k`. -/
private theorem RepCalls.reach_seq (hC : RepCalls S P w W G reach same nR nS pos g c N)
    (hW : 16 * (2 * s + 1) ≤ W) (hs : 0 < s) (hpair : PrimComputes P a.pair Nat.pair)
    (hg : width g ≤ G) {r : List ℕ} (hr : Small 16 s r) {i i' k j : ℕ} (hi' : i' < 16)
    (hk : k < 16) (hj : j ≤ c) (hrj : r.getD i 0 = candCode N j)
    (hsz : Nat.pair (candCode N j) (candCode N j) < 2 ^ s) (hn : 16 * (2 * s + 1) + 1 + nR ≤ n)
    {st : Stmt} {Q : List ℕ × List ℕ → Prop}
    (cont : Small 16 s (write (write r i' (Nat.pair (candCode N j) (candCode N j))) k
        (decide (pos j ≠ none)).toNat) →
      P.Triple w W G n (· = (g, write (write r i' (Nat.pair (candCode N j) (candCode N j))) k
        (decide (pos j ≠ none)).toNat)) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.prim i' a.pair [.reg i, .reg i])
      (.seq (.call k reach [.reg i', .const 0, .const 0]) st)) Q := by
  refine tPair hW hpair hg hr hi' (by rw [hrj]; exact hsz) fun hr₂ => ?_
  rw [hrj] at hr₂ ⊢
  refine tCallC (s' := s) hW le_rfl ?_ (hC.reach j hj) hg hr₂ hn hk fun g' v ⟨hg', hv'⟩ =>
    ⟨hg' ▸ hg, hv' ▸ (Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow hs.ne'), fun hr₃ => ?_⟩
  · simp only [List.map_cons, List.map_nil, Expr.eval_reg, Expr.eval_const, getD_write_self]
  subst hg' hv'
  exact cont hr₃

/-- **One step of the scan** (`repStep`), at the candidate `k < c` in register `6`, with `N` in
register `1` and the code of `c` in register `2`: it writes the code of `k` to register `3` and a
value `t` to register `7` that is positive exactly if `k` has the position of `c`, and keeps the
global registers. -/
private theorem repStep_triple (hW : 16 * (2 * s + 1) ≤ W) (hs : 0 < s)
    (hpair : PrimComputes P a.pair Nat.pair) (hg : width g ≤ G)
    (hsz : ∀ j ≤ c, Nat.pair (candCode N j) (candCode N j) < 2 ^ s)
    (hC : RepCalls S P w W G reach same nR nS pos g c N) (hpc : pos c ≠ none)
    (hn : 16 * (2 * s + 1) + 1 + max nR nS ≤ n) {k : ℕ} (hk : k < c) {r : List ℕ}
    (hsm : Small 16 s r) (h1 : r.getD 1 0 = N) (h2 : r.getD 2 0 = candCode N c)
    (h6 : r.getD 6 0 = k) :
    P.Triple w W G n (· = (g, r)) (repStep a reach same) fun x => ∃ t,
      (0 < t ↔ decide (pos k = pos c) = true) ∧ Small 16 s x.2 ∧
        x = (g, write (write r 3 (candCode N k)) 7 t) := by
  have hv : (candCodeE (.reg 6) (.reg 1)).eval r = candCode N k := by
    rw [eval_candCodeE, Expr.eval_reg, Expr.eval_reg, h1, h6]
  have h1s : 1 < 2 ^ s := Nat.one_lt_two_pow hs.ne'
  refine Triple.assign_seq_of_small hW hg hsm (i := 3) (by omega)
    (hv ▸ (Nat.left_le_pair _ _).trans_lt (hsz k hk.le)) fun hr₁ => ?_
  rw [hv] at hr₁ ⊢
  refine hC.reach_seq hW hs hpair hg hr₁ (by omega) (by omega) hk.le (getD_write_self ..)
    (hsz k hk.le) (by omega) fun hr₃ => ?_
  rw [write_write] at hr₃ ⊢
  by_cases hk' : pos k = none
  · refine Triple.ite_of_ge (by simp [hk', getD_write_self]) (Triple.skip fun x hx => ?_)
    subst hx
    refine ⟨fits_of_small hW hg hr₃, 0, ?_, hr₃, by simp [hk']⟩
    simp only [lt_self_iff_false, decide_eq_true_eq, false_iff]
    rw [hk']
    exact Ne.symm hpc
  · refine Triple.ite_of_lt (by simp [hk', getD_write_self]) ?_
    set r₃ := write (write r 3 (candCode N k)) 7 (decide (pos k ≠ none)).toNat
    have h2' : r₃.getD 2 0 = candCode N c := by
      rw [getD_write_ne (by omega), getD_write_ne (by omega), h2]
    have h3' : r₃.getD 3 0 = candCode N k := by rw [getD_write_ne (by omega), getD_write_self]
    refine tPair hW hpair hg hr₃ (i := 7) (j := 3) (m := 2) (by omega)
      (by rw [h3', h2']; exact Cslib.ForMathlib.Nat.pair_lt_of_diag (hsz k hk.le) (hsz c le_rfl))
      fun hr₄ => ?_
    rw [h3', h2'] at hr₄ ⊢
    refine Triple.call_of_small_of_call hW (i := 7) (by omega) ?_ (hC.same hpc k hk hk') hg hr₄
      (by omega)
      fun g' v ⟨hg', hv'⟩ => ⟨hg' ▸ hg, hv' ▸ (Bool.toNat_le _).trans_lt h1s, fun hr₅ => ?_⟩
    · simp only [List.map_cons, List.map_nil, Expr.eval_reg, getD_write_self]
    subst hg' hv'
    refine ⟨(decide (pos k = pos c)).toNat, ?_, hr₅, ?_⟩
    · cases decide (pos k = pos c) <;> simp
    · simp only [r₃, write_write]

open Classical in
/-- The value of the test from the result of the search: `1` exactly if no candidate below `c`
has the position of `c`. -/
private theorem rep_value (hpc : pos c ≠ none) :
    1 - (c - ((List.range c).find? fun k => decide (pos k = pos c)).getD c) =
      (decide (IsRep pos c)).toNat := by
  have hfind : ((List.range c).find? fun k => decide (pos k = pos c)).getD c = c ↔
      ∀ j < c, ¬ decide (pos j = pos c) = true := by
    rw [Cslib.ForMathlib.List.find?_range_getD_eq_self_iff, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none, List.find?_eq_none]
    simp only [List.mem_range]
  by_cases hrep : IsRep pos c
  · rw [hfind.mpr fun j hj => by simpa using hrep.2 j hj, decide_eq_true hrep]
    simp
  · have hne : ((List.range c).find? fun k => decide (pos k = pos c)).getD c ≠ c := fun h =>
      hrep ⟨hpc, fun j hj => by simpa using hfind.mp h j hj⟩
    rw [decide_eq_false hrep]
    have := List.find?_range_getD_le c fun k => decide (pos k = pos c)
    simp only [Bool.toNat_false]
    omega

open Classical in
/-- The scan of the candidates below `c`, once `c` has a position, and the value of the test. -/
private theorem repScan_triple (hW : 16 * (2 * s + 1) ≤ W) (hs : 0 < s)
    (hpair : PrimComputes P a.pair Nat.pair) (hg : width g ≤ G)
    (hsz : ∀ j ≤ c, Nat.pair (candCode N j) (candCode N j) < 2 ^ s)
    (hC : RepCalls S P w W G reach same nR nS pos g c N) (hpc : pos c ≠ none)
    (hn : 16 * (2 * s + 1) + 1 + max nR nS ≤ n) {r : List ℕ} (hr : ScanRegs s c N r) :
    P.Triple w W G n (· = (g, r)) (.seq (.search 5 6 7 (.reg 0) (repStep a reach same))
      (.assign 0 (.sub (.const 1) (.sub (.reg 0) (.reg 5))))) fun x =>
      x.1 = g ∧ x.2.getD 0 0 = (decide (IsRep pos c)).toNat := by
  let T : ℕ → Bool := fun k => decide (pos k = pos c)
  have h1s : 1 < 2 ^ s := Nat.one_lt_two_pow hs.ne'
  have hc := lt_two_pow_of_candCode_diag hsz
  refine Triple.seq (mid := fun x => (x.1 = g ∧ ScanRegs s c N x.2) ∧
      x.2.getD 5 0 = ((List.range c).find? T).getD c)
    (Triple.search (T := T) (m := c) (pre := (· = (g, r)))
      (I := fun _ x => x.1 = g ∧ ScanRegs s c N x.2) (by decide) (fun g' r h => ?_)
      (fun k x h => ?_) fun k hk => ?_) ?_
  · cases h
    obtain ⟨hsm, h0, h1, h2⟩ := hr
    refine ⟨h0, fits_of_small hW hg hsm, fits_of_small hW hg (hsm.write (by omega) hc), rfl,
      (hsm.write (by omega) hc).write (by omega) (Nat.two_pow_pos s), ?_⟩
    exact ⟨by simp [getD_write, h0], by simp [getD_write, h1], by simp [getD_write, h2]⟩
  · obtain ⟨g', r'⟩ := x
    obtain ⟨hgx, hR⟩ := h
    simp only at hgx
    subst hgx
    exact ⟨hR.2.1, fits_of_small hW hg hR.1⟩
  · rintro ⟨g', r⟩ ⟨⟨hgx, hR⟩, h6, h5⟩
    simp only at hgx h6 h5
    subst hgx
    refine ((repStep_triple hW hs hpair hg hsz hC hpc hn hk hR.1 hR.2.2.1 hR.2.2.2
      h6).conseq (fun _ h => h) ?_) _ rfl
    rintro x ⟨t, ht, hsm, rfl⟩
    have hacc := find_range_getD_le_of_le T (show k + 1 ≤ c by omega)
    have hR' : Small 16 s (write (write (write (write r 3 (candCode N k)) 7 t) 5
        (((List.range (k + 1)).find? T).getD c)) 6 (k + 1)) :=
      (hsm.write (by omega) (by omega)).write (by omega) (by omega)
    refine ⟨by simp [getD_write, h6], by simp [getD_write, h5], by simpa [getD_write, T] using ht,
      fits_of_small hW hg (hsm.write (by omega) (by omega)), rfl, hR', ?_⟩
    obtain ⟨-, h0, h1, h2⟩ := hR
    exact ⟨by simp [getD_write, h0], by simp [getD_write, h1], by simp [getD_write, h2]⟩
  · rintro ⟨g', r'⟩ ⟨⟨hgx, hR⟩, h5⟩
    simp only at hgx h5
    subst hgx
    have hv₀ : (Expr.sub (.const 1) (.sub (.reg 0) (.reg 5))).eval r' =
        (decide (IsRep pos c)).toNat := by
      simp only [Expr.eval_sub, Expr.eval_const, Expr.eval_reg, hR.2.1, h5]
      exact rep_value hpc
    exact Triple.assign_of_small hW hg hR.1 (i := 0) (by omega)
      (hv₀ ▸ (Bool.toNat_le _).trans_lt h1s) (fun _ => ⟨rfl, (getD_write_self ..).trans hv₀⟩) _ rfl

open Classical in
/-- **The representative test.** If the procedures `reach` and `same` answer for the candidates
up to `c` (`RepCalls`), the test on `[c, N]` returns `1` if `c` is a representative of the
positions `pos` and `0` otherwise, and keeps the global registers. The frame holds `c`, `N`, a
candidate below `c`, two codes and their pair, all below `2 ^ s`: `hsz` bounds the diagonal pairs
of the codes, which bounds everything but `N`, and `hN` bounds `N`. -/
theorem isRep_triple (hW : 16 * (2 * s + 1) ≤ W) (hs : 0 < s)
    (hpair : PrimComputes P a.pair Nat.pair) (hg : width g ≤ G) (hN : N < 2 ^ s)
    (hsz : ∀ j ≤ c, Nat.pair (candCode N j) (candCode N j) < 2 ^ s)
    (hC : RepCalls S P w W G reach same nR nS pos g c N)
    (hn : 16 * (2 * s + 1) + 1 + max nR nS ≤ n) :
    P.Triple w W G n (· = (g, [c, N])) (isRepBody a reach same) fun x =>
      x.1 = g ∧ x.2.getD 0 0 = (decide (IsRep pos c)).toNat := by
  have hr₀ : Small 16 s [c, N] := ⟨by simp, by simp [lt_two_pow_of_candCode_diag hsz, hN]⟩
  have hp : candCode N c < 2 ^ s := (Nat.left_le_pair _ _).trans_lt (hsz c le_rfl)
  have hv : (candCodeE (.reg 0) (.reg 1)).eval [c, N] = candCode N c := by
    rw [eval_candCodeE]
    rfl
  refine Triple.assign_seq_of_small hW hg hr₀ (i := 2) (by omega) (hv ▸ hp) fun hr₁ => ?_
  rw [hv] at hr₁ ⊢
  refine hC.reach_seq hW hs hpair hg hr₁ (by omega) (by omega) le_rfl (getD_write_self ..)
    (hsz c le_rfl) (by omega) fun hr₃ => ?_
  set r₃ := write (write (write [c, N] 2 (candCode N c)) 3
    (Nat.pair (candCode N c) (candCode N c))) 4 (decide (pos c ≠ none)).toNat
  by_cases hpc : pos c = none
  · refine Triple.ite_of_ge (by simp [r₃, hpc, getD_write_self])
      (Triple.assign_of_small hW hg hr₃ (i := 0) (by omega) (Nat.two_pow_pos s)
        fun _ => ⟨rfl, ?_⟩)
    simp [IsRep, hpc, getD_write_self]
  refine Triple.ite_of_lt (by simp [r₃, hpc, getD_write_self])
    (repScan_triple hW hs hpair hg hsz hC hpc hn ⟨hr₃, ?_, ?_, ?_⟩)
  · simp [r₃, getD_write, List.getD_cons_zero]
  · simp [r₃, getD_write, List.getD_cons_succ, List.getD_cons_zero]
  · simp [r₃, getD_write]

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
