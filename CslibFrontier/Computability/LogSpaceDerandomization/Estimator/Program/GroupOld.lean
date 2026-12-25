/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentIsRep
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupOrdinal

/-!
# The old entry of a candidate of a group

A group of the clamped row reads, at the representative of each of its candidates, the entry of
the list before the group (`encodedOldEntry`). By the ordinal lemma (`encodedOldEntry_eq`), that
entry is the updated entry of the previous group at the ordinal of the candidate, or the default of
the previous group, or zero. This file computes it without holding an endpoint.

The procedure (`oldEntryBody`) computes the length `n` of the list before the group by a
primitive, asks the representative test
`PositionDescent.isRepBody` on the candidate and `n`, and then asks the updated entry or the
default procedure at the previous group, with the candidate as the ordinal in the same index
register (`prevGroupCall`). `oldEntryBody_digitProc` states its digits for any procedures it asks;
`oldEntryBody_oldEntryAt` gives the specification of a group (`OldEntryAt`) from those of the
previous group (`UpdatedEntryAt`, `DefaultAt`) and from the position tests of the group
(`RepCallsAt`).

## Main definitions

* `prevGroupCall`, `oldEntryBody`: the call at the previous group and the old entry procedure.
* `oldEntryDig`: the digits of the old entry procedure for given procedures.
* `candRead`, `DefaultAt`, `OldEntryAt`, `RepCallsAt`: the candidates on stored calls and the
  specifications at one group.

## Main results

* `oldEntryBody_digitProc`: the old entry procedure answers `oldEntryDig`.
* `oldEntryBody_oldEntryAt`: the old entry procedure meets `OldEntryAt`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments PositionDescent
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_succ List.getD_cons_zero

/-! ### The procedure -/

/-- Ask procedure `q` at the previous group: put `j - 1` (local register `2` holds `j`) into the
group register `ig`, ask `q` into local register `0`, and put `j` back. -/
@[expose] def prevGroupCall (ig q : ℕ) : Stmt :=
  .seq (.store ig (.sub (.reg 2) (.const 1))) <| .seq (.call 0 q []) (.store ig (.reg 2))

/-- **The old entry procedure** of the candidate in global register `ii` of the group in global
register `ig`, with the budget in `ib` and the signal in `is`. The primitive `cap` gives the
length `N` of the list before the group from the budget and the group, and procedure `rp` tests
whether the candidate is a representative (on `[c, N]`). A representative below `N` is an old
candidate: its entry is the updated entry of the previous group at the ordinal `c` (procedure
`ue`). A later representative has no old position: its entry is the default of the previous
group (procedure `df`) for the signal `0` after the first group, and zero otherwise. A candidate
that is no representative reads zero. -/
@[expose] def oldEntryBody (ii ig ib is cap rp ue df : ℕ) : Stmt :=
  .seq (.load 1 ii) <| .seq (.load 2 ig) <| .seq (.load 3 ib) <| .seq (.load 4 is) <|
  .seq (.prim 5 cap [.reg 3, .reg 2]) <| .seq (.call 6 rp [.reg 1, .reg 5]) <|
  .ite (.reg 6) (.const 1) (.assign 0 (.const 6)) <|
  .ite (.reg 1) (.reg 5) (prevGroupCall ig ue) <|
  .ite (.add (.reg 4) (.sub (.const 1) (.reg 2))) (.const 1) (prevGroupCall ig df)
    (.assign 0 (.const 6))

variable {Q : WithCalls} {w : List Bool} {W G : ℕ}

private theorem code_dig_lt {s : ℕ} (hs : 16 ≤ 2 ^ s) (d : Dig) : code d.val < 2 ^ s := by
  have := code_le (show IsSignedDigit d.val from abs_le.2 d.property)
  omega

/-- **A call at the previous group.** If `q` answers the digits `x` at the global registers `g`
with `j - 1` in the group register, `prevGroupCall` stores the digit at the place `t` in local
register `0` and keeps the global registers. -/
private theorem prevGroupCall_runs {ig q pl t j J D b n L s : ℕ} {Ok : List ℕ → Prop}
    {x : List ℕ → ℕ → Dig} {g r : List ℕ}
    (hq : DigitProc Q w W G pl q Ok (fun g t => (x g t).val) J D b)
    (hOk : Ok (write g ig (j - 1))) (ht : t ≤ J) (hj : g.getD ig 0 = j)
    (hig : ig < max g.length (pl + 1))
    (hgs : Small L s g) (hpl : pl < L) (hipl : ig ≠ pl) (htJ : t < 2 ^ s) (hs : 16 ≤ 2 ^ s)
    (hrs : Small 7 s r) (h2 : r.getD 2 0 = j) (hW : 7 * (2 * s + 1) ≤ W)
    (hG : L * (2 * s + 1) ≤ G) (hn : 7 * (2 * s + 1) + 1 + (D * t + b) ≤ n) :
    Q.Runs w W G (prevGroupCall ig q) (write g pl t, r) n
      (write g pl t, write r 0 (code (x (write g ig (j - 1)) t).val)) := by
  have hL : ig < L := hig.trans_le (max_le hgs.1 hpl)
  have hjs : j < 2 ^ s := hj ▸ hgs.getD_lt ig
  have s0 : Small L s (write g pl t) := hgs.write hpl htJ
  have s1 : Small L s (write (write g ig (j - 1)) pl t) :=
    (hgs.write hL (by omega)).write hpl htJ
  have r1 : Small 7 s (write r 0 (code (x (write g ig (j - 1)) t).val)) :=
    hrs.write (by omega) (code_dig_lt hs _)
  have hF : ∀ g₁ r₁, Small L s g₁ → Small 7 s r₁ → Fits W G (g₁, r₁) :=
    fun _ _ h₁ h₂ => ⟨h₁.width_le.trans hG, h₂.width_le.trans hW⟩
  have hc : write (write g pl t) ig (j - 1) = write (write g ig (j - 1)) pl t :=
    write_comm _ (Ne.symm hipl) _ _
  refine .seq (runs_store_eq (hF _ _ s0 hrs) (hF _ _ s1 hrs) ?_)
    (.seq (hq.runs_call hOk ht (hrs.width_le.trans hW) (r1.width_le.trans hW)
      (by have := hrs.width_le; omega))
    (runs_store_eq (hF _ _ s1 r1) (hF _ _ s0 r1) ?_))
  · rw [Expr.eval_sub, Expr.eval_reg, Expr.eval_const, h2]
    exact hc
  · rw [Expr.eval_reg, getD_write_ne (by omega), h2, ← hc, write_write]
    have e : (write g pl t).getD ig 0 = j := by rw [getD_write_ne hipl, hj]
    exact (congrArg (write (write g pl t) ig) e).symm.trans
      (write_getD_self (by simp only [length_write]; omega))

/-- The digits of `oldEntryBody` at the global registers `g`: for a representative (`rep g`), the
digits `xu` at the previous group if the candidate is below `f M j`, the digits `xd` at the previous
group for the signal `0` after the first group, and zero otherwise. -/
@[expose] def oldEntryDig (f : ℕ → ℕ → ℕ) (rep : List ℕ → Bool) (xu xd : List ℕ → ℕ → Dig)
    (ii ig ib is : ℕ) (g : List ℕ) : ℕ → Dig :=
  if rep g then
    if g.getD ii 0 < f (g.getD ib 0) (g.getD ig 0) then xu (write g ig (g.getD ig 0 - 1))
    else if g.getD is 0 = 0 ∧ 0 < g.getD ig 0 then xd (write g ig (g.getD ig 0 - 1))
    else fun _ => zeroDig
  else fun _ => zeroDig

/-- The loads, the length of the list and the representative test of `oldEntryBody`: they leave
`[0, c, j, M, ν, N, v]` in the local registers, with the test value `v`. -/
private theorem oldEntryPrefix_runs {ii ig ib is cap rp pl t nR n L s : ℕ} {f : ℕ → ℕ → ℕ}
    {g : List ℕ} {v : ℕ} {rest : Stmt} {y : List ℕ × List ℕ} (hcap : PrimComputes Q cap f)
    (hrep : Q.Triple w W G nR (· = (write g pl t, [g.getD ii 0, f (g.getD ib 0) (g.getD ig 0)]))
      (Q.body rp) fun y => y.1 = write g pl t ∧ y.2.getD 0 0 = v)
    (hgs : Small L s (write g pl t)) (hN : f (g.getD ib 0) (g.getD ig 0) < 2 ^ s) (hv : v < 2 ^ s)
    (hii : ii ≠ pl) (hig : ig ≠ pl) (hib : ib ≠ pl) (his : is ≠ pl)
    (hW : 7 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) (hn : 7 * (2 * s + 1) + 1 + nR ≤ n)
    (hrest : Q.Runs w W G rest (write g pl t, [0, g.getD ii 0, g.getD ig 0, g.getD ib 0,
      g.getD is 0, f (g.getD ib 0) (g.getD ig 0), v]) n y) :
    Q.Runs w W G (.seq (.load 1 ii) <| .seq (.load 2 ig) <| .seq (.load 3 ib) <|
      .seq (.load 4 is) <| .seq (.prim 5 cap [.reg 3, .reg 2]) <|
      .seq (.call 6 rp [.reg 1, .reg 5]) rest) (write g pl t, []) n y := by
  have hgw := hgs.width_le.trans hG
  have e : ∀ i, i ≠ pl → g.getD i 0 < 2 ^ s := fun i h => getD_write_ne (v := t) h ▸ hgs.getD_lt i
  have hc := e ii hii
  have hj := e ig hig
  have hM := e ib hib
  have hσ := e is his
  have hF : ∀ r : List ℕ, Small 7 s r → Fits W G (write g pl t, r) :=
    fun _ h => ⟨hgw, h.width_le.trans hW⟩
  obtain ⟨⟨g', r'⟩, hrun, hg', hv'⟩ := hrep _ rfl
  dsimp only at hg' hv'
  subst hg'
  have s5 : Small 7 s [0, g.getD ii 0, g.getD ig 0, g.getD ib 0, g.getD is 0,
      f (g.getD ib 0) (g.getD ig 0)] := ⟨by simp, by simp [hc, hj, hM, hσ, hN]⟩
  have hcall := Runs.call (i := 6) (args := [.reg 1, .reg 5]) (n := n) (g := write g pl t)
    (r := [0, g.getD ii 0, g.getD ig 0, g.getD ib 0, g.getD is 0,
      f (g.getD ib 0) (g.getD ig 0)]) (hF _ s5) hrun
    (by rw [hv']; exact hF _ (s5.write (by omega) hv))
    (by have := s5.width_le; omega)
  rw [hv'] at hcall
  refine .seq (runs_load_eq (r' := [0, g.getD ii 0]) (hF _ ⟨by simp, by simp⟩)
    (hF _ ⟨by simp, by simp [hc]⟩) (by rw [getD_write_ne hii]; rfl)) <|
    .seq (runs_load_eq (r' := [0, g.getD ii 0, g.getD ig 0]) (hF _ ⟨by simp, by simp [hc]⟩)
      (hF _ ⟨by simp, by simp [hc, hj]⟩) (by rw [getD_write_ne hig]; rfl)) <|
    .seq (runs_load_eq (r' := [0, g.getD ii 0, g.getD ig 0, g.getD ib 0])
      (hF _ ⟨by simp, by simp [hc, hj]⟩) (hF _ ⟨by simp, by simp [hc, hj, hM]⟩)
      (by rw [getD_write_ne hib]; rfl)) <|
    .seq (runs_load_eq (r' := [0, g.getD ii 0, g.getD ig 0, g.getD ib 0, g.getD is 0])
      (hF _ ⟨by simp, by simp [hc, hj, hM]⟩) (hF _ ⟨by simp, by simp [hc, hj, hM, hσ]⟩)
      (by rw [getD_write_ne his]; rfl)) <|
    .seq ?_ (.seq hcall hrest)
  have hp := Runs.prim (P := Q) (w := w) (n := n) (i := 5) (k := cap) (args := [.reg 3, .reg 2])
    (g := write g pl t) (r := [0, g.getD ii 0, g.getD ig 0, g.getD ib 0, g.getD is 0])
    (hF _ ⟨by simp, by simp [hc, hj, hM, hσ]⟩) (by
      rw [hcap]
      exact hF _ s5)
  rw [hcap] at hp
  exact hp

/-- **The old entry procedure** answers `oldEntryDig`. -/
theorem oldEntryBody_digitProc {ii ig ib is cap rp ue df p pl J D b bu bd nR L s : ℕ}
    {Ok Ou Od : List ℕ → Prop} {f : ℕ → ℕ → ℕ} {rep : List ℕ → Bool}
    {xu xd : List ℕ → ℕ → Dig} (hp : Q.body p = oldEntryBody ii ig ib is cap rp ue df)
    (hcap : PrimComputes Q cap f)
    (hrep : ∀ g, Ok g → ∀ t ≤ J, Q.Triple w W G nR
      (· = (write g pl t, [g.getD ii 0, f (g.getD ib 0) (g.getD ig 0)])) (Q.body rp)
      fun y => y.1 = write g pl t ∧ y.2.getD 0 0 = (rep g).toNat)
    (hue : DigitProc Q w W G pl ue Ou (fun g t => (xu g t).val) J D bu)
    (hdf : DigitProc Q w W G pl df Od (fun g t => (xd g t).val) J D bd)
    (hOu : ∀ g, Ok g → rep g → g.getD ii 0 < f (g.getD ib 0) (g.getD ig 0) →
      Ou (write g ig (g.getD ig 0 - 1)))
    (hlu : ∀ g, Ok g → rep g → g.getD ii 0 < f (g.getD ib 0) (g.getD ig 0) → g.getD ig 0 = 0 →
      ig < max g.length (pl + 1))
    (hOd : ∀ g, Ok g → rep g → f (g.getD ib 0) (g.getD ig 0) ≤ g.getD ii 0 →
      g.getD is 0 = 0 → 0 < g.getD ig 0 → Od (write g ig (g.getD ig 0 - 1)))
    (hg : ∀ g, Ok g → Small L s g ∧ f (g.getD ib 0) (g.getD ig 0) < 2 ^ s)
    (hii : ii ≠ pl) (hig : ig ≠ pl) (hib : ib ≠ pl) (his : is ≠ pl) (hpl : pl < L)
    (hJ : J < 2 ^ s) (hs : 16 ≤ 2 ^ s) (hW : 7 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hnR : 7 * (2 * s + 1) + 1 + nR ≤ b) (hbu : 7 * (2 * s + 1) + 1 + bu ≤ b)
    (hbd : 7 * (2 * s + 1) + 1 + bd ≤ b) :
    DigitProc Q w W G pl p Ok (fun g t => (oldEntryDig f rep xu xd ii ig ib is g t).val) J D b := by
  intro g hOk t ht _ rfl
  rw [hp]
  obtain ⟨hgs, hN⟩ := hg g hOk
  have hlen : 0 < g.getD ig 0 → ig < g.length := fun h =>
    lt_of_not_ge fun h' => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h'] at h
  have htJ : t < 2 ^ s := by omega
  have s0 : Small L s (write g pl t) := hgs.write hpl htJ
  have hv : (rep g).toNat < 2 ^ s := (Bool.toNat_le _).trans_lt (by omega)
  have hr6 : Small 7 s [0, g.getD ii 0, g.getD ig 0, g.getD ib 0, g.getD is 0,
      f (g.getD ib 0) (g.getD ig 0), (rep g).toNat] :=
    ⟨by simp, by simp [hgs.getD_lt, hN, hv]⟩
  have hF : ∀ X < 2 ^ s, Fits W G (write g pl t, write [0, g.getD ii 0, g.getD ig 0,
      g.getD ib 0, g.getD is 0, f (g.getD ib 0) (g.getD ig 0), (rep g).toNat] 0 X) :=
    fun X hX => ⟨s0.width_le.trans hG, (hr6.write (by omega) hX).width_le.trans hW⟩
  have hF6 : Fits W G (write g pl t, [0, g.getD ii 0, g.getD ig 0, g.getD ib 0, g.getD is 0,
      f (g.getD ib 0) (g.getD ig 0), (rep g).toNat]) :=
    ⟨s0.width_le.trans hG, hr6.width_le.trans hW⟩
  have hz : code (zeroDig.val) = 6 := rfl
  suffices h : ∃ X, Q.Runs w W G _ (write g pl t, [0, g.getD ii 0, g.getD ig 0, g.getD ib 0,
      g.getD is 0, f (g.getD ib 0) (g.getD ig 0), (rep g).toNat]) (D * t + b)
      (write g pl t, write [0, g.getD ii 0, g.getD ig 0, g.getD ib 0, g.getD is 0,
        f (g.getD ib 0) (g.getD ig 0), (rep g).toNat] 0 X) ∧
      X = code (oldEntryDig f rep xu xd ii ig ib is g t).val by
    obtain ⟨X, hrun, hX⟩ := h
    exact ⟨_, oldEntryPrefix_runs hcap (hrep g hOk t ht) s0 hN hv hii hig hib his hW hG
      (by omega) hrun, rfl, (getD_write_self ..).trans hX⟩
  cases hr : rep g <;> rw [hr] at hr6 hF6 hF
  · refine ⟨6, .ite_lt (by simp) (runs_assign_eq hF6 (hF 6 (by omega)) rfl), ?_⟩
    simp [oldEntryDig, hr, hz]
  refine ⟨_, .ite_ge (by simp) ?_, rfl⟩
  by_cases hcN : g.getD ii 0 < f (g.getD ib 0) (g.getD ig 0)
  · simp only [oldEntryDig, hr, hcN, ↓reduceIte]
    have higl : ig < max g.length (pl + 1) := if h0 : g.getD ig 0 = 0 then hlu g hOk hr hcN h0
      else lt_max_of_lt_left (hlen (Nat.pos_of_ne_zero h0))
    exact .ite_lt (by simpa using hcN) (prevGroupCall_runs hue (hOu g hOk hr hcN) ht rfl higl
      hgs hpl hig htJ hs hr6 rfl hW hG (by omega))
  refine .ite_ge (by simpa using hcN) ?_
  by_cases hd : g.getD is 0 = 0 ∧ 0 < g.getD ig 0
  · simp only [oldEntryDig, hr, hcN, ↓reduceIte, ite_eq_left_of_eq_true _ _ (eq_true hd)]
    exact .ite_lt (by simp; omega) (prevGroupCall_runs hdf
      (hOd g hOk hr (by omega) hd.1 hd.2) ht rfl (lt_max_of_lt_left (hlen hd.2)) hgs hpl hig htJ
      hs hr6 rfl hW hG (by omega))
  · simp only [oldEntryDig, hr, hcN, hd, ↓reduceIte, hz]
    exact .ite_ge (by simp; omega) (runs_assign_eq hF6 (hF 6 (by omega)) rfl)

/-! ### Specifications -/

section Specs

variable (P : ℕ) [Fact P.Prime] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin M : ℕ) (Q : WithCalls) (w : List Bool) (W G pl d : ℕ)
  (Ok : List ℕ → Prop) (Y : RowCallIdx) (A : RowArgIdx) (E : GroupArgIdx) (J D α β c₀ : ℕ)

/-- The candidates of the group `j` of the row call in the global registers `g`; none on a call
that stores an invalid frame. -/
@[expose] noncomputable def candRead (j : ℕ) (g : List ℕ) : ℕ → Option (ZMod P) :=
  RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
    encodedCand read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j) fun _ => none

/-- **The default procedure of a group.** At the budget `M` and the scheduled group `j`, the
procedure `d` answers the default digits after the group (`encodedDefault`). -/
@[expose] def DefaultAt (j : ℕ) : Prop :=
  DigitProc Q w W G pl d (E.At A Ok M j)
    (fun g t => (RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedDefault read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j)
        fun _ => zeroDig) t |>.val) J D (groupNeed α β c₀ M j)

/-- **The old entry procedure of a group.** At the budget `M` and the scheduled group `j`, the
procedure `d` answers the digits of the old entry at the representative of the candidate in the
index register (`encodedOldEntry`). -/
@[expose] def OldEntryAt (j : ℕ) : Prop :=
  DigitProc Q w W G pl d (E.At A Ok M j)
    (fun g t => (RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedOldEntry read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
        (g.getD E.index 0) (E.signalAt g)) fun _ => zeroDig) t |>.val) J D (groupNeed α β c₀ M j)

/-- **The position tests of a group** (`PositionDescent.RepCalls`), at the budget `M` and the
group `j`: at every digit request for the candidate `c'` in the index register, procedure `reach`
tells which candidates up to `c'` have a position and procedure `same` which have the position of
`c'`, by the codes of the candidates with the length of the list before the group. -/
@[expose] def RepCallsAt (S : Spec) (reach same nR nS j : ℕ) : Prop :=
  ∀ g, E.At A Ok M j g → ∀ t ≤ J, RepCalls S Q w W G reach same nR nS
    (candRead P read p N ζBits ηBits c margin Y A j g) (write g pl t) (g.getD E.index 0)
    (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)

variable {P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J D α β c₀}

open Classical in
/-- The digits of `oldEntryBody` at the registers of the group `j` are the old entries
(`encodedOldEntry_eq`). -/
private theorem oldEntryDig_eq {j : ℕ}
    (hcall : ∀ g v, A.call concreteParams.m Y (write g E.group v) = A.call concreteParams.m Y g)
    (hcur : Y.cur ≠ E.group) (hidx : E.index ≠ E.group) (hsig : E.signal ≠ E.group)
    {g : List ℕ} (hM : g.getD A.budget 0 = M) (hj : g.getD E.group 0 = j) (t : ℕ) :
    oldEntryDig (fun M j => CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
      (fun g => decide (IsRep (candRead P read p N ζBits ηBits c margin Y A j g)
        (g.getD E.index 0)))
      (fun g' => RowCallData.taskRead P (A.call concreteParams.m Y g') (fun τ M' σ =>
        encodedUpdatedEntry read p N ζBits ηBits c margin τ M' σ (Y.curAt g' : ZMod P) (j - 1)
          (g'.getD E.index 0) (E.signalAt g')) fun _ => zeroDig)
      (fun g' => RowCallData.taskRead P (A.call concreteParams.m Y g') (fun τ M' σ =>
        encodedDefault read p N ζBits ηBits c margin τ M' σ (Y.curAt g' : ZMod P) (j - 1))
          fun _ => zeroDig)
      E.index E.group A.budget E.signal g t =
    RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedOldEntry read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
        (g.getD E.index 0) (E.signalAt g)) (fun _ => zeroDig) t := by
  have hcw : ∀ v, Y.curAt (write g E.group v) = Y.curAt g := fun _ => getD_write_ne hcur
  have hsw : ∀ v, E.signalAt (write g E.group v) = E.signalAt g := fun _ => by
    simp only [GroupArgIdx.signalAt, getD_write_ne hsig]
  have hclock : (A.call concreteParams.m Y g).clock = M := hM
  simp only [oldEntryDig, candRead, hcall, hcw, hsw, getD_write_ne hidx, hM, hj]
  unfold RowCallData.taskRead
  by_cases hv : (A.call concreteParams.m Y g).task.frame.source ≠
      (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t
  · simp only [dite_eq_left hv]
    rw [encodedOldEntry_eq, hclock]
    simp only [decide_eq_true_eq, GroupArgIdx.signalAt, ite_eq_left_iff, one_ne_zero, imp_false,
      not_not]
  · simp [hv, IsRep]

open Classical in
/-- **The old entry procedure meets its specification** (`OldEntryAt`) at the group `j`, from the
updated entry and default procedures of the previous group (`UpdatedEntryAt`, `DefaultAt`) and the
position tests of the group (`RepCallsAt`), which the representative test `isRepBody` asks. The
frame holds the candidate, the group, the budget, the signal, the length `n` of the list before
the group and the test value, all below `2 ^ s`; `hg` bounds the global registers and the codes
of the candidates up to the one in the index register, and `hN` bounds `n`. The group register
`E.group` is written around the calls at the previous group, so the call, the cursor, the index
and the signal do not read it. A group pays the frame and the representative test from its need,
and the calls at the previous group from its margin (`hbu`, as from `groupNeed_pred_add_le`). -/
theorem oldEntryBody_oldEntryAt {a : DescentIdx} {S : Spec}
    {cap rp ue df reach same nR nS L s j : ℕ}
    (hp : Q.body d = oldEntryBody E.index E.group A.budget E.signal cap rp ue df)
    (hcap : PrimComputes Q cap fun M j =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
    (hrp : Q.body rp = isRepBody a reach same) (hpair : PrimComputes Q a.pair Nat.pair)
    (hR : RepCallsAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J S reach same nR nS j)
    (hue : 0 < j →
      UpdatedEntryAt P read p N ζBits ηBits c margin M Q w W G pl ue Ok Y A E J D α β c₀ (j - 1))
    (hdf : 0 < j →
      DefaultAt P read p N ζBits ηBits c margin M Q w W G pl df Ok Y A E J D α β c₀ (j - 1))
    (hOk : ∀ g, E.At A Ok M j g → 0 < j → Ok (write g E.group (j - 1)))
    (hcall : ∀ g v, A.call concreteParams.m Y (write g E.group v) = A.call concreteParams.m Y g)
    (hcur : Y.cur ≠ E.group) (hidx : E.index ≠ E.group) (hsig : E.signal ≠ E.group)
    (hg : ∀ g, E.At A Ok M j g → Small L s g ∧
      ∀ i ≤ g.getD E.index 0, Nat.pair
        (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) i)
        (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) i) <
          2 ^ s)
    (hN : CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j < 2 ^ s)
    (hii : E.index ≠ pl) (hig : E.group ≠ pl) (hib : A.budget ≠ pl) (his : E.signal ≠ pl)
    (hpl : pl < L) (hJ : J < 2 ^ s) (hs : 16 ≤ 2 ^ s) (hW : 16 * (2 * s + 1) ≤ W)
    (hG : L * (2 * s + 1) ≤ G)
    (hnR : 7 * (2 * s + 1) + 1 + (16 * (2 * s + 1) + 1 + max nR nS) ≤ groupNeed α β c₀ M j)
    (hbu : 0 < j → 7 * (2 * s + 1) + 1 + groupNeed α β c₀ M (j - 1) ≤ groupNeed α β c₀ M j) :
    OldEntryAt P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J D α β c₀ j := by
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at hs
  have hj0 : ∀ g, E.At A Ok M j g → g.getD E.index 0 <
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j → 0 < j :=
    fun _ _ hc => Nat.pos_of_ne_zero fun h => by simp [h, CandidateRow.oldLen] at hc
  have hAt : ∀ g, E.At A Ok M j g → 0 < j → E.At A Ok M (j - 1) (write g E.group (j - 1)) :=
    fun g hA hj => ⟨hOk g hA hj, (congrArg RowCallData.clock (hcall g (j - 1))).trans hA.2.1,
      getD_write_self .., by have := hA.2.2.2; omega⟩
  have key := oldEntryBody_digitProc (Q := Q) (w := w) (pl := pl) (J := J) (D := D)
    (b := groupNeed α β c₀ M j) (bu := groupNeed α β c₀ M j - (7 * (2 * s + 1) + 1))
    (bd := groupNeed α β c₀ M j - (7 * (2 * s + 1) + 1))
    (nR := 16 * (2 * s + 1) + 1 + max nR nS) (L := L) (s := s) (Ok := E.At A Ok M j)
    (Ou := fun g' => 0 < j ∧ E.At A Ok M (j - 1) g')
    (Od := fun g' => 0 < j ∧ E.At A Ok M (j - 1) g')
    (rep := fun g => decide (IsRep (candRead P read p N ζBits ηBits c margin Y A j g)
      (g.getD E.index 0)))
    (xu := fun g' => RowCallData.taskRead P (A.call concreteParams.m Y g') (fun τ M' σ =>
      encodedUpdatedEntry read p N ζBits ηBits c margin τ M' σ (Y.curAt g' : ZMod P) (j - 1)
        (g'.getD E.index 0) (E.signalAt g')) fun _ => zeroDig)
    (xd := fun g' => RowCallData.taskRead P (A.call concreteParams.m Y g') (fun τ M' σ =>
      encodedDefault read p N ζBits ηBits c margin τ M' σ (Y.curAt g' : ZMod P) (j - 1))
        fun _ => zeroDig)
    hp hcap (fun g hA t ht => ?_) (fun g' h t ht => ((hue h.1) g' h.2 t ht).mono ?_)
    (fun g' h t ht => ((hdf h.1) g' h.2 t ht).mono ?_)
    (fun g hA _ hc => ?_) (fun g hA _ hc h0 => ?_) (fun g hA _ _ _ hj => ?_)
    (fun g hA => ⟨(hg g hA).1, by rw [hA.2.1, hA.2.2.1]; exact hN⟩)
    hii hig hib his hpl hJ hs (by omega) hG (by omega) (by omega) (by omega)
  · intro g hA t ht
    exact (key g hA t ht).conseq (fun _ h => h) fun y ⟨h₁, h₂⟩ => ⟨h₁, h₂.trans (by
      dsimp only
      rw [oldEntryDig_eq hcall hcur hidx hsig hA.2.1 hA.2.2.1])⟩
  · obtain ⟨hgs, hsz⟩ := hg g hA
    rw [hrp, hA.2.1, hA.2.2.1]
    exact isRep_triple hW hs0 hpair ((hgs.write hpl (by omega)).width_le.trans hG) hN hsz
      (hR g hA t ht) le_rfl
  · have := hbu h.1
    omega
  · have := hbu h.1
    omega
  · rw [hA.2.1, hA.2.2.1] at hc
    rw [hA.2.2.1]
    exact ⟨hj0 g hA hc, hAt g hA (hj0 g hA hc)⟩
  · rw [hA.2.1, hA.2.2.1] at hc
    rw [hA.2.2.1] at h0
    exact absurd h0 (hj0 g hA hc).ne'
  · rw [hA.2.2.1] at hj ⊢
    exact ⟨hj, hAt g hA hj⟩

end Specs

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
