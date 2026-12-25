/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.RankParts
import CslibFrontier.Foundations.Data.List.Range

/-!
# The zero-padded `k`-th largest of a family of streams as a digit procedure

The rank procedure answers the digits of the zero-padded `k`-th largest (`Finset.kthLargest`) of
the streams `x i`, `i < n`: the difference digits of
`Cslib.SignedDigitStream.zeroPaddedRankApprox`, whose value at the place `t` is the `k`-th largest
of the prefixes through `t + 4`, divided by `16`. The operands are one digit procedure that reads
the index `i` from a global register `ia`.

The digit at the place `t` is decoded (`Turing.CounterProgram.WithCalls.Digits.decodeCode`) from
the `k`-th largest prefixes through `t + 4` and `t + 3` modulo `256`. For each of these places
`K`, the procedure searches the first *witness*: an index `i` whose prefix `p i` is reached or
exceeded by at least `k` prefixes and exceeded by fewer than `k`. The zero-padded `k`-th largest
is then `max 0 (p i)` (`Cslib.ForMathlib.Finset.kthLargest_eq_max_of_witness`), and without a
witness it is `0` (`Cslib.ForMathlib.Finset.kthLargest_eq_zero_of_forall_not_witness`). The two
counts compare `p i` with every `p v` by the comparison automaton
(`Turing.CounterProgram.WithCalls.Digits.cmpBody`), which asks the operand at `i` directly and
the operand at `v` through a swap of the index registers
(`Turing.CounterProgram.WithCalls.Digits.swapBody`). The positive part of the prefix of the
witness modulo `256` comes from one more scan
(`Turing.CounterProgram.WithCalls.Digits.posBody_runs`).

No prefix is held across a call: the frame keeps `n`, `k`, the indices, the counts and the
residues, a constant number of registers below `2 ^ M`, and the budget is `D * t` plus a
constant.

The swap, the positive-part scan, the call at two indices and the witness test with its residue
are in `WithCallsDigits.RankParts`.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.rankBody`: the rank procedure, built from a private
  witness test and search.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.rankBody_digitProc`: the rank procedure answers the
  digits of the zero-padded `k`-th largest.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### The rank procedure -/

/-- The comparison test of the counts: ask the comparison `c` of the operands at the indices in
local registers `6` and `9` at the place in local register `4`, and leave `q` minus its code in
local register `10`. -/
private def cmpTest (pl ia ib c q : ℕ) : Stmt :=
  .seq (callAt pl ia ib 6 9 10 c) (.assign 10 (.sub (.const q) (.reg 10)))

/-- The witness test at the index in local register `6`: count into local register `8` the
operands that its operand does not exceed, and into local register `11` those that exceed it, and
leave in local register `7` the value `1` if the first count is at least `k` (local register `3`)
and the second is below `k`, else `0`. -/
private def witTest (pl ia ib c : ℕ) : Stmt :=
  .seq (.countSat 8 9 10 (.reg 2) (.reg 2) (cmpTest pl ia ib c 14)) <|
  .seq (.countSat 11 9 10 (.reg 2) (.reg 2) (cmpTest pl ia ib c 13))
    (.assign 7 (.mul (.sub (.const 1) (.sub (.reg 3) (.reg 8)))
      (.sub (.const 1) (.sub (.add (.reg 11) (.const 1)) (.reg 3)))))

/-- The positive part of the `k`-th largest prefix through the place `t + off` modulo `256`, into
local register `R`: search the first witness and ask the positive part of its prefix, or `0`
without a witness. -/
private def rankAt (pl ia ib c r off R : ℕ) : Stmt :=
  .seq (.assign 4 (.add (.reg 1) (.const off))) <|
  .seq (.search 5 6 7 (.reg 2) (witTest pl ia ib c)) <|
  .ite (.reg 5) (.reg 2)
    (callAt pl ia ib 5 5 R r) (.assign R (.const 0))

/-- **The rank procedure**: the digit at the place `t` of the zero-padded `k`-th largest of the
operands at the indices `i < n`, where `k` and `n` are in global registers `rk` and `rn`. It
computes the positive parts of the `k`-th largest prefixes through `t + 4` and `t + 3` modulo
`256` by `rankAt` and decodes the digit from them. -/
def rankBody (pl ia ib rk rn c r : ℕ) : Stmt :=
  .seq (.seq (.load 1 pl) <| .seq (.load 2 rn) <| .seq (.load 3 rk) <| .seq (.load 14 ia)
    (.load 15 ib)) <| .seq (rankAt pl ia ib c r 4 12) <| .seq (rankAt pl ia ib c r 3 13) <|
  .seq (.assign 0 (.reg 1)) <| .seq (.assign 1 (.div (.reg 12) (.const 16))) <|
  .seq (.assign 2 (.div (.reg 13) (.const 16))) (.assign 0 decodeExpr)

/-- The loads of `rankBody`: the place, `n`, `k` and the index registers into local registers
`1`, `2`, `3`, `14` and `15`. -/
private theorem loads_runs {pl ia ib rk rn t N L M : ℕ} {g : List ℕ} (hsg : Small L M g)
    (hpl : pl < L) (ht : t < 2 ^ M) (hia : ia ≠ pl) (hib : ib ≠ pl) (hrk : rk ≠ pl)
    (hrn : rn ≠ pl) (hW : 16 * (2 * M + 1) ≤ W) (hG : L * (2 * M + 1) ≤ G) :
    ∃ r₀, P.Runs w W G (.seq (.load 1 pl) <| .seq (.load 2 rn) <| .seq (.load 3 rk) <|
      .seq (.load 14 ia) (.load 15 ib)) (write g pl t, []) N (write g pl t, r₀) ∧
      Small 16 M r₀ ∧ r₀.getD 1 0 = t ∧ r₀.getD 2 0 = g.getD rn 0 ∧
      r₀.getD 3 0 = g.getD rk 0 ∧ r₀.getD 14 0 = g.getD ia 0 ∧ r₀.getD 15 0 = g.getD ib 0 := by
  have s0 : Small L M (write g pl t) := hsg.write hpl ht
  have hF : ∀ r₁, Small 16 M r₁ → Fits W G (write g pl t, r₁) :=
    fun _ h => fits_of_small hW (s0.width_le.trans hG) h
  have hgd : ∀ j, j ≠ pl → (write g pl t).getD j 0 = g.getD j 0 := fun j hj => getD_write_ne hj
  have q0 : Small 16 M ([] : List ℕ) := ⟨by simp, by simp⟩
  have q1 := q0.write (i := 1) (v := t) (by norm_num) ht
  have q2 := q1.write (i := 2) (v := g.getD rn 0) (by norm_num) (hsg.getD_lt rn)
  have q3 := q2.write (i := 3) (v := g.getD rk 0) (by norm_num) (hsg.getD_lt rk)
  have q4 := q3.write (i := 14) (v := g.getD ia 0) (by norm_num) (hsg.getD_lt ia)
  have q5 := q4.write (i := 15) (v := g.getD ib 0) (by norm_num) (hsg.getD_lt ib)
  refine ⟨_, .seq (runs_load_eq (hF _ q0) (hF _ q1) (by rw [getD_write_self]))
      (.seq (runs_load_eq (hF _ q1) (hF _ q2) (by rw [hgd rn hrn]))
      (.seq (runs_load_eq (hF _ q2) (hF _ q3) (by rw [hgd rk hrk]))
      (.seq (runs_load_eq (hF _ q3) (hF _ q4) (by rw [hgd ia hia]))
        (runs_load_eq (hF _ q4) (hF _ q5) (by rw [hgd ib hib]))))), q5, ?_⟩
  simp only [getD_write, List.getD_nil]
  simp

/-- The decoding at the end of `rankBody`, from `t` and the positive parts in local registers
`1`, `12` and `13`. -/
private theorem decode_runs {g r : List ℕ} {t m₁ m₀ N L M : ℕ} (hsg : Small L M g)
    (hW : 16 * (2 * M + 1) ≤ W) (hG : L * (2 * M + 1) ≤ G) (hrs : Small 16 M r)
    (h1 : r.getD 1 0 = t) (h12 : r.getD 12 0 / 16 = m₁) (h13 : r.getD 13 0 / 16 = m₀)
    (ht : t < 2 ^ M) (hm₁ : m₁ < 2 ^ M) (hm₀ : m₀ < 2 ^ M) (hM : 16 ≤ 2 ^ M) :
    ∃ r', P.Runs w W G (.seq (.assign 0 (.reg 1)) <|
      .seq (.assign 1 (.div (.reg 12) (.const 16))) <|
      .seq (.assign 2 (.div (.reg 13) (.const 16))) (.assign 0 decodeExpr)) (g, r) N (g, r') ∧
      r'.getD 0 0 = decodeCode m₁ m₀ t := by
  have hF : ∀ r₁, Small 16 M r₁ → Fits W G (g, r₁) :=
    fun _ h => fits_of_small hW (hsg.width_le.trans hG) h
  have q6 := hrs.write (i := 0) (v := t) (by norm_num) ht
  have q7 := q6.write (i := 1) (v := m₁) (by norm_num) hm₁
  have q8 := q7.write (i := 2) (v := m₀) (by norm_num) hm₀
  have q9 := q8.write (i := 0) (v := decodeCode m₁ m₀ t) (by norm_num)
    (by have := decodeCode_lt m₁ m₀ t; omega)
  have hdec : ∀ r' : List ℕ, decodeExpr.eval r' =
      decodeCode (r'.getD 1 0) (r'.getD 2 0) (r'.getD 0 0) := fun _ => rfl
  refine ⟨_, .seq (runs_assign_eq (r' := write r 0 t) (hF _ hrs) (hF _ q6)
    (by rw [Expr.eval_reg, h1])) (.seq (runs_assign_eq (r' := write (write r 0 t) 1 m₁)
    (hF _ q6) (hF _ q7) ?_) (.seq (runs_assign_eq (r' := write (write (write r 0 t) 1 m₁) 2 m₀)
    (hF _ q7) (hF _ q8) ?_) (runs_assign_eq (r' := write (write (write (write r 0 t) 1 m₁) 2 m₀) 0
      (decodeCode m₁ m₀ t)) (hF _ q8) (hF _ q9) ?_))), getD_write_self _ _ _⟩
  · rw [Expr.eval_div, Expr.eval_reg, Expr.eval_const, getD_write_ne (by norm_num), h12]
  · rw [Expr.eval_div, Expr.eval_reg, Expr.eval_const, getD_write_ne (by norm_num),
      getD_write_ne (by norm_num), h13]
  · rw [hdec, getD_write_ne (by norm_num), getD_write_self, getD_write_self,
      getD_write_ne (by norm_num), getD_write_ne (by norm_num), getD_write_self]

/-- The frame of the rank procedure at the place `t` and the place `K` of the search: `t`, `n`,
`k` and `K` in local registers `1` to `4`, and the index registers in `14` and `15`. -/
private abbrev Frame (rn ia ib : ℕ) (g rr : List ℕ) (t k K : ℕ) : Prop :=
  rr.getD 1 0 = t ∧ rr.getD 2 0 = g.getD rn 0 ∧ rr.getD 3 0 = k ∧ rr.getD 4 0 = K ∧
    rr.getD 14 0 = g.getD ia 0 ∧ rr.getD 15 0 = g.getD ib 0

/-- Local registers that agree on the frame registers keep the frame. -/
private theorem Frame.of_eq {rn ia ib t k K : ℕ} {g rr r' : List ℕ}
    (h : Frame rn ia ib g rr t k K)
    (he : ∀ j, j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 14 ∨ j = 15 → r'.getD j 0 = rr.getD j 0) :
    Frame rn ia ib g r' t k K :=
  ⟨(he 1 (by omega)).trans h.1, (he 2 (by omega)).trans h.2.1, (he 3 (by omega)).trans h.2.2.1,
    (he 4 (by omega)).trans h.2.2.2.1, (he 14 (by omega)).trans h.2.2.2.2.1,
    (he 15 (by omega)).trans h.2.2.2.2.2⟩

/-- Frame registers below `2 ^ M` fit the bounds of the rank procedure. -/
private theorem fits_write {g : List ℕ} {pl t L M : ℕ} (hsg : Small L M g) (hpl : pl < L)
    (ht : t < 2 ^ M) (hW : 16 * (2 * M + 1) ≤ W) (hG : L * (2 * M + 1) ≤ G) :
    ∀ r₁, Small 16 M r₁ → Fits W G (write g pl t, r₁) :=
  fun _ h => fits_of_small hW ((hsg.write hpl ht).width_le.trans hG) h

section Rank

variable {c e r d pl ia ib rn J D b L M : ℕ} {Ok OkI : List ℕ → Prop} {y : List ℕ → ℕ → ℤ}
  {x : List ℕ → ℕ → ℕ → ℤ}

variable (hc : P.body c = cmpBody pl d e) (he : P.body e = swapBody ia ib d)
  (hd : DigitProc P w W G pl d OkI y J D b)
  (hOk : ∀ g, Ok g → ∀ a < g.getD rn 0, ∀ a' < g.getD rn 0,
    OkI (write (write g ia a) ib a') ∧ y (write (write g ia a) ib a') = x g a)
  (hx : ∀ g, Ok g → ∀ a < g.getD rn 0, IsSignedStream (x g a))
  (hg : ∀ g, Ok g → ia < g.length ∧ ib < g.length ∧ Small L M g)
  (hia : ia ≠ pl) (hib : ib ≠ pl) (hab : ia ≠ ib) (hpl : pl < L) (hD : 2 ≤ D)
  (hM : J + 1024 ≤ 2 ^ M) (hW : 16 * (2 * M + 1) ≤ W) (hG : L * (2 * M + 1) ≤ G)
include hc he hd hOk hx hg hia hib hab hpl hD hM hW hG

/-- **The comparison test** of the operands at the indices `i` and `v` at the place `K`: it
leaves `q` minus the code of the comparison state in local register `10` and the global
registers as they were. -/
private theorem cmpTest_triple {g : List ℕ} (hOkg : Ok g) {t k K i v q : ℕ} {rr : List ℕ}
    (hrs : Small 16 M rr) (hfr : Frame rn ia ib g rr t k K) (h6 : rr.getD 6 0 = i)
    (h9 : rr.getD 9 0 = v) (hi : i < g.getD rn 0) (hv : v < g.getD rn 0) (hKt : K ≤ t + 4)
    (hK : K + 1 ≤ J) (hq : q ≤ 14) :
    P.Triple w W G (D * t + (b + 5 * D + 19 * (2 * M + 1) + 49)) (· = (write g pl t, rr))
      (cmpTest pl ia ib c q)
      (· = (write g pl t, write rr 10 (q - (cmpPrefix (x g i) (x g v) K + 13).toNat))) := by
  rintro _ rfl
  obtain ⟨h1, -, -, h4, h14, h15⟩ := hfr
  obtain ⟨hla, hlb, hsg⟩ := hg g hOkg
  have hn := hsg.getD_lt rn
  have hiaL : ia < L := lt_of_lt_of_le hla hsg.1
  have hibL : ib < L := lt_of_lt_of_le hlb hsg.1
  obtain ⟨hOki, hyi⟩ := hOk g hOkg i hi v hv
  obtain ⟨hOkv, hyv⟩ := hOk g hOkg v hv v hv
  set gc := write (write g ia i) ib v with hgc
  have hswap : write gc ia (gc.getD ib 0) = write (write g ia v) ib v := by
    rw [hgc, getD_write_self, write_comm _ (Ne.symm hab), write_write]
  let Q : List ℕ → Prop := fun g' => OkI g' ∧ IsSignedStream (y g')
  have hd₂ := swapBody_digitProc (Ok := Q) he (fun g' h => hd g' h.1) (fun _ h => h.2) hia hib
    hpl (by omega) (by omega) hG
  have hcmp := cmpBody_runs (Ok := fun g' => (ia < g'.length ∧ Small L M g' ∧
      Q (write g' ia (g'.getD ib 0))) ∧ Q g') hc
    (fun g' h => (hd.mono (Nat.le_add_right b (3 * (2 * M + 1) + 1))) g' h.2.1)
    (fun g' h => hd₂ g' h.1) hD hM (by omega) (g := gc)
    ⟨⟨by rw [hgc, length_write, length_write]; omega,
      (hsg.write hiaL (by omega)).write hibL (by omega), hswap ▸ ⟨hOkv, hyv ▸ hx g hOkg v hv⟩⟩,
      hOki, hyi ▸ hx g hOkg i hi⟩
    (hyi ▸ hx g hOkg i hi) (by rw [hswap, hyv]; exact hx g hOkg v hv) hK
  obtain ⟨⟨g', r'⟩, hrun, hg', hv'⟩ := hcmp _ rfl
  simp only at hg' hv'
  rw [hswap, hyv, hyi] at hv'
  subst hg'
  obtain ⟨hcv₁, hcv₂⟩ := cmpPrefix_mem_Icc (x g i) (x g v) K
  have hDK : D * K ≤ D * t + 4 * D := by
    have := Nat.mul_le_mul_left D hKt
    rw [Nat.mul_add] at this
    omega
  have hcall := callAt_runs (R := 10) (ra := 6) (rb := 9)
    (N := D * t + (b + 5 * D + 19 * (2 * M + 1) + 49)) hrun hv' (by omega) hla hlb hsg hia hib
    hab hpl hW hG hrs h1 h4 h6 h9 h14 h15 (by omega) (by norm_num) (by norm_num)
  have s0 : Small L M (write g pl t) := hsg.write hpl (h1 ▸ hrs.getD_lt 1)
  have r1 := hrs.write (i := 10) (by norm_num) (v := (cmpPrefix (x g i) (x g v) K + 13).toNat)
    (by omega)
  have r2 := hrs.write (i := 10) (by norm_num) (v := q - (cmpPrefix (x g i) (x g v) K +
    13).toNat) (by omega)
  refine ⟨_, .seq hcall (runs_assign_eq
    (r := write rr 10 (cmpPrefix (x g i) (x g v) K + 13).toNat)
    (r' := write rr 10 (q - (cmpPrefix (x g i) (x g v) K + 13).toNat))
    ⟨s0.width_le.trans hG, r1.width_le.trans hW⟩
    ⟨s0.width_le.trans hG, r2.width_le.trans hW⟩ ?_), rfl⟩
  simp only [Expr.eval_sub, Expr.eval_const, Expr.eval_reg, getD_write_self, write_write]

/-- **A count of comparisons**: the count into local register `cr` of the indices `v < n` whose
comparison with the index `i` has a code below `q`. It changes only local registers `cr`, `9`
and `10`. -/
private theorem count_triple {g : List ℕ} (hOkg : Ok g) {t k K i q cr : ℕ} {rr : List ℕ}
    (hrs : Small 16 M rr) (hfr : Frame rn ia ib g rr t k K) (h6 : rr.getD 6 0 = i)
    (hi : i < g.getD rn 0) (hKt : K ≤ t + 4) (hK : K + 1 ≤ J) (hq : q ≤ 14) (hcr : cr < 16)
    (hcr₉ : cr ≠ 9) (hcr₁₀ : cr ≠ 10)
    (hcr' : cr ≠ 1 ∧ cr ≠ 2 ∧ cr ≠ 3 ∧ cr ≠ 4 ∧ cr ≠ 6 ∧ cr ≠ 14 ∧ cr ≠ 15) :
    P.Triple w W G (D * t + (b + 5 * D + 19 * (2 * M + 1) + 49)) (· = (write g pl t, rr))
      (.countSat cr 9 10 (.reg 2) (.reg 2) (cmpTest pl ia ib c q)) fun y' =>
        y'.1 = write g pl t ∧ Small 16 M y'.2 ∧
        (∀ j, j ≠ cr → j ≠ 9 → j ≠ 10 → y'.2.getD j 0 = rr.getD j 0) ∧
        y'.2.getD cr 0 = (List.range (g.getD rn 0)).countP
          fun v => decide ((cmpPrefix (x g i) (x g v) K + 13).toNat < q) := by
  obtain ⟨-, -, hsg⟩ := hg g hOkg
  have h2 := hfr.2.1
  have hn := hsg.getD_lt rn
  have s0 : Small L M (write g pl t) := hsg.write hpl (hfr.1 ▸ hrs.getD_lt 1)
  have hF : ∀ r₁, Small 16 M r₁ → Fits W G (write g pl t, r₁) :=
    fun _ h => fits_of_small hW (s0.width_le.trans hG) h
  have hcnt := Triple.countSat (P := P) (w := w) (W := W) (G := G)
    (n := D * t + (b + 5 * D + 19 * (2 * M + 1) + 49)) (pre := (· = (write g pl t, rr)))
    (s := cmpTest pl ia ib c q) (m := g.getD rn 0) (S := g.getD rn 0)
    (T := fun v => decide ((cmpPrefix (x g i) (x g v) K + 13).toNat < q))
    (I := fun _ x' => x'.1 = write g pl t ∧ Small 16 M x'.2 ∧
      ∀ j, j ≠ cr → j ≠ 9 → j ≠ 10 → x'.2.getD j 0 = rr.getD j 0) (sat := .reg 2) hcr₉
    (fun g' r' h => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨hF _ hrs, hF _ (hrs.write hcr (by omega)), rfl,
        (hrs.write hcr (by omega)).write (by norm_num) (by omega), fun j h₁ h₂ _ => ?_⟩
      rw [getD_write_ne h₂, getD_write_ne h₁])
    (fun _ ⟨g', r'⟩ ⟨hx₁, hx₂, hx₃⟩ => ⟨by
      rw [Expr.eval_reg, hx₃ 2 (by omega) (by omega) (by omega), h2], by
      simp only at hx₁; subst hx₁; exact hF _ hx₂⟩)
    (fun k hk => by
      rintro ⟨g', r'⟩ ⟨⟨hg', hsm, hag⟩, hz, hc'⟩
      simp only at hg' hz hc' hsm hag
      subst hg'
      obtain ⟨_, hrun, rfl⟩ := cmpTest_triple hc he hd hOk hx hg hia hib hab hpl hD hM hW hG hOkg
        hsm (hfr.of_eq fun j hj => hag j (by omega) (by omega) (by omega))
        (by rw [hag 6 (by omega) (by omega) (by omega), h6]) hz hi hk hKt hK hq _ rfl
      have hmin := min_le_left (g.getD rn 0) ((List.range (k + 1)).countP
        fun v => decide ((cmpPrefix (x g i) (x g v) K + 13).toNat < q))
      have hs₁ := hsm.write (i := 10) (by norm_num) (v := q - (cmpPrefix (x g i) (x g k) K +
        13).toNat) (by omega)
      have hs₂ := hs₁.write hcr (lt_of_le_of_lt hmin hn)
      refine ⟨_, hrun, by rw [getD_write_ne (by norm_num), hz], by rw [getD_write_ne hcr₁₀, hc'],
        by rw [Expr.eval_reg, getD_write_ne (by norm_num), hag 2 (by omega) (by omega) (by omega),
          h2], ?_, hF _ hs₂, rfl, hs₂.write (by norm_num) (by omega), fun j h₁ h₂ h₃ => ?_⟩
      · rw [getD_write_self]
        simp only [decide_eq_true_eq]
        omega
      · rw [getD_write_ne h₂, getD_write_ne h₁, getD_write_ne h₃, hag j h₁ h₂ h₃])
  refine hcnt.conseq (fun _ h => h) fun _ ⟨⟨hy₁, hy₂, hy₃⟩, hy₄⟩ => ⟨hy₁, hy₂, hy₃, ?_⟩
  rw [hy₄, min_eq_right ((List.countP_le_length).trans (List.length_range).le)]

/-- **The witness test** at the index `i` at the place `K`: it leaves in local register `7` a
positive value exactly if at least `k` comparisons with `i` have a code below `14` and fewer than
`k` have a code below `13`. It changes only local registers `7` to `11`. -/
private theorem witTest_triple {g : List ℕ} (hOkg : Ok g) {t K i k : ℕ} {rr : List ℕ}
    (hrs : Small 16 M rr) (hfr : Frame rn ia ib g rr t k K) (h6 : rr.getD 6 0 = i)
    (hi : i < g.getD rn 0) (hKt : K ≤ t + 4) (hK : K + 1 ≤ J) :
    P.Triple w W G (D * t + (b + 5 * D + 19 * (2 * M + 1) + 49)) (· = (write g pl t, rr))
      (witTest pl ia ib c) fun y' =>
        y'.1 = write g pl t ∧ Small 16 M y'.2 ∧
        (∀ j, j < 7 ∨ 11 < j → y'.2.getD j 0 = rr.getD j 0) ∧
        (0 < y'.2.getD 7 0 ↔ k ≤ (List.range (g.getD rn 0)).countP
            (fun v => decide ((cmpPrefix (x g i) (x g v) K + 13).toNat < 14)) ∧
          (List.range (g.getD rn 0)).countP
            (fun v => decide ((cmpPrefix (x g i) (x g v) K + 13).toNat < 13)) < k) := by
  rintro _ rfl
  have hF := fits_write (hg g hOkg).2.2 hpl (hfr.1 ▸ hrs.getD_lt 1) hW hG
  obtain ⟨⟨g₁, r₁⟩, hr₁, hg₁, hs₁, e₁, hc₁⟩ := count_triple hc he hd hOk hx hg hia hib hab hpl
    hD hM hW hG hOkg (cr := 8) (q := 14) hrs hfr h6 hi hKt hK (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) _ rfl
  simp only at hg₁ hs₁ e₁ hc₁
  subst hg₁
  obtain ⟨⟨g₂, r₂⟩, hr₂, hg₂, hs₂, e₂, hc₂⟩ := count_triple hc he hd hOk hx hg hia hib hab hpl
    hD hM hW hG hOkg (cr := 11) (q := 13) hs₁
    (hfr.of_eq fun j hj => e₁ j (by omega) (by omega) (by omega))
    (by rw [e₁ 6 (by omega) (by omega) (by omega), h6]) hi hKt hK (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) _ rfl
  simp only at hg₂ hs₂ e₂ hc₂
  subst hg₂
  set ev : Expr := .mul (.sub (.const 1) (.sub (.reg 3) (.reg 8)))
    (.sub (.const 1) (.sub (.add (.reg 11) (.const 1)) (.reg 3))) with hev
  have hv : ev.eval r₂ ≤ 1 := by
    simp only [hev, Expr.eval_mul, Expr.eval_sub, Expr.eval_add, Expr.eval_const, Expr.eval_reg]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hs₃ := hs₂.write (i := 7) (v := ev.eval r₂) (by norm_num)
    (lt_of_le_of_lt hv (by have := hM; omega))
  refine ⟨_, .seq hr₁ (.seq hr₂ (runs_assign_eq (r' := write r₂ 7 (ev.eval r₂))
    (hF _ hs₂) (hF _ hs₃) rfl)), rfl, hs₃, fun j hj => ?_, ?_⟩
  · rw [getD_write_ne (by omega), e₂ j (by omega) (by omega) (by omega),
      e₁ j (by omega) (by omega) (by omega)]
  · simp only [getD_write_self, hev, Expr.eval_mul, Expr.eval_sub, Expr.eval_add,
      Expr.eval_const, Expr.eval_reg]
    rw [Nat.pos_iff_ne_zero, Nat.mul_ne_zero_iff, ← hc₁, ← hc₂, ← hfr.2.2.1,
      e₂ 8 (by omega) (by omega) (by omega), e₂ 3 (by omega) (by omega) (by omega),
      e₁ 3 (by omega) (by omega) (by omega)]
    omega

/-- **The search of the first witness** at the place `K`: it leaves in local register `5` the
first index `i < n` that passes the witness test (`rankWitness`), or `n`. It changes only local
registers `5` to `11`. -/
private theorem rankSearch_triple {g : List ℕ} (hOkg : Ok g) {t K k : ℕ} {rr : List ℕ}
    (hrs : Small 16 M rr) (hfr : Frame rn ia ib g rr t k K) (hKt : K ≤ t + 4) (hK : K + 1 ≤ J) :
    P.Triple w W G (D * t + (b + 5 * D + 19 * (2 * M + 1) + 49)) (· = (write g pl t, rr))
      (.search 5 6 7 (.reg 2) (witTest pl ia ib c)) fun y' =>
        y'.1 = write g pl t ∧ Small 16 M y'.2 ∧
        (∀ j, j < 5 ∨ 11 < j → y'.2.getD j 0 = rr.getD j 0) ∧
        y'.2.getD 5 0 =
          ((List.range (g.getD rn 0)).find? (rankWitness (x g) (g.getD rn 0) k K)).getD
            (g.getD rn 0) := by
  have h2 := hfr.2.1
  have hn := (hg g hOkg).2.2.getD_lt rn
  have hF := fits_write (hg g hOkg).2.2 hpl (hfr.1 ▸ hrs.getD_lt 1) hW hG
  refine (Triple.search (a := 5) (z := 6) (t := 7) (m := g.getD rn 0)
    (T := rankWitness (x g) (g.getD rn 0) k K) (I := fun _ x' => x'.1 = write g pl t ∧
      Small 16 M x'.2 ∧ ∀ j, j < 5 ∨ 11 < j → x'.2.getD j 0 = rr.getD j 0) (by norm_num)
    (fun g' r' h => ?_) (fun _ ⟨g', r'⟩ ⟨hx₁, hx₂, hx₃⟩ => ⟨?_, ?_⟩) fun k' hk' => ?_).conseq
    (fun _ h => h) fun _ ⟨⟨h₁, h₂, h₃⟩, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hs := hrs.write (i := 5) (by norm_num) hn
    exact ⟨by rw [Expr.eval_reg, h2], hF _ hrs, hF _ hs, rfl, hs.write (by norm_num) (by omega),
      fun j hj => by rw [getD_write_ne (by omega), getD_write_ne (by omega)]⟩
  · rw [Expr.eval_reg, hx₃ 2 (by omega), h2]
  · simp only at hx₁; subst hx₁; exact hF _ hx₂
  · rintro ⟨g', r'⟩ ⟨⟨hg', hsm, hag⟩, hz, ha⟩
    simp only at hg' hz ha hsm hag
    subst hg'
    obtain ⟨⟨g₁, r₁⟩, hrun, rfl, hs₁, hag₁, hw₁⟩ := witTest_triple hc he hd hOk hx hg hia hib hab
      hpl hD hM hW hG hOkg hsm (hfr.of_eq fun j hj => hag j (by omega)) hz hk' hKt hK _ rfl
    have hs₂ := hs₁.write (i := 5) (by norm_num) (lt_of_le_of_lt
      (Cslib.ForMathlib.List.find?_range_getD_le_of_le (rankWitness (x g) (g.getD rn 0) k K)
        (m := k' + 1) (by omega)) hn)
    refine ⟨_, hrun, by rw [hag₁ 6 (by omega), hz], by rw [hag₁ 5 (by omega), ha], ?_, hF _ hs₂,
      rfl, hs₂.write (by norm_num) (by omega), fun j hj => ?_⟩
    · simpa only [rankWitness, decide_eq_true_eq] using hw₁
    · rw [getD_write_ne (by omega), getD_write_ne (by omega), hag₁ j (by omega), hag j hj]

/-- **One rank of prefixes**: `rankAt` leaves the positive part of the `k`-th largest prefix
through the place `t + off` modulo `256` in local register `R`. It changes only local registers
`4` to `11` and `R`. -/
private theorem rankAt_triple (hr : P.body r = posBody pl d) {g : List ℕ} (hOkg : Ok g)
    {t off R k : ℕ} {rr : List ℕ} (hrs : Small 16 M rr) (h1 : rr.getD 1 0 = t)
    (h2 : rr.getD 2 0 = g.getD rn 0) (h3 : rr.getD 3 0 = k) (h14 : rr.getD 14 0 = g.getD ia 0)
    (h15 : rr.getD 15 0 = g.getD ib 0) (hk : 0 < k) (hoff : off ≤ 4) (hK : t + off + 1 ≤ J)
    (hR : 11 < R) (hR' : R < 14) :
    P.Triple w W G (D * t + (b + 5 * D + 19 * (2 * M + 1) + 49)) (· = (write g pl t, rr))
      (rankAt pl ia ib c r off R) fun y' =>
        y'.1 = write g pl t ∧ Small 16 M y'.2 ∧
        (∀ j, j < 4 ∨ 11 < j → j ≠ R → y'.2.getD j 0 = rr.getD j 0) ∧
        y'.2.getD R 0 = (Finset.kthLargest k (Finset.range (g.getD rn 0))
          (fun i => intPrefix (x g i) (t + off)) % 256).toNat := by
  rintro _ rfl
  obtain ⟨hla, hlb, hsg⟩ := hg g hOkg
  have hF := fits_write hsg hpl (t := t) (by omega) hW hG
  have hs₀ := hrs.write (i := 4) (v := t + off) (by norm_num) (by omega)
  have e₀ : ∀ j, j ≠ 4 → (write rr 4 (t + off)).getD j 0 = rr.getD j 0 := fun _ => getD_write_ne
  obtain ⟨⟨g₁, r₁⟩, hrun, rfl, hs₁, hag₁, hA⟩ := rankSearch_triple hc he hd hOk hx hg hia hib hab
    hpl hD hM hW hG hOkg (K := t + off) hs₀ ⟨by rw [e₀ 1 (by omega), h1],
      by rw [e₀ 2 (by omega), h2], by rw [e₀ 3 (by omega), h3], getD_write_self _ _ _,
      by rw [e₀ 14 (by omega), h14], by rw [e₀ 15 (by omega), h15]⟩ (by omega) hK _ rfl
  have hasg : P.Runs w W G (.assign 4 (.add (.reg 1) (.const off))) (write g pl t, rr)
      (D * t + (b + 5 * D + 19 * (2 * M + 1) + 49)) (write g pl t, write rr 4 (t + off)) :=
    runs_assign_eq (hF _ hrs) (hF _ hs₀) (by rw [Expr.eval_add, Expr.eval_reg, Expr.eval_const, h1])
  have hres := rankWitness_residue (fun i hi => hx g hOkg i hi) hk (t + off)
  set A := ((List.range (g.getD rn 0)).find? (rankWitness (x g) (g.getD rn 0) k (t + off))).getD
    (g.getD rn 0) with hAdef
  have e₁ : ∀ j, j < 4 ∨ 11 < j → r₁.getD j 0 = rr.getD j 0 := fun j hj => by
    rw [hag₁ j (by omega), e₀ j (by omega)]
  by_cases hAn : A < g.getD rn 0
  · obtain ⟨hOkA, hyA⟩ := hOk g hOkg A hAn A hAn
    obtain ⟨⟨g', r'⟩, hq, hg', hv'⟩ := posBody_runs hr hd hD hM (by omega) hOkA
      (hyA ▸ hx g hOkg A hAn) hK _ rfl
    simp only [hyA] at hg' hv'
    subst hg'
    have hDK : D * (t + off) ≤ D * t + 4 * D := by
      rw [Nat.mul_add, Nat.mul_comm 4]; exact Nat.add_le_add_left (Nat.mul_le_mul_left D hoff) _
    have hcall := callAt_runs (R := R) (ra := 5) (rb := 5)
      (N := D * t + (b + 5 * D + 19 * (2 * M + 1) + 49)) hq hv' (by omega) hla hlb hsg hia hib
      hab hpl hW hG hs₁ (by rw [e₁ 1 (by omega), h1]) (by rw [hag₁ 4 (by omega), getD_write_self])
      hA hA (by rw [e₁ 14 (by omega), h14]) (by rw [e₁ 15 (by omega), h15]) (by omega) (by omega)
      ⟨by omega, by omega, by omega⟩
    refine ⟨_, .seq hasg (.seq hrun (.ite_lt (by
      rw [Expr.eval_reg, Expr.eval_reg, hA, e₁ 2 (by omega), h2]; exact hAn) hcall)), rfl,
      hs₁.write (by omega) (by omega), fun j hj hjR => by rw [getD_write_ne hjR, e₁ j hj], ?_⟩
    rw [getD_write_self, ← hres]; simp only [hAn, ↓reduceIte]
  · have hs₂ := hs₁.write (i := R) (v := 0) (by omega) (Nat.two_pow_pos M)
    refine ⟨_, .seq hasg (.seq hrun (.ite_ge (by
      rw [Expr.eval_reg, Expr.eval_reg, hA, e₁ 2 (by omega), h2]; omega)
      (runs_assign_eq (r' := write r₁ R 0) (hF _ hs₁) (hF _ hs₂) rfl))), rfl, hs₂,
      fun j hj hjR => by rw [getD_write_ne hjR, e₁ j hj], ?_⟩
    rw [getD_write_self, ← hres]; simp only [hAn, ↓reduceIte]

/-- **The rank procedure** answers the digits of the zero-padded `k`-th largest of the operands
`x g i`, `i < n`, the difference digits of `Cslib.SignedDigitStream.zeroPaddedRankApprox`, at the
places up to `J' ≤ J - 5`, where `0 < k` and `n` are in global registers `rk` and `rn`. The operand
`d` reads its index from global register `ia`; at the global registers with indices `a, a' < n` in
`ia` and `ib` it answers the normalized stream `x g a` at the places up to `J`. The comparisons `c`
and the positive parts `r` ask `d` and the swap `e` (`swapBody`). The operand values are at most
`1` (`streamVal (x g a) ≤ 1`). The global registers have at most `L` entries below `2 ^ M`. The
saved-local-register budget of `Runs` is `D * t + b + 5 * D + 19 * (2 * M + 1) + 49`. -/
theorem rankBody_digitProc {p rk J' : ℕ} (hr : P.body r = posBody pl d)
    (hp : P.body p = rankBody pl ia ib rk rn c r) (hk : ∀ g, Ok g → 0 < g.getD rk 0)
    (hvx : ∀ g, Ok g → ∀ a < g.getD rn 0, streamVal (x g a) ≤ 1) (hrk : rk ≠ pl)
    (hrn : rn ≠ pl) (hJ : J' + 5 ≤ J) :
    DigitProc P w W G pl p Ok
      (fun g => diffDigit (zeroPaddedRankApprox (g.getD rk 0) (Finset.range (g.getD rn 0)) (x g)))
      J' D (b + 5 * D + 19 * (2 * M + 1) + 49) := by
  intro g hOkg t ht _ rfl
  rw [hp]
  obtain ⟨-, -, hsg⟩ := hg g hOkg
  obtain ⟨r₀, hl, q5, g₁, g₂, g₃, g₁₄, g₁₅⟩ := loads_runs (P := P) (w := w) (t := t)
    (N := D * t + (b + 5 * D + 19 * (2 * M + 1) + 49)) hsg hpl (by omega) hia hib hrk hrn hW hG
  obtain ⟨⟨g₁', r₁⟩, hr₁, hg₁, hs₁, ha₁, hv₁⟩ := rankAt_triple hc he hd hOk hx hg hia hib hab
    hpl hD hM hW hG hr hOkg (t := t) (off := 4) (R := 12) (k := g.getD rk 0) q5 g₁ g₂ g₃ g₁₄ g₁₅
    (hk g hOkg) (by norm_num)
    (by omega) (by norm_num) (by norm_num) _ rfl
  simp only at hg₁ hs₁ ha₁ hv₁
  subst hg₁
  have e₁ : ∀ j ∈ [1, 2, 3, 14, 15], r₁.getD j 0 = r₀.getD j 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl) <;> exact ha₁ _ (by omega) (by omega)
  obtain ⟨⟨g₂', r₂⟩, hr₂, hg₂, hs₂, ha₂, hv₂⟩ := rankAt_triple hc he hd hOk hx hg hia hib hab
    hpl hD hM hW hG hr hOkg (t := t) (off := 3) (R := 13) (k := g.getD rk 0) hs₁
    (by rw [e₁ 1 (by simp), g₁])
    (by rw [e₁ 2 (by simp), g₂]) (by rw [e₁ 3 (by simp), g₃]) (by rw [e₁ 14 (by simp), g₁₄])
    (by rw [e₁ 15 (by simp), g₁₅]) (hk g hOkg) (by norm_num) (by omega) (by norm_num)
    (by norm_num) _ rfl
  simp only at hg₂ hs₂ ha₂ hv₂
  subst hg₂
  have hm : ∀ z : ℤ, (z % 256).toNat / 16 < 2 ^ M := fun z => by omega
  obtain ⟨r', hr', hv'⟩ := decode_runs (P := P) (w := w) (g := write g pl t) (t := t)
    (N := D * t + (b + 5 * D + 19 * (2 * M + 1) + 49)) (hsg.write hpl (by omega)) hW hG hs₂
    (by rw [ha₂ 1 (by omega) (by omega), e₁ 1 (by simp), g₁])
    (by rw [ha₂ 12 (by omega) (by omega), hv₁]) (by rw [hv₂]) (by omega) (hm _) (hm _) (by omega)
  refine ⟨_, .seq hl (.seq hr₁ (.seq hr₂ hr')), rfl, ?_⟩
  rw [hv', code_diffDigit_zeroPaddedRankApprox (fun i hi => hx g hOkg i hi)
    (fun i hi => hvx g hOkg i hi)]

end Rank

end Turing.CounterProgram.WithCalls.Digits
