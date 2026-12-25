/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compare
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Elementary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Product
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumStream
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term

/-!
# Fixed expressions as digit procedures

An expression of normalized streams (`Cslib.SignedDigitStream.NumExpr`) that is fixed in the
program, with leaves answered by digit procedures, is answered by one procedure per node: the
constant (`constBody`), the negation (`negBody`), the scaled sum (`avgBody` and `clipBody`), the
product (`prodBody`), and the maximum and the minimum (`selBody`). The procedures are numbered
by the paths of the nodes (`Compiled`): the node at the path `π` is the procedure `ix π`, its
operands are at `0 :: π` and `1 :: π`, and the average of a scaled sum at `2 :: π`. The
expression must be plain (`Cslib.SignedDigitStream.NumExpr.Plain`): reciprocals are not compiled,
and a scaled sum `add v r` needs `r ≤ v + 1`, so that it shifts to the left.

The places that a node can answer fall short of those of its operands by a fixed amount
(`exprNeed`), and its budget exceeds theirs by a fixed amount (`exprCost`); both add up
along the deepest path of the expression. A constant `p / q` keeps its remainder below `q` in a
register that is bounded through the places, so it loses `q - 1023` places.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.Compiled`: the bodies of the procedures of the nodes.
* `Turing.CounterProgram.WithCalls.Digits.exprNeed`,
  `Turing.CounterProgram.WithCalls.Digits.exprCost`: the places and the budget lost.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.Compiled.digitProc`: the procedure of the root answers
  the digits of the expression (`Cslib.SignedDigitStream.NumExpr.digits`).
* `Turing.CounterProgram.WithCalls.Digits.digitProc_const`, `digitProc_add`, `digitProc_mul`,
  `digitProc_maximum`, `digitProc_minimum`: a node from the procedures of its operands.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

variable {P : WithCalls} {w : List Bool} {W G : ℕ} {ι : Type*}

/-- `Compiled P pl ix lf π e`: the procedures numbered by `ix` answer the nodes of `e` placed at
the path `π`, with the leaf `i` answered by the procedure `lf i`. -/
@[expose] def Compiled (P : WithCalls) (pl : ℕ) (ix : List ℕ → ℕ) (lf : ι → ℕ) :
    List ℕ → NumExpr ι → Prop
  | π, .leaf i => ix π = lf i
  | π, .const p q => P.body (ix π) = constBody pl p q
  | π, .neg e => P.body (ix π) = negBody (ix (0 :: π)) ∧ Compiled P pl ix lf (0 :: π) e
  | π, .add v r a b => P.body (ix π) = clipBody pl (ix (2 :: π)) (v + 1 - r) ∧
      P.body (ix (2 :: π)) = avgBody pl (ix (0 :: π)) (ix (1 :: π)) ∧
      Compiled P pl ix lf (0 :: π) a ∧ Compiled P pl ix lf (1 :: π) b
  | π, .mul a b => P.body (ix π) = prodBody pl (ix (0 :: π)) (ix (1 :: π)) ∧
      Compiled P pl ix lf (0 :: π) a ∧ Compiled P pl ix lf (1 :: π) b
  | π, .maximum a b => P.body (ix π) = selBody pl (ix (0 :: π)) (ix (1 :: π)) true ∧
      Compiled P pl ix lf (0 :: π) a ∧ Compiled P pl ix lf (1 :: π) b
  | π, .minimum a b => P.body (ix π) = selBody pl (ix (0 :: π)) (ix (1 :: π)) false ∧
      Compiled P pl ix lf (0 :: π) a ∧ Compiled P pl ix lf (1 :: π) b
  | _, .recip _ => False

/-- The places that the procedure of a constant `p / q` answers fewer than the place range: the
remainder below `q` must fit the registers. -/
@[expose] def constNeed (q : ℕ) : ℕ := q - 1023

/-- The places that the procedure of an expression answers fewer than its leaves. -/
@[expose] def exprNeed : NumExpr ι → ℕ
  | .leaf _ => 0
  | .const _ q => constNeed q
  | .neg e => exprNeed e
  | .add v r a b => max (exprNeed a) (exprNeed b) + (v + 1 - r) + 10
  | .mul a b => max (exprNeed a) (exprNeed b) + 16
  | .maximum a b => max (exprNeed a) (exprNeed b) + 5
  | .minimum a b => max (exprNeed a) (exprNeed b) + 5
  | .recip _ => 0

/-- The budget that the procedure of an expression needs beyond its leaves, for the cost `D` of
a place. -/
@[expose] def exprCost (D : ℕ) : NumExpr ι → ℕ
  | .leaf _ => 0
  | .const _ _ => 0
  | .neg e => exprCost D e + 1
  | .add v r a b => max (exprCost D a) (exprCost D b) + (v + 1 - r + 10) * D + 182
  | .mul a b => max (exprCost D a) (exprCost D b) + 16 * D + 2000
  | .maximum a b => max (exprCost D a) (exprCost D b) + 5 * D + 127
  | .minimum a b => max (exprCost D a) (exprCost D b) + 5 * D + 127
  | .recip _ => 0

/-- **The node of a constant** `p / q` with `p ≤ q` and `0 < q`, at the places `J'` that leave
room for its remainder below `q`. -/
theorem digitProc_const {pl J' D b M p q c : ℕ} {Ok : List ℕ → Prop} {x : List ℕ → ι → ℕ → Dig}
    (hb : P.body c = constBody pl p q) (hpq : p ≤ q) (hq0 : 0 < q)
    (hG : ∀ g, Ok g → ∀ j ≤ J' + constNeed q, width (write g pl j) ≤ G)
    (hM : J' + constNeed q + 1024 ≤ 2 ^ M) (hWM : 12 * (2 * M + 1) ≤ W) :
    DigitProc P w W G pl c Ok
      (fun g t => ((NumExpr.const p q : NumExpr ι).digits (x g) t).val) J' D b := by
  have hq : q ≤ J' + constNeed q + 1023 := by unfold constNeed; omega
  have hr : |((p : ℚ) / (q : ℕ))| ≤ 1 := abs_natCast_div_le_one hpq
  refine ((constBody_digitProc (w := w) (D := D) (b := b) (Ok := Ok) hb hq0 hpq hq hG hM
    hWM).le (Nat.le_add_right J' _)).congr fun g _ => ?_
  funext t
  simp only [NumExpr.digits, ofApprox]
  exact (toDig_val (ratStream_isSignedStream hr t)).symm

section Nodes

variable {pl J' D b₁ b₂ p d₁ d₂ : ℕ} {Ok : List ℕ → Prop} {x : List ℕ → ι → ℕ → Dig}
  {a c : NumExpr ι}

/-- **The node of a scaled sum** `add v r a c`, for `r ≤ v + 1`: the shift and clip by
`v + 1 - r` of the average, from the procedures of the operands. -/
theorem digitProc_add {v r q M : ℕ} (hrv : r ≤ v + 1) (hp : P.body p = clipBody pl q (v + 1 - r))
    (hq : P.body q = avgBody pl d₁ d₂)
    (ha : DigitProc P w W G pl d₁ Ok (fun g t => (a.digits (x g) t).val)
      (J' + (v + 1 - r) + 10) D b₁)
    (hc : DigitProc P w W G pl d₂ Ok (fun g t => (c.digits (x g) t).val)
      (J' + (v + 1 - r) + 10) D b₂)
    (hva : ∀ g, Ok g → |streamVal fun t => (a.digits (x g) t).val| ≤ 1)
    (hvc : ∀ g, Ok g → |streamVal fun t => (c.digits (x g) t).val| ≤ 1)
    (hD : 2 ≤ D) (hM : J' + (v + 1 - r) + 10 + 1024 ≤ 2 ^ M) (hWM : 12 * (2 * M + 1) ≤ W) :
    DigitProc P w W G pl p Ok
      (fun g t => ((NumExpr.add v r a c).digits (x g) t).val) J' D
      (max b₁ b₂ + ((v + 1 - r + 10) * D + 182)) := by
  have ha := ha.mono (le_max_left b₁ b₂)
  have hc := hc.mono (le_max_right b₁ b₂)
  set s := v + 1 - r
  have hav := avgBody_digitProc (J' := J' + s + 5) hq ha hc (fun _ _ => isSignedStream_val _)
    (fun _ _ => isSignedStream_val _) hva hvc hD hM hWM (by omega)
  have hsa : ∀ g, Ok g → IsSignedStream (diffDigit (pairAvgApprox
      (fun t => (a.digits (x g) t).val) (fun t => (c.digits (x g) t).val))) := fun g hg =>
    isSignedStream_diffDigit_pairAvgApprox (isSignedStream_val _) (isSignedStream_val _)
      (hva g hg) (hvc g hg)
  refine ((clipBody_digitProc (J' := J') hp hav hsa hD (by omega) hWM (by omega)).mono
    ?_).congr fun g hg => ?_
  · have : (s + 5) * D + 5 * D = (s + 10) * D := by ring
    omega
  · funext t
    rw [NumExpr.digits_add_val (x g) v r (hva g hg) (hvc g hg) t]
    congr 2
    push_cast [s, Nat.cast_sub hrv]
    ring

/-- **The node of a product** `mul a c`, from the procedures of the operands. -/
theorem digitProc_mul {B : ℕ} (hp : P.body p = prodBody pl d₁ d₂)
    (ha : DigitProc P w W G pl d₁ Ok (fun g t => (a.digits (x g) t).val)
      (J' + 16) D b₁)
    (hc : DigitProc P w W G pl d₂ Ok (fun g t => (c.digits (x g) t).val)
      (J' + 16) D b₂)
    (hva : ∀ g, Ok g → |streamVal fun t => (a.digits (x g) t).val| ≤ 1)
    (hvc : ∀ g, Ok g → |streamVal fun t => (c.digits (x g) t).val| ≤ 1)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W) (hB : (J' + 16) / 4 + 24 ≤ B) :
    DigitProc P w W G pl p Ok
      (fun g t => ((NumExpr.mul a c).digits (x g) t).val) J' D (max b₁ b₂ + 16 * D + 2000) := by
  have ha := ha.mono (le_max_left b₁ b₂)
  have hc := hc.mono (le_max_right b₁ b₂)
  refine (prodBody_digitProc (J' := J') hp ha hc (fun _ _ => isSignedStream_val _)
    (fun _ _ => isSignedStream_val _) hva hvc hD hWB hB (by omega)).congr fun g hg => ?_
  funext t
  exact (toDig_val (isSignedStream_diffDigit_mulApprox (isSignedStream_val _)
    (isSignedStream_val _) (hva g hg) (hvc g hg) t)).symm

/-- **The node of a maximum** `maximum a c`, from the procedures of the operands. -/
theorem digitProc_maximum {M : ℕ} (hp : P.body p = selBody pl d₁ d₂ true)
    (ha : DigitProc P w W G pl d₁ Ok (fun g t => (a.digits (x g) t).val)
      (J' + 5) D b₁)
    (hc : DigitProc P w W G pl d₂ Ok (fun g t => (c.digits (x g) t).val)
      (J' + 5) D b₂)
    (hva : ∀ g, Ok g → |streamVal fun t => (a.digits (x g) t).val| ≤ 1)
    (hvc : ∀ g, Ok g → |streamVal fun t => (c.digits (x g) t).val| ≤ 1)
    (hD : 2 ≤ D) (hM : J' + 5 + 1024 ≤ 2 ^ M) (hWM : 12 * (2 * M + 1) ≤ W) :
    DigitProc P w W G pl p Ok
      (fun g t => ((NumExpr.maximum a c).digits (x g) t).val) J' D (max b₁ b₂ + 5 * D + 127) := by
  have ha := ha.mono (le_max_left b₁ b₂)
  have hc := hc.mono (le_max_right b₁ b₂)
  refine (selBody_digitProc (J' := J') true hp ha hc (fun _ _ => isSignedStream_val _)
    (fun _ _ => isSignedStream_val _) hva hvc hD hM hWM le_rfl).congr fun g hg => ?_
  funext t
  exact (toDig_val (diffDigit_isSignedStream (abs_le.2 ⟨le_max_of_le_left
    (abs_le.1 (hva g hg)).1, max_le (abs_le.1 (hva g hg)).2 (abs_le.1 (hvc g hg)).2⟩)
    (maxApprox_isScaledApprox (isSignedStream_val _) (isSignedStream_val _)) t)).symm

/-- **The node of a minimum** `minimum a c`, from the procedures of the operands. -/
theorem digitProc_minimum {M : ℕ} (hp : P.body p = selBody pl d₁ d₂ false)
    (ha : DigitProc P w W G pl d₁ Ok (fun g t => (a.digits (x g) t).val)
      (J' + 5) D b₁)
    (hc : DigitProc P w W G pl d₂ Ok (fun g t => (c.digits (x g) t).val)
      (J' + 5) D b₂)
    (hva : ∀ g, Ok g → |streamVal fun t => (a.digits (x g) t).val| ≤ 1)
    (hvc : ∀ g, Ok g → |streamVal fun t => (c.digits (x g) t).val| ≤ 1)
    (hD : 2 ≤ D) (hM : J' + 5 + 1024 ≤ 2 ^ M) (hWM : 12 * (2 * M + 1) ≤ W) :
    DigitProc P w W G pl p Ok
      (fun g t => ((NumExpr.minimum a c).digits (x g) t).val) J' D (max b₁ b₂ + 5 * D + 127) := by
  have ha := ha.mono (le_max_left b₁ b₂)
  have hc := hc.mono (le_max_right b₁ b₂)
  refine (selBody_digitProc (J' := J') false hp ha hc (fun _ _ => isSignedStream_val _)
    (fun _ _ => isSignedStream_val _) hva hvc hD hM hWM le_rfl).congr fun g hg => ?_
  funext t
  exact (toDig_val (diffDigit_isSignedStream (abs_le.2 ⟨le_min (abs_le.1 (hva g hg)).1
    (abs_le.1 (hvc g hg)).1, min_le_of_left_le (abs_le.1 (hva g hg)).2⟩)
    (minApprox_isScaledApprox (isSignedStream_val _) (isSignedStream_val _)) t)).symm

end Nodes

/-- **A compiled expression** is answered by the procedure of its root: if the expression is plain
with leaves `i` with `L i`, these leaves are digit procedures of their digits at the places up to
`J` within the budget `D * t + b`, the expression is valid for the values of the leaves, and the
places `J'` leave the room `exprNeed e`, then the root answers the digits of `e` at the places up
to `J'` within the budget `D * t + (b + exprCost D e)`. -/
theorem Compiled.digitProc {pl J D b B : ℕ} {ix : List ℕ → ℕ} {lf : ι → ℕ}
    {Ok : List ℕ → Prop} {x : List ℕ → ι → ℕ → Dig} {L : ι → Prop}
    (hleaf : ∀ i, L i → DigitProc P w W G pl (lf i) Ok (fun g t => (x g i t).val) J D b)
    (hD : 8 ≤ D)
    (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hWB : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) :
    ∀ (e : NumExpr ι) (π : List ℕ) (J' : ℕ),
      e.Plain L →
      Compiled P pl ix lf π e →
      (∀ g, Ok g → e.Valid fun i => streamVal fun j => (x g i j).val) → J' + exprNeed e ≤ J →
      DigitProc P w W G pl (ix π) Ok (fun g t => (e.digits (x g) t).val) J' D
        (b + exprCost D e) := by
  obtain ⟨hM, hWM⟩ : J + 1024 ≤ 2 ^ B ∧ 12 * (2 * B + 1) ≤ W := ⟨add_1024_le_two_pow hB, by omega⟩
  intro e
  induction e with
  | leaf i =>
    intro π J' hp hc _ hJ
    rw [show ix π = lf i from hc]
    exact (hleaf i hp).le (by simpa [exprNeed] using hJ)
  | const p q =>
    intro π J' _ hb hv hJ g hg
    obtain ⟨hpq, hq0⟩ : p ≤ q ∧ 0 < q := hv g hg
    exact digitProc_const hb hpq hq0 (fun g hg j hj => hG g hg j (hj.trans hJ))
      (by simp only [exprNeed] at hJ; omega) hWM g hg
  | neg e ih =>
    intro π J' hp hc hv hJ
    obtain ⟨hb, hc⟩ := hc
    have h := ih (0 :: π) J' hp hc hv (by simpa [exprNeed] using hJ)
    refine (negBody_digitProc hb h (fun _ _ => isSignedStream_val _) (by omega)).congr
      fun g _ => ?_
    funext t
    exact (NumExpr.digits_neg_val (x g) e t).symm
  | add v r a c iha ihc =>
    intro π J' hp hc hv hJ
    simp only [exprNeed] at hJ
    refine (digitProc_add hp.1 hc.1 hc.2.1
      (iha (0 :: π) _ hp.2.1 hc.2.2.1 (fun g hg => (hv g hg).1) (by omega))
      (ihc (1 :: π) _ hp.2.2 hc.2.2.2 (fun g hg => (hv g hg).2.1) (by omega))
      (fun g hg => NumExpr.abs_streamVal_digits_le (hv g hg).1)
      (fun g hg => NumExpr.abs_streamVal_digits_le (hv g hg).2.1)
      (by omega) (by omega) hWM).mono (by simp only [exprCost]; omega)
  | mul a c iha ihc =>
    intro π J' hp hc hv hJ
    simp only [exprNeed] at hJ
    refine (digitProc_mul hc.1
      (iha (0 :: π) _ hp.1 hc.2.1 (fun g hg => (hv g hg).1) (by omega))
      (ihc (1 :: π) _ hp.2 hc.2.2 (fun g hg => (hv g hg).2) (by omega))
      (fun g hg => NumExpr.abs_streamVal_digits_le (hv g hg).1)
      (fun g hg => NumExpr.abs_streamVal_digits_le (hv g hg).2)
      hD hWB (by omega)).mono (by simp only [exprCost]; omega)
  | maximum a c iha ihc =>
    intro π J' hp hc hv hJ
    simp only [exprNeed] at hJ
    refine (digitProc_maximum hc.1
      (iha (0 :: π) _ hp.1 hc.2.1 (fun g hg => (hv g hg).1) (by omega))
      (ihc (1 :: π) _ hp.2 hc.2.2 (fun g hg => (hv g hg).2) (by omega))
      (fun g hg => NumExpr.abs_streamVal_digits_le (hv g hg).1)
      (fun g hg => NumExpr.abs_streamVal_digits_le (hv g hg).2)
      (by omega) (by omega) hWM).mono (by simp only [exprCost]; omega)
  | minimum a c iha ihc =>
    intro π J' hp hc hv hJ
    simp only [exprNeed] at hJ
    refine (digitProc_minimum hc.1
      (iha (0 :: π) _ hp.1 hc.2.1 (fun g hg => (hv g hg).1) (by omega))
      (ihc (1 :: π) _ hp.2 hc.2.2 (fun g hg => (hv g hg).2) (by omega))
      (fun g hg => NumExpr.abs_streamVal_digits_le (hv g hg).1)
      (fun g hg => NumExpr.abs_streamVal_digits_le (hv g hg).2)
      (by omega) (by omega) hWM).mono (by simp only [exprCost]; omega)
  | recip a _ =>
    intro π J' hp
    exact hp.elim

end Turing.CounterProgram.WithCalls.Digits
