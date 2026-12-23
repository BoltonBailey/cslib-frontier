/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalEntryCode
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryPipeline
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedColumnResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryInput
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.FieldTheory.Finite.BasisCard

/-!
# A common polynomial budget for the diagonal Cartier entry

The diagonal verifier runs one packed Cartier entry procedure for a seed of the parse table.
Its frame lengths depend on the prime, the evaluation field, the basis sizes and the encoded
entry circuit, all of which are chosen after the input length. The admissible choices are
bounded by the public parameter, grid and prime budgets at `M = s + n + wc`. This file turns
those bounds into one polynomial in `M` that covers the frame lengths, the native guess count,
the scratch reservation and the clock of the entry procedure, so that the reservation can be
fixed before the prime and the field are known.

## Main definitions

* `DiagonalEntryRoom` says that the address widths, the basis size, the bit frame, the native
  guess count, the scratch reservation and the clock of one packed entry all fit a budget.
* `CartierBudget` says that every entry circuit satisfying the public size and encoding
  bounds at `M = s + n + wc` has room in a given allocation.

## Main results

* `exists_cartier_poly_budget` gives a polynomial budget in `M` that suffices for
  `CartierBudget`, once the clock and workspace functions of the entry procedure are
  polynomially bounded.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 18.3 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.ForMathlib.FiniteField.Laurent
open CartierRow

/-- The packed entry at any bit base fits `budget`: both address widths, the basis size `a`,
the caller's bit frame, the native guess count, the scratch reservation and the clock of the
entry procedure with clock `T_entry` and workspaces `sd`, `se` and `U_c`. The clock allows
three more steps for the caller's call into the entry procedure. -/
@[expose] def DiagonalEntryRoom {p : ℕ} [Fact p.Prime]
    {F_e : Type*} [Field F_e] [Finite F_e] [CharP F_e p]
    [Algebra (ZMod p) F_e] {n sz h a H u S b_e : ℕ}
    (T_entry sd se U_c : ℕ → ℕ) (W_e I_e M_e budget : ℕ)
    (B_e : Module.Basis (Fin a) (ZMod p) F_e)
    (axes : Option (Param (n * 2) sz n) ≃ Fin (h + 1))
    (V_e : Module.Basis (Fin b_e) (ZMod p) (EvaluationField F_e p ((p ^ u - 1) * S)))
    (seed : Index (Param (n * 2) sz n) (Fin a) H)
    (circuit : List (ArithOp ℕ × List ℕ) × List ℕ) : Prop :=
  ∀ bitBase : ℕ,
    let bitLen := TorusEntryInput.span (h + 1) I_e M_e (Nat.clog 2 a)
    let addr := TorusEntryAddresses.packed (h + 1) I_e M_e (Nat.clog 2 a) bitBase
    let axis := torusEntryAxis (k := F_e) (p := p) axes u S H I_e M_e seed seed (fun _ => 0)
    let fixed := publicTorusEntryOfGuesses axes B_e u S H W_e I_e M_e V_e seed seed
      (fun _ => 0) (fun _ _ _ => false) circuit (fun _ => false)
    let nGuess := ((addr.layout axis b_e (Nat.clog 2 p)).nativePins fixed
      torusReadOrDraw).length
    let res := entryReservation nGuess (sd nGuess) (U_c nGuess) (se (U_c nGuess))
    let entryT := cartierEntryClock (fun m => 3 + T_entry m) bitLen nGuess
    I_e ≤ budget ∧ M_e ≤ budget ∧ a ≤ budget ∧ bitLen ≤ budget ∧ nGuess ≤ budget ∧
      res ≤ budget ∧ entryT ≤ budget

/-- Every entry circuit with the stated size and encoding bounds fits the allocation
`limit` at input order `n`, circuit size `s` and word width `wc`. The field `F_e` lives in
`Type` so that callers need no universe annotation. -/
@[expose] def CartierBudget (T_entry sd se U_c : ℕ → ℕ) (n s wc limit : ℕ) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {R h a u S b_e : ℕ}
    {F_e : Type} [Field F_e] [Finite F_e] [CharP F_e p] [Algebra (ZMod p) F_e]
    (B_e : Module.Basis (Fin a) (ZMod p) F_e)
    (axes : Option (Param (n * 2) s n) ≃ Fin (h + 1))
    (V_e : Module.Basis (Fin b_e) (ZMod p) (EvaluationField F_e p ((p ^ u - 1) * S)))
    (seed : Index (Param (n * 2) s n) (Fin a) (4 * (R * (2 * n - 1) + S + 2)))
    (circuit : List (ArithOp ℕ × List ℕ) × List ℕ),
    let M := s + n + wc
    let D := graphDisplacementFieldBudget (n * 2) s n
    let colL := R * (2 * n - 1)
    let H := 4 * (colL + S + 2)
    let I_e := Nat.clog 2 (2 * H + 1)
    let M_e := Nat.clog 2 (colL + 1)
    let W_e := Nat.clog 2 (Nat.card (EvaluationField F_e p ((p ^ u - 1) * S)))
    let K_col := Nat.clog 2 p + Nat.clog 2 (max D 1)
    let V_col := K_col + (h + 1) * Nat.clog 2 (2 * n + 1) +
      Nat.clog 2 (max 1 ((h + 2) * H + S))
    colL < 2 ^ wc →
    S ≤ h * (2 * n) →
    Nat.clog 2 p ≤ columnPrimeBits M →
    a ≤ columnGridWidth M →
    p ^ u ≤ 2 ^ V_col →
    (Circuit.encCode (ArithOp.encoding Turing.MultiTapeTM.encNat) circuit).length ≤
      graphTorusCodeBound F_e p u S n s h b_e →
    DiagonalEntryRoom T_entry sd se U_c W_e I_e M_e limit B_e axes V_e seed circuit

private theorem clog_two_le_add_of_le_mul_pow {x c k : ℕ} (hx : x ≤ c * 2 ^ k) :
    Nat.clog 2 x ≤ c + k :=
  (Nat.clog_mono_right 2 hx).trans <| (Nat.clog_mul_le 2 c _).trans <|
    Nat.add_le_add (Nat.clog_le_self 2 c) (Nat.clog_pow 2 k Nat.one_lt_two).le

/-! The budget polynomials at `M = s + n + wc`, one for each width the entry depends on. -/

private def degreeBound (M : ℕ) : ℕ := columnParameterBudget M * (2 * M)

private def indexBound (M : ℕ) : ℕ := 8 * (degreeBound M + 3) + M

private def valueBound (M : ℕ) : ℕ :=
  (1 + columnGridWidth M) + (columnParameterBudget M + 1) * (2 * M + 1) +
    ((columnParameterBudget M + 2) * (4 * (degreeBound M + 3)) + degreeBound M + 1 + M)

private def basisBound (M : ℕ) : ℕ :=
  columnPrimeBits M * columnGridWidth M + (degreeBound M + 1 + valueBound M)

private def codeBound (M : ℕ) : ℕ :=
  torusCodeLayout M M (columnParameterBudget M) (basisBound M) (basisBound M)
    (2 * valueBound M + 2) (columnPrimeBits M) id

private def boxBound (M : ℕ) : ℕ :=
  13 * ((degreeBound M + 4) + (basisBound M + indexBound M) + 1) + 6

private def bitBound (M : ℕ) : ℕ :=
  TorusEntryInput.span (columnParameterBudget M + 1) (indexBound M) M (columnGridWidth M)

private def guessBound (M : ℕ) : ℕ :=
  publicTorusEntryBound (columnParameterBudget M + 1) (columnGridWidth M) (columnGridWidth M)
    (columnPrimeBits M) (basisBound M) (basisBound M) (boxBound M) (indexBound M) M (codeBound M)

/-- The address widths, the exponent bound and the exponent width at a seed are bounded by the
budget polynomials. -/
private theorem cartier_widths_le {M n s wc R h S p : ℕ} (hnM : n ≤ M) (hsM : s ≤ M)
    (hwcM : wc ≤ M) (hh : h ≤ columnParameterBudget M) (hL : R * (2 * n - 1) < 2 ^ wc)
    (hS : S ≤ h * (2 * n)) (hp : Nat.clog 2 p ≤ columnPrimeBits M) :
    let colL := R * (2 * n - 1)
    let H := 4 * (colL + S + 2)
    let K := Nat.clog 2 p + Nat.clog 2 (max (graphDisplacementFieldBudget (n * 2) s n) 1)
    let V := K + (h + 1) * Nat.clog 2 (2 * n + 1) + Nat.clog 2 (max 1 ((h + 2) * H + S))
    S ≤ degreeBound M ∧ Nat.clog 2 (2 * H + 1) ≤ indexBound M ∧
      Nat.clog 2 (colL + 1) ≤ M ∧ V ≤ valueBound M := by
  intro colL H K V
  have hS_le : S ≤ degreeBound M := hS.trans (Nat.mul_le_mul hh (Nat.mul_le_mul_left _ hnM))
  have hS_pow := hS_le.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos wc))
  have hH_le : H + 1 ≤ 4 * (degreeBound M + 3) * 2 ^ wc := by
    rw [Nat.mul_assoc, Nat.add_mul]
    omega
  have hK_le : K ≤ 1 + columnGridWidth M := by
    have := clog_graphDisplacementFieldBudget_le (n * 2) s n
    have := signedColumn_gridBits_le hnM hsM
    omega
  have := Nat.mul_le_mul (Nat.add_le_add_right hh 2) hH_le
  have hArgV : max 1 ((h + 2) * H + S) ≤
      ((columnParameterBudget M + 2) * (4 * (degreeBound M + 3)) + degreeBound M + 1) * 2 ^ wc :=
    max_le (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)) (by linarith [Nat.two_pow_pos wc])
  refine ⟨hS_le, (clog_two_le_add_of_le_mul_pow (by rw [Nat.mul_assoc] at hH_le ⊢; omega :
      2 * H + 1 ≤ 8 * (degreeBound M + 3) * 2 ^ wc)).trans (Nat.add_le_add_left hwcM _),
    (Nat.clog_le_of_le_pow hL).trans hwcM, Nat.add_le_add (Nat.add_le_add hK_le
      (Nat.mul_le_mul (Nat.succ_le_succ hh)
        ((Nat.clog_le_self 2 _).trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hnM)))))
      ((clog_two_le_add_of_le_mul_pow hArgV).trans (Nat.add_le_add_left hwcM _))⟩

/-- The encoded torus circuit is bounded by the code budget polynomial. -/
private theorem graphTorusCodeBound_le {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {M n s h u S b : ℕ} (hnM : n ≤ M) (hsM : s ≤ M) (hh : h ≤ columnParameterBudget M)
    (hp : Nat.clog 2 p ≤ columnPrimeBits M) (hpow : p ^ u ≤ 2 ^ valueBound M)
    (hb : b ≤ basisBound M)
    (hW : Nat.clog 2 (Nat.card (EvaluationField F p ((p ^ u - 1) * S))) ≤ basisBound M) :
    graphTorusCodeBound F p u S n s h b ≤ codeBound M := by
  have hPow :
      (binaryPowerCircuit (1 : EvaluationField F p ((p ^ u - 1) * S)) (p ^ u - 1)).size ≤
        2 * valueBound M + 2 := by
    rcases eq_or_ne (p ^ u - 1) 0 with h0 | h0
    · simp [h0]
    exact (size_binaryPowerCircuit_le _ (Nat.pos_of_ne_zero h0)).trans <|
      (Nat.mul_le_mul_left 2 ((Nat.log2_lt h0).mpr ((Nat.sub_lt
        (pow_pos (Fact.out : p.Prime).pos u) (by decide)).trans_le hpow)).le).trans
        (Nat.le_add_right ..)
  dsimp only [graphTorusCodeBound, codeBound, torusCodeLayout, id_eq]
  -- The code budget replaces each logarithmic address width by its argument.
  gcongr <;> apply (Nat.clog_le_self 2 _).trans <;> gcongr

/-- The binary length of every coordinate word of the entry query is bounded by the box
budget polynomial. -/
private theorem box_le {M p u S N H colL : ℕ} (hpow : p ^ u ≤ 2 ^ valueBound M)
    (hS : S ≤ degreeBound M) (hN : N ≤ 2 ^ basisBound M)
    (hI : Nat.clog 2 (2 * H + 1) ≤ indexBound M) (hL : Nat.clog 2 (colL + 1) ≤ M) :
    13 * (Nat.clog 2 (p ^ u + (p ^ u - 1) * S + N + 2 * H + colL) + 1) + 6 ≤ boxBound M := by
  have lePow {x y : ℕ} (h : x ≤ 2 ^ y) (hy : y ≤ basisBound M + indexBound M) :
      x ≤ 2 ^ (basisBound M + indexBound M) := h.trans (Nat.pow_le_pow_right (by decide) hy)
  have h1 := lePow hpow (by simp only [basisBound]; omega)
  have := Nat.mul_le_mul ((Nat.sub_le _ 1).trans h1) hS
  have := lePow hN (Nat.le_add_right ..)
  have := lePow ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hI) (Nat.le_add_left ..)
  have := lePow ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hL) (by simp only [indexBound]; omega)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (clog_two_le_add_of_le_mul_pow (by linarith)))) _

/-- Single `PolynomiallyBounded` budget covering every Cartier frame length, scratch
reservation and clock cost at `M = s + n + wc`. -/
theorem exists_cartier_poly_budget
    (T_entry sd se U_c : ℕ → ℕ)
    (hT : PolynomiallyBounded T_entry) (hsd : PolynomiallyBounded sd)
    (hse : PolynomiallyBounded se) (hU : PolynomiallyBounded U_c) :
    ∃ budget : ℕ → ℕ, PolynomiallyBounded budget ∧
      ∀ {n s wc limit : ℕ}, budget (s + n + wc) ≤ limit →
        CartierBudget T_entry sd se U_c n s wc limit := by
  -- One polynomial bounds the clock and the whole reservation, including the nested
  -- evaluator workspace, before the guess count is replaced by its public bound.
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp (hT.max
    (g := fun m => entryReservation m (sd m) (U_c m) (se (U_c m))) (by fun_prop))
  let cost (M : ℕ) := c * (guessBound M + 1) ^ d
  refine ⟨fun M => indexBound M + M + columnGridWidth M + 18 * bitBound M +
    15 * guessBound M + cost M + 34, ?_, ?_⟩
  · simp only [cost, guessBound, publicTorusEntryBound, bitBound, TorusEntryInput.span, boxBound,
      codeBound, torusCodeLayout, id_eq, basisBound, valueBound, indexBound, degreeBound]
    fun_prop
  intro n s wc limit hlimit p _ R h a u S b_e F_e _ _ _ _ B_e axes V_e seed circuit
    M D colL H I_e M_e W_e K_col V_col hL hS hp ha hu hCode
    bitBase bitLen addr axis fixed nGuess res entryT
  replace hlimit : indexBound M + M + columnGridWidth M + 18 * bitBound M +
    15 * guessBound M + cost M + 34 ≤ limit := hlimit
  have hnM : n ≤ M := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hsM : s ≤ M := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  -- The parameter axes fix `h` as the number of parse parameters.
  have hh : h ≤ columnParameterBudget M := by
    have hcard := Fintype.card_congr axes
    rw [Fintype.card_option, Fintype.card_fin, Nat.add_right_cancel_iff] at hcard
    exact hcard ▸ card_signedColumnParam_le hnM hsM
  obtain ⟨hS_le, hIe_le, hMe_le, hV_le⟩ : S ≤ degreeBound M ∧ I_e ≤ indexBound M ∧ M_e ≤ M ∧
      V_col ≤ valueBound M := cartier_widths_le hnM hsM (Nat.le_add_left ..) hh hL hS hp
  have hpow : p ^ u ≤ 2 ^ valueBound M := hu.trans (Nat.pow_le_pow_right (by decide) hV_le)
  -- `F_e` has `p ^ a` elements and the evaluation field `(p ^ u - 1) * S + 1` times as many.
  have hWe_le : W_e ≤ basisBound M := by
    have := Nat.mul_le_mul ((Nat.sub_le _ 1).trans hpow) hS_le
    refine (Nat.clog_mono_right 2 (evaluationField_card_bounds F_e p _).2).trans <|
      (Nat.clog_mul_le 2 _ _).trans <| Nat.add_le_add ?_ (clog_two_le_add_of_le_mul_pow
        (by linarith [Nat.one_le_two_pow (n := valueBound M)]))
    rw [ForMathlib.Module.Basis.natCard_eq_pow B_e, Nat.clog_le_iff_le_pow Nat.one_lt_two, pow_mul]
    exact (Nat.pow_le_pow_left ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hp) a).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) ha)
  have hb_le := (ForMathlib.Module.Basis.le_clog_two_natCard V_e).trans hWe_le
  have hClogA : Nat.clog 2 a ≤ columnGridWidth M := (Nat.clog_le_self 2 _).trans ha
  have hBit_le : bitLen ≤ bitBound M := by
    dsimp only [bitLen, bitBound, TorusEntryInput.span]
    gcongr
  have hCode_le := hCode.trans (graphTorusCodeBound_le hnM hsM hh hp hpow hb_le hWe_le)
  have hNG_le : nGuess ≤ guessBound M := by
    dsimp only [nGuess]
    rw [addr.nativePins_length_eq axes B_e u S H W_e V_e seed seed (fun _ => 0) circuit
      (fun _ _ _ => false) (fun _ => false)]
    refine (length_publicTorusEntryOfGuesses_le axes B_e u S H W_e I_e M_e (boxBound M) V_e
      seed seed (fun _ => 0) (fun _ _ _ => false) circuit (fun _ => false) (fun l =>
        (length_entryCoordinateOfIndices_le (p ^ u) S
          (Nat.card (EvaluationField F_e p ((p ^ u - 1) * S))ˣ) H colL seed seed
          (fun _ => 0) l (Nat.zero_le _)).trans (box_le hpow hS_le (by
            rw [Nat.card_units]
            exact (Nat.sub_le _ _).trans ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hWe_le))
            hIe_le hMe_le))).trans ?_
    dsimp only [guessBound, publicTorusEntryBound]
    gcongr
  have : max (T_entry nGuess) res ≤ cost M :=
    (hcd nGuess).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hNG_le) d))
  dsimp only [entryT, cartierEntryClock]
  omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
