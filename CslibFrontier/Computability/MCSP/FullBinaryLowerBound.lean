/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiCircuit.OfCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity
public import CslibFrontier.Computability.MCSP.Restrictions
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Computability.Circuit.Boolean.MajorityNonlinear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonlinear and full-`B₂` circuit lower bounds for sparse functions and MCSP

We prove two unconditional lower bounds for any sufficiently sparse Boolean function `f` on `n`
bits with `(acceptingTables f).card ≤ 2 ^ B`:

1. **Nonlinear / multiplicative complexity bound (`n - 1 - B`)**: Over any Boolean basis of fan-in
   at most two (including the full binary basis `B₂` and the Zhegalkin basis `{⊕, ∧, 1}`), every
   circuit computing `f` with `∃ x, f x = true` has at least `n - 1 - B` nonaffine gates
   (`le_nonlinearCost_add_one_add_of_sparse`, `le_multiplicativeComplexity_add_one_add_of_sparse`).
   This applies `Circuit.exists_fourierCoeff_signVal_eval_eq_intCast_div_two_pow_nonlinearCost` to
   the degree-zero Fourier coefficient `𝔼 x, signVal (f x) = 1 - 2 * |acceptingTables f| / 2 ^ n`,
   whose 2-adic denominator must divide `2 ^ nonlinearCost`.

2. **Full-`B₂` binary-gate bound (`(4 / 3) n - (4 / 3) B - 1`)**: Over `fullSignature 2 Bool`,
   charging `1` per genuinely two-variable gate (`SemiCircuit.binaryB2Cost`: all `8` AND-type
   gates, XOR, and XNOR; constants and unary operations/negations free), any circuit accepting
   both constant truth tables `(fun _ => false)` and `(fun _ => true)` satisfies
   `a + 3 * ℓ + 1 + 2 * B ≥ 2 * n`, where `a` counts nonaffine gates and `ℓ` counts affine
   binary (`XOR`/`XNOR`) gates. Combining `2 * a + (a + 3 * ℓ) ≥ 4 * n - 4 * B - 3` gives
   `4 * n ≤ 3 * C.program.cost SemiCircuit.binaryB2Cost + 3 + 4 * B`
   (`four_mul_le_three_mul_binaryB2Cost_of_sparse_corners`,
   `four_mul_le_three_mul_size_of_sparse_corners`).

Specializing to `n = 2 ^ m` yields unconditional `N - 1 - B` multiplicative-complexity and
`(4 / 3) N - (4 / 3) B - 1` full-`B₂` lower bounds for `mcspSquare m` (`1 ≤ m`) and for every
separator of `Gap-MCSP[s₁, s₂]` with `1 ≤ s₁ m` (in particular every exact `MCSP[s]` slice).

## Main definitions

* `Cslib.MCSP.FullBinaryLowerBound.b2PinSpec`: full-basis `B₂` corner pin specification selecting
  the first sufficient singleton when possible.
* `Cslib.MCSP.FullBinaryLowerBound.xorRequestRank`: rank over a division ring `F` of the `{0, 1}`
  incidence vectors of active two-corner argument requests made by `XOR`/`XNOR` gates.

## Main results

* `Cslib.MCSP.FullBinaryLowerBound.le_nonlinearCost_add_one_add_of_sparse`: `n - 1 - B` nonaffine
  gates for any nonempty sparse Boolean function over any fan-in-≤2 basis.
* `Cslib.MCSP.FullBinaryLowerBound.le_multiplicativeComplexity_add_one_add_of_sparse`: `n - 1 - B`
  conjunction gates over `{⊕, ∧, 1}`.
* `Cslib.MCSP.FullBinaryLowerBound.four_mul_le_three_mul_binaryB2Cost_of_sparse_corners`:
  `(4 / 3) n - (4 / 3) B - 1` binary `B₂` gates for sparse functions accepting both corners.
* `Cslib.MCSP.FullBinaryLowerBound.four_mul_le_three_mul_size_of_sparse_corners`: total-size
  variant over `fullSignature 2 Bool`.
* `Cslib.MCSP.FullBinaryLowerBound.gapMCSP_separator_nonlinearCost_ge`,
  `Cslib.MCSP.FullBinaryLowerBound.gapMCSP_separator_b2_binaryCost_ge`: unconditional `N - 1 - B`
  nonlinear and `(4 / 3) N - (4 / 3) B - 1` full-`B₂` lower bounds for `Gap-MCSP` separators.
* `Cslib.MCSP.FullBinaryLowerBound.mcspSquare_nonlinearCost_ge`,
  `Cslib.MCSP.FullBinaryLowerBound.mcspSquare_multiplicativeComplexity_ge`,
  `Cslib.MCSP.FullBinaryLowerBound.mcspSquare_b2_binaryCost_ge`,
  `Cslib.MCSP.FullBinaryLowerBound.mcspSquare_b2_size_ge`: specializations to `mcspSquare m`.
* `Cslib.MCSP.FullBinaryLowerBound.two_mul_le_nonlinearCost_add_xorRequestRank_of_sparse_corners`:
  the original two-corner inequality with the number of `XOR`/`XNOR` gates replaced by the rank
  over any division ring `F` of their active wire-value request vectors (`xorRequestRank_le_cost`).
  This refinement is original to this library.
-/

public section

namespace Cslib.MCSP.FullBinaryLowerBound

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP.Restrictions Cslib.BitString Finset

universe u

section FourierNonlinear

private theorem expect_signVal_eq {n : ℕ} (f : BitString n → Bool) :
    Finset.univ.expect (fun x => signVal (f x)) =
      ((2 ^ n : ℝ) - 2 * ((acceptingTables f).card : ℝ)) / (2 : ℝ) ^ n := by
  rw [Finset.expect_eq_sum_div_card]
  have hsplit : ∑ x : BitString n, signVal (f x) =
      ∑ x : BitString n, ((1 : ℝ) - 2 * if f x then 1 else 0) :=
    sum_congr rfl fun x _ => by cases f x <;> norm_num [signVal]
  have hf : Finset.univ.filter (fun x => f x = true) = acceptingTables f :=
    Finset.ext fun _ => by simp
  rw [hsplit, sum_sub_distrib, sum_const, ← mul_sum, Finset.sum_boole, hf]
  simp

/-- A nonempty sparse Boolean function on `n` bits with at most `2 ^ B` accepted inputs requires at
least `n - 1 - B` nonaffine gates over any Boolean basis of fan-in at most two. All affine gates
and arbitrary wire reuse are free. -/
theorem le_nonlinearCost_add_one_add_of_sparse
    {σ : Signature.{u}} {n m B : ℕ} (c : Circuit σ n m) (I : Interpretation σ Bool)
    (hArity : ∀ op, σ.Arity op ≤ 2) (j : Fin m) (f : BitString n → Bool)
    (hEval : ∀ x, c.eval I x j = f x)
    (hNonempty : ∃ x, f x = true) (hSparse : (acceptingTables f).card ≤ 2 ^ B) :
    n ≤ c.program.cost (Boolean.nonlinearCost I) + 1 + B := by
  obtain ⟨z, hz⟩ := c.exists_fourierCoeff_signVal_eval_eq_intCast_div_two_pow_nonlinearCost
    I hArity j ∅
  simp only [hEval, fourierCoeff_empty] at hz
  change Finset.univ.expect (fun x => signVal (f x)) = _ at hz
  rw [expect_signVal_eq] at hz
  set k := c.program.cost (Boolean.nonlinearCost I)
  set card := (acceptingTables f).card
  have hmulZ : ((2 ^ n : ℤ) - 2 * card) * 2 ^ k = z * 2 ^ n := by
    have hdiv := (div_eq_div_iff (by positivity : (2 : ℝ) ^ n ≠ 0)
      (by positivity : (2 : ℝ) ^ k ≠ 0)).mp hz
    exact_mod_cast hdiv
  have hdvd : 2 ^ n ∣ card * 2 ^ (k + 1) := by
    refine Int.natCast_dvd_natCast.mp ⟨2 ^ k - z, ?_⟩
    push_cast
    rw [pow_succ, mul_sub, mul_comm (2 ^ n : ℤ) z, ← hmulZ]
    ring
  by_contra hlt
  have h2 : 2 ^ (B + 1) ∣ card := Nat.dvd_of_mul_dvd_mul_right (by positivity) <|
    (pow_add 2 (B + 1) (k + 1) ▸ Nat.pow_dvd_pow 2 (by omega : B + 1 + (k + 1) ≤ n)).trans hdvd
  obtain ⟨x0, hx0⟩ := hNonempty
  have hle :=
    (Nat.le_of_dvd (Finset.card_pos.mpr ⟨x0, mem_acceptingTables.mpr hx0⟩) h2).trans hSparse
  have : 0 < 2 ^ B := by positivity
  rw [pow_succ] at hle
  omega

/-- Over the Zhegalkin basis `{⊕, ∧, 1}`, any nonempty sparse Boolean function on `n` bits with at
most `2 ^ B` accepted inputs has multiplicative complexity at least `n - 1 - B`. -/
theorem le_multiplicativeComplexity_add_one_add_of_sparse {n B : ℕ} (f : BitString n → Bool)
    (hNonempty : ∃ x, f x = true) (hSparse : (acceptingTables f).card ≤ 2 ^ B) :
    n ≤ Zhegalkin.multiplicativeComplexity (single f) + 1 + B := by
  obtain ⟨c, hc, hcost⟩ := Zhegalkin.exists_computes_cost_eq_multiplicativeComplexity (single f)
  have h := le_nonlinearCost_add_one_add_of_sparse c Zhegalkin.interpretation
    (fun op => by cases op <;> decide) 0 f (fun x => congrFun (hc x) 0) hNonempty hSparse
  rwa [Zhegalkin.nonlinearCost_eq_andCost, hcost] at h

end FourierNonlinear

section FullBinaryAccounting

private def selectedPinsFin2 (f : (Fin 2 → Bool) → Bool) (x : Fin 2 → Bool) :
    Finset (Fin 2) :=
  if ∀ y, f y = f x then ∅
  else if ∀ b, f ![x 0, b] = f x then {0}
  else if ∀ a, f ![a, x 1] = f x then {1}
  else Finset.univ

private def selectedPinsB2 :
    (op : (fullSignature 2 Bool).Op) →
      (Fin ((fullSignature 2 Bool).Arity op) → Bool) →
      Finset (Fin ((fullSignature 2 Bool).Arity op))
  | .con _, _ => ∅
  | .fn f, x => selectedPinsFin2 f x

private theorem agrees_of_selectedPinsFin2 (f : (Fin 2 → Bool) → Bool)
    (x y : Fin 2 → Bool) (h : ∀ a ∈ selectedPinsFin2 f x, y a = x a) : f y = f x := by
  dsimp only [selectedPinsFin2] at h
  split_ifs at h with hc h0 h1
  · exact hc y
  · rw [show y = ![x 0, y 1] from funext fun i => by fin_cases i <;> [exact h 0 (by simp); rfl]]
    exact h0 (y 1)
  · rw [show y = ![y 0, x 1] from funext fun i => by fin_cases i <;> [rfl; exact h 1 (by simp)]]
    exact h1 (y 0)
  · exact congrArg f (funext fun a => h a (Finset.mem_univ a))

private theorem agrees_of_selectedPinsB2 (op : (fullSignature 2 Bool).Op)
    (x y : Fin ((fullSignature 2 Bool).Arity op) → Bool)
    (h : ∀ a ∈ selectedPinsB2 op x, y a = x a) :
    fullInterpretation op y = fullInterpretation op x := by
  cases op with
  | con _ => rfl
  | fn f => exact agrees_of_selectedPinsFin2 f x y h

/-- The full-basis certificate chooses the first sufficient singleton when possible. -/
def b2PinSpec :
    CornerCertificates.CornerPinSpec (fullInterpretation (k := 2)) :=
  ⟨selectedPinsB2, agrees_of_selectedPinsB2⟩

/-- A constant operation requests no argument. -/
@[simp] theorem b2PinSpec_selectedPins_con (b : Bool) (x : Fin 0 → Bool) :
    b2PinSpec.selectedPins (.con b) x = ∅ := by
  rfl

/-- A binary operation requests both arguments only if neither alone forces the value. -/
theorem b2PinSpec_selectedPins_fn (f : (Fin 2 → Bool) → Bool) (x : Fin 2 → Bool) :
    b2PinSpec.selectedPins (.fn f) x =
      if ∀ y, f y = f x then (∅ : Finset (Fin 2))
      else if ∀ b, f ![x 0, b] = f x then {0}
      else if ∀ a, f ![a, x 1] = f x then {1}
      else Finset.univ := by
  rfl

private theorem card_argumentStatesFor_union_le {W : Type*} [DecidableEq W]
    (op : (fullSignature 2 Bool).Op) (sources : Fin ((fullSignature 2 Bool).Arity op) → W)
    (x y : Fin ((fullSignature 2 Bool).Arity op) → Bool) :
    (CornerCertificates.argumentStatesFor b2PinSpec op sources x ∪
      CornerCertificates.argumentStatesFor b2PinSpec op sources y).card ≤
      (if fullInterpretation op x = fullInterpretation op y then 1 else 2) +
        Boolean.nonlinearCost fullInterpretation op + 3 * SemiCircuit.xorB2Cost op := by
  cases op with
  | con b => simp [CornerCertificates.argumentStatesFor, b2PinSpec, selectedPinsB2]
  | fn f =>
    dsimp only [fullSignature] at sources x y
    have himg : CornerCertificates.argumentStatesFor b2PinSpec (.fn f) sources x ∪
        CornerCertificates.argumentStatesFor b2PinSpec (.fn f) sources y =
        ((selectedPinsFin2 f x).image (fun a => (a, x a)) ∪
          (selectedPinsFin2 f y).image (fun a => (a, y a))).image
            (fun p => (sources p.1, p.2)) := by
      rw [Finset.image_union, Finset.image_image, Finset.image_image]
      rfl
    rw [himg]
    refine Finset.card_image_le.trans ?_
    have hfin : ∀ b00 b01 b10 b11 x0 x1 y0 y1 : Bool,
        let g : (Fin 2 → Bool) → Bool := fun v =>
          bif v 0 then (bif v 1 then b11 else b10) else (bif v 1 then b01 else b00)
        let u : Fin 2 → Bool := ![x0, x1]
        let w : Fin 2 → Bool := ![y0, y1]
        ((selectedPinsFin2 g u).image (fun a => (a, u a)) ∪
          (selectedPinsFin2 g w).image (fun a => (a, w a))).card ≤
          (if g u = g w then 1 else 2) + Boolean.nonlinearCost fullInterpretation (.fn g) +
            3 * SemiCircuit.xorB2Cost (.fn g) := by
      decide
    have hvec (v : Fin 2 → Bool) : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
    have hf : f = fun v => bif v 0 then (bif v 1 then f ![true, true] else f ![true, false])
        else (bif v 1 then f ![false, true] else f ![false, false]) := funext fun v => by
      rw [hvec v]
      cases v 0 <;> cases v 1 <;> rfl
    rw [hf, hvec x, hvec y]
    exact hfin (f ![false, false]) (f ![false, true]) (f ![true, false]) (f ![true, true])
      (x 0) (x 1) (y 0) (y 1)

/-- Rank over a division ring `F` of the `{0, 1}` incidence vectors of actual two-corner requests
by `XOR` and `XNOR` gates. Coordinates distinguish a wire with value `false` from the same wire
with value `true`. Unrequested gates give zero vectors. -/
@[expose] noncomputable def xorRequestRank (F : Type*) [DivisionRing F] {n g : ℕ}
    (p : Program (fullSignature 2 Bool) n g) (root : Wire n g) : ℕ :=
  let X := univ.filter fun k => SemiCircuit.xorB2Cost (p.lines k).op ≠ 0
  let row (k : Fin g) (a : Wire n g × Bool) : F :=
    if a ∈ CornerCertificates.requestedArgumentsFor b2PinSpec p root k then 1 else 0
  Module.finrank F (Submodule.span F (row '' (X : Set (Fin g))))

/-- Request rank over any division ring never exceeds the number of charged affine binary gates. -/
theorem xorRequestRank_le_cost (F : Type*) [DivisionRing F] {n g : ℕ}
    (p : Program (fullSignature 2 Bool) n g) (root : Wire n g) :
    xorRequestRank F p root ≤ p.cost SemiCircuit.xorB2Cost := by
  classical
  let X := univ.filter fun k => SemiCircuit.xorB2Cost (p.lines k).op ≠ 0
  have hx : X.card ≤ p.cost SemiCircuit.xorB2Cost := by
    rw [p.cost_eq_sum, Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun _ hk => Nat.pos_of_ne_zero (Finset.mem_filter.mp hk).2).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ X))
  dsimp only [xorRequestRank]
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card (R := F) _).trans (Finset.card_image_le.trans hx)

private theorem exists_request_cover (F : Type*) [DivisionRing F] {α : Type*} [DecidableEq α]
    {g : ℕ} (req : Fin g → Finset α) (X : Finset (Fin g)) :
    let row (k : Fin g) (a : α) : F := if a ∈ req k then 1 else 0
    ∃ K : Finset (Fin g),
      K.card ≤ Module.finrank F (Submodule.span F (row '' (X : Set (Fin g)))) ∧
      ∀ k ∈ X, req k ⊆ K.biUnion req := by
  classical
  intro row
  have : Module.Finite F (Submodule.span F (row '' (X : Set (Fin g)))) :=
    Module.Finite.span_of_finite F (X.finite_toSet.image row)
  obtain ⟨v, hv, hspan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq F (row '' (X : Set (Fin g)))
  choose idx hidx using show ∀ i, ∃ k, row k = v i from fun i =>
    let ⟨k, _, hk⟩ := hv i; ⟨k, hk⟩
  refine ⟨univ.image idx, Finset.card_image_le.trans (by simp), fun k hk a ha => ?_⟩
  by_contra hmiss
  have hzero : row k a = 0 := Submodule.span_induction (p := fun w _ => w a = 0)
    (fun _ hi => by
      obtain ⟨i, rfl⟩ := hi
      rw [← hidx i]
      exact ite_eq_right_iff.mpr fun hi => (hmiss
        (Finset.mem_biUnion.mpr ⟨_, mem_image_of_mem idx (mem_univ i), hi⟩)).elim)
    rfl (fun _ _ _ _ hu hw => by simp [hu, hw]) (fun _ _ _ hw => by simp [hw])
    (hspan.symm ▸ Submodule.subset_span (⟨k, hk, rfl⟩ : row k ∈ row '' (X : Set (Fin g))))
  simp [row, ha] at hzero

/-- Charge three units per independent binary affine request vector over a division ring `F`.
Repeated, dependent, or inactive requests need no additional credit in this sparse two-corner
inequality. -/
theorem two_mul_le_nonlinearCost_add_xorRequestRank_of_sparse_corners
    (F : Type*) [DivisionRing F] {n g B : ℕ} {f : BitString n → Bool}
    (p : Program (fullSignature 2 Bool) n g) (root : Wire n g)
    (hEval : ∀ x, p.trace fullInterpretation x root = f x)
    (hZero : f (fun _ => false) = true) (hOne : f (fun _ => true) = true)
    (hSparse : (acceptingTables f).card ≤ 2 ^ B) :
    2 * n ≤ p.cost (Boolean.nonlinearCost fullInterpretation) +
      3 * xorRequestRank F p root + 1 + 2 * B := by
  have hFalse := CornerCertificates.le_card_cornerInputsFor_add_of_sparse b2PinSpec p root
    hEval hSparse false hZero
  have hTrue := CornerCertificates.le_card_cornerInputsFor_add_of_sparse b2PinSpec p root
    hEval hSparse true hOne
  let X := univ.filter fun k => SemiCircuit.xorB2Cost (p.lines k).op ≠ 0
  obtain ⟨K, hK, hcover⟩ := exists_request_cover F
    (CornerCertificates.requestedArgumentsFor b2PinSpec p root) X
  let S := K ∪ (univ \ X)
  have hInputs := CornerCertificates.card_cornerInputsFor_le_of_cover b2PinSpec p root
    (fun op => Boolean.nonlinearCost fullInterpretation op + 3 * SemiCircuit.xorB2Cost op) S
    (fun k _ => by
      simpa only [CornerCertificates.cornerArgumentsFor, CornerCertificates.cornerValueFor_gate,
        Nat.add_assoc] using card_argumentStatesFor_union_le (p.lines k).op (p.lines k).wires
        (fun a => CornerCertificates.cornerValueFor fullInterpretation p false
          ((p.lines k).wires a))
        (fun a => CornerCertificates.cornerValueFor fullInterpretation p true
          ((p.lines k).wires a)))
    (fun k hk =>
      (hcover k (Classical.byContradiction fun h =>
        hk (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, h⟩))))
        |>.trans (Finset.biUnion_subset_biUnion_of_subset_left _ subset_union_left))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hInputs
  have hnl : (∑ k ∈ S, Boolean.nonlinearCost fullInterpretation (p.lines k).op) ≤
      p.cost (Boolean.nonlinearCost fullInterpretation) :=
    (Finset.sum_le_sum_of_subset (subset_univ S)).trans_eq (p.cost_eq_sum _).symm
  have hxor : (∑ k ∈ S, SemiCircuit.xorB2Cost (p.lines k).op) ≤ K.card := by
    rw [← Finset.sum_subset subset_union_left fun k hk hK' => by
      simpa [X] using (mem_sdiff.mp ((mem_union.mp hk).resolve_left hK')).2]
    exact (Finset.sum_le_sum fun _ _ =>
      (Nat.sub_le _ _).trans (SemiCircuit.binaryB2Cost_le_one _)).trans_eq (by simp)
  change K.card ≤ xorRequestRank F p root at hK
  omega

/-- Every circuit over the full binary basis `B₂` computing a sparse `n`-bit function that accepts
both constant inputs requires at least `(4 / 3) n - (4 / 3) B - 1` genuinely binary `B₂` gates
(`SemiCircuit.binaryB2Cost`: constants and unary operations/negations are free). -/
theorem four_mul_le_three_mul_binaryB2Cost_of_sparse_corners {n B : ℕ} {f : BitString n → Bool}
    (C : Circuit (fullSignature 2 Bool) n 1) (hC : C.Computes fullInterpretation (single f))
    (hZero : f (fun _ => false) = true) (hOne : f (fun _ => true) = true)
    (hSparse : (acceptingTables f).card ≤ 2 ^ B) :
    4 * n ≤ 3 * C.program.cost SemiCircuit.binaryB2Cost + 3 + 4 * B := by
  have hnl := le_nonlinearCost_add_one_add_of_sparse C fullInterpretation
    (fun op => by cases op <;> simp [fullSignature]) 0 f (fun x => congrFun (hC x) 0)
    ⟨fun _ => false, hZero⟩ hSparse
  have h2 := two_mul_le_nonlinearCost_add_xorRequestRank_of_sparse_corners ℚ
    C.program (C.outputs 0) (fun x => congrFun (hC x) 0) hZero hOne hSparse
  have hrank := xorRequestRank_le_cost ℚ C.program (C.outputs 0)
  have hsum := SemiCircuit.program_cost_nonlinear_add_xor C.program
  omega

/-- Every circuit over the full binary basis `B₂` computing a sparse `n`-bit function that accepts
both constant inputs has total size at least `(4 / 3) n - (4 / 3) B - 1`. -/
theorem four_mul_le_three_mul_size_of_sparse_corners {n B : ℕ} {f : BitString n → Bool}
    (C : Circuit (fullSignature 2 Bool) n 1) (hC : C.Computes fullInterpretation (single f))
    (hZero : f (fun _ => false) = true) (hOne : f (fun _ => true) = true)
    (hSparse : (acceptingTables f).card ≤ 2 ^ B) :
    4 * n ≤ 3 * C.size + 3 + 4 * B :=
  (four_mul_le_three_mul_binaryB2Cost_of_sparse_corners C hC hZero hOne hSparse).trans
    (by have := SemiCircuit.cost_binaryB2Cost_le_size C; omega)

private example (F : Type*) [DivisionRing F] :
    ∃ (p : Program (fullSignature 2 Bool) 2 3) (f : BitString 2 → Bool),
      (∀ x, p.trace fullInterpretation x (.gate 2) = f x) ∧
      f (fun _ => false) = true ∧ f (fun _ => true) = true ∧
      (acceptingTables f).card ≤ 2 ^ 1 ∧
      (∀ k : Fin 2, (CornerCertificates.requestedArgumentsFor b2PinSpec p (.gate 2)
        ⟨k, by omega⟩).Nonempty) ∧
      xorRequestRank F p (.gate 2) < p.cost SemiCircuit.xorB2Cost := by
  let xnorOp : (fullSignature 2 Bool).Op := .fn fun v => v 0 == v 1
  let andOp : (fullSignature 2 Bool).Op := .fn fun v => v 0 && v 1
  let p : Program (fullSignature 2 Bool) 2 3 :=
    ((Program.empty.gate ⟨xnorOp, ![.input 0, .input 1]⟩).gate
      ⟨xnorOp, ![.input 0, .input 1]⟩).gate ⟨andOp, ![.gate 0, .gate 1]⟩
  let f : BitString 2 → Bool := fun x => x 0 == x 1
  have hxnor : SemiCircuit.xorB2Cost xnorOp = 1 := by
    simp [SemiCircuit.xorB2Cost, Boolean.nonlinearCost,
      show IsAffine (fullInterpretation (k := 2) xnorOp) by decide,
      show SemiCircuit.binaryB2Cost xnorOp = 1 by decide]
  have hand : SemiCircuit.xorB2Cost andOp = 0 := by
    simp [SemiCircuit.xorB2Cost, Boolean.nonlinearCost,
      show ¬ IsAffine (fullInterpretation (k := 2) andOp) by decide,
      show SemiCircuit.binaryB2Cost andOp = 1 by decide]
  have hPinMem {g : (Fin 2 → Bool) → Bool} {v : Fin 2 → Bool}
      (h0 : g ![v 0, !v 1] ≠ g v) (h1 : g ![!v 0, v 1] ≠ g v) (a : Fin 2) :
      a ∈ b2PinSpec.selectedPins (.fn g) v := by
    rw [b2PinSpec_selectedPins_fn]
    split_ifs with hc ha hb <;>
      first | exact absurd (hc _) h0 | exact absurd (ha _) h0 | exact absurd (hb _) h1 |
        exact mem_univ a
  have hN2 : CornerCertificates.NeededFor b2PinSpec p (.gate 2) (.gate 2, true) := .output
  have hN0 : CornerCertificates.NeededFor b2PinSpec p (.gate 2) (.gate 0, true) :=
    .argument (k := 2) (b := false) hN2 (hPinMem (by decide) (by decide) (0 : Fin 2))
  have hN1 : CornerCertificates.NeededFor b2PinSpec p (.gate 2) (.gate 1, true) :=
    .argument (k := 2) (b := false) hN2 (hPinMem (by decide) (by decide) (1 : Fin 2))
  have hEq : CornerCertificates.requestedArgumentsFor b2PinSpec p (.gate 2) 1 =
      CornerCertificates.requestedArgumentsFor b2PinSpec p (.gate 2) 0 := by
    dsimp only [CornerCertificates.requestedArgumentsFor]
    congr 1 <;> exact (ite_eq_left (show _ from hN1)).trans (ite_eq_left (show _ from hN0)).symm
  refine ⟨p, f, fun x => ?_, rfl, rfl, ?_, fun k => ?_, ?_⟩
  · rw [show x = ![x 0, x 1] from funext fun i => by fin_cases i <;> rfl]
    cases x 0 <;> cases x 1 <;> rfl
  · refine (Finset.card_le_card (t := {fun _ => false, fun _ => true}) fun x hx => ?_).trans
      Finset.card_le_two
    have h01 : x 0 = x 1 := beq_iff_eq.mp (mem_acceptingTables.mp hx)
    cases h0 : x 0 <;> simp [funext_iff, Fin.forall_fin_two, h0, ← h01]
  · have hmem0 : (Wire.input 0, false) ∈
        CornerCertificates.requestedArgumentsFor b2PinSpec p (.gate 2) 0 :=
      mem_union_left _ (by
        split_ifs with h
        · exact Finset.mem_image.mpr ⟨(0 : Fin 2), hPinMem (by decide) (by decide) (0 : Fin 2), rfl⟩
        · exact absurd hN0 h)
    fin_cases k
    · exact ⟨_, hmem0⟩
    · exact ⟨_, (show CornerCertificates.requestedArgumentsFor b2PinSpec p (.gate 2) ⟨1, by omega⟩ =
        CornerCertificates.requestedArgumentsFor b2PinSpec p (.gate 2) 0 from hEq) ▸ hmem0⟩
  · classical
    let row (k : Fin 3) (a : Wire 2 3 × Bool) : F :=
      if a ∈ CornerCertificates.requestedArgumentsFor b2PinSpec p (.gate 2) k then 1 else 0
    have hle : xorRequestRank F p (.gate 2) ≤ 1 := by
      refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans
        ((finrank_span_finset_le_card (R := F) {row 0}).trans (by simp))
      rintro _ ⟨k, hk, rfl⟩
      fin_cases k
      · exact Submodule.subset_span (by simp [row])
      · exact (funext fun _ => by simp only [row, hEq] : row 1 = row 0) ▸
          Submodule.subset_span (by simp [row])
      · exact absurd hand (mem_filter.mp hk).2
    exact Nat.lt_of_le_of_lt hle (by simp [p, hxnor, hand])

end FullBinaryAccounting

section MCSP

/-- **Unconditional `N - B - 1` nonlinear-gate bound for `Gap-MCSP` separators**: over any
fan-in-≤2 Boolean basis (including full `B₂`), every circuit separating `Gap-MCSP[s₁, s₂]` at
input arity `m` with `1 ≤ s₁ m` has at least `2 ^ m - 1 - computableFunctionsLogBound m (s₂ m)`
nonaffine gates. Affine gates and wire reuse are free. -/
theorem gapMCSP_separator_nonlinearCost_ge {σ : Signature.{u}} {k : ℕ}
    {s₁ s₂ : ℕ → ℕ} {m : ℕ} (hs₁ : 1 ≤ s₁ m)
    (F : BitString (2 ^ m) → Bool)
    (hYes : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.yesSet s₁ → F T = true)
    (hNo : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.noSet s₂ → F T = false)
    (C : Circuit σ (2 ^ m) k) (I : Interpretation σ Bool) (hArity : ∀ op, σ.Arity op ≤ 2)
    (j : Fin k) (hEval : ∀ x, C.eval I x j = F x) :
    2 ^ m ≤ C.program.cost (Boolean.nonlinearCost I) + 1 +
      computableFunctionsLogBound m (s₂ m) :=
  le_nonlinearCost_add_one_add_of_sparse C I hArity j F hEval
    ⟨fun _ => false, accepts_const_of_accepts_yesSet hs₁ hYes false⟩
    (card_accepting_le_of_rejects_noSet hNo)

/-- **Unconditional `(4 / 3) N - (4 / 3) B - 1` full-`B₂` binary-gate bound for `Gap-MCSP`
separators**: over `fullSignature 2 Bool`, any circuit separating `Gap-MCSP[s₁, s₂]` at arity `m`
with `1 ≤ s₁ m` requires at least `(4 * 2 ^ m - 3 - 4 * B) / 3` genuinely binary `B₂` gates. -/
theorem gapMCSP_separator_b2_binaryCost_ge {s₁ s₂ : ℕ → ℕ} {m : ℕ} (hs₁ : 1 ≤ s₁ m)
    (F : BitString (2 ^ m) → Bool)
    (hYes : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.yesSet s₁ → F T = true)
    (hNo : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.noSet s₂ → F T = false)
    (C : Circuit (fullSignature 2 Bool) (2 ^ m) 1)
    (hC : C.Computes fullInterpretation (single F)) :
    4 * 2 ^ m ≤ 3 * C.program.cost SemiCircuit.binaryB2Cost + 3 +
      4 * computableFunctionsLogBound m (s₂ m) :=
  four_mul_le_three_mul_binaryB2Cost_of_sparse_corners C hC
    (accepts_const_of_accepts_yesSet hs₁ hYes false)
    (accepts_const_of_accepts_yesSet hs₁ hYes true)
    (card_accepting_le_of_rejects_noSet hNo)

/-- **Unconditional `N - 1 - B(m)` nonlinear-gate bound for `mcspSquare m`** over any Boolean
basis of fan-in at most two. -/
theorem mcspSquare_nonlinearCost_ge {σ : Signature.{u}} {k : ℕ} {m : ℕ} (hm : 1 ≤ m)
    (C : Circuit σ (2 ^ m) k) (I : Interpretation σ Bool) (hArity : ∀ op, σ.Arity op ≤ 2)
    (j : Fin k) (hEval : ∀ x, C.eval I x j = mcspSquare m x) :
    2 ^ m ≤ C.program.cost (Boolean.nonlinearCost I) + 1 + descriptionBitBound m :=
  le_nonlinearCost_add_one_add_of_sparse C I hArity j (mcspSquare m) hEval
    ⟨fun _ => false, mcspSquare_constant_table m hm false⟩ (card_accepting_mcspSquare_le m)

/-- **Unconditional `N - 1 - B(m)` multiplicative-complexity bound for `mcspSquare m`** over the
Zhegalkin basis `{⊕, ∧, 1}`. -/
theorem mcspSquare_multiplicativeComplexity_ge {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m ≤ Zhegalkin.multiplicativeComplexity (single (mcspSquare m)) + 1 +
      descriptionBitBound m :=
  le_multiplicativeComplexity_add_one_add_of_sparse (mcspSquare m)
    ⟨fun _ => false, mcspSquare_constant_table m hm false⟩ (card_accepting_mcspSquare_le m)

/-- **Unconditional `(4 / 3) N - (4 / 3) B(m) - 1` full-`B₂` binary-gate bound for
`mcspSquare m`**, with constants and unary operations free. -/
theorem mcspSquare_b2_binaryCost_ge {m : ℕ} (hm : 1 ≤ m)
    (C : Circuit (fullSignature 2 Bool) (2 ^ m) 1)
    (hC : C.Computes fullInterpretation (single (mcspSquare m))) :
    4 * 2 ^ m ≤ 3 * C.program.cost SemiCircuit.binaryB2Cost + 3 + 4 * descriptionBitBound m :=
  four_mul_le_three_mul_binaryB2Cost_of_sparse_corners C hC
    (mcspSquare_constant_table m hm false) (mcspSquare_constant_table m hm true)
    (card_accepting_mcspSquare_le m)

/-- **Unconditional `(4 / 3) N - (4 / 3) B(m) - 1` full-`B₂` total-size bound for `mcspSquare m`**.
-/
theorem mcspSquare_b2_size_ge {m : ℕ} (hm : 1 ≤ m)
    (C : Circuit (fullSignature 2 Bool) (2 ^ m) 1)
    (hC : C.Computes fullInterpretation (single (mcspSquare m))) :
    4 * 2 ^ m ≤ 3 * C.size + 3 + 4 * descriptionBitBound m :=
  four_mul_le_three_mul_size_of_sparse_corners C hC
    (mcspSquare_constant_table m hm false) (mcspSquare_constant_table m hm true)
    (card_accepting_mcspSquare_le m)

end MCSP

end Cslib.MCSP.FullBinaryLowerBound
