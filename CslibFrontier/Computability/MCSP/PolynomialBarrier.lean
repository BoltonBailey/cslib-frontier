/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.MCSP.CommunicationCut
public import CslibFrontier.Computability.MCSP.Restrictions
public import CslibFrontier.Foundations.Data.BitString.Affine
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Foundations.Data.Code.ReedMuller
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.Data.BitString.Sign.CharTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-degree Reed–Muller test and linear-size circuits

The computable Reed–Muller degree test `isDeg d m` and its linear-size De Morgan circuit/formula
constructions are original to this formalization, while [KabanetsCai2000] and
[OliveiraPichSanthanam2019] are cited for MCSP/GapMCSP and [Reed1954] and [Muller1954] for
Reed–Muller polynomial spaces over `𝔽₂`.

We define the computable `𝔽₂`-algebraic-degree-`≤ d` test `isDegFn d m` (and its `2 ^ m`-bit
truth-table form `isDeg d m`) and prove that for fixed `d`:
1. Via `Cslib.BitString.bitEquiv`, `isDegFn d m f = true` holds if and only if the `ZMod 2`
   evaluation table of `f` belongs to `Cslib.Code.reedMuller (ZMod 2) m d`
   (`isDegFn_eq_true_iff_mem_reedMuller`, `isDeg_eq_true_iff_mem_reedMuller`);
2. `isDegFn d m` is closed under XOR, complement, and degree addition under AND, and accepts every
   constant, linear (`a ⬝ᵥ z`), and rank-1 quadratic function (`isDegFn_two_rankOneQuad`);
3. `isDeg d m` is invariant under every invertible `𝔽₂`-affine bijection
   `e : BitString m ≃ BitString m` with `IsAffine e` (`isDeg_agl_invariant`), output complement
   (`isDeg_notTable`), and De Morgan truth-table duality (`isDeg_dualTable`);
4. `isDeg d m` accepts `2 ^ rmDim d m` truth tables (`card_accepting_isDeg`); at `d = 2`
   this obeys `(acceptingTables (isDeg 2 m)).card ≤ 2 ^ descriptionBitBound m`
   (`card_accepting_isDeg2_le_mcspBound`), whereas for `3 ≤ d` and `1024 ≤ m` it strictly
   exceeds `2 ^ descriptionBitBound m` (`mcspBound_lt_card_accepting_isDeg`);
5. `isDeg d m` has De Morgan circuits of size linear in `2 ^ m` (`complexity_isDeg_le`:
   `≤ (4 * d + 2) * 2 ^ m + d * (m + 1) ^ d`, hence `≤ 10 * 2 ^ m + m ^ 2` at `d = 2`;
   and uniformly `< (4 * d + 3) * 2 ^ m` by `complexity_isDeg_lt_mul`) and
   De Morgan formulas of leaf size linear in `2 ^ m` (`formulaSize_isDeg_le`:
   `≤ 2 * 4 ^ d * 2 ^ m`, hence `≤ 32 * 2 ^ m` at `d = 2`).

We also exhibit explicit point (`pointFn` for `d < m` and `3 ≤ m`) and 9-bit prefix
(`CommunicationCut.probe`) witnesses accepted by `mcspSquare` and rejected by `isDeg d`, as well as
the cubic witness `monomial3` rejected by `isDeg 2` (`isDeg_monomial3_false`).

## Main definitions

* `Cslib.MCSP.PolynomialBarrier.isDegFn`, `Cslib.MCSP.PolynomialBarrier.isDeg`: computable
  `𝔽₂`-degree-`≤ d` test on `BooleanFunction m` and `2 ^ m`-bit truth tables.
* `Cslib.MCSP.PolynomialBarrier.rmDim`: Reed–Muller `𝔽₂`-dimension `∑ j ≤ d, m.choose j`.
* `Cslib.MCSP.PolynomialBarrier.pointFn`: explicit separation witness against fixed-degree tests.
* `Cslib.MCSP.PolynomialBarrier.monomial3`: cubic witness rejected by `isDeg 2`.

## Main results

* `Cslib.MCSP.PolynomialBarrier.isDegFn_eq_true_iff_mem_reedMuller`,
  `Cslib.MCSP.PolynomialBarrier.isDeg_eq_true_iff_mem_reedMuller`: equivalence between the
  computable cofactor test and `Cslib.Code.reedMuller (ZMod 2) m d`.
* `Cslib.MCSP.PolynomialBarrier.isDegFn_two_rankOneQuad`: rank-1 quadratic functions have degree
  at most `2`.
* `Cslib.MCSP.PolynomialBarrier.isDeg_agl_invariant`,
  `Cslib.MCSP.PolynomialBarrier.isDeg_dualTable`: invariance under `AGL(m, 𝔽₂)` and De Morgan
  truth-table duality.
* `Cslib.MCSP.PolynomialBarrier.card_accepting_isDeg`,
  `Cslib.MCSP.PolynomialBarrier.card_accepting_isDeg2_le_mcspBound`,
  `Cslib.MCSP.PolynomialBarrier.mcspBound_lt_card_accepting_isDeg`: exact count `2 ^ rmDim d m`,
  MCSP sparsity bound at degree `2`, and failure of that bound for `3 ≤ d` and `1024 ≤ m`.
* `Cslib.MCSP.PolynomialBarrier.complexity_isDeg_le`,
  `Cslib.MCSP.PolynomialBarrier.complexity_isDeg2_le`,
  `Cslib.MCSP.PolynomialBarrier.complexity_isDeg_lt_mul`,
  `Cslib.MCSP.PolynomialBarrier.formulaSize_isDeg_le`: linear De Morgan circuit and formula size
  upper bounds for `isDeg d m`.
* `Cslib.MCSP.PolynomialBarrier.mcspSquare_ne_isDeg_of_pointFn`,
  `Cslib.MCSP.PolynomialBarrier.isDeg_prefix_probe_sep_32`: explicit separations against
  `mcspSquare`.
* `Cslib.MCSP.PolynomialBarrier.isDeg_monomial3_false`: `isDeg 2 m` rejects `monomial3 m hm`.

## References

* [I. S. Reed, *A class of multiple-error-correcting codes and the decoding scheme*][Reed1954]
* [D. E. Muller, *Application of Boolean algebra to switching circuit design and to error
  detection*][Muller1954]
* [V. Kabanets, J.-Y. Cai, *Circuit minimization problem*][KabanetsCai2000]
* [I. C. Oliveira, J. Pich, R. Santhanam, *Hardness magnification near state-of-the-art lower
  bounds*][OliveiraPichSanthanam2019]
-/

public section

namespace Cslib.MCSP.PolynomialBarrier

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.CommunicationCut
open scoped Finset

/-! ### Recursive `𝔽₂`-degree-`≤ d` test and algebraic closure -/

/-- Recursive `𝔽₂`-algebraic-degree-`≤ d` test for a Boolean function `f : BitString m → Bool`. -/
@[expose] def isDegFn : (d m : ℕ) → BooleanFunction m → Bool
  | 0, _, f => decide (∀ z, f z = f 0)
  | _ + 1, 0, _ => true
  | d + 1, m + 1, f =>
      isDegFn (d + 1) m (fun y => f (Fin.cons false y)) &&
      isDegFn d m (fun y => f (Fin.cons false y) ^^ f (Fin.cons true y))

/-- Truth-table formulation of the `𝔽₂`-degree-`≤ d` test on `2 ^ m`-bit strings. -/
@[expose] def isDeg (d m : ℕ) : BooleanFunction (2 ^ m) :=
  fun T => isDegFn d m ((MCSP.truthTable m).symm T)

/-- Evaluating `isDeg d m` on `MCSP.truthTable m f` recovers `isDegFn d m f`. -/
@[simp] theorem isDeg_truthTable (d m : ℕ) (f : BooleanFunction m) :
    isDeg d m (MCSP.truthTable m f) = isDegFn d m f := by
  simp [isDeg]

private def degreeValues {m : ℕ} (f : BooleanFunction m) : BitString m → ZMod 2 :=
  fun x => bitVal (ZMod 2) (f x)

private theorem monomial_cons {m : ℕ} (S : Finset (Fin (m + 1))) :
    let T := Finset.univ.filter fun i : Fin m => i.succ ∈ S
    (#T + (if 0 ∈ S then 1 else 0) = #S) ∧
      ∀ b y, monomial (ZMod 2) S (Fin.cons b y) =
        (if 0 ∈ S then bitVal (ZMod 2) b else 1) * monomial (ZMod 2) T y := by
  intro T
  have hmap : T.map (Fin.succEmb m) = S.erase 0 := by
    ext i
    exact Fin.cases (by simp) (fun j => by simp [T]) i
  have hcard : #T = #(S.erase 0) := by simpa using congrArg Finset.card hmap
  have hm (b y) : monomial (ZMod 2) (S.erase 0) (Fin.cons b y) = monomial (ZMod 2) T y := by
    rw [← hmap]
    simp [monomial, Finset.prod_map]
  by_cases h : (0 : Fin (m + 1)) ∈ S
  · refine ⟨by rw [hcard, ite_eq_left h, Finset.card_erase_add_one h], fun b y => ?_⟩
    rw [ite_eq_left h, ← hm b y, monomial, ← Finset.mul_prod_erase S _ h, Fin.cons_zero, monomial]
  · refine ⟨by rw [hcard, ite_eq_right h, Nat.add_zero, Finset.erase_eq_of_notMem h],
      fun b y => by simpa [h, Finset.erase_eq_of_notMem h] using hm b y⟩

private theorem lowDegree_tail {m d : ℕ} {u : BitString m → ZMod 2}
    (hu : u ∈ lowDegree (ZMod 2) (Fin m) d) :
    (fun x : BitString (m + 1) => u (Fin.tail x)) ∈ lowDegree (ZMod 2) (Fin (m + 1)) d := by
  refine (Submodule.span_le.2 ?_ : lowDegree (ZMod 2) (Fin m) d ≤
    (lowDegree (ZMod 2) (Fin (m + 1)) d).comap
      (LinearMap.funLeft (ZMod 2) (ZMod 2) Fin.tail)) hu
  rintro _ ⟨S, hS, rfl⟩
  change (fun x : BitString (m + 1) => monomial (ZMod 2) S (Fin.tail x)) ∈
    lowDegree (ZMod 2) (Fin (m + 1)) d
  convert monomial_mem_lowDegree (R := ZMod 2) (S := S.map (Fin.succEmb m))
    (by simpa using hS) using 1
  funext x
  simp [monomial, Finset.prod_map, Fin.tail]

private theorem lowDegree_cons_iff {m d : ℕ} {f : BitString (m + 1) → ZMod 2} :
    f ∈ lowDegree (ZMod 2) (Fin (m + 1)) (d + 1) ↔
      (fun x => f (Fin.cons false x)) ∈ lowDegree (ZMod 2) (Fin m) (d + 1) ∧
      (fun x => f (Fin.cons false x) + f (Fin.cons true x)) ∈ lowDegree (ZMod 2) (Fin m) d := by
  constructor
  · refine fun hf => (Submodule.span_le.2 ?_ : lowDegree (ZMod 2) (Fin (m + 1)) (d + 1) ≤
      (lowDegree (ZMod 2) (Fin m) (d + 1)).comap (LinearMap.funLeft _ _ (Fin.cons false)) ⊓
      (lowDegree (ZMod 2) (Fin m) d).comap
        (LinearMap.funLeft _ _ (Fin.cons false) + LinearMap.funLeft _ _ (Fin.cons true))) hf
    rintro _ ⟨S, hS, rfl⟩
    change #S ≤ d + 1 at hS
    obtain ⟨hc, he⟩ := monomial_cons S
    change (fun x => monomial (ZMod 2) S (Fin.cons false x)) ∈ lowDegree (ZMod 2) (Fin m) (d + 1) ∧
      (fun x => monomial (ZMod 2) S (Fin.cons false x) + monomial (ZMod 2) S (Fin.cons true x)) ∈
        lowDegree (ZMod 2) (Fin m) d
    by_cases h : (0 : Fin (m + 1)) ∈ S
    · simp only [h, ite_true] at hc he
      simp only [he, bitVal_false, bitVal_true, zero_mul, one_mul, zero_add]
      exact ⟨Submodule.zero_mem _, monomial_mem_lowDegree (by omega)⟩
    · simp only [h, ite_false, Nat.add_zero] at hc he
      simp only [he, one_mul, CharTwo.add_self_eq_zero]
      exact ⟨monomial_mem_lowDegree (by omega), Submodule.zero_mem _⟩
  · rintro ⟨h0, h1⟩
    convert Submodule.add_mem _ (lowDegree_tail h0) (Nat.add_comm 1 d ▸
      mul_mem_lowDegree (bitVal_mem_lowDegree (R := ZMod 2) (0 : Fin (m + 1)))
        (lowDegree_tail h1)) using 1
    funext x
    rw [← Fin.cons_self_tail x]
    cases x 0 <;> simp [Fin.tail_cons, ← add_assoc, CharTwo.add_self_eq_zero]

private theorem lowDegree_zero_iff {m : ℕ} {f : BitString m → ZMod 2} :
    f ∈ lowDegree (ZMod 2) (Fin m) 0 ↔ ∀ x, f x = f 0 := by
  refine ⟨fun h => ?_, fun h => (funext h : f = fun _ => f 0) ▸ const_mem_lowDegree _ _⟩
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)]
  | zero => simp
  | add _ _ _ _ hg hh => simp [hg, hh]
  | smul _ _ _ hg => simp [hg]

private theorem isDegFn_eq_true_iff_mem_lowDegree {d m : ℕ} {f : BooleanFunction m} :
    isDegFn d m f = true ↔ degreeValues f ∈ lowDegree (ZMod 2) (Fin m) d := by
  induction m generalizing d with
  | zero =>
    have h : degreeValues f ∈ lowDegree (ZMod 2) (Fin 0) d :=
      (funext fun x => congrArg (degreeValues f) (Subsingleton.elim x 0) :
        degreeValues f = fun _ => degreeValues f 0) ▸ const_mem_lowDegree _ _
    cases d <;> simp [isDegFn, h]
  | succ m ih =>
    cases d with
    | zero => simp [isDegFn, lowDegree_zero_iff, degreeValues, bitVal_zmod_two_injective.eq_iff]
    | succ d =>
      simp only [isDegFn, Bool.and_eq_true, ih, lowDegree_cons_iff]
      rw [show degreeValues (fun y => f (Fin.cons false y) ^^ f (Fin.cons true y)) =
          fun y => degreeValues f (Fin.cons false y) + degreeValues f (Fin.cons true y) from
        funext fun _ => bitVal_xor_of_char_two _ _]
      rfl

private theorem degreePoly_eval {m : ℕ} (P : MvPolynomial (Fin m) (ZMod 2)) (x : BitString m) :
    MvPolynomial.aeval (fun (i : Fin m) (y : BitString m) => bitVal (ZMod 2) (y i)) P x =
      MvPolynomial.eval (bitEquiv.symm ∘ x) P := by
  change (Pi.evalAlgHom (ZMod 2) (fun _ : BitString m => ZMod 2) x)
    (MvPolynomial.aeval _ P) = _
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def]
  simp [Function.comp_def, bitEquiv_symm_apply, MvPolynomial.eval₂_id]

/-- `isDegFn d m f = true` holds exactly when the `ZMod 2` evaluation table of `f` is a
Reed–Muller codeword. -/
theorem isDegFn_eq_true_iff_mem_reedMuller {d m : ℕ} {f : BooleanFunction m} :
    isDegFn d m f = true ↔
      (fun x : Fin m → ZMod 2 => bitEquiv.symm (f (bitEquiv ∘ x))) ∈
        Cslib.Code.reedMuller (ZMod 2) m d := by
  rw [isDegFn_eq_true_iff_mem_lowDegree, lowDegree_eq_map_restrictTotalDegree,
    Submodule.mem_map, Cslib.Code.mem_reedMuller]
  simp only [MvPolynomial.mem_restrictTotalDegree]
  refine exists_congr fun P => and_congr_right fun _ => ⟨fun h => funext fun x => ?_,
    fun h => funext fun x => ?_⟩
  · simpa [degreeValues, Function.comp_def, bitEquiv_symm_apply, degreePoly_eval] using
      congrFun h (bitEquiv ∘ x)
  · change MvPolynomial.aeval (fun (i : Fin m) (y : BitString m) => bitVal (ZMod 2) (y i)) P x =
      degreeValues f x
    rw [degreePoly_eval]
    simpa [degreeValues, Function.comp_def, ← bitEquiv_symm_apply] using
      congrFun h (bitEquiv.symm ∘ x)

/-- `isDeg d m T = true` holds if and only if the `ZMod 2` truth-table function of `T` is a
codeword of `Cslib.Code.reedMuller (ZMod 2) m d`. -/
theorem isDeg_eq_true_iff_mem_reedMuller {d m : ℕ} {T : BitString (2 ^ m)} :
    isDeg d m T = true ↔
      (fun x : Fin m → ZMod 2 => bitEquiv.symm ((MCSP.truthTable m).symm T (bitEquiv ∘ x))) ∈
        Cslib.Code.reedMuller (ZMod 2) m d :=
  isDegFn_eq_true_iff_mem_reedMuller

/-- Degree `≤ 0` means the function is constant. -/
theorem isDegFn_zero_iff {m : ℕ} {f : BooleanFunction m} :
    isDegFn 0 m f = true ↔ ∀ z : BitString m, f z = f 0 := by
  simp [isDegFn]

/-- Every constant function has degree at most `d`. -/
theorem isDegFn_const (d m : ℕ) (c : Bool) :
    isDegFn d m (fun _ => c) = true :=
  isDegFn_eq_true_iff_mem_lowDegree.mpr (const_mem_lowDegree d (bitVal (ZMod 2) c))

/-- Monotonicity of the degree bound `isDegFn d m`. -/
theorem isDegFn_mono {d₁ d₂ m : ℕ} (hd : d₁ ≤ d₂) {f : BooleanFunction m}
    (hf : isDegFn d₁ m f = true) : isDegFn d₂ m f = true :=
  isDegFn_eq_true_iff_mem_lowDegree.mpr
    (lowDegree_mono hd (isDegFn_eq_true_iff_mem_lowDegree.mp hf))

/-- Pointwise XOR preserves the common degree bound. -/
theorem isDegFn_xor {d m : ℕ} {f g : BooleanFunction m}
    (hf : isDegFn d m f = true) (hg : isDegFn d m g = true) :
    isDegFn d m (fun x => f x ^^ g x) = true := by
  apply isDegFn_eq_true_iff_mem_lowDegree.mpr
  convert Submodule.add_mem _ (isDegFn_eq_true_iff_mem_lowDegree.mp hf)
    (isDegFn_eq_true_iff_mem_lowDegree.mp hg) using 1
  funext x
  exact bitVal_xor_of_char_two _ _

/-- Complementing outputs preserves `isDegFn d m`. -/
theorem isDegFn_not (d m : ℕ) (f : BooleanFunction m) :
    isDegFn d m (fun z => !(f z)) = isDegFn d m f := by
  have hInv (g : BooleanFunction m) (hg : isDegFn d m g = true) :
      isDegFn d m (fun z => !(g z)) = true := by
    simpa [Bool.xor_true] using isDegFn_xor hg (isDegFn_const d m true)
  exact Bool.eq_iff_iff.mpr ⟨fun h => by simpa using hInv _ h, hInv f⟩

/-- Pointwise AND adds the degree bounds. -/
theorem isDegFn_and {d₁ d₂ m : ℕ} {f g : BooleanFunction m}
    (hf : isDegFn d₁ m f = true) (hg : isDegFn d₂ m g = true) :
    isDegFn (d₁ + d₂) m (fun z => f z && g z) = true := by
  apply isDegFn_eq_true_iff_mem_lowDegree.mpr
  convert mul_mem_lowDegree (isDegFn_eq_true_iff_mem_lowDegree.mp hf)
    (isDegFn_eq_true_iff_mem_lowDegree.mp hg) using 1
  funext x
  simp only [degreeValues, Pi.mul_apply]
  cases f x <;> cases g x <;> rfl

/-- Every coordinate projection has degree at most `1`. -/
theorem isDegFn_one_coord (m : ℕ) (i : Fin m) :
    isDegFn 1 m (fun z => z i) = true :=
  isDegFn_eq_true_iff_mem_lowDegree.mpr (bitVal_mem_lowDegree i)

/-- Sums of coordinate subsets over `𝔽₂` have degree at most `1`. -/
private theorem isDegFn_one_add_sum (m : ℕ) (c : Bool) (T : Finset (Fin m)) :
    isDegFn 1 m (fun z => c + ∑ j ∈ T, z j) = true := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isDegFn_const 1 m c
  | @insert j S hj ih =>
    convert isDegFn_xor (isDegFn_one_coord m j) ih using 2
    funext z
    rw [Finset.sum_insert hj, add_left_comm]
    rfl

/-- Every linear inner product `z ↦ a ⬝ᵥ z` has `𝔽₂`-degree at most `1`. -/
theorem isDegFn_one_dot (m : ℕ) (a : BitString m) :
    isDegFn 1 m (fun z => a ⬝ᵥ z) = true := by
  convert isDegFn_one_add_sum m false (Finset.univ.filter fun i => a i = true) using 2
  funext z
  rw [dotProduct, Finset.sum_filter]
  change _ = 0 + _
  rw [zero_add]
  exact Finset.sum_congr rfl fun i _ => by cases a i <;> cases z i <;> rfl

/-- Every rank-1 quadratic function `z ↦ b0 ^^ (a ⬝ᵥ z) ^^ ((c ⬝ᵥ z) && (d ⬝ᵥ z))`
has `𝔽₂`-degree at most `2`. -/
theorem isDegFn_two_rankOneQuad (m : ℕ) (b0 : Bool) (a c d : BitString m) :
    isDegFn 2 m (fun z => b0 ^^ (a ⬝ᵥ z) ^^ ((c ⬝ᵥ z) && (d ⬝ᵥ z))) = true :=
  isDegFn_xor (isDegFn_mono (by decide : 1 ≤ 2)
    (isDegFn_xor (isDegFn_const 1 m b0) (isDegFn_one_dot m a)))
    (isDegFn_and (isDegFn_one_dot m c) (isDegFn_one_dot m d))

/-! ### `AGL(m, 𝔽₂)` and De Morgan duality invariance -/

private theorem isDegFn_one_of_isAffine {m : ℕ} {g : BitString m → Bool} (hg : IsAffine g) :
    isDegFn 1 m g = true := by
  obtain ⟨T, -, hT⟩ := exists_affine_of_add_add (M := Finset.univ)
    (fun _ _ h => congrArg g (funext fun j => h j (Finset.mem_univ j))) hg
  exact (funext hT : g = fun z => g 0 + ∑ j ∈ T, z j) ▸ isDegFn_one_add_sum m (g 0) T

/-- Composition with any `𝔽₂`-affine map (`Cslib.BitString.IsAffine`) preserves `isDegFn d ·`. -/
theorem isDegFn_comp_affine {d m k : ℕ} {f : BooleanFunction k} {Φ : BitString m → BitString k}
    (hf : isDegFn d k f = true) (hΦ : IsAffine Φ) :
    isDegFn d m (fun z => f (Φ z)) = true := by
  rw [isDegFn_eq_true_iff_mem_lowDegree] at hf ⊢
  refine (Submodule.span_le.2 ?_ : lowDegree (ZMod 2) (Fin k) d ≤
    (lowDegree (ZMod 2) (Fin m) d).comap (LinearMap.funLeft (ZMod 2) (ZMod 2) Φ)) hf
  rintro _ ⟨S, hS, rfl⟩
  change (fun z => monomial (ZMod 2) S (Φ z)) ∈ lowDegree (ZMod 2) (Fin m) d
  have hmon : (fun z => monomial (ZMod 2) S (Φ z)) =
      ∏ i ∈ S, degreeValues (fun z => Φ z i) :=
    funext fun _ => by simp [monomial, degreeValues, Finset.prod_apply]
  rw [hmon]
  exact lowDegree_mono (by simpa using hS) <| prod_mem_lowDegree S fun i _ =>
    isDegFn_eq_true_iff_mem_lowDegree.1
      (isDegFn_one_of_isAffine fun x y z => congrFun (hΦ x y z) i)

/-- Full `AGL(m, 𝔽₂)` invariance of `isDeg d m`: every invertible affine bijection on
`BitString m` preserves `isDeg d m`. -/
theorem isDeg_agl_invariant (d m : ℕ) (e : BitString m ≃ BitString m)
    (he : IsAffine e) (T : BitString (2 ^ m)) :
    isDeg d m (fun i => T (BitString.equivFin m (e ((BitString.equivFin m).symm i)))) =
      isDeg d m T := by
  have hes : IsAffine e.symm := fun x y z => e.injective <| by
    rw [e.apply_symm_apply, he, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
  have hFn : (MCSP.truthTable m).symm
      (fun i => T (BitString.equivFin m (e ((BitString.equivFin m).symm i)))) =
      fun z => (MCSP.truthTable m).symm T (e z) := funext fun _ => by simp [MCSP.truthTable]
  rw [isDeg, isDeg, hFn, Bool.eq_iff_iff]
  refine ⟨fun h => ?_, fun h => isDegFn_comp_affine h he⟩
  have hInv := isDegFn_comp_affine h hes
  simpa only [Equiv.apply_symm_apply] using hInv

/-- Complementing truth-table outputs preserves `isDeg d m`. -/
theorem isDeg_notTable (d m : ℕ) (T : BitString (2 ^ m)) :
    isDeg d m (fun i => !(T i)) = isDeg d m T := by
  rw [isDeg, isDeg, show (MCSP.truthTable m).symm (fun i => !(T i)) =
      fun z => !((MCSP.truthTable m).symm T z) from funext fun _ => by simp [MCSP.truthTable]]
  exact isDegFn_not d m _

/-- Exact invariance of `isDeg d m` under De Morgan truth-table duality. -/
theorem isDeg_dualTable (d m : ℕ) (T : BitString (2 ^ m)) :
    isDeg d m (fun i => !(T (BitString.equivFin m (fun k => !((BitString.equivFin m).symm i k))))) =
      isDeg d m T := by
  rw [isDeg_notTable]
  exact isDeg_agl_invariant d m
    (Function.Involutive.toPerm (fun x k => !(x k)) fun _ => funext fun _ => Bool.not_not _)
    (fun x y z => funext fun k => by
      dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
      simp only [Pi.add_apply]
      cases x k <;> cases y k <;> cases z k <;> rfl) T

/-! ### Exact accepting-table count and sparsity vs `mcspSquare m` -/

/-- Reed–Muller `𝔽₂`-dimension `∑ j ∈ Finset.range (d + 1), m.choose j`. -/
@[expose] def rmDim : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | d + 1, m + 1 => rmDim (d + 1) m + rmDim d m

/-- `rmDim 0 m = 1`. -/
@[simp] theorem rmDim_zero (m : ℕ) : rmDim 0 m = 1 := by
  cases m <;> rfl

/-- `rmDim (d + 1) 0 = 1`. -/
@[simp] theorem rmDim_succ_zero (d : ℕ) : rmDim (d + 1) 0 = 1 :=
  rfl

/-- Pascal recurrence for `rmDim`. -/
@[simp] theorem rmDim_succ_succ (d m : ℕ) :
    rmDim (d + 1) (m + 1) = rmDim (d + 1) m + rmDim d m :=
  rfl

/-- Binomial-sum identity `rmDim d m = ∑ j ∈ Finset.range (d + 1), m.choose j`. -/
theorem rmDim_eq_sum_choose (d m : ℕ) :
    rmDim d m = ∑ j ∈ Finset.range (d + 1), m.choose j := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => simp
    | succ d => simp [Finset.sum_range_succ']
  | succ m ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [rmDim_succ_succ, ih (d + 1), ih d,
        Finset.sum_range_succ' (f := fun j => (m + 1).choose j) (n := d + 1),
        Finset.sum_range_succ' (f := fun j => m.choose j) (n := d + 1)]
      simp only [Nat.choose_succ_succ', Finset.sum_add_distrib, Nat.choose_zero_right]
      omega

/-- `rmDim 2 m = 1 + m + m.choose 2`. -/
private theorem rmDim_two (m : ℕ) : rmDim 2 m = 1 + m + m.choose 2 := by
  rw [rmDim_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.add_assoc]

private def splitXorEquiv (m : ℕ) :
    BooleanFunction (m + 1) ≃ BooleanFunction m × BooleanFunction m where
  toFun f := (fun y => f (Fin.cons false y), fun y => f (Fin.cons false y) ^^ f (Fin.cons true y))
  invFun p := fun z => if z 0 then p.1 (Fin.tail z) ^^ p.2 (Fin.tail z) else p.1 (Fin.tail z)
  left_inv f := funext fun z => by
    have hW := Fin.cons_self_tail z
    cases h0 : z 0
    · rw [h0] at hW
      simp [h0, hW]
    · rw [h0] at hW
      simp [h0, hW]
  right_inv p := by
    ext y <;> simp [Fin.cons_zero]

private theorem card_isDegFn (d m : ℕ) :
    (Finset.univ.filter fun f : BooleanFunction m => isDegFn d m f = true).card =
      2 ^ rmDim d m := by
  classical
  induction m generalizing d with
  | zero =>
    have hSet : (Finset.univ.filter fun f : BooleanFunction 0 => isDegFn d 0 f = true) =
        Finset.univ := Finset.filter_true_of_mem fun f _ => by
      cases d
      · exact isDegFn_zero_iff.2 fun z => congrArg f (Subsingleton.elim z 0)
      · rfl
    rw [hSet, Finset.card_univ, Fintype.card_fun, BitString.card, Fintype.card_bool]
    cases d <;> simp [rmDim]
  | succ m ih =>
    cases d with
    | zero =>
      have hEq : (Finset.univ.filter fun f : BooleanFunction (m + 1) =>
          isDegFn 0 (m + 1) f = true) = Finset.univ.image (fun b _ => b) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, isDegFn_zero_iff]
        exact ⟨fun hf => ⟨f 0, funext fun z => (hf z).symm⟩, fun ⟨_, hb⟩ z => by rw [← hb]⟩
      rw [hEq, Finset.card_image_of_injective _ fun _ _ h => congrFun h 0]
      simp
    | succ d =>
      have hMap : (Finset.univ.filter fun f : BooleanFunction (m + 1) =>
          isDegFn (d + 1) (m + 1) f = true).map (splitXorEquiv m).toEmbedding =
          (Finset.univ.filter fun g : BooleanFunction m => isDegFn (d + 1) m g = true) ×ˢ
          (Finset.univ.filter fun h : BooleanFunction m => isDegFn d m h = true) := by
        ext p
        simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, isDegFn, Bool.and_eq_true]
        exact (congrArg (fun q : BooleanFunction m × BooleanFunction m =>
          isDegFn (d + 1) m q.1 = true ∧ isDegFn d m q.2 = true)
          ((splitXorEquiv m).apply_symm_apply p)).to_iff
      rw [← Finset.card_map (f := (splitXorEquiv m).toEmbedding), hMap, Finset.card_product,
        ih (d + 1), ih d, rmDim_succ_succ, pow_add]

/-- Exact number of truth tables accepted by `isDeg d m` is `2 ^ rmDim d m`. -/
theorem card_accepting_isDeg (d m : ℕ) :
    (acceptingTables (isDeg d m)).card = 2 ^ rmDim d m := by
  classical
  have hMap : (Finset.univ.filter fun f : BooleanFunction m => isDegFn d m f = true).map
      (MCSP.truthTable m).toEmbedding = acceptingTables (isDeg d m) := by
    ext T
    simp [isDeg]
  rw [← hMap, Finset.card_map, card_isDegFn]

/-- `rmDim 2 m` never exceeds `descriptionBitBound m`. -/
private theorem rmDim_two_le_descriptionBitBound (m : ℕ) :
    rmDim 2 m ≤ descriptionBitBound m := by
  rw [rmDim_two, Nat.choose_two_right]
  have h1 : m * (m - 1) / 2 ≤ m ^ 2 :=
    (Nat.div_le_self _ 2).trans (by nlinarith [Nat.sub_le m 1])
  have h2 : (m ^ 2 + 1) * 3 ≤ descriptionBitBound m :=
    Nat.mul_le_mul_left (m ^ 2 + 1) (Nat.le_add_left 3 _)
  nlinarith

/-- Degree-`≤ 2` Boolean functions satisfy the exact quadratic-MCSP sparsity bound. -/
theorem card_accepting_isDeg2_le_mcspBound (m : ℕ) :
    (acceptingTables (isDeg 2 m)).card ≤ 2 ^ descriptionBitBound m := by
  rw [card_accepting_isDeg]
  exact Nat.pow_le_pow_right two_pos (rmDim_two_le_descriptionBitBound m)

/-- Original cutoff for the description-count sparsity test: for `3 ≤ d` and `1024 ≤ m`,
`isDeg d m` accepts strictly more than `2 ^ descriptionBitBound m` truth tables (in contrast
with `card_accepting_isDeg2_le_mcspBound` at `d = 2`). -/
theorem mcspBound_lt_card_accepting_isDeg {d m : ℕ} (hd : 3 ≤ d) (hm : 1024 ≤ m) :
    2 ^ descriptionBitBound m < (acceptingTables (isDeg d m)).card := by
  have cubic (k : ℕ) : k ^ 3 ≤ 6 * rmDim 3 k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have htwo : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
      rw [rmDim_succ_succ 2 k, rmDim_two]
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel] at htwo
        nlinarith
  have grow (a : ℕ) (ha : 64 ≤ a) : (16 * (a + 1)) ^ 2 ≤ 2 ^ a := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      rw [pow_succ 2 a]
      nlinarith
  have hlog : 16 * Nat.clog 2 (m + m ^ 2 + 1) ≤ m :=
    (Nat.mul_le_mul_left 16 (Nat.clog_le_of_le_pow <| calc
      m + m ^ 2 + 1 ≤ (m + 1) ^ 2 := by nlinarith
      _ ≤ (16 * (m / 16 + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2 ^ (m / 16) := grow _ (by omega))).trans (Nat.mul_div_le m 16)
  have hdim : rmDim 3 m ≤ rmDim d m := by
    rw [rmDim_eq_sum_choose, rmDim_eq_sum_choose]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hd))
  have hs : 6 * descriptionBitBound m < m ^ 3 := by
    unfold descriptionBitBound computableFunctionsLogBound
    nlinarith only [Nat.mul_le_mul_left (m ^ 2 + 1) hlog, hm,
      Nat.mul_le_mul_right m hm, Nat.mul_le_mul_right (m ^ 2) hm]
  have hcub := cubic m
  rw [card_accepting_isDeg]
  exact Nat.pow_lt_pow_right one_lt_two (by omega)

/-! ### Explicit linear-size De Morgan circuit upper bound -/

private def circBound : ℕ → ℕ → ℕ
  | 0, m => 2 * 2 ^ m
  | _ + 1, 0 => 1
  | d + 1, m + 1 => 4 * 2 ^ m + circBound (d + 1) m + circBound d m + 1

private def isDegOn {N : ℕ} (d m : ℕ) (w : BitString m → BooleanFunction N) : BooleanFunction N :=
  fun x => isDegFn d m (fun z => w z x)

private theorem foldBits_synthesis {N m : ℕ} {s : Set (BooleanFunction N)}
    (op : Bool → Bool → Bool) [Std.Commutative op] [Std.Associative op]
    (hop : ∀ f g : BooleanFunction N,
      Synthesis interpretation {f, g} {fun x => op (f x) (g x)} 1)
    (w : BitString m → BooleanFunction N) (hw : ∀ z, w z ∈ s) :
    Synthesis interpretation s { (fun x => ((Finset.univ : Finset (BitString m)).erase 0).fold
      op (w 0 x) (fun z => w z x)) } (2 ^ m - 1) := by
  simpa [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    BitString.card] using Synthesis.finset_fold op 1 hop (Finset.univ.erase (0 : BitString m))
      (Synthesis.of_mem (hw 0)) (fun z _ => Synthesis.of_mem (hw z))

private theorem isDegOn_zero_synthesis {N m : ℕ} {s : Set (BooleanFunction N)}
    (w : BitString m → BooleanFunction N) (hw : ∀ z, w z ∈ s) :
    Synthesis interpretation s {isDegOn 0 m w} (circBound 0 m) := by
  let I := (Finset.univ : Finset (BitString m)).erase 0
  have hAll := foldBits_synthesis (· && ·)
    (fun _ _ => (Synthesis.of_mem (by simp)).and (Synthesis.of_mem (by simp))) w hw
  have hAny := foldBits_synthesis (· || ·)
    (fun _ _ => (Synthesis.of_mem (by simp)).or (Synthesis.of_mem (by simp))) w hw
  have hAllEval (x) : I.fold (· && ·) (w 0 x) (fun z => w z x) = true ↔ ∀ z, w z x = true := by
    rw [Finset.fold_op_rel_iff_and (r := fun _ b => b = true) (by simp) (c := true)]
    exact ⟨fun ⟨h0, h⟩ z => if hz : z = 0 then hz ▸ h0 else h z (by simp [I, hz]),
      fun h => ⟨h 0, fun z _ => h z⟩⟩
  have hAnyEval (x) : I.fold (· || ·) (w 0 x) (fun z => w z x) = true ↔ ∃ z, w z x = true := by
    rw [Finset.fold_op_rel_iff_or (r := fun _ b => b = true) (by simp) (c := true)]
    exact ⟨fun h => h.elim (⟨0, ·⟩) fun ⟨z, _, hz⟩ => ⟨z, hz⟩,
      fun ⟨z, hz⟩ => if h : z = 0 then Or.inl (h ▸ hz) else Or.inr ⟨z, by simp [I, h], hz⟩⟩
  refine ((hAll.or hAny.not).congr_iff fun x => ?_).mono .rfl .rfl ?_
  · change (I.fold (· && ·) (w 0 x) (fun z => w z x) ||
        !(I.fold (· || ·) (w 0 x) (fun z => w z x))) = true ↔ _
    simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hAllEval, hAnyEval,
      not_exists, isDegOn, isDegFn, decide_eq_true_eq]
    refine ⟨fun h z => h.elim (fun ht => by rw [ht z, ht 0])
        (fun hf => by simp [Bool.eq_false_iff.2 (hf z), Bool.eq_false_iff.2 (hf 0)]),
      fun h => ?_⟩
    cases h0 : w 0 x
    · exact Or.inr fun z => by simp [h z, h0]
    · exact Or.inl fun z => by simp [h z, h0]
  · have := Nat.one_le_pow m 2 (by decide)
    rw [show circBound 0 m = 2 * 2 ^ m by cases m <;> rfl]
    omega

private theorem isDegOn_synthesis {N : ℕ} (d m : ℕ) {s : Set (BooleanFunction N)}
    (w : BitString m → BooleanFunction N) (hw : ∀ z, w z ∈ s) :
    Synthesis interpretation s {isDegOn d m w} (circBound d m) := by
  induction m generalizing d s with
  | zero =>
    cases d with
    | zero => exact isDegOn_zero_synthesis w hw
    | succ _ => exact (Synthesis.of_forall_eq_const true fun _ => rfl).mono .rfl .rfl le_rfl
  | succ m ih =>
    cases d with
    | zero => exact isDegOn_zero_synthesis w hw
    | succ d =>
      let wDelta : BitString m → BooleanFunction N :=
        fun y x => w (Fin.cons false y) x ^^ w (Fin.cons true y) x
      have hDelta : Synthesis interpretation s (Set.range wDelta) (4 * 2 ^ m) := by
        simpa [Finset.sum_const, smul_eq_mul, BitString.card, Nat.mul_comm] using
          Synthesis.family wDelta (fun _ => 4) fun y =>
            (Synthesis.of_mem (hw (Fin.cons false y))).xor (Synthesis.of_mem (hw (Fin.cons true y)))
      have hBoth := (ih (d + 1) (s := s ∪ Set.range wDelta) (fun y => w (Fin.cons false y))
        fun y => Set.mem_union_left _ (hw _)).and
        (ih d (s := s ∪ Set.range wDelta) wDelta fun y => Set.mem_union_right _ ⟨y, rfl⟩)
      refine (hDelta.trans hBoth).mono .rfl .rfl ?_
      dsimp only [circBound]
      omega

private theorem circBound_zero (m : ℕ) : circBound 0 m = 2 * 2 ^ m := by
  cases m <;> rfl

private theorem circBound_one_le (m : ℕ) : circBound 1 m ≤ 6 * 2 ^ m + m := by
  induction m with
  | zero => decide
  | succ m ih =>
    change 4 * 2 ^ m + circBound 1 m + circBound 0 m + 1 ≤ _
    rw [circBound_zero, pow_succ]
    omega

private theorem circBound_two_le (m : ℕ) : circBound 2 m ≤ 10 * 2 ^ m + m ^ 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have := circBound_one_le m
    change 4 * 2 ^ m + circBound 2 m + circBound 1 m + 1 ≤ _
    rw [pow_succ]
    nlinarith

private theorem poly_slack_step (a d : ℕ) :
    (d + 2) * (a + 1) ^ (d + 2) + (d + 1) * (a + 1) ^ (d + 1) + 1 ≤
      (d + 2) * (a + 2) ^ (d + 2) := by
  have hBase (k : ℕ) : (a + 1) ^ (k + 2) + (k + 2) * (a + 1) ^ (k + 1) + 1 ≤ (a + 2) ^ (k + 2) := by
    induction k with
    | zero => exact le_of_eq (by ring)
    | succ k ih =>
      have hMul := Nat.mul_le_mul_right (a + 2) ih
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, show k + 1 + 1 = (k + 1) + 1 by omega,
        pow_succ (a + 2), pow_succ (a + 1) (k + 2), pow_succ (a + 1) (k + 1)]
      rw [pow_succ (a + 1) (k + 1)] at hMul
      have hEq : ((a + 1) ^ (k + 1) * (a + 1) + (k + 2) * (a + 1) ^ (k + 1) + 1) * (a + 2) =
          (a + 1) ^ (k + 1) * (a + 1) * (a + 1) + (k + 1 + 1 + 1) * ((a + 1) ^ (k + 1) * (a + 1)) +
            1 + ((k + 2) * (a + 1) ^ (k + 1) + a + 1) := by ring
      omega
  have hMul := Nat.mul_le_mul_left (d + 2) (hBase d)
  have hQuad : (d + 1) * (a + 1) ^ (d + 1) ≤ (d + 2) * (d + 2) * (a + 1) ^ (d + 1) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  nlinarith

private theorem circBound_le (d m : ℕ) :
    circBound d m ≤ (4 * d + 2) * 2 ^ m + d * (m + 1) ^ d := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => decide
    | succ d =>
      simp only [circBound, pow_zero, Nat.mul_one]
      omega
  | succ m ih =>
    rcases d with _ | _ | d
    · rw [circBound_zero]
      omega
    · have := circBound_one_le (m + 1)
      simp only [Nat.zero_add, Nat.one_mul, pow_one]
      omega
    · change circBound (d + 2) (m + 1) ≤
        (4 * (d + 2) + 2) * 2 ^ (m + 1) + (d + 2) * (m + 2) ^ (d + 2)
      have := ih (d + 2)
      have := ih (d + 1)
      have := poly_slack_step m d
      rw [circBound, pow_succ]
      nlinarith

private theorem complexity_isDeg_le_circBound (d m : ℕ) :
    complexity interpretation (single (isDeg d m)) ≤ circBound d m :=
  (isDegOn_synthesis d m (s := inputs (2 ^ m))
    (fun z T => T (BitString.equivFin m z)) fun z => ⟨BitString.equivFin m z, rfl⟩).complexity_le

/-- Explicit linear-size De Morgan circuit upper bound for `isDeg d m`. -/
theorem complexity_isDeg_le (d m : ℕ) :
    complexity interpretation (single (isDeg d m)) ≤ (4 * d + 2) * 2 ^ m + d * (m + 1) ^ d :=
  (complexity_isDeg_le_circBound d m).trans (circBound_le d m)

/-- At `d = 2`, `isDeg 2 m` has De Morgan circuit complexity at most `10 * 2 ^ m + m ^ 2`. -/
theorem complexity_isDeg2_le (m : ℕ) :
    complexity interpretation (single (isDeg 2 m)) ≤ 10 * 2 ^ m + m ^ 2 :=
  (complexity_isDeg_le_circBound 2 m).trans (circBound_two_le m)

/-- Original uniform De Morgan circuit upper bound for `isDeg d m`: strictly fewer than
`(4 * d + 3) * 2 ^ m` gates for every degree `d` and arity `m`, absorbing the additive
polynomial term of `complexity_isDeg_le` into one extra gate per truth-table entry. -/
theorem complexity_isDeg_lt_mul (d m : ℕ) :
    complexity interpretation (single (isDeg d m)) < (4 * d + 3) * 2 ^ m := by
  apply (complexity_isDeg_le_circBound d m).trans_lt
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => decide
    | succ d =>
      rw [circBound, pow_zero, Nat.mul_one]
      omega
  | succ m ih =>
    cases d with
    | zero =>
      rw [circBound_zero]
      have := Nat.two_pow_pos (m + 1)
      omega
    | succ d =>
      rw [circBound, pow_succ 2 m]
      nlinarith only [ih d, ih (d + 1)]

/-! ### Explicit linear-size De Morgan formula leaf-size upper bound -/

private theorem leafSize_bind_mul_le {k n c : ℕ} (G : Fin k → Formula signature n)
    (hG : ∀ i, (G i).leafSize ≤ c) (F : Formula signature k) :
    (F.bind G).leafSize ≤ c * F.leafSize := by
  induction F with
  | input i => simpa using hG i
  | gate op args ih =>
    rw [Formula.gate_bind, Formula.leafSize_gate, Formula.leafSize_gate, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => ih j

private def andAllFormula {n : ℕ} : (m : ℕ) → (BitString m → Formula signature n) →
    Formula signature n
  | 0, F => F 0
  | m + 1, F =>
      (andAllFormula m fun y => F (Fin.cons false y)).and
        (andAllFormula m fun y => F (Fin.cons true y))

private theorem eval_andAllFormula {n : ℕ} (m : ℕ) (F : BitString m → Formula signature n)
    (x : BitString n) :
    (andAllFormula m F).eval interpretation x = true ↔
      ∀ z : BitString m, (F z).eval interpretation x = true := by
  induction m with
  | zero => exact ⟨fun h z => by rwa [Subsingleton.elim z 0], fun h => h 0⟩
  | succ m ih =>
    simp only [andAllFormula, Formula.eval_and, Bool.and_eq_true, ih]
    refine ⟨fun ⟨h0, h1⟩ z => ?_, fun h => ⟨fun y => h _, fun y => h _⟩⟩
    rw [← Fin.cons_self_tail z]
    cases z 0
    · exact h0 _
    · exact h1 _

private theorem leafSize_andAllFormula {n : ℕ} (m : ℕ) (F : BitString m → Formula signature n)
    (hF : ∀ z, (F z).leafSize = 1) :
    (andAllFormula m F).leafSize = 2 ^ m := by
  induction m with
  | zero => simpa [andAllFormula] using hF 0
  | succ m ih =>
    simp only [andAllFormula, Formula.leafSize_and, ih _ fun _ => hF _, pow_succ]
    omega

private def idx0 {m : ℕ} (i : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  BitString.equivFin (m + 1) (Fin.cons false ((BitString.equivFin m).symm i))

private def idx1 {m : ℕ} (i : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  BitString.equivFin (m + 1) (Fin.cons true ((BitString.equivFin m).symm i))

private def degFormula : (d m : ℕ) → Formula signature (2 ^ m)
  | 0, m =>
      (andAllFormula m fun z => Formula.input (BitString.equivFin m z)).or
        (andAllFormula m fun z => (Formula.input (BitString.equivFin m z)).not)
  | _ + 1, 0 => Formula.const true
  | d + 1, m + 1 =>
      ((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).and
        ((degFormula d m).bind fun i => (Formula.input (idx0 i)).xor (Formula.input (idx1 i)))

private theorem degFormula_zero_computes (m : ℕ) :
    (degFormula 0 m).Computes interpretation (isDeg 0 m) := by
  intro T
  rw [show degFormula 0 m =
      (andAllFormula m fun z => Formula.input (BitString.equivFin m z)).or
        (andAllFormula m fun z => (Formula.input (BitString.equivFin m z)).not) by cases m <;> rfl,
    Formula.eval_or, isDeg]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, eval_andAllFormula, Formula.eval_not, Formula.eval_input,
    isDegFn, decide_eq_true_eq, Bool.not_eq_true']
  simp only [MCSP.truthTable_symm_apply]
  constructor
  · rintro (h | h) z
    · rw [h z, h 0]
    · rw [h z, h 0]
  · intro h
    cases h0 : T (BitString.equivFin m 0)
    · exact Or.inr fun z => (h z).trans h0
    · exact Or.inl fun z => (h z).trans h0

private theorem degFormula_computes (d m : ℕ) :
    (degFormula d m).Computes interpretation (isDeg d m) := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => exact degFormula_zero_computes 0
    | succ _ => exact fun _ => rfl
  | succ m ih =>
    cases d with
    | zero => exact degFormula_zero_computes (m + 1)
    | succ d =>
      intro T
      rw [degFormula, Formula.eval_and, Formula.eval_bind, Formula.eval_bind, ih (d + 1), ih d]
      simp only [Formula.eval_xor, Formula.eval_input, isDeg, isDegFn]
      congr 1 <;> congr 1 <;> funext y <;> simp [idx0, idx1, MCSP.truthTable]

private theorem leafSize_degFormula_le (d m : ℕ) :
    (degFormula d m).leafSize ≤ 2 * 4 ^ d * 2 ^ m := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => simp [degFormula, andAllFormula]
    | succ d => simp [degFormula, Formula.leafSize_const]
  | succ m ih =>
    cases d with
    | zero =>
      rw [degFormula, Formula.leafSize_or,
        leafSize_andAllFormula (m + 1) _ fun _ => rfl,
        leafSize_andAllFormula (m + 1) _ fun _ => by simp, pow_zero, Nat.mul_one]
      omega
    | succ d =>
      rw [degFormula, Formula.leafSize_and]
      have hL := (Formula.leafSize_bind_le (s := fun i => Formula.input (idx0 i))
        (fun _ => le_rfl) _).trans (ih (d + 1))
      have hR := (leafSize_bind_mul_le
        (fun i => (Formula.input (idx0 i)).xor (Formula.input (idx1 i)))
        (fun _ => by simp) _).trans (Nat.mul_le_mul_left 4 (ih d))
      refine (Nat.add_le_add hL hR).trans_eq ?_
      rw [pow_succ 4 d, pow_succ 2 m]
      ring

/-- Explicit linear-size De Morgan formula upper bound `formulaSize (isDeg d m) ≤ 2 * 4^d * 2^m`. -/
theorem formulaSize_isDeg_le (d m : ℕ) :
    formulaSize (isDeg d m) ≤ 2 * 4 ^ d * 2 ^ m :=
  (formulaSize_le (degFormula_computes d m)).trans (leafSize_degFormula_le d m)

/-! ### Explicit `mcspSquare` separation witnesses -/

/-- Point-indicator function on `m` bits: `true` solely at `a : BitString m`. -/
@[expose] def pointFn (m : ℕ) (a : BitString m) : BooleanFunction m :=
  fun z => decide (z = a)

/-- Any point-indicator on `m > d` variables has `𝔽₂`-degree strictly greater than `d`. -/
theorem isDegFn_pointFn_false : ∀ {d m : ℕ} (_hdm : d < m) (a : BitString m),
    isDegFn d m (pointFn m a) = false
  | 0, m + 1, _, a => by
    rw [Bool.eq_false_iff, ne_eq, isDegFn_zero_iff]
    intro hConst
    let aFlip : BitString (m + 1) := Function.update a 0 !(a 0)
    have hne : aFlip ≠ a := fun h =>
      Bool.not_ne_self (a 0) (by simpa [aFlip] using congrFun h 0)
    have := (hConst a).trans (hConst aFlip).symm
    simp [pointFn, hne] at this
  | d + 1, m + 1, hdm, a => by
    have hDeriv : (fun y => pointFn (m + 1) a (Fin.cons false y) ^^
        pointFn (m + 1) a (Fin.cons true y)) = pointFn m (Fin.tail a) := by
      funext y
      have heq (b : Bool) : (Fin.cons b y = a) ↔ b = a 0 ∧ y = Fin.tail a :=
        ⟨fun h => ⟨by simpa using congrFun h 0,
            funext fun j => by simpa [Fin.tail] using congrFun h j.succ⟩,
          fun ⟨h0, ht⟩ => h0.symm ▸ ht.symm ▸ Fin.cons_self_tail a⟩
      simp only [pointFn, heq]
      by_cases hy : y = Fin.tail a <;> cases a 0 <;> simp [hy]
    simp only [isDegFn, hDeriv, Bool.and_eq_false_iff]
    exact Or.inr (isDegFn_pointFn_false (by omega) (Fin.tail a))

/-- For `3 ≤ m`, `mcspSquare m` accepts every point-indicator truth table. -/
private theorem mcspSquare_accepts_pointFn {m : ℕ} (hm : 3 ≤ m) (a : BitString m) :
    mcspSquare m (MCSP.truthTable m (pointFn m a)) = true := by
  rw [mcspSquare_eq_true_iff, Equiv.symm_apply_apply]
  exact (Boolean.synthesis_minterm (n := m) id a).complexity_le.trans (by nlinarith)

/-- Separation witness between `mcspSquare m` and `isDeg d m` via `pointFn m a`. -/
theorem mcspSquare_ne_isDeg_of_pointFn {d m : ℕ} (hdm : d < m) (hm : 3 ≤ m) (a : BitString m) :
    mcspSquare m (MCSP.truthTable m (pointFn m a)) = true ∧
      isDeg d m (MCSP.truthTable m (pointFn m a)) = false :=
  ⟨mcspSquare_accepts_pointFn hm a, by
    rw [isDeg_truthTable]
    exact isDegFn_pointFn_false hdm a⟩

/-- Explicit degree-`3` monomial `z₀ ∧ z₁ ∧ z₂`. -/
@[expose] def monomial3 (m : ℕ) (hm : 3 ≤ m) : BooleanFunction m :=
  fun z => (z ⟨0, by omega⟩ && z ⟨1, by omega⟩) && z ⟨2, by omega⟩

/-- `isDeg 2 m` rejects `monomial3 m hm` for every `3 ≤ m`. -/
theorem isDeg_monomial3_false {m : ℕ} (hm : 3 ≤ m) :
    isDeg 2 m (MCSP.truthTable m (monomial3 m hm)) = false := by
  rw [isDeg_truthTable, Bool.eq_false_iff]
  intro hDeg
  have hComp : (fun w : BitString 3 => monomial3 m hm (BitString.zeroExtend w)) =
      pointFn 3 (fun _ => true) := funext fun w => by
    simp only [monomial3, pointFn, BitString.zeroExtend,
      show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide,
      ↓reduceDIte]
    cases hw0 : w 0 <;> cases hw1 : w 1 <;> cases hw2 : w 2 <;>
      simp [funext_iff, Fin.forall_fin_succ, hw0, hw1, hw2]
  have hBad := isDegFn_comp_affine (m := 3) hDeg (isAffine_zeroExtend (d := 3) (d' := m))
  rw [hComp, isDegFn_pointFn_false (d := 2) (m := 3) (by decide)] at hBad
  cases hBad

/-- At `m = 32`, `CommunicationCut.probe 22 (pointFn 9 0)` is accepted by `mcspSquare 32` while
rejected by `isDeg d 32` for every `d < 9`. -/
theorem isDeg_prefix_probe_sep_32 (d : ℕ) (hd : d < 9) :
    mcspSquare 32 (CommunicationCut.probe 22 (pointFn 9 0)) = true ∧
      isDeg d 32 (CommunicationCut.probe 22 (pointFn 9 0)) = false := by
  refine ⟨probe_is_accepted_shannon (k := 2) (d := 7) (s := 22) (pointFn 9 0) (by decide), ?_⟩
  rw [Bool.eq_false_iff]
  intro hDeg
  have hComp : (fun w : BitString 9 =>
      ((MCSP.truthTable (9 + (22 + 1))).symm (CommunicationCut.probe 22 (pointFn 9 0)))
        (BitString.zeroExtend w)) = pointFn 9 0 := funext fun w => by
    rw [CommunicationCut.truthTable_symm_probe]
    exact congrArg (pointFn 9 0) (funext fun i => by simp [BitString.zeroExtend, i.isLt])
  have hBad := isDegFn_comp_affine (m := 9) (k := 9 + (22 + 1)) hDeg isAffine_zeroExtend
  rw [hComp, isDegFn_pointFn_false hd 0] at hBad
  cases hBad

end Cslib.MCSP.PolynomialBarrier
