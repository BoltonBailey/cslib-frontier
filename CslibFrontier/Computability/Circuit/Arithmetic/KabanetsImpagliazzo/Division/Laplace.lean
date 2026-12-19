/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.LaplaceCheck
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Tactic.PolyTime

/-!
# Internal cleared-denominator Laplace-expansion check circuits

Private Layer-A scaffolding for `KabanetsImpagliazzo.Division.Verification` (never re-exported
publicly by `KabanetsImpagliazzo.Division`): constructs the cleared-denominator Laplace check
circuit `ratLaplaceStep`, its raw code `ratLaplaceStepCode`, the vanishing equivalence
`polynomial_ratLaplaceStep_eq_zero_iff`, and its polynomial-time certificate
`cpt_ratLaplaceStepCode`.
-/

public section

namespace Cslib.Circuits.Arithmetic.DivisionInternal

open MvPolynomial _root_.Turing.MultiTapeTM ComputableInPolyTime

private def mulC {n : ℕ} (A B : Circuit (arithSignature ℤ) n 1) :
    Circuit (arithSignature ℤ) n 1 :=
  (Circuit.oneGate (σ := arithSignature ℤ) .mul _root_.id).comp (A.append B)

private def prodC {n : ℕ} (cs : List (Circuit (arithSignature ℤ) n 1)) :
    Circuit (arithSignature ℤ) n 1 :=
  Circuit.balanced (Circuit.oneGate (σ := arithSignature ℤ) .mul _root_.id)
    (Circuit.oneGate (σ := arithSignature ℤ) (.const 1) Fin.elim0) cs

private def minorC (k : ℕ) (j : Fin (k + 1)) (C : Circuit (arithSignature ℤ) (k * k) 1) :
    Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1 :=
  C.comp (Circuit.wiring (arithSignature ℤ) (minorIndex k j))

private theorem eval_oneGate_mul {n : ℕ} (u v : Fin 1 → MvPolynomial (Fin n) ℤ) :
    (Circuit.oneGate (σ := arithSignature ℤ) .mul _root_.id).eval
      (arithInterpretationWith ℤ (C : ℤ → MvPolynomial (Fin n) ℤ)) (Fin.append u v) 0 =
      u 0 * v 0 := by
  simp only [Circuit.eval_oneGate, arithInterpretationWith_mul, id_eq]
  exact congrArg₂ (· * ·) (Fin.append_left u v 0) (Fin.append_right u v 0)

private theorem polynomial_mulC {n : ℕ} (A B : Circuit (arithSignature ℤ) n 1) :
    (mulC A B).polynomial 0 = A.polynomial 0 * B.polynomial 0 := by
  rw [mulC, Circuit.polynomial, Circuit.eval_comp, Circuit.eval_append, eval_oneGate_mul]
  rfl

private theorem polynomial_prodC {n : ℕ} (cs : List (Circuit (arithSignature ℤ) n 1)) :
    (prodC cs).polynomial 0 = (cs.map fun c => c.polynomial 0).prod := by
  change (prodC cs).eval (arithInterpretationWith ℤ C) X 0 = _
  rw [prodC, Circuit.eval_balanced,
    List.balancedFold_hom (fun f : Fin 1 → MvPolynomial (Fin n) ℤ => f 0) (op' := (· * ·))
      eval_oneGate_mul,
    show (Circuit.oneGate (σ := arithSignature ℤ) (.const 1) Fin.elim0).eval
      (arithInterpretationWith ℤ C) X 0 = 1 by simp,
    List.balancedFold_eq_foldr, List.prod_eq_foldr]
  rfl

private theorem polynomial_minorC (k : ℕ) (j : Fin (k + 1))
    (C : Circuit (arithSignature ℤ) (k * k) 1) :
    (minorC k j C).polynomial 0 = rename (minorIndex k j) (C.polynomial 0) := by
  rw [Circuit.rename_polynomial, minorC, Circuit.polynomial, Circuit.eval_comp]
  rfl

private def ratLaplaceTerm (k : ℕ) (N D : Circuit (arithSignature ℤ) (k * k) 1)
    (j : Fin (k + 1)) : Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1 :=
  mulC
    (mulC (Circuit.wiring (arithSignature ℤ) fun _ : Fin 1 => finProdFinEquiv (0, j))
      (minorC k j N))
    (prodC (List.ofFn fun l : Fin (k + 1) =>
      if l = j then Circuit.oneGate (σ := arithSignature ℤ) (.const 1) Fin.elim0
      else minorC k l D))

/-- Cleared-denominator Laplace step check:
`N' * ∏ j, D(M_j) - D' * ∑ j, X_{0,j} * N(M_j) * ∏_{l ≠ j} D(M_l)`. -/
def ratLaplaceStep (k : ℕ) (N D : Circuit (arithSignature ℤ) (k * k) 1)
    (N' D' : Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1) :
    Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1 :=
  subCircuit
    (mulC N' (prodC (List.ofFn fun j : Fin (k + 1) => minorC k j D)))
    (mulC D' (sumCircuit (List.ofFn (ratLaplaceTerm k N D))))

/-- When `D ≠ 0` and `N = D * perm_k`, `ratLaplaceStep` vanishes iff `N' = D' * perm_{k + 1}`. -/
theorem polynomial_ratLaplaceStep_eq_zero_iff {k : ℕ}
    {N D : Circuit (arithSignature ℤ) (k * k) 1}
    (hD : D.polynomial 0 ≠ 0)
    (hND : N.polynomial 0 = D.polynomial 0 * (genericMatrix ℤ k).permanent)
    (N' D' : Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1) :
    (ratLaplaceStep k N D N' D').polynomial 0 = 0 ↔
      N'.polynomial 0 = D'.polynomial 0 * (genericMatrix ℤ (k + 1)).permanent := by
  let dMin (j : Fin (k + 1)) := rename (minorIndex k j) (D.polynomial 0)
  have hprod_ne : (∏ j : Fin (k + 1), dMin j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h0 =>
      hD (MvPolynomial.rename_injective _ (minorIndex_injective k j) (by rwa [map_zero]))
  have hterm (j : Fin (k + 1)) :
      (ratLaplaceTerm k N D j).polynomial 0 =
        (genericMatrix ℤ (k + 1) 0 j *
          rename (minorIndex k j) (genericMatrix ℤ k).permanent) * ∏ l, dMin l := by
    rw [ratLaplaceTerm, polynomial_mulC, polynomial_mulC, polynomial_minorC, polynomial_prodC,
      List.map_ofFn, List.prod_ofFn, hND, map_mul]
    have hother : (∏ l : Fin (k + 1),
        (if l = j then (Circuit.oneGate (σ := arithSignature ℤ) (.const 1) Fin.elim0 :
            Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1)
          else minorC k l D).polynomial 0) = ∏ l ∈ Finset.univ.erase j, dMin l := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl,
        show (Circuit.oneGate (σ := arithSignature ℤ) (.const 1) Fin.elim0 :
          Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1).polynomial 0 = 1 by
            simp [Circuit.polynomial], one_mul]
      exact Finset.prod_congr rfl fun l hl => by
        rw [ite_eq_right (Finset.ne_of_mem_erase hl), polynomial_minorC]
    simp only [Function.comp_apply, hother]
    change genericMatrix ℤ (k + 1) 0 j * (dMin j * _) * _ = _
    rw [← Finset.mul_prod_erase Finset.univ dMin (Finset.mem_univ j)]
    ring
  rw [ratLaplaceStep, polynomial_subCircuit, polynomial_mulC, polynomial_mulC, polynomial_prodC,
    polynomial_sumCircuit, List.map_ofFn, List.prod_ofFn, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, polynomial_minorC, hterm, ← Finset.sum_mul,
    rename_minorIndex_permanent, ← Matrix.permanent_succ_row_zero, sub_eq_zero, ← mul_assoc]
  exact mul_left_inj' hprod_ne

/-! ### Raw codes and polynomial-time compilation -/

private def mulCode (n : ℕ) (a b : IntArithCode) : IntArithCode :=
  Circuit.compCode n ([(.mul, [0, 1])], [2]) (Circuit.appendCode n a b)

private def prodCode (n : ℕ) (cs : List IntArithCode) : IntArithCode :=
  Circuit.balancedCode n ([(.mul, [0, 1])], [2]) ([(.const 1, [])], [n]) cs

private def ratLaplaceTermCode (k j : ℕ) (nc dc : IntArithCode) : IntArithCode :=
  let n := (k + 1) * (k + 1)
  mulCode n (mulCode n ([], [j]) (minorCode k j nc))
    (prodCode n ((List.range (k + 1)).map fun l =>
      if l = j then ([(.const 1, [])], [n]) else minorCode k l dc))

/-- Raw code of the cleared-denominator Laplace step check `ratLaplaceStep`. -/
def ratLaplaceStepCode (k : ℕ) (nc dc nc' dc' : IntArithCode) : IntArithCode :=
  let n := (k + 1) * (k + 1)
  subCode n
    (mulCode n nc' (prodCode n ((List.range (k + 1)).map fun j => minorCode k j dc)))
    (mulCode n dc' (Circuit.balancedCode n ([(.add, [0, 1])], [2]) ([(.const 0, [])], [n])
      ((List.range (k + 1)).map fun j => ratLaplaceTermCode k j nc dc)))

private theorem code_mulC {n : ℕ} (A B : Circuit (arithSignature ℤ) n 1) :
    (mulC A B).code = mulCode n A.code B.code := by
  simp only [mulC, mulCode, Circuit.code_comp, Circuit.code_append, Circuit.code_oneGate]; rfl

private theorem code_prodC {n : ℕ} (cs : List (Circuit (arithSignature ℤ) n 1)) :
    (prodC cs).code = prodCode n (cs.map Circuit.code) := by
  simp only [prodC, prodCode, Circuit.code_balanced, Circuit.code_oneGate]; rfl

/-- The serialized code of `ratLaplaceStep` is `ratLaplaceStepCode` of the operand codes. -/
theorem code_ratLaplaceStep (k : ℕ) (N D : Circuit (arithSignature ℤ) (k * k) 1)
    (N' D' : Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1) :
    (ratLaplaceStep k N D N' D').code =
      ratLaplaceStepCode k N.code D.code N'.code D'.code := by
  have hmap {n : ℕ} (f : Fin (k + 1) → Circuit (arithSignature ℤ) n 1) (g : ℕ → IntArithCode)
      (h : ∀ j : Fin (k + 1), (f j).code = g j.val) :
      (List.ofFn f).map Circuit.code = (List.range (k + 1)).map g :=
    List.ext_getElem (by simp) fun j _ _ => by
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, h]
  have hterm (j : Fin (k + 1)) :
      (ratLaplaceTerm k N D j).code = ratLaplaceTermCode k j.val N.code D.code := by
    rw [ratLaplaceTerm, ratLaplaceTermCode, code_mulC, code_mulC, minorC, code_minorWiring,
      code_prodC, Circuit.code_wiring,
      hmap _ (fun l => if l = j.val then ([(.const 1, [])], [(k + 1) * (k + 1)])
          else minorCode k l D.code) fun l => by
        simp only [Fin.ext_iff]
        split_ifs <;> simp [Circuit.code_oneGate, minorC, code_minorWiring]]
    simp
  rw [ratLaplaceStep, ratLaplaceStepCode, code_subCircuit, code_mulC, code_mulC, code_prodC,
    hmap _ (fun j => minorCode k j D.code) fun j => by rw [minorC, code_minorWiring]]
  unfold sumCircuit
  rw [Circuit.code_balanced, hmap _ (fun j => ratLaplaceTermCode k j N.code D.code) hterm,
    Circuit.code_oneGate, Circuit.code_oneGate]
  rfl

attribute [local fun_prop] computableInPolyTime_minorCode computableInPolyTime_subCode
  Circuit.computableInPolyTime_balancedCode

@[local fun_prop]
private theorem cpt_mulCode {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {a b : α → IntArithCode}
    (hn : ComputableInPolyTime n enc encNat) (ha : ComputableInPolyTime a enc encIntArithCode)
    (hb : ComputableInPolyTime b enc encIntArithCode) :
    ComputableInPolyTime (fun x => mulCode (n x) (a x) (b x)) enc encIntArithCode := by
  polytime [mulCode]

@[local fun_prop]
private theorem cpt_prodCode {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    {cs : α → List IntArithCode}
    (hn : ComputableInPolyTime n enc encNat)
    (hcs : ComputableInPolyTime cs enc (encList encIntArithCode)) :
    ComputableInPolyTime (fun x => prodCode (n x) (cs x)) enc encIntArithCode := by
  polytime [prodCode]

@[local fun_prop]
private theorem cpt_minorCode_unary {α : Type} {enc : α ↪ List Bool} {k j : α → ℕ}
    {c : α → IntArithCode}
    (hk : ComputableInPolyTime k enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hc : ComputableInPolyTime c enc encIntArithCode) :
    ComputableInPolyTime (fun x => minorCode (k x) (j x) (c x)) enc encIntArithCode :=
  computableInPolyTime_minorCode hk (unary_to_binary.comp hj) hc

private theorem cpt_ratLaplaceTermCode {α : Type} {enc : α ↪ List Bool} {k j : α → ℕ}
    {nc dc : α → IntArithCode}
    (hk : ComputableInPolyTime k enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hnc : ComputableInPolyTime nc enc encIntArithCode)
    (hdc : ComputableInPolyTime dc enc encIntArithCode) :
    ComputableInPolyTime (fun x => ratLaplaceTermCode (k x) (j x) (nc x) (dc x))
      enc encIntArithCode := by
  have _ : ComputableInPolyTime k enc encNat := unary_to_binary.comp hk
  have _ : ComputableInPolyTime j enc encNat := unary_to_binary.comp hj
  have hn : ComputableInPolyTime (fun x => (k x + 1) * (k x + 1)) enc encNat := by polytime
  let π := fst enc encUnary
  have hfacs := mapWithInput
    (f := fun x l => if l = j x then ([(.const 1, [])], [(k x + 1) * (k x + 1)])
      else minorCode (k x) l (dc x))
    (by polytime : ComputableInPolyTime (fun x => List.range (k x + 1)) enc (encList encUnary))
    (ite_decide
      (by polytime : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = j p.1))
        (encProd enc encUnary) encBool)
      (by polytime : ComputableInPolyTime
        (fun p : α × ℕ => (([(.const 1, [])], [(k p.1 + 1) * (k p.1 + 1)]) : IntArithCode))
        (encProd enc encUnary) encIntArithCode)
      (cpt_minorCode_unary (hk.comp' π) (snd enc encUnary) (hdc.comp' π)))
  exact cpt_mulCode hn (cpt_mulCode hn (by polytime) (cpt_minorCode_unary hk hj hnc))
    (cpt_prodCode hn hfacs)

/-- Polynomial-time compilation of `ratLaplaceStepCode` in unary dimension `k` and the four
candidate raw codes. -/
theorem cpt_ratLaplaceStepCode {α : Type} {enc : α ↪ List Bool} {k : α → ℕ}
    {nc dc nc' dc' : α → IntArithCode}
    (hk : ComputableInPolyTime k enc encUnary)
    (hnc : ComputableInPolyTime nc enc encIntArithCode)
    (hdc : ComputableInPolyTime dc enc encIntArithCode)
    (hnc' : ComputableInPolyTime nc' enc encIntArithCode)
    (hdc' : ComputableInPolyTime dc' enc encIntArithCode) :
    ComputableInPolyTime (fun x => ratLaplaceStepCode (k x) (nc x) (dc x) (nc' x) (dc' x))
      enc encIntArithCode := by
  have _ : ComputableInPolyTime k enc encNat := unary_to_binary.comp hk
  have hn : ComputableInPolyTime (fun x => (k x + 1) * (k x + 1)) enc encNat := by polytime
  have hrange : ComputableInPolyTime (fun x => List.range (k x + 1)) enc (encList encUnary) := by
    polytime
  let π := fst enc encUnary
  have hdens := mapWithInput (f := fun x j => minorCode (k x) j (dc x)) hrange
    (cpt_minorCode_unary (hk.comp' π) (snd enc encUnary) (hdc.comp' π))
  have hterms := mapWithInput (f := fun x j => ratLaplaceTermCode (k x) j (nc x) (dc x)) hrange
    (cpt_ratLaplaceTermCode (hk.comp' π) (snd enc encUnary) (hnc.comp' π) (hdc.comp' π))
  exact computableInPolyTime_subCode hn (cpt_mulCode hn hnc' (cpt_prodCode hn hdens))
    (cpt_mulCode hn hdc' (Circuit.computableInPolyTime_balancedCode hn
      (const (([(.add, [0, 1])], [2]) : IntArithCode)) (by polytime) hterms))

end Cslib.Circuits.Arithmetic.DivisionInternal
