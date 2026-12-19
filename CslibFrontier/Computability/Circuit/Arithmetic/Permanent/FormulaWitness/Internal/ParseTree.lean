/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Ring

/-!
# Homogeneous components and parse-tree expansion of arithmetic programs (internal)

Internal linear-weight and binary parse-tree (`PTree`) decomposition of the homogeneous components
of wires in an arithmetic straight-line program. Sibling `FormulaWitness` modules import this file
privately so none of these helpers enter the public API of
`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.FormulaWitness`.
-/

public section

namespace Cslib.Circuits.Arithmetic.FormulaWitness.Internal

open MvPolynomial Finset Cslib.Circuits

universe u

variable {K : Type u} [CommRing K]

private theorem homogeneousComponent_mul_split {σ : Type*} {k : ℕ} (hk : 1 ≤ k)
    (p q : MvPolynomial σ K) :
    MvPolynomial.homogeneousComponent k (p * q) =
      C (q.coeff 0) * MvPolynomial.homogeneousComponent k p +
      C (p.coeff 0) * MvPolynomial.homogeneousComponent k q +
      ∑ j ∈ Finset.Ico 1 k,
        MvPolynomial.homogeneousComponent j p * MvPolynomial.homogeneousComponent (k - j) q := by
  rw [MvPolynomial.homogeneousComponent_mul_eq_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q),
    Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hk]
  simp only [Nat.sub_zero, Nat.sub_self, MvPolynomial.homogeneousComponent_zero]
  ring

/-- A polynomial of total degree at most `d` equals the sum of its homogeneous components
up to `d`. -/
theorem sum_homogeneousComponent_of_totalDegree_le {σ : Type*} {d : ℕ}
    {p : MvPolynomial σ K} (hd : p.totalDegree ≤ d) :
    (∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k p) = p := by
  have hsub :
      (∑ k ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent k p) =
      ∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k p := by
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hd 1)) fun k hk hnot => ?_
    rw [Finset.mem_range] at hk hnot
    exact MvPolynomial.homogeneousComponent_eq_zero k p (by omega)
  exact hsub.symm.trans (MvPolynomial.sum_homogeneousComponent p)

/-- Formal polynomial carried by wire `w` of an arithmetic program `p`. -/
noncomputable abbrev wireVal {n s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) : MvPolynomial (Fin n) K :=
  p.trace (arithInterpretationWith K C) X w

/-- Degree-`0` scalar term of wire `w` of program `p`. -/
@[expose] noncomputable def constVal {n s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) : K :=
  (wireVal p w).coeff 0

private noncomputable def lineLinStep {n s : ℕ} (q : Program (arithSignature K) n s)
    (line : Line (arithSignature K) n s) (f : Wire n s → K) : K :=
  match h : line.op with
  | .const _ => 0
  | .add => f (line.wires (h ▸ (0 : Fin 2))) + f (line.wires (h ▸ (1 : Fin 2)))
  | .mul =>
      constVal q (line.wires (h ▸ (1 : Fin 2))) * f (line.wires (h ▸ (0 : Fin 2))) +
      constVal q (line.wires (h ▸ (0 : Fin 2))) * f (line.wires (h ▸ (1 : Fin 2)))

/-- Degree-independent linear transition weight `linWeight p w u : K` from wire `u` to wire `w`
within any fixed homogeneous degree `k ≥ 1`. -/
noncomputable def linWeight {n : ℕ} :
    {s : ℕ} → Program (arithSignature K) n s → Wire n s → Wire n s → K
  | 0, .empty, w, u => if w = u then 1 else 0
  | _ + 1, .gate q line, w, u =>
      w.lastCases
        (u.lastCases 1 fun u₀ => lineLinStep q line (linWeight q · u₀))
        (fun w₀ => u.lastCases 0 fun u₀ => linWeight q w₀ u₀)

@[local simp]
private theorem wire_lastCases_last {n s : ℕ} {α : Sort*} (last : α) (cast : Wire n s → α) :
    Wire.lastCases (motive := fun _ => α) last cast (.gate (Fin.last s)) = last := by
  simp [Wire.lastCases]

@[local simp]
private theorem wire_lastCases_castSucc {n s : ℕ} {α : Sort*} (last : α) (cast : Wire n s → α)
    (w : Wire n s) :
    Wire.lastCases (motive := fun _ => α) last cast w.castSucc = cast w := by
  cases w <;> simp [Wire.lastCases]

@[local simp]
private theorem wire_lastCases_input {n s : ℕ} {α : Sort*} (last : α) (cast : Wire n s → α)
    (i : Fin n) :
    Wire.lastCases (motive := fun _ => α) last cast (.input i) = cast (.input i) := rfl

@[local simp]
private theorem wire_lastCases_gate_castSucc {n s : ℕ} {α : Sort*} (last : α) (cast : Wire n s → α)
    (j : Fin s) :
    Wire.lastCases (motive := fun _ => α) last cast (.gate j.castSucc) = cast (.gate j) := by
  simp [Wire.lastCases]

private def isMulGate {n : ℕ} : {s : ℕ} → Program (arithSignature K) n s → Fin s → Bool
  | 0, .empty, g => g.elim0
  | _ + 1, .gate q line, g =>
      Fin.lastCases (match line.op with | .mul => true | _ => false) (isMulGate q) g

private def mulArg {n : ℕ} (idx : Fin 2) :
    {s : ℕ} → Program (arithSignature K) n s → Fin s → Wire n s
  | 0, .empty, g => g.elim0
  | _ + 1, .gate q line, g =>
      Fin.lastCases
        (match h : line.op with
        | .mul => (line.wires (h ▸ idx)).castSucc
        | _ => .gate (Fin.last _))
        (fun g' => (mulArg idx q g').castSucc) g

/-- Left input wire of multiplication gate `g`. -/
def mulLhs {n s : ℕ} (p : Program (arithSignature K) n s) (g : Fin s) : Wire n s :=
  mulArg 0 p g

/-- Right input wire of multiplication gate `g`. -/
def mulRhs {n s : ℕ} (p : Program (arithSignature K) n s) (g : Fin s) : Wire n s :=
  mulArg 1 p g

/-- Linear transition weight from multiplication gate `g` to wire `w` (`0` if `g` is not `.mul`). -/
noncomputable def mulCoeff {n s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (g : Fin s) : K :=
  if isMulGate p g then linWeight p w (.gate g) else 0

/-- The degree-`1` homogeneous component of `wireVal p w` is the linear form with coefficients
`linWeight p w (.input i)`. -/
theorem homogeneousComponent_one_wireVal {n s : ℕ}
    (p : Program (arithSignature K) n s) (w : Wire n s) :
    MvPolynomial.homogeneousComponent 1 (wireVal p w) =
      ∑ i : Fin n, C (linWeight p w (.input i)) * X i := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      have hx : MvPolynomial.homogeneousComponent 1 (X i : MvPolynomial (Fin n) K) = X i :=
        MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X K i)
      rw [wireVal, Program.trace_input, hx, Finset.sum_eq_single i]
      · simp [linWeight]
      · intro j _ hji
        simp [linWeight, hji.symm]
      · exact fun h => absurd (Finset.mem_univ i) h
    | gate g => exact g.elim0
  | gate q line ih =>
    cases w using Wire.lastCases with
    | castSucc w₀ =>
      rw [wireVal, Program.trace_gate_castSucc, ih w₀]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [linWeight]
    | last =>
      rw [wireVal, Program.trace_gate_last]
      have hlin : ∀ i : Fin n, linWeight (q.gate line) (.gate (Fin.last _)) (.input i) =
          lineLinStep q line (linWeight q · (.input i)) := fun i => by
        simp [linWeight]
      simp_rw [hlin]
      rcases line with ⟨op, wires⟩
      cases op with
      | const c =>
        have hhc : MvPolynomial.homogeneousComponent 1 (C c : MvPolynomial (Fin n) K) = 0 := by
          rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ c)]
          simp
        simpa [arithInterpretationWith, lineLinStep] using hhc
      | add =>
        simp only [arithInterpretationWith_add, map_add, ih]
        sum_ring [lineLinStep, map_add]
      | mul =>
        simp only [arithInterpretationWith_mul, homogeneousComponent_mul_split (le_refl 1),
          Finset.Ico_self, Finset.sum_empty, add_zero, ih]
        sum_ring [lineLinStep, constVal, map_add, map_mul]

private noncomputable def mulSplitSum {n s : ℕ} (p : Program (arithSignature K) n s)
    (k : ℕ) (w : Wire n s) : MvPolynomial (Fin n) K :=
  ∑ g : Fin s, C (mulCoeff p w g) *
    ∑ j ∈ Finset.Ico 1 k,
      MvPolynomial.homogeneousComponent j (wireVal p (mulLhs p g)) *
      MvPolynomial.homogeneousComponent (k - j) (wireVal p (mulRhs p g))

private theorem mulSum_castSucc {n s k : ℕ} (q : Program (arithSignature K) n s)
    (line : Line (arithSignature K) n s) (g' : Fin s) :
    ∑ j ∈ Finset.Ico 1 k,
      MvPolynomial.homogeneousComponent j
        (wireVal (q.gate line) (mulLhs (q.gate line) g'.castSucc)) *
      MvPolynomial.homogeneousComponent (k - j)
        (wireVal (q.gate line) (mulRhs (q.gate line) g'.castSucc)) =
    ∑ j ∈ Finset.Ico 1 k,
      MvPolynomial.homogeneousComponent j (wireVal q (mulLhs q g')) *
      MvPolynomial.homogeneousComponent (k - j) (wireVal q (mulRhs q g')) := by
  simp only [mulLhs, mulRhs, mulArg, Fin.lastCases_castSucc, wireVal, Program.trace_gate_castSucc]

private theorem homogeneousComponent_ge_two_gate_last {n s k : ℕ} (hk : 2 ≤ k)
    (q : Program (arithSignature K) n s) (line : Line (arithSignature K) n s)
    (ih : ∀ w : Wire n s, MvPolynomial.homogeneousComponent k (wireVal q w) = mulSplitSum q k w) :
    MvPolynomial.homogeneousComponent k (wireVal (q.gate line) (.gate (Fin.last s))) =
      mulSplitSum (q.gate line) k (.gate (Fin.last s)) := by
  rw [wireVal, Program.trace_gate_last, mulSplitSum, Fin.sum_univ_castSucc]
  have hcast : ∀ g' : Fin s,
      mulCoeff (q.gate line) (.gate (Fin.last s)) g'.castSucc =
        if isMulGate q g' then lineLinStep q line (linWeight q · (.gate g')) else 0 := fun g' => by
    simp [mulCoeff, isMulGate, linWeight]
  simp_rw [mulSum_castSucc, hcast]
  rcases line with ⟨op, wires⟩
  cases op with
  | const c =>
    have hhc : MvPolynomial.homogeneousComponent k (C c : MvPolynomial (Fin n) K) = 0 := by
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ c),
        ite_eq_right (by omega)]
    simpa [arithInterpretationWith, mulCoeff, isMulGate, lineLinStep] using hhc
  | add =>
    simp only [arithInterpretationWith_add, map_add, ih, mulSplitSum, ← Finset.sum_add_distrib]
    have hlast : mulCoeff (q.gate ⟨.add, wires⟩) (.gate (Fin.last s)) (Fin.last s) = 0 := by
      simp [mulCoeff, isMulGate]
    rw [hlast, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun g' _ => ?_
    cases hmg : isMulGate q g' <;> simp [hmg, mulCoeff, lineLinStep, add_mul]
  | mul =>
    rw [arithInterpretationWith_mul, homogeneousComponent_mul_split (by omega : 1 ≤ k),
      ih (wires 0), ih (wires 1), mulSplitSum, mulSplitSum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun g' _ => ?_
      cases hmg : isMulGate q g'
      · simp [hmg, mulCoeff]
      · simp only [hmg, ↓reduceIte, mulCoeff, lineLinStep, constVal, map_add, map_mul]
        ring
    · have hlast : mulCoeff (q.gate ⟨.mul, wires⟩) (.gate (Fin.last s)) (Fin.last s) = 1 := by
        simp [mulCoeff, isMulGate, linWeight]
      simp [hlast, mulLhs, mulRhs, mulArg, wireVal, Program.trace_gate_castSucc]

private theorem homogeneousComponent_ge_two_wireVal {n s : ℕ}
    (p : Program (arithSignature K) n s) (w : Wire n s) {k : ℕ} (hk : 2 ≤ k) :
    MvPolynomial.homogeneousComponent k (wireVal p w) = mulSplitSum p k w := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      rw [wireVal, Program.trace_input, mulSplitSum,
        MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X K i),
        ite_eq_right (by omega : k ≠ 1), Finset.univ_eq_empty, Finset.sum_empty]
    | gate g => exact g.elim0
  | gate q line ih =>
    cases w using Wire.lastCases with
    | last => exact homogeneousComponent_ge_two_gate_last hk q line ih
    | castSucc w₀ =>
      rw [wireVal, Program.trace_gate_castSucc, ih w₀, mulSplitSum, mulSplitSum,
        Fin.sum_univ_castSucc]
      have hlast : mulCoeff (q.gate line) w₀.castSucc (Fin.last _) = 0 := by
        simp [mulCoeff, linWeight]
      rw [hlast, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun g' _ => ?_
      rw [mulSum_castSucc]
      simp [mulCoeff, isMulGate, linWeight]

/-- Ordered binary parse trees of degree `k` labelled by multiplication gates `g : Fin s` at
internal nodes. -/
inductive PTree (s : ℕ) : ℕ → Type where
  /-- Degree-`1` leaf. -/
  | leaf : PTree s 1
  /-- Internal multiplication node splitting degree `k` into `m` and `k - m`. -/
  | node {k : ℕ} (m : Fin k) (hm : 1 ≤ m.val) (g : Fin s)
      (tl : PTree s m.val) (tr : PTree s (k - m.val)) : PTree s k

private def ptreeOneEquiv (s : ℕ) : PTree s 1 ≃ Unit where
  toFun _ := ()
  invFun _ := .leaf
  left_inv t := by cases t with | leaf => rfl | node m hm _ _ _ => omega
  right_inv _ := rfl

private def ptreeSuccEquiv (s : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    PTree s k ≃ Σ (m : {m : Fin k // 1 ≤ m.val}) (_ : Fin s),
      PTree s m.val.val × PTree s (k - m.val.val) where
  toFun
    | .leaf => absurd hk (by omega)
    | .node m hm g tl tr => ⟨⟨m, hm⟩, g, tl, tr⟩
  invFun | ⟨⟨m, hm⟩, g, tl, tr⟩ => .node m hm g tl tr
  left_inv t := by cases t with | leaf => exact absurd hk (by omega) | node _ _ _ _ _ => rfl
  right_inv | ⟨⟨_, _⟩, _, _, _⟩ => rfl

/-- Finite enumeration of all degree-`k` parse trees over `s` gates. -/
noncomputable def instFintypePTree (s : ℕ) : ∀ k : ℕ, Fintype (PTree s k)
  | 0 => @Fintype.ofIsEmpty (PTree s 0) ⟨fun | .node m _ _ _ _ => m.elim0⟩
  | 1 => Fintype.ofEquiv Unit (ptreeOneEquiv s).symm
  | k + 2 =>
    letI : ∀ m : {m : Fin (k + 2) // 1 ≤ m.val},
        Fintype (PTree s m.val.val × PTree s (k + 2 - m.val.val)) := fun m =>
      @instFintypeProd _ _ (instFintypePTree s m.val.val) (instFintypePTree s (k + 2 - m.val.val))
    letI : Fintype (Σ (m : {m : Fin (k + 2) // 1 ≤ m.val}) (_ : Fin s),
        PTree s m.val.val × PTree s (k + 2 - m.val.val)) := inferInstance
    Fintype.ofEquiv _ (ptreeSuccEquiv s (by omega : 2 ≤ k + 2)).symm
termination_by k => k
decreasing_by
  · exact m.val.isLt
  · have _hm := m.property
    omega

attribute [instance] instFintypePTree

/-- Polynomial value of a parse tree `T : PTree s k` rooted at wire `w` of program `p`. -/
@[expose] noncomputable def PTree.val {n s : ℕ} (p : Program (arithSignature K) n s) :
    {k : ℕ} → PTree s k → Wire n s → MvPolynomial (Fin n) K
  | 1, .leaf, w => MvPolynomial.homogeneousComponent 1 (wireVal p w)
  | _, .node _ _ g tl tr, w =>
      C (mulCoeff p w g) * tl.val p (mulLhs p g) * tr.val p (mulRhs p g)

/-- The degree-`k` (`k ≥ 1`) homogeneous component of `wireVal p w` equals the sum of `T.val p w`
over all binary parse trees `T : PTree s k`. -/
theorem homogeneousComponent_eq_sum_ptree {n s : ℕ}
    (p : Program (arithSignature K) n s) {k : ℕ} (hk : 1 ≤ k) (w : Wire n s) :
    MvPolynomial.homogeneousComponent k (wireVal p w) =
      ∑ T : PTree s k, T.val p w := by
  induction k using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · rw [← (ptreeOneEquiv s).symm.sum_comp, Fintype.sum_unique]
      rfl
    · rw [homogeneousComponent_ge_two_wireVal p w hk2, mulSplitSum,
        ← (ptreeSuccEquiv s hk2).symm.sum_comp, Fintype.sum_sigma]
      simp_rw [Fintype.sum_sigma]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [ptreeSuccEquiv, Equiv.coe_fn_symm_mk]
      have hinner : ∀ m : {m : Fin k // 1 ≤ m.val},
          (∑ x : PTree s m.val.val × PTree s (k - m.val.val),
            (PTree.node m.val m.property g x.1 x.2).val p w) =
          C (mulCoeff p w g) *
            (MvPolynomial.homogeneousComponent m.val.val (wireVal p (mulLhs p g)) *
              MvPolynomial.homogeneousComponent (k - m.val.val) (wireVal p (mulRhs p g))) := by
        intro m
        have hlt := m.val.isLt
        have hm := m.property
        rw [ih m.val.val hlt hm (mulLhs p g),
          ih (k - m.val.val) (by omega) (by omega) (mulRhs p g), Fintype.sum_prod_type]
        sum_ring [PTree.val]
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun j hj =>
          (⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, (Finset.mem_Ico.mp hj).1⟩ : {m : Fin k // 1 ≤ m.val}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => by simpa using congrArg (fun z => z.val.val) h)
        (fun m _ => ⟨m.val.val, Finset.mem_Ico.mpr ⟨m.property, m.val.isLt⟩, by
          ext
          rfl⟩)
        (fun _ _ => rfl)

end Cslib.Circuits.Arithmetic.FormulaWitness.Internal
