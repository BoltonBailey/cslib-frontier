/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.A0PP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.RealifiedTrace
import CslibFrontier.Computability.Circuit.Quantum.PhaseOracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Phase-Oracle `QMA` Containment (`QMA^{languagePhaseOracle A} ⊆ A₀PP^A ⊆ PP^A`)

For any classical Boolean oracle `A : Set (List Bool)`, the canonical **diagonal phase oracle**
`Cslib.Quantum.languagePhaseOracle A : UnitaryOracle` acts on each `k`-qubit basis state `|x⟩` as
`(-1)^{[List.ofFn x ∈ A]} |x⟩`. Because every arity `languagePhaseOracle A k` is real, diagonal,
and self-inverse, every well-formed phase-oracle query flips only the path sign bit in the signed
Feynman path sum ([Fortnow and Rogers][FortnowRogers1999]).

Instantiating the shared realification and trace-of-powers engine in
`CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.RealifiedTrace` yields:
* `Cslib.Quantum.re_trace_phaseRealAcceptOp_pow_bounds`: finite-instance eigenvalue gap
  `c^d ≤ Re Tr(Q_x^d) ≤ 2^{m + 1} s^d`.
* `Cslib.Complexity.phaseTraceGap_mem_GapPWithOracle`: `phaseTraceGap ∈ GapP^A`.
* `Cslib.Complexity.QMA_phaseOracle_subset_A0PPWithOracle`: `QMA^{languagePhaseOracle A} ⊆ A₀PP^A`.
* `Cslib.Complexity.QMA_phaseOracle_subset_PPWithOracle`: `QMA^{languagePhaseOracle A} ⊆ PP^A`.
* `Cslib.Complexity.QMA_phaseOracle_subset_A0PP_of_mem_P`,
  `Cslib.Complexity.QMA_phaseOracle_empty_subset_A0PP`,
  `Cslib.Complexity.QMA_phaseOracle_subset_PSPACE`: unrelativized and `PSPACE` corollaries.

## Main definitions

* `Cslib.Quantum.languagePhaseOracleDiag`, `Cslib.Quantum.languagePhaseOracle`: canonical diagonal
  phase oracle `U_A |x⟩ = (-1)^{[x ∈ A]} |x⟩` induced by a classical language oracle `A`.
* `Cslib.Quantum.phaseQueryFlip`, `Cslib.Quantum.phaseRealHadamardCount`: phase-query sign flip
  predicate and realified Hadamard count.
* `Cslib.Quantum.phaseRealAcceptOp`, `Cslib.Quantum.phaseTraceGap`: realified acceptance operator
  and closed-path trace gap for phase-oracle verifier families.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
* [D. Aharonov, *A simple proof that Toffoli and Hadamard are quantum universal*][Aharonov2003]
* [L. Fortnow, J. Rogers, *Complexity limitations on quantum computation*][FortnowRogers1999]
* [C. Marriott, J. Watrous, *Quantum Arthur–Merlin games*][MarriottWatrous2005]
* [M. Vyalyi, *QMA = PP implies that PP contains PH*][Vyalyi2003], ECCC TR03-021
-/

public section

namespace Cslib.Quantum

open Finset Matrix Module Turing.MultiTapeTM

/-! ### Canonical diagonal phase oracle for a classical language -/

/-- Diagonal phase entry `(-1)^{[List.ofFn x ∈ A]}` for a `k`-qubit computational basis state `x`
against classical language oracle `A : Set (List Bool)`. -/
@[expose] noncomputable def languagePhaseOracleDiag (A : Set (List Bool)) (k : ℕ)
    (x : Fin k → Bool) : ℂ :=
  open Classical in
  if List.ofFn x ∈ A then -1 else 1

private theorem languagePhaseOracleDiag_mul_self (A : Set (List Bool)) (k : ℕ) (x : Fin k → Bool) :
    languagePhaseOracleDiag A k x * languagePhaseOracleDiag A k x = 1 := by
  unfold languagePhaseOracleDiag
  split_ifs <;> norm_num

private theorem star_languagePhaseOracleDiag (A : Set (List Bool)) (k : ℕ) (x : Fin k → Bool) :
    star (languagePhaseOracleDiag A k x) = languagePhaseOracleDiag A k x := by
  unfold languagePhaseOracleDiag
  split_ifs <;> simp

private theorem im_languagePhaseOracleDiag (A : Set (List Bool)) (k : ℕ) (x : Fin k → Bool) :
    (languagePhaseOracleDiag A k x).im = 0 := by
  unfold languagePhaseOracleDiag
  split_ifs <;> simp

/-- The diagonal phase matrix `Matrix.diagonal (languagePhaseOracleDiag A k)` is unitary. -/
theorem diagonal_languagePhaseOracleDiag_mem_unitaryGroup (A : Set (List Bool)) (k : ℕ) :
    Matrix.diagonal (languagePhaseOracleDiag A k) ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext y x
  by_cases hyx : y = x
  · subst hyx
    simp [star_languagePhaseOracleDiag, languagePhaseOracleDiag_mul_self]
  · simp [hyx]

/-- **Canonical diagonal phase oracle** `U_A : UnitaryOracle` associated with a classical Boolean
language oracle `A : Set (List Bool)`: at each arity `k`, `languagePhaseOracle A k` maps each
basis state `|x⟩` to `(-1)^{[List.ofFn x ∈ A]} |x⟩`. -/
@[expose] noncomputable def languagePhaseOracle (A : Set (List Bool)) : UnitaryOracle :=
  fun k => ⟨Matrix.diagonal (languagePhaseOracleDiag A k),
    diagonal_languagePhaseOracleDiag_mem_unitaryGroup A k⟩

/-- Matrix entry specification of `languagePhaseOracle A k`. -/
@[simp] theorem languagePhaseOracle_apply (A : Set (List Bool)) (k : ℕ) (y x : Fin k → Bool) :
    (languagePhaseOracle A k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x =
      if y = x then languagePhaseOracleDiag A k x else 0 := by
  change Matrix.diagonal (languagePhaseOracleDiag A k) y x = _
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp [hyx]

/-- Every arity of `languagePhaseOracle A` is self-inverse (`U_A⁻¹ = U_A`). -/
@[simp] theorem languagePhaseOracle_inv (A : Set (List Bool)) (k : ℕ) :
    (languagePhaseOracle A k)⁻¹ = languagePhaseOracle A k := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  change Matrix.diagonal (languagePhaseOracleDiag A k) *
      Matrix.diagonal (languagePhaseOracleDiag A k) = 1
  rw [Matrix.diagonal_mul_diagonal]
  ext y x
  by_cases hyx : y = x
  · subst hyx
    simp [languagePhaseOracleDiag_mul_self]
  · simp [hyx]

/-- Against the empty oracle `∅`, `languagePhaseOracle ∅` is the identity unitary at every arity. -/
@[simp] theorem languagePhaseOracle_empty (k : ℕ) :
    languagePhaseOracle (∅ : Set (List Bool)) k = 1 := by
  apply Subtype.ext
  ext y x
  simp only [languagePhaseOracle_apply, languagePhaseOracleDiag, Set.mem_empty_iff_false,
    ↓reduceIte, Submonoid.coe_one, Matrix.one_apply]

/-- Action of `languagePhaseOracle A k` on a computational basis state `ket x`. -/
theorem unitaryEquiv_languagePhaseOracle_ket (A : Set (List Bool)) (k : ℕ) (x : Fin k → Bool) :
    unitaryEquiv (languagePhaseOracle A k) (ket x) = languagePhaseOracleDiag A k x • ket x := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
  · by_cases hyx : y = x <;> simp [hyx, ket_apply]
  · intro z _ hzx
    simp [ket_apply, hzx]
  · simp

/-- Whether a phase-oracle query `q` negates the amplitude of basis state `s`: true iff `q`'s
optional control qubit (if present) is `true` in `s` and the word extracted along `q.wires`
belongs to `A`. -/
@[expose] noncomputable def phaseQueryFlip (A : Set (List Bool)) (q : UnitaryOracleQueryCode)
    (s : List Bool) : Bool :=
  open Classical in
  q.ctrl.elim true (fun c => s.getD c false) &&
    decide ((q.wires.map fun w => s.getD w false) ∈ A)

private theorem im_languagePhaseOracle_eq_zero (A : Set (List Bool)) (k : ℕ) (y x : Fin k → Bool) :
    ((languagePhaseOracle A k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0 := by
  rw [languagePhaseOracle_apply]
  split_ifs
  · exact im_languagePhaseOracleDiag A k x
  · exact Complex.zero_im

/-- Exact action of a well-formed unitary-oracle query `q` against `languagePhaseOracle A` on any
computational basis state `ket x`: it multiplies `ket x` by `-1` when `phaseQueryFlip A q` holds
and leaves `ket x` unchanged otherwise. -/
theorem eval_query_languagePhaseOracle_ket {m : ℕ} (A : Set (List Bool))
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed m) (x : Fin m → Bool) :
    (q.toPlacedGate (languagePhaseOracle A) hq).eval (ket x) =
      (if phaseQueryFlip A q (List.ofFn x) then (-1 : ℂ) else 1) • ket x := by
  rw [UnitaryOracleQueryCode.eval_toPlacedGate_ket, languagePhaseOracle_inv, Bool.cond_self]
  cases hc : q.ctrl.elim true (fun c => (List.ofFn x).getD c false)
  · simp only [phaseQueryFlip, hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul]
  · have hwires : q.wires.map (fun w => (List.ofFn x).getD w false) =
        List.ofFn (x ∘ UnitaryOracleQueryCode.targetEmb hq) :=
      List.ext_getElem (by simp) fun i hi₁ hi₂ => by
        simp only [List.length_ofFn] at hi₂
        have hwi : q.wires[i] < m := hq.2.1 _ (List.getElem_mem hi₂)
        simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply,
          List.getD_ofFn_of_lt x hwi false]
        rfl
    rw [ite_eq_left rfl]
    ext y
    rw [unitaryEquiv_place_of_diagonal (q.targetEmb hq) (languagePhaseOracle A q.wires.length)
      (languagePhaseOracleDiag A q.wires.length) rfl (ket x) y,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl, mul_one, languagePhaseOracleDiag, phaseQueryFlip, hc, Bool.true_and,
        hwires]
      by_cases hm : List.ofFn (y ∘ q.targetEmb hq) ∈ A <;> simp [hm]
    · simp [hyx]

/-! ### Phase-oracle specialization of the shared realified trace engine -/

/-- Number of Hadamard gates in the realified circuit obtained from `codes`: alias of
`Cslib.Quantum.realHadamardCount`. -/
abbrev phaseRealHadamardCount : UnitaryOracleCircuit → ℕ := realHadamardCount

private noncomputable def phaseQueryAction (A : Set (List Bool)) (q : UnitaryOracleQueryCode)
    (s : List Bool) : List Bool × Bool :=
  (s, phaseQueryFlip A q s)

private theorem phaseQueryAction_length (A : Set (List Bool)) (q : UnitaryOracleQueryCode)
    (s : List Bool) : (phaseQueryAction A q s).1.length = s.length :=
  rfl

private theorem eval_query_languagePhaseOracle_monomial (A : Set (List Bool)) {k : ℕ}
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (x : Fin k → Bool) :
    ∃ x' : Fin k → Bool,
      List.ofFn x' = (phaseQueryAction A q (List.ofFn x)).1 ∧
      (q.toPlacedGate (languagePhaseOracle A) hq).eval (ket x) =
        (if (phaseQueryAction A q (List.ofFn x)).2 then (-1 : ℂ) else 1) • ket x' :=
  ⟨x, rfl, eval_query_languagePhaseOracle_ket A q hq x⟩

/-- **Realified acceptance operator** `Q_x = B_x† B_x` on `m + 1` witness qubits for a uniform
unitary-oracle verifier `V` querying `languagePhaseOracle A` on input `x`. -/
noncomputable def phaseRealAcceptOp (V : UniformUnitaryOracleVerifierFamily)
    (A : Set (List Bool)) (x : List Bool) :
    Qubits ((V.description x.length).witnessLength + 1) →ₗ[ℂ]
      Qubits ((V.description x.length).witnessLength + 1) :=
  realAcceptOp V (languagePhaseOracle A) x

/-- The realified acceptance operator `phaseRealAcceptOp V A x` is positive. -/
theorem isPositive_phaseRealAcceptOp (V : UniformUnitaryOracleVerifierFamily)
    (A : Set (List Bool)) (x : List Bool) : (phaseRealAcceptOp V A x).IsPositive :=
  isPositive_realAcceptOp V (languagePhaseOracle A) x

/-- On any real-encoded witness `realEncode ψ`, the quadratic form of `phaseRealAcceptOp V A x`
equals the acceptance probability `V.acceptProb (languagePhaseOracle A) x ψ`. -/
theorem re_inner_phaseRealAcceptOp_realEncode (V : UniformUnitaryOracleVerifierFamily)
    (A : Set (List Bool)) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) :
    RCLike.re (inner ℂ (realEncode ψ) (phaseRealAcceptOp V A x (realEncode ψ))) =
      V.acceptProb (languagePhaseOracle A) x ψ :=
  re_inner_realAcceptOp_realEncode V (languagePhaseOracle A)
    (im_languagePhaseOracle_eq_zero A) x ψ

/-- Soundness lifts from `m`-qubit witnesses to every unit state on the `(m + 1)`-qubit realified
witness space by decomposing `Φ = realEncode ψR + i • realEncode ψI`. -/
theorem re_inner_phaseRealAcceptOp_le (V : UniformUnitaryOracleVerifierFamily)
    (A : Set (List Bool)) (x : List Bool) {s : ℝ}
    (hs : ∀ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 → V.acceptProb (languagePhaseOracle A) x ψ ≤ s)
    (Φ : Qubits ((V.description x.length).witnessLength + 1)) (hΦ : ‖Φ‖ = 1) :
    RCLike.re (inner ℂ Φ (phaseRealAcceptOp V A x Φ)) ≤ s :=
  re_inner_realAcceptOp_le V (languagePhaseOracle A) (im_languagePhaseOracle_eq_zero A) x hs Φ hΦ

/-- **Closed-path trace gap** of a phase-oracle verifier `V` on input `x` and exponent `d`: the
integer `2^{hd} Re Tr(Q_x^d)` computed as a sum over closed paths of length `d` through `(m + 1)`-
bit realified witness strings of products of pair gaps. -/
noncomputable def phaseTraceGap (V : UniformUnitaryOracleVerifierFamily)
    (A : Set (List Bool)) (x : List Bool) (d : ℕ) : ℤ :=
  realTraceGap (phaseQueryAction A) V x d

/-- **`Re Tr(Q_x^d) = phaseTraceGap V A x d / 2^{hd}`**: exact trace-of-powers identity for the
realified acceptance operator of a phase-oracle verifier. -/
theorem re_trace_phaseRealAcceptOp_pow (V : UniformUnitaryOracleVerifierFamily)
    (A : Set (List Bool)) (x : List Bool) (d : ℕ) :
    RCLike.re (LinearMap.trace ℂ _ (phaseRealAcceptOp V A x ^ d)) =
      (phaseTraceGap V A x d : ℝ) /
        2 ^ (phaseRealHadamardCount (V.description x.length).instructions * d) :=
  re_trace_realAcceptOp_pow V (languagePhaseOracle A) (phaseQueryAction A)
    (phaseQueryAction_length A) (eval_query_languagePhaseOracle_monomial A) x d

/-- **Completeness trace-power bound**: if some unit witness is accepted with probability at least
`c ≥ 0`, then `c^d * 2^{hd} ≤ phaseTraceGap V A x d`. -/
theorem pow_mul_le_phaseTraceGap (V : UniformUnitaryOracleVerifierFamily)
    (A : Set (List Bool)) (x : List Bool) {c : ℝ} (hc : 0 ≤ c)
    (h : ∃ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 ∧ c ≤ V.acceptProb (languagePhaseOracle A) x ψ) (d : ℕ) :
    c ^ d * 2 ^ (phaseRealHadamardCount (V.description x.length).instructions * d) ≤
      phaseTraceGap V A x d :=
  pow_mul_le_realTraceGap V (languagePhaseOracle A) (im_languagePhaseOracle_eq_zero A)
    (phaseQueryAction A) (phaseQueryAction_length A) (eval_query_languagePhaseOracle_monomial A)
    x hc h d

/-- **Soundness trace-power bound**: if every unit witness is accepted with probability at most `s`,
then `phaseTraceGap V A x d ≤ 2^{m + 1} * s^d * 2^{hd}`. -/
theorem phaseTraceGap_le (V : UniformUnitaryOracleVerifierFamily)
    (A : Set (List Bool)) (x : List Bool) {s : ℝ}
    (h : ∀ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 → V.acceptProb (languagePhaseOracle A) x ψ ≤ s) (d : ℕ) :
    (phaseTraceGap V A x d : ℝ) ≤
      2 ^ ((V.description x.length).witnessLength + 1) * s ^ d *
        2 ^ (phaseRealHadamardCount (V.description x.length).instructions * d) :=
  realTraceGap_le V (languagePhaseOracle A) (im_languagePhaseOracle_eq_zero A)
    (phaseQueryAction A) (phaseQueryAction_length A) (eval_query_languagePhaseOracle_monomial A)
    x h d

/-- **Nonnegativity of `phaseTraceGap`**: since `phaseRealAcceptOp V A x` is positive, every power
has nonnegative integer trace gap. -/
theorem phaseTraceGap_nonneg (V : UniformUnitaryOracleVerifierFamily)
    (A : Set (List Bool)) (x : List Bool) (d : ℕ) :
    0 ≤ phaseTraceGap V A x d :=
  realTraceGap_nonneg V (languagePhaseOracle A) (im_languagePhaseOracle_eq_zero A)
    (phaseQueryAction A) (phaseQueryAction_length A) (eval_query_languagePhaseOracle_monomial A) x d

/-- **Two-sided trace-of-powers eigenvalue gap** for a phase-oracle verifier on a finite instance
`x`: if some unit witness achieves acceptance probability `≥ c ≥ 0` and every unit witness achieves
acceptance probability `≤ s`, then `c^d ≤ Re Tr(Q_x^d) ≤ 2^{m + 1} s^d`. -/
theorem re_trace_phaseRealAcceptOp_pow_bounds (V : UniformUnitaryOracleVerifierFamily)
    (A : Set (List Bool)) (x : List Bool) {c s : ℝ} (hc : 0 ≤ c)
    (hcomp : ∃ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 ∧ c ≤ V.acceptProb (languagePhaseOracle A) x ψ)
    (hsound : ∀ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 → V.acceptProb (languagePhaseOracle A) x ψ ≤ s) (d : ℕ) :
    c ^ d ≤ RCLike.re (LinearMap.trace ℂ _ (phaseRealAcceptOp V A x ^ d)) ∧
      RCLike.re (LinearMap.trace ℂ _ (phaseRealAcceptOp V A x ^ d)) ≤
        2 ^ ((V.description x.length).witnessLength + 1) * s ^ d :=
  re_trace_realAcceptOp_pow_bounds V (languagePhaseOracle A) (im_languagePhaseOracle_eq_zero A)
    (phaseQueryAction A) (phaseQueryAction_length A) (eval_query_languagePhaseOracle_monomial A)
    x hc hcomp hsound d

end Cslib.Quantum

namespace Cslib.Complexity

open Finset Probability Quantum _root_.Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-! ### `FP^A` certification for `phaseQueryAction` -/

private def phaseQueryProg (p : UnitaryOracleQueryCode × List Bool) :
    WordQueryComp Unit (List Bool × Bool) :=
  let q := p.1
  let s := p.2
  if q.ctrl.elim true (fun c => s.getD c false) then
    (fun ans => (s, ans)) <$> queryBit (q.wires.map fun w => s.getD w false)
  else pure (s, false)

private theorem interpret_phaseQueryProg (A : Set (List Bool)) (q : UnitaryOracleQueryCode)
    (s : List Bool) :
    OracleComp.interpret (m := Id) (languageOracle A) (phaseQueryProg (q, s)) =
      phaseQueryAction A q s := by
  dsimp only [phaseQueryProg, phaseQueryAction, phaseQueryFlip]
  cases q.ctrl.elim true (fun c => s.getD c false)
  · rfl
  · rw [ite_eq_left rfl, OracleComp.interpret_map, Bool.true_and]
    exact congrArg (s, ·) (interpret_queryBit A _)

private theorem length_phaseQueryProg_le (q : UnitaryOracleQueryCode) (s : List Bool)
    (res : List Bool × Bool)
    (hres : res ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (phaseQueryProg (q, s)))) :
    res.1.length ≤ s.length := by
  dsimp only [phaseQueryProg] at hres
  split_ifs at hres with h
  · rw [OracleComp.interpret_map] at hres
    obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    exact le_rfl
  · rw [OracleComp.interpret_pure] at hres
    exact (OracleComp.eq_of_mem_supportWith_pure hres) ▸ le_rfl

private theorem isOraclePPTOn_phaseQueryProg :
    IsOraclePPTOn (encProd encUnitaryOracleQueryCode encBits) (encProd encBits encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (phaseQueryProg p)) := by
  open scoped UnitaryOracleQueryCode in
  have hstep_eq (p : UnitaryOracleQueryCode × List Bool) :
      OracleComp.interpret ProbOracleComp.query (phaseQueryProg p) =
      if p.1.ctrl.elim true (fun c => p.2.getD c false) then
        (fun ans => (p.2, ans)) <$>
          OracleComp.interpret ProbOracleComp.query
            (queryBit (p.1.wires.map fun w => p.2.getD w false))
      else pure (p.2, false) := by
    rcases p with ⟨q, s⟩
    dsimp only [phaseQueryProg]
    cases q.ctrl.elim true (fun c => s.getD c false)
    · simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure]
    · simp only [↓reduceIte, OracleComp.interpret_map]
  simp only [hstep_eq]
  exact IsOraclePPTOn.cond (by polytime)
    ((isOraclePPTOn_queryBit (by polytime)).map_with (by polytime))
    (by polytime : ComputableInPolyTime
      (fun p : UnitaryOracleQueryCode × List Bool => (p.2, false))
      (encProd encUnitaryOracleQueryCode encBits) (encProd encBits encBool)).isOraclePPTOn

/-! ### `GapP^A`, `A₀PP^A`, `PP^A`, and `PSPACE` containment for phase-oracle `QMA` -/

/-- **The closed-path trace gap of a phase-oracle verifier is a `GapP^A` function** of the instance
for every polynomial-time unary exponent `d`, mirroring `Cslib.Complexity.traceGap_mem_GapP`. -/
theorem phaseTraceGap_mem_GapPWithOracle (A : Set (List Bool))
    (V : UniformUnitaryOracleVerifierFamily) {d : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) :
    (fun a => phaseTraceGap V A (enc a) (d a)) ∈ GapPWithOracle A enc :=
  realTraceGap_mem_GapPWithOracle A V (phaseQueryAction A) phaseQueryProg
    isOraclePPTOn_phaseQueryProg length_phaseQueryProg_le (interpret_phaseQueryProg A) hd

/-- **`QMA^{languagePhaseOracle A} ⊆ A₀PP^A`** [Vyalyi][Vyalyi2003],
[Marriott and Watrous][MarriottWatrous2005],
[Aaronson and Kuperberg][AaronsonKuperberg2007]: for every classical Boolean oracle
`A : Set (List Bool)` encoded as the canonical diagonal phase oracle `languagePhaseOracle A`, every
language in `QMAWithUnitaryOracle (languagePhaseOracle A) enc` lies in `A0PPWithOracle A enc`. -/
theorem QMA_phaseOracle_subset_A0PPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    QMAWithUnitaryOracle (languagePhaseOracle A) enc ⊆ A0PPWithOracle A enc :=
  QMAWithUnitaryOracle_subset_A0PPWithOracle_of_realMonomial A (languagePhaseOracle A)
    (im_languagePhaseOracle_eq_zero A) (phaseQueryAction A) (phaseQueryAction_length A)
    (eval_query_languagePhaseOracle_monomial A) phaseQueryProg isOraclePPTOn_phaseQueryProg
    length_phaseQueryProg_le (interpret_phaseQueryProg A) enc

/-- **`QMA^{languagePhaseOracle A} ⊆ PP^A`**: immediate corollary of
`QMA^{languagePhaseOracle A} ⊆ A₀PP^A` and `A₀PP^A ⊆ PP^A`. -/
theorem QMA_phaseOracle_subset_PPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    QMAWithUnitaryOracle (languagePhaseOracle A) enc ⊆ PPWithOracle A enc :=
  (QMA_phaseOracle_subset_A0PPWithOracle A enc).trans (A0PPWithOracle_subset_PPWithOracle A enc)

/-- **Polynomial-time phase oracles collapse to `A₀PP`**: whenever `A ∈ P`, every language in
`QMAWithUnitaryOracle (languagePhaseOracle A) enc` lies in unrelativized `A₀PP`. -/
theorem QMA_phaseOracle_subset_A0PP_of_mem_P {A : Set (List Bool)} (hA : A ∈ P encBits)
    (enc : α ↪ List Bool) : QMAWithUnitaryOracle (languagePhaseOracle A) enc ⊆ A0PP enc := by
  rw [← A0PPWithOracle_eq_A0PP hA enc]
  exact QMA_phaseOracle_subset_A0PPWithOracle A enc

/-- **Unrelativized corollary (`A = ∅`)**: every language in
`QMAWithUnitaryOracle (languagePhaseOracle ∅)` lies in `A₀PP`. -/
theorem QMA_phaseOracle_empty_subset_A0PP (enc : α ↪ List Bool) :
    QMAWithUnitaryOracle (languagePhaseOracle (∅ : Set (List Bool))) enc ⊆ A0PP enc :=
  QMA_phaseOracle_subset_A0PP_of_mem_P ⟨fun _ => false, .const false, fun _ => by simp⟩ enc

/-- **`QMA^{languagePhaseOracle A} ⊆ PSPACE` whenever `A ∈ PSPACE`**: follows from
`QMA^{languagePhaseOracle A} ⊆ A₀PP^A ⊆ PP^A ⊆ PSPACE`. -/
theorem QMA_phaseOracle_subset_PSPACE {A : Set (List Bool)} (hA : A ∈ PSPACE encBits)
    (enc : α ↪ List Bool) : QMAWithUnitaryOracle (languagePhaseOracle A) enc ⊆ PSPACE enc :=
  (QMA_phaseOracle_subset_A0PPWithOracle A enc).trans (A0PPWithOracle_subset_PSPACE hA enc)

end Cslib.Complexity
