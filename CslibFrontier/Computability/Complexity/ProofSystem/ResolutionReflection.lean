/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ProofSystem.Resolution
public import CslibFrontier.Logics.Propositional.ExtendedFrege.Reflection
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Logics.Propositional.ExtendedFrege.FormulaCircuit
import CslibFrontier.Logics.Propositional.ExtendedFrege.ResolutionReflection

/-!
# Explicit Resolution Verifier Circuit Family and Reflection-Based `EF` Simulation of Resolution

Bridges the explicit `O((n + m + s + 1) ^ 8)` Extended Frege (`EF`) proofs of `RFN(Resolution)`
(`EF.derivableInSize_rfnResolution`) and the formula-to-De-Morgan-circuit compiler
(`EF.compileFormula`, `EF.exists_frege_circuitExt_imp_compileFormula`) to Cook–Reckhow
`Resolution.proofSystem`:

1. Compiles `resProofValidFormula` via `EF.compileFormula` (with `Circuit.oneGate` handling the
   degenerate `n = 0` and `L < 2 * n` regimes) to obtain a sound, complete, polynomial-size De
   Morgan verifier circuit family
   `EF.resVerifierCircuitFamily : EF.VerifierCircuitFamily Resolution.proofSystem`.
2. Constructs explicit `O((n + m + L + 1) ^ 15)` `EF` proofs of
   `rfnFormula (resVerifierCircuit n m L)` (`EF.hasPolyReflection_resVerifierCircuitFamily`).
3. Instantiates `EF.proofSystem_simulates_of_hasPolyReflection` on `resVerifierCircuitFamily` to
   obtain the non-uniform simulation `EF.proofSystem.Simulates Resolution.proofSystem`
   (`EF.proofSystem_simulates_resolution`).

## Scope and citation note

`EF.proofSystem_simulates_resolution` proves the **non-uniform simulation**
`EF.proofSystem.Simulates Resolution.proofSystem` (existence of polynomial-size `EF` refutations
for every `Resolution` refutation) as an intermediate non-uniform step following the
reflection-based proof architecture of [Cook1975], [CookReckhow1979], [Krajicek1995], and
[Krajicek2019]. It does **not** prove the stronger uniform polynomial-time simulation
(`EF.proofSystem.PSimulates Resolution.proofSystem`) of [CookReckhow1979] / [Cook1975], which
remains open (as in `CslibFrontier.Logics.Propositional.ExtendedFrege.Reflection`, since
`resVerifierCircuitFamily` and `proofSystem_simulates_of_hasPolyReflection` do not construct a
polynomial-time proof-translation Turing machine). Paper citations identify the classical sources
of this reflection-to-simulation architecture; specific theorem-level locators in those texts were
not directly consulted.

## Main definitions

* `Cslib.Logic.PL.EF.resVerifierCircuit`: explicit De Morgan verifier circuit compiling
  `resProofValidFormula`.
* `Cslib.Logic.PL.EF.resVerifierCircuitFamily`: `EF.VerifierCircuitFamily Resolution.proofSystem`.

## Main results

* `Cslib.Logic.PL.EF.hasPolyReflection_resVerifierCircuitFamily`: explicit polynomial-size `EF`
  reflection (`HasPolyReflection`) for `resVerifierCircuitFamily`.
* `Cslib.Logic.PL.EF.proofSystem_simulates_resolution`: non-uniform simulation step
  `EF.proofSystem.Simulates Resolution.proofSystem` (distinct from uniform `PSimulates`).

## References

* [S. A. Cook, *Feasibly constructive proofs and the propositional calculus*][Cook1975]
* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
* [J. Krajíček, *Bounded arithmetic, propositional logic, and complexity theory*][Krajicek1995]
* [J. Krajíček, *The Cook-Reckhow definition*][Krajicek2019]
-/

public section

namespace Cslib.Logic.PL.EF

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Encoding Frege Formula

/-! ### Forward-order encoding and verifier circuit family -/

private theorem eval_resProofValidFormula_of_isProof {n m s : ℕ} (hs : 0 < s)
    {φ : CNF ℕ} {ls' : List (Clause ℕ)} (hlen : φ.length = m)
    (hs_len : ([] :: ls').reverse.length = s) (hvars : ∀ v ∈ φ.vars, v < n)
    (hpf : φ.IsProof ([] :: ls')) :
    let fwd := ([] :: ls').reverse
    let α₀ : ResRFNVar n m s → Bool := fun
      | .posInit j i => decide ((i.val, true) ∈ φ.getD j.val [])
      | .negInit j i => decide ((i.val, false) ∈ φ.getD j.val [])
      | .posLine t i => decide ((i.val, true) ∈ fwd.getD t.val [])
      | .negLine t i => decide ((i.val, false) ∈ fwd.getD t.val [])
      | _ => false
    (resProofValidFormula n m s hs).eval α₀ = true := by
  subst hs_len
  intro fwd α₀
  simp only [resProofValidFormula, Proposition.eval_and_bool, Bool.and_eq_true, eval_andList,
    List.all_eq_true, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun t => ?_, (eval_resEmptyLineFormula _ α₀).2 fun i => by simp [α₀, fwd]⟩
  simp only [resStepValidFormula, Proposition.eval_or_bool, Bool.or_eq_true, eval_orList,
    List.any_eq_true, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
  rcases hpf.forward_step t.val t.isLt with hmem | ⟨a, b, ha, hb, v, hv₁, -, hres⟩
  · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.1 hmem
    refine Or.inl ⟨_, ⟨⟨j, hlen ▸ hj⟩, rfl⟩, (eval_resSameClause _ _ _ _ α₀).2 fun i => ?_⟩
    simp only [α₀, List.getD_eq_getElem φ [] hj, List.getD_eq_getElem fwd [] t.isLt, fwd, hj_eq]
    exact ⟨id, id⟩
  · have hv_lt : v < n := hvars v (hpf.fst_mem_vars (List.mem_reverse.1 (List.getElem_mem _)) hv₁)
    refine Or.inr ⟨_, ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨v, hv_lt⟩, rfl⟩,
      (eval_resIsResolventOf _ _ _ _ _ _ _ α₀).2 ?_⟩
    simp only [α₀, List.getD_eq_getElem fwd [] t.isLt,
      List.getD_eq_getElem fwd [] (ha.trans t.isLt), List.getD_eq_getElem fwd [] (hb.trans t.isLt),
      fwd, decide_eq_true_eq, hres, Clause.mem_resolvent]
    refine ⟨fun h => Or.inl ⟨h, by simp⟩, fun h => Or.inr ⟨h, by simp⟩, fun i hi => ?_⟩
    have hne : i.val ≠ v := fun h => hi (Fin.ext h)
    grind

private theorem mul_div_mul_le (n L : ℕ) : 2 * (L / (2 * n)) * n ≤ L := by
  rw [mul_right_comm, mul_comm]
  exact Nat.div_mul_le_self L (2 * n)

private def resInputIdx (n m L : ℕ) (hn : 0 < n) (hL : 2 * n ≤ L) :
    ResRFNVar n m (L / (2 * n)) → Fin (2 * m * n + L)
  | .posInit j i => Fin.castAdd L ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩
  | .negInit j i => Fin.castAdd L ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩
  | .posLine t i => Fin.natAdd (2 * m * n)
      ⟨2 * (t.val * n + i.val), (matPosIdx_lt t i).trans_le (mul_div_mul_le n L)⟩
  | .negLine t i => Fin.natAdd (2 * m * n)
      ⟨2 * (t.val * n + i.val) + 1, (matNegIdx_lt t i).trans_le (mul_div_mul_le n L)⟩
  | .val _ | .extValid | .extSat | .extLine _ => ⟨0, by omega⟩

private def resToRfn (n m L : ℕ) : ResRFNVar n m (L / (2 * n)) → RFNVar n m L
  | .posInit j i => .pos j i
  | .negInit j i => .neg j i
  | .posLine t i => .proofBit
      ⟨2 * (t.val * n + i.val), (matPosIdx_lt t i).trans_le (mul_div_mul_le n L)⟩
  | .negLine t i => .proofBit
      ⟨2 * (t.val * n + i.val) + 1, (matNegIdx_lt t i).trans_le (mul_div_mul_le n L)⟩
  | .val i => .val i
  | .extValid => .ext 0
  | .extSat => .ext 1
  | .extLine t => .ext (t.val + 2)

private theorem resToRfn_injective (n m L : ℕ) : Function.Injective (resToRfn n m L) := by
  have hpair {t₁ t₂ : Fin (L / (2 * n))} {i₁ i₂ : Fin n}
      (hq : t₁.val * n + i₁.val = t₂.val * n + i₂.val) : t₁ = t₂ ∧ i₁ = i₂ := by
    have ht : t₁.val = t₂.val := by nlinarith [i₁.isLt, i₂.isLt]
    exact ⟨Fin.ext ht, Fin.ext (by nlinarith)⟩
  intro a b h
  cases a <;> cases b <;>
    simp only [resToRfn, RFNVar.pos.injEq, RFNVar.neg.injEq, RFNVar.val.injEq,
      RFNVar.proofBit.injEq, RFNVar.ext.injEq, Fin.mk.injEq, reduceCtorEq] at h
  all_goals first
    | rfl
    | omega
    | exact congrArg₂ _ h.1 h.2
    | exact congrArg _ (Fin.ext (by omega))
    | exact And.elim (fun ht hi => congrArg₂ _ ht hi) (hpair (by omega))

private theorem rfnWire_resInputIdx {n m L g : ℕ} (hn : 0 < n) (hL : 2 * n ≤ L)
    {v : ResRFNVar n m (L / (2 * n))} (hv : v ∈ (resProofValidFormula n m (L / (2 * n))
      (Nat.div_pos hL (by omega))).atoms) :
    rfnWire (n := n) (m := m) (L := L) (g := g) (.input (resInputIdx n m L hn hL v)) =
      resToRfn n m L v := by
  cases v with
  | posInit j i | negInit j i =>
    have hdiv : (j.val * n + i.val) / n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero]
    simp only [resInputIdx, resToRfn, rfnWire, Fin.val_castAdd, matPosIdx_lt j i, matNegIdx_lt j i,
      ↓reduceDIte, show (2 * (j.val * n + i.val)) / 2 = j.val * n + i.val by omega,
      show (2 * (j.val * n + i.val) + 1) / 2 = j.val * n + i.val by omega,
      hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt, Fin.eta]
    split_ifs <;> first | rfl | omega
  | posLine t i | negLine t i => simp [resInputIdx, resToRfn, rfnWire]
  | val _ | extValid | extSat | extLine _ => cases isResBitVar_of_mem_atoms_proofValid hv

/-- **Explicit De Morgan verifier circuit for Resolution**: for `0 < n` and `2 * n ≤ L`, compiles
`resProofValidFormula n m (L / (2 * n))` into a De Morgan circuit on `(mbits, w)` checking that `w`
encodes a valid `L / (2 * n)`-line Resolution refutation of the bit-matrix CNF `mbits`; for
`n = 0, 0 < m` (where every encoded clause is empty), outputs `true`; otherwise outputs `false`. -/
def resVerifierCircuit (n m L : ℕ) : Circuit Boolean.signature (2 * m * n + L) 1 :=
  if hn : 0 < n then
    if hL : 2 * n ≤ L then
      compileFormula ((resProofValidFormula n m (L / (2 * n)) (Nat.div_pos hL (by omega))).subst
        (var ∘ resInputIdx n m L hn hL))
    else
      Circuit.oneGate (Boolean.Op.const false) Fin.elim0
  else if 0 < m then
    Circuit.oneGate (Boolean.Op.const true) Fin.elim0
  else
    Circuit.oneGate (Boolean.Op.const false) Fin.elim0

private theorem resVerifierCircuit_sound (n m L : ℕ) :
    IsSoundVerifierCircuit n m L (resVerifierCircuit n m L) := by
  intro mbits w hacc
  unfold resVerifierCircuit at hacc
  split_ifs at hacc with hn hL hm
  · rw [eval_compileFormula, Frege.eval_subst_bool] at hacc
    intro ⟨α, hα⟩
    have hs : 0 < L / (2 * n) := Nat.div_pos hL (by omega)
    let σ : ResRFNVar n m (L / (2 * n)) → Bool := fun
      | .val i => α i.val
      | v => Fin.append mbits w (resInputIdx n m L hn hL v)
    have hPV : (resProofValidFormula n m (L / (2 * n)) hs).eval σ = true :=
      hacc ▸ Proposition.eval_congr fun v hv => by
        cases v <;> first | rfl | cases isResBitVar_of_mem_atoms_proofValid hv
    have hCS : (resCnfSatFormula n m (L / (2 * n))).eval σ = true := by
      simp only [resCnfSatFormula, eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange,
        true_and, forall_exists_index, forall_apply_eq_imp_iff]
      simp only [matrixBitsToCNF, CNF.eval, List.all_map, List.all_eq_true, List.mem_finRange,
        true_implies, Function.comp_def, Clause.eval, List.any_flatMap, List.any_eq_true] at hα
      intro j
      obtain ⟨i, hi⟩ := hα j
      refine (eval_resClauseSatOf _ _ σ).2 ⟨i, ?_⟩
      simp only [σ, resInputIdx, Fin.append_left]
      cases hp : mbits ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩ <;>
        cases hq : mbits ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩ <;>
        simp_all [Literal.eval]
    simpa [rfnResolution, hPV, hCS] using eval_rfnResolution_eq_true hs σ
  · simp [Circuit.eval_oneGate, Boolean.interpretation] at hacc
  · intro ⟨α, hα⟩
    obtain rfl : n = 0 := by omega
    exact hm.ne' (by simpa [matrixBitsToCNF, CNF.eval, Clause.eval] using hα)
  · simp [Circuit.eval_oneGate, Boolean.interpretation] at hacc

private theorem resVerifierCircuit_size_le (n m L : ℕ) :
    (resVerifierCircuit n m L).size ≤
      (.C 120 * (.X + 1) ^ 5 + 1 : Polynomial ℕ).eval (n + m + L) := by
  unfold resVerifierCircuit
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  split_ifs with hn hL hm
  · have h1 := size_compileFormula_le ((resProofValidFormula n m (L / (2 * n))
      (Nat.div_pos hL (by omega))).subst (var ∘ resInputIdx n m L hn hL))
    rw [Frege.size_subst_var_eq] at h1
    have h2 := (size_resProofValidFormula_le n m (L / (2 * n)) (Nat.div_pos hL (by omega))).trans
      (Nat.mul_le_mul_left 60 (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_self L (2 * n)) _) 1) 5))
    omega
  all_goals simp [Circuit.size_oneGate]

private theorem exists_witnessPoly_resVerifierCircuit_complete :
    ∃ witnessPoly : Polynomial ℕ, ∀ (n m : ℕ) (π : List Bool),
      (Resolution.proofSystem π).compact.length = m →
      (∀ v ∈ (Resolution.proofSystem π).compact.vars, v < n) →
      ∃ (L : ℕ) (w : BitString L), L ≤ witnessPoly.eval (n + m + π.length) ∧
        (resVerifierCircuit n m L).eval Boolean.interpretation
          (Fin.append (cnfMatrixBits n m (Resolution.proofSystem π).compact) w) 0 = true := by
  obtain ⟨qLine, hqLine⟩ := Resolution.exists_refutableInSize_of_proofSystem
  refine ⟨2 * .X * qLine, fun n m π hlen hvars => ?_⟩
  let φ : CNF ℕ := Resolution.proofSystem π
  obtain ⟨ls, hpf, hnil, hls_le⟩ := hqLine π
  have hpf_comp : φ.compact.IsProof (ls.map (Clause.relabel φ.vars.idxOf)) :=
    hpf.relabel_of_injOn fun u hu v hv heq => by
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hu),
        ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)]
      congr 1
  obtain ⟨ls', hpf', hlen'⟩ := hpf_comp.exists_cons_of_mem (List.mem_map.2 ⟨[], hnil, rfl⟩)
  rw [List.length_map] at hlen'
  by_cases hn : 0 < n
  · let s := ls'.length + 1
    have hLw_ge : 2 * n ≤ 2 * s * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 (Nat.succ_pos _))
    have hLw_div : 2 * s * n / (2 * n) = s := by
      rw [mul_right_comm, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨2 * s * n, cnfMatrixBits n s ([] :: ls').reverse, ?_, ?_⟩
    · have hs_le : s ≤ qLine.eval (n + m + π.length) :=
        (by simpa [s] using hlen' : s ≤ ls.length).trans (hls_le.trans (qLine.eval_mono (by omega)))
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      nlinarith
    · simp only [resVerifierCircuit, hn, hLw_ge, ↓reduceDIte, eval_compileFormula,
        Frege.eval_subst_bool]
      rw [← eval_resProofValidFormula_of_isProof (n := n) (m := m) (s := 2 * s * n / (2 * n))
        (Nat.div_pos hLw_ge (by omega)) hlen (by simp [hLw_div, s]) hvars hpf']
      refine Proposition.eval_congr fun v hv => ?_
      simp only [Function.comp_apply, Proposition.eval_atom_bool]
      cases v with
      | posInit j i =>
        simpa only [resInputIdx, Fin.append_left, φ] using cnfMatrixBits_pos φ.compact j i
      | negInit j i =>
        simpa only [resInputIdx, Fin.append_left, φ] using cnfMatrixBits_neg φ.compact j i
      | posLine t i =>
        simpa only [resInputIdx, Fin.append_right] using cnfMatrixBits_pos (n := n) (m := s)
          ([] :: ls').reverse ⟨t.val, Nat.lt_of_lt_of_eq t.isLt hLw_div⟩ i
      | negLine t i =>
        simpa only [resInputIdx, Fin.append_right] using cnfMatrixBits_neg (n := n) (m := s)
          ([] :: ls').reverse ⟨t.val, Nat.lt_of_lt_of_eq t.isLt hLw_div⟩ i
      | val _ | extValid | extSat | extLine _ => cases isResBitVar_of_mem_atoms_proofValid hv
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 =>
      (hpf'.derives List.mem_cons_self).not_satisfiable
        ⟨fun _ => false, by simp [φ, List.eq_nil_of_length_eq_zero (hlen.trans hm0)]⟩
    exact ⟨0, Fin.elim0, Nat.zero_le _, by
      simp [resVerifierCircuit, hn, hm_pos, Circuit.eval_oneGate, Boolean.interpretation]⟩

/-- **Explicit sound polynomial-size verifier circuit family for `Resolution.proofSystem`**:
compiles `resProofValidFormula` into a De Morgan circuit family whose witness length is polynomial
in `n + m + |π|` and whose circuit size is bounded by `120 * (n + m + L + 1) ^ 5 + 1`. -/
noncomputable def resVerifierCircuitFamily :
    VerifierCircuitFamily Resolution.proofSystem where
  circuit := resVerifierCircuit
  sizePoly := .C 120 * (.X + 1) ^ 5 + 1
  witnessPoly := Classical.choose exists_witnessPoly_resVerifierCircuit_complete
  size_le := resVerifierCircuit_size_le
  sound := resVerifierCircuit_sound
  complete := Classical.choose_spec exists_witnessPoly_resVerifierCircuit_complete

/-- The `circuit` field of `resVerifierCircuitFamily` is `resVerifierCircuit`. -/
@[simp] theorem resVerifierCircuitFamily_circuit :
    resVerifierCircuitFamily.circuit = resVerifierCircuit := by
  unfold resVerifierCircuitFamily
  rfl

/-- The `sizePoly` field of `resVerifierCircuitFamily` is `120 * (X + 1) ^ 5 + 1`. -/
@[simp] theorem resVerifierCircuitFamily_sizePoly :
    resVerifierCircuitFamily.sizePoly = .C 120 * (.X + 1) ^ 5 + 1 := by
  unfold resVerifierCircuitFamily
  rfl

/-! ### Polynomial-size `EF` proofs of `rfnFormula (resVerifierCircuit n m L)` and simulation -/

private theorem size_cnfSatFormula_quad_le (n m L : ℕ) :
    (cnfSatFormula n m L).size ≤ 30 * (n + m + L + 1) ^ 2 := by
  have := size_cnfSatFormula_le n m L
  rw [sq]
  nlinarith

private theorem derivableInSize_rfnFormula_constFalse :
    ∃ C : ℕ, ∀ (n m L : ℕ),
      DerivableInSize ([] : List (Formula (RFNVar n m L)))
        (rfnFormula (Circuit.oneGate (Boolean.Op.const false) Fin.elim0))
        (C * (n + m + L + 1) ^ 2) := by
  let ψ : Formula (Fin 2) := imp (.and (Formula.iff (var 0) ⊥) ⊤) (imp (var 0) (imp (var 1) ⊥))
  refine ⟨Frege.tautBound 2 ψ.size * 31, fun n m L => ?_⟩
  let N := n + m + L + 1
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  let V : Circuit Boolean.signature (2 * m * n + L) 1 :=
    Circuit.oneGate (Boolean.Op.const false) Fin.elim0
  obtain ⟨Lf, hLf, hmf, hsz⟩ := Frege.derivableInSymbolSize_tautSubst (Γ := []) ψ
    (Frege.allBool_eq_true_iff.1 (by decide)) ![var (rfnWire (V.outputs 0)), cnfSatFormula n m L]
    (M := 30 * N ^ 2) fun i => by
      fin_cases i
      · exact hN2.trans (Nat.le_mul_of_pos_left _ (by decide))
      · exact size_cnfSatFormula_quad_le n m L
  refine (hLf.toEF _).derivableInSize ?_
    ((hsz.trans (Nat.mul_le_mul_left _ (by omega : 30 * N ^ 2 + 1 ≤ 31 * N ^ 2))).trans_eq
      (mul_assoc ..).symm)
  change imp (.and (Formula.iff (var (rfnWire (V.outputs 0))) ⊥) ⊤)
    (imp (var (rfnWire (V.outputs 0))) (imp (cnfSatFormula n m L) ⊥)) ∈ Lf at hmf
  simpa [rfnFormula, V, Circuit.oneGate, circuitExtLines_gate, circuitExtLines_empty, andList]
    using hmf

private theorem derivableInSize_rfnFormula_constTrue_zero :
    ∃ C : ℕ, ∀ (m L : ℕ), 0 < m →
      DerivableInSize ([] : List (Formula (RFNVar 0 m L)))
        (rfnFormula (Circuit.oneGate (Boolean.Op.const true) Fin.elim0))
        (C * (m + L + 1) ^ 2) := by
  let ψ : Formula (Fin 2) :=
    imp (.and (Formula.iff (var 0) ⊤) ⊤) (imp (var 0) (imp (.and ⊥ (var 1)) ⊥))
  refine ⟨Frege.tautBound 2 ψ.size * 31, fun m L hm => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let N := m + 1 + L + 1
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  let V : Circuit Boolean.signature (2 * (m + 1) * 0 + L) 1 :=
    Circuit.oneGate (Boolean.Op.const true) Fin.elim0
  let tailCS := andList (((List.finRange m).map Fin.succ).map
    (clauseSatFormula (n := 0) (m := m + 1) (L := L)))
  have hCS_eq : cnfSatFormula 0 (m + 1) L = .and ⊥ tailCS := by
    simp [cnfSatFormula, List.finRange_succ, andList, clauseSatFormula, orList, tailCS]
  have htail_sz : tailCS.size ≤ 30 * N ^ 2 := by
    have h1 : (cnfSatFormula 0 (m + 1) L).size ≤ 30 * N ^ 2 := by
      simpa [N] using size_cnfSatFormula_quad_le 0 (m + 1) L
    rw [hCS_eq, Proposition.size] at h1
    omega
  obtain ⟨Lt, hLt, hmt, hszt⟩ := Frege.derivableInSymbolSize_tautSubst (Γ := []) ψ
    (Frege.allBool_eq_true_iff.1 (by decide)) ![var (rfnWire (V.outputs 0)), tailCS]
    (M := 30 * N ^ 2) fun i => by
      fin_cases i
      · exact hN2.trans (Nat.le_mul_of_pos_left _ (by decide))
      · exact htail_sz
  refine (hLt.toEF _).derivableInSize ?_
    ((hszt.trans (Nat.mul_le_mul_left _ (by omega : 30 * N ^ 2 + 1 ≤ 31 * N ^ 2))).trans_eq
      (mul_assoc ..).symm)
  change imp (.and (Formula.iff (var (rfnWire (V.outputs 0))) ⊤) ⊤)
    (imp (var (rfnWire (V.outputs 0))) (imp (.and ⊥ tailCS) ⊥)) ∈ Lt at hmt
  simpa [rfnFormula, V, Circuit.oneGate, circuitExtLines_gate, circuitExtLines_empty, andList,
    hCS_eq] using hmt

private def rfnResMap (n m L : ℕ) (hs : 0 < L / (2 * n)) :
    ResRFNVar n m (L / (2 * n)) ⊕ ℕ → RFNVar n m L :=
  Sum.elim
    (fun v => if v ∈ (rfnResolution n m (L / (2 * n)) hs).atoms then resToRfn n m L v
      else .ext (2 * v.toNat + 10))
    (fun k => .ext (2 * k + 11))

private theorem rfnResMap_injective (n m L : ℕ) (hs : 0 < L / (2 * n)) :
    Function.Injective (rfnResMap n m L hs) := by
  have hfMap_not_ext : ∀ v ∈ (rfnResolution n m (L / (2 * n)) hs).atoms, ∀ k,
      resToRfn n m L v ≠ .ext k := by
    intro v hv k heq
    simp only [rfnResolution, Proposition.atoms, List.append_nil, List.mem_append] at hv
    have hbase := hv.elim (isResBaseVar_of_mem_atoms_proofValid (hs := hs))
      isResBaseVar_of_mem_atoms_cnfSat
    cases v <;> simp [resToRfn, isResBaseVar, isResBitVar] at hbase heq
  rintro (a | k₁) (b | k₂) h
  · by_cases ha : a ∈ (rfnResolution n m (L / (2 * n)) hs).atoms <;>
      by_cases hb : b ∈ (rfnResolution n m (L / (2 * n)) hs).atoms <;>
      simp only [rfnResMap, Sum.elim_inl, ha, hb, ↓reduceIte, RFNVar.ext.injEq] at h
    · exact congrArg Sum.inl (resToRfn_injective n m L h)
    · exact absurd h (hfMap_not_ext a ha _)
    · exact absurd h.symm (hfMap_not_ext b hb _)
    · exact congrArg Sum.inl (ResRFNVar.toNat_injective (by omega))
  · by_cases ha : a ∈ (rfnResolution n m (L / (2 * n)) hs).atoms <;>
      simp only [rfnResMap, Sum.elim_inl, Sum.elim_inr, ha, ↓reduceIte, RFNVar.ext.injEq] at h
    · exact absurd h (hfMap_not_ext a ha _)
    · omega
  · by_cases hb : b ∈ (rfnResolution n m (L / (2 * n)) hs).atoms <;>
      simp only [rfnResMap, Sum.elim_inl, Sum.elim_inr, hb, ↓reduceIte, RFNVar.ext.injEq] at h
    · exact absurd h.symm (hfMap_not_ext b hb _)
    · omega
  · simp only [rfnResMap, Sum.elim_inr, RFNVar.ext.injEq] at h
    exact congrArg Sum.inr (by omega)

private theorem ext_not_mem_atoms_rfnFormula {n m L : ℕ}
    (V : Circuit Boolean.signature (2 * m * n + L) 1) (k : ℕ) :
    RFNVar.ext k ∉ (rfnFormula V).atoms := by
  have hrfnWire_not_ext (u : Wire (2 * m * n + L) V.size) : rfnWire u ≠ .ext k := by
    cases u <;> simp only [rfnWire] <;> (try split_ifs) <;> exact nofun
  intro hk
  simp only [rfnFormula, cnfSatFormula, Proposition.atoms, List.append_nil, List.mem_append,
    mem_atoms_andList_iff, List.mem_singleton, List.mem_map, List.mem_finRange, true_and] at hk
  rcases hk with ⟨χ, hχ, hχk⟩ | hkOut | ⟨_, ⟨j, rfl⟩, hj⟩
  · obtain ⟨u, hu⟩ := mem_range_of_mem_atoms_circuitExtLines hχ hχk
    exact hrfnWire_not_ext u hu.symm
  · exact hrfnWire_not_ext (V.outputs 0) hkOut.symm
  · simp [clauseSatFormula, mem_atoms_orList_iff, Proposition.atoms] at hj

private theorem exists_ef_proof_rfnResolution_on_rfnVar {n m L : ℕ} (hn : 0 < n) (hL : 2 * n ≤ L)
    (V : Circuit Boolean.signature (2 * m * n + L) 1) {B : ℕ}
    (hRfn : DerivableInSize ([] : List (Formula (ResRFNVar n m (L / (2 * n)))))
      (rfnResolution n m (L / (2 * n)) (Nat.div_pos hL (by omega))) B) :
    ∃ L', IsProof ([] : List (Formula (RFNVar n m L))) (rfnFormula V) L' ∧
      imp ((resProofValidFormula n m (L / (2 * n)) (Nat.div_pos hL (by omega))).subst
          (var ∘ resToRfn n m L)) (imp (cnfSatFormula n m L) ⊥) ∈ L' ∧
      proofSize L' ≤ B := by
  let s := L / (2 * n)
  have hs : 0 < s := Nat.div_pos hL (by omega)
  obtain ⟨Lrfn, hLrfn, hmRfn, hszRfn⟩ := hRfn
  have hCS_map : (resCnfSatFormula n m s).subst (var ∘ resToRfn n m L) = cnfSatFormula n m L := by
    simp only [resCnfSatFormula, cnfSatFormula, subst_andList, List.map_map, Function.comp_def]
    exact congrArg andList (List.map_congr_left fun j _ => by
      simp only [resClauseSatOf, clauseSatFormula, subst_orList, List.map_map, Function.comp_def]
      rfl)
  have hRfn_tgt : ((rfnResolution n m s hs).subst (var ∘ Sum.inl)).subst
        (var ∘ rfnResMap n m L hs) =
      imp ((resProofValidFormula n m s hs).subst (var ∘ resToRfn n m L))
        (imp (cnfSatFormula n m L) ⊥) := by
    rw [Frege.subst_subst]
    rw [Frege.subst_congr (ρ₂ := var ∘ resToRfn n m L) (fun v hv => by
      have hv' : v ∈ (rfnResolution n m (L / (2 * n)) hs).atoms := hv
      simp [Frege.Formula.var, Proposition.subst, rfnResMap, hv'])]
    exact congrArg (imp _) (congrArg (fun x => imp x ⊥) hCS_map)
  have hfresh (v : ResRFNVar n m s ⊕ ℕ)
      (hv : v ∉ ((rfnResolution n m s hs).subst (var ∘ Sum.inl)).atoms) :
      rfnResMap n m L hs v ∉ (rfnFormula V).atoms := by
    cases v with
    | inl a =>
      have ha : a ∉ (rfnResolution n m s hs).atoms := fun ha =>
        hv ((Frege.mem_atoms_subst_iff _ _ _).2 ⟨a, ha, by simp [Proposition.atoms]⟩)
      exact (show rfnResMap n m L hs (.inl a) = .ext (2 * a.toNat + 10) from ite_eq_right ha).symm ▸
        ext_not_mem_atoms_rfnFormula V _
    | inr k => exact ext_not_mem_atoms_rfnFormula V _
  exact ⟨Lrfn.map (Proposition.subst (var ∘ rfnResMap n m L hs)),
    hLrfn.mapAtoms_to (Γ' := []) (φ' := rfnFormula V) (rfnResMap_injective n m L hs)
      (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun v _ hv => hfresh v hv),
    hRfn_tgt ▸ List.mem_map_of_mem hmRfn,
    (Frege.proofSize_map_var (rfnResMap n m L hs) Lrfn).trans_le hszRfn⟩

private theorem derivableInSize_rfnFormula_resMain :
    ∃ C : ℕ, ∀ (n m L : ℕ) (hn : 0 < n) (hL : 2 * n ≤ L),
      DerivableInSize ([] : List (Formula (RFNVar n m L)))
        (rfnFormula (compileFormula ((resProofValidFormula n m (L / (2 * n))
          (Nat.div_pos hL (by omega))).subst (var ∘ resInputIdx n m L hn hL))))
        (C * (n + m + L + 1) ^ 15) := by
  obtain ⟨Crfn, hCrfn⟩ := derivableInSize_rfnResolution
  obtain ⟨Ccmp, hCcmp⟩ := exists_frege_circuitExt_imp_compileFormula
  let ψcomp : Formula (Fin 4) :=
    imp (imp (var 0) (imp (var 1) (var 2)))
      (imp (imp (var 2) (imp (var 3) ⊥)) (imp (var 0) (imp (var 1) (imp (var 3) ⊥))))
  refine ⟨Crfn + Ccmp * 300000 + Frege.tautBound 4 ψcomp.size * 3000 + 20000, fun n m L hn hL => ?_⟩
  let N := n + m + L + 1
  let s := L / (2 * n)
  have hs : 0 < s := Nat.div_pos hL (by omega)
  let ψ_in : Formula (Fin (2 * m * n + L)) :=
    (resProofValidFormula n m s hs).subst (var ∘ resInputIdx n m L hn hL)
  let V := compileFormula ψ_in
  let w : Wire (2 * m * n + L) V.size → RFNVar n m L := rfnWire
  obtain ⟨Lcmp, hLcmp, hmCmp, hszCmp⟩ := hCcmp ψ_in w
  obtain ⟨Lrfn, hLrfn, hmRfn, hszRfn⟩ :=
    exists_ef_proof_rfnResolution_on_rfnVar hn hL V (hCrfn n m s hs)
  rw [show ψ_in.subst (var ∘ fun i => w (.input i)) =
      (resProofValidFormula n m s hs).subst (var ∘ resToRfn n m L) from
    (Frege.subst_subst ..).trans (Frege.subst_congr fun v hv => by
      simp only [Function.comp_apply, Proposition.subst, w, rfnWire_resInputIdx hn hL hv])] at hmCmp
  let H := andList (circuitExtLines w V.program)
  let outA : Formula (RFNVar n m L) := var (w (V.outputs 0))
  let PV_m : Formula (RFNVar n m L) := (resProofValidFormula n m s hs).subst (var ∘ resToRfn n m L)
  let CS_m : Formula (RFNVar n m L) := cnfSatFormula n m L
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN1
  have hN2_5 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by decide)
  have hN5_15 : N ^ 5 ≤ N ^ 15 := Nat.pow_le_pow_right hN1 (by decide)
  have hNs : n + m + s + 1 ≤ N :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_self L (2 * n)) _) 1
  have hPV_raw : (resProofValidFormula n m s hs).size ≤ 60 * N ^ 5 :=
    (size_resProofValidFormula_le n m s hs).trans
      (Nat.mul_le_mul_left 60 (Nat.pow_le_pow_left hNs 5))
  have hPV_sz : PV_m.size ≤ 60 * N ^ 5 := (Frege.size_subst_var_eq ..).trans_le hPV_raw
  have hψ_sz : ψ_in.size ≤ 60 * N ^ 5 := (Frege.size_subst_var_eq ..).trans_le hPV_raw
  have hV_sz : V.size ≤ 120 * N ^ 5 := (size_compileFormula_le ψ_in).trans (by omega)
  have hH_sz : H.size ≤ 1500 * N ^ 5 :=
    (size_andList_circuitExtLines_le w V.program).trans (by omega)
  have hCS_sz : CS_m.size ≤ 30 * N ^ 2 := size_cnfSatFormula_quad_le n m L
  obtain ⟨Lco, hLco, hmCo, hszCo⟩ := Frege.derivableInSymbolSize_tautSubst (Γ := []) ψcomp
    (Frege.allBool_eq_true_iff.1 (by decide)) ![H, outA, PV_m, CS_m] (M := 1500 * N ^ 5) fun i => by
      fin_cases i
      · exact hH_sz
      · exact h1N5.trans (Nat.le_mul_of_pos_left _ (by decide))
      · exact hPV_sz.trans (by omega)
      · exact hCS_sz.trans (by omega)
  have hmCo' : imp (imp H (imp outA PV_m))
      (imp (imp PV_m (imp CS_m ⊥)) (imp H (imp outA (imp CS_m ⊥)))) ∈ Lco := hmCo
  obtain ⟨M', hM', -, hM'_sz, hM'_mem⟩ :=
    EF.IsProof.cut_frege (Γ := []) (Δ := []) (hLcmp.append hLco) hLrfn (by simp)
  refine ((hM'.mp (hM'_mem _ (List.mem_append_right _ hmCmp))
      (hM'_mem _ (List.mem_append_left _ hmCo'))).mp
      (List.mem_cons_of_mem _ (List.mem_append_right _ hmRfn)) List.mem_cons_self).derivableInSize
    List.mem_cons_self ?_
  have hLrfn_le : proofSize Lrfn ≤ Crfn * N ^ 15 :=
    hszRfn.trans (Nat.mul_le_mul_left Crfn
      ((Nat.pow_le_pow_left hNs 8).trans (Nat.pow_le_pow_right hN1 (by decide))))
  have hLcmp_le : proofSize Lcmp ≤ Ccmp * (300000 * N ^ 15) :=
    hszCmp.trans (Nat.mul_le_mul_left Ccmp <|
      (Nat.pow_le_pow_left (by omega : ψ_in.size + 1 ≤ 61 * N ^ 5) 3).trans <| by
        rw [mul_pow, ← pow_mul]
        exact Nat.mul_le_mul_right _ (by decide))
  have hLco_le : proofSize Lco ≤ Frege.tautBound 4 ψcomp.size * (3000 * N ^ 15) :=
    hszCo.trans (Nat.mul_le_mul_left _ (by omega : 1500 * N ^ 5 + 1 ≤ 3000 * N ^ 15))
  have hM'_le := hM'_sz.trans (proofSize_append _ _).le
  change _ ≤ _ * N ^ 15
  simp only [proofSize_cons, proofSize_append, Proposition.size, outA, add_mul, mul_assoc]
  omega

/-- **Explicit polynomial-size `EF` reflection for `resVerifierCircuitFamily`**: proves
`HasPolyReflection resVerifierCircuitFamily` directly by composing the `Frege` circuit-equivalence
bridge (`exists_frege_circuitExt_imp_compileFormula`) with the explicit polynomial-size `EF` proof
of `RFN(Resolution)` (`derivableInSize_rfnResolution`). -/
theorem hasPolyReflection_resVerifierCircuitFamily :
    HasPolyReflection resVerifierCircuitFamily := by
  obtain ⟨Cmain, hCmain⟩ := derivableInSize_rfnFormula_resMain
  obtain ⟨Ccf, hCcf⟩ := derivableInSize_rfnFormula_constFalse
  obtain ⟨Cct, hCct⟩ := derivableInSize_rfnFormula_constTrue_zero
  refine ⟨.C (Cmain + Ccf + Cct) * (.X + 1) ^ 15, fun n m L => ?_⟩
  have hN2 : (n + m + L + 1) ^ 2 ≤ (n + m + L + 1) ^ 15 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  change DerivableInSize [] (rfnFormula (resVerifierCircuit n m L)) _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  unfold resVerifierCircuit
  split_ifs with hn hL hm
  · exact (hCmain n m L hn hL).mono (Nat.mul_le_mul_right _ (by omega))
  · exact (hCcf n m L).mono (Nat.mul_le_mul (by omega) hN2)
  · obtain rfl : n = 0 := by omega
    exact (hCct m L hm).mono (by simpa only [zero_add] using Nat.mul_le_mul (by omega) hN2)
  · exact (hCcf n m L).mono (Nat.mul_le_mul (by omega) hN2)

/-- Non-uniform simulation step (after [Cook1975]; [CookReckhow1979]; [Krajicek2019]):
`EF.proofSystem` non-uniformly simulates `Resolution.proofSystem`
(`EF.proofSystem.Simulates Resolution.proofSystem`, i.e., polynomial-size `EF` refutations exist
for every Resolution refutation), derived from `proofSystem_simulates_of_hasPolyReflection`
instantiated on `resVerifierCircuitFamily` and `hasPolyReflection_resVerifierCircuitFamily`. This
proves non-uniform `Simulates` rather than the uniform `PSimulates` theorem of [CookReckhow1979] /
[Cook1975], which remains open. -/
theorem proofSystem_simulates_resolution :
    EF.proofSystem.Simulates Resolution.proofSystem :=
  proofSystem_simulates_of_hasPolyReflection resVerifierCircuitFamily
    hasPolyReflection_resVerifierCircuitFamily

end EF

end Cslib.Logic.PL
