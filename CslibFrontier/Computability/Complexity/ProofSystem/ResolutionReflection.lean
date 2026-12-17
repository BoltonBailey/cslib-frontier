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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
  have hgetD_fwd : ∀ t : Fin fwd.length, fwd.getD t.val [] = fwd[t.val]'t.isLt := fun t => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt]; rfl
  have hgetD_φ : ∀ j : Fin m, φ.getD j.val [] = φ[j.val]'(hlen ▸ j.isLt) := fun j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ j.isLt)]; rfl
  simp only [resProofValidFormula, Proposition.eval_and_bool, Bool.and_eq_true, eval_andList,
    List.all_eq_true, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun t => ?_, ?_⟩
  · simp only [resStepValidFormula, Proposition.eval_or_bool, Bool.or_eq_true, eval_orList,
      List.any_eq_true, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
    rcases hpf.forward_step t.val t.isLt with hmem | ⟨a, b, ha, hb, v, hv₁, _, hres⟩
    · left
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨_, ⟨⟨j, hlen ▸ hj⟩, rfl⟩, (eval_resSameClause _ _ _ _ α₀).2 fun i => ?_⟩
      simp only [α₀, hgetD_φ, hgetD_fwd, hj_eq]
      exact ⟨id, id⟩
    · right
      have hv_lt : v < n := hvars v (hpf.fst_mem_vars (List.mem_reverse.1 (List.getElem_mem _)) hv₁)
      refine ⟨_, ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨v, hv_lt⟩, rfl⟩,
        (eval_resIsResolventOf _ _ _ _ _ _ _ α₀).2 ?_⟩
      have hsubA : ∀ l ∈ fwd[a]'(ha.trans t.isLt), l ≠ (v, true) → l ∈ fwd[t.val] := fun l hl hne =>
        hres ▸ Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩)
      have hsubB : ∀ l ∈ fwd[b]'(hb.trans t.isLt), l ≠ (v, false) → l ∈ fwd[t.val] :=
        fun l hl hne => hres ▸ Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩)
      simp only [α₀, hgetD_fwd, decide_eq_true_eq]
      refine ⟨fun h => hsubA _ h (by simp), fun h => hsubB _ h (by simp), fun i hi => ?_⟩
      have hne : ∀ b, (i.val, b) ≠ (v, !b) ∧ (i.val, b) ≠ (v, b) := fun b =>
        ⟨fun he => hi (Fin.ext (Prod.mk.inj he).1), fun he => hi (Fin.ext (Prod.mk.inj he).1)⟩
      exact ⟨fun h => hsubA _ h (hne true).2, fun h => hsubA _ h (hne false).1,
        fun h => hsubB _ h (hne true).1, fun h => hsubB _ h (hne false).2⟩
  · refine (eval_resEmptyLineFormula _ α₀).2 fun i => ?_
    simp [α₀, fwd]

private theorem mul_div_mul_le (n L : ℕ) : 2 * (L / (2 * n)) * n ≤ L := by
  have h1 := Nat.div_mul_le_self L (2 * n)
  have h2 : 2 * (L / (2 * n)) * n = L / (2 * n) * (2 * n) := by ring
  omega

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
  have hpair : ∀ (t₁ t₂ : Fin (L / (2 * n))) (i₁ i₂ : Fin n),
      t₁.val * n + i₁.val = t₂.val * n + i₂.val → t₁ = t₂ ∧ i₁ = i₂ := fun t₁ t₂ i₁ i₂ hq => by
    have hn : 0 < n := Nat.zero_lt_of_lt i₁.isLt
    have hq1 : (t₁.val * n + i₁.val) / n = t₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt i₁.isLt, add_zero]
    have hq2 : (t₂.val * n + i₂.val) / n = t₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt i₂.isLt, add_zero]
    have ht : t₁ = t₂ := Fin.ext (by rw [← hq1, hq, hq2])
    subst ht
    exact ⟨rfl, Fin.ext (by omega)⟩
  intro a b h
  cases a <;> cases b <;>
    simp only [resToRfn, RFNVar.pos.injEq, RFNVar.neg.injEq, RFNVar.val.injEq,
      RFNVar.proofBit.injEq, RFNVar.ext.injEq, Fin.mk.injEq, reduceCtorEq] at h <;>
    first
    | rfl
    | omega
    | (rcases h with ⟨rfl, rfl⟩; rfl)
    | (rename_i t₁ i₁ t₂ i₂; obtain ⟨rfl, rfl⟩ := hpair t₁ t₂ i₁ i₂ (by omega); rfl)
    | exact congrArg ResRFNVar.extLine (Fin.ext (by omega))

private theorem rfnWire_resInputIdx {n m L g : ℕ} (hn : 0 < n) (hL : 2 * n ≤ L)
    {v : ResRFNVar n m (L / (2 * n))} (hv : v ∈ (resProofValidFormula n m (L / (2 * n))
      (Nat.div_pos hL (by omega))).atoms) :
    rfnWire (n := n) (m := m) (L := L) (g := g) (.input (resInputIdx n m L hn hL v)) =
      resToRfn n m L v := by
  have hbit := isResBitVar_of_mem_atoms_proofValid hv
  cases v with
  | posInit j i | negInit j i =>
    simp only [resInputIdx, resToRfn, rfnWire, Fin.val_castAdd, matPosIdx_lt j i, matNegIdx_lt j i,
      ↓reduceDIte, show (2 * (j.val * n + i.val)) % 2 = 0 by omega,
      show (2 * (j.val * n + i.val) + 1) % 2 ≠ 0 by omega,
      show (2 * (j.val * n + i.val)) / 2 = j.val * n + i.val by omega,
      show (2 * (j.val * n + i.val) + 1) / 2 = j.val * n + i.val by omega, ↓reduceIte,
      show (j.val * n + i.val) / n = j.val by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt,
          add_zero],
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt, Fin.eta]
  | posLine t i | negLine t i =>
    simp only [resInputIdx, resToRfn, rfnWire, Fin.val_natAdd,
      show ¬ (2 * m * n + 2 * (t.val * n + i.val) < 2 * m * n) by omega,
      show ¬ (2 * m * n + (2 * (t.val * n + i.val) + 1) < 2 * m * n) by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left]
  | val _ | extValid | extSat | extLine _ => cases hbit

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
    let s := L / (2 * n)
    have hs : 0 < s := Nat.div_pos hL (by omega)
    let σ : ResRFNVar n m s → Bool := fun
      | .val i => α i.val
      | v => Fin.append mbits w (resInputIdx n m L hn hL v)
    have hPV_true : (resProofValidFormula n m s hs).eval σ = true := by
      rw [← hacc]
      refine Proposition.eval_congr fun v hv => ?_
      have hbit := isResBitVar_of_mem_atoms_proofValid hv
      cases v with
      | posInit _ _ | negInit _ _ | posLine _ _ | negLine _ _ => rfl
      | val _ | extValid | extSat | extLine _ => cases hbit
    have hCS_true : (resCnfSatFormula n m s).eval σ = true := by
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
    have htaut := eval_rfnResolution_eq_true hs σ
    simp only [rfnResolution, Proposition.eval_imp_bool, Proposition.eval_bot_bool, hPV_true,
      hCS_true] at htaut
    cases htaut
  · simp [Circuit.eval_oneGate, Boolean.interpretation] at hacc
  · intro ⟨α, hα⟩
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [matrixBitsToCNF, CNF.eval, List.all_map, List.all_eq_true, List.mem_finRange,
      true_implies] at hα
    have h0 := hα ⟨0, hm⟩
    simp [Clause.eval] at h0
  · simp [Circuit.eval_oneGate, Boolean.interpretation] at hacc

private theorem resVerifierCircuit_size_le (n m L : ℕ) :
    (resVerifierCircuit n m L).size ≤
      (.C 120 * (.X + 1) ^ 5 + 1 : Polynomial ℕ).eval (n + m + L) := by
  unfold resVerifierCircuit
  split_ifs with hn hL hm
  · have h1 := size_compileFormula_le ((resProofValidFormula n m (L / (2 * n))
      (Nat.div_pos hL (by omega))).subst (var ∘ resInputIdx n m L hn hL))
    rw [Frege.size_subst_var_eq] at h1
    have h2 := size_resProofValidFormula_le n m (L / (2 * n)) (Nat.div_pos hL (by omega))
    have harg : n + m + L / (2 * n) + 1 ≤ n + m + L + 1 := by
      have := Nat.div_le_self L (2 * n); omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    have h3 := Nat.mul_le_mul_left 120 (Nat.pow_le_pow_left harg 5)
    omega
  all_goals simp only [Circuit.size_oneGate, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; omega

private theorem exists_witnessPoly_resVerifierCircuit_complete :
    ∃ witnessPoly : Polynomial ℕ, ∀ (n m : ℕ) (π : List Bool),
      (Resolution.proofSystem π).compact.length = m →
      (∀ v ∈ (Resolution.proofSystem π).compact.vars, v < n) →
      ∃ (L : ℕ) (w : BitString L), L ≤ witnessPoly.eval (n + m + π.length) ∧
        (resVerifierCircuit n m L).eval Boolean.interpretation
          (Fin.append (cnfMatrixBits n m (Resolution.proofSystem π).compact) w) 0 = true := by
  obtain ⟨cL, dL, hLlen⟩ := (Resolution.encProofCert_lines_polyTime
    Resolution.proofCertDecoder.computableInPolyTime).polyBounded_length.exists_le
  let qLine : Polynomial ℕ := .C cL * (.X + 1) ^ dL + 1
  refine ⟨2 * .X * qLine, fun n m π hlen hvars => ?_⟩
  let φ : CNF ℕ := Resolution.proofSystem π
  obtain ⟨ls, hpf, hnil, hls_le⟩ :
      ∃ ls : List (Clause ℕ), φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ qLine.eval π.length := by
    let cert := Resolution.proofCertDecoder.decode π
    rw [show φ = Resolution.evalCert cert from Resolution.proofSystem_apply π, Resolution.evalCert]
    simp only [qLine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    split_ifs with hck
    · obtain ⟨hpf, hnil⟩ := Resolution.isProof_of_checkCert hck
      refine ⟨(cert.lines.map Resolution.ResLine.clause).reverse, hpf, hnil, ?_⟩
      exact (by simpa only [List.length_reverse, List.length_map] using
        length_le_length_encList Resolution.encResLine cert.lines : _ ≤ _).trans
        ((by simpa [cert, encBits_apply] using hLlen π : _ ≤ _).trans (Nat.le_succ _))
    · exact ⟨[[]], CNF.IsProof.nil.mem List.mem_cons_self, List.mem_cons_self, by simp⟩
  have hpf_comp : φ.compact.IsProof (ls.map (Clause.relabel φ.vars.idxOf)) :=
    hpf.relabel_of_injOn fun u hu v hv heq => by
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hu),
        ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)]
      congr 1
  obtain ⟨ls', hpf', hlen'⟩ := hpf_comp.exists_cons_of_mem (List.mem_map.2 ⟨[], hnil, rfl⟩)
  rw [List.length_map] at hlen'
  by_cases hn : 0 < n
  · let fwd : List (Clause ℕ) := ([] :: ls').reverse
    let s : ℕ := fwd.length
    have hs : 0 < s := by simp [s, fwd]
    have hs_le : s ≤ qLine.eval π.length :=
      (show s ≤ ls.length by simpa [s, fwd] using hlen').trans hls_le
    let Lw : ℕ := 2 * s * n
    have hLw_ge : 2 * n ≤ Lw := by
      simpa [Lw] using Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hs)
    have hLw_div : Lw / (2 * n) = s := by
      rw [show Lw = s * (2 * n) by dsimp only [Lw]; ring, Nat.mul_div_cancel _ (by omega)]
    refine ⟨Lw, cnfMatrixBits n s fwd, ?_, ?_⟩
    · have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show n ≤ n + m + π.length by omega))
        (hs_le.trans (qLine.eval_mono (show π.length ≤ n + m + π.length by omega)))
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      dsimp only [Lw]; nlinarith
    · simp only [resVerifierCircuit, hn, hLw_ge, ↓reduceDIte, eval_compileFormula,
        Frege.eval_subst_bool]
      rw [← eval_resProofValidFormula_of_isProof (n := n) (m := m) (s := Lw / (2 * n))
        (Nat.div_pos hLw_ge (by omega)) hlen hLw_div.symm hvars hpf']
      refine Proposition.eval_congr fun v hv => ?_
      simp only [Function.comp_apply, Proposition.eval_atom_bool]
      cases v with
      | posInit j i =>
        simpa only [resInputIdx, Fin.append_left, φ] using cnfMatrixBits_pos φ.compact j i
      | negInit j i =>
        simpa only [resInputIdx, Fin.append_left, φ] using cnfMatrixBits_neg φ.compact j i
      | posLine t i =>
        simpa only [resInputIdx, Fin.append_right]
          using cnfMatrixBits_pos (n := n) (m := s) fwd ⟨t.val, hLw_div ▸ t.isLt⟩ i
      | negLine t i =>
        simpa only [resInputIdx, Fin.append_right]
          using cnfMatrixBits_neg (n := n) (m := s) fwd ⟨t.val, hLw_div ▸ t.isLt⟩ i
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
  unfold resVerifierCircuitFamily; rfl

/-- The `sizePoly` field of `resVerifierCircuitFamily` is `120 * (X + 1) ^ 5 + 1`. -/
@[simp] theorem resVerifierCircuitFamily_sizePoly :
    resVerifierCircuitFamily.sizePoly = .C 120 * (.X + 1) ^ 5 + 1 := by
  unfold resVerifierCircuitFamily; rfl

/-! ### Polynomial-size `EF` proofs of `rfnFormula (resVerifierCircuit n m L)` and simulation -/

private theorem size_cnfSatFormula_quad_le (n m L : ℕ) :
    (cnfSatFormula n m L).size ≤ 30 * (n + m + L + 1) ^ 2 := by
  have h1 := size_cnfSatFormula_le n m L
  rw [sq]
  nlinarith

private theorem derivableInSize_rfnFormula_constFalse :
    ∃ C : ℕ, ∀ (n m L : ℕ),
      DerivableInSize ([] : List (Formula (RFNVar n m L)))
        (rfnFormula (Circuit.oneGate (Boolean.Op.const false) Fin.elim0))
        (C * (n + m + L + 1) ^ 2) := by
  let ψcf : Formula (Fin 3) :=
    imp (imp (var 0) (Formula.iff (var 1) ⊥)) (imp (var 0) (imp (var 1) (imp (var 2) ⊥)))
  let Ccf := Frege.tautBound 3 ψcf.size
  refine ⟨31 * Ccf + 200, fun n m L => ?_⟩
  let N := n + m + L + 1
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by dsimp only [N]; omega)
  let V : Circuit Boolean.signature (2 * m * n + L) 1 :=
    Circuit.oneGate (Boolean.Op.const false) Fin.elim0
  let HF := andList (circuitExtLines (rfnWire (n := n) (m := m) (L := L) (g := V.size)) V.program)
  let outF : Formula (RFNVar n m L) := var (rfnWire (V.outputs 0))
  have hHF_eq : HF = .and (Formula.iff outF ⊥) ⊤ := by
    simp [HF, V, Circuit.oneGate, circuitExtLines_gate, circuitExtLines_empty, andList, outF]
  have hExt : Frege.DerivableInSymbolSize ([] : List (Formula (RFNVar n m L)))
      (imp HF (Formula.iff outF ⊥)) (imp HF (Formula.iff outF ⊥)).size := by
    rw [hHF_eq]; exact Frege.DerivableInSymbolSize.dAx (.andElimL _ _)
  have hHF_sz : HF.size ≤ 15 := size_andList_circuitExtLines_le _ _
  have hCS_sz : (cnfSatFormula n m L).size ≤ 30 * N ^ 2 := size_cnfSatFormula_quad_le n m L
  have hf : Frege.DerivableInSymbolSize ([] : List (Formula (RFNVar n m L)))
      (imp (imp HF (Formula.iff outF ⊥)) (imp HF (imp outF (imp (cnfSatFormula n m L) ⊥))))
      (Ccf * (30 * N ^ 2 + 1)) :=
    Frege.derivableInSymbolSize_tautSubst (Γ := []) ψcf (Frege.allBool_eq_true_iff.1 (by decide))
      ![HF, outF, cnfSatFormula n m L] (M := 30 * N ^ 2) (fun i => by
        fin_cases i
        · exact hHF_sz.trans (by omega)
        · change outF.size ≤ 30 * N ^ 2; simp only [outF, Proposition.size]; omega
        · exact hCS_sz)
  obtain ⟨Lfin, hLfin, hmfin, hszfin⟩ := (hf.dMp hExt).mono
    (t := (31 * Ccf + 200) * N ^ 2) (by
      have h1 : Ccf * (30 * N ^ 2 + 1) ≤ 31 * Ccf * N ^ 2 := by
        calc Ccf * (30 * N ^ 2 + 1) ≤ Ccf * (31 * N ^ 2) := Nat.mul_le_mul_left _ (by omega)
          _ = 31 * Ccf * N ^ 2 := by ring
      simp only [Proposition.size, Formula.size_iff, outF]
      have hring : 31 * Ccf * N ^ 2 + 200 * N ^ 2 = (31 * Ccf + 200) * N ^ 2 := by ring
      omega)
  exact ⟨Lfin, hLfin.toEF _, hmfin, hszfin⟩

private theorem derivableInSize_rfnFormula_constTrue_zero :
    ∃ C : ℕ, ∀ (m L : ℕ), 0 < m →
      DerivableInSize ([] : List (Formula (RFNVar 0 m L)))
        (rfnFormula (Circuit.oneGate (Boolean.Op.const true) Fin.elim0))
        (C * (m + L + 1) ^ 2) := by
  let ψct : Formula (Fin 3) := imp (var 0) (imp (var 1) (imp (.and ⊥ (var 2)) ⊥))
  let Cct := Frege.tautBound 3 ψct.size
  refine ⟨31 * Cct, fun m L hm => ?_⟩
  let N := m + L + 1
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by dsimp only [N]; omega)
  let V : Circuit Boolean.signature (2 * m * 0 + L) 1 :=
    Circuit.oneGate (Boolean.Op.const true) Fin.elim0
  let H := andList (circuitExtLines (rfnWire (n := 0) (m := m) (L := L) (g := V.size)) V.program)
  let outA : Formula (RFNVar 0 m L) := var (rfnWire (V.outputs 0))
  let tailIdx : List (Fin m) := (List.finRange (m - 1)).map fun j : Fin (m - 1) =>
    ⟨j.val + 1, by omega⟩
  let tailCS := andList (tailIdx.map (clauseSatFormula (n := 0) (m := m) (L := L)))
  have hCS_eq : cnfSatFormula 0 m L = .and ⊥ tailCS := by
    have hfr : List.finRange m = ⟨0, hm⟩ :: tailIdx := by
      apply List.ext_getElem (by simp [tailIdx]; omega)
      intro k _ _; cases k <;> simp [tailIdx]
    have hcl0 : clauseSatFormula (n := 0) (m := m) (L := L) ⟨0, hm⟩ = ⊥ := by
      simp [clauseSatFormula, orList]
    simp only [cnfSatFormula, hfr, List.map_cons, andList, hcl0, tailCS]
  have hCS_sz : (cnfSatFormula 0 m L).size ≤ 30 * N ^ 2 := by
    simpa [N] using size_cnfSatFormula_quad_le 0 m L
  have htail_sz : tailCS.size ≤ 30 * N ^ 2 := by
    have : (cnfSatFormula 0 m L).size = 1 + tailCS.size + 1 := by
      rw [hCS_eq]; simp [Proposition.size]
    omega
  have hH_sz : H.size ≤ 15 := size_andList_circuitExtLines_le _ _
  obtain ⟨Lt, hLt, hmt, hszt⟩ := Frege.derivableInSymbolSize_tautSubst (Γ := []) ψct
    (Frege.allBool_eq_true_iff.1 (by decide)) ![H, outA, tailCS] (M := 30 * N ^ 2) (fun i => by
      fin_cases i
      · exact hH_sz.trans (by omega)
      · change outA.size ≤ 30 * N ^ 2; simp only [outA, Proposition.size]; omega
      · exact htail_sz)
  refine ⟨Lt, hLt.toEF _, ?_, ?_⟩
  · change imp H (imp outA (imp (cnfSatFormula 0 m L) ⊥)) ∈ Lt
    rw [hCS_eq]; exact hmt
  · calc proofSize Lt ≤ Cct * (30 * N ^ 2 + 1) := hszt
      _ ≤ Cct * (31 * N ^ 2) := Nat.mul_le_mul_left _ (by omega)
      _ = 31 * Cct * N ^ 2 := by ring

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
  let fMap := resToRfn n m L
  let fMap' : ResRFNVar n m s → RFNVar n m L := fun v =>
    if v ∈ (rfnResolution n m s hs).atoms then fMap v else .ext (v.toNat + 10)
  have hfMap_not_ext : ∀ v ∈ (rfnResolution n m s hs).atoms, ∀ k : ℕ, fMap v ≠ .ext k := by
    intro v hv k heq
    have hbase : isResBaseVar v = true := by
      simp only [rfnResolution, Proposition.atoms, List.append_nil, List.mem_append] at hv
      exact hv.elim (isResBaseVar_of_mem_atoms_proofValid (hs := hs))
        isResBaseVar_of_mem_atoms_cnfSat
    cases v with
    | posInit _ _ | negInit _ _ | posLine _ _ | negLine _ _ | val _ =>
      simp only [fMap, resToRfn] at heq; cases heq
    | extValid | extSat | extLine _ => cases hbase
  have hfInj' : Function.Injective fMap' := by
    intro a b h
    by_cases ha : a ∈ (rfnResolution n m s hs).atoms <;>
      by_cases hb : b ∈ (rfnResolution n m s hs).atoms <;>
      simp only [fMap', ha, hb, ↓reduceIte, RFNVar.ext.injEq] at h
    · exact resToRfn_injective n m L h
    · exact absurd h (hfMap_not_ext a ha _)
    · exact absurd h.symm (hfMap_not_ext b hb _)
    · exact ResRFNVar.toNat_injective (by omega)
  have hrfnWire_not_ext : ∀ (u : Wire (2 * m * n + L) V.size) (k : ℕ), rfnWire u ≠ .ext k := by
    intro u k heq
    cases u with
    | gate _ => simp only [rfnWire] at heq; cases heq
    | input _ => simp only [rfnWire] at heq; split_ifs at heq
  have hext_not_rfnV : ∀ k : ℕ, RFNVar.ext k ∉ (rfnFormula V).atoms := by
    intro k hk
    simp only [rfnFormula, Proposition.atoms, List.append_nil, List.mem_append,
      mem_atoms_andList_iff, List.mem_singleton] at hk
    rcases hk with ⟨χ, hχ, hχk⟩ | hkOut | hkCS
    · obtain ⟨u, hu⟩ := mem_range_of_mem_atoms_circuitExtLines hχ hχk
      exact hrfnWire_not_ext u k hu.symm
    · exact hrfnWire_not_ext (V.outputs 0) k hkOut.symm
    · simp only [cnfSatFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
        true_and] at hkCS
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hkCS
      simp only [clauseSatFormula, mem_atoms_orList_iff, List.mem_map, List.mem_finRange,
        true_and] at hj
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hj
      simp only [Proposition.atoms, List.append_nil, List.mem_append, List.mem_singleton] at hi
      rcases hi with (h | h) | (h | h) <;> cases h
  have hLrfn_tgt : IsProof [] (rfnFormula V) (Lrfn.map (Proposition.subst (var ∘ fMap'))) :=
    hLrfn.mapAtoms_to (Γ' := []) (φ' := rfnFormula V) hfInj' (fun _ h => by cases h)
      (fun _ _ _ _ h => by cases h) fun v _ hv => by
        dsimp only [fMap']; split_ifs with h
        · exact absurd h hv
        · exact hext_not_rfnV _
  have hCS_map : (resCnfSatFormula n m s).subst (var ∘ fMap) = cnfSatFormula n m L := by
    simp only [resCnfSatFormula, cnfSatFormula, subst_andList, List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [resClauseSatOf, clauseSatFormula, subst_orList, List.map_map, Function.comp_def]
    rfl
  have hRfn_tgt : (rfnResolution n m s hs).subst (var ∘ fMap') =
      imp ((resProofValidFormula n m s hs).subst (var ∘ fMap)) (imp (cnfSatFormula n m L) ⊥) := by
    rw [Frege.subst_congr (ρ₂ := var ∘ fMap)
      (fun v hv => by simp only [Function.comp_apply, fMap', hv, ↓reduceIte])]
    change imp ((resProofValidFormula n m s hs).subst (var ∘ fMap))
      (imp ((resCnfSatFormula n m s).subst (var ∘ fMap)) ⊥) = _
    rw [hCS_map]
  exact ⟨Lrfn.map (Proposition.subst (var ∘ fMap')), hLrfn_tgt,
    hRfn_tgt ▸ List.mem_map_of_mem hmRfn, by rw [Frege.proofSize_map_var]; exact hszRfn⟩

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
  let Ccomp := Frege.tautBound 4 ψcomp.size
  refine ⟨Crfn + 300000 * Ccmp + 3000 * Ccomp + 20000, fun n m L hn hL => ?_⟩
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
  have hPV_map : ψ_in.subst (var ∘ fun i => w (.input i)) =
      (resProofValidFormula n m s hs).subst (var ∘ resToRfn n m L) := by
    dsimp only [ψ_in]; rw [Frege.subst_subst]
    exact Frege.subst_congr fun v hv => by
      simp only [Function.comp_apply, Proposition.subst, w, rfnWire_resInputIdx hn hL hv]
  rw [hPV_map] at hmCmp
  let H := andList (circuitExtLines w V.program)
  let outA : Formula (RFNVar n m L) := var (w (V.outputs 0))
  let PV_m : Formula (RFNVar n m L) := (resProofValidFormula n m s hs).subst (var ∘ resToRfn n m L)
  let CS_m : Formula (RFNVar n m L) := cnfSatFormula n m L
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hN2_15 : N ^ 2 ≤ N ^ 15 := Nat.pow_le_pow_right hN1 (by omega)
  have hN5_15 : N ^ 5 ≤ N ^ 15 := Nat.pow_le_pow_right hN1 (by omega)
  have hN8_15 : N ^ 8 ≤ N ^ 15 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN1
  have hNs : n + m + s + 1 ≤ N :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_self L (2 * n)) (n + m)) 1
  have hPV_raw : (resProofValidFormula n m s hs).size ≤ 60 * N ^ 5 :=
    (size_resProofValidFormula_le n m s hs).trans
      (Nat.mul_le_mul_left 60 (Nat.pow_le_pow_left hNs 5))
  have hPV_sz : PV_m.size ≤ 60 * N ^ 5 := (Frege.size_subst_var_eq ..).trans_le hPV_raw
  have hψ_sz : ψ_in.size ≤ 60 * N ^ 5 := (Frege.size_subst_var_eq ..).trans_le hPV_raw
  have hV_sz : V.size ≤ 120 * N ^ 5 := (size_compileFormula_le ψ_in).trans (by omega)
  have hH_sz : H.size ≤ 1500 * N ^ 5 :=
    (size_andList_circuitExtLines_le w V.program).trans (by omega)
  have hCS_sz : CS_m.size ≤ 30 * N ^ 2 := size_cnfSatFormula_quad_le n m L
  let Mcomp := 1500 * N ^ 5
  obtain ⟨Lco, hLco, hmCo, hszCo⟩ := Frege.derivableInSymbolSize_tautSubst (Γ := []) ψcomp
    (Frege.allBool_eq_true_iff.1 (by decide)) ![H, outA, PV_m, CS_m] (M := Mcomp) (fun i => by
      fin_cases i
      · exact hH_sz
      · exact h1N5.trans (Nat.le_mul_of_pos_left _ (by decide))
      · exact hPV_sz.trans (by omega)
      · have : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by omega)
        exact hCS_sz.trans (by dsimp only [Mcomp]; omega))
  have hmCo' : imp (imp H (imp outA PV_m))
      (imp (imp PV_m (imp CS_m ⊥)) (imp H (imp outA (imp CS_m ⊥)))) ∈ Lco := hmCo
  obtain ⟨M', hM', -, hM'_sz, hM'_mem⟩ :=
    EF.IsProof.cut_frege (Γ := []) (Δ := []) (hLcmp.append hLco) hLrfn (by simp)
  have hmp1 := hM'.mp (hM'_mem _ (List.mem_append_right _ hmCmp))
    (hM'_mem _ (List.mem_append_left _ hmCo'))
  have hmp2 := hmp1.mp (List.mem_cons_of_mem _ (List.mem_append_right _ hmRfn)) List.mem_cons_self
  refine ⟨_, hmp2, List.mem_cons_self, ?_⟩
  have hLrfn_le : proofSize Lrfn ≤ Crfn * N ^ 15 :=
    hszRfn.trans (Nat.mul_le_mul_left Crfn ((Nat.pow_le_pow_left hNs 8).trans hN8_15))
  have hLcmp_le : proofSize Lcmp ≤ 300000 * Ccmp * N ^ 15 := by
    have hcube : (ψ_in.size + 1) ^ 3 ≤ 300000 * N ^ 15 :=
      ((Nat.pow_le_pow_left (by omega : ψ_in.size + 1 ≤ 61 * N ^ 5) 3).trans
        (by rw [mul_pow, ← pow_mul])).trans (Nat.mul_le_mul_right _ (by omega))
    exact (hszCmp.trans (Nat.mul_le_mul_left Ccmp hcube)).trans_eq
      (by rw [mul_left_comm, ← mul_assoc])
  have hLco_le : proofSize Lco ≤ 3000 * Ccomp * N ^ 15 :=
    (hszCo.trans (Nat.mul_le_mul_left Ccomp
      (by dsimp only [Mcomp]; omega : Mcomp + 1 ≤ 3000 * N ^ 15))).trans_eq
      (by rw [mul_left_comm, ← mul_assoc])
  have hM'_le : proofSize M' ≤ proofSize Lco + proofSize Lcmp :=
    hM'_sz.trans (proofSize_append _ _).le
  have hhead : (imp (imp PV_m (imp CS_m ⊥)) (imp H (imp outA (imp CS_m ⊥)))).size +
      (imp H (imp outA (imp CS_m ⊥))).size ≤ 20000 * N ^ 15 := by
    simp only [Proposition.size, outA]; omega
  have hring : Crfn * N ^ 15 + 300000 * Ccmp * N ^ 15 + 3000 * Ccomp * N ^ 15 + 20000 * N ^ 15 =
      (Crfn + 300000 * Ccmp + 3000 * Ccomp + 20000) * N ^ 15 := by
    simp only [add_mul]
  simp only [proofSize_cons, proofSize_append]
  change _ ≤ (Crfn + 300000 * Ccmp + 3000 * Ccomp + 20000) * N ^ 15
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
  let Cbig := Cmain + Ccf + Cct
  refine ⟨.C Cbig * (.X + 1) ^ 15, fun n m L => ?_⟩
  let N := n + m + L + 1
  have hN2_15 : N ^ 2 ≤ N ^ 15 := Nat.pow_le_pow_right (by dsimp only [N]; omega) (by omega)
  have hpoly_eq : (.C Cbig * (.X + 1) ^ 15 : Polynomial ℕ).eval (n + m + L) = Cbig * N ^ 15 := by
    simp [N]
  rw [hpoly_eq]
  change DerivableInSize ([] : List (Formula (RFNVar n m L)))
    (rfnFormula (resVerifierCircuit n m L)) (Cbig * N ^ 15)
  unfold resVerifierCircuit
  split_ifs with hn hL hm
  · exact (hCmain n m L hn hL).mono (Nat.mul_le_mul_right _ (by dsimp only [Cbig]; omega))
  · exact (hCcf n m L).mono (Nat.mul_le_mul (by dsimp only [Cbig]; omega) hN2_15)
  · have hn0 : n = 0 := by omega
    subst hn0
    exact (hCct m L hm).mono (by
      simpa only [N, zero_add] using Nat.mul_le_mul (by dsimp only [Cbig]; omega) hN2_15)
  · exact (hCcf n m L).mono (Nat.mul_le_mul (by dsimp only [Cbig]; omega) hN2_15)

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
