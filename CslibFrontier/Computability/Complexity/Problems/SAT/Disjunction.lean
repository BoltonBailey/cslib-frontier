/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.Units
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Linear-size disjunction of CNF formulas

Given a list of CNF formulas `fs` and a selector base `selBase` exceeding every variable occurring
in `fs`, `Cslib.Complexity.SAT.orCNF selBase fs` forms their disjunction using Tseitin selector
variables `selBase + 0, ..., selBase + (fs.length - 1)`, without distributing clauses across blocks.

## Main definitions

* `Cslib.Complexity.SAT.freshVar`: a variable strictly exceeding every variable of a CNF formula.
* `Cslib.Complexity.SAT.orCNF`: linear-size Tseitin-selector disjunction of a list of CNF formulas.

## Main results

* `Cslib.Complexity.SAT.lt_freshVar`, `Cslib.Complexity.SAT.size_freshVar_le`,
  `Cslib.Complexity.SAT.computableInPolyTime_freshVar`: strict freshness, bit-length bound, and
  polynomial-time computability of `SAT.freshVar`.
* `Cslib.Complexity.SAT.orCNF_mem_SAT_iff`: satisfiability equivalence for `SAT.orCNF`.
* `Cslib.Complexity.SAT.computableInPolyTime_orCNF`: polynomial-time computability of `SAT.orCNF`.
* `Cslib.Complexity.SAT.length_encCNF_orCNF_le`: encoded length bound for `SAT.orCNF`.
-/

public section

namespace Cslib.Complexity.SAT

open Cslib.Logic.PL Turing.MultiTapeTM

/-- Fresh variable strictly exceeding every variable occurring in `φ`. -/
@[expose] def freshVar (φ : CNF ℕ) : ℕ := φ.vars.sum + 1

/-- Every variable occurring in `φ` is strictly smaller than `freshVar φ`. -/
theorem lt_freshVar {φ : CNF ℕ} {v : ℕ} (hv : v ∈ φ.vars) : v < freshVar φ :=
  Nat.lt_succ_of_le (List.le_sum_of_mem hv)

/-- Bit-size upper bound on `freshVar φ` in terms of `(encCNF φ).length`. -/
theorem size_freshVar_le (φ : CNF ℕ) : (freshVar φ).size ≤ 2 * (encCNF φ).length + 2 := by
  have hsum : φ.vars.sum.size ≤ (encCNF φ).length + φ.vars.length.size :=
    Nat.size_sum_le fun v hv => by
      simpa [encNat_apply, Nat.size_eq_bits_len] using length_encNat_le_of_mem_vars hv
  have hvl : φ.vars.length.size ≤ (encCNF φ).length :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (length_vars_le φ)
  have hadd := Nat.size_add_le φ.vars.sum 1
  have h1 : (1 : ℕ).size = 1 := by decide
  rw [freshVar]
  omega

/-- `SAT.freshVar` is computable in polynomial time under `encCNF` and `encNat`. -/
theorem computableInPolyTime_freshVar : ComputableInPolyTime freshVar encCNF encNat := by
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_sum.comp computableInPolyTime_vars) (by polytime)

/-- Linear-size Tseitin-selector disjunction of a list of CNF formulas `fs`, using fresh selector
variables `selBase + 0, ..., selBase + (fs.length - 1)`. -/
@[expose] def orCNF (selBase : ℕ) (fs : List (CNF ℕ)) : CNF ℕ :=
  ((List.range fs.length).map fun i => (selBase + i, true)) ::
    fs.zipIdx.flatMap fun p => p.1.map fun c => (selBase + p.2, false) :: c

/-- `SAT.orCNF selBase fs` is satisfiable iff some formula in `fs` is satisfiable, provided
`selBase` exceeds every variable of every formula in `fs`. -/
theorem orCNF_mem_SAT_iff {selBase : ℕ} {fs : List (CNF ℕ)}
    (hfresh : ∀ ψ ∈ fs, ∀ v ∈ ψ.vars, v < selBase) :
    orCNF selBase fs ∈ SAT ↔ ∃ ψ ∈ fs, ψ ∈ SAT := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [orCNF, CNF.eval_cons, Bool.and_eq_true, Clause.eval_eq_true_iff,
      CNF.eval_flatMap_eq_true_iff] at hσ
    obtain ⟨⟨l, hl, hlt⟩, hblocks⟩ := hσ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have hi' : i < fs.length := List.mem_range.mp hi
    refine ⟨fs[i], List.getElem_mem hi', σ, (CNF.eval_eq_true_iff σ _).mpr fun c hc => ?_⟩
    have hmem : (fs[i], i) ∈ fs.zipIdx := List.mem_iff_getElem.mpr
      ⟨i, by simpa using hi', by simp⟩
    have hblock := (CNF.eval_eq_true_iff σ _).mp (hblocks (fs[i], i) hmem)
    have hcl := hblock ((selBase + i, false) :: c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rw [Clause.eval_cons, Literal.eval_mk, hlt] at hcl
    simpa using hcl
  · rintro ⟨ψ, hψ, σ, hσ⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hψ
    let σ' : ℕ → Bool := fun v => if v < selBase then σ v else decide (v = selBase + i)
    refine ⟨σ', ?_⟩
    rw [orCNF, CNF.eval_cons, Bool.and_eq_true, Clause.eval_eq_true_iff,
      CNF.eval_flatMap_eq_true_iff]
    refine ⟨⟨(selBase + i, true),
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, by simp [σ']⟩, fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj' : j < fs.length := by simpa using hj
    simp only [List.getElem_zipIdx, Nat.zero_add, CNF.eval_map_eq_true_iff, Clause.eval_cons,
      Literal.eval_mk, Bool.or_eq_true, beq_iff_eq]
    intro c hc
    by_cases hji : j = i
    · subst hji
      right
      have hagree : ∀ v ∈ fs[j].vars, σ' v = σ v := fun v hv => by
        simp [σ', hfresh fs[j] (List.getElem_mem hj') v hv]
      have heval : fs[j].eval σ' = true := (CNF.eval_congr hagree).trans hσ
      exact (CNF.eval_eq_true_iff σ' _).mp heval c hc
    · left
      simp [σ', hji]

/-- `SAT.orCNF` is computable in polynomial time whenever its selector base and formula list are. -/
theorem computableInPolyTime_orCNF {γ : Type} {encIn : γ ↪ List Bool}
    {selBase : γ → ℕ} {fs : γ → List (CNF ℕ)}
    (hsel : ComputableInPolyTime selBase encIn encNat)
    (hfs : ComputableInPolyTime fs encIn (encList encCNF)) :
    ComputableInPolyTime (fun x => orCNF (selBase x) (fs x)) encIn encCNF := by
  have hcl0 : ComputableInPolyTime
      (fun x => (List.range (fs x).length).map fun i => (selBase x + i, true))
      encIn (encClause encNat) :=
    ComputableInPolyTime.listTabulate ((ComputableInPolyTime.length_list encCNF).comp hfs)
      ((ComputableInPolyTime.binary_add' (hsel.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))).prod
        (ComputableInPolyTime.const true))
  have hblocks : ComputableInPolyTime
      (fun x => (fs x).zipIdx.flatMap fun p => p.1.map fun c => (selBase x + p.2, false) :: c)
      encIn encCNF := by
    refine ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.zipIdx encCNF).comp hfs) ?_
    have hlit : ComputableInPolyTime
        (fun p : (γ × (CNF ℕ × ℕ)) × Clause ℕ => (selBase p.1.1 + p.1.2.2, false))
        (encProd (encProd encIn (encProd encCNF encUnary)) (encClause encNat))
        (encProd encNat encBool) :=
      (ComputableInPolyTime.binary_add' (hsel.comp (by polytime))
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))).prod
        (ComputableInPolyTime.const false)
    exact ComputableInPolyTime.mapWithInput (by polytime)
      (ComputableInPolyTime.cons' hlit (by polytime))
  exact computableInPolyTime_cons hcl0 hblocks

private theorem length_encCNF_map_cons_le (lit : Literal ℕ) (ψ : CNF ℕ) :
    (encCNF (ψ.map (lit :: ·))).length ≤
      (encCNF ψ).length * (4 * (encProd encNat encBool lit).length + 3) := by
  have hmap : (encCNF (ψ.map (lit :: ·))).length =
      (encCNF ψ).length + ψ.length * (4 * (encProd encNat encBool lit).length + 2) := by
    induction ψ with
    | nil => simp [encCNF]
    | cons c rest ih =>
      simp only [List.map_cons, encCNF, encList_cons, List.length_append, length_delimit,
        List.length_cons] at ih ⊢
      have := ih
      ring_nf at this ⊢
      omega
  have hlen : ψ.length ≤ (encCNF ψ).length := length_le_length_encList _ ψ
  rw [hmap]
  have := Nat.mul_le_mul_right (4 * (encProd encNat encBool lit).length + 2) hlen
  nlinarith

private theorem length_encCNF_orCNF_blocks_le {M B selBase : ℕ} {fs : List (CNF ℕ)}
    (hψ : ∀ ψ ∈ fs, (encCNF ψ).length ≤ M)
    (hlit : ∀ i < fs.length, (encProd encNat encBool (selBase + i, false)).length ≤ B) :
    (encCNF (fs.zipIdx.flatMap fun p => p.1.map fun c => (selBase + p.2, false) :: c)).length ≤
      fs.length * (M * (4 * B + 3)) := by
  have hflat : ∀ (l : List (CNF ℕ × ℕ)),
      (∀ p ∈ l, p.1 ∈ fs ∧ p.2 < fs.length) →
      (encCNF (l.flatMap fun p => p.1.map fun c => (selBase + p.2, false) :: c)).length ≤
        l.length * (M * (4 * B + 3)) := fun l => by
    induction l with
    | nil => intro _; simp [encCNF]
    | cons p rest ih =>
      intro hp
      rw [List.flatMap_cons, length_encCNF_append, List.length_cons, Nat.succ_mul]
      obtain ⟨hp1, hp2⟩ := hp p List.mem_cons_self
      have h1 := length_encCNF_map_cons_le (selBase + p.2, false) p.1
      have h2 : (encCNF p.1).length *
          (4 * (encProd encNat encBool (selBase + p.2, false)).length + 3) ≤
          M * (4 * B + 3) :=
        Nat.mul_le_mul (hψ p.1 hp1) (by have := hlit p.2 hp2; omega)
      have h3 := ih fun q hq => hp q (List.mem_cons_of_mem _ hq)
      omega
  simpa [List.length_zipIdx] using hflat fs.zipIdx fun p hp => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj' : j < fs.length := by simpa using hj
    exact ⟨by simp, by simpa using hj'⟩

/-- Encoded length upper bound for `SAT.orCNF selBase fs` in terms of `selBase.size ≤ S`,
`fs.length ≤ 2 ^ k`, and per-formula bound `M`. -/
theorem length_encCNF_orCNF_le {S M k selBase : ℕ} {fs : List (CNF ℕ)}
    (hsel : selBase.size ≤ S) (hlen : fs.length ≤ 2 ^ k)
    (hψ : ∀ ψ ∈ fs, (encCNF ψ).length ≤ M) :
    (encCNF (orCNF selBase fs)).length + 1 ≤
      2 ^ k * (M + 1) * (8 * (S + k) + 20) := by
  set B := 2 * (S + k) + 4
  have hlit_le : ∀ i < fs.length, ∀ pol : Bool,
      (encProd encNat encBool (selBase + i, pol)).length ≤ B := fun i hi pol => by
    have hisz : i.size ≤ k := Nat.size_le.mpr (hi.trans_le hlen)
    have hadd := Nat.size_add_le selBase i
    simp only [length_encProd, encNat_apply, encBool_apply, List.length_singleton,
      Nat.size_eq_bits_len]
    omega
  have hcl0 : (encList (encProd encNat encBool)
      ((List.range fs.length).map fun i => (selBase + i, true))).length ≤
      fs.length * (2 * B + 1) := by
    refine (length_encList_le _ _ (b := B) fun l hl => ?_).trans (by simp)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact hlit_le i (List.mem_range.mp hi) true
  have hblocks := length_encCNF_orCNF_blocks_le hψ fun i hi => hlit_le i hi false
  have h0' : 2 * (encList (encProd encNat encBool)
      ((List.range fs.length).map fun i => (selBase + i, true))).length ≤
      2 ^ k * (4 * B + 2) := calc
    2 * _ ≤ 2 * (fs.length * (2 * B + 1)) := Nat.mul_le_mul_left 2 hcl0
    _ ≤ 2 * (2 ^ k * (2 * B + 1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hlen)
    _ = 2 ^ k * (4 * B + 2) := by ring
  have h1' : (encCNF (fs.zipIdx.flatMap fun p => p.1.map fun c =>
      (selBase + p.2, false) :: c)).length ≤ 2 ^ k * (M * (4 * B + 3)) :=
    hblocks.trans (Nat.mul_le_mul_right _ hlen)
  have htot : (encCNF (orCNF selBase fs)).length + 1 ≤
      2 ^ k * (4 * B + 4 + M * (4 * B + 3)) := by
    rw [orCNF, encCNF, encList_cons, List.length_append, length_delimit]
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    change 2 * _ + 1 + (encCNF _).length + 1 ≤ _
    nlinarith
  have hmul : 4 * B + 4 + M * (4 * B + 3) ≤ (M + 1) * (8 * (S + k) + 20) := by
    have hB : 4 * B + 4 = 8 * (S + k) + 20 := by dsimp [B]; ring
    nlinarith
  calc (encCNF (orCNF selBase fs)).length + 1
      ≤ 2 ^ k * (4 * B + 4 + M * (4 * B + 3)) := htot
    _ ≤ 2 ^ k * ((M + 1) * (8 * (S + k) + 20)) := Nat.mul_le_mul_left _ hmul
    _ = 2 ^ k * (M + 1) * (8 * (S + k) + 20) := by ring

end Cslib.Complexity.SAT
