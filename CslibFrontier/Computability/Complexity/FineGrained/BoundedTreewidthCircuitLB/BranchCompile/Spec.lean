/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.BranchCompile.Core
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Tactic.Linarith

/-!
# Correctness of branching CNF compilation for packed witness formulas

Internal module for
`CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.BranchCompile`.
Proves clause-width bounds, variable-count bounds, and exact soundness/completeness between
`packedFormula` evaluated on a `CutTemplate` witness circuit and universal unsatisfiability of
`allBranchCNFsFromTemplates`.
-/

public section

namespace Cslib.Complexity.BoundedTreewidthCircuitLB.BranchCompileInternal

open Cslib.Logic.PL Cslib.BitonicSort Cslib.Complexity.CookLevin.Quasilinear

/-! ### Clause-shape and layout indexing helpers -/

private def CarryCond (τ p t : ℕ) (cl₀ : Clause ℕ) : Prop :=
  (∃ l ∈ cl₀, (l.1 / 2 ^ τ) % 8 ≠ 0 ∧ l.1 % 2 ^ τ = 1) →
    p < τ ∧ (∀ j < p, t.testBit j = true) ∧ t.testBit p = false

private theorem clause_eq_three {cl : Clause ℕ} (hlen : cl.length = 3) :
    cl = [cl.getD 0 (0, true), cl.getD 1 (0, true), cl.getD 2 (0, true)] := by
  rcases cl with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp_all

private theorem length_packedClauseAt (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool) (i : ℕ) :
    (packedClauseAt Λ D X i).length = 3 := by
  simp [packedClauseAt, Clause.relabel, Layout.length_clauseAt]

private theorem length_lt_N (spec : PackedSpec) (x : List Bool) : x.length < (spec.layout x).N :=
  (show x.length < x.length + spec.κ + 1 by omega).trans Nat.lt_two_pow_self

private theorem pay0Field_lt_RB (Λ : Layout) {j b : ℕ} (hj : j < Λ.k) (hb : b < Λ.P) :
    pay0Field Λ j b < Λ.RB := by
  have hC := Λ.C_le_RB
  have hpos := Λ.offPos_add_W_le_RB hj
  unfold pay0Field Layout.P Layout.W Layout.offTape Layout.C at *
  split_ifs <;> omega

private theorem packVar_pay0_of_ge (Λ : Layout) (R : ℕ) {j w b : ℕ} (hj : j < Λ.k) (hw : w < Λ.N)
    (hb1 : Λ.τ ≤ b) (hb2 : b < Λ.P) :
    packVar Λ R (Λ.pay0 j w b) = w + Λ.N * (1 + 8 * pay0Field Λ j b) := by
  have hnot : ¬ b < Λ.τ := by omega
  have hlt := pay0Field_lt_RB Λ hj hb2
  unfold Layout.pay0 pay0Field at *
  simp only [hnot, ↓reduceIte]
  split_ifs at hlt ⊢ <;> exact packVar_vRec Λ R hw hlt

private theorem blockClauseIdx_lt_two_pow_addressBits (Λ : Layout) (R : ℕ) {fam : Family}
    (hsw : fam ≠ .switch) {inst gIdx s : ℕ} (hinst : inst < Λ.count fam) (hg : gIdx < Λ.G R)
    (hs : s < 4) :
    blockClauseIdx Λ R fam inst gIdx s < 2 ^ Λ.addressBits R := by
  have hfi : fam.index < 7 := by cases fam <;> first | decide | exact absurd rfl hsw
  have hM : inst < Λ.MAXI := lt_of_lt_of_le hinst (Λ.count_le_MAXI hsw)
  have h1 : fam.index * Λ.MAXI + inst < 7 * Λ.MAXI := by nlinarith
  have h2 : (fam.index * Λ.MAXI + inst) * Λ.G R + gIdx < 7 * Λ.MAXI * Λ.G R := by nlinarith
  have h3 : blockClauseIdx Λ R fam inst gIdx s < 4 * Λ.count .switch + 28 * Λ.MAXI * Λ.G R := by
    unfold blockClauseIdx
    nlinarith
  exact h3.trans_le (Nat.le_pow_clog one_lt_two _)

private theorem eval_tautClause_relabel (f : ℕ → Bool) (g : ℕ → ℕ) :
    (Layout.tautClause.relabel g).eval f = true := by
  simp only [Layout.tautClause, Clause.relabel, List.map_cons, List.map_nil, Prod.map,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval]
  cases f (g 0) <;> rfl

/-! ### Switch-gate family specification -/

private theorem switch_packedClauseAt_eq (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {j ℓ b s t : ℕ} (hj : j < Λ.k) (hℓ : ℓ < Λ.L) (hb : b < Λ.P) (hs : s < 4) (ht : t < Λ.N) :
    let R := D.pairs.length
    let e := Λ.expo ℓ
    let o := t + Λ.N * (2 + 8 * ((j * Λ.L + ℓ) * Λ.P + b))
    let c := low e t + Λ.N * (3 + 8 * (j * Λ.L + ℓ))
    let mid := packVar Λ R (Λ.arrAt j ℓ (if 2 ≤ s then t else partner e t) b)
    packedClauseAt Λ D X (4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s) =
      [(c, decide (2 ≤ s)), (mid, decide (s = 1 ∨ 3 ≤ s)), (o, !decide (s = 1 ∨ 3 ≤ s))] := by
  set R := D.pairs.length
  set e := Λ.expo ℓ
  set inst := ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b
  have hi_lt : 4 * inst + s < 4 * Λ.countAt Family.switch.index := by
    have h1 : j * Λ.L + ℓ < Λ.k * Λ.L := by nlinarith
    have h2 : (j * Λ.L + ℓ) * Λ.N + t < Λ.k * Λ.L * Λ.N := by nlinarith
    have h3 : inst < Λ.count .switch := by
      change ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b < Λ.k * Λ.L * Λ.N * Λ.P
      nlinarith
    rw [Λ.countAt_index]
    omega
  have ho := packVar_vArr Λ R hj hℓ ht hb
  have hc := packVar_vFlag Λ R hj hℓ ((low_le e t).trans_lt ht)
  unfold packedClauseAt Layout.clauseAt
  rw [ite_eq_left hi_lt, show (4 * inst + s) / 4 = inst by omega,
    show (4 * inst + s) % 4 = s by omega, Λ.famGatesAt_index]
  simp only [Layout.famGates, Layout.famDefs, Layout.famCons, List.nil_append,
    List.getD_cons_zero, inst, Nat.mul_add_mod_of_lt, Nat.mul_add_div_of_lt, hb, ht, hℓ,
    Gate.clause]
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;>
    simp [Clause.relabel, ho, hc, e, R]

private theorem switch_mid_wireModeRel (Λ : Layout) (R : ℕ) {j ℓ b s t : ℕ}
    (hj : j < Λ.k) (hℓ : ℓ < Λ.L) (hb : b < Λ.P) (ht : t < Λ.N) (bBit : Bool)
    (hbit : ℓ = 0 ∧ b < Λ.τ → t.testBit b = bBit) :
    ∃ lowVal, packVar Λ R (Λ.arrAt j ℓ (if 2 ≤ s then t else partner (Λ.expo ℓ) t) b) =
        lowVal + 2 ^ Λ.τ * switchMidHigh Λ j ℓ b s bBit ∧
      WireModeRel Λ.τ t (switchMidMode Λ.τ ℓ b s) (switchMidParam Λ ℓ s) 0 lowVal := by
  have he : Λ.expo ℓ < Λ.τ := Λ.expo_lt hℓ
  set u := if 2 ≤ s then t else partner (Λ.expo ℓ) t
  have hu : u < Λ.N := by
    dsimp only [u]
    split_ifs <;> first | exact ht | exact partner_lt he ht
  by_cases h0b : ℓ = 0 ∧ b < Λ.τ
  · rcases h0b with ⟨rfl, hbτ⟩
    refine ⟨0, ?_, Or.inl ⟨by simp [switchMidMode, hbτ], rfl, Λ.N_pos⟩⟩
    have hbit_u : u.testBit b =
        ((decide (2 ≤ s) && bBit) || (!decide (2 ≤ s) && (bBit ^^ decide (b = Λ.expo 0)))) := by
      dsimp only [u]
      by_cases hs : 2 ≤ s <;> simp [hs, testBit_partner, hbit ⟨rfl, hbτ⟩]
    simp only [switchMidHigh, hbτ, and_self, ↓reduceIte, Layout.arrAt, Layout.pay0, zero_add,
      cond08, ← hbit_u]
    cases u.testBit b
    · simp [Layout.vFF, packVar_one, show Λ.N = 2 ^ Λ.τ from rfl]
    · simp [Layout.vTT, packVar_zero]
  · have hpack : packVar Λ R (Λ.arrAt j ℓ u b) = u + 2 ^ Λ.τ * switchMidHigh Λ j ℓ b s bBit := by
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        simp only [switchMidHigh, show ¬ b < Λ.τ by omega, and_false, ↓reduceIte, Layout.arrAt]
        exact packVar_pay0_of_ge Λ R hj hu (by omega) hb
      · simp only [switchMidHigh, hℓ0, false_and, ↓reduceIte, Layout.arrAt]
        exact packVar_vArr Λ R hj (by omega) hu hb
    by_cases hs : 2 ≤ s
    · refine ⟨t, by simpa only [u, hs, ↓reduceIte] using hpack,
        Or.inr (Or.inl ⟨by simp [switchMidMode, h0b, hs], rfl⟩)⟩
    · refine ⟨partner (Λ.expo ℓ) t, by simpa only [u, hs, ↓reduceIte] using hpack,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [switchMidMode, h0b, hs],
          by simp [switchMidParam, hs], by simp [switchMidParam, hs, he]⟩)))⟩

private theorem switchBranchCNF_spec (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {r cutLen : ℕ} (T : CutTemplate r cutLen)
    {j ℓ b s : ℕ} (hj : j < Λ.k) (hℓ : ℓ < Λ.L) (hb : b < Λ.P) (hs : s < 4) :
    (∀ t < Λ.N, (packedClauseAt Λ D X
        (4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s)).eval T.evalNat = true) ↔
    ∀ φ ∈ (if ℓ = 0 ∧ b < Λ.τ then
        [switchBranchCNF Λ r cutLen T.cnfF T.cnfT j ℓ b s false,
         switchBranchCNF Λ r cutLen T.cnfF T.cnfT j ℓ b s true]
      else [switchBranchCNF Λ r cutLen T.cnfF T.cnfT j ℓ b s false]), ¬ φ.Satisfiable := by
  have hmap (p : Prop) [Decidable p] (f : Bool → CNF ℕ) :
      (if p then [f false, f true] else [f false]) = (if p then [false, true] else [false]).map f :=
    by split_ifs <;> rfl
  rw [hmap, List.forall_mem_map]
  have h := branchFamily_unsat_iff (τ := Λ.τ) (cutLen := cutLen)
    (bs := if ℓ = 0 ∧ b < Λ.τ then [false, true] else [false])
    (P := fun _ => True) (Q := fun bBit t => ℓ = 0 ∧ b < Λ.τ → t.testBit b = bBit)
    (evalCl := fun t =>
      (packedClauseAt Λ D X (4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s)).eval T.evalNat)
    (units := switchUnits Λ.τ ℓ b) (body := switchBody Λ r cutLen T.cnfF T.cnfT j ℓ b s)
    (fun bBit _ σ hsat => ⟨trivial, fun h0b =>
      (testBit_bitsNat σ h0b.2).trans (by simpa [switchUnits, h0b] using hsat)⟩)
    (fun t _ _ => by
      let bBit : Bool := if ℓ = 0 ∧ b < Λ.τ then t.testBit b else false
      refine ⟨bBit, ?_, fun h0b => by simp [bBit, h0b], fun σ hσ => ?_⟩
      · split_ifs with h0b
        · cases t.testBit b <;> simp [bBit, h0b]
        · simp [bBit, h0b]
      · unfold switchUnits
        split_ifs with h0b <;> simp [bBit, h0b, hσ])
    (fun bBit _ t ht hbit => by
      obtain ⟨mLow, hmEq, hmRel⟩ :=
        switch_mid_wireModeRel Λ D.pairs.length (s := s) hj hℓ hb ht bBit hbit
      have hcRel : WireModeRel Λ.τ t 4 (Λ.expo ℓ) 0 (low (Λ.expo ℓ) t) :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Λ.expo_lt hℓ⟩)))
      have hoRel : WireModeRel Λ.τ t 1 0 0 t := Or.inr (Or.inl ⟨rfl, rfl⟩)
      rw [switch_packedClauseAt_eq Λ D X hj hℓ hb hs ht]
      simpa only [switchBody, show Λ.N = 2 ^ Λ.τ from rfl, hmEq] using
        threeCopyBranch_sat_iff T ht hcRel hmRel hoRel (s0 := decide (2 ≤ s))
          (s1 := decide (s = 1 ∨ 3 ≤ s)) (s2 := !decide (s = 1 ∨ 3 ≤ s)))
  simpa only [true_imp_iff, show Λ.N = 2 ^ Λ.τ from rfl, switchBranchCNF] using h

/-! ### Fixed and shifted clause-family specifications -/

private theorem clauseBranchBody_sat_iff {τ r cutLen t p : ℕ} (T : CutTemplate r cutLen)
    (ht : t < 2 ^ τ) {shifted : Bool} {cl₀ cl : Clause ℕ} (hcl : cl.length = 3)
    (hmode : ∀ c < 3,
      let l := cl₀.getD c (0, true)
      ∃ lv, cl.getD c (0, true) = (lv + 2 ^ τ * (l.1 / 2 ^ τ), l.2) ∧
        WireModeRel τ t (clauseLitMode shifted (l.1 / 2 ^ τ) (l.1 % 2 ^ τ)) p (l.1 % 2 ^ τ) lv) :
    let body := clauseBranchBody τ r (2 ^ τ) cutLen T.cnfF T.cnfT shifted p cl₀
    (∀ σ : ℕ → Bool, (∀ k < τ, σ k = t.testBit k) → body.eval σ = true →
      cl.eval T.evalNat = false) ∧
    (cl.eval T.evalNat = false →
      ∃ zs : Fin 3 → Fin cutLen → Bool, body.eval (combineBranchAssign τ cutLen t zs) = true) := by
  obtain ⟨lv0, heq0, hr0⟩ := hmode 0 (by decide)
  obtain ⟨lv1, heq1, hr1⟩ := hmode 1 (by decide)
  obtain ⟨lv2, heq2, hr2⟩ := hmode 2 (by decide)
  rw [clause_eq_three hcl, heq0, heq1, heq2]
  exact threeCopyBranch_sat_iff T ht hr0 hr1 hr2

private theorem fixedClauseBranchCNF_spec {τ r cutLen : ℕ} (T : CutTemplate r cutLen)
    {cl : Clause ℕ} (hlen : cl.length = 3) :
    cl.eval T.evalNat = true ↔
      ¬ (clauseBranchCNF τ r (2 ^ τ) cutLen T.cnfF T.cnfT [] false 0 cl).Satisfiable := by
  have h := branchFamily_unsat_iff (τ := τ) (cutLen := cutLen) (bs := [()])
    (P := fun _ => True) (Q := fun _ _ => True) (evalCl := fun _ => cl.eval T.evalNat)
    (units := fun _ => [])
    (body := fun _ => clauseBranchBody τ r (2 ^ τ) cutLen T.cnfF T.cnfT false 0 cl)
    (fun _ _ _ _ => ⟨trivial, trivial⟩)
    (fun _ _ _ => ⟨(), List.mem_singleton_self (), trivial, fun _ _ => rfl⟩)
    (fun _ _ t ht _ => clauseBranchBody_sat_iff T ht hlen fun c _ =>
      ⟨(cl.getD c (0, true)).1 % 2 ^ τ, Prod.ext (by
          have := Nat.div_add_mod (cl.getD c (0, true)).1 (2 ^ τ)
          omega) rfl,
        Or.inl ⟨by simp [clauseLitMode], rfl, Nat.mod_lt _ (Nat.two_pow_pos τ)⟩⟩)
  exact ⟨fun hev => (h.mp fun _ _ _ => hev) () (List.mem_singleton_self ()),
    fun hunsat => h.mpr (fun _ _ => hunsat) 0 (Nat.two_pow_pos τ) trivial⟩

private theorem shiftLit_wireModeRel {τ : ℕ} {cl₀ : Clause ℕ} (hlen : cl₀.length = 3)
    (hlow : ∀ l ∈ cl₀, l.1 % 2 ^ τ ≤ 1) {t p : ℕ} (hcarry : CarryCond τ p t cl₀)
    {c : ℕ} (hc : c < 3) :
    let l := cl₀.getD c (0, true)
    ∃ lowVal, (cl₀.relabel (shiftPacked (2 ^ τ) t)).getD c (0, true) =
        (lowVal + 2 ^ τ * (l.1 / 2 ^ τ), l.2) ∧
      WireModeRel τ t (clauseLitMode true (l.1 / 2 ^ τ) (l.1 % 2 ^ τ)) p (l.1 % 2 ^ τ) lowVal := by
  have hc' : c < cl₀.length := by omega
  have hmem : cl₀.getD c (0, true) ∈ cl₀ := List.getD_mem (0, true) hc'
  have hget : (cl₀.relabel (shiftPacked (2 ^ τ) t)).getD c (0, true) =
      (shiftPacked (2 ^ τ) t (cl₀.getD c (0, true)).1, (cl₀.getD c (0, true)).2) := by
    simp [Clause.relabel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Prod.map]
  have hle1 : (cl₀.getD c (0, true)).1 % 2 ^ τ ≤ 1 := hlow _ hmem
  dsimp only
  rw [hget]
  generalize hv : (cl₀.getD c (0, true)).1 = v at hle1 ⊢
  by_cases htag : (v / 2 ^ τ) % 8 = 0
  · refine ⟨v % 2 ^ τ, Prod.ext ?_ rfl,
      Or.inl ⟨by simp [clauseLitMode, htag], rfl, Nat.mod_lt _ (Nat.two_pow_pos τ)⟩⟩
    have := Nat.div_add_mod v (2 ^ τ)
    simp only [shiftPacked, htag, ↓reduceIte]
    omega
  · by_cases hl0 : v % 2 ^ τ = 0
    · refine ⟨t, Prod.ext ?_ rfl, Or.inr (Or.inl ⟨by simp [clauseLitMode, htag, hl0], rfl⟩)⟩
      simp only [shiftPacked, htag, hl0, ↓reduceIte]
      omega
    · have hl1 : v % 2 ^ τ = 1 := by omega
      obtain ⟨hp, hones, hfp⟩ := hcarry ⟨cl₀.getD c (0, true), hmem, hv.symm ▸ htag, hv.symm ▸ hl1⟩
      refine ⟨t + 1, Prod.ext (by simp [shiftPacked, htag, hl1]) rfl,
        Or.inr (Or.inr (Or.inl ⟨by simp [clauseLitMode, htag, hl0], rfl, hp, hones, hfp⟩))⟩

private theorem shiftedClauseBranchCNF_spec {τ r cutLen B : ℕ} (T : CutTemplate r cutLen)
    {P : ℕ → Prop} {unitsFn : ℕ → CNF ℕ} {pFn : ℕ → ℕ} {cl₀ : Clause ℕ}
    (hlen : cl₀.length = 3) (hlow : ∀ l ∈ cl₀, l.1 % 2 ^ τ ≤ 1)
    (hsound : ∀ b < B, ∀ (σ : ℕ → Bool), (unitsFn b).eval σ = true →
      P (bitsNat τ σ) ∧ CarryCond τ (pFn b) (bitsNat τ σ) cl₀)
    (hcomp : ∀ t < 2 ^ τ, P t → ∃ b < B, CarryCond τ (pFn b) t cl₀ ∧
      ∀ σ : ℕ → Bool, (∀ k < τ, σ k = t.testBit k) → (unitsFn b).eval σ = true) :
    (∀ t < 2 ^ τ, P t → (cl₀.relabel (shiftPacked (2 ^ τ) t)).eval T.evalNat = true) ↔
    ∀ b < B, ¬ (clauseBranchCNF τ r (2 ^ τ) cutLen T.cnfF T.cnfT
        (unitsFn b) true (pFn b) cl₀).Satisfiable := by
  have h := branchFamily_unsat_iff (τ := τ) (cutLen := cutLen) (bs := List.range B)
    (P := P) (Q := fun b t => CarryCond τ (pFn b) t cl₀)
    (evalCl := fun t => (cl₀.relabel (shiftPacked (2 ^ τ) t)).eval T.evalNat)
    (units := unitsFn)
    (body := fun b => clauseBranchBody τ r (2 ^ τ) cutLen T.cnfF T.cnfT true (pFn b) cl₀)
    (fun b hb σ hsat => hsound b (List.mem_range.mp hb) σ hsat)
    (fun t ht hPt =>
      let ⟨b, hb, hc, hu⟩ := hcomp t ht hPt
      ⟨b, List.mem_range.mpr hb, hc, hu⟩)
    (fun _ _ _ ht hcarry => clauseBranchBody_sat_iff T ht (by simp [Clause.relabel, hlen])
      fun _ hc => shiftLit_wireModeRel hlen hlow hcarry hc)
  simpa only [List.mem_range, clauseBranchCNF] using h

private theorem shifted_carry_iff (Λ : Layout) {r cutLen : ℕ} (T : CutTemplate r cutLen)
    {cl₀ : Clause ℕ} (hlen : cl₀.length = 3) (hlow : ∀ l ∈ cl₀, l.1 % Λ.N ≤ 1) :
    (∀ t < Λ.N - 1, (cl₀.relabel (shiftPacked Λ.N t)).eval T.evalNat = true) ↔
    ∀ p < Λ.τ, ¬ (clauseBranchCNF Λ.τ r Λ.N cutLen T.cnfF T.cnfT
        (carryUnits p) true p cl₀).Satisfiable := by
  have h := shiftedClauseBranchCNF_spec (τ := Λ.τ) (B := Λ.τ) T
    (P := fun t => t < Λ.N - 1) (unitsFn := carryUnits) (pFn := id) hlen hlow
    (fun p hp σ hsat => by
      obtain ⟨ho, hf⟩ := (eval_carryUnits_iff p σ).mp hsat
      have hones : ∀ k < p, (bitsNat Λ.τ σ).testBit k = true := fun k hk =>
        (testBit_bitsNat σ (hk.trans hp)).trans (ho k hk)
      have hfp : (bitsNat Λ.τ σ).testBit p = false := (testBit_bitsNat σ hp).trans hf
      have ht := bitsNat_lt Λ.τ σ
      have hne : bitsNat Λ.τ σ ≠ 2 ^ Λ.τ - 1 := fun h => by
        rw [h, Nat.testBit_two_pow_sub_one, decide_eq_true hp] at hfp
        exact Bool.false_ne_true hfp.symm
      exact ⟨by
          have : Λ.N = 2 ^ Λ.τ := rfl
          omega,
        fun _ => ⟨hp, hones, hfp⟩⟩)
    (fun t _ ht_sub => by
      obtain ⟨p, hp, hfp, hones⟩ := Nat.exists_lowest_zero (n := Λ.τ) ht_sub
      exact ⟨p, hp, fun _ => ⟨hp, hones, hfp⟩, fun σ hσ =>
        (eval_carryUnits_iff p σ).mpr ⟨fun k hk => (hσ k (hk.trans hp)).trans (hones k hk),
          (hσ p hp).trans hfp⟩⟩)
  exact ⟨fun hall => h.mp fun t _ ht => hall t ht,
    fun hunsat t ht => h.mpr hunsat t (lt_of_lt_of_le ht (Nat.sub_le _ _)) ht⟩

private theorem shifted_inSymGe_iff (spec : PackedSpec) (x : List Bool) {cutLen : ℕ}
    (T : CutTemplate (packedWidthR (spec.layout x) spec.D.pairs.length) cutLen)
    {gIdx s : ℕ} (hg : gIdx < (spec.layout x).G spec.D.pairs.length) (hs : s < 4) :
    let Λ := spec.layout x
    let R := spec.D.pairs.length
    (∀ t, x.length ≤ t → t < Λ.N →
      (packedClauseAt Λ spec.D (x[·]?) (blockClauseIdx Λ R .inSym t gIdx s)).eval T.evalNat =
        true) ↔
    ∀ d < Λ.τ + 1, ¬ (clauseBranchCNF Λ.τ (packedWidthR Λ R) Λ.N cutLen T.cnfF T.cnfT
        (geUnits Λ.τ x.length d) true 0
        (packedClauseAt Λ spec.D (fun _ => none)
          (blockClauseIdx Λ R .inSym 0 gIdx s))).Satisfiable := by
  intro Λ R
  set cl₀ := packedClauseAt Λ spec.D (fun _ => none) (blockClauseIdx Λ R .inSym 0 gIdx s)
  have hzero : ∀ l ∈ cl₀, l.1 % Λ.N = 0 := fun l hl =>
    (packed_low_le_one_of_template Λ spec.D hg hs (Or.inr (Or.inl ⟨rfl, rfl⟩)) hl).2 rfl
  have hvac (t : ℕ) : CarryCond Λ.τ 0 t cl₀ := fun ⟨l, hl, _, h1⟩ => by
    have : l.1 % 2 ^ Λ.τ = 0 := hzero l hl
    omega
  have h := shiftedClauseBranchCNF_spec (τ := Λ.τ) (B := Λ.τ + 1) T
    (P := fun t => x.length ≤ t) (unitsFn := geUnits Λ.τ x.length) (pFn := fun _ => 0)
    (length_packedClauseAt Λ spec.D _ _)
    (fun l hl => (hzero l hl).trans_le (by decide))
    (fun d hd σ hsat => ⟨eval_geUnits_sound (length_lt_N spec x) hd
      (fun _ hk => (testBit_bitsNat σ hk).symm) hsat, hvac _⟩)
    (fun t ht hle =>
      let ⟨d, hd, hge⟩ := exists_eval_geUnits_of_le ht hle
      ⟨d, hd, hvac t, hge⟩)
  have hrew (t : ℕ) (hle : x.length ≤ t) (ht : t < Λ.N) :=
    packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
      (fam := .inSym) (by decide) ht Λ.N_pos hg hs
      (famGates_inSym_shift Λ spec.D (x[·]?) ht (List.getElem?_eq_none hle))
  exact ⟨fun hall => h.mp fun t ht hle => hrew t hle ht ▸ hall t hle ht,
    fun hunsat t hle ht => (hrew t hle ht).symm ▸ h.mpr hunsat t ht hle⟩

private theorem shifted_family_carry_iff (spec : PackedSpec) (x : List Bool) {cutLen : ℕ}
    (T : CutTemplate (packedWidthR (spec.layout x) spec.D.pairs.length) cutLen)
    {fam : Family} {instOf : ℕ → ℕ} {inst₀ gIdx s : ℕ}
    (hg : gIdx < (spec.layout x).G spec.D.pairs.length) (hs : s < 4)
    (htempl : (fam = .step ∧ inst₀ = 0 ∧ instOf = id) ∨
      (∃ j < (spec.layout x).k, fam = .workMove ∧ inst₀ = j ∧
        instOf = (· * (spec.layout x).k + j)) ∨
      (∃ j < (spec.layout x).k, fam = .sorted ∧ inst₀ = j * (spec.layout x).N + 1 ∧
        instOf = fun t => j * (spec.layout x).N + (t + 1))) :
    let Λ := spec.layout x
    let R := spec.D.pairs.length
    (∀ t < Λ.N - 1, (packedClauseAt Λ spec.D (x[·]?)
        (blockClauseIdx Λ R fam (instOf t) gIdx s)).eval T.evalNat = true) ↔
    ∀ p < Λ.τ, ¬ (clauseBranchCNF Λ.τ (packedWidthR Λ R) Λ.N cutLen T.cnfF T.cnfT
        (carryUnits p) true p (packedClauseAt Λ spec.D (fun _ => none)
          (blockClauseIdx Λ R fam inst₀ gIdx s))).Satisfiable := by
  intro Λ R
  have hN := Λ.two_le_N
  have hlow : ∀ l ∈ packedClauseAt Λ spec.D (fun _ => none) (blockClauseIdx Λ R fam inst₀ gIdx s),
      l.1 % Λ.N ≤ 1 := fun l hl => by
    refine (packed_low_le_one_of_template Λ spec.D hg hs ?_ hl).1
    rcases htempl with ⟨rfl, rfl, _⟩ | ⟨j, hj, rfl, hinst0, _⟩ | ⟨j, hj, rfl, hinst0, _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, hinst0⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, hinst0⟩))
  have hshift : ∀ t < Λ.N - 1,
      packedClauseAt Λ spec.D (x[·]?) (blockClauseIdx Λ R fam (instOf t) gIdx s) =
        (packedClauseAt Λ spec.D (fun _ => none)
          (blockClauseIdx Λ R fam inst₀ gIdx s)).relabel (shiftPacked Λ.N t) := by
    intro t ht
    have ht1 : t + 1 < Λ.N := by omega
    let mkRel (fam : Family) :=
      packedClauseAt_eq_relabel_of_gateMapVars (fam := fam) Λ spec.D (x[·]?) (fun _ => none)
    rcases htempl with ⟨rfl, rfl, rfl⟩ | ⟨j, hj, rfl, hinst0, rfl⟩ | ⟨j, hj, rfl, hinst0, rfl⟩
    · exact mkRel .step (by decide) ht (Nat.sub_pos_of_lt hN) hg hs
        (famGates_step_shift Λ spec.D (x[·]?) ht)
    · rw [hinst0]
      exact mkRel .workMove (by decide)
        (by
          change t * Λ.k + j < (Λ.N - 1) * Λ.k
          nlinarith)
        (hj.trans_le (Nat.le_mul_of_pos_left _ (by omega))) hg hs
        (famGates_workMove_shift Λ spec.D (x[·]?) ht hj)
    · rw [hinst0]
      exact mkRel .sorted (by decide)
        (by
          change j * Λ.N + (t + 1) < Λ.k * Λ.N
          nlinarith)
        (by
          change j * Λ.N + 1 < Λ.k * Λ.N
          nlinarith) hg hs
        (famGates_sorted_succ_shift Λ spec.D (x[·]?) ht hj)
  refine (forall_congr' fun t => forall_congr' fun ht => ?_).trans
    (shifted_carry_iff Λ T (length_packedClauseAt Λ spec.D _ _) hlow)
  rw [hshift t ht]

/-! ### Width, variable count, formula partition, and top-level specification -/

private theorem allBranchCNFsFromTemplates_width_vars (spec : PackedSpec) (x : List Bool)
    {K_chk cutLen : ℕ} {cnfF cnfT : CNF ℕ}
    (hF : BoundedCNF (K_chk + 1) (packedWidthR (spec.layout x) spec.D.pairs.length + cutLen) cnfF)
    (hT : BoundedCNF (K_chk + 1) (packedWidthR (spec.layout x) spec.D.pairs.length + cutLen) cnfT) :
    ∀ φ ∈ allBranchCNFsFromTemplates spec x cnfF cnfT cutLen,
      (∀ cl ∈ φ, cl.length ≤ K_chk + 1) ∧ φ.numVars ≤ (spec.layout x).τ + 3 * cutLen := by
  intro φ hφ
  simp only [allBranchCNFsFromTemplates, fixedBranchCNFs, shiftedBranchCNFs, inSymGeBranchCNFs,
    switchBranchCNFs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hφ
  rcases hφ with (((⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, hp, rfl⟩) |
      ⟨_, _, _, _, _, hd, rfl⟩) | ⟨_, _, _, _, _, _, _, _, hsw⟩)
  · exact width_vars_units_threeCopies hF hT (by simp [BoundedCNF])
  · exact width_vars_units_threeCopies hF hT (carryUnits_bounded (by omega) hp)
  · exact width_vars_units_threeCopies hF hT (geUnits_bounded (by omega) hd)
  · split_ifs at hsw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
    · rcases hsw with rfl | rfl <;>
        exact width_vars_units_threeCopies hF hT (switchUnits_bounded (by omega))
    · subst hsw
      exact width_vars_units_threeCopies hF hT (switchUnits_bounded (by omega))

private theorem switch_inst_decomp (Λ : Layout) {inst : ℕ} (hinst : inst < Λ.count .switch) :
    ∃ j < Λ.k, ∃ ℓ < Λ.L, ∃ t < Λ.N, ∃ b < Λ.P,
      inst = ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b := by
  let b := inst % Λ.P
  let q1 := inst / Λ.P
  let t := q1 % Λ.N
  let q2 := q1 / Λ.N
  refine ⟨q2 / Λ.L, (Nat.div_lt_iff_lt_mul Λ.L_pos).2
    ((Nat.div_lt_iff_lt_mul Λ.N_pos).2 ((Nat.div_lt_iff_lt_mul Λ.P_pos).2 hinst)),
    q2 % Λ.L, Nat.mod_lt _ Λ.L_pos, t, Nat.mod_lt _ Λ.N_pos, b, Nat.mod_lt _ Λ.P_pos, ?_⟩
  calc inst = q1 * Λ.P + b := by rw [Nat.mul_comm, Nat.div_add_mod]
    _ = (q2 * Λ.N + t) * Λ.P + b := by rw [Nat.mul_comm q2, Nat.div_add_mod]
    _ = ((q2 / Λ.L * Λ.L + q2 % Λ.L) * Λ.N + t) * Λ.P + b := by
      rw [Nat.mul_comm (q2 / Λ.L), Nat.div_add_mod]

private theorem packedClauseAt_eval_of_ge_switch (Λ : Layout) (D : MachineData)
    (X : ℕ → Option Bool) (f : ℕ → Bool)
    (hSw : ∀ inst s, inst < Λ.count .switch → s < 4 →
      (packedClauseAt Λ D X (4 * inst + s)).eval f = true)
    (hBlk : ∀ gIdx < Λ.G D.pairs.length, ∀ s < 4, ∀ fam : Family, fam ≠ .switch →
      ∀ inst < Λ.count fam,
        (packedClauseAt Λ D X (blockClauseIdxAt Λ D.pairs.length fam.index inst gIdx s)).eval f =
          true)
    {i : ℕ} (hsw : ¬ i < 4 * Λ.countAt Family.switch.index) :
    (packedClauseAt Λ D X i).eval f = true := by
  let R := D.pairs.length
  have hG0 : 0 < Λ.G R := by
    unfold Layout.G
    omega
  let d := i - 4 * Λ.countAt Family.switch.index
  let s := d % 4
  let gIdx := d / 4 % Λ.G R
  let q := d / 4 / Λ.G R
  let famIdx := q / Λ.MAXI
  let inst := q % Λ.MAXI
  have hs : s < 4 := Nat.mod_lt d (by decide)
  have hcl_ge : packedClauseAt Λ D X i =
      (if inst < Λ.countAt famIdx ∧ gIdx < (Λ.famGatesAt D X famIdx inst).length then
        ((Λ.famGatesAt D X famIdx inst).getD gIdx default).clause s
      else Layout.tautClause).relabel (packVar Λ R) := by
    unfold packedClauseAt Layout.clauseAt
    rw [ite_eq_right hsw]
    rfl
  by_cases hcond : inst < Λ.countAt famIdx ∧ gIdx < (Λ.famGatesAt D X famIdx inst).length
  · obtain ⟨fam, hfam_idx⟩ := Family.exists_index_eq (Λ.lt_eight_of_lt_countAt hcond.1)
    have hinst_fam : inst < Λ.count fam := by
      rw [← hfam_idx, Λ.countAt_index] at hcond
      exact hcond.1
    by_cases hfam_sw : fam = .switch
    · subst hfam_sw
      have hg0 : gIdx = 0 := by
        have hgl := hcond.2
        rw [← hfam_idx, Λ.famGatesAt_index] at hgl
        simpa [Layout.famGates, Layout.famDefs, Layout.famCons] using hgl
      have hlt_sw : 4 * inst + s < 4 * Λ.countAt Family.switch.index := by
        rw [Λ.countAt_index]
        omega
      have heq_cl : packedClauseAt Λ D X i = packedClauseAt Λ D X (4 * inst + s) := by
        rw [hcl_ge, ite_eq_left hcond]
        unfold packedClauseAt Layout.clauseAt
        rw [ite_eq_left hlt_sw, ← hfam_idx, hg0, show (4 * inst + s) / 4 = inst by omega,
          show (4 * inst + s) % 4 = s by omega]
      exact heq_cl ▸ hSw inst s hinst_fam hs
    · have hi_eq : i = blockClauseIdxAt Λ R fam.index inst gIdx s := by
        have e2 : d / 4 = q * Λ.G R + gIdx := by rw [Nat.mul_comm, Nat.div_add_mod]
        have e3 : q = famIdx * Λ.MAXI + inst := by rw [Nat.mul_comm, Nat.div_add_mod]
        unfold blockClauseIdxAt
        rw [← Λ.countAt_index .switch, hfam_idx,
          show i = 4 * Λ.countAt Family.switch.index + d by omega,
          show d = (d / 4) * 4 + s by omega, e2, e3]
      exact hi_eq ▸ hBlk gIdx (Nat.mod_lt _ hG0) s hs fam hfam_sw inst hinst_fam
  · rw [hcl_ge, ite_eq_right hcond]
    exact eval_tautClause_relabel f (packVar Λ R)

private theorem packedFormula_eval_iff (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    (f : ℕ → Bool) :
    (packedFormula Λ D X).eval f = true ↔
      (∀ j < Λ.k, ∀ ℓ < Λ.L, ∀ t < Λ.N, ∀ b < Λ.P, ∀ s < 4,
        (packedClauseAt Λ D X (4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s)).eval f = true) ∧
      (∀ gIdx < Λ.G D.pairs.length, ∀ s < 4, ∀ fam : Family, fam ≠ .switch →
        ∀ inst < Λ.count fam, (packedClauseAt Λ D X
          (blockClauseIdxAt Λ D.pairs.length fam.index inst gIdx s)).eval f = true) := by
  simp only [packedFormula, CNF.eval_map_eq_true_iff, List.mem_range]
  constructor
  · intro hall
    refine ⟨fun j hj ℓ hℓ t ht b hb s hs => hall _ ?_,
      fun gIdx hg s hs fam hsw inst hi =>
        hall _ (blockClauseIdx_lt_two_pow_addressBits Λ D.pairs.length hsw hi hg hs)⟩
    have h1 : j * Λ.L + ℓ < Λ.k * Λ.L := by nlinarith
    have h2 : (j * Λ.L + ℓ) * Λ.N + t < Λ.k * Λ.L * Λ.N := by nlinarith
    have h3 : ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b < Λ.count .switch := by
      change _ < Λ.k * Λ.L * Λ.N * Λ.P
      nlinarith
    exact (by omega : 4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s <
      4 * Λ.count .switch + 28 * Λ.MAXI * Λ.G D.pairs.length).trans_le
        (Nat.le_pow_clog one_lt_two _)
  · rintro ⟨hSw, hBlk⟩ i _
    have hSw' (inst s : ℕ) (hinst : inst < Λ.count .switch) (hs : s < 4) :
        (packedClauseAt Λ D X (4 * inst + s)).eval f = true := by
      obtain ⟨j, hj, ℓ, hℓ, t, ht, b, hb, rfl⟩ := switch_inst_decomp Λ hinst
      exact hSw j hj ℓ hℓ t ht b hb s hs
    by_cases hsw : i < 4 * Λ.countAt Family.switch.index
    · have hinst : i / 4 < Λ.count .switch := by
        rw [Λ.countAt_index] at hsw
        omega
      rw [show i = 4 * (i / 4) + i % 4 by omega]
      exact hSw' (i / 4) (i % 4) hinst (Nat.mod_lt i (by decide))
    · exact packedClauseAt_eval_of_ge_switch Λ D X f hSw' hBlk hsw

private theorem nonSwitch_inst_partition (Λ : Layout) {n : ℕ} (hn : n < Λ.N) (P : ℕ → ℕ → Prop) :
    (∀ fam : Family, fam ≠ .switch → ∀ inst < Λ.count fam, P fam.index inst) ↔
      (∀ fi ∈ fixedInstPairs Λ n, P fi.1 fi.2) ∧
      (∀ t < Λ.N - 1, P 3 t) ∧
      (∀ j < Λ.k, ∀ t < Λ.N - 1, P 5 (t * Λ.k + j)) ∧
      (∀ j < Λ.k, ∀ t < Λ.N - 1, P 6 (j * Λ.N + (t + 1))) ∧
      (∀ t, n ≤ t → t < Λ.N → P 4 t) := by
  have hN := Λ.two_le_N
  constructor
  · intro hall
    refine ⟨?_, fun t ht => hall .step (by decide) t ht,
      fun j hj t ht => hall .workMove (by decide) (t * Λ.k + j) (by
        change _ < (Λ.N - 1) * Λ.k
        nlinarith),
      fun j hj t ht => hall .sorted (by decide) (j * Λ.N + (t + 1)) (by
        have ht1 : t + 1 < Λ.N := by omega
        change _ < Λ.k * Λ.N
        nlinarith),
      fun t _ ht => hall .inSym (by decide) t ht⟩
    intro fi hfi
    simp only [fixedInstPairs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hfi
    rcases hfi with ((rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨j, hj, rfl⟩
    · exact hall .consts (by decide) 0 Nat.zero_lt_one
    · exact hall .init (by decide) 0 Nat.zero_lt_one
    · exact hall .final (by decide) 0 Nat.zero_lt_one
    · exact hall .inSym (by decide) t (ht.trans hn)
    · exact hall .sorted (by decide) (j * Λ.N) (Nat.mul_lt_mul_of_pos_right hj Λ.N_pos)
  · rintro ⟨hFix, hStep, hWork, hSort, hInGe⟩ fam hsw inst hinst
    cases fam with
    | consts | init | final =>
      rw [Nat.lt_one_iff.mp hinst]
      exact hFix (_, 0) (by simp [fixedInstPairs])
    | step => exact hStep inst hinst
    | inSym =>
      by_cases hlt : inst < n
      · exact hFix (4, inst) (by simp [fixedInstPairs, hlt])
      · exact hInGe inst (Nat.le_of_not_lt hlt) hinst
    | workMove =>
      have hk_pos : 0 < Λ.k := Nat.pos_of_ne_zero fun h => by simp [Layout.count, h] at hinst
      rw [← Nat.div_add_mod' inst Λ.k]
      exact hWork (inst % Λ.k) (Nat.mod_lt _ hk_pos) (inst / Λ.k)
        ((Nat.div_lt_iff_lt_mul hk_pos).2 hinst)
    | sorted =>
      have hj : inst / Λ.N < Λ.k := (Nat.div_lt_iff_lt_mul Λ.N_pos).2 hinst
      have hu : inst % Λ.N < Λ.N := Nat.mod_lt _ Λ.N_pos
      by_cases hu0 : inst % Λ.N = 0
      · rw [← Nat.div_add_mod' inst Λ.N, hu0, Nat.add_zero]
        exact hFix (6, inst / Λ.N * Λ.N)
          (by simpa [fixedInstPairs] using ⟨inst / Λ.N, hj, Or.inl rfl⟩)
      · rw [show inst = inst / Λ.N * Λ.N + (inst % Λ.N - 1 + 1) by
          have := Nat.div_add_mod' inst Λ.N
          omega]
        exact hSort (inst / Λ.N) hj (inst % Λ.N - 1) (by omega)
    | switch => exact absurd rfl hsw

private theorem nonSwitch_branches_iff (spec : PackedSpec) (x : List Bool) {cutLen : ℕ}
    (T : CutTemplate (packedWidthR (spec.layout x) spec.D.pairs.length) cutLen) :
    (∀ gIdx < (spec.layout x).G spec.D.pairs.length, ∀ s < 4, ∀ fam : Family, fam ≠ .switch →
      ∀ inst < (spec.layout x).count fam,
        (packedClauseAt (spec.layout x) spec.D (x[·]?)
          (blockClauseIdxAt (spec.layout x) spec.D.pairs.length fam.index inst gIdx s)).eval
            T.evalNat = true) ↔
    (∀ φ ∈ fixedBranchCNFs spec x T.cnfF T.cnfT cutLen, ¬ φ.Satisfiable) ∧
    (∀ φ ∈ shiftedBranchCNFs spec x T.cnfF T.cnfT cutLen, ¬ φ.Satisfiable) ∧
    (∀ φ ∈ inSymGeBranchCNFs spec x T.cnfF T.cnfT cutLen, ¬ φ.Satisfiable) := by
  let Λ := spec.layout x
  let R := spec.D.pairs.length
  have hpart (gIdx s : ℕ) := nonSwitch_inst_partition (spec.layout x) (length_lt_N spec x)
    fun famIdx inst => (packedClauseAt (spec.layout x) spec.D (x[·]?)
      (blockClauseIdxAt (spec.layout x) spec.D.pairs.length famIdx inst gIdx s)).eval T.evalNat =
        true
  simp only [hpart, fixedBranchCNFs, shiftedBranchCNFs, inSymGeBranchCNFs, shiftedInstPairs,
    List.mem_flatMap, List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_range]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨fi, hfi, gIdx, hg, s, hs, rfl⟩
      exact (fixedClauseBranchCNF_spec T (length_packedClauseAt Λ spec.D _ _)).mp
        ((h gIdx hg s hs).1 fi hfi)
    · rintro _ ⟨fi, hfi, gIdx, hg, s, hs, p, hp, rfl⟩
      obtain ⟨_, hSt, hWk, hSo, _⟩ := h gIdx hg s hs
      rcases hfi with (rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · exact ((shifted_family_carry_iff spec x T hg hs (Or.inl ⟨rfl, rfl, rfl⟩)).mp hSt) p hp
      · exact ((shifted_family_carry_iff spec x T hg hs
          (Or.inr (Or.inl ⟨j, hj, rfl, rfl, rfl⟩))).mp (hWk j hj)) p hp
      · exact ((shifted_family_carry_iff spec x T hg hs
          (Or.inr (Or.inr ⟨j, hj, rfl, rfl, rfl⟩))).mp (hSo j hj)) p hp
    · rintro _ ⟨gIdx, hg, s, hs, d, hd, rfl⟩
      obtain ⟨_, _, _, _, hInGe⟩ := h gIdx hg s hs
      exact ((shifted_inSymGe_iff spec x T hg hs).mp hInGe) d hd
  · rintro ⟨hFix, hSh, hIn⟩ gIdx hg s hs
    refine ⟨fun fi hfi => (fixedClauseBranchCNF_spec T (length_packedClauseAt Λ spec.D _ _)).mpr
        (hFix _ ⟨fi, hfi, gIdx, hg, s, hs, rfl⟩),
      (shifted_family_carry_iff spec x T hg hs (Or.inl ⟨rfl, rfl, rfl⟩)).mpr fun p hp =>
        hSh _ ⟨(3, 0), Or.inl (Or.inl rfl), gIdx, hg, s, hs, p, hp, rfl⟩,
      fun j hj => (shifted_family_carry_iff spec x T hg hs
        (Or.inr (Or.inl ⟨j, hj, rfl, rfl, rfl⟩))).mpr fun p hp =>
          hSh _ ⟨(5, j), Or.inl (Or.inr ⟨j, hj, rfl⟩), gIdx, hg, s, hs, p, hp, rfl⟩,
      fun j hj => (shifted_family_carry_iff spec x T hg hs
        (Or.inr (Or.inr ⟨j, hj, rfl, rfl, rfl⟩))).mpr fun p hp =>
          hSh _ ⟨(6, j * Λ.N + 1), Or.inr ⟨j, hj, rfl⟩, gIdx, hg, s, hs, p, hp, rfl⟩,
      (shifted_inSymGe_iff spec x T hg hs).mpr fun d hd =>
        hIn _ ⟨gIdx, hg, s, hs, d, hd, rfl⟩⟩

/-- Width, variable-count, and exact satisfiability equivalence for `allBranchCNFsFromTemplates`
instantiated with any `CutTemplate`. -/
theorem allBranchCNFsFromTemplates_spec (spec : PackedSpec) (x : List Bool)
    {K_chk cutLen : ℕ}
    (T : CutTemplate (packedWidthR (spec.layout x) spec.D.pairs.length) cutLen)
    (hKF : ∀ cl ∈ T.cnfF, cl.length ≤ K_chk + 1)
    (hKT : ∀ cl ∈ T.cnfT, cl.length ≤ K_chk + 1) :
    let Λ := spec.layout x
    let cnfs := allBranchCNFsFromTemplates spec x T.cnfF T.cnfT cutLen
    (∀ φ ∈ cnfs, (∀ cl ∈ φ, cl.length ≤ K_chk + 1) ∧ φ.numVars ≤ Λ.τ + 3 * cutLen) ∧
    ((packedFormula Λ spec.D (x[·]?)).eval T.evalNat = true ↔
      ∀ φ ∈ cnfs, ¬ φ.Satisfiable) := by
  intro Λ cnfs
  refine ⟨allBranchCNFsFromTemplates_width_vars spec x ⟨hKF, T.varsF⟩ ⟨hKT, T.varsT⟩, ?_⟩
  rw [packedFormula_eval_iff, nonSwitch_branches_iff spec x T]
  have hSw_iff :
      (∀ j < Λ.k, ∀ ℓ < Λ.L, ∀ t < Λ.N, ∀ b < Λ.P, ∀ s < 4,
        (packedClauseAt Λ spec.D (x[·]?)
          (4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s)).eval T.evalNat = true) ↔
      ∀ φ ∈ switchBranchCNFs spec x T.cnfF T.cnfT cutLen, ¬ φ.Satisfiable := by
    simp only [switchBranchCNFs, List.mem_flatMap, List.mem_range, forall_exists_index, and_imp]
    exact ⟨fun h φ j hj ℓ hℓ b hb s hs hφ =>
        ((switchBranchCNF_spec Λ spec.D (x[·]?) T hj hℓ hb hs).mp
          fun t ht => h j hj ℓ hℓ t ht b hb s hs) φ hφ,
      fun h j hj ℓ hℓ t ht b hb s hs =>
        (switchBranchCNF_spec Λ spec.D (x[·]?) T hj hℓ hb hs).mpr
          (fun φ hφ => h φ j hj ℓ hℓ b hb s hs hφ) t ht⟩
  rw [hSw_iff]
  simp only [cnfs, allBranchCNFsFromTemplates, List.mem_append]
  exact ⟨fun ⟨hSw, hFix, hSh, hIn⟩ φ hφ => by
      rcases hφ with ((h | h) | h) | h <;>
        first | exact hFix φ h | exact hSh φ h | exact hIn φ h | exact hSw φ h,
    fun h => ⟨fun φ hφ => h φ (Or.inr hφ), fun φ hφ => h φ (Or.inl (Or.inl (Or.inl hφ))),
      fun φ hφ => h φ (Or.inl (Or.inl (Or.inr hφ))), fun φ hφ => h φ (Or.inl (Or.inr hφ))⟩⟩

end Cslib.Complexity.BoundedTreewidthCircuitLB.BranchCompileInternal
