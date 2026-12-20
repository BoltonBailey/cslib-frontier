/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.Basic
public import CslibFrontier.Logics.Propositional.Frege.Resolution
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith

/-!
# Width-Free Quartic Simulation of Extended Resolution by Extended Frege (`ER → EF`)

Proves the width-independent quartic simulation `ER → EF` (`10 ^ 7 * (s + 1) ^ 4`), translating
any Extended Resolution refutation of size `s` into an Extended Frege refutation of total symbol
size at most `10 ^ 7 * (s + 1) ^ 4` (`Cslib.Logic.PL.ER.RefutableInSize.toEF`)
[Tseitin1983, CookReckhow1979].

## Main results

* `Cslib.Logic.PL.ER.RefutableInSize.toEF`: width-free quartic simulation `ER → EF`
  (`10 ^ 7 * (s + 1) ^ 4`).

## Implementation notes

* `prune_refutation_width` prunes an arbitrary resolution refutation `ls` to clauses supported
  solely on the pivot variables actually resolved in `ls`, giving width `≤ 2 * ls.length` without
  any ambient width hypothesis on the input CNF `φ`.
* `derivable_imp_elim_all` and `Frege.DerivableInLinesAndFormulaSize.deduction` track both proof
  length and per-line formula size, allowing each resolution step on width-`w` clauses to be
  simulated in Frege within cubic symbol size `O(w^3)` (`frege_resolvent_symbolSize`).
* Each `ER.ExtDef` compiles to a single `EF` extension biconditional (`isProof_extLines`), from
  which its three Tseitin defining clauses are derived in constant symbol size
  (`ef_derive_extClauses`).

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*, Section 4][CookReckhow1979]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL

/-! ### Clause formula bounds and guarded antecedent elimination -/

section FregeBounded

variable {W : Type*}

private theorem size_negFormula_le (l : Literal W) : l.negFormula.size ≤ 3 := by
  rcases l with ⟨_, b⟩
  cases b <;> simp [Literal.negFormula, Proposition.neg, Proposition.size]

private theorem proofSize_map_negFormula_le (ls : List (Literal W)) :
    Frege.proofSize (ls.map Literal.negFormula) ≤ 3 * ls.length := by
  have h := Frege.proofSize_le_mul (L := ls.map Literal.negFormula) (w := 3) fun _ hφ => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hφ
    exact size_negFormula_le l
  rw [List.length_map, Nat.mul_comm] at h
  exact h

private theorem size_toFormula_le [DecidableEq W] (c : Clause W) :
    c.toFormula.size ≤ 4 * c.width + 1 := by
  have h1 := proofSize_map_negFormula_le c.dedup
  have h2 : c.dedup.length = c.width := by rw [Clause.width, List.card_toFinset]
  simp only [Clause.toFormula, Frege.Formula.size_imps, List.length_map, Frege.Formula.size_bot]
  omega

private theorem derivable_imp_elim_all {Γ : List (Frege.Formula W)} {α : Frege.Formula W}
    {Δ : List (Frege.Formula W)} {n B : ℕ}
    (h : Frege.DerivableInLinesAndFormulaSize Γ (.imp α (Frege.Formula.imps Δ ⊥)) n B)
    (hΔ : ∀ δ ∈ Δ, δ ∈ Γ ∨ δ = α) :
    Frege.DerivableInLinesAndFormulaSize Γ (.imp α ⊥) (n + 8 * Δ.length)
      (max B (3 * (Frege.Formula.imps Δ ⊥).size + 9 * α.size + 8)) := by
  induction Δ generalizing n B with
  | nil => exact h.mono (by simp) (le_max_left _ _)
  | cons a Δ ih =>
    have hS := Frege.DerivableInLinesAndFormulaSize.ax (Γ := Γ) (.s α a (Frege.Formula.imps Δ ⊥))
    have ha : Frege.DerivableInLinesAndFormulaSize Γ (.imp α a) 5 (2 * a.size + 9 * α.size + 8) :=
      (hΔ a List.mem_cons_self).elim
        (fun hΓ =>
          ((Frege.DerivableInLinesAndFormulaSize.hyp hΓ).lift α).mono (by omega) (by omega))
        (fun e => e ▸ (Frege.DerivableInLinesAndFormulaSize.id a).mono le_rfl (by omega))
    exact (ih (((hS.mp h).mp ha).mono (n' := n + 8)
        (w' := max B (3 * (Frege.Formula.imps (a :: Δ) ⊥).size + 9 * α.size + 8)) (by omega)
        (by grind [Frege.Formula.imps_cons, Proposition.size]))
      fun _ hδ => hΔ _ (List.mem_cons_of_mem _ hδ)).mono (by grind [List.length_cons])
      (by grind [Frege.Formula.imps_cons, Proposition.size])

end FregeBounded

/-! ### Resolution step simulation and pivot-based width pruning -/

section ResStepAndPruning

private theorem frege_resolvent_symbolSize {V : Type*} [DecidableEq V] {w : ℕ}
    {c₁ c₂ : Clause (V ⊕ ℕ)} (hw₁ : c₁.width ≤ w) (hw₂ : c₂.width ≤ w) (v : V ⊕ ℕ) :
    ∃ L, Frege.IsProof [c₁.toFormula, c₂.toFormula] L ∧
      (c₁.resolvent c₂ v).toFormula ∈ L ∧
      Frege.proofSize L ≤ (10 * (2 * w + 1) * (16 * w + 9)) * (384 * w + 936) := by
  set Γ₀ : List (Frege.Formula (V ⊕ ℕ)) := [c₁.toFormula, c₂.toFormula]
  set Δ : List (Frege.Formula (V ⊕ ℕ)) := (c₁.resolvent c₂ v).dedup.map Literal.negFormula
  set Γ₁ := Γ₀ ++ Δ
  have hΔlen : Δ.length ≤ 2 * w := by
    have hsub : (c₁.resolvent c₂ v).toFinset ⊆ c₁.toFinset ∪ c₂.toFinset := fun l hl => by
      simp only [List.mem_toFinset, Clause.mem_resolvent, Finset.mem_union] at hl ⊢
      tauto
    have hcard : (c₁.resolvent c₂ v).toFinset.card ≤ c₁.toFinset.card + c₂.toFinset.card := by
      finset_card
    rw [List.card_toFinset] at hcard
    simp only [Δ, List.length_map, Clause.width] at hw₁ hw₂ ⊢
    omega
  have hΔsz : Frege.proofSize Δ ≤ 6 * w := by
    have := proofSize_map_negFormula_le (c₁.resolvent c₂ v).dedup
    simp only [Δ, List.length_map] at hΔlen ⊢
    omega
  have hside (c : Clause (V ⊕ ℕ)) (b : Bool) (hcΓ : c.toFormula ∈ Γ₁) (hw : c.width ≤ w)
      (hsub : ∀ l ∈ c, l ≠ (v, b) → l ∈ c₁.resolvent c₂ v) :
      Frege.DerivableInLinesAndFormulaSize Γ₁ (.imp (Literal.negFormula (v, b)) ⊥)
        (3 + 8 * w) (12 * w + 38) := by
    have hc : Frege.DerivableInLinesAndFormulaSize Γ₁ c.toFormula 1 (4 * w + 1) :=
      (Frege.DerivableInLinesAndFormulaSize.hyp hcΓ).mono le_rfl
        ((size_toFormula_le c).trans (by omega))
    have hlen : (c.dedup.map Literal.negFormula).length ≤ w := by
      simpa only [List.length_map, Clause.width, List.card_toFinset] using hw
    refine (derivable_imp_elim_all (hc.lift (Literal.negFormula (v, b))) fun δ hδ => ?_).mono
      (by omega) ?_
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hδ
      exact if hlv : l = (v, b) then Or.inr (congrArg Literal.negFormula hlv)
        else Or.inl (List.mem_append_right _ (List.mem_map_of_mem
          (List.mem_dedup.2 (hsub l (List.mem_dedup.1 hl) hlv))))
    · have := size_toFormula_le c
      have := size_negFormula_le (v, b)
      change max _ (3 * c.toFormula.size + 9 * (Literal.negFormula (v, b)).size + 8) ≤ 12 * w + 38
      omega
  have hnnv := hside c₁ true (List.mem_append_left _ List.mem_cons_self) hw₁
    fun _ hl hne => Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩)
  have hv : Frege.DerivableInLinesAndFormulaSize Γ₁ (.atom v) (5 + 8 * w) (12 * w + 38) := by
    refine ((Frege.DerivableInLinesAndFormulaSize.ax (.dne (.atom v))).mp hnnv).mono (by omega) ?_
    simp only [Proposition.size]
    omega
  have hnv₂ := hside c₂ false (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    hw₂ fun _ hl hne => Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩)
  have hbot : Frege.DerivableInLinesAndFormulaSize Γ₁ ⊥ (16 * w + 9) (12 * w + 38) :=
    (hnv₂.mp hv).mono (by omega) (by omega)
  obtain ⟨L, hL, hLmem, -, hsz⟩ := hbot.deduction.exists_proofSize_le
  refine ⟨L, hL, hLmem, hsz.trans (Nat.mul_le_mul ?_ ?_)⟩
  · have : Δ.length + 1 ≤ 2 * w + 1 := by omega
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 this)
  · omega

private theorem exists_pivots_prune {W : Type*} [DecidableEq W] {ψ : CNF W} {ls : List (Clause W)}
    (h : ψ.IsProof ls) :
    ∃ (pivs : List W), pivs.length ≤ ls.length ∧
      ∀ (S : List W), (∀ v ∈ pivs, v ∈ S) →
        ∃ ls', ψ.IsProof ls' ∧ ls'.length ≤ ls.length ∧
          (∀ c ∈ ls, (∀ l ∈ c, l.1 ∈ S) → c ∈ ls') ∧
          (∀ c ∈ ls', ∀ l ∈ c, l.1 ∈ S) := by
  have hstep {S : List W} {ls0 ls' : List (Clause W)} {c : Clause W}
      (hls' : ψ.IsProof ls') (hlen' : ls'.length ≤ ls0.length)
      (hkeep : ∀ d ∈ ls0, (∀ l ∈ d, l.1 ∈ S) → d ∈ ls')
      (hall : ∀ d ∈ ls', ∀ l ∈ d, l.1 ∈ S)
      (hadd : (∀ l ∈ c, l.1 ∈ S) → ψ.IsProof (c :: ls')) :
      ∃ ls'', ψ.IsProof ls'' ∧ ls''.length ≤ (c :: ls0).length ∧
        (∀ d ∈ c :: ls0, (∀ l ∈ d, l.1 ∈ S) → d ∈ ls'') ∧
        (∀ d ∈ ls'', ∀ l ∈ d, l.1 ∈ S) := by
    by_cases hcS : ∀ l ∈ c, l.1 ∈ S
    · exact ⟨c :: ls', hadd hcS, Nat.succ_le_succ hlen',
        List.forall_mem_cons.2 ⟨fun _ => List.mem_cons_self,
          fun d hd hdS => List.mem_cons_of_mem _ (hkeep d hd hdS)⟩,
        List.forall_mem_cons.2 ⟨hcS, hall⟩⟩
    · exact ⟨ls', hls', hlen'.trans (Nat.le_succ _),
        List.forall_mem_cons.2 ⟨fun h => absurd h hcS, hkeep⟩, hall⟩
  induction h with
  | nil => exact ⟨[], le_rfl, fun _ _ => ⟨[], .nil, le_rfl, by simp, by simp⟩⟩
  | @mem _ c _ hc ih =>
    obtain ⟨pivs, hpivs, hpr⟩ := ih
    refine ⟨pivs, hpivs.trans (Nat.le_succ _), fun S hS => ?_⟩
    obtain ⟨ls', hls', hlen', hkeep, hall⟩ := hpr S hS
    exact hstep hls' hlen' hkeep hall fun _ => hls'.mem hc
  | @resolvent _ c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨pivs, hpivs, hpr⟩ := ih
    refine ⟨v :: pivs, Nat.succ_le_succ hpivs, fun S hS => ?_⟩
    have hvS : v ∈ S := hS v List.mem_cons_self
    obtain ⟨ls', hls', hlen', hkeep, hall⟩ :=
      hpr S fun u hu => hS u (List.mem_cons_of_mem _ hu)
    refine hstep hls' hlen' hkeep hall fun hrS => hls'.resolvent v
      (hkeep c₁ h₁ fun l hl => ?_) (hkeep c₂ h₂ fun l hl => ?_) hv₁ hv₂
    · exact if hlv : l = (v, true) then hlv ▸ hvS
        else hrS l (Clause.mem_resolvent.2 (Or.inl ⟨hl, hlv⟩))
    · exact if hlv : l = (v, false) then hlv ▸ hvS
        else hrS l (Clause.mem_resolvent.2 (Or.inr ⟨hl, hlv⟩))

private theorem prune_refutation_width {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls : List (Clause W)} (h : ψ.IsProof ls) (hnil : [] ∈ ls) :
    ∃ ls', ψ.IsProof ls' ∧ [] ∈ ls' ∧ ls'.length ≤ ls.length ∧
      ∀ c ∈ ls', c.width ≤ 2 * ls.length := by
  obtain ⟨pivs, hpivs, hpr⟩ := exists_pivots_prune h
  obtain ⟨ls', hls', hlen', hkeep, hall⟩ := hpr pivs fun _ hv => hv
  refine ⟨ls', hls', hkeep [] hnil (by simp), hlen', fun c hc => ?_⟩
  have hsub : c.toFinset ⊆
      pivs.toFinset.image (·, true) ∪ pivs.toFinset.image (·, false) := by
    rintro ⟨u, b⟩ hl
    have hu : u ∈ pivs := hall c hc (u, b) (List.mem_toFinset.1 hl)
    cases b <;> simp [hu]
  have h4 := List.toFinset_card_le pivs
  change c.toFinset.card ≤ 2 * ls.length
  finset_card

end ResStepAndPruning

/-! ### Emitting `ValidExtSeq` in `EF` and replaying the pruned resolution proof -/

section ExtClausesAndReplay

variable {V : Type*}

private def litPosFormula (l : Literal (V ⊕ ℕ)) : Frege.Formula (V ⊕ ℕ) :=
  if l.2 then .atom l.1 else Proposition.neg (.atom l.1)

private theorem atoms_litPosFormula (l : Literal (V ⊕ ℕ)) :
    (litPosFormula l).atoms = [l.1] := by
  rcases l with ⟨_, b⟩
  cases b <;> simp [litPosFormula, Proposition.neg, Proposition.atoms]

private theorem size_litPosFormula_le (l : Literal (V ⊕ ℕ)) :
    (litPosFormula l).size ≤ 3 := by
  rcases l with ⟨_, b⟩
  cases b <;> simp [litPosFormula, Proposition.neg, Proposition.size]

private theorem negFormula_negate_eq_litPosFormula (l : Literal (V ⊕ ℕ)) :
    Literal.negFormula l.negate = litPosFormula l := by
  rcases l with ⟨_, b⟩
  cases b <;> rfl

private def extDefFormula (d : ER.ExtDef V) : Frege.Formula (V ⊕ ℕ) :=
  Frege.Formula.iff (.atom (.inr d.idx)) (.and (litPosFormula d.lhs) (litPosFormula d.rhs))

private theorem size_extDefFormula_le (d : ER.ExtDef V) :
    (extDefFormula d).size ≤ 19 := by
  have := size_litPosFormula_le d.lhs
  have := size_litPosFormula_le d.rhs
  simp only [extDefFormula, Frege.Formula.size_iff, Proposition.size]
  omega

private theorem mem_atoms_extDefFormula {d : ER.ExtDef V} {u : V ⊕ ℕ}
    (hu : u ∈ (extDefFormula d).atoms) : u = .inr d.idx ∨ u = d.lhs.1 ∨ u = d.rhs.1 := by
  unfold extDefFormula Frege.Formula.iff at hu
  simp only [Proposition.atoms, List.mem_append, List.mem_singleton, atoms_litPosFormula] at hu
  tauto

variable [DecidableEq V]

private theorem isProof_extLines (φ : CNF V) {ds : List (ER.ExtDef V)}
    (hds : ER.ValidExtSeq ds) :
    EF.IsProof ((φ.relabel Sum.inl).map Clause.toFormula) ⊥ (ds.map extDefFormula) := by
  induction hds with
  | nil => exact .nil
  | @cons d ds _ hl hr hprev ih =>
    refine ih.ext (fun hmem => ?_) (fun γ hγ hmem => ?_) List.not_mem_nil (fun χ hχ hmem => ?_)
    · simp only [Proposition.atoms, List.mem_append, atoms_litPosFormula,
        List.mem_singleton] at hmem
      grind
    · obtain ⟨_, hc', rfl⟩ := List.mem_map.1 hγ
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc'
      obtain ⟨_, hb⟩ := Clause.mem_atoms_toFormula.1 hmem
      obtain ⟨⟨_, _⟩, -, heq⟩ := List.mem_map.1 hb
      cases heq
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hχ
      obtain ⟨hidx, hel, her⟩ := hprev e he
      rcases mem_atoms_extDefFormula hmem with h | h | h
      · exact hidx (Sum.inr.inj h).symm
      · exact hel h.symm
      · exact her h.symm

private theorem frege_extClause_of_bot (d : ER.ExtDef V) (c : Clause (V ⊕ ℕ)) {k n : ℕ}
    (hc : c.length ≤ k)
    (hbot : Frege.DerivableInLinesAndFormulaSize
      ([extDefFormula d] ++ c.dedup.map Literal.negFormula) ⊥ n 29) :
    ∃ L, Frege.IsProof [extDefFormula d] L ∧ c.toFormula ∈ L ∧
      Frege.proofSize L ≤ 10 * (k + 1) * n * (48 * k + 720) := by
  obtain ⟨L, hL, hLmem, -, hsz⟩ := hbot.deduction.exists_proofSize_le
  have hdl : c.dedup.length ≤ k := (List.dedup_sublist c).length_le.trans hc
  have hΔlen : (c.dedup.map Literal.negFormula).length ≤ k := by
    simpa only [List.length_map] using hdl
  have hΔsz := (proofSize_map_negFormula_le c.dedup).trans (Nat.mul_le_mul_left 3 hdl)
  refine ⟨L, hL, hLmem, hsz.trans (Nat.mul_le_mul ?_ (by omega))⟩
  exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left 10 (by omega))

private theorem frege_extClause_proj (d : ER.ExtDef V) (isLeft : Bool) :
    ∃ L, Frege.IsProof [extDefFormula d] L ∧
      Clause.toFormula [(.inr d.idx, false), if isLeft then d.lhs else d.rhs] ∈ L ∧
      Frege.proofSize L ≤ 250000 := by
  let lit := if isLeft then d.lhs else d.rhs
  let c : Clause (V ⊕ ℕ) := [(.inr d.idx, false), lit]
  let Γ₂ := [extDefFormula d] ++ c.dedup.map Literal.negFormula
  have hmem : ∀ l ∈ c, l.negFormula ∈ Γ₂ := fun _ hl =>
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_dedup.2 hl))
  have hE : Frege.DerivableInLinesAndFormulaSize Γ₂ (extDefFormula d) 1 19 :=
    (Frege.DerivableInLinesAndFormulaSize.hyp (List.mem_append_left _ List.mem_cons_self)).mono
      le_rfl (size_extDefFormula_le d)
  have hx : Frege.DerivableInLinesAndFormulaSize Γ₂ (.atom (.inr d.idx)) 1 1 :=
    .hyp (hmem (.inr d.idx, false) List.mem_cons_self)
  have hP : Frege.DerivableInLinesAndFormulaSize Γ₂ (litPosFormula lit) 7 29 := by
    have hax : Frege.IsAxiom (.imp (.and (litPosFormula d.lhs) (litPosFormula d.rhs))
        (litPosFormula lit)) := by
      cases isLeft
      · exact .andElimR _ _
      · exact .andElimL _ _
    refine ((Frege.DerivableInLinesAndFormulaSize.ax hax).mp (hE.iff_mp hx)).mono (by omega) ?_
    have := size_litPosFormula_le d.lhs
    have := size_litPosFormula_le d.rhs
    simp only [Proposition.size, lit]
    split <;> omega
  have hnl : Frege.DerivableInLinesAndFormulaSize Γ₂ lit.negFormula 1 3 :=
    (Frege.DerivableInLinesAndFormulaSize.hyp
      (hmem lit (List.mem_cons_of_mem _ List.mem_cons_self))).mono le_rfl (size_negFormula_le lit)
  obtain ⟨L, hL, hLmem, hsz⟩ := frege_extClause_of_bot d c (k := 2) (n := 9) le_rfl (by
    rcases hlit : lit with ⟨u, pol⟩
    cases pol
    · have hEq : litPosFormula lit = .imp lit.negFormula ⊥ := by
        simp [litPosFormula, Literal.negFormula, Proposition.neg, hlit]
      exact ((hEq ▸ hP).mp hnl).mono (by omega) (by omega)
    · have hEq : lit.negFormula = .imp (litPosFormula lit) ⊥ := by
        simp [litPosFormula, Literal.negFormula, Proposition.neg, hlit]
      exact ((hEq ▸ hnl).mp hP).mono (by omega) (by omega))
  exact ⟨L, hL, hLmem, hsz.trans (by decide)⟩

private theorem frege_extClause_both (d : ER.ExtDef V) :
    ∃ L, Frege.IsProof [extDefFormula d] L ∧
      Clause.toFormula [(.inr d.idx, true), d.lhs.negate, d.rhs.negate] ∈ L ∧
      Frege.proofSize L ≤ 400000 := by
  let c : Clause (V ⊕ ℕ) := [(.inr d.idx, true), d.lhs.negate, d.rhs.negate]
  let Γ₂ := [extDefFormula d] ++ c.dedup.map Literal.negFormula
  have hmem : ∀ l ∈ c, l.negFormula ∈ Γ₂ := fun _ hl =>
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_dedup.2 hl))
  have hE : Frege.DerivableInLinesAndFormulaSize Γ₂ (extDefFormula d) 1 19 :=
    (Frege.DerivableInLinesAndFormulaSize.hyp (List.mem_append_left _ List.mem_cons_self)).mono
      le_rfl (size_extDefFormula_le d)
  have hA : Frege.DerivableInLinesAndFormulaSize Γ₂ (litPosFormula d.lhs) 1 3 :=
    (Frege.DerivableInLinesAndFormulaSize.hyp (negFormula_negate_eq_litPosFormula d.lhs ▸
      hmem d.lhs.negate (List.mem_cons_of_mem _ List.mem_cons_self))).mono
      le_rfl (size_litPosFormula_le d.lhs)
  have hB : Frege.DerivableInLinesAndFormulaSize Γ₂ (litPosFormula d.rhs) 1 3 :=
    (Frege.DerivableInLinesAndFormulaSize.hyp (negFormula_negate_eq_litPosFormula d.rhs ▸
      hmem d.rhs.negate (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mono
      le_rfl (size_litPosFormula_le d.rhs)
  have hnx : Frege.DerivableInLinesAndFormulaSize Γ₂ (Proposition.neg (.atom (.inr d.idx))) 1 3 :=
    .hyp (hmem (.inr d.idx, true) List.mem_cons_self)
  have hAB : Frege.DerivableInLinesAndFormulaSize Γ₂
      (.and (litPosFormula d.lhs) (litPosFormula d.rhs)) 5 16 := by
    refine (((Frege.DerivableInLinesAndFormulaSize.ax
      (.andIntro (litPosFormula d.lhs) (litPosFormula d.rhs))).mp hA).mp hB).mono (by omega) ?_
    have := size_litPosFormula_le d.lhs
    have := size_litPosFormula_le d.rhs
    simp only [Proposition.size]
    omega
  obtain ⟨L, hL, hLmem, hsz⟩ := frege_extClause_of_bot d c (k := 3) (n := 11) le_rfl (by
    refine (hnx.mp (hE.iff_mpr hAB)).mono (by omega) ?_
    have := size_litPosFormula_le d.lhs
    have := size_litPosFormula_le d.rhs
    simp only [Proposition.size]
    omega)
  exact ⟨L, hL, hLmem, hsz.trans (by decide)⟩

private theorem ef_derive_extClauses {Γ : List (Frege.Formula (V ⊕ ℕ))}
    (ds : List (ER.ExtDef V)) {L : List (Frege.Formula (V ⊕ ℕ))} (hL : EF.IsProof Γ ⊥ L)
    (hmem : ∀ d ∈ ds, extDefFormula d ∈ L) :
    ∃ M, EF.IsProof Γ ⊥ (M ++ L) ∧ Frege.proofSize M ≤ 900000 * ds.length ∧
      ∀ c ∈ ds.flatMap ER.ExtDef.clauses, c.toFormula ∈ M ++ L := by
  induction ds with
  | nil => exact ⟨[], hL, le_rfl, by simp⟩
  | cons d ds ih =>
    obtain ⟨M0, hM0, hsz0, hcl0⟩ := ih fun e he => hmem e (List.mem_cons_of_mem _ he)
    have hd_in : extDefFormula d ∈ M0 ++ L := List.mem_append_right _ (hmem d List.mem_cons_self)
    obtain ⟨L1, hL1, hc1, hsz1⟩ := frege_extClause_proj d true
    obtain ⟨L2, hL2, hc2, hsz2⟩ := frege_extClause_proj d false
    obtain ⟨L3, hL3, hc3, hsz3⟩ := frege_extClause_both d
    obtain ⟨K1, hK1, -, hK1sz, hK1m⟩ := EF.IsProof.cut_frege
      (hL1.mono (List.subset_append_right Γ _)) hM0 (fun _ hδ => List.mem_singleton.1 hδ ▸ hd_in)
    obtain ⟨K2, hK2, -, hK2sz, hK2m⟩ := EF.IsProof.cut_frege
      (hL2.mono (List.subset_append_right Γ _)) hK1
      (fun _ hδ => List.mem_append_right _ (List.mem_singleton.1 hδ ▸ hd_in))
    obtain ⟨K3, hK3, -, hK3sz, hK3m⟩ := EF.IsProof.cut_frege
      (hL3.mono (List.subset_append_right Γ _)) hK2
      (fun _ hδ => List.mem_append_right _ (List.mem_append_right _
        (List.mem_singleton.1 hδ ▸ hd_in)))
    refine ⟨K3 ++ K2 ++ K1 ++ M0, by simpa only [List.append_assoc] using hK3, ?_, fun c hc => ?_⟩
    · simp only [Frege.proofSize_append, List.length_cons]
      omega
    · simp only [List.flatMap_cons, List.mem_append, ER.ExtDef.clauses, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | rfl | rfl) | hcds
      · simpa only [List.append_assoc] using
          List.mem_append_right K3
            (List.mem_append_right K2 (hK1m _ (by simpa only [↓reduceIte] using hc1)))
      · simpa only [List.append_assoc] using
          List.mem_append_right K3
            (hK2m _ (by simpa only [Bool.false_eq_true, ↓reduceIte] using hc2))
      · simpa only [List.append_assoc] using hK3m _ hc3
      · simpa only [List.append_assoc] using
          List.mem_append_right K3
            (List.mem_append_right K2 (List.mem_append_right K1 (hcl0 c hcds)))

private theorem ef_replay_resProof {φ : CNF V} {ds : List (ER.ExtDef V)}
    {ls : List (Clause (V ⊕ ℕ))} {w : ℕ}
    (hls : (φ.relabel Sum.inl ++ ds.flatMap ER.ExtDef.clauses).IsProof ls)
    (hw : ∀ c ∈ ls, c.width ≤ w)
    {L : List (Frege.Formula (V ⊕ ℕ))}
    (hL : EF.IsProof ((φ.relabel Sum.inl).map Clause.toFormula) ⊥ L)
    (hext : ∀ c ∈ ds.flatMap ER.ExtDef.clauses, c.toFormula ∈ L) :
    ∃ M, EF.IsProof ((φ.relabel Sum.inl).map Clause.toFormula) ⊥ (M ++ L) ∧
      Frege.proofSize M ≤ ls.length * ((10 * (2 * w + 1) * (16 * w + 9)) * (384 * w + 936)) ∧
      ∀ c ∈ ls, c.toFormula ∈ M ++ L := by
  set Γ := (φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula
  set stepSz := (10 * (2 * w + 1) * (16 * w + 9)) * (384 * w + 936)
  induction hls with
  | nil => exact ⟨[], hL, Nat.zero_le _, by simp⟩
  | @mem _ c _ hc ih =>
    have hcw : c.width ≤ w := hw c List.mem_cons_self
    obtain ⟨M0, hM0, hsz0, hmem0⟩ := ih fun d hd => hw d (List.mem_cons_of_mem _ hd)
    rcases List.mem_append.1 hc with hφ | hds
    · refine ⟨c.toFormula :: M0, hM0.hyp (List.mem_map_of_mem hφ), ?_,
        List.forall_mem_cons.2
          ⟨List.mem_cons_self, fun d hd => List.mem_cons_of_mem _ (hmem0 d hd)⟩⟩
      have hcsz : c.toFormula.size ≤ 4 * w + 1 := (size_toFormula_le c).trans (by omega)
      have hpos : 1 ≤ 10 * (2 * w + 1) * (16 * w + 9) := by nlinarith
      have : 4 * w + 1 ≤ stepSz := by
        simp only [stepSz]
        nlinarith
      simp only [Frege.proofSize_cons, List.length_cons]
      nlinarith
    · refine ⟨M0, hM0, ?_,
        List.forall_mem_cons.2 ⟨List.mem_append_right _ (hext c hds), hmem0⟩⟩
      simp only [List.length_cons]
      nlinarith
  | @resolvent _ c₁ c₂ v _ h₁ h₂ _ _ ih =>
    obtain ⟨M0, hM0, hsz0, hmem0⟩ := ih fun d hd => hw d (List.mem_cons_of_mem _ hd)
    obtain ⟨K, hK, hR, hKsz⟩ := frege_resolvent_symbolSize
      (hw c₁ (List.mem_cons_of_mem _ h₁)) (hw c₂ (List.mem_cons_of_mem _ h₂)) v
    obtain ⟨K', hK', -, hK'sz, hK'm⟩ := EF.IsProof.cut_frege
      (hK.mono (List.subset_append_right Γ _)) hM0 fun δ hδ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
        exact hδ.elim (· ▸ hmem0 c₁ h₁) (· ▸ hmem0 c₂ h₂)
    refine ⟨K' ++ M0, by simpa only [List.append_assoc] using hK', ?_,
      List.forall_mem_cons.2 ⟨by simpa only [List.append_assoc] using hK'm _ hR,
        fun d hd => by simpa only [List.append_assoc] using List.mem_append_right K' (hmem0 d hd)⟩⟩
    have : Frege.proofSize K' ≤ stepSz := hK'sz.trans hKsz
    simp only [Frege.proofSize_append, List.length_cons]
    nlinarith

end ExtClausesAndReplay

/-- **Tseitin (1968) / Cook–Reckhow (1979, Section 4) Width-Free Quartic Simulation `ER → EF`.** -/
theorem ER.RefutableInSize.toEF {V : Type*} [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : ER.RefutableInSize φ s) :
    EF.RefutableInSize
      ((φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula) (10 ^ 7 * (s + 1) ^ 4) := by
  obtain ⟨ds, ls, hds, hls, hnil, hsz⟩ := h
  obtain ⟨ls', hls', hnil', hlen', hwidth'⟩ := prune_refutation_width hls hnil
  have hL0 := isProof_extLines φ hds
  have hL0sz : Frege.proofSize (ds.map extDefFormula) ≤ 19 * ds.length := by
    have h1 := Frege.proofSize_le_mul (L := ds.map extDefFormula) (w := 19) fun _ hψ => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hψ
      exact size_extDefFormula_le d
    rwa [List.length_map, Nat.mul_comm] at h1
  obtain ⟨M1, hM1, hM1sz, hcl1⟩ := ef_derive_extClauses ds hL0 fun _ hd => List.mem_map_of_mem hd
  obtain ⟨M2, hM2, hM2sz, hmem2⟩ := ef_replay_resProof hls' hwidth' hM1 hcl1
  refine ⟨M2 ++ (M1 ++ ds.map extDefFormula), hM2, hmem2 [] hnil', ?_⟩
  simp only [Frege.proofSize_append]
  have hds_le : ds.length ≤ s := by omega
  have hls_le : ls.length ≤ s := by omega
  have hstep1 : 10 * (2 * (2 * ls.length) + 1) * (16 * (2 * ls.length) + 9) ≤
      1280 * (s + 1) ^ 2 := by
    nlinarith
  have hstep2 : 384 * (2 * ls.length) + 936 ≤ 936 * (s + 1) := by omega
  have hM2_bound : Frege.proofSize M2 ≤ 1200000 * (s + 1) ^ 4 := by
    have h1 := hM2sz.trans (Nat.mul_le_mul (hlen'.trans hls_le) (Nat.mul_le_mul hstep1 hstep2))
    have h2 : s * (1280 * (s + 1) ^ 2 * (936 * (s + 1))) ≤
        (s + 1) * (1280 * (s + 1) ^ 2 * (936 * (s + 1))) :=
      Nat.mul_le_mul_right _ (Nat.le_succ s)
    have h3 : (s + 1) * (1280 * (s + 1) ^ 2 * (936 * (s + 1))) = 1198080 * (s + 1) ^ 4 := by
      grind
    omega
  have hpow : ds.length ≤ (s + 1) ^ 4 :=
    hds_le.trans ((Nat.le_succ s).trans (Nat.le_self_pow (by decide) (s + 1)))
  have : 900019 * ds.length ≤ 900019 * (s + 1) ^ 4 := Nat.mul_le_mul_left _ hpow
  omega

end Cslib.Logic.PL
