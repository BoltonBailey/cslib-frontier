/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.Trace.SymRat
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Prime-ideal symbolic tracing and rational extraction for equality-branching `AlgTree`

Develops the unified symbolic trace modulo any prime-ideal predicate `P`
(`Cslib.BSS.AlgTree.traceMod`), division-free total-degree bounds, and generic-path /
Schwartz–Zippel rational extraction over arbitrary infinite and large finite fields
([Strassen1973b; Burgisser2000]).

## Main definitions

* `Cslib.BSS.AlgTraceResult`, `Cslib.BSS.AlgTree.traceModFrom`, `Cslib.BSS.AlgTree.traceMod`,
  `Cslib.BSS.AlgTree.genericTrace`: symbolic trace modulo any prime-like vanishing predicate `P`.

## Main results

* `Cslib.BSS.AlgTree.traceMod_invariants`, `Cslib.BSS.AlgTree.traceMod_eval_sound`,
  `Cslib.BSS.AlgTree.synthesis_traceModFrom`: unified prime-ideal trace soundness and simultaneous
  `5 * T.depth` circuit synthesis bounds.
* `Cslib.BSS.AlgTree.traceModFrom_divFree_totalDegree_le`: division-free `2 ^ mulDepth` degree
  bound on traced zero-tests.
* `Cslib.BSS.AlgTree.genericTrace_extract`: shared generic-path rational extraction with degree and
  circuit-size bounds.
* `Cslib.BSS.AlgTree.exists_rational_repr_of_infinite`: generic-path rational extraction over every
  infinite field (`HasCircuit` size `≤ 5 * T.depth + 3`, zero uncountability required).
* `Cslib.BSS.AlgTree.exists_rational_repr_of_card_gt`: quantitative Schwartz–Zippel rational
  extraction over finite fields when `(T.depth + 1) * 2 ^ T.depth + f.totalDegree < Fintype.card K`.

## References

* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b] (division elimination)
-/

public section

namespace Cslib.BSS

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial Finset

universe u

/-! ### Unified symbolic trace modulo a prime predicate `P` and rational extraction -/

/-- Result of tracing an equality-branching `AlgTree` symbolically modulo a polynomial vanishing
predicate `P` (including `AlgTree.genericTrace` at `P p := p = 0`). -/
structure AlgTraceResult (K : Type u) (σ : Type*) (α : ℕ → Type*) [CommSemiring K] where
  /-- Number of symbolic values computed along the traced path. -/
  len : ℕ
  /-- Leaf outcome reached along the traced path (`none` indicates division by zero modulo `P`). -/
  outcome : Option (α len)
  /-- Symbolic rational fractions computed along the traced path. -/
  vals : Fin len → SymRat K σ
  /-- Product of all `¬ P` divisor numerators and `no`-branch tested numerators along the path. -/
  denomProd : MvPolynomial σ K
  /-- Numerators satisfying `P` encountered along the path (including the divisor numerator if
  `outcome = none`). -/
  zeroTests : List (MvPolynomial σ K)

/-- Trace an equality-branching `AlgTree` symbolically modulo a predicate `P`: take `yes` at
`.branch .zero` iff `P fv.num`, and abort at `.comp .div` iff `P fb.num`. -/
noncomputable def AlgTree.traceModFrom {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    (P : MvPolynomial σ K → Prop) :
    {m : ℕ} → (Fin m → SymRat K σ) → MvPolynomial σ K → List (MvPolynomial σ K) →
      AlgTree K σ α EqBranch m → AlgTraceResult K σ α
  | m, vals, B, Es, .leaf out => ⟨m, some out, vals, B, Es⟩
  | _, vals, B, Es, .comp .add a b next =>
      next.traceModFrom P (SymRat.appendOpStep vals .add a b) B Es
  | _, vals, B, Es, .comp .sub a b next =>
      next.traceModFrom P (SymRat.appendOpStep vals .sub a b) B Es
  | _, vals, B, Es, .comp .mul a b next =>
      next.traceModFrom P (SymRat.appendOpStep vals .mul a b) B Es
  | m, vals, B, Es, .comp .div a b next =>
      let fb := b.symRat vals
      @ite _ (P fb.num) (Classical.propDecidable _) ⟨m, none, vals, B, fb.num :: Es⟩
        (next.traceModFrom P (Fin.snoc vals (AlgOp.div.symRat (a.symRat vals) fb))
          (B * fb.num) Es)
  | _, vals, B, Es, .branch .zero v yes no =>
      let fv := v.symRat vals
      @ite _ (P fv.num) (Classical.propDecidable _)
        (yes.traceModFrom P vals B (fv.num :: Es))
        (no.traceModFrom P vals (B * fv.num) Es)

/-- Trace an equality-branching `AlgTree` from the root modulo a predicate `P`. -/
@[expose] noncomputable def AlgTree.traceMod {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    (P : MvPolynomial σ K → Prop) (T : AlgTree K σ α EqBranch 0) : AlgTraceResult K σ α :=
  T.traceModFrom P Fin.elim0 1 []

/-- Trace `T` symbolically from the root along its generic path (`P p := p = 0`). -/
@[expose] noncomputable def AlgTree.genericTrace {K : Type u} [CommRing K] {σ : Type*}
    {α : ℕ → Type*} (T : AlgTree K σ α EqBranch 0) : AlgTraceResult K σ α :=
  T.traceMod (· = 0)

section TraceModProps

private theorem traceModFrom_comp_div_ite {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {m : ℕ} {P : MvPolynomial σ K → Prop} {vals : Fin m → SymRat K σ}
    {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    {a b : AlgArg K σ m} {next : AlgTree K σ α EqBranch (m + 1)} :
    (AlgTree.comp .div a b next).traceModFrom P vals B Es =
      @ite _ (P (b.symRat vals).num) (Classical.propDecidable _)
        ⟨m, none, vals, B, (b.symRat vals).num :: Es⟩
        (next.traceModFrom P (SymRat.appendOpStep vals .div a b) (B * (b.symRat vals).num) Es) :=
  rfl

private theorem traceModFrom_branch_ite {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {m : ℕ} {P : MvPolynomial σ K → Prop} {vals : Fin m → SymRat K σ}
    {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    {v : AlgArg K σ m} {yes no : AlgTree K σ α EqBranch m} :
    (AlgTree.branch .zero v yes no).traceModFrom P vals B Es =
      @ite _ (P (v.symRat vals).num) (Classical.propDecidable _)
        (yes.traceModFrom P vals B ((v.symRat vals).num :: Es))
        (no.traceModFrom P vals (B * (v.symRat vals).num) Es) :=
  rfl

private theorem eval_ne_zero_of_mul_dvd {K : Type u} [Field K] {σ : Type*}
    {x : σ → K} {B p D : MvPolynomial σ K} (hdvd : B * p ∣ D) (hD : MvPolynomial.eval x D ≠ 0) :
    MvPolynomial.eval x p ≠ 0 := by
  rcases hdvd with ⟨q, rfl⟩
  intro hp
  exact hD (by simp [hp])

/-- Unified trace invariants for any prime-like predicate `P` (`¬ P 1` and
`P (p * q) → P p ∨ P q`). -/
theorem AlgTree.traceModFrom_invariants {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q) :
    ∀ {m : ℕ} (T : AlgTree K σ α EqBranch m) (vals : Fin m → SymRat K σ)
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)),
      ¬ P B → (∀ E ∈ Es, P E) → (∀ j, ¬ P (vals j).den) →
      let res := T.traceModFrom P vals B Es
      ¬ P res.denomProd ∧ (B ∣ res.denomProd) ∧
      (∀ E ∈ res.zeroTests, P E) ∧ (∀ E ∈ Es, E ∈ res.zeroTests) ∧
      (∀ j, ¬ P (res.vals j).den)
  | _, .leaf _, _, _, _, hB, hEs, hvals => ⟨hB, dvd_refl _, hEs, fun _ h => h, hvals⟩
  | _, .comp op a b next, vals, B, Es, hB, hEs, hvals => by
      cases op with
      | add | sub | mul =>
        dsimp only [AlgTree.traceModFrom]
        exact AlgTree.traceModFrom_invariants hP1 hPmul next _ B Es hB hEs
          (symRat_nondiv_den_not_P hP1 hPmul hvals _ (by decide) a b)
      | div =>
        rw [traceModFrom_comp_div_ite]
        by_cases hP : P (b.symRat vals).num
        · rw [ite_eq_left hP]
          exact ⟨hB, dvd_refl _, List.forall_mem_cons.mpr ⟨hP, hEs⟩,
            fun _ hE => List.mem_cons_of_mem _ hE, hvals⟩
        · rw [ite_eq_right hP]
          obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.traceModFrom_invariants hP1 hPmul next _
            (B * (b.symRat vals).num) Es (fun h => (hPmul _ _ h).elim hB hP) hEs
            (symRat_div_den_not_P hPmul hvals a b hP)
          exact ⟨h1, dvd_trans (dvd_mul_right B _) h2, h3, h4, h5⟩
  | _, .branch .zero v yes no, vals, B, Es, hB, hEs, hvals => by
      rw [traceModFrom_branch_ite]
      by_cases hP : P (v.symRat vals).num
      · rw [ite_eq_left hP]
        obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.traceModFrom_invariants hP1 hPmul yes vals B
          ((v.symRat vals).num :: Es) hB (List.forall_mem_cons.mpr ⟨hP, hEs⟩) hvals
        exact ⟨h1, h2, h3, fun E hE => h4 E (List.mem_cons_of_mem _ hE), h5⟩
      · rw [ite_eq_right hP]
        obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.traceModFrom_invariants hP1 hPmul no vals
          (B * (v.symRat vals).num) Es (fun h => (hPmul _ _ h).elim hB hP) hEs hvals
        exact ⟨h1, dvd_trans (dvd_mul_right B _) h2, h3, h4, h5⟩

/-- Root-level trace invariants for `T.traceMod P`. -/
theorem AlgTree.traceMod_invariants {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q)
    (T : AlgTree K σ α EqBranch 0) :
    let res := T.traceMod P
    ¬ P res.denomProd ∧ (∀ E ∈ res.zeroTests, P E) ∧ (∀ j, ¬ P (res.vals j).den) := by
  have h := AlgTree.traceModFrom_invariants hP1 hPmul T Fin.elim0 1 [] hP1
    (fun _ h => absurd h List.not_mem_nil) (fun j => j.elim0)
  exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩

/-- Unified semantic soundness of `traceModFrom`: at any point `x` avoiding `res.denomProd = 0`
and satisfying all `E ∈ res.zeroTests`, concrete execution matches the symbolic trace. -/
theorem AlgTree.traceModFrom_sound {K : Type u} [Field K] {σ : Type*} {α : ℕ → Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q) :
    ∀ {m : ℕ} (T : AlgTree K σ α EqBranch m) (vals : Fin m → SymRat K σ) (cvals : Fin m → K)
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) (x : σ → K),
      ¬ P B → (∀ E ∈ Es, P E) → (∀ j, ¬ P (vals j).den) →
      RatValsMatch x vals cvals →
      let res := T.traceModFrom P vals B Es
      MvPolynomial.eval x res.denomProd ≠ 0 →
      (∀ E ∈ res.zeroTests, MvPolynomial.eval x E = 0) →
      match res.outcome with
      | none => T.runFrom x cvals = none
      | some out => ∃ cvals' : Fin res.len → K, T.runFrom x cvals = some ⟨res.len, out, cvals'⟩ ∧
          RatValsMatch x res.vals cvals'
  | _, .leaf out, _, cvals, _, _, _, _, _, _, hm, _, _ => ⟨cvals, AlgTree.runFrom_leaf .., hm⟩
  | _, .comp op a b next, vals, cvals, B, Es, x, hB, hEs, hvals, hm, hden, hzero => by
      cases op with
      | add | sub | mul =>
        first
        | rw [AlgTree.runFrom_comp_add]
        | rw [AlgTree.runFrom_comp_sub]
        | rw [AlgTree.runFrom_comp_mul]
        exact AlgTree.traceModFrom_sound hP1 hPmul next _ _ B Es x hB hEs
          (symRat_nondiv_den_not_P hP1 hPmul hvals _ (by decide) a b)
          (ratValsMatch_step_nondiv hm _ (by decide) a b) hden hzero
      | div =>
        rw [AlgTree.runFrom_comp_div]
        rw [traceModFrom_comp_div_ite] at hden hzero ⊢
        by_cases hP : P (b.symRat vals).num
        · rw [ite_eq_left hP] at hden hzero ⊢
          have hbeval : b.eval x cvals = 0 := by
            rw [(eval_algArg_of_ratValsMatch hm b).2, hzero _ (List.mem_cons_self ..), zero_div]
          simp only [hbeval, ↓reduceIte]
        · rw [ite_eq_right hP] at hden hzero ⊢
          have hB' : ¬ P (B * (b.symRat vals).num) := fun h => (hPmul _ _ h).elim hB hP
          have hvals' := symRat_div_den_not_P hPmul hvals a b hP
          have hbnum := eval_ne_zero_of_mul_dvd
            (AlgTree.traceModFrom_invariants hP1 hPmul next _ _ Es hB' hEs hvals').2.1 hden
          obtain ⟨hbeval_ne, hm'⟩ := ratValsMatch_step_div hm a b hbnum
          simp only [hbeval_ne, ↓reduceIte]
          exact AlgTree.traceModFrom_sound hP1 hPmul next _ _ _ Es x hB' hEs hvals' hm' hden hzero
  | _, .branch .zero v yes no, vals, cvals, B, Es, x, hB, hEs, hvals, hm, hden, hzero => by
      classical
      rw [AlgTree.runFrom_branch]
      simp only [branchPred_zero]
      rw [traceModFrom_branch_ite] at hden hzero ⊢
      by_cases hP : P (v.symRat vals).num
      · rw [ite_eq_left hP] at hden hzero ⊢
        have hEs' := List.forall_mem_cons.mpr ⟨hP, hEs⟩
        have hmem := (AlgTree.traceModFrom_invariants hP1 hPmul yes vals B _ hB hEs' hvals).2.2.2.1
          _ (List.mem_cons_self ..)
        have hveval : v.eval x cvals = 0 := by
          rw [(eval_algArg_of_ratValsMatch hm v).2, hzero _ hmem, zero_div]
        simp only [hveval, ↓reduceIte]
        exact AlgTree.traceModFrom_sound hP1 hPmul yes vals cvals B _ x hB hEs' hvals hm hden hzero
      · rw [ite_eq_right hP] at hden hzero ⊢
        have hB' : ¬ P (B * (v.symRat vals).num) := fun h => (hPmul _ _ h).elim hB hP
        have hvnum := eval_ne_zero_of_mul_dvd
          (AlgTree.traceModFrom_invariants hP1 hPmul no vals _ Es hB' hEs hvals).2.1 hden
        have hveval_ne : v.eval x cvals ≠ 0 := by
          rw [(eval_algArg_of_ratValsMatch hm v).2]
          exact div_ne_zero hvnum (eval_algArg_of_ratValsMatch hm v).1
        simp only [hveval_ne, ↓reduceIte]
        exact AlgTree.traceModFrom_sound hP1 hPmul no vals cvals _ Es x hB' hEs hvals hm hden hzero

/-- Root-level evaluation soundness of `T.traceMod P`. -/
theorem AlgTree.traceMod_eval_sound {K : Type u} [Field K] {σ γ : Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q)
    (T : AlgTree K σ (fun _ => γ) EqBranch 0) (x : σ → K)
    (hden : MvPolynomial.eval x (T.traceMod P).denomProd ≠ 0)
    (hzero : ∀ E ∈ (T.traceMod P).zeroTests, MvPolynomial.eval x E = 0) :
    T.eval x = (T.traceMod P).outcome := by
  have hs := AlgTree.traceModFrom_sound hP1 hPmul T Fin.elim0 Fin.elim0 1 [] x hP1
    (fun _ h => absurd h List.not_mem_nil) (fun j => j.elim0) (ratValsMatch_nil x) hden hzero
  cases hout : (T.traceMod P).outcome with
  | none =>
    rw [show T.traceModFrom P Fin.elim0 1 [] = T.traceMod P from rfl, hout] at hs
    simp only [AlgTree.eval, AlgTree.evalFrom, hs, Option.map_none]
  | some out =>
    rw [show T.traceModFrom P Fin.elim0 1 [] = T.traceMod P from rfl, hout] at hs
    rcases hs with ⟨_, hrun, _⟩
    simp only [AlgTree.eval, AlgTree.evalFrom, hrun, Option.map_some]

/-- Unified simultaneous circuit synthesis bound along `traceModFrom`: the synthesis cost plus
`3` times the number of new zero-tests is at most `5 * T.depth`. -/
theorem AlgTree.synthesis_traceModFrom {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {n : ℕ} (e : σ ≃ Fin n) (P : MvPolynomial σ K → Prop) :
    ∀ {m : ℕ} (T : AlgTree K σ α EqBranch m) (vals : Fin m → SymRat K σ)
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)),
      let res := T.traceModFrom P vals B Es
      Es.length ≤ res.zeroTests.length ∧
      ∃ cost : ℕ, cost + 3 * (res.zeroTests.length - Es.length) ≤ 5 * T.depth ∧
        Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
          (bssTraceStateSet e vals B Es)
          (bssTraceStateSet e res.vals res.denomProd res.zeroTests) cost
  | _, .leaf _, _, _, _ =>
      ⟨le_rfl, 0, by dsimp only [AlgTree.traceModFrom]; simp, Synthesis.of_subset Set.Subset.rfl⟩
  | _, .comp op a b next, vals, B, Es => by
      cases op with
      | add | sub | mul =>
        obtain ⟨hlen, cost, hcost, hsyn⟩ := AlgTree.synthesis_traceModFrom e P next _ B Es
        refine ⟨hlen, 5 + cost, ?_, synthesis_bssTraceCompOp e vals B Es _ a b hsyn⟩
        dsimp only [AlgTree.traceModFrom]
        grind
      | div =>
        rw [traceModFrom_comp_div_ite]
        by_cases hP : P (b.symRat vals).num
        · rw [ite_eq_left hP]
          exact ⟨Nat.le_succ _, 1, by grind, synthesis_bssTraceStep_cons_Es e vals B Es b⟩
        · rw [ite_eq_right hP]
          obtain ⟨hlen, cost, hcost, hsyn⟩ :=
            AlgTree.synthesis_traceModFrom e P next _ (B * (b.symRat vals).num) Es
          exact ⟨hlen, 5 + cost, by grind,
            (synthesis_bssTraceStep_div_guard e vals B Es a b).trans
              (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)⟩
  | _, .branch .zero v yes no, vals, B, Es => by
      rw [traceModFrom_branch_ite]
      by_cases hP : P (v.symRat vals).num
      · rw [ite_eq_left hP]
        obtain ⟨hlen, cost, hcost, hsyn⟩ :=
          AlgTree.synthesis_traceModFrom e P yes vals B ((v.symRat vals).num :: Es)
        simp only [List.length_cons] at hlen hcost
        exact ⟨by omega, 1 + cost, by grind,
          (synthesis_bssTraceStep_cons_Es e vals B Es v).trans
            (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)⟩
      · rw [ite_eq_right hP]
        obtain ⟨hlen, cost, hcost, hsyn⟩ :=
          AlgTree.synthesis_traceModFrom e P no vals (B * (v.symRat vals).num) Es
        exact ⟨hlen, 2 + cost, by grind,
          (synthesis_bssTraceStep_update_B e vals B Es v).trans
            (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)⟩

/-- Division-free total-degree bound on all `zeroTests` of `T.traceModFrom P`. -/
theorem AlgTree.traceModFrom_divFree_totalDegree_le {K : Type u} [CommRing K] {σ : Type*}
    {α : ℕ → Type*} (P : MvPolynomial σ K → Prop) :
    ∀ {m : ℕ} (T : AlgTree K σ α EqBranch m) (vals : Fin m → SymRat K σ)
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) (d : ℕ),
      T.IsDivFree →
      (∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d) →
      (∀ E ∈ Es, E.totalDegree ≤ 2 ^ d) →
      ∀ E ∈ (T.traceModFrom P vals B Es).zeroTests, E.totalDegree ≤ 2 ^ (d + T.mulDepth)
  | _, .leaf _, _, _, _, _, _, _, hEs, E, hE =>
      (hEs E hE).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  | _, .comp op a b next, vals, B, Es, d, hdf, hvals, hEs, E, hE => by
      rcases (AlgTree.isDivFree_comp op a b next).mp hdf with ⟨hndiv, hnext⟩
      exact AlgTree.divFree_comp_degree_bound (op := op) (a := a) (b := b) (next := next) hndiv
        hvals hEs fun hv' hEs' => by
          cases op with
          | add | sub | mul =>
            exact AlgTree.traceModFrom_divFree_totalDegree_le P next _ B Es _ hnext hv' hEs' E hE
          | div => exact absurd rfl hndiv
  | _, .branch .zero v yes no, vals, B, Es, d, hdf, hvals, hEs, E, hE => by
      rcases (AlgTree.isDivFree_branch .zero v yes no).mp hdf with ⟨hy, hn⟩
      rw [traceModFrom_branch_ite] at hE
      by_cases hP : P (v.symRat vals).num
      · simp only [hP, ↓reduceIte] at hE
        exact AlgTree.divFree_branch_le <| Or.inl <|
          AlgTree.traceModFrom_divFree_totalDegree_le P yes vals B _ d hy hvals
            (AlgTree.divFree_zeroTests_cons hvals hEs v) E hE
      · simp only [hP, ↓reduceIte] at hE
        exact AlgTree.divFree_branch_le <| Or.inr <|
          AlgTree.traceModFrom_divFree_totalDegree_le P no vals _ Es d hn hvals hEs E hE

private theorem totalDegree_symRat_arg_le {K : Type u} [CommSemiring K] {σ : Type*} {m M : ℕ}
    (hM : 1 ≤ M) {vals : Fin m → SymRat K σ}
    (hvals : ∀ j, (vals j).num.totalDegree ≤ M ∧ (vals j).den.totalDegree ≤ M)
    (a : AlgArg K σ m) :
    (a.symRat vals).num.totalDegree ≤ M ∧ (a.symRat vals).den.totalDegree ≤ M := by
  cases a with
  | input i =>
    exact ⟨(MvPolynomial.totalDegree_X_le i).trans hM, by simp⟩
  | const _ => simp
  | val j => exact hvals j

private theorem totalDegree_symRat_append_le {K : Type u} [CommRing K] {σ : Type*} {m d : ℕ}
    {vals : Fin m → SymRat K σ}
    (hvals : ∀ j, (vals j).num.totalDegree ≤ 2 ^ d ∧ (vals j).den.totalDegree ≤ 2 ^ d)
    (op : AlgOp) (a b : AlgArg K σ m) :
    ∀ j, (SymRat.appendOpStep vals op a b j).num.totalDegree ≤ 2 ^ (d + 1) ∧
      (SymRat.appendOpStep vals op a b j).den.totalDegree ≤ 2 ^ (d + 1) := by
  have ha := totalDegree_symRat_arg_le (Nat.one_le_pow d 2 (by decide)) hvals a
  have hb := totalDegree_symRat_arg_le (Nat.one_le_pow d 2 (by decide)) hvals b
  have hle : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ d)
  refine Fin.lastCases ?_ (fun j => by
    simp only [SymRat.appendOpStep, Fin.snoc_castSucc]
    exact ⟨(hvals j).1.trans hle, (hvals j).2.trans hle⟩)
  simp only [SymRat.appendOpStep, Fin.snoc_last]
  rw [pow_succ, mul_two]
  cases op <;>
  · dsimp only [AlgOp.symRat]
    exact ⟨by total_degree, by total_degree⟩

private theorem totalDegree_mul_arg_le {K : Type u} [CommRing K] {σ : Type*} {m d k : ℕ}
    {vals : Fin m → SymRat K σ} {B : MvPolynomial σ K}
    (hvals : ∀ j, (vals j).num.totalDegree ≤ 2 ^ d ∧ (vals j).den.totalDegree ≤ 2 ^ d)
    (a : AlgArg K σ m) :
    (B * (a.symRat vals).num).totalDegree ≤ B.totalDegree + 2 ^ (d + k) :=
  (totalDegree_mul _ _).trans (Nat.add_le_add_left
    ((totalDegree_symRat_arg_le (Nat.one_le_pow d 2 (by decide)) hvals a).1.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right d k))) _)

private theorem totalDegree_traceModFrom_le {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    (P : MvPolynomial σ K → Prop) :
    ∀ {m : ℕ} (T : AlgTree K σ α EqBranch m) (vals : Fin m → SymRat K σ)
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) (d : ℕ),
      (∀ j, (vals j).num.totalDegree ≤ 2 ^ d ∧ (vals j).den.totalDegree ≤ 2 ^ d) →
      let res := T.traceModFrom P vals B Es
      (∀ j, (res.vals j).num.totalDegree ≤ 2 ^ (d + T.depth) ∧
        (res.vals j).den.totalDegree ≤ 2 ^ (d + T.depth)) ∧
      res.denomProd.totalDegree ≤ B.totalDegree + T.depth * 2 ^ (d + T.depth)
  | _, .leaf _, _, _, _, _, hvals =>
      ⟨by simpa only [AlgTree.traceModFrom, AlgTree.depth_leaf, add_zero] using hvals,
        by simp [AlgTree.traceModFrom]⟩
  | _, .comp op a b next, vals, B, Es, d, hvals => by
      cases op with
      | add | sub | mul =>
        obtain ⟨hv, hB⟩ := totalDegree_traceModFrom_le P next _ B Es (d + 1)
          (totalDegree_symRat_append_le hvals _ a b)
        rw [show d + 1 + next.depth = d + (next.depth + 1) by omega] at hv hB
        refine ⟨hv, hB.trans ?_⟩
        simp only [AlgTree.depth_comp]
        have := Nat.mul_le_mul_right (2 ^ (d + (next.depth + 1))) (Nat.le_add_right next.depth 1)
        omega
      | div =>
        rw [traceModFrom_comp_div_ite]
        by_cases hP : P (b.symRat vals).num
        · rw [ite_eq_left hP]
          have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right d (next.depth + 1))
          exact ⟨fun j => ⟨(hvals j).1.trans hle, (hvals j).2.trans hle⟩, Nat.le_add_right _ _⟩
        · rw [ite_eq_right hP]
          obtain ⟨hv, hB⟩ := totalDegree_traceModFrom_le P next _ (B * (b.symRat vals).num) Es
            (d + 1) (totalDegree_symRat_append_le hvals .div a b)
          rw [show d + 1 + next.depth = d + (next.depth + 1) by omega] at hv hB
          have hbm := totalDegree_mul_arg_le (B := B) (k := next.depth + 1) hvals b
          refine ⟨hv, hB.trans ?_⟩
          simp only [AlgTree.depth_comp, add_mul, one_mul]
          omega
  | _, .branch .zero v yes no, vals, B, Es, d, hvals => by
      have hlift {t : ℕ} (ht : t ≤ max yes.depth no.depth) {res : AlgTraceResult K σ α}
          (hv : ∀ j, (res.vals j).num.totalDegree ≤ 2 ^ (d + t) ∧
            (res.vals j).den.totalDegree ≤ 2 ^ (d + t)) :
          (∀ j, (res.vals j).num.totalDegree ≤ 2 ^ (d + (max yes.depth no.depth + 1)) ∧
            (res.vals j).den.totalDegree ≤ 2 ^ (d + (max yes.depth no.depth + 1))) ∧
          t * 2 ^ (d + t) ≤ max yes.depth no.depth * 2 ^ (d + (max yes.depth no.depth + 1)) := by
        have hle := Nat.pow_le_pow_right (by decide : 0 < 2)
          (by omega : d + t ≤ d + (max yes.depth no.depth + 1))
        exact ⟨fun j => ⟨(hv j).1.trans hle, (hv j).2.trans hle⟩, Nat.mul_le_mul ht hle⟩
      rw [traceModFrom_branch_ite]
      by_cases hP : P (v.symRat vals).num
      · rw [ite_eq_left hP]
        obtain ⟨hv, hB⟩ := totalDegree_traceModFrom_le P yes vals B _ d hvals
        obtain ⟨hv', hmul⟩ := hlift (le_max_left _ _) hv
        refine ⟨hv', hB.trans (Nat.add_le_add_left (hmul.trans ?_) _)⟩
        simp only [AlgTree.depth_branch, add_mul, one_mul]
        exact Nat.le_add_right _ _
      · rw [ite_eq_right hP]
        obtain ⟨hv, hB⟩ := totalDegree_traceModFrom_le P no vals (B * (v.symRat vals).num) Es d
          hvals
        obtain ⟨hv', hmul⟩ := hlift (le_max_right _ _) hv
        have hbm := totalDegree_mul_arg_le (B := B) (k := max yes.depth no.depth + 1) hvals v
        refine ⟨hv', hB.trans ?_⟩
        simp only [AlgTree.depth_branch, add_mul, one_mul]
        omega

/-- **Generic-path rational extraction (shared core):** any `AlgTree` of depth `t` yields a nonzero
guard `denomProd` and, whenever `res.outcome = some out`, formal polynomials `N, D` with `D ≠ 0`,
`HasCircuit N (5 * t + 3)`, `HasCircuit D (5 * t + 3)`, degree bounds `≤ 2 ^ t`, guard degree
`≤ t * 2 ^ t`, and `T.evalArg x = some (eval x N / eval x D)` at every point `x` with
`eval x res.denomProd ≠ 0`. -/
theorem AlgTree.genericTrace_extract {K : Type u} [Field K] {n : ℕ}
    (T : AlgTree K (Fin n) (AlgArg K (Fin n)) EqBranch 0) :
    let res := T.genericTrace
    res.denomProd ≠ 0 ∧ res.denomProd.totalDegree ≤ T.depth * 2 ^ T.depth ∧
    (∀ x, MvPolynomial.eval x res.denomProd ≠ 0 → res.outcome = none → T.evalArg x = none) ∧
    (∀ out, res.outcome = some out →
      let fr := out.symRat res.vals
      fr.den ≠ 0 ∧ fr.num.totalDegree ≤ 2 ^ T.depth ∧ fr.den.totalDegree ≤ 2 ^ T.depth ∧
      HasCircuit fr.num (5 * T.depth + 3) ∧ HasCircuit fr.den (5 * T.depth + 3) ∧
      ∀ x, MvPolynomial.eval x res.denomProd ≠ 0 →
        MvPolynomial.eval x fr.den ≠ 0 ∧
          T.evalArg x = some (MvPolynomial.eval x fr.num / MvPolynomial.eval x fr.den)) := by
  intro res
  have hPmul : ∀ p q : MvPolynomial (Fin n) K, p * q = 0 → p = 0 ∨ q = 0 :=
    fun _ _ h => mul_eq_zero.mp h
  have hinv := T.traceMod_invariants (P := (· = 0)) one_ne_zero hPmul
  have hdeg := totalDegree_traceModFrom_le (· = 0) T Fin.elim0 1 [] 0 (fun j => j.elim0)
  simp only [zero_add, totalDegree_one] at hdeg
  have hsound (x : Fin n → K) (hx : MvPolynomial.eval x res.denomProd ≠ 0) :=
    AlgTree.traceModFrom_sound (P := (· = 0)) one_ne_zero hPmul T Fin.elim0 Fin.elim0 1 [] x
      one_ne_zero (fun _ h => absurd h List.not_mem_nil) (fun j => j.elim0)
      (ratValsMatch_nil x) hx (fun E hE => by rw [hinv.2.1 E hE, map_zero])
  refine ⟨hinv.1, hdeg.2, ?_, ?_⟩
  · intro x hx hnone
    have hs := hsound x hx
    rw [show T.traceModFrom (· = 0) Fin.elim0 1 [] = res from rfl, hnone] at hs
    simp only [AlgTree.evalArg, AlgTree.evalArgFrom, hs, Option.map_none]
  · intro out hout fr
    have hfr_deg := totalDegree_symRat_arg_le (Nat.one_le_pow T.depth 2 (by decide)) hdeg.1 out
    obtain ⟨_, cost, hcost, hsyn⟩ :=
      AlgTree.synthesis_traceModFrom (Equiv.refl (Fin n)) (· = 0) T Fin.elim0 1 []
    obtain ⟨hN, hD⟩ := hasCircuit_symRat_of_synthesis_traceStateSet
      ((synthesis_initial_bssTraceStateSet (Equiv.refl (Fin n))).trans
        (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)) out
    refine ⟨algArg_symRat_den_not_P (P := (· = 0)) one_ne_zero hinv.2.2 out,
      hfr_deg.1, hfr_deg.2, hN.mono (by omega), hD.mono (by omega), fun x hx => ?_⟩
    have hs := hsound x hx
    rw [show T.traceModFrom (· = 0) Fin.elim0 1 [] = res from rfl, hout] at hs
    obtain ⟨_, hrun, hm⟩ := hs
    obtain ⟨hden_x, hev_x⟩ := eval_algArg_of_ratValsMatch hm out
    exact ⟨hden_x, by
      simp only [AlgTree.evalArg, AlgTree.evalArgFrom, hrun, Option.map_some, hev_x, fr]⟩

private theorem AlgTree.exists_rational_repr_of_nonvanish {K : Type u} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (T : AlgTree K (Fin n) (AlgArg K (Fin n)) EqBranch 0)
    (hcomp : ∀ x : Fin n → K, T.evalArg x = some (MvPolynomial.eval x f))
    (hnonvan : ∀ p : MvPolynomial (Fin n) K, p ≠ 0 →
      p.totalDegree ≤ (T.depth + 1) * 2 ^ T.depth + f.totalDegree →
      ∃ x : Fin n → K, MvPolynomial.eval x p ≠ 0) :
    ∃ N D : MvPolynomial (Fin n) K,
      D ≠ 0 ∧ f * D = N ∧
      HasCircuit N (5 * T.depth + 3) ∧ HasCircuit D (5 * T.depth + 3) := by
  obtain ⟨hB0, hBdeg, hnone, hsome⟩ := T.genericTrace_extract
  cases hout : T.genericTrace.outcome with
  | none =>
    have hB_le : T.genericTrace.denomProd.totalDegree ≤
        (T.depth + 1) * 2 ^ T.depth + f.totalDegree := by
      have := Nat.mul_le_mul_right (2 ^ T.depth) (Nat.le_add_right T.depth 1)
      omega
    obtain ⟨x₀, hx₀⟩ := hnonvan _ hB0 hB_le
    have h2 := hcomp x₀
    rw [hnone x₀ hx₀ hout] at h2
    exact nomatch h2
  | some out =>
    obtain ⟨hD0, hNdeg, hDdeg, hN, hD, hsound⟩ := hsome out hout
    set fr := out.symRat T.genericTrace.vals
    refine ⟨fr.num, fr.den, hD0, ?_, hN, hD⟩
    have hprod_zero : T.genericTrace.denomProd * (f * fr.den - fr.num) = 0 := by
      by_contra hne
      have hdeg : (T.genericTrace.denomProd * (f * fr.den - fr.num)).totalDegree ≤
          (T.depth + 1) * 2 ^ T.depth + f.totalDegree := by
        have h1 : (T.genericTrace.denomProd * (f * fr.den - fr.num)).totalDegree ≤
            T.depth * 2 ^ T.depth + (f.totalDegree + 2 ^ T.depth) := by total_degree
        rw [add_mul, one_mul]
        omega
      obtain ⟨x₀, hx₀⟩ := hnonvan _ hne hdeg
      rw [map_mul] at hx₀
      obtain ⟨hDx, hTev⟩ := hsound x₀ (left_ne_zero_of_mul hx₀)
      have heq := Option.some.inj (hTev.symm.trans (hcomp x₀))
      exact right_ne_zero_of_mul hx₀
        (by rw [map_sub, map_mul, ← heq, div_mul_cancel₀ _ hDx, sub_self])
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_left hB0)

/-- **Generic-path rational extraction over every infinite field `K`** (all characteristics, zero
uncountability required): if `T : AlgTree K (Fin n) (AlgArg K (Fin n)) EqBranch 0` computes
`eval · f` at every point of `K ^ n`, then there exist `N, D : MvPolynomial (Fin n) K` with
`D ≠ 0`, `f * D = N`, `HasCircuit N (5 * T.depth + 3)`, and `HasCircuit D (5 * T.depth + 3)`. -/
theorem AlgTree.exists_rational_repr_of_infinite {K : Type u} [Field K] [Infinite K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (T : AlgTree K (Fin n) (AlgArg K (Fin n)) EqBranch 0)
    (hcomp : ∀ x : Fin n → K, T.evalArg x = some (MvPolynomial.eval x f)) :
    ∃ N D : MvPolynomial (Fin n) K,
      D ≠ 0 ∧ f * D = N ∧
      HasCircuit N (5 * T.depth + 3) ∧ HasCircuit D (5 * T.depth + 3) :=
  T.exists_rational_repr_of_nonvanish hcomp fun _ hp _ =>
    not_forall.mp fun h => hp (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)

/-- **Quantitative large-finite-field rational extraction via Schwartz–Zippel:** over any finite
field `K` with `(T.depth + 1) * 2 ^ T.depth + f.totalDegree < Fintype.card K`, if `T` computes
`eval · f` everywhere on `K ^ n`, then `f` has a rational representation `f * D = N` (`D ≠ 0`) with
`HasCircuit N (5 * T.depth + 3)` and `HasCircuit D (5 * T.depth + 3)`. -/
theorem AlgTree.exists_rational_repr_of_card_gt {K : Type u} [Field K] [Fintype K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (T : AlgTree K (Fin n) (AlgArg K (Fin n)) EqBranch 0)
    (hcard : (T.depth + 1) * 2 ^ T.depth + f.totalDegree < Fintype.card K)
    (hcomp : ∀ x : Fin n → K, T.evalArg x = some (MvPolynomial.eval x f)) :
    ∃ N D : MvPolynomial (Fin n) K,
      D ≠ 0 ∧ f * D = N ∧
      HasCircuit N (5 * T.depth + 3) ∧ HasCircuit D (5 * T.depth + 3) :=
  T.exists_rational_repr_of_nonvanish hcomp fun _ hp hdeg => by
    obtain ⟨x₀, _, hx₀⟩ :=
      Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hp
      (S := Finset.univ) (by simpa only [Finset.card_univ] using lt_of_le_of_lt hdeg hcard)
    exact ⟨x₀, hx₀⟩

end TraceModProps

end Cslib.BSS
