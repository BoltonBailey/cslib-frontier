/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.LinearEquationalCalculus
public import CslibFrontier.Logics.Propositional.Resolution.Interpolation
public import CslibFrontier.Logics.Propositional.Resolution.ResLin
public import CslibFrontier.Logics.Propositional.SemanticDerivation
import CslibFrontier.Computability.Communication.BinarySearch
import CslibFrontier.Logics.Propositional.Algebraic.LinearEquationalCalculus.Internal
import CslibFrontier.Logics.Propositional.LinearEquationalCalculus.Interpolation
import CslibFrontier.Logics.Propositional.LineProof.SemanticDerivation

/-!
# Bounded-Weight `ℤ`/`ℚ` `LEC` Interpolation and `Res(lin_R)` Clause Communication Complexity

Denominator clearing (`ResLin.LinEq.HasClearedWeight`), `ResLin.IsProof` as a semantic refutation,
single-variable and multi-variable splitting communication bounds for `ResLin.LinClause` over
finite rings/`ℤ`/`ℚ`, and bounded-weight feasible interpolation for canonical
`LinearEquationalCalculus` over `ℤ` and `ℚ` [Krajíček, remark after Theorem 6.3][Krajicek1997].

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
-/

public section

open Finset Cslib.Communication Cslib.Circuits Cslib.Logic.PL.SemanticDerivation
open Cslib.Logic.PL.LinearEquationalCalculus.Internal

namespace Cslib.Logic.PL

private theorem card_Icc_neg_mul (M k : ℕ) :
    (Finset.Icc (-((M * k : ℕ) : ℤ)) ((M * k : ℕ) : ℤ)).card = 2 * M * k + 1 := by
  rw [Int.card_Icc, Nat.mul_assoc]
  omega

private theorem sum_coeff_ite_mem_Icc {ι : Type*} [Fintype ι] {a : ι → ℤ} {M : ℕ}
    (ha : ∀ i, |a i| ≤ M) (σ : ι → Bool) :
    (∑ i, a i * (if σ i then (1 : ℤ) else 0)) ∈
      Finset.Icc (-((M * Fintype.card ι : ℕ) : ℤ)) ((M * Fintype.card ι : ℕ) : ℤ) := by
  refine Finset.mem_Icc.2 (abs_le.1 ?_)
  simpa [mul_comm] using (abs_sum_le_sum_abs _ (univ : Finset ι)).trans <|
    sum_le_sum (g := fun _ => (M : ℤ)) fun i _ => by cases σ i <;> simp [ha i]

private theorem list_sum_mem_Icc {ι : Type*} (h : ι → ℤ) {M L : ℕ} (hh : ∀ i, |h i| ≤ M)
    {l : List ι} (hl : l.length ≤ L) :
    (l.map h).sum ∈ Finset.Icc (-((M * L : ℕ) : ℤ)) ((M * L : ℕ) : ℤ) := by
  have hlen : |(l.map h).sum| ≤ (M : ℤ) * l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      exact (abs_add_le _ _).trans <|
        (add_le_add (hh i) (ih (Nat.le_of_succ_le hl))).trans_eq <| by simp [mul_add, add_comm]
  exact Finset.mem_Icc.2 (abs_le.1 (hlen.trans (by exact_mod_cast Nat.mul_le_mul_left M hl)))

namespace ResLin

namespace LinEq

variable {V W R : Type*}

/-- Relabel variables of a `ResLin.LinEq` along `f : V → W`. -/
@[expose] noncomputable def relabel [CommRing R] (f : V → W) (e : LinEq V R) : LinEq W R :=
  ⟨e.coeff.mapDomain f, e.const⟩

theorem holds_relabel [CommRing R] (f : V → W) (e : LinEq V R) (σ : W → Bool) :
    (e.relabel f).Holds σ ↔ e.Holds (σ ∘ f) := by
  unfold Holds eval relabel
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
  rfl

theorem eval_eq_sum [Fintype V] [CommRing R] (σ : V → Bool) (e : LinEq V R) :
    e.eval σ = e.const + ∑ v : V, e.coeff v * (if σ v then (1 : R) else 0) := by
  classical
  rw [eval, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [mul_ite, mul_one, mul_zero]

/-- A rational linear equation `e : LinEq V ℚ` has **cleared integer weight at most `M`** on a
predicate `P : V → Prop` if there exists an integer equation `eZ : LinEq V ℤ` with the exact same
Boolean solution set and `|eZ.coeff v| ≤ M` for all `v` with `P v`. -/
@[expose] def HasClearedWeight (e : LinEq V ℚ) (P : V → Prop) (M : ℕ) : Prop :=
  ∃ eZ : LinEq V ℤ, (∀ σ, eZ.Holds σ ↔ e.Holds σ) ∧ ∀ v, P v → |eZ.coeff v| ≤ M

/-- Clearing denominators of `e : LinEq V ℚ` by a common positive multiple `D` of all coefficient
denominators yields an exact integer equation `eZ : LinEq V ℤ` with the same Boolean solution set
and `|eZ.coeff v| ≤ M` on `P` (using `ofConst 1` when `¬ e.const.den ∣ D`, in which case `e` has
no 0/1 solutions). -/
theorem hasClearedWeight_of_den_dvd (e : LinEq V ℚ) {D M : ℕ} (hD : 0 < D)
    {P : V → Prop}
    (hden_c : ∀ v, (e.coeff v).den ∣ D)
    (hbd : ∀ v, P v → (D : ℚ) * |e.coeff v| ≤ M) :
    e.HasClearedWeight P M := by
  let scale (q : ℚ) : ℤ := q.num * (D / q.den : ℕ)
  have hscale (q : ℚ) (hq : q.den ∣ D) : (scale q : ℚ) = (D : ℚ) * q := by
    rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num, mul_assoc, ← Nat.cast_mul,
      Nat.mul_div_cancel' hq, mul_comm]
  let coeffZ : V →₀ ℤ := e.coeff.mapRange scale (by simp [scale])
  have hsum (σ : V → Bool) :
      ((coeffZ.sum fun v a => if σ v then a else 0 : ℤ) : ℚ) =
        (D : ℚ) * e.coeff.sum (fun v a => if σ v then a else 0) := by
    rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, Int.cast_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by cases σ v <;> simp [hscale _ (hden_c v)]
  by_cases hden_r : e.const.den ∣ D
  · refine ⟨⟨coeffZ, scale e.const⟩, fun σ => ?_, fun v hv => by
      exact_mod_cast (show (|coeffZ v| : ℚ) ≤ M by
        simpa only [Int.cast_abs, coeffZ, Finsupp.mapRange_apply, hscale _ (hden_c v), abs_mul,
          abs_of_nonneg (Nat.cast_nonneg (α := ℚ) D)] using hbd v hv)⟩
    simp only [LinEq.Holds, ← @Int.cast_eq_zero ℚ, LinEq.eval, Int.cast_add, hscale e.const hden_r,
      hsum σ, ← mul_add, mul_eq_zero, Nat.cast_ne_zero.mpr hD.ne', false_or]
  · refine ⟨ofConst 1, fun σ => iff_of_false (by simp [Holds]) fun hH => hden_r ?_,
      fun _ _ => by simp [ofConst]⟩
    set s : ℤ := -(coeffZ.sum fun v a => if σ v then a else 0)
    have heq : e.const = Rat.divInt s D := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_ne_zero.2 hD.ne'), mul_comm]
      simpa only [s, Int.cast_neg] using eq_neg_of_add_eq_zero_left <| by
        simpa only [LinEq.eval, mul_add, ← hsum σ, mul_zero] using congrArg ((D : ℚ) * ·) hH
    exact Int.natCast_dvd_natCast.1 (heq ▸ Rat.den_dvd s D)

end LinEq

/-- **Canonical `Res(lin_R)` refutations of `φ.appendShared ψ` are semantic refutations** of the
left/right clause cylinders of the exact same length. -/
theorem IsProof.isSemanticRefutation {X Y Z R : Type*} [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] [CommRing R] [DecidableEq R] [Nontrivial R]
    {φ : CNF (X ⊕ Y)} {ψ : CNF (X ⊕ Z)} {ls : List (LinClause (X ⊕ (Y ⊕ Z)) R)}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls)
    (hbot : (∅ : LinClause (X ⊕ (Y ⊕ Z)) R) ∈ ls) :
    IsSemanticRefutation (initSets ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ})
      ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ}))
      fun j : Fin ls.reverse.length => {σ | ls.reverse[j].Holds σ} := by
  refine h.lineProof.toSemanticRefutation (models := fun C => {σ | C.Holds σ}) (fun _ hC => ?_)
    (fun _ hr => hr.1) (fun _ hr => hr.2) hbot (by simp [LinClause.Holds])
  obtain ⟨c, hc, rfl⟩ := hC
  simp only [CNF.appendShared, List.mem_append, CNF.relabel, List.mem_map] at hc
  rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
  · exact Or.inl ⟨_, ⟨c₀, hc₀, rfl⟩, Set.ext fun _ => by
      simp [holds_clauseToLinClause_iff, Clause.eval_relabel, leftCylinder]⟩
  · exact Or.inr ⟨_, ⟨c₀, hc₀, rfl⟩, Set.ext fun _ => by
      simp [holds_clauseToLinClause_iff, Clause.eval_relabel, rightCylinder]⟩

/-! ### Communication complexity of `ResLin.LinClause` (`ZMod p`, `ℤ`, `ℚ`) -/

private theorem linEq_holds_sum_elim_sum_elim_iff {n : ℕ} {Y Z R : Type*} [Fintype Y] [Fintype Z]
    [Semiring R] (e : LinEq (Fin n ⊕ (Y ⊕ Z)) R) (v : Fin n → Bool) (q : Y → Bool) (r : Z → Bool) :
    e.Holds (Sum.elim v (Sum.elim q r)) ↔
      e.const + (∑ i : Fin n, e.coeff (.inl i) * (if v i then (1 : R) else 0)) +
        (∑ y : Y, e.coeff (.inr (.inl y)) * (if q y then (1 : R) else 0)) +
        (∑ z : Z, e.coeff (.inr (.inr z)) * (if r z then (1 : R) else 0)) = 0 := by
  classical
  rw [LinEq.Holds, LinEq.eval, Finsupp.sum_fintype _ _ (fun _ => by simp),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_ite, mul_one, mul_zero, ← add_assoc]
  rfl

private theorem clog_two_mul_pow_le (c m : ℕ) :
    Nat.clog 2 (2 * m ^ c) ≤ c * Nat.clog 2 m + 1 :=
  Nat.clog_le_of_le_pow <| calc
    2 * m ^ c ≤ 2 * (2 ^ Nat.clog 2 m) ^ c :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two m) c)
    _ = 2 ^ (c * Nat.clog 2 m + 1) := by rw [← pow_mul, mul_comm (Nat.clog 2 m) c, pow_succ']

private theorem linEq_holds_congr {V R : Type*} [Semiring R] {e : LinEq V R} {σ₁ σ₂ : V → Bool}
    (h : ∀ v ∈ e.coeff.support, σ₁ v = σ₂ v) : e.Holds σ₁ ↔ e.Holds σ₂ :=
  iff_of_eq <| congrArg (· = 0) <| congrArg (e.const + ·) <|
    Finset.sum_congr rfl fun v hv => by simp only [h v hv]

private theorem holds_of_support_card_le_one_Y {n : ℕ} {Y Z R : Type*} [Semiring R]
    {e : LinEq (Fin n ⊕ (Y ⊕ Z)) R} (hcard : e.coeff.support.card ≤ 1)
    (hY : ∃ y : Y, e.coeff (.inr (.inl y)) ≠ 0)
    (u : Fin n → Bool) (q : Y → Bool) (r : Z → Bool) :
    e.Holds (Sum.elim u (Sum.elim q r)) ↔
      e.Holds (Sum.elim (fun _ => false) (Sum.elim q (fun _ => false))) :=
  let ⟨_, hy₀⟩ := hY
  linEq_holds_congr fun v hv => by
    obtain rfl := Finset.card_le_one.1 hcard v hv _ (Finsupp.mem_support_iff.2 hy₀)
    rfl

private theorem holds_of_no_Y {n : ℕ} {Y Z R : Type*} [Semiring R]
    {e : LinEq (Fin n ⊕ (Y ⊕ Z)) R} (hnoY : ∀ y : Y, e.coeff (.inr (.inl y)) = 0)
    (u : Fin n → Bool) (q : Y → Bool) (r : Z → Bool) :
    e.Holds (Sum.elim u (Sum.elim q r)) ↔
      e.Holds (Sum.elim u (Sum.elim (fun _ => false) r)) :=
  linEq_holds_congr fun
    | .inl _, _ | .inr (.inr _), _ => rfl
    | .inr (.inl y), hv => absurd (hnoY y) (Finsupp.mem_support_iff.1 hv)

private theorem ecomplexity_memRight_linClause_of_multi {n : ℕ} {Y Z R α : Type*}
    [Semiring R] (C : LinClause (Fin n ⊕ (Y ⊕ Z)) R)
    (S : Finset α) (fA : ((Fin n → Bool) × (Y → Bool)) → α) (hfA : ∀ a, fA a ∈ S)
    (gB : α → ((Fin n → Bool) × (Z → Bool)) → Bool)
    (hmulti : ∀ a b, gB (fA a) b = true ↔
      ∃ e ∈ C, 2 ≤ e.coeff.support.card ∧ e.Holds (Sum.elim b.1 (Sum.elim a.2 b.2)))
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | C.Holds σ})) A B ≤
      Nat.clog 2 (2 * S.card) + 1 := by
  classical
  let aBit (a : (Fin n → Bool) × (Y → Bool)) : Bool :=
    decide (∃ e ∈ C, e.coeff.support.card ≤ 1 ∧ (∃ y : Y, e.coeff (.inr (.inl y)) ≠ 0) ∧
      e.Holds (Sum.elim (fun _ => false) (Sum.elim a.2 (fun _ => false))))
  let bUnit (b : (Fin n → Bool) × (Z → Bool)) : Bool :=
    decide (∃ e ∈ C, e.coeff.support.card ≤ 1 ∧ (∀ y : Y, e.coeff (.inr (.inl y)) = 0) ∧
      e.Holds (Sum.elim b.1 (Sum.elim (fun _ => false) b.2)))
  refine Protocol.ecomplexity_decides_le.trans <| le_of_eq_of_le ?_ <| by
    simpa only [Finset.card_product, Finset.card_univ, Fintype.card_bool] using
      Protocol.ecomplexityFun_le_clog_card_finset_succ
        ((Finset.univ : Finset Bool) ×ˢ S) (fun a => (aBit a, fA a))
        (fun a => Finset.mem_product.2 ⟨Finset.mem_univ _, hfA a⟩)
        (fun w b => w.1 || bUnit b || gB w.2 b)
  congr 1 with a b : 2
  refine Bool.eq_iff_iff.2 ?_
  rw [decide_eq_true_eq]
  simp only [MemRight, Set.mem_ofPred_eq, LinClause.Holds, aBit, bUnit,
    Bool.or_eq_true, decide_eq_true_eq, hmulti, ← exists_or, ← and_or_left]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  by_cases h2 : 2 ≤ e.coeff.support.card
  · simp [h2, show ¬ e.coeff.support.card ≤ 1 by omega]
  · by_cases hY : ∃ y : Y, e.coeff (.inr (.inl y)) ≠ 0
    · simp [h2, show e.coeff.support.card ≤ 1 by omega, hY,
        holds_of_support_card_le_one_Y (by omega) hY]
    · push Not at hY
      simp [h2, show e.coeff.support.card ≤ 1 by omega, hY, holds_of_no_Y hY]

private theorem ecomplexity_memRight_linClause_of_multiList {n : ℕ} {Y Z R R' : Type*}
    [Fintype Y] [Finite Z] [Semiring R] [Semiring R']
    (C : LinClause (Fin n ⊕ (Y ⊕ Z)) R) (L : List (LinEq (Fin n ⊕ (Y ⊕ Z)) R')) (S : Finset R')
    (hiff : ∀ σ, (∃ e ∈ L, e.Holds σ) ↔ ∃ e ∈ C, 2 ≤ e.coeff.support.card ∧ e.Holds σ)
    (hS : ∀ e ∈ L, ∀ q : Y → Bool,
      (∑ y : Y, e.coeff (.inr (.inl y)) * (if q y then (1 : R') else 0)) ∈ S)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | C.Holds σ})) A B ≤
      L.length * Nat.clog 2 S.card + 2 := by
  classical
  have := Fintype.ofFinite Z
  refine (ecomplexity_memRight_linClause_of_multi C (Fintype.piFinset fun _ : Fin L.length => S)
    (fun a idx => ∑ y : Y, (L[idx]).coeff (.inr (.inl y)) * (if a.2 y then (1 : R') else 0))
    (fun a => Fintype.mem_piFinset.2 fun idx => hS _ (List.getElem_mem idx.isLt) a.2)
    (fun w b => decide (∃ idx : Fin L.length,
      (L[idx]).const + (∑ i : Fin n, (L[idx]).coeff (.inl i) * (if b.1 i then (1 : R') else 0)) +
        w idx + (∑ z : Z, (L[idx]).coeff (.inr (.inr z)) * (if b.2 z then (1 : R') else 0)) = 0))
    (fun _ _ => by simp only [decide_eq_true_eq, ← hiff, ← linEq_holds_sum_elim_sum_elim_iff,
      List.exists_mem_iff_getElem, Fin.exists_iff, Fin.getElem_fin]) A B).trans ?_
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast Nat.add_le_add_right (clog_two_mul_pow_le L.length _) 1

/-- **Deciding `MemRight` for a `ResLin.LinClause` over a finite ring `R`** by separating
single-variable/constant equations (`e.coeff.support.card ≤ 1`) from multi-variable equations:
`≤ (C.filter fun e => 2 ≤ e.coeff.support.card).card * ⌈log₂ |R|⌉ + 2` bits. -/
theorem ecomplexity_memRight_linClause_le {n : ℕ} {Y Z R : Type*} [Finite Y] [Finite Z]
    [CommRing R] [Fintype R] (C : LinClause (Fin n ⊕ (Y ⊕ Z)) R)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | C.Holds σ})) A B ≤
      (C.filter fun e => 2 ≤ e.coeff.support.card).card * Nat.clog 2 (Fintype.card R) + 2 := by
  have := Fintype.ofFinite Y
  simpa only [Finset.length_toList, Finset.card_univ] using
    ecomplexity_memRight_linClause_of_multiList C
      (C.filter fun e => 2 ≤ e.coeff.support.card).toList Finset.univ
      (fun _ => by simp only [Finset.mem_toList, Finset.mem_filter, and_assoc])
      (fun _ _ _ => Finset.mem_univ _) A B

/-- **Deciding `MemLeft` for a `ResLin.LinClause` over a finite ring `R`** (dual to
`ecomplexity_memRight_linClause_le`, Bob sending `1` bit for single-variable `Z`-equations plus the
`Z`-contributions of multi-variable equations):
`≤ (C.filter fun e => 2 ≤ e.coeff.support.card).card * ⌈log₂ |R|⌉ + 2` bits. -/
theorem ecomplexity_memLeft_linClause_le {n : ℕ} {Y Z R : Type*} [Finite Y] [Finite Z]
    [CommRing R] [Fintype R] (C : LinClause (Fin n ⊕ (Y ⊕ Z)) R)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemLeft {σ | C.Holds σ})) A B ≤
      (C.filter fun e => 2 ≤ e.coeff.support.card).card * Nat.clog 2 (Fintype.card R) + 2 := by
  classical
  let sw : Fin n ⊕ (Y ⊕ Z) ↪ Fin n ⊕ (Z ⊕ Y) :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm Y Z)).toEmbedding
  have hrel_inj : Function.Injective (LinEq.relabel (R := R) sw) := fun e₁ e₂ h =>
    LinEq.ext (Finsupp.mapDomain_injective sw.injective (congrArg LinEq.coeff h))
      (congrArg LinEq.const h : (e₁.relabel sw).const = (e₂.relabel sw).const)
  let C' : LinClause (Fin n ⊕ (Z ⊕ Y)) R := C.image (LinEq.relabel sw)
  have hcard : (C'.filter fun e => 2 ≤ e.coeff.support.card).card =
      (C.filter fun e => 2 ≤ e.coeff.support.card).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hrel_inj]
    simp [LinEq.relabel]
  simpa only [hcard, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    ecomplexity_memLeft_of_memRight_swap (D := {σ | C.Holds σ}) (D' := {σ | C'.Holds σ})
      (fun u q r => by
        simp only [Set.mem_ofPred_eq, LinClause.Holds, C', Finset.mem_image,
          exists_exists_and_eq_and, LinEq.holds_relabel,
          show Sum.elim u (Sum.elim r q) ∘ sw = Sum.elim u (Sum.elim q r) from funext fun
            | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl])
      (ecomplexity_memRight_linClause_le C' B A)

/-- **Deciding `MemRight` for an integer `ResLin.LinClause`** with `|e.coeff y| ≤ M` on
multi-variable equations (`2 ≤ e.coeff.support.card`):
`≤ (C.filter fun e => 2 ≤ e.coeff.support.card).card * ⌈log₂ (2 M |Y| + 1)⌉ + 2` bits. -/
theorem ecomplexity_memRight_linClause_int_le {n M : ℕ} {Y Z : Type*} [Fintype Y] [Finite Z]
    (C : LinClause (Fin n ⊕ (Y ⊕ Z)) ℤ)
    (hM : ∀ e ∈ C, 2 ≤ e.coeff.support.card → ∀ y, |e.coeff (.inr (.inl y))| ≤ M)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | C.Holds σ})) A B ≤
      (C.filter fun e => 2 ≤ e.coeff.support.card).card *
        Nat.clog 2 (2 * M * Fintype.card Y + 1) + 2 := by
  simpa only [Finset.length_toList, card_Icc_neg_mul] using
    ecomplexity_memRight_linClause_of_multiList C
      (C.filter fun e => 2 ≤ e.coeff.support.card).toList
      (Finset.Icc (-((M * Fintype.card Y : ℕ) : ℤ)) ((M * Fintype.card Y : ℕ) : ℤ))
      (fun _ => by simp only [Finset.mem_toList, Finset.mem_filter, and_assoc])
      (fun e he =>
        let ⟨hC, h2⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp he)
        sum_coeff_ite_mem_Icc (hM e hC h2)) A B

/-- **Deciding `MemRight` for a rational `ResLin.LinClause`** whose multi-variable equations
(`2 ≤ e.coeff.support.card`) have cleared integer weight `≤ M` on `Y`:
`≤ (C.filter fun e => 2 ≤ e.coeff.support.card).card * ⌈log₂ (2 M |Y| + 1)⌉ + 2` bits. -/
theorem ecomplexity_memRight_linClause_rat_le {n M : ℕ} {Y Z : Type*} [Fintype Y] [Finite Z]
    (C : LinClause (Fin n ⊕ (Y ⊕ Z)) ℚ)
    (hM : ∀ e ∈ C, 2 ≤ e.coeff.support.card →
      e.HasClearedWeight (fun w => ∃ y, w = .inr (.inl y)) M)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | C.Holds σ})) A B ≤
      (C.filter fun e => 2 ≤ e.coeff.support.card).card *
        Nat.clog 2 (2 * M * Fintype.card Y + 1) + 2 := by
  let C_lin := C.filter fun e => 2 ≤ e.coeff.support.card
  choose clear hclear_iff hclear_M using fun e : {e // e ∈ C_lin} =>
    hM e.val (Finset.mem_filter.mp e.property).1 (Finset.mem_filter.mp e.property).2
  let LZ := C_lin.attach.toList.map clear
  simpa only [LZ, List.length_map, Finset.length_toList, Finset.card_attach, card_Icc_neg_mul] using
    ecomplexity_memRight_linClause_of_multiList C LZ
      (Finset.Icc (-((M * Fintype.card Y : ℕ) : ℤ)) ((M * Fintype.card Y : ℕ) : ℤ))
      (fun _ => by
        simp only [LZ, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and,
          exists_exists_eq_and, hclear_iff]
        simp only [Subtype.exists, C_lin, Finset.mem_filter, exists_prop, and_assoc])
      (fun _ he => by
        obtain ⟨e₀, -, rfl⟩ := List.mem_map.mp he
        exact sum_coeff_ite_mem_Icc fun y => hclear_M e₀ _ ⟨y, rfl⟩) A B

end ResLin

/-! ### Bounded-weight `ℤ` and `ℚ` interpolation for canonical `LinearEquationalCalculus` -/

namespace LinearEquation

private theorem holds_iff_linEq {V R : Type*} [Ring R] (coeff : V →₀ R) (rhs : R)
    (σ : V → Bool) :
    (LinearEquation.mk coeff rhs).Holds σ ↔ (ResLin.LinEq.mk coeff (-rhs)).Holds σ := by
  simp only [LinearEquation.Holds, LinearEquation.lhs_eq_finsuppSum, ResLin.LinEq.Holds,
    ResLin.LinEq.eval, neg_add_eq_zero,
    show (coeff.sum fun v a => a * ((σ v).toNat : R)) =
        coeff.sum fun v a => if σ v then a else 0 from
      Finsupp.sum_congr fun v _ => by cases σ v <;> simp]
  exact eq_comm

/-- Clearing denominators of `E : LinearEquation ℚ V` by a common positive multiple `D` of all
coefficient denominators yields an exact integer `LinearEquation ℤ V` with the same Boolean
solution set and `|EZ.coeff v| ≤ M` on `P` (using `0 = 1` when `¬ E.rhs.den ∣ D`, in which case
`E` has no 0/1 solutions). -/
theorem exists_int_holds_iff_of_den_dvd {V : Type*} (E : LinearEquation ℚ V) {D M : ℕ} (hD : 0 < D)
    {P : V → Prop} (hden_c : ∀ v, (E.coeff v).den ∣ D)
    (hbd : ∀ v, P v → (D : ℚ) * |E.coeff v| ≤ M) :
    ∃ EZ : LinearEquation ℤ V, (∀ σ, EZ.Holds σ ↔ E.Holds σ) ∧ ∀ v, P v → |EZ.coeff v| ≤ M := by
  obtain ⟨eZ, heZ_iff, heZ_M⟩ := ResLin.LinEq.hasClearedWeight_of_den_dvd
    (ResLin.LinEq.mk E.coeff (-E.rhs)) hD hden_c hbd
  refine ⟨⟨eZ.coeff, -eZ.const⟩, fun σ => ?_, heZ_M⟩
  rw [holds_iff_linEq, neg_neg, heZ_iff, ← holds_iff_linEq]

/-- **Deciding `MemRight` for a single integer `LinearEquation`** with
`|E.coeff (.inr (.inl y))| ≤ M`: `≤ ⌈log₂ (2 M |Y| + 1)⌉ + 1` bits. -/
theorem ecomplexity_memRight_int_le {M : ℕ} {X Y Z : Type*} [Fintype Y]
    (E : LinearEquation ℤ (X ⊕ (Y ⊕ Z))) (hM : ∀ y, |E.coeff (.inr (.inl y))| ≤ M)
    (A : Set ((X → Bool) × (Y → Bool))) (B : Set ((X → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | E.Holds σ})) A B ≤
      Nat.clog 2 (2 * M * Fintype.card Y + 1) + 1 := by
  classical
  have hY (q : Y → Bool) :
      E.lhs (Sum.elim (fun _ => false) (Sum.elim q (fun _ => false))) =
        ∑ y : Y, E.coeff (.inr (.inl y)) * (if q y then (1 : ℤ) else 0) := by
    rw [lhs_eq_finsuppSum, ← E.coeff.comapDomain_sumElim_comapDomain, Finsupp.sum_sumElim,
      ← (E.coeff.comapDomain Sum.inr Sum.inr_injective.injOn).comapDomain_sumElim_comapDomain,
      Finsupp.sum_sumElim]
    simp only [Finsupp.sum, Function.comp_def, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
      Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    rw [Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by
      simp [Finsupp.notMem_support_iff.1 hy]]
    exact Finset.sum_congr rfl fun y _ => by cases q y <;> simp
  refine Protocol.ecomplexity_decides_le.trans <| le_of_eq_of_le ?_ <| by
    simpa only [card_Icc_neg_mul] using Protocol.ecomplexityFun_le_clog_card_finset_succ
      (Finset.Icc (-((M * Fintype.card Y : ℕ) : ℤ)) ((M * Fintype.card Y : ℕ) : ℤ))
      (fun a : (X → Bool) × (Y → Bool) =>
        E.lhs (Sum.elim (fun _ => false) (Sum.elim a.2 (fun _ => false))))
      (fun a => hY a.2 ▸ sum_coeff_ite_mem_Icc hM a.2)
      (fun w (b : (X → Bool) × (Z → Bool)) =>
        decide (w + E.lhs (Sum.elim b.1 (Sum.elim (fun _ => false) b.2)) = E.rhs))
  congr 1 with a b : 2
  exact decide_eq_decide.2 <| iff_of_eq <| congrArg (· = E.rhs) <|
    E.lhs_eq_add fun w => by rcases w with _ | (_ | _) <;> simp

/-- **Binary search on an integer `LinearEquation`**:
`≤ ⌈log₂ n⌉ · (⌈log₂ (2 M₀ n + 1)⌉ + 1)` bits. -/
theorem ecomplexity_search_int_le {n M₀ : ℕ} {Y Z : Type*}
    (E : LinearEquation ℤ (Fin n ⊕ Y)) (hM₀ : ∀ i, |E.coeff (.inl i)| ≤ M₀)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Search {σ | E.Holds σ} DiffersAt) A B ≤
      Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) := by
  classical
  let f (u : Fin n → Bool) (i : Fin n) : ℤ := E.coeff (.inl i) * ((u i).toNat : ℤ)
  obtain ⟨p, hd, hp⟩ := Protocol.exists_search_append
    (fun u v l => (l.map (f v)).sum ≠ (l.map (f u)).sum)
    (fun _ _ h => h rfl) (fun _ _ _ _ h h₁ h₂ => h (by simp [not_ne_iff.mp h₁, h₂]))
    n (Nat.clog 2 (2 * M₀ * n + 1) + 1)
    (fun l hl =>
      let ⟨q, hq, hqd⟩ := (Protocol.ecomplexityFun_le_iff
        (f := fun u v => decide ((l.map (f v)).sum ≠ (l.map (f u)).sum))).1 <| by
        simpa only [card_Icc_neg_mul, Nat.cast_succ] using
          Protocol.ecomplexityFun_le_clog_card_finset_succ
            (Finset.Icc (-((M₀ * n : ℕ) : ℤ)) ((M₀ * n : ℕ) : ℤ))
            (fun u => (l.map (f u)).sum)
            (fun u => list_sum_mem_Icc (f u)
              (fun i => by cases hu : u i <;> simp [f, hu, hM₀ i]) hl)
            fun w v => decide ((l.map (f v)).sum ≠ w)
      ⟨q, hqd, fun _ _ => by simp [hq]⟩)
    (List.finRange n) (by simp)
  rw [List.length_finRange] at hd
  refine (Protocol.ecomplexity_le_depth (p := p.comap Prod.fst Prod.fst) ?_).trans
    (by exact_mod_cast (Protocol.depth_comap .. ▸ hd))
  intro a _ b _ h1 h2
  obtain ⟨i, hi, hgi⟩ := hp a.1 b.1 fun heq => h2 <| by
    simp only [f, ← Fin.sum_univ_def] at heq
    change E.lhs (Sum.elim b.1 a.2) = E.rhs
    rwa [E.lhs_sumElim, heq, ← E.lhs_sumElim]
  exact ⟨i, by simpa using hi, fun heq => by simp [f, heq] at hgi⟩

end LinearEquation

namespace LinearEquationalCalculus

private theorem exists_circuit_of_comm {n t : ℕ} {Y Z R : Type*} [Semiring R] [Nontrivial R]
    {ΓA : Set (LinearEquation R (Fin n ⊕ Y))} {ΓB : Set (LinearEquation R (Fin n ⊕ Z))}
    {ls : List (LinearEquation R (Fin n ⊕ (Y ⊕ Z)))}
    (h : LineProof (rules R (Fin n ⊕ (Y ⊕ Z)))
      (LinearEquation.relabel (Sum.map id Sum.inl) '' ΓA ∪
        LinearEquation.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hc : LinearEquation.contra ∈ ls)
    (hmem : ∀ E ∈ ls, Protocol.ecomplexity (Decides (MemRight {σ | E.Holds σ}))
      (Models ((fun E => {σ | E.Holds σ}) '' ΓA))
      (Models ((fun E => {σ | E.Holds σ}) '' ΓB)) ≤ t)
    (hsearch : ∀ E ∈ ΓA, Protocol.ecomplexity (Search {σ | E.Holds σ} DiffersAt)
      (Models ((fun E => {σ | E.Holds σ}) '' ΓA))
      (Models ((fun E => {σ | E.Holds σ}) '' ΓB)) ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Boolean.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Boolean.interpretation v 0 = false := by
  obtain ⟨C, hsize, hU, hV⟩ := (isSemanticRefutation h hc).exists_circuit (t := t)
    (fun j => hmem _ (List.mem_reverse.1 (List.getElem_mem j.isLt)))
    (fun _ _ ⟨E, hE, hS⟩ _ => hS ▸ hsearch E hE)
  rw [List.length_reverse] at hsize
  exact ⟨C, hsize, fun u q hq => hU u q (by simpa [Models] using hq),
    fun v r hr => hV v r (by simpa [Models] using hr)⟩

/-- **Feasible interpolation for canonical `LinearEquationalCalculus` over `ℤ`** with bounded
coefficients (`≤ M₀` on shared variables in `Γ_A` and `≤ M` on `Y`-variables in `ls`). -/
theorem exists_circuit_int {n M₀ M t : ℕ} {Y Z : Type*} [Fintype Y]
    {ΓA : Set (LinearEquation ℤ (Fin n ⊕ Y))} {ΓB : Set (LinearEquation ℤ (Fin n ⊕ Z))}
    {ls : List (LinearEquation ℤ (Fin n ⊕ (Y ⊕ Z)))}
    (h : LineProof (rules ℤ (Fin n ⊕ (Y ⊕ Z)))
      (LinearEquation.relabel (Sum.map id Sum.inl) '' ΓA ∪
        LinearEquation.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hc : LinearEquation.contra ∈ ls)
    (hM₀ : ∀ E ∈ ΓA, ∀ i, |E.coeff (.inl i)| ≤ M₀)
    (hM : ∀ E ∈ ls, ∀ y, |E.coeff (.inr (.inl y))| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * Fintype.card Y + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Boolean.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Boolean.interpretation v 0 = false :=
  exists_circuit_of_comm h hc
    (fun E hE => (LinearEquation.ecomplexity_memRight_int_le E (hM E hE) _ _).trans
      (by exact_mod_cast ht₂))
    (fun E hE => (LinearEquation.ecomplexity_search_int_le E (hM₀ E hE) _ _).trans
      (by exact_mod_cast ht₃))

/-- **Feasible interpolation for canonical `LinearEquationalCalculus` over `ℚ`** with cleared
integer weight (`≤ M₀` on shared variables in `Γ_A` and `≤ M` on `Y`-variables in `ls`). -/
theorem exists_circuit_rat {n M₀ M t : ℕ} {Y Z : Type*} [Fintype Y]
    {ΓA : Set (LinearEquation ℚ (Fin n ⊕ Y))} {ΓB : Set (LinearEquation ℚ (Fin n ⊕ Z))}
    {ls : List (LinearEquation ℚ (Fin n ⊕ (Y ⊕ Z)))}
    (h : LineProof (rules ℚ (Fin n ⊕ (Y ⊕ Z)))
      (LinearEquation.relabel (Sum.map id Sum.inl) '' ΓA ∪
        LinearEquation.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hc : LinearEquation.contra ∈ ls)
    (hM₀ : ∀ E ∈ ΓA, ∃ EZ : LinearEquation ℤ (Fin n ⊕ Y),
      (∀ σ, EZ.Holds σ ↔ E.Holds σ) ∧ ∀ i, |EZ.coeff (.inl i)| ≤ M₀)
    (hM : ∀ E ∈ ls, ∃ EZ : LinearEquation ℤ (Fin n ⊕ (Y ⊕ Z)),
      (∀ σ, EZ.Holds σ ↔ E.Holds σ) ∧ ∀ y, |EZ.coeff (.inr (.inl y))| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * Fintype.card Y + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Boolean.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Boolean.interpretation v 0 = false :=
  exists_circuit_of_comm h hc
    (fun E hE =>
      let ⟨EZ, hiff, hEZ⟩ := hM E hE
      (show ({σ | E.Holds σ} : Set _) = {σ | EZ.Holds σ} from Set.ext fun σ => (hiff σ).symm) ▸
        (LinearEquation.ecomplexity_memRight_int_le EZ hEZ _ _).trans (by exact_mod_cast ht₂))
    (fun E hE =>
      let ⟨EZ, hiff, hEZ⟩ := hM₀ E hE
      (show ({σ | E.Holds σ} : Set _) = {σ | EZ.Holds σ} from Set.ext fun σ => (hiff σ).symm) ▸
        (LinearEquation.ecomplexity_search_int_le EZ hEZ _ _).trans (by exact_mod_cast ht₃))

end LinearEquationalCalculus

end Cslib.Logic.PL
