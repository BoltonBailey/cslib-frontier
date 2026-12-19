/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime.Defs
import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime.Combinators
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direction 2: `LH ⊆ BoundedAltLogTime` via compositional `NNF` compilation

Proves `Cslib.Complexity.LH_subset_BoundedAltLogTime`: every ordered `FO(≤, BIT)` language
(`Cslib.Complexity.LH`) is decided by a finite-state `RandomAccessAltMachine` in `O(log n)` steps
and `O(1)` alternations [BarringtonImmermanStraubing1990], [Immerman1999, Theorem 5.30].

An ordered first-order sentence over `language (wordLanguage Bool)` is converted to negation
normal form (`NNF`) and compiled compositionally into a `RandomAccessAltMachine`. On inputs of
length `n ≥ 2`, the shared `FindMax` prefix discovers `n - 1` on work tape `0` in `O(log n)`
steps; quantifiers guess `L`-bit values `≤ n - 1` via `GuessRun` and `foldCmp`, Boolean
connectives branch in one step, and atomic `=`, `<`, `≤`, `P_b`, and `BIT` are evaluated
deterministically in `O(log n)` steps (with `BIT` using an amortized `O(L)` binary decrement loop).
-/

open FirstOrder Language Structure
open Cslib Cslib.BitString Cslib.Logic.FO.Ordered
open Cslib.Logic.WordMSO (wordLanguage wordStructure)
open scoped BigOperators

namespace Cslib.Complexity

open RandomAccessAltMachine (stepCoins_altCount_extend acceptsWithin_iff_of_halted altStep_le_one)

section FOToMachine

/-! ### Negation-normal-form AST for `FO(≤, BIT)` on binary words -/

private inductive NNFTerm (m : ℕ) where
  | var (i : Fin m)
  | zero
  | one
  | max

private def NNFTerm.ofTerm {m : ℕ} :
    (language (wordLanguage Bool)).Term (Empty ⊕ Fin m) → NNFTerm m
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => .var i
  | .func (.inl f) _ => Empty.elim f
  | .func (.inr .zero) _ => .zero
  | .func (.inr .one) _ => .one
  | .func (.inr .max) _ => .max

private def NNFTerm.eval {n m : ℕ} (env : Fin m → Fin n) : NNFTerm m → ℕ
  | .var i => (env i).val
  | .zero => 0
  | .one => 1
  | .max => n - 1

private theorem NNFTerm.eval_lt {n m : ℕ} (hn : 2 ≤ n) (env : Fin m → Fin n) (t : NNFTerm m) :
    t.eval env < n := by
  cases t with
  | var i => exact (env i).isLt
  | zero | one | max => simp only [NNFTerm.eval]; omega

private theorem NNFTerm.eval_lt_two_pow_size {n m : ℕ} (hn : 2 ≤ n) (env : Fin m → Fin n)
    (t : NNFTerm m) : t.eval env < 2 ^ Nat.size (n - 1) :=
  lt_of_le_of_lt (Nat.le_sub_one_of_lt (t.eval_lt hn env)) (Nat.lt_size_self (n - 1))

private theorem NNFTerm.eval_ofTerm {w : List Bool} (hw : 2 ≤ w.length) {m : ℕ}
    (t : (language (wordLanguage Bool)).Term (Empty ⊕ Fin m)) (v : Fin m → Fin w.length) :
    (NNFTerm.ofTerm t).eval v =
      (@Term.realize _ (ofWord w hw) _ _ (Sum.elim Empty.elim v) t).val := by
  cases t with
  | var x => cases x with | inl e => exact e.elim | inr i => rfl
  | func f _ => cases f with | inl f => exact f.elim | inr f => cases f <;> rfl

private inductive NNFAtom (m : ℕ) where
  | falsum
  | eq (t₁ t₂ : NNFTerm m)
  | lt (t₁ t₂ : NNFTerm m)
  | le (t₁ t₂ : NNFTerm m)
  | bit (t₁ t₂ : NNFTerm m)
  | letter (b : Bool) (t : NNFTerm m)

private def NNFAtom.eval (w : List Bool) (hw : 2 ≤ w.length) {m : ℕ}
    (env : Fin m → Fin w.length) : NNFAtom m → Bool
  | .falsum => false
  | .eq t₁ t₂ => decide (t₁.eval env = t₂.eval env)
  | .lt t₁ t₂ => decide (t₁.eval env < t₂.eval env)
  | .le t₁ t₂ => decide (t₁.eval env ≤ t₂.eval env)
  | .bit t₁ t₂ => (t₁.eval env).testBit (t₂.eval env)
  | .letter b t => decide (w[t.eval env]'(t.eval_lt hw env) = b)

private inductive NNF : ℕ → Type where
  | lit {m : ℕ} (pos : Bool) (a : NNFAtom m) : NNF m
  | and {m : ℕ} (ψ₁ ψ₂ : NNF m) : NNF m
  | or {m : ℕ} (ψ₁ ψ₂ : NNF m) : NNF m
  | ex {m : ℕ} (ψ : NNF (m + 1)) : NNF m
  | all {m : ℕ} (ψ : NNF (m + 1)) : NNF m

private def NNF.maxVars : {m : ℕ} → NNF m → ℕ
  | m, .lit _ _ => m
  | _, .and ψ₁ ψ₂ | _, .or ψ₁ ψ₂ => max ψ₁.maxVars ψ₂.maxVars
  | _, .ex ψ | _, .all ψ => ψ.maxVars

private theorem NNF.le_maxVars : {m : ℕ} → (ψ : NNF m) → m ≤ ψ.maxVars
  | _, .lit _ _ => le_rfl
  | _, .and ψ₁ _ | _, .or ψ₁ _ => le_trans ψ₁.le_maxVars (le_max_left _ _)
  | _, .ex ψ | _, .all ψ => Nat.le_of_succ_le ψ.le_maxVars

private def NNF.ofBoundedFormula :
    {m : ℕ} → Bool → (language (wordLanguage Bool)).BoundedFormula Empty m → NNF m
  | _, pos, .falsum => .lit pos .falsum
  | _, pos, .equal t₁ t₂ => .lit pos (.eq (.ofTerm t₁) (.ofTerm t₂))
  | _, pos, .rel (.inl .lt) ts => .lit pos (.lt (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, pos, .rel (.inl (.letter b)) ts => .lit pos (.letter b (.ofTerm (ts 0)))
  | _, pos, .rel (.inr .le) ts => .lit pos (.le (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, pos, .rel (.inr .bit) ts => .lit pos (.bit (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, true, .imp φ₁ φ₂ => .or (ofBoundedFormula false φ₁) (ofBoundedFormula true φ₂)
  | _, false, .imp φ₁ φ₂ => .and (ofBoundedFormula true φ₁) (ofBoundedFormula false φ₂)
  | _, true, .all ψ => .all (ofBoundedFormula true ψ)
  | _, false, .all ψ => .ex (ofBoundedFormula false ψ)

private def NNF.eval (w : List Bool) (hw : 2 ≤ w.length) :
    {m : ℕ} → NNF m → (Fin m → Fin w.length) → Prop
  | _, .lit pos a, env => (a.eval w hw env == pos) = true
  | _, .and ψ₁ ψ₂, env => ψ₁.eval w hw env ∧ ψ₂.eval w hw env
  | _, .or ψ₁ ψ₂, env => ψ₁.eval w hw env ∨ ψ₂.eval w hw env
  | _, .ex ψ, env => ∃ j : Fin w.length, ψ.eval w hw (Fin.snoc env j)
  | _, .all ψ, env => ∀ j : Fin w.length, ψ.eval w hw (Fin.snoc env j)

private theorem beq_bool_iff {b pos : Bool} {P : Prop} (h : b = true ↔ P) :
    (b == pos) = true ↔ if pos then P else ¬ P := by
  cases pos <;> cases b <;> simp_all

private theorem beq_decide_iff {P Q : Prop} [Decidable P] {pos : Bool} (h : P ↔ Q) :
    (decide P == pos) = true ↔ if pos then Q else ¬ Q :=
  beq_bool_iff (decide_eq_true_iff.trans h)

private theorem NNF.eval_ofBoundedFormula {w : List Bool} (hw : 2 ≤ w.length) :
    ∀ {m : ℕ} (pos : Bool) (φ : (language (wordLanguage Bool)).BoundedFormula Empty m)
      (v : Fin m → Fin w.length),
      (NNF.ofBoundedFormula pos φ).eval w hw v ↔
        if pos then @BoundedFormula.Realize _ (ofWord w hw) _ _ _ φ Empty.elim v
        else ¬ @BoundedFormula.Realize _ (ofWord w hw) _ _ _ φ Empty.elim v := by
  intro m pos φ v
  induction φ generalizing pos with
  | falsum =>
    exact beq_bool_iff (by simp only [NNFAtom.eval, Bool.false_eq_true, BoundedFormula.Realize])
  | equal t₁ t₂ =>
    exact beq_decide_iff (by
      simp only [NNFTerm.eval_ofTerm hw t₁ v, NNFTerm.eval_ofTerm hw t₂ v, Fin.val_inj]
      exact Iff.rfl)
  | rel r ts =>
    let xs {k} (f : Fin k → (language (wordLanguage Bool)).Term (Empty ⊕ Fin _)) :
        Fin k → Fin w.length :=
      fun i => @Term.realize _ (ofWord w hw) _ _ (Sum.elim Empty.elim v) (f i)
    have hval {k} (f : Fin k → (language (wordLanguage Bool)).Term (Empty ⊕ Fin _)) (i : Fin k) :
        (NNFTerm.ofTerm (f i)).eval v = (xs f i).val := NNFTerm.eval_ofTerm hw (f i) v
    cases r with
    | inl r =>
      cases r with
      | lt =>
        exact beq_decide_iff
          ((by rw [hval ts 0, hval ts 1, ← Fin.lt_def] : _ ↔ xs ts 0 < xs ts 1).trans
            (wordStructure.relMap_ltSymb w (xs ts)).symm)
      | letter b =>
        exact beq_decide_iff ((by simp only [hval ts 0, Fin.getElem_fin] : _ ↔ _).trans
          (wordStructure.relMap_letterSymb w b (xs ts)).symm)
    | inr r =>
      cases r with
      | le => exact beq_decide_iff (by simp only [hval ts 0, hval ts 1, ← Fin.le_def]; rfl)
      | bit => exact beq_bool_iff (by simp only [NNFAtom.eval, hval ts 0, hval ts 1]; rfl)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    cases pos <;>
      simp only [NNF.ofBoundedFormula, NNF.eval, ih₁, ih₂, Bool.false_eq_true, ↓reduceIte,
        BoundedFormula.Realize] <;> [exact not_imp.symm; exact imp_iff_not_or.symm]
  | all ψ ih =>
    cases pos
    · simp only [NNF.ofBoundedFormula, NNF.eval, Bool.false_eq_true, ↓reduceIte,
        BoundedFormula.Realize, not_forall]
      exact exists_congr fun j => by
        have h := ih false (Fin.snoc v j)
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact h
    · simp only [NNF.ofBoundedFormula, NNF.eval, ↓reduceIte, BoundedFormula.Realize]
      exact forall_congr' fun j => by
        have h := ih true (Fin.snoc v j)
        simp only [↓reduceIte] at h
        exact h

/-! ### Amortized binary decrement (`tz` and `sum_tz_le`) -/

/-- Trailing zero count of a positive natural number (`0` for `0`). -/
private def tz : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + tz ((n + 1) / 2) else 0

private theorem two_pow_dvd_iff_le_tz {c r : ℕ} (hc : 0 < c) : 2 ^ r ∣ c ↔ r ≤ tz c := by
  induction c using Nat.strong_induction_on generalizing r with
  | _ c ih =>
    cases c with
    | zero => omega
    | succ c =>
      cases r with
      | zero => simp only [pow_zero, one_dvd, Nat.zero_le]
      | succ r =>
        unfold tz
        split_ifs with heven
        · have hdiv : 2 ^ (r + 1) ∣ c + 1 ↔ 2 ^ r ∣ (c + 1) / 2 := by
            rw [pow_succ', Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mod_eq_zero heven), Nat.mul_comm]
          rw [hdiv, ih ((c + 1) / 2) (by omega) (by omega)]; omega
        · refine ⟨fun hdvd => ?_, fun _ => by omega⟩
          have : 2 ∣ c + 1 := dvd_trans (by rw [pow_succ']; exact dvd_mul_right 2 _) hdvd
          omega

private theorem tz_testBit_lt {c j : ℕ} (hc : 0 < c) (hj : j < tz c) : c.testBit j = false := by
  obtain ⟨k, hk⟩ := (two_pow_dvd_iff_le_tz hc).mpr hj
  rw [Nat.testBit_eq_decide_div_mod_eq, hk, pow_succ, mul_assoc,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos j), Nat.mul_mod_right]; rfl

private theorem tz_testBit_self {c : ℕ} (hc : 0 < c) : c.testBit (tz c) = true := by
  obtain ⟨k, hk⟩ := (two_pow_dvd_iff_le_tz hc).mpr le_rfl
  have hodd : k % 2 = 1 := by
    by_contra h
    obtain ⟨m, rfl⟩ : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have hle := (two_pow_dvd_iff_le_tz hc).mp ⟨m, by
      rw [hk, pow_succ]
      ring⟩
    omega
  have hdiv : c / 2 ^ tz c = k := by
    conv_lhs =>
      arg 1
      rw [hk]
    exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)
  simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv, hodd, decide_true]

private theorem tz_lt_of_lt_two_pow {c L : ℕ} (hc : 0 < c) (hL : c < 2 ^ L) : tz c < L := by
  by_contra hge
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : L ≤ tz c)
  have := Nat.ge_two_pow_of_testBit (tz_testBit_self hc)
  omega

private theorem pred_testBit_eq {c j : ℕ} (hc : 0 < c) :
    (c - 1).testBit j =
      if j < tz c then true else if j = tz c then false else c.testBit j := by
  induction c using Nat.strong_induction_on generalizing j with
  | _ c ih =>
    cases c with
    | zero => omega
    | succ c =>
      have htz : tz (c + 1) = if (c + 1) % 2 = 0 then 1 + tz ((c + 1) / 2) else 0 := by rw [tz]
      by_cases heven : (c + 1) % 2 = 0 <;> simp only [htz, heven, ↓reduceIte] <;> cases j with
      | zero =>
        first
        | (simp only [Nat.add_sub_cancel, Nat.testBit_zero, show c % 2 = 1 by omega,
            show 0 < 1 + tz ((c + 1) / 2) by omega, ↓reduceIte]; rfl)
        | (simp only [Nat.add_sub_cancel, Nat.testBit_zero, Nat.not_lt_zero, ↓reduceIte,
            show c % 2 = 0 by omega]; rfl)
      | succ j =>
        first
        | (simp only [Nat.add_sub_cancel, Nat.testBit_succ, show c / 2 = (c + 1) / 2 - 1 by omega,
            show j + 1 < 1 + tz ((c + 1) / 2) ↔ j < tz ((c + 1) / 2) by omega,
            show j + 1 = 1 + tz ((c + 1) / 2) ↔ j = tz ((c + 1) / 2) by omega]
           exact ih ((c + 1) / 2) (by omega) (by omega))
        | simp only [Nat.add_sub_cancel, Nat.testBit_succ, show c / 2 = (c + 1) / 2 by omega,
            Nat.not_lt_zero, Nat.succ_ne_zero, ↓reduceIte]

private theorem card_filter_dvd_sub_le {v k d : ℕ} (hd : 0 < d) (hk : k ≤ v) :
    ((Finset.range k).filter (fun t => d ∣ v - t)).card ≤ k / d + 1 := by
  have hcard : ((Finset.range k).filter (fun t => d ∣ v - t)).card ≤
      (Finset.Ioc ((v - k) / d) (v / d)).card :=
    Finset.card_le_card_of_injOn (fun t => (v - t) / d)
      (fun t ht => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
        refine Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨Nat.lt_of_mul_lt_mul_left (a := d) ?_,
          Nat.div_le_div_right (Nat.sub_le _ _)⟩)
        rw [Nat.mul_div_cancel' ht.2]
        have := Nat.mul_div_le (v - k) d
        omega)
      (fun t₁ ht₁ t₂ ht₂ heq => by
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
        have : v - t₁ = v - t₂ := by
          rw [← Nat.mul_div_cancel' ht₁.2, ← Nat.mul_div_cancel' ht₂.2, heq]
        omega)
  rw [Nat.card_Ioc] at hcard
  have hmul : d * (v / d) < d * ((v - k) / d + k / d + 2) := by
    have h1 := Nat.div_add_mod (v - k) d
    have h2 := Nat.div_add_mod k d
    have h3 := Nat.div_add_mod v d
    have hm1 := Nat.mod_lt (v - k) hd
    have hm2 := Nat.mod_lt k hd
    have hm3 := Nat.mod_lt v hd
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_two]
    omega
  have hdiv : v / d < (v - k) / d + k / d + 2 := Nat.lt_of_mul_lt_mul_left hmul
  exact hcard.trans (Nat.sub_le_of_le_add (by omega))

/-- Amortized binary-decrement bound: decrementing `v < 2 ^ L` up to `k ≤ v` times incurs total
trailing-zero scan length at most `k + L`. -/
private theorem sum_tz_le {v L k : ℕ} (hv : v < 2 ^ L) (hk : k ≤ v) :
    ∑ t ∈ Finset.range k, tz (v - t) ≤ k + L := by
  have htz_sum (t : ℕ) (ht : t < k) :
      tz (v - t) = ∑ r ∈ Finset.range L, if 2 ^ (r + 1) ∣ v - t then 1 else 0 := by
    have hpos : 0 < v - t := by omega
    have hltL := tz_lt_of_lt_two_pow hpos (lt_of_le_of_lt (Nat.sub_le _ _) hv)
    have heq : (Finset.range L).filter (fun r => 2 ^ (r + 1) ∣ v - t) =
        Finset.range (tz (v - t)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, two_pow_dvd_iff_le_tz hpos]; omega
    rw [← Finset.sum_filter, heq, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  calc ∑ t ∈ Finset.range k, tz (v - t)
      = ∑ r ∈ Finset.range L, ∑ t ∈ Finset.range k, if 2 ^ (r + 1) ∣ v - t then 1 else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t ht => htz_sum t (Finset.mem_range.mp ht)
    _ ≤ ∑ r ∈ Finset.range L, (k / 2 ^ (r + 1) + 1) := Finset.sum_le_sum fun r _ => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        exact card_filter_dvd_sub_le (Nat.two_pow_pos _) hk
    _ ≤ k + L := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        have hgeom := Nat.sum_range_le_of_pow_mul_le (b := 2) (c := k) (n := L) (d := 1)
          (f := fun r => k / 2 ^ (r + 1)) (by decide) fun r _ => Nat.mul_div_le k _
        omega

/-! ### Compositional `RandomAccessAltMachine` compiler for `NNF` -/

/-- Standard machine-state tape invariant before entering an `NNF m` sub-machine. -/
private structure ValidEnvCfg {State : Type} (K m L n : ℕ) (env : Fin m → Fin n)
    (cfg : RandomAccessAltCfg (K + 2) State) : Prop where
  indexPos_zero : cfg.indexPos = 0
  indexTape_none : ∀ z, cfg.indexTape z = none
  t0_pos : cfg.workTapePos ⟨0, by omega⟩ = 0
  t0_tape : ∀ z, cfg.workTapes ⟨0, by omega⟩ z = tapeBits L (n - 1) z
  var_tape : ∀ r : Fin m, ∃ hr : r.val + 1 < K + 2,
    cfg.workTapePos ⟨r.val + 1, hr⟩ = 0 ∧
    ∀ z, cfg.workTapes ⟨r.val + 1, hr⟩ z = tapeBits L (env r).val z
  rest_blank : ∀ j : Fin (K + 2), m + 1 ≤ j.val →
    cfg.workTapePos j = 0 ∧ ∀ z, cfg.workTapes j z = none

private theorem ValidEnvCfg.workTapePos_zero {State : Type} {K m L n : ℕ} {env : Fin m → Fin n}
    {cfg : RandomAccessAltCfg (K + 2) State} (hvalid : ValidEnvCfg K m L n env cfg)
    (j : Fin (K + 2)) : cfg.workTapePos j = 0 := by
  by_cases hj0 : j.val = 0
  · exact (Fin.ext hj0 : j = ⟨0, by omega⟩) ▸ hvalid.t0_pos
  · by_cases hjm : j.val ≤ m
    · obtain ⟨hr, hp, _⟩ := hvalid.var_tape ⟨j.val - 1, by omega⟩
      exact (Fin.ext (by dsimp only; omega) : j = ⟨(j.val - 1) + 1, hr⟩) ▸ hp
    · exact (hvalid.rest_blank j (by omega)).1

private theorem ValidEnvCfg.t0_at {State : Type} {K m L n i : ℕ} {env : Fin m → Fin n}
    {cfg : RandomAccessAltCfg (K + 2) State} (h : ValidEnvCfg K m L n env cfg) (hi : i < L) :
    cfg.workTapes ⟨0, by omega⟩ (i : ℤ) = some ((n - 1).testBit i) := by
  rw [h.t0_tape i, tapeBits_at hi]

private theorem ValidEnvCfg.t0_none {State : Type} {K m L n : ℕ} {z : ℤ} {env : Fin m → Fin n}
    {cfg : RandomAccessAltCfg (K + 2) State} (h : ValidEnvCfg K m L n env cfg)
    (hz : ¬ (0 ≤ z ∧ z < L)) : cfg.workTapes ⟨0, by omega⟩ z = none := by
  rw [h.t0_tape z, tapeBits_none hz]

/-- Correctness, halting, and alternation specification for a compiled `NNF m` machine. -/
private def CompiledNNFSpec {K m : ℕ} {State : Type} (M : RandomAccessAltMachine (K + 2) State)
    (cL c0 alt : ℕ) (ψ : NNF m) : Prop :=
  ∀ (w : List Bool) (hw : 2 ≤ w.length) (env : Fin m → Fin w.length)
      (cfg : RandomAccessAltCfg (K + 2) State),
      let L := Nat.size (w.length - 1)
      cfg.state = M.q₀ →
      ValidEnvCfg K m L w.length env cfg →
      (∀ coins : List Bool, coins.length = cL * L + c0 →
        M.IsHalted (M.stepCoins w coins cfg).state ∧ M.altCount w coins cfg ≤ alt) ∧
      (M.AcceptsWithin w (cL * L + c0) cfg ↔ ψ.eval w hw env)

/-- Bundled compiled `RandomAccessAltMachine` for an `NNF m` formula. -/
private structure CompiledNNF (K m : ℕ) (ψ : NNF m) where
  State : Type
  fin : Finite State
  M : RandomAccessAltMachine (K + 2) State
  cL : ℕ
  c0 : ℕ
  alt : ℕ
  spec : CompiledNNFSpec M cL c0 alt ψ

/-- Reusable Layer-A lift of a compiled sub-machine `C` into a larger machine `M` along `f`. -/
private theorem CompiledNNF.embed_spec {K m : ℕ} {ψ : NNF m} {S : Type}
    (C : CompiledNNF K m ψ) (M : RandomAccessAltMachine (K + 2) S) (f : C.State → S)
    (hkind : ∀ q, M.kind (f q) = C.M.kind q)
    (htr : ∀ q ib is ws b, M.tr (f q) ib is ws b = (C.M.tr q ib is ws b).mapState f)
    {w : List Bool} (hw : 2 ≤ w.length) {env : Fin m → Fin w.length}
    {c' : RandomAccessAltCfg (K + 2) C.State} (hst' : c'.state = C.M.q₀)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env c')
    {T : ℕ} (hT : C.cL * Nat.size (w.length - 1) + C.c0 ≤ T) :
    (∀ bs : List Bool, bs.length = T →
      M.IsHalted (M.stepCoins w bs (c'.mapState f)).state ∧
      M.altCount w bs (c'.mapState f) ≤ C.alt) ∧
    (M.AcceptsWithin w T (c'.mapState f) ↔ ψ.eval w hw env) := by
  have hem := C.M.embed_sim M f hkind htr w
  obtain ⟨hruns, hacc⟩ := C.spec w hw env c' hst' hvalid
  refine ⟨fun bs hbs => ?_, ?_⟩
  · rw [hem.2.1 bs c', hem.2.2.1 bs c']
    obtain ⟨hh, ha⟩ := stepCoins_altCount_extend C.M w hT hruns bs hbs
    exact ⟨by simpa only [RandomAccessAltMachine.IsHalted, RandomAccessAltCfg.mapState, hkind]
      using hh, ha⟩
  · rw [hem.2.2.2, acceptsWithin_iff_of_halted C.M w hT fun bs hbs => (hruns bs hbs).1, hacc]

private theorem workTapes_update_ite {k : ℕ} (t : Fin k) (f : ℤ → Option Bool)
    (base : Fin k → ℤ → Option Bool) (pos : Fin k → ℤ) (v : Option Bool) :
    (fun j : Fin k => Function.update (if j = t then f else base j) (pos j)
      (Function.update (fun i => (if i = t then f else base i) (pos i)) t v j)) =
      fun j => if j = t then Function.update f (pos t) v else base j := funext fun j => by
  by_cases hj : j = t
  · subst hj
    simp only [Function.update_self, ↓reduceIte]
  · simp only [Function.update_of_ne hj, hj, ↓reduceIte, Function.update_eq_self]

/-- Read bit `i` of term `t : NNFTerm m` from `atZero : Bool` and work tape symbols `ws`. -/
private def readTermBit {K m : ℕ} (atZero : Bool) (ws : Fin (K + 2) → Option Bool) :
    NNFTerm m → Bool
  | .zero => false
  | .one => atZero
  | .max => (ws ⟨0, by omega⟩).getD false
  | .var r => if h : r.val + 1 < K + 2 then (ws ⟨r.val + 1, h⟩).getD false else false

private theorem readTermBit_of_validEnvCfg_on {K m L n : ℕ} {State : Type}
    {env : Fin m → Fin n}
    {cfg : RandomAccessAltCfg (K + 2) State} (hvalid : ValidEnvCfg K m L n env cfg)
    {i : ℕ} (hi : i < L) {ws : Fin (K + 2) → Option Bool}
    (hagree : ∀ j : Fin (K + 2), j.val ≤ m → ws j = cfg.workTapes j (i : ℤ)) (t : NNFTerm m) :
    readTermBit (decide (i = 0)) ws t = (t.eval env).testBit i := by
  cases t with
  | zero => simp only [readTermBit, NNFTerm.eval, Nat.zero_testBit]
  | one =>
    cases i with
    | zero => simp only [readTermBit, NNFTerm.eval, decide_true]; rfl
    | succ i =>
      simp only [readTermBit, NNFTerm.eval, Nat.succ_ne_zero, decide_false, Nat.testBit_succ,
        Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
  | max =>
    simp only [readTermBit, NNFTerm.eval, hagree ⟨0, by omega⟩ (Nat.zero_le m), hvalid.t0_at hi,
      Option.getD_some]
  | var r =>
    obtain ⟨hr, _, ht⟩ := hvalid.var_tape r
    simp only [readTermBit, hr, ↓reduceDIte, hagree ⟨r.val + 1, hr⟩ (Nat.succ_le_of_lt r.isLt),
      ht i, tapeBits_at hi, Option.getD_some, NNFTerm.eval]

/-! #### Binary connectives (`and` / `or`) -/

private abbrev binMachine {K m : ℕ} {ψ₁ ψ₂ : NNF m} (isUniv : Bool)
    (C₁ : CompiledNNF K m ψ₁) (C₂ : CompiledNNF K m ψ₂) :
    RandomAccessAltMachine (K + 2) (Unit ⊕ (C₁.State ⊕ C₂.State)) :=
  { q₀ := .inl ()
    kind
      | .inl () => if isUniv then .universal else .existential
      | .inr (.inl q) => C₁.M.kind q
      | .inr (.inr q) => C₂.M.kind q
    tr q ib is ws b := match q with
      | .inl () => .stay (if b then .inr (.inr C₂.M.q₀) else .inr (.inl C₁.M.q₀)) is ws
      | .inr (.inl q₁) => (C₁.M.tr q₁ ib is ws b).mapState (fun s => .inr (.inl s))
      | .inr (.inr q₂) => (C₂.M.tr q₂ ib is ws b).mapState (fun s => .inr (.inr s)) }

private theorem ValidEnvCfg.restate {K m L n : ℕ} {S S' : Type} {env : Fin m → Fin n}
    {cfg : RandomAccessAltCfg (K + 2) S} (h : ValidEnvCfg K m L n env cfg) (q' : S') (st' : ℕ) :
    ValidEnvCfg K m L n env { cfg.mapState (fun _ => q') with steps := st' } :=
  ⟨h.indexPos_zero, h.indexTape_none, h.t0_pos, h.t0_tape, h.var_tape, h.rest_blank⟩

private theorem compileBin_spec {K m : ℕ} {ψ₁ ψ₂ : NNF m} (isUniv : Bool)
    (C₁ : CompiledNNF K m ψ₁) (C₂ : CompiledNNF K m ψ₂) :
    CompiledNNFSpec (binMachine isUniv C₁ C₂) (max C₁.cL C₂.cL) (max C₁.c0 C₂.c0 + 1)
      (max C₁.alt C₂.alt + 1) (if isUniv then .and ψ₁ ψ₂ else .or ψ₁ ψ₂) := by
  intro w hw env cfg L hst hvalid
  set M := binMachine isUniv C₁ C₂
  let cfg1 := { cfg.mapState (fun _ => C₁.M.q₀) with steps := cfg.steps + 1 }
  let cfg2 := { cfg.mapState (fun _ => C₂.M.q₀) with steps := cfg.steps + 1 }
  have hnext_b (b : Bool) : M.next w b cfg =
      if b then cfg2.mapState (fun q => .inr (.inr q))
      else cfg1.mapState (fun q => .inr (.inl q)) := by
    rw [M.next_stay w b (q' := if b then .inr (.inr C₂.M.q₀) else .inr (.inl C₁.M.q₀))
      (M.isLive_of_mode (isUniv := isUniv) (by rw [hst])) (by rw [hst])]
    cases b <;> rfl
  obtain ⟨hbr1, hacc1⟩ := C₁.embed_spec M (fun q => .inr (.inl q)) (fun _ => rfl)
    (fun _ _ _ _ _ => rfl) hw (c' := cfg1) rfl (hvalid.restate C₁.M.q₀ (cfg.steps + 1))
    (Nat.add_le_add (Nat.mul_le_mul_right L (le_max_left _ _)) (le_max_left _ _))
  obtain ⟨hbr2, hacc2⟩ := C₂.embed_spec M (fun q => .inr (.inr q)) (fun _ => rfl)
    (fun _ _ _ _ _ => rfl) hw (c' := cfg2) rfl (hvalid.restate C₂.M.q₀ (cfg.steps + 1))
    (Nat.add_le_add (Nat.mul_le_mul_right L (le_max_right _ _)) (le_max_right _ _))
  constructor
  · intro coins hlen
    rcases coins with _ | ⟨b, bs⟩
    · simp only [List.length_nil] at hlen; omega
    · have hbs : bs.length = max C₁.cL C₂.cL * L + max C₁.c0 C₂.c0 := by
        simp only [List.length_cons] at hlen; omega
      simp only [RandomAccessAltMachine.stepCoins_cons, RandomAccessAltMachine.altCount_cons,
        hnext_b]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨(hbr1 bs hbs).1,
          (Nat.add_le_add (altStep_le_one M _ _) (hbr1 bs hbs).2).trans (by omega)⟩
      · exact ⟨(hbr2 bs hbs).1,
          (Nat.add_le_add (altStep_le_one M _ _) (hbr2 bs hbs).2).trans (by omega)⟩
  · rw [← Nat.add_assoc, RandomAccessAltMachine.AcceptsWithin, hst,
      show M.kind (.inl ()) = (if isUniv then .universal else .existential) from rfl]
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte, NNF.eval]
    · exact ⟨fun ⟨b, hb⟩ => (by
          rw [hnext_b b] at hb
          cases b <;> [exact Or.inl (hacc1.mp hb); exact Or.inr (hacc2.mp hb)]),
        fun h => h.elim (fun h1 => ⟨false, by rw [hnext_b false]; exact hacc1.mpr h1⟩)
          (fun h2 => ⟨true, by rw [hnext_b true]; exact hacc2.mpr h2⟩)⟩
    · exact ⟨fun hall => ⟨hacc1.mp (by have h := hall false; rwa [hnext_b false] at h),
          hacc2.mp (by have h := hall true; rwa [hnext_b true] at h)⟩,
        fun h b => by rw [hnext_b b]; cases b <;> [exact hacc1.mpr h.1; exact hacc2.mpr h.2]⟩

private def compileBin {K m : ℕ} {ψ₁ ψ₂ : NNF m} (isUniv : Bool)
    (C₁ : CompiledNNF K m ψ₁) (C₂ : CompiledNNF K m ψ₂) :
    CompiledNNF K m (if isUniv then .and ψ₁ ψ₂ else .or ψ₁ ψ₂) where
  State := Unit ⊕ (C₁.State ⊕ C₂.State); fin := letI := C₁.fin; letI := C₂.fin; inferInstance
  M := binMachine isUniv C₁ C₂; cL := max C₁.cL C₂.cL; c0 := max C₁.c0 C₂.c0 + 1
  alt := max C₁.alt C₂.alt + 1; spec := compileBin_spec isUniv C₁ C₂

/-! #### Quantifiers (`ex` / `all`) -/

private inductive QuantState where | guess (cmp : Ordering) | rewind | acc | rej
  deriving DecidableEq

private instance : Finite QuantState :=
  Finite.of_injective (fun q : QuantState => match q with
    | .guess c => (Sum.inl (some c) : Option Ordering ⊕ Bool)
    | .rewind => .inl none | .acc => .inr true | .rej => .inr false)
    fun x y h => by cases x <;> cases y <;> simp_all

section Quant

variable {K m : ℕ} {ψ : NNF (m + 1)}

private abbrev quantMachine (isUniv : Bool) (C : CompiledNNF K (m + 1) ψ)
    (t0 tm : Fin (K + 2)) : RandomAccessAltMachine (K + 2) (QuantState ⊕ C.State) :=
  { q₀ := .inl (.guess .eq)
    kind
      | .inl (.guess _) | .inl .rewind => if isUniv then .universal else .existential
      | .inl .acc => .accept
      | .inl .rej => .reject
      | .inr q => C.M.kind q
    tr q ib is ws b :=
      let mv q' ww d : RandomAccessAltAction (K + 2) (QuantState ⊕ C.State) :=
        { nextState := q', indexWrite := is, indexDir := 0, workWrite := ww,
          workDir := fun j => if j = t0 ∨ j = tm then d else 0 }
      match q with
      | .inl (.guess cmp) =>
        match ws t0 with
        | some mb => mv (.inl (.guess (updateCmp cmp b mb))) (Function.update ws tm (some b)) 1
        | none =>
          if cmp = .gt then .stay (if isUniv then .inl .acc else .inl .rej) is ws
          else mv (.inl .rewind) ws (-1)
      | .inl .rewind =>
        match ws t0 with
        | some _ => mv (.inl .rewind) ws (-1)
        | none => mv (.inr C.M.q₀) ws 1
      | .inl .acc => .stay (.inl .acc) is ws
      | .inl .rej => .stay (.inl .rej) is ws
      | .inr q' => (C.M.tr q' ib is ws b).mapState Sum.inr }

private def quantCfg {S : Type} (cfg : RandomAccessAltCfg (K + 2) S)
    (t0 tm : Fin (K + 2)) (q : S) (wlen val : ℕ) (p : ℤ) (st : ℕ) :
    RandomAccessAltCfg (K + 2) S :=
  { state := q, indexTape := cfg.indexTape, indexPos := 0
    workTapes := fun j => if j = tm then tapeBits wlen val else cfg.workTapes j
    workTapePos := fun j => if j = t0 ∨ j = tm then p else cfg.workTapePos j, steps := st }

private theorem compileQuant_guess_step (isUniv : Bool) (C : CompiledNNF K (m + 1) ψ)
    {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (i : ℕ) (hi : i < Nat.size (w.length - 1)) (val : ℕ) (hval_lt : val < 2 ^ i) (b : Bool)
    (st : ℕ) :
    (quantMachine isUniv C ⟨0, by omega⟩ tm).next w b
        (quantCfg cfg ⟨0, by omega⟩ tm (.inl (.guess (foldCmp val (w.length - 1) i))) i val
          (i : ℤ) st) =
      quantCfg cfg ⟨0, by omega⟩ tm
        (.inl (.guess (foldCmp (val + b.toNat * 2 ^ i) (w.length - 1) (i + 1))))
        (i + 1) (val + b.toNat * 2 ^ i) ((i + 1 : ℕ) : ℤ) (st + 1) := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  have hbit : (val + b.toNat * 2 ^ i).testBit i = b := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
      Nat.div_eq_of_lt hval_lt, zero_add]
    cases b <;> decide
  have hmod : (val + b.toNat * 2 ^ i) % 2 ^ i = val % 2 ^ i := by
    rw [Nat.mul_comm, Nat.add_mul_mod_self_left]
  have hfold : foldCmp (val + b.toNat * 2 ^ i) (w.length - 1) (i + 1) =
      updateCmp (foldCmp val (w.length - 1) i) b ((w.length - 1).testBit i) := by
    rw [foldCmp_succ, foldCmp_eq_compare, foldCmp_eq_compare, hmod, ← foldCmp_eq_compare, hbit]
  rw [hfold, (quantMachine isUniv C t0 tm).next_of_live w b
    ((quantMachine isUniv C t0 tm).isLive_of_mode (isUniv := isUniv) _root_.rfl)]
  have hwt0 : (if t0 = tm then tapeBits i val else cfg.workTapes t0)
      (if t0 = t0 ∨ t0 = tm then (i : ℤ) else cfg.workTapePos t0) =
      some ((w.length - 1).testBit i) := by
    simp only [ht0_ne_tm, ↓reduceIte, true_or, t0, hvalid.t0_at hi]
  dsimp only [quantMachine, quantCfg]
  rw [hwt0]
  dsimp only
  refine RandomAccessAltCfg.ext rfl (Function.update_eq_self _ _)
    (by simp only [SignType.coe_zero, add_zero]) ?_
    (workPos_shift_pred (fun j => j = t0 ∨ j = tm) (i : ℤ) ((i + 1 : ℕ) : ℤ) cfg.workTapePos 1
      (by simp only [SignType.coe_one, Nat.cast_add, Nat.cast_one])) rfl
  rw [workTapes_update_ite]
  funext j
  dsimp only
  by_cases hj : j = tm
  · subst hj
    simp only [or_true, ↓reduceIte]
    conv_lhs => rw [← hbit, tapeBits_eq_of_mod_eq hmod.symm, tapeBits_update_bit]
  · simp only [hj, ↓reduceIte]

private theorem compileQuant_rewind_det (isUniv : Bool) (C : CompiledNNF K (m + 1) ψ)
    {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (val st : ℕ) :
    DetRun isUniv (quantMachine isUniv C ⟨0, by omega⟩ tm) w (Nat.size (w.length - 1) + 1)
      (quantCfg cfg ⟨0, by omega⟩ tm (.inl .rewind) (Nat.size (w.length - 1)) val
        ((Nat.size (w.length - 1) : ℤ) - 1) st)
      ((quantCfg (cfg.mapState fun _ => C.M.q₀) ⟨0, by omega⟩ tm C.M.q₀
        (Nat.size (w.length - 1)) val 0 (st + Nat.size (w.length - 1) + 1)).mapState Sum.inr) := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set L := Nat.size (w.length - 1)
  set M := quantMachine isUniv C t0 tm
  have hlive : M.kind (.inl .rewind) = .existential ∨ M.kind (.inl .rewind) = .universal :=
    M.isLive_of_mode (isUniv := isUniv) _root_.rfl
  have hloop := DetRun.iterate_down_one isUniv M w
    (fun k' => quantCfg cfg t0 tm (.inl .rewind) L val ((k' : ℤ) - 1) (st + (L - k'))) L
    (fun _ _ => _root_.rfl) fun k' hk' b => by
      rw [show (((k' + 1 : ℕ) : ℤ) - 1) = (k' : ℤ) by
            simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right],
        M.next_move w b (q' := .inl .rewind) (dI := 0)
          (dW := fun j => if j = t0 ∨ j = tm then -1 else 0) hlive
          (by simp only [M, quantCfg, ht0_ne_tm, ↓reduceIte, true_or, t0, hvalid.t0_at hk'])]
      exact RandomAccessAltCfg.ext rfl rfl (by simp only [quantCfg, SignType.coe_zero, add_zero])
        rfl (workPos_shift_pred (fun j => j = t0 ∨ j = tm) (k' : ℤ) ((k' : ℤ) - 1) cfg.workTapePos
          (-1) (by simp only [SignType.coe_neg_one, sub_eq_add_neg]))
        (by dsimp only [quantCfg]; omega)
  simp only [Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero] at hloop
  refine hloop.trans (DetRun.single isUniv M w _root_.rfl fun b => ?_) _root_.rfl
  rw [M.next_move w b (q' := .inr C.M.q₀) (dI := 0)
    (dW := fun j => if j = t0 ∨ j = tm then 1 else 0) hlive
    (by simp only [M, quantCfg, ht0_ne_tm, ↓reduceIte, true_or, t0,
          hvalid.t0_none (z := -1) (by omega)])]
  exact RandomAccessAltCfg.ext rfl rfl
    (by simp only [quantCfg, RandomAccessAltCfg.mapState, SignType.coe_zero, add_zero]) rfl
    (workPos_shift_pred (fun j => j = t0 ∨ j = tm) (-1) 0 cfg.workTapePos 1
      (by simp only [SignType.coe_one, neg_add_cancel])) rfl

private theorem compileQuant_valid_exit (hm : m < K) (C : CompiledNNF K (m + 1) ψ)
    {L n : ℕ} {env : Fin m → Fin n} {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)}
    (hvalid : ValidEnvCfg K m L n env cfg) {v : ℕ} (hv : v < n) (st : ℕ) :
    ValidEnvCfg K (m + 1) L n (Fin.snoc env ⟨v, hv⟩)
      (quantCfg (cfg.mapState fun _ => C.M.q₀) ⟨0, by omega⟩ ⟨m + 1, by omega⟩
        C.M.q₀ L v 0 st) := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩; set tm : Fin (K + 2) := ⟨m + 1, by omega⟩
  have ht0_ne_tm : t0 ≠ tm := Fin.ne_of_val_ne (Nat.zero_ne_add_one m)
  refine ⟨rfl, hvalid.indexTape_none, by simp only [quantCfg, t0, true_or, ↓reduceIte],
    fun z => by
      simpa only [quantCfg, RandomAccessAltCfg.mapState,
        show (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm from ht0_ne_tm, ↓reduceIte] using hvalid.t0_tape z,
    fun r => Fin.lastCases
      ⟨by simp only [Fin.val_last]; omega,
        by simp only [quantCfg, Fin.val_last, tm, or_true, ↓reduceIte],
        fun z => by simp only [quantCfg, Fin.val_last, tm, ↓reduceIte, Fin.snoc_last]⟩
      (fun r => by
        obtain ⟨hr, hp, ht⟩ := hvalid.var_tape r
        have hne0 : (⟨r.val + 1, hr⟩ : Fin (K + 2)) ≠ t0 := Fin.ne_of_val_ne (Nat.succ_ne_zero _)
        have hnem : (⟨r.val + 1, hr⟩ : Fin (K + 2)) ≠ tm :=
          Fin.ne_of_val_ne (by dsimp only [tm]; omega)
        exact ⟨hr, by simp only [quantCfg, RandomAccessAltCfg.mapState, Fin.val_castSucc, hne0,
            hnem, or_self, ↓reduceIte, hp],
          fun z => by simp only [quantCfg, RandomAccessAltCfg.mapState, Fin.val_castSucc, hnem,
            ↓reduceIte, ht z, Fin.snoc_castSucc]⟩) r,
    fun j hj => by
      have hne0 : j ≠ t0 := Fin.ne_of_val_ne (by dsimp only [t0]; omega)
      have hnem : j ≠ tm := Fin.ne_of_val_ne (by dsimp only [tm]; omega)
      exact ⟨by simpa only [quantCfg, RandomAccessAltCfg.mapState, hne0, hnem, or_self,
            ↓reduceIte] using (hvalid.rest_blank j (by omega)).1,
        fun z => by simpa only [quantCfg, RandomAccessAltCfg.mapState, hnem, ↓reduceIte] using
            (hvalid.rest_blank j (by omega)).2 z⟩⟩

private theorem compileQuant_post (isUniv : Bool) (hm : m < K) (C : CompiledNNF K (m + 1) ψ)
    {w : List Bool} (hw : 2 ≤ w.length) {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)}
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    {v : ℕ} (hv2 : v < 2 ^ Nat.size (w.length - 1)) :
    let t0 : Fin (K + 2) := ⟨0, by omega⟩
    let tm : Fin (K + 2) := ⟨m + 1, by omega⟩
    let L := Nat.size (w.length - 1)
    let M := quantMachine isUniv C t0 tm
    let rem := 1 + (L + 1) + (C.cL * L + C.c0)
    let startCfg := quantCfg cfg t0 tm (.inl (.guess (foldCmp v (w.length - 1) L))) L v (L : ℤ)
      (cfg.steps + L)
    (∀ coins : List Bool, coins.length = rem →
      M.IsHalted (M.stepCoins w coins startCfg).state ∧ M.altCount w coins startCfg ≤ C.alt + 1) ∧
    (M.AcceptsWithin w rem startCfg ↔
      if hv : v < w.length then ψ.eval w hw (Fin.snoc env ⟨v, hv⟩) else isUniv = true) := by
  intro t0 tm L M rem startCfg
  let qc q p st := quantCfg cfg t0 tm q L v p st
  have ht0_ne_tm : t0 ≠ tm := Fin.ne_of_val_ne (Nat.zero_ne_add_one m)
  have hcmp : foldCmp v (w.length - 1) L = Ord.compare v (w.length - 1) := by
    rw [foldCmp_eq_compare, Nat.mod_eq_of_lt hv2,
      Nat.mod_eq_of_lt (Nat.lt_size_self (w.length - 1))]
  have hwt0L : (if t0 = tm then tapeBits L v else cfg.workTapes t0)
      (if t0 = t0 ∨ t0 = tm then (L : ℤ) else cfg.workTapePos t0) = none := by
    simp only [ht0_ne_tm, ↓reduceIte, true_or, t0, hvalid.t0_none (z := L) (by omega)]
  by_cases hv : v < w.length
  · simp only [hv, ↓reduceDIte]
    have hne_gt : foldCmp v (w.length - 1) L ≠ .gt := by
      rw [hcmp]
      simp only [Ord.compare, compareOfLessAndEq]
      split_ifs <;> first | decide | omega
    have hchk : DetRun isUniv M w 1 startCfg
        (qc (.inl .rewind) ((L : ℤ) - 1) (cfg.steps + L + 1)) :=
      DetRun.single isUniv M w _root_.rfl fun b => by
        rw [M.next_move w b (q' := .inl .rewind) (dI := 0)
          (dW := fun j => if j = t0 ∨ j = tm then -1 else 0)
          (M.isLive_of_mode (isUniv := isUniv) _root_.rfl)
          (by
            dsimp only [M, quantMachine, startCfg, quantCfg]
            rw [hwt0L]
            simp only [hne_gt, ↓reduceIte])]
        exact RandomAccessAltCfg.ext rfl rfl
          (by simp only [startCfg, qc, quantCfg, SignType.coe_zero, add_zero]) rfl
          (workPos_shift_pred (fun j => j = t0 ∨ j = tm) (L : ℤ) ((L : ℤ) - 1) cfg.workTapePos
            (-1) (by simp only [SignType.coe_neg_one, sub_eq_add_neg])) rfl
    have hseq := (hchk.trans (compileQuant_rewind_det isUniv C ht0_ne_tm hvalid v _)
      _root_.rfl).seq_spec le_rfl
      (C.embed_spec M Sum.inr (fun _ => rfl) (fun _ _ _ _ _ => rfl) hw rfl
        (compileQuant_valid_exit hm C hvalid hv _) le_rfl)
    exact ⟨fun coins hc => ⟨(hseq.1 coins hc).1,
      (hseq.1 coins hc).2.trans (by split_ifs <;> omega)⟩, hseq.2⟩
  · simp only [hv, ↓reduceDIte]
    have heq_gt : foldCmp v (w.length - 1) L = .gt := by
      rw [hcmp]
      simp only [Ord.compare, compareOfLessAndEq]
      split_ifs <;> first | rfl | omega
    have hdet : DetRun isUniv M w 1 startCfg
        { (qc (.inl (.guess .gt)) (L : ℤ) (cfg.steps + L)) with
          state := if isUniv then .inl .acc else .inl .rej, steps := cfg.steps + L + 1 } :=
      DetRun.single isUniv M w _root_.rfl fun b => by
        dsimp only [startCfg]
        rw [heq_gt]
        exact M.next_stay w b (q' := if isUniv then .inl .acc else .inl .rej)
          (M.isLive_of_mode (isUniv := isUniv) _root_.rfl)
          (by
            dsimp only [M, quantMachine, qc, quantCfg]
            rw [hwt0L]
            simp only [↓reduceIte])
    exact hdet.finish_decide isUniv (by omega)
      (by cases isUniv <;> simp only [M, Bool.false_eq_true, ↓reduceIte])

private theorem compileQuant_spec (isUniv : Bool) (hm : m < K) (C : CompiledNNF K (m + 1) ψ) :
    CompiledNNFSpec (quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩)
      (C.cL + 2) (C.c0 + 2) (C.alt + 1) (if isUniv then .all ψ else .ex ψ) := by
  intro w hw env cfg L hst hvalid
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set tm : Fin (K + 2) := ⟨m + 1, by omega⟩
  set M := quantMachine isUniv C t0 tm
  have ht0_ne_tm : t0 ≠ tm := Fin.ne_of_val_ne (Nat.zero_ne_add_one m)
  have hn_lt : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  let cfgFwd (bs : List Bool) := quantCfg cfg t0 tm
    (.inl (.guess (foldCmp (lsbValue bs) (w.length - 1) bs.length)))
    bs.length (lsbValue bs) (bs.length : ℤ) (cfg.steps + bs.length)
  have hinit : cfg = cfgFwd [] := by
    refine RandomAccessAltCfg.ext hst rfl hvalid.indexPos_zero ?_ ?_
      (by simp only [cfgFwd, quantCfg, List.length_nil, add_zero])
    · funext j z
      by_cases hj : j = tm
      · simpa only [cfgFwd, quantCfg, hj, ↓reduceIte, List.length_nil, tapeBits_zero] using
          (hvalid.rest_blank tm le_rfl).2 z
      · simp only [cfgFwd, quantCfg, hj, ↓reduceIte]
    · funext j
      by_cases hj : j = t0 ∨ j = tm
      · rcases hj with rfl | rfl
        · simpa only [cfgFwd, quantCfg, true_or, ↓reduceIte, List.length_nil, Nat.cast_zero] using
            hvalid.t0_pos
        · simpa only [cfgFwd, quantCfg, or_true, ↓reduceIte, List.length_nil, Nat.cast_zero] using
            (hvalid.rest_blank tm le_rfl).1
      · simp only [cfgFwd, quantCfg, hj, ↓reduceIte]
  have hgr := GuessRun.of_spec isUniv M w L 0 cfgFwd
    (fun v => quantCfg cfg t0 tm (.inl (.guess (foldCmp v (w.length - 1) L))) L v (L : ℤ)
      (cfg.steps + L)) (fun _ _ => rfl)
    (fun bs b hlen => by
      have hval1 : lsbValue (bs ++ [b]) = lsbValue bs + b.toNat * 2 ^ bs.length := by
        rw [lsbValue_append, lsbValue_singleton, Nat.mul_comm]
      simpa only [cfgFwd, List.length_append, List.length_singleton, hval1, ← Nat.add_assoc] using
        compileQuant_guess_step isUniv C ht0_ne_tm hvalid bs.length hlen
          (lsbValue bs) (lsbValue_lt bs) b (cfg.steps + bs.length))
    (fun bs hbs => hbs ▸ DetRun.rfl isUniv M w (cfgFwd bs))
    (fun _ _ => by cases isUniv <;> dsimp only [M, quantMachine, quantCfg] <;> decide)
  rw [← hinit] at hgr
  simp only [Nat.add_zero] at hgr
  have hgs := hgr.seq_spec
    (show L + (1 + (L + 1) + (C.cL * L + C.c0)) = (C.cL + 2) * L + (C.c0 + 2) by ring).le
    fun v hv2 => compileQuant_post isUniv hm C hw hvalid hv2
  refine ⟨hgs.1, hgs.2.trans ?_⟩
  cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte, NNF.eval]
  · exact ⟨fun ⟨v, _, ha⟩ => by
        by_cases hv : v < w.length <;> simp only [hv, ↓reduceDIte] at ha
        exact ⟨⟨v, hv⟩, ha⟩,
      fun ⟨j, hj⟩ => ⟨j.val, lt_of_le_of_lt (Nat.le_sub_one_of_lt j.isLt) hn_lt, by
        simpa only [j.isLt, ↓reduceDIte, Fin.eta] using hj⟩⟩
  · exact ⟨fun hall j => by
        simpa only [j.isLt, ↓reduceDIte, Fin.eta] using
          hall j.val (lt_of_le_of_lt (Nat.le_sub_one_of_lt j.isLt) hn_lt),
      fun hall v _ => by
        by_cases hv : v < w.length
        · simp only [hv, ↓reduceDIte]
          exact hall ⟨v, hv⟩
        · simp only [hv, ↓reduceDIte]⟩

private def compileQuant (isUniv : Bool) (hm : m < K) (C : CompiledNNF K (m + 1) ψ) :
    CompiledNNF K m (if isUniv then .all ψ else .ex ψ) where
  State := QuantState ⊕ C.State; fin := letI := C.fin; inferInstance
  M := quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩
  cL := C.cL + 2; c0 := C.c0 + 2; alt := C.alt + 1; spec := compileQuant_spec isUniv hm C

end Quant

/-! #### Atomic leaves (`falsum`, `=`, `<`, `≤`, `letter`, `BIT`) -/

private def compileFalsum {K m : ℕ} (pos : Bool) : CompiledNNF K m (.lit pos .falsum) where
  State := Bool; fin := inferInstance; cL := 0; c0 := 0; alt := 0
  M := { q₀ := !pos, kind b := if b then .accept else .reject, tr q _ is ws _ := .stay q is ws }
  spec := fun w _ _ cfg hst _ =>
    And.imp_right (·.trans (by cases pos <;> simp only [NNF.eval, NNFAtom.eval] <;> decide))
      ((DetRun.rfl false _ w cfg).finish_decide (alt := 0) (!pos) (Nat.zero_le _)
        (by simp only [hst]))

private inductive CmpMode where | eq | lt | le deriving DecidableEq

private def CmpMode.check : CmpMode → Ordering → Bool
  | .eq, .eq | .lt, .lt | .le, .lt | .le, .eq => true
  | _, _ => false

private def CmpMode.atom {m : ℕ} (t₁ t₂ : NNFTerm m) : CmpMode → NNFAtom m
  | .eq => .eq t₁ t₂ | .lt => .lt t₁ t₂ | .le => .le t₁ t₂

private theorem CmpMode.check_compare (mode : CmpMode) (u v : ℕ) :
    mode.check (Ord.compare u v) =
      match mode with | .eq => decide (u = v) | .lt => decide (u < v) | .le => decide (u ≤ v) := by
  cases mode <;> simp only [Ord.compare, compareOfLessAndEq] <;> split_ifs <;>
    simp only [CmpMode.check] <;>
    first | (symm; exact decide_eq_true (by omega)) | (symm; exact decide_eq_false (by omega))

private inductive CmpState where | scan (atZero : Bool) (cmp : Ordering) | acc | rej
  deriving DecidableEq

private instance : Finite CmpState :=
  Finite.of_injective (fun q : CmpState => match q with
    | .scan b c => (Sum.inl (b, c) : (Bool × Ordering) ⊕ Bool)
    | .acc => .inr true | .rej => .inr false)
    fun x y h => by cases x <;> cases y <;> simp_all

private abbrev cmpMachine {K m : ℕ} (pos : Bool) (mode : CmpMode) (t₁ t₂ : NNFTerm m)
    (t0 : Fin (K + 2)) : RandomAccessAltMachine (K + 2) CmpState :=
  { q₀ := .scan true .eq
    kind | .scan _ _ => .existential | .acc => .accept | .rej => .reject
    tr q _ is ws _ := match q with
      | .scan atZero cmp =>
        match ws t0 with
        | some _ =>
          { nextState := .scan false (updateCmp cmp (readTermBit atZero ws t₁)
              (readTermBit atZero ws t₂)),
            indexWrite := is, indexDir := 0, workWrite := ws, workDir := fun _ => 1 }
        | none => .stay (if (mode.check cmp == pos) then .acc else .rej) is ws
      | .acc => .stay .acc is ws
      | .rej => .stay .rej is ws }

private theorem compileCmp_spec {K m : ℕ} (pos : Bool) (mode : CmpMode) (t₁ t₂ : NNFTerm m) :
    CompiledNNFSpec (cmpMachine (K := K) pos mode t₁ t₂ ⟨0, by omega⟩) 1 1 0
      (.lit pos (mode.atom t₁ t₂)) := by
  intro w hw env cfg L hst hvalid
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  set M := cmpMachine (K := K) pos mode t₁ t₂ t0
  set u := t₁.eval env; set v := t₂.eval env
  let scanCfg (i st : ℕ) : RandomAccessAltCfg (K + 2) CmpState :=
    { state := .scan (decide (i = 0)) (foldCmp u v i), indexTape := cfg.indexTape, indexPos := 0,
      workTapes := cfg.workTapes, workTapePos := fun _ => (i : ℤ), steps := st }
  have hcfg_eq : cfg = scanCfg 0 cfg.steps :=
    RandomAccessAltCfg.ext hst rfl hvalid.indexPos_zero rfl (funext hvalid.workTapePos_zero) rfl
  have hscan := DetRun.iterate_one false M w (fun i => scanCfg i (cfg.steps + i)) L
    (fun _ _ => _root_.rfl) fun i hi b => by
      rw [M.next_of_live w b (Or.inl _root_.rfl)]
      simp only [M, scanCfg, t0, hvalid.t0_at hi,
        readTermBit_of_validEnvCfg_on hvalid hi (fun _ _ => rfl) t₁,
        readTermBit_of_validEnvCfg_on hvalid hi (fun _ _ => rfl) t₂, foldCmp_succ, u, v,
        Nat.succ_ne_zero, decide_false, SignType.coe_zero, SignType.coe_one, add_zero,
        Function.update_eq_self, Nat.cast_add, Nat.cast_one, Nat.add_assoc]
  have hfin : DetExRun M w 1 (scanCfg L (cfg.steps + L))
      { (scanCfg L (cfg.steps + L)) with
        state := if (mode.check (foldCmp u v L) == pos) then .acc else .rej,
        steps := cfg.steps + L + 1 } :=
    DetRun.single false M w _root_.rfl fun b => M.next_stay w b (Or.inl _root_.rfl)
      (by simp only [M, scanCfg, t0, hvalid.t0_none (z := L) (by omega)])
  rw [add_zero, ← hcfg_eq] at hscan
  have hspec := (hscan.trans hfin _root_.rfl).finish_decide (alt := 0)
    (mode.check (foldCmp u v L) == pos) (by omega : L + 1 ≤ 1 * L + 1)
    (by cases (mode.check (foldCmp u v L) == pos) <;> rfl)
  refine ⟨hspec.1, by
    rw [hspec.2, foldCmp_eq_compare, Nat.mod_eq_of_lt (t₁.eval_lt_two_pow_size hw env),
      Nat.mod_eq_of_lt (t₂.eval_lt_two_pow_size hw env), CmpMode.check_compare]
    cases mode <;> simp only [CmpMode.atom, NNF.eval, NNFAtom.eval]⟩

private def compileCmp {K m : ℕ} (pos : Bool) (mode : CmpMode) (t₁ t₂ : NNFTerm m) :
    CompiledNNF K m (.lit pos (mode.atom t₁ t₂)) where
  State := CmpState; fin := inferInstance; M := cmpMachine pos mode t₁ t₂ ⟨0, by omega⟩
  cL := 1; c0 := 1; alt := 0; spec := compileCmp_spec pos mode t₁ t₂

private inductive LetterState where | copy (atZero : Bool) | query | acc | rej deriving DecidableEq

private instance : Finite LetterState :=
  Finite.of_injective (fun q : LetterState => match q with
    | .copy b => (Sum.inl (some b) : Option Bool ⊕ Bool)
    | .query => .inl none | .acc => .inr true | .rej => .inr false)
    fun x y h => by cases x <;> cases y <;> simp_all

private abbrev letterMachine {K m : ℕ} (pos b0 : Bool) (t : NNFTerm m) (t0 : Fin (K + 2)) :
    RandomAccessAltMachine (K + 2) LetterState :=
  { q₀ := .copy true
    kind | .copy _ | .query => .existential | .acc => .accept | .rej => .reject
    tr q ib is ws _ := match q with
      | .copy atZero =>
        match ws t0 with
        | some _ =>
          { nextState := .copy false, indexWrite := some (readTermBit atZero ws t),
            indexDir := 1, workWrite := ws, workDir := fun _ => 1 }
        | none => .stay .query is ws
      | .query => .stay (if ((ib == some b0) == pos) then .acc else .rej) is ws
      | .acc => .stay .acc is ws
      | .rej => .stay .rej is ws }

private theorem compileLetter_spec {K m : ℕ} (pos b0 : Bool) (t : NNFTerm m) :
    CompiledNNFSpec (letterMachine (K := K) pos b0 t ⟨0, by omega⟩) 1 2 0
      (.lit pos (.letter b0 t)) := by
  intro w hw env cfg L hst hvalid
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  set M := letterMachine (K := K) pos b0 t t0
  set u := t.eval env
  have hu_lt_n : u < w.length := t.eval_lt hw env
  let copyCfg (i st : ℕ) : RandomAccessAltCfg (K + 2) LetterState :=
    { state := .copy (decide (i = 0)), indexTape := tapeBits i u, indexPos := (i : ℤ),
      workTapes := cfg.workTapes, workTapePos := fun _ => (i : ℤ), steps := st }
  have hcfg_eq : cfg = copyCfg 0 cfg.steps :=
    RandomAccessAltCfg.ext hst
      (by simp only [copyCfg, tapeBits_zero]; exact funext hvalid.indexTape_none)
      hvalid.indexPos_zero rfl (funext hvalid.workTapePos_zero) rfl
  have hcopy := DetRun.iterate_one false M w (fun i => copyCfg i (cfg.steps + i)) L
    (fun _ _ => _root_.rfl) fun i hi b => by
      rw [M.next_of_live w b (Or.inl _root_.rfl)]
      simp only [M, copyCfg, t0, hvalid.t0_at hi,
        readTermBit_of_validEnvCfg_on hvalid hi (fun _ _ => rfl) t, u,
        Nat.succ_ne_zero, decide_false, SignType.coe_one, Function.update_eq_self, Nat.cast_add,
        Nat.cast_one, tapeBits_update_bit, Nat.add_assoc]
  let qCfg : RandomAccessAltCfg (K + 2) LetterState :=
    { (copyCfg L (cfg.steps + L)) with state := .query, steps := cfg.steps + L + 1 }
  have hto_q : DetExRun M w 1 (copyCfg L (cfg.steps + L)) qCfg :=
    DetRun.single false M w _root_.rfl fun b => M.next_stay w b (Or.inl _root_.rfl)
      (by simp only [M, copyCfg, t0, hvalid.t0_none (z := L) (by omega)])
  have hq : DetExRun M w 1 qCfg
      { qCfg with
        state := if (decide (w[u]'hu_lt_n = b0) == pos) then .acc else .rej,
        steps := cfg.steps + L + 2 } :=
    DetRun.single false M w _root_.rfl fun b => M.next_stay w b (Or.inl _root_.rfl) (by
      have haddr : qCfg.indexAddr = u :=
        lsbValue_readIndexBits_tapeBits (by dsimp only [qCfg]; omega)
          (t.eval_lt_two_pow_size hw env)
      simp only [M, haddr, List.getElem?_eq_getElem hu_lt_n,
        show (some (w[u]'hu_lt_n) == some b0) = decide (w[u]'hu_lt_n = b0) by
          cases w[u]'hu_lt_n <;> cases b0 <;> decide]; rfl)
  rw [add_zero, ← hcfg_eq] at hcopy
  exact ((hcopy.trans hto_q _root_.rfl).trans hq _root_.rfl).finish_decide (alt := 0)
    (decide (w[u]'hu_lt_n = b0) == pos) (by omega : L + 1 + 1 ≤ 1 * L + 2)
    (by cases (decide (w[u]'hu_lt_n = b0) == pos) <;> rfl)

private def compileLetter {K m : ℕ} (pos b0 : Bool) (t : NNFTerm m) :
    CompiledNNF K m (.lit pos (.letter b0 t)) where
  State := LetterState; fin := inferInstance; M := letterMachine pos b0 t ⟨0, by omega⟩
  cL := 1; c0 := 2; alt := 0; spec := compileLetter_spec pos b0 t

/-! #### `BIT(t₁, t₂)` via amortized binary decrement -/

private inductive BitState where | copy (atZero : Bool) | rewind | decScan | decBack | acc | rej
  deriving DecidableEq

private instance : Finite BitState :=
  Finite.of_injective (fun q : BitState => match q with
    | .copy b => (Sum.inl (some b) : Option Bool ⊕ Fin 4)
    | .rewind => .inl none | .decScan => .inr 0 | .decBack => .inr 1
    | .acc => .inr 2 | .rej => .inr 3)
    fun x y h => by cases x <;> cases y <;> simp_all

private abbrev bitMachine {K m : ℕ} (pos : Bool) (t₁ t₂ : NNFTerm m) (t0 tS : Fin (K + 2)) :
    RandomAccessAltMachine (K + 2) BitState :=
  { q₀ := .copy true
    kind | .acc => .accept | .rej => .reject | _ => .existential
    tr q _ is ws _ :=
      let mv q' dI ww dS : RandomAccessAltAction (K + 2) BitState :=
        { nextState := q', indexWrite := is, indexDir := dI, workWrite := ww,
          workDir := fun j => if j = tS then dS else 0 }
      match q with
      | .copy atZero =>
        match ws t0 with
        | some _ =>
          { nextState := .copy false, indexWrite := some (readTermBit atZero ws t₁), indexDir := 1,
            workWrite := Function.update ws tS (some (readTermBit atZero ws t₂)),
            workDir := fun _ => 1 }
        | none => mv .rewind (-1) ws (-1)
      | .rewind => match is with | some _ => mv .rewind (-1) ws (-1) | none => mv .decScan 1 ws 1
      | .decScan =>
        match ws tS with
        | some false => mv .decScan 0 (Function.update ws tS (some true)) 1
        | some true => mv .decBack 1 (Function.update ws tS (some false)) (-1)
        | none => .stay (if ((is == some true) == pos) then .acc else .rej) is ws
      | .decBack =>
        match is with
        | none => .stay (if !pos then .acc else .rej) is ws
        | some _ => match ws tS with | some _ => mv .decBack 0 ws (-1) | none => mv .decScan 0 ws 1
      | .acc => .stay .acc is ws
      | .rej => .stay .rej is ws }

private def bitCopyCfg {K : ℕ} (cfg : RandomAccessAltCfg (K + 2) BitState)
    (tS : Fin (K + 2)) (u v i st : ℕ) : RandomAccessAltCfg (K + 2) BitState :=
  { state := .copy (decide (i = 0)), indexTape := tapeBits i u, indexPos := (i : ℤ)
    workTapes := fun j => if j = tS then tapeBits i v else cfg.workTapes j
    workTapePos := fun _ => (i : ℤ), steps := st }

private def bitRewCfg {K : ℕ} (cfg : RandomAccessAltCfg (K + 2) BitState)
    (tS : Fin (K + 2)) (L u : ℕ) (q : BitState) (pU pS : ℤ) (cTape : ℤ → Option Bool)
    (st : ℕ) : RandomAccessAltCfg (K + 2) BitState :=
  { state := q, indexTape := tapeBits L u, indexPos := pU
    workTapes := fun j => if j = tS then cTape else cfg.workTapes j
    workTapePos := fun j => if j = tS then pS else (L : ℤ), steps := st }

private def bitFlippedTape (L c j : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < j then some true else tapeBits L c z

private theorem bitFlippedTape_zero (L c : ℕ) : bitFlippedTape L c 0 = tapeBits L c := by
  funext z; simp only [bitFlippedTape, show ¬ (0 ≤ z ∧ z < (0 : ℕ)) by omega, ↓reduceIte]

private theorem bitFlippedTape_update_true (L c j : ℕ) :
    Function.update (bitFlippedTape L c j) (j : ℤ) (some true) = bitFlippedTape L c (j + 1) := by
  funext z
  by_cases hzj : z = (j : ℤ)
  · subst hzj; rw [Function.update_self]
    simp only [bitFlippedTape, show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (j + 1 : ℕ) by omega, and_self,
      ↓reduceIte]
  · rw [Function.update_of_ne hzj]
    simp only [bitFlippedTape, show (0 ≤ z ∧ z < (j : ℕ)) ↔ (0 ≤ z ∧ z < (j + 1 : ℕ)) by omega]

private theorem bitFlippedTape_flip_tz {L c : ℕ} (hc : 0 < c) (hcL : c < 2 ^ L) :
    Function.update (bitFlippedTape L c (tz c)) (tz c : ℤ) (some false) = tapeBits L (c - 1) := by
  have htzL := tz_lt_of_lt_two_pow hc hcL
  funext z
  by_cases hzt : z = (tz c : ℤ)
  · subst hzt; rw [Function.update_self, tapeBits_at htzL, pred_testBit_eq hc]
    simp only [lt_irrefl, ↓reduceIte]
  · rw [Function.update_of_ne hzt]
    by_cases hz : 0 ≤ z ∧ z < (L : ℕ)
    · simp only [bitFlippedTape, tapeBits, hz, and_self, ↓reduceIte, pred_testBit_eq hc,
        show z.toNat ≠ tz c by omega, show z < (tz c : ℤ) ↔ z.toNat < tz c by omega, true_and]
      split_ifs <;> rfl
    · simp only [bitFlippedTape, tapeBits_none hz,
        show ¬ (0 ≤ z ∧ z < (tz c : ℕ)) by omega, ↓reduceIte]

section Bit

variable {K m : ℕ} {pos : Bool} {t₁ t₂ : NNFTerm m} {t0 tS : Fin (K + 2)} {w : List Bool}
  {cfg : RandomAccessAltCfg (K + 2) BitState} {L u : ℕ}

/-- Unified single-step transition of `bitMachine` on `bitRewCfg` (preserving `indexTape` and
modifying at most work tape `tS`). -/
private theorem bitRew_step {q q' : BitState} {pU pU' pS pS' : ℤ} {cT cT' : ℤ → Option Bool}
    {st : ℕ} {dI dS : SignType} {tw : Option Bool} {ww : Fin (K + 2) → Option Bool}
    (hkind : (bitMachine pos t₁ t₂ t0 tS).kind q = .existential)
    (htr : ∀ ib b, (bitMachine pos t₁ t₂ t0 tS).tr q ib (tapeBits L u pU)
        (fun j => (if j = tS then cT else cfg.workTapes j) (if j = tS then pS else (L : ℤ))) b =
        { nextState := q', indexWrite := tapeBits L u pU, indexDir := dI, workWrite := ww,
          workDir := fun j => if j = tS then dS else 0 })
    (hww_eq : ww tS = tw) (hww_ne : ∀ j ≠ tS, ww j = cfg.workTapes j (L : ℤ))
    (hcT : Function.update cT pS tw = cT')
    (hpU : pU + (dI : ℤ) = pU' := by
      simp only [SignType.coe_zero, SignType.coe_one, SignType.coe_neg_one, add_zero, zero_add,
        neg_add_cancel, sub_eq_add_neg, Nat.cast_add, Nat.cast_one])
    (hpS : pS + (dS : ℤ) = pS' := by
      simp only [SignType.coe_zero, SignType.coe_one, SignType.coe_neg_one, add_zero, zero_add,
        neg_add_cancel, sub_eq_add_neg, Nat.cast_add, Nat.cast_one]) :
    ∀ b, (bitMachine pos t₁ t₂ t0 tS).next w b (bitRewCfg cfg tS L u q pU pS cT st) =
      bitRewCfg cfg tS L u q' pU' pS' cT' (st + 1) := fun b => by
  rw [(bitMachine pos t₁ t₂ t0 tS).next_eq w b (Or.inl hkind) (htr _ b)]
  refine RandomAccessAltCfg.ext rfl (Function.update_eq_self _ _) hpU ?_
    (workPos_shift_pred (· = tS) pS pS' (fun _ => (L : ℤ)) dS hpS) rfl
  funext j; dsimp only [bitRewCfg]
  by_cases hj : j = tS
  · subst hj; simp only [↓reduceIte, hww_eq, hcT]
  · simp only [hj, ↓reduceIte, hww_ne j hj, Function.update_eq_self]

/-- Tape-preserving specialization of `bitRew_step`. -/
private theorem bitRew_move {q q' : BitState} {pU pU' pS pS' : ℤ} {cT : ℤ → Option Bool}
    {st : ℕ} {dI dS : SignType} (hkind : (bitMachine pos t₁ t₂ t0 tS).kind q = .existential)
    (htr : ∀ ib b, (bitMachine pos t₁ t₂ t0 tS).tr q ib (tapeBits L u pU)
        (fun j => (if j = tS then cT else cfg.workTapes j) (if j = tS then pS else (L : ℤ))) b =
        { nextState := q', indexWrite := tapeBits L u pU, indexDir := dI,
          workWrite := fun j =>
            (if j = tS then cT else cfg.workTapes j) (if j = tS then pS else (L : ℤ)),
          workDir := fun j => if j = tS then dS else 0 })
    (hpU : pU + (dI : ℤ) = pU' := by
      simp only [SignType.coe_zero, SignType.coe_one, SignType.coe_neg_one, add_zero, zero_add,
        neg_add_cancel, sub_eq_add_neg, Nat.cast_add, Nat.cast_one])
    (hpS : pS + (dS : ℤ) = pS' := by
      simp only [SignType.coe_zero, SignType.coe_one, SignType.coe_neg_one, add_zero, zero_add,
        neg_add_cancel, sub_eq_add_neg, Nat.cast_add, Nat.cast_one]) :
    ∀ b, (bitMachine pos t₁ t₂ t0 tS).next w b (bitRewCfg cfg tS L u q pU pS cT st) =
      bitRewCfg cfg tS L u q' pU' pS' cT (st + 1) :=
  bitRew_step hkind htr (by simp only [↓reduceIte]) (fun _ hj => by simp only [hj, ↓reduceIte])
    (Function.update_eq_self _ _) hpU hpS

private theorem compileBit_prefix_run {K m : ℕ} (hm : m ≤ K) (pos : Bool) (t₁ t₂ : NNFTerm m)
    {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) BitState}
    (hst : cfg.state = (bitMachine (K := K) pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩).q₀)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg) :
    let L := Nat.size (w.length - 1)
    let tS : Fin (K + 2) := ⟨K + 1, by omega⟩
    DetExRun (bitMachine (K := K) pos t₁ t₂ ⟨0, by omega⟩ tS) w (2 * L + 2) cfg
      (bitRewCfg cfg tS L (t₁.eval env) .decScan 0 0 (tapeBits L (t₂.eval env))
        (cfg.steps + 2 * L + 2)) := by
  intro L tS
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  set M := bitMachine (K := K) pos t₁ t₂ t0 tS
  let rc := bitRewCfg cfg tS L (t₁.eval env)
  have hcfg_eq : cfg = bitCopyCfg cfg tS (t₁.eval env) (t₂.eval env) 0 cfg.steps :=
    RandomAccessAltCfg.ext hst
      ((funext hvalid.indexTape_none).trans (tapeBits_zero (t₁.eval env)).symm)
      hvalid.indexPos_zero (funext fun j => funext fun z => by
        by_cases hj : j = tS
        · simpa only [bitCopyCfg, hj, ↓reduceIte, tapeBits_zero] using
            (hvalid.rest_blank tS (by dsimp only [tS]; omega)).2 z
        · simp only [bitCopyCfg, hj, ↓reduceIte])
      (funext hvalid.workTapePos_zero) rfl
  have hcopy := DetRun.iterate_one false M w
    (fun i => bitCopyCfg cfg tS (t₁.eval env) (t₂.eval env) i (cfg.steps + i)) L
    (fun _ _ => _root_.rfl) fun i hi b => by
      rw [M.next_of_live w b (Or.inl _root_.rfl)]
      have hagree (j : Fin (K + 2)) (hj : j.val ≤ m) :
          (if j = tS then tapeBits i (t₂.eval env) else cfg.workTapes j) (i : ℤ) =
            cfg.workTapes j (i : ℤ) := by
        simp only [Fin.ne_of_val_ne (by dsimp only [tS]; omega : j.val ≠ tS.val), ↓reduceIte]
      simp only [M, bitCopyCfg, hagree t0 (Nat.zero_le m), t0, hvalid.t0_at hi]
      refine RandomAccessAltCfg.ext (by simp only [Nat.succ_ne_zero, decide_false])
        (readTermBit_of_validEnvCfg_on hvalid hi hagree t₁ ▸ tapeBits_update_bit)
        (by simp only [SignType.coe_one, Nat.cast_add, Nat.cast_one])
        ?_ (funext fun _ => by simp only [SignType.coe_one, Nat.cast_add, Nat.cast_one]) rfl
      rw [workTapes_update_ite]
      funext j
      by_cases hj : j = tS
      · simpa only [hj, ↓reduceIte] using
          readTermBit_of_validEnvCfg_on hvalid hi hagree t₂ ▸ tapeBits_update_bit
      · simp only [hj, ↓reduceIte]
  have hto_rew : DetExRun M w 1 (bitCopyCfg cfg tS (t₁.eval env) (t₂.eval env) L (cfg.steps + L))
      (rc .rewind ((L : ℤ) - 1) ((L : ℤ) - 1) (tapeBits L (t₂.eval env)) (cfg.steps + L + 1)) :=
    DetRun.single false M w _root_.rfl fun b => by
      rw [M.next_move w b (q' := .rewind) (dI := -1) (dW := fun j => if j = tS then -1 else 0)
        (Or.inl _root_.rfl) (by
          simp only [M, bitCopyCfg, show t0 ≠ tS from Fin.ne_of_val_ne (Nat.zero_ne_add_one K),
            ↓reduceIte, t0, hvalid.t0_none (z := L) (by omega)])]
      have hwp := workPos_shift_pred (· = tS) (L : ℤ) ((L : ℤ) - 1) (fun _ => (L : ℤ)) (-1)
        (by simp only [SignType.coe_neg_one, sub_eq_add_neg])
      exact RandomAccessAltCfg.ext rfl rfl
        (by simp only [bitCopyCfg, rc, bitRewCfg, SignType.coe_neg_one, sub_eq_add_neg]) rfl
        (by simpa only [bitCopyCfg, rc, bitRewCfg, ite_self] using hwp) rfl
  have hrew := DetRun.iterate_down_one false M w
    (fun k => rc .rewind ((k : ℤ) - 1) ((k : ℤ) - 1) (tapeBits L (t₂.eval env))
      (cfg.steps + L + 1 + (L - k)))
    L (fun _ _ => _root_.rfl) fun k hk => by
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        show cfg.steps + L + 1 + (L - k) = cfg.steps + L + 1 + (L - (k + 1)) + 1 by omega]
      exact bitRew_move (dI := -1) (dS := -1) _root_.rfl
        (fun _ _ => by simp only [tapeBits_at (v := t₁.eval env) hk])
  simp only [add_zero, Nat.sub_self, Nat.cast_zero, zero_sub, Nat.sub_zero] at hcopy hrew
  rw [← hcfg_eq] at hcopy
  simpa only [show L + 1 + L + 1 = 2 * L + 2 by omega,
    show cfg.steps + L + 1 + L + 1 = cfg.steps + 2 * L + 2 by omega] using
    ((hcopy.trans hto_rew _root_.rfl).trans hrew _root_.rfl).trans
      (DetRun.single false M w _root_.rfl <| bitRew_move (dI := 1) (dS := 1) _root_.rfl
        (fun _ _ => by
          simp only [tapeBits_none (L := L) (v := t₁.eval env) (z := -1) (by omega)])) _root_.rfl

private theorem compileBit_scan_false (pU c target : ℕ) (htarget : target ≤ L)
    (hfalse : ∀ i < target, c.testBit i = false) (st : ℕ) :
    DetExRun (bitMachine pos t₁ t₂ t0 tS) w target
      (bitRewCfg cfg tS L u .decScan (pU : ℤ) 0 (tapeBits L c) st)
      (bitRewCfg cfg tS L u .decScan (pU : ℤ) (target : ℤ) (bitFlippedTape L c target)
        (st + target)) := by
  rw [← bitFlippedTape_zero L c]
  simpa only [Nat.cast_zero, add_zero] using DetRun.iterate_one false (bitMachine pos t₁ t₂ t0 tS) w
    (fun j => bitRewCfg cfg tS L u .decScan (pU : ℤ) (j : ℤ) (bitFlippedTape L c j) (st + j))
    target (fun _ _ => _root_.rfl) fun j hj =>
      bitRew_step (dI := 0) (dS := 1) (tw := some true) _root_.rfl
        (fun _ _ => by
          have hcur : bitFlippedTape L c j (j : ℤ) = some false := by
            simp only [bitFlippedTape, lt_irrefl, and_false, ↓reduceIte,
              tapeBits_at (lt_of_lt_of_le hj htarget), hfalse j hj]
          dsimp only [bitMachine]; simp only [↓reduceIte, hcur]; rfl)
        (Function.update_self ..)
        (fun _ hj => by simp only [Function.update_of_ne hj, hj, ↓reduceIte])
        (bitFlippedTape_update_true L c j)

private theorem compileBit_flip_one (pU c : ℕ) (hc : 0 < c) (hcL : c < 2 ^ L) (b : Bool)
    (st : ℕ) :
    (bitMachine pos t₁ t₂ t0 tS).next w b
        (bitRewCfg cfg tS L u .decScan (pU : ℤ) (tz c : ℤ) (bitFlippedTape L c (tz c)) st) =
      bitRewCfg cfg tS L u .decBack ((pU + 1 : ℕ) : ℤ) ((tz c : ℤ) - 1) (tapeBits L (c - 1))
        (st + 1) :=
  (bitRew_step (dI := 1) (dS := -1) (tw := some false) _root_.rfl
    (fun _ _ => by
      have hcur : bitFlippedTape L c (tz c) (tz c : ℤ) = some true := by
        simp only [bitFlippedTape, lt_irrefl, and_false, ↓reduceIte,
          tapeBits_at (tz_lt_of_lt_two_pow hc hcL), tz_testBit_self hc]
      dsimp only [bitMachine]; simp only [↓reduceIte, hcur]; rfl)
    (Function.update_self ..) (fun _ hj => by simp only [Function.update_of_ne hj, hj, ↓reduceIte])
    (bitFlippedTape_flip_tz hc hcL)) b

private theorem compileBit_decLoop (v : ℕ) (hv_lt : v < 2 ^ L) (k : ℕ) (hkL : k < L)
    (hkv : k ≤ v) (st : ℕ) :
    DetExRun (bitMachine pos t₁ t₂ t0 tS) w (∑ t ∈ Finset.range k, (2 * tz (v - t) + 2))
      (bitRewCfg cfg tS L u .decScan 0 0 (tapeBits L v) st)
      (bitRewCfg cfg tS L u .decScan (k : ℤ) 0 (tapeBits L (v - k))
        (st + ∑ t ∈ Finset.range k, (2 * tz (v - t) + 2))) := by
  let M := bitMachine pos t₁ t₂ t0 tS; let rc := bitRewCfg cfg tS L u
  have hback (pU : ℕ) (hpU : pU < L) (c' r : ℕ) (hrL : r ≤ L) (st' : ℕ) :
      DetExRun M w (r + 1) (rc .decBack (pU : ℤ) ((r : ℤ) - 1) (tapeBits L c') st')
        (rc .decScan (pU : ℤ) 0 (tapeBits L c') (st' + r + 1)) := by
    have hloop := DetRun.iterate_down_one false M w
      (fun k' => rc .decBack (pU : ℤ) ((k' : ℤ) - 1) (tapeBits L c') (st' + (r - k'))) r
      (fun _ _ => _root_.rfl) fun k' hk' => by
        rw [show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by push_cast; omega,
          show st' + (r - k') = st' + (r - (k' + 1)) + 1 by omega]
        exact bitRew_move (dI := 0) (dS := -1) _root_.rfl fun _ _ => by
          dsimp only [bitMachine]; rw [tapeBits_at (v := u) hpU]
          simp only [↓reduceIte, tapeBits_at (v := c') (lt_of_lt_of_le hk' hrL)]
    simp only [Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero] at hloop
    refine hloop.trans (DetRun.single false M w _root_.rfl <|
      bitRew_move (dI := 0) (dS := 1) _root_.rfl fun _ _ => by
        dsimp only [bitMachine]; rw [tapeBits_at (v := u) hpU]
        simp only [↓reduceIte, tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < L))])
      _root_.rfl
  simpa only [Nat.cast_zero, Nat.sub_zero, Finset.range_zero, Finset.sum_empty, add_zero] using
    DetRun.iterate_sum false M w (fun t => 2 * tz (v - t) + 2)
      (fun t => rc .decScan (t : ℤ) 0 (tapeBits L (v - t))
        (st + ∑ s ∈ Finset.range t, (2 * tz (v - s) + 2))) k (fun _ _ => _root_.rfl) fun t ht => by
        set c := v - t; have hc : 0 < c := by omega
        have hcL : c < 2 ^ L := lt_of_le_of_lt (Nat.sub_le _ _) hv_lt
        have htzL := tz_lt_of_lt_two_pow hc hcL
        set st' := st + ∑ s ∈ Finset.range t, (2 * tz (v - s) + 2)
        simpa only [show tz c + 1 + (tz c + 1) = 2 * tz (v - t) + 2 by dsimp only [c]; omega,
          show c - 1 = v - (t + 1) by dsimp only [c]; omega, Nat.cast_add, Nat.cast_one,
          Finset.sum_range_succ,
          show st' + tz c + 1 + tz c + 1 =
            st + (∑ s ∈ Finset.range t, (2 * tz (v - s) + 2) + (2 * tz (v - t) + 2)) by
            dsimp only [st', c]; omega] using
          ((compileBit_scan_false t c (tz c) htzL.le (fun _ hi => tz_testBit_lt hc hi) st').trans
            (DetRun.single false M w _root_.rfl fun b =>
              compileBit_flip_one t c hc hcL b (st' + tz c)) _root_.rfl).trans
            (hback (t + 1) (by omega) (c - 1) (tz c) htzL.le (st' + tz c + 1)) _root_.rfl

end Bit

private theorem compileBit_spec {K m : ℕ} (hm : m ≤ K) (pos : Bool) (t₁ t₂ : NNFTerm m) :
    CompiledNNFSpec (bitMachine (K := K) pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩) 9 6 0
      (.lit pos (.bit t₁ t₂)) := by
  intro w hw env cfg L hst hvalid
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  let tS : Fin (K + 2) := ⟨K + 1, by omega⟩
  set M := bitMachine (K := K) pos t₁ t₂ t0 tS
  set u := t₁.eval env
  set v := t₂.eval env
  let rc := bitRewCfg cfg tS L u
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hu_lt : u < 2 ^ L := t₁.eval_lt_two_pow_size hw env
  have hv_lt : v < 2 ^ L := t₂.eval_lt_two_pow_size hw env
  have hpre := compileBit_prefix_run hm pos t₁ t₂ hst hvalid
  have hsum_le (k : ℕ) (hkv : k ≤ v) :
      ∑ t ∈ Finset.range k, (2 * tz (v - t) + 2) ≤ 4 * k + 2 * L := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    linarith [sum_tz_le hv_lt hkv]
  by_cases hvL : v < L
  · let stEnd := cfg.steps + 2 * L + 2 + (∑ t ∈ Finset.range v, (2 * tz (v - t) + 2)) + L
    have hfinal : DetExRun M w 1 (rc .decScan (v : ℤ) (L : ℤ) (bitFlippedTape L 0 L) stEnd)
        { (rc .decScan (v : ℤ) (L : ℤ) (bitFlippedTape L 0 L) stEnd) with
          state := if (u.testBit v == pos) then .acc else .rej, steps := stEnd + 1 } :=
      DetRun.single false M w _root_.rfl fun b => M.next_stay w b (Or.inl _root_.rfl) (by
        simp only [M, rc, bitRewCfg, ↓reduceIte, bitFlippedTape, lt_irrefl, and_false,
          tapeBits_none (by omega : ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L)), tapeBits_at hvL,
          show (some (u.testBit v) == some true) = u.testBit v by cases u.testBit v <;> decide])
    exact (((hpre.trans
      (by simpa only [Nat.sub_self] using
          compileBit_decLoop v hv_lt v hvL le_rfl (cfg.steps + 2 * L + 2)) _root_.rfl).trans
      (compileBit_scan_false v 0 L le_rfl (fun _ _ => Nat.zero_testBit _) _) _root_.rfl).trans
      hfinal _root_.rfl).finish_decide (u.testBit v == pos)
      (by linarith [hsum_le v le_rfl]) (by cases (u.testBit v == pos) <;> rfl)
  · have hres_eq : (u.testBit v == pos) = !pos := by
      rw [Nat.testBit_lt_two_pow (hu_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      cases pos <;> decide
    set decSteps := ∑ t ∈ Finset.range (L - 1), (2 * tz (v - t) + 2)
    set lastC := v - (L - 1)
    have hlastC_pos : 0 < lastC := by omega
    have hlastC_lt : lastC < 2 ^ L := lt_of_le_of_lt (Nat.sub_le _ _) hv_lt
    have htz_last := tz_lt_of_lt_two_pow hlastC_pos hlastC_lt
    let stBack := cfg.steps + 2 * L + 2 + decSteps + tz lastC + 1
    let backCfg := rc .decBack (L : ℤ) ((tz lastC : ℤ) - 1) (tapeBits L (lastC - 1)) stBack
    have hflip : DetExRun M w 1 (rc .decScan ((L - 1 : ℕ) : ℤ) (tz lastC : ℤ)
        (bitFlippedTape L lastC (tz lastC))
        (cfg.steps + 2 * L + 2 + decSteps + tz lastC)) backCfg :=
      DetRun.single false M w _root_.rfl fun b => by
        simpa only [backCfg, stBack, rc, show L - 1 + 1 = L by omega] using
          compileBit_flip_one (t0 := t0) (L - 1) lastC hlastC_pos hlastC_lt b _
    have hfinal : DetExRun M w 1 backCfg
        { backCfg with state := if !pos then .acc else .rej, steps := stBack + 1 } :=
      DetRun.single false M w _root_.rfl fun b => M.next_stay w b (Or.inl _root_.rfl)
        (by simp only [M, backCfg, rc, bitRewCfg,
          tapeBits_none (by omega : ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L))])
    have hsum := hsum_le (L - 1) (by omega)
    exact ((((hpre.trans
      (compileBit_decLoop v hv_lt (L - 1) (by omega) (by omega) _) _root_.rfl).trans
      (compileBit_scan_false (L - 1) lastC (tz lastC) htz_last.le
        (fun _ hi => tz_testBit_lt hlastC_pos hi) _) _root_.rfl).trans
      hflip _root_.rfl).trans hfinal _root_.rfl).finish_decide (u.testBit v == pos)
      (by omega) (hres_eq.symm ▸ by cases !pos <;> rfl)

private def compileBit {K m : ℕ} (hm : m ≤ K) (pos : Bool) (t₁ t₂ : NNFTerm m) :
    CompiledNNF K m (.lit pos (.bit t₁ t₂)) where
  State := BitState; fin := inferInstance
  M := bitMachine pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩
  cL := 9; c0 := 6; alt := 0; spec := compileBit_spec hm pos t₁ t₂

/-- Compositional compiler from any `NNF m` formula with `ψ.maxVars ≤ K` into a
`RandomAccessAltMachine (K + 2)`. -/
private def compileNNF {K : ℕ} : {m : ℕ} → (ψ : NNF m) → ψ.maxVars ≤ K → CompiledNNF K m ψ
  | _, .lit pos .falsum, _ => compileFalsum pos
  | _, .lit pos (.eq t₁ t₂), _ => compileCmp pos .eq t₁ t₂
  | _, .lit pos (.lt t₁ t₂), _ => compileCmp pos .lt t₁ t₂
  | _, .lit pos (.le t₁ t₂), _ => compileCmp pos .le t₁ t₂
  | _, .lit pos (.letter b t), _ => compileLetter pos b t
  | _, .lit pos (.bit t₁ t₂), h => compileBit h pos t₁ t₂
  | _, .and ψ₁ ψ₂, h =>
    compileBin true (compileNNF ψ₁ (le_trans (le_max_left _ _) h))
      (compileNNF ψ₂ (le_trans (le_max_right _ _) h))
  | _, .or ψ₁ ψ₂, h =>
    compileBin false (compileNNF ψ₁ (le_trans (le_max_left _ _) h))
      (compileNNF ψ₂ (le_trans (le_max_right _ _) h))
  | _, .ex ψ, h =>
    compileQuant false (lt_of_lt_of_le (Nat.lt_of_succ_le ψ.le_maxVars) h) (compileNNF ψ h)
  | _, .all ψ, h =>
    compileQuant true (lt_of_lt_of_le (Nat.lt_of_succ_le ψ.le_maxVars) h) (compileNNF ψ h)

/-! #### Top-level `FindMax`-prefixed sentence machine -/

private inductive FindMaxState where | fm (q : FindMaxSt) | acc | rej deriving DecidableEq

private instance : Finite FindMaxState :=
  Finite.of_injective (fun q : FindMaxState => match q with
    | .fm s => (Sum.inl s : FindMaxSt ⊕ Bool) | .acc => .inr true | .rej => .inr false)
    fun x y h => by cases x <;> cases y <;> simp_all

private def foSentenceMachine {K : ℕ} {ψ : NNF 0} (b0 b10 b11 : Bool) (C : CompiledNNF K 0 ψ) :
    RandomAccessAltMachine (K + 2) (FindMaxState ⊕ C.State) :=
  { q₀ := .inl (.fm .checkZero)
    kind
      | .inl .acc => .accept
      | .inl .rej => .reject
      | .inl (.fm _) => .existential
      | .inr q => C.M.kind q
    tr q ib is ws b := match q with
      | .inl (.fm q') =>
        findMaxAction b0 b10 b11 ⟨0, by omega⟩ (fun s => .inl (.fm s)) (.inl .acc) (.inl .rej)
          (.inr C.M.q₀) q' ib is ws
      | .inl .acc => .stay (.inl .acc) is ws
      | .inl .rej => .stay (.inl .rej) is ws
      | .inr q' => (C.M.tr q' ib is ws b).mapState Sum.inr }

/-- **`LH ⊆ BoundedAltLogTime`**: every ordered `FO(≤, BIT)` language is decided in constant
alternations and `O(log n)` time by a finite-state `RandomAccessAltMachine`. -/
public theorem LH_subset_BoundedAltLogTime {α : Type} (enc : α ↪ List Bool) :
    LH enc ⊆ BoundedAltLogTime enc := by
  classical
  rintro A ⟨φ, hφ⟩
  let ψ : NNF 0 := NNF.ofBoundedFormula true φ
  let K := ψ.maxVars
  let C : CompiledNNF K 0 ψ := compileNNF ψ le_rfl
  let b0 : Bool := decide (∃ a, enc a = [] ∧ a ∈ A)
  let b10 : Bool := decide (∃ a, enc a = [false] ∧ a ∈ A)
  let b11 : Bool := decide (∃ a, enc a = [true] ∧ a ∈ A)
  let M := foSentenceMachine b0 b10 b11 C
  have hfm : FindMaxSpec M b0 b10 b11 ⟨0, by omega⟩ (fun s => .inl (.fm s)) (.inl .acc) (.inl .rej)
      (.inr C.M.q₀) := ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩
  have : Finite (FindMaxState ⊕ C.State) := letI := C.fin; inferInstance
  refine ⟨K + 2, FindMaxState ⊕ C.State, inferInstance, M,
    C.cL + 6, C.c0 + 6, C.alt + 1, fun a => ?_⟩
  set w := enc a with hw_def
  set Ttot := (C.cL + 6) * (Nat.log2 w.length + 1) + (C.c0 + 6)
  change M.RunsInTimeAndAlt w Ttot (C.alt + 1) ∧ (a ∈ A ↔ M.AcceptsWithin w Ttot M.initCfg)
  have hmem_dec {w₀ : List Bool} (hw₀ : enc a = w₀) :
      a ∈ A ↔ decide (∃ a', enc a' = w₀ ∧ a' ∈ A) = true := by
    simp only [decide_eq_true_eq]
    exact ⟨fun ha => ⟨a, hw₀, ha⟩, fun ⟨a', ha', h⟩ => enc.injective (ha'.trans hw₀.symm) ▸ h⟩
  by_cases hshort : w.length < 2
  · obtain ⟨hrunsS, haccS⟩ := findMax_short hfm (w := w) (Ttot := Ttot)
      (by dsimp only [Ttot]; omega) hshort
    refine ⟨fun coins hc => ⟨(hrunsS coins hc).1, (hrunsS coins hc).2.trans (Nat.zero_le _)⟩, ?_⟩
    rw [haccS]
    have hgo : ∀ (u : List Bool) (_ : u.length < 2), enc a = u →
        (a ∈ A ↔ (match u with | [] => b0 | [false] => b10 | [true] => b11 | _ => false) = true) :=
      fun u hl hu => by
        rcases u with _ | ⟨bFirst, _ | ⟨_, _⟩⟩
        · exact hmem_dec hu
        · cases bFirst <;> exact hmem_dec hu
        · simp only [List.length_cons] at hl; omega
    exact hgo w hshort hw_def.symm
  · have hw : 2 ≤ w.length := by omega
    set L := Nat.size (w.length - 1)
    let rootCfg : RandomAccessAltCfg (K + 2) C.State :=
      findMaxExitCfg C.M.q₀ ⟨0, by omega⟩ L w.length (6 * L + 4)
    have hroot_valid : ValidEnvCfg K 0 L w.length Fin.elim0 rootCfg :=
      ⟨rfl, fun _ => rfl, rfl, fun _ => by simp only [rootCfg, findMaxExitCfg, ↓reduceIte],
        fun r => r.elim0, fun j hj => ⟨rfl, fun _ => by
          simp only [rootCfg, findMaxExitCfg,
            show j ≠ ⟨0, by omega⟩ from Fin.ne_of_val_ne (by dsimp only; omega), ↓reduceIte]⟩⟩
    have hTge : (6 * L + 4) + (C.cL * L + C.c0) ≤ Ttot := by
      have hL_le : L ≤ Nat.log2 w.length + 1 :=
        Nat.size_le.mpr (lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_log2_self)
      dsimp only [Ttot]; nlinarith [Nat.mul_le_mul_left (C.cL + 6) hL_le]
    have hseq := (findMax_prefix hfm hw : DetExRun M w (6 * L + 4) M.initCfg
        (rootCfg.mapState Sum.inr)).seq_spec hTge
      (C.embed_spec M Sum.inr (fun _ => rfl) (fun _ _ _ _ _ => rfl) hw rfl hroot_valid le_rfl)
    refine ⟨fun coins hc => ⟨(hseq.1 coins hc).1,
      (hseq.1 coins hc).2.trans (by split_ifs <;> omega)⟩, ?_⟩
    rw [hseq.2, hφ a (hw_def ▸ hw),
      (by simpa only [↓reduceIte] using NNF.eval_ofBoundedFormula hw true φ Fin.elim0 :
        ψ.eval w hw Fin.elim0 ↔ _),
      Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → _) Empty.elim,
      Subsingleton.elim (default : Fin 0 → _) Fin.elim0]
    exact Iff.rfl

end FOToMachine

end Cslib.Complexity
