/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy.Arena
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy.Zielonka
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.OrderIsoNat

/-!
# Jurdziński Small Parity Progress Measures and `NP ∩ coNP` Certificates

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of Jurdziński small parity progress measures, reverse-lexicographic progress
verification, finite-digraph no-odd-cycle measure construction, and computable polynomial-bit
`NP ∩ coNP` certificates for finite parity games ([Jurdzinski1998], [Jurdzinski2000]).

## Main definitions

* `Cslib.Automata.Omega.tupleEqAbove`, `Cslib.Automata.Omega.tupleLtAbove`,
  `Cslib.Automata.Omega.tupleLeAbove`: reverse-lexicographic tuple order above priority `p`.
* `Cslib.Automata.Omega.ProgStep`, `Cslib.Automata.Omega.progStepBool`: one-step Jurdziński
  edge progress relation and its computable Boolean evaluator.
* `Cslib.Automata.Omega.SmallMeasure`, `Cslib.Automata.Omega.SmallMeasure.valAt`,
  `Cslib.Automata.Omega.ParityGame.IsSmallProgressMeasure`,
  `Cslib.Automata.Omega.ParityGame.IsStrategyMeasure`: small progress measures and local
  strategy witnesses.
* `Cslib.Automata.Omega.ParityGame.verifyEvenCert`,
  `Cslib.Automata.Omega.ParityGame.verifyOddCert`: computable polynomial-bit certificate verifiers.

## Main results

* `Cslib.Automata.Omega.progStepBool_eq_true_iff`: exact soundness/completeness of `progStepBool`.
* `Cslib.Automata.Omega.ParityGame.evenWinsPlay_of_bounded_progStep`: soundness of bounded
  progress-step sequences via reverse-lexicographic well-foundedness.
* `Cslib.Automata.Omega.ParityGame.posWinsEvenFrom_iff_strategyMeasure`,
  `Cslib.Automata.Omega.ParityGame.mem_winEven_iff_smallProgressMeasure`: exact Jurdziński
  small progress measure characterizations.
* `Cslib.Automata.Omega.ParityGame.witness_certificate_dichotomy`: `NP ∩ coNP` short-certificate
  dichotomy with `|V| * (h * ⌈log₂(|V| + 1)⌉ + 1)` bit-length ceiling.

## References

* [Jurdzinski1998]
* [Jurdzinski2000]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Automata.Omega

open Finset

/-! ### Reverse-lexicographic tuple order and `ProgStep` -/

/-- Agreement of `h`-tuples on all odd-priority coordinates `2 * i + 1 ≥ p`. -/
@[expose] def tupleEqAbove {h : ℕ} (p : ℕ) (x y : Fin h → ℕ) : Prop :=
  ∀ i : Fin h, p ≤ 2 * i.val + 1 → x i = y i

/-- Strict reverse-lexicographic inequality `x <_p y` on coordinates `2 * i + 1 ≥ p`. -/
@[expose] def tupleLtAbove {h : ℕ} (p : ℕ) (x y : Fin h → ℕ) : Prop :=
  ∃ i : Fin h, p ≤ 2 * i.val + 1 ∧ x i < y i ∧ ∀ j : Fin h, i < j → x j = y j

/-- Weak reverse-lexicographic inequality `x ≤_p y` on coordinates `2 * i + 1 ≥ p`. -/
@[expose] def tupleLeAbove {h : ℕ} (p : ℕ) (x y : Fin h → ℕ) : Prop :=
  tupleEqAbove p x y ∨ tupleLtAbove p x y

/-- Jurdziński one-step edge progress relation (`none` represents the losing sentinel `⊤`)
([Jurdzinski2000]). -/
@[expose] def ProgStep {h : ℕ} (p : ℕ) : Option (Fin h → ℕ) → Option (Fin h → ℕ) → Prop
  | none, _ => True
  | some _, none => False
  | some x, some y => if p % 2 = 0 then tupleLeAbove p y x else tupleLtAbove p y x

/-- Computable Boolean evaluator for `ProgStep p a b`. -/
@[expose] def progStepBool {h : ℕ} (p : ℕ) : Option (Fin h → ℕ) → Option (Fin h → ℕ) → Bool
  | none, _ => true
  | some _, none => false
  | some x, some y =>
    let lt := (List.finRange h).any fun i =>
      decide (p ≤ 2 * i.val + 1 ∧ y i < x i) &&
        (List.finRange h).all fun j => decide (i < j → y j = x j)
    if p % 2 = 0 then
      lt || (List.finRange h).all fun i => decide (p ≤ 2 * i.val + 1 → y i = x i)
    else lt

/-- Exact equivalence between `progStepBool` and `ProgStep`. -/
@[simp] theorem progStepBool_eq_true_iff {h : ℕ} (p : ℕ) (a b : Option (Fin h → ℕ)) :
    progStepBool p a b = true ↔ ProgStep p a b := by
  fun_cases progStepBool p a b with
  | case1 => simp [ProgStep]
  | case2 => simp [ProgStep]
  | case3 x y lt hp =>
    simp only [ProgStep, hp, lt, ↓reduceIte, tupleLeAbove, tupleLtAbove, tupleEqAbove,
      Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, true_imp_iff,
      Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]
    exact or_comm
  | case4 x y lt hp =>
    simp only [ProgStep, hp, lt, ↓reduceIte, tupleLtAbove, List.any_eq_true, List.mem_finRange,
      true_and, true_imp_iff, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]

/-- Jurdziński small progress measure assigning each vertex `none` or `Fin h → Fin (|V| + 1)`. -/
abbrev SmallMeasure (V : Type*) [Fintype V] (h : ℕ) : Type _ :=
  V → Option (Fin h → Fin (Fintype.card V + 1))

/-- Cast a bounded tuple in `SmallMeasure V h` to `Option (Fin h → ℕ)`. -/
@[expose] def SmallMeasure.valAt {V : Type*} [Fintype V] {h : ℕ}
    (μ : SmallMeasure V h) (u : V) : Option (Fin h → ℕ) :=
  (μ u).map fun f i => (f i).val

/-- Monotonicity of `tupleLeAbove` in the priority threshold. -/
theorem tupleLeAbove_mono {h : ℕ} {p q : ℕ} (hpq : p ≤ q) {x y : Fin h → ℕ}
    (hLe : tupleLeAbove p x y) : tupleLeAbove q x y := by
  rcases hLe with hEq | ⟨i, hip, hxy, hhi⟩
  · exact Or.inl fun j hj => hEq j (le_trans hpq hj)
  · by_cases hiq : q ≤ 2 * i.val + 1
    · exact Or.inr ⟨i, hiq, hxy, hhi⟩
    · exact Or.inl fun j hj => hhi j (Fin.lt_def.mpr (by omega))

private theorem not_inf_tupleLtAbove {h : ℕ} {p : ℕ} {valOf : ℕ → Fin h → ℕ} {N : ℕ}
    (hmono : ∀ k ≥ N, tupleLeAbove p (valOf (k + 1)) (valOf k))
    (hstrict : ∀ M ≥ N, ∃ k ≥ M, tupleLtAbove p (valOf (k + 1)) (valOf k)) : False := by
  induction h generalizing N with
  | zero =>
    obtain ⟨_, _, i, _⟩ := hstrict N le_rfl
    exact i.elim0
  | succ h ih =>
    by_cases hp : p ≤ 2 * h + 1
    · have hlast_le : ∀ k ≥ N, valOf (k + 1) (Fin.last h) ≤ valOf k (Fin.last h) := fun k hk => by
        rcases hmono k hk with hEq | ⟨i, _, hlt, hhi⟩
        · exact le_of_eq (hEq (Fin.last h) (by simpa using hp))
        · by_cases hi : i = Fin.last h
          · exact le_of_lt (hi ▸ hlt)
          · exact le_of_eq (hhi (Fin.last h) (lt_of_le_of_ne i.le_last hi))
      obtain ⟨d₁, hd₁⟩ := WellFoundedLT.antitone_chain_condition
        (antitone_nat_of_succ_le (f := fun d => valOf (N + d) (Fin.last h))
          fun d => hlast_le (N + d) (Nat.le_add_right N d))
      let N₁ := N + d₁
      have hN₁ : N ≤ N₁ := Nat.le_add_right N d₁
      have hlast_eq : ∀ k ≥ N₁, valOf (k + 1) (Fin.last h) = valOf k (Fin.last h) := fun k hk => by
        have h1 := hd₁ (k + 1 - N) (by omega)
        have h2 := hd₁ (k - N) (by omega)
        rw [Nat.add_sub_of_le (by omega)] at h1 h2
        exact h1.symm.trans h2
      have hlt_cast : ∀ {k}, k ≥ N₁ → tupleLtAbove p (valOf (k + 1)) (valOf k) →
          tupleLtAbove p (fun i : Fin h => valOf (k + 1) i.castSucc)
            (fun i : Fin h => valOf k i.castSucc) := fun {k} hk ⟨i, hi, hlt, hhi⟩ => by
        refine Fin.lastCases (fun hlt' _ _ => ?_) (fun j hlt' hj hhi' => ?_) i hlt hi hhi
        · exact absurd (hlast_eq k hk) (ne_of_lt hlt')
        · exact ⟨j, hj, hlt',
            fun j' hjj' => hhi' j'.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hjj')⟩
      refine ih (valOf := fun k i => valOf k i.castSucc) (N := N₁) (fun k hk => ?_) (fun M hM => ?_)
      · rcases hmono k (le_trans hN₁ hk) with hEq | hLt
        · exact Or.inl fun i hi => hEq i.castSucc hi
        · exact Or.inr (hlt_cast hk hLt)
      · obtain ⟨k, hkM, hLt⟩ := hstrict M (le_trans hN₁ hM)
        exact ⟨k, hkM, hlt_cast (le_trans hM hkM) hLt⟩
    · obtain ⟨_, _, i, hi, _⟩ := hstrict N le_rfl
      have := i.isLt
      omega

private theorem tupleLtAbove_of_progStep_odd {h : ℕ} {i₀ : ℕ} {x y : Fin h → ℕ}
    (hStep : ProgStep (2 * i₀ + 1) (some x) (some y)) :
    tupleLtAbove (2 * i₀ + 1) y x := by
  have hodd : (2 * i₀ + 1) % 2 ≠ 0 := by omega
  simpa only [ProgStep, hodd, ↓reduceIte] using hStep

private theorem tupleLeAbove_of_progStep_le {h : ℕ} {p i₀ : ℕ} (hpi : p ≤ 2 * i₀ + 1)
    {x y : Fin h → ℕ} (hStep : ProgStep p (some x) (some y)) :
    tupleLeAbove (2 * i₀ + 1) y x := by
  simp only [ProgStep] at hStep
  split_ifs at hStep
  · exact tupleLeAbove_mono hpi hStep
  · exact tupleLeAbove_mono hpi (Or.inr hStep)

/-! ### Finite-digraph `NoOddCycle` and progress-measure construction -/

private inductive PathIn {V : Type*} (W : Finset V) (E : V → V → Prop) :
    V → List V → V → Prop
  | nil {u : V} : u ∈ W → PathIn W E u [] u
  | cons {u v w : V} {l : List V} :
      u ∈ W → E u v → PathIn W E v l w → PathIn W E u (u :: l) w

private theorem PathIn.mem_left {V : Type*} {W : Finset V} {E : V → V → Prop}
    {u w : V} {l : List V} (h : PathIn W E u l w) : u ∈ W := by
  cases h <;> assumption

private theorem PathIn.forall_mem {V : Type*} {W : Finset V} {E : V → V → Prop}
    {P : V → Prop} (hP : ∀ u v, u ∈ W → E u v → P u)
    {u w : V} {l : List V} (h : PathIn W E u l w) : ∀ x ∈ l, P x := by
  induction h with
  | nil _ => intro _ hx; cases hx
  | cons hu he _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hP _ _ hu he
    · exact ih x hm

private theorem PathIn.mono {V : Type*} {W₁ W₂ : Finset V} {E₁ E₂ : V → V → Prop}
    (hW : W₁ ⊆ W₂) (hE : ∀ u v, u ∈ W₁ → v ∈ W₁ → E₁ u v → E₂ u v)
    {u w : V} {l : List V} (h : PathIn W₁ E₁ u l w) : PathIn W₂ E₂ u l w := by
  induction h with
  | nil hu => exact .nil (hW hu)
  | cons hu he hrest ih => exact .cons (hW hu) (hE _ _ hu hrest.mem_left he) ih

private def NoOddCycle {V : Type*} (W : Finset V) (E : V → V → Prop) (prio : V → ℕ) : Prop :=
  ∀ (u : V) (l : List V), PathIn W E u l u → l ≠ [] →
    ∃ p : ℕ, Even p ∧ (∃ v ∈ l, prio v = p) ∧ ∀ v ∈ l, prio v ≤ p

private theorem PathIn.take_before {V : Type*} {W : Finset V} {E : V → V → Prop} {x : V}
    {c d : V} {M : List V} (hM : PathIn W E c M d) :
    ∀ (m s : List V), M = m ++ x :: s → PathIn W E c m x := by
  induction hM with
  | nil _ => intro m s hm; cases m <;> simp at hm
  | cons ha hae _ ihr =>
    intro m s hm
    cases m with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj hm
      exact .nil ha
    | cons y ys =>
      obtain ⟨rfl, hys⟩ := List.cons.inj hm
      exact .cons ha hae (ihr ys s hys)

private theorem PathIn.extract_cycle {V : Type*} {W : Finset V} {E : V → V → Prop} {x : V}
    {a b : V} {L : List V} (hp : PathIn W E a L b) :
    ∀ (pre mid suf : List V), L = pre ++ x :: (mid ++ x :: suf) →
      PathIn W E x (x :: mid) x := by
  induction hp with
  | nil _ => intro pre mid suf h; simp at h
  | cons hu he hrest ih =>
    intro pre mid suf h
    cases pre with
    | nil =>
      obtain ⟨rfl, hrest_eq⟩ := List.cons.inj h
      exact .cons hu he (hrest.take_before mid suf hrest_eq)
    | cons y ys => exact ih ys mid suf (List.cons.inj h).2

private theorem PathIn.count_filter_le_of_no_top_cycle {V : Type*}
    {W : Finset V} {E : V → V → Prop} {prio : V → ℕ} {pTop : ℕ}
    (hodd : Odd pTop) (hbd : ∀ u ∈ W, prio u ≤ pTop) (hno : NoOddCycle W E prio)
    {u w : V} {l : List V} (h : PathIn W E u l w) :
    (l.filter fun x => decide (prio x = pTop)).length ≤
      (W.filter fun x => prio x = pTop).card := by
  classical
  have hnd : (l.filter fun x => decide (prio x = pTop)).Nodup :=
    List.nodup_iff_sublist.mpr fun x hsub => by
      obtain ⟨pre, mid, suf, hl_eq⟩ :=
        (hsub.trans List.filter_sublist).exists_eq_append_cons_append_cons
      have hcyc := h.extract_cycle pre mid suf hl_eq
      obtain ⟨p, hp_ev, ⟨v, hv, hvp⟩, hle⟩ := hno x (x :: mid) hcyc (List.cons_ne_nil _ _)
      have h1 : pTop ≤ p :=
        of_decide_eq_true (List.mem_filter.mp (hsub.subset List.mem_cons_self)).2 ▸
          hle x List.mem_cons_self
      have h2 : p ≤ pTop := hvp ▸ hbd v (hcyc.forall_mem (fun _ _ hu _ => hu) v hv)
      exact (Nat.not_odd_iff_even.mpr hp_ev) ((le_antisymm h2 h1) ▸ hodd)
  refine (List.toFinset_card_of_nodup hnd).symm ▸ card_le_card fun x hx => ?_
  obtain ⟨hxl, hxp⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
  exact mem_filter.mpr ⟨h.forall_mem (fun _ _ hu _ => hu) x hxl, of_decide_eq_true hxp⟩

private theorem exists_maxTopCount {V : Type*} (W : Finset V) (E : V → V → Prop) (prio : V → ℕ)
    (pTop : ℕ) (hodd : Odd pTop) (hbd : ∀ u ∈ W, prio u ≤ pTop) (hno : NoOddCycle W E prio) :
    ∃ m : V → ℕ,
      (∀ u : V, m u ≤ (W.filter fun w => prio w = pTop).card) ∧
      (∀ {u v : V}, u ∈ W → v ∈ W → E u v →
        (prio u = pTop → m v < m u) ∧ (prio u ≠ pTop → m v ≤ m u)) := by
  classical
  let Wtop := W.filter fun w => prio w = pTop
  let countTop (l : List V) : ℕ := (l.filter fun x => decide (prio x = pTop)).length
  let reach (u : V) : Finset ℕ :=
    (range (Wtop.card + 1)).filter fun c => ∃ w l, PathIn W E u l w ∧ countTop l = c
  let m (u : V) : ℕ := (reach u).sup id
  have hm_ge : ∀ {u w : V} {l : List V}, PathIn W E u l w → countTop l ≤ m u := fun hp =>
    le_sup (f := id) (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (hp.count_filter_le_of_no_top_cycle hodd hbd hno)),
        _, _, hp, rfl⟩)
  refine ⟨m, fun u => Finset.sup_le fun c hc =>
      Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hc).1), fun {u v} hu hv he => ?_⟩
  have h0 : 0 ∈ reach v := mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), v, [], .nil hv, rfl⟩
  obtain ⟨c, hc, hce⟩ := exists_mem_eq_sup (reach v) ⟨0, h0⟩ id
  obtain ⟨w, l, hp, hcnt⟩ := (mem_filter.mp hc).2
  have hge := hm_ge (.cons hu he hp)
  have hmv : m v = countTop l := hce.trans hcnt.symm
  refine ⟨fun hpu => Nat.lt_of_succ_le (hmv ▸ (by simpa [countTop, hpu] using hge)),
    fun hpu => hmv ▸ (by simpa [countTop, hpu] using hge)⟩

private theorem noOddCycle_restrict_lt {V : Type*} {W Wc : Finset V} {E : V → V → Prop}
    {prio : V → ℕ} {h : ℕ} (hsub : Wc ⊆ W) (hno : NoOddCycle W E prio) :
    NoOddCycle Wc (fun u v => E u v ∧ prio u < 2 * h)
      (fun u => if prio u < 2 * h then prio u else 0) := fun u l hpl hne => by
  have hlt := hpl.forall_mem (fun _ _ _ he => he.2)
  obtain ⟨p, hp_ev, ⟨v, hv, hvp⟩, hbd⟩ := hno u l (hpl.mono hsub fun _ _ _ _ he => he.1) hne
  exact ⟨p, hp_ev, ⟨v, hv, by dsimp only; rw [ite_eq_left (hlt v hv)]; exact hvp⟩,
    fun x hx => by dsimp only; rw [ite_eq_left (hlt x hx)]; exact hbd x hx⟩

private theorem tupleLtAbove_snoc_of_lt {h B : ℕ} {p : ℕ} (hp : p < 2 * (h + 1))
    {fu fv : Fin h → Fin B} {mu mv : Fin B} (hlt : mv.val < mu.val) :
    tupleLtAbove p (fun i => (Fin.snoc (α := fun _ => Fin B) fv mv i).val)
      (fun i => (Fin.snoc (α := fun _ => Fin B) fu mu i).val) :=
  ⟨Fin.last h, by simp; omega, by simpa [Fin.snoc_last] using hlt,
    fun j hj => absurd hj (not_lt.mpr j.le_last)⟩

private theorem progStep_snoc_of_eq {h B : ℕ} {p : ℕ} {fu fv : Fin h → Fin B}
    {mu mv : Fin B} (hmeq : mv.val = mu.val)
    (hstep : ProgStep p (some fun i => (fu i).val) (some fun i => (fv i).val)) :
    ProgStep p (some fun i => (Fin.snoc (α := fun _ => Fin B) fu mu i).val)
      (some fun i => (Fin.snoc (α := fun _ => Fin B) fv mv i).val) := by
  have liftEq : tupleEqAbove p (fun i => (fv i).val) (fun i => (fu i).val) →
      tupleEqAbove p (fun i => (Fin.snoc (α := fun _ => Fin B) fv mv i).val)
        (fun i => (Fin.snoc (α := fun _ => Fin B) fu mu i).val) :=
    fun hEq i hi => Fin.lastCases (fun _ => by simpa [Fin.snoc_last] using hmeq)
      (fun j hj => by simpa [Fin.snoc_castSucc] using hEq j hj) i hi
  have liftLt : tupleLtAbove p (fun i => (fv i).val) (fun i => (fu i).val) →
      tupleLtAbove p (fun i => (Fin.snoc (α := fun _ => Fin B) fv mv i).val)
        (fun i => (Fin.snoc (α := fun _ => Fin B) fu mu i).val) :=
    fun ⟨i', hi', hlt', hhi'⟩ => ⟨i'.castSucc, hi', by simpa [Fin.snoc_castSucc] using hlt',
      fun j hj => Fin.lastCases (fun _ => by simpa [Fin.snoc_last] using hmeq)
        (fun j' hj' => by
          simpa [Fin.snoc_castSucc] using hhi' j' (Fin.castSucc_lt_castSucc_iff.mp hj')) j hj⟩
  simp only [ProgStep] at hstep ⊢
  split_ifs at hstep ⊢
  · exact hstep.imp liftEq liftLt
  · exact liftLt hstep

private theorem progStep_snoc_edge {h B : ℕ} {p : ℕ} (hp : p < 2 * (h + 1))
    {fu fv : Fin h → Fin B} {mu mv : Fin B}
    (hodd_lt : p = 2 * h + 1 → mv.val < mu.val)
    (hother_le : p ≠ 2 * h + 1 → mv.val ≤ mu.val)
    (hlo : mv.val = mu.val → p < 2 * h →
      ProgStep p (some fun i => (fu i).val) (some fun i => (fv i).val)) :
    ProgStep p (some fun i => (Fin.snoc (α := fun _ => Fin B) fu mu i).val)
      (some fun i => (Fin.snoc (α := fun _ => Fin B) fv mv i).val) := by
  by_cases hpu_top : p = 2 * h + 1
  · simp only [ProgStep, show p % 2 ≠ 0 by omega, ↓reduceIte]
    exact tupleLtAbove_snoc_of_lt hp (hodd_lt hpu_top)
  · rcases lt_or_eq_of_le (hother_le hpu_top) with hlt | hmeq
    · simp only [ProgStep]
      split_ifs
      · exact Or.inr (tupleLtAbove_snoc_of_lt hp hlt)
      · exact tupleLtAbove_snoc_of_lt hp hlt
    · by_cases hpu_eq : p = 2 * h
      · simp only [ProgStep, show p % 2 = 0 by omega, ↓reduceIte]
        refine Or.inl fun i hi => Fin.lastCases (fun _ => by simpa [Fin.snoc_last] using hmeq)
          (fun j hj => by have := j.isLt; simp only [Fin.val_castSucc] at hj; omega) i hi
      · exact progStep_snoc_of_eq hmeq (hlo hmeq (by omega))

private theorem snoc_cap {V : Type*} [Fintype V] {h : ℕ}
    {W : Finset V} {prio : V → ℕ} {m : V → ℕ} {u : V}
    {f₀ : Fin h → Fin (Fintype.card V + 1)} {mFin_u : Fin (Fintype.card V + 1)}
    (hm_val : mFin_u.val = m u)
    (hm_le : m u ≤ (W.filter fun w : V => prio w = 2 * h + 1).card)
    (hlo_cap : ∀ j : Fin h, (f₀ j).val ≤
      ((W.filter fun w => m w = m u).filter fun w =>
        (if prio w < 2 * h then prio w else 0) = 2 * j.val + 1).card)
    (i : Fin (h + 1)) :
    (Fin.snoc (α := fun _ => Fin (Fintype.card V + 1)) f₀ mFin_u i).val ≤
      (W.filter fun w : V => prio w = 2 * i.val + 1).card := by
  refine Fin.lastCases (by simpa [Fin.snoc_last, hm_val] using hm_le) (fun j => ?_) i
  simp only [Fin.snoc_castSucc, Fin.val_castSucc]
  refine le_trans (hlo_cap j) (card_le_card fun w hw => ?_)
  obtain ⟨hwc, hwp⟩ := mem_filter.mp hw
  have hlt : prio w < 2 * h := by
    by_contra hge
    rw [ite_eq_right hge] at hwp
    omega
  rw [ite_eq_left hlt] at hwp
  exact mem_filter.mpr ⟨(mem_filter.mp hwc).1, hwp⟩

private theorem exists_progress_measure_slice {V : Type*} [Fintype V] {h : ℕ}
    {W : Finset V} {E : V → V → Prop} {prio : V → ℕ} {m : V → ℕ} (hno : NoOddCycle W E prio)
    (ih : ∀ (Wc : Finset V) (Ec : V → V → Prop) (prio' : V → ℕ),
      (∀ u ∈ Wc, prio' u < 2 * h) → NoOddCycle Wc Ec prio' →
      ∃ μ : SmallMeasure V h,
        (∀ u, (μ u).isSome ↔ u ∈ Wc) ∧
        (∀ (u : V) (f : Fin h → Fin (Fintype.card V + 1)) (i : Fin h),
          μ u = some f → (f i).val ≤ (Wc.filter fun w : V => prio' w = 2 * i.val + 1).card) ∧
        (∀ u ∈ Wc, ∀ v ∈ Wc, Ec u v → ProgStep (prio' u) (μ.valAt u) (μ.valAt v)))
    (c : ℕ) :
    let prio' : V → ℕ := fun u => if prio u < 2 * h then prio u else 0
    let Wc := W.filter fun w => m w = c
    ∃ μ_c : SmallMeasure V h,
      (∀ u, (μ_c u).isSome ↔ u ∈ Wc) ∧
      (∀ (u : V) (f : Fin h → Fin (Fintype.card V + 1)) (i : Fin h),
        μ_c u = some f → (f i).val ≤ (Wc.filter fun w : V => prio' w = 2 * i.val + 1).card) ∧
      (∀ u ∈ Wc, ∀ v ∈ Wc, (E u v ∧ prio u < 2 * h) →
        ProgStep (prio' u) (μ_c.valAt u) (μ_c.valAt v)) := by
  classical
  intro prio' Wc
  by_cases hh : h = 0
  · subst hh
    exact ⟨fun u => if u ∈ Wc then some Fin.elim0 else none,
      fun u => by by_cases hu : u ∈ Wc <;> simp [hu],
      fun _ _ i => i.elim0, fun _ _ _ _ ⟨_, hlt⟩ => absurd hlt (Nat.not_lt_zero _)⟩
  · exact ih Wc (fun u v => E u v ∧ prio u < 2 * h) prio'
      (fun u _ => by dsimp only [prio']; split_ifs <;> omega)
      (noOddCycle_restrict_lt (filter_subset _ W) hno)

private theorem exists_progress_measure_of_noOddCycle {V : Type*} [Fintype V] :
    ∀ (h : ℕ) (W : Finset V) (E : V → V → Prop) (prio : V → ℕ),
      (∀ u ∈ W, prio u < 2 * h) →
      NoOddCycle W E prio →
      ∃ μ : SmallMeasure V h,
        (∀ u, (μ u).isSome ↔ u ∈ W) ∧
        (∀ (u : V) (f : Fin h → Fin (Fintype.card V + 1)) (i : Fin h),
          μ u = some f → (f i).val ≤ (W.filter fun w : V => prio w = 2 * i.val + 1).card) ∧
        (∀ u ∈ W, ∀ v ∈ W, E u v → ProgStep (prio u) (μ.valAt u) (μ.valAt v)) := by
  classical
  intro h
  induction h with
  | zero =>
    intro W E prio hPrio _
    have hW : W = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by have := hPrio u hu; omega
    subst hW
    exact ⟨fun _ => none, fun _ => by simp, fun _ _ _ hnone => (by cases hnone),
      fun _ hmem => absurd hmem (notMem_empty _)⟩
  | succ h ih =>
    intro W E prio hPrio hno
    obtain ⟨m, hm_le, hm_edge⟩ := exists_maxTopCount W E prio (2 * h + 1) ⟨h, rfl⟩
      (fun u hu => by have := hPrio u hu; omega) hno
    choose μlo hμlo_some hμlo_cap hμlo_step using
      fun c => exists_progress_measure_slice (m := m) hno ih c
    let mFin (u : V) : Fin (Fintype.card V + 1) :=
      ⟨m u, Nat.lt_succ_of_le (le_trans (hm_le u) (card_le_univ _))⟩
    let μ : SmallMeasure V (h + 1) := fun u =>
      if u ∈ W then (μlo (m u) u).map fun f => Fin.snoc f (mFin u) else none
    have hμ_eq : ∀ u ∈ W, ∃ f : Fin h → Fin (Fintype.card V + 1),
        μlo (m u) u = some f ∧ μ u = some (Fin.snoc f (mFin u)) := fun u hu => by
      obtain ⟨f, hval⟩ :=
        Option.isSome_iff_exists.mp ((hμlo_some (m u) u).mpr (mem_filter.mpr ⟨hu, rfl⟩))
      exact ⟨f, hval, by simp only [μ, hu, ↓reduceIte, hval, Option.map_some]⟩
    refine ⟨μ, fun u => ?_, fun u f i huf => ?_, fun u hu v hv he => ?_⟩
    · by_cases hu : u ∈ W
      · obtain ⟨_, _, hμu⟩ := hμ_eq u hu
        simp [hu, hμu]
      · simp [μ, hu]
    · by_cases hu : u ∈ W
      · obtain ⟨f₀, hlo_eq, hμu⟩ := hμ_eq u hu
        obtain rfl : f = Fin.snoc f₀ (mFin u) := Option.some.inj (huf.symm.trans hμu)
        exact snoc_cap rfl (hm_le u) (fun j => hμlo_cap (m u) u f₀ j hlo_eq) i
      · simp only [μ, hu, ↓reduceIte, reduceCtorEq] at huf
    · obtain ⟨fu, hfu_lo, hμu⟩ := hμ_eq u hu
      obtain ⟨fv, hfv_lo, hμv⟩ := hμ_eq v hv
      simp only [SmallMeasure.valAt, hμu, hμv, Option.map_some]
      refine progStep_snoc_edge (hPrio u hu) (hm_edge hu hv he).1 (hm_edge hu hv he).2
        fun hmeq hpu_lt => ?_
      have hstep_lo := hμlo_step (m u) u (mem_filter.mpr ⟨hu, rfl⟩)
        v (mem_filter.mpr ⟨hv, hmeq⟩) ⟨he, hpu_lt⟩
      dsimp only at hstep_lo
      rw [ite_eq_left hpu_lt] at hstep_lo
      have hlo_v : μlo (m u) v = some fv := by rwa [← show m v = m u from hmeq]
      simpa only [SmallMeasure.valAt, hfu_lo, hlo_v, Option.map_some] using hstep_lo

private theorem PathIn.getElem_chain {V : Type*} {W : Finset V} {E : V → V → Prop}
    {a b : V} {L : List V} (hL : PathIn W E a L b) :
    (∀ i : ℕ, (hi : i < L.length) →
      E (L[i]'hi) (if h' : i + 1 < L.length then L[i + 1]'h' else b)) ∧
    ∀ (hLne : L ≠ []), L[0]'(List.length_pos_of_ne_nil hLne) = a := by
  induction hL with
  | nil _ => exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun h => absurd rfl h⟩
  | @cons _ _ _ l_tl _ he hrest ih =>
    refine ⟨fun i hi => ?_, fun _ => rfl⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      split_ifs with h1
      · have hne : l_tl ≠ [] := fun hnil => by simp [hnil] at h1
        simpa only [List.getElem_cons_succ, ih.2 hne] using he
      · cases hrest with
        | nil _ => exact he
        | cons _ _ _ => simp only [List.length_cons] at h1; omega
    | succ i =>
      have hrec := ih.1 i (Nat.lt_of_succ_lt_succ hi)
      split_ifs with h1
      · simpa only [List.getElem_cons_succ, Nat.lt_of_succ_lt_succ h1, ↓reduceDIte] using hrec
      · have h1' : ¬ (i + 1 < l_tl.length) := fun hc => h1 (Nat.succ_lt_succ hc)
        simpa only [List.getElem_cons_succ, h1', ↓reduceDIte] using hrec

private theorem PathIn.cyclic_step {V : Type*} {W : Finset V} {E : V → V → Prop}
    {u : V} {l : List V} (hp : PathIn W E u l u) (hne : l ≠ []) (k : ℕ) :
    let hlen : 0 < l.length := List.length_pos_of_ne_nil hne
    E (l[k % l.length]'(Nat.mod_lt k hlen))
      (l[(k + 1) % l.length]'(Nat.mod_lt (k + 1) hlen)) := by
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
  have ⟨hch, h0⟩ := hp.getElem_chain
  have hstep := hch (k % l.length) (Nat.mod_lt k hlen)
  have hdiv := Nat.div_add_mod k l.length
  by_cases hlast : k % l.length + 1 < l.length
  · have hmod' : (k + 1) % l.length = k % l.length + 1 := by
      have : k + 1 = l.length * (k / l.length) + (k % l.length + 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
    simpa only [hlast, ↓reduceDIte, hmod'] using hstep
  · have hmod' : (k + 1) % l.length = 0 := by
      have := Nat.mod_lt k hlen
      have : k + 1 = l.length * (k / l.length + 1) := by rw [Nat.mul_succ]; omega
      rw [this, Nat.mul_mod_right]
    simpa only [hlast, ↓reduceDIte, hmod', h0 hne] using hstep

namespace ParityGame

/-! ### Progress measure soundness, completeness, and `NP ∩ coNP` certificates -/

/-- `μ` is a valid Jurdziński small parity progress measure with sharp odd-priority caps
([Jurdzinski2000]). -/
@[expose] def IsSmallProgressMeasure {V : Type*} [Fintype V] (G : ParityGame V) (h : ℕ)
    (μ : SmallMeasure V h) : Prop :=
  (∀ (u : V) (f : Fin h → Fin (Fintype.card V + 1)) (i : Fin h),
    μ u = some f → (f i).val ≤ (univ.filter fun w : V => G.prio w = 2 * i.val + 1).card) ∧
  ∀ u : V,
    if G.owner u = true then ∃ v : V, G.adj u v ∧ ProgStep (G.prio u) (μ.valAt u) (μ.valAt v)
    else ∀ v : V, G.adj u v → ProgStep (G.prio u) (μ.valAt u) (μ.valAt v)

/-- Local strategy progress witness for a candidate positional Even strategy `σ`. -/
@[expose] def IsStrategyMeasure {V : Type*} [Fintype V] (G : ParityGame V) (h : ℕ)
    (σ : PosStrategy V) (μ : SmallMeasure V h) : Prop :=
  ∀ u : V,
    if G.owner u = true then ProgStep (G.prio u) (μ.valAt u) (μ.valAt (σ u))
    else ∀ v : V, G.adj u v → ProgStep (G.prio u) (μ.valAt u) (μ.valAt v)

/-- Any play admitting bounded `h`-tuples obeying `ProgStep` at every edge is won by Even. -/
theorem evenWinsPlay_of_bounded_progStep {V : Type*} [Finite V] (G : ParityGame V) {h B : ℕ}
    {π : ℕ → V} (valOf : ℕ → Fin h → ℕ) (hval_lt : ∀ k : ℕ, ∀ j : Fin h, valOf k j < B)
    (hstep : ∀ k : ℕ, ProgStep (G.prio (π k)) (some (valOf k)) (some (valOf (k + 1)))) :
    G.EvenWinsPlay π := by
  have _ := hval_lt
  have : Fintype V := Fintype.ofFinite V
  rw [(G.evenWinsPlay_iff_limSup_and_not_odd π).2.2]
  rintro ⟨_, ⟨i₀, rfl⟩, hinf, N, hbd⟩
  exact not_inf_tupleLtAbove (p := 2 * i₀ + 1) (valOf := valOf) (N := N)
    (fun k hk => tupleLeAbove_of_progStep_le (hbd k hk) (hstep k))
    (fun M _ => by
      obtain ⟨k, hkM, hpk⟩ := hinf M
      exact ⟨k, hkM, tupleLtAbove_of_progStep_odd (hpk ▸ hstep k)⟩)

private theorem strategyMeasure_sound {V : Type*} [Fintype V] (G : ParityGame V) {h : ℕ}
    {σ : PosStrategy V} (hσ : G.IsLegalPos true σ)
    {μ : SmallMeasure V h} (hμ : G.IsStrategyMeasure h σ μ) {v₀ : V} (hv₀ : (μ v₀).isSome) :
    G.PosWinsEvenFrom σ v₀ := by
  refine ⟨hσ, fun τ hτ => ?_⟩
  let π := G.playOf σ.toHist τ v₀
  have hps_at : ∀ k : ℕ, ProgStep (G.prio (π k)) (μ.valAt (π k)) (μ.valAt (π (k + 1))) :=
    fun k => by
    have hloc := hμ (π k)
    by_cases ho : G.owner (π k) = true
    · rw [ite_eq_left ho] at hloc
      simpa only [π, G.playOf_posEven_succ σ τ v₀ k ho] using hloc
    · rw [ite_eq_right ho] at hloc
      exact hloc (π (k + 1)) (G.playOf_adj hσ.toHist hτ v₀ k)
  have hsome : ∀ k : ℕ, (μ (π k)).isSome := fun k => by
    induction k with
    | zero => exact hv₀
    | succ k ih =>
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp ih
      cases hk1 : μ (π (k + 1)) with
      | none =>
        have hps := hps_at k
        simp only [SmallMeasure.valAt, hf, hk1, Option.map_some, Option.map_none, ProgStep] at hps
      | some _ => rfl
  let valOf : ℕ → Fin h → ℕ := fun k =>
    match μ (π k) with
    | none => fun _ => 0
    | some f => fun i => (f i).val
  refine G.evenWinsPlay_of_bounded_progStep (B := Fintype.card V + 1) valOf
    (fun k j => by
      dsimp only [valOf]
      cases μ (π k) with
      | none => exact Nat.succ_pos _
      | some f => exact (f j).isLt)
    (fun k => ?_)
  have hAt : ∀ m, μ.valAt (π m) = some (valOf m) := fun m => by
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (hsome m)
    simp [SmallMeasure.valAt, valOf, hf]
  simpa only [hAt k, hAt (k + 1)] using hps_at k

private def shiftOddStrategy {V : Type*} [DecidableEq V] (f_any : V → V) (u v : V)
    (τ : HistStrategy V) : HistStrategy V :=
  fun h =>
    match h.val with
    | [] => v
    | [x] => if x = u then v else f_any x
    | _ :: a :: rest => τ ⟨a :: rest, List.cons_ne_nil a rest⟩

private theorem shiftOddStrategy_isLegal {V : Type*} [DecidableEq V] (G : ParityGame V)
    {f_any : V → V} (hf_any : ∀ x : V, G.adj x (f_any x)) {u v : V}
    (hOd : G.owner u = false → G.adj u v) {τ : HistStrategy V} (hτ : G.IsLegalHist false τ) :
    G.IsLegalHist false (shiftOddStrategy f_any u v τ) := by
  intro ⟨l, hl⟩ ho
  rcases l with _ | ⟨x, _ | ⟨a, rest⟩⟩
  · exact absurd rfl hl
  · simp only [List.getLast_singleton] at ho ⊢
    dsimp only [shiftOddStrategy]
    split_ifs with hxu
    · subst hxu
      exact hOd ho
    · exact hf_any x
  · exact hτ ⟨a :: rest, List.cons_ne_nil a rest⟩ (by simpa [List.getLast_cons] using ho)

private theorem shiftOddStrategy_playPrefix {V : Type*} [DecidableEq V] (G : ParityGame V)
    (f_any : V → V) (σ : PosStrategy V) (u v : V) (τ : HistStrategy V)
    (hEv : G.owner u = true → v = σ u) :
    ∀ k : ℕ,
      (G.playPrefix σ.toHist (shiftOddStrategy f_any u v τ) u (k + 1)).val =
        u :: (G.playPrefix σ.toHist τ v k).val
  | 0 => by
    change [u, if G.owner u = true then σ u else if u = u then v else f_any u] = [u, v]
    cases ho : G.owner u <;> simp [hEv, ho]
  | k + 1 => by
    set τ' := shiftOddStrategy f_any u v τ
    have ih := G.shiftOddStrategy_playPrefix f_any σ u v τ hEv k
    change (G.playPrefix σ.toHist τ' u (k + 1)).val = u :: (G.playPrefix σ.toHist τ v k).val at ih
    have hne := (G.playPrefix σ.toHist τ v k).property
    have hlast : G.playOf σ.toHist τ' u (k + 1) = G.playOf σ.toHist τ v k := by
      simp only [playOf, ih, List.getLast_cons hne]
    have hcons : τ' (G.playPrefix σ.toHist τ' u (k + 1)) = τ (G.playPrefix σ.toHist τ v k) := by
      rcases hq : G.playPrefix σ.toHist τ v k with ⟨_ | ⟨a, rest⟩, hql⟩
      · exact absurd rfl hql
      · dsimp only [τ', shiftOddStrategy]
        rw [ih, hq]
    change (G.playPrefix σ.toHist τ' u (k + 1)).val ++
        [if G.owner (G.playOf σ.toHist τ' u (k + 1)) = true
          then σ (G.playOf σ.toHist τ' u (k + 1))
          else τ' (G.playPrefix σ.toHist τ' u (k + 1))] =
      u :: ((G.playPrefix σ.toHist τ v k).val ++
        [if G.owner (G.playOf σ.toHist τ v k) = true
          then σ (G.playOf σ.toHist τ v k)
          else τ (G.playPrefix σ.toHist τ v k)])
    rw [ih, hlast, hcons, List.cons_append]

private theorem posWinsEvenFrom_step {V : Type*} {G : ParityGame V} {σ : PosStrategy V} {u : V}
    (hu : G.PosWinsEvenFrom σ u) :
    (G.owner u = true → G.PosWinsEvenFrom σ (σ u)) ∧
    (G.owner u = false → ∀ v : V, G.adj u v → G.PosWinsEvenFrom σ v) := by
  classical
  have hstep {v : V} (hEv : G.owner u = true → v = σ u)
      (hOd : G.owner u = false → G.adj u v) : G.PosWinsEvenFrom σ v := by
    choose f_any hf_any using G.sinkFree
    refine ⟨hu.1, fun τ hτ => ?_⟩
    set τ' := shiftOddStrategy f_any u v τ
    have hw := (G.evenWinsPlay_shift_iff (G.playOf σ.toHist τ' u) 1).mpr
      (hu.2 τ' (G.shiftOddStrategy_isLegal hf_any hOd hτ))
    have heq : (fun k => G.playOf σ.toHist τ' u (1 + k)) = G.playOf σ.toHist τ v :=
      funext fun k => by
      rw [Nat.add_comm]
      have hpref : (G.playPrefix σ.toHist τ' u (k + 1)).val =
          u :: (G.playPrefix σ.toHist τ v k).val :=
        G.shiftOddStrategy_playPrefix f_any σ u v τ hEv k
      simp only [playOf, hpref, List.getLast_cons (G.playPrefix σ.toHist τ v k).property]
    rwa [heq] at hw
  exact ⟨fun ho => hstep (fun _ => rfl) (fun h => absurd (ho.symm.trans h) Bool.false_ne_true.symm),
    fun ho _ hadj => hstep (fun h => absurd (ho.symm.trans h) Bool.false_ne_true) (fun _ => hadj)⟩

private theorem exists_legal_cyclic_play {V : Type*} (G : ParityGame V) {σ : PosStrategy V}
    {u : V} {l : List V} (hlen : 0 < l.length) (h0_eq : l[0]'hlen = u)
    (hstep_cycle : ∀ k : ℕ,
      let v := l[k % l.length]'(Nat.mod_lt k hlen)
      let w := l[(k + 1) % l.length]'(Nat.mod_lt (k + 1) hlen)
      if G.owner v = true then w = σ v else G.adj v w) :
    ∃ τ_leg : HistStrategy V, G.IsLegalHist false τ_leg ∧
      ∀ k : ℕ, G.playOf σ.toHist τ_leg u k = l[k % l.length]'(Nat.mod_lt k hlen) := by
  classical
  choose f_any hf_any using G.sinkFree
  let τ_leg : HistStrategy V := fun h =>
    let nxt := l[h.val.length % l.length]'(Nat.mod_lt _ hlen)
    if G.adj (h.val.getLast h.property) nxt then nxt else f_any (h.val.getLast h.property)
  have hlen_pref : ∀ k : ℕ, (G.playPrefix σ.toHist τ_leg u k).val.length = k + 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp only [playPrefix, List.length_append, List.length_singleton, ih]
  refine ⟨τ_leg, fun h _ => ?_, fun k => ?_⟩
  · dsimp only [τ_leg]
    split_ifs with hadj
    · exact hadj
    · exact hf_any _
  induction k with
  | zero => simp only [playOf_zero, Nat.zero_mod, h0_eq]
  | succ k ih =>
    have hst := hstep_cycle k
    by_cases ho : G.owner (G.playOf σ.toHist τ_leg u k) = true
    · rw [G.playOf_posEven_succ σ τ_leg u k ho, ih]
      rw [ih] at ho
      exact (by simpa only [ho, ↓reduceIte] using hst : _ = _).symm
    · rw [playOf_succ, ite_eq_right ho]
      rw [ih] at ho
      rw [ite_eq_right ho] at hst
      have hlast : (G.playPrefix σ.toHist τ_leg u k).val.getLast
          (G.playPrefix σ.toHist τ_leg u k).property = l[k % l.length]'(Nat.mod_lt k hlen) := ih
      change (if G.adj ((G.playPrefix σ.toHist τ_leg u k).val.getLast _)
          (l[(G.playPrefix σ.toHist τ_leg u k).val.length % l.length]'(Nat.mod_lt _ hlen))
        then l[(G.playPrefix σ.toHist τ_leg u k).val.length % l.length]'(Nat.mod_lt _ hlen)
        else f_any _) = _
      simp only [hlen_pref k, hlast]
      exact ite_eq_left hst

private theorem noOddCycle_of_posWinsEven {V : Type*} (G : ParityGame V) {σ : PosStrategy V}
    {W : Finset V} (hW : ∀ u ∈ W, G.PosWinsEvenFrom σ u) :
    NoOddCycle W (fun u v => if G.owner u = true then v = σ u else G.adj u v) G.prio := by
  intro u l hp hne
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
  obtain ⟨τ_leg, hτ_leg, hplay_leg⟩ :=
    G.exists_legal_cyclic_play hlen (hp.getElem_chain.2 hne) (fun k => hp.cyclic_step hne k)
  obtain ⟨p, hp_ev, hinf, N, hbd⟩ := (hW u hp.mem_left).2 τ_leg hτ_leg
  refine ⟨p, hp_ev, ?_, fun v hv => ?_⟩
  · obtain ⟨k, _, hpk⟩ := hinf 0
    exact ⟨l[k % l.length]'(Nat.mod_lt k hlen), List.getElem_mem _, hplay_leg k ▸ hpk⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hk : N * l.length + i ≥ N :=
      le_trans (Nat.le_mul_of_pos_right N hlen) (Nat.le_add_right _ _)
    have hmod : (N * l.length + i) % l.length = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    simpa only [hplay_leg, hmod] using hbd (N * l.length + i) hk

private theorem winEven_of_progress_step {V : Type*} [Fintype V] (G : ParityGame V) {h : ℕ}
    {μ : SmallMeasure V h} {v : V} (hv : (μ v).isSome)
    (hstep : ∀ u : V,
      if G.owner u = true then ∃ w : V, G.adj u w ∧ ProgStep (G.prio u) (μ.valAt u) (μ.valAt w)
      else ∀ w : V, G.adj u w → ProgStep (G.prio u) (μ.valAt u) (μ.valAt w)) :
    v ∈ G.winEven := by
  classical
  have hex_σ : ∀ u : V, ∃ w : V,
      G.owner u = true → G.adj u w ∧ ProgStep (G.prio u) (μ.valAt u) (μ.valAt w) := fun u => by
    by_cases ho : G.owner u = true
    · obtain ⟨w, hadj, hps⟩ := by simpa only [ho, ↓reduceIte] using hstep u
      exact ⟨w, fun _ => ⟨hadj, hps⟩⟩
    · exact ⟨u, fun hc => absurd hc ho⟩
  choose σ hσ using hex_σ
  have hstrat : G.IsStrategyMeasure h σ μ := fun u => by
    by_cases ho : G.owner u = true
    · simpa only [ho, ↓reduceIte] using (hσ u ho).2
    · have hu := hstep u
      rw [ite_eq_right ho] at hu ⊢
      exact hu
  exact (G.strategyMeasure_sound (fun u ho => (hσ u ho).1) hstrat hv).mem_winEven

private theorem exists_strategyMeasure_on_closed {V : Type*} [Fintype V] (G : ParityGame V)
    {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h) {σ : PosStrategy V} {W : Finset V}
    (hW : ∀ u ∈ W, G.PosWinsEvenFrom σ u)
    (hclosedE : ∀ u ∈ W, G.owner u = true → σ u ∈ W)
    (hclosedO : ∀ u ∈ W, G.owner u = false → ∀ w : V, G.adj u w → w ∈ W) :
    ∃ μ : SmallMeasure V h,
      (∀ u : V, (μ u).isSome ↔ u ∈ W) ∧
      (∀ (u : V) (f : Fin h → Fin (Fintype.card V + 1)) (i : Fin h),
        μ u = some f → (f i).val ≤ (univ.filter fun w : V => G.prio w = 2 * i.val + 1).card) ∧
      G.IsStrategyMeasure h σ μ := by
  classical
  obtain ⟨μ, hsome, hcap, hstep⟩ := exists_progress_measure_of_noOddCycle h W
    (fun u w => if G.owner u = true then w = σ u else G.adj u w) G.prio
    (fun u _ => hPrio u) (G.noOddCycle_of_posWinsEven hW)
  refine ⟨μ, hsome, fun u f i huf => le_trans (hcap u f i huf)
    (card_le_card (filter_subset_filter _ (subset_univ W))), fun u => ?_⟩
  by_cases huW : u ∈ W
  · by_cases ho : G.owner u = true
    · rw [ite_eq_left ho]
      exact hstep u huW (σ u) (hclosedE u huW ho) (by rw [ite_eq_left ho])
    · rw [ite_eq_right ho]
      intro w hadj
      exact hstep u huW w (hclosedO u huW (Bool.eq_false_iff.mpr ho) w hadj)
        (by rw [ite_eq_right ho]; exact hadj)
  · have hnone : μ u = none := Option.not_isSome_iff_eq_none.mp fun hs => huW ((hsome u).mp hs)
    have hAt : μ.valAt u = none := by simp only [SmallMeasure.valAt, hnone, Option.map_none]
    split_ifs <;> simp only [hAt, ProgStep, implies_true]

/-- Exact local strategy-verification equivalence via small progress measures ([Jurdzinski2000]). -/
theorem posWinsEvenFrom_iff_strategyMeasure {V : Type*} [Fintype V] (G : ParityGame V)
    {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h) (σ : PosStrategy V) (v : V) :
    G.PosWinsEvenFrom σ v ↔
      G.IsLegalPos true σ ∧ ∃ μ : SmallMeasure V h, G.IsStrategyMeasure h σ μ ∧ (μ v).isSome := by
  classical
  refine ⟨fun hwin => ?_, fun ⟨hσ, μ, hμ, hv⟩ => G.strategyMeasure_sound hσ hμ hv⟩
  let W : Finset V := univ.filter fun u : V => G.PosWinsEvenFrom σ u
  obtain ⟨μ, hsome, _, hstrat⟩ := G.exists_strategyMeasure_on_closed hPrio (σ := σ) (W := W)
    (fun _ hu => (mem_filter.mp hu).2)
    (fun _ hu ho => mem_filter.mpr ⟨mem_univ _, (posWinsEvenFrom_step (mem_filter.mp hu).2).1 ho⟩)
    (fun _ hu ho w hadj =>
      mem_filter.mpr ⟨mem_univ _, (posWinsEvenFrom_step (mem_filter.mp hu).2).2 ho w hadj⟩)
  exact ⟨hwin.1, μ, hstrat, (hsome v).mpr (mem_filter.mpr ⟨mem_univ v, hwin⟩)⟩

/-- Jurdziński small progress measure characterization of `G.winEven` ([Jurdzinski2000]). -/
theorem mem_winEven_iff_smallProgressMeasure {V : Type*} [Fintype V] (G : ParityGame V)
    {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h) (v : V) :
    v ∈ G.winEven ↔ ∃ μ : SmallMeasure V h, G.IsSmallProgressMeasure h μ ∧ (μ v).isSome := by
  classical
  refine ⟨fun hv => ?_, fun ⟨μ, ⟨_, hstep⟩, hv⟩ => G.winEven_of_progress_step hv hstep⟩
  obtain ⟨_, _, ⟨σ_E, hσE⟩, _⟩ := G.positional_determinacy
  let W : Finset V := univ.filter fun u : V => u ∈ G.winEven
  obtain ⟨μ, hsome, hcap, hstrat⟩ := G.exists_strategyMeasure_on_closed hPrio (σ := σ_E) (W := W)
    (fun u hu => hσE u (mem_filter.mp hu).2)
    (fun u hu ho => mem_filter.mpr ⟨mem_univ _,
      ((posWinsEvenFrom_step (hσE u (mem_filter.mp hu).2)).1 ho).mem_winEven⟩)
    (fun u hu ho w hadj => mem_filter.mpr ⟨mem_univ _,
      ((posWinsEvenFrom_step (hσE u (mem_filter.mp hu).2)).2 ho w hadj).mem_winEven⟩)
  refine ⟨μ, ⟨hcap, fun u => ?_⟩, (hsome v).mpr (mem_filter.mpr ⟨mem_univ v, hv⟩)⟩
  have hsu := hstrat u
  by_cases ho : G.owner u = true
  · rw [ite_eq_left ho] at hsu ⊢
    by_cases huW : u ∈ W
    · exact ⟨σ_E u, (hσE u (mem_filter.mp huW).2).1 u ho, hsu⟩
    · have hnone : μ u = none := Option.not_isSome_iff_eq_none.mp fun hs => huW ((hsome u).mp hs)
      obtain ⟨w, hadj⟩ := G.sinkFree u
      exact ⟨w, hadj, by simp [SmallMeasure.valAt, hnone, ProgStep]⟩
  · simpa only [ite_eq_right ho] using hsu

/-- Computable polynomial-step Boolean certificate verifier for `v ∈ G.winEven`. -/
@[expose] def verifyEvenCert {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj]
    (h : ℕ) (v : V) (μ : SmallMeasure V h) : Bool :=
  (μ v).isSome && decide (∀ u : V,
    if G.owner u = true then
      ∃ w : V, G.adj u w ∧ progStepBool (G.prio u) (μ.valAt u) (μ.valAt w) = true
    else
      ∀ w : V, G.adj u w → progStepBool (G.prio u) (μ.valAt u) (μ.valAt w) = true)

/-- Computable polynomial-step Boolean certificate verifier for `v ∈ G.winOdd` (via `G.dual`). -/
@[expose] def verifyOddCert {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj]
    (h : ℕ) (v : V) (μ : SmallMeasure V (h + 1)) : Bool :=
  G.dual.verifyEvenCert (h + 1) v μ

private theorem mem_winEven_iff_verifyEvenCert {V : Type*} [Fintype V] (G : ParityGame V)
    [DecidableRel G.adj] {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h) (v : V) :
    v ∈ G.winEven ↔ ∃ μ : SmallMeasure V h, G.verifyEvenCert h v μ = true := by
  simp only [verifyEvenCert, Bool.and_eq_true, decide_eq_true_eq, progStepBool_eq_true_iff]
  exact ⟨fun hv => by
      obtain ⟨μ, ⟨_, hstep⟩, hvs⟩ := (G.mem_winEven_iff_smallProgressMeasure hPrio v).mp hv
      exact ⟨μ, hvs, hstep⟩,
    fun ⟨μ, hvs, hstep⟩ => G.winEven_of_progress_step hvs hstep⟩

/-- Combinatorial `NP ∩ coNP` short-certificate dichotomy ([Jurdzinski1998], [Jurdzinski2000]). -/
theorem witness_certificate_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (G : ParityGame V) [DecidableRel G.adj] {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h)
    (v : V) :
    (v ∈ G.winEven ↔ ∃ μ : SmallMeasure V h, G.verifyEvenCert h v μ = true) ∧
    (v ∈ G.winOdd ↔ ∃ μ : SmallMeasure V (h + 1), G.verifyOddCert h v μ = true) ∧
    ((∃ μ, G.verifyEvenCert h v μ = true) ↔ ¬ ∃ μ, G.verifyOddCert h v μ = true) ∧
    Nat.clog 2 (Fintype.card (SmallMeasure V h)) ≤
      Fintype.card V * (h * Nat.clog 2 (Fintype.card V + 1) + 1) := by
  have hE := G.mem_winEven_iff_verifyEvenCert hPrio v
  have hO : v ∈ G.winOdd ↔ ∃ μ : SmallMeasure V (h + 1), G.verifyOddCert h v μ = true := by
    rw [← G.dual_winEven]
    exact G.dual.mem_winEven_iff_verifyEvenCert (fun u => by have := hPrio u; simp; omega) v
  obtain ⟨hdisj, hunion, _, _⟩ := G.positional_determinacy
  have hdich : (∃ μ, G.verifyEvenCert h v μ = true) ↔ ¬ ∃ μ, G.verifyOddCert h v μ = true := by
    rw [← hE, ← hO]
    exact ⟨fun hvE hvO => Set.disjoint_left.mp hdisj hvE hvO,
      fun hnotO => (hunion.symm ▸ Set.mem_univ v : v ∈ G.winEven ∪ G.winOdd).resolve_right hnotO⟩
  refine ⟨hE, hO, hdich, Nat.clog_le_of_le_pow ?_⟩
  have hcard_eq : Fintype.card (SmallMeasure V h) =
      ((Fintype.card V + 1) ^ h + 1) ^ Fintype.card V := by
    simp only [SmallMeasure, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  rw [hcard_eq]
  nat_log

end ParityGame

end Cslib.Automata.Omega
