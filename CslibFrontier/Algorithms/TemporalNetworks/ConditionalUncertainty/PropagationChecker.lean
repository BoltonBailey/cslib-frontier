/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Checker
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Propagation
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Reduction
import CslibFrontier.Algorithms.TemporalNetworks.Saturation
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# A checker that propagates constraints with uncertain durations

`CSTNU.isControllableDirect` decides whether a conditional network with uncertain durations, and
integers as bounds, has a viable dynamic strategy. Unlike `CSTNU.isControllable`, it does not turn
the durations into observations. It applies the rules of `ConditionalUncertainty.Propagation` until
a bound cannot hold or nothing changes (`Saturation`). `CSTNU.propagate` is the same for a given
horizon.

## Relation to the source

The program follows Algorithm 2 of [HunsbergerPosenato2018Complete][HunsbergerPosenato2018Complete]
(p. 14:9). It differs as follows.

* All rules of a round start from the same table. In the source each one also uses what the last
  one has found.
* A bound replaces a lower one for the same time-point, q-label and set of links. The source does
  not say how bounds are compared.
* It also stops when a bound is above the horizon.
* The horizon is `(n - 1) * M` for `n` time-points. `M` is the longest delay that a constraint
  requires, or the greatest duration of a link if that is longer. In the source it is `n * M`.
* The source has real numbers as bounds. Here the program has integers, and its answer also holds
  for integer multiples of one positive number.
* There is no claim about the running time. The table has `n * 4 ^ k * 2 ^ m` entries for `k`
  propositions, and the program is written for a short proof and not for speed.

## Main results

* `CSTNU.propagate_iff`: the program for a given horizon is correct.
* `CSTNU.isControllableDirect_iff`, `CSTNU.isControllableDirect_iff_scale`: the one without a
  horizon is correct.
* `CSTNU.isControllableDirect_eq`: both programs give the same answer.

## References

* [Hunsberger and Posenato, *Sound-and-Complete Algorithms for Checking the Dynamic Controllability
  of Conditional Simple Temporal Networks with Uncertainty*][HunsbergerPosenato2018Complete]
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.CSTNU

open CSTN (QLit labelEquiv qlabelEquiv toQ)

variable {n k m : ℕ}

/-- All sets of links, numbered. -/
private def setEquiv (m : ℕ) : Finset (Fin m) ≃ Fin (2 ^ m) :=
  Cslib.BitString.supportEquiv.symm.trans
    ((Equiv.arrowCongr (.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv)

/-- What a bound is for: a time-point, a q-label and a set of links. -/
private abbrev Cell (n k m : ℕ) := Fin n × (Fin k → QLit) × Finset (Fin m)

/-- The cells, numbered. -/
private def cellEquiv (n k m : ℕ) : Cell n k m ≃ Fin (n * (4 ^ k * 2 ^ m)) :=
  (Equiv.prodCongr (.refl _)
    ((Equiv.prodCongr (qlabelEquiv k) (setEquiv m)).trans finProdFinEquiv)).trans finProdFinEquiv

/-- What the rules `zLp/Nc/Uc`, `zLc/Cc` and `z!` give for the bound `d` of `y` under the label `l`
and the links in `A`. -/
private def viaLabel (N : CSTNU (Fin n) (Fin k) (Fin m) ℤ) (h : ℤ) (y : Fin n)
    (l : Fin k → Option Bool) (A : Finset (Fin m)) (d : ℤ) : List (Cell n k m × ℤ) :=
  ((N.zero, toQ l, A), d - h) ::
    ((List.finRange n).flatMap fun x => (listAll (labelEquiv k)).flatMap fun l' =>
      ofCon (N.con x y l') fun w => if ∀ p (b b' : Bool), l' p = some b → l p = some b' → b = b'
        then [((x, toQ fun p => (l' p).or (l p), A), d - w)] else []) ++
    (List.finRange m).flatMap fun i =>
      (if N.tgt i = y ∧ i ∉ A then [((N.act i, toQ l, A), d - N.lower i)] else []) ++
      if N.act i = y then [((N.tgt i, toQ l, insert i A), d + N.upper i)] else []

/-- What the rules `zLr` and `zqR3*` give for the bound `e` of `y` under the q-label `b` and
the links in `B`. -/
private def viaQLabel (N : CSTNU (Fin n) (Fin k) (Fin m) ℤ) (T : Cell n k m → WithBot ℤ)
    (y : Fin n) (b : Fin k → QLit) (B : Finset (Fin m)) (e : ℤ) : List (Cell n k m × ℤ) :=
  (listAll (qlabelEquiv k)).flatMap fun a => (listAll (setEquiv m)).flatMap fun A =>
    ((List.finRange m).flatMap fun i => if i ∈ B ∧ i ∉ A then
      ofBound (T (N.act i, a, A)) fun d =>
        [((y, fun p => (b p).star (a p), B.erase i ∪ A), min e (d + N.lower i))] else []) ++
    (List.finRange k).flatMap fun p => if a p = .none ∧ b p ≠ .none then
      ofBound (T (N.obs p, a, A)) fun d => if 0 < d then
        [((y, fun q => (a q).star (Function.update b p .none q), A ∪ B), min d e)] else [] else []

/-- Everything that one use of a rule gives for the bounds in `T`. -/
private def conclusions (N : CSTNU (Fin n) (Fin k) (Fin m) ℤ) (h : ℤ) (T : Cell n k m → WithBot ℤ) :
    List (Cell n k m × ℤ) :=
  ((List.finRange n).map fun x => ((x, fun _ => .none, ∅), 0)) ++
  (listAll (setEquiv m)).flatMap fun A =>
    ((List.finRange n).flatMap fun y =>
      ((listAll (labelEquiv k)).flatMap fun l => ofBound (T (y, toQ l, A)) (viaLabel N h y l A)) ++
      (listAll (qlabelEquiv k)).flatMap fun b => ofBound (T (y, b, A)) (viaQLabel N T y b A)) ++
    (List.finRange k).flatMap fun p => (listAll (qlabelEquiv k)).flatMap fun a =>
      ofBound (T (N.obs p, a, A)) fun d => if 0 < d then
        [((N.obs p, Function.update a p .none, A), d)] else []

/-- The cells that must not have a positive bound: those for the time-point at `0` under a label
without `unknown`. -/
private def goals (N : CSTNU (Fin n) (Fin k) (Fin m) ℤ) : List (Cell n k m) :=
  (listAll (labelEquiv k)).flatMap fun l => (listAll (setEquiv m)).map fun A => (N.zero, toQ l, A)

/-- Decides whether a network with whole numbers as bounds has a viable dynamic strategy that ends
within the horizon `h` (`propagate_iff`), by the rules for uncertain durations. -/
def propagate (N : CSTNU (Fin n) (Fin k) (Fin m) ℤ) (h : ℤ) : Bool :=
  saturate (cellEquiv n k m) (N.conclusions h) N.goals h

/-- The longest delay that a constraint requires, or the greatest duration of a link if that is
longer. -/
private def maxDelay (N : CSTNU (Fin n) (Fin k) (Fin m) ℤ) : ℕ :=
  N.toCSTN.maxDelay ⊔ Finset.univ.sup fun i => (N.upper i).toNat

/-- Decides whether a network with whole numbers as bounds has a viable dynamic strategy
(`isControllableDirect_iff`), by the rules for uncertain durations. -/
def isControllableDirect (N : CSTNU (Fin n) (Fin k) (Fin m) ℤ) : Bool :=
  N.propagate ((n - 1 : ℕ) * N.maxDelay)

/-! ### Correctness -/

variable {N : CSTNU (Fin n) (Fin k) (Fin m) ℤ} {h : ℤ}

private theorem mem_viaLabel {y : Fin n} {l : Fin k → Option Bool} {A : Finset (Fin m)} {d : ℤ}
    {q : Cell n k m × ℤ} :
    q ∈ viaLabel N h y l A d ↔ q = ((N.zero, toQ l, A), d - h) ∨
      (∃ x l', ∃ w : ℤ, N.con x y l' = w ∧ (∀ p b b', l' p = some b → l p = some b' → b = b') ∧
        q = ((x, toQ fun p => (l' p).or (l p), A), d - w)) ∨
      ∃ i, (N.tgt i = y ∧ i ∉ A) ∧ q = ((N.act i, toQ l, A), d - N.lower i) ∨
        N.act i = y ∧ q = ((N.tgt i, toQ l, insert i A), d + N.upper i) := by
  simp only [viaLabel, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    mem_listAll, true_and, mem_ofCon, List.mem_ite_nil_right, or_assoc]
  simp

private theorem mem_viaQLabel {T : Cell n k m → WithBot ℤ} {y : Fin n} {b : Fin k → QLit}
    {B : Finset (Fin m)} {e : ℤ} {q : Cell n k m × ℤ} :
    q ∈ viaQLabel N T y b B e ↔ ∃ a A,
      (∃ i, (i ∈ B ∧ i ∉ A) ∧ ∃ d : ℤ, T (N.act i, a, A) = d ∧
        q = ((y, fun p => (b p).star (a p), B.erase i ∪ A), min e (d + N.lower i))) ∨
      ∃ p, (a p = .none ∧ b p ≠ .none) ∧ ∃ d : ℤ, T (N.obs p, a, A) = d ∧ 0 < d ∧
        q = ((y, fun q => (a q).star (Function.update b p .none q), A ∪ B), min d e) := by
  simp only [viaQLabel, List.mem_flatMap, List.mem_finRange, mem_listAll, true_and,
    List.mem_append, mem_ofBound, List.mem_ite_nil_right, List.mem_singleton]

private theorem mem_conclusions {T : Cell n k m → WithBot ℤ} {q : Cell n k m × ℤ} :
    q ∈ N.conclusions h T ↔ (∃ x, q = ((x, fun _ => .none, ∅), 0)) ∨ ∃ A,
      (∃ y, (∃ l, ∃ d : ℤ, T (y, toQ l, A) = d ∧ q ∈ viaLabel N h y l A d) ∨
        ∃ b, ∃ e : ℤ, T (y, b, A) = e ∧ q ∈ viaQLabel N T y b A e) ∨
      ∃ p a, ∃ d : ℤ, T (N.obs p, a, A) = d ∧ 0 < d ∧
        q = ((N.obs p, Function.update a p .none, A), d) := by
  simp only [conclusions, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
    mem_listAll, true_and, mem_ofBound, List.mem_ite_nil_right, List.mem_singleton,
    eq_comm (b := q)]

private theorem bound_of_mem {T : Cell n k m → WithBot ℤ}
    (hT : ∀ i d, T i = (d : ℤ) → N.Bound h i.1 i.2.1 i.2.2 d) :
    ∀ q ∈ N.conclusions h T, N.Bound h q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  intro q hq
  rcases mem_conclusions.mp hq with ⟨x, rfl⟩ | ⟨A, ⟨y, ⟨l, d, hd, hq⟩ | ⟨b, e, he, hq⟩⟩ |
    ⟨p, a, d, hd, h0, rfl⟩⟩
  · exact .init x
  · rcases mem_viaLabel.mp hq with rfl | ⟨x, l', w, hw, hl, rfl⟩ |
      ⟨i, ⟨⟨rfl, hi⟩, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [.horizon (hT _ _ hd), .lp hw (hT _ _ hd) (fun _ => rfl) hl, .lower hi (hT _ _ hd),
      .upper (hT _ _ hd)]
  · obtain ⟨a, A', ⟨i, ⟨hi, hi'⟩, d, hd, rfl⟩ | ⟨p, ⟨ha, hb⟩, d, hd, h0, rfl⟩⟩ :=
      mem_viaQLabel.mp hq
    · refine .removal (Finset.notMem_erase i A) hi' ?_ (hT _ _ hd)
      rw [Finset.insert_erase hi]
      exact hT _ _ he
    · exact .r3 h0 ha hb (hT _ _ hd) (hT _ _ he)
  · exact .r0 h0 (hT _ _ hd)

/-- A table that no rule can raise contains all bounds. -/
private theorem Bound.le_table {T : Cell n k m → WithBot ℤ}
    (hT : ∀ q ∈ N.conclusions h T, (q.2 : WithBot ℤ) ≤ T q.1) {x : Fin n} {a : Fin k → QLit}
    {A : Finset (Fin m)} {d : ℤ} (hb : N.Bound h x a A d) : (d : WithBot ℤ) ≤ T (x, a, A) := by
  have label : ∀ {y l A d d'} {q : Cell n k m × ℤ}, T (y, toQ l, A) = (d' : ℤ) → d ≤ q.2 →
      q ∈ viaLabel N h y l A d' → (d : WithBot ℤ) ≤ T q.1 := fun {y l A d d' q} hd hle hq =>
    (WithBot.coe_le_coe.mpr hle).trans
      (hT q (mem_conclusions.mpr (.inr ⟨A, .inl ⟨y, .inl ⟨l, d', hd, hq⟩⟩⟩)))
  have qlabel : ∀ {y b B d e} {q : Cell n k m × ℤ}, T (y, b, B) = (e : ℤ) → d ≤ q.2 →
      q ∈ viaQLabel N T y b B e → (d : WithBot ℤ) ≤ T q.1 := fun {y b B d e q} hd hle hq =>
    (WithBot.coe_le_coe.mpr hle).trans
      (hT q (mem_conclusions.mpr (.inr ⟨B, .inl ⟨y, .inr ⟨b, e, hd, hq⟩⟩⟩)))
  induction hb with
  | init x => exact hT ((x, _, _), 0) (mem_conclusions.mpr (.inl ⟨x, rfl⟩))
  | horizon _ ih =>
    obtain ⟨d', hd, hle⟩ := WithBot.coe_le_iff.mp ih
    exact label hd (sub_le_sub_right hle h) (mem_viaLabel.mpr (.inl rfl))
  | @lp x y l m c A w d hc _ hk hlm ih =>
    obtain ⟨d', hd, hle⟩ := WithBot.coe_le_iff.mp ih
    obtain rfl : c = fun p => (l p).or (m p) := funext hk
    exact label hd (sub_le_sub_right hle w)
      (mem_viaLabel.mpr (.inr (.inl ⟨x, l, w, hc, hlm, rfl⟩)))
  | @lower i l A d hi _ ih =>
    obtain ⟨d', hd, hle⟩ := WithBot.coe_le_iff.mp ih
    exact label hd (sub_le_sub_right hle _)
      (mem_viaLabel.mpr (.inr (.inr ⟨i, .inl ⟨⟨rfl, hi⟩, rfl⟩⟩)))
  | @upper i l A d _ ih =>
    obtain ⟨d', hd, hle⟩ := WithBot.coe_le_iff.mp ih
    exact label hd (add_le_add_left hle _)
      (mem_viaLabel.mpr (.inr (.inr ⟨i, .inr ⟨rfl, rfl⟩⟩)))
  | @removal i y a b A B d e hA hB _ _ ih₁ ih₂ =>
    obtain ⟨d', hd, hle⟩ := WithBot.coe_le_iff.mp ih₁
    obtain ⟨e', he, hle'⟩ := WithBot.coe_le_iff.mp ih₂
    have := qlabel (q := ((y, fun p => (a p).star (b p), (insert i A).erase i ∪ B), _)) hd
      (min_le_min hle (add_le_add_left hle' _)) (mem_viaQLabel.mpr
        ⟨b, B, .inl ⟨i, ⟨Finset.mem_insert_self i A, hB⟩, e', he, rfl⟩⟩)
    rwa [Finset.erase_insert hA] at this
  | @r0 p a A d h0 _ ih =>
    obtain ⟨d', hd, hle⟩ := WithBot.coe_le_iff.mp ih
    exact (WithBot.coe_le_coe.mpr hle).trans (hT ((N.obs p, _, A), d')
      (mem_conclusions.mpr (.inr ⟨A, .inr ⟨p, a, d', hd, h0.trans_le hle, rfl⟩⟩)))
  | @r3 p y a b A B d e h0 ha hb _ _ ih₁ ih₂ =>
    obtain ⟨d', hd, hle⟩ := WithBot.coe_le_iff.mp ih₁
    obtain ⟨e', he, hle'⟩ := WithBot.coe_le_iff.mp ih₂
    exact qlabel he (min_le_min hle hle') (mem_viaQLabel.mpr
      ⟨a, A, .inr ⟨p, ⟨ha, hb⟩, d', hd, h0.trans_le hle, rfl⟩⟩)

/-- **The program is correct for a horizon**: it answers `true` exactly when there is a viable
dynamic strategy that ends by then. -/
theorem propagate_iff (hN : N.WellFormed) :
    N.propagate h = true ↔ N.IsDynamicallyControllable h := by
  rw [isDynamicallyControllable_iff hN]
  exact saturate_iff (R := fun i d => N.Bound h i.1 i.2.1 i.2.2 d) (fun _ hT => bound_of_mem hT)
    (fun _ hT _ _ hb => hb.le_table hT)
    (by simp [HasContradiction, goals, mem_listAll]) fun hc _ _ hb => hb.le_horizon hc

/-- **The program is correct** for whole numbers. -/
theorem isControllableDirect_iff (hN : N.WellFormed) :
    N.isControllableDirect = true ↔ ∃ h, N.IsDynamicallyControllable h := by
  rw [isControllableDirect, propagate_iff hN]
  refine isDynamicallyControllable_iff_exists hN (Int.natCast_nonneg N.maxDelay)
    (fun x y l => ?_) (fun i => ?_) ?_
  · exact (WithTop.coe_le_coe.mpr (neg_le_neg (Int.ofNat_le.mpr le_sup_left))).trans
      (CSTN.neg_maxDelay_le_con x y l)
  · exact Int.self_le_toNat _ |>.trans (Int.ofNat_le.mpr ((Finset.le_sup
      (f := fun i => (N.upper i).toNat) (Finset.mem_univ i)).trans le_sup_right))
  · rw [Nat.card_fin, nsmul_eq_mul]

/-- Both programs give the same answer. -/
theorem isControllableDirect_eq (hN : N.WellFormed) : N.isControllableDirect = N.isControllable :=
  Bool.eq_iff_iff.mpr ((isControllableDirect_iff hN).trans (isControllable_iff hN).symm)

/-- **The program is correct** for times in any linearly ordered commutative group, and bounds that
are multiples of one positive `g`. -/
theorem isControllableDirect_iff_scale {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {g : G} (hN : N.WellFormed) (hg : 0 < g) :
    N.isControllableDirect = true ↔ ∃ h, (N.scale g).IsDynamicallyControllable h := by
  rw [isControllableDirect_eq hN, isControllable_iff_scale hN hg]

/-! ### Examples -/

private theorem propagate_eq {b : Bool} (r : ℕ)
    (hb : saturateFor (cellEquiv n k m) (N.conclusions h) N.goals h r
      (store (cellEquiv n k m) fun _ => ⊥) = some b) : N.propagate h = b :=
  saturate_eq r hb

/-- `1` is the end of a link of duration 1 to 3 from `0`, where a proposition is observed. `2` comes
at least `a` after the end if the result is `true`, and at most `b` after it in any case. -/
private def react (a b : ℤ) : CSTNU (Fin 3) (Fin 1) (Fin 1) ℤ where
  zero := 0
  obs := ![0]
  con x y l :=
    if x = 2 ∧ y = 1 ∧ l 0 = some true then ((-a : ℤ) : WithTop ℤ)
    else if x = 1 ∧ y = 2 ∧ l 0 = none then (b : WithTop ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![3]

private theorem react_wellFormed (a b : ℤ) : (react a b).WellFormed :=
  ⟨⟨fun _ => by simp [react], fun _ => by simp [react], fun _ _ _ => Subsingleton.elim _ _⟩,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ => by simp [react]⟩

/-- `2` can wait for the end. -/
private example : (react 0 0).IsDynamicallyControllable 3 :=
  (propagate_iff (react_wellFormed 0 0)).mp (propagate_eq 9 (by decide +kernel))

/-- The horizon can be too short for the greatest duration. -/
private example : ¬ (react 0 0).IsDynamicallyControllable 2 := fun hc =>
  absurd ((propagate_iff (react_wellFormed 0 0)).mpr hc)
    (by rw [propagate_eq 9 (b := false) (by decide +kernel)]; simp)

/-- A link of duration 1 to 3 starts at `2`, which comes at least 3 after `0`. Here `(n - 1) * M` is
6. -/
private def late : CSTNU (Fin 3) (Fin 1) (Fin 1) ℤ where
  zero := 0
  obs := ![0]
  con x y l := if x = 2 ∧ y = 0 ∧ l 0 = none then ((-3 : ℤ) : WithTop ℤ) else ⊤
  act := ![2]
  tgt := ![1]
  lower := ![1]
  upper := ![3]

private theorem late_wellFormed : late.WellFormed :=
  ⟨⟨fun _ => by simp [late], fun _ => by simp [late], fun _ _ _ => Subsingleton.elim _ _⟩,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ => by simp [late]⟩

/-- The horizon `(n - 1) * M` is enough. -/
private example : late.IsDynamicallyControllable 6 :=
  (propagate_iff late_wellFormed).mp (propagate_eq 9 (by decide +kernel))

/-- An earlier horizon is too early. -/
private example : ¬ late.IsDynamicallyControllable 5 := fun hc =>
  absurd ((propagate_iff late_wellFormed).mpr hc)
    (by rw [propagate_eq 9 (b := false) (by decide +kernel)]; simp)

/-- `2` cannot come at least 1 and at most 0 after the end. -/
private example : ¬ (react 1 0).IsDynamicallyControllable 9 := fun hc =>
  absurd ((propagate_iff (react_wellFormed 1 0)).mpr hc)
    (by rw [propagate_eq 9 (b := false) (by decide +kernel)]; simp)

/-- If the result is `true`, `2` has to come 1 or 2 before the end, which is not known then. -/
private example : ¬ (react (-2) (-1)).IsDynamicallyControllable 9 := fun hc =>
  absurd ((propagate_iff (react_wellFormed (-2) (-1))).mpr hc)
    (by rw [propagate_eq 12 (b := false) (by decide +kernel)]; simp)

end Cslib.Algorithms.TemporalNetworks.CSTNU
