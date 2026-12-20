/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer
import CslibFrontier.Foundations.Combinatorics.FiniteCover.Basic
import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.WindowColoring
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith

/-!
# Monotone circuits on sparse Hamming windows

Fix a single-output De Morgan circuit computing a monotone function. Keep its value on
weights `a` through `a + d` inclusive, set it to false below and true above. A family of
masks separates each absent position from the support of a sparse input. Compute a
shorter window once per mask, then share those values among all negative input rails.
The circuit pays for each shared child once. Duality handles high weights.

## Main results

* `exists_sparseBand` gives a polynomial gate bound from a single power inequality
  involving the window width and its distance from the nearer endpoint.
* `Color.exists_coloredBand` shares a state for every set of deleted colors.
* `Color.exists_logBand` gives a polynomial bound for lower windows ending at most at log₂ n.

These are original bounds extending the single-coordinate recursion of [Kardes2026,
Lemma 5.1, p. 10]. The source counts the number of layers, here `d + 1`. Its general
upper bound applies at every position. Our polynomial bound imposes a distance condition.
The target uses the native Boolean basis and counts constants in the size.

## References

* [Gülce Kardeş, *Nearly Optimal Negation Bounds for Monotone Boolean Functions*,
  arXiv:2612.00464v1, Lemma 5.1][Kardes2026]
-/

namespace Cslib.Circuits.Boolean.MarkovFischer.SparseWindow
open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

variable {n m k s t : ℕ}

def Small (s : ℕ) (f : BitString n → Bool) : Prop :=
  ∃ c : Circuit signature n 1, c.size ≤ s ∧ c.program.cost notCost = 0 ∧
    ∀ x, c.eval interpretation x 0 = f x

def Vec (s : ℕ) (f : BitString n → BitString m) : Prop :=
  ∃ c : Circuit signature n m, c.size ≤ s ∧ c.program.cost notCost = 0 ∧
    ∀ x, c.eval interpretation x = f x

theorem Small.mono {f : BitString n → Bool} (h : Small s f) (hst : s ≤ t) : Small t f := by
  obtain ⟨c, hs, hc, he⟩ := h
  exact ⟨c, hs.trans hst, hc, he⟩

theorem combine (f : BitString n → BitString m)
    (h : ∀ i, Small s (fun x => f x i)) : Vec (m * s) f := by
  induction m with
  | zero =>
    exact ⟨Circuit.wiring signature Fin.elim0, by simp, by simp,
      fun _ => funext (fun i => Fin.elim0 i)⟩
  | succ m ih =>
    obtain ⟨c, cs, cn, ce⟩ := ih (fun x i => f x i.castSucc) (fun i => h i.castSucc)
    obtain ⟨d, ds, dn, de⟩ := h (Fin.last m)
    refine ⟨c.append d, ?_, ?_, ?_⟩
    · rw [Circuit.size_append, Nat.succ_mul]; omega
    · rw [Circuit.cost_program_append, cn, dn, add_zero]
    · intro x
      rw [Circuit.eval_append, ce]
      funext i
      induction i using Fin.lastCases with
      | last =>
        rw [show Fin.last m = Fin.natAdd m (0 : Fin 1) from Fin.ext rfl, Fin.append_right]
        exact de x
      | cast i =>
        rw [show i.castSucc = i.castAdd 1 from Fin.ext rfl, Fin.append_left]; rfl

theorem literal (i : Fin n) : Small 1 (fun x : BitString n => x i) :=
  ⟨Circuit.wiring signature (fun _ : Fin 1 => i), by simp, by simp,
    fun x => by rw [Circuit.eval_wiring]; rfl⟩

theorem const (b : Bool) : Small 1 (fun _ : BitString n => b) := by
  refine ⟨Circuit.oneGate (σ := signature) (.const b) Fin.elim0, by simp, ?_, ?_⟩
  · rw [Circuit.cost_program_oneGate]; rfl
  · intro x; rw [Circuit.eval_oneGate]; rfl

theorem join {f g : BitString n → Bool} (h : Small s f) (k : Small t g)
    (b : Bool) : Small (s + t + 1) (fun x => if b then f x || g x else f x && g x) := by
  obtain ⟨c, cs, cn, ce⟩ := h
  obtain ⟨d, ds, dn, de⟩ := k
  let gate : Circuit signature 2 1 := if b then Circuit.oneGate (σ := signature) .or id
    else Circuit.oneGate (σ := signature) .and id
  refine ⟨gate.comp (c.append d), ?_, ?_, ?_⟩
  · have hg : gate.size = 1 := by cases b <;> simp [gate]
    rw [Circuit.size_comp, Circuit.size_append, hg]; omega
  · have hg : gate.program.cost notCost = 0 := by
      cases b <;> rfl
    rw [Circuit.cost_program_comp, Circuit.cost_program_append, cn, dn, hg]
  · intro x
    dsimp only
    rw [Circuit.eval_comp, Circuit.eval_append, ← ce, ← de]
    cases b <;> rfl

def erase (S : Finset (Fin n)) (x : BitString n) : BitString n :=
  fun i => if i ∈ S then false else x i

theorem eraseVec (S : Finset (Fin n)) : Vec n (erase S) := by
  have h : Vec (n * 1) (erase S) := by
    exact combine (erase S) fun i => by
      by_cases h : i ∈ S
      · simpa only [erase, h, ite_true] using (const (n := n) false)
      · simpa only [erase, h, ite_false] using (literal i)
  simpa using h

theorem pre {f : BitString n → BitString m} {g : BitString m → Bool}
    (h : Vec s f) (k : Small t g) : Small (s + t) (fun x => g (f x)) := by
  obtain ⟨c, cs, cn, ce⟩ := h
  obtain ⟨d, ds, dn, de⟩ := k
  refine ⟨d.comp c, ?_, ?_, ?_⟩
  · rw [Circuit.size_comp]; omega
  · rw [Circuit.cost_program_comp, cn, dn]
  · intro x; rw [Circuit.eval_comp, ce, de]

theorem share {h : BitString n → BitString m} {g : BitString (n + m) → Bool}
    (ch : Vec s h) (cg : Small t g) :
    Small (s + t) (fun x => g (Fin.append x (h x))) := by
  apply pre _ cg
  obtain ⟨c, cs, cn, ce⟩ := ch
  refine ⟨(Circuit.wiring signature id).append c, ?_, ?_, ?_⟩
  · simpa using cs
  · rw [Circuit.cost_program_append, Circuit.cost_program_wiring, cn]
  · intro x; rw [Circuit.eval_append, Circuit.eval_wiring, ce]; rfl

private theorem gather (p : Fin m → Prop) [DecidablePred p] :
    Small (2 * m + 1) (fun x : BitString (n + m) =>
      decide (∃ i, p i ∧ x (Fin.natAdd n i) = true)) := by
  let u := Finset.univ.filter p
  suffices ∀ v : Finset (Fin m), Small (2 * v.card + 1) (fun x : BitString (n + m) =>
      decide (∃ i ∈ v, x (Fin.natAdd n i) = true)) by
    have le : u.card ≤ m := (Finset.card_le_univ u).trans (by simp)
    simpa [u] using (this u).mono (show 2 * u.card + 1 ≤ 2 * m + 1 by omega)
  intro v
  induction v using Finset.induction_on with
  | empty => simpa using (const (n := n + m) false)
  | @insert i v hi ih =>
    have e := join (literal (Fin.natAdd n i)) ih true
    rw [Finset.card_insert_of_notMem hi,
      show 2 * (v.card + 1) + 1 = 1 + (2 * v.card + 1) + 1 by omega]
    simpa [Finset.exists_mem_insert] using e

/-- The mask family gives every missing coordinate a witness avoiding
all present ones, up to weight b. -/
def Separates (b : ℕ) (D : Fin m → Finset (Fin n)) : Prop :=
  ∀ x : BitString n, weight x ≤ b → ∀ i, x i = false →
    ∃ j, i ∈ D j ∧ erase (D j) x = x

private def rails (x y : BitString n) : BitString (2 * n + 1) :=
  Fin.append (Fin.append x y) (fun _ : Fin 1 => true) ∘ mkRailWiring n

def run (c : Circuit signature n 1) (x y : BitString n) : Bool :=
  (Monotone.dualRail c).eval Monotone.interpretation (rails x y) 0

def fn (c : Circuit signature n 1) (x : BitString n) := c.eval interpretation x 0

/-- Only one-sided conditions are required on the substitute negative rails. -/
theorem railSandwich (c : Circuit signature n 1) (x y : BitString n)
    (yes : fn c x = true → ∀ i, x i = false → y i = true)
    (no : fn c x = false → ∀ i, x i = true → y i = false) :
    run c x y = fn c x := by
  have mono {u v : BitString n} (hu : u ≤ v) : run c x u ≤ run c x v := by
    apply Monotone.Circuit.eval_mono
    intro i
    unfold rails
    simp only [Function.comp_apply]
    generalize mkRailWiring n i = j
    induction j using Fin.addCases with
    | right => simp only [Fin.append_right, le_refl]
    | left j =>
      simp only [Fin.append_left]
      induction j using Fin.addCases with
      | left => simp only [Fin.append_left, le_refl]
      | right l => simpa only [Fin.append_right] using hu l
  have orig : run c x (fun i => !x i) = fn c x := by
    rw [run, rails, eval_mkRailWiring x _ (fun _ => rfl), Monotone.eval_dualRail]; rfl
  cases h : fn c x with
  | false =>
    have p : y ≤ fun i => !x i := by
      intro i
      cases hi : x i
      · simp [hi]
      · simp [no h i hi]
    exact le_antisymm (by simpa only [orig, h] using mono p) (Bool.false_le _)
  | true =>
    have p : (fun i => !x i) ≤ y := by
      intro i
      cases hi : x i
      · simp [yes h i hi]
      · simp [hi]
    exact le_antisymm (Bool.le_true _) (by simpa only [orig, h] using mono p)

def neg (D : Fin m → Finset (Fin n)) (u : BitString m) (i : Fin n) :=
  decide (∃ j, i ∈ D j ∧ u j = true)

def core (D : Fin m → Finset (Fin n)) (c : Circuit signature n 1)
    (z : BitString (n + m)) : Bool :=
  run c (fun i => z (i.castAdd m)) (neg D (fun j => z (Fin.natAdd n j)))

theorem core_size (D : Fin m → Finset (Fin n)) (c : Circuit signature n 1) :
    Small ((2 * n + 1) * (2 * m + 1) + 2 * c.size) (core D c) := by
  let R (z : BitString (n + m)) := rails (fun i : Fin n => z (i.castAdd m))
    (neg D (fun j => z (Fin.natAdd n j)))
  have h : Vec ((2 * n + 1) * (2 * m + 1)) R := by
    refine combine _ fun i => ?_
    simp only [R, rails, Function.comp_apply]
    generalize mkRailWiring n i = j
    induction j using Fin.addCases with
    | right =>
      simp only [Fin.append_right]
      exact (const true).mono (by omega)
    | left j =>
      simp only [Fin.append_left]
      induction j using Fin.addCases with
      | left =>
        simp only [Fin.append_left]
        exact (literal _).mono (by omega)
      | right l =>
        simp only [Fin.append_right]
        exact gather (fun j => l ∈ D j)
  let d := (Monotone.dualRail c).mapOp Monotone.toDeMorgan
  refine pre (g := fun w => (Monotone.dualRail c).eval Monotone.interpretation w 0)
    h ⟨d, ?_, ?_, ?_⟩
  · simp [d, Monotone.size_dualRail]
  · exact cost_notCost_mapOp_toDeMorgan _
  · intro w
    unfold d
    rw [Circuit.eval_mapOp (I := Monotone.interpretation)]

def cut (a b : ℕ) (f : BitString n → Bool) := bandEval false true a (b + 1) f

def singleCost (n s : ℕ) := 2 * s + windowedInverterBinaryBound n 1 + 6

private theorem single (c : Circuit signature n 1) {a : ℕ} (ha : a ≤ n) :
    Small (singleCost n c.size) (cut a a (fn c)) := by
  have h := compileBand_spec false true (t₁ := a) (t₂ := a + 1) (by omega) (by omega) c
  refine ⟨_, ?_, ?_, h.eval_eq⟩
  · simpa [singleCost, bandLowerExt, bandUpperExt, Nat.clog_one_right] using h.size_le
  · simpa [bandLowerExt, bandUpperExt, Nat.clog_one_right] using h.notCost_eq

theorem thr (a : ℕ) :
    Small (singleCost n 1) (fun x : BitString n => decide (a ≤ weight x)) := by
  by_cases ha : a ≤ n
  · let c : Circuit signature n 1 := Circuit.oneGate (σ := signature) (.const true) Fin.elim0
    have e : cut a a (fn c) = fun x => decide (a ≤ weight x) := by
      funext x
      by_cases h : weight x < a
      · simp [cut, bandEval, h, Nat.not_le.mpr h]
      · have : fn c x = true := by rfl
        simp [cut, bandEval, h, this, Nat.le_of_not_gt h]
    rw [← e]
    exact single c ha
  · have e : (fun x : BitString n => decide (a ≤ weight x)) = fun _ => false := by
      funext x
      exact decide_eq_false (by have := weight_le_length x; omega)
    rw [e]
    exact (const false).mono (by unfold singleCost; omega)

theorem guard {f g : BitString n → Bool} (a b : ℕ) (h : Small s g)
    (ok : ∀ x, a ≤ weight x → weight x ≤ b → g x = f x) (le : a ≤ b) :
    Small (singleCost n 1 + (singleCost n 1 + s + 1) + 1) (cut a b f) := by
  have e : cut a b f = fun x =>
      decide (b + 1 ≤ weight x) || (decide (a ≤ weight x) && g x) := by
    funext x
    by_cases h₁ : weight x < a
    · simp [cut, bandEval, h₁, show ¬b + 1 ≤ weight x by omega, Nat.not_le.mpr h₁]
    by_cases h₂ : weight x < b + 1
    · simp [cut, bandEval, h₁, h₂, Nat.le_of_not_gt h₁, Nat.not_le.mpr h₂,
        ok x (by omega) (by omega)]
    · simp [cut, bandEval, h₁, h₂, Nat.le_of_not_gt h₂]
  rw [e]
  simpa using join (thr (n := n) (b + 1)) (join (thr a) h false) true

theorem eraseWeight {D : Finset (Fin n)} {x : BitString n} {i : Fin n}
    (hi : i ∈ D) (hx : x i = true) : weight (erase D x) < weight x := by
  have le : erase D x ≤ Function.update x i false := by
    intro j
    by_cases hj : j = i
    · simp [erase, hj, hi]
    · rw [Function.update_of_ne hj]
      unfold erase
      split <;> simp
  have := monotone_weight le
  have := weight_update_false hx
  omega

private theorem step {a b : ℕ} (D : Fin m → Finset (Fin n))
    (sep : Separates (b + 1) D) (c : Circuit signature n 1) (hc : Monotone (fn c))
    (x : BitString n) (lo : a ≤ weight x) (hi : weight x ≤ b + 1) :
    core D c (Fin.append x (fun j => cut a b (fn c) (erase (D j) x))) = fn c x := by
  simp only [core, Fin.append_left, Fin.append_right]
  apply railSandwich
  · intro ht i hxi
    obtain ⟨j, hj, e⟩ := sep x hi i hxi
    apply decide_eq_true
    refine ⟨j, hj, ?_⟩
    simp [e, cut, bandEval, Nat.not_lt_of_ge lo, ht]
  · intro ht i hxi
    apply decide_eq_false
    rintro ⟨j,hj,hj'⟩
    have lt := lt_of_lt_of_le (eraseWeight hj hxi) hi
    have e : fn c (erase (D j) x) = false := by
      have h : erase (D j) x ≤ x := by
        intro k; unfold erase; split <;> simp
      exact le_antisymm ((hc h).trans_eq ht) (Bool.false_le _)
    simp [cut, bandEval, lt, e] at hj'

/-- The factor m counts masks, not the number of input variables.
The exact singleton-width compiler is provided by Frontier. -/
def cost (n m s : ℕ) : ℕ → ℕ
  | 0 => singleCost n s
  | d + 1 => singleCost n 1 + (singleCost n 1 +
    (m * (n + cost n m s d) + ((2 * n + 1) * (2 * m + 1) + 2 * s)) + 1) + 1

/-- Zero-NOT simulation on all weights a through a + d, including both endpoints. -/
theorem maskedWindow (c : Circuit signature n 1) (hc : Monotone (fn c))
    (D : Fin m → Finset (Fin n)) (a d : ℕ) (hb : a + d ≤ n)
    (sep : Separates (a + d) D) :
    Small (cost n m c.size d) (cut a (a + d) (fn c)) := by
  induction d with
  | zero => exact single c (by omega)
  | succ d ih =>
    have child := ih (by omega) (fun x hx => sep x (by omega))
    have bank := combine (fun x j => cut a (a + d) (fn c) (erase (D j) x))
      (fun j => pre (eraseVec (D j)) child)
    refine guard a (a + d + 1) (share bank (core_size D c)) ?_ (by omega)
    exact step D sep c hc

open Finset
variable {b q : ℕ}

private abbrev MapN (n q : ℕ) := Fin n → Fin q

/-- A collision fixes one independent color. Replacing it by a free color
injects the colliding maps times the alphabet into all maps. -/
private theorem collide (i j : Fin n) (q : ℕ) :
    #{f : MapN n q | j ≠ i ∧ f i = f j} * q ≤ q ^ n := by
  let S := univ.filter (fun f : MapN n q => j ≠ i ∧ f i = f j)
  let e (z : ↥S × Fin q) := Function.update z.1.val i z.2
  have inj : Function.Injective e := by
    rintro ⟨⟨u, hu⟩, a⟩ ⟨⟨v, hv⟩, c⟩ h
    change Function.update u i a = Function.update v i c at h
    have same (t : Fin n) (ht : t ≠ i) : u t = v t := by
      simpa only [Function.update_of_ne ht] using congrFun h t
    obtain ⟨ne, eu⟩ := (mem_filter.mp hu).2
    have ev := (mem_filter.mp hv).2.2
    refine Prod.ext (Subtype.ext (funext fun t => ?_)) ?_
    · change u t = v t
      by_cases et : t = i
      · rw [et, eu, ev, same j ne]
      · exact same t et
    · simpa only [Function.update_self] using congrFun h i
  have hh := Fintype.card_le_of_injective e inj
  rw [Fintype.card_prod, Fintype.card_coe] at hh
  simpa [S, MapN] using hh

private def bad (q : ℕ) (u : Fin n × (Fin b → Fin n)) :=
  univ.biUnion fun t : Fin b =>
    univ.filter (fun f : MapN n q => u.2 t ≠ u.1 ∧ f u.1 = f (u.2 t))

private theorem few_bad (u : Fin n × (Fin b → Fin n)) (hq : q = 2 * (b + 1)) :
    2 * #(bad q u) ≤ q ^ n := by
  have h : #(bad q u) * q ≤ b * q ^ n := by
    refine (Nat.mul_le_mul_right q card_biUnion_le).trans ?_
    rw [sum_mul]
    exact (sum_le_sum (fun j _ => collide u.1 (u.2 j) q)).trans_eq (by simp)
  apply Nat.le_of_mul_le_mul_right (c := b + 1) _ (by omega)
  calc
    _ = #(bad q u) * q := by rw [hq]; ring
    _ ≤ b * q ^ n := h
    _ ≤ _ := by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (by omega)

private theorem family (n b q k : ℕ) (hq : q = 2 * (b + 1)) (hk : n ^ (b + 1) < 2 ^ k) :
    ∃ H : Fin k → MapN n q, ∀ u : Fin n × (Fin b → Fin n), ∃ j, H j ∉ bad q u := by
  have : NeZero q := ⟨by omega⟩
  refine exists_cover_of_scaled_card_lt
    (fun f : MapN n q => fun u : Fin n × (Fin b → Fin n) => f ∉ bad q u)
    1 2 k (fun u => ?_) ?_
  · simpa [Fintype.card_subtype, MapN] using few_bad u hq
  · simpa [pow_succ, Nat.mul_comm] using hk

def countMasks (n b : ℕ) := ((b + 1) * Nat.clog 2 n + 1) * (2 * (b + 1))

theorem isolated (n b : ℕ) :
    ∃ D : Fin (countMasks n b) → Finset (Fin n),
      ∀ S : Finset (Fin n), #S ≤ b → ∀ i ∉ S, ∃ t, i ∈ D t ∧ Disjoint (D t) S := by
  let k := (b + 1) * Nat.clog 2 n + 1
  let q := 2 * (b + 1)
  have hk : n ^ (b + 1) < 2 ^ k := by
    have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) (b + 1)
    rw [← pow_mul, mul_comm] at h
    exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  obtain ⟨H, hh⟩ := family n b q k rfl hk
  let e : Fin (countMasks n b) ≃ Fin k × Fin q := finProdFinEquiv.symm
  let D (t : Fin (countMasks n b)) := univ.filter fun i => H (e t).1 i = (e t).2
  refine ⟨D, ?_⟩
  intro S hs i hi
  let g : ↥S ↪ Fin b :=
    (Fintype.equivFin ↥S).toEmbedding.trans (Fin.castLEEmb (by simpa using hs))
  let xs := Function.extend g (fun j : ↥S => j.val) (fun _ => i)
  have he (j : ↥S) : xs (g j) = j.val := g.injective.extend_apply _ _ _
  obtain ⟨j, hj⟩ := hh (i,xs)
  refine ⟨e.symm (j,H j i), by simp [D], disjoint_left.mpr ?_⟩
  intro l hl hs'
  have eq : H j l = H j i := by simpa [D] using hl
  have ne : l ≠ i := fun h => hi (h ▸ hs')
  apply hj
  refine mem_biUnion.mpr ⟨g ⟨l,hs'⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  simp [he, ne, eq]

/-- Uniform per-node budget. -/
def work (n m s : ℕ) :=
  singleCost n s + (singleCost n 1 + (singleCost n 1 +
      (m * n + ((2 * n + 1) * (2 * m + 1) + 2 * s)) + 1) + 1)

theorem recurrence (n m s d : ℕ) : cost n m s d ≤ (m + 1) ^ d * work n m s := by
  induction d with
  | zero => simp [cost, work]
  | succ d ih =>
    have h : 1 ≤ (m + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    have h' := Nat.mul_le_mul_right (work n m s) h
    rw [one_mul] at h'
    have h'' := Nat.mul_le_mul_left m ih
    rw [cost, pow_succ]
    unfold work at *
    nlinarith only [h',h'']

def overhead (n m s : ℕ) :=
  let v := 5 * (2 * n) * n ^ 2 + 3 * (2 * n) * n + 6 * (2 * n)
  (2 * s + v + 6) + ((2 + v + 6) + ((2 + v + 6) +
      (m * n + ((2 * n + 1) * (2 * m + 1) + 2 * s)) + 1) + 1)

theorem work_le (hn : 0 < n) (h : m ≤ k) (s : ℕ) : work n m s ≤ overhead n k s := by
  have p := Nat.pow_clog_le_mul (by decide : 1 < 2) hn.ne'
  have l : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hB : windowedInverterBinaryBound n 1 ≤
      5 * (2 * n) * n ^ 2 + 3 * (2 * n) * n + 6 * (2 * n) := by
    unfold windowedInverterBinaryBound
    rw [Nat.sub_self, zero_mul, add_zero]
    apply Nat.add_le_add
    · apply (Nat.div_le_self _ 2).trans
      gcongr
    · gcongr
  unfold work singleCost overhead
  dsimp only
  gcongr

theorem mask_size (n b : ℕ) :
    countMasks n b + 1 ≤ 3 * (b + 1) ^ 2 * (Nat.clog 2 n + 1) := by
  unfold countMasks
  ring_nf
  omega

private theorem log_factor_power {d : ℕ} (hd : 2 ≤ d) (edge : (d + 1) ^ d ≤ n)
    (hsmall : d = 2 → 10 ≤ n) : (2 * (Nat.clog 2 n + 1)) ^ d ≤ n ^ 2 := by
  let L := Nat.clog 2 n
  let q := L / d
  have hdiv : d * q + L % d = L := Nat.div_add_mod L d
  have hmod := Nat.mod_lt L (by omega : 0 < d)
  have hL : L + 1 ≤ d * (q + 1) := by
    rw [Nat.mul_succ]
    omega
  change (2 * (L + 1)) ^ d ≤ n ^ 2
  by_cases hq : 3 ≤ q
  · have hqpow := Nat.mul_le_mul_left 2 (Nat.add_two_le_two_pow (show 2 ≤ q - 1 by omega))
    rw [show q - 1 + 2 = q + 1 by omega, ← pow_succ', show q - 1 + 1 = q by omega] at hqpow
    have hbern := pow_add_mul_le_add_pow (a := d) (b := 1) (Nat.zero_le _)
      (Nat.zero_le _) d
    have hpow : d * d ^ (d - 1) = d ^ d := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    simp only [Nat.cast_id, mul_one, hpow, ← two_mul] at hbern
    have hlog := Nat.pow_clog_le_mul (by decide : 1 < 2)
      (ne_of_gt ((Nat.pow_pos (by omega : 0 < d + 1)).trans_le edge))
    have hqd : q * d ≤ L := by
      rw [Nat.mul_comm]
      omega
    have hfactor : 2 * (L + 1) ≤ d * 2 ^ q := calc
      _ ≤ 2 * (d * (q + 1)) := Nat.mul_le_mul_left 2 hL
      _ = d * (2 * (q + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left d hqpow
    calc
      _ ≤ (d * 2 ^ q) ^ d := Nat.pow_le_pow_left hfactor _
      _ = d ^ d * 2 ^ (q * d) := by rw [mul_pow, pow_mul]
      _ ≤ d ^ d * (2 * n) :=
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) hqd).trans hlog)
      _ = (2 * d ^ d) * n := by ring
      _ ≤ n ^ 2 := by simpa only [pow_two] using
        Nat.mul_le_mul_right n (hbern.trans edge)
  have hL' : L + 1 ≤ 3 * d := hL.trans
    ((Nat.mul_le_mul_left d (show q + 1 ≤ 3 by omega)).trans_eq (Nat.mul_comm _ _))
  by_cases h4 : 4 ≤ d
  · have hbase : 2 * (L + 1) ≤ (d + 1) ^ 2 := by
      nlinarith only [hL', Nat.mul_le_mul_left d h4]
    exact (Nat.pow_le_pow_left hbase d).trans (by
      rw [← pow_mul, Nat.mul_comm 2 d, pow_mul]
      exact Nat.pow_le_pow_left edge 2)
  rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl
  · have hn := hsmall rfl
    have hbase : 2 * (L + 1) ≤ n := by
      by_cases h12 : 12 ≤ n
      · omega
      · have : L ≤ 4 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
        omega
    exact Nat.pow_le_pow_left hbase 2
  · have hn : 64 ≤ n := edge
    by_cases h7 : L ≤ 7
    · exact (Nat.pow_le_pow_left (show 2 * (L + 1) ≤ 16 by omega) 3).trans
        (Nat.pow_le_pow_left hn 2)
    · have hn' : 128 < n := (Nat.lt_clog_iff_pow_lt (by decide)).mp
        (show 7 < L by omega)
      exact (Nat.pow_le_pow_left (show 2 * (L + 1) ≤ 18 by omega) 3).trans
        ((by decide : 18 ^ 3 ≤ 128 ^ 2).trans (Nat.pow_le_pow_left hn'.le 2))

private theorem mask_power {d : ℕ} (hd : d ≤ b) (edge : (b + 1) ^ d ≤ n) :
    (countMasks n b + 1) ^ d ≤ n ^ 4 := by
  have hn : 0 < n := (Nat.pow_pos (by omega : 0 < b + 1)).trans_le edge
  rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl | rfl | hd2
  · rw [pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  · simp only [pow_one] at edge ⊢
    have h3 (h : 4 ≤ n) : 3 * (Nat.clog 2 n + 1) ≤ n ^ 2 := by
      have hlog : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
      nlinarith only [h, hlog, Nat.mul_le_mul_left n h]
    by_cases h : 4 ≤ n
    · calc
        _ ≤ 3 * (b + 1) ^ 2 * (Nat.clog 2 n + 1) := mask_size n b
        _ = (b + 1) ^ 2 * (3 * (Nat.clog 2 n + 1)) := by ring
        _ ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left edge 2) (h3 h)
        _ = n ^ 4 := by ring
    · have hmask : countMasks n b ≤ countMasks n (n - 1) := by
        unfold countMasks
        gcongr <;> omega
      rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;>
        exact (Nat.add_le_add_right hmask 1).trans (by decide)
  have hs := (Nat.pow_le_pow_left (Nat.succ_le_succ hd) d).trans edge
  by_cases h9 : d = 2 ∧ n < 10
  · obtain ⟨h, hn'⟩ := h9
    have hn9 : n = 9 := by
      rw [h] at hs
      norm_num at hs
      omega
    rw [hn9, h] at edge ⊢
    have hb : b ≤ 2 := by
      have h := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        (edge.trans (by decide : 9 ≤ 3 ^ 2))
      omega
    have hmask : countMasks 9 b ≤ countMasks 9 2 := by
      unfold countMasks
      gcongr
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right hmask 1) 2).trans (by decide)
  have hf := log_factor_power hd2 hs (fun h => by omega)
  have hbase : countMasks n b + 1 ≤ (b + 1) ^ 2 * (2 * (Nat.clog 2 n + 1)) := by
    unfold countMasks
    nlinarith only [show 2 ≤ b by omega, Nat.zero_le (b ^ 2)]
  refine (Nat.pow_le_pow_left hbase _).trans ?_
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2 d, pow_mul, show n ^ 4 = n ^ 2 * n ^ 2 by ring]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left edge 2) hf

/-- Polynomial bound on the lower side of the cube. -/
theorem polynomial_low (c : Circuit signature n 1) (hc : Monotone (fn c))
    (a d : ℕ) (hb : a + d ≤ n) (edge : (a + d + 1) ^ d ≤ n) :
    Small (n ^ 4 * overhead n (3 * (n + 1) ^ 3) c.size) (cut a (a + d) (fn c)) := by
  obtain ⟨D, hD⟩ := isolated n (a + d)
  have sep : Separates (a + d) D := by
    intro x h i hi
    obtain ⟨t, ht, hd⟩ := hD (univ.filter fun j => x j = true) h i (by simp [hi])
    refine ⟨t, ht, ?_⟩
    funext j
    by_cases hj : j ∈ D t
    · have hp : x j ≠ true := fun e => disjoint_left.mp hd hj (mem_filter.mpr ⟨mem_univ _,e⟩)
      simp [erase, hj, Bool.not_eq_true _ |>.mp hp]
    · simp [erase, hj]
  have l : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have cm : countMasks n (a + d) ≤ 3 * (n + 1) ^ 3 := by
    refine le_trans (Nat.le_succ _) ((mask_size n (a + d)).trans ?_)
    rw [show 3 * (n + 1) ^ 3 = 3 * (n + 1) ^ 2 * (n + 1) by ring]
    gcongr
  have power := mask_power (Nat.le_add_left d a) edge
  have hn : 0 < n := (Nat.pow_pos (by omega : 0 < a + d + 1)).trans_le edge
  exact (maskedWindow c hc D a d hb sep).mono
    ((recurrence _ _ _ _).trans (Nat.mul_le_mul power (work_le hn cm _)))

private def flipGate : signature.Hom signature where
  toFun
    | .and => .or
    | .or => .and
    | .not => .not
    | .const b => .const (!b)
  arity_eq op := by cases op <;> rfl

private def flipI : Interpretation signature Bool := fun op x =>
  !(interpretation op (fun i => !x i))

private instance : flipGate.Preserves flipI interpretation where
  interpret_eq op x := by
    cases op with
    | const b => rfl
    | not =>
      change (!x 0) = !(!(!x 0))
      simp
    | and =>
      change (x 0 || x 1) = !((!x 0) && (!x 1))
      cases x 0 <;> cases x 1 <;> rfl
    | or =>
      change (x 0 && x 1) = !((!x 0) || (!x 1))
      cases x 0 <;> cases x 1 <;> rfl

def flip (x : BitString n) : BitString n := fun i => !x i

private theorem flipEval (c : Circuit signature n 1) (x : BitString n) :
    fn (c.mapOp flipGate) x = !(fn c (flip x)) := by
  rw [fn, Circuit.eval_mapOp (I := flipI)]
  apply c.program.trace_rel (I := flipI) (J := interpretation) (x := x)
    (y := flip x) (fun u v => u = !v) _ _ (c.outputs 0)
  · intro j; simp [flip]
  · intro j a b h
    have e : (fun i => !a i) = b := by funext i; simp [h i]
    unfold flipI
    rw [e]

theorem Small.dual {f : BitString n → Bool} (h : Small s f) :
    Small s (fun x => !(f (flip x))) := by
  obtain ⟨c, cs, cn, ce⟩ := h
  refine ⟨c.mapOp flipGate, cs, ?_, ?_⟩
  · have eq : notCost ∘ flipGate = notCost := by funext op; cases op <;> rfl
    change (c.program.mapOp flipGate).cost _ = _
    rwa [Program.cost_mapOp, eq]
  · intro x
    exact (flipEval c x).trans (congrArg Bool.not (ce (flip x)))

/-- The mask bound applies at either end of the cube. Here d is the
difference between the upper and lower weights (window length minus one). -/
theorem polynomial_edges (c : Circuit signature n 1) (hc : Monotone (fn c))
    (a d : ℕ) (hb : a + d ≤ n) (edge : (min (a + d) (n - a) + 1) ^ d ≤ n) :
    Small (n ^ 4 * overhead n (3 * (n + 1) ^ 3) c.size) (cut a (a + d) (fn c)) := by
  by_cases e : a + d ≤ n - a
  · rw [min_eq_left e] at edge
    exact polynomial_low c hc a d hb edge
  rw [min_eq_right (by omega)] at edge
  have hm : Monotone (fn (c.mapOp flipGate)) := by
    intro x y he
    have h : flip y ≤ flip x := by
      intro i
      have := he i
      unfold flip
      cases h₁ : x i <;> cases h₂ : y i <;> simp_all
    rw [flipEval, flipEval]
    have := hc h
    generalize fn c (flip x) = u at *
    generalize fn c (flip y) = v at *
    cases u <;> cases v <;> simp_all
  let l := n - (a + d)
  have he : l + d = n - a := by unfold l; omega
  have lo := polynomial_low (c.mapOp flipGate) hm l d (by omega) (by rwa [he])
  have eq : (fun x => !(cut l (l + d) (fn (c.mapOp flipGate)) (flip x))) =
      cut a (a + d) (fn c) := by
    funext x
    have hx : weight (flip x) = n - weight x := (weight_not x).trans (by rw [Fintype.card_fin])
    have hxx : flip (flip x) = x := by funext i; simp [flip]
    have hw := weight_le_length x
    unfold cut bandEval
    rw [flipEval, hxx, hx]
    dsimp [l]
    split_ifs <;> first | rfl | exact Bool.not_not _ | omega
  exact eq ▸ lo.dual

private theorem overhead_bound (n s : ℕ) :
    overhead n (3 * (n + 1) ^ 3) s ≤ 128 * (n + 1) ^ 4 + 4 * s := by
  unfold overhead
  dsimp only
  nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4)]

/-- At either end of the cube, the window width and distance from that end give
a polynomial total gate bound. The output is false below `a` and true above `a + d`.
The circuit counts all gates, including constants, and uses no NOT gates. -/
public theorem exists_sparseBand (c : Circuit signature n 1)
    (hc : Monotone fun x => c.eval interpretation x 0)
    (a d : ℕ) (edge : (min (a + d) (n - a) + 1) ^ d ≤ n) :
    ∃ C : Circuit signature n 1, C.size ≤ n ^ 4 * (128 * (n + 1) ^ 4 + 4 * c.size) ∧
      C.program.cost notCost = 0 ∧
      ∀ x, C.eval interpretation x 0 =
        bandEval false true a (a + d + 1) (fun y => c.eval interpretation y 0) x := by
  change Small _ (cut a (a + d) (fn c))
  have hn : 0 < n :=
    (Nat.pow_pos (by omega : 0 < min (a + d) (n - a) + 1)).trans_le edge
  by_cases ha : a ≤ n
  · let w := min d (n - a)
    have hwd : w ≤ d := min_le_left _ _
    have hw : w ≤ n - a := min_le_right _ _
    have hedge : (min (a + w) (n - a) + 1) ^ w ≤ n :=
      (Nat.pow_le_pow_left (Nat.succ_le_succ (min_le_min_right _ (Nat.add_le_add_left hwd a)))
        w).trans ((Nat.pow_le_pow_right (by omega) hwd).trans edge)
    have hcut : cut a (a + w) (fn c) = cut a (a + d) (fn c) := by
      by_cases h : d ≤ n - a
      · simp only [w, min_eq_left h]
      have hsum : a + w = n := by
        change a + min d (n - a) = n
        rw [min_eq_right (by omega : n - a ≤ d)]
        omega
      funext x
      have hx := weight_le_length x
      simp only [cut, bandEval, hsum, show weight x < n + 1 by omega,
        show weight x < a + d + 1 by omega, ↓reduceIte]
    rw [← hcut]
    exact (polynomial_edges c hc a w (by omega) hedge).mono
      (Nat.mul_le_mul_left _ (overhead_bound _ _))
  have hcut : cut a (a + d) (fn c) = fun _ => false := by
    funext x
    exact bandEval_of_weight_lt false true _ ((weight_le_length x).trans_lt (by omega))
  rw [hcut]
  exact (const false).mono (Nat.mul_pos (Nat.pow_pos hn) (by positivity))

-- Four layers on a genuine input, including a width excluded by the old logarithmic guard.
private example :
    ∃ C : Circuit signature 64 1, C.program.cost notCost = 0 ∧
      ∀ x, C.eval interpretation x 0 = bandEval false true 0 4 (fun y => y 0) x := by
  let c : Circuit signature 64 1 := Circuit.wiring signature (fun _ => 0)
  obtain ⟨C, _, h, e⟩ := exists_sparseBand c (fun _ _ he => he 0) 0 3 (by decide)
  exact ⟨C, h, e⟩

-- A small cube with the upper endpoint outside its range.
private example :
    ∃ C : Circuit signature 2 1, C.program.cost notCost = 0 ∧
      ∀ x, C.eval interpretation x 0 = bandEval false true 2 4 (fun y => y 0) x := by
  let c : Circuit signature 2 1 := Circuit.wiring signature (fun _ => 0)
  obtain ⟨C, _, h, e⟩ := exists_sparseBand c (fun _ _ he => he 0) 2 1 (by decide)
  exact ⟨C, h, e⟩

/-! ### One-sided colorings

Clearing a color deletes all its present inputs. An absent position with an occupied
color can use another position in its color as its negative rail. This ensures that
every coloring accepts a true input, while an injective coloring suffices to reject
a false input. Take the AND over a perfect hash family.
-/
namespace Color
noncomputable section

variable {n m : ℕ} (h : Fin n → Fin m) (c : Circuit signature n 1)

def clear (x : BitString n) (i : Fin n) :=
  erase (Finset.univ.filter fun j => h j = h i) x

def alt (x : BitString n) (i : Fin n) :=
  decide (∃ j, j ≠ i ∧ h j = h i ∧ x j = true)

def approx (a : ℕ) : ℕ → BitString n → Bool
  | 0 => cut a a (fn c)
  | d + 1 => cut a (a + d + 1) (fun x =>
      run c x (fun i => alt h x i || approx a d (clear h x i)))

theorem clear_le (x : BitString n) (i : Fin n) : clear h x i ≤ x := by
  intro j
  unfold clear erase
  split <;> simp

theorem clear_inj {x : BitString n} (e : Set.InjOn h {j | x j = true}) (i : Fin n) :
    Set.InjOn h {j | clear h x i j = true} :=
  e.mono (fun j hj => Bool.le_iff_imp.mp (clear_le h x i j) hj)

theorem correct (hc : Monotone (fn c)) (a d : ℕ) (x : BitString n) :
    (cut a (a + d) (fn c) x = true → approx h c a d x = true) ∧
    (Set.InjOn h {j | x j = true} → cut a (a + d) (fn c) x = false → approx h c a d x = false) := by
  induction d generalizing x with
  | zero => simp [approx]
  | succ d ih =>
    rw [Nat.add_succ, approx]
    by_cases low : weight x < a
    · simp [cut, bandEval, low]
    by_cases hi : weight x < a + d + 1 + 1
    · simp only [cut, bandEval, low, hi, ite_false, ite_true]
      constructor
      · intro yes
        rw [railSandwich c x _ _ (by simp [yes]), yes]
        intro _ i xi
        rw [Bool.or_eq_true]
        by_cases hit : alt h x i = true
        · exact Or.inl hit
        right
        have eq : clear h x i = x := by
          funext j
          by_cases same : h j = h i
          · have hj : x j = false := by
              by_contra! on
              apply hit
              exact decide_eq_true ⟨j, by rintro rfl; simp [xi] at on, same, by simpa using on⟩
            simp [clear, erase, same, hj]
          · simp [clear, erase, same]
        rw [eq]
        apply (ih x).1
        simp [cut, bandEval, low, yes]
      · intro inj no
        rw [railSandwich c x _ (by simp [no]) _, no]
        intro _ i xi
        have clearWeight : weight (clear h x i) < weight x :=
          eraseWeight (by simp) xi
        have nf : fn c (clear h x i) = false :=
          le_antisymm ((hc (clear_le h x i)).trans_eq no) (Bool.false_le _)
        have child := (ih (clear h x i)).2 (clear_inj h inj i) (by
          simp [cut, bandEval, nf, show weight (clear h x i) < a + d + 1 by omega])
        have off : alt h x i = false := by
          apply decide_eq_false
          rintro ⟨j, ne, e, on⟩
          exact ne (inj on xi e)
        simp [off, child]
    · simp [cut, bandEval, low, hi]

variable {r : ℕ}

-- The first n signals give the child selected for each position. The
-- second n signals supply companions from the same color class.
private def masks : Fin (n + n) → Finset (Fin n) :=
  Fin.append (fun i => {i}) (fun j => univ.filter (fun i => j ≠ i ∧ h j = h i))

private theorem neg_eq (x y : BitString n) :
    neg (masks h) (Fin.append y x) = fun i => alt h x i || y i := by
  funext i
  rw [Bool.eq_iff_iff]
  simp only [neg, alt, decide_eq_true_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨j, hj, on⟩
    induction j using Fin.addCases with
    | left j =>
      simp only [masks, Fin.append_left, mem_singleton] at hj
      right
      simpa only [hj, Fin.append_left] using on
    | right j =>
      simp only [masks, Fin.append_right, mem_filter] at hj
      exact Or.inl ⟨j, hj.2.1, hj.2.2, by simpa only [Fin.append_right] using on⟩
  · rintro (⟨j, ne, e, on⟩ | on)
    · refine ⟨Fin.natAdd n j, ?_, ?_⟩
      · rw [masks, Fin.append_right]
        exact mem_filter.mpr ⟨mem_univ _, ne, e⟩
      · rw [Fin.append_right, on]
    · exact ⟨i.castAdd n, by simp [masks], by simp [on]⟩

private def input (D : Finset (Fin n)) (z : BitString (n + r)) :=
  erase D (fun i => z (i.castAdd r))

private def children (idx : Fin n → Fin r) (z : BitString (n + r)) :=
  fun i => z (Fin.natAdd n (idx i))

private def node (a b : ℕ) (D : Finset (Fin n)) (idx : Fin n → Fin r)
    (z : BitString (n + r)) :=
  let x := input D z
  decide (b + 1 ≤ weight x) || (decide (a ≤ weight x) &&
    run c x (fun i => alt h x i || children idx z i))

private theorem input_size (D : Finset (Fin n)) {i : Fin n} :
    Small 1 (fun z : BitString (n + r) => input D z i) := by
  by_cases e : i ∈ D
  · simpa only [input, erase, e, ite_true] using (const (n := n + r) false)
  · simpa only [input, erase, e, ite_false] using (literal (i.castAdd r))

private def stepCost (n s : ℕ) :=
  (n * 1 + singleCost n 1) + ((n * 1 + singleCost n 1) +
    ((n + (n + n)) * 1 + ((2 * n + 1) * (2 * (n + n) + 1) + 2 * s)) + 1) + 1

private theorem node_size (a b : ℕ) (D : Finset (Fin n)) (idx : Fin n → Fin r) :
    Small (stepCost n c.size) (node h c a b D idx) := by
  let pack (z : BitString (n + r)) :=
    Fin.append (input D z) (Fin.append (children idx z) (input D z))
  have bank : Vec ((n + (n + n)) * 1) pack := by
    refine combine pack fun i => ?_
    unfold pack
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact input_size D
    | right i =>
      simp only [Fin.append_right]
      induction i using Fin.addCases with
      | left i => simp only [Fin.append_left]; exact literal _
      | right i => simp only [Fin.append_right]; exact input_size D
  have inp : Vec (n * 1) (fun z : BitString (n + r) => input D z) :=
    combine _ (fun _ => input_size D)
  have built := join (pre inp (thr (b + 1)))
    (join (pre inp (thr a)) (pre bank (core_size (masks h) c)) false) true
  simp only [core, pack, Fin.append_left, Fin.append_right, neg_eq, Bool.false_eq_true,
    ite_false, ite_true] at built
  exact built

-- Index a bank by the set of colors already cleared. Two different deletion
-- orders refer to the same output whenever the cleared sets agree.
private def deleted (T : Finset (Fin m)) := univ.filter (fun i => h i ∈ T)

private theorem next_input (x : BitString n) (T : Finset (Fin m)) (i : Fin n) :
    erase (deleted h (insert (h i) T)) x = clear h (erase (deleted h T) x) i := by
  funext j
  by_cases e : h j = h i <;> simp [clear, erase, deleted, e]

private theorem shareBank {F : BitString n → BitString r}
    {G : BitString (n + r) → BitString r} (f : Vec s F) (g : Vec t G) :
    Vec (s + t) (fun x => G (Fin.append x (F x))) := by
  obtain ⟨p, hp, np, ep⟩ := f
  obtain ⟨q, hq, nq, eq⟩ := g
  let pass := (Circuit.wiring signature (id : Fin n → Fin n)).append p
  refine ⟨q.comp pass, ?_, ?_, ?_⟩
  · simp only [pass, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring]
    omega
  · rw [Circuit.cost_program_comp, nq]
    unfold pass
    rw [Circuit.cost_program_append, Circuit.cost_program_wiring, np, zero_add, zero_add]
  · intro x
    simp only [pass, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring, ep, eq]
    rfl

private theorem node_eval (a j : ℕ) (T : Finset (Fin m)) (x : BitString n)
    (idx : Fin n → Fin r) (y : BitString r)
    (ih : ∀ i, y (idx i) =
      approx h c a j (erase (deleted h (insert (h i) T)) x)) :
    node h c a (a + j + 1) (deleted h T) idx (Fin.append x y) =
      approx h c a (j + 1) (erase (deleted h T) x) := by
  have val : input (deleted h T) (Fin.append x y) = erase (deleted h T) x := by
    simp only [input, Fin.append_left]
  simp only [node, val, children, Fin.append_right, ih, next_input, approx, Nat.add_succ,
    cut, bandEval]
  split_ifs <;> simp_all
  omega

private def nodeBudget (n s : ℕ) :=
  n + singleCost n s + stepCost n s

private theorem layers (a d : ℕ) (ha : a ≤ n) (T : Fin r → Finset (Fin m))
    (cover : ∀ U : Finset (Fin m), #U ≤ d → ∃ j, T j = U) (l : ℕ) :
    ∃ F : BitString n → BitString r,
      Vec ((l + 1) * (r * nodeBudget n c.size)) F ∧
      ∀ x j, #(T j) + l ≤ d → F x j = approx h c a l (erase (deleted h (T j)) x) := by
  induction l with
  | zero =>
    let F (x : BitString n) (i : Fin r) := cut a a (fn c) (erase (deleted h (T i)) x)
    refine ⟨F,?_, fun _ _ _ => rfl⟩
    rw [zero_add, one_mul]
    refine combine _ fun i => ?_
    exact (pre (eraseVec _) (single c ha)).mono (by unfold nodeBudget; omega)
  | succ l ih =>
    obtain ⟨F, bank, eval⟩ := ih
    have lookup (j : Fin r) (i : Fin n) :
        ∃ w, #(T j) + (l + 1) ≤ d → T w = insert (h i) (T j) := by
      by_cases good : #(T j) + (l + 1) ≤ d
      · have := card_insert_le (h i) (T j)
        obtain ⟨w, e⟩ := cover (insert (h i) (T j)) (by omega)
        exact ⟨w, fun _ => e⟩
      exact ⟨j, fun e => (good e).elim⟩
    choose idx hidx using lookup
    let G (z : BitString (n + r)) (j : Fin r) :=
      node h c a (a + l + 1) (deleted h (T j)) (idx j) z
    have next : Vec (r * nodeBudget n c.size) G := by
      refine combine G fun j => ?_
      exact (node_size h c _ _ _ _).mono (by unfold nodeBudget; omega)
    rw [Nat.succ_add, Nat.succ_mul]
    refine ⟨_, shareBank bank next,?_⟩
    intro x j good
    refine node_eval h c a l (T j) x (idx j) (F x) fun i => ?_
    have := card_insert_le (h i) (T j)
    rw [eval x _ (by rw [hidx j i good]; omega), hidx j i good]

private theorem approx_size (a d : ℕ) (ha : a ≤ n) :
    Small ((d + 1) * (#{U : Finset (Fin m) | #U ≤ d} * nodeBudget n c.size) + 1)
      (approx h c a d) := by
  let S := univ.filter fun U : Finset (Fin m) => #U ≤ d
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = #S by simp)).symm
  let T := fun i => (e i).val
  have cover (U : Finset (Fin m)) (le : #U ≤ d) : ∃ i, T i = U := by
    refine ⟨e.symm ⟨U, mem_filter.mpr ⟨mem_univ _, le⟩⟩,?_⟩
    simp [T]
  obtain ⟨F, bank, eval⟩ := layers h c a d ha T cover d
  obtain ⟨i, hi⟩ := cover ∅ (by simp)
  have out := pre bank (literal i)
  have same (x : BitString n) : F x i = approx h c a d x := by
    rw [eval x i (by simp [hi]), hi]
    have eq : erase (deleted h ∅) x = x := by funext j; simp [erase, deleted]
    rw [eq]
  simp only [same] at out
  exact out

private theorem allColorings (P : Finset (Fin n → Fin m)) (a d : ℕ) (ha : a ≤ n) :
    Small (#P * ((d + 1) * (#{U : Finset (Fin m) | #U ≤ d} * nodeBudget n c.size) + 2) + 1)
      (fun x => decide (∀ h ∈ P, approx h c a d x = true)) := by
  induction P using Finset.induction_on with
  | empty => simpa using (const (n := n) true)
  | @insert i P hi ih =>
    have step := join (approx_size i c a d ha) ih false
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    convert step using 1
    · omega
    · funext x
      simp

private theorem all_correct {P : Finset (Fin n → Fin m)} (a d : ℕ)
    (perf : IsPerfectHashFamily P (min (a + d) n)) (hc : Monotone (fn c)) :
    (fun x => decide (∀ h ∈ P, approx h c a d x = true)) = cut a (a + d) (fn c) := by
  funext x
  cases e : cut a (a + d) (fn c) x with
  | true => exact decide_eq_true (fun h _ => (correct h c hc a d x).1 e)
  | false =>
    have wt : weight x ≤ a + d := by
      by_contra! lt
      simp [cut, bandEval, show ¬ weight x < a by omega, show ¬ weight x < a + d + 1 by omega] at e
    let S := univ.filter fun i => x i = true
    have hs : #S ≤ min (a + d) n := le_min wt (weight_le_length x)
    obtain ⟨T, sub, sz⟩ := exists_superset_card_eq hs (by simp)
    obtain ⟨f, inP, inj⟩ := perf T sz
    have clean : Set.InjOn f {j | x j = true} :=
      inj.mono (fun i hi => sub (mem_filter.mpr ⟨mem_univ i, hi⟩))
    apply decide_eq_false
    intro all
    exact Bool.noConfusion (((correct f c hc a d x).2 clean e).symm.trans (all f inP))

private theorem node_bound (hn : 0 < n) :
    nodeBudget n s ≤ 128 * (n + 1) ^ 4 + 4 * s := by
  have le : 2 * n + 6 ≤ 3 * (n + 1) ^ 3 := by nlinarith [Nat.zero_le (n ^ 3)]
  refine le_trans ?_ ((work_le hn le s).trans (overhead_bound n s))
  unfold work nodeBudget stepCost
  nlinarith

private theorem cut_on_empty (c : Circuit signature 0 1) (b : ℕ) :
    cut 0 b (fn c) = fun _ => fn c Fin.elim0 := by
  funext x
  have hx : weight x = 0 := Nat.eq_zero_of_le_zero (weight_le_length x)
  unfold cut bandEval
  rw [hx, ite_eq_right (Nat.lt_irrefl 0), ite_eq_left (Nat.zero_lt_succ b)]
  exact congrArg (fn c) (Subsingleton.elim _ _)

/-- For d ≥ 1 and upper weight b = a + d, share the circuit for each set
of cleared colors at each depth. The bound is polynomial in n and the source
size times `(18 * (⌊b/d⌋ + 1)^2)^d`. In particular the entire initial segment
through weight O(log n) admits polynomial size for polynomial-size sources.
The coloring family is chosen nonuniformly. -/
public theorem exists_coloredBand (hc : Monotone fun x => c.eval interpretation x 0)
    (a d : ℕ) (hd : 0 < d) :
    ∃ C : Circuit signature n 1,
      C.size ≤ (n + 1) * (18 * ((a + d) / d + 1) ^ 2) ^ d *
        ((d + 1) * (128 * (n + 1) ^ 4 + 4 * c.size) + 2) + 1 ∧
      C.program.cost notCost = 0 ∧
      ∀ x, C.eval interpretation x 0 =
        bandEval false true a (a + d + 1) (fun y => c.eval interpretation y 0) x := by
  change Small _ (cut a (a + d) (fn c))
  by_cases ha : n < a
  · have eq : cut a (a + d) (fn c) = fun _ => false := by
      funext x
      exact bandEval_of_weight_lt false true _ ((weight_le_length x).trans_lt ha)
    rw [eq]
    exact (const false).mono (by omega)
  by_cases hn : n = 0
  · subst n
    have ha0 : a = 0 := by omega
    subst a
    rw [zero_add, cut_on_empty]
    exact (const (fn c Fin.elim0)).mono (by omega)
  obtain ⟨m, P, perf, tests, states⟩ := exists_windowColorings n (min (a + d) n) d hd
  have built := allColorings c P a d (Nat.le_of_not_gt ha)
  rw [all_correct c a d perf hc] at built
  let K := (6 * ((a + d) / d + 1) ^ 2) ^ d
  let A := 128 * (n + 1) ^ 4 + 4 * c.size
  have kn : 1 ≤ K := by
    unfold K
    exact Nat.one_le_pow _ _ (by positivity)
  have cap : #{U : Finset (Fin m) | #U ≤ d} ≤ K := states.trans (by
    unfold K
    gcongr
    exact min_le_left _ _)
  have price := node_bound (s := c.size) (Nat.pos_of_ne_zero hn)
  apply built.mono
  apply Nat.add_le_add_right
  calc
    _ ≤ (n + 1) * 3 ^ d * ((d + 1) * (K * A) + 2) :=
      Nat.mul_le_mul tests (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul cap price)) _)
    _ ≤ (n + 1) * 3 ^ d * (K * ((d + 1) * A + 2)) := by
      apply Nat.mul_le_mul_left
      rw [mul_add K ((d + 1) * A) 2, mul_left_comm K (d + 1)]
      omega
    _ = _ := by
      rw [show 18 * ((a + d) / d + 1) ^ 2 = 3 * (6 * ((a + d) / d + 1) ^ 2) by ring,
        mul_pow]
      unfold A K
      ring

/-- Polynomial size for windows ending at or below log₂ n, including single layers. -/
public theorem exists_logBand (hc : Monotone fun x => c.eval interpretation x 0)
    (a d : ℕ) (hb : a + d ≤ Nat.log 2 n) :
    ∃ C : Circuit signature n 1,
      C.size ≤ (n + 1) * n ^ 7 * ((n + 1) * (128 * (n + 1) ^ 4 + 4 * c.size) + 2) + 1 ∧
      C.program.cost notCost = 0 ∧
      ∀ x, C.eval interpretation x 0 =
        bandEval false true a (a + d + 1) (fun y => c.eval interpretation y 0) x := by
  have bd : a + d ≤ n := hb.trans (Nat.log_le_self _ _)
  by_cases hn : n = 0
  · subst n
    have ha : a = 0 := by omega
    have hd : d = 0 := by omega
    subst a d
    change Small _ (cut 0 0 (fn c))
    rw [cut_on_empty]
    exact (const (fn c Fin.elim0)).mono (by omega)
  by_cases hd : d = 0
  · subst d
    change Small _ (cut a a (fn c))
    have hs : singleCost n c.size ≤ nodeBudget n c.size := by
      unfold nodeBudget
      omega
    refine (single c (by omega : a ≤ n)).mono
      (hs.trans ((node_bound (Nat.pos_of_ne_zero hn)).trans ?_))
    calc
      _ ≤ (n + 1) * (128 * (n + 1) ^ 4 + 4 * c.size) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (n + 1) * n ^ 7 * ((n + 1) * (128 * (n + 1) ^ 4 + 4 * c.size) + 2) + 1 := by
        have : 0 < (n + 1) * n ^ 7 := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
        exact ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ this)).trans
          (Nat.le_add_right _ _)
  have pd : 2 ^ (a + d) ≤ n := Nat.pow_le_of_le_log hn hb
  have p : ((a + d) / d + 1) ^ d ≤ n := by
    refine le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := (a + d) / d)) d) ?_
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self (a + d) d)).trans pd
  have factor : (18 * ((a + d) / d + 1) ^ 2) ^ d ≤ n ^ 7 := by
    have e : 18 ^ d ≤ n ^ 5 := by
      calc
        _ ≤ (2 ^ 5) ^ d := Nat.pow_le_pow_left (by decide) _
        _ = (2 ^ d) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ n ^ 5 := Nat.pow_le_pow_left
          ((Nat.pow_le_pow_right (by decide) (show d ≤ a + d by omega)).trans pd) _
    rw [mul_pow,← pow_mul, mul_comm 2 d, pow_mul, show n ^ 7 = n ^ 5 * n ^ 2 from pow_add n 5 2]
    exact Nat.mul_le_mul e (Nat.pow_le_pow_left p _)
  obtain ⟨C, size, zero, eval⟩ := exists_coloredBand c hc a d (Nat.pos_of_ne_zero hd)
  refine ⟨C, size.trans ?_, zero, eval⟩
  have : d ≤ n := by omega
  gcongr

-- Seven layers at the lower end. The power guard of
-- exists_sparseBand would require 7^6 ≤ 64 for this example.
private example :
    ∃ C : Circuit signature 64 1, C.program.cost notCost = 0 ∧
      ∀ x, C.eval interpretation x 0 = bandEval false true 0 7 (fun y => y 0) x := by
  let source : Circuit signature 64 1 := Circuit.wiring signature (fun _ => 0)
  obtain ⟨C, _, h, e⟩ := exists_logBand source (fun _ _ he => he 0) 0 6 (by decide)
  exact ⟨C, h, e⟩

private example :
    ∃ C : Circuit signature 2 1, C.program.cost notCost = 0 ∧
      ∀ x, C.eval interpretation x 0 = bandEval false true 1 4 (fun y => y 0) x := by
  let source : Circuit signature 2 1 := Circuit.wiring signature (fun _ => 0)
  obtain ⟨C, _, h, e⟩ := exists_coloredBand source (fun _ _ he => he 0) 1 2 (by decide)
  exact ⟨C, h, e⟩

private example :
    ∃ C : Circuit signature 0 1, C.size ≤ 1 ∧ C.program.cost notCost = 0 ∧
      ∀ x, C.eval interpretation x 0 = true := by
  let source : Circuit signature 0 1 := Circuit.oneGate (σ := signature) (.const true) Fin.elim0
  have hsource (x : BitString 0) : source.eval interpretation x 0 = true := by
    unfold source
    rw [Circuit.eval_oneGate]
    rfl
  have hm : Monotone fun x => source.eval interpretation x 0 := by
    intro x y _
    rw [Subsingleton.elim x y]
  obtain ⟨C, size, h, e⟩ := exists_logBand source hm 0 0 (by decide)
  have eval (x : BitString 0) : C.eval interpretation x 0 = true := by
    have hx : weight x = 0 := Nat.eq_zero_of_le_zero (weight_le_length x)
    simpa [bandEval, hx, hsource] using e x
  exact ⟨C, by simpa using size, h, eval⟩

end
end Color
end Cslib.Circuits.Boolean.MarkovFischer.SparseWindow
