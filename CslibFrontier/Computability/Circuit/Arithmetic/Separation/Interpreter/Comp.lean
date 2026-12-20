/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.Accel
import CslibFrontier.Foundations.Data.List.Blocks
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-!
# Weighted functions computed by formulas

`Interpreter.Does θ F x Q c` says four things:

* all runs of the formula `F` at the tree `x` stop;
* they use no named constants;
* the accepting runs have cost at most `c`;
* for every function `φ` of the value, their weighted sum is that of the list `Q` of
  (weight, value) pairs (`Interpreter.wsum`).

`Interpreter.Gives θ F x o c` is the case `Q = [(1, o)]`. Its rules follow the formulas, so the
evaluation of compound programs can be bounded compositionally.

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], module `NS1.Comp`.

## Main definitions

* `Interpreter.wsum`, `Interpreter.bindW`, `Interpreter.Does`, `Interpreter.Gives`.

## Main results

* `Interpreter.Does.plain`: the plain sum of a formula that `Does`.
* `Interpreter.Does.cons`, `Does.app`, `Does.lett`, `Does.run`, `Does.ite_true`, `Does.ite_false`,
  `Does.either`, `Does.theta`: rules for the formulas.
* `Interpreter.Gives.after`, `Interpreter.Does.of_gives`.
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Interpreter

open Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree

variable {A : Type} [CommRing A] {θ : List Bool → A}

/-- Weighted sums over a list of pairs (weight, value). -/
@[expose] def wsum (Q : List (A × Tree)) (φ : Tree → A) : A := (Q.map fun q => q.1 * φ q.2).sum

@[simp] theorem wsum_nil (φ : Tree → A) : wsum ([] : List (A × Tree)) φ = 0 := rfl

@[simp] theorem wsum_cons (q : A × Tree) (Q : List (A × Tree)) (φ : Tree → A) :
    wsum (q :: Q) φ = q.1 * φ q.2 + wsum Q φ := by simp [wsum]

theorem wsum_append (Q Q' : List (A × Tree)) (φ : Tree → A) : wsum (Q ++ Q') φ = wsum Q φ +
    wsum Q' φ := by
  simp [wsum]

theorem wsum_congr {Q : List (A × Tree)} {φ φ' : Tree → A} (h : ∀ q ∈ Q, φ q.2 = φ' q.2) : wsum Q
    φ = wsum Q φ' := by
  unfold wsum
  congr 1
  exact List.map_congr_left fun q hq => by rw [h q hq]

/-- First `Q`, then `R` at the value. -/
@[expose] def bindW (Q : List (A × Tree)) (R : Tree → List (A × Tree)) : List (A × Tree) :=
  Q.flatMap fun q => (R q.2).map fun p => (q.1 * p.1, p.2)

theorem wsum_bindW (Q : List (A × Tree)) (R : Tree → List (A × Tree)) (φ : Tree → A) :
    wsum (bindW Q R) φ = wsum Q fun o => wsum (R o) φ := by
  simp [wsum, bindW, List.sum_map_flatMap, Function.comp_def, mul_assoc, ← List.sum_map_mul_left]

theorem mem_bindW {Q : List (A × Tree)} {R : Tree → List (A × Tree)} {p : A × Tree}
    (h : p ∈ bindW Q R) :
    ∃ q ∈ Q, ∃ r ∈ R q.2, p.2 = r.2 ∧ p.1 = q.1 * r.1 := by
  simp only [bindW, List.mem_flatMap, List.mem_map] at h
  obtain ⟨q, hq, r, hr, rfl⟩ := h
  exact ⟨q, hq, r, hr, rfl, rfl⟩

theorem mem_bindW_of {Q : List (A × Tree)} {R : Tree → List (A × Tree)} {q r : A × Tree}
    (hq : q ∈ Q)
    (hr : r ∈ R q.2) : (q.1 * r.1, r.2) ∈ bindW Q R :=
  List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨r, hr, rfl⟩⟩

/-- The formula computes the weighted list `Q` at `x`. -/
@[expose] def Does (θ : List Bool → A) (F : Fm) (x : Tree) (Q : List (A × Tree)) (c : ℕ) : Prop :=
  ∃ l, Ev θ F x l ∧ (∀ r ∈ l, r.bill = [] ∧ r.cost ≤ c ∧ ∃ q ∈ Q, q.2 = r.out) ∧
    ∀ φ : Tree → A, (l.map fun r => r.th * φ r.out).sum = wsum Q φ

/-- The formula has the value `o` at `x`, with weight 1. -/
@[expose] def Gives (θ : List Bool → A) (F : Fm) (x o : Tree) (c : ℕ) : Prop :=
    Does θ F x [(1, o)] c

namespace Does

variable {F G H : Fm} {x : Tree} {Q : List (A × Tree)} {c d : ℕ}

theorem mono (h : Does θ F x Q c) (hc : c ≤ d) : Does θ F x Q d :=
  match h with
  | ⟨l, h1, h2, h3⟩ => ⟨l, h1, fun r hr => ⟨(h2 r hr).1, (h2 r hr).2.1.trans hc, (h2 r hr).2.2⟩, h3⟩

/-- Replace the list by an equivalent one. -/
theorem congr {Q' : List (A × Tree)} (h : Does θ F x Q c) (h1 : ∀ q ∈ Q, ∃ q' ∈ Q', q'.2 = q.2)
    (h2 : ∀ φ : Tree → A, wsum Q φ = wsum Q' φ) : Does θ F x Q' c := by
  obtain ⟨l, e1, e2, e3⟩ := h
  refine ⟨l, e1, fun r hr => ⟨(e2 r hr).1, (e2 r hr).2.1, ?_⟩, fun φ => (e3 φ).trans (h2 φ)⟩
  obtain ⟨q, hq, hqr⟩ := (e2 r hr).2.2
  obtain ⟨q', hq', e⟩ := h1 q hq
  exact ⟨q', hq', e.trans hqr⟩

theorem hl (h : Does θ F x Q c) : Hl θ F x :=
  match h with
  | ⟨_, h1, _⟩ => h1.hl

theorem evl (h : Does θ F x Q c) :
    (∀ r ∈ Cslib.Circuits.Arithmetic.Separation.Interpreter.evl θ F x,
        r.bill = [] ∧ r.cost ≤ c ∧ ∃ q ∈ Q, q.2 = r.out) ∧
    ∀ φ : Tree → A,
        ((Cslib.Circuits.Arithmetic.Separation.Interpreter.evl θ F x).map fun r => r.th *
            φ r.out).sum = wsum Q φ :=
  match h with
  | ⟨_, h1, h2, h3⟩ => h1.evl ▸ ⟨h2, h3⟩

/-- A computation is a plain sum. -/
theorem plain (h : Does θ F x Q c) : Plain θ c (.cons F.code x) ∧ pv θ (.cons F.code x) =
    (Q.map Prod.fst).sum := by
  obtain ⟨h1, h2⟩ := h.evl
  refine ⟨⟨by simpa [Fm.ofTree_code] using h.hl, fun r hr => ?_⟩,
    by simpa [pv, pval, Fm.ofTree_code, wsum] using h2 fun _ => 1⟩
  simp only [hd_cons, tl_cons, Fm.ofTree_code] at hr
  exact ⟨(h1 r hr).1, (h1 r hr).2.1⟩

theorem of_dt {o : Tree} (h : Dt θ F x o c) : Does θ F x [(1, o)] c :=
  ⟨_, h, by simp [Run.det], fun _ => by simp [Run.det]⟩

/-- Weighted sum after sequencing a prefix run `r` and ticking outputs by `f`. -/
private theorem sum_seq_tick (r : Run A) (l : List (Run A)) (f : Run A → Tree) (φ : Tree → A) :
    ((l.map fun s => (r.seq s).tick (f s)).map fun u => u.th * φ u.out).sum =
      r.th * (l.map fun s => s.th * φ (f s)).sum := by
  simp [Function.comp_def, Run.seq, Run.tick, mul_assoc, ← List.sum_map_mul_left]

/-- Summing a constant multiple of run weights over a deterministic-output run list. -/
private theorem sum_const_of_gives {l : List (Run A)} {o : Tree}
    (h : ∀ φ : Tree → A, (l.map fun r => r.th * φ r.out).sum = wsum [(1, o)] φ) (a : A) :
    (l.map fun r => r.th * a).sum = a := by
  simpa [wsum] using h fun _ => a

/-- Pairs. -/
theorem cons {R : List (A × Tree)} (hF : Does θ F x Q c)
    (hG : Does θ G x R d) : Does θ (.cons F G) x
    (Q.flatMap fun q => R.map fun r => (q.1 * r.1, .cons q.2 r.2)) (c + d + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  refine ⟨_, Ev.cons e1 f1, ?_, fun φ => ?_⟩
  · intro _ hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r1, h1, r2, h2, rfl⟩ := hu
    obtain ⟨a1, a2, q, hq, a3⟩ := e2 r1 h1
    obtain ⟨b1, b2, p, hp, b3⟩ := f2 r2 h2
    exact ⟨by simp [Run.seq, Run.tick, a1, b1], by simp only [Run.seq, Run.tick]; omega,
      (q.1 * p.1, .cons q.2 p.2), List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨p, hp, rfl⟩⟩,
      by simp [Run.tick, a3, b3]⟩
  · simp only [List.sum_map_flatMap, sum_seq_tick]
    rw [List.map_congr_left (g := fun r : Run A => r.th * wsum R fun o' => φ (r.out.cons o'))
      fun r _ => congrArg (r.th * ·) (f3 _), e3 fun o => wsum R fun o' => φ (.cons o o')]
    simp [wsum, List.sum_map_flatMap, Function.comp_def, mul_assoc, ← List.sum_map_mul_left]

/-- Apply a fixed program to the value. -/
theorem app {p : Tree} {R : Tree → List (A × Tree)} (hF : Does θ F x Q c)
    (hG : ∀ q ∈ Q, Does θ (Fm.ofTree p) q.2 (R q.2) d) : Does θ (app p F) x (bindW Q R)
        (c + d + 2) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  have hG' : ∀ s ∈ l, Does θ (Fm.ofTree p) s.out (R s.out) d := fun s hs => by
    obtain ⟨-, -, q, hq, h⟩ := e2 s hs
    exact h ▸ hG q hq
  refine ⟨_, Ev.app e1 fun s hs => (hG' s hs).hl, ?_, fun φ => ?_⟩
  · intro u hu
    obtain ⟨s, hs, t, ht, h1, h2, h3, -⟩ := mem_app hu
    obtain ⟨a1, a2, q, hq, a3⟩ := e2 s hs
    obtain ⟨b1, b2, r, hr, b3⟩ := (hG' s hs).evl.1 t ht
    exact ⟨by rw [h2, a1, b1]; rfl, by omega, (q.1 * r.1, r.2), mem_bindW_of hq (a3 ▸ hr),
      by rw [h3, ← b3]⟩
  · simp only [wsum_bindW, List.sum_map_flatMap, sum_seq_tick]
    rw [← wsum_congr (φ := fun o =>
        ((Cslib.Circuits.Arithmetic.Separation.Interpreter.evl θ (Fm.ofTree p) o).map
          fun t => t.th * φ t.out).sum) fun q hq => (hG q hq).evl.2 φ, ← e3]
    simp [Run.seq, Run.det]

/-- `let`. -/
theorem lett {R : Tree → List (A × Tree)} (hF : Does θ F x Q c)
    (hG : ∀ q ∈ Q, Does θ G q.2 (R q.2) d) :
    Does θ (lett F G) x (bindW Q R) (c + d + 2) :=
  app (p := G.code) hF (by rw [Fm.ofTree_code]; exact hG)

/-- `let`, with the argument kept. -/
theorem letk {R : Tree → List (A × Tree)} (hF : Does θ F x Q c)
    (hG : ∀ q ∈ Q, Does θ G (.cons x q.2) (R q.2) d) :
    Does θ (Cslib.Circuits.Arithmetic.Separation.Interpreter.lett (.cons .id F) G) x (bindW Q R)
        (c + d + 4) := by
  have h1 := (of_dt (Dt.id x)).cons hF
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, one_mul] at h1
  refine ((h1.lett (G := G) (R := fun o => R o.tl) (d := d) fun q hq => by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact hG q' hq').congr ?_ fun φ => ?_).mono (by omega)
  · intro p hp
    obtain ⟨q, hq, r, hr, h3, -⟩ := mem_bindW hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact ⟨_, mem_bindW_of hq' hr, h3.symm⟩
  · rw [wsum_bindW, wsum_bindW]
    simp [wsum, Function.comp_def]

/-- The runs of a formula with the one value `o` (with weight `1`) all have the value `o`. -/
theorem out_eq {o : Tree} {l : List (Run A)}
    (e2 : ∀ r ∈ l, r.bill = [] ∧ r.cost ≤ c ∧ ∃ q ∈ [((1 : A), o)], q.2 = r.out) :
    ∀ r ∈ l, r.out = o := fun r hr =>
  match e2 r hr with
  | ⟨_, _, _, hq, h⟩ => (List.mem_singleton.1 hq ▸ h).symm

/-- Apply a program that is the value of a formula. -/
theorem run {p y : Tree} {R : List (A × Tree)} {e : ℕ} (hF : Gives θ F x p c) (hG : Gives θ G x y d)
    (h : Does θ (Fm.ofTree p) y R e) : Does θ (.run F G) x R (c + d + e + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  have ho := out_eq e2
  have ho' := out_eq f2
  refine ⟨_, Ev.run' e1 f1 fun r hr s hs => by rw [ho r hr, ho' s hs]; exact h.hl, ?_, fun φ => ?_⟩
  · intro _ hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, t, ht, rfl⟩ := hu
    rw [ho r hr, ho' s hs] at ht
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2, -⟩ := f2 s hs
    obtain ⟨c1, c2, c3⟩ := h.evl.1 t ht
    exact ⟨by simp [Run.seq, Run.tick, a1, b1, c1], by simp only [Run.seq, Run.tick]; omega, c3⟩
  · simp only [List.sum_map_flatMap]
    rw [List.map_congr_left (g := fun r => r.th * wsum R φ) fun r hr => by
      rw [List.map_congr_left (g := fun s => s.th * (r.th * wsum R φ)) fun s hs => by
        rw [ho r hr, ho' s hs, sum_seq_tick, h.evl.2 φ]
        simp only [Run.seq]
        ring, sum_const_of_gives f3]]
    exact sum_const_of_gives e3 _

/-- A branch `K` of an `ite` whose condition has the one value `o`: the branch that `o` selects. -/
theorem ite_of {K : Fm} {o : Tree} (hF : Gives θ F x o c) (hK : Does θ K x Q d)
    (hev : ∀ {l l' : List (Run A)}, Ev θ F x l → (∀ r ∈ l, r.out = o) → Ev θ K x l' →
      Ev θ (.ite F G H) x (l.flatMap fun r => l'.map fun s => (r.seq s).tick s.out)) :
    Does θ (.ite F G H) x Q (c + d + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hK
  refine ⟨_, hev e1 (out_eq e2) f1, ?_, fun φ => ?_⟩
  · intro _ hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2, b3⟩ := f2 s hs
    exact ⟨by simp [Run.seq, Run.tick, a1, b1], by simp only [Run.seq, Run.tick]; omega, b3⟩
  · simp only [List.sum_map_flatMap, sum_seq_tick, f3]
    exact sum_const_of_gives e3 _

theorem ite_true {o : Tree} (hF : Gives θ F x o c) (ho : o ≠ .nil) (hG : Does θ G x Q d) :
    Does θ (.ite F G H) x Q (c + d + 1) :=
  ite_of hF hG fun e1 hout f1 =>
    Ev.ite (L := fun _ => _) e1 (fun _ _ _ => f1)
        (fun r hr h => absurd ((hout r hr).symm.trans h) ho)

theorem ite_false (hF : Gives θ F x .nil c) (hH : Does θ H x Q d) :
    Does θ (.ite F G H) x Q (c + d + 1) :=
  ite_of hF hH fun e1 hout f1 =>
    Ev.ite (L := fun _ => _) e1 (fun r hr h => absurd (hout r hr) h) (fun _ _ _ => f1)

/-- Guess between two formulas. -/
theorem either {R : List (A × Tree)} (hG : Does θ G x Q c) (hH : Does θ H x R d) :
    Does θ (.ite .guess G H) x (Q ++ R) (max c d + 2) := by
  obtain ⟨l, e1, e2, e3⟩ := hG
  obtain ⟨l', f1, f2, f3⟩ := hH
  refine ⟨_,
      Ev.ite (L := fun r => if r.out = .nil then l' else l) (Ev.guess x)
          (fun _ _ h => by rw [ite_eq_right h]; exact e1)
    (fun _ _ h => by rw [ite_eq_left h]; exact f1), ?_, fun φ => ?_⟩
  · intro _ hu
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
      List.mem_map, Run.det, Tree.one, _root_.ite_true, reduceCtorEq, _root_.ite_false] at hu
    rcases hu with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨a1, a2, q, hq, a3⟩ := f2 s hs
      exact ⟨by simp [Run.seq, Run.tick, a1], by simp only [Run.seq, Run.tick]; omega,
        q, List.mem_append_right _ hq, a3⟩
    · obtain ⟨a1, a2, q, hq, a3⟩ := e2 s hs
      exact ⟨by simp [Run.seq, Run.tick, a1], by simp only [Run.seq, Run.tick]; omega,
        q, List.mem_append_left _ hq, a3⟩
  · rw [wsum_append, ← e3 φ, ← f3 φ, add_comm]
    simp [Run.det, Run.seq, Run.tick, Tree.one, Function.comp_def]

theorem fail (x : Tree) : Does θ .fail x [] 0 := ⟨[], .fail x, by simp, by simp⟩

/-- Multiply by a constant of `A`. -/
theorem theta {o : Tree} (h : Gives θ F x o c) :
    Does θ (.theta F) x [(θ o.path, .nil)] (c + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := h
  have hout := out_eq e2
  refine ⟨_, Ev.theta e1, ?_, fun φ => ?_⟩
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
    exact ⟨(e2 r hr).1, Nat.succ_le_succ (e2 r hr).2.1, _, List.mem_singleton_self _, rfl⟩
  · rw [List.map_map, List.map_congr_left (g := fun r => r.th * (θ o.path * φ .nil)) fun r hr => by
      simp only [Function.comp_apply, hout r hr, mul_assoc]]
    simpa [wsum] using sum_const_of_gives e3 (θ o.path * φ .nil)

/-- A step that maps the value of every run by `f` (as `hd` and `tl` do) maps a value `o` to
`f o`. -/
theorem tick {G : Fm} {f : Tree → Tree} {o : Tree} (h : Gives θ F x o c)
    (hG : ∀ {l}, Ev θ F x l → Ev θ G x (l.map fun r => r.tick (f r.out))) :
    Gives θ G x (f o) (c + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := h
  have hout := out_eq e2
  refine ⟨_, hG e1, ?_, fun φ => ?_⟩
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
    exact ⟨(e2 r hr).1, Nat.succ_le_succ (e2 r hr).2.1, _, List.mem_singleton_self _,
      by simp [Run.tick, hout r hr]⟩
  · rw [List.map_map, List.map_congr_left (g := fun r => r.th * φ (f o)) fun r hr => by
      simp only [Function.comp_apply, Run.tick, hout r hr]]
    simpa [wsum] using sum_const_of_gives e3 (φ (f o))

end Does

namespace Gives

variable {F G H : Fm} {x o o' : Tree} {c d : ℕ}

theorem mono (h : Gives θ F x o c) (hc : c ≤ d) : Gives θ F x o d := Does.mono h hc

theorem id (x : Tree) : Gives θ .id x x 1 := Does.of_dt (Dt.id x)

theorem quote (a x : Tree) : Gives θ (.quote a) x a 1 := Does.of_dt (Dt.quote a x)

theorem hd (h : Gives θ F x o c) : Gives θ (.hd F) x o.hd (c + 1) := Does.tick h Ev.hd

theorem tl (h : Gives θ F x o c) : Gives θ (.tl F) x o.tl (c + 1) := Does.tick h Ev.tl

theorem cons (h : Gives θ F x o c) (h' : Gives θ G x o' d) : Gives θ (.cons F G) x (.cons o o')
    (c + d + 1) := by
  have := Does.cons h h'
  simpa [Gives] using this

theorem app {p : Tree} (h : Gives θ F x o c) (h' : Gives θ (Fm.ofTree p) o o' d) :
    Gives θ (Cslib.Circuits.Arithmetic.Separation.Interpreter.app p F) x o' (c + d + 2) := by
  simpa [Gives, bindW] using Does.app (p := p) (R := fun _ => [(1, o')]) h (d := d)
    fun _ hq => List.mem_singleton.1 hq ▸ h'

theorem lett (h : Gives θ F x o c)
    (h' : Gives θ G o o' d) : Gives θ (Cslib.Circuits.Arithmetic.Separation.Interpreter.lett F G) x
        o' (c + d + 2) :=
  app (p := G.code) h (by rw [Fm.ofTree_code]; exact h')

theorem letk (h : Gives θ F x o c) (h' : Gives θ G (.cons x o) o' d) :
    Gives θ (Cslib.Circuits.Arithmetic.Separation.Interpreter.lett (.cons .id F) G) x o'
        (c + d + 4) :=
  (((id x).cons h).lett h').mono (by omega)

theorem run {p y : Tree} {e : ℕ} (hF : Gives θ F x p c) (hG : Gives θ G x y d)
    (h : Gives θ (Fm.ofTree p) y o e) :
    Gives θ (.run F G) x o (c + d + e + 1) := Does.run hF hG h

theorem ite_true (hF : Gives θ F x o c) (ho : o ≠ .nil) (hG : Gives θ G x o' d) :
    Gives θ (.ite F G H) x o' (c + d + 1) := Does.ite_true hF ho hG

theorem ite_false (hF : Gives θ F x .nil c)
    (hH : Gives θ H x o' d) : Gives θ (.ite F G H) x o' (c + d + 1) :=
  Does.ite_false hF hH

/-- A computation, then a deterministic one. -/
theorem after {Q : List (A × Tree)} (h : Does θ F x Q c)
    {f : Tree → Tree} (h' : ∀ q ∈ Q, Gives θ G q.2 (f q.2) d) :
    Does θ (Cslib.Circuits.Arithmetic.Separation.Interpreter.lett F G) x
        (Q.map fun q => (q.1, f q.2)) (c + d + 2) := by
  have := h.lett (R := fun o => [(1, f o)]) h'
  simpa [bindW, ← List.map_eq_flatMap] using this

end Gives

/-- The weighted list of a deterministic computation followed by another one. -/
theorem Does.of_gives {F G : Fm} {x o : Tree} {Q : List (A × Tree)} {c d : ℕ} (h : Gives θ F x o c)
    (h' : Does θ G o Q d) : Does θ (Cslib.Circuits.Arithmetic.Separation.Interpreter.lett F G) x Q
        (c + d + 2) := by
  simpa [bindW] using Does.lett (R := fun _ => Q) h (G := G) (d := d)
    fun _ hq => List.mem_singleton.1 hq ▸ h'

end Cslib.Circuits.Arithmetic.Separation.Interpreter
