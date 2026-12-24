/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Search
public import CslibFrontier.Computability.WordRAM.SymbolicExec.WP
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Correctness and cost of the rounds

`RoundState` is what holds between two rounds, and `roundPot` bounds the instructions that are left.
`wp_roundCode` shows that a round keeps the one and pays for itself with the other.

A search costs `fullCost n`, which is quadratic. It is paid for by moving a pointer over a start, or
by a time-point that becomes under way. There are at most `n + m` starts, and each time-point
becomes under way once, so at most `2n + m` searches run.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encode_ne_one encodeDist_top encodeDist_coe)

variable {n m w B : ℕ}

/-- The memory holds the pointers `nxt`. -/
@[expose] def NextAt (n m : ℕ) (nxt : Fin n → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ v : Fin n, mem (aNext n m + v) = nxt v

/-- What holds between rounds, for `r` time-points passed by the outer loop and a stack of height
`t`. -/
structure RoundState (I : Instance) (B : ℕ) (mem : ℕ → ℕ) (r t : ℕ)
    (O : Fin I.n → Fin I.n → WithTop ℤ) (st nxt : Fin I.n → ℕ) (stk : ℕ → Fin I.n) : Prop where
  net : NetAt I mem
  req : ReqAt I.n O mem
  bound (i j) : encodeDist (O i j) ≤ B
  stat : StatAt I.n I.m st mem
  next : NextAt I.n I.m nxt mem
  stack (i) : i < t → mem (aStack I.n I.m + i) = stk i
  inj (i j) : i < t → j < t → stk i = stk j → i = j
  way (v) : st v = 1 ↔ ∃ i < t, stk i = v
  stat_le (v) : st v ≤ 2
  next_le (v) : nxt v ≤ I.m + 1
  chain (i) : i + 1 < t → I.net.NegEdge .instantaneous (stk (i + 1)) (stk i)
  root_le : r ≤ I.n
  root (v : Fin I.n) : v.val < r → st v = 2
  prog : ∃ fin D rank, I.net.SearchProgress O (fun v => st v = 2) fin D rank ∧
    ∀ x s, startWord s < nxt x → (∀ k, s = some k → I.net.act k = x) → fin x s

variable {mem : ℕ → ℕ} {I : Instance} {r t : ℕ} {O : Fin I.n → Fin I.n → WithTop ℤ}
  {st nxt : Fin I.n → ℕ} {stk : ℕ → Fin I.n}

/-- Writing one of the entries from the address `b` on updates the function that they hold. -/
private theorem entry_update {f : Fin n → ℕ} {b : ℕ} (h : ∀ v : Fin n, mem (b + v) = f v)
    (u : Fin n) (c : ℕ) (v : Fin n) :
    Function.update mem (b + u) c (b + v) = Function.update f u c v := by
  have hi : Function.Injective fun v : Fin n => b + v.val := fun _ _ e =>
    Fin.ext (Nat.add_left_cancel e)
  rw [← funext h]
  exact Function.update_apply_of_injective mem hi u c v

private theorem update_le {f : Fin n → ℕ} {b c : ℕ} (h : ∀ v, f v ≤ b) (hc : c ≤ b)
    (u v : Fin n) : Function.update f u c v ≤ b := by
  by_cases hv : v = u
  · rwa [hv, Function.update_self]
  · rw [Function.update_of_ne hv]
    exact h v

/-- The states, pointers and stack lie apart from the network. -/
private theorem NetAt.update (h : NetAt I mem) {a : ℕ} (h₁ : aStat I.n I.m ≤ a)
    (h₂ : a < aLink I.n I.m) (c : ℕ) : NetAt I (Function.update mem a c) :=
  h.congr fun b _ hb => Function.update_of_ne (by
    simp only [aStat, aSeen] at h₁
    omega) ..

/-- The states, pointers and stack lie apart from the ordinary edges. -/
private theorem ReqAt.update {O : Fin n → Fin n → WithTop ℤ} (h : ReqAt n O mem) {a : ℕ}
    (h₁ : aStat n m ≤ a) (c : ℕ) : ReqAt n O (Function.update mem a c) :=
  h.congr fun b hb => Function.update_of_ne (by
    simp only [aStat, aSeen, aDist] at h₁
    omega) ..

private theorem RoundState.height_le (h : RoundState I B mem r t O st nxt stk) : t ≤ I.n := by
  have := Fintype.card_le_of_injective (fun i : Fin t => stk i) fun i j e =>
    Fin.ext (h.inj i j i.isLt j.isLt e)
  simpa using this

/-- The state does not depend on the memory that a search uses. -/
private theorem RoundState.congr (h : RoundState I B mem r t O st nxt stk) {mem' : ℕ → ℕ}
    (he : ∀ a, a < aDist I.n I.m ∨ aStat I.n I.m ≤ a → mem' a = mem a) :
    RoundState I B mem' r t O st nxt stk where
  net := h.net.congr fun a _ ha => he a (ha.imp id fun h => by
    simp only [aLink, aStack, aNext] at h; omega)
  req := h.req.congr fun a ha => he a (.inl (by simp only [aDist]; omega))
  bound := h.bound
  stat v := by rw [he _ (.inr (by omega))]; exact h.stat v
  next v := by rw [he _ (.inr (by simp only [aNext]; omega))]; exact h.next v
  stack i hi := by rw [he _ (.inr (by simp only [aStack, aNext]; omega))]; exact h.stack i hi
  inj := h.inj
  way := h.way
  stat_le := h.stat_le
  next_le := h.next_le
  chain := h.chain
  root_le := h.root_le
  root := h.root
  prog := h.prog

/-- The outer loop may pass a finished time-point. -/
private theorem RoundState.advance (h : RoundState I B mem r t O st nxt stk)
    {v : Fin I.n} (hv : v.val = r)
    (h2 : st v = 2) : RoundState I B mem (r + 1) t O st nxt stk :=
  { h with
    root_le := by have := v.isLt; omega
    root := fun u hu => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | hu
      · exact h.root u hu
      · rwa [Fin.ext (hu.trans hv.symm)] }

private theorem done_update {st : Fin n → ℕ} {u : Fin n} (hu : st u ≠ 2) :
    (fun v => Function.update st u 1 v = 2) = fun v => st v = 2 := by
  funext v
  by_cases hv : v = u
  · subst hv
    simp [hu]
  · simp [hv]

/-- A time-point that is not finished is not one that the outer loop has passed. -/
private theorem RoundState.root_update (h : RoundState I B mem r t O st nxt stk) {u : Fin I.n}
    (hu : st u ≠ 2) (c : ℕ) (v : Fin I.n) (hv : v.val < r) : Function.update st u c v = 2 := by
  have := h.root v hv
  rwa [Function.update_of_ne (by rintro rfl; exact hu this)]

private theorem startWord_le (s : Option (Fin m)) : startWord s ≤ m := by
  cases s with
  | none => exact le_rfl
  | some k => exact k.isLt.le

/-- A new time-point may be pushed, if it has a negative edge to the top of the stack. -/
private theorem RoundState.push (h : RoundState I B mem r t O st nxt stk) {u : Fin I.n}
    (hu : st u = 0) (hc : ∀ i, i + 1 = t → I.net.NegEdge .instantaneous u (stk i)) :
    RoundState I B (Function.update (Function.update mem (aStat I.n I.m + u) 1)
      (aStack I.n I.m + t) u) r (t + 1) O (Function.update st u 1) nxt
      (Function.update stk t u) := by
  have hun := u.isLt
  have hnew : ∀ i < t, stk i ≠ u := fun i hi e => by
    have := (h.way u).mpr ⟨i, hi, e⟩
    omega
  have ht : t < I.n := by
    have := Fintype.card_lt_of_injective_of_notMem (fun i : Fin t => stk i)
      (fun i j e => Fin.ext (h.inj i j i.isLt j.isLt e)) (b := u)
      fun ⟨i, hi⟩ => hnew i i.isLt hi
    simpa using this
  have h₁ : aStat I.n I.m ≤ aStat I.n I.m + u := Nat.le_add_right _ _
  have h₂ : aStat I.n I.m ≤ aStack I.n I.m + t := by
    simp only [aStack, aNext]
    omega
  constructor
  · refine (h.net.update h₁ ?_ 1).update h₂ ?_ u
    · simp only [aLink, aStack, aNext]
      omega
    · simp only [aLink]
      omega
  · exact (h.req.update h₁ 1).update h₂ u
  · exact h.bound
  · intro v
    rw [Function.update_of_ne (by simp only [aStack, aNext]; omega)]
    exact entry_update h.stat u 1 v
  · intro v
    rw [Function.update_of_ne (by simp only [aStack]; omega),
      Function.update_of_ne (by simp only [aNext]; omega)]
    exact h.next v
  · intro i hi
    by_cases hit : i = t
    · rw [hit, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hit,
        Function.update_of_ne (by simp only [aStack, aNext]; omega)]
      exact h.stack i (by omega)
  · intro i j hi hj e
    by_cases hit : i = t <;> by_cases hjt : j = t
    · omega
    · rw [hit, Function.update_self, Function.update_of_ne hjt] at e
      exact absurd e.symm (hnew j (by omega))
    · rw [hjt, Function.update_self, Function.update_of_ne hit] at e
      exact absurd e (hnew i (by omega))
    · rw [Function.update_of_ne hit, Function.update_of_ne hjt] at e
      exact h.inj i j (by omega) (by omega) e
  · intro v
    by_cases hv : v = u
    · subst hv
      simp only [Function.update_self, true_iff]
      exact ⟨t, by omega, Function.update_self ..⟩
    · rw [Function.update_of_ne hv, h.way]
      refine ⟨fun ⟨i, hi, e⟩ => ⟨i, by omega, by rwa [Function.update_of_ne (by omega)]⟩, ?_⟩
      rintro ⟨i, hi, e⟩
      by_cases hit : i = t
      · rw [hit, Function.update_self] at e
        exact absurd e.symm hv
      · rw [Function.update_of_ne hit] at e
        exact ⟨i, by omega, e⟩
  · exact update_le h.stat_le (by omega) u
  · exact h.next_le
  · intro i hi
    rw [Function.update_of_ne (a := i) (by omega)]
    by_cases hit : i + 1 = t
    · rw [hit, Function.update_self]
      exact hc i hit
    · rw [Function.update_of_ne hit]
      exact h.chain i (by omega)
  · exact h.root_le
  · exact h.root_update (by omega) 1
  · obtain ⟨fin, D, rank, hP, hf⟩ := h.prog
    exact ⟨fin, D, rank, by rwa [done_update (by omega)], hf⟩

/-- The top of the stack is finished when no start is left. -/
private theorem RoundState.pop (h : RoundState I B mem r (t + 1) O st nxt stk)
    (hx : nxt (stk t) = I.m + 1) :
    RoundState I B (Function.update mem (aStat I.n I.m + stk t) 2) r t O
      (Function.update st (stk t) 2) nxt stk := by
  have hun := (stk t).isLt
  have h1 : st (stk t) = 1 := (h.way _).mpr ⟨t, by omega, rfl⟩
  constructor
  · refine h.net.update (Nat.le_add_right _ _) ?_ 2
    simp only [aLink, aStack, aNext]
    omega
  · exact h.req.update (Nat.le_add_right _ _) 2
  · exact h.bound
  · exact entry_update h.stat (stk t) 2
  · intro v
    rw [Function.update_of_ne (by simp only [aNext]; omega)]
    exact h.next v
  · intro i hi
    rw [Function.update_of_ne (by simp only [aStack, aNext]; omega)]
    exact h.stack i (by omega)
  · exact fun i j hi hj => h.inj i j (by omega) (by omega)
  · intro v
    by_cases hv : v = stk t
    · subst hv
      simp only [Function.update_self, OfNat.ofNat_ne_one, false_iff]
      rintro ⟨i, hi, e⟩
      have := h.inj i t (by omega) (by omega) e
      omega
    · rw [Function.update_of_ne hv, h.way]
      refine ⟨?_, fun ⟨i, hi, e⟩ => ⟨i, by omega, e⟩⟩
      rintro ⟨i, hi, rfl⟩
      exact ⟨i, lt_of_le_of_ne (by omega) (by rintro rfl; exact hv rfl), rfl⟩
  · exact update_le h.stat_le le_rfl (stk t)
  · exact h.next_le
  · exact fun i hi => h.chain i (by omega)
  · exact h.root_le
  · exact h.root_update (by omega) 2
  · obtain ⟨fin, D, rank, hP, hf⟩ := h.prog
    have := hP.finish (x := stk t) (by omega) fun s hs => hf _ s (by
      rw [hx]
      exact Nat.lt_succ_of_le (startWord_le s)) hs
    have e : (fun v => Function.update st (stk t) 2 v = 2) = fun v => st v = 2 ∨ v = stk t := by
      funext v
      by_cases hv : v = stk t
      · rw [hv]
        simp
      · simp [hv]
    rw [← e] at this
    exact ⟨fin, D, _, this, hf⟩

/-- Moving the pointer of `x` over a start `q` keeps the state, for new requirements `O'`, if the
search for `q` is finished or `q` is the link of another time-point. -/
private theorem RoundState.move (h : RoundState I B mem r t O st nxt stk) {x : Fin I.n} {q : ℕ}
    (hqm : q ≤ I.m) {mem' : ℕ → ℕ} {O' : Fin I.n → Fin I.n → WithTop ℤ}
    (hreq : ReqAt I.n O' mem') (hmem : ∀ a, I.n * I.n + 3 ≤ a →
      a < aDist I.n I.m ∨ aStat I.n I.m ≤ a → mem' a = mem a)
    (hb : ∀ i j, encodeDist (O' i j) ≤ B)
    (hprog : ∃ fin D rank, I.net.SearchProgress O' (fun v => st v = 2) fin D rank ∧
      ∀ y s, startWord s < Function.update nxt x (q + 1) y →
        (∀ k, s = some k → I.net.act k = y) → fin y s) :
    RoundState I B (Function.update mem' (aNext I.n I.m + x) (q + 1)) r t O' st
      (Function.update nxt x (q + 1)) stk := by
  have hx := x.isLt
  have big : I.n * I.n + 3 ≤ aStat I.n I.m := by
    simp only [aStat, aSeen, aDist]
    omega
  have h₁ : aStat I.n I.m ≤ aNext I.n I.m + x := by
    simp only [aNext]
    omega
  constructor
  · refine (h.net.congr fun a h₁ h₂ => hmem a h₁ (h₂.imp id fun h => ?_)).update h₁ ?_ _
    · simp only [aLink, aStack, aNext] at h
      omega
    · simp only [aLink, aStack]
      omega
  · exact hreq.update h₁ _
  · exact hb
  · intro v
    rw [Function.update_of_ne (by simp only [aNext]; omega), hmem _ (by omega) (.inr (by omega))]
    exact h.stat v
  · refine entry_update (fun v => ?_) x _
    have : aStat I.n I.m ≤ aNext I.n I.m + v := by
      simp only [aNext]
      omega
    rw [hmem _ (by omega) (.inr this)]
    exact h.next v
  · intro i hi
    have : aStat I.n I.m ≤ aStack I.n I.m + i := by
      simp only [aStack, aNext]
      omega
    rw [Function.update_of_ne (by simp only [aStack]; omega), hmem _ (by omega) (.inr this)]
    exact h.stack i hi
  · exact h.inj
  · exact h.way
  · exact h.stat_le
  · exact update_le h.next_le (by omega) x
  · exact h.chain
  · exact h.root_le
  · exact h.root
  · exact hprog

/-- The pointer may move over the link of another time-point. -/
private theorem RoundState.skip (h : RoundState I B mem r t O st nxt stk)
    {x : Fin I.n} {k : Fin I.m}
    (hq : nxt x = k) (hk : I.net.act k ≠ x) :
    RoundState I B (Function.update mem (aNext I.n I.m + x) (k + 1)) r t O st
      (Function.update nxt x (k + 1)) stk := by
  refine h.move k.isLt.le h.req (fun _ _ _ => rfl) h.bound ?_
  obtain ⟨fin, D, rank, hP, hf⟩ := h.prog
  refine ⟨fin, D, rank, hP, fun y s hs hy => ?_⟩
  by_cases hyx : y = x
  · subst hyx
    rw [Function.update_self] at hs
    refine hf _ s (lt_of_le_of_ne (by omega) fun e => ?_) hy
    exact hk (hy k (startWord_eq.mp (e.trans hq)))
  · rw [Function.update_of_ne hyx] at hs; exact hf y s hs hy

private theorem startWord_injective : Function.Injective (startWord (m := m)) := by
  intro s s' h
  cases s' with
  | some k => exact startWord_eq.mp h
  | none =>
    cases s with
    | none => rfl
    | some k => exact absurd h k.isLt.ne

private theorem encodeDist_saveReq_le {O : Fin n → Fin n → WithTop ℤ} {E : Fin n → WithTop ℤ}
    (hO : ∀ i j, encodeDist (O i j) ≤ B) (hE : ∀ i, encodeDist (E i) ≤ B) (x i j : Fin n) :
    encodeDist (saveReq O E x i j) ≤ B := by
  unfold saveReq
  split_ifs
  · exact encodeDist_min_le (hO _ _) (hE _)
  · exact hO _ _

/-- The pointer may move over a start whose search is complete. -/
private theorem RoundState.complete (h : RoundState I B mem r t O st nxt stk) {x : Fin I.n}
    {s : Option (Fin I.m)} (hq : nxt x = startWord s) (hs : ∀ k, s = some k → I.net.act k = x)
    (hx : st x ≠ 2) {m₁ m₂ : ℕ → ℕ} {E : Fin I.n → WithTop ℤ} {S : Fin I.n → Bool}
    (hS : SearchState I B O st x s mem m₁ E S) (hover : ∀ v, S v = false → 0 ≤ E v)
    (hreq : ReqAt I.n (saveReq O E x) m₂) (hm : ∀ a, I.n * I.n + 3 ≤ a → m₂ a = m₁ a) :
    RoundState I B (Function.update m₂ (aNext I.n I.m + x) (startWord s + 1)) r t
      (saveReq O E x) st (Function.update nxt x (startWord s + 1)) stk := by
  have hsm := startWord_le s
  refine h.move hsm hreq (fun a h₁ h₂ => by rw [hm a h₁, hS.frame a h₂])
    (encodeDist_saveReq_le h.bound hS.bound x) ?_
  obtain ⟨fin, D, rank, hP, hf⟩ := h.prog
  refine ⟨_, _, _, hP.finish_search I.wellFormed.lower_nonneg hx hs hS.scan
    (fun v hv => hover v (by simpa using hv)) fun u y => rfl, fun y s' hs' hy => ?_⟩
  by_cases hyx : y = x
  · subst hyx
    rw [Function.update_self] at hs'
    by_cases e : s' = s
    · exact .inr ⟨rfl, e⟩
    · have := startWord_injective.ne e
      exact .inl (hf _ s' (by omega) hy)
  · rw [Function.update_of_ne hyx] at hs'; exact .inl (hf y s' hs' hy)

/-- A negative edge from a time-point under way to the top of the stack closes a negative loop. -/
private theorem RoundState.loop (h : RoundState I B mem r (t + 1) O st nxt stk) {u : Fin I.n}
    (hu : st u = 1) (he : I.net.NegEdge .instantaneous u (stk t)) :
    I.net.HasSRNLoop .instantaneous := by
  obtain ⟨j, hj, rfl⟩ := (h.way u).mp hu
  have path : ∀ i, j + i ≤ t →
      Relation.ReflTransGen (I.net.NegEdge .instantaneous) (stk (j + i)) (stk j) := by
    intro i
    induction i with
    | zero => exact fun _ => .refl
    | succ i ih => exact fun hi => .head (h.chain (j + i) (by omega)) (ih (by omega))
  have := path (t - j) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at this
  exact STNU.hasSRNLoop_of_transGen (.head' he this)

/-- What a round costs while the pointer of `v` is at `q`. -/
@[expose] def startCost (I : Instance) (A C : ℕ) (v : Fin I.n) (q : ℕ) : ℕ :=
  if ∃ s, startWord s = q ∧ ∀ k, s = some k → I.net.act k = v then A else C

/-- The instructions that the remaining rounds may take: `A` for each new time-point and each start
of a time-point, and `C` for every other round. -/
@[expose] def pot (I : Instance) (A C : ℕ) (st nxt : Fin I.n → ℕ) (r : ℕ) : ℕ :=
  A * (Finset.univ.filter fun v => st v = 0).card +
    ∑ v, ∑ q ∈ Finset.Ico (nxt v) (I.m + 1), startCost I A C v q + C * (I.n - r) +
    C * (Finset.univ.filter fun v => st v ≠ 2).card

private theorem pot_root {A C : ℕ} (h : r < I.n) :
    pot I A C st nxt (r + 1) + C = pot I A C st nxt r := by
  unfold pot
  obtain ⟨d, hd⟩ : ∃ d, I.n - r = d + 1 := ⟨I.n - r - 1, by omega⟩
  rw [hd, show I.n - (r + 1) = d by omega, Nat.mul_succ]
  omega

private theorem pot_move {A C : ℕ} {x : Fin I.n} {q : ℕ} (hq : nxt x = q) (hqm : q ≤ I.m) :
    pot I A C st (Function.update nxt x (q + 1)) r + startCost I A C x q = pot I A C st nxt r := by
  have key := Finset.sum_apply_update_add_of_mem (Finset.mem_univ x)
    (fun v p => ∑ q ∈ Finset.Ico p (I.m + 1), startCost I A C v q) nxt (q + 1)
  rw [hq, Finset.sum_eq_sum_Ico_succ_bot (by omega : q < I.m + 1)] at key
  unfold pot
  omega

private theorem pot_push {A C : ℕ} {u : Fin I.n} (hu : st u = 0) :
    pot I A C (Function.update st u 1) nxt r + A = pot I A C st nxt r := by
  have e₁ := Finset.card_filter_apply_update_of_neg_of_pos (Finset.mem_univ u) (fun _ c => c = 0)
    st 1 one_ne_zero hu
  have e₂ := congrArg Finset.card (Finset.filter_apply_update_of_iff Finset.univ
    (fun _ c => c ≠ 2) st (i := u) 1 (by simp [hu]))
  unfold pot
  rw [← e₁, e₂, Nat.mul_succ]
  omega

private theorem pot_pop {A C : ℕ} {u : Fin I.n} (hu : st u = 1) :
    pot I A C (Function.update st u 2) nxt r + C = pot I A C st nxt r := by
  have e₁ := Finset.card_filter_apply_update_of_neg_of_pos (Finset.mem_univ u) (fun _ c => c ≠ 2)
    st 2 (by simp) (by simp [hu])
  have e₂ := congrArg Finset.card (Finset.filter_apply_update_of_iff Finset.univ
    (fun _ c => c = 0) st (i := u) 2 (by simp [hu]))
  unfold pot
  rw [← e₁, e₂, Nat.mul_succ]
  omega

/-- What a round with a search may cost. -/
@[expose] def fullCost (n : ℕ) : ℕ := (n + 1) * (52 * n + 66) + 54 * n + 60

/-- The potential of a machine state. It is `0` after a loop has been found. -/
@[expose] def roundPot (I : Instance) (y : Data (27 + 9)) : ℕ :=
  if y.regs Reg.ans = 0 then 0 else
    pot I (fullCost I.n) 30 (fun v => y.mem (aStat I.n I.m + v))
      (fun v => y.mem (aNext I.n I.m + v)) (y.regs Reg.root)

private theorem roundPot_eq {y : Data (27 + 9)} (ha : y.regs Reg.ans = 1)
    (h : RoundState I B y.mem r t O st nxt stk) (hr : y.regs Reg.root = r) :
    roundPot I y = pot I (fullCost I.n) 30 st nxt r := by
  unfold roundPot
  rw [ite_eq_right (by omega), hr, funext h.stat, funext h.next]

/-- The invariant of the outer loop. In the second case a loop has been found, and the third is only
needed for networks without time-points. -/
@[expose] def RoundInv (I : Instance) (B : ℕ) (y : Data (27 + 9)) : Prop :=
  (y.regs Reg.ans = 1 ∧ ∃ O st nxt stk,
    RoundState I B y.mem (y.regs Reg.root) (y.regs Reg.top) O st nxt stk) ∨
  (y.regs Reg.ans = 0 ∧ y.regs Reg.root = I.n ∧ I.net.HasSRNLoop .instantaneous) ∨
  (y.regs Reg.ans = 1 ∧ y.regs Reg.root = I.n ∧ ¬ I.net.HasSRNLoop .instantaneous)

private theorem inv_of {y : Data (27 + 9)} (ha : y.regs Reg.ans = 1)
    {mem' : ℕ → ℕ} {r' t' : ℕ} {O' : Fin I.n → Fin I.n → WithTop ℤ} {st' nxt' : Fin I.n → ℕ}
    {stk' : ℕ → Fin I.n} (hm : y.mem = mem') (hr : y.regs Reg.root = r') (ht : y.regs Reg.top = t')
    (h : RoundState I B mem' r' t' O' st' nxt' stk') :
    RoundInv I B y ∧ roundPot I y = pot I (fullCost I.n) 30 st' nxt' r' := by
  subst hm hr ht
  exact ⟨.inl ⟨ha, _, _, _, _, h⟩, roundPot_eq ha h rfl⟩

/-- A round that leads to a state of smaller potential. -/
private theorem round_of {z y : Data (27 + 9)} {T : ℕ} (ha : y.regs Reg.ans = 1)
    {mem' : ℕ → ℕ} {r' t' : ℕ} {O' : Fin I.n → Fin I.n → WithTop ℤ} {st' nxt' : Fin I.n → ℕ}
    {stk' : ℕ → Fin I.n} (hm : y.mem = mem') (hr : y.regs Reg.root = r') (ht : y.regs Reg.top = t')
    (h : RoundState I B mem' r' t' O' st' nxt' stk')
    (hT : T + 2 + pot I (fullCost I.n) 30 st' nxt' r' ≤ roundPot I z) :
    RoundInv I B y ∧ T + 2 + roundPot I y ≤ roundPot I z := by
  obtain ⟨h₁, h₂⟩ := inv_of ha hm hr ht h
  exact ⟨h₁, by rwa [h₂]⟩

/-- A search, together with what follows from it, keeps the invariant and pays for itself. -/
private theorem exec_visitCode (hA : Fits w (aLink I.n I.m + I.n)) (h2 : Fits w 2)
    (h1 : 1 ≤ B) (hB : Fits w (B + 1)) (hLB : ∀ k, encode (I.net.lower k) ≤ B)
    (hUB : ∀ k, encode (I.net.upper k) + 1 ≤ B) (z : Data (27 + 9)) (hz : Regs I.n I.m z)
    (h : RoundState I B z.mem r (t + 1) O st nxt stk) (ha : z.regs Reg.ans = 1)
    (hr : z.regs Reg.root = r) (ht : z.regs Reg.top = t + 1) {x : Fin I.n} (hx : stk t = x)
    (hx' : z.regs Reg.x = x) {s : Option (Fin I.m)} (hq : nxt x = startWord s)
    (hs : ∀ k, s = some k → I.net.act k = x) (hp : z.regs Reg.p = startWord s) :
    ∃ y, ExecWithin w visitCode z y ((I.n + 1) * (52 * I.n + 66) + 54 * I.n + 40) ∧
      RoundInv I B y ∧ roundPot I y + fullCost I.n ≤ pot I (fullCost I.n) 30 st nxt r := by
  have hsx : st x = 1 := (h.way x).mpr ⟨t, by omega, hx⟩
  have hsm := startWord_le s
  have hmn := I.m_le_n
  have htn := h.height_le
  have hxn := x.isLt
  have big : ∀ a, a ≤ aLink I.n I.m + I.n → Fits w a := fun a ha => hA.of_le ha
  have hmv := pot_move (st := st) (r := r) (A := fullCost I.n) (C := 30) hq hsm
  rw [startCost, ite_eq_left ⟨s, rfl, hs⟩] at hmv
  obtain ⟨fin, D, rank, hP, hf⟩ := id h.prog
  refine WP.exists_execWithin ?_
  unfold visitCode
  wram_call (exec_searchCode I hA h2 h1 hB hLB hUB h.bound hP hs z hz h.net h.req h.stat hx' hp)
    framed with v₁ m₁ ⟨E, S, hS, hr'⟩
  rcases hr' with ⟨hu, hover⟩ | ⟨u, hu, hneg, hsu⟩
  · wram_exec * [hz.h_n, hu]
    wram_call (exec_saveCode hA h2 _ (by struct_frame hz) (O := O) (E := E) (x := x)
      ((h.congr hS.frame).req.congr fun a _ => by wram_simp) (fun v => by wram_simp [hS.dist v])
      (by wram_simp [hx'])) framed with v₂ m₂ ⟨f₂, R₂⟩
    have hA2 : Fits w (aNext I.n I.m + x) := big _ (by simp only [aLink, aStack]; omega)
    have hA4 : Fits w (startWord s + 1) := big _ (by
      simp only [aLink, aStack, aNext, aStat, aSeen, aDist]; omega)
    have hC := h.complete hq hs (by omega) hS hover R₂ fun a ha => by rw [f₂ a ha]
    wram_exec * [hz.h_next, hz.h_one, hx', hp]
    refine (inv_of (by wram_simp [ha]) (by wram_simp) (by wram_simp [hr]) (by wram_simp [ht])
      hC).imp id fun e => ?_
    rw [e]
    omega
  · have hun := u.isLt
    have hS' := h.congr hS.frame
    have hA3 : Fits w (aStat I.n I.m + u) := big _ (by simp only [aLink, aStack, aNext]; omega)
    have r₁ := hS'.stat u
    have hedge : I.net.NegEdge .instantaneous u (stk t) := by
      rw [hx]; exact hS.scan.negEdge hneg
    have h01 : st u = 0 ∨ st u = 1 := by have := h.stat_le u; omega
    rcases h01 with h0 | h1'
    · have hpp := hS'.push h0 fun i hi => by
        obtain rfl : i = t := by omega
        exact hedge
      have hpot := pot_push (A := fullCost I.n) (C := 30) (nxt := nxt) (r := r) h0
      have hA5 : Fits w (aStack I.n I.m + (t + 1)) := big _ (by simp only [aLink]; omega)
      have hA6 : Fits w (t + 1 + 1) := big _ (by
        simp only [aLink, aStack, aNext, aStat, aSeen, aDist]; omega)
      wram_exec * [hz.h_n, hz.h_stat, hz.h_stack, hz.h_one, hu, r₁, h0, ht]
      refine (inv_of (by wram_simp [ha]) (by wram_simp) (by wram_simp [hr]) (by wram_simp)
        hpp).imp id fun e => ?_
      rw [e]
      omega
    · wram_exec * [hz.h_n, hz.h_stat, hz.h_one, hz.h_zero, hu, r₁, h1']
      refine ⟨.inr (.inl ⟨by wram_simp, by wram_simp, h.loop h1' hedge⟩), ?_⟩
      rw [roundPot, ite_eq_left (by wram_simp)]
      omega

/-- The round when the stack is empty: the outer loop moves on, or a new time-point is pushed. -/
private theorem wp_roundCode_start (hA : Fits w (aLink I.n I.m + I.n)) (z : Data (27 + 9))
    (hz : Regs I.n I.m z) (h : RoundState I B z.mem (z.regs Reg.root) (z.regs Reg.top) O st nxt stk)
    (ha : z.regs Reg.ans = 1) (hlt : z.regs Reg.root < I.n) (ht : z.regs Reg.top = 0) :
    WP w roundCode z fun y T => RoundInv I B y ∧ T + 2 + roundPot I y ≤ roundPot I z := by
  have hφ := roundPot_eq ha h rfl
  have hmn := I.m_le_n
  have big : ∀ a, a ≤ aLink I.n I.m + I.n → Fits w a := fun a ha => hA.of_le ha
  unfold roundCode
  obtain ⟨v, hv⟩ : ∃ v : Fin I.n, v.val = z.regs Reg.root := ⟨⟨_, hlt⟩, rfl⟩
  have hs := h.stat v
  have hA1 : Fits w (aStat I.n I.m + v) := big _ (by simp only [aLink, aStack, aNext]; omega)
  have hA2 : Fits w (v.val + 1) :=
    big _ (by
      simp only [aLink, aStack, aNext, aStat, aSeen, aDist]; omega)
  have h01 : st v = 0 ∨ st v = 2 := by
    have h₁ := h.stat_le v
    have h₂ : st v ≠ 1 := fun e => by
      obtain ⟨i, hi, -⟩ := (h.way v).mp e; omega
    omega
  rcases h01 with hs0 | hs2
  · wram_exec * [ht, hz.h_zero, hz.h_one, hz.h_two, hz.h_stat, hz.h_stack, ← hv, hs, hs0]
    rw [ht] at h
    refine round_of (by wram_simp [ha]) ?_ (by wram_simp) (by wram_simp)
      (h.push hs0 fun i hi => by omega) ?_
    · wram_simp [hv]
    · have := pot_push (A := fullCost I.n) (C := 30) (nxt := nxt) (r := z.regs Reg.root) hs0
      rw [hφ, ← this]
      unfold fullCost
      omega
  · wram_exec * [ht, hz.h_zero, hz.h_one, hz.h_two, hz.h_stat, ← hv, hs, hs2]
    refine round_of (by wram_simp [ha]) (by wram_simp) (by wram_simp [hv]) (by wram_simp)
      (h.advance hv hs2) ?_
    have := pot_root (A := fullCost I.n) (C := 30) (st := st) (nxt := nxt) hlt
    rw [hφ, ← this]
    omega

/-- What a round reads for the time-point `x` on top of the stack, and the words that it needs. -/
private theorem RoundState.top (h : RoundState I B mem r (t + 1) O st nxt stk)
    (hA : Fits w (aLink I.n I.m + I.n)) {x : Fin I.n} (hx : stk t = x) :
    mem (aStack I.n I.m + (t + 1) - 1) = x ∧ mem (aNext I.n I.m + x) = nxt x ∧
      Fits w (aStack I.n I.m + (t + 1)) ∧ Fits w (aNext I.n I.m + x) ∧
      Fits w (aStat I.n I.m + x) ∧ Fits w (nxt x + 1) ∧ Fits w (I.n * I.n + 3 + nxt x) := by
  have htn := h.height_le
  have hxn := x.isLt
  have hq := h.next_le x
  refine ⟨hx ▸ h.stack t (by omega), h.next x, hA.of_le ?_, hA.of_le ?_, hA.of_le ?_, hA.of_le ?_,
    hA.of_le ?_⟩ <;>
  · simp only [aLink, aStack, aNext, aStat, aSeen, aDist]
    omega

/-- The round that searches from the next start of the time-point on top of the stack. -/
private theorem wp_roundCode_visit (hA : Fits w (aLink I.n I.m + I.n)) (h2 : Fits w 2)
    (h1 : 1 ≤ B) (hB : Fits w (B + 1)) (hLB : ∀ k, encode (I.net.lower k) ≤ B)
    (hUB : ∀ k, encode (I.net.upper k) + 1 ≤ B) (z : Data (27 + 9)) (hz : Regs I.n I.m z)
    (h : RoundState I B z.mem (z.regs Reg.root) (t + 1) O st nxt stk) (ha : z.regs Reg.ans = 1)
    (ht' : z.regs Reg.top = t + 1) {x : Fin I.n} (hx : stk t = x) {s : Option (Fin I.m)}
    (hs : startWord s = nxt x) (hsk : ∀ k, s = some k → I.net.act k = x) :
    WP w roundCode z fun y T => RoundInv I B y ∧ T + 2 + roundPot I y ≤ roundPot I z := by
  have hφ := roundPot_eq ha h rfl
  obtain ⟨r₁, r₂, hA1, hA2, hA3, hA4, hA5⟩ := h.top hA hx
  have hst := startWord_le s
  have hlt' : ¬ I.m < nxt x := by omega
  have fin' : ∀ z' : Data (27 + 9), z'.mem = z.mem → Regs I.n I.m z' → z'.regs Reg.ans = 1 →
      z'.regs Reg.root = z.regs Reg.root → z'.regs Reg.top = t + 1 → z'.regs Reg.x = x →
      z'.regs Reg.p = startWord s → ∃ y, ExecWithin w visitCode z' y
        ((I.n + 1) * (52 * I.n + 66) + 54 * I.n + 40) ∧ RoundInv I B y ∧
        roundPot I y + fullCost I.n ≤ roundPot I z := fun z' hm hz' ha' hr' ht' hx' hp' => by
    have := exec_visitCode hA h2 h1 hB hLB hUB z' hz' (r := z.regs Reg.root) (t := t) (x := x)
      (s := s) (by rw [hm]; exact h) ha' hr' ht' hx hx' hs.symm hsk hp'
    rwa [hφ]
  unfold roundCode
  unfold fullCost at fin'
  rcases s with _ | k
  on_goal 1 =>
    have hqm : nxt x = I.m := hs.symm
    rw [hqm] at r₂ hlt' hA5
    wram_exec * [ht', hz.h_zero, hz.h_one, hz.h_act, hz.h_stack, hz.h_next, hz.h_m, r₁, r₂,
      hlt']
  on_goal 2 =>
    have hqk : nxt x = k := hs.symm
    have r₃ := h.net.act k
    rw [hsk k rfl] at r₃
    have hkm := k.isLt.ne
    rw [hqk] at r₂ hlt' hA5
    wram_exec * [ht', hz.h_zero, hz.h_one, hz.h_act, hz.h_stack, hz.h_next, hz.h_m, r₁, r₂,
      hlt', r₃, hkm]
  all_goals
    wram_call (fin' _ (by wram_simp) (by struct_frame hz) (by wram_simp [ha]) (by wram_simp)
      (by wram_simp [ht']) (by wram_simp) (by wram_simp; rfl)) with y ⟨hy, hφy⟩
    exact ⟨hy, by omega⟩

/-- The round when the stack is not empty. -/
private theorem wp_roundCode_top (hA : Fits w (aLink I.n I.m + I.n)) (h2 : Fits w 2)
    (h1 : 1 ≤ B) (hB : Fits w (B + 1)) (hLB : ∀ k, encode (I.net.lower k) ≤ B)
    (hUB : ∀ k, encode (I.net.upper k) + 1 ≤ B) (z : Data (27 + 9)) (hz : Regs I.n I.m z)
    (h : RoundState I B z.mem (z.regs Reg.root) (t + 1) O st nxt stk) (ha : z.regs Reg.ans = 1)
    (ht' : z.regs Reg.top = t + 1) :
    WP w roundCode z fun y T => RoundInv I B y ∧ T + 2 + roundPot I y ≤ roundPot I z := by
  by_cases hst' : ∃ s, startWord s = nxt (stk t) ∧ ∀ k, s = some k → I.net.act k = stk t
  · obtain ⟨s, hs, hsk⟩ := hst'
    exact wp_roundCode_visit hA h2 h1 hB hLB hUB z hz h ha ht' rfl hs hsk
  have hφ := roundPot_eq ha h rfl
  obtain ⟨x, hx⟩ : ∃ x, stk t = x := ⟨_, rfl⟩
  have hsx : st x = 1 := (h.way x).mpr ⟨t, by omega, hx⟩
  have hq1 := h.next_le x
  obtain ⟨r₁, r₂, hA1, hA2, hA3, hA4, hA5⟩ := h.top hA hx
  unfold roundCode
  rw [hx] at hst'
  by_cases hq : nxt x = I.m + 1
  · wram_exec * [ht', hz.h_zero, hz.h_one, hz.h_two, hz.h_stat, hz.h_stack, hz.h_next, hz.h_m,
    r₁, r₂, hq]
    refine round_of (by wram_simp [ha]) ?_ (by wram_simp) (by wram_simp)
      (h.pop (by rw [hx]; exact hq)) ?_
    · wram_simp [hx]
    · have := pot_pop (A := fullCost I.n) (C := 30) (nxt := nxt) (r := z.regs Reg.root) hsx
      rw [hφ, ← this, hx]
      omega
  · have hqm : nxt x ≤ I.m := by omega
    have hmv := pot_move (st := st) (r := z.regs Reg.root) (A := fullCost I.n) (C := 30)
      (x := x) rfl hqm
    have hlt' : ¬ I.m < nxt x := by omega
    obtain ⟨k, hk⟩ : ∃ k : Fin I.m, nxt x = k := by
      rcases Nat.lt_or_eq_of_le hqm with h' | h'
      · exact ⟨⟨_, h'⟩, rfl⟩
      · exact absurd ⟨none, h'.symm, by simp⟩ hst'
    have hkx : I.net.act k ≠ x := fun e =>
      hst' ⟨some k, hk.symm, fun j hj => by rwa [← Option.some.inj hj]⟩
    have hkm := k.isLt.ne
    have r₃ := h.net.act k
    have hkx' : ¬ (I.net.act k).val = x.val := fun e => hkx (Fin.ext e)
    rw [startCost, ite_eq_right hst', hk] at hmv
    rw [hk] at r₂ hlt' hA5 hA4
    wram_exec * [ht', hz.h_zero, hz.h_one, hz.h_act, hz.h_stack, hz.h_next, hz.h_m, r₁, r₂,
      hlt', r₃, hkm, hkx']
    refine round_of (by wram_simp [ha]) ?_ (by wram_simp) (by wram_simp [ht']) (h.skip hk hkx)
        ?_
    · wram_simp
    · rw [hφ, ← hmv]
      omega

/-- A round keeps the invariant and pays for itself. -/
theorem wp_roundCode (hA : Fits w (aLink I.n I.m + I.n)) (h2 : Fits w 2)
    (h1 : 1 ≤ B) (hB : Fits w (B + 1)) (hLB : ∀ k, encode (I.net.lower k) ≤ B)
    (hUB : ∀ k, encode (I.net.upper k) + 1 ≤ B) (z : Data (27 + 9)) (hz : Regs I.n I.m z)
    (hI : RoundInv I B z) (hlt : z.regs Reg.root < I.n) :
    WP w roundCode z fun y T => RoundInv I B y ∧ T + 2 + roundPot I y ≤ roundPot I z := by
  obtain ⟨ha, O, st, nxt, stk, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ := hI
  · by_cases ht : z.regs Reg.top = 0
    · exact wp_roundCode_start hA z hz h ha hlt ht
    · obtain ⟨t, ht'⟩ : ∃ t, z.regs Reg.top = t + 1 := ⟨z.regs Reg.top - 1, by omega⟩
      exact wp_roundCode_top hA h2 h1 hB hLB hUB z hz (ht' ▸ h) ha ht'
  · omega
  · omega

end Cslib.Algorithms.WordRAM.TemporalNetworks
