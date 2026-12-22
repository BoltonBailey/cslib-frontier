/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.ComparisonSimulation

/-!
# Repetition of index protocols

A real comparison tree can be run independently on each of `k` rows of a product
input. Applying bit simulation once to this larger problem pays for a single
seed index. The logarithmic overhead is sublinear in the number of repetitions,
so it disappears from a linear lower bound valid for all powers.

## Main results

* `exists_repeated_protocol` gives a real protocol computing an answer in each copy.
* `le_mul_of_repeated_bound` eliminates the overhead by choosing an explicit power.
-/

public section

namespace Cslib.Communication.Lifting

open Cslib.Logic.PL.StabbingPlanes

private theorem exists_sequence {X Y I J K : Type*} (f : I → J → K)
    (p : RealProtocol X Y I) (q : RealProtocol X Y J) :
    ∃ t : RealProtocol X Y K, t.depth = p.depth + q.depth ∧
      ∀ x y, t.run x y = f (p.run x y) (q.run x y) := by
  induction p with
  | output i =>
    exact ⟨q.map (f i), by simp [RealProtocol.depth], fun x y => by simp [RealProtocol.run]⟩
  | query a b l r ihl ihr =>
    obtain ⟨l', hld, hl⟩ := ihl
    obtain ⟨r', hrd, hr⟩ := ihr
    refine ⟨.query a b l' r', ?_, fun x y => ?_⟩
    · simp only [RealProtocol.depth, hld, hrd]
      omega
    · simp only [RealProtocol.run, hl, hr]
      split <;> rfl

/-- Repeating any real protocol for the lookup relation `r` on `k` independent
instances requires at most `k` times the depth of one copy. -/
theorem exists_repeated_protocol {ι I : Type*} (r : (ι → Bool) → I → Prop)
    (p : RealProtocol (ι → IndexAddress) (ι → IndexAddress → Bool) I)
    (hp : ∀ x y, r (fun j => y j (x j)) (p.run x y)) (k : ℕ) :
    ∃ q : RealProtocol (Fin k × ι → IndexAddress) (Fin k × ι → IndexAddress → Bool) (Fin k → I),
      q.depth ≤ k * p.depth ∧ ∀ x y l, r (fun j => y (l, j) (x (l, j))) (q.run x y l) := by
  induction k with
  | zero => exact ⟨.output Fin.elim0, Nat.zero_le _, fun _ _ i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨q, hd, hr⟩ := ih
    let head {A : Type} (x : Fin (k + 1) × ι → A) (j : ι) := x (0, j)
    let tail {A : Type} (x : Fin (k + 1) × ι → A) (j : Fin k × ι) := x (j.1.succ, j.2)
    obtain ⟨t, ht, hrun⟩ := exists_sequence (Fin.cons (α := fun _ : Fin (k + 1) => I))
      (p.comap head head) (q.comap tail tail)
    refine ⟨t, ?_, fun x y l => ?_⟩
    · rw [ht, RealProtocol.depth_comap, RealProtocol.depth_comap, Nat.succ_mul]
      omega
    · rw [hrun, RealProtocol.run_comap, RealProtocol.run_comap]
      cases l using Fin.cases with
      | zero => exact hp (head x) (head y)
      | succ i =>
        rw [Fin.cons_succ]
        exact hr (tail x) (tail y) i

/-- A linear bound on each direct product loses the additive logarithmic
simulation cost after repetition. The choice `k = 2^(n+6)` suffices. -/
theorem le_mul_of_repeated_bound {d n c : ℕ}
    (h : ∀ k : ℕ, k * d ≤ 4 * (Nat.clog 2 (4 * (k * n) + 1) + 768 * (k * c)) + 15) :
    d ≤ 3072 * c := by
  let k := 2 ^ (n + 6)
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have hk : k = 2 ^ n * 64 := by
    unfold k
    rw [pow_add, show (2 : ℕ) ^ 6 = 64 by decide]
  have hlog : Nat.clog 2 (4 * (k * n) + 1) ≤ 2 + (n + 6 + n) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, pow_add 2 (n + 6)]
    exact Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left hn (pow_pos (by decide : (0 : ℕ) < 2) _)) (by decide))
  by_contra! hd
  have ha := Nat.mul_le_mul_left k hd
  rw [Nat.mul_succ, Nat.mul_left_comm k 3072] at ha
  have hb := h k
  omega

end Cslib.Communication.Lifting
