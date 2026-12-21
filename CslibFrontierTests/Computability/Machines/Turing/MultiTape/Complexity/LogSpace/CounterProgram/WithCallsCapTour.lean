/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsCap
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsCapTour
public import CslibFrontierTests.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTour

/-!
# A nested capped digit over the nested tours

The program of `CslibFrontierTests.WithCallsTour` runs the move of level `j` as procedure `2`,
with the cursor, the trail and the level in the global registers. Here a nested capped digit
(`Turing.CounterProgram.WithCalls.capBody`, procedure `3`) is added. It calls procedure `2` as
its move and a constant digit (procedure `4`). The level register of the tours is the level
register of the digit. The move hypotheses of `Turing.CounterProgram.WithCalls.CapHyp` come from
`CslibFrontierTests.WithCallsTour.holds` through `Turing.CounterProgram.WithCalls.MovesAs`, with
the moves `CslibFrontierTests.WithCallsTour.Lift.lev` of the levels. So the digit at depth `d`
moves the cursor through the real tours of the levels `d, …, J - 1` and restores it within the
budget `capCost K * (J - d) + capCost K + (3 * J + 2) * c₀`.
-/

@[expose] public section

namespace CslibFrontierTests.WithCallsCapTour

open Turing CounterProgram WithCalls Tour CslibFrontierTests.WithCallsTour
  CslibFrontierTests.WithCallsTour.Lift

/-- The numbers of the nested capped digit: itself `3`, the move `2`, the digit `4`, the port
primitive `7` and the level in global register `2`. -/
def idx : CapIdx := ⟨3, 2, 4, 7, 2⟩

/-- The digit of the last level: `0`. -/
def digitBody : Stmt := .assign 0 (.const 0)

/-- The program of the tours with the nested capped digit and its digit. -/
def capProg (prims : List Prim) (K J : ℕ) : WithCalls :=
  ⟨[edgeBody, moveBody 0 K, lowBody, capBody idx J, digitBody], prims⟩

/-- The cursor `x` at level `d`, with an empty trail. -/
def Cur (X d : ℕ) (g : List ℕ) (x : ℕ) : Prop := g = [x, 0, d] ∧ x < X

/-- The specification of the digit. -/
def digitSpec (K J X : ℕ) : Spec where
  pre _ g args := ∃ x b, Cur X J g x ∧ args = [b] ∧ b ≤ K
  post _ g _ g' v := g' = g ∧ v = 0
  need _ _ _ := 0

variable {K m J X s sV W G : ℕ} {word : ℕ → ℕ → List ℕ} {M₀ : Move ℕ} {prims : List Prim}
  {w : List Bool} {pt : ℕ → ℕ → ℕ}

theorem small {x d : ℕ} (hx : x < X) (hd : d ≤ J) (hX : X ≤ 2 ^ sV) (hJ : J < 2 ^ sV) :
    Small 16 sV [x, 0, d] :=
  ⟨by simp, by simp; omega⟩

/-- **The nested capped digit over the tours** meets its specification. -/
theorem cap_holds (hM₀ : M₀.Valid K (· < X)) (hw : ∀ j, WordOK K m (word j))
    (hL : Laws (capProg prims K J) K m word M₀) (hW : 16 * (2 * sV + 1) ≤ W)
    (hG : 16 * (2 * sV + 1) ≤ G) (hs : 4 * K + 9 ≤ 2 ^ s) (hss : s ≤ sV) (hX : X ≤ 2 ^ sV)
    (hB : (K + 4) ^ ((m + 3) * (J + 1)) ≤ 2 ^ sV) (hJ : J < 2 ^ sV)
    (hport : ∀ {d b}, ((capProg prims K J).prim 7).f ([d, b], w) = pt d b)
    (hpt : ∀ d b, pt d b < K) (hW' : 5 * (2 * (MultiTapeTM.encNat (K + J)).length + 1) ≤ W)
    (g args : List ℕ) :
    (capSpec idx J K ((16 * (2 * s + 1) + 1) * (3 * J + 2)) (Cur X)
      (legalUp (· < X) (lev K m word M₀)) pt fun _ _ => 0).HoldsAt (capProg prims K J) w W G
      3 g args := by
  have hK : K < 2 ^ sV := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) hss; omega
  have hS : MovesAs (spec K m J X s word M₀) 2 J K ((16 * (2 * s + 1) + 1) * (3 * J + 2))
      (Cur X) (· < X) (lev K m word M₀) := by
    rintro d g x e a ⟨rfl, hx⟩ hd he ha
    refine ⟨⟨⟨x, 0, d, e, a, rfl, rfl, hd.le, hx, Nat.pow_pos (by omega), he, ha⟩, ?_⟩,
      fun {g' v} hq => ?_⟩
    · simp only [spec, List.getD_cons_succ, List.getD_cons_zero]
      exact Nat.mul_le_mul_left _ (by omega)
    · simp only [spec, List.getD_cons_succ, List.getD_cons_zero] at hq
      exact ⟨fun hy => ⟨hq.1, hy⟩, hq.2⟩
  have hMv : ∀ d < J, (lev K m word M₀ d).Valid K (· < X) := fun d _ => lev_valid hM₀ hw d
  have hdigit : ∀ g args, (digitSpec K J X).HoldsAt (capProg prims K J) w W G 4 g args := by
    rintro g args ⟨x, b, ⟨rfl, hx⟩, rfl, hb⟩
    refine .assign fun _ _ h => ?_
    cases h
    exact ⟨fitsV hW hG (small hx le_rfl hX hJ) ⟨by simp, by simp; omega⟩,
      fitsV hW hG (small hx le_rfl hX hJ) ⟨by simp [write], by simp [write]⟩, rfl, by
        simp [write, Expr.eval]⟩
  have hC : CapHyp (capProg prims K J) w W G idx J K K (Cur X)
      (legalUp (· < X) (lev K m word M₀)) pt (fun _ _ => 0) (spec K m J X s word M₀)
      (digitSpec K J X) ((16 * (2 * s + 1) + 1) * (3 * J + 2)) 0 :=
    { level := fun h => by obtain ⟨rfl, -⟩ := h; exact ⟨rfl, by simp [idx]⟩
      descend := fun h _ => by obtain ⟨rfl, hx⟩ := h; exact ⟨rfl, hx⟩
      inj := fun h h' => by rw [h.1, h'.1]
      func := fun h h' => by have := h.1.symm.trans h'.1; simp_all
      fits := fun h hd => by
        obtain ⟨rfl, hx⟩ := h
        exact (fitsV (r := []) hW hG (small hx hd hX hJ) ⟨by simp, by simp⟩).1
      port := hport
      port_lt := hpt
      K_le := le_rfl
      move := holds hM₀ hw ⟨rfl, rfl, rfl⟩ hL hW hG hs hss hX hB hJ 2
      up_pre := hS.up_pre
      up_post := hS.up_post (fun h => h.2) hMv
      down_pre := hS.down_pre hMv
      down_post := hS.down_post hMv
      digit := hdigit
      digit_pre := fun {g x b} h hb => ⟨⟨x, b, h, rfl, hb⟩, le_rfl⟩
      digit_post := fun _ _ hq => hq
      f_le _ _ := Nat.zero_le _ }
  exact cap_holdsAt hC rfl hW' le_rfl (Nat.zero_le _) 3 g args

end CslibFrontierTests.WithCallsCapTour
