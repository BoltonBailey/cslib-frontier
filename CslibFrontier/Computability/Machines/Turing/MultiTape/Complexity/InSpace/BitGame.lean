/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FrameRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool

/-!
# Evaluating a game of single-bit moves within linear space

A game of single-bit moves is given by three tests on the list of moves played so far, most recent
first: whether the play has ended (`L`), the value of an ended play (`V`), and whether the
existential player moves next (`P`). Its value (`Cslib.Complexity.BitGame.value`) is evaluated
depth first, as a recursion with readable waiting frames
(`Turing.MultiTapeTM.ComputableInSpace.recWithRuns`). A waiting frame is the move whose value it
waits for, so the waiting frames are the position. A returned value that decides the position is
its value; otherwise the second move is tried.

When every play ends within `m` moves, the recursion has depth `m`. So a multi-tape machine
evaluates the game within space linear in `m` and in the space of the tests, and logarithmic in the
length of the instance (`Turing.MultiTapeTM.ComputableInSpace.bitGame_value`). The bound `m` need
not be computable. This is the evaluation behind the inclusion of alternating time in deterministic
space [Chandra, Kozen and Stockmeyer, Section 3][ChandraKozenStockmeyer1981]
[Sipser, Theorem 10.21][Sipser2013]. `Cslib.Complexity.GameTree` evaluates the numerical game
trees of interactive proofs instead, to a fixed depth.

## Main definitions

* `Cslib.Complexity.BitGame.value`: the value of a game, with fuel.

## Main results

* `Cslib.Complexity.BitGame.value_eq_of_le`: more fuel does not change the value once every play
  has ended.
* `Turing.MultiTapeTM.ComputableInSpace.bitGame_value`: a game is evaluated within space
  linear in the length of the plays and the space of the tests, and logarithmic in that of the
  instance.

## References

* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.Complexity.BitGame

variable (L V P : List Bool → Bool)

/-- The value of the game from the reversed moves `u`, with fuel `r`. -/
@[expose] def value : ℕ → List Bool → Bool
  | 0, u => V u
  | r + 1, u => if L u then V u else if P u then value r (false :: u) || value r (true :: u)
    else value r (false :: u) && value r (true :: u)

variable {L V P}

/-- More fuel does not change the value once every play of the fuel's length ends. -/
theorem value_eq_of_le {r r' : ℕ} (hr : r ≤ r') (u : List Bool)
    (hL : ∀ v : List Bool, v.length = r → L (v ++ u)) : value L V P r' u = value L V P r u := by
  induction r generalizing r' u with
  | zero =>
    have := hL [] rfl
    cases r' <;> simp_all [value]
  | succ r ih =>
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r' by omega)
    by_cases hu : L u
    · simp [value, hu]
    have h₀ := ih (r' := r') (by omega) (false :: u) fun v hv => by
      simpa using hL (v ++ [false]) (by simp [hv])
    have h₁ := ih (r' := r') (by omega) (true :: u) fun v hv => by
      simpa using hL (v ++ [true]) (by simp [hv])
    simp only [value, hu, h₀, h₁]

end Cslib.Complexity.BitGame

namespace Turing.MultiTapeTM.ComputableInSpace

open Cslib.Complexity BigOLe

variable {α : Type} {encIn : α ↪ List Bool}

/-- The evaluation of a game as a recursion. A waiting frame is the move whose value it waits for,
so the waiting frames are the position. A value that decides the position is returned, and
otherwise the second move is tried. -/
private def gameBody (L V P : α × List Bool → Bool)
    (p : (((Bool × Option Bool) × List Bool) × Unit) × α) : ((Bool × Bool) ⊕ Bool) × Unit :=
  if p.1.1.1.2.isSome then
    if p.1.1.1.1 == false && p.1.1.1.2.getD false != P (p.2, p.1.1.2) then
      (.inl (true, false), ())
    else (.inr (p.1.1.1.2.getD false), ())
  else if L (p.2, p.1.1.2) then (.inr (V (p.2, p.1.1.2)), ()) else (.inl (false, false), ())

private abbrev encGame : ((Bool × Option Bool) × List Bool) × Unit ↪ List Bool :=
  encPair (encPair (encPair encBool (encOption encBool)) (encList encBool)) encUnit

private theorem gameBody_inSpace {L V P : α × List Bool → Bool} {SL SV SP : α × List Bool → ℕ}
    (hL : ComputableInSpace L (encPair encIn encBits) encBool SL)
    (hV : ComputableInSpace V (encPair encIn encBits) encBool SV)
    (hP : ComputableInSpace P (encPair encIn encBits) encBool SP) :
    ComputableInSpace (gameBody L V P) (encPair encGame encIn)
      (encPair (encSum (encPair encBool encBool) encBool) encUnit) fun p =>
        (encGame p.1).length + Nat.log2 (encIn p.2).length + (SL (p.2, p.1.1.2) +
          SV (p.2, p.1.1.2) + SP (p.2, p.1.1.2)) := by
  set Bs : (((Bool × Option Bool) × List Bool) × Unit) × α → ℕ := fun p =>
    (encGame p.1).length + Nat.log2 (encIn p.2).length + (SL (p.2, p.1.1.2) +
      SV (p.2, p.1.1.2) + SP (p.2, p.1.1.2)) with hBs
  have hctx : CoversContext encGame encIn Bs := .of_le fun p => by dsimp only [Bs]; omega
  have hr := budget_registers hctx
  have hpos : ComputableInLogSpace
      (fun p : (((Bool × Option Bool) × List Bool) × Unit) × α => (p.2, p.1.1.2))
      (encPair encGame encIn) (encPair encIn encBits) :=
    .pair (.snd encGame encIn) (ComputableInLogSpace.listToBits.comp'
      (ComputableInLogSpace.fst encGame encIn).fst'.snd')
  have htest {Q : α × List Bool → Bool} {SQ : α × List Bool → ℕ}
      (hQ : ComputableInSpace Q (encPair encIn encBits) encBool SQ)
      (hle : ∀ q, SQ q ≤ SL q + SV q + SP q) :
      ComputableInSpace (fun p : (((Bool × Option Bool) × List Bool) × Unit) × α =>
        Q (p.2, p.1.1.2)) (encPair encGame encIn) encBool Bs :=
    (hQ.comp_logSpace hpos).weaken (.add (.of_le fun p => by
      have := hle (p.2, p.1.1.2)
      dsimp only [Bs]
      omega) (BigOLe.trans ⟨3, fun p => by
        have := log2_length_encPair_le encGame encIn p
        dsimp only
        omega⟩ hctx))
  have hLx := htest hL fun q => by omega
  have hVx := htest hV fun q => by omega
  have hPx := htest hP fun q => by omega
  have hmove := hr.fst'.fst'.fst'
  have hret := hr.fst'.fst'.snd'
  have hget := budget_optionGetD false hret
  have hc := budget_finite (encC := encBool)
    (fun q : Bool × Bool × Bool => (q.1 == false) && (q.2.1 != q.2.2))
    (budget_prod hmove (budget_prod hget hPx))
  have hunit : ComputableInSpace (fun _ => ()) (encPair encGame encIn) encUnit Bs := budget_const ()
  have hcall (b : Bool) : ComputableInSpace (fun _ => (.inl (b, false) : (Bool × Bool) ⊕ Bool))
      (encPair encGame encIn) (encSum (encPair encBool encBool) encBool) Bs := budget_const _
  exact (budget_ite (budget_optionIsSome hret)
    (budget_ite hc (budget_prod (hcall true) hunit) (budget_prod (budget_sumInr hget) hunit))
    (budget_ite hLx (budget_prod (budget_sumInr hVx) hunit)
      (budget_prod (hcall false) hunit))).of_enc_eq fun p => rfl

/-- **A game of single-bit moves is evaluated within space linear in its depth.** If every play of
an instance `x` ends, by the leaf test `L`, within `m x` moves, and the leaf test, the value `V` of
the leaves and the player `P` of the positions are computable within the space `Q x` on reversed
move lists of at most `m x` moves, then the value of the game is computable within the space
`O(log |x| + m x + Q x)`. The bound `m x` need not be computable. -/
theorem bitGame_value {L V P : α × List Bool → Bool} {SL SV SP : α × List Bool → ℕ}
    (hL : ComputableInSpace L (encPair encIn encBits) encBool SL)
    (hV : ComputableInSpace V (encPair encIn encBits) encBool SV)
    (hP : ComputableInSpace P (encPair encIn encBits) encBool SP) {m Q : α → ℕ}
    (hleaf : ∀ x u, u.length = m x → L (x, u) = true)
    (hspace : ∀ x u, u.length ≤ m x → SL (x, u) + SV (x, u) + SP (x, u) ≤ Q x) :
    ComputableInSpace
      (fun x => BitGame.value (fun u => L (x, u)) (fun u => V (x, u)) (fun u => P (x, u))
        (m x) [])
      encIn encBool fun x => Nat.log2 (encIn x).length + m x + Q x := by
  let T (p : (((Bool × Option Bool) × List Bool) × Unit) × α) : ℕ := (encGame p.1).length +
    Nat.log2 (encIn p.2).length + (SL (p.2, p.1.1.2) + SV (p.2, p.1.1.2) + SP (p.2, p.1.1.2))
  have hfit (x : α) (u : List Bool) (hu : u.length ≤ m x) (c : Bool × Option Bool) (r : ℕ) :
      T (((c, u), ()), x) ≤ 8 * m x + 40 + Nat.log2 (encIn x).length + Q x + 2 * r +
        CallStack.cost encBool u := by
    have h := hspace x u hu
    obtain ⟨b, _ | v⟩ := c <;>
      simp only [T, length_encPair, length_encList_encBool, encOption_none, encOption_some,
        encBool_apply, encUnit_apply, List.length_nil, List.length_cons] <;> omega
  -- a position with `r` moves left
  have hruns (x : α) (r : ℕ) : ∀ u : List Bool, u.length + r = m x →
      Runs (gameBody L V P) T encBool x u ((false, none), ())
        (8 * m x + 40 + Nat.log2 (encIn x).length + Q x + 2 * r)
        (BitGame.value (fun u => L (x, u)) (fun u => V (x, u)) (fun u => P (x, u)) r u, ()) := by
    induction r with
    | zero =>
      intro u hu
      have hf := hfit x u (by omega) (false, none) 0
      exact .ret (by simp [gameBody, hleaf x u (by omega), BitGame.value]) hf
    | succ r ih =>
      intro u hu
      have hf (c : Bool × Option Bool) := hfit x u (by omega) c (r + 1)
      rw [BitGame.value]
      by_cases hL' : L (x, u) = true
      · rw [ite_eq_left hL']
        exact .ret (by simp [gameBody, hL']) (hf _)
      · rw [ite_eq_right hL']
        have h₀ := ih (false :: u) (by rw [List.length_cons]; omega)
        have h₁ := ih (true :: u) (by rw [List.length_cons]; omega)
        refine .call (saved := false) (child := false) (s' := ()) (by simp [gameBody, hL'])
          (hf _) h₀ ?_ (by simp only [encBool_apply, List.length_singleton]; omega)
          le_rfl
        generalize BitGame.value (fun u => L (x, u)) (fun u => V (x, u)) (fun u => P (x, u)) r
          (false :: u) = v₀ at *
        generalize BitGame.value (fun u => L (x, u)) (fun u => V (x, u)) (fun u => P (x, u)) r
          (true :: u) = v₁ at *
        by_cases hv : v₀ = P (x, u)
        · refine .ret ?_ (hf _)
          subst hv
          cases hP' : P (x, u) <;> simp [gameBody, hP']
        · refine .call (saved := true) (child := false) (s' := ()) (by simp [gameBody, hv])
            (hf _) h₁ (.ret ?_ (hf _))
            (by simp only [encBool_apply, List.length_singleton]; omega) le_rfl
          cases hP' : P (x, u) <;> cases v₀ <;> simp_all [gameBody]
  refine ((recWithRuns (S := fun _ => 0) (budget_const (false, ())) (gameBody_inSpace hL hV hP)
    (fun x => hruns x (m x) [] (by simp))).fst').weaken ⟨50, fun x => ?_⟩
  dsimp only
  omega

end Turing.MultiTapeTM.ComputableInSpace
