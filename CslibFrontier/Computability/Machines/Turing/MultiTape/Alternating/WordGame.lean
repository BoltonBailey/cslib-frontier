/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.GuessVerify
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Word games on an alternating machine

A **word game** has positions that are binary words. At a position `u :: x :: r` with at least two
symbols, the player `u` (`false` existential, `true` universal) chooses a move `b`, which replaces
the cell `x`, and the update `U` gives the next position `U (u :: b :: r)`. The game ends at a
position with fewer than two symbols, and the existential player wins at `[true]`. This format is
the library's packaging of the proof idea of the inclusion `DTIME(2 ^ O(s)) ⊆ ASPACE(s)`
[Chandra, Kozen and Stockmeyer, Section 3][ChandraKozenStockmeyer1981]
[Sipser, Section 10.3][Sipser2013]: the alternating machine stores one position and recomputes the
next one after each move.

* `Turing.MultiTapeATM.WordGame.Reach U w₀`: the positions reachable from `w₀`.
* `Turing.MultiTapeATM.WordGame.Wins U`: the positions won by the existential player, as a least
  fixed point, so a position is won only through finitely many moves.
* `Turing.MultiTapeATM.WordGame.Ends U n`: every play from the position ends within `n` moves.

The alternating machine `Turing.MultiTapeATM.wordGame P R N` plays the game on work tape `N`: it
runs a deterministic machine `P` that writes the initial position, then repeats a round. A round
reads the position; if it has fewer than two symbols, the machine halts, emitting `true` exactly at
`[true]`; otherwise the state of the player `u` writes the move over the cell `x` (a universal
state when `u = true`) and a deterministic machine `R` performs the update. The two moves of a
step differ only at the move.

Acceptance (`Turing.MultiTapeATM.Accepts`) is the least fixed point of the labelling, acceptance
within some finite number of moves, so an infinite branch never helps a configuration accept. It
therefore matches the least fixed point `WordGame.Wins` exactly
(`Turing.MultiTapeATM.wordGame_spec`). The space used is the space of `P` and of one round of `R`,
independent of the number of rounds; the running time is linear in the length of the longest play.
So a game on polynomially long positions with a polynomial-time update is decided in alternating
polynomial space even when its plays are exponentially long, which is the route from deterministic
exponential time to `APSPACE`.

## Main definitions

* `Turing.MultiTapeATM.WordGame.Reach`, `Turing.MultiTapeATM.WordGame.Wins`,
  `Turing.MultiTapeATM.WordGame.Ends`: reachable positions, won positions, and bounded plays.
* `Turing.MultiTapeATM.wordGame`: the alternating machine playing a word game.
* `Turing.MultiTapeATM.WordGame.PrepSpec`, `Turing.MultiTapeATM.WordGame.RoundSpec`,
  `Turing.MultiTapeATM.WordGame.RoundComputes`: the specifications of the preparing machine and of
  the round machine, including position- and move-dependent round halting.

## Main results

* `Turing.MultiTapeATM.WordGame.wins_false_cons_cons_iff`,
  `Turing.MultiTapeATM.WordGame.wins_true_cons_cons_iff`: won positions of each player.
* `Turing.MultiTapeATM.runsInTime_wordGame_of_potential`: a decreasing potential pays for
  position- and move-dependent round times.
* `Turing.MultiTapeATM.accepts_wordGame_iff_of_computes`: acceptance matches `WordGame.Wins`
  whenever preparation and every reachable round halt with the specified words.
* `Turing.MultiTapeATM.wordGame_spec`: the machine stays within the space of the preparation and of
  one round, accepts exactly when the existential player wins, and halts within a time linear in
  the length of the longest play.
* `Turing.MultiTapeATM.runsInSpace_wordGame`, `Turing.MultiTapeATM.accepts_wordGame_iff`,
  `Turing.MultiTapeATM.runsInTime_wordGame`: the three parts of `wordGame_spec` separately.

## References

* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Turing.MultiTapeATM

namespace WordGame

/-! ### Word games -/

/-- The positions reachable from `w₀`: at a position `u :: x :: r`, the move `b` leads to
`U (u :: b :: r)`. -/
inductive Reach (U : List Bool → List Bool) (w₀ : List Bool) : List Bool → Prop
  | start : Reach U w₀ w₀
  | move {u x : Bool} {r : List Bool} (b : Bool) :
      Reach U w₀ (u :: x :: r) → Reach U w₀ (U (u :: b :: r))

/-- The positions won by the existential player: `[true]`; a position `false :: x :: r` some move
of which leads to a won position; and a position `true :: x :: r` every move of which does. -/
inductive Wins (U : List Bool → List Bool) : List Bool → Prop
  | accept : Wins U [true]
  | existsMove {x : Bool} {r : List Bool} (b : Bool) :
      Wins U (U (false :: b :: r)) → Wins U (false :: x :: r)
  | forallMove {x : Bool} {r : List Bool} :
      (∀ b, Wins U (U (true :: b :: r))) → Wins U (true :: x :: r)

/-- Every play from the position ends within `n` moves. -/
@[expose] def Ends (U : List Bool → List Bool) : ℕ → List Bool → Prop
  | _, [] => True
  | _, [_] => True
  | 0, _ :: _ :: _ => False
  | n + 1, u :: _ :: r => ∀ b, Ends U n (U (u :: b :: r))

/-- A position of the existential player is won exactly when some move leads to a won position. -/
theorem wins_false_cons_cons_iff {U : List Bool → List Bool} {x : Bool} {r : List Bool} :
    Wins U (false :: x :: r) ↔ ∃ b, Wins U (U (false :: b :: r)) := by
  exact ⟨fun | .existsMove b h => ⟨b, h⟩, fun ⟨b, h⟩ => .existsMove b h⟩

/-- A position of the universal player is won exactly when every move leads to a won position. -/
theorem wins_true_cons_cons_iff {U : List Bool → List Bool} {x : Bool} {r : List Bool} :
    Wins U (true :: x :: r) ↔ ∀ b, Wins U (U (true :: b :: r)) := by
  exact ⟨fun | .forallMove h => h, .forallMove⟩

/-- The empty position is lost. -/
theorem not_wins_nil {U : List Bool → List Bool} : ¬ Wins U [] := by
  nofun

/-- A one-bit position is won exactly when the bit is `true`. -/
theorem wins_singleton_iff {U : List Bool → List Bool} {b : Bool} : Wins U [b] ↔ b = true := by
  exact ⟨fun | .accept => rfl, fun h => h ▸ .accept⟩

/-- A bound on the length of the plays may be raised. -/
theorem Ends.mono {U : List Bool → List Bool} :
    ∀ {m n : ℕ} {w : List Bool}, m ≤ n → Ends U m w → Ends U n w
  | _, _, [], _, _ | _, _, [_], _, _ => by simp [Ends]
  | 0, _, _ :: _ :: _, _, h => h.elim
  | _ + 1, _ + 1, _ :: _ :: _, hmn, h => fun b => Ends.mono (by omega) (h b)
  | _ + 1, 0, _ :: _ :: _, hmn, _ => absurd hmn (by omega)

/-- A bound on the remaining moves also bounds plays from every reachable position. -/
theorem Ends.of_reach {U : List Bool → List Bool} {w₀ w : List Bool} {n : ℕ}
    (h : Ends U n w₀) (hw : Reach U w₀ w) : Ends U n w := by
  induction hw with
  | start => exact h
  | move b _ ih => cases n with
    | zero => exact ih.elim
    | succ n => exact (ih b).mono (Nat.le_succ n)

/-- A natural-number potential decreasing after every move bounds the number of remaining moves.
The decrease is required for both players and only at positions reachable from the initial one. -/
theorem Ends.of_potential {U : List Bool → List Bool} {w₀ : List Bool}
    (potential : List Bool → ℕ)
    (hstep : ∀ u x r, Reach U w₀ (u :: x :: r) → ∀ b,
      potential (U (u :: b :: r)) < potential (u :: x :: r)) :
    Ends U (potential w₀) w₀ := by
  suffices ∀ n w, potential w ≤ n → Reach U w₀ w → Ends U n w from this _ w₀ le_rfl .start
  intro n
  induction n with
  | zero =>
    rintro (_ | ⟨u, _ | ⟨x, r⟩⟩) hn hw <;> try trivial
    have := hstep u x r hw false
    omega
  | succ n ih =>
    rintro (_ | ⟨u, _ | ⟨x, r⟩⟩) hn hw <;> try trivial
    exact fun b => ih _ (Nat.lt_succ_iff.mp ((hstep u x r hw b).trans_le hn)) (.move b hw)

/-! ### The machine -/

/-- The states of the word game machine: those of the preparing machine, those of the round
machine, the two dispatch states, and the move states of the two players. -/
inductive State (S₁ S₂ : Type) where
  | prep (q : S₁)
  | round (q : S₂)
  | disp0
  | disp1 (u : Bool)
  | move (u : Bool)

instance instFiniteState {S₁ S₂ : Type} [Finite S₁] [Finite S₂] : Finite (State S₁ S₂) :=
  Finite.of_injective (fun s : State S₁ S₂ => match s with
    | .prep q => (Sum.inl q : S₁ ⊕ S₂ ⊕ Option Bool ⊕ Bool)
    | .round q => .inr (.inl q)
    | .disp0 => .inr (.inr (.inl none))
    | .disp1 u => .inr (.inr (.inl (some u)))
    | .move u => .inr (.inr (.inr u))) (by
      rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all)

variable {k : ℕ} {S₁ S₂ : Type}

/-- The action that writes `w` on tape `N`, moves its head by `d`, and enters `q`. -/
private def act (N : Fin k) (w : Option (Option Bool)) (d : SignType) (out : Option Bool)
    (q : Option (State S₁ S₂)) : Turing.Action k Bool (State S₁ S₂) :=
  { inputTape := 0
    workTapes := Function.update (fun _ => (none, 0)) N (w, d)
    output := out
    state := q }

/-- Embed an action of a phase machine, sending its halting to `disp0`. -/
private def lift {S : Type} (f : S → State S₁ S₂) (a : Turing.Action k Bool S) :
    Turing.Action k Bool (State S₁ S₂) :=
  { a with state := some (a.state.elim .disp0 f) }

/-- The transition function of the deterministic machine of the move `b`. -/
private noncomputable def tr (P : MultiTapeTM k Bool S₁) (R : MultiTapeTM k Bool S₂)
    (N : Fin k) (b : Bool) :
    State S₁ S₂ → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool (State S₁ S₂)
  | .prep q, inp, work => lift .prep (P.tr q inp work)
  | .round q, inp, work => lift .round (R.tr q inp work)
  | .disp0, _, work => match work N with
    | none => act N none 0 none none
    | some u => act N none 1 none (some (.disp1 u))
  | .disp1 u, _, work => match work N with
    | none => act N none 0 (if u then some true else none) none
    | some _ => act N none 0 none (some (.move u))
  | .move _, _, _ => act N (some (some b)) (-1) none (some (.round R.q₀))

/-- The deterministic machine of the move `b`. -/
private noncomputable def tm (P : MultiTapeTM k Bool S₁) (R : MultiTapeTM k Bool S₂)
    (N : Fin k) (b : Bool) : MultiTapeTM k Bool (State S₁ S₂) :=
  MultiTapeTM.ofTr (.prep P.q₀) (tr P R N b)

/-- The universal states: the move states of the universal player. -/
private def isUniversal : State S₁ S₂ → Bool
  | .move u => u
  | _ => false

end WordGame

/-- **The word game machine**: run `P`, then repeat: read the word `w` on tape `N`; if `w` has fewer
than two symbols, halt, emitting `true` exactly when `w = [true]`; otherwise the player `w[0]`
writes a move over `w[1]` and `R` runs. -/
noncomputable def wordGame {k : ℕ} {S₁ S₂ : Type} (P : MultiTapeTM k Bool S₁)
    (R : MultiTapeTM k Bool S₂) (N : Fin k) : MultiTapeATM k Bool (WordGame.State S₁ S₂) :=
  ofTMs (WordGame.tm P R N) WordGame.isUniversal

namespace WordGame

variable {k : ℕ} {S₁ S₂ : Type} {P : MultiTapeTM k Bool S₁} {R : MultiTapeTM k Bool S₂}
  {N : Fin k} {input : List Bool}

/-- A configuration of a phase machine as one of the word game machine. -/
private def liftCfg {S : Type} (f : S → State S₁ S₂) (c : Cfg k Bool S input) :
    Cfg k Bool (State S₁ S₂) input :=
  c.mapState fun st => some (st.elim .disp0 f)

private theorem next_liftCfg_round (b : Bool) {c : Cfg k Bool S₂ input} (h : c.state ≠ none) :
    (wordGame P R N).next b (liftCfg .round c) = liftCfg .round (R.step c) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  rw [wordGame, next_ofTMs, MultiTapeTM.step_of_state (q := .round q) (by simp [liftCfg, hq]),
    MultiTapeTM.step_of_state hq, tm, MultiTapeTM.tr_ofTr]
  rfl

private theorem next_liftCfg_prep (b : Bool) {c : Cfg k Bool S₁ input} (h : c.state ≠ none) :
    (wordGame P R N).next b (liftCfg .prep c) = liftCfg .prep (P.step c) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  rw [wordGame, next_ofTMs, MultiTapeTM.step_of_state (q := .prep q) (by simp [liftCfg, hq]),
    MultiTapeTM.step_of_state hq, tm, MultiTapeTM.tr_ofTr]
  rfl

/-- The configuration with the word `w` on tape `N` and its head at `pos`, every other work tape
blank with its head at `0`, the input head at the start, and output `out`. -/
private def cfg (N : Fin k) (q : Option (State S₁ S₂)) (w : List Bool) (pos : ℕ)
    (out : List Bool) : Cfg k Bool (State S₁ S₂) input :=
  ⟨q, 1, Function.update (fun _ _ => none) N (tapeOfList w),
    Function.update (fun _ => 0) N (pos : ℤ), out⟩

private theorem cfg_zero (q : Option (State S₁ S₂)) (w : List Bool) (out : List Bool) :
    cfg (input := input) N q w 0 out =
      wordsCfg input q (Function.update (fun _ => []) N w) out := by
  tm_step [cfg]

variable (P R N) in
private theorem next_disp0_nil (b : Bool) :
    (wordGame P R N).next b (cfg (input := input) N (some .disp0) [] 0 []) =
      cfg N none [] 0 [] := by
  rw [wordGame, next_ofTMs]
  tm_step [tm, tr, act, cfg]

variable (P R N) in
private theorem next_disp0_cons (b u : Bool) (r : List Bool) :
    (wordGame P R N).next b (cfg (input := input) N (some .disp0) (u :: r) 0 []) =
      cfg N (some (.disp1 u)) (u :: r) 1 [] := by
  rw [wordGame, next_ofTMs]
  tm_step [tm, tr, act, cfg, tapeOfList_zero]

variable (P R N) in
private theorem next_disp1_halt (b u : Bool) {w : List Bool} (hw : w[1]? = none) :
    (wordGame P R N).next b (cfg (input := input) N (some (.disp1 u)) w 1 []) =
      cfg N none w 1 (if u then [true] else []) := by
  rw [wordGame, next_ofTMs]
  cases u <;> tm_step [tm, tr, act, cfg,
    show tapeOfList w 1 = none by simpa [hw] using tapeOfList_ofNat w 1]

variable (P R N) in
private theorem next_disp1_move (b u x : Bool) {w : List Bool} (hw : w[1]? = some x) :
    (wordGame P R N).next b (cfg (input := input) N (some (.disp1 u)) w 1 []) =
      cfg N (some (.move u)) w 1 [] := by
  rw [wordGame, next_ofTMs]
  tm_step [tm, tr, act, cfg, show tapeOfList w 1 = some x by simpa [hw] using tapeOfList_ofNat w 1]

variable (P R N) in
private theorem next_move (b u : Bool) {w : List Bool} (hw : 1 < w.length) :
    (wordGame P R N).next b (cfg (input := input) N (some (.move u)) w 1 []) =
      cfg N (some (.round R.q₀)) (w.set 1 b) 0 [] := by
  rw [wordGame, next_ofTMs]
  tm_step [tm, tr, act, cfg, tapeOfList_set w hw]

/-! ### Acceptance and halting -/

/-- `R` performs the update `U` after every move from a position reachable from `w₀`: started on
the position `u :: b :: r` on tape `N`, every other tape blank, it halts within `tR` steps on the
position `U (u :: b :: r)` and uses at most `sR` cells. -/
@[expose] def RoundSpec (R : MultiTapeTM k Bool S₂) (N : Fin k) (input : List Bool)
    (U : List Bool → List Bool) (w₀ : List Bool) (tR sR : ℕ) : Prop :=
  ∀ u x r, Reach U w₀ (u :: x :: r) → ∀ b,
    R.runFrom (wordsCfg input (some R.q₀) (Function.update (fun _ => []) N (u :: b :: r)) []) tR =
      wordsCfg input none (Function.update (fun _ => []) N (U (u :: b :: r))) [] ∧
    (MultiTapeNTM.RunPath.ofDeterministic R
      (wordsCfg input (some R.q₀) (Function.update (fun _ => []) N (u :: b :: r)) []) tR).space ≤
        sR

/-- Every reachable round computes the update and halts. Its time may depend on the position
and move; no common time or space bound is part of this semantic contract. -/
@[expose] def RoundComputes (R : MultiTapeTM k Bool S₂) (N : Fin k) (input : List Bool)
    (U : List Bool → List Bool) (w₀ : List Bool) : Prop :=
  ∀ u x r, Reach U w₀ (u :: x :: r) → ∀ b, ∃ t,
    R.runFrom (wordsCfg input (some R.q₀) (Function.update (fun _ => []) N (u :: b :: r)) []) t =
      wordsCfg input none (Function.update (fun _ => []) N (U (u :: b :: r))) []

/-- A uniformly bounded round implementation computes every reachable update. -/
theorem RoundSpec.computes {R : MultiTapeTM k Bool S₂} {N : Fin k} {input : List Bool}
    {U : List Bool → List Bool} {w₀ : List Bool} {tR sR : ℕ}
    (h : RoundSpec R N input U w₀ tR sR) : RoundComputes R N input U w₀ :=
  fun u x r hr b => ⟨tR, (h u x r hr b).1⟩

variable {U : List Bool → List Bool} {w₀ : List Bool} {tR sR : ℕ}

private theorem exists_round {v v' : List Bool}
    (hrun : R.runFrom (wordsCfg input (some R.q₀) (Function.update (fun _ => []) N v) []) tR =
      wordsCfg input none (Function.update (fun _ => []) N v') []) :
    ∃ τ ≤ tR, (∀ j < τ, ∀ b, (wordGame P R N).next b (((wordGame P R N).next false)^[j]
        (cfg (input := input) N (some (.round R.q₀)) v 0 [])) =
        ((wordGame P R N).next false)^[j + 1] (cfg N (some (.round R.q₀)) v 0 [])) ∧
      (∀ j < τ, (((wordGame P R N).next false)^[j]
        (cfg (input := input) N (some (.round R.q₀)) v 0 [])).state ≠ none) ∧
      ((wordGame P R N).next false)^[τ] (cfg (input := input) N (some (.round R.q₀)) v 0 []) =
        cfg N (some .disp0) v' 0 [] := by
  obtain ⟨τ, hτ, h1, h2, h3⟩ := exists_phase_of_lift (liftCfg .round)
    (fun b _ => next_liftCfg_round b) _ tR
  rw [show liftCfg (S₁ := S₁) .round
      (wordsCfg input (some R.q₀) (Function.update (fun _ => []) N v) []) =
    cfg N (some (.round R.q₀)) v 0 [] from (cfg_zero _ _ _).symm] at h1 h2 h3
  exact ⟨τ, hτ, h1, h2, (hrun ▸ h3).trans (cfg_zero _ _ _).symm⟩

/-- The dispatch configuration on the position `w`. -/
private abbrev dcfg (N : Fin k) (w : List Bool) : Cfg k Bool (State S₁ S₂) input :=
  cfg N (some .disp0) w 0 []

private theorem acceptsWithin_dcfg_singleton {n : ℕ} {u : Bool} :
    (wordGame P R N).AcceptsWithin (n + 2) (dcfg (input := input) N [u]) ↔ u = true := by
  rw [acceptsWithin_succ_of_next_eq (next_disp0_cons P R N · u []),
    acceptsWithin_succ_of_next_eq (next_disp1_halt P R N · u rfl),
    acceptsWithin_of_halted _ rfl]
  cases u <;> simp [cfg]

private theorem acceptsWithin_dcfg_cons_cons {n : ℕ} {u x : Bool} {r : List Bool} :
    (wordGame P R N).AcceptsWithin n (dcfg (input := input) N (u :: x :: r)) ↔
      ∃ m, n = m + 3 ∧
        if u then ∀ b, (wordGame P R N).AcceptsWithin m
            (cfg (input := input) N (some (.round R.q₀)) (u :: b :: r) 0 [])
        else ∃ b, (wordGame P R N).AcceptsWithin m
            (cfg (input := input) N (some (.round R.q₀)) (u :: b :: r) 0 []) := by
  rcases n with _ | n
  · exact iff_of_false (not_acceptsWithin_zero _ rfl) (by simp)
  rw [acceptsWithin_succ_of_next_eq (next_disp0_cons P R N · u (x :: r))]
  rcases n with _ | n
  · exact iff_of_false (not_acceptsWithin_zero _ rfl) (by simp)
  rw [acceptsWithin_succ_of_next_eq (next_disp1_move P R N · u x rfl)]
  rcases n with _ | m
  · exact iff_of_false (not_acceptsWithin_zero _ rfl) (by simp)
  have hm (b : Bool) := next_move P R N (input := input) b u (w := u :: x :: r) (by simp)
  cases u
  · rw [acceptsWithin_succ_of_existential _ rfl rfl]
    simp [hm]
  · rw [acceptsWithin_succ_of_universal _ rfl rfl]
    simp [hm]

private theorem acceptsWithin_of_wins (hR : RoundComputes R N input U w₀) {w : List Bool}
    (hw : Wins U w) (hreach : Reach U w₀ w) :
    ∃ n, (wordGame P R N).AcceptsWithin n (dcfg (input := input) N w) := by
  induction hw with
  | accept => exact ⟨2, acceptsWithin_dcfg_singleton.mpr rfl⟩
  | @existsMove x r b _ ih =>
    obtain ⟨n, hn⟩ := ih (.move b hreach)
    obtain ⟨τ, -, hnext, hrun, hd⟩ := exists_round (P := P) (hR false x r hreach b).choose_spec
    exact ⟨n + τ + 3, acceptsWithin_dcfg_cons_cons.mpr ⟨n + τ, rfl, b,
      (acceptsWithin_iff_of_phase hnext hrun hd _).mpr (by simpa using hn)⟩⟩
  | @forallMove x r _ ih =>
    choose n hn using fun b => ih b (.move b hreach)
    choose τ _ hnext hrun hd using fun b =>
      exists_round (P := P) (hR true x r hreach b).choose_spec
    refine ⟨max (n false + τ false) (n true + τ true) + 3,
      acceptsWithin_dcfg_cons_cons.mpr ⟨_, rfl, fun b =>
        (acceptsWithin_iff_of_phase (hnext b) (hrun b) (hd b) _).mpr ?_⟩⟩
    have hle : n b + τ b ≤ max (n false + τ false) (n true + τ true) := by cases b <;> simp
    exact ⟨by omega, (hn b).mono (by omega)⟩

private theorem wins_of_acceptsWithin (hR : RoundComputes R N input U w₀) (n : ℕ) :
    ∀ w, Reach U w₀ w → (wordGame P R N).AcceptsWithin n (dcfg (input := input) N w) →
      Wins U w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro (_ | ⟨u, _ | ⟨x, r⟩⟩) hreach hacc
  · have h := hacc.mono (Nat.le_succ n)
    rw [acceptsWithin_succ_of_next_eq (next_disp0_nil P R N), acceptsWithin_of_halted _ rfl] at h
    simp [cfg] at h
  · exact (acceptsWithin_dcfg_singleton.mp (hacc.mono (Nat.le_add_right n 2))) ▸ .accept
  · obtain ⟨m, rfl, hstep⟩ := acceptsWithin_dcfg_cons_cons.mp hacc
    have hmove (b : Bool) (hb : (wordGame P R N).AcceptsWithin m
        (cfg (input := input) N (some (.round R.q₀)) (u :: b :: r) 0 [])) :
        Wins U (U (u :: b :: r)) := by
      obtain ⟨τ, -, hnext, hrun, hd⟩ := exists_round (P := P) (hR u x r hreach b).choose_spec
      exact ih (m - τ) (by omega) _ (.move b hreach)
        ((acceptsWithin_iff_of_phase hnext hrun hd _).mp hb).2
    cases u
    · obtain ⟨b, hb⟩ := hstep
      exact .existsMove b (hmove b hb)
    · exact .forallMove fun b => hmove b (hstep b)

private theorem haltsWithin_dcfg_short {m : ℕ} {w : List Bool} (hw : w.length < 2) :
    (wordGame P R N).HaltsWithin (m + 2) (dcfg (input := input) N w) := by
  rcases w with _ | ⟨u, _ | _⟩
  · exact haltsWithin_succ.mpr fun _ => next_disp0_nil P R N _ ▸ haltsWithin_of_halted rfl
  · exact haltsWithin_succ.mpr fun _ => next_disp0_cons P R N _ u [] ▸
      haltsWithin_succ.mpr fun _ =>
        next_disp1_halt P R N _ u (w := [u]) rfl ▸ haltsWithin_of_halted rfl
  · simp at hw

private theorem haltsWithin_dcfg_round {m : ℕ} {u x : Bool} {r : List Bool}
    (h : ∀ b, ∃ t,
      R.runFrom (wordsCfg input (some R.q₀) (Function.update (fun _ => []) N (u :: b :: r)) []) t =
        wordsCfg input none (Function.update (fun _ => []) N (U (u :: b :: r))) [] ∧
      t ≤ m ∧ (wordGame P R N).HaltsWithin (m - t) (dcfg (input := input) N (U (u :: b :: r)))) :
    (wordGame P R N).HaltsWithin (m + 3) (dcfg (input := input) N (u :: x :: r)) := by
  refine haltsWithin_succ.mpr fun _ => next_disp0_cons P R N _ u (x :: r) ▸
    haltsWithin_succ.mpr fun _ => next_disp1_move P R N _ u x (w := u :: x :: r) rfl ▸
    haltsWithin_succ.mpr fun b => ?_
  obtain ⟨t, hrunR, ht, hhalt⟩ := h b
  obtain ⟨τ, hτ, hnext, hrun, hd⟩ := exists_round (P := P) hrunR
  rw [next_move P R N b u (by simp), List.set_cons_succ, List.set_cons_zero,
    haltsWithin_iff_of_phase hnext hrun hd]
  exact ⟨by omega, hhalt.mono (by omega)⟩

private theorem haltsWithin_of_potential (potential : List Bool → ℕ)
    (hR : ∀ u x r, Reach U w₀ (u :: x :: r) → ∀ b, ∃ t,
      R.runFrom (wordsCfg input (some R.q₀)
          (Function.update (fun _ => []) N (u :: b :: r)) []) t =
        wordsCfg input none (Function.update (fun _ => []) N (U (u :: b :: r))) [] ∧
      t + 3 + potential (U (u :: b :: r)) ≤ potential (u :: x :: r)) :
    ∀ w, Reach U w₀ w →
      (wordGame P R N).HaltsWithin (potential w + 2) (dcfg (input := input) N w) := by
  suffices ∀ n w, potential w ≤ n → Reach U w₀ w →
      (wordGame P R N).HaltsWithin (n + 2) (dcfg (input := input) N w) from
    fun w hw => this _ w le_rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro (_ | ⟨u, _ | ⟨x, r⟩⟩) hn hreach
    · exact haltsWithin_dcfg_short (by simp)
    · exact haltsWithin_dcfg_short (by simp)
    · obtain ⟨t₀, _, ht₀⟩ := hR u x r hreach false
      rw [show n + 2 = (n - 1) + 3 by omega]
      exact haltsWithin_dcfg_round fun b =>
        let ⟨t, hrun, ht⟩ := hR u x r hreach b
        ⟨t, hrun, by omega, (ih _ (by omega) _ le_rfl (.move b hreach)).mono (by omega)⟩

private theorem haltsWithin_of_ends (hR : RoundSpec R N input U w₀ tR sR) :
    ∀ n w, Reach U w₀ w → Ends U n w →
      (wordGame P R N).HaltsWithin (n * (tR + 3) + 2) (dcfg (input := input) N w)
  | _, [], _, _ | _, [_], _, _ => haltsWithin_dcfg_short (by simp)
  | 0, _ :: _ :: _, _, hn => hn.elim
  | n + 1, u :: x :: r, hw, hn => by
    rw [show (n + 1) * (tR + 3) + 2 = (n * (tR + 3) + 2 + tR) + 3 by grind]
    exact haltsWithin_dcfg_round fun b =>
      ⟨tR, (hR u x r hw b).1, by omega, by
        simpa using haltsWithin_of_ends hR n _ (.move b hw) (hn b)⟩

/-! ### Space -/

/-- `P` writes the initial position `w₀` on tape `N`: started on `input`, it halts within `tP`
steps with `w₀` on tape `N` and every other tape blank, using at most `sP` cells. -/
@[expose] def PrepSpec (P : MultiTapeTM k Bool S₁) (N : Fin k) (input : List Bool) (w₀ : List Bool)
    (tP sP : ℕ) : Prop :=
  P.runFrom (Cfg.init P.q₀ input) tP =
      wordsCfg input none (Function.update (fun _ => []) N w₀) [] ∧
    (MultiTapeNTM.RunPath.ofDeterministic P (Cfg.init P.q₀ input) tP).space ≤ sP

/-- The configurations met by the word game machine: a configuration of the preparation within
`tP` steps, of a round from a reachable position within `tR` steps, a dispatch configuration on a
reachable position, or a halted configuration with its heads at `0` or `1`. -/
private inductive Good (P : MultiTapeTM k Bool S₁) (R : MultiTapeTM k Bool S₂) (N : Fin k)
    (input : List Bool) (U : List Bool → List Bool) (w₀ : List Bool) (tP tR : ℕ) :
    Cfg k Bool (State S₁ S₂) input → Prop
  | prep (j : ℕ) : j ≤ tP → Good P R N input U w₀ tP tR
      (liftCfg .prep (P.runFrom (Cfg.init P.q₀ input) j))
  | round {u x : Bool} {r : List Bool} (b : Bool) (j : ℕ) : Reach U w₀ (u :: x :: r) → j ≤ tR →
      Good P R N input U w₀ tP tR (liftCfg .round (R.runFrom
        (wordsCfg input (some R.q₀) (Function.update (fun _ => []) N (u :: b :: r)) []) j))
  | d0 (w : List Bool) : Reach U w₀ w → Good P R N input U w₀ tP tR (dcfg N w)
  | d1 (u : Bool) (r : List Bool) : Reach U w₀ (u :: r) →
      Good P R N input U w₀ tP tR (cfg N (some (.disp1 u)) (u :: r) 1 [])
  | dm {u x : Bool} {r : List Bool} : Reach U w₀ (u :: x :: r) →
      Good P R N input U w₀ tP tR (cfg N (some (.move u)) (u :: x :: r) 1 [])
  | halted (c : Cfg k Bool (State S₁ S₂) input) : c.state = none →
      (∀ i, c.workTapePos i ∈ window 1) → Good P R N input U w₀ tP tR c

variable {tP sP : ℕ}

private theorem workTapePos_cfg_mem {q : Option (State S₁ S₂)} {w : List Bool} {pos S : ℕ}
    {out : List Bool} (hpos : pos ≤ S) (i : Fin k) :
    (cfg (input := input) N q w pos out).workTapePos i ∈ window S := by
  by_cases hi : i = N <;> simp [cfg, hi, mem_window, hpos]

private theorem good_next_dcfg {w : List Bool} (hw : Reach U w₀ w) (b : Bool) :
    Good P R N input U w₀ tP tR ((wordGame P R N).next b (dcfg N w)) := by
  rcases w with _ | ⟨u, r⟩
  · exact next_disp0_nil P R N b ▸ .halted _ rfl (workTapePos_cfg_mem (Nat.zero_le 1))
  · exact next_disp0_cons P R N b u r ▸ .d1 u r hw

private theorem good_next_phase {S : Type} (M : MultiTapeTM k Bool S) (f : S → State S₁ S₂)
    (hstep : ∀ b {c : Cfg k Bool S input}, c.state ≠ none →
      (wordGame P R N).next b (liftCfg f c) = liftCfg f (M.step c))
    {c₀ : Cfg k Bool S input} {t j : ℕ} {w' : List Bool}
    (hrun : M.runFrom c₀ t = wordsCfg input none (Function.update (fun _ => []) N w') [])
    (hj : j ≤ t) (hw' : Reach U w₀ w')
    (hnext : ∀ j' ≤ t, Good P R N input U w₀ tP tR (liftCfg f (M.runFrom c₀ j'))) (b : Bool) :
    Good P R N input U w₀ tP tR ((wordGame P R N).next b (liftCfg f (M.runFrom c₀ j))) := by
  by_cases hs : (M.runFrom c₀ j).state = none
  · rw [← MultiTapeTM.runFrom_eq_of_halt M _ hj hs, hrun,
      show liftCfg f (wordsCfg input none _ []) = dcfg N w' from (cfg_zero _ _ _).symm]
    exact good_next_dcfg hw' b
  · rw [hstep b hs, ← MultiTapeTM.runFrom_succ]
    exact hnext (j + 1) (Nat.succ_le_of_lt (hj.lt_of_ne fun h => hs (h ▸ hrun ▸ rfl)))

private theorem Good.next (hP : PrepSpec P N input w₀ tP sP)
    (hR : RoundSpec R N input U w₀ tR sR) {c : Cfg k Bool (State S₁ S₂) input}
    (hc : Good P R N input U w₀ tP tR c) (b : Bool) :
    Good P R N input U w₀ tP tR ((wordGame P R N).next b c) := by
  cases hc with
  | prep j hj =>
    exact good_next_phase P .prep (fun _ => next_liftCfg_prep _) hP.1 hj .start .prep b
  | @round u x r b' j hreach hj =>
    exact good_next_phase R .round (fun _ => next_liftCfg_round _) (hR u x r hreach b').1 hj
      (.move b' hreach) (fun _ => .round b' _ hreach) b
  | d0 _ hw => exact good_next_dcfg hw b
  | d1 u r hw =>
    rcases r with _ | ⟨x, r⟩
    · exact next_disp1_halt P R N b u (w := [u]) rfl ▸ .halted _ rfl (workTapePos_cfg_mem le_rfl)
    · exact next_disp1_move P R N b u x (w := u :: x :: r) rfl ▸ .dm hw
  | dm hw =>
    rw [next_move P R N b _ (by simp), List.set_cons_succ, List.set_cons_zero, cfg_zero]
    exact .round b 0 hw (Nat.zero_le _)
  | halted c hs hpos => exact (next_of_halted (wordGame P R N) hs b).symm ▸ .halted c hs hpos

private theorem mem_window_of_le {S : ℕ} {z : ℤ} {s : ℕ} (h : z ∈ window s) (hs : s ≤ S) :
    z ∈ window S :=
  mem_window.mpr ((mem_window.mp h).trans hs)

private theorem workTapePos_runFrom_mem {S : Type} (M : MultiTapeTM k Bool S)
    {c₀ : Cfg k Bool S input} {t j s B : ℕ} (h0 : ∀ i, c₀.workTapePos i = 0) (hj : j ≤ t)
    (hspace : (MultiTapeNTM.RunPath.ofDeterministic M c₀ t).space ≤ s) (hs : s ≤ B) (i : Fin k) :
    (M.runFrom c₀ j).workTapePos i ∈ window B :=
  mem_window_of_le (MultiTapeNTM.RunPath.inWindow_of_space_le
    (p := MultiTapeNTM.RunPath.ofDeterministic M c₀ t) h0 hspace _
    ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩ i) hs

private theorem Good.workTapePos_mem (hP : PrepSpec P N input w₀ tP sP)
    (hR : RoundSpec R N input U w₀ tR sR) {S : ℕ} (hSP : sP ≤ S) (hSR : sR ≤ S) (hS : 1 ≤ S)
    {c : Cfg k Bool (State S₁ S₂) input} (hc : Good P R N input U w₀ tP tR c) (i : Fin k) :
    c.workTapePos i ∈ window S := by
  cases hc with
  | prep j hj => exact workTapePos_runFrom_mem P (fun _ => rfl) hj hP.2 hSP i
  | @round u x r b j hreach hj =>
    exact workTapePos_runFrom_mem R (fun _ => rfl) hj (hR u x r hreach b).2 hSR i
  | d0 _ _ => exact workTapePos_cfg_mem (Nat.zero_le S) i
  | d1 _ _ _ => exact workTapePos_cfg_mem hS i
  | dm _ => exact workTapePos_cfg_mem hS i
  | halted _ _ hpos => exact mem_window_of_le (hpos i) hS

private theorem good_of_mem (hP : PrepSpec P N input w₀ tP sP)
    (hR : RoundSpec R N input U w₀ tR sR) (p : (wordGame P R N).toPTM.toNTM.ComputationPath input) :
    ∀ c ∈ p.toRunPath, Good P R N input U w₀ tP tR c := by
  rintro _ ⟨i, rfl⟩
  induction i using Fin.induction with
  | zero =>
    rw [show p.toRunPath 0 = _ from p.head_eq]
    exact .prep 0 (Nat.zero_le _)
  | succ i ih =>
    obtain ⟨b, hb⟩ := (MultiTapePTM.step_toNTM_iff (wordGame P R N).toPTM).mp (p.step i)
    exact hb ▸ ih.next hP hR b

private theorem exists_prep
    (hP : P.runFrom (Cfg.init P.q₀ input) tP =
      wordsCfg input none (Function.update (fun _ => []) N w₀) []) :
    ∃ τ ≤ tP, (∀ j < τ, ∀ b, (wordGame P R N).next b (((wordGame P R N).next false)^[j]
        ((wordGame P R N).toPTM.toNTM.initCfg input)) =
        ((wordGame P R N).next false)^[j + 1] ((wordGame P R N).toPTM.toNTM.initCfg input)) ∧
      (∀ j < τ, (((wordGame P R N).next false)^[j]
        ((wordGame P R N).toPTM.toNTM.initCfg input)).state ≠ none) ∧
      ((wordGame P R N).next false)^[τ] ((wordGame P R N).toPTM.toNTM.initCfg input) =
        dcfg N w₀ := by
  obtain ⟨τ, hτ, h1, h2, h3⟩ := exists_phase_of_lift (liftCfg .prep)
    (fun b _ => next_liftCfg_prep b) (Cfg.init P.q₀ input) tP
  rw [hP] at h3
  exact ⟨τ, hτ, h1, h2, h3.trans (cfg_zero _ _ _).symm⟩

end WordGame

open WordGame in
/-- **A potential pays for the time of a word game.** Suppose `P` writes `w₀` in `tP` steps,
and, after each move from a reachable position, `R` writes the next position in some `t` steps.
If the potential drops by at least `t + 3`, every branch halts within
`tP + potential w₀ + 2` steps. The three steps dispatch and choose the move; the final two
inspect a terminal word. Round times may depend on the position and on the chosen move.

This is an actual machine-time bound. The potential is used only in the proof and need not be
computable. The hypothesis must account for both moves, including losing plays. -/
theorem runsInTime_wordGame_of_potential {k : ℕ} {S₁ S₂ : Type}
    {P : MultiTapeTM k Bool S₁} {R : MultiTapeTM k Bool S₂} {N : Fin k}
    {input : List Bool} {U : List Bool → List Bool} {w₀ : List Bool} {tP : ℕ}
    (potential : List Bool → ℕ)
    (hP : P.runFrom (Cfg.init P.q₀ input) tP =
      wordsCfg input none (Function.update (fun _ => []) N w₀) [])
    (hR : ∀ u x r, Reach U w₀ (u :: x :: r) → ∀ b, ∃ t,
      R.runFrom (wordsCfg input (some R.q₀)
          (Function.update (fun _ => []) N (u :: b :: r)) []) t =
        wordsCfg input none (Function.update (fun _ => []) N (U (u :: b :: r))) [] ∧
      t + 3 + potential (U (u :: b :: r)) ≤ potential (u :: x :: r)) :
    (wordGame P R N).toPTM.toNTM.RunsInTime input (tP + (potential w₀ + 2)) := by
  obtain ⟨τ, hτ, hnext, hrun, hd⟩ := exists_prep (R := R) (N := N) hP
  rw [runsInTime_iff_haltsWithin, haltsWithin_iff_of_phase hnext hrun hd]
  exact ⟨by omega, (haltsWithin_of_potential (P := P) potential hR w₀ .start).mono (by omega)⟩

open WordGame in
/-- The native machine accepts exactly the winning positions whenever preparation and every
reachable round halt with the specified words. Round times need not have a common bound. -/
theorem accepts_wordGame_iff_of_computes {k : ℕ} {S₁ S₂ : Type}
    {P : MultiTapeTM k Bool S₁} {R : MultiTapeTM k Bool S₂} {N : Fin k}
    {input w₀ : List Bool} {U : List Bool → List Bool} {tP : ℕ}
    (hP : P.runFrom (Cfg.init P.q₀ input) tP =
      wordsCfg input none (Function.update (fun _ => []) N w₀) [])
    (hR : RoundComputes R N input U w₀) :
    (wordGame P R N).Accepts input ↔ Wins U w₀ := by
  obtain ⟨τ, -, hnext, hrun, hd⟩ := exists_prep (R := R) hP
  refine ⟨fun ⟨n, hn⟩ => wins_of_acceptsWithin hR _ w₀ .start
    ((acceptsWithin_iff_of_phase hnext hrun hd _).mp hn).2, fun hw => ?_⟩
  obtain ⟨n, hn⟩ := acceptsWithin_of_wins (P := P) hR hw .start
  exact ⟨n + τ, (acceptsWithin_iff_of_phase hnext hrun hd _).mpr (by simpa using hn)⟩

open WordGame in
/-- **The word game machine plays the word game.** If `P` writes the initial position `w₀` within
`tP` steps and `sP` cells, and `R` performs the update `U` after every move from a reachable
position within `tR` steps and `sR` cells, then every computation path of the machine stays within
`k * (2 * max (max sP sR) 1 + 1)` cells, the machine accepts exactly when the existential player
wins the game from `w₀`, and if every play ends within `n` moves, every branch halts within
`tP + (n * (tR + 3) + 2)` steps. -/
theorem wordGame_spec {k : ℕ} {S₁ S₂ : Type} {P : MultiTapeTM k Bool S₁}
    {R : MultiTapeTM k Bool S₂} {N : Fin k} {input : List Bool} {U : List Bool → List Bool}
    {w₀ : List Bool} {tP sP tR sR : ℕ} (hP : PrepSpec P N input w₀ tP sP)
    (hR : RoundSpec R N input U w₀ tR sR) :
    (wordGame P R N).toPTM.toNTM.RunsInSpace input (k * (2 * max (max sP sR) 1 + 1)) ∧
      ((wordGame P R N).Accepts input ↔ Wins U w₀) ∧
      ∀ n, Ends U n w₀ →
        (wordGame P R N).toPTM.toNTM.RunsInTime input (tP + (n * (tR + 3) + 2)) := by
  obtain ⟨τ, hτ, hnext, hrun, hd⟩ := exists_prep (R := R) hP.1
  refine ⟨fun p => MultiTapeNTM.RunPath.InWindow.space_le fun c hc i =>
      (good_of_mem hP hR p c hc).workTapePos_mem hP hR (by omega) (by omega) (by omega) i,
    accepts_wordGame_iff_of_computes hP.1 hR.computes, fun n hn => ?_⟩
  rw [runsInTime_iff_haltsWithin, haltsWithin_iff_of_phase hnext hrun hd]
  exact ⟨by omega, (haltsWithin_of_ends (P := P) hR n w₀ .start hn).mono (by omega)⟩

open WordGame in
/-- The space part of `Turing.MultiTapeATM.wordGame_spec`: every computation path of the word game
machine stays within the space of the preparation and of one round. -/
theorem runsInSpace_wordGame {k : ℕ} {S₁ S₂ : Type} {P : MultiTapeTM k Bool S₁}
    {R : MultiTapeTM k Bool S₂} {N : Fin k} {input : List Bool} {U : List Bool → List Bool}
    {w₀ : List Bool} {tP sP tR sR : ℕ} (hP : PrepSpec P N input w₀ tP sP)
    (hR : RoundSpec R N input U w₀ tR sR) :
    (wordGame P R N).toPTM.toNTM.RunsInSpace input (k * (2 * max (max sP sR) 1 + 1)) :=
  (wordGame_spec hP hR).1

open WordGame in
/-- The acceptance part of `Turing.MultiTapeATM.wordGame_spec`: the word game machine accepts
exactly when the existential player wins the game from `w₀`. -/
theorem accepts_wordGame_iff {k : ℕ} {S₁ S₂ : Type} {P : MultiTapeTM k Bool S₁}
    {R : MultiTapeTM k Bool S₂} {N : Fin k} {input : List Bool} {U : List Bool → List Bool}
    {w₀ : List Bool} {tP sP tR sR : ℕ} (hP : PrepSpec P N input w₀ tP sP)
    (hR : RoundSpec R N input U w₀ tR sR) :
    (wordGame P R N).Accepts input ↔ Wins U w₀ :=
  (wordGame_spec hP hR).2.1

open WordGame in
/-- The time part of `Turing.MultiTapeATM.wordGame_spec`: if every play ends within `n` moves,
every branch of the word game machine halts within `tP + (n * (tR + 3) + 2)` steps. -/
theorem runsInTime_wordGame {k : ℕ} {S₁ S₂ : Type} {P : MultiTapeTM k Bool S₁}
    {R : MultiTapeTM k Bool S₂} {N : Fin k} {input : List Bool} {U : List Bool → List Bool}
    {w₀ : List Bool} {tP sP tR sR : ℕ} (hP : PrepSpec P N input w₀ tP sP)
    (hR : RoundSpec R N input U w₀ tR sR) {n : ℕ} (hn : Ends U n w₀) :
    (wordGame P R N).toPTM.toNTM.RunsInTime input (tP + (n * (tR + 3) + 2)) :=
  (wordGame_spec hP hR).2.2 n hn

end Turing.MultiTapeATM
