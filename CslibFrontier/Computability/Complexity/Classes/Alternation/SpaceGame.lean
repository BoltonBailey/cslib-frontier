/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Alternation.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.WordGame
import CslibFrontier.Computability.Circuit.Boolean.Tableau.ValueGame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelOnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Space
import Mathlib.Data.Set.Finite.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Fin.Embedding

/-!
# Word games in `APSPACE`, and `APSPACE = EXP`

A word game (`Turing.MultiTapeATM.WordGame`) whose initial position `I a` and update `U` are
polynomial-space computable, whose reachable positions have polynomial length, and whose plays all
end, is decided in alternating polynomial space: the alternating machine
`Turing.MultiTapeATM.wordGame` keeps only the current position on a work tape, and each round
recomputes the next position within polynomial space
[Chandra, Kozen and Stockmeyer, Section 3][ChandraKozenStockmeyer1981]
[Sipser, Section 10.3][Sipser2013]. The update need only be computed on the reachable positions,
through an encoding of typed positions (`Cslib.Complexity.mem_APSPACE_of_wins_polySpace`); with a
polynomial-time update on all words this is `Cslib.Complexity.mem_APSPACE_of_wins`.

The plays may be exponentially long: only their finiteness is assumed, since deciding asks every
branch to halt. This is the step from deterministic exponential time to `APSPACE`. A problem in
`EXP` is decided by a machine within `T = 2 ^ p n` steps, so by the output wire of its tableau
circuit (`Cslib.Circuits.Boolean.Tableau.evalOutput_gates`). The circuit-value game on that
tableau (`Cslib.Circuits.Boolean.Tableau.ValueGame`) has claims of polynomial length and an update
within linear space in the claim, so `EXP ⊆ APSPACE` (`Cslib.Complexity.EXP_subset_APSPACE`).
Together with `Cslib.Complexity.APSPACE_subset_EXP` this gives `APSPACE = EXP`
(`Cslib.Complexity.APSPACE_eq_EXP`).

## Main results

* `Cslib.Complexity.mem_APSPACE_of_wins_polySpace`: a word game on polynomially long positions
  with a polynomial-space initial position and update is in `APSPACE`.
* `Cslib.Complexity.mem_APSPACE_of_wins`: the same with a polynomial-time initial position and
  update.
* `Cslib.Complexity.EXP_subset_APSPACE`: `EXP ⊆ APSPACE`.
* `Cslib.Complexity.APSPACE_eq_EXP`: `APSPACE = EXP`.

## References

* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeATM

variable {α : Type} {enc : α ↪ List Bool}

/-- **Word games with a polynomial-space update are in `APSPACE`.** Let the initial position `I a`
be polynomial-space computable, and let the update `U` be computed by a polynomial-space computable
`F`, through some encoding `encPos` of typed positions, on every word `u :: b :: r` such that
`u :: x :: r` is reachable from `I a` for some `x` (and `b` is any move). Let every position
reachable from `I a` have length at most `ℓ a`, polynomial in the instance, and let every play from
`I a` end. Then the problem of whether the existential player wins from `I a` is in `APSPACE`. -/
theorem mem_APSPACE_of_wins_polySpace {π : Type} {encPos : π ↪ List Bool} {A : Set α}
    {I : α → List Bool} {U : List Bool → List Bool} {F : π → List Bool} {ℓ : α → ℕ}
    (hI : ComputableInPolySpace I enc encBits)
    (hF : ComputableInPolySpace F encPos encBits)
    (hℓ : PolyBounded (fun a => (enc a).length) ℓ)
    (hpos : ∀ a u x r b, WordGame.Reach U (I a) (u :: x :: r) →
      ∃ p, encPos p = u :: b :: r ∧ F p = U (u :: b :: r))
    (hlen : ∀ a w, WordGame.Reach U (I a) w → w.length ≤ ℓ a)
    (hends : ∀ a, ∃ n, WordGame.Ends U n (I a))
    (hA : ∀ a, a ∈ A ↔ WordGame.Wins U (I a)) : A ∈ APSPACE enc := by
  classical
  have norm {γ : Type} {e : γ ↪ List Bool} {f : γ → List Bool}
      (h : ComputableInPolySpace f e encBits) : ∃ (c d k : ℕ) (S : Type) (_ : Finite S)
        (tm : MultiTapeTM k Bool S) (t : γ → ℕ), ∀ a,
          tm.ComputesTidilyInTimeAndSpace (e a) (f a) (t a) (c * ((e a).length + 1) ^ d) := by
    obtain ⟨_, s, hs, hc, -⟩ := h
    obtain ⟨c₀, -, _, _, hfin, tm, htm⟩ := Internal.NormalForm.exactBounds hc
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp
      (by fun_prop : PolynomiallyBounded fun n => c₀ * (s n + 1))
    exact ⟨c, d, _, _, hfin, tm, _, fun a => (htm a).mono le_rfl (hcd _)⟩
  obtain ⟨cI, dI, kI, SI, _, TI, tI, hTI⟩ := norm hI
  obtain ⟨cU, dU, kU, SU, _, TU, tU, hTU⟩ := norm hF
  -- the tapes: the position on `N`, the next position on `O`, a flag on `M`
  set K := kI + kU + 3 with hK
  let N : Fin K := ⟨0, by omega⟩
  let O : Fin K := ⟨1, by omega⟩
  let M : Fin K := ⟨2, by omega⟩
  have hNO : N ≠ O := by simp [N, O]
  have hNM : N ≠ M := by simp [N, M]
  have hOM : O ≠ M := by simp [O, M]
  obtain ⟨eI, heI⟩ := Fin.exists_embedding_eq (show kI + 1 ≤ K by omega) (Fin.last kI) N
  obtain ⟨eU, heUi, heUo⟩ := Fin.exists_embedding_eq₂
    (show kU + 1 + 2 ≤ K by omega)
    (i := Fin.natAdd (kU + 1) 0) (o := (Fin.last kU).castAdd 2) (by simp [Fin.ext_iff]) hNO
  -- the machines
  let Pm := TI.outputToWord.extendTapes eI
  let R := frozenRound (nop K Bool) ((TU.onWords true).extendTapes eU) N O M hNO hNM hOM
  -- the round from a position, within some time
  let sR : α → ℕ := fun a => cU * (ℓ a + 1) ^ dU + 10 * ℓ a + 5 * K + 3 * kU + 40
  have hround (p : π) : ∃ t, TransformsTapes R
      (fun _ ws => ws = Function.update (fun _ => []) N (encPos p))
      (fun _ _ ws' em => ws' = Function.update (fun _ => []) N (F p) ∧ em = []) t
      (cU * ((encPos p).length + 1) ^ dU + 3 * (encPos p).length + 7 * (F p).length + 5 * K +
        3 * kU + 40) := by
    exact ⟨_, (transformsTapes_frozenRound hNO hNM hOM
      (fun inp ws out _ => transformsTapes_nop _ Bool inp ws out trivial)
      ((hTU p).onWords_extendTapes true heUi heUo)).mono le_rfl (by omega)⟩
  choose tp htp using hround
  -- a common time bound for the rounds of an instance, over the finitely many short words
  let tRw : List Bool → ℕ := Function.extend encPos tp 0
  let tR : α → ℕ := fun a => (List.finite_length_le Bool (ℓ a)).toFinset.sup tRw
  have htR (a : α) (p : π) (hp : (encPos p).length ≤ ℓ a) : tp p ≤ tR a := by
    have hmem : encPos p ∈ (List.finite_length_le Bool (ℓ a)).toFinset := by simpa using hp
    exact encPos.injective.extend_apply tp 0 p ▸ Finset.le_sup (f := tRw) hmem
  -- the specifications
  let tP : α → ℕ := fun a => tI a + (I a).length + 2
  let sP : α → ℕ := fun a =>
    cI * ((enc a).length + 1) ^ dI + 2 * (I a).length + kI + 4 + (K - (kI + 1))
  have hP (a : α) : WordGame.PrepSpec Pm N (enc a) (I a) (tP a) (sP a) := by
    obtain ⟨ws, em, hrun, ⟨rfl, rfl⟩, hsp⟩ := transformsTapes_iff_runFrom.mp
      ((hTI a).outputToWord_onTape heI) (enc a) (fun _ => []) [] ⟨rfl, rfl⟩
    unfold WordGame.PrepSpec
    rw [Cfg.init_eq_wordsCfg]
    exact ⟨hrun, hsp⟩
  have hR (a : α) : WordGame.RoundSpec R N (enc a) U (I a) (tR a) (sR a) := by
    intro u x r hreach b
    obtain ⟨p, hp, hFp⟩ := hpos a u x r b hreach
    have hw : (u :: b :: r).length ≤ ℓ a := by simpa using hlen a _ hreach
    have hUw : (U (u :: b :: r)).length ≤ ℓ a := hlen a _ (WordGame.Reach.move b hreach)
    rw [← hFp] at hUw ⊢
    rw [← hp] at hw ⊢
    have hpow : cU * ((encPos p).length + 1) ^ dU ≤ cU * (ℓ a + 1) ^ dU := by gcongr
    have h := (htp p).mono (t' := tR a) (s' := sR a) (htR a p hw) (by simp only [sR]; omega)
    obtain ⟨ws, em, hrun, ⟨rfl, rfl⟩, hsp⟩ := transformsTapes_iff_runFrom.mp h (enc a) _ [] rfl
    exact ⟨hrun, hsp⟩
  have hspec (a : α) := wordGame_spec (hP a) (hR a)
  refine ⟨K, _, inferInstance, wordGame Pm R N,
    fun a => K * (2 * max (max (sP a) (sR a)) 1 + 1), ?_, ⟨fun a => ⟨(hspec a).1, ?_⟩, fun a => ?_⟩⟩
  · have hlenI : PolyBounded (fun a => (enc a).length) fun a => (I a).length := by
      simpa using hI.polyBounded_length
    have hpowI : PolyBounded (fun a => (enc a).length) fun a => cI * ((enc a).length + 1) ^ dI :=
      PolyBounded.of_forall_le cI dI fun _ => le_rfl
    have hpowU : PolyBounded (fun a => (enc a).length) fun a => cU * (ℓ a + 1) ^ dU :=
      (PolyBounded.of_forall_le (size := id) cU dU fun _ => le_rfl).comp hℓ
    have hsP : PolyBounded (fun a => (enc a).length) sP := by growth_poly
    have hsR : PolyBounded (fun a => (enc a).length) sR := by growth_poly
    refine ((PolyBounded.const K).mul (((PolyBounded.const 2).mul
      ((hsP.add hsR).add (.const 1))).add (.const 1))).mono fun a => ?_
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [hA a, (hspec a).2.1]
  · obtain ⟨n, hn⟩ := hends a
    exact ⟨_, (hspec a).2.2 n hn⟩

/-- **Word games on polynomially long positions are in `APSPACE`.** Let the initial position `I a`
and the update `U` be polynomial-time computable, every position reachable from `I a` have length
at most `ℓ a`, polynomial in the instance, and every play from `I a` end. Then the problem of
whether the existential player wins from `I a` is in `APSPACE`. -/
theorem mem_APSPACE_of_wins {A : Set α} {I : α → List Bool} {U : List Bool → List Bool}
    {ℓ : α → ℕ} (hI : ComputableInPolyTime I enc encBits)
    (hU : ComputableInPolyTime U encBits encBits)
    (hℓ : PolyBounded (fun a => (enc a).length) ℓ)
    (hlen : ∀ a w, WordGame.Reach U (I a) w → w.length ≤ ℓ a)
    (hends : ∀ a, ∃ n, WordGame.Ends U n (I a))
    (hA : ∀ a, a ∈ A ↔ WordGame.Wins U (I a)) : A ∈ APSPACE enc :=
  mem_APSPACE_of_wins_polySpace (encPos := encBits) (.of_polyTime hI) (.of_polyTime hU) hℓ
    (fun _ u _ r b _ => ⟨u :: b :: r, rfl, rfl⟩) hlen hends hA

/-! ### `EXP ⊆ APSPACE` -/

section EXP

open Circuits Circuits.Boolean Circuits.Boolean.Tableau Circuits.Boolean.Tableau.ValueGame
open ComputableInSpaceWithOutput

/-- The time bound `c₁ * 2 ^ m + c₂` is at most `2 ^ (m + c₁ + c₂ + n)`. -/
private theorem two_pow_bound (c₁ c₂ m n : ℕ) :
    c₁ * 2 ^ m + c₂ ≤ 2 ^ (m + c₁ + c₂ + n) := by
  have : c₁ * 2 ^ m + c₂ ≤ 2 ^ (c₁ + c₂) * 2 ^ m := by
    nlinarith [Nat.one_le_two_pow (n := m), Nat.lt_two_pow_self (n := c₁ + c₂)]
  nat_log

/-- **`EXP ⊆ APSPACE`**: the circuit-value game on the tableau of an exponential-time decider is
played in alternating polynomial space. -/
theorem EXP_subset_APSPACE : EXP enc ⊆ APSPACE enc := by
  intro A hA
  obtain ⟨d, c₁, c₂, k, State, hfin, tm, htm⟩ := mem_EXP_iff.mp hA
  have := Fintype.ofFinite State
  classical
  set n : α → ℕ := fun a => (enc a).length
  set E : α → ℕ := fun a => n a ^ d + c₁ + c₂ + n a
  set T : α → ℕ := fun a => 2 ^ E a
  set N : α → ℕ := fun a => outWire k State (n a) (T a)
  set M : α → ℕ := fun a => n a + numGates k State (T a)
  set Bs : α → ℕ := fun a => n a + E a
  have hin : (fun a => (enc a).length) ≼ Bs := .of_le fun a => by simp [Bs, n]
  have hx : ComputableInSpaceWithOutput (fun a => enc a) enc (encList encBool) Bs :=
    ((budget_comp_linear (of_inO ComputableInDegree.bitsToList.inO_one)
      ((of_inO ComputableInDegree.id'.inO_one).of_enc_eq
        (encB := encBits) (g := fun a => enc a) fun _ => rfl)).weaken hin)
  have hn : ComputableInSpaceWithOutput n enc encNat Bs := budget_length hx
  have hE : ComputableInSpaceWithOutput E enc encNat Bs := by space
  have hT : ComputableInSpaceWithOutput T enc encNat Bs :=
    budget_natPow_constBase 2 hE (.of_le fun a => by simp [Bs])
  have hN : ComputableInSpaceWithOutput N enc encNat Bs :=
    outWire_inSpace (k := k) (State := State) hT hn
  have hM : ComputableInSpaceWithOutput M enc encNat Bs := by
    have := blockSize_inSpace (k := k) (State := State) hT
    dsimp only [M, numGates]
    fun_prop
  have hBs : PolyBounded (fun a => (enc a).length) Bs := by growth_poly
  have hJ := encClaim_mk_budget hx hT hN (budget_const (encB := encBool) true)
  have hJM := encClaim_mk_budget hx hT hM (budget_const (encB := encBool) true)
  have hI := ComputableInPolySpace.of_inSpace hBs
    (budget_comp_linear (position_inSpace tm) hJ)
  have hℓ := (ComputableInPolySpace.of_inSpace hBs hJM).polyBounded_length.add
    (PolyBounded.const 2)
  have hNM (a : α) : N a < M a := outWire_lt (k := k) (State := State) _ _
  refine mem_APSPACE_of_wins_polySpace (π := Pos) (encPos := encPos) (F := step tm)
    (U := update tm encClaim) hI ((ComputableInPolySpace.of_inSpace
      (PolyBounded.self) (step_inSpace tm))) hℓ ?_ ?_ ?_ ?_
  · intro a u x r b hr
    obtain ⟨w', v, -, he⟩ := reach_position (tm := tm) encClaim (hNM a) hr
    obtain ⟨-, rfl⟩ := position_eq_cons he.symm
    exact ⟨pos u b ⟨enc a, T a, w', v⟩, encPos_pos _ _ _, by rw [step_pos, update_position_cons]⟩
  · intro a w hr
    obtain ⟨w', v, hw', rfl⟩ := reach_position (tm := tm) encClaim (hNM a) hr
    exact (length_position_le _).trans (Nat.add_le_add_right (length_encClaim_mono hw'.le) 2)
  · exact fun a => ⟨N a, ends_position (tm := tm) encClaim (enc a) (T a) (N a) (hNM a) true⟩
  · intro a
    have hnT : (enc a).length < 2 * T a := by
      dsimp only [T, E, n]
      nat_log
    have hle : c₁ * 2 ^ (enc a).length ^ d + c₂ ≤ T a := two_pow_bound _ _ _ _
    obtain ⟨-, hout⟩ := (htm a).runFrom_of_le hle
    refine Iff.trans ?_ (wins_position_outWire_iff (tm := tm) encClaim hnT).symm
    rw [hout]
    by_cases h : a ∈ A <;> simp [h, indicator, OutView.ofList]

end EXP

/-- **`APSPACE = EXP`** [Chandra, Kozen and Stockmeyer, Section 3][ChandraKozenStockmeyer1981]
[Sipser, Section 10.3][Sipser2013]: alternating polynomial space is deterministic exponential
time. -/
theorem APSPACE_eq_EXP : APSPACE enc = EXP enc :=
  le_antisymm APSPACE_subset_EXP EXP_subset_APSPACE

end Cslib.Complexity
