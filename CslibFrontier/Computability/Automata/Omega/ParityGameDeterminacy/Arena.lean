/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.SDiff

/-!
# Finite Parity Game Arenas, Plays, Strategies, and Duality

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
definitions and core theory for finite two-player turn-based infinite-duration max-parity games:

* Sink-free game arenas `ParityGame V`, polarity-flipping duality `ParityGame.dual`, and
  `limSupPrio` winning conditions (`EvenWinsPlay`, `OddWinsPlay`, `WinsPlay`).
* History-dependent (`HistStrategy`) and positional (`PosStrategy`) strategies, legality
  predicates (`IsLegalHist`, `IsLegalPos`), induced plays (`playPrefix`, `playOf`), positional
  winning predicates (`PosWinsEvenFrom`, `PosWinsOddFrom`), and winning regions
  (`winEven`, `winOdd`).

## Main definitions

* `Cslib.Automata.Omega.ParityGame`: sink-free finite max-parity game arena.
* `Cslib.Automata.Omega.HistStrategy`, `Cslib.Automata.Omega.PosStrategy`: history-dependent and
  positional strategies.
* `Cslib.Automata.Omega.ParityGame.EvenWinsPlay`, `Cslib.Automata.Omega.ParityGame.OddWinsPlay`,
  `Cslib.Automata.Omega.ParityGame.WinsPlay`, `Cslib.Automata.Omega.ParityGame.limSupPrio`:
  max-parity winning conditions and finite-arena limsup priority.
* `Cslib.Automata.Omega.ParityGame.dual`: polarity-flipping dual game.
* `Cslib.Automata.Omega.ParityGame.playPrefix`, `Cslib.Automata.Omega.ParityGame.playOf`,
  `Cslib.Automata.Omega.ParityGame.winEven`, `Cslib.Automata.Omega.ParityGame.winOdd`: induced
  plays and winning regions.

## Main results

* `Cslib.Automata.Omega.ParityGame.evenWinsPlay_iff_limSup_and_not_odd`: finite-arena
  `limSupPrio` characterization and complementary winning conditions.
* `Cslib.Automata.Omega.ParityGame.dual_evenWinsPlay_iff`,
  `Cslib.Automata.Omega.ParityGame.dual_winEven`: exact duality between Even and Odd plays and
  winning regions.
* `Cslib.Automata.Omega.ParityGame.evenWinsPlay_shift_iff`,
  `Cslib.Automata.Omega.ParityGame.oddWinsPlay_shift_iff`,
  `Cslib.Automata.Omega.ParityGame.winsPlay_shift_iff`: prefix-shift invariance of winning.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Automata.Omega

open Finset

/-- Two-player turn-based infinite-duration max-parity game on a sink-free arena `V`
(`owner = true` for Player Even, `owner = false` for Player Odd). -/
structure ParityGame (V : Type*) where
  /-- Legal directed move relation `adj u v`. -/
  adj : V → V → Prop
  /-- Every vertex has at least one legal outgoing move. -/
  sinkFree : ∀ u : V, ∃ v : V, adj u v
  /-- Vertex controller: `true` = Player Even, `false` = Player Odd. -/
  owner : V → Bool
  /-- Nonnegative integer priority of each vertex (max-infinitely-often convention). -/
  prio : V → ℕ

/-- Arbitrary history-dependent strategy mapping each nonempty play prefix to a next vertex. -/
abbrev HistStrategy (V : Type*) : Type _ := {l : List V // l ≠ []} → V

/-- Positional (memoryless) strategy mapping the current vertex directly to a next vertex. -/
abbrev PosStrategy (V : Type*) : Type _ := V → V

/-- Embed a positional strategy as a history-dependent strategy reading only the last vertex. -/
@[expose] def PosStrategy.toHist {V : Type*} (σ : PosStrategy V) : HistStrategy V :=
  fun h => σ (h.val.getLast h.property)

namespace ParityGame

/-- Player Even wins `π` when the maximum infinitely-occurring priority is even. -/
@[expose] def EvenWinsPlay {V : Type*} (G : ParityGame V) (π : ℕ → V) : Prop :=
  ∃ p : ℕ, Even p ∧ (∀ N : ℕ, ∃ k ≥ N, G.prio (π k) = p) ∧ ∃ N : ℕ, ∀ k ≥ N, G.prio (π k) ≤ p

/-- Player Odd wins `π` when the maximum infinitely-occurring priority is odd. -/
@[expose] def OddWinsPlay {V : Type*} (G : ParityGame V) (π : ℕ → V) : Prop :=
  ∃ p : ℕ, Odd p ∧ (∀ N : ℕ, ∃ k ≥ N, G.prio (π k) = p) ∧ ∃ N : ℕ, ∀ k ≥ N, G.prio (π k) ≤ p

/-- Player `plr` (`true` = Even, `false` = Odd) wins play `π`. -/
@[expose] def WinsPlay {V : Type*} (G : ParityGame V) (plr : Bool) (π : ℕ → V) : Prop :=
  if plr = true then G.EvenWinsPlay π else G.OddWinsPlay π

/-- Player `true` winning a play is definitionally `EvenWinsPlay`. -/
@[simp] theorem winsPlay_true {V : Type*} (G : ParityGame V) (π : ℕ → V) :
    G.WinsPlay true π ↔ G.EvenWinsPlay π := Iff.rfl

/-- Player `false` winning a play is definitionally `OddWinsPlay`. -/
@[simp] theorem winsPlay_false {V : Type*} (G : ParityGame V) (π : ℕ → V) :
    G.WinsPlay false π ↔ G.OddWinsPlay π := Iff.rfl

open scoped Classical in
/-- Maximum priority occurring infinitely often along `π` in a finite parity game. -/
@[expose] noncomputable def limSupPrio {V : Type*} [Fintype V] (G : ParityGame V)
    (π : ℕ → V) : ℕ :=
  (univ.filter fun v : V => ∀ N : ℕ, ∃ k ≥ N, π k = v).sup G.prio

private theorem limSupPrio_spec {V : Type*} [Fintype V] (G : ParityGame V) (π : ℕ → V) :
    (∀ N : ℕ, ∃ k ≥ N, G.prio (π k) = G.limSupPrio π) ∧
    ∃ N : ℕ, ∀ k ≥ N, G.prio (π k) ≤ G.limSupPrio π := by
  classical
  let infSet : Finset V := univ.filter fun v : V => ∀ N : ℕ, ∃ k ≥ N, π k = v
  have hex : ∀ v : V, ∃ M : ℕ, v ∉ infSet → ∀ k ≥ M, π k ≠ v := fun v => by
    by_cases hv : v ∈ infSet
    · exact ⟨0, fun h => absurd hv h⟩
    · simp only [infSet, mem_filter, mem_univ, true_and, not_forall, not_exists, not_and] at hv
      obtain ⟨M, hM⟩ := hv
      exact ⟨M, fun _ => hM⟩
  choose bound hbound using hex
  let N₀ := (univ \ infSet).sup bound
  have hN₀ : ∀ k ≥ N₀, π k ∈ infSet := fun k hk => by
    by_contra hnot
    have hmem : π k ∈ univ \ infSet := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
    exact hbound (π k) hnot k (le_trans (le_sup hmem) hk) rfl
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := exists_mem_eq_sup infSet ⟨π N₀, hN₀ N₀ le_rfl⟩ G.prio
  refine ⟨fun N => ?_, N₀, fun k hk => le_sup (f := G.prio) (hN₀ k hk)⟩
  obtain ⟨k, hkN, hkv⟩ := (mem_filter.mp hv₀).2 N
  exact ⟨k, hkN, by rw [hkv, ← hv₀_eq]; rfl⟩

/-- On a finite arena, `EvenWinsPlay` holds iff `Even (G.limSupPrio π)` iff `¬ G.OddWinsPlay π`. -/
theorem evenWinsPlay_iff_limSup_and_not_odd {V : Type*} [Fintype V] (G : ParityGame V)
    (π : ℕ → V) :
    (G.EvenWinsPlay π ↔ Even (G.limSupPrio π)) ∧
    (G.OddWinsPlay π ↔ Odd (G.limSupPrio π)) ∧
    (G.EvenWinsPlay π ↔ ¬ G.OddWinsPlay π) := by
  obtain ⟨hinf, N₀, hbd⟩ := G.limSupPrio_spec π
  have hpred : ∀ P : ℕ → Prop,
      (∃ p : ℕ, P p ∧ (∀ N : ℕ, ∃ k ≥ N, G.prio (π k) = p) ∧
        ∃ N : ℕ, ∀ k ≥ N, G.prio (π k) ≤ p) ↔ P (G.limSupPrio π) := fun P =>
    ⟨fun ⟨p, hp, hi, N₁, hb⟩ => by
      obtain ⟨k₁, hk₁, hpk₁⟩ := hi N₀
      obtain ⟨k₂, hk₂, hpk₂⟩ := hinf N₁
      have h1 : p ≤ G.limSupPrio π := hpk₁ ▸ hbd k₁ hk₁
      have h2 : G.limSupPrio π ≤ p := hpk₂ ▸ hb k₂ hk₂
      rwa [← le_antisymm h1 h2],
     fun h => ⟨G.limSupPrio π, h, hinf, N₀, hbd⟩⟩
  have hE : G.EvenWinsPlay π ↔ Even (G.limSupPrio π) := hpred Even
  have hO : G.OddWinsPlay π ↔ Odd (G.limSupPrio π) := hpred Odd
  exact ⟨hE, hO, by rw [hE, hO, Nat.not_odd_iff_even]⟩

/-- Dual parity game swapping player owners and shifting all priorities by `+ 1`. -/
@[expose] def dual {V : Type*} (G : ParityGame V) : ParityGame V where
  adj := G.adj
  sinkFree := G.sinkFree
  owner v := !G.owner v
  prio v := G.prio v + 1

/-- Adjacency in `G.dual` agrees with `G.adj`. -/
@[simp] theorem dual_adj {V : Type*} (G : ParityGame V) (u v : V) :
    G.dual.adj u v ↔ G.adj u v := Iff.rfl

/-- Vertex ownership in `G.dual` negates `G.owner`. -/
@[simp] theorem dual_owner {V : Type*} (G : ParityGame V) (v : V) :
    G.dual.owner v = !G.owner v := rfl

/-- Vertex priority in `G.dual` shifts `G.prio` up by `1`. -/
@[simp] theorem dual_prio {V : Type*} (G : ParityGame V) (v : V) :
    G.dual.prio v = G.prio v + 1 := rfl

instance instDecidableRelDualAdj {V : Type*} (G : ParityGame V) [DecidableRel G.adj] :
    DecidableRel G.dual.adj := ‹DecidableRel G.adj›

/-- In `G.dual`, Player Even wins a play `π` iff Player Odd wins `π` in `G`. -/
@[simp] theorem dual_evenWinsPlay_iff {V : Type*} (G : ParityGame V) (π : ℕ → V) :
    G.dual.EvenWinsPlay π ↔ G.OddWinsPlay π := by
  constructor
  · rintro ⟨p, hp, hinf, N, hbd⟩
    obtain ⟨k, _, hpk⟩ := hinf 0
    rcases p with _ | p
    · simp only [dual_prio, Nat.add_one_ne_zero] at hpk
    · refine ⟨p, Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hp),
        fun M => (hinf M).imp fun j ⟨hj, hpj⟩ => ⟨hj, by simpa using hpj⟩,
        N, fun j hj => by simpa using hbd j hj⟩
  · rintro ⟨p, hp, hinf, N, hbd⟩
    exact ⟨p + 1, Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hp),
      fun M => (hinf M).imp fun j ⟨hj, hpj⟩ => ⟨hj, by simp [hpj]⟩,
      N, fun j hj => by simpa using hbd j hj⟩

/-- Shifting a play by a finite prefix preserves `EvenWinsPlay`. -/
theorem evenWinsPlay_shift_iff {V : Type*} (G : ParityGame V) (π : ℕ → V) (d : ℕ) :
    G.EvenWinsPlay (fun k => π (d + k)) ↔ G.EvenWinsPlay π := by
  have hinf_iff : ∀ P : ℕ → Prop, (∀ N, ∃ k ≥ N, P (d + k)) ↔ (∀ N, ∃ k ≥ N, P k) := fun P =>
    ⟨fun h M => let ⟨k, hk, hpk⟩ := h M; ⟨d + k, by omega, hpk⟩,
     fun h M => by
      obtain ⟨k, hk, hpk⟩ := h (d + M)
      exact ⟨k - d, by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩⟩
  have hbd_iff : ∀ P : ℕ → Prop, (∃ N, ∀ k ≥ N, P (d + k)) ↔ (∃ N, ∀ k ≥ N, P k) := fun P =>
    ⟨fun ⟨N, h⟩ => ⟨d + N, fun k hk => by
      have h1 := h (k - d) (by omega)
      rwa [Nat.add_sub_of_le (by omega)] at h1⟩,
     fun ⟨N, h⟩ => ⟨N, fun k hk => h (d + k) (by omega)⟩⟩
  exact exists_congr fun p => by
    rw [hinf_iff (fun k => G.prio (π k) = p), hbd_iff (fun k => G.prio (π k) ≤ p)]

/-- Shifting a play by a finite prefix preserves `OddWinsPlay`. -/
theorem oddWinsPlay_shift_iff {V : Type*} (G : ParityGame V) (π : ℕ → V) (d : ℕ) :
    G.OddWinsPlay (fun k => π (d + k)) ↔ G.OddWinsPlay π := by
  rw [← G.dual_evenWinsPlay_iff, ← G.dual_evenWinsPlay_iff]
  exact G.dual.evenWinsPlay_shift_iff π d

/-- Shifting a play by a finite prefix preserves `WinsPlay plr`. -/
theorem winsPlay_shift_iff {V : Type*} (G : ParityGame V) (plr : Bool) (π : ℕ → V)
    (d : ℕ) :
    G.WinsPlay plr (fun k => π (d + k)) ↔ G.WinsPlay plr π := by
  cases plr
  · exact G.oddWinsPlay_shift_iff π d
  · exact G.evenWinsPlay_shift_iff π d

/-- If priority `d` occurs infinitely often along `π` and every priority along `π` is eventually
`≤ d`, then `π` is won by player `decide (d % 2 = 0)`. -/
theorem winsPlay_of_inf_and_le {V : Type*} (G : ParityGame V) {d : ℕ} {π : ℕ → V}
    (hinf : ∀ N : ℕ, ∃ k ≥ N, G.prio (π k) = d)
    (hbd : ∃ N : ℕ, ∀ k ≥ N, G.prio (π k) ≤ d) :
    G.WinsPlay (decide (d % 2 = 0)) π := by
  by_cases h : d % 2 = 0
  · simp only [h, decide_true, winsPlay_true, EvenWinsPlay]
    exact ⟨d, Nat.even_iff.mpr h, hinf, hbd⟩
  · simp only [h, decide_false, winsPlay_false, OddWinsPlay]
    exact ⟨d, Nat.odd_iff.mpr (by omega), hinf, hbd⟩

/-- A history-dependent strategy `σ` is legal for `plr` when all `plr`-moves follow `G.adj`. -/
@[expose] def IsLegalHist {V : Type*} (G : ParityGame V) (plr : Bool)
    (σ : HistStrategy V) : Prop :=
  ∀ h : {l : List V // l ≠ []},
    G.owner (h.val.getLast h.property) = plr → G.adj (h.val.getLast h.property) (σ h)

/-- A positional strategy `σ` is legal for `plr` if `G.adj u (σ u)` on all `plr`-vertices. -/
@[expose] def IsLegalPos {V : Type*} (G : ParityGame V) (plr : Bool)
    (σ : PosStrategy V) : Prop :=
  ∀ u : V, G.owner u = plr → G.adj u (σ u)

/-- A legal positional strategy remains legal when embedded as a history-dependent strategy. -/
theorem IsLegalPos.toHist {V : Type*} {G : ParityGame V} {plr : Bool}
    {σ : PosStrategy V} (hσ : G.IsLegalPos plr σ) : G.IsLegalHist plr σ.toHist :=
  fun h ho => hσ (h.val.getLast h.property) ho

/-- Strategy legality for `plr` in `G.dual` is equivalent to legality for `!plr` in `G`. -/
@[simp] theorem dual_isLegalHist_iff {V : Type*} (G : ParityGame V) (plr : Bool)
    (σ : HistStrategy V) :
    G.dual.IsLegalHist plr σ ↔ G.IsLegalHist (!plr) σ := by
  simp only [IsLegalHist, dual_owner, dual_adj, Bool.not_eq_eq_eq_not]

/-- Nonempty play prefix of length `k + 1` generated from `v₀` by `σ` (Even) and `τ` (Odd). -/
@[expose] def playPrefix {V : Type*} (G : ParityGame V) (σ τ : HistStrategy V) (v₀ : V) :
    ℕ → {l : List V // l ≠ []}
  | 0 => ⟨[v₀], List.cons_ne_nil v₀ []⟩
  | k + 1 =>
    let prev := G.playPrefix σ τ v₀ k
    let last := prev.val.getLast prev.property
    let nxt := if G.owner last = true then σ prev else τ prev
    ⟨prev.val ++ [nxt], List.append_ne_nil_of_right_ne_nil prev.val (List.cons_ne_nil nxt [])⟩

/-- Infinite play induced from initial vertex `v₀` by `σ` (Even) and `τ` (Odd). -/
@[expose] def playOf {V : Type*} (G : ParityGame V) (σ τ : HistStrategy V) (v₀ : V) (k : ℕ) : V :=
  let p := G.playPrefix σ τ v₀ k
  p.val.getLast p.property

/-- A play induced from `v₀` starts at `v₀`. -/
@[simp] theorem playOf_zero {V : Type*} (G : ParityGame V)
    (σ τ : HistStrategy V) (v₀ : V) :
    G.playOf σ τ v₀ 0 = v₀ := rfl

/-- One-step recurrence for the infinite play `G.playOf σ τ v₀`. -/
theorem playOf_succ {V : Type*} (G : ParityGame V) (σ τ : HistStrategy V) (v₀ : V)
    (k : ℕ) :
    G.playOf σ τ v₀ (k + 1) =
      if G.owner (G.playOf σ τ v₀ k) = true then σ (G.playPrefix σ τ v₀ k)
      else τ (G.playPrefix σ τ v₀ k) := by
  simp only [playOf, playPrefix, List.getLast_append_singleton]
  rfl

/-- At an Even-owned vertex, a play against positional strategy `σ` steps to `σ`. -/
theorem playOf_posEven_succ {V : Type*} (G : ParityGame V) (σ : PosStrategy V)
    (τ : HistStrategy V) (v₀ : V) (k : ℕ)
    (ho : G.owner (G.playOf σ.toHist τ v₀ k) = true) :
    G.playOf σ.toHist τ v₀ (k + 1) = σ (G.playOf σ.toHist τ v₀ k) := by
  rw [playOf_succ, ite_eq_left ho]
  rfl

/-- At an Odd-owned vertex, a play against positional strategy `τ` steps to `τ`. -/
theorem playOf_posOdd_succ {V : Type*} (G : ParityGame V) (σ : HistStrategy V)
    (τ : PosStrategy V) (v₀ : V) (k : ℕ)
    (ho : G.owner (G.playOf σ τ.toHist v₀ k) = false) :
    G.playOf σ τ.toHist v₀ (k + 1) = τ (G.playOf σ τ.toHist v₀ k) := by
  rw [playOf_succ, ite_eq_right (by rw [ho]; exact Bool.false_ne_true)]
  rfl

/-- Every transition along a play induced by legal strategies follows `G.adj`. -/
theorem playOf_adj {V : Type*} (G : ParityGame V) {σ τ : HistStrategy V}
    (hσ : G.IsLegalHist true σ) (hτ : G.IsLegalHist false τ) (v₀ : V) (k : ℕ) :
    G.adj (G.playOf σ τ v₀ k) (G.playOf σ τ v₀ (k + 1)) := by
  rw [playOf_succ]
  cases ho : G.owner (G.playOf σ τ v₀ k)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hτ (G.playPrefix σ τ v₀ k) ho
  · simp only [↓reduceIte]
    exact hσ (G.playPrefix σ τ v₀ k) ho

private theorem dual_playPrefix {V : Type*} (G : ParityGame V) (σ τ : HistStrategy V) (v₀ : V) :
    ∀ k : ℕ, G.dual.playPrefix τ σ v₀ k = G.playPrefix σ τ v₀ k
  | 0 => rfl
  | k + 1 => by
    apply Subtype.ext
    simp only [playPrefix, G.dual_playPrefix σ τ v₀ k, dual_owner]
    cases G.owner ((G.playPrefix σ τ v₀ k).val.getLast (G.playPrefix σ τ v₀ k).property) <;> rfl

/-- Swapping strategies in `G.dual` induces the identical play as in `G`. -/
@[simp] theorem dual_playOf {V : Type*} (G : ParityGame V) (σ τ : HistStrategy V) (v₀ : V) :
    G.dual.playOf τ σ v₀ = G.playOf σ τ v₀ := by
  funext k
  simp only [playOf, G.dual_playPrefix]

/-- Positional strategy `σ` wins for Even from `v₀` against all history-dependent Odd strategies. -/
@[expose] def PosWinsEvenFrom {V : Type*} (G : ParityGame V) (σ : PosStrategy V) (v₀ : V) : Prop :=
  G.IsLegalPos true σ ∧
    ∀ τ : HistStrategy V, G.IsLegalHist false τ → G.EvenWinsPlay (G.playOf σ.toHist τ v₀)

/-- Positional strategy `τ` wins for Odd from `v₀` against all history-dependent Even strategies. -/
@[expose] def PosWinsOddFrom {V : Type*} (G : ParityGame V) (τ : PosStrategy V) (v₀ : V) : Prop :=
  G.IsLegalPos false τ ∧
    ∀ σ : HistStrategy V, G.IsLegalHist true σ → G.OddWinsPlay (G.playOf σ τ.toHist v₀)

/-- Player Even's winning region (over arbitrary history-dependent strategies). -/
@[expose] def winEven {V : Type*} (G : ParityGame V) : Set V :=
  {v₀ | ∃ σ : HistStrategy V, G.IsLegalHist true σ ∧
    ∀ τ : HistStrategy V, G.IsLegalHist false τ → G.EvenWinsPlay (G.playOf σ τ v₀)}

/-- Player Odd's winning region (over arbitrary history-dependent strategies). -/
@[expose] def winOdd {V : Type*} (G : ParityGame V) : Set V :=
  {v₀ | ∃ τ : HistStrategy V, G.IsLegalHist false τ ∧
    ∀ σ : HistStrategy V, G.IsLegalHist true σ → G.OddWinsPlay (G.playOf σ τ v₀)}

/-- Any vertex from which Even has a positional winning strategy lies in `G.winEven`. -/
theorem PosWinsEvenFrom.mem_winEven {V : Type*} {G : ParityGame V} {σ : PosStrategy V}
    {v₀ : V} (h : G.PosWinsEvenFrom σ v₀) : v₀ ∈ G.winEven :=
  ⟨σ.toHist, h.1.toHist, h.2⟩

/-- Any vertex from which Odd has a positional winning strategy lies in `G.winOdd`. -/
theorem PosWinsOddFrom.mem_winOdd {V : Type*} {G : ParityGame V} {τ : PosStrategy V}
    {v₀ : V} (h : G.PosWinsOddFrom τ v₀) : v₀ ∈ G.winOdd :=
  ⟨τ.toHist, h.1.toHist, h.2⟩

/-- Player Even's winning region in `G.dual` equals Player Odd's winning region in `G`. -/
@[simp] theorem dual_winEven {V : Type*} (G : ParityGame V) :
    G.dual.winEven = G.winOdd := by
  ext v₀
  simp only [winEven, winOdd, Set.mem_ofPred_eq, dual_isLegalHist_iff, Bool.not_true,
    Bool.not_false, dual_playOf, dual_evenWinsPlay_iff]

end ParityGame

end Cslib.Automata.Omega
