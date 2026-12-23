/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

/-!
# Core Black-Box Oracle Models for Stretch Amplification in Range Avoidance

Defines the core adaptive black-box oracle circuit model (`StretchOracleCircuit`) and adaptive
`FP^{NP^G}` decision-tree model (`NPOracleTree`) used to formalize the range-union compression
barrier, depth lower bounds, and concrete stretch-amplification witnesses following
[Korten2026Stretch].

## Main definitions

* `Cslib.Complexity.RangeAvoidance.OracleFn`, `QueryBatch`, `AnswerBatch`, `RoundTranscript`:
  typed interfaces for base expanding oracles `BitString n → BitString N` and `r`-round adaptive
  parallel transcripts.
* `Cslib.Complexity.RangeAvoidance.StretchOracleCircuit`: `d`-round adaptive black-box oracle
  circuit issuing `q` parallel queries per round, together with `trace`, `eval`, and `rangeSet`.
* `Cslib.Complexity.RangeAvoidance.AgreesOutside`: agreement of two oracles outside a live set `P`.
* `Cslib.Complexity.RangeAvoidance.HasWitnessWidth`, `NPOracleTree`: witness-width-`w` `NP^G`
  predicates and `t`-query adaptive decision trees (`eval`, `castDepth`, `constTree`).

## Main results

* `Cslib.Complexity.RangeAvoidance.StretchOracleCircuit.seedOfTranscript_trace`: `trace` preserves
  the initial seed.
* `Cslib.Complexity.RangeAvoidance.NPOracleTree.exists_locked_eval`: adaptive `NP^G`
  witness-locking lemma locking any `t`-query witness-width-`w` tree on a live set of size
  `≥ t * w + 1` while leaving a nonempty live subset free.

## References

* [O. Korten, *Tight Depth Lower Bounds for Stretch Amplification*][Korten2026Stretch]
-/

public section

namespace Cslib.Complexity.RangeAvoidance

open Cslib Finset

/-! ### Adaptive-Round Black-Box Oracle Circuits -/

/-- A base expanding oracle function mapping `n`-bit inputs to `N`-bit outputs. -/
abbrev OracleFn (n N : ℕ) : Type :=
  BitString n → BitString N

/-- A parallel batch of `q` queries to an `n`-bit-input oracle. -/
abbrev QueryBatch (q n : ℕ) : Type :=
  Fin q → BitString n

/-- A parallel batch of `q` answers from an `N`-bit-output oracle. -/
abbrev AnswerBatch (q N : ℕ) : Type :=
  Fin q → BitString N

/-- Transcript after `r` rounds of `q` parallel `N`-bit oracle answers, starting from an `m`-bit
seed. Defining this recursively avoids dependent casts across round indices. -/
abbrev RoundTranscript (m q N : ℕ) : ℕ → Type
  | 0 => BitString m
  | r + 1 => RoundTranscript m q N r × AnswerBatch q N

/-- A `d`-round adaptive black-box oracle circuit mapping `BitString m → BitString M` by making
`q` parallel queries per round to an oracle `G : OracleFn n N`.

`StretchOracleCircuit` tracks only multi-round adaptive query depth `d` and parallel batch width
`q` for an arbitrary expanding oracle `G : BitString n → BitString N`, placing no computational
bound on the query selection or final post-processing maps. -/
structure StretchOracleCircuit (n N m M d q : ℕ) where
  /-- The `q` parallel queries issued in round `r`, determined by the seed and all oracle answers
  from rounds `0, ..., r - 1`. -/
  roundQueries : ∀ r : Fin d, RoundTranscript m q N r.val → QueryBatch q n
  /-- The final `M`-bit output computed from the full `d`-round transcript. -/
  finalOutput : RoundTranscript m q N d → BitString M

/-- Extract the initial `m`-bit seed from a round-`r` transcript. -/
@[expose] def seedOfTranscript {m q N : ℕ} : ∀ {r : ℕ}, RoundTranscript m q N r → BitString m
  | 0, x => x
  | _ + 1, (σ, _) => seedOfTranscript σ

namespace StretchOracleCircuit

variable {n N m M d q : ℕ}

/-- The round-`r` transcript produced when running `H` with oracle `G` on seed `x`. -/
@[expose] def trace (H : StretchOracleCircuit n N m M d q) (G : OracleFn n N)
    (x : BitString m) : ∀ r : ℕ, r ≤ d → RoundTranscript m q N r
  | 0, _ => x
  | r + 1, hr =>
    let σ := H.trace G x r (Nat.le_of_succ_le hr)
    (σ, fun j => G (H.roundQueries ⟨r, hr⟩ σ j))

/-- Evaluate the adaptive oracle circuit `H` with oracle `G` on seed `x`. -/
@[expose] def eval (H : StretchOracleCircuit n N m M d q) (G : OracleFn n N)
    (x : BitString m) : BitString M :=
  H.finalOutput (H.trace G x d le_rfl)

/-- The finite range of `H.eval G` inside `BitString M`. -/
@[expose] def rangeSet (H : StretchOracleCircuit n N m M d q) (G : OracleFn n N) :
    Finset (BitString M) :=
  Finset.univ.image (H.eval G)

/-- The seed extracted from `H.trace G x r hr` is `x`. -/
theorem seedOfTranscript_trace (H : StretchOracleCircuit n N m M d q) (G : OracleFn n N)
    (x : BitString m) : ∀ (r : ℕ) (hr : r ≤ d), seedOfTranscript (H.trace G x r hr) = x
  | 0, _ => rfl
  | r + 1, hr => H.seedOfTranscript_trace G x r (Nat.le_of_succ_le hr)

end StretchOracleCircuit

/-- Two oracle functions `G₀` and `G` agree on every input outside the live set `P`. -/
@[expose] def AgreesOutside {n N : ℕ} (P : Finset (BitString n)) (G₀ G : OracleFn n N) : Prop :=
  ∀ u : BitString n, u ∉ P → G u = G₀ u

/-! ### Adaptive `FP^{NP}` Decision Trees -/

/-- An oracle predicate `φ : OracleFn n N → Bool` has **witness query-width at most `w`** if every
accepting oracle `G` admits a certificate set `W` of at most `w` oracle inputs whose values lock
`φ G' = true`. Every nondeterministic oracle query running in time `w` satisfies this property. -/
@[expose] def HasWitnessWidth {n N : ℕ} (w : ℕ) (φ : OracleFn n N → Bool) : Prop :=
  ∀ G : OracleFn n N, φ G = true →
    ∃ W : Finset (BitString n), W.card ≤ w ∧
      ∀ G' : OracleFn n N, (∀ u ∈ W, G' u = G u) → φ G' = true

/-- An adaptive `t`-query `FP^{NP^G}` decision tree making sequential queries to witness-width-`w`
`NP^G` predicates and outputting a candidate non-range string in `BitString N`. -/
inductive NPOracleTree (n N w : ℕ) : ℕ → Type
  /-- Halt and output the candidate string `z : BitString N`. -/
  | output (z : BitString N) : NPOracleTree n N w 0
  /-- Issue a witness-width-`w` `NP^G` query `φ` and branch adaptively on the Boolean answer. -/
  | query {t : ℕ} (φ : OracleFn n N → Bool) (hφ : HasWitnessWidth w φ)
      (onTrue onFalse : NPOracleTree n N w t) : NPOracleTree n N w (t + 1)

namespace NPOracleTree

/-- Evaluate an `NPOracleTree` relative to oracle `G : OracleFn n N`. -/
@[expose] def eval {n N w : ℕ} (G : OracleFn n N) : ∀ {t : ℕ}, NPOracleTree n N w t → BitString N
  | 0, output z => z
  | _ + 1, query φ _ onTrue onFalse =>
    if φ G then eval G onTrue else eval G onFalse

/-- Reindex the query-depth parameter of an `NPOracleTree` along an equality `t₁ = t₂`. -/
@[expose] def castDepth {n N w t₁ t₂ : ℕ} (h : t₁ = t₂) (tree : NPOracleTree n N w t₁) :
    NPOracleTree n N w t₂ :=
  h ▸ tree

/-- Reindexing depth does not alter `NPOracleTree.eval`. -/
theorem eval_castDepth {n N w t₁ t₂ : ℕ} (G : OracleFn n N) (h : t₁ = t₂)
    (tree : NPOracleTree n N w t₁) : (tree.castDepth h).eval G = tree.eval G := by
  subst h
  rfl

/-- Constant `k`-query `NPOracleTree` always outputting `z : BitString N` (using dummy queries of
witness-width `0 ≤ w`). -/
@[expose] def constTree {n N w : ℕ} : ∀ (k : ℕ), BitString N → NPOracleTree n N w k
  | 0, z => output z
  | k + 1, z =>
    query (fun _ => true) (fun _ _ => ⟨∅, by simp, fun _ _ => rfl⟩) (constTree k z) (constTree k z)

/-- `constTree k z` always evaluates to `z`. -/
theorem eval_constTree {n N w : ℕ} (G : OracleFn n N) (k : ℕ) (z : BitString N) :
    (constTree (n := n) (w := w) k z).eval G = z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (if true then (constTree (n := n) (w := w) k z).eval G
      else (constTree (n := n) (w := w) k z).eval G) = z
    simpa only [↓reduceIte] using ih

/-- **Adaptive `NP^G` Witness-Locking Lemma:**
On any live set `P` of size at least `t * w + 1`, a `t`-query witness-width-`w` `NPOracleTree` can
be locked to a single constant output `z` by fixing at most `t * w` entries of `P`, leaving a
nonempty live subset `P' ⊆ P` (`1 ≤ P'.card`) whose values remain completely free. -/
theorem exists_locked_eval {n N w : ℕ} :
    ∀ {t : ℕ} (tree : NPOracleTree n N w t) (G₀ : OracleFn n N) (P : Finset (BitString n)),
      t * w + 1 ≤ P.card →
      ∃ (P' : Finset (BitString n)) (G₁ : OracleFn n N) (z : BitString N),
        P' ⊆ P ∧ 1 ≤ P'.card ∧ AgreesOutside P G₀ G₁ ∧
        ∀ G : OracleFn n N, AgreesOutside P' G₁ G → tree.eval G = z
  | 0, output z, G₀, P, hP =>
    ⟨P, G₀, z, Subset.rfl, by simpa using hP, fun _ _ => rfl, fun _ _ => rfl⟩
  | t + 1, query φ hφ onTrue onFalse, G₀, P, hP => by
    classical
    by_cases hex : ∃ G : OracleFn n N, AgreesOutside P G₀ G ∧ φ G = true
    · obtain ⟨G, hGout, hGtrue⟩ := hex
      obtain ⟨W, hWcard, hWlock⟩ := hφ G hGtrue
      let Pnext : Finset (BitString n) := P \ W
      let Gnext : OracleFn n N := fun u => if u ∈ W then G u else G₀ u
      have hPnext_card : t * w + 1 ≤ Pnext.card := by
        have hs : P.card - W.card ≤ (P \ W).card := le_card_sdiff W P
        have hstep : (t + 1) * w = t * w + w := Nat.succ_mul t w
        dsimp only [Pnext]
        omega
      obtain ⟨P', G₁, z, hP'sub, hP'1, hG₁out, heval⟩ :=
        exists_locked_eval onTrue Gnext Pnext hPnext_card
      refine ⟨P', G₁, z, hP'sub.trans sdiff_subset, hP'1, ?_, fun G' hG' => ?_⟩
      · intro u huNotP
        have huNotPnext : u ∉ Pnext := fun h => huNotP (sdiff_subset h)
        rw [hG₁out u huNotPnext]
        dsimp only [Gnext]
        by_cases huW : u ∈ W
        · simp only [huW, ↓reduceIte]
          exact hGout u huNotP
        · simp only [huW, ↓reduceIte]
      · have hφG' : φ G' = true := by
          refine hWlock G' fun u huW => ?_
          have huNotPnext : u ∉ Pnext := fun h => (mem_sdiff.mp h).2 huW
          have huNotP' : u ∉ P' := fun h => huNotPnext (hP'sub h)
          rw [hG' u huNotP', hG₁out u huNotPnext]
          simp [Gnext, huW]
        simp only [eval, hφG', ↓reduceIte]
        exact heval G' hG'
    · push Not at hex
      have hP_le : t * w + 1 ≤ P.card := by
        have hstep : (t + 1) * w = t * w + w := Nat.succ_mul t w
        omega
      obtain ⟨P', G₁, z, hP'sub, hP'1, hG₁out, heval⟩ :=
        exists_locked_eval onFalse G₀ P hP_le
      refine ⟨P', G₁, z, hP'sub, hP'1, hG₁out, fun G' hG' => ?_⟩
      have hG'out : AgreesOutside P G₀ G' := fun u huNotP => by
        have huNotP' : u ∉ P' := fun h => huNotP (hP'sub h)
        rw [hG' u huNotP', hG₁out u huNotP]
      have hφG' : φ G' = false := Bool.eq_false_iff.mpr (hex G' hG'out)
      simp only [eval, hφG', Bool.false_eq_true, ↓reduceIte]
      exact heval G' hG'

end NPOracleTree

end Cslib.Complexity.RangeAvoidance
