/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.LastQuantifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Dynamic consistency of conditional temporal networks is `PSPACE`-hard

To decide whether a conditional temporal network has a viable dynamic strategy is `PSPACE`-hard
[CairoRizzi2016, Theorem 1][CairoRizzi2016], if an observation can only be used later
(`dynamicallyConsistentStrict_pspaceHard`), and also if it can be used at the same time
(`dynamicallyConsistent_pspaceHard`). One reduction proves both.

## Proof

The reduction is that of the source, from true formulas `∃ x₀ ∀ y₀ ⋯ ∃ xₙ₋₁ ∀ yₙ₋₁ ψ` with `ψ` in
conjunctive normal form (`TQBFCNF`). The truth values are chosen by the environment, so the strategy
cannot set `xᵢ`. But it can ask for a value, and if it gets the other one, then all that is left
becomes easy.

Round `i` has the time-points `Aᵢ`, `Bᵢ`, `Dᵢ` and the observations `Xᵢ` and `Yᵢ` of `xᵢ` and `yᵢ`,
and `Cᵢ⁰` and `Cᵢ¹` of two more propositions. It is *activated* if `Bᵢ ≤ Aᵢ + i`. Then:

* `Dᵢ` has to be early if both propositions of `Cᵢ⁰` and `Cᵢ¹` are true, and late if both are false.
  So one of `Cᵢ⁰` and `Cᵢ¹` has to be observed early. This asks for the value of `xᵢ`.
* `Xᵢ` and `Yᵢ` are later than that, so the environment knows what was asked for.
* If `xᵢ` has the value that was asked for, then the next round is activated too.

After the last round, a clause that is false asks for `Bₙ ≥ Aₙ + n + 1`, so no round `n` can be
activated.

If there is a strategy, then in every activated round the existential player can choose the value
that the strategy asks for, and wins. If the existential player wins, then the strategy asks for the
values of that player's moves. Once it gets another value, it executes all other `Bⱼ`, `Cⱼ` and `Dⱼ`
at a late time.

## Relation to the source

* The source has formulas with three literals in a clause and different variables. Here clauses have
  any length, a variable can be quantified more than once, and a formula that is not closed is
  mapped to a network without a schedule.
* The source has real times. Here they lie in any linearly ordered commutative ring.
* Its Theorem 1 is for the strict definition. That the same reduction works if an observation can be
  used at the same time is not in the source.
* In the proof of Lemma 3 (arXiv version) the source takes both propositions to be true if
  `Dᵢ ≥ Bᵢ + 1`, and claims that this violates `Dᵢ ≤ Bᵢ + 1`. It does not if `Dᵢ = Bᵢ + 1`. The
  lemma still holds: here they are true if `Dᵢ > Bᵢ + 1`, and for `Dᵢ = Bᵢ + 1` both are false,
  which violates `Dᵢ ≥ Aᵢ + n + 2`.
* The source finds a scenario against a winning strategy of the universal player. Here an induction
  on the rounds gives the moves of the existential player, without strategies as functions.
* The source notes that logarithmic space is enough for the reduction. Here it is in polynomial
  time. All bounds are at most `n + 4` in absolute value, so hardness does not depend on the binary
  encoding.

That the problem is in `PSPACE` for discrete bounds, such as integers, and real times
[CairoRizzi2016, Theorem 2][CairoRizzi2016] is not proved here.

## Main results

* `Cslib.Complexity.ConditionalNetwork.dynamicallyConsistentStrict_pspaceHard`,
  `Cslib.Complexity.ConditionalNetwork.dynamicallyConsistent_pspaceHard`: the problems are
  `PSPACE`-hard.

## References

* [M. Cairo and R. Rizzi, *Dynamic Controllability of Conditional Simple Temporal Networks Is
  PSPACE-complete*][CairoRizzi2016]
-/

namespace Cslib.Complexity.ConditionalNetwork

open Turing.MultiTapeTM Algorithms.TemporalNetworks Cslib.Logic.PL

attribute [local fun_prop] encConditionalConstraint_mk_polyTime enc_mk_polyTime

/-! ### The reduction -/

open TQBF (lastIdx lastIdx_lt)

/-- The constraints of round `i` of `n`. The propositions `2 * i`, `2 * i + 1`, `2 * n + 2 * i` and
`2 * n + 2 * i + 1` are `xᵢ`, `yᵢ` and those of `Cᵢ⁰` and `Cᵢ¹`, and each has the number of its
observation. The other time-points `Aᵢ`, `Bᵢ` and `Dᵢ` are `4 * n + 3 * i` and the two after it. -/
private def roundConstraints (n i : ℕ) : List ConditionalConstraint :=
  [⟨4 * n + 3 * i + 1, 4 * n + 3 * i + 2, 1,
      [(2 * n + 2 * i, true), (2 * n + 2 * i + 1, true)]⟩,
    ⟨4 * n + 3 * i + 2, 4 * n + 3 * i, -((n + 2 : ℕ) : ℤ),
      [(2 * n + 2 * i, false), (2 * n + 2 * i + 1, false)]⟩,
    ⟨2 * i, 4 * n + 3 * i, -((n + 2 : ℕ) : ℤ), []⟩,
    ⟨2 * i + 1, 2 * i, -((1 : ℕ) : ℤ), []⟩,
    ⟨4 * n + 3 * i + 3, 2 * i + 1, -((1 : ℕ) : ℤ), []⟩,
    ⟨2 * n + 2 * i, 4 * n + 3 * i + 4, ((n + 4 : ℕ) : ℤ), [(2 * i, false)]⟩,
    ⟨2 * n + 2 * i + 1, 4 * n + 3 * i + 4, ((n + 4 : ℕ) : ℤ), [(2 * i, true)]⟩]

/-- The constraint for a clause. -/
private def clauseConstraint (n : ℕ) (xs : List ℕ) (c : Clause ℕ) : ConditionalConstraint :=
  ⟨7 * n + 1, 7 * n, -((n + 1 : ℕ) : ℤ), c.map fun l => (lastIdx xs l.1, !l.2)⟩

/-- The network for the formula `ψ` with the quantified variables `xs`, in `n` rounds. -/
private def ofFormula (n : ℕ) (xs : List ℕ) (ψ : CNF ℕ) : ConditionalNetwork where
  zero := 4 * n
  observations := List.range (4 * n)
  others := (List.range (3 * n + 2)).map (4 * n + ·)
  constraints := ⟨4 * n, 4 * n + 1, ((0 : ℕ) : ℤ), []⟩ ::
    ((List.range n).flatMap (roundConstraints n) ++ ψ.map (clauseConstraint n xs))

/-- A network without a schedule. -/
private def noNetwork : ConditionalNetwork := ⟨0, [], [], [⟨0, 0, -1, []⟩]⟩

/-- The reduction. -/
private def reduce (x : PrenexCNF) : ConditionalNetwork :=
  if x.matrix.all (fun c => c.all fun l => decide (l.1 ∈ QBF.roundVars x.rounds)) then
    ofFormula x.rounds.length (QBF.roundVars x.rounds) x.matrix
  else noNetwork

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem poly_round {n i : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => roundConstraints (n x) (i x)) encIn
      (encList encConditionalConstraint) := by
  unfold roundConstraints
  fun_prop

attribute [local fun_prop] poly_round

private theorem poly_clause {n : γ → ℕ} {xs : γ → List ℕ} {c : γ → Clause ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList (encProd encNat encBool))) :
    ComputableInPolyTime (fun x => clauseConstraint (n x) (xs x) (c x)) encIn
      encConditionalConstraint := by
  have hl : ComputableInPolyTime (fun p : γ × Literal ℕ => lastIdx (xs p.1) p.2.1)
      (encProd encIn (encProd encNat encBool)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (TQBF.computableInPolyTime_lastIdx
      (by fun_prop) (by fun_prop))
  unfold clauseConstraint
  fun_prop

attribute [local fun_prop] poly_clause

private theorem poly_formula {n : γ → ℕ} {xs : γ → List ℕ} {ψ : γ → CNF ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hψ : ComputableInPolyTime ψ encIn encCNF) :
    ComputableInPolyTime (fun x => ofFormula (n x) (xs x) (ψ x)) encIn enc := by
  have h : ComputableInPolyTime (fun x => (List.range (4 * n x)).map fun i => i) encIn
      (encList encNat) := by
    fun_prop
  simp only [List.map_id'] at h
  unfold ofFormula
  fun_prop

attribute [local fun_prop] poly_formula

private theorem computableInPolyTime_reduce :
    ComputableInPolyTime reduce encPrenexCNF enc := by
  have h : ComputableInPolyTime (fun _ : PrenexCNF => noNetwork) encPrenexCNF enc := .const _
  unfold reduce QBF.roundVars
  simp only [List.decide_mem_eq_any]
  fun_prop

end PolyTime

/-! ### From times to the formula -/

/-- The constraints of round `i`, for the times `t` in the scenario `s`. -/
private structure RoundLe {K : Type*} [CommRing K] [LinearOrder K] (n i : ℕ) (s : ℕ → Bool)
    (t : ℕ → K) : Prop where
  late : s (2 * n + 2 * i) = true → s (2 * n + 2 * i + 1) = true →
    t (4 * n + 3 * i + 2) ≤ t (4 * n + 3 * i + 1) + 1
  early : s (2 * n + 2 * i) = false → s (2 * n + 2 * i + 1) = false →
    t (4 * n + 3 * i) + (n + 2) ≤ t (4 * n + 3 * i + 2)
  ex : t (4 * n + 3 * i) + (n + 2) ≤ t (2 * i)
  all : t (2 * i) + 1 ≤ t (2 * i + 1)
  next : t (2 * i + 1) + 1 ≤ t (4 * n + 3 * i + 3)
  copy_false : s (2 * i) = false → t (4 * n + 3 * i + 4) ≤ t (2 * n + 2 * i) + (n + 4)
  copy_true : s (2 * i) = true → t (4 * n + 3 * i + 4) ≤ t (2 * n + 2 * i + 1) + (n + 4)

section Rounds

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
  {t : (ℕ → Bool) → ℕ → K}

/-- The values of the variables of the first `i` rounds. -/
private def prefixOf (i : ℕ) (s : ℕ → Bool) : List Bool := (List.range (2 * i)).map s

private theorem prefixOf_succ (i : ℕ) (s : ℕ → Bool) :
    prefixOf (i + 1) s = prefixOf i s ++ [s (2 * i), s (2 * i + 1)] := by
  simp [prefixOf, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, List.range_succ]

private theorem prefixOf_congr {i : ℕ} {s s' : ℕ → Bool} (h : ∀ j < 2 * i, s' j = s j) :
    prefixOf i s' = prefixOf i s :=
  List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-- What is executed by `T` only depends on what is observed by `T`. -/
private def OnlyPast (n : ℕ) (t : (ℕ → Bool) → ℕ → K) : Prop :=
  ∀ s s' T, (∀ p < 4 * n, t s p ≤ T → s' p = s p) → ∀ x < 7 * n + 2, t s x ≤ T ∨ t s' x ≤ T →
    t s' x = t s x

/-- In an activated round one of the two choices is made early. -/
private theorem exists_choice (hc : OnlyPast n t) (hr : ∀ s, ∀ i < n, RoundLe n i s (t s)) {i : ℕ}
    (hi : i < n) {s : ℕ → Bool}
    (ha : t s (4 * n + 3 * i + 1) ≤ t s (4 * n + 3 * i) + i) :
    ∃ b : Bool, t s (2 * n + 2 * i + b.toNat) ≤ t s (4 * n + 3 * i + 1) + 1 := by
  by_contra! hlt
  have h0 := hlt false
  have h1 := hlt true
  simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at h0 h1
  have hin : (i : K) + 1 ≤ n := by exact_mod_cast hi
  -- both can be set to the same value `b` without any effect until then
  have key : ∀ b : Bool, ∃ s' : ℕ → Bool, s' (2 * n + 2 * i) = b ∧ s' (2 * n + 2 * i + 1) = b ∧
      ∀ x < 7 * n + 2, t s x ≤ t s (4 * n + 3 * i + 1) + 1 ∨ t s' x ≤ t s (4 * n + 3 * i + 1) + 1 →
        t s' x = t s x := fun b =>
    ⟨fun p => if p = 2 * n + 2 * i ∨ p = 2 * n + 2 * i + 1 then b else s p, by simp, by simp,
      hc s _ _ fun p _ hp => ite_eq_right (by
        rintro (rfl | rfl) <;> exact absurd hp (not_le.mpr ‹_›))⟩
  obtain ⟨s₁, h₁, h₁', e₁⟩ := key true
  obtain ⟨s₀, h₀, h₀', e₀⟩ := key false
  have hb := e₁ (4 * n + 3 * i + 1) (by omega) (.inl (by linarith))
  have hD := (hr s₁ i hi).late h₁ h₁'
  rw [hb] at hD
  have hD₁ := e₁ _ (by omega) (.inr hD)
  rw [hD₁] at hD
  have hD₀ := e₀ _ (by omega) (.inl hD)
  have hA := (hr s₀ i hi).early h₀ h₀'
  rw [hD₀] at hA
  have hA₀ := e₀ (4 * n + 3 * i) (by omega) (.inr (by linarith [Nat.cast_nonneg (α := K) n]))
  linarith

/-- If round `i` is activated, then the existential player wins from there. -/
private theorem alternation_of_le {W : List Bool → Prop} (hc : OnlyPast n t)
    (hr : ∀ s, ∀ i < n, RoundLe n i s (t s))
    (hW : ∀ s, t s (7 * n + 1) ≤ t s (7 * n) + n → W (prefixOf n s)) (k : ℕ) :
    ∀ i, i + k = n → ∀ s, t s (4 * n + 3 * i + 1) ≤ t s (4 * n + 3 * i) + i →
      Alternation true (List.replicate (2 * k) 1) fun v => W (prefixOf i s ++ v) := by
  induction k with
  | zero =>
    rintro i rfl s ha
    simpa using hW s (by convert ha using 2 <;> [skip; congr 1] <;> ring)
  | succ k ih =>
    intro i hi s ha
    obtain ⟨b, hb⟩ := exists_choice hc hr (by omega) ha
    rw [alternation_replicate_succ]
    refine ⟨b, fun y => ?_⟩
    have hn := hr s i (by omega)
    have hin : (i : K) + 1 ≤ n := by exact_mod_cast show i + 1 ≤ n by omega
    let s' : ℕ → Bool := fun p => if p = 2 * i then b else if p = 2 * i + 1 then y else s p
    have hx : s' (2 * i) = b := by simp [s']
    have hy : s' (2 * i + 1) = y := by simp [s']
    have e := hc s s' (t s (4 * n + 3 * i + 1) + 1) fun p _ hp => by
      have h1 := hn.ex
      have h2 := hn.all
      simp only [s']
      rw [ite_eq_right (by rintro rfl; linarith), ite_eq_right (by rintro rfl; linarith)]
    have hn' := hr s' i (by omega)
    have hB := e (4 * n + 3 * i + 1) (by omega) (.inl (by linarith))
    have hC := e (2 * n + 2 * i + b.toNat) (by have := b.toNat_lt; omega) (.inl hb)
    have hA : t s (4 * n + 3 * i + 1) ≤ t s' (4 * n + 3 * i) + i := by
      by_cases h : t s' (4 * n + 3 * i) ≤ t s (4 * n + 3 * i + 1) + 1
      · rwa [e _ (by omega) (.inr h)]
      · linarith [Nat.cast_nonneg (α := K) i]
    have hcopy : t s' (4 * n + 3 * i + 4) ≤ t s' (2 * n + 2 * i + b.toNat) + (n + 4) := by
      cases b
      · exact hn'.copy_false hx
      · exact hn'.copy_true hx
    have := ih (i + 1) (by omega) s' (by
      have h1 := hn'.ex
      have h2 := hn'.all
      have h3 := hn'.next
      rw [show 4 * n + 3 * (i + 1) + 1 = 4 * n + 3 * i + 4 by ring,
        show 4 * n + 3 * (i + 1) = 4 * n + 3 * i + 3 by ring]
      push_cast
      linarith)
    rw [prefixOf_succ, hx, hy, prefixOf_congr (s := s) fun j hj => by
      simp only [s']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]] at this
    simpa using this

end Rounds

/-! ### The strategy -/

section Strategy

open Classical in
/-- A winning move after the moves `z`, if there is one. -/
private noncomputable def move (n : ℕ) (W : List Bool → Prop) (z : List Bool) : Bool :=
  decide (∀ y, Alternation true (List.replicate (2 * n - (z.length + 2)) 1) fun v =>
    W (z ++ true :: y :: v))

private theorem move_spec {n : ℕ} {W : List Bool → Prop} {z : List Bool} {k : ℕ}
    (hz : z.length + 2 * (k + 1) = 2 * n)
    (h : Alternation true (List.replicate (2 * (k + 1)) 1) fun v => W (z ++ v)) (y : Bool) :
    Alternation true (List.replicate (2 * k) 1) fun v => W (z ++ move n W z :: y :: v) := by
  rw [alternation_replicate_succ] at h
  obtain ⟨b, hb⟩ := h
  have hk : 2 * n - (z.length + 2) = 2 * k := by omega
  unfold move
  rw [hk]
  by_cases ht : ∀ y, Alternation true (List.replicate (2 * k) 1) fun v => W (z ++ true :: y :: v)
  · simp only [ht, implies_true, decide_true]
  · cases b
    · simpa only [ht, decide_false] using hb y
    · exact absurd hb ht

variable {n : ℕ} {W : List Bool → Prop}

/-- In the first `i` rounds, the variables `xⱼ` have the values that were asked for. -/
private def Active (n : ℕ) (W : List Bool → Prop) (s : ℕ → Bool) (i : ℕ) : Prop :=
  ∀ j < i, s (2 * j) = move n W (prefixOf j s)

private theorem active_congr {i : ℕ} {s s' : ℕ → Bool} (h : ∀ j < 2 * i, s' j = s j) :
    Active n W s' i ↔ Active n W s i :=
  forall₂_congr fun j hj => by
    rw [h _ (by omega), prefixOf_congr fun k hk => h k (by omega)]

private theorem Active.alternation (hW : Alternation true (List.replicate (2 * n) 1) W)
    {s : ℕ → Bool} :
    ∀ i k, i + k = n → Active n W s i →
      Alternation true (List.replicate (2 * k) 1) fun v => W (prefixOf i s ++ v)
  | 0, k, hk, _ => by simpa [prefixOf, show k = n by omega] using hW
  | i + 1, k, hk, ha => by
    have := move_spec (n := n) (by simp [prefixOf]; omega)
      (Active.alternation hW i (k + 1) (by omega) fun j hj => ha j (by omega)) (s (2 * i + 1))
    rw [← ha i (by omega)] at this
    simpa [prefixOf_succ] using this

open Classical in
/-- The times of the strategy: observations first, then the other time-points. -/
private noncomputable def times (n : ℕ) (W : List Bool → Prop) (s : ℕ → Bool) (x : ℕ) : ℕ :=
  let late := (n + 4) * (n + 1)
  if x < 2 * n then (n + 4) * (x / 2) + n + 2 + x % 2
  else if x < 4 * n then
    let i := (x - 2 * n) / 2
    if Active n W s i ∧ move n W (prefixOf i s) = decide (x % 2 = 1) then (n + 4) * i else late
  else
    let i := (x - 4 * n) / 3
    if (x - 4 * n) % 3 = 0 then (n + 4) * i
    else if (x - 4 * n) % 3 = 1 then if Active n W s i then (n + 4) * i else late
    else if Active n W s i ∧ s (2 * n + 2 * i + (move n W (prefixOf i s)).toNat) = true then
      (n + 4) * i + 1 else late

private theorem times_quant {s : ℕ → Bool} {i : ℕ} (hi : i < n) (b : Bool) :
    times n W s (2 * i + b.toNat) = (n + 4) * i + n + 2 + b.toNat := by
  have := b.toNat_lt
  rw [times, ite_eq_left (by omega), show (2 * i + b.toNat) / 2 = i by omega,
    show (2 * i + b.toNat) % 2 = b.toNat by omega]

open Classical in
private theorem times_choice {s : ℕ → Bool} {i : ℕ} (hi : i < n) (b : Bool) :
    times n W s (2 * n + 2 * i + b.toNat) =
      if Active n W s i ∧ move n W (prefixOf i s) = b then (n + 4) * i else (n + 4) * (n + 1) := by
  have := b.toNat_lt
  rw [times, ite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [show (2 * n + 2 * i + b.toNat - 2 * n) / 2 = i by omega,
    show (2 * n + 2 * i + b.toNat) % 2 = b.toNat by omega]
  cases b <;> simp

private theorem times_a {s : ℕ → Bool} (i : ℕ) : times n W s (4 * n + 3 * i) = (n + 4) * i := by
  rw [times, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

open Classical in
private theorem times_b {s : ℕ → Bool} (i : ℕ) : times n W s (4 * n + 3 * i + 1) =
    if Active n W s i then (n + 4) * i else (n + 4) * (n + 1) := by
  rw [times, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [show (4 * n + 3 * i + 1 - 4 * n) / 3 = i by omega,
    show (4 * n + 3 * i + 1 - 4 * n) % 3 = 1 by omega]
  simp

open Classical in
private theorem times_d {s : ℕ → Bool} (i : ℕ) : times n W s (4 * n + 3 * i + 2) =
    if Active n W s i ∧ s (2 * n + 2 * i + (move n W (prefixOf i s)).toNat) = true then
      (n + 4) * i + 1 else (n + 4) * (n + 1) := by
  rw [times, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [show (4 * n + 3 * i + 2 - 4 * n) / 3 = i by omega,
    show (4 * n + 3 * i + 2 - 4 * n) % 3 = 2 by omega]
  simp

/-- The time of `x` only depends on what is observed before. -/
private theorem times_congr {s s' : ℕ → Bool} {x : ℕ} (hx : x < 7 * n + 2)
    (h : ∀ p < 4 * n, times n W s p < times n W s x → s' p = s p) :
    times n W s' x = times n W s x := by
  -- quantified variables of earlier rounds
  have hq : ∀ i, i ≤ n → (n + 4) * i ≤ times n W s x → ∀ j < 2 * i, s' j = s j := by
    intro i hi hle j hj
    refine h j (by omega) (lt_of_lt_of_le ?_ hle)
    obtain ⟨k, b, rfl⟩ : ∃ k, ∃ b : Bool, j = 2 * k + b.toNat :=
      ⟨j / 2, decide (j % 2 = 1), by
        rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega⟩
    rw [times_quant (by omega)]
    have := b.toNat_lt
    have : (n + 4) * (k + 1) ≤ (n + 4) * i := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add] at this
    omega
  have hle : ∀ i, i ≤ n → (n + 4) * i ≤ (n + 4) * (n + 1) := fun i hi =>
    Nat.mul_le_mul_left _ (by omega)
  rcases lt_or_ge x (2 * n) with h1 | h1
  · simp only [times, h1, ite_true]
  rcases lt_or_ge x (4 * n) with h2 | h2
  · obtain ⟨i, b, rfl⟩ : ∃ i, ∃ b : Bool, x = 2 * n + 2 * i + b.toNat :=
      ⟨(x - 2 * n) / 2, decide (x % 2 = 1), by
        rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega⟩
    have hi : i < n := by omega
    have := hq i hi.le (by rw [times_choice hi]; split_ifs; exacts [le_rfl, hle i hi.le])
    rw [times_choice hi, times_choice hi, prefixOf_congr this, propext (active_congr this)]
  obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 3 ∧ x = 4 * n + 3 * i + r :=
    ⟨(x - 4 * n) / 3, (x - 4 * n) % 3, by omega, by omega⟩
  have hi : i ≤ n := by omega
  interval_cases r
  · rw [add_zero, times_a, times_a]
  · have := hq i hi (by rw [times_b]; split_ifs; exacts [le_rfl, hle i hi])
    rw [times_b, times_b, propext (active_congr this)]
  · have hi : i < n := by omega
    have := hq i hi.le (by rw [times_d]; split_ifs; exacts [Nat.le_succ _, hle i hi.le])
    by_cases ha : Active n W s i
    · have hc := h (2 * n + 2 * i + (move n W (prefixOf i s)).toNat)
        (by have := (move n W (prefixOf i s)).toNat_lt; omega) (by
          rw [times_choice hi, ite_eq_left ⟨ha, rfl⟩, times_d]
          have : (n + 4) * i < (n + 4) * (n + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          split_ifs <;> omega)
      rw [times_d, times_d, prefixOf_congr this, hc, propext (active_congr this)]
    · rw [times_d, times_d, propext (active_congr this)]
      simp only [ha, false_and]

end Strategy

/-! ### Constraints of the reduction -/

section Reduction

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ} {xs : List ℕ}
  {ψ : CNF ℕ}

/-- The formula, for the values of the quantified variables. -/
private def Holds (xs : List ℕ) (ψ : CNF ℕ) (z : List Bool) : Prop :=
  ψ.eval (fun x => z.getD (lastIdx xs x) false) = true

private theorem mem_points {x : ℕ} :
    x ∈ (ofFormula n xs ψ).zero :: ((ofFormula n xs ψ).observations ++ (ofFormula n xs ψ).others) ↔
      x < 7 * n + 2 := by
  simp only [ofFormula, List.mem_cons, List.mem_append, List.mem_range, List.mem_map]
  constructor
  · rintro (rfl | h | ⟨a, h, rfl⟩) <;> omega
  · intro h
    by_cases h4 : x < 4 * n
    · exact .inr (.inl h4)
    · exact .inr (.inr ⟨x - 4 * n, by omega, by omega⟩)

private theorem length_observations : (ofFormula n xs ψ).observations.length = 4 * n := by
  simp [ofFormula]

private theorem obs_val (p : Fin (ofFormula n xs ψ).observations.length) :
    ((ofFormula n xs ψ).obs p).val = p.val := by
  change (List.range (4 * n))[p.val]'_ = p.val
  exact List.getElem_range _

private theorem getD_prefixOf {s : ℕ → Bool} {j : ℕ} (hj : j < 2 * n) :
    (prefixOf n s).getD j false = s j := by
  simp [prefixOf, hj]

/-- A formula holds if and only if the labels of its clauses do not. -/
private theorem holds_iff (hxs : xs.length = 2 * n) (hψ : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs)
    {s : ℕ → Bool} : Holds xs ψ (prefixOf n s) ↔
      ∀ c ∈ ψ, ¬ ∀ p b, (p, b) ∈ (clauseConstraint n xs c).label → s p = b := by
  rw [Holds, CNF.eval_eq_true_iff]
  refine forall₂_congr fun c hc => ?_
  rw [Clause.eval_eq_true_iff]
  simp only [clauseConstraint, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨l, hl, he⟩ h
    have := h _ _ ⟨l, hl, rfl, rfl⟩
    rw [getD_prefixOf (hxs ▸ lastIdx_lt (List.ne_nil_of_mem (hψ c hc l hl))), this] at he
    simp at he
  · intro h
    by_contra! hne
    refine h ?_
    rintro _ _ ⟨l, hl, rfl, rfl⟩
    have := hne l hl
    rw [getD_prefixOf (hxs ▸ lastIdx_lt (List.ne_nil_of_mem (hψ c hc l hl)))] at this
    exact Bool.eq_not_of_ne this

/-- The constraint `c` holds for the times `t` in the scenario `s`. -/
private def Meets (s : ℕ → Bool) (t : ℕ → K) (c : ConditionalConstraint) : Prop :=
  (∀ q ∈ c.label, s q.1 = q.2) → t c.target ≤ t c.source + c.bound

/-- The constraints are about time-points and propositions of the network. -/
private theorem valid_of_mem (hxs : xs.length = 2 * n) (hψ : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs)
    {c : ConditionalConstraint} (hc : c ∈ (ofFormula n xs ψ).constraints) :
    c.source < 7 * n + 2 ∧ c.target < 7 * n + 2 ∧ ∀ q ∈ c.label, q.1 < 4 * n := by
  simp only [ofFormula, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_map] at hc
  rcases hc with rfl | ⟨i, hi, hc⟩ | ⟨c, hc, rfl⟩
  · simp; omega
  · simp only [roundConstraints, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  · refine ⟨by simp [clauseConstraint], by simp only [clauseConstraint]; omega, ?_⟩
    simp only [clauseConstraint, List.mem_map]
    rintro _ ⟨l, hl, rfl⟩
    have := lastIdx_lt (x := l.1) (List.ne_nil_of_mem (hψ c hc l hl))
    simp only
    omega

/-- The constraints of the network, as inequalities. -/
private theorem meets_ofFormula_iff (hxs : xs.length = 2 * n) (hψ : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs)
    {s : ℕ → Bool} {t : ℕ → K} :
    (∀ x y l, CSTN.Sat (fun p : Fin (ofFormula n xs ψ).observations.length => s p) l →
      (t y.val : WithTop K) ≤ t x.val + (ofFormula n xs ψ).con K x y l) ↔
    t (4 * n + 1) ≤ t (4 * n) ∧ (∀ i < n, RoundLe n i s t) ∧
      (t (7 * n) + (n + 1) ≤ t (7 * n + 1) ∨ Holds xs ψ (prefixOf n s)) := by
  have h : (∀ x y l, CSTN.Sat (fun p : Fin (ofFormula n xs ψ).observations.length => s p) l →
      (t y.val : WithTop K) ≤ t x.val + (ofFormula n xs ψ).con K x y l) ↔
      ∀ c ∈ (ofFormula n xs ψ).constraints, Meets s t c := by
    refine (meets_iff (t := fun x => t x.val)).trans (forall₂_congr fun c hc => ?_)
    obtain ⟨h₁, h₂, h₃⟩ := valid_of_mem hxs hψ hc
    exact ⟨fun h hs => h ⟨_, mem_points.mpr h₁⟩ ⟨_, mem_points.mpr h₂⟩ rfl rfl
      fun p b hb => hs _ hb, fun h x y hx hy hs => hx ▸ hy ▸ h fun q hq =>
        hs ⟨q.1, length_observations ▸ h₃ q hq⟩ q.2 hq⟩
  have hround : ∀ i, (∀ c ∈ roundConstraints n i, Meets s t c) ↔ RoundLe n i s t := fun i => by
    simp only [roundConstraints, List.forall_mem_cons, Meets, List.not_mem_nil, false_implies,
      implies_true, and_true, true_implies]
    push_cast
    refine ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => ⟨fun a b => h₁ ⟨a, b⟩, fun a b => ?_, ?_, ?_, ?_,
      h₆, h₇⟩, fun h => ⟨fun a => h.late a.1 a.2, fun a => ?_, ?_, ?_, ?_, h.copy_false,
      h.copy_true⟩⟩
    · linarith [h₂ ⟨a, b⟩]
    · linarith
    · linarith
    · linarith
    · linarith [h.early a.1 a.2]
    · linarith [h.ex]
    · linarith [h.all]
    · linarith [h.next]
  have hclause : (∀ c ∈ ψ, Meets s t (clauseConstraint n xs c)) ↔
      (t (7 * n) + (n + 1) ≤ t (7 * n + 1) ∨ Holds xs ψ (prefixOf n s)) := by
    have hb : t (7 * n) ≤ t (7 * n + 1) + ((-((n + 1 : ℕ) : ℤ) : ℤ) : K) ↔
        t (7 * n) + (n + 1) ≤ t (7 * n + 1) := by
      push_cast
      constructor <;> intro h <;> linarith
    rw [holds_iff hxs hψ]
    constructor
    · intro h
      by_contra! hne
      obtain ⟨hlt, c, hc, hs⟩ := hne
      exact absurd (hb.mp (h c hc fun q hq => hs _ _ hq)) (not_le.mpr hlt)
    · rintro (h | h) c hc hs
      · exact hb.mpr h
      · exact absurd (fun p b hq => hs (p, b) hq) (h c hc)
  rw [h, ofFormula, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_map, hclause]
  simp only [hround, List.mem_range]
  simp [Meets]

end Reduction

/-! ### From a strategy to the formula -/

section Reverse

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ} {xs : List ℕ}
  {ψ : CNF ℕ}

/-- What is executed by `T` only depends on what is observed by `T`. Both definitions of a dynamic
strategy imply this. -/
private def UsesPast (N : ConditionalNetwork)
    (σ : (Fin N.observations.length → Bool) → N.Point → K) : Prop :=
  ∀ s s' T, (∀ p, σ s (N.obs p) ≤ T → s' p = s p) → ∀ x, σ s x ≤ T ∨ σ s' x ≤ T → σ s' x = σ s x

private theorem alternation_of_strategy (hxs : xs.length = 2 * n)
    (hψ : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs)
    {σ : (Fin (ofFormula n xs ψ).observations.length → Bool) → (ofFormula n xs ψ).Point → K}
    (hσ : UsesPast _ σ) (hv : ∀ s x y l, CSTN.Sat s l →
      (σ s y : WithTop K) ≤ σ s x + (ofFormula n xs ψ).con K x y l) :
    Alternation true (List.replicate (2 * n) 1) (Holds xs ψ) := by
  classical
  let t : (ℕ → Bool) → ℕ → K := fun s x =>
    if hx : x < 7 * n + 2 then σ (fun p => s p) ⟨x, mem_points.mpr hx⟩ else 0
  have ht : ∀ s (x : (ofFormula n xs ψ).Point), t s x.val = σ (fun p => s p) x := fun s x =>
    dite_eq_left (mem_points.mp x.property)
  have hm : ∀ s, _ := fun s => (meets_ofFormula_iff (t := t s) hxs hψ).mp (by
    intro x y l hl
    rw [ht, ht]
    exact hv _ x y l hl)
  have hpast : OnlyPast n t := by
    intro s s' T h x hx hT
    have h1 := ht s ⟨x, mem_points.mpr hx⟩
    have h2 := ht s' ⟨x, mem_points.mpr hx⟩
    simp only at h1 h2
    rw [h1, h2] at hT ⊢
    refine hσ _ _ T (fun p hp => h p (length_observations ▸ p.isLt) ?_) _ hT
    rwa [← ht, obs_val] at hp
  have := alternation_of_le (W := Holds xs ψ) hpast (fun s => (hm s).2.1)
    (fun s hle => (hm s).2.2.resolve_left fun h => by linarith) n 0 (by omega) (fun _ => false)
    (by simpa using (hm fun _ => false).1)
  simpa [prefixOf] using this

omit [IsStrictOrderedRing K] in
/-- Without labels on the time-points, everything is executed. -/
private theorem isExecuted {N : ConditionalNetwork} (s : Fin N.observations.length → Bool)
    (x : N.Point) : (N.toLabeledCSTN K).IsExecuted s x := fun _ _ h => nomatch h

omit [IsStrictOrderedRing K] in
private theorem usesPast_of_strict {N : ConditionalNetwork}
    {σ : (Fin N.observations.length → Bool) → N.Point → K}
    (hσ : (N.toLabeledCSTN K).IsDynamic σ) : UsesPast N σ := by
  have key : ∀ s s' T, (∀ p, σ s (N.obs p) ≤ T → s' p = s p) → ∀ x, σ s x ≤ T →
      (N.toLabeledCSTN K).history σ (σ s x) s = (N.toLabeledCSTN K).history σ (σ s x) s' :=
    fun s s' T h x hx => hσ.history_eq s s' _ fun p _ hp => h p (hp.le.trans hx)
  intro s s' T h x hx
  rcases hx with hx | hx
  · exact (hσ s s' x (isExecuted s x) (key s s' T h x hx)).2
  · exact (hσ s' s x (isExecuted s' x) (hσ.history_eq s s' _ fun p _ hp =>
      h p (hp.le.trans hx)).symm).2.symm

omit [IsStrictOrderedRing K] in
private theorem usesPast_of_instantaneous {N : ConditionalNetwork} (hN : N.observations.Nodup)
    {σ : CSTN.Strategy N.Point (Fin N.observations.length) K}
    (hσ : (N.toCSTN K).IsDynamic σ) : UsesPast N σ.time := by
  have hinj : Function.Injective (N.toCSTN K).obs := fun p q h =>
    Fin.ext (hN.getElem_inj_iff.mp (congrArg Subtype.val h))
  intro s s' T h x hx
  have he := hσ.history_eq hinj (s := s) (s' := s') (t := T) (d := ⊤) fun p hp => h p hp.1
  rcases hx with hx | hx
  · exact hσ.time_eq hinj fun p hp => h p (hp.1.trans hx)
  · refine (hσ.time_eq hinj fun p hp => ?_).symm
    have : (p, s' p) ∈ (N.toCSTN K).history σ T ⊤ s' :=
      ⟨rfl, hp.1.trans hx, ENat.natCast_lt_top _⟩
    rw [← he] at this
    exact this.1.symm

end Reverse

/-! ### From the formula to a strategy -/

section Forward

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ} {xs : List ℕ}
  {ψ : CNF ℕ}

/-- The times of the strategy meet the constraints. -/
private theorem roundLe_times {W : List Bool → Prop} {s : ℕ → Bool} {i : ℕ} (hi : i < n) :
    RoundLe n i s fun x => (times n W s x : K) := by
  classical
  have hX := times_quant (W := W) (s := s) hi false
  have hY := times_quant (W := W) (s := s) hi true
  have hC := times_choice (W := W) (s := s) hi
  have hA := times_a (n := n) (W := W) (s := s)
  have hB := times_b (n := n) (W := W) (s := s)
  have hD := times_d (n := n) (W := W) (s := s) i
  simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at hX hY
  have hA' := hA (i + 1)
  have hB' := hB (i + 1)
  rw [show 4 * n + 3 * (i + 1) = 4 * n + 3 * i + 3 by ring, mul_add, mul_one] at hA'
  rw [show 4 * n + 3 * (i + 1) + 1 = 4 * n + 3 * i + 4 by ring] at hB'
  have hle : (n + 4) * i + (n + 4) ≤ (n + 4) * (n + 1) := by
    rw [← mul_add_one]
    exact Nat.mul_le_mul_left _ (by omega)
  -- the next activation, if `x` has the value that was asked for
  have hcopy : ∀ b : Bool, s (2 * i) = b → times n W s (4 * n + 3 * i + 4) ≤
      times n W s (2 * n + 2 * i + b.toNat) + (n + 4) := by
    intro b hb
    rw [hB', hC]
    by_cases ha : Active n W s i ∧ move n W (prefixOf i s) = b
    · have : Active n W s (i + 1) := fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact ha.1 j hj
        · rw [hb, ha.2]
      rw [ite_eq_left ha, ite_eq_left this, mul_add_one]
    · rw [ite_eq_right ha]
      split_ifs
      · rw [mul_add_one]; omega
      · omega
  constructor
  · intro h₀ h₁
    have hc : s (2 * n + 2 * i + (move n W (prefixOf i s)).toNat) = true := by
      cases move n W (prefixOf i s) <;> simpa
    have : times n W s (4 * n + 3 * i + 2) ≤ times n W s (4 * n + 3 * i + 1) + 1 := by
      rw [hD, hB]
      simp only [hc, and_true]
      split_ifs <;> omega
    exact_mod_cast this
  · intro h₀ h₁
    have hc : ¬ s (2 * n + 2 * i + (move n W (prefixOf i s)).toNat) = true := by
      cases move n W (prefixOf i s) <;> simpa
    have : times n W s (4 * n + 3 * i) + (n + 2) ≤ times n W s (4 * n + 3 * i + 2) := by
      rw [hD, hA, ite_eq_right (fun h => hc h.2)]
      omega
    exact_mod_cast this
  · have : times n W s (4 * n + 3 * i) + (n + 2) ≤ times n W s (2 * i) := by
      rw [hA]
      omega
    exact_mod_cast this
  · have : times n W s (2 * i) + 1 ≤ times n W s (2 * i + 1) := by omega
    exact_mod_cast this
  · have : times n W s (2 * i + 1) + 1 ≤ times n W s (4 * n + 3 * i + 3) := by omega
    exact_mod_cast this
  · intro h
    exact_mod_cast hcopy false h
  · intro h
    exact_mod_cast hcopy true h

/-- Every time is at most the late one. -/
private theorem times_le {W : List Bool → Prop} {s : ℕ → Bool} {x : ℕ} (hx : x < 7 * n + 2) :
    times n W s x ≤ (n + 4) * (n + 1) := by
  classical
  have hle : ∀ i, i < n → (n + 4) * i + (n + 4) ≤ (n + 4) * (n + 1) := fun i hi => by
    rw [← mul_add_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have hle' : ∀ i, i ≤ n → (n + 4) * i ≤ (n + 4) * (n + 1) := fun i hi =>
    Nat.mul_le_mul_left _ (by omega)
  unfold times
  simp only
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇
  · have := hle (x / 2) (by omega)
    omega
  · exact hle' _ (by omega)
  · exact le_rfl
  · exact hle' _ (by omega)
  · exact hle' _ (by omega)
  · exact le_rfl
  · have := hle ((x - 4 * n) / 3) (by omega)
    omega
  · exact le_rfl

/-- A scenario of the network, for all numbers. -/
private def extend {m : ℕ} (s : Fin m → Bool) (p : ℕ) : Bool :=
  if hp : p < m then s ⟨p, hp⟩ else false

private theorem extend_val {m : ℕ} (s : Fin m → Bool) (p : Fin m) : extend s p = s p :=
  dite_eq_left p.isLt

/-- The strategy, for the scenarios of the network. -/
private noncomputable def strategy (n : ℕ) (xs : List ℕ) (ψ : CNF ℕ)
    (s : Fin (ofFormula n xs ψ).observations.length → Bool) (x : (ofFormula n xs ψ).Point) : ℕ :=
  times n (Holds xs ψ) (extend s) x.val

private theorem strategy_zero (s : Fin (ofFormula n xs ψ).observations.length → Bool) :
    strategy n xs ψ s ⟨(ofFormula n xs ψ).zero, List.mem_cons_self⟩ = 0 :=
  (times_a (n := n) (W := Holds xs ψ) (s := extend s) 0).trans (mul_zero _)

private theorem strategy_meets (hxs : xs.length = 2 * n) (hψ : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs)
    (h : Alternation true (List.replicate (2 * n) 1) (Holds xs ψ))
    (s : Fin (ofFormula n xs ψ).observations.length → Bool) (x y l) (hl : CSTN.Sat s l) :
    (((strategy n xs ψ s y : ℕ) : K) : WithTop K) ≤
      ((strategy n xs ψ s x : ℕ) : K) + (ofFormula n xs ψ).con K x y l := by
  classical
  set s' := extend s
  refine (meets_ofFormula_iff (s := s') (t := fun x => (times n (Holds xs ψ) s' x : K)) hxs
    hψ).mpr ⟨?_, fun i hi => roundLe_times hi, ?_⟩ x y l
    (by rwa [funext (extend_val s)])
  · have h1 := times_a (n := n) (W := Holds xs ψ) (s := s') 0
    have h2 := times_b (n := n) (W := Holds xs ψ) (s := s') 0
    rw [ite_eq_left (show Active n (Holds xs ψ) s' 0 from fun j hj => absurd hj (by omega))] at h2
    simp only [mul_zero, add_zero] at h1 h2
    simp [h1, h2]
  · by_cases ha : Active n (Holds xs ψ) s' n
    · right
      simpa using Active.alternation h n 0 (by omega) ha
    · left
      have h1 := times_a (n := n) (W := Holds xs ψ) (s := s') n
      have h2 := times_b (n := n) (W := Holds xs ψ) (s := s') n
      rw [ite_eq_right ha] at h2
      rw [show 4 * n + 3 * n = 7 * n by ring] at h1 h2
      have : times n (Holds xs ψ) s' (7 * n) + (n + 1) ≤ times n (Holds xs ψ) s' (7 * n + 1) := by
        rw [h1, h2, mul_add_one]
        omega
      exact_mod_cast this

/-- The time of `x` only depends on what is observed before. -/
private theorem strategy_congr {s s' : Fin (ofFormula n xs ψ).observations.length → Bool}
    {x : (ofFormula n xs ψ).Point}
    (h : ∀ p, strategy n xs ψ s ((ofFormula n xs ψ).obs p) < strategy n xs ψ s x → s' p = s p) :
    strategy n xs ψ s' x = strategy n xs ψ s x := by
  refine times_congr (mem_points.mp x.property) fun p hp hlt => ?_
  let q : Fin (ofFormula n xs ψ).observations.length := ⟨p, length_observations ▸ hp⟩
  refine (extend_val s' q).trans ((h q ?_).trans (extend_val s q).symm)
  unfold strategy
  rwa [obs_val]

/-- A strategy in which times only depend on what is observed earlier is dynamic for both
definitions. -/
private theorem isDynamic_of_congr {N : ConditionalNetwork}
    {τ : (Fin N.observations.length → Bool) → N.Point → ℕ}
    (hτ : ∀ s s' x, (∀ p, τ s (N.obs p) < τ s x → s' p = s p) → τ s' x = τ s x) :
    (N.toLabeledCSTN K).IsDynamic (fun s x => (τ s x : K)) ∧
      (N.toCSTN K).IsDynamic ⟨fun s x => (τ s x : K),
        fun s p => τ s (N.obs p) * N.observations.length + p⟩ := by
  have hlt : ∀ s p q, τ s (N.obs p) < τ s (N.obs q) →
      τ s (N.obs p) * N.observations.length + p < τ s (N.obs q) * N.observations.length + q := by
    intro s p q h
    have := Nat.mul_le_mul_right N.observations.length (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega
  refine ⟨fun s₁ s₂ x _ he => ⟨isExecuted _ _, ?_⟩, ⟨fun s p q h => ?_, fun s p q h =>
    hlt s p q (Nat.cast_lt.mp h), fun s₁ s₂ x he => ?_⟩⟩
  · refine congrArg Nat.cast (hτ s₁ s₂ x fun p hp => ?_)
    exact ((Set.ext_iff.mp he (p, s₁ p)).mp ⟨rfl, isExecuted _ _, Nat.cast_lt.mpr hp⟩).1.symm
  · have := congrArg (· % N.observations.length) h
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.isLt, Nat.mod_eq_of_lt q.isLt,
      Fin.ext_iff] using this
  · set σ : CSTN.Strategy N.Point (Fin N.observations.length) K := ⟨fun s x => (τ s x : K),
      fun s p => τ s (N.obs p) * N.observations.length + p⟩
    have hx : τ s₂ x = τ s₁ x := hτ s₁ s₂ x fun p hp => by
      have hpos : (σ.order s₁ p : ℕ∞) < (N.toCSTN K).pos σ s₁ x :=
        (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mp <| le_iInf₂ fun q hq => by
          subst hq
          exact_mod_cast hlt s₁ p q hp
      exact ((Set.ext_iff.mp he (p, s₁ p)).mp ⟨rfl, Nat.cast_le.mpr hp.le, hpos⟩).1.symm
    refine ⟨congrArg Nat.cast hx, iInf_congr fun q => iInf_congr fun hq => ?_⟩
    subst hq
    change ((τ s₂ (N.obs q) * _ + _ : ℕ) : ℕ∞) = ((τ s₁ (N.obs q) * _ + _ : ℕ) : ℕ∞)
    rw [show τ s₂ (N.obs q) = τ s₁ (N.obs q) from hx]

end Forward

/-! ### Hardness -/

section Main

variable (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem ofFormula_mem_strict_iff {n : ℕ} {xs : List ℕ} {ψ : CNF ℕ}
    (hxs : xs.length = 2 * n) (hψ : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    ofFormula n xs ψ ∈ dynamicallyConsistentStrict K ↔
      Alternation true (List.replicate (2 * n) 1) (Holds xs ψ) := by
  have hN : (ofFormula n xs ψ).observations.Nodup := List.nodup_range
  constructor
  · rintro ⟨_, σ, hv, hσ⟩
    exact alternation_of_strategy hxs hψ (usesPast_of_strict hσ) fun s x y l hl =>
      hv s x y l hl (isExecuted s x) (isExecuted s y)
  · intro h
    exact ⟨hN, _, fun s x y l hl _ _ => strategy_meets hxs hψ h s x y l hl,
      (isDynamic_of_congr fun _ _ _ => strategy_congr).1⟩

private theorem ofFormula_mem_iff {n : ℕ} {xs : List ℕ} {ψ : CNF ℕ} (hxs : xs.length = 2 * n)
    (hψ : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    ofFormula n xs ψ ∈ dynamicallyConsistent K ↔
      Alternation true (List.replicate (2 * n) 1) (Holds xs ψ) := by
  have hN : (ofFormula n xs ψ).observations.Nodup := List.nodup_range
  constructor
  · rintro ⟨_, _, σ, hv, hσ⟩
    exact alternation_of_strategy hxs hψ (usesPast_of_instantaneous hN hσ) hv.meets
  · intro h
    refine ⟨hN, ((n + 4) * (n + 1) : ℕ), _, ⟨fun s => ?_, fun s x => Nat.cast_nonneg _,
      fun s x => Nat.cast_le.mpr (times_le (mem_points.mp x.property)), strategy_meets hxs hψ h⟩,
      (isDynamic_of_congr fun _ _ _ => strategy_congr).2⟩
    exact (congrArg Nat.cast (strategy_zero s)).trans Nat.cast_zero

private theorem noNetwork_notMem :
    noNetwork ∉ dynamicallyConsistentStrict K ∧ noNetwork ∉ dynamicallyConsistent K := by
  have key : ∀ t : noNetwork.Point → K, ¬ ∀ x y l, CSTN.Sat (fun _ => false) l →
      (t y : WithTop K) ≤ t x + noNetwork.con K x y l := fun t h => by
    have := meets_iff.mp h ⟨0, 0, -1, []⟩ (by simp [noNetwork]) ⟨0, by simp [noNetwork]⟩
      ⟨0, by simp [noNetwork]⟩ rfl rfl (by simp)
    push_cast at this
    linarith
  exact ⟨fun ⟨_, σ, hv, _⟩ => key _ fun x y l hl => hv _ x y l hl (isExecuted _ x) (isExecuted _ y),
    fun ⟨_, _, σ, hv, _⟩ => key _ (hv.meets _)⟩

private theorem reduce_mem_iff (x : PrenexCNF) :
    (reduce x ∈ dynamicallyConsistentStrict K ↔ x ∈ TQBFCNF) ∧
      (reduce x ∈ dynamicallyConsistent K ↔ x ∈ TQBFCNF) := by
  obtain ⟨ps, ψ⟩ := x
  rw [mk_mem_TQBFCNF_iff_alternation]
  dsimp only [reduce]
  split_ifs with hall
  all_goals simp only [List.all_eq_true, decide_eq_true_eq] at hall
  · rw [and_iff_right hall]
    exact ⟨ofFormula_mem_strict_iff K (QBF.length_roundVars ps) hall,
      ofFormula_mem_iff K (QBF.length_roundVars ps) hall⟩
  · exact ⟨iff_of_false (noNetwork_notMem K).1 fun h => hall h.1,
      iff_of_false (noNetwork_notMem K).2 fun h => hall h.1⟩

/-- **It is `PSPACE`-hard to decide whether a conditional network is dynamically consistent**, if an
observation can only be used later [CairoRizzi2016, Theorem 1][CairoRizzi2016]. -/
public theorem dynamicallyConsistentStrict_pspaceHard :
    PSPACEHard enc (dynamicallyConsistentStrict K) :=
  TQBFCNF_pspaceHard.trans
    ⟨reduce, computableInPolyTime_reduce, fun x => (reduce_mem_iff K x).1.symm⟩

/-- **It is also `PSPACE`-hard if an observation can be used at the same time.** -/
public theorem dynamicallyConsistent_pspaceHard : PSPACEHard enc (dynamicallyConsistent K) :=
  TQBFCNF_pspaceHard.trans
    ⟨reduce, computableInPolyTime_reduce, fun x => (reduce_mem_iff K x).2.symm⟩

end Main

end Cslib.Complexity.ConditionalNetwork
