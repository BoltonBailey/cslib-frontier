/-
Copyright (c) 2026 Sparsa Roychowdhury. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sparsa Roychowdhury
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Timed.Basic
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Logic.Relation
import CslibFrontier.Tactic.LinarithCast

/-! # Alur–Dill clock regions and time-abstract bisimulation

This module formalizes Alur–Dill clock-region equivalence (`RegionEquiv`) and time-abstract
bisimulation for diagonal-free timed safety automata with natural-number clock ceilings
`M : Clock → ℕ` and arbitrary continuously-checked location invariants, extending the
invariant-free clock-region equivalence of [AlurDill1994] (Definition 4.3, Section 4) to timed
safety automata following [Alur1999] (Section 3).

Two clock valuations `v` and `w` are region-equivalent (`RegionEquiv M v w`) when:
1. For every clock `c`, either both exceed `M c` or both are at most `M c` with the same integer
   part `⌊(v c : ℝ)⌋₊ = ⌊(w c : ℝ)⌋₊`.
2. For every active clock (`v c ≤ M c`), `v c` is an integer iff `w c` is an integer.
3. For every pair of active clocks `c₁, c₂`, their fractional parts have the same weak order
   `Int.fract (v c₁ : ℝ) ≤ Int.fract (v c₂ : ℝ) ↔ Int.fract (w c₁ : ℝ) ≤ Int.fract (w c₂ : ℝ)`.

We pair `RegionEquiv` with a computable finite representation `RegionState M` (recording the
capped integer part, zero-fraction flag, and fractional preorder matrix), prove
`RegionState.ofVal M v = RegionState.ofVal M w ↔ RegionEquiv M v w`, and define computable
constraint evaluation (`RegionState.satConstraint`), clock reset (`RegionState.reset`), and
immediate time successor (`RegionState.timeSucc`).

## Main definitions

- `RegionEquiv`: the Alur–Dill clock-region equivalence relation.
- `ConfigRegionEquiv`: location-preserving region equivalence on configurations.
- `RegionState`: computable finite representation of clock regions, with `Fintype` and
  `DecidableEq` instances.
- `RegionState.ofVal`, `RegionState.zero`, `RegionState.satConstraint`, `RegionState.reset`,
  `RegionState.timeSucc`: mapping from valuations and computable region operations.

## Main results

- `RegionEquiv.equivalence`: `RegionEquiv M` is an equivalence relation.
- `RegionEquiv.sat_iff`: region-equivalent valuations satisfy the same `M`-bounded constraints.
- `RegionEquiv.reset`: region equivalence is preserved by clock resets.
- `RegionState.ofVal_eq_iff`: `RegionState.ofVal M` is a complete invariant for `RegionEquiv M`.
- `RegionState.exists_delay_timeSucc`: every region has a concrete delay realizing `timeSucc`
  whose intermediate valuations stay in the source or target region.
- `RegionState.delay_to_timeSucc_chain`: every invariant-preserving continuous delay decomposes
  into finitely many invariant-preserving `timeSucc` steps.
- `TimedAutomaton.configRegionEquiv_isBisimulation`: `ConfigRegionEquiv M` is a `Cslib.LTS`
  time-abstract bisimulation on `A.toAbstractLTS`.

## References

* [R. Alur and D. L. Dill, *A theory of timed automata*][AlurDill1994]
* [R. Alur, *Timed Automata*][Alur1999]
-/

public section

namespace Cslib.Automata

private theorem floor_add_fract (x : NNReal) :
    (⌊(x : ℝ)⌋₊ : ℝ) + Int.fract (x : ℝ) = (x : ℝ) := by
  rw [← Int.cast_natCast, Int.natCast_floor_eq_floor x.coe_nonneg, Int.floor_add_fract]

private theorem floor_le_of_le_natCast {x : NNReal} {k : ℕ} (h : x ≤ (k : NNReal)) :
    ⌊(x : ℝ)⌋₊ ≤ k := by
  simpa using Nat.floor_mono (NNReal.coe_le_coe.mpr h)

private theorem lt_natCast_iff_floor_lt (x : NNReal) (k : ℕ) :
    x < (k : NNReal) ↔ ⌊(x : ℝ)⌋₊ < k := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, Nat.floor_lt x.coe_nonneg]

private theorem natCast_le_iff_le_floor (x : NNReal) (k : ℕ) :
    (k : NNReal) ≤ x ↔ k ≤ ⌊(x : ℝ)⌋₊ := by
  rw [← NNReal.coe_le_coe, NNReal.coe_natCast, Nat.le_floor_iff x.coe_nonneg]

private theorem eq_natCast_iff (x : NNReal) (k : ℕ) :
    x = (k : NNReal) ↔ ⌊(x : ℝ)⌋₊ = k ∧ Int.fract (x : ℝ) = 0 :=
  ⟨fun h => by simp [h], fun ⟨hf, hz⟩ =>
    NNReal.coe_injective <| by simpa [hf, hz] using (floor_add_fract x).symm⟩

private theorem le_natCast_iff (x : NNReal) (k : ℕ) :
    x ≤ (k : NNReal) ↔ ⌊(x : ℝ)⌋₊ < k ∨ (⌊(x : ℝ)⌋₊ = k ∧ Int.fract (x : ℝ) = 0) := by
  rw [le_iff_lt_or_eq, lt_natCast_iff_floor_lt, eq_natCast_iff]

private theorem floor_add_of_fract_add_lt_one {x d : NNReal}
    (h : Int.fract (x : ℝ) + (d : ℝ) < 1) :
    ⌊((x + d : NNReal) : ℝ)⌋₊ = ⌊(x : ℝ)⌋₊ := by
  rw [Nat.floor_eq_iff (NNReal.coe_nonneg _), NNReal.coe_add]
  constructor <;> cast_linarith [floor_add_fract x, Int.fract_nonneg (x : ℝ), d.coe_nonneg]

private theorem fract_add_of_fract_add_lt_one {x d : NNReal}
    (h : Int.fract (x : ℝ) + (d : ℝ) < 1) :
    Int.fract ((x + d : NNReal) : ℝ) = Int.fract (x : ℝ) + (d : ℝ) := by
  have := floor_add_of_fract_add_lt_one h
  cast_linarith [floor_add_fract x, floor_add_fract (x + d), NNReal.coe_add x d]

/-- Alur–Dill clock-region equivalence with respect to clock ceilings `M : Clock → ℕ`,
following [AlurDill1994] (Definition 4.3). -/
structure RegionEquiv {Clock : Type*} (M : Clock → ℕ) (v w : Valuation Clock) : Prop where
  /-- Every clock either exceeds its ceiling in both valuations or lies at most its ceiling with
  the same integer part. -/
  int_eq : ∀ c,
    ((M c : NNReal) < v c ∧ (M c : NNReal) < w c) ∨
      (v c ≤ (M c : NNReal) ∧ w c ≤ (M c : NNReal) ∧ ⌊(v c : ℝ)⌋₊ = ⌊(w c : ℝ)⌋₊)
  /-- Active clocks agree on having zero fractional part. -/
  zero_iff : ∀ c, v c ≤ (M c : NNReal) →
    (Int.fract (v c : ℝ) = 0 ↔ Int.fract (w c : ℝ) = 0)
  /-- Pairs of active clocks agree on the weak ordering of their fractional parts. -/
  frac_le_iff : ∀ c₁ c₂, v c₁ ≤ (M c₁ : NNReal) → v c₂ ≤ (M c₂ : NNReal) →
    (Int.fract (v c₁ : ℝ) ≤ Int.fract (v c₂ : ℝ) ↔
      Int.fract (w c₁ : ℝ) ≤ Int.fract (w c₂ : ℝ))

theorem RegionEquiv.le_ceiling_iff {Clock : Type*} {M : Clock → ℕ}
    {v w : Valuation Clock} (h : RegionEquiv M v w) (c : Clock) :
    v c ≤ (M c : NNReal) ↔ w c ≤ (M c : NNReal) := by
  rcases h.int_eq c with ⟨hv, hw⟩ | ⟨hv, hw, _⟩
  · simp [not_le.mpr hv, not_le.mpr hw]
  · simp [hv, hw]

/-- Location-preserving region equivalence on timed automaton configurations. -/
@[expose] def ConfigRegionEquiv {Loc Clock : Type*} (M : Clock → ℕ)
    (c₁ c₂ : TimedAutomaton.Config Loc Clock) : Prop :=
  c₁.loc = c₂.loc ∧ RegionEquiv M c₁.val c₂.val

/-- Computable finite representation of an Alur–Dill clock region for ceiling `M : Clock → ℕ`.
For each clock `c`, `intPart c` stores `⌊v c⌋₊` (in `0 .. M c`) if `v c ≤ M c`, or `M c + 1`
if `v c > M c`. -/
@[ext]
structure RegionState {Clock : Type*} (M : Clock → ℕ) where
  /-- Capped integer part: `≤ M c` for active clocks, `M c + 1` when `v c > M c`. -/
  intPart : (c : Clock) → Fin (M c + 2)
  /-- Whether `c` is active and has zero fractional part. -/
  isZero : Clock → Bool
  /-- Weak ordering of fractional parts on active clocks (`false` if either clock exceeds `M`). -/
  fracLe : Clock → Clock → Bool

namespace RegionState

variable {Clock : Type*} {M : Clock → ℕ}

/-- Equivalence between `RegionState M` and its underlying product of finite-domain functions. -/
@[expose] def equivProd (M : Clock → ℕ) :
    RegionState M ≃ ((c : Clock) → Fin (M c + 2)) × (Clock → Bool) × (Clock → Clock → Bool) where
  toFun r := (r.intPart, r.isZero, r.fracLe)
  invFun := fun (ip, iz, fl) => ⟨ip, iz, fl⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype Clock] [DecidableEq Clock] : Fintype (RegionState M) :=
  Fintype.ofEquiv _ (equivProd M).symm

instance [Fintype Clock] : DecidableEq (RegionState M) :=
  (equivProd M).decidableEq

/-- The region containing the all-zero clock valuation. -/
@[expose] def zero (M : Clock → ℕ) : RegionState M where
  intPart _ := ⟨0, Nat.succ_pos _⟩
  isZero _ := true
  fracLe _ _ := true

/-- Map a real clock valuation `v` to its canonical `RegionState M`. -/
noncomputable def ofVal (M : Clock → ℕ) (v : Valuation Clock) : RegionState M where
  intPart c :=
    if h : v c ≤ (M c : NNReal) then
      ⟨⌊(v c : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.le_succ_of_le (floor_le_of_le_natCast h))⟩
    else
      ⟨M c + 1, Nat.lt_succ_self _⟩
  isZero c :=
    letI := Classical.propDecidable
    decide (v c ≤ (M c : NNReal) ∧ Int.fract (v c : ℝ) = 0)
  fracLe c₁ c₂ :=
    letI := Classical.propDecidable
    decide (v c₁ ≤ (M c₁ : NNReal) ∧ v c₂ ≤ (M c₂ : NNReal) ∧
      Int.fract (v c₁ : ℝ) ≤ Int.fract (v c₂ : ℝ))

theorem ofVal_intPart_le_iff (v : Valuation Clock) (c : Clock) :
    ((ofVal M v).intPart c).val ≤ M c ↔ v c ≤ (M c : NNReal) := by
  dsimp only [ofVal]
  split_ifs with h <;> simp [h, floor_le_of_le_natCast]

theorem ofVal_intPart_eq_floor {v : Valuation Clock} {c : Clock} (h : v c ≤ (M c : NNReal)) :
    ((ofVal M v).intPart c).val = ⌊(v c : ℝ)⌋₊ := by
  simp [ofVal, h]

theorem ofVal_intPart_eq_top {v : Valuation Clock} {c : Clock} (h : (M c : NNReal) < v c) :
    ((ofVal M v).intPart c).val = M c + 1 := by
  simp [ofVal, h.not_ge]

theorem ofVal_isZero_eq_true_iff (v : Valuation Clock) (c : Clock) :
    (ofVal M v).isZero c = true ↔ v c ≤ (M c : NNReal) ∧ Int.fract (v c : ℝ) = 0 := by
  simp [ofVal]

theorem ofVal_fracLe_eq_true_iff (v : Valuation Clock) (c₁ c₂ : Clock) :
    (ofVal M v).fracLe c₁ c₂ = true ↔
      v c₁ ≤ (M c₁ : NNReal) ∧ v c₂ ≤ (M c₂ : NNReal) ∧
        Int.fract (v c₁ : ℝ) ≤ Int.fract (v c₂ : ℝ) := by
  simp [ofVal]

/-- Two clock valuations map to the same `RegionState M` iff they are region-equivalent. -/
theorem ofVal_eq_iff (v w : Valuation Clock) :
    ofVal M v = ofVal M w ↔ RegionEquiv M v w := by
  refine ⟨fun heq => ?_, fun h => ?_⟩
  · have hle : ∀ c, v c ≤ (M c : NNReal) ↔ w c ≤ (M c : NNReal) := fun c => by
      simp only [← ofVal_intPart_le_iff (M := M), heq]
    refine ⟨fun c => ?_, fun c hv => by
        simpa [ofVal_isZero_eq_true_iff, hv, (hle c).mp hv] using
          congrArg (fun r => r.isZero c = true) heq,
      fun c₁ c₂ hv₁ hv₂ => by
        simpa [ofVal_fracLe_eq_true_iff, hv₁, hv₂, (hle c₁).mp hv₁, (hle c₂).mp hv₂] using
          congrArg (fun r => r.fracLe c₁ c₂ = true) heq⟩
    by_cases hv : v c ≤ (M c : NNReal)
    · have hw := (hle c).mp hv
      exact Or.inr ⟨hv, hw, by
        simpa [ofVal_intPart_eq_floor hv, ofVal_intPart_eq_floor hw] using
          congrArg (fun r => (r.intPart c).val) heq⟩
    · exact Or.inl ⟨lt_of_not_ge hv, lt_of_not_ge (mt (hle c).mpr hv)⟩
  · ext c c₂
    · rcases h.int_eq c with ⟨hv, hw⟩ | ⟨hv, hw, hfl⟩
      · rw [ofVal_intPart_eq_top hv, ofVal_intPart_eq_top hw]
      · rw [ofVal_intPart_eq_floor hv, ofVal_intPart_eq_floor hw, hfl]
    · rw [Bool.eq_iff_iff, ofVal_isZero_eq_true_iff, ofVal_isZero_eq_true_iff, ← h.le_ceiling_iff c]
      exact and_congr_right (h.zero_iff c)
    · rw [Bool.eq_iff_iff, ofVal_fracLe_eq_true_iff, ofVal_fracLe_eq_true_iff,
        ← h.le_ceiling_iff c, ← h.le_ceiling_iff c₂]
      exact and_congr_right fun hv₁ => and_congr_right (h.frac_le_iff c c₂ hv₁)

@[simp]
theorem ofVal_zero : ofVal M (Valuation.zero : Valuation Clock) = zero M := by
  ext c c₂ <;> simp [ofVal, zero]

/-- Computably evaluate an atomic clock comparison `c op k` on a `RegionState M`. -/
@[expose] def satOp (r : RegionState M) (c : Clock) (op : ClockOp) (k : ℕ) : Bool :=
  let ip := (r.intPart c).val
  let z := r.isZero c
  match op with
  | .lt => decide (ip < k)
  | .le => decide (ip < k ∨ (ip = k ∧ z = true))
  | .eq => decide (ip = k ∧ z = true)
  | .ge => decide (k ≤ ip)
  | .gt => decide (k < ip ∨ (ip = k ∧ z = false))

/-- Computably evaluate a clock constraint on a `RegionState M`. -/
@[expose] def satConstraint (r : RegionState M) : ClockConstraint Clock → Bool
  | .tt => true
  | .atom c op k => r.satOp c op k
  | .and φ ψ => r.satConstraint φ && r.satConstraint ψ

/-- `satConstraint` on `ofVal M v` agrees with `ClockConstraint.sat v` for every `M`-bounded
constraint. -/
theorem satConstraint_ofVal_iff (v : Valuation Clock) {φ : ClockConstraint Clock}
    (hφ : φ.BoundedBy M) :
    (ofVal M v).satConstraint φ = true ↔ φ.sat v := by
  induction φ with
  | tt => simp [satConstraint]
  | atom c op k =>
    have hk : k ≤ M c := hφ
    by_cases hv : v c ≤ (M c : NNReal)
    · have hz := (ofVal_isZero_eq_true_iff (M := M) v c).trans (and_iff_right hv)
      cases op <;>
        simp only [satConstraint, satOp, ofVal_intPart_eq_floor hv, ← Bool.not_eq_true, hz,
          ClockConstraint.sat, ClockOp.eval, decide_eq_true_eq, lt_natCast_iff_floor_lt,
          ← not_le (a := v c), le_natCast_iff, eq_natCast_iff, natCast_le_iff_le_floor]
      grind
    · have hkv : (k : NNReal) < v c := lt_of_le_of_lt (Nat.cast_le.mpr hk) (lt_of_not_ge hv)
      have hzf : (ofVal M v).isZero c = false :=
        Bool.eq_false_iff.mpr fun h => hv ((ofVal_isZero_eq_true_iff v c).mp h).1
      cases op <;>
        simp [satConstraint, satOp, ofVal_intPart_eq_top (lt_of_not_ge hv), hzf,
          ClockConstraint.sat, ClockOp.eval, hkv, hkv.le, hkv.ne', hkv.not_ge, hkv.not_gt] <;>
        omega
  | and φ ψ ihφ ihψ =>
    simp [satConstraint, ihφ hφ.1, ihψ hφ.2]

/-- Computably reset clocks `R` to `0` on a `RegionState M`. -/
@[expose] def reset [DecidableEq Clock] (r : RegionState M) (R : Finset Clock) :
    RegionState M where
  intPart c := if c ∈ R then ⟨0, Nat.succ_pos _⟩ else r.intPart c
  isZero c := if c ∈ R then true else r.isZero c
  fracLe c₁ c₂ :=
    if c₁ ∈ R then
      if c₂ ∈ R then true else decide ((r.intPart c₂).val ≤ M c₂)
    else if c₂ ∈ R then
      r.isZero c₁
    else
      r.fracLe c₁ c₂

/-- `RegionState.reset` commutes with `ofVal`. -/
theorem ofVal_reset [DecidableEq Clock] (v : Valuation Clock) (R : Finset Clock) :
    ofVal M (v.reset R) = (ofVal M v).reset R := by
  ext c c₂
  · by_cases hc : c ∈ R <;> simp [ofVal, reset, hc]
  · rw [Bool.eq_iff_iff]
    by_cases hc : c ∈ R <;> simp [ofVal_isZero_eq_true_iff, reset, hc]
  · rw [Bool.eq_iff_iff]
    by_cases h₁ : c ∈ R <;> by_cases h₂ : c₂ ∈ R <;>
      simp [ofVal_fracLe_eq_true_iff, ofVal_intPart_le_iff, ofVal_isZero_eq_true_iff,
        reset, h₁, h₂, Int.fract_nonneg, (Int.fract_nonneg (v c : ℝ)).ge_iff_eq']

/-- Whether clock `c` is active (at most its ceiling `M c`) in region `r`. -/
@[expose] def isActive (r : RegionState M) (c : Clock) : Bool :=
  decide ((r.intPart c).val ≤ M c)

/-- Whether at least one active clock has fractional part `0` in region `r`. -/
@[expose] def hasZero [Fintype Clock] (r : RegionState M) : Bool :=
  decide (∃ c : Clock, r.isActive c = true ∧ r.isZero c = true)

/-- Whether clock `c` has maximal fractional part among all active clocks in region `r`. -/
@[expose] def isMaxActive [Fintype Clock] (r : RegionState M) (c : Clock) : Bool :=
  r.isActive c && decide (∀ c' : Clock, r.isActive c' = true → r.fracLe c' c = true)

/-- Immediate Alur–Dill time-successor region of `r`:
- If some active clock has zero fractional part (`r.hasZero`), an infinitesimal delay pushes all
  clocks at `M c` above ceiling and moves all other zero-fraction clocks strictly below all
  previously positive fractional parts.
- Otherwise, advancing until the maximal active clock(s) reach the next integer increments their
  integer parts and sets their fractional parts to `0`. -/
@[expose] def timeSucc [Fintype Clock] (r : RegionState M) : RegionState M :=
  if r.hasZero then
    { intPart := fun c =>
        if (r.intPart c).val = M c then ⟨M c + 1, Nat.lt_succ_self _⟩ else r.intPart c
      isZero := fun _ => false
      fracLe := fun c₁ c₂ =>
        decide ((r.intPart c₁).val < M c₁) &&
        decide ((r.intPart c₂).val < M c₂) &&
        r.fracLe c₁ c₂ }
  else
    { intPart := fun c =>
        if r.isMaxActive c then
          ⟨min ((r.intPart c).val + 1) (M c + 1), by omega⟩
        else
          r.intPart c
      isZero := fun c => r.isMaxActive c
      fracLe := fun c₁ c₂ =>
        r.isActive c₁ && r.isActive c₂ &&
        if r.isMaxActive c₁ then true
        else if r.isMaxActive c₂ then false
        else r.fracLe c₁ c₂ }

/-! ### Soundness and completeness of `timeSucc` -/

private theorem ofVal_isActive_iff (v : Valuation Clock) (c : Clock) :
    (ofVal M v).isActive c = true ↔ v c ≤ (M c : NNReal) := by
  simp [isActive, ofVal_intPart_le_iff]

private theorem ofVal_hasZero_iff [Fintype Clock] (v : Valuation Clock) :
    (ofVal M v).hasZero = true ↔ ∃ c : Clock, v c ≤ (M c : NNReal) ∧ Int.fract (v c : ℝ) = 0 := by
  simp [hasZero, ofVal_isActive_iff, ofVal_isZero_eq_true_iff]

private theorem ofVal_isMaxActive_iff [Fintype Clock] (v : Valuation Clock) (c : Clock) :
    (ofVal M v).isMaxActive c = true ↔
      v c ≤ (M c : NNReal) ∧
        ∀ c' : Clock, v c' ≤ (M c' : NNReal) → Int.fract (v c' : ℝ) ≤ Int.fract (v c : ℝ) := by
  simp only [isMaxActive, Bool.and_eq_true, decide_eq_true_eq, ofVal_isActive_iff,
    ofVal_fracLe_eq_true_iff]
  grind

/-- Helper: when `hasZero` holds, there is a positive delay `δ` such that every positive delay
`0 < t ≤ δ` lands directly in `timeSucc`. -/
private theorem exists_delay_timeSucc_of_hasZero [Fintype Clock]
    {v : Valuation Clock} (hz : (ofVal M v).hasZero = true) :
    ∃ δ : NNReal, 0 < δ ∧ ∀ t : NNReal, 0 < t → t ≤ δ →
      ofVal M (v.delay t) = (ofVal M v).timeSucc := by
  have hne : (Finset.univ : Finset Clock).Nonempty :=
    let ⟨c, _⟩ := (ofVal_hasZero_iff v).mp hz; ⟨c, Finset.mem_univ c⟩
  let m : ℝ := Finset.univ.sup' hne fun c => Int.fract (v c : ℝ)
  have hm_lt : m < 1 := (Finset.sup'_lt_iff hne).mpr fun c _ => Int.fract_lt_one _
  let δ : NNReal := ⟨(1 - m) / 2, by linarith⟩
  have hδ : (δ : ℝ) = (1 - m) / 2 := rfl
  refine ⟨δ, NNReal.coe_pos.mp (by linarith), fun t ht_pos ht_le => ?_⟩
  have ht : ∀ c, Int.fract (v c : ℝ) + (t : ℝ) < 1 := fun c => by
    linarith [NNReal.coe_le_coe.mpr ht_le,
      Finset.le_sup' (f := fun c => Int.fract (v c : ℝ)) (Finset.mem_univ c)]
  have hfr : ∀ c, Int.fract ((v c + t : NNReal) : ℝ) = Int.fract (v c : ℝ) + (t : ℝ) := fun c =>
    fract_add_of_fract_add_lt_one (ht c)
  have hfr_ne : ∀ c, Int.fract ((v c + t : NNReal) : ℝ) ≠ 0 :=
    fun c => by linarith [hfr c, Int.fract_nonneg (v c : ℝ), NNReal.coe_pos.mpr ht_pos]
  have hstay : ∀ c, v c + t ≤ (M c : NNReal) ↔ ⌊(v c : ℝ)⌋₊ < M c := fun c => by
    rw [le_natCast_iff, floor_add_of_fract_add_lt_one (ht c)]
    simp only [hfr_ne c, and_false, or_false]
  have hlt : ∀ c, ((ofVal M v).intPart c).val < M c ↔ ⌊(v c : ℝ)⌋₊ < M c := fun c => by
    by_cases hc : v c ≤ (M c : NNReal)
    · simp [ofVal_intPart_eq_floor hc]
    · simp [ofVal_intPart_eq_top (lt_of_not_ge hc),
        Nat.not_lt.mpr ((natCast_le_iff_le_floor (v c) (M c)).mp (le_of_not_ge hc))]
  ext c₁ c₂ <;> simp only [timeSucc, hz, ↓reduceIte]
  · by_cases hs : v c₁ + t ≤ (M c₁ : NNReal)
    · rw [ofVal_intPart_eq_floor hs, Valuation.delay_apply, floor_add_of_fract_add_lt_one (ht c₁)]
      simp [ofVal_intPart_eq_floor (le_trans le_self_add hs), ((hstay c₁).mp hs).ne]
    · have : ¬ ((ofVal M v).intPart c₁).val < M c₁ := fun h => hs ((hstay c₁).mpr ((hlt c₁).mp h))
      rw [ofVal_intPart_eq_top (lt_of_not_ge hs)]
      simp only [apply_ite Fin.val]
      split_ifs <;> grind [((ofVal M v).intPart c₁).isLt]
  · exact Bool.eq_false_iff.mpr fun h => hfr_ne c₁ ((ofVal_isZero_eq_true_iff _ _).mp h).2
  · rw [Bool.eq_iff_iff, ofVal_fracLe_eq_true_iff]
    simp only [Valuation.delay_apply, Bool.and_eq_true, decide_eq_true_eq,
      ofVal_fracLe_eq_true_iff, hstay, hlt, hfr, add_le_add_iff_right]
    have hle : ∀ c, ⌊(v c : ℝ)⌋₊ < M c → v c ≤ (M c : NNReal) :=
      fun c h => ((lt_natCast_iff_floor_lt _ _).mpr h).le
    grind

private theorem fract_pos_of_not_hasZero [Fintype Clock]
    {v : Valuation Clock} (hnz : (ofVal M v).hasZero = false)
    {c : Clock} (hc : v c ≤ (M c : NNReal)) :
    0 < Int.fract (v c : ℝ) :=
  lt_of_le_of_ne (Int.fract_nonneg _) fun h0 =>
    Bool.false_ne_true (hnz ▸ (ofVal_hasZero_iff (M := M) v).mpr ⟨c, hc, h0.symm⟩)

private theorem floor_lt_of_not_hasZero [Fintype Clock]
    {v : Valuation Clock} (hnz : (ofVal M v).hasZero = false)
    {c : Clock} (hc : v c ≤ (M c : NNReal)) :
    ⌊(v c : ℝ)⌋₊ < M c :=
  ((le_natCast_iff (v c) (M c)).mp hc).resolve_right fun h =>
    (fract_pos_of_not_hasZero hnz hc).ne' h.2

private theorem active_add_iff_of_not_hasZero [Fintype Clock]
    {v : Valuation Clock} (hnz : (ofVal M v).hasZero = false) {δ : NNReal}
    (hδ_le : ∀ c : Clock, v c ≤ (M c : NNReal) → Int.fract (v c : ℝ) + (δ : ℝ) ≤ 1)
    (c : Clock) :
    v c + δ ≤ (M c : NNReal) ↔ v c ≤ (M c : NNReal) :=
  ⟨le_trans le_self_add, fun hc => by
    have := floor_lt_of_not_hasZero hnz hc
    have := hδ_le c hc
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_natCast]
    cast_linarith [floor_add_fract (v c)]⟩

private theorem ofVal_delay_eq_self_of_not_hasZero [Fintype Clock]
    {v : Valuation Clock} (hnz : (ofVal M v).hasZero = false)
    {t : NNReal} (ht : ∀ c : Clock, v c ≤ (M c : NNReal) → Int.fract (v c : ℝ) + (t : ℝ) < 1) :
    ofVal M (v.delay t) = ofVal M v := by
  have hact := active_add_iff_of_not_hasZero hnz fun c hc => (ht c hc).le
  refine (ofVal_eq_iff _ _).mpr ⟨fun c => ?_, fun c hc => ?_, fun c₁ c₂ hc₁ hc₂ => ?_⟩
  · by_cases hc : v c ≤ (M c : NNReal)
    · exact Or.inr ⟨(hact c).mpr hc, hc, floor_add_of_fract_add_lt_one (ht c hc)⟩
    · exact Or.inl ⟨lt_of_not_ge (mt (hact c).mp hc), lt_of_not_ge hc⟩
  · have hc₀ := (hact c).mp hc
    rw [Valuation.delay_apply, fract_add_of_fract_add_lt_one (ht c hc₀)]
    exact iff_of_false (by linarith [fract_pos_of_not_hasZero hnz hc₀, t.coe_nonneg])
      (by linarith [fract_pos_of_not_hasZero hnz hc₀])
  · simp only [Valuation.delay_apply, fract_add_of_fract_add_lt_one (ht c₁ ((hact c₁).mp hc₁)),
      fract_add_of_fract_add_lt_one (ht c₂ ((hact c₂).mp hc₂)), add_le_add_iff_right]

/-- Helper: when `hasZero` is false and `δ = 1 - m` where `m` is the maximum fractional part of
all active clocks, `v.delay δ` lands in `timeSucc (ofVal M v)`. -/
private theorem ofVal_delay_eq_timeSucc_of_not_hasZero [Fintype Clock]
    {v : Valuation Clock} (hnz : (ofVal M v).hasZero = false) {δ : NNReal}
    (hδ_le : ∀ c : Clock, v c ≤ (M c : NNReal) → Int.fract (v c : ℝ) + (δ : ℝ) ≤ 1)
    (hδ_max : ∀ c : Clock, v c ≤ (M c : NNReal) →
      (Int.fract (v c : ℝ) + (δ : ℝ) = 1 ↔ (ofVal M v).isMaxActive c = true)) :
    ofVal M (v.delay δ) = (ofVal M v).timeSucc := by
  have hact := active_add_iff_of_not_hasZero hnz hδ_le
  have hmax_eq : ∀ c, v c ≤ (M c : NNReal) → (ofVal M v).isMaxActive c = true →
      v c + δ = ((⌊(v c : ℝ)⌋₊ + 1 : ℕ) : NNReal) := fun c hc hm => NNReal.coe_injective (by
    cast_linarith [floor_add_fract (v c), NNReal.coe_add (v c) δ, (hδ_max c hc).mpr hm])
  have hlt : ∀ c, v c ≤ (M c : NNReal) → (ofVal M v).isMaxActive c ≠ true →
      Int.fract (v c : ℝ) + (δ : ℝ) < 1 := fun c hc hm =>
    lt_of_le_of_ne (hδ_le c hc) fun h => hm ((hδ_max c hc).mp h)
  have hfr_pos : ∀ c, v c ≤ (M c : NNReal) → (ofVal M v).isMaxActive c ≠ true →
      0 < Int.fract ((v c + δ : NNReal) : ℝ) := fun c hc hm => by
    rw [fract_add_of_fract_add_lt_one (hlt c hc hm)]
    linarith [fract_pos_of_not_hasZero hnz hc, δ.coe_nonneg]
  ext c₁ c₂ <;> simp only [timeSucc, hnz, Bool.false_eq_true, ↓reduceIte]
  · by_cases hc : v c₁ ≤ (M c₁ : NNReal)
    · rw [ofVal_intPart_eq_floor ((hact c₁).mpr hc), Valuation.delay_apply]
      split_ifs with hm
      · simp only [hmax_eq c₁ hc hm, NNReal.coe_natCast, Nat.floor_natCast,
          ofVal_intPart_eq_floor hc]
        grind [floor_lt_of_not_hasZero hnz hc]
      · rw [ofVal_intPart_eq_floor hc, floor_add_of_fract_add_lt_one (hlt c₁ hc hm)]
    · simp [Bool.eq_false_iff.mpr fun h => hc ((ofVal_isMaxActive_iff v c₁).mp h).1,
        ofVal_intPart_eq_top (v := v.delay δ) (lt_of_not_ge fun h => hc ((hact c₁).mp h)),
        ofVal_intPart_eq_top (lt_of_not_ge hc)]
  · rw [Bool.eq_iff_iff, ofVal_isZero_eq_true_iff]
    simp only [Valuation.delay_apply, hact]
    by_cases hm : (ofVal M v).isMaxActive c₁ = true
    · simp [((ofVal_isMaxActive_iff v c₁).mp hm).1, hm,
        hmax_eq c₁ ((ofVal_isMaxActive_iff v c₁).mp hm).1 hm]
    · exact iff_of_false (fun ⟨hc, h0⟩ => (hfr_pos c₁ hc hm).ne' h0) hm
  · rw [Bool.eq_iff_iff, ofVal_fracLe_eq_true_iff]
    simp only [Valuation.delay_apply, hact, Bool.and_eq_true, ofVal_isActive_iff]
    by_cases hc₁ : v c₁ ≤ (M c₁ : NNReal) <;> by_cases hc₂ : v c₂ ≤ (M c₂ : NNReal)
    · by_cases hm₁ : (ofVal M v).isMaxActive c₁ = true
      · rw [hmax_eq c₁ hc₁ hm₁]
        simp [hc₁, hc₂, hm₁, Int.fract_nonneg]
      · by_cases hm₂ : (ofVal M v).isMaxActive c₂ = true
        · rw [hmax_eq c₂ hc₂ hm₂]
          simpa [hc₁, hc₂, hm₁, hm₂] using (hfr_pos c₁ hc₁ hm₁).not_ge
        · rw [fract_add_of_fract_add_lt_one (hlt c₁ hc₁ hm₁),
            fract_add_of_fract_add_lt_one (hlt c₂ hc₂ hm₂)]
          simp [hc₁, hc₂, hm₁, hm₂, ofVal_fracLe_eq_true_iff]
    all_goals simp [hc₁, hc₂]

private theorem exists_step_delay_of_not_hasZero [Fintype Clock]
    {v : Valuation Clock} (hnz : (ofVal M v).hasZero = false) :
    (∀ c : Clock, ¬ v c ≤ (M c : NNReal)) ∨
    ∃ δ : NNReal,
      ofVal M (v.delay δ) = (ofVal M v).timeSucc ∧
      (∀ t : NNReal, t < δ → ofVal M (v.delay t) = ofVal M v) ∧
      ∃ c₀ : Clock, (ofVal M v).isMaxActive c₀ = true := by
  classical
  let S : Finset Clock := Finset.univ.filter fun c => v c ≤ (M c : NNReal)
  by_cases hS : S.Nonempty
  · obtain ⟨c₀, hc₀S, hc₀m⟩ := Finset.exists_mem_eq_sup' hS fun c => Int.fract (v c : ℝ)
    have hc₀ : v c₀ ≤ (M c₀ : NNReal) := (Finset.mem_filter.mp hc₀S).2
    have hle : ∀ c, v c ≤ (M c : NNReal) → Int.fract (v c : ℝ) ≤ Int.fract (v c₀ : ℝ) :=
      fun c hc => hc₀m ▸ Finset.le_sup' (fun c => Int.fract (v c : ℝ)) (by simp [S, hc])
    let δ : NNReal := ⟨1 - Int.fract (v c₀ : ℝ), by linarith [Int.fract_lt_one (v c₀ : ℝ)]⟩
    have hδ : (δ : ℝ) = 1 - Int.fract (v c₀ : ℝ) := rfl
    have hδ_max : ∀ c, v c ≤ (M c : NNReal) →
        (Int.fract (v c : ℝ) + (δ : ℝ) = 1 ↔ (ofVal M v).isMaxActive c = true) := fun c hc => by
      rw [ofVal_isMaxActive_iff]
      exact ⟨fun heq => ⟨hc, fun c' hc' => by linarith [hle c' hc']⟩,
        fun ⟨_, hall⟩ => by linarith [hall c₀ hc₀, hle c hc]⟩
    exact Or.inr ⟨δ, ofVal_delay_eq_timeSucc_of_not_hasZero hnz (fun c hc => by linarith [hle c hc])
      hδ_max, fun t ht => ofVal_delay_eq_self_of_not_hasZero hnz fun c hc =>
        by linarith [NNReal.coe_lt_coe.mpr ht, hle c hc],
      c₀, (hδ_max c₀ hc₀).mp (by linarith)⟩
  · exact Or.inl fun c hc => hS ⟨c, by simp [S, hc]⟩

/-- Every clock valuation admits a concrete delay `δ` landing in `(ofVal M v).timeSucc` such that
every intermediate instant `t ≤ δ` lies in either `ofVal M v` or `(ofVal M v).timeSucc`. -/
theorem exists_delay_timeSucc [Fintype Clock] (v : Valuation Clock) :
    ∃ δ : NNReal,
      ofVal M (v.delay δ) = (ofVal M v).timeSucc ∧
      ∀ t : NNReal, t ≤ δ →
        ofVal M (v.delay t) = ofVal M v ∨ ofVal M (v.delay t) = (ofVal M v).timeSucc := by
  by_cases hz : (ofVal M v).hasZero = true
  · obtain ⟨δ, hδ_pos, hδ⟩ := exists_delay_timeSucc_of_hasZero hz
    exact ⟨δ, hδ δ hδ_pos le_rfl, fun t ht =>
      (eq_or_lt_of_le (zero_le (a := t))).elim (fun h => Or.inl (by simp [← h]))
        fun h => Or.inr (hδ t h ht)⟩
  · have hnz : (ofVal M v).hasZero = false := Bool.eq_false_iff.mpr hz
    rcases exists_step_delay_of_not_hasZero hnz with hno | ⟨δ, hts, hstay, _⟩
    · exact ⟨0, ofVal_delay_eq_timeSucc_of_not_hasZero hnz (fun c hc => absurd hc (hno c))
        (fun c hc => absurd hc (hno c)), fun t ht => Or.inl (by simp [le_antisymm ht zero_le])⟩
    · exact ⟨δ, hts, fun t ht => (lt_or_eq_of_le ht).elim (fun h => Or.inl (hstay t h))
        fun h => Or.inr (h ▸ hts)⟩

private def remainingSlots [Fintype Clock] (r : RegionState M) : ℕ :=
  ∑ c : Clock, (2 * M c + 3 - (2 * (r.intPart c).val + if r.isZero c then 0 else 1))

private theorem remainingSlots_timeSucc_lt [Fintype Clock] {v : Valuation Clock}
    (h : (ofVal M v).hasZero = true ∨
      ((ofVal M v).hasZero = false ∧ ∃ c₀, (ofVal M v).isMaxActive c₀ = true)) :
    remainingSlots (ofVal M v).timeSucc < remainingSlots (ofVal M v) := by
  rcases h with hz | ⟨hnz, c₀, hc₀⟩
  · obtain ⟨c₀, _, hz₀⟩ := of_decide_eq_true hz
    refine Finset.sum_lt_sum (fun c _ => ?_) ⟨c₀, Finset.mem_univ c₀, ?_⟩
    all_goals
      simp only [timeSucc, hz, ↓reduceIte, Bool.false_eq_true, apply_ite Fin.val]
      split_ifs <;> grind [((ofVal M v).intPart _).isLt]
  · have hzf : ∀ c, (ofVal M v).isZero c = false := fun c => Bool.eq_false_iff.mpr fun h =>
      Bool.false_ne_true (hnz ▸ (ofVal_hasZero_iff v).mpr ⟨c, (ofVal_isZero_eq_true_iff v c).mp h⟩)
    have hle : ∀ c, (ofVal M v).isMaxActive c = true → ((ofVal M v).intPart c).val ≤ M c :=
      fun c hm => of_decide_eq_true (Bool.and_eq_true_iff.mp hm).1
    refine Finset.sum_lt_sum (fun c _ => ?_) ⟨c₀, Finset.mem_univ c₀, ?_⟩
    all_goals
      simp only [timeSucc, hnz, hzf, Bool.false_eq_true, ↓reduceIte, apply_ite Fin.val]
      split_ifs <;> grind [((ofVal M v).intPart _).isLt]

/-- Every continuous invariant-preserving delay from `v` by `d` decomposes into a finite chain
of `timeSucc` steps along which the invariant `φ` holds at every region. -/
theorem delay_to_timeSucc_chain [Fintype Clock]
    {φ : ClockConstraint Clock} (hφ : φ.BoundedBy M)
    (v : Valuation Clock) (d : NNReal)
    (hinv : ∀ t : NNReal, t ≤ d → φ.sat (v.delay t)) :
    Relation.ReflTransGen
      (fun r₁ r₂ : RegionState M =>
        r₂ = r₁.timeSucc ∧ r₁.satConstraint φ = true ∧ r₂.satConstraint φ = true)
      (ofVal M v) (ofVal M (v.delay d)) := by
  induction hrem : remainingSlots (ofVal M v) using Nat.strong_induction_on generalizing v d with
  | _ n ih =>
    rcases eq_or_lt_of_le (zero_le (a := d)) with rfl | hd_pos
    · rw [Valuation.delay_zero]
    · have step : ∀ t₁ ≤ d, ofVal M (v.delay t₁) = (ofVal M v).timeSucc →
          remainingSlots (ofVal M v).timeSucc < remainingSlots (ofVal M v) → _ :=
        fun t₁ ht₁ hstep hlt => by
          have htail := ih _ (hrem ▸ hstep ▸ hlt) (v.delay t₁) (d - t₁) (fun t ht => by
            rw [Valuation.delay_add]
            exact hinv (t₁ + t) (by
              simpa only [add_tsub_cancel_of_le ht₁] using add_le_add (le_refl t₁) ht)) rfl
          rw [Valuation.delay_add, add_tsub_cancel_of_le ht₁] at htail
          exact Relation.ReflTransGen.head
            ⟨hstep, (satConstraint_ofVal_iff v hφ).mpr (by simpa using hinv 0 zero_le),
              hstep ▸ (satConstraint_ofVal_iff _ hφ).mpr (hinv t₁ ht₁)⟩ htail
      by_cases hz : (ofVal M v).hasZero = true
      · obtain ⟨δ, hδ_pos, hδ⟩ := exists_delay_timeSucc_of_hasZero hz
        exact step (min d δ) (min_le_left _ _)
          (hδ _ (lt_min hd_pos hδ_pos) (min_le_right _ _)) (remainingSlots_timeSucc_lt (Or.inl hz))
      · have hnz : (ofVal M v).hasZero = false := Bool.eq_false_iff.mpr hz
        rcases exists_step_delay_of_not_hasZero hnz with hno | ⟨δ, hstep, hstay, hmax⟩
        · rw [ofVal_delay_eq_self_of_not_hasZero hnz fun c hc => absurd hc (hno c)]
        · by_cases hdδ : d < δ
          · rw [hstay d hdδ]
          · exact step δ (not_lt.mp hdδ) hstep (remainingSlots_timeSucc_lt (Or.inr ⟨hnz, hmax⟩))

end RegionState

namespace RegionEquiv

variable {Clock : Type*} {M : Clock → ℕ}

theorem refl (v : Valuation Clock) : RegionEquiv M v v :=
  (RegionState.ofVal_eq_iff v v).mp rfl

theorem symm {v w : Valuation Clock} (h : RegionEquiv M v w) : RegionEquiv M w v :=
  (RegionState.ofVal_eq_iff w v).mp ((RegionState.ofVal_eq_iff v w).mpr h).symm

theorem trans {u v w : Valuation Clock}
    (h₁ : RegionEquiv M u v) (h₂ : RegionEquiv M v w) : RegionEquiv M u w :=
  (RegionState.ofVal_eq_iff u w).mp
    (((RegionState.ofVal_eq_iff u v).mpr h₁).trans ((RegionState.ofVal_eq_iff v w).mpr h₂))

/-- `RegionEquiv M` is an equivalence relation on clock valuations. -/
theorem equivalence (M : Clock → ℕ) : Equivalence (RegionEquiv M) :=
  ⟨refl, symm, trans⟩

/-- Region-equivalent valuations agree on every `M`-bounded clock constraint. -/
theorem sat_iff {v w : Valuation Clock} (h : RegionEquiv M v w)
    {φ : ClockConstraint Clock} (hφ : φ.BoundedBy M) :
    φ.sat v ↔ φ.sat w := by
  rw [← RegionState.satConstraint_ofVal_iff v hφ, ← RegionState.satConstraint_ofVal_iff w hφ,
    (RegionState.ofVal_eq_iff v w).mpr h]

/-- Region equivalence is preserved under resetting any finite set of clocks. -/
theorem reset [DecidableEq Clock] {v w : Valuation Clock} (h : RegionEquiv M v w)
    (R : Finset Clock) : RegionEquiv M (v.reset R) (w.reset R) := by
  rw [← RegionState.ofVal_eq_iff, RegionState.ofVal_reset, RegionState.ofVal_reset,
    (RegionState.ofVal_eq_iff v w).mpr h]

end RegionEquiv

namespace TimedAutomaton

variable {Loc Act Clock : Type*}

/-- Time-abstract bisimulation for `ConfigRegionEquiv M` on `A.toAbstractLTS` under arbitrary
continuously-checked location invariants, extending the invariant-free clock-region equivalence of
[AlurDill1994] (Section 4) to timed safety automata as in [Alur1999] (Section 3). -/
theorem configRegionEquiv_isBisimulation [Finite Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) {M : Clock → ℕ} (hM : A.BoundedBy M) :
    LTS.IsBisimulation A.toAbstractLTS A.toAbstractLTS (ConfigRegionEquiv M) := by
  have sim : ∀ {ℓ v₁ v₂ c₁' μ}, RegionEquiv M v₁ v₂ → A.toAbstractLTS.Tr ⟨ℓ, v₁⟩ μ c₁' →
      ∃ c₂', A.toAbstractLTS.Tr ⟨ℓ, v₂⟩ μ c₂' ∧ ConfigRegionEquiv M c₁' c₂' := by
    rintro ℓ v₁ v₂ ⟨ℓ', v₁'⟩ μ hreg htr
    cases μ with
    | delay =>
      let _ := Fintype.ofFinite Clock
      dsimp only [toAbstractLTS, toLTS] at htr
      rcases htr with ⟨d, rfl, rfl, hinv⟩
      have hch := ((RegionState.ofVal_eq_iff v₁ v₂).mpr hreg) ▸
        RegionState.delay_to_timeSucc_chain (hM.1 ℓ') v₁ d hinv
      generalize hrf : RegionState.ofVal M (v₁.delay d) = r₂ at hch
      have ⟨d', htr', hof'⟩ : ∃ d', A.toLTS.Tr ⟨ℓ', v₂⟩ (.delay d') ⟨ℓ', v₂.delay d'⟩ ∧
          RegionState.ofVal M (v₂.delay d') = r₂ := by
        clear hrf
        induction hch with
        | refl =>
          exact ⟨0, by
              simpa using A.toLTS_delay_zero
                ((hreg.sat_iff (hM.1 ℓ')).mp (by simpa using hinv 0 zero_le)),
            by simp⟩
        | @tail _ _ _ hstep ih =>
          obtain ⟨d₁, htr₁, hrmid⟩ := ih
          rcases hstep with ⟨rfl, hsat₁, hsat₂⟩
          obtain ⟨δ, hδ_end, hδ_mid⟩ := RegionState.exists_delay_timeSucc (M := M) (v₂.delay d₁)
          exact ⟨d₁ + δ, by
              simpa using A.toLTS_delay_trans htr₁ (c₃ := ⟨ℓ', (v₂.delay d₁).delay δ⟩)
                ⟨rfl, rfl, fun t ht => by
                  rw [← RegionState.satConstraint_ofVal_iff _ (hM.1 ℓ')]
                  rcases hδ_mid t ht with h | h <;> rwa [h, hrmid]⟩,
            by rw [← Valuation.delay_add, hδ_end, hrmid]⟩
      exact ⟨⟨ℓ', v₂.delay d'⟩, ⟨d', htr'⟩, rfl,
        (RegionState.ofVal_eq_iff _ _).mp (hrf ▸ hof'.symm)⟩
    | action a =>
      dsimp only [toAbstractLTS, toLTS] at htr
      rcases htr with ⟨e, he, hsrc, hact, hdst, hinv₁, hguard, rfl, hinv₂⟩
      have hreg' := hreg.reset e.resets
      exact ⟨⟨ℓ', v₂.reset e.resets⟩,
        ⟨e, he, hsrc, hact, hdst, (hreg.sat_iff (hM.1 ℓ)).mp hinv₁,
          (hreg.sat_iff (hM.2 e he)).mp hguard, rfl,
          (hreg'.sat_iff (hM.1 ℓ')).mp hinv₂⟩, rfl, hreg'⟩
  rintro ⟨ℓ, v₁⟩ ⟨_, v₂⟩ ⟨rfl, hreg⟩ μ
  exact ⟨fun _ htr => sim hreg htr, fun _ htr =>
    let ⟨c', htr', hloc', hreg'⟩ := sim hreg.symm htr
    ⟨c', htr', hloc'.symm, hreg'.symm⟩⟩

end TimedAutomaton

end Cslib.Automata
