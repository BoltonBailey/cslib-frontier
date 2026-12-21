/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ExpanderCode
public import CslibFrontier.Foundations.Data.BitString.Flip
public import Cslib.Foundations.Relation.RelatesInSteps
import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Tactic.LinarithCast

/-!
# Flip decoding of expander codes

The *flip decoder* of Sipser and Spielman [SipserSpielman1996] corrects errors in the expander code
of a bipartite graph `G` (`Cslib.BitString.ExpanderCode.code`) by local moves. While some variable
has more violated than satisfied checks among its neighbours
(`Cslib.BitString.ExpanderCode.IsFlippable`), flip it. This is the algorithm of
[GuruswamiSharma2010, §1.1], and the procedure GEN-FLIP of [GuruswamiRudraSudan2025, §18.2.2,
Algorithm 18.2.1] with exact check bits.

* **Each flip removes a violated check** (`Cslib.BitString.ExpanderCode.card_unsat_flipOn_lt`):
  flipping variable `i` exchanges its violated and satisfied neighbouring checks. So a run of `t`
  flips from `x` has `t ≤ #unsat(x) ≤ c · d(x, w)`
  (`Cslib.BitString.ExpanderCode.add_card_unsat_le_of_relatesInSteps`), and at most the number
  `m` of checks.
* **Progress** [GuruswamiSharma2010, Lemma 5] (`Cslib.BitString.ExpanderCode.exists_isFlippable`):
  if left degrees are at most `c`, sets of at most `k` variables expand by `α` with `3 c < 4 α`, and
  `y ≠ w` is within distance `k` of a codeword `w`, some variable is flippable. The errors have
  more than `c |E| / 2` unique neighbours, all violated, so some error sees more than `c / 2`
  violated checks.
* **Invariant** [GuruswamiSharma2010, Lemma 6]
  (`Cslib.BitString.ExpanderCode.hammingDist_lt_and_card_unsat_le`): if
  `c · d(x, w) < (2 α - c) k`, every word reached by flips stays at distance `< k` from `w`. At
  distance exactly `k` the unique neighbours of the errors would give at least `(2 α - c) k`
  violated checks, more than the `c · d(x, w)` we started with.
* **Correctness** (`Cslib.BitString.ExpanderCode.decode_eq`): the deterministic decoder
  `Cslib.BitString.ExpanderCode.decode`, run with any pivot rule that returns a flippable variable
  whenever one exists (`Cslib.BitString.ExpanderCode.IsFlipRule`), recovers `w` within
  `#unsat(x)` rounds. In particular, when `3 c < 4 α` and `0 < k`, it corrects every error
  pattern of weight at most `k / 2` within `c · d(x, w)` rounds
  (`Cslib.BitString.ExpanderCode.decode_eq_of_two_mul_le`).

* **Fixed-mask robustness** (`Cslib.BitString.ExpanderCode.faultyFlip_bounds`): an original
  extension where a fixed error mask `z` toggles the reported check bits
  (`Cslib.BitString.ExpanderCode.FaultyFlipStep`). Starting at distance `d(x, w) ≤ k` with
  `d(syndrome x, z) + |z| + d(x, w) < (2 α - c + 1) k`, every `t`-step trajectory stays at
  distance `< k`, spends at least `t` units of observed syndrome weight, and any stuck endpoint
  satisfies `(4 α - 3 c) d(y, w) ≤ 2 |z|`.

For a lossless expander, `α = c (1 - ε)` with `ε < 1 / 4` and `k = γ n`, the hypothesis
`c · d(x, w) < (2 α - c) k` reads `d(x, w) < (1 - 2 ε) γ n`, as in [GuruswamiSharma2010, §1.1.1].
The source assumes `c`-left-regularity; we only need left degrees at most `c`. The number of rounds
is counted abstractly: we do not formalize the `O(n)` data-structure implementation of
[GuruswamiSharma2010, §1.1.2] on a machine model.

## Main definitions

* `Cslib.BitString.ExpanderCode.IsFlippable`: a variable with more violated than satisfied checks.
* `Cslib.BitString.ExpanderCode.FlipStep`: one move of the flip decoder.
* `Cslib.BitString.ExpanderCode.FaultyFlipStep`: one local-majority move under a fixed syndrome
  error mask.
* `Cslib.BitString.ExpanderCode.IsFlipRule`, `Cslib.BitString.ExpanderCode.firstFlippable`: pivot
  rules.
* `Cslib.BitString.ExpanderCode.decode`: the flip decoder with a bounded number of rounds.

## Main results

* `Cslib.BitString.flipOn_eq_add`, `Cslib.BitString.flipOn_singleton_eq_add_single`: flips as
  additions.
* `Cslib.BitString.ExpanderCode.card_unsat_flipOn_lt`: flips decrease the number of violated
  checks.
* `Cslib.BitString.ExpanderCode.add_card_unsat_le_of_relatesInSteps`: the number of flips.
* `Cslib.BitString.ExpanderCode.exists_isFlippable`: progress.
* `Cslib.BitString.ExpanderCode.hammingDist_lt_and_card_unsat_le`: flips stay close to the
  codeword.
* `Cslib.BitString.ExpanderCode.eq_of_flip_stuck`: a word with no flippable variable reached from
  `x` is the codeword.
* `Cslib.BitString.ExpanderCode.faultyFlip_bounds`: distance, step-count and terminal-error
  bounds under a fixed syndrome error mask.
* `Cslib.BitString.ExpanderCode.decode_eq`: correctness of flip decoding.
* `Cslib.BitString.ExpanderCode.decode_eq_of_two_mul_le`: flip decoding corrects up to half the
  expansion radius.

## References

* [M. Sipser, D. A. Spielman, *Expander codes*][SipserSpielman1996]
* [V. Guruswami, A. Sharma, *Expander codes and their decoding*][GuruswamiSharma2010], §1.1
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025], §18.2
-/

@[expose] public section

namespace Cslib.BitString.ExpanderCode

open Finset Matrix Cslib.Bipartite

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {G : ι → κ → Prop} [∀ i j, Decidable (G i j)]

variable (G) in
/-- Variable `i` is *flippable* in `x`: it has more violated than satisfied neighbouring checks. -/
def IsFlippable (x : ι → Bool) (i : ι) : Prop :=
  #{j | G i j ∧ syndrome G x j = false} < #{j | G i j ∧ syndrome G x j = true}

instance (x : ι → Bool) (i : ι) : Decidable (IsFlippable G x i) :=
  inferInstanceAs (Decidable (_ < _))

/-- Deleting the faulty unique neighbours still gives a strict majority away
from the stopping radius. The observed syndrome is the true syndrome XOR `z`. -/
private theorem exists_majority_of_faults {c k : ℕ} {α : ℝ} (hG : IsLeftBounded G c)
    (hE : IsVertexExpander G k α) {y w : ι → Bool} (hw : w ∈ code G)
    (hk : hammingDist y w ≤ k) (z : κ → Bool)
    (hfar : 2 * (hammingNorm z : ℝ) < (4 * α - 3 * c) * hammingDist y w) :
    ∃ i, #{j | G i j ∧ syndrome G y j = z j} < #{j | G i j ∧ syndrome G y j ≠ z j} := by
  classical
  set E : Finset ι := {i | y i ≠ w i}
  set F : Finset κ := {j | z j ≠ 0}
  set U := uniqueNeighbors G E \ F
  have hU := hE.le_card_uniqueNeighbors hG hk
  have hloss : #(uniqueNeighbors G E) ≤ #U + #F := card_le_card_sdiff_add_card
  have hcU : c * #E < 2 * #U := by
    change 2 * (#F : ℝ) < (4 * α - 3 * c) * #E at hfar
    exact_mod_cast (by cast_nlinarith [hloss] : (c : ℝ) * #E < 2 * #U)
  have hsum : ∑ i ∈ E, #(U.bipartiteAbove G i) = #U := by
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,
      sum_congr rfl fun j hj => mem_uniqueNeighbors.1 (mem_sdiff.1 hj).1, sum_const, smul_eq_mul,
      mul_one]
  obtain ⟨i, -, hi⟩ := exists_lt_of_card_mul_lt_sum (s := E) (c := c)
    (f := fun i => 2 * #(U.bipartiteAbove G i)) (by rw [← mul_sum, hsum, mul_comm]; exact hcU)
  have hUi : #(U.bipartiteAbove G i) ≤ #{j | G i j ∧ syndrome G y j ≠ z j} :=
    card_le_card fun j hj =>
      let ⟨hjU, hGij⟩ := (mem_bipartiteAbove G).1 hj
      let ⟨hu, hz⟩ := mem_sdiff.1 hjU
      mem_filter.2 ⟨mem_univ _, hGij, fun he => hz <| mem_filter.2 ⟨mem_univ _, by
        simpa [← he, Bool.zero_eq_false] using
          (mem_filter.1 (uniqueNeighbors_subset_unsat hw hu)).2⟩⟩
  have hdeg : #{j | G i j ∧ syndrome G y j = z j} + #{j | G i j ∧ syndrome G y j ≠ z j} ≤ c :=
    (le_of_eq <| by
      rw [← card_filter_add_card_filter_not (s := univ.bipartiteAbove G i)
        (fun j => syndrome G y j = z j)]
      congr 2 <;> ext j <;> simp [mem_bipartiteAbove]).trans (hG i)
  exact ⟨i, by omega⟩

/-- **Progress** [GuruswamiSharma2010, Lemma 5]. If left degrees are at most `c`, sets of at most
`k` variables expand by `α` with `3 c < 4 α`, and `y ≠ w` is within distance `k` of a codeword
`w`, some variable is flippable in `y`. -/
theorem exists_isFlippable {c k : ℕ} {α : ℝ} (hG : IsLeftBounded G c)
    (hE : IsVertexExpander G k α) (hα : 3 * c < 4 * α) {y w : ι → Bool} (hw : w ∈ code G)
    (hyw : y ≠ w) (hk : hammingDist y w ≤ k) : ∃ i, IsFlippable G y i := by
  simpa [IsFlippable, Bool.zero_eq_false] using
    exists_majority_of_faults hG hE hw hk 0
      (by simpa using mul_pos (sub_pos.2 hα) (Nat.cast_pos.2 (hammingDist_pos.2 hyw)))

variable (G) in
/-- A *pivot rule* for the flip decoder: it returns only flippable variables, and returns none only
when no variable is flippable. -/
def IsFlipRule (pick : (ι → Bool) → Option ι) : Prop :=
  ∀ x, (∀ i, pick x = some i → IsFlippable G x i) ∧ (pick x = none → ∀ i, ¬ IsFlippable G x i)

variable (G) in
/-- The pivot rule that returns the first flippable variable of a list. -/
def firstFlippable (l : List ι) (x : ι → Bool) : Option ι :=
  l.find? fun i => decide (IsFlippable G x i)

/-- Taking the first flippable variable of a list of all variables is a pivot rule. -/
theorem isFlipRule_firstFlippable {l : List ι} (hl : ∀ i, i ∈ l) :
    IsFlipRule G (firstFlippable G l) := fun _ =>
  ⟨fun _ hi => by simpa using List.find?_some hi,
    fun hn i hi => List.find?_eq_none.1 hn i (hl i) (by simpa using hi)⟩

variable [DecidableEq ι]

variable (G) in
/-- One move of the flip decoder: flip a flippable variable. -/
def FlipStep (x y : ι → Bool) : Prop :=
  ∃ i, IsFlippable G x i ∧ y = flipOn {i} x

omit [Fintype ι] in
/-- Flipping the bits at `T` adds the indicator of `T`. -/
theorem _root_.Cslib.BitString.flipOn_eq_add (T : Finset ι) (x : ι → Bool) :
    flipOn T x = x + fun l => decide (l ∈ T) :=
  funext fun l => by
    rw [flipOn_apply, Pi.add_apply]
    by_cases h : l ∈ T <;> simp [h, Bool.add_eq_xor]

omit [Fintype ι] in
/-- Flipping one bit adds the corresponding unit vector. -/
theorem _root_.Cslib.BitString.flipOn_singleton_eq_add_single (x : ι → Bool) (i : ι) :
    flipOn {i} x = x + Pi.single i true := by
  rw [flipOn_eq_add]
  congr 1 with l : 1
  by_cases h : l = i <;> simp [h, Bool.zero_eq_false]

omit [Fintype κ] in
/-- Flipping variable `i` toggles exactly the checks adjacent to `i`. -/
theorem syndrome_flipOn (x : ι → Bool) (i : ι) (j : κ) :
    syndrome G (flipOn {i} x) j = (syndrome G x j ^^ decide (G i j)) := by
  rw [flipOn_singleton_eq_add_single, syndrome_add, Pi.add_apply]
  congr 1
  exact congrFun (mulVec_single_one _ i) j

/-- The observed potential changes by the signed local majority. -/
private theorem hammingDist_syndrome_flip_add (x : ι → Bool) (i : ι) (z : κ → Bool) :
    hammingDist (syndrome G (flipOn {i} x)) z + #{j | G i j ∧ syndrome G x j ≠ z j} =
      hammingDist (syndrome G x) z + #{j | G i j ∧ syndrome G x j = z j} := by
  have key (y : ι → Bool) : hammingDist (syndrome G y) z =
      #{j | ¬ G i j ∧ syndrome G y j ≠ z j} + #{j | G i j ∧ syndrome G y j ≠ z j} := by
    rw [hammingDist, ← card_filter_add_card_filter_not (s := filter _ univ) (G i ·), filter_filter,
      filter_filter, add_comm]
    congr 2 <;> ext j <;> simp only [mem_filter, mem_univ, true_and] <;> tauto
  rw [key x, key (flipOn {i} x),
    show #{j | ¬ G i j ∧ syndrome G (flipOn {i} x) j ≠ z j} =
        #{j | ¬ G i j ∧ syndrome G x j ≠ z j} from
      congrArg card (Finset.ext fun j => by
        by_cases h : G i j <;> cases z j <;> simp [h, syndrome_flipOn]),
    show #{j | G i j ∧ syndrome G (flipOn {i} x) j ≠ z j} =
        #{j | G i j ∧ syndrome G x j = z j} from
      congrArg card (Finset.ext fun j => by
        by_cases h : G i j <;> cases z j <;> simp [h, syndrome_flipOn])]
  omega

/-- Flipping variable `i` exchanges its violated and satisfied neighbouring checks. -/
theorem card_unsat_flipOn_add (x : ι → Bool) (i : ι) :
    #(unsat G (flipOn {i} x)) + #{j | G i j ∧ syndrome G x j = true} =
      #(unsat G x) + #{j | G i j ∧ syndrome G x j = false} := by
  simpa [hammingDist, unsat, Bool.zero_eq_false] using hammingDist_syndrome_flip_add (G := G) x i 0

variable (G) in
/-- One local majority flip when a fixed error mask `z` toggles the reported checks. -/
def FaultyFlipStep (z : κ → Bool) (x y : ι → Bool) : Prop :=
  ∃ i, #{j | G i j ∧ syndrome G x j = z j} < #{j | G i j ∧ syndrome G x j ≠ z j} ∧
    y = flipOn {i} x

/-- With the zero error mask, `FaultyFlipStep` is the noiseless `FlipStep`. -/
@[simp] theorem faultyFlipStep_zero : FaultyFlipStep G 0 = FlipStep G :=
  funext fun _ => funext fun _ => by
    simp [FaultyFlipStep, FlipStep, IsFlippable, Bool.zero_eq_false]

/-- Original robustness bound for a fixed fault mask `z`. Starting at distance at most `k` from a
codeword `w` with `d(syndrome x, z) + |z| + d(x, w) < (2 α - c + 1) k`, every `t`-step trajectory
under `FaultyFlipStep G z` stays strictly inside distance `k`, drops the observed syndrome weight
by at least `t`, and any stuck endpoint satisfies `(4 α - 3 c) · d(y, w) ≤ 2 |z|`. -/
theorem faultyFlip_bounds {c k : ℕ} {α : ℝ} (hG : IsLeftBounded G c)
    (hE : IsVertexExpander G k α) {w x y : ι → Bool} (hw : w ∈ code G)
    (hx : hammingDist x w ≤ k) {z : κ → Bool}
    (hbudget : (hammingDist (syndrome G x) z : ℝ) + hammingNorm z + hammingDist x w <
      (2 * α - c + 1) * k)
    {t : ℕ} (hy : Relation.RelatesInSteps (FaultyFlipStep G z) x y t) :
    hammingDist y w < k ∧ t + hammingDist (syndrome G y) z ≤ hammingDist (syndrome G x) z ∧
      ((∀ u, ¬ FaultyFlipStep G z y u) →
        (4 * α - 3 * c) * hammingDist y w ≤ 2 * hammingNorm z) := by
  have hlt {u : ι → Bool} (huk : hammingDist u w ≤ k)
      (hub : (hammingDist (syndrome G u) z : ℝ) + hammingNorm z + hammingDist u w <
        (2 * α - c + 1) * k) : hammingDist u w < k := by
    by_contra! hge
    have heq : hammingDist u w = k := by omega
    have hu := hE.le_card_uniqueNeighbors hG heq.le
    change (2 * α - c) * (hammingDist u w : ℝ) ≤ _ at hu
    have hcount : #(uniqueNeighbors G {i | u i ≠ w i}) ≤
        hammingDist (syndrome G u) z + hammingNorm z :=
      ((card_le_card (uniqueNeighbors_subset_unsat (y := u) hw)).trans_eq
        (show #(unsat G u) = hammingDist (syndrome G u) 0 by
          simp [unsat, hammingDist, Bool.zero_eq_false])).trans
        (by simpa [hammingDist_zero_right] using hammingDist_triangle (syndrome G u) z 0)
    rw [heq] at hu hub
    cast_nlinarith [hcount]
  suffices h : hammingDist y w < k ∧
      t + hammingDist (syndrome G y) z ≤ hammingDist (syndrome G x) z ∧
      hammingDist y w + hammingDist (syndrome G y) z ≤
        hammingDist x w + hammingDist (syndrome G x) z from
    ⟨h.1, h.2.1, fun hstop => le_of_not_gt fun hfar =>
      let ⟨i, hi⟩ := exists_majority_of_faults hG hE hw h.1.le z hfar
      hstop _ ⟨i, hi, rfl⟩⟩
  induction hy with
  | refl => exact ⟨hlt hx hbudget, by simp, le_rfl⟩
  | tail b _ n _ hs ih =>
    obtain ⟨i, hi, rfl⟩ := hs
    obtain ⟨hd, hp, hpot⟩ := ih
    have he := hammingDist_syndrome_flip_add (G := G) b i z
    have hnext := hammingDist_flip_le_add_one b w i
    have hpot' : hammingDist (flipOn {i} b) w + hammingDist (syndrome G (flipOn {i} b)) z ≤
        hammingDist x w + hammingDist (syndrome G x) z := by omega
    exact ⟨hlt (by omega) (by cast_nlinarith [hpot']), by omega, hpot'⟩

/-- Flipping a flippable variable decreases the number of violated checks. -/
theorem card_unsat_flipOn_lt {x : ι → Bool} {i : ι} (h : IsFlippable G x i) :
    #(unsat G (flipOn {i} x)) < #(unsat G x) :=
  Nat.lt_of_add_lt_add_right <| lt_of_eq_of_lt (card_unsat_flipOn_add (G := G) x i)
    (Nat.add_lt_add_left h _)

/-- A move of the flip decoder decreases the number of violated checks. -/
theorem FlipStep.card_unsat_lt {x y : ι → Bool} (h : FlipStep G x y) :
    #(unsat G y) < #(unsat G x) :=
  h.elim fun _ ⟨hi, hy⟩ => hy ▸ card_unsat_flipOn_lt hi

/-- **Number of flips**: a run of `t` moves from `x` to `y` has `t + #unsat(y) ≤ #unsat(x)`. In
particular the flip decoder stops after at most `#unsat(x) ≤ c · d(x, w)` moves
(`card_unsat_le`), and at most the number of checks. -/
theorem add_card_unsat_le_of_relatesInSteps {x y : ι → Bool} {t : ℕ}
    (h : Relation.RelatesInSteps (FlipStep G) x y t) : t + #(unsat G y) ≤ #(unsat G x) := by
  induction h with
  | refl => simp
  | tail _ _ _ _ hstep ih => linarith [hstep.card_unsat_lt]

/-- **Invariant** [GuruswamiSharma2010, Lemma 6]. If `c · d(x, w) < (2 α - c) k`, every word
reached from `x` by moves of the flip decoder is at distance less than `k` from the codeword `w`
and violates at most as many checks as `x`. -/
theorem hammingDist_lt_and_card_unsat_le {c k : ℕ} {α : ℝ} (hG : IsLeftBounded G c)
    (hE : IsVertexExpander G k α) {x w : ι → Bool} (hw : w ∈ code G)
    (hx : c * hammingDist x w < (2 * α - c) * k)
    {y : ι → Bool} (hy : Relation.ReflTransGen (FlipStep G) x y) :
    hammingDist y w < k ∧ #(unsat G y) ≤ #(unsat G x) := by
  have hxk : hammingDist x w < k := by
    rcases k.eq_zero_or_pos with rfl | hk0
    · exact absurd hx (by simp only [Nat.cast_zero, mul_zero]; exact not_lt.2 (by positivity))
    by_contra! hk
    obtain ⟨i, -⟩ := card_pos.1 (hk0.trans_le hk)
    have hαc : α ≤ c :=
      (by simpa using hE {i} (by simp; omega) : α ≤ #(neighbors G {i})).trans
        (by exact_mod_cast (by simpa using card_neighbors_le hG {i}))
    cast_nlinarith [hk, hk0]
  obtain ⟨t, ht⟩ := hy.relatesInSteps
  have hcard : hammingDist (syndrome G x) 0 ≤ c * hammingDist x w := by
    simpa [hammingDist, unsat, Bool.zero_eq_false] using card_unsat_le hG hw
  obtain ⟨hdist, hsteps, -⟩ := faultyFlip_bounds hG hE hw hxk.le (z := 0)
    (by rw [hammingNorm_zero, Nat.cast_zero, add_zero]; cast_nlinarith [hcard, hxk])
    (faultyFlipStep_zero (G := G) ▸ ht)
  exact ⟨hdist, by
    simpa [hammingDist, unsat, Bool.zero_eq_false] using (Nat.le_add_left _ t).trans hsteps⟩

/-- **Correctness of flip decoding** [GuruswamiSharma2010, §1.1.1]. Under the hypotheses of
`exists_isFlippable` and `hammingDist_lt_and_card_unsat_le`, a word reached from `x` in which no
variable is flippable is the codeword `w`. -/
theorem eq_of_flip_stuck {c k : ℕ} {α : ℝ} (hG : IsLeftBounded G c)
    (hE : IsVertexExpander G k α) (hα : 3 * c < 4 * α) {x w : ι → Bool} (hw : w ∈ code G)
    (hx : c * hammingDist x w < (2 * α - c) * k) {y : ι → Bool}
    (hy : Relation.ReflTransGen (FlipStep G) x y) (hstuck : ∀ i, ¬ IsFlippable G y i) :
    y = w := by_contra fun hyw =>
  let ⟨i, hi⟩ :=
    exists_isFlippable hG hE hα hw hyw (hammingDist_lt_and_card_unsat_le hG hE hw hx hy).1.le
  hstuck i hi

/-- The flip decoder with pivot rule `pick`, run for at most `n` rounds: it flips the variable
returned by `pick` and stops when `pick` returns none. -/
def decode (pick : (ι → Bool) → Option ι) : ℕ → (ι → Bool) → ι → Bool
  | 0, x => x
  | n + 1, x =>
    match pick x with
    | none => x
    | some i => decode pick n (flipOn {i} x)

/-- `decode_eq` for every word reached from `x`. -/
theorem decode_eq_of_reflTransGen {c k : ℕ} {α : ℝ} (hG : IsLeftBounded G c)
    (hE : IsVertexExpander G k α) (hα : 3 * c < 4 * α) {x w : ι → Bool} (hw : w ∈ code G)
    (hx : c * hammingDist x w < (2 * α - c) * k) {pick : (ι → Bool) → Option ι}
    (hpick : IsFlipRule G pick) (n : ℕ) :
    ∀ y, Relation.ReflTransGen (FlipStep G) x y → #(unsat G y) ≤ n → decode pick n y = w := by
  intro y hy hn
  fun_induction decode pick n y with
  | case1 y =>
    exact eq_of_flip_stuck hG hE hα hw hx hy fun i hi => by
      have := card_unsat_flipOn_lt hi
      omega
  | case2 n y hp => exact eq_of_flip_stuck hG hE hα hw hx hy ((hpick y).2 hp)
  | case3 n y i hp ih =>
    have hi := (hpick y).1 i hp
    exact ih (hy.tail ⟨i, hi, rfl⟩) (by have := card_unsat_flipOn_lt hi; omega)

/-- **Flip decoding** [SipserSpielman1996] [GuruswamiSharma2010, §1.1]. If left degrees are at
most `c`, sets of at most `k` variables expand by `α` with `3 c < 4 α`, `w` is a codeword and
`c · d(x, w) < (2 α - c) k`, then the flip decoder with any pivot rule, run for any number
`n ≥ #unsat(x)` of rounds, returns `w`. Since `#unsat(x) ≤ c · d(x, w)` (`card_unsat_le`),
`n = c · d(x, w)` rounds suffice. -/
theorem decode_eq {c k : ℕ} {α : ℝ} (hG : IsLeftBounded G c)
    (hE : IsVertexExpander G k α) (hα : 3 * c < 4 * α) {x w : ι → Bool} (hw : w ∈ code G)
    (hx : c * hammingDist x w < (2 * α - c) * k) {pick : (ι → Bool) → Option ι}
    (hpick : IsFlipRule G pick) {n : ℕ} (hn : #(unsat G x) ≤ n) : decode pick n x = w :=
  decode_eq_of_reflTransGen hG hE hα hw hx hpick n x .refl hn

/-- **Flip decoding up to half the expansion radius.** If left degrees are at most `c`, sets of at
most `k > 0` variables expand by `α` with `3 c < 4 α` (`ε < 1 / 4` for `α = c (1 - ε)`), and
`x` differs from the codeword `w` in at most `k / 2` positions, then the flip decoder with any
pivot rule recovers `w` within `c · d(x, w)` rounds. -/
theorem decode_eq_of_two_mul_le {c k : ℕ} {α : ℝ} (hG : IsLeftBounded G c)
    (hE : IsVertexExpander G k α) (hα : 3 * c < 4 * α) (hk : 0 < k) {x w : ι → Bool}
    (hw : w ∈ code G) (hx : 2 * hammingDist x w ≤ k) {pick : (ι → Bool) → Option ι}
    (hpick : IsFlipRule G pick) : decode pick (c * hammingDist x w) x = w :=
  decode_eq hG hE hα hw
    (by cast_nlinarith [hx, hk, Nat.cast_nonneg (α := ℝ) c])
    hpick (card_unsat_le hG hw)

end Cslib.BitString.ExpanderCode
