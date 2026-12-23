/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Crypto.Computational.NaorYungUOWHF
public import CslibFrontier.Crypto.Computational.TargetCollisionResistant.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security of Naor–Yung universal one-way hash functions

Provides an unconditional end-to-end concrete inequality for `naorYungHash`, conditional
resource-indexed (`Game.SuccWithin`) transfer steps, and quantitative sharpness counterexamples
over `CslibFrontier.Crypto.Computational.NaorYungUOWHF`.

## Cost models and scope

* **Unconditional inequality vs. conditional transfer steps (`#4088`, `#5285`):**
  `succProbability_targetCollisionGame_naorYungHash_le` states the unconditional per-adversary
  concrete inequality composing the tree, cascade, and single-step Naor–Yung reductions. By
  contrast, every `..._of_reduction` theorem below is a **conditional concrete transfer step**, not
  a self-contained concrete security reduction: each takes a caller-supplied resource map `mapRes`
  and admissibility assumption (`hwithin` / `hTarget`) rather than deriving concrete machine
  runtimes and encoded program sizes. Asymptotic uniform strict-PPT certificates are established via
  `isPPT_naorYungStepInverter`, `isPPT_naorYungCascadeAdversary`, and `isPPT_naorYungHashInverter`.
  Subject to `#5285`, do not instantiate `Within` predicates with asymptotic `IsPPT` / `IsOraclePPT`
  or with unbounded-control predicates (such as `Game.WithinUnboundedControlTime` /
  `ComputesInTime`, which omit control-state count, work-tape count, and transition-table size);
  computational instantiations must restrict encoded machine/circuit descriptions.
* **Negated refutations:** Combine the sharpness lower bounds/equalities below with the generic
  `Game.SuccWithin.not_of_lt` lemma in `CslibFrontier/Crypto/Game/Concrete.lean`.

## Main definitions

* `Cslib.Crypto.naorYungHashInverter`: end-to-end inverter composing `uowhfTreeAdversary`,
  `naorYungCascadeAdversary`, and `naorYungStepInverter` for `naorYungHash`.
* `Cslib.Crypto.naorYungStepInvertBreak`: explicit two-stage target-collision breaker for
  `naorYungStep f` given a right inverse `inv` of `f`.
* `Cslib.Crypto.naorYungStepHeadFlipFinder`: explicit two-stage strict-PPT target-collision breaker
  for `naorYungStep f` when `f` collapses `0^{n+2}` and `flipHeadBit (0^{n+2})`.

## Main results

* `Cslib.Crypto.succWithin_targetCollisionGame_naorYungStep_of_reduction`: conditional single-step
  Naor–Yung concrete transfer step (`#4088`, `#5285`).
* `Cslib.Crypto.succWithin_targetCollisionGame_naorYungCompression_of_reduction`: conditional
  cascade-compression concrete transfer step with loss `dyadicSize (n + 1)` (`#4088`, `#5285`).
* `Cslib.Crypto.isPPT_naorYungHashInverter`: uniform strict-PPT certificate for
  `naorYungHashInverter`.
* `Cslib.Crypto.succProbability_targetCollisionGame_naorYungHash_le`: unconditional end-to-end
  concrete success-probability bound for `(naorYungHash hf).eval` inside the `< 2 ^ n` capacity
  regime.
* `Cslib.Crypto.succWithin_targetCollisionGame_naorYungHash_of_reduction`: conditional end-to-end
  `Game.SuccWithin` concrete transfer step for `(naorYungHash hf).eval` (`#4088`, `#5285`).
* `Cslib.Crypto.isPPT_naorYungStepInvertBreak`,
  `Cslib.Crypto.succProbability_targetCollisionGame_naorYungStep_invertBreak_ge`: quantitative
  `1 - 1 / 2 ^ (n + 2)` attack on `naorYungStep f` for right-invertible `f`.
* `Cslib.Crypto.isPPT_naorYungStepHeadFlipFinder`,
  `Cslib.Crypto.succProbability_targetCollisionGame_naorYungStep_headFlip_eq_one`: exact
  probability-`1` attack on `naorYungStep f` when `f` collapses the leading bit of `0^{n+2}`.

## References

* [M. Naor, M. Yung, *Universal One-Way Hash Functions and their Cryptographic
  Applications*][NaorYung1989], Section 3.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 6.4.3.2.
-/

public section

namespace Cslib.Crypto

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Unconditional bound and conditional `Game.SuccWithin` transfers (`..._of_reduction`) -/

/-- **Conditional concrete transfer step (not a self-contained concrete reduction; `#4088`,
`#5285`)**: for any length-preserving bijection `f`, transfers a `Game.SuccWithin` bound
`(InvWithin, ε)` on `inversionGame f` to `naorYungStep f` with loss `1`, error `0`, and challenge
length shifted to `n + 2`, assuming the caller-supplied resource map `mapRes` and admissibility
premise `hwithin` for `naorYungStepInverter f A`. Computational callers must use `Within` predicates
that bound encoded machine descriptions rather than unbounded-control step predicates or asymptotic
`IsPPT`. -/
theorem succWithin_targetCollisionGame_naorYungStep_of_reduction
    {f : List Bool → List Bool} (hf_len : ∀ w, (f w).length = w.length)
    (hf_bij : Function.Bijective f)
    {InvResource TargetResource : Type*}
    {InvWithin : ℕ → InvResource → Inverter → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → InvResource → ℝ≥0}
    (hInv : Game.SuccWithin (fun I m => ProbComp.eval (inversionGame f I m)) InvWithin ε)
    (mapRes : ℕ → TargetResource → InvResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      InvWithin (n + 2) (mapRes n r) (naorYungStepInverter f A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (fun m => m + 2) (naorYungStep f)
          (fun m w => w.length == m + 2) A n))
      TargetWithin (fun n r => ε (n + 2) (mapRes n r)) := by
  intro n r A hw
  refine (succProbability_targetCollisionGame_naorYungStep_le hf_len hf_bij A n).trans ?_
  exact hInv (n + 2) (mapRes n r) (naorYungStepInverter f A) (hwithin n r A hw)

/-- **Conditional concrete transfer step (not a self-contained concrete reduction; `#4088`,
`#5285`)**: transfers a `Game.SuccWithin` bound `(StepWithin, ε)` on `naorYungStep f` to
`naorYungCompressionEval f` with multiplicative loss `dyadicSize (n + 1)`, assuming the
caller-supplied resource map `mapRes` and admissibility premise `hwithin` for
`naorYungCascadeAdversary f A`. Computational callers must use `Within` predicates that bound
encoded machine descriptions rather than unbounded-control step predicates or asymptotic `IsPPT`. -/
theorem succWithin_targetCollisionGame_naorYungCompression_of_reduction
    {f : List Bool → List Bool}
    {StepResource TargetResource : Type*}
    {StepWithin : ℕ → StepResource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → StepResource → ℝ≥0}
    (hStep : Game.SuccWithin
      (fun S n => ProbComp.eval
        (targetCollisionGame (fun m => m + 2) (naorYungStep f)
          (fun m w => w.length == m + 2) S n))
      StepWithin ε)
    (mapRes : ℕ → TargetResource → StepResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      StepWithin n (mapRes n r) (naorYungCascadeAdversary f A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * (m + 2)) (naorYungCompressionEval f)
          (fun m x => x.length == 2 * (m + 1)) A n))
      TargetWithin (fun n r => (dyadicSize (n + 1) : ℝ≥0) * ε n (mapRes n r)) := by
  have hred := Game.SuccWithin.of_reduction hStep
    (naorYungCascadeAdversary f) mapRes (fun n _ => (dyadicSize (n + 1) : ℝ≥0)) (fun _ _ => 0)
    hwithin fun n _ A _ => by
      rw [add_zero]
      exact succProbability_targetCollisionGame_naorYungCompressionEval_le A n
  exact hred.mono fun _ _ => by simp only [add_zero, le_rfl]

/-- End-to-end inverter composing `uowhfTreeAdversary`, `naorYungCascadeAdversary`, and
`naorYungStepInverter` for `(naorYungHash hf).eval` at block cap `maxBlocks`. -/
@[expose]
noncomputable def naorYungHashInverter
    (f : List Bool → List Bool) (maxBlocks : ℕ → ℕ)
    (adversary : TargetCollisionFinder) : Inverter :=
  naorYungStepInverter f
    (naorYungCascadeAdversary f
      (uowhfTreeAdversary (naorYungCompressionEval f)
        (fun m => (m + 1) * (m + 2)) (fun m => m + 1) maxBlocks adversary))

/-- `naorYungHashInverter` is uniformly strict PPT whenever `f` and `maxBlocks` are computable in
plain polynomial time and `adversary` is strict PPT. -/
theorem isPPT_naorYungHashInverter
    {f : List Bool → List Bool} {maxBlocks : ℕ → ℕ} {adversary : TargetCollisionFinder}
    (hf : ComputableInPolyTime f encBits encBits)
    (hmaxBlocks : ComputableInPolyTime maxBlocks encUnary encUnary)
    (ha : adversary.IsPPT) :
    IsPPT encBits (naorYungHashInverter f maxBlocks adversary) :=
  isPPT_naorYungStepInverter hf
    (isPPT_naorYungCascadeAdversary hf
      (isPPT_uowhfTreeAdversary (computableInPolyTime_naorYungCompressionEval hf)
        (by realize_ppt) (by realize_ppt) hmaxBlocks ha))

/-- **Unconditional end-to-end concrete Naor–Yung inequality**: for every length-preserving
bijection `f` with polynomial-time certificate `hf`, every `n` with `1 ≤ maxBlocks n < 2 ^ n`
(forcing `1 ≤ n`), and every `TargetCollisionFinder` `A` obeying `WithinMsgLen` for
`(maxBlocks n, 2 ^ n - 1)`, `A`'s target-collision probability against `naorYungHash hf` is at most
`dyadicSize ((n + 1) * maxBlocks n) * dyadicSize (n + 1)` times the inversion probability of
`naorYungHashInverter f maxBlocks A` at length `n + 2`. -/
theorem succProbability_targetCollisionGame_naorYungHash_le
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    (hf_len : ∀ w, (f w).length = w.length) (hf_bij : Function.Bijective f)
    {maxBlocks : ℕ → ℕ} (A : TargetCollisionFinder) {n : ℕ}
    (hB : 1 ≤ maxBlocks n) (hmax_lt : maxBlocks n < 2 ^ n)
    (hlen : A.WithinMsgLen (naorYungHash hf).keyLen n (maxBlocks n, 2 ^ n - 1)) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (naorYungHash hf).keyLen (naorYungHash hf).eval
          (fun _ _ => true) A n)) ≤
      (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) * (dyadicSize (n + 1) : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval (inversionGame f (naorYungHashInverter f maxBlocks A) (n + 2))) := by
  have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let htreeAdv := uowhfTreeAdversary (naorYungCompressionEval f)
    (fun m => (m + 1) * (m + 2)) (fun m => m + 1) maxBlocks A
  have htree := succProbability_targetCollisionGame_uowhfTreeHash_le
    (h := naorYungCompressionEval f)
    (keyLen := fun m => (m + 1) * (m + 2)) (blockLen := fun m => m + 1)
    (maxBlocks := maxBlocks) A n (Nat.le_succ n) hB
    (fun k x _ _ => length_naorYungCompressionEval f n k x)
    (fun choice hc => ⟨hlen.1 choice hc, (hlen.1 choice hc).trans_lt hmax_lt⟩)
    (fun choice hc K hK m₁ hm => (hlen.2 choice hc K hK m₁ hm).trans_lt (by omega))
  have hcomp := succProbability_targetCollisionGame_naorYungCompressionEval_le (f := f) htreeAdv n
  have hstep := succProbability_targetCollisionGame_naorYungStep_le hf_len hf_bij
    (naorYungCascadeAdversary f htreeAdv) n
  calc Game.succProbability
        (ProbComp.eval
          (targetCollisionGame (naorYungHash hf).keyLen (naorYungHash hf).eval
            (fun _ _ => true) A n))
      ≤ (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) *
          Game.succProbability
            (ProbComp.eval
              (targetCollisionGame (fun m => (m + 1) * (m + 2)) (naorYungCompressionEval f)
                (fun m x => x.length == 2 * (m + 1)) htreeAdv n)) := htree
    _ ≤ (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) *
          ((dyadicSize (n + 1) : ℝ≥0) *
            Game.succProbability
              (ProbComp.eval (inversionGame f (naorYungHashInverter f maxBlocks A) (n + 2)))) :=
        mul_le_mul_of_nonneg_left
          (hcomp.trans (mul_le_mul_of_nonneg_left hstep zero_le)) zero_le
    _ = _ := (mul_assoc _ _ _).symm

/-- **Conditional concrete transfer step (not a self-contained concrete security statement of
[NaorYung1989], Section 3; `#4088`, `#5285`)**: wraps
`succProbability_targetCollisionGame_naorYungHash_le` to transfer a `Game.SuccWithin` bound
`(InvWithin, ε)` on `inversionGame f` to `(naorYungHash hf).eval` with combined multiplicative loss
`dyadicSize ((n + 1) * maxBlocks n) * dyadicSize (n + 1)` and challenge length `n + 2`, assuming
the caller-supplied resource map `mapRes` and admissibility premise `hTarget` (including message-
length compliance below `2 ^ n` and `InvWithin` membership of `naorYungHashInverter f maxBlocks A`).
Computational callers must use `Within` predicates that bound encoded machine descriptions rather
than unbounded-control step predicates or asymptotic `IsPPT`. -/
theorem succWithin_targetCollisionGame_naorYungHash_of_reduction
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    (hf_len : ∀ w, (f w).length = w.length) (hf_bij : Function.Bijective f)
    {maxBlocks : ℕ → ℕ}
    (hmax : ∀ n, 1 ≤ n → 1 ≤ maxBlocks n ∧ maxBlocks n < 2 ^ n)
    {InvResource TargetResource : Type*}
    {InvWithin : ℕ → InvResource → Inverter → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → InvResource → ℝ≥0}
    (hInv : Game.SuccWithin (fun I m => ProbComp.eval (inversionGame f I m)) InvWithin ε)
    (mapRes : ℕ → TargetResource → InvResource)
    (hTarget : ∀ n r A, TargetWithin n r A →
      1 ≤ n ∧
      A.WithinMsgLen (naorYungHash hf).keyLen n (maxBlocks n, 2 ^ n - 1) ∧
      InvWithin (n + 2) (mapRes n r) (naorYungHashInverter f maxBlocks A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (naorYungHash hf).keyLen (naorYungHash hf).eval
          (fun _ _ => true) A n))
      TargetWithin
      (fun n r =>
        (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) * (dyadicSize (n + 1) : ℝ≥0) *
          ε (n + 2) (mapRes n r)) := by
  intro n r A hw
  obtain ⟨hn, hlen, hinvW⟩ := hTarget n r A hw
  obtain ⟨hB, hmax_lt⟩ := hmax n hn
  exact (succProbability_targetCollisionGame_naorYungHash_le hf hf_len hf_bij A hB hmax_lt
    hlen).trans (mul_le_mul_of_nonneg_left (hInv (n + 2) (mapRes n r) _ hinvW) zero_le)

/-! ### Quantitative sharpness against non-one-way and non-injective `f` -/

/-- Explicit two-stage target-collision breaker for `naorYungStep f` using a right inverse `inv`:
Stage 1 commits to `0^{n+2}`, and Stage 2 outputs `inv (f (0^{n+2}) ⊕ δ)`. -/
@[expose]
def naorYungStepInvertBreak (f inv : List Bool → List Bool) : TargetCollisionFinder where
  choose n := pure (List.replicate (n + 2) false, [])
  find n _ δ := pure (inv (BitString.listXor (n + 2) [f (List.replicate (n + 2) false), δ]))

/-- `naorYungStepInvertBreak f inv` is uniformly strict PPT whenever `f` and `inv` are computable
in plain polynomial time. -/
theorem isPPT_naorYungStepInvertBreak
    {f inv : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hinv : ComputableInPolyTime inv encBits encBits) :
    (naorYungStepInvertBreak f inv).IsPPT where
  choose := by realize_ppt [naorYungStepInvertBreak]
  find := by realize_ppt [naorYungStepInvertBreak]

private theorem naorYungStepInvertBreak_wins_nonzero
    {f inv : List Bool → List Bool} {n : ℕ}
    (hinv : ∀ y, y.length = n + 2 → f (inv y) = y ∧ (inv y).length = n + 2)
    {δ : List Bool} (hδ_len : δ.length = n + 2)
    (hδ_nz : δ ≠ List.replicate (n + 2) false) :
    isCollision (naorYungStep f n) (fun m w => w.length == m + 2) n δ
      (List.replicate (n + 2) false)
      (inv (BitString.listXor (n + 2) [f (List.replicate (n + 2) false), δ])) = true := by
  let w₀ := List.replicate (n + 2) false
  let y₀ := BitString.listRow (n + 2) 0 (f w₀)
  let y := BitString.listXor (n + 2) [f w₀, δ]
  let w₁ := inv y
  have hy_len : y.length = n + 2 := BitString.length_listXor (n + 2) [f w₀, δ]
  have hrow (u : List Bool) (hu : u.length = n + 2) : BitString.listRow (n + 2) 0 u = u := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList hu]
  obtain ⟨hfw₁, hw₁_len⟩ := hinv y hy_len
  have hbit : ∃ i < n + 2, δ.getD i false = true := by
    obtain ⟨i, hi, hxi⟩ :=
      BitString.exists_getD_listXor_pair_of_ne hδ_len List.length_replicate hδ_nz
    rw [BitString.getD_listXor_pair (n + 2) δ w₀ i hi] at hxi
    exact ⟨i, hi, by simpa [w₀, List.getD_eq_getElem?_getD, hi] using hxi⟩
  have hp_lt : naorYungPivot (n + 2) δ < n + 2 := naorYungPivot_lt (by omega) δ
  have hp_true : δ.getD (naorYungPivot (n + 2) δ) false = true :=
    getD_naorYungPivot_of_exists hbit
  have hy_ne_y₀ : y ≠ y₀ := by
    intro heq
    rcases hbit with ⟨i, hi, hi_true⟩
    have hget := congrArg (fun l => l.getD i false) heq
    rw [BitString.getD_listXor_pair (n + 2) (f w₀) δ i hi,
      BitString.getD_listRow_zero (n + 2) (f w₀) i hi, hi_true] at hget
    cases (f w₀).getD i false <;> simp at hget
  have hw_ne : w₀ ≠ w₁ := fun heq => hy_ne_y₀ <| by
    have hfw : f w₀ = y := (congrArg f heq).trans hfw₁
    simpa [y₀, hfw] using (hrow y hy_len).symm
  have hy_xor : BitString.listXor (n + 2) [y, δ] = y₀ := by
    rw [BitString.listXor_pair_comm (n + 2) y δ]
    dsimp only [y]
    rw [BitString.listXor_pair_comm (n + 2) (f w₀) δ, BitString.listXor_pair_self_left,
      ← BitString.listRow_zero]
  have hy₀_xor : BitString.listXor (n + 2) [y₀, δ] = y := by
    refine List.ext_getElem (by simp [y]) fun i hi _ => ?_
    have hi' : i < n + 2 := by simpa only [BitString.length_listXor] using hi
    rw [List.getElem_eq_getD false, List.getElem_eq_getD false]
    exact (BitString.getD_listXor_pair (n + 2) y₀ δ i hi').trans
      ((congrArg (· ^^ δ.getD i false) (BitString.getD_listRow_zero (n + 2) (f w₀) i hi')).trans
        (BitString.getD_listXor_pair (n + 2) (f w₀) δ i hi').symm)
  have hcanon_eq : naorYungCanon (n + 2) δ (f w₀) = naorYungCanon (n + 2) δ y := by
    have hy_bit : y.getD (naorYungPivot (n + 2) δ) false =
        !(y₀.getD (naorYungPivot (n + 2) δ) false) := by
      rw [BitString.getD_listXor_pair (n + 2) (f w₀) δ _ hp_lt, hp_true, Bool.xor_true,
        BitString.getD_listRow_zero (n + 2) (f w₀) _ hp_lt]
    simp only [naorYungCanon, hrow y hy_len, show BitString.listRow (n + 2) 0 (f w₀) = y₀ from rfl,
      hy_bit]
    cases y₀.getD (naorYungPivot (n + 2) δ) false <;> simp [y, hy_xor, hy₀_xor]
  rw [isCollision_eq_true_iff]
  refine ⟨beq_iff_eq.mpr List.length_replicate, beq_iff_eq.mpr hw₁_len, hw_ne, ?_⟩
  change naorYungStep f n δ w₀ = naorYungStep f n δ w₁
  rw [naorYungStep, naorYungStep, hrow w₀ List.length_replicate, hrow w₁ hw₁_len, hfw₁]
  dsimp only [naorYungShrink]
  rw [hcanon_eq]

/-- **Quantitative failure of `naorYungStep` on invertible `f`**: whenever `inv` right-inverts `f`
on `(n + 2)`-bit words, `naorYungStepInvertBreak f inv` wins `targetCollisionGame` with
probability at least `1 - 1 / 2 ^ (n + 2)`. Combine with `Game.SuccWithin.not_of_lt` to refute any
admitting `(Within, ε)` with `ε n r < 1 - 1 / 2 ^ (n + 2)`. -/
theorem succProbability_targetCollisionGame_naorYungStep_invertBreak_ge
    {f inv : List Bool → List Bool} {n : ℕ}
    (hinv : ∀ y, y.length = n + 2 → f (inv y) = y ∧ (inv y).length = n + 2) :
    1 - (1 : ℝ≥0) / (2 ^ (n + 2) : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval
          (targetCollisionGame (fun m => m + 2) (naorYungStep f)
            (fun m w => w.length == m + 2) (naorYungStepInvertBreak f inv) n)) := by
  let z := List.replicate (n + 2) false
  let pred (δ : List Bool) : Bool :=
    isCollision (naorYungStep f n) (fun m w => w.length == m + 2) n δ z
      (inv (BitString.listXor (n + 2) [f z, δ]))
  have hgame :
      ProbComp.eval
        (targetCollisionGame (fun m => m + 2) (naorYungStep f)
          (fun m w => w.length == m + 2) (naorYungStepInvertBreak f inv) n) =
        (BitString.uniformList (n + 2)).map pred := by
    simp only [targetCollisionGame, naorYungStepInvertBreak, ProbComp.eval_bind, ProbComp.eval_pure,
      pure_bind, BitString.eval_sampleList, PMF.map]
    rfl
  have hone := Probability.PMF.apply_true_add_apply_false ((BitString.uniformList (n + 2)).map pred)
  have hfalse_le :
      ((BitString.uniformList (n + 2)).map pred) false ≤ (1 : ℝ≥0∞) / 2 ^ (n + 2) := by
    refine le_trans (PMF.map_apply_le_toOuterMeasure (s := {z}) _ _ _
      fun δ hmem hpred => by_contra fun hδ => Bool.noConfusion <| hpred.symm.trans <|
        naorYungStepInvertBreak_wins_nonzero hinv
          (BitString.length_of_mem_support_uniformList hmem) hδ) ?_
    simpa [PMF.toOuterMeasure_apply_singleton] using BitString.uniformList_apply_le (n + 2) z
  have hfalse_nn :
      (((BitString.uniformList (n + 2)).map pred) false).toNNReal ≤
        (1 : ℝ≥0) / (2 ^ (n + 2) : ℝ≥0) := by
    ennreal_to_nnreal using hfalse_le
  have hsum_nn :
      (((BitString.uniformList (n + 2)).map pred) true).toNNReal +
        (((BitString.uniformList (n + 2)).map pred) false).toNNReal = 1 := by
    ennreal_to_nnreal using hone
  rw [hgame, Game.succProbability]
  exact tsub_le_iff_right.mpr (hsum_nn.symm.trans_le (add_le_add le_rfl hfalse_nn))

/-- Explicit two-stage strict-PPT breaker for `naorYungStep f` when `f` collapses the leading bit:
Stage 1 commits to `0^{n+2}` and Stage 2 outputs `flipHeadBit (0^{n+2})`. -/
@[expose]
def naorYungStepHeadFlipFinder : TargetCollisionFinder where
  choose n := pure (List.replicate (n + 2) false, [])
  find n _ _ := pure (flipHeadBit (List.replicate (n + 2) false))

/-- `naorYungStepHeadFlipFinder` is uniformly strict PPT in both stages. -/
theorem isPPT_naorYungStepHeadFlipFinder : naorYungStepHeadFlipFinder.IsPPT where
  choose := by realize_ppt [naorYungStepHeadFlipFinder]
  find := by realize_ppt [naorYungStepHeadFlipFinder]

/-- Whenever `f` satisfies `f (flipHeadBit (0^{n+2})) = f (0^{n+2})` (for example `ignoreHeadBit g`
for a one-way permutation `g`), `naorYungStepHeadFlipFinder` wins `targetCollisionGame` against
`naorYungStep f` with probability `1` at `n`. Combine with `Game.SuccWithin.not_of_lt` to refute any
admitting `(Within, ε)` with `ε n r < 1`. -/
theorem succProbability_targetCollisionGame_naorYungStep_headFlip_eq_one
    {f : List Bool → List Bool} {n : ℕ}
    (hcol : f (flipHeadBit (List.replicate (n + 2) false)) =
      f (List.replicate (n + 2) false)) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => m + 2) (naorYungStep f)
          (fun m w => w.length == m + 2) naorYungStepHeadFlipFinder n)) = 1 := by
  let w₀ := List.replicate (n + 2) false
  let w₁ := flipHeadBit w₀
  have hw₀_len : w₀.length = n + 2 := List.length_replicate
  have hw₁_len : w₁.length = n + 2 :=
    (length_flipHeadBit_of_ne_nil (List.ne_nil_of_length_pos (by omega))).trans hw₀_len
  have hrow₀ : BitString.listRow (n + 2) 0 w₀ = w₀ := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList hw₀_len]
  have hrow₁ : BitString.listRow (n + 2) 0 w₁ = w₁ := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList hw₁_len]
  rw [Game.succProbability_eq_one_iff]
  simp only [targetCollisionGame, naorYungStepHeadFlipFinder, ProbComp.eval_bind,
    ProbComp.eval_pure, pure_bind, BitString.eval_sampleList]
  trans (BitString.uniformList (n + 2)).bind fun _ => PMF.pure true
  · refine PMF.bind_congr_on_support _ _ _ fun δ _ => ?_
    congr 1
    rw [isCollision_eq_true_iff]
    refine ⟨beq_iff_eq.mpr hw₀_len, beq_iff_eq.mpr hw₁_len, (flipHeadBit_ne_self w₀).symm, ?_⟩
    change naorYungStep f n δ w₀ = naorYungStep f n δ w₁
    rw [naorYungStep, naorYungStep, hrow₀, hrow₁, hcol]
  · exact PMF.bind_const _ _

end Cslib.Crypto
