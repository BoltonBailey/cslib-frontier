/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.TargetCollisionResistant
public import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Naor–Yung universal one-way hash functions from one-way permutations

Naor and Yung ([NaorYung1989], Section 3; §§2.1–2.3 in the March 13, 1995 manuscript revision;
see also [Goldreich2004], Section 6.4.3.2, June 2003 chapter draft Construction 6.4.20 and
Proposition 6.4.21) construct a universal one-way (target collision-resistant) hash family from any
one-way permutation `f` without collision-free trapdoors.
This module is about that hash construction only. It is not the Naor–Yung public-key encryption
scheme secure against non-adaptive chosen-ciphertext attacks (CCA1), which comes from a different
paper and which the library does not formalize.
Rather than pairing `f` with an `(m - 1) × m` affine/Toeplitz universal hash, this module uses a
direct `{0, δ}`-coset pivot-deletion quotient on `m`-bit shift keys `δ` so that the single-step
reduction has exact loss `1` and zero additive error:

1. **One-bit quotient (`m → m - 1`)**: given a shift `δ ∈ {0, 1}^m` whose first `true` coordinate is
   `p < m` (`0` when `δ = 0^m`), quotient `{0, 1}^m` by `{0, δ}` by XORing with `δ` whenever bit `p`
   is `true` (`naorYungCanon`) and deleting bit `p` (`naorYungShrink`). When `δ ≠ 0^m`, every
   nontrivial collision `y₀ ≠ y₁` under `naorYungShrink m δ` forces `y₁ = y₀ ⊕ δ`.
2. **Single-step `(n + 2) → (n + 1)` UOWHF (`naorYungStep f`)**: composing `f` on `(n + 2)`-bit
   inputs with `naorYungShrink (n + 2) δ` yields a `1`-bit shrinking target collision-resistant
   family. Given a random challenge `y = f x*` in `inversionGame f _ (n + 2)` and the adversary's
   committed target `w₀`, planting `δ := f w₀ ⊕ y` produces an exact uniform `(n + 2)`-bit key, and
   any valid target collision `w₁ ≠ w₀` satisfies either `f w₀ = y` (`δ = 0^{n+2}`) or
   `f w₁ = f w₀ ⊕ δ = y` (`δ ≠ 0^{n+2}`), inverting `y` with security loss `1`.
3. **Iterated `2(n + 1) → (n + 1)` compression (`naorYungCompression`) and arbitrary-length hashing
   (`naorYungHash`)**: cascading `n + 1` steps with independent `(n + 2)`-bit subkeys compresses
   `2(n + 1)` bits to `n + 1` bits (`KeyedCompressionFamily`), and composing with
   `KeyedCompressionFamily.treeHash` yields an unrestricted target collision-resistant
   `KeyedHashFamily` on all `List Bool` (within `treeHash`'s `< 2 ^ n` finite-parameter tree
   capacity, which covers all strict-PPT adversaries asymptotically).

## Main definitions

* `Cslib.Crypto.naorYungPivot`, `Cslib.Crypto.naorYungCanon`, `Cslib.Crypto.naorYungShrink`:
  pivot index, canonical `{0, δ}`-coset representative, and `(m) → (m - 1)` quotient map.
* `Cslib.Crypto.naorYungStep`, `Cslib.Crypto.naorYungStepInverter`: single-step `(n + 2) → (n + 1)`
  hash from a permutation `f` and its zero-loss reduction to `inversionGame`.
* `Cslib.Crypto.naorYungCascade`, `Cslib.Crypto.naorYungCompressionEval`,
  `Cslib.Crypto.naorYungCompression`: `(n + 1)`-step `2(n + 1) → (n + 1)` `KeyedCompressionFamily`.
* `Cslib.Crypto.naorYungCascadeInput`, `Cslib.Crypto.naorYungCascadeAdversary`: step-input
  extractor and planted-subkey reduction from `naorYungCompression` to `naorYungStep`.
* `Cslib.Crypto.naorYungHash`: unrestricted `KeyedHashFamily` on `List Bool` obtained via
  `KeyedCompressionFamily.treeHash`.

## Main results

* `Cslib.Crypto.naorYungShrink_collision_eq_listXor`: every distinct `m`-bit collision under a
  nonzero shift `δ` satisfies `y₁ = BitString.listXor m [y₀, δ]`.
* `Cslib.Crypto.succProbability_targetCollisionGame_naorYungStep_le`: single-step target-collision
  success at parameter `n` is bounded by `inversionGame` success at length `n + 2`.
* `Cslib.Crypto.OneWayPermutation.targetCollisionResistantOn_naorYungStep`: `naorYungStep f` is
  target collision-resistant on `(n + 2)`-bit inputs whenever `f` is a `OneWayPermutation`.
* `Cslib.Crypto.exists_naorYungCascadeInput_collision`,
  `Cslib.Crypto.succProbability_targetCollisionGame_naorYungCompressionEval_le`: deterministic
  step-collision extraction and `dyadicSize (n + 1)` reduction bound for `naorYungCompressionEval`.
* `Cslib.Crypto.OneWayPermutation.targetCollisionResistant_naorYungCompression`,
  `Cslib.Crypto.OneWayPermutation.targetCollisionResistant_naorYungHash`,
  `Cslib.Crypto.OneWayPermutation.exists_targetCollisionResistant_keyedHashFamily`: every
  `OneWayPermutation` yields a target collision-resistant `KeyedCompressionFamily` and unrestricted
  `KeyedHashFamily`.

## References

* [M. Naor, M. Yung, *Universal One-Way Hash Functions and their Cryptographic
  Applications*][NaorYung1989], Section 3 in the 1989 proceedings; §§2.1–2.3 (Lemma 2.1/Theorem 1,
  Lemma 2.2, and succinct block hashing) in the March 13, 1995 manuscript revision.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 6.4.3.2 (Constructions 6.4.20–6.4.26 and Propositions 6.4.21–6.4.27 in the June 2003
  chapter draft).
-/

public section

namespace Cslib.Crypto

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### One-bit coset quotient `m → m - 1` -/

/-- First coordinate `< m` at which `δ` is `true`, defaulting to `0` when the `m`-bit prefix of `δ`
is all `false`. -/
@[expose]
def naorYungPivot (m : ℕ) (δ : List Bool) : ℕ :=
  ((List.range m).filter (fun i => δ.getD i false)).headD 0

theorem naorYungPivot_lt {m : ℕ} (hm : 1 ≤ m) (δ : List Bool) :
    naorYungPivot m δ < m := by
  unfold naorYungPivot
  rcases h : (List.range m).filter (fun i => δ.getD i false) with _ | ⟨a, _⟩
  · simpa only [List.headD_nil] using Nat.pos_of_ne_zero (by omega)
  · exact List.mem_range.mp (List.mem_of_mem_filter (h ▸ List.mem_cons_self ..))

theorem getD_naorYungPivot_of_exists {m : ℕ} {δ : List Bool}
    (h : ∃ i < m, δ.getD i false = true) :
    δ.getD (naorYungPivot m δ) false = true := by
  obtain ⟨i, hi_lt, hi_true⟩ := h
  have hmem : i ∈ (List.range m).filter (fun j => δ.getD j false) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hi_lt, hi_true⟩
  unfold naorYungPivot
  rcases hlist : (List.range m).filter (fun j => δ.getD j false) with _ | ⟨a, _⟩
  · cases hlist ▸ hmem
  · simpa only [List.headD_cons] using
      ((List.mem_filter (p := fun j => δ.getD j false)).mp (hlist ▸ List.mem_cons_self ..)).2

/-- Computing `naorYungPivot` is plain polynomial-time on unary `m` and raw bit string `δ`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_naorYungPivot
    {γ : Type} {encIn : γ ↪ List Bool} {m : γ → ℕ} {δ : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits) :
    ComputableInPolyTime (fun a => naorYungPivot (m a) (δ a)) encIn encUnary := by
  realize_ppt [naorYungPivot]

/-- Canonical `{0, δ}`-coset representative of `y` at width `m`: normalize `y` to width `m` and XOR
with `δ` when coordinate `naorYungPivot m δ` is `true`. -/
@[expose]
def naorYungCanon (m : ℕ) (δ y : List Bool) : List Bool :=
  let p := naorYungPivot m δ
  let y₀ := BitString.listRow m 0 y
  if y₀.getD p false then BitString.listXor m [y₀, δ] else y₀

@[simp]
theorem length_naorYungCanon (m : ℕ) (δ y : List Bool) :
    (naorYungCanon m δ y).length = m := by
  dsimp only [naorYungCanon]
  split_ifs <;> simp

private theorem getD_naorYungCanon_pivot {m : ℕ} {δ : List Bool}
    (hδ : ∃ i < m, δ.getD i false = true) (y : List Bool) :
    (naorYungCanon m δ y).getD (naorYungPivot m δ) false = false := by
  have hp_lt : naorYungPivot m δ < m := naorYungPivot_lt (Nat.zero_lt_of_lt hδ.choose_spec.1) δ
  dsimp only [naorYungCanon]
  split_ifs with hy
  · rw [BitString.getD_listXor_pair m _ δ _ hp_lt, hy, getD_naorYungPivot_of_exists hδ,
      Bool.xor_self]
  · exact Bool.eq_false_iff.mpr hy

/-- Computing `naorYungCanon` is plain polynomial-time on unary `m` and raw bit strings `δ, y`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_naorYungCanon
    {γ : Type} {encIn : γ ↪ List Bool} {m : γ → ℕ} {δ y : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => naorYungCanon (m a) (δ a) (y a)) encIn encBits := by
  realize_ppt [naorYungCanon]

/-- **Naor–Yung 1-bit quotient** `m → m - 1`: canonicalize bit `p := naorYungPivot m δ` via
`naorYungCanon m δ y` and delete coordinate `p`. -/
@[expose]
def naorYungShrink (m : ℕ) (δ y : List Bool) : List Bool :=
  let p := naorYungPivot m δ
  let c := naorYungCanon m δ y
  c.take p ++ c.drop (p + 1)

@[simp]
theorem length_naorYungShrink (m : ℕ) (δ y : List Bool) :
    (naorYungShrink m δ y).length = m - 1 := by
  simp only [naorYungShrink, List.length_append, List.length_take, List.length_drop,
    length_naorYungCanon]
  rcases m with _ | m'
  · simp
  · have := naorYungPivot_lt (m := m' + 1) (by omega) δ
    omega

/-- Computing `naorYungShrink` is plain polynomial-time on unary `m` and raw bit strings `δ, y`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_naorYungShrink
    {γ : Type} {encIn : γ ↪ List Bool} {m : γ → ℕ} {δ y : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => naorYungShrink (m a) (δ a) (y a)) encIn encBits := by
  realize_ppt [naorYungShrink]

private theorem eq_of_take_append_drop_eq {m p : ℕ} (hp : p < m) {c₀ c₁ : List Bool}
    (hc₀ : c₀.length = m) (hc₁ : c₁.length = m)
    (hp₀ : c₀.getD p false = false) (hp₁ : c₁.getD p false = false)
    (heq : c₀.take p ++ c₀.drop (p + 1) = c₁.take p ++ c₁.drop (p + 1)) :
    c₀ = c₁ := by
  obtain ⟨htake, hdrop⟩ := List.append_inj heq (by simp [hc₀, hc₁])
  have hsplit (c : List Bool) (hc : c.length = m) (hcp : c.getD p false = false) :
      c = c.take p ++ false :: c.drop (p + 1) := by
    have hlt : p < c.length := hc ▸ hp
    conv_lhs => rw [← List.take_append_drop p c, ← List.cons_getElem_drop_succ (h := hlt),
      ← List.getD_eq_getElem _ false hlt, hcp]
  rw [hsplit c₀ hc₀ hp₀, hsplit c₁ hc₁ hp₁, htake, hdrop]

private theorem listRow_zero_eq_self {m : ℕ} {y : List Bool} (hy : y.length = m) :
    BitString.listRow m 0 y = y := by
  rw [BitString.listRow_zero, BitString.ofFn_ofList hy]

/-- **Collision characterization for `naorYungShrink`**: if `δ` has a `true` coordinate below `m`,
any two distinct `m`-bit strings `y₀ ≠ y₁` colliding under `naorYungShrink m δ` differ by `δ`, i.e.,
`y₁ = BitString.listXor m [y₀, δ]`. -/
theorem naorYungShrink_collision_eq_listXor {m : ℕ} {δ y₀ y₁ : List Bool}
    (hδ : ∃ i < m, δ.getD i false = true)
    (hy₀ : y₀.length = m) (hy₁ : y₁.length = m) (hne : y₀ ≠ y₁)
    (hcol : naorYungShrink m δ y₀ = naorYungShrink m δ y₁) :
    y₁ = BitString.listXor m [y₀, δ] := by
  have hc_eq : naorYungCanon m δ y₀ = naorYungCanon m δ y₁ :=
    eq_of_take_append_drop_eq (naorYungPivot_lt (Nat.zero_lt_of_lt hδ.choose_spec.1) δ)
      (length_naorYungCanon m δ y₀) (length_naorYungCanon m δ y₁)
      (getD_naorYungCanon_pivot hδ y₀) (getD_naorYungCanon_pivot hδ y₁) hcol
  simp only [naorYungCanon, listRow_zero_eq_self hy₀, listRow_zero_eq_self hy₁] at hc_eq
  have hxor (a : List Bool) (ha : a.length = m) :
      BitString.listXor m [δ, BitString.listXor m [a, δ]] = a := by
    rw [BitString.listXor_pair_comm m a δ, BitString.listXor_pair_self_left_of_length δ ha]
  split_ifs at hc_eq
  · exact (hne (by
      simpa [hxor y₀ hy₀, hxor y₁ hy₁] using congrArg (BitString.listXor m [δ, ·]) hc_eq)).elim
  · exact hc_eq.symm
  · simpa [hxor y₁ hy₁, BitString.listXor_pair_comm m δ y₀] using
      congrArg (BitString.listXor m [δ, ·]) hc_eq.symm
  · exact absurd hc_eq hne

/-! ### Single-step `(n + 2) → (n + 1)` UOWHF from a one-way permutation -/

/-- Single-step Naor–Yung `(n + 2) → (n + 1)` hash from `f`: normalize `w` to `n + 2` bits, evaluate
`f`, and apply `naorYungShrink (n + 2) δ`. -/
@[expose]
def naorYungStep (f : List Bool → List Bool) (n : ℕ) (δ w : List Bool) : List Bool :=
  naorYungShrink (n + 2) δ (f (BitString.listRow (n + 2) 0 w))

@[simp]
theorem length_naorYungStep (f : List Bool → List Bool) (n : ℕ) (δ w : List Bool) :
    (naorYungStep f n δ w).length = n + 1 := by
  simp [naorYungStep]

/-- Evaluating `naorYungStep f` is plain polynomial-time whenever `f` is plain polynomial-time. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_naorYungStep
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {δ w : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => naorYungStep f (n a) (δ a) (w a)) encIn encBits := by
  realize_ppt [naorYungStep]

/-- Zero-loss preimage reduction from `naorYungStep f` to `inversionGame f` (adapting
[NaorYung1989], Section 3; [Goldreich2004], Section 6.4.3.2, June 2003 draft Proposition 6.4.21): at
challenge length `m ≥ 2`, set `n := m - 2`, run `adversary.choose n` to obtain a target `w₀`
(normalized to `n + 2` bits), plant `δ := f w₀ ⊕ y`, run `adversary.find n state δ` to obtain `w₁`,
and output whichever of `w₁` or `w₀` maps to `y` under `f`. -/
noncomputable def naorYungStepInverter
    (f : List Bool → List Bool) (adversary : TargetCollisionFinder) : Inverter :=
  fun m y =>
    if m < 2 then pure []
    else do
      let n := m - 2
      let choice ← adversary.choose n
      let w₀ := BitString.listRow (n + 2) 0 choice.1
      let δ := BitString.listXor (n + 2) [f w₀, y]
      let w₁ ← adversary.find n choice.2 δ
      return if f w₁ == y then w₁ else w₀

/-- `naorYungStepInverter` is uniformly strict PPT whenever `f` is plain polynomial-time and
`adversary` is strict PPT. -/
theorem isPPT_naorYungStepInverter
    {f : List Bool → List Bool} {adversary : TargetCollisionFinder}
    (hf : ComputableInPolyTime f encBits encBits) (ha : adversary.IsPPT) :
    IsPPT encBits (naorYungStepInverter f adversary) := by
  realize_ppt [naorYungStepInverter]

private theorem naorYungStep_inversion_eval_eq
    {f : List Bool → List Bool} (hf_len : ∀ w, (f w).length = w.length)
    (hf_bij : Function.Bijective f) (adversary : TargetCollisionFinder) (n : ℕ) :
    ProbComp.eval (inversionGame f (naorYungStepInverter f adversary) (n + 2)) =
      (ProbComp.eval (adversary.choose n)).bind (fun choice =>
        let w₀ := BitString.listRow (n + 2) 0 choice.1
        (BitString.uniformList (n + 2)).bind (fun δ =>
          (ProbComp.eval (adversary.find n choice.2 δ)).bind (fun w₁ =>
            let y := BitString.listXor (n + 2) [f w₀, δ]
            PMF.pure (f (if f w₁ == y then w₁ else w₀) == y)))) := by
  simp only [inversionGame, inversionExperiment, naorYungStepInverter, show ¬ n + 2 < 2 by omega,
    ↓reduceIte, Nat.add_sub_cancel, BitString.eval_sampleList, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
  set w₀ := BitString.listRow (n + 2) 0 choice.1
  have hmask : ((BitString.uniformList (n + 2)).map f).map
      (fun y => BitString.listXor (n + 2) [f w₀, y]) = BitString.uniformList (n + 2) := by
    rw [BitString.uniformList_map_of_bijective f hf_bij hf_len (n + 2)]
    simpa only [BitString.listXor_pair_comm _ (f w₀)] using
      BitString.uniformList_map_listXor (n + 2) (f w₀)
  conv_rhs => rw [← hmask, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  simp only [Function.comp_def, BitString.listXor_pair_self_left_of_length _
    ((hf_len x).trans (BitString.length_of_mem_support_uniformList hx))]

/-- **Single-step Naor–Yung security bound**: for any length-preserving bijection `f`, the
target-collision success probability of `adversary` against `naorYungStep f` at parameter `n` is at
most the preimage-finding success probability of `naorYungStepInverter f adversary` against `f` at
challenge length `n + 2` (with factor `1` and zero additive error). -/
theorem succProbability_targetCollisionGame_naorYungStep_le
    {f : List Bool → List Bool} (hf_len : ∀ w, (f w).length = w.length)
    (hf_bij : Function.Bijective f)
    (adversary : TargetCollisionFinder) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => m + 2) (naorYungStep f)
          (fun m w => w.length == m + 2) adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (inversionGame f (naorYungStepInverter f adversary) (n + 2))) := by
  rw [naorYungStep_inversion_eval_eq hf_len hf_bij adversary n]
  simp only [targetCollisionGame, BitString.eval_sampleList, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun choice _ =>
    Game.succProbability_bind_mono_on_support _ fun δ hδ =>
      Game.succProbability_bind_mono_on_support _ fun w₁ _ => ?_
  cases hcol : isCollision (naorYungStep f n) (fun m w => w.length == m + 2) n δ choice.1 w₁
  · simp [Game.succProbability]
  · simp only [isCollision_eq_true_iff, beq_iff_eq] at hcol
    obtain ⟨hw₀, hw₁, hne, hstep_eq⟩ := hcol
    simp only [listRow_zero_eq_self hw₀]
    set y := BitString.listXor (n + 2) [f choice.1, δ]
    have hwin : f (if f w₁ = y then w₁ else choice.1) = y := by
      by_cases hfy : f choice.1 = y
      · split_ifs <;> simp_all
      · have hfw₁ : f w₁ = y := naorYungShrink_collision_eq_listXor (δ := δ)
          ((BitString.listXor_pair_self_left_of_length (f choice.1)
            (BitString.length_of_mem_support_uniformList hδ)).symm ▸
            BitString.exists_getD_listXor_pair_of_ne ((hf_len _).trans hw₀)
              (BitString.length_listXor _ _) hfy)
          ((hf_len _).trans hw₀) ((hf_len _).trans hw₁) (fun h => hne (hf_bij.1 h))
          (by simpa only [naorYungStep, listRow_zero_eq_self hw₀, listRow_zero_eq_self hw₁]
            using hstep_eq)
        simp [hfw₁]
    simp [hwin]

/-- **Single-step Naor–Yung UOWHF theorem** (adapting [NaorYung1989], Section 3; [Goldreich2004],
Section 6.4.3.2, June 2003 draft Construction 6.4.20 and Proposition 6.4.21): if `f` is a
`OneWayPermutation`, `naorYungStep f` is target collision-resistant on `(n + 2)`-bit inputs under
`(n + 2)`-bit keys. -/
theorem OneWayPermutation.targetCollisionResistantOn_naorYungStep
    {f : List Bool → List Bool} (hf : OneWayPermutation f) :
    TargetCollisionResistantOn (fun n => n + 2) (naorYungStep f)
      (fun n w => w.length == n + 2) :=
  TargetCollisionResistantOn.of_negligible fun adversary hadversary =>
    negligible_of_le
      ((hf.oneWay.inversion_negligible _
        (isPPT_naorYungStepInverter hf.oneWay.polyTime hadversary)).shift 2)
      (succProbability_targetCollisionGame_naorYungStep_le hf.length_eq hf.bijective adversary)

/-! ### `(n + 1)`-step cascade `2(n + 1) → (n + 1)` (`naorYungCompression`) -/

/-- One step of the Naor–Yung compression cascade: absorb the next bit `acc.2.headD false` into the
`(n + 1)`-bit state `acc.1` via `naorYungStep f n δ` and advance `acc.2` by one bit. -/
@[expose]
def naorYungCascadeStep (f : List Bool → List Bool) (n : ℕ)
    (acc : List Bool × List Bool) (δ : List Bool) : List Bool × List Bool :=
  (naorYungStep f n δ (acc.1 ++ [acc.2.headD false]), acc.2.drop 1)

/-- Fold `naorYungCascadeStep f n` across `subkeys` starting from `(state, rest)` and return the
final `(n + 1)`-bit state. -/
@[expose]
def naorYungCascade (f : List Bool → List Bool) (n : ℕ)
    (subkeys : List (List Bool)) (state rest : List Bool) : List Bool :=
  (subkeys.foldl (naorYungCascadeStep f n) (state, rest)).1

private theorem snd_foldl_naorYungCascadeStep (f : List Bool → List Bool) (n : ℕ)
    (subkeys : List (List Bool)) (state rest : List Bool) :
    (subkeys.foldl (naorYungCascadeStep f n) (state, rest)).2 = rest.drop subkeys.length := by
  induction subkeys generalizing state rest with
  | nil => simp
  | cons δ ks ih =>
    simp only [List.foldl_cons, naorYungCascadeStep, ih, List.drop_drop, List.length_cons]
    rw [Nat.add_comm 1 ks.length]

theorem length_naorYungCascade (f : List Bool → List Bool) (n : ℕ)
    (subkeys : List (List Bool)) {state : List Bool} (hstate : state.length = n + 1)
    (rest : List Bool) :
    (naorYungCascade f n subkeys state rest).length = n + 1 := by
  induction subkeys generalizing state rest with
  | nil => exact hstate
  | cons δ ks ih =>
    exact ih (length_naorYungStep f n δ _) (rest.drop 1)

private theorem length_naorYungCascade_le (f : List Bool → List Bool) (n : ℕ)
    (subkeys : List (List Bool)) (state rest : List Bool) :
    (naorYungCascade f n subkeys state rest).length ≤ state.length + (n + 1) := by
  cases subkeys with
  | nil => exact Nat.le_add_right _ _
  | cons δ ks =>
    exact (length_naorYungCascade f n ks (length_naorYungStep f n δ _) _).trans_le
      (Nat.le_add_left _ _)

theorem naorYungCascade_append_singleton (f : List Bool → List Bool) (n : ℕ)
    (ks : List (List Bool)) (δ state rest : List Bool) :
    naorYungCascade f n (ks ++ [δ]) state rest =
      naorYungStep f n δ (naorYungCascade f n ks state rest ++ [rest.getD ks.length false]) := by
  have hhead : (rest.drop ks.length).headD false = rest.getD ks.length false := by
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
  simp only [naorYungCascade, List.foldl_append, List.foldl_cons, List.foldl_nil,
    naorYungCascadeStep, snd_foldl_naorYungCascadeStep, hhead]

/-- Folding `naorYungCascade` is computable in plain polynomial time whenever `f` is computable in
plain polynomial time. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_naorYungCascade
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {subkeys : γ → List (List Bool)} {state rest : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hsubkeys : ComputableInPolyTime subkeys encIn (encList encBits))
    (hstate : ComputableInPolyTime state encIn encBits)
    (hrest : ComputableInPolyTime rest encIn encBits) :
    ComputableInPolyTime
      (fun a => naorYungCascade f (n a) (subkeys a) (state a) (rest a))
      encIn encBits := by
  have hhead := ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool => naorYungCascadeStep f p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encProd encBits encBits)) encBits) (encProd encBits encBits) := by
    realize_ppt [naorYungCascadeStep]
  refine (ComputableInPolyTime.foldlWith (encA := encBits) (encL := encList encBits)
    (encP := encUnary) (encB := encProd encBits encBits) (par := n) (step := naorYungCascadeStep f)
    hn hsubkeys (hstate.prod hrest) hstep
    (B := fun a => 2 * ((state a).length + (n a + 1)) + 1 + (rest a).length) (by growth_poly)
    fun a i _ => ?_).fst'
  have h1 := length_naorYungCascade_le f (n a) ((subkeys a).take i) (state a) (rest a)
  simp only [naorYungCascade] at h1
  simp only [length_encProd, encBits_apply, snd_foldl_naorYungCascadeStep, List.length_drop]
  omega

/-- **Naor–Yung `2(n + 1) → (n + 1)` compression evaluator** ([NaorYung1989], Section 3;
[Goldreich2004], Section 6.4.3.2): split `x` into two `(n + 1)`-bit halves and absorb the second
half one bit at a time across `n + 1` independent `(n + 2)`-bit subkeys from `K`. -/
@[expose]
def naorYungCompressionEval (f : List Bool → List Bool) (n : ℕ) (K x : List Bool) : List Bool :=
  naorYungCascade f n (BitString.listRows (n + 1) (n + 2) K)
    (BitString.listRow (n + 1) 0 x) (BitString.listRow (n + 1) 1 x)

@[simp]
theorem length_naorYungCompressionEval (f : List Bool → List Bool) (n : ℕ) (K x : List Bool) :
    (naorYungCompressionEval f n K x).length = n + 1 :=
  length_naorYungCascade f n _ (BitString.length_listRow (n + 1) 0 x) _

/-- Evaluating `naorYungCompressionEval f` is plain polynomial-time on `(1^n, K, x)` whenever `f`
is plain polynomial-time. -/
@[program_certificate]
theorem computableInPolyTime_naorYungCompressionEval
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime
      (fun ⟨n, K, x⟩ => naorYungCompressionEval f n K x)
      (encProd encUnary (encProd encBits encBits)) encBits := by
  realize_ppt [naorYungCompressionEval]

/-- Step-`i` `(n + 2)`-bit input fed to subkey `i` during `naorYungCompressionEval f n`, computed
using only the prefix `front` containing subkeys `< i`. -/
@[expose]
def naorYungCascadeInput (f : List Bool → List Bool) (n i : ℕ) (front x : List Bool) : List Bool :=
  let tail := BitString.listRow (n + 1) 1 x
  naorYungCascade f n (BitString.listRows i (n + 2) front)
    (BitString.listRow (n + 1) 0 x) tail ++ [tail.getD i false]

@[simp]
theorem length_naorYungCascadeInput (f : List Bool → List Bool) (n i : ℕ) (front x : List Bool) :
    (naorYungCascadeInput f n i front x).length = n + 2 := by
  simp only [naorYungCascadeInput, List.length_append, List.length_singleton,
    length_naorYungCascade f n _ (BitString.length_listRow (n + 1) 0 x)]

@[program_certificate, fun_prop]
theorem computableInPolyTime_naorYungCascadeInput
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n i : γ → ℕ} {front x : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hfront : ComputableInPolyTime front encIn encBits)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime
      (fun a => naorYungCascadeInput f (n a) (i a) (front a) (x a))
      encIn encBits := by
  realize_ppt [naorYungCascadeInput]

theorem naorYungCascadeInput_take_eq (f : List Bool → List Bool) {n i : ℕ}
    (K x : List Bool) :
    naorYungCascadeInput f n i (K.take (i * (n + 2))) x = naorYungCascadeInput f n i K x := by
  simp only [naorYungCascadeInput, BitString.listRows_take]

private theorem eq_listRow_zero_append_one {M : ℕ} {x : List Bool} (hx : x.length = 2 * M) :
    BitString.listRow M 0 x ++ BitString.listRow M 1 x = x := by
  simpa [BitString.listRows, List.range_succ] using
    BitString.flatten_listRows_of_length (count := 2) hx

/-- **Deterministic step-collision extraction for `naorYungCompressionEval`**: if two distinct
`2(n + 1)`-bit inputs `x₀ ≠ x₁` collide under `naorYungCompressionEval f n K`, there exists a step
`i < n + 1` where their `(n + 2)`-bit step inputs `naorYungCascadeInput f n i K` are distinct yet
collide under `naorYungStep f n (BitString.listRow (n + 2) i K)`. -/
theorem exists_naorYungCascadeInput_collision
    {f : List Bool → List Bool} {n : ℕ} {K x₀ x₁ : List Bool}
    (hx₀ : x₀.length = 2 * (n + 1)) (hx₁ : x₁.length = 2 * (n + 1))
    (hne : x₀ ≠ x₁)
    (hcol : naorYungCompressionEval f n K x₀ = naorYungCompressionEval f n K x₁) :
    ∃ i < n + 1,
      naorYungCascadeInput f n i K x₀ ≠ naorYungCascadeInput f n i K x₁ ∧
      naorYungStep f n (BitString.listRow (n + 2) i K) (naorYungCascadeInput f n i K x₀) =
        naorYungStep f n (BitString.listRow (n + 2) i K) (naorYungCascadeInput f n i K x₁) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  let S (x : List Bool) (j : ℕ) : List Bool :=
    naorYungCascade f n (BitString.listRows j (n + 2) K)
      (BitString.listRow (n + 1) 0 x) (BitString.listRow (n + 1) 1 x)
  obtain ⟨h0, h1⟩ : S x₀ 0 = S x₁ 0 ∧ (BitString.listRow (n + 1) 1 x₀).drop 0 =
      (BitString.listRow (n + 1) 1 x₁).drop 0 := by
    refine Nat.decreasingInduction (fun i hi ⟨hS, hdrop⟩ => ?_)
      ⟨hcol, by simp [List.drop_of_length_le]⟩ (Nat.zero_le (n + 1))
    have hstep (x : List Bool) : S x (i + 1) =
        naorYungStep f n (BitString.listRow (n + 2) i K) (naorYungCascadeInput f n i K x) := by
      simp [S, naorYungCascadeInput, BitString.listRows, List.range_succ,
        naorYungCascade_append_singleton]
    have hinp : naorYungCascadeInput f n i K x₀ = naorYungCascadeInput f n i K x₁ :=
      by_contra fun hne' => hno i hi hne' (by rw [← hstep, ← hstep, hS])
    obtain ⟨hSi, hbit⟩ := List.append_inj hinp
      (by simp [length_naorYungCascade _ _ _ (BitString.length_listRow _ _ _)])
    have hd (x : List Bool) : (BitString.listRow (n + 1) 1 x).drop i =
        (BitString.listRow (n + 1) 1 x).getD i false ::
          (BitString.listRow (n + 1) 1 x).drop (i + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simp [hi]),
        List.getD_eq_getElem _ _ (by simp [hi])]
    exact ⟨hSi, by rw [hd, hd, List.singleton_inj.mp hbit, hdrop]⟩
  simp only [S, BitString.listRows, List.range_zero, List.map_nil, naorYungCascade,
    List.foldl_nil, List.drop_zero] at h0 h1
  exact hne (by rw [← eq_listRow_zero_append_one hx₀, ← eq_listRow_zero_append_one hx₁, h0, h1])

/-- The state `naorYungCascadeAdversary` saves between its two stages. -/
private structure CascadeState where
  /-- Whether the sampled dyadic slot is a step index `< n + 1`. -/
  active : Bool
  /-- The step index whose subkey is the challenge (`0` when inactive). -/
  slot : ℕ
  /-- The `slot` subkeys sampled before the challenge subkey. -/
  front : List Bool
  /-- The wrapped adversary's saved state. -/
  state : List Bool

/-- The encoding of `CascadeState`: the flag and slot, then the subkeys and the saved state. -/
private dec_structure encCascadeState cascadeStateDecoder : CascadeState where
  active : Decoder.bool, slot : Decoder.unary, front : Decoder.bits, state : Decoder.bits

/-- Planted-subkey reduction from `naorYungCompressionEval f` to `naorYungStep f`: guess a dyadic
slot `slot < n + 1`, sample `slot` prefix `(n + 2)`-bit subkeys `front` before seeing the challenge
subkey `δStar`, commit to the step-`slot` target input `naorYungCascadeInput f n slot front x₀`, and
complete `K := front ++ δStar ++ back` in Stage 2. -/
noncomputable def naorYungCascadeAdversary
    (f : List Bool → List Bool) (adversary : TargetCollisionFinder) : TargetCollisionFinder where
  choose n := do
    let slot ← sampleDyadicIndex (n + 1)
    let choice ← adversary.choose n
    let active := decide (slot < n + 1)
    let i := if active then slot else 0
    let front ← BitString.sampleList (i * (n + 2))
    let w₀ := naorYungCascadeInput f n i front choice.1
    return (w₀, encCascadeState ⟨active, i, front, choice.2⟩)
  find n savedState δStar := do
    let s := cascadeStateDecoder.decode savedState
    let i := min n s.slot
    let back ← BitString.sampleList ((n - i) * (n + 2))
    let x₁ ← adversary.find n s.state (s.front ++ δStar ++ back)
    return if s.active then naorYungCascadeInput f n i s.front x₁ else []

/-- `naorYungCascadeAdversary` is a uniform strict PPT `TargetCollisionFinder` whenever `f` is plain
polynomial-time and `adversary` is strict PPT. -/
theorem isPPT_naorYungCascadeAdversary
    {f : List Bool → List Bool} {adversary : TargetCollisionFinder}
    (hf : ComputableInPolyTime f encBits encBits) (ha : adversary.IsPPT) :
    (naorYungCascadeAdversary f adversary).IsPPT :=
  ⟨by realize_ppt [naorYungCascadeAdversary], by realize_ppt [naorYungCascadeAdversary]⟩

private noncomputable def naorYungCascadeSlotTrial
    (f : List Bool → List Bool) (adversary : TargetCollisionFinder) (n slot : ℕ) : Game := do
  let choice ← ProbComp.eval (adversary.choose n)
  let active := decide (slot < n + 1)
  let i := if active then slot else 0
  let front ← BitString.uniformList (i * (n + 2))
  let w₀ := naorYungCascadeInput f n i front choice.1
  let s := cascadeStateDecoder.decode (encCascadeState ⟨active, i, front, choice.2⟩)
  let i' := min n s.slot
  let δStar ← BitString.uniformList (n + 2)
  let back ← BitString.uniformList ((n - i') * (n + 2))
  let x₁ ← ProbComp.eval (adversary.find n s.state (s.front ++ δStar ++ back))
  let w₁ := if s.active then naorYungCascadeInput f n i' s.front x₁ else []
  return isCollision (naorYungStep f n) (fun m w => w.length == m + 2) n δStar w₀ w₁

private theorem naorYungCascadeSlotTrial_eq
    (f : List Bool → List Bool) (adversary : TargetCollisionFinder) (n j : ℕ)
    (hs : j < n + 1) :
    naorYungCascadeSlotTrial f adversary n j =
      ((ProbComp.eval (adversary.choose n)).bind fun choice =>
        (BitString.uniformList ((n + 1) * (n + 2))).bind fun K =>
          (ProbComp.eval (adversary.find n choice.2 K)).map fun x₁ => (choice, K, x₁)).map
        (fun t =>
          isCollision (naorYungStep f n) (fun m w => w.length == m + 2) n
            (BitString.listRow (n + 2) j t.2.1)
            (naorYungCascadeInput f n j t.2.1 t.1.1)
            (naorYungCascadeInput f n j t.2.1 t.2.2)) := by
  have hlen_sum : (n + 1) * (n + 2) = j * (n + 2) + ((n + 2) + (n - j) * (n + 2)) := by
    nlinarith [Nat.sub_add_cancel (Nat.le_of_lt_succ hs)]
  conv_rhs =>
    rw [hlen_sum, BitString.uniformList_add (j * (n + 2)), BitString.uniformList_add (n + 2)]
  simp only [naorYungCascadeSlotTrial, hs, decide_true, ↓reduceIte, cascadeStateDecoder.decode_enc,
    Nat.min_eq_right (Nat.le_of_lt_succ hs), PMF.map, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun choice _ =>
    PMF.bind_congr_on_support _ _ _ fun front hfront =>
      PMF.bind_congr_on_support _ _ _ fun δStar hδ =>
        PMF.bind_congr_on_support _ _ _ fun back _ => ?_
  have hf_len := BitString.length_of_mem_support_uniformList hfront
  have hδ_len := BitString.length_of_mem_support_uniformList hδ
  have hrow : BitString.listRow (n + 2) j (front ++ (δStar ++ back)) = δStar := by
    rw [BitString.listRow, List.drop_left' hf_len, List.append_assoc, List.take_left' hδ_len]
  have htake (x : List Bool) :
      naorYungCascadeInput f n j (front ++ (δStar ++ back)) x =
        naorYungCascadeInput f n j front x := by
    rw [← naorYungCascadeInput_take_eq, List.take_left' hf_len]
  simp only [List.append_assoc, hrow, htake]

/-- **Concrete security bound for `naorYungCompressionEval`**: the target-collision success
probability of `adversary` against `naorYungCompressionEval f` at security parameter `n` is at most
`dyadicSize (n + 1)` times that of `naorYungCascadeAdversary f adversary` against
`naorYungStep f`. -/
theorem succProbability_targetCollisionGame_naorYungCompressionEval_le
    {f : List Bool → List Bool} (adversary : TargetCollisionFinder) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * (m + 2))
          (naorYungCompressionEval f) (fun m x => x.length == 2 * (m + 1)) adversary n)) ≤
      (dyadicSize (n + 1) : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval
            (targetCollisionGame (fun m => m + 2) (naorYungStep f)
              (fun m w => w.length == m + 2) (naorYungCascadeAdversary f adversary) n)) := by
  let μ := (ProbComp.eval (adversary.choose n)).bind fun choice =>
    (BitString.uniformList ((n + 1) * (n + 2))).bind fun K =>
      (ProbComp.eval (adversary.find n choice.2 K)).map fun x₁ => (choice, K, x₁)
  let W (t : (List Bool × List Bool) × List Bool × List Bool) :=
    isCollision (naorYungCompressionEval f n) (fun m x => x.length == 2 * (m + 1)) n
      t.2.1 t.1.1 t.2.2
  have hred : ProbComp.eval (targetCollisionGame (fun m => m + 2) (naorYungStep f)
      (fun m w => w.length == m + 2) (naorYungCascadeAdversary f adversary) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (n + 1)))).bind
        (fun s => naorYungCascadeSlotTrial f adversary n s.val) := by
    simp only [targetCollisionGame, naorYungCascadeAdversary, naorYungCascadeSlotTrial,
      eval_sampleDyadicIndex, BitString.eval_sampleList, pmf_norm]
  have hcomp : ProbComp.eval (targetCollisionGame (fun m => (m + 1) * (m + 2))
      (naorYungCompressionEval f) (fun m x => x.length == 2 * (m + 1)) adversary n) = μ.map W := by
    simp only [targetCollisionGame, μ, W, BitString.eval_sampleList, PMF.map, pmf_norm]
  have hsum : (μ.map W) true ≤
      ∑ s : Fin (dyadicSize (n + 1)), (naorYungCascadeSlotTrial f adversary n s.val) true := by
    refine (PMF.map_true_le_sum μ (Finset.range (n + 1))
      (F := fun i t => isCollision (naorYungStep f n) (fun m w => w.length == m + 2) n
        (BitString.listRow (n + 2) i t.2.1) (naorYungCascadeInput f n i t.2.1 t.1.1)
        (naorYungCascadeInput f n i t.2.1 t.2.2)) fun ⟨choice, K, x₁⟩ _ hW => by
      obtain ⟨hx₀, hx₁, hne, hcol⟩ := isCollision_eq_true_iff.mp hW
      obtain ⟨i, hi, hw_ne, hw_col⟩ :=
        exists_naorYungCascadeInput_collision (beq_iff_eq.mp hx₀) (beq_iff_eq.mp hx₁) hne hcol
      exact ⟨i, Finset.mem_range.mpr hi, by simp [isCollision_eq_true_iff, hw_ne, hw_col]⟩).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun j => (naorYungCascadeSlotTrial f adversary n j) true)]
    exact (Finset.sum_congr rfl fun j hj =>
      congrArg (· true) (naorYungCascadeSlotTrial_eq f adversary n j (Finset.mem_range.mp hj)).symm
      ).trans_le (Finset.sum_le_sum_of_subset (Finset.range_mono (lt_dyadicSize (n + 1)).le))
  rw [hcomp, hred, Game.succProbability_uniform, Fintype.card_fin,
    mul_div_cancel₀ _ (by exact_mod_cast (dyadicSize_pos (n + 1)).ne')]
  ennreal_to_nnreal using hsum

/-- **Naor–Yung `KeyedCompressionFamily`** ([NaorYung1989], Section 3; [Goldreich2004],
Section 6.4.3.2): compresses `2(n + 1)`-bit blocks to `(n + 1)`-bit blocks under
`((n + 1) * (n + 2))`-bit keys using any plain polynomial-time function `f`. -/
@[expose]
def naorYungCompression {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) : KeyedCompressionFamily where
  keyLen n := (n + 1) * (n + 2)
  blockLen n := n + 1
  eval := naorYungCompressionEval f
  keyLen_polyTime := by fun_prop
  blockLen_polyTime := by fun_prop
  polyTime := computableInPolyTime_naorYungCompressionEval hf
  le_blockLen n := Nat.le_succ n
  length_eq n K x _ _ := length_naorYungCompressionEval f n K x

/-- **Naor–Yung compression theorem** ([NaorYung1989], Section 3; [Goldreich2004],
Section 6.4.3.2): if `f` is a `OneWayPermutation`, `naorYungCompression hf.oneWay.polyTime` is a
target collision-resistant `KeyedCompressionFamily`. -/
theorem OneWayPermutation.targetCollisionResistant_naorYungCompression
    {f : List Bool → List Bool} (hf : OneWayPermutation f) :
    (naorYungCompression hf.oneWay.polyTime).TargetCollisionResistant :=
  TargetCollisionResistantOn.of_negligible fun adversary hadversary => by
    have hneg := hf.targetCollisionResistantOn_naorYungStep.negligible _
      (isPPT_naorYungCascadeAdversary hf.oneWay.polyTime hadversary)
    negligible using succProbability_targetCollisionGame_naorYungCompressionEval_le adversary

/-- **Naor–Yung unrestricted `KeyedHashFamily`** ([NaorYung1989], 1995 revision, Sections 2.3 and
3): hashes arbitrary-length bit strings `List Bool` to `(n + 1)`-bit digests under
`(n + 1)^2 * (n + 2)`-bit keys via `(naorYungCompression hf).treeHash` (inheriting `treeHash`'s
`< 2 ^ n` finite-parameter tree capacity). -/
@[expose]
def naorYungHash {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) : KeyedHashFamily :=
  (naorYungCompression hf).treeHash

/-- **Naor–Yung UOWHF theorem** ([NaorYung1989], 1995 revision, Sections 2.3 and 3;
[Goldreich2004], Section 6.4.3.2): if `f` is a `OneWayPermutation`,
`naorYungHash hf.oneWay.polyTime` is unrestrictedly target collision-resistant on all `List Bool`.
-/
theorem OneWayPermutation.targetCollisionResistant_naorYungHash
    {f : List Bool → List Bool} (hf : OneWayPermutation f) :
    (naorYungHash hf.oneWay.polyTime).TargetCollisionResistant :=
  KeyedCompressionFamily.targetCollisionResistant_treeHash
    hf.targetCollisionResistant_naorYungCompression

/-- Every `OneWayPermutation` yields an unrestricted target collision-resistant `KeyedHashFamily`
on `List Bool`. -/
theorem OneWayPermutation.exists_targetCollisionResistant_keyedHashFamily
    {f : List Bool → List Bool} (hf : OneWayPermutation f) :
    ∃ H : KeyedHashFamily, H.TargetCollisionResistant :=
  ⟨naorYungHash hf.oneWay.polyTime, hf.targetCollisionResistant_naorYungHash⟩

end Cslib.Crypto
