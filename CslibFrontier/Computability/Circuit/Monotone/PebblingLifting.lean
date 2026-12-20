/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import CslibFrontier.Computability.Pebbling.Search
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.Circuit.Monotone.Spira
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Computability.Communication.Lifting.BitStringLifting
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifted monotone pyramid generation: linear circuits vs. polynomial depth

This module defines the monotone pyramid generation function `pyramidPebbleFn h b` on
`pyramidInputSize h b = PyramidVertex.count h * 8 ^ b + 2 ^ b` Boolean inputs (a lifted pebbling
generation function on the height-`h` pyramid `pyramid h` with alphabet `BitString b` of size
`2 ^ b`) and proves matching upper and lower bounds.

**Proof route and attribution.** [RazMcKenzie1999] (Combinatorica 19(3):403–435; exact theorem/page
locators unverified against the journal PDF) separates the monotone `NC` hierarchy (`i ≥ 1`) via
`DART`/`Gen` games with an index-style gadget, and [GoosPitassiWatson2018] (Theorem 3) gives a
clean index-gadget deterministic lifting theorem. This formalization instead lifts
`PebblingSearch (pyramid h)` with the inner-product modulo two low-discrepancy gadget
(`discrepancy_dotProduct_sq_mul_two_pow_le`) via `BitStringLifting`
(`exists_decisionTree_bitString`, following the low-discrepancy lifting framework of
[ChattopadhyayFilmusKorothMeirPitassi2021], arXiv:1904.13056v4, Lemma 3.9 and Section 4.1; exact
main-theorem locator unverified), combined with the monotone Karchmer–Wigderson game
[KarchmerWigderson1990] (`CslibFrontier/Computability/Circuit/Monotone/KarchmerWigderson.lean`),
Cook's pyramid pebbling lower bound ([Cook1974], locator unverified; [Nordstrom2015Survey],
Definition 4.5 and Theorem 4.8), and monotone Spira balancing
(`Cslib.Circuits.Monotone.eformulaDepth_le_four_mul_clog`):

1. **Monotonicity and explicit linear-size monotone circuit upper bound**
   (`monotone_pyramidPebbleFn`, `exists_monotoneCircuit_pyramidPebbleFn`): `pyramidPebbleFn h b`
   is monotone and computed by an explicit monotone circuit composed from `Circuit.balanced`,
   `Circuit.pi`, `Circuit.oneGate`, `Circuit.comp`, `Circuit.append`, and `Circuit.wiring` with at
   most `3 * pyramidInputSize h b` gates and depth at most `(2 * h + 1) * (b + 1)`.
2. **Unconditional monotone KW, formula-depth, and circuit-depth lower bounds**
   (`le_mul_depth_of_solves_exceedsAt_pyramidPebbleFn`, `le_mul_eformulaDepth_pyramidPebbleFn`,
   `le_mul_depth_of_computes_pyramidPebbleFn`): whenever `1 ≤ h` and
   `PyramidVertex.count h ^ 2048 ≤ 2 ^ b`, every monotone circuit `C` of arbitrary size computing
   `pyramidPebbleFn h b` satisfies `(h + 1) * b ≤ 768 * C.depth`.
3. **Exponential monotone formula leaf-size lower bound**
   (`two_pow_lt_leafSize_pyramidPebbleFn`): every monotone formula `F` computing
   `pyramidPebbleFn h b` satisfies `2 ^ ((h + 1) * b / 3072 - 1) < F.leafSize`.

## Main definitions

* `Cslib.Circuits.Monotone.PyramidInput`: input coordinates of the pyramid generation function.
* `Cslib.Circuits.Monotone.pyramidInputSize`: `PyramidVertex.count h * 8 ^ b + 2 ^ b`.
* `Cslib.Circuits.Monotone.pyramidInputEquiv`: computable bijection between `PyramidInput h b` and
  `Fin (pyramidInputSize h b)`.
* `Cslib.Circuits.Monotone.pyramidReachable`, `Cslib.Circuits.Monotone.pyramidEval`,
  `Cslib.Circuits.Monotone.pyramidPebbleFn`: the monotone pyramid generation Boolean function.

## Main results

* `Cslib.Circuits.Monotone.monotone_pyramidPebbleFn`: monotonicity of `pyramidPebbleFn h b`.
* `Cslib.Circuits.Monotone.exists_monotoneCircuit_pyramidPebbleFn`: explicit monotone circuit of
  size `≤ 3 * pyramidInputSize h b` and depth `≤ (2 * h + 1) * (b + 1)`.
* `Cslib.Circuits.Monotone.le_mul_depth_of_solves_exceedsAt_pyramidPebbleFn`:
  `(h + 1) * b ≤ 768 * p.depth` for every monotone KW protocol `p`.
* `Cslib.Circuits.Monotone.le_mul_eformulaDepth_pyramidPebbleFn`,
  `Cslib.Circuits.Monotone.le_mul_depth_of_computes_pyramidPebbleFn`: unconditional monotone
  formula- and circuit-depth lower bounds (valid for circuits of unbounded size).
* `Cslib.Circuits.Monotone.two_pow_lt_leafSize_pyramidPebbleFn`: exponential monotone formula
  leaf-size lower bound for `pyramidPebbleFn h b`.

## References

* [S. A. Cook, *An observation on time-storage trade off*][Cook1974] (locator unverified)
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Definition 4.5 and
  Theorem 4.8
* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990], SIAM J. Discrete Math. 3(2):255–265
* [R. Raz and P. McKenzie, *Separation of the Monotone NC Hierarchy*][RazMcKenzie1999] (locator
  unverified)
* [M. Göös, T. Pitassi, and T. Watson, *Deterministic Communication vs. Partition
  Number*][GoosPitassiWatson2018], Theorem 3
* [A. Chattopadhyay, Y. Filmus, S. Koroth, O. Meir, and T. Pitassi, *Query-to-Communication Lifting
  Using Low-Discrepancy Gadgets*][ChattopadhyayFilmusKorothMeirPitassi2021], arXiv:1904.13056v4,
  Lemma 3.9 and Section 4.1 (main theorem locator unverified)
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.BitString Cslib.Pebbling Cslib.Communication Cslib.Communication.Lifting
open Cslib.Probability Finset

/-! ## Pyramid input coordinates -/

private theorem sum_sub_eq_pyramidVertexCount (h : ℕ) :
    (∑ k : Fin (h + 1), (h + 1 - k.val)) = PyramidVertex.count h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
    have h1 := PyramidVertex.two_mul_count h
    have h2 := PyramidVertex.two_mul_count (h + 1)
    nlinarith

/-- Input coordinates of the monotone pyramid generation function `pyramidPebbleFn h b`. -/
inductive PyramidInput (h b : ℕ) : Type where
  /-- Local consistency bit for vertex `v` and label triple `(a₁, a₂, a)`. -/
  | node (v : PyramidVertex h) (a₁ a₂ a : BitString b)
  /-- Sink acceptance bit for label `a` at `PyramidVertex.top h`. -/
  | sink (a : BitString b)
  deriving DecidableEq

/-- The underlying vertex of `pyramid h` associated with an input coordinate. -/
private def PyramidInput.vertex {h b : ℕ} : PyramidInput h b → PyramidVertex h
  | .node v _ _ _ => v
  | .sink _ => PyramidVertex.top h

/-- Number of Boolean inputs of `pyramidPebbleFn h b`. -/
@[expose] def pyramidInputSize (h b : ℕ) : ℕ :=
  PyramidVertex.count h * 8 ^ b + 2 ^ b

theorem pyramidInputSize_pos (h b : ℕ) : 0 < pyramidInputSize h b :=
  Nat.add_pos_right _ (Nat.two_pow_pos b)

private instance instNeZeroPyramidInputSize (h b : ℕ) : NeZero (pyramidInputSize h b) :=
  ⟨(pyramidInputSize_pos h b).ne'⟩

private def pyramidInputSumEquiv (h b : ℕ) :
    PyramidInput h b ≃
      (PyramidVertex h × BitString b × BitString b × BitString b) ⊕ BitString b where
  toFun
    | .node v a₁ a₂ a => .inl (v, a₁, a₂, a)
    | .sink a => .inr a
  invFun
    | .inl (v, a₁, a₂, a) => .node v a₁ a₂ a
    | .inr a => .sink a
  left_inv c := by cases c <;> rfl
  right_inv c := by rcases c with ⟨v, a₁, a₂, a⟩ | a <;> rfl

/-- Explicit computable bijection between `PyramidInput h b` and `Fin (pyramidInputSize h b)`. -/
def pyramidInputEquiv (h b : ℕ) : PyramidInput h b ≃ Fin (pyramidInputSize h b) :=
  let eTriple : (BitString b × BitString b × BitString b) ≃ Fin (8 ^ b) :=
    ((Equiv.prodCongr (BitString.equivFin b)
      ((Equiv.prodCongr (BitString.equivFin b) (BitString.equivFin b)).trans
        finProdFinEquiv)).trans finProdFinEquiv).trans
      (finCongr (by rw [← mul_pow, ← mul_pow]; rfl))
  let eNode : (PyramidVertex h × BitString b × BitString b × BitString b) ≃
      Fin (PyramidVertex.count h * 8 ^ b) :=
    (Equiv.prodCongr (PyramidVertex.equivFin h) eTriple).trans finProdFinEquiv
  (pyramidInputSumEquiv h b).trans
    ((Equiv.sumCongr eNode (BitString.equivFin b)).trans finSumFinEquiv)

/-- Underlying natural index of a `.node` coordinate under `pyramidInputEquiv`. -/
@[simp] theorem val_pyramidInputEquiv_node (h b : ℕ) (v : PyramidVertex h)
    (a₁ a₂ a : BitString b) :
    (pyramidInputEquiv h b (.node v a₁ a₂ a)).val =
      v.index * 8 ^ b +
        ((BitString.equivFin b a₁).val * (2 ^ b * 2 ^ b) +
          ((BitString.equivFin b a₂).val * 2 ^ b + (BitString.equivFin b a).val)) := by
  change (((BitString.equivFin b a).val + 2 ^ b * (BitString.equivFin b a₂).val) +
      (2 ^ b * 2 ^ b) * (BitString.equivFin b a₁).val) +
    8 ^ b * (PyramidVertex.equivFin h v).val = _
  rw [PyramidVertex.val_equivFin]
  ring

/-- Underlying natural index of a `.sink` coordinate under `pyramidInputEquiv`. -/
@[simp] theorem val_pyramidInputEquiv_sink (h b : ℕ) (a : BitString b) :
    (pyramidInputEquiv h b (.sink a)).val =
      PyramidVertex.count h * 8 ^ b + (BitString.equivFin b a).val := by
  change PyramidVertex.count h * 8 ^ b + (BitString.equivFin b a).val = _
  rfl

/-! ## The monotone pyramid generation function -/

/-- Bottom-up monotone reachability predicate on `pyramid h` with label alphabet `BitString b`:
`pyramidReachable h b w k j hj a` holds iff label `a` can be generated at vertex `⟨k, j, hj⟩`. -/
@[expose] def pyramidReachable (h b : ℕ) (w : PyramidInput h b → Bool) :
    (k j : ℕ) → k + j ≤ h → BitString b → Bool
  | 0, j, hj, a => w (.node ⟨0, j, hj⟩ (fun _ => false) (fun _ => false) a)
  | k + 1, j, hj, a =>
    decide (∃ a₁ a₂ : BitString b,
      pyramidReachable h b w k j (by omega) a₁ = true ∧
      pyramidReachable h b w k (j + 1) (by omega) a₂ = true ∧
      w (.node ⟨k + 1, j, hj⟩ a₁ a₂ a) = true)

/-- Unindexed evaluation of the monotone pyramid generation function. -/
@[expose] def pyramidEval (h b : ℕ) (w : PyramidInput h b → Bool) : Bool :=
  decide (∃ a : BitString b,
    pyramidReachable h b w h 0 (by omega) a = true ∧ w (.sink a) = true)

/-- **The monotone pyramid generation function** (`Gen` on `Π_h` with `2 ^ b` labels per vertex),
indexed on `BitString (pyramidInputSize h b)`. -/
def pyramidPebbleFn (h b : ℕ) : BooleanFunction (pyramidInputSize h b) :=
  fun w => pyramidEval h b (w ∘ pyramidInputEquiv h b)

/-- Interface unfolding for `pyramidPebbleFn`. -/
@[simp] theorem pyramidPebbleFn_apply (h b : ℕ) (w : BitString (pyramidInputSize h b)) :
    pyramidPebbleFn h b w = pyramidEval h b (w ∘ pyramidInputEquiv h b) := by
  rfl

private theorem pyramidReachable_mono {h b : ℕ} {w w' : PyramidInput h b → Bool} (hww : w ≤ w') :
    ∀ (k j : ℕ) (hj : k + j ≤ h) (a : BitString b),
      pyramidReachable h b w k j hj a = true → pyramidReachable h b w' k j hj a = true
  | 0, j, hj, a, ha => Bool.eq_true_of_true_le (ha ▸ hww _)
  | k + 1, j, hj, a, ha => by
    simp only [pyramidReachable, decide_eq_true_eq] at ha ⊢
    obtain ⟨a₁, a₂, h₁, h₂, hw⟩ := ha
    exact ⟨a₁, a₂,
      pyramidReachable_mono hww k j (by omega) a₁ h₁,
      pyramidReachable_mono hww k (j + 1) (by omega) a₂ h₂,
      Bool.eq_true_of_true_le (hw ▸ hww _)⟩

/-- `pyramidPebbleFn h b` is monotone for all `h` and `b`. -/
theorem monotone_pyramidPebbleFn (h b : ℕ) : Monotone (pyramidPebbleFn h b) := by
  intro w w' hww
  cases h1 : pyramidPebbleFn h b w
  · exact Bool.false_le _
  · suffices h2 : pyramidPebbleFn h b w' = true by rw [h2]
    simp only [pyramidPebbleFn, pyramidEval, decide_eq_true_eq] at h1 ⊢
    obtain ⟨a, hr, hs⟩ := h1
    exact ⟨a, pyramidReachable_mono (fun _ => hww _) h 0 (by omega) a hr,
      Bool.eq_true_of_true_le (hs ▸ hww _)⟩

/-! ## Planted yes/no instances and monotone KW reduction -/

/-- Alice's planted yes-instance encoding a vertex labeling `x : PyramidVertex h → BitString b`. -/
private def pyramidAliceInput (h b : ℕ) (x : PyramidVertex h → BitString b) :
    PyramidInput h b → Bool
  | .node v a₁ a₂ a =>
    match hv : v.level with
    | 0 => decide (a₁ = (fun _ => false) ∧ a₂ = (fun _ => false) ∧ a = x v)
    | k + 1 =>
      decide (a₁ = x ⟨k, v.pos, by have := v.le; omega⟩ ∧
        a₂ = x ⟨k, v.pos + 1, by have := v.le; omega⟩ ∧
        a = x v)
  | .sink a => decide (a = x (PyramidVertex.top h))

/-- Bob's planted no-instance encoding `y : PyramidVertex h → BitString b` relative to a gadget
`g : BitString b → BitString b → Bool`. A coordinate is `false` exactly when the induced local
Boolean labeling falsifies the corresponding pebbling clause. -/
private def pyramidBobInput (h b : ℕ) (g : BitString b → BitString b → Bool)
    (y : PyramidVertex h → BitString b) : PyramidInput h b → Bool
  | .node v a₁ a₂ a =>
    match hv : v.level with
    | 0 => g a (y v)
    | k + 1 =>
      !(g a₁ (y ⟨k, v.pos, by have := v.le; omega⟩) &&
        g a₂ (y ⟨k, v.pos + 1, by have := v.le; omega⟩)) || g a (y v)
  | .sink a => !(g a (y (PyramidVertex.top h)))

private theorem pyramidReachable_aliceInput (h b : ℕ) (x : PyramidVertex h → BitString b) :
    ∀ (k j : ℕ) (hj : k + j ≤ h),
      pyramidReachable h b (pyramidAliceInput h b x) k j hj (x ⟨k, j, hj⟩) = true
  | 0, j, hj => by
    simp only [pyramidReachable, pyramidAliceInput, and_self, decide_true]
  | k + 1, j, hj => by
    simp only [pyramidReachable, decide_eq_true_eq]
    refine ⟨x ⟨k, j, by omega⟩, x ⟨k, j + 1, by omega⟩,
      pyramidReachable_aliceInput h b x k j (by omega),
      pyramidReachable_aliceInput h b x k (j + 1) (by omega), ?_⟩
    simp only [pyramidAliceInput, and_self, decide_true]

/-- Every Alice input evaluates to `true` under `pyramidEval h b`. -/
private theorem pyramidEval_aliceInput (h b : ℕ) (x : PyramidVertex h → BitString b) :
    pyramidEval h b (pyramidAliceInput h b x) = true := by
  simp only [pyramidEval, decide_eq_true_eq]
  exact ⟨x (PyramidVertex.top h),
    pyramidReachable_aliceInput h b x h 0 (by omega),
    by simp only [pyramidAliceInput, decide_true]⟩

private theorem gadget_true_of_pyramidReachable_bobInput (h b : ℕ)
    (g : BitString b → BitString b → Bool) (y : PyramidVertex h → BitString b) :
    ∀ (k j : ℕ) (hj : k + j ≤ h) (a : BitString b),
      pyramidReachable h b (pyramidBobInput h b g y) k j hj a = true →
      g a (y ⟨k, j, hj⟩) = true
  | 0, j, hj, a, ha => by
    simpa only [pyramidReachable, pyramidBobInput] using ha
  | k + 1, j, hj, a, ha => by
    simp only [pyramidReachable, decide_eq_true_eq] at ha
    obtain ⟨a₁, a₂, h₁, h₂, hnode⟩ := ha
    have hg₁ := gadget_true_of_pyramidReachable_bobInput h b g y k j (by omega) a₁ h₁
    have hg₂ := gadget_true_of_pyramidReachable_bobInput h b g y k (j + 1) (by omega) a₂ h₂
    simp only [pyramidBobInput, hg₁, hg₂, Bool.and_self, Bool.not_true, Bool.false_or] at hnode
    exact hnode

/-- Every Bob input evaluates to `false` under `pyramidEval h b`, regardless of the gadget `g`. -/
private theorem pyramidEval_bobInput (h b : ℕ) (g : BitString b → BitString b → Bool)
    (y : PyramidVertex h → BitString b) :
    pyramidEval h b (pyramidBobInput h b g y) = false :=
  Bool.eq_false_iff.2 fun htrue => by
    simp only [pyramidEval, decide_eq_true_eq] at htrue
    obtain ⟨a, hr, hs⟩ := htrue
    have htop : g a (y (PyramidVertex.top h)) = true :=
      gadget_true_of_pyramidReachable_bobInput h b g y h 0 (by omega) a hr
    simp [pyramidBobInput, htop] at hs

/-- Any coordinate witnessing `ExceedsAt` between `pyramidAliceInput` and `pyramidBobInput` yields
a valid answer to `PebblingSearch (pyramid h) (PyramidVertex.top h)` on the composed assignment
`fun v => g (x v) (y v)`. -/
private theorem pebblingSearch_of_exceedsAt {h b : ℕ} {g : BitString b → BitString b → Bool}
    {x y : PyramidVertex h → BitString b} {c : PyramidInput h b}
    (ha : pyramidAliceInput h b x c = true) (hb : pyramidBobInput h b g y c = false) :
    PebblingSearch (pyramid h) (PyramidVertex.top h) (fun v => g (x v) (y v)) c.vertex := by
  rcases c with ⟨⟨_ | k, j, hkj⟩, a₁, a₂, a⟩ | a
  · obtain ⟨-, -, rfl⟩ := by simpa only [pyramidAliceInput, decide_eq_true_eq] using ha
    exact Or.inr ⟨hb, fun u huv => by
      rw [pyramid_adj] at huv
      change 0 = u.level + 1 ∧ _ at huv
      omega⟩
  · obtain ⟨rfl, rfl, rfl⟩ := by simpa only [pyramidAliceInput, decide_eq_true_eq] using ha
    simp only [pyramidBobInput, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hb
    refine Or.inr ⟨hb.2, fun u huv => ?_⟩
    rw [pyramid_adj] at huv
    obtain ⟨hlvl, hpos | hpos⟩ := (huv : k + 1 = u.level + 1 ∧ (u.pos = j ∨ u.pos = j + 1))
    · exact (PyramidVertex.ext (Nat.succ.inj hlvl.symm) hpos : u = ⟨k, j, by omega⟩) ▸ hb.1.1
    · exact (PyramidVertex.ext (Nat.succ.inj hlvl.symm) hpos : u = ⟨k, j + 1, by omega⟩) ▸ hb.1.2
  · obtain rfl := by simpa only [pyramidAliceInput, decide_eq_true_eq] using ha
    exact Or.inl ⟨rfl, by simpa only [pyramidBobInput, Bool.not_eq_false'] using hb⟩

/-- A monotone KW protocol solving `ExceedsAt` for `pyramidPebbleFn h b` induces a deterministic
protocol of identical depth solving `PebblingSearch (pyramid h) (PyramidVertex.top h) ∘ g^n`. -/
private theorem solves_pebblingSearch_of_kwProtocol {h b : ℕ}
    (g : BitString b → BitString b → Bool)
    {p : KWProtocol (Fin (pyramidInputSize h b))}
    (hp : p.Solves ExceedsAt {w | pyramidPebbleFn h b w = true}
      {w | pyramidPebbleFn h b w = false}) :
    ∃ q : Protocol (Fin (PyramidVertex.count h) → BitString b)
        (Fin (PyramidVertex.count h) → BitString b) (PyramidVertex h),
      (∀ x y, PebblingSearch (pyramid h) (PyramidVertex.top h)
        (fun v => g (x (PyramidVertex.equivFin h v)) (y (PyramidVertex.equivFin h v)))
        (q.run x y)) ∧
      q.depth = p.depth := by
  let encA (x : Fin (PyramidVertex.count h) → BitString b) (i : Fin (pyramidInputSize h b)) :=
    pyramidAliceInput h b (x ∘ PyramidVertex.equivFin h) ((pyramidInputEquiv h b).symm i)
  let encB (y : Fin (PyramidVertex.count h) → BitString b) (i : Fin (pyramidInputSize h b)) :=
    pyramidBobInput h b g (y ∘ PyramidVertex.equivFin h) ((pyramidInputEquiv h b).symm i)
  refine ⟨(p.comap encA encB).map fun i => ((pyramidInputEquiv h b).symm i).vertex, fun x y => ?_,
    by simp only [Protocol.depth_map, Protocol.depth_comap]⟩
  have hex := hp (encA x)
    (by
      change pyramidEval h b (encA x ∘ pyramidInputEquiv h b) = true
      rw [show encA x ∘ pyramidInputEquiv h b =
          pyramidAliceInput h b (x ∘ PyramidVertex.equivFin h) from
        funext fun c => by simp only [Function.comp_apply, encA, Equiv.symm_apply_apply]]
      exact pyramidEval_aliceInput h b _)
    (encB y)
    (by
      change pyramidEval h b (encB y ∘ pyramidInputEquiv h b) = false
      rw [show encB y ∘ pyramidInputEquiv h b =
          pyramidBobInput h b g (y ∘ PyramidVertex.equivFin h) from
        funext fun c => by simp only [Function.comp_apply, encB, Equiv.symm_apply_apply]]
      exact pyramidEval_bobInput h b g _)
  simp only [Protocol.run_map, Protocol.run_comap]
  exact pebblingSearch_of_exceedsAt hex.1 hex.2

/-! ## Discrepancy lifting lower bounds -/

private theorem discrepancy_dotProduct_le_rpow (b : ℕ) :
    discrepancy (PMF.uniformOfFintype (BitString b × BitString b))
      (fun x y : BitString b => x ⬝ᵥ y) ≤ ((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ)) := by
  have hrhs_sq : (((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ))) ^ 2 = ((2 : ℝ) ^ b)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  refine (sq_le_sq₀ discrepancy_nonneg (by positivity)).1 ?_
  rw [hrhs_sq, ← one_div, le_div_iff₀ (by positivity)]
  exact discrepancy_dotProduct_sq_mul_two_pow_le b

/-- **Monotone KW communication depth lower bound for `pyramidPebbleFn h b`**: whenever `1 ≤ h`
and `PyramidVertex.count h ^ 2048 ≤ 2 ^ b`, every monotone KW protocol solving `ExceedsAt` for
`pyramidPebbleFn h b` has depth at least `(h + 1) * b / 768`. -/
theorem le_mul_depth_of_solves_exceedsAt_pyramidPebbleFn {h b : ℕ}
    (hh : 1 ≤ h) (hb : PyramidVertex.count h ^ 2048 ≤ 2 ^ b)
    {p : KWProtocol (Fin (pyramidInputSize h b))}
    (hp : p.Solves ExceedsAt {w | pyramidPebbleFn h b w = true}
      {w | pyramidPebbleFn h b w = false}) :
    (h + 1) * b ≤ 768 * p.depth := by
  obtain ⟨q, hq, hqd⟩ := solves_pebblingSearch_of_kwProtocol (fun x y : BitString b => x ⬝ᵥ y) hp
  let e := PyramidVertex.equivFin h
  obtain ⟨t, ht, hcost⟩ := exists_decisionTree_bitString (k := 1) (η := 1 / 2) le_rfl (by norm_num)
    (le_trans (by decide : 2 ≤ 3) (PyramidVertex.three_le_count hh))
    (by simpa only [one_pow, mul_one] using hb)
    (fun x y : BitString b => x ⬝ᵥ y) (discrepancy_dotProduct_le_rpow b)
    (fun z v => PebblingSearch (pyramid h) (PyramidVertex.top h) (z ∘ e) v) q hq
  have ht' : ∀ z : PyramidVertex h → Bool,
      PebblingSearch (pyramid h) (PyramidVertex.top h) z ((t.mapQueries e.symm).eval z) :=
    fun z => by
      simpa only [DecisionTree.eval_mapQueries, show (z ∘ e.symm) ∘ e = z from
        funext fun v => by simp only [Function.comp_apply, Equiv.symm_apply_apply]] using
        ht (z ∘ e.symm)
  have hdt : h + 1 ≤ t.depth := by
    simpa only [DecisionTree.depth_mapQueries] using
      le_depth_of_solves_pebblingSearch_pyramid (by omega : h ≠ 0) ht'
  exact (Nat.mul_le_mul_right b hdt).trans (by simpa only [mul_one, hqd] using hcost)

/-- **Unconditional monotone formula-depth lower bound for `pyramidPebbleFn h b`**. -/
theorem le_mul_eformulaDepth_pyramidPebbleFn {h b : ℕ}
    (hh : 1 ≤ h) (hb : PyramidVertex.count h ^ 2048 ≤ 2 ^ b) :
    (((h + 1) * b : ℕ) : ℕ∞) ≤ 768 * eformulaDepth (pyramidPebbleFn h b) := by
  rw [eformulaDepth_eq_ecomplexity]
  generalize he :
      Protocol.ecomplexity ExceedsAt {w | pyramidPebbleFn h b w = true}
        {w | pyramidPebbleFn h b w = false} = e
  induction e using ENat.recTopCoe with
  | top => simp
  | coe d =>
    obtain ⟨p, hp, hd⟩ := Protocol.ecomplexity_le_iff.1 he.le
    exact_mod_cast (le_mul_depth_of_solves_exceedsAt_pyramidPebbleFn hh hb hp).trans
      (Nat.mul_le_mul_left 768 hd)

/-- **Unconditional monotone circuit-depth lower bound for `pyramidPebbleFn h b`** (valid for
monotone circuits of arbitrary, even unbounded, size). -/
theorem le_mul_depth_of_computes_pyramidPebbleFn {h b : ℕ}
    (hh : 1 ≤ h) (hb : PyramidVertex.count h ^ 2048 ≤ 2 ^ b)
    (C : Circuit signature (pyramidInputSize h b) 1)
    (hC : C.Computes interpretation (single (pyramidPebbleFn h b))) :
    (h + 1) * b ≤ 768 * C.depth := by
  obtain ⟨p, hp, hpd⟩ := exists_kwProtocol_of_computes (hC.toFormula 0)
  have hle : (C.toFormula 0).depthWith binaryCost ≤ C.depth :=
    (C.depthWith_toFormula_le 0 binaryCost).trans
      (C.depthWith_le_depth fun op => by cases op <;> simp [binaryCost])
  exact (le_mul_depth_of_solves_exceedsAt_pyramidPebbleFn hh hb hp).trans
    (Nat.mul_le_mul_left 768 (hpd.trans hle))

/-! ## Exponential monotone formula leaf-size lower bound -/

/-- **Exponential monotone formula leaf-size lower bound for `pyramidPebbleFn h b`**. -/
theorem two_pow_lt_leafSize_pyramidPebbleFn {h b : ℕ}
    (hh : 1 ≤ h) (hb : PyramidVertex.count h ^ 2048 ≤ 2 ^ b)
    {F : Formula signature (pyramidInputSize h b)}
    (hF : F.Computes interpretation (pyramidPebbleFn h b)) :
    2 ^ ((h + 1) * b / 3072 - 1) < F.leafSize := by
  have h3 : (((h + 1) * b : ℕ) : ℕ∞) ≤ 768 * ((4 * Nat.clog 2 F.leafSize : ℕ) : ℕ∞) :=
    (le_mul_eformulaDepth_pyramidPebbleFn hh hb).trans
      (mul_le_mul_right (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        eformulaDepth_le_four_mul_clog hF) 768)
  have hnat : (h + 1) * b ≤ 768 * (4 * Nat.clog 2 F.leafSize) := by exact_mod_cast h3
  have hb_pos : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · have hle : ∀ e ≠ 0, PyramidVertex.count h ≤ PyramidVertex.count h ^ e :=
        fun _ he => Nat.le_self_pow he _
      exact absurd ((PyramidVertex.three_le_count hh).trans
        ((hle 2048 (Nat.succ_ne_zero 2047)).trans hb)) (by decide)
    · exact hpos
  have hpos : 0 < (h + 1) * b := Nat.mul_pos (by omega) hb_pos
  exact (Nat.pow_le_pow_right (by omega) (by omega : (h + 1) * b / 3072 - 1 ≤
    Nat.clog 2 F.leafSize - 1)).trans_lt ((Nat.lt_clog_iff_pow_lt (by omega)).1 (by omega))

/-! ## Explicit linear-size, low-depth monotone circuit upper bound -/

private def or2Circuit : Circuit signature (1 + 1) 1 :=
  Circuit.oneGate (σ := signature) .or fun i =>
    if i.val = 0 then Fin.castAdd 1 0 else Fin.natAdd 1 0

private theorem eval_or2Circuit (u v : Fin 1 → Bool) :
    or2Circuit.eval interpretation (Fin.append u v) 0 = (u 0 || v 0) := by
  simp only [or2Circuit, Circuit.eval_oneGate, interpretation_or, Fin.val_zero, ↓reduceIte,
    Fin.val_one, one_ne_zero, Fin.append_left, Fin.append_right]

private def orBalanced (n : ℕ) (l : List (Circuit signature n 1)) : Circuit signature n 1 :=
  Circuit.balanced or2Circuit (Circuit.oneGate (σ := signature) (.const false) Fin.elim0) l

private theorem eval_orBalanced {n : ℕ} (l : List (Circuit signature n 1)) (x : BitString n) :
    (orBalanced n l).eval interpretation x 0 = l.any fun c => c.eval interpretation x 0 :=
  (congrFun (Circuit.eval_balanced ..) 0).trans <| List.balancedFold_induction
    (op := fun u v => or2Circuit.eval interpretation (Fin.append u v))
    (e := (Circuit.oneGate (σ := signature) (.const false) Fin.elim0).eval interpretation x)
    (f := fun c => c.eval interpretation x)
    (p := fun l (u : Fin 1 → Bool) => u 0 = l.any fun c => c.eval interpretation x 0)
    rfl (fun _ => by simp)
    (fun _ _ _ _ _ _ hu hv => by rw [eval_or2Circuit, hu, hv, List.any_append]) l

private theorem size_orBalanced_le {n s : ℕ} {l : List (Circuit signature n 1)} (hl : l ≠ [])
    (hs : ∀ c ∈ l, c.size ≤ s) :
    (orBalanced n l).size ≤ l.length * (s + 1) := by
  rw [orBalanced, Circuit.size_balanced or2Circuit _ hl, or2Circuit, Circuit.size_oneGate, mul_one]
  have hsum : (l.map Circuit.size).sum ≤ l.length * s := List.sum_map_le_length_mul hs
  have hsub : l.length - 1 ≤ l.length := Nat.sub_le _ _
  rw [Nat.mul_add, mul_one]
  omega

private theorem depth_orBalanced_le {n D : ℕ} {l : List (Circuit signature n 1)} (hl : l ≠ [])
    (hd : ∀ c ∈ l, c.depth ≤ D) :
    (orBalanced n l).depth ≤ D + Nat.clog 2 l.length := by
  simpa only [orBalanced, or2Circuit, Circuit.depth_oneGate, one_mul] using
    Circuit.depth_balanced_le or2Circuit _ hd (fun h => absurd h hl)

private def and2Circuit {n : ℕ} (a b : Fin n) : Circuit signature n 1 :=
  Circuit.oneGate (σ := signature) .and fun i => if i.val = 0 then a else b

private theorem eval_and2Circuit {n : ℕ} (a b : Fin n) (x : BitString n) :
    (and2Circuit a b).eval interpretation x 0 = (x a && x b) := by
  simp only [and2Circuit, Circuit.eval_oneGate, interpretation_and, Fin.val_zero, ↓reduceIte,
    Fin.val_one, one_ne_zero]

private def and3Circuit {n : ℕ} (a₁ a₂ a₃ : Fin n) : Circuit signature n 1 :=
  (and2Circuit (n := 1 + 1) (Fin.castAdd 1 0) (Fin.natAdd 1 0)).comp
    ((and2Circuit a₁ a₂).append (Circuit.wiring signature fun _ => a₃))

private theorem eval_and3Circuit {n : ℕ} (a₁ a₂ a₃ : Fin n) (x : BitString n) :
    (and3Circuit a₁ a₂ a₃).eval interpretation x 0 = ((x a₁ && x a₂) && x a₃) := by
  simp only [and3Circuit, Circuit.eval_comp, eval_and2Circuit, Circuit.eval_append,
    Fin.append_left, Fin.append_right, Circuit.eval_wiring, Function.comp_apply]

private theorem depth_and3Circuit_le {n : ℕ} (a₁ a₂ a₃ : Fin n) :
    (and3Circuit a₁ a₂ a₃).depth ≤ 2 := by
  circuit_bound [and3Circuit, and2Circuit]

private def levelIdx {w b : ℕ} (j : ℕ) (hj : j < w) (a : BitString b) : Fin (w * 2 ^ b) :=
  ⟨j * 2 ^ b + (BitString.equivFin b a).val, by
    have hlt := (BitString.equivFin b a).isLt
    have h1 : (j + 1) * 2 ^ b ≤ w * 2 ^ b := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at h1
    omega⟩

private def pyramidLevel0Circuit (h b : ℕ) :
    Circuit signature (pyramidInputSize h b) (pyramidInputSize h b + (h + 1) * 2 ^ b) :=
  Circuit.wiring signature <| Fin.append id fun p =>
    let j := p.val / 2 ^ b
    have hj : 0 + j ≤ h := by
      have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).2 p.isLt
      omega
    let a := (BitString.equivFin b).symm ⟨p.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
    pyramidInputEquiv h b (.node ⟨0, j, hj⟩ (fun _ => false) (fun _ => false) a)

private def pyramidNodeTerms (h b k j : ℕ) (hkj : k + 1 + j ≤ h) (a : BitString b) :
    List (Circuit signature (pyramidInputSize h b + (h + 1 - k) * 2 ^ b) 1) :=
  List.ofFn fun q : Fin (2 ^ b * 2 ^ b) =>
    let a₁ := (BitString.equivFin b).symm
      ⟨q.val / 2 ^ b, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).2 q.isLt⟩
    let a₂ := (BitString.equivFin b).symm ⟨q.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
    and3Circuit
      (Fin.natAdd (pyramidInputSize h b) (levelIdx j (by omega) a₁))
      (Fin.natAdd (pyramidInputSize h b) (levelIdx (j + 1) (by omega) a₂))
      (Fin.castAdd ((h + 1 - k) * 2 ^ b)
        (pyramidInputEquiv h b (.node ⟨k + 1, j, hkj⟩ a₁ a₂ a)))

private def pyramidNodeCircuit (h b k j : ℕ) (hkj : k + 1 + j ≤ h) (a : BitString b) :
    Circuit signature (pyramidInputSize h b + (h + 1 - k) * 2 ^ b) 1 :=
  orBalanced _ (pyramidNodeTerms h b k j hkj a)

private theorem size_pyramidNodeCircuit_le (h b k j : ℕ) (hkj : k + 1 + j ≤ h) (a : BitString b) :
    (pyramidNodeCircuit h b k j hkj a).size ≤ 3 * 4 ^ b := by
  have hlen : (pyramidNodeTerms h b k j hkj a).length = 4 ^ b := by
    rw [pyramidNodeTerms, List.length_ofFn, ← mul_pow]
    rfl
  exact (hlen ▸ size_orBalanced_le (s := 2) (l := pyramidNodeTerms h b k j hkj a)
    (List.ne_nil_iff_length_pos.2 (hlen.symm ▸ Nat.pow_pos (by decide)))
    fun _ hc => let ⟨_, hq⟩ := List.mem_ofFn.1 hc; hq ▸ le_rfl).trans_eq (mul_comm _ _)

private theorem depth_pyramidNodeCircuit_le (h b k j : ℕ) (hkj : k + 1 + j ≤ h) (a : BitString b) :
    (pyramidNodeCircuit h b k j hkj a).depth ≤ 2 * b + 2 := by
  have hlen : (pyramidNodeTerms h b k j hkj a).length = 2 ^ (2 * b) := by
    rw [pyramidNodeTerms, List.length_ofFn, ← pow_add, ← two_mul]
  have hle := depth_orBalanced_le (D := 2) (l := pyramidNodeTerms h b k j hkj a)
    (List.ne_nil_iff_length_pos.2 (hlen.symm ▸ Nat.two_pow_pos _))
    fun _ hc => let ⟨_, hq⟩ := List.mem_ofFn.1 hc; hq ▸ depth_and3Circuit_le _ _ _
  rw [hlen, Nat.clog_pow _ _ one_lt_two] at hle
  rw [pyramidNodeCircuit]
  omega

private theorem eval_pyramidNodeCircuit {h b k j : ℕ} (hkj : k + 1 + j ≤ h) (a : BitString b)
    (x : BitString (pyramidInputSize h b))
    (y : BitString (pyramidInputSize h b + (h + 1 - k) * 2 ^ b))
    (hyL : ∀ i, y (Fin.castAdd ((h + 1 - k) * 2 ^ b) i) = x i)
    (hyR : ∀ (j' : ℕ) (hj' : k + j' ≤ h) (a' : BitString b),
      y (Fin.natAdd (pyramidInputSize h b) (levelIdx j' (by omega) a')) =
        pyramidReachable h b (x ∘ pyramidInputEquiv h b) k j' hj' a') :
    (pyramidNodeCircuit h b k j hkj a).eval interpretation y 0 =
      pyramidReachable h b (x ∘ pyramidInputEquiv h b) (k + 1) j hkj a := by
  rw [pyramidNodeCircuit, eval_orBalanced, pyramidReachable, Bool.eq_iff_iff]
  simp only [List.any_eq_true, pyramidNodeTerms, List.mem_ofFn, exists_exists_eq_and,
    eval_and3Circuit, hyL, hyR j (by omega), hyR (j + 1) (by omega), decide_eq_true_eq,
    Bool.and_eq_true]
  refine ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ => ⟨_, _, h1, h2, h3⟩, fun ⟨a₁, a₂, h1, h2, h3⟩ =>
    ⟨levelIdx (BitString.equivFin b a₁).val (BitString.equivFin b a₁).isLt a₂, by
      simpa only [levelIdx, Nat.mul_add_div_of_lt _ (BitString.equivFin b a₂).isLt,
        Nat.mul_add_mod_of_lt (a := _) (BitString.equivFin b a₂).isLt,
        Fin.eta, Equiv.symm_apply_apply, Function.comp_apply] using
        And.intro (And.intro h1 h2) h3⟩⟩

private def pyramidStepCircuit (h b k : ℕ) (hk : k + 1 ≤ h) :
    Circuit signature (pyramidInputSize h b + (h + 1 - k) * 2 ^ b)
      (pyramidInputSize h b + (h + 1 - (k + 1)) * 2 ^ b) :=
  (Circuit.wiring signature (Fin.castAdd ((h + 1 - k) * 2 ^ b))).append <|
    Circuit.pi fun p =>
      let j := p.val / 2 ^ b
      have hj : k + 1 + j ≤ h := by
        have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).2 p.isLt
        omega
      let a := (BitString.equivFin b).symm ⟨p.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
      pyramidNodeCircuit h b k j hj a

private def pyramidLevelsCircuit (h b : ℕ) :
    (k : ℕ) → k ≤ h →
      Circuit signature (pyramidInputSize h b) (pyramidInputSize h b + (h + 1 - k) * 2 ^ b)
  | 0, _ => pyramidLevel0Circuit h b
  | k + 1, hk => (pyramidStepCircuit h b k hk).comp (pyramidLevelsCircuit h b k (by omega))

private theorem sum_range_sub_le_pyramidVertexCount (h : ℕ) :
    ∀ k ≤ h, (∑ r ∈ Finset.range k, (h - r)) ≤ PyramidVertex.count h := fun k hk => by
  rw [← sum_sub_eq_pyramidVertexCount h, Fin.sum_univ_eq_sum_range]
  exact (Finset.sum_le_sum fun r _ => by omega).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))

private theorem pyramidLevelsCircuit_spec (h b : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ h),
      (pyramidLevelsCircuit h b k hk).size ≤ (∑ r ∈ Finset.range k, (h - r)) * (3 * 8 ^ b) ∧
      (pyramidLevelsCircuit h b k hk).depth ≤ k * (2 * b + 2) ∧
      (∀ x i,
        (pyramidLevelsCircuit h b k hk).eval interpretation x
          (Fin.castAdd ((h + 1 - k) * 2 ^ b) i) = x i) ∧
      (∀ x (j : ℕ) (hj : k + j ≤ h) (a : BitString b),
        (pyramidLevelsCircuit h b k hk).eval interpretation x
          (Fin.natAdd (pyramidInputSize h b) (levelIdx j (by omega) a)) =
            pyramidReachable h b (x ∘ pyramidInputEquiv h b) k j hj a)
  | 0, _ =>
    ⟨by simp [pyramidLevelsCircuit, pyramidLevel0Circuit],
      by simp [pyramidLevelsCircuit, pyramidLevel0Circuit],
      fun _ _ => by simp [pyramidLevelsCircuit, pyramidLevel0Circuit],
      fun x j hj a => by
      simp only [pyramidLevelsCircuit, pyramidLevel0Circuit, Circuit.eval_wiring,
        Function.comp_apply, Nat.sub_zero, Fin.append_right, levelIdx,
        Nat.mul_add_div_of_lt j (BitString.equivFin b a).isLt,
        Nat.mul_add_mod_of_lt (a := j) (BitString.equivFin b a).isLt,
        Fin.eta, Equiv.symm_apply_apply, pyramidReachable]⟩
  | k + 1, hk => by
    obtain ⟨hs, hd, hevL, hevR⟩ := pyramidLevelsCircuit_spec h b k (by omega)
    have hstep_s : (pyramidStepCircuit h b k hk).size ≤ (h - k) * (3 * 8 ^ b) := by
      simp only [pyramidStepCircuit, Circuit.size_append, Circuit.size_wiring, zero_add,
        Circuit.size_pi]
      have h8 : 2 ^ b * 4 ^ b = 8 ^ b := by
        rw [← mul_pow]
        rfl
      exact (Finset.sum_le_sum fun _ _ => size_pyramidNodeCircuit_le h b k _ _ _).trans <| by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Nat.succ_sub_succ]
        nlinarith
    refine ⟨by rw [pyramidLevelsCircuit, Circuit.size_comp, Finset.sum_range_succ, Nat.add_mul]
               exact Nat.add_le_add hs hstep_s,
      by have := depth_pyramidNodeCircuit_le h b k
         circuit_bound [pyramidLevelsCircuit, pyramidStepCircuit],
      fun x i => by
        simp only [pyramidLevelsCircuit, Circuit.eval_comp, pyramidStepCircuit, Circuit.eval_append,
          Fin.append_left, Circuit.eval_wiring, Function.comp_apply, hevL],
      fun x j hj a => by
        simp only [pyramidLevelsCircuit, Circuit.eval_comp, pyramidStepCircuit, Circuit.eval_append,
          Fin.append_right, Circuit.eval_pi, levelIdx,
          Nat.mul_add_div_of_lt j (BitString.equivFin b a).isLt,
          Nat.mul_add_mod_of_lt (a := j) (BitString.equivFin b a).isLt,
          Fin.eta, Equiv.symm_apply_apply]
        exact eval_pyramidNodeCircuit hj a x _ (hevL x) (hevR x)⟩

private def pyramidSinkTerms (h b : ℕ) :
    List (Circuit signature (pyramidInputSize h b + (h + 1 - h) * 2 ^ b) 1) :=
  List.ofFn fun i : Fin (2 ^ b) =>
    let a := (BitString.equivFin b).symm i
    and2Circuit
      (Fin.natAdd (pyramidInputSize h b) (levelIdx 0 (by omega) a))
      (Fin.castAdd ((h + 1 - h) * 2 ^ b) (pyramidInputEquiv h b (.sink a)))

private def pyramidSinkCircuit (h b : ℕ) :
    Circuit signature (pyramidInputSize h b + (h + 1 - h) * 2 ^ b) 1 :=
  orBalanced _ (pyramidSinkTerms h b)

/-- **Explicit linear-size, low-depth monotone circuit upper bound for `pyramidPebbleFn h b`**:
there is a monotone circuit over `Monotone.signature` computing `pyramidPebbleFn h b` with at most
`3 * pyramidInputSize h b` gates and depth at most `(2 * h + 1) * (b + 1)`. -/
theorem exists_monotoneCircuit_pyramidPebbleFn (h b : ℕ) :
    ∃ C : Circuit signature (pyramidInputSize h b) 1,
      C.Computes interpretation (single (pyramidPebbleFn h b)) ∧
      C.size ≤ 3 * pyramidInputSize h b ∧
      C.depth ≤ (2 * h + 1) * (b + 1) := by
  obtain ⟨hs, hd, hevL, hevR⟩ := pyramidLevelsCircuit_spec h b h le_rfl
  have hlen : (pyramidSinkTerms h b).length = 2 ^ b := List.length_ofFn
  have hne : pyramidSinkTerms h b ≠ [] :=
    List.ne_nil_iff_length_pos.2 (hlen.symm ▸ Nat.two_pow_pos b)
  have hsink_s : (pyramidSinkCircuit h b).size ≤ 2 * 2 ^ b :=
    (hlen ▸ size_orBalanced_le (s := 1) (l := pyramidSinkTerms h b) hne
      fun _ hc => let ⟨_, hq⟩ := List.mem_ofFn.1 hc; hq ▸ le_rfl).trans_eq (mul_comm _ _)
  have hsink_d : (pyramidSinkCircuit h b).depth ≤ b + 1 := by
    have hle := depth_orBalanced_le (D := 1) (l := pyramidSinkTerms h b) hne
      fun _ hc => let ⟨_, hq⟩ := List.mem_ofFn.1 hc; hq ▸ (Circuit.depth_oneGate _ _).le
    rw [hlen, Nat.clog_pow _ _ one_lt_two] at hle
    rw [pyramidSinkCircuit]
    omega
  refine ⟨(pyramidSinkCircuit h b).comp (pyramidLevelsCircuit h b h le_rfl),
    fun x => funext fun j => ?_, ?_, (Circuit.depth_comp_le _ _).trans (by linarith)⟩
  · rw [Fin.eq_zero j]
    simp only [Circuit.eval_comp, pyramidSinkCircuit, eval_orBalanced, single,
      pyramidPebbleFn, pyramidEval]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, pyramidSinkTerms, List.mem_ofFn, exists_exists_eq_and,
      eval_and2Circuit, hevL, hevR x 0 (by omega), decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨_, h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨BitString.equivFin b a, by
      simpa only [Equiv.symm_apply_apply, Function.comp_apply] using And.intro h1 h2⟩⟩
  · rw [Circuit.size_comp]
    have := hs.trans (Nat.mul_le_mul_right _ (sum_range_sub_le_pyramidVertexCount h h le_rfl))
    simp only [pyramidInputSize]
    linarith

end Cslib.Circuits.Monotone
