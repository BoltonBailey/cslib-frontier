/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/
module
-- upstream: candidate
public import CslibFrontier.Crypto.Primitives.BlockCipher.Modes
public import CslibFrontier.Foundations.Data.BitString.PadBlocks
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Control.Monad.Writer
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# CBC-MAC Finite Uniform-Random-Function Bounds and Forgery Separations

Formalizes the Cipher Block Chaining Message Authentication Code (CBC-MAC) over `BitString n`, its
prefix-free smoothness, the information-theoretic uniform-random-function step
`abs_cbcUniformFunctionSuccess_sub_cbcIdealSuccess_le` (#6046) toward prefix-free CBC-MAC PRF
security ([BonehShoup2023], Section 6.4.1, Theorem 6.3, pp. 226–229; [KatzLindell2020], Section
4.4.2, pp. 123–127) bounding `cbcMacFinite g` for a uniform random function
`g : BitString n → BitString n` rather than a keyed computational PRF, and explicit forgery
counterexamples for six relaxations of basic CBC-MAC ([KatzLindell2020], Section 4.4, pp. 120–127,
and Chapter 4 Exercises, p. 140ff.; interior [KatzLindell2020] numbering from the existing module
notes, see `manual/sources.md`).

## Main definitions

* `cbcMacBlocks`, `CBCInput`, `cbcInputBlocks`, `cbcMacFinite`: basic CBC-MAC block folding and
  bounded nonempty block-vector domain.
* `CBCPrefixFree`, `CBCSmooth`: prefix-free query-list predicate and `(q, ℓ, δ)`-smoothness for
  random-function CBC-MAC.
* `CBCOracleSpec`, `cbcQueryRun`, `CBCAdmissible`, `cbcUniformFunctionSuccess`, `cbcIdealSuccess`:
  adaptive oracle distinguishers as `OracleComp (CBCOracleSpec n ℓ) Bool` programs, their
  query-logging run through `OracleComp.interpret`, the execution-based prefix-free query budget,
  and uniform-block-function vs. ideal-MAC acceptance probabilities for the information-theoretic
  step (#6046).
* `ForgeryTrace`, `ForgeryTrace.Valid`, `cbcTwoToFourAttack`, `cbcToThreeAttack`, `cbcAllTagsTwo`,
  `cbcLeakedTagsAttack`, `cbcRandomIVMac`, `cbcRandomIVAttack`, `lengthAppendedCBC`,
  `cbcLengthSuffixAttack`, `zeroPadCBC`, `zeroPadAttack`: explicit CBC-MAC forgery constructions
  for Exercises 4.13–4.16 (the all-ones block is `(1 : BitString n)`, zero padding is
  `List.rightpad`, and block splitting is `BitString.padBlocks`).

## Main results

* `cbcMacBlocks_append`, `getLast_cbcEncryptBlocks_eq_cbcMacBlocks`: chaining composition identity
  and equivalence between the final block of `cbcEncryptBlocks` and `cbcMacBlocks`.
* `cbcSmooth_iff`, `cbcSmooth_of_prefixFree`: counting characterization and `(q, ℓ, q^2 * ℓ^2 /
  (2 * 2^n))`-smoothness of prefix-free CBC-MAC, sharpening [KatzLindell2020], Claim 4.13.
* `abs_cbcUniformFunctionSuccess_sub_cbcIdealSuccess_le`: information-theoretic
  uniform-random-function step
  `|cbcUniformFunctionSuccess - cbcIdealSuccess| ≤ q^2 * ℓ^2 / (2 * 2^n)` (#6046) toward prefix-free
  CBC-MAC PRF security ([BonehShoup2023], Section 6.4.1, Theorem 6.3, pp. 226–229;
  [KatzLindell2020], Section 4.4.2), bounding `cbcMacFinite g` for a uniform random function
  `g : BitString n → BitString n` rather than a keyed computational PRF.
* `cbcTwoToFourAttack_valid`, `cbcToThreeAttack_valid`, `cbcLeakedTagsAttack_valid`,
  `cbcRandomIVAttack_valid`, `cbcLengthSuffixAttack_valid_any_encoding`,
  `cbcLengthSuffixAttack_valid`, `rightpad_false_true_collide`, `zeroPadAttack_valid`:
  probability-`1` forgery attacks when prefix-freeness, tag hiding, fixed zero IV, length
  prepending, or injective padding is violated ([KatzLindell2020], Exercises 4.13–4.16).

## Implementation notes

* **Reversed-block representation:** Section 2 reverses each input block list (`cbcRevBlocks`) so
  that prefix-free message sets become suffix-free reversed lists. The chaining value
  `cbcRevChain g` and final block-function input `cbcRevLastInput g` depend only on strict
  suffixes (`cbcRevChain_congr`, `cbcRevLastInput_congr`).
* **Minimal collision events and re-tagging:** Ordering nodes lexicographically by
  `(length, block indices)` via `cbcNodeOrderKey`, any collision among node inputs descends by
  strong induction to a minimal-depth `CBCNodeCollisionEvent` whose penultimate node is fresh
  (`CBCNodeFresh`), bounding bad functions via a `Function.update` injection
  (`card_cbcNodeCollisionEvent`). On good functions, prefix-freeness ensures no query leaf is an
  ancestor of another node (`cbcLeaf_not_ancestor`), so `Function.extend` (`cbcRetag`) re-tags
  every query independently (`card_cbcGoodFunction_le`).
* **Adaptive distinguisher reduction:** Section 3 decomposes adaptive `OracleComp` runs fiberwise
  over reachable oracle traces (`reachableTraces`, `traceOutput`), applies per-trace smoothness
  (`cbcDecisionTrace_prob_lower_bound`), and bounds total-variation distance via
  `sum_filter_abs_sub_le` and `tsum_pmf_abs_sub_le`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 6.4.1, Theorem 6.3, pp. 226–229.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 4.4 (pp. 120–127) and Chapter 4 Exercises (p. 140ff.; interior theorem/exercise numbers
  not re-audited against the Chapter 4 body, see `manual/sources.md`).
-/
@[expose] public section

open Cslib.ForMathlib.Fintype (card_filter_forall_mem_eq)

namespace Cslib.Crypto
open Cslib.Probability
open scoped ENNReal
variable {n : ℕ}

/-! ### Section 1: Basic CBC-MAC Chaining ([KatzLindell2020], Section 4.4, Construction 4.9) -/

/-- **CBC-MAC chaining ([KatzLindell2020], Section 4.4, Construction 4.9)**: folds the CBC step
  `state ↦ g (state + block)` across a list of `n`-bit blocks starting from `iv` (which is `0` in
  standard basic CBC-MAC). -/
def cbcMacBlocks (g : BitString n → BitString n) (iv : BitString n)
    (msg : List (BitString n)) : BitString n :=
  msg.foldl (fun state block => g (state + block)) iv

section Chaining

variable (g : BitString n → BitString n) (iv : BitString n)

@[simp] theorem cbcMacBlocks_nil :
    cbcMacBlocks g iv [] = iv := rfl

@[simp] theorem cbcMacBlocks_cons (b : BitString n) (bs : List (BitString n)) :
    cbcMacBlocks g iv (b :: bs) = cbcMacBlocks g (g (iv + b)) bs := rfl

@[simp] theorem cbcMacBlocks_singleton (b : BitString n) :
    cbcMacBlocks g iv [b] = g (iv + b) := rfl

/-- Chaining identity for `cbcMacBlocks`: processing `xs ++ ys` from `iv` is identical to
  processing `ys` from the intermediate tag `cbcMacBlocks g iv xs`. -/
@[simp] theorem cbcMacBlocks_append (xs ys : List (BitString n)) :
    cbcMacBlocks g iv (xs ++ ys) = cbcMacBlocks g (cbcMacBlocks g iv xs) ys := by
  simp [cbcMacBlocks, List.foldl_append]

/-- The final block of multi-block CBC encryption (`cbcEncryptBlocks`) on a nonempty message
  equals the `cbcMacBlocks` tag from the same initial state `iv`. -/
theorem getLast_cbcEncryptBlocks_eq_cbcMacBlocks (b : BitString n) (bs : List (BitString n)) :
    (cbcEncryptBlocks g iv (b :: bs)).getLast (by simp) = cbcMacBlocks g iv (b :: bs) := by
  induction bs generalizing iv b with
  | nil => rfl
  | cons b' bs ih =>
    simp only [cbcEncryptBlocks_cons, cbcMacBlocks_cons]
    rw [List.getLast_cons (by simp)]
    exact ih (g (iv + b)) b'

end Chaining

/-- Nonempty block vectors of length between `1` and `ℓ` blocks (`Σ k : Fin ℓ, Fin (k + 1) →
  BitString n`), matching the non-empty bounded-length domain of [KatzLindell2020], Section 4.4. -/
abbrev CBCInput (n ℓ : ℕ) := Σ k : Fin ℓ, Fin (k.val + 1) → BitString n

/-- Decidable equality on `CBCInput n ℓ`, transported from the sigma type. Instance search does not
  find it through the `abbrev` inside compound types such as `List (CBCInput n ℓ × BitString n)`. -/
instance instDecidableEqCBCInput {ℓ : ℕ} : DecidableEq (CBCInput n ℓ) :=
  inferInstanceAs (DecidableEq (Σ k : Fin ℓ, Fin (k.val + 1) → BitString n))

/-- Convert a `CBCInput n ℓ` into its underlying nonempty list of `n`-bit blocks. -/
def cbcInputBlocks {ℓ : ℕ} (x : CBCInput n ℓ) : List (BitString n) :=
  List.ofFn x.2

@[simp] theorem length_cbcInputBlocks {ℓ : ℕ} (x : CBCInput n ℓ) :
    (cbcInputBlocks x).length = x.1.val + 1 := by
  simp [cbcInputBlocks]

theorem cbcInputBlocks_ne_nil {ℓ : ℕ} (x : CBCInput n ℓ) : cbcInputBlocks x ≠ [] := by
  simp [cbcInputBlocks]

/-- Basic CBC-MAC with zero initial state on a bounded nonempty block input `CBCInput n ℓ`. -/
def cbcMacFinite {ℓ : ℕ} (g : BitString n → BitString n) (x : CBCInput n ℓ) : BitString n :=
  cbcMacBlocks g 0 (cbcInputBlocks x)
/-! ### Section 2: Prefix-Free CBC-MAC Smoothness ([KatzLindell2020], Claim 4.13) -/
/-- A list of `CBCInput n ℓ` queries is prefix-free if no two distinct inputs have one block list
  as a prefix of the other ([KatzLindell2020], Section 4.4, p. 124). -/
def CBCPrefixFree {ℓ : ℕ} (queries : List (CBCInput n ℓ)) : Prop :=
  ∀ x ∈ queries, ∀ y ∈ queries, x ≠ y →
    ¬ (cbcInputBlocks x).IsPrefix (cbcInputBlocks y)
/-- **CBC smoothness ([KatzLindell2020], Section 4.4, p. 125)**: `CBCSmooth n q ℓ δ` states that
  for every injective family of `q` prefix-free queries of at most `ℓ` blocks and every
  assignment of target tags `tags : Fin q → BitString n`, a uniform random function `g :
  BitString n → BitString n` satisfies `∀ i, cbcMacFinite g (inputs i) = tags i` with probability
  at least `(1 - δ) * 2^(-n * q)`. -/
def CBCSmooth (n q ℓ : ℕ) (δ : ℝ) : Prop :=
  ∀ inputs : Fin q → CBCInput n ℓ, Function.Injective inputs →
    CBCPrefixFree (List.ofFn inputs) → ∀ tags : Fin q → BitString n,
    (1 - δ) * (2 : ℝ) ^ (-((n * q : ℕ) : ℤ)) ≤
      (((PMF.uniformOfFintype (BitString n → BitString n)).map fun g =>
        decide (∀ i, cbcMacFinite g (inputs i) = tags i)) true).toReal
private def cbcRevChain (g : BitString n → BitString n) : List (BitString n) → BitString n
  | [] => 0
  | b :: r => g (cbcRevChain g r + b)

private def cbcRevLastInput (g : BitString n → BitString n) : List (BitString n) → BitString n
  | [] => 0
  | b :: r => cbcRevChain g r + b

private theorem cbcRevChain_cons (g : BitString n → BitString n) (b : BitString n)
    (r : List (BitString n)) : cbcRevChain g (b :: r) = g (cbcRevLastInput g (b :: r)) := rfl

private theorem cbcRevChain_ne_nil (g : BitString n → BitString n) {l : List (BitString n)}
    (h : l ≠ []) : cbcRevChain g l = g (cbcRevLastInput g l) := by
  cases l with
  | nil => exact absurd rfl h
  | cons b r => rfl

private theorem cbcMacBlocks_zero_eq_cbcRevChain (g : BitString n → BitString n)
    (l : List (BitString n)) : cbcMacBlocks g 0 l = cbcRevChain g l.reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    simp [cbcMacBlocks_append, ih, cbcRevChain]

private theorem cbcMacFinite_eq_cbcRevChain {ℓ : ℕ} (g : BitString n → BitString n)
    (x : CBCInput n ℓ) : cbcMacFinite g x = cbcRevChain g (cbcInputBlocks x).reverse :=
  cbcMacBlocks_zero_eq_cbcRevChain g (cbcInputBlocks x)

private theorem cbcRevChain_congr (g g' : BitString n → BitString n) : ∀ r : List (BitString n),
      (∀ a, a <:+ r → a ≠ [] → g' (cbcRevLastInput g a) = g (cbcRevLastInput g a)) →
      cbcRevChain g' r = cbcRevChain g r
  | [], _ => rfl
  | b :: r, h => by
    have ih := cbcRevChain_congr g g' r
      (fun a ha hne => h a (ha.trans (List.suffix_cons b r)) hne)
    have e : cbcRevLastInput g' (b :: r) = cbcRevLastInput g (b :: r) := by
      simp [cbcRevLastInput, ih]
    rw [cbcRevChain_cons, cbcRevChain_cons, e]
    exact h _ (List.suffix_refl _) (List.cons_ne_nil _ _)

private theorem cbcRevLastInput_congr (g g' : BitString n → BitString n) (u : List (BitString n))
    (h : ∀ a, a <:+ u.tail → a ≠ [] → g' (cbcRevLastInput g a) = g (cbcRevLastInput g a)) :
    cbcRevLastInput g' u = cbcRevLastInput g u := by
  cases u with
  | nil => rfl
  | cons b r =>
    simp only [cbcRevLastInput]
    rw [cbcRevChain_congr g g' r h]

/-- Node `p` is fresh relative to `(u, p)` under `g` if no nonempty strict suffix of `u` or `p`
  evaluates to the same block-function input as `p`. -/
private structure CBCNodeFresh (g : BitString n → BitString n)
    (u p : List (BitString n)) : Prop where
  fresh_left : ∀ a, a <:+ u.tail → a ≠ [] → cbcRevLastInput g a ≠ cbcRevLastInput g p
  fresh_right : ∀ a, a <:+ p.tail → a ≠ [] → cbcRevLastInput g a ≠ cbcRevLastInput g p

/-- Minimal-depth collision event between reversed block lists `u` and `v`: `v` has a nonempty
  strict suffix `v.tail` that is fresh relative to `(u, v.tail)`, and `u` and `v` share the same
  final block-function input under `g`. -/
private structure CBCNodeCollisionEvent (g : BitString n → BitString n)
    (u v : List (BitString n)) : Prop where
  tail_ne_nil : v.tail ≠ []
  fresh : CBCNodeFresh g u v.tail
  lastInput_eq : cbcRevLastInput g u = cbcRevLastInput g v

private theorem cbcNodeCollisionEvent_update (g : BitString n → BitString n)
    (u : List (BitString n)) (b : BitString n)
    (p : List (BitString n)) (h : CBCNodeCollisionEvent g u (b :: p)) (z : BitString n) :
    g = Function.update (Function.update g (cbcRevLastInput g p) z)
      (cbcRevLastInput (Function.update g (cbcRevLastInput g p) z) p)
      (cbcRevLastInput (Function.update g (cbcRevLastInput g p) z) u + b) ∧
    z = (Function.update g (cbcRevLastInput g p) z)
      (cbcRevLastInput (Function.update g (cbcRevLastInput g p) z) p) := by
  have hp : p ≠ [] := h.tail_ne_nil
  -- Freshness ensures updating `g` at `cbcRevLastInput g p` leaves inputs for `p` and `u` intact.
  have e1 : cbcRevLastInput (Function.update g (cbcRevLastInput g p) z) p =
      cbcRevLastInput g p :=
    cbcRevLastInput_congr _ _ _ fun a ha hne =>
      Function.update_of_ne (h.fresh.fresh_right a ha hne) _ _
  have e2 : cbcRevLastInput (Function.update g (cbcRevLastInput g p) z) u =
      cbcRevLastInput g u :=
    cbcRevLastInput_congr _ _ _ fun a ha hne =>
      Function.update_of_ne (h.fresh.fresh_left a ha hne) _ _
  refine ⟨?_, ?_⟩
  · rw [e1, e2, Function.update_idem]
    have hgp : g (cbcRevLastInput g p) = cbcRevLastInput g u + b := by
      rw [h.lastInput_eq, cbcRevLastInput, BitString.add_cancel_right, cbcRevChain_ne_nil g hp]
    rw [← hgp, Function.update_eq_self]
  · rw [e1, Function.update_self]

open Classical in private theorem card_cbcNodeCollisionEvent (u v : List (BitString n)) :
    (Finset.univ.filter (fun g : BitString n → BitString n =>
      CBCNodeCollisionEvent g u v)).card * 2 ^ n ≤
        Fintype.card (BitString n → BitString n) := by
  rcases v with _ | ⟨b, p⟩
  · have hempty : ∀ g : BitString n → BitString n, ¬ CBCNodeCollisionEvent g u [] :=
      fun _ h => h.tail_ne_nil rfl
    simp [hempty]
  set S := Finset.univ.filter
    (fun g : BitString n → BitString n => CBCNodeCollisionEvent g u (b :: p))
  have hcard : (S ×ˢ (Finset.univ : Finset (BitString n))).card = S.card * 2 ^ n := by
    simp [Finset.card_product]
  rw [← hcard, ← Finset.card_univ]
  -- Re-assigning `g` at `cbcRevLastInput g p` injects `S × BitString n` into all functions `g`.
  apply Finset.card_le_card_of_injOn
    (fun gz : (BitString n → BitString n) × BitString n =>
      Function.update gz.1 (cbcRevLastInput gz.1 p) gz.2)
  · intro _ _
    exact Finset.mem_coe.2 (Finset.mem_univ _)
  · rintro ⟨g1, z1⟩ h1 ⟨g2, z2⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, S, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true] at h1 h2
    simp only at heq
    obtain ⟨r1, s1⟩ := cbcNodeCollisionEvent_update g1 u b p h1 z1
    obtain ⟨r2, s2⟩ := cbcNodeCollisionEvent_update g2 u b p h2 z2
    rw [heq] at r1 s1
    have hg : g1 = g2 := r1.trans r2.symm
    subst hg
    rw [s1, ← s2]

private def cbcRevBlocks {ℓ : ℕ} (x : CBCInput n ℓ) : List (BitString n) :=
  (cbcInputBlocks x).reverse

private theorem length_cbcRevBlocks {ℓ : ℕ} (x : CBCInput n ℓ) :
    (cbcRevBlocks x).length = x.1.val + 1 := by
  simp [cbcRevBlocks]

private theorem cbcRevBlocks_ne_nil {ℓ : ℕ} (x : CBCInput n ℓ) : cbcRevBlocks x ≠ [] :=
  List.reverse_ne_nil_iff.2 (cbcInputBlocks_ne_nil x)

private def cbcNodeSet {q ℓ : ℕ} (inputs : Fin q → CBCInput n ℓ) : Finset (List (BitString n)) :=
  Finset.univ.biUnion (fun i => (cbcRevBlocks (inputs i)).tails.toFinset.filter (· ≠ []))

private theorem mem_cbcNodeSet {q ℓ : ℕ} (inputs : Fin q → CBCInput n ℓ) (a : List (BitString n)) :
    a ∈ cbcNodeSet inputs ↔ a ≠ [] ∧ ∃ i, a <:+ cbcRevBlocks (inputs i) := by
  simp only [cbcNodeSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
    List.mem_toFinset, List.mem_tails]
  tauto

private theorem cbcNodeSet_suffix {q ℓ : ℕ} {inputs : Fin q → CBCInput n ℓ}
    {a a' : List (BitString n)} (ha : a ∈ cbcNodeSet inputs) (h : a' <:+ a) (hne : a' ≠ []) :
    a' ∈ cbcNodeSet inputs := by
  rw [mem_cbcNodeSet] at ha ⊢
  obtain ⟨-, i, hi⟩ := ha
  exact ⟨hne, i, h.trans hi⟩

private theorem cbcRevBlocks_mem_cbcNodeSet {q ℓ : ℕ} (inputs : Fin q → CBCInput n ℓ) (i : Fin q) :
    cbcRevBlocks (inputs i) ∈ cbcNodeSet inputs :=
  (mem_cbcNodeSet _ _).2 ⟨cbcRevBlocks_ne_nil _, i, List.suffix_refl _⟩

private theorem card_cbcNodeSet_le {q ℓ : ℕ} (inputs : Fin q → CBCInput n ℓ) :
    (cbcNodeSet inputs).card ≤ q * ℓ := by
  unfold cbcNodeSet
  refine Finset.card_biUnion_le.trans ?_
  have hstep (i : Fin q) :
      ((cbcRevBlocks (inputs i)).tails.toFinset.filter (· ≠ [])).card ≤ ℓ := by
    have h1 : (cbcRevBlocks (inputs i)).tails.toFinset.filter (· ≠ [])
        ⊆ (cbcRevBlocks (inputs i)).tails.toFinset.erase [] := by
      intro a ha
      simp only [Finset.mem_filter] at ha
      exact Finset.mem_erase.2 ⟨ha.2, ha.1⟩
    have h2 : [] ∈ (cbcRevBlocks (inputs i)).tails.toFinset :=
      List.mem_toFinset.2 (by simp [List.mem_tails])
    have h4 := List.toFinset_card_le (cbcRevBlocks (inputs i)).tails
    rw [List.length_tails, length_cbcRevBlocks] at h4
    have h5 := (inputs i).1.isLt
    finset_card
  simpa using Finset.sum_le_card_nsmul Finset.univ _ ℓ fun i _ => hstep i

private def cbcGoodFunction {q ℓ : ℕ} (inputs : Fin q → CBCInput n ℓ)
    (g : BitString n → BitString n) : Prop :=
  ∀ a ∈ cbcNodeSet inputs, ∀ a' ∈ cbcNodeSet inputs,
    a ≠ a' → cbcRevLastInput g a ≠ cbcRevLastInput g a'

@[simp] private theorem cbcRevLastInput_singleton (g : BitString n → BitString n)
    (c : BitString n) : cbcRevLastInput g [c] = c :=
  zero_add c

-- Break ties between nodes of the same length with their block indices.
open Prod.Lex in
private def cbcNodeOrderKey (blocks : List (BitString n)) : ℕ ×ₗ List (Fin (2 ^ n)) :=
  toLex (blocks.length, blocks.map (BitString.equivFin n))

private theorem cbcNodeOrderKey_injective :
    Function.Injective (cbcNodeOrderKey (n := n)) :=
  fun _ _ h => List.map_injective_iff.mpr (BitString.equivFin n).injective
    (congrArg (Prod.snd ∘ ofLex) h)

private theorem cbcNodeSet_of_suffix_tail {q ℓ : ℕ} {inputs : Fin q → CBCInput n ℓ}
    {x a : List (BitString n)} (hx : x ∈ cbcNodeSet inputs) (ha : a <:+ x.tail) (hne : a ≠ []) :
    a ∈ cbcNodeSet inputs ∧ a.length < x.length := by
  refine ⟨cbcNodeSet_suffix hx (ha.trans (List.tail_suffix x)) hne, ?_⟩
  have hl := ha.length_le
  have hpos := List.length_pos_iff.2 hne
  rw [List.length_tail] at hl
  omega

private theorem exists_cbcNodeCollisionEvent
    {q ℓ : ℕ} (inputs : Fin q → CBCInput n ℓ)
    (g : BitString n → BitString n) : ∀ m : ℕ, ∀ u ∈ cbcNodeSet inputs, ∀ v ∈ cbcNodeSet inputs,
      u ≠ v → cbcRevLastInput g u = cbcRevLastInput g v → u.length ≤ m → v.length ≤ m →
      ∃ u ∈ cbcNodeSet inputs, ∃ v ∈ cbcNodeSet inputs,
        cbcNodeOrderKey u < cbcNodeOrderKey v ∧ CBCNodeCollisionEvent g u v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro u hu v hv huv hc hum hvm
    -- Without loss of generality, orient the colliding pair in increasing `cbcNodeOrderKey` order.
    wlog hBefore : cbcNodeOrderKey u < cbcNodeOrderKey v generalizing u v with hsym
    · exact hsym v hv u hu huv.symm hc.symm hvm hum
        (lt_of_le_of_ne (le_of_not_gt hBefore) fun h => huv (cbcNodeOrderKey_injective h).symm)
    have hle : u.length ≤ v.length := Prod.Lex.monotone_fst_ofLex hBefore.le
    have hune := ((mem_cbcNodeSet _ _).1 hu).1
    rcases v with _ | ⟨b, p⟩
    · exact absurd rfl ((mem_cbcNodeSet _ _).1 hv).1
    -- A length-1 node `v = [b]` forces `u = [c]` with `c = b`, contradicting `u ≠ v`.
    by_cases hp : p = []
    · subst hp
      rcases u with _ | ⟨c, _ | ⟨d, r⟩⟩
      · exact absurd rfl hune
      · rw [cbcRevLastInput_singleton, cbcRevLastInput_singleton] at hc
        subst hc
        exact absurd rfl huv
      · simp at hle
    have hpN : p ∈ cbcNodeSet inputs := cbcNodeSet_suffix hv (List.suffix_cons b p) hp
    -- Either `p` is fresh (giving a collision event), or a strict suffix collides with `p`.
    by_cases hLeft : ∀ a, a <:+ u.tail → a ≠ [] → cbcRevLastInput g a ≠ cbcRevLastInput g p
    · by_cases hRight : ∀ a, a <:+ p.tail → a ≠ [] → cbcRevLastInput g a ≠ cbcRevLastInput g p
      · exact ⟨u, hu, b :: p, hv, hBefore, ⟨hp, ⟨hLeft, hRight⟩, hc⟩⟩
      · push Not at hRight
        obtain ⟨a, ha, hne, he⟩ := hRight
        obtain ⟨haN, hal⟩ := cbcNodeSet_of_suffix_tail hpN ha hne
        exact IH p.length (Nat.lt_of_succ_le hvm) a haN p hpN
          (ne_of_apply_ne List.length hal.ne) he hal.le le_rfl
    · push Not at hLeft
      obtain ⟨a, ha, hne, he⟩ := hLeft
      obtain ⟨haN, hal⟩ := cbcNodeSet_of_suffix_tail hu ha hne
      have hap : a ≠ p := by
        rintro rfl
        have hlen : a.length = u.tail.length := by
          rw [List.length_tail]
          simp only [List.length_cons] at hle
          omega
        have hut := ha.eq_of_length hlen
        rcases u with _ | ⟨c, u'⟩
        · exact hune rfl
        · simp only [List.tail_cons] at hut
          subst hut
          have hcb : c = b := add_left_cancel hc
          subst hcb
          exact huv rfl
      exact IH p.length (Nat.lt_of_succ_le hvm) a haN p hpN hap he
        (Nat.le_of_lt_succ (hal.trans_le hle)) le_rfl

open Classical in
private theorem card_not_cbcGoodFunction {q ℓ : ℕ} (inputs : Fin q → CBCInput n ℓ) :
    2 * (Finset.univ.filter (fun g : BitString n → BitString n =>
      ¬ cbcGoodFunction inputs g)).card * 2 ^ n ≤
        (cbcNodeSet inputs).card ^ 2 * Fintype.card (BitString n → BitString n) := by
  set bad := Finset.univ.filter fun g : BitString n → BitString n => ¬ cbcGoodFunction inputs g
    with hbad
  set nodes := cbcNodeSet inputs
  set pairs := (nodes ×ˢ nodes).filter fun uv => cbcNodeOrderKey uv.1 < cbcNodeOrderKey uv.2
  -- Step 1: Every bad function witnesses a minimal-depth collision on some ordered pair in `pairs`.
  have hsub : bad ⊆ pairs.biUnion fun uv =>
      Finset.univ.filter fun g : BitString n → BitString n =>
        CBCNodeCollisionEvent g uv.1 uv.2 := by
    intro g hg
    rw [hbad, Finset.mem_filter] at hg
    have hg' := hg.2
    simp only [cbcGoodFunction] at hg'
    push Not at hg'
    obtain ⟨u, hu, v, hv, huv, hc⟩ := hg'
    obtain ⟨u', hu', v', hv', hBefore, hE⟩ :=
      exists_cbcNodeCollisionEvent inputs g (max u.length v.length) u hu v hv huv hc
        (le_max_left _ _) (le_max_right _ _)
    simp only [pairs, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨(u', v'), ⟨⟨hu', hv'⟩, hBefore⟩, hE⟩
  -- Step 2: Union-bound over `pairs` and bound `2 * |pairs| = 2 * C(|nodes|, 2) ≤ |nodes|^2`.
  have hCount : bad.card * 2 ^ n ≤ pairs.card * Fintype.card (BitString n → BitString n) := by
    refine (Nat.mul_le_mul_right _
      ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun uv _ => card_cbcNodeCollisionEvent uv.1 uv.2
  have hCard : pairs.card = nodes.card.choose 2 := by
    convert @Finset.card_product_filter_lt _ nodes
      (LinearOrder.lift' (cbcNodeOrderKey (n := n)) cbcNodeOrderKey_injective)
  have hPairs : 2 * pairs.card ≤ nodes.card ^ 2 := by
    rw [hCard, Nat.choose_two_right, pow_two]
    exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  calc
    2 * bad.card * 2 ^ n = 2 * (bad.card * 2 ^ n) := mul_assoc ..
    _ ≤ 2 * (pairs.card * Fintype.card (BitString n → BitString n)) := Nat.mul_le_mul_left 2 hCount
    _ = 2 * pairs.card * Fintype.card (BitString n → BitString n) := (mul_assoc ..).symm
    _ ≤ nodes.card ^ 2 * Fintype.card (BitString n → BitString n) := Nat.mul_le_mul_right _ hPairs

private theorem cbcLeaf_not_ancestor {q ℓ : ℕ} {inputs : Fin q → CBCInput n ℓ}
    (hpf : CBCPrefixFree (List.ofFn inputs))
    (i : Fin q) {a : List (BitString n)} (ha : a ∈ cbcNodeSet inputs) :
    ¬ cbcRevBlocks (inputs i) <:+ a.tail := by
  intro h
  obtain ⟨hne, j, hj⟩ := (mem_cbcNodeSet _ _).1 ha
  have hl1 := h.length_le
  have hl2 := hj.length_le
  have hpos : 0 < a.length := List.length_pos_iff.2 hne
  rw [List.length_tail] at hl1
  have hsuf : cbcRevBlocks (inputs i) <:+ cbcRevBlocks (inputs j) :=
    h.trans ((List.tail_suffix a).trans hj)
  simp only [cbcRevBlocks, List.reverse_suffix] at hsuf
  refine hpf (inputs i) (List.mem_ofFn.2 ⟨i, rfl⟩) (inputs j) (List.mem_ofFn.2 ⟨j, rfl⟩) ?_ hsuf
  intro e
  rw [e] at hl1
  omega

private theorem cbcRevBlocks_inj {q ℓ : ℕ} {inputs : Fin q → CBCInput n ℓ}
    (hinj : Function.Injective inputs) (hpf : CBCPrefixFree (List.ofFn inputs))
    {i j : Fin q} (h : cbcRevBlocks (inputs i) = cbcRevBlocks (inputs j)) : i = j := by
  by_contra hij
  have hij' : inputs i ≠ inputs j := fun e => hij (hinj e)
  have hblocks : cbcInputBlocks (inputs i) = cbcInputBlocks (inputs j) := by
    simpa [cbcRevBlocks] using h
  exact hpf (inputs i) (List.mem_ofFn.2 ⟨i, rfl⟩) (inputs j) (List.mem_ofFn.2 ⟨j, rfl⟩) hij'
    (hblocks ▸ List.prefix_refl _)

private noncomputable def cbcRetag {q ℓ : ℕ} (inputs : Fin q → CBCInput n ℓ)
    (tags : Fin q → BitString n) (g : BitString n → BitString n) : BitString n → BitString n :=
  Function.extend (fun i => cbcRevLastInput g (cbcRevBlocks (inputs i))) tags g

private theorem cbcRetag_lastInput {q ℓ : ℕ} {inputs : Fin q → CBCInput n ℓ}
    (hpf : CBCPrefixFree (List.ofFn inputs))
    (tags : Fin q → BitString n) {g : BitString n → BitString n}
    (hg : cbcGoodFunction inputs g) {a : List (BitString n)} (ha : a ∈ cbcNodeSet inputs) :
    cbcRevLastInput (cbcRetag inputs tags g) a = cbcRevLastInput g a := by
  apply cbcRevLastInput_congr
  intro a' ha' hne
  have ha'N : a' ∈ cbcNodeSet inputs :=
    cbcNodeSet_suffix ha (ha'.trans (List.tail_suffix a)) hne
  refine Function.extend_apply' tags g _ fun ⟨i, hi⟩ => ?_
  exact hg _ ha'N _ (cbcRevBlocks_mem_cbcNodeSet inputs i)
    (fun h => cbcLeaf_not_ancestor hpf i ha (h ▸ ha')) hi.symm

open Classical in private theorem card_cbcGoodFunction_le {q ℓ : ℕ} (inputs : Fin q → CBCInput n ℓ)
    (hinj : Function.Injective inputs) (hpf : CBCPrefixFree (List.ofFn inputs))
    (tags : Fin q → BitString n) :
    (Finset.univ.filter (fun g : BitString n → BitString n =>
      cbcGoodFunction inputs g)).card ≤
        (Finset.univ.filter (fun g : BitString n → BitString n =>
          ∀ i, cbcMacFinite g (inputs i) = tags i)).card * (2 ^ n) ^ q := by
  have hT : (Finset.univ.filter (fun g : BitString n → BitString n =>
        ∀ i, cbcMacFinite g (inputs i) = tags i)).card * (2 ^ n) ^ q =
      ((Finset.univ.filter (fun g : BitString n → BitString n =>
        ∀ i, cbcMacFinite g (inputs i) = tags i)) ×ˢ
          (Finset.univ : Finset (Fin q → BitString n))).card := by
    simp [Finset.card_product]
  rw [hT]
  -- Map each good `g` to `(cbcRetag inputs tags g, old leaf values)` to inject into target × tags.
  apply Finset.card_le_card_of_injOn
    (fun g => (cbcRetag inputs tags g,
      fun i => g (cbcRevLastInput g (cbcRevBlocks (inputs i)))))
  · -- Show `cbcRetag inputs tags g` hits every target tag `tags i`.
    intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true]
    intro i
    rw [cbcMacFinite_eq_cbcRevChain, ← cbcRevBlocks,
      cbcRevChain_ne_nil _ (cbcRevBlocks_ne_nil _),
      cbcRetag_lastInput hpf tags hg (cbcRevBlocks_mem_cbcNodeSet inputs i)]
    have hinj_last : Function.Injective (fun j => cbcRevLastInput g (cbcRevBlocks (inputs j))) :=
      fun j₁ j₂ he => by
        by_contra hne
        exact hg _ (cbcRevBlocks_mem_cbcNodeSet inputs j₁) _
          (cbcRevBlocks_mem_cbcNodeSet inputs j₂)
          (fun e => hne (cbcRevBlocks_inj hinj hpf e)) he
    exact hinj_last.extend_apply tags g i
  · -- Recover `g` from `cbcRetag inputs tags g` and the saved leaf evaluations.
    intro g1 hg1 g2 hg2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hpts (i : Fin q) : cbcRevLastInput g1 (cbcRevBlocks (inputs i)) =
        cbcRevLastInput g2 (cbcRevBlocks (inputs i)) := by
      rw [← cbcRetag_lastInput hpf tags hg1 (cbcRevBlocks_mem_cbcNodeSet inputs i), h1,
        cbcRetag_lastInput hpf tags hg2 (cbcRevBlocks_mem_cbcNodeSet inputs i)]
    funext z
    by_cases hz : ∃ i, cbcRevLastInput g1 (cbcRevBlocks (inputs i)) = z
    · obtain ⟨i, rfl⟩ := hz
      rw [congrFun h2 i, hpts i]
    · have hz2 : ¬ ∃ i, cbcRevLastInput g2 (cbcRevBlocks (inputs i)) = z := by
        rintro ⟨i, hi⟩
        exact hz ⟨i, (hpts i).trans hi⟩
      have h1z := congrFun h1 z
      rwa [cbcRetag, Function.extend_apply' _ _ _ hz, cbcRetag, Function.extend_apply' _ _ _ hz2]
        at h1z

/-- Counting characterization of `CBCSmooth`. -/
theorem cbcSmooth_iff (n q ℓ : ℕ) (δ : ℝ) : CBCSmooth n q ℓ δ ↔
      ∀ inputs : Fin q → CBCInput n ℓ, Function.Injective inputs →
        CBCPrefixFree (List.ofFn inputs) → ∀ tags : Fin q → BitString n,
        (1 - δ) * (2 : ℝ) ^ (-((n * q : ℕ) : ℤ)) ≤
          ((Finset.univ.filter (fun g : BitString n → BitString n =>
            ∀ i, cbcMacFinite g (inputs i) = tags i)).card : ℝ) /
            Fintype.card (BitString n → BitString n) := by
  unfold CBCSmooth
  simp only [PMF.toReal_uniformOfFintype_map_apply_true, Finset.nnratCast_dens,
    decide_eq_true_eq]

/-- A sharpened form of [KatzLindell2020], Section 4.4, Claim 4.13 (p. 125): random-function
  CBC-MAC is `(q, ℓ, q^2 * ℓ^2 / (2 * 2^n))`-smooth on prefix-free queries. -/
theorem cbcSmooth_of_prefixFree (n q ℓ : ℕ) :
    CBCSmooth n q ℓ ((q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n)) := by
  classical
  rw [cbcSmooth_iff]
  intro inputs hinj hpf tags
  set N := Fintype.card (BitString n → BitString n)
  set K := (Finset.univ.filter (fun g : BitString n → BitString n =>
    ∀ i, cbcMacFinite g (inputs i) = tags i)).card
  set G := (Finset.univ.filter (fun g : BitString n → BitString n =>
    cbcGoodFunction inputs g)).card
  set B := (Finset.univ.filter (fun g : BitString n → BitString n =>
    ¬ cbcGoodFunction inputs g)).card
  set M := (cbcNodeSet inputs).card
  -- Combine the bad-function collision count (`B`) and good-function re-tagging bound (`G`).
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
  have hX : (0 : ℝ) < 2 * (2 : ℝ) ^ n := by positivity
  have hY : (0 : ℝ) < ((2 : ℝ) ^ n) ^ q := by positivity
  have hGBr : (G : ℝ) + B = N := by exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hBr : 2 * (B : ℝ) * (2 : ℝ) ^ n ≤ (M : ℝ) ^ 2 * N :=
    by exact_mod_cast card_not_cbcGoodFunction inputs
  have hGr : (G : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ q :=
    by exact_mod_cast card_cbcGoodFunction_le inputs hinj hpf tags
  have hMr : (M : ℝ) ≤ q * ℓ := by exact_mod_cast card_cbcNodeSet_le inputs
  have hM2 : (M : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hMr 2).trans_eq (mul_pow ..)
  have hBd : (B : ℝ) ≤ (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hX, ← mul_assoc, mul_comm (B : ℝ) 2]
    exact hBr.trans (mul_le_mul_of_nonneg_right hM2 hNpos.le)
  -- Translate the good-function count lower bound into the smoothness probability bound.
  rw [zpow_neg, zpow_natCast, pow_mul, ← one_div, le_div_iff₀ hNpos]
  calc
    (1 - (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n)) * (1 / ((2 : ℝ) ^ n) ^ q) * N
        = (N - (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) * N) / ((2 : ℝ) ^ n) ^ q := by ring
    _ ≤ (G : ℝ) / ((2 : ℝ) ^ n) ^ q := by
        gcongr
        linarith
    _ ≤ K := (div_le_iff₀ hY).2 hGr
/-! ### Section 3: Uniform-Random-Function Step Toward [KatzLindell2020], Theorem 4.12 (#6046) -/

/-- The oracle interface of CBC-MAC distinguishers: a query is a bounded nonempty block input
  `CBCInput n ℓ`, answered by an `n`-bit tag. -/
abbrev CBCOracleSpec (n ℓ : ℕ) : OracleSpec (CBCInput n ℓ) := fun _ => BitString n

/-- Run an oracle program against a fixed oracle `CBCInput n ℓ → BitString n`, interpreting each
  call with `OracleComp.interpret` in the writer monad that logs the query. Returns the output
  together with the list of queried inputs, in order and with repetitions. -/
def cbcQueryRun {ℓ : ℕ} {α : Type} (oracle : CBCInput n ℓ → BitString n)
    (program : OracleComp (CBCOracleSpec n ℓ) α) : α × List (CBCInput n ℓ) :=
  (OracleComp.interpret (m := WriterT (List (CBCInput n ℓ)) Id)
    (fun x => WriterT.mk ((oracle x, [x]) : Id _)) program).run

section QueryRun

variable {ℓ : ℕ} {α : Type} (oracle : CBCInput n ℓ → BitString n)

@[simp] theorem cbcQueryRun_pure (a : α) :
    cbcQueryRun oracle (pure a : OracleComp (CBCOracleSpec n ℓ) α) = (a, []) := rfl

/-- One oracle call: the output and log of the continuation on the answer, after the query. -/
theorem cbcQueryRun_liftBind (x : CBCInput n ℓ)
    (next : BitString n → OracleComp (CBCOracleSpec n ℓ) α) :
    cbcQueryRun oracle (PFunctor.FreeM.liftBind (P := ⟨CBCInput n ℓ, CBCOracleSpec n ℓ⟩) x next) =
      ((cbcQueryRun oracle (next (oracle x))).1, x :: (cbcQueryRun oracle (next (oracle x))).2) :=
  rfl

@[simp] theorem cbcQueryRun_query_bind (x : CBCInput n ℓ)
    (next : BitString n → OracleComp (CBCOracleSpec n ℓ) α) :
    cbcQueryRun oracle (OracleComp.query x >>= next) =
      ((cbcQueryRun oracle (next (oracle x))).1, x :: (cbcQueryRun oracle (next (oracle x))).2) :=
  rfl

/-- The output of `cbcQueryRun` is the plain interpretation of the program with the oracle. -/
theorem cbcQueryRun_fst :
    ∀ program : OracleComp (CBCOracleSpec n ℓ) α,
      (cbcQueryRun oracle program).1 = OracleComp.interpret (m := Id) oracle program
  | .pure _ => rfl
  | .liftBind x next => cbcQueryRun_fst (next (oracle x))

end QueryRun

/-- An oracle program is `q`-admissible if, run against every fixed oracle, its queries are
  prefix-free and it makes at most `q` of them. Quantifying over executions keeps paths that no
  consistent oracle produces (inconsistent answers to repeated queries) out of the restriction. -/
def CBCAdmissible {ℓ : ℕ} (q : ℕ) (tree : OracleComp (CBCOracleSpec n ℓ) Bool) : Prop :=
  ∀ oracle, CBCPrefixFree (cbcQueryRun oracle tree).2 ∧
    (cbcQueryRun oracle tree).2.length ≤ q

/-- Acceptance probability of a distribution `D` over adaptive oracle programs when interacting with
  `cbcMacFinite g` over a uniform random block function `g : BitString n → BitString n` (not a
  keyed computational PRF; #6046). -/
noncomputable def cbcUniformFunctionSuccess (n ℓ : ℕ)
    (D : PMF (OracleComp (CBCOracleSpec n ℓ) Bool)) : ℝ :=
  ((do
    let g ← PMF.uniformOfFintype (BitString n → BitString n)
    let tree ← D
    return (cbcQueryRun (cbcMacFinite g) tree).1 : PMF Bool) true).toReal

/-- Ideal-world acceptance probability of a distribution `D` over adaptive oracle programs when
  interacting with a uniform random function `f : CBCInput n ℓ → BitString n`. -/
noncomputable def cbcIdealSuccess (n ℓ : ℕ) (D : PMF (OracleComp (CBCOracleSpec n ℓ) Bool)) : ℝ :=
  ((do
    let f ← PMF.uniformOfFintype (CBCInput n ℓ → BitString n)
    let tree ← D
    return (cbcQueryRun f tree).1 : PMF Bool) true).toReal

private def cbcDecisionTrace {ℓ : ℕ} (o : CBCInput n ℓ → BitString n) :
    OracleComp (CBCOracleSpec n ℓ) Bool → List (CBCInput n ℓ × BitString n)
  | .pure _ => []
  | .liftBind x next => (x, o x) :: cbcDecisionTrace o (next (o x))

private theorem cbcDecisionTrace_map_fst {ℓ : ℕ} (o : CBCInput n ℓ → BitString n) :
    ∀ T : OracleComp (CBCOracleSpec n ℓ) Bool,
      (cbcDecisionTrace o T).map Prod.fst = (cbcQueryRun o T).2
  | .pure _ => rfl
  | .liftBind x next => by
    rw [cbcQueryRun_liftBind]
    simp only [cbcDecisionTrace, List.map_cons, cbcDecisionTrace_map_fst o (next (o x))]

private theorem cbcDecisionTrace_eq_iff {ℓ : ℕ} (o o' : CBCInput n ℓ → BitString n) :
    ∀ T : OracleComp (CBCOracleSpec n ℓ) Bool, cbcDecisionTrace o T = cbcDecisionTrace o' T ↔
        ∀ e ∈ cbcDecisionTrace o' T, o e.1 = e.2
  | .pure _ => by simp [cbcDecisionTrace]
  | .liftBind x next => by
    simp only [cbcDecisionTrace, List.cons.injEq, Prod.mk.injEq, true_and, List.mem_cons,
      forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1] at h2
      exact (cbcDecisionTrace_eq_iff o o' (next (o' x))).1 h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1]
      exact (cbcDecisionTrace_eq_iff o o' (next (o' x))).2 h2

private theorem cbcQueryRun_fst_eq_of_trace {ℓ : ℕ} (o o' : CBCInput n ℓ → BitString n) :
    ∀ T : OracleComp (CBCOracleSpec n ℓ) Bool, cbcDecisionTrace o T = cbcDecisionTrace o' T →
      (cbcQueryRun o T).1 = (cbcQueryRun o' T).1
  | .pure _, _ => rfl
  | .liftBind x next, h => by
    simp only [cbcDecisionTrace, List.cons.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    simp only [cbcQueryRun_liftBind]
    rw [h1]
    exact cbcQueryRun_fst_eq_of_trace o o' _ h2

private def reachableTraces {ℓ : ℕ} (T : OracleComp (CBCOracleSpec n ℓ) Bool) :
    Finset (List (CBCInput n ℓ × BitString n)) :=
  Finset.univ.image (fun o : CBCInput n ℓ → BitString n => cbcDecisionTrace o T)

private noncomputable def traceOutput {ℓ : ℕ}
    (T : OracleComp (CBCOracleSpec n ℓ) Bool) :
    List (CBCInput n ℓ × BitString n) → Bool :=
  Function.extend (fun o => cbcDecisionTrace o T) (fun o => (cbcQueryRun o T).1) (fun _ => false)

private theorem traceOutput_cbcDecisionTrace {ℓ : ℕ}
    (T : OracleComp (CBCOracleSpec n ℓ) Bool)
    (o : CBCInput n ℓ → BitString n) :
    traceOutput T (cbcDecisionTrace o T) = (cbcQueryRun o T).1 :=
  Function.FactorsThrough.extend_apply
    (fun _ _ h => cbcQueryRun_fst_eq_of_trace _ _ T h) _ o

private theorem card_reachableTraces_sum {ℓ : ℕ} {X : Type*} [Fintype X]
    (O : X → CBCInput n ℓ → BitString n) (T : OracleComp (CBCOracleSpec n ℓ) Bool) :
    ∑ p ∈ reachableTraces T,
      (Finset.univ.filter (fun x => cbcDecisionTrace (O x) T = p)).card = Fintype.card X := by
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun x => cbcDecisionTrace (O x) T)
      (t := reachableTraces T)]
  intro x _
  exact Finset.mem_image.2 ⟨O x, Finset.mem_univ _, rfl⟩

private theorem card_accept_eq_sum_reachableTraces {ℓ : ℕ} {X : Type*} [Fintype X]
    (O : X → CBCInput n ℓ → BitString n) (T : OracleComp (CBCOracleSpec n ℓ) Bool) :
    (Finset.univ.filter (fun x => (cbcQueryRun (O x) T).1 = true)).card =
      ∑ p ∈ (reachableTraces T).filter (fun p => traceOutput T p = true),
        (Finset.univ.filter (fun x => cbcDecisionTrace (O x) T = p)).card := by
  -- Group accepting oracles by execution trace, since the output depends only on the trace.
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => cbcDecisionTrace (O x) T)
    (t := reachableTraces T)]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.filter_filter]
    split_ifs with hp
    · congr 1
      apply Finset.filter_congr
      intro x _
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [← traceOutput_cbcDecisionTrace, h]
        exact hp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x _ ⟨h1, h2⟩
      apply hp
      rw [← h2, traceOutput_cbcDecisionTrace]
      exact h1
  · intro x _
    exact Finset.mem_image.2 ⟨O x, Finset.mem_univ _, rfl⟩

private theorem sum_filter_abs_sub_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (P : ι → Prop) [DecidablePred P] (δ : ℝ) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, (1 - δ) * b i ≤ a i) (ha1 : ∑ i ∈ s, a i = 1) (hb1 : ∑ i ∈ s, b i = 1) :
    |∑ i ∈ s.filter P, a i - ∑ i ∈ s.filter P, b i| ≤ δ := by
  have hδ : 0 ≤ δ := by nlinarith [Finset.sum_le_sum hab, Finset.mul_sum s b (1 - δ)]
  -- Every event `Q` satisfies `Pr_b[Q] - δ ≤ Pr_a[Q]`. Apply this to `P` and `¬P` for both sides.
  have key (Q : ι → Prop) [DecidablePred Q] :
      ∑ i ∈ s.filter Q, b i - δ ≤ ∑ i ∈ s.filter Q, a i := by
    have h1 : ∑ i ∈ s.filter Q, b i ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i hi _ => hb i hi).trans_eq hb1
    calc
      ∑ i ∈ s.filter Q, b i - δ
          ≤ ∑ i ∈ s.filter Q, b i - δ * ∑ i ∈ s.filter Q, b i := by nlinarith
      _ = (1 - δ) * ∑ i ∈ s.filter Q, b i := by ring
      _ = ∑ i ∈ s.filter Q, (1 - δ) * b i := Finset.mul_sum ..
      _ ≤ ∑ i ∈ s.filter Q, a i :=
            Finset.sum_le_sum fun i hi => hab i (Finset.mem_filter.1 hi).1
  have k1 := key P
  have k2 := key (fun i => ¬ P i)
  have sa := Finset.sum_filter_add_sum_filter_not s P a
  have sb := Finset.sum_filter_add_sum_filter_not s P b
  rw [abs_le]
  constructor <;> linarith

private theorem tsum_pmf_abs_sub_le {α : Type*} (D : PMF α) (a b : α → ENNReal)
    (δ : ℝ) (ha : ∀ T, a T ≤ 1) (hb : ∀ T, b T ≤ 1)
    (h : ∀ T, D T ≠ 0 → |(a T).toReal - (b T).toReal| ≤ δ) :
    |(∑' T, D T * a T).toReal - (∑' T, D T * b T).toReal| ≤ δ := by
  have hδ : 0 ≤ δ := D.support_nonempty.elim fun T hT => (abs_nonneg _).trans (h T hT)
  have hfin (c : α → ENNReal) (hc : ∀ T, c T ≤ 1) : ∑' T, D T * c T ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (tsum_le_tsum fun T => (mul_le_mul_right (hc T) _).trans_eq (mul_one _)).trans_eq D.tsum_coe
  -- Establish the one-sided expectation bound and apply it symmetrically to `(a, b)` and `(b, a)`.
  have side (a b : α → ENNReal) (ha : ∀ T, a T ≤ 1) (hb : ∀ T, b T ≤ 1)
      (h : ∀ T, D T ≠ 0 → (a T).toReal ≤ (b T).toReal + δ) :
      (∑' T, D T * a T).toReal ≤ (∑' T, D T * b T).toReal + δ := by
    have hle : ∑' T, D T * a T ≤ ∑' T, D T * b T + ENNReal.ofReal δ :=
      calc ∑' T, D T * a T
          ≤ ∑' T, (D T * b T + D T * ENNReal.ofReal δ) := by
            refine tsum_le_tsum fun T => ?_
            by_cases hD : D T = 0
            · simp [hD]
            rw [← mul_add]
            apply mul_le_mul_right
            have haT : a T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ha T)
            have hbT : b T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hb T)
            rw [← ENNReal.ofReal_toReal haT, ← ENNReal.ofReal_toReal hbT,
              ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ]
            exact ENNReal.ofReal_le_ofReal (h T hD)
        _ = ∑' T, D T * b T + ENNReal.ofReal δ := by
            rw [tsum_add, ENNReal.tsum_mul_right, D.tsum_coe, one_mul]
    have hreal := ENNReal.toReal_le_add hle (hfin b hb) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hδ] at hreal
  have s1 := side a b ha hb fun T hT => by linarith [(abs_sub_le_iff.1 (h T hT)).1]
  have s2 := side b a hb ha fun T hT => by linarith [(abs_sub_le_iff.1 (h T hT)).2]
  rw [abs_le]
  constructor <;> linarith

private theorem cbcDecisionTrace_prob_lower_bound {ℓ : ℕ} (q : ℕ)
    (T : OracleComp (CBCOracleSpec n ℓ) Bool)
    (hT : CBCAdmissible q T) (p : List (CBCInput n ℓ × BitString n)) (hp : p ∈ reachableTraces T) :
    (1 - (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n)) * (((Finset.univ.filter
        (fun f : CBCInput n ℓ → BitString n => cbcDecisionTrace f T = p)).card : ℝ) /
          Fintype.card (CBCInput n ℓ → BitString n)) ≤ ((Finset.univ.filter
        (fun g : BitString n → BitString n => cbcDecisionTrace (cbcMacFinite g) T = p)).card : ℝ) /
          Fintype.card (BitString n → BitString n) := by
  obtain ⟨o0, -, rfl⟩ := Finset.mem_image.1 hp
  set S := (cbcQueryRun o0 T).2.toFinset with hS
  -- Phase 1: Matching trace `cbcDecisionTrace o0 T` is equivalent to agreeing with `o0` on `S`.
  have self : ∀ e ∈ cbcDecisionTrace o0 T, o0 e.1 = e.2 :=
    (cbcDecisionTrace_eq_iff o0 o0 T).1 rfl
  have memS (x : CBCInput n ℓ) : x ∈ S ↔ ∃ e ∈ cbcDecisionTrace o0 T, e.1 = x := by
    rw [hS, List.mem_toFinset, ← cbcDecisionTrace_map_fst, List.mem_map]
  have hagree (o : CBCInput n ℓ → BitString n) :
      cbcDecisionTrace o T = cbcDecisionTrace o0 T ↔ ∀ x ∈ S, o x = o0 x := by
    rw [cbcDecisionTrace_eq_iff]
    constructor
    · intro h x hx
      obtain ⟨e, he, rfl⟩ := (memS x).1 hx
      rw [h e he, self e he]
    · intro h e he
      rw [h e.1 ((memS _).2 ⟨e, he, rfl⟩), self e he]
  -- Phase 2: Count matching ideal oracles and lower-bound real block functions via smoothness.
  have hpf := (hT o0).1
  have hkq : S.card ≤ q := (List.toFinset_card_le _).trans (hT o0).2
  set k := S.card
  set N := Fintype.card (CBCInput n ℓ)
  have hkN : k ≤ N := Finset.card_le_univ S
  have hI : (Finset.univ.filter (fun f : CBCInput n ℓ → BitString n =>
      cbcDecisionTrace f T = cbcDecisionTrace o0 T)).card = (2 ^ n) ^ (N - k) := by
    rw [Finset.filter_congr (fun f _ => hagree f), card_filter_forall_mem_eq,
      Finset.card_compl, BitString.card]
  have hF : Fintype.card (CBCInput n ℓ → BitString n) = (2 ^ n) ^ N := by
    rw [Fintype.card_fun, BitString.card]
  let e : Fin k ≃ S := S.equivFin.symm
  let inputs : Fin k → CBCInput n ℓ := fun i => (e i).val
  have hinj : Function.Injective inputs := fun i j h => e.injective (Subtype.ext h)
  have hmem {x : CBCInput n ℓ} (hx : x ∈ List.ofFn inputs) : x ∈ (cbcQueryRun o0 T).2 :=
    let ⟨i, hi⟩ := List.mem_ofFn.1 hx
    List.mem_toFinset.1 (hi ▸ (e i).property)
  have hpf' : CBCPrefixFree (List.ofFn inputs) := fun x hx y hy hxy =>
    hpf x (hmem hx) y (hmem hy) hxy
  have hsm := (cbcSmooth_iff n k ℓ _).1 (cbcSmooth_of_prefixFree n k ℓ) inputs hinj hpf'
    (fun i => o0 (inputs i))
  have hR : (Finset.univ.filter (fun g : BitString n → BitString n =>
      cbcDecisionTrace (cbcMacFinite g) T = cbcDecisionTrace o0 T)) =
        Finset.univ.filter (fun g : BitString n → BitString n =>
          ∀ i, cbcMacFinite g (inputs i) = o0 (inputs i)) := by
    apply Finset.filter_congr
    intro g _
    rw [hagree]
    constructor
    · intro h i
      exact h _ (e i).property
    · intro h x hx
      have hx' := h (e.symm ⟨x, hx⟩)
      simpa [inputs] using hx'
  -- Phase 3: Monotonicity in the query count `k ≤ q` transfers the smoothness bound.
  rw [hR]
  refine le_trans ?_ hsm
  rw [hI, hF, zpow_neg, zpow_natCast, pow_mul, ← one_div]
  have hratio : (((2 ^ n) ^ (N - k) : ℕ) : ℝ) / (((2 ^ n) ^ N : ℕ) : ℝ) =
      1 / ((2 : ℝ) ^ n) ^ k :=
    calc
      (((2 ^ n) ^ (N - k) : ℕ) : ℝ) / (((2 ^ n) ^ N : ℕ) : ℝ)
          = ((2 : ℝ) ^ n) ^ (N - k) / (((2 : ℝ) ^ n) ^ (N - k) * ((2 : ℝ) ^ n) ^ k) := by
              push_cast
              rw [← pow_add, Nat.sub_add_cancel hkN]
      _ = 1 / ((2 : ℝ) ^ n) ^ k := by
              rw [div_mul_eq_div_div, div_self (by positivity)]
  rw [hratio]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  gcongr

private theorem cbcDecisionTree_gap {ℓ : ℕ} (q : ℕ) (T : OracleComp (CBCOracleSpec n ℓ) Bool)
    (hT : CBCAdmissible q T) :
    |((Finset.univ.filter (fun g : BitString n → BitString n =>
        (cbcQueryRun (cbcMacFinite g) T).1 = true)).card : ℝ) /
        Fintype.card (BitString n → BitString n) -
      ((Finset.univ.filter (fun f : CBCInput n ℓ → BitString n =>
        (cbcQueryRun f T).1 = true)).card : ℝ) /
        Fintype.card (CBCInput n ℓ → BitString n)| ≤
      (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) := by
  rw [card_accept_eq_sum_reachableTraces (fun g : BitString n → BitString n => cbcMacFinite g) T,
    card_accept_eq_sum_reachableTraces (fun f : CBCInput n ℓ → BitString n => f) T]
  push_cast
  rw [Finset.sum_div, Finset.sum_div]
  apply sum_filter_abs_sub_le (reachableTraces T) _ _ _ _
  · intro i _
    positivity
  · intro p hp
    exact cbcDecisionTrace_prob_lower_bound q T hT p hp
  · rw [← Finset.sum_div, div_eq_one_iff_eq (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    exact_mod_cast card_reachableTraces_sum
      (fun g : BitString n → BitString n => cbcMacFinite g) T
  · rw [← Finset.sum_div, div_eq_one_iff_eq (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    exact_mod_cast card_reachableTraces_sum
      (fun f : CBCInput n ℓ → BitString n => f) T

/-- Information-theoretic uniform-random-function step (#6046) toward prefix-free CBC-MAC PRF
  security ([BonehShoup2023], Section 6.4.1, Theorem 6.3, pp. 226–229; [KatzLindell2020], Section
  4.4.2, pp. 123–127), bounding `cbcMacFinite g` for a uniform random function
  `g : BitString n → BitString n` rather than a keyed computational PRF: for every block width `n`,
  query budget `q`, maximum block length `ℓ`, and distribution `D` over `q`-admissible adaptive
  oracle programs, the distinguishing advantage between `cbcMacFinite g` and a uniform random
  function `f : CBCInput n ℓ → BitString n` is at most `q^2 * ℓ^2 / (2 * 2^n)`. -/
theorem abs_cbcUniformFunctionSuccess_sub_cbcIdealSuccess_le (n q ℓ : ℕ)
    (D : PMF (OracleComp (CBCOracleSpec n ℓ) Bool))
    (hD : ∀ tree, D tree ≠ 0 → CBCAdmissible q tree) :
    |cbcUniformFunctionSuccess n ℓ D - cbcIdealSuccess n ℓ D| ≤
      (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) := by
  simp only [cbcUniformFunctionSuccess, cbcIdealSuccess, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  rw [PMF.bind_comm (PMF.uniformOfFintype (BitString n → BitString n)) D,
    PMF.bind_comm (PMF.uniformOfFintype (CBCInput n ℓ → BitString n)) D,
    PMF.bind_apply, PMF.bind_apply]
  apply tsum_pmf_abs_sub_le D _ _ _ (fun T => PMF.coe_le_one _ _) (fun T => PMF.coe_le_one _ _)
  intro T hT
  simp only [← Function.comp_def PMF.pure, PMF.bind_pure_comp,
    PMF.toReal_uniformOfFintype_map_apply_true, Finset.nnratCast_dens]
  exact cbcDecisionTree_gap q T (hD T hT)

/-! ### Section 4: Explicit CBC-MAC Forgery Attacks ([KatzLindell2020], Exercises 4.13–4.16) -/

/-- The trace of a deterministic MAC forgery attack: the messages it queried, and the message and
  tag it outputs. -/
structure ForgeryTrace (Message Tag : Type*) where
  /-- The messages submitted to the tagging oracle. -/
  queries : List Message
  /-- The forged message. -/
  message : Message
  /-- The tag claimed for `message`. -/
  tag : Tag

/-- A forgery trace is valid against the tagging function `mac` if its message was never queried
  and `mac` gives it the claimed tag. -/
def ForgeryTrace.Valid {Message Tag : Type*} (trace : ForgeryTrace Message Tag)
    (mac : Message → Tag) : Prop :=
  trace.message ∉ trace.queries ∧ mac trace.message = trace.tag

/-- **Two-block-to-four-block length-extension attack ([KatzLindell2020], Exercise 4.13(a),
  p. 142)**: queries `[0, 0]` to obtain tag `t = g(g(0))`, then forges `[0, 0, t, 0]` with the same
  tag `t`. -/
def cbcTwoToFourAttack (oracle : List (BitString n) → BitString n) :
    ForgeryTrace (List (BitString n)) (BitString n) :=
  let t := oracle [0, 0]
  ⟨[[0, 0]], [0, 0, t, 0], t⟩

/-- `cbcTwoToFourAttack` succeeds with probability `1` against every round function `g` using a
  single 2-block query and forging a fresh 4-block message ([KatzLindell2020], Exercise 4.13(a),
  p. 142). -/
theorem cbcTwoToFourAttack_valid (g : BitString n → BitString n) :
    (cbcTwoToFourAttack (cbcMacBlocks g 0)).queries.length = 1 ∧
      (∀ q ∈ (cbcTwoToFourAttack (cbcMacBlocks g 0)).queries, q.length = 2) ∧
      (cbcTwoToFourAttack (cbcMacBlocks g 0)).message.length = 4 ∧
      (cbcTwoToFourAttack (cbcMacBlocks g 0)).Valid (cbcMacBlocks g 0) := by
  simp [cbcTwoToFourAttack, ForgeryTrace.Valid, cbcMacBlocks]

/-- **One-and-two-block-to-three-block splicing attack ([KatzLindell2020], Exercise 4.13(b),
  p. 142)**: queries `[0]` (getting `t = g(0)`) and `[0, 0]` (getting `u = g(g(0))`), then forges
  `[0, t, 0]` with tag `u`. -/
def cbcToThreeAttack (oracle : List (BitString n) → BitString n) :
    ForgeryTrace (List (BitString n)) (BitString n) :=
  let t := oracle [0]
  let u := oracle [0, 0]
  ⟨[[0], [0, 0]], [0, t, 0], u⟩

/-- `cbcToThreeAttack` succeeds with probability `1` against every round function `g` using two
  queries (`[0]` and `[0, 0]`) and forging the fresh 3-block message `[0, g(0), 0]`
  ([KatzLindell2020], Exercise 4.13(b), p. 142). -/
theorem cbcToThreeAttack_valid (g : BitString n → BitString n) :
    (cbcToThreeAttack (cbcMacBlocks g 0)).queries.length = 2 ∧
      (cbcToThreeAttack (cbcMacBlocks g 0)).message.length = 3 ∧
      (cbcToThreeAttack (cbcMacBlocks g 0)).Valid (cbcMacBlocks g 0) := by
  simp [cbcToThreeAttack, ForgeryTrace.Valid, cbcMacBlocks]

/-- Insecure two-block CBC-MAC variant that outputs both intermediate chaining values `(g(m₁),
  g(g(m₁) + m₂))` ([KatzLindell2020], Exercise 4.14(a), p. 142). -/
def cbcAllTagsTwo (g : BitString n → BitString n) (msg : BitString n × BitString n) :
    BitString n × BitString n :=
  (g msg.1, g (g msg.1 + msg.2))

/-- **Leaked-intermediate-tags forgery attack ([KatzLindell2020], Exercise 4.14(a), p. 142)**:
  queries `(0, 0)`, `(1^n, 0)`, and `(1^n, 1^n)`, and uses the leaked first-block tags to forge a
  fresh 2-block message: `(0, 1^n)` with tag `c` when `a.1 = b.1`, or `(0, a.1 + b.1)` with tag
  `(a.1, b.2)` otherwise. -/
def cbcLeakedTagsAttack (oracle : (BitString n × BitString n) → BitString n × BitString n) :
    ForgeryTrace (BitString n × BitString n) (BitString n × BitString n) :=
  let z : BitString n := 0
  let o : BitString n := 1
  let a := oracle (z, z)
  let b := oracle (o, z)
  let c := oracle (o, o)
  let forge := if a.1 = b.1 then ((z, o), c) else ((z, a.1 + b.1), (a.1, b.2))
  ⟨[(z, z), (o, z), (o, o)], forge.1, forge.2⟩

private theorem zero_ne_one_of_pos (hn : 0 < n) : (0 : BitString n) ≠ 1 := fun h =>
  Bool.false_ne_true (congrFun h ⟨0, hn⟩)

/-- `cbcLeakedTagsAttack` makes `3` queries and outputs a valid fresh 2-block forgery against
  `cbcAllTagsTwo g` for every round function `g` whenever `0 < n` ([KatzLindell2020], Exercise
  4.14(a), p. 142). -/
theorem cbcLeakedTagsAttack_valid (hn : 0 < n) (g : BitString n → BitString n) :
    (cbcLeakedTagsAttack (cbcAllTagsTwo g)).queries.length = 3 ∧
      (cbcLeakedTagsAttack (cbcAllTagsTwo g)).Valid (cbcAllTagsTwo g) := by
  have hzo : (0 : BitString n) ≠ 1 := zero_ne_one_of_pos hn
  by_cases h : g 0 = g (1 : BitString n)
  · simp [cbcLeakedTagsAttack, ForgeryTrace.Valid, cbcAllTagsTwo, h, hzo, Ne.symm hzo]
  · have hx : g 0 + g (1 : BitString n) ≠ 0 := fun e =>
      h (by simpa using congrArg (· + g (1 : BitString n)) e)
    simp [cbcLeakedTagsAttack, ForgeryTrace.Valid, cbcAllTagsTwo, h, hzo, hx]

/-- Insecure random-IV CBC-MAC variant that outputs `(iv, cbcMacBlocks g iv msg)`
  ([KatzLindell2020], Exercise 4.14(b), p. 142). -/
def cbcRandomIVMac (g : BitString n → BitString n) (iv : BitString n)
    (msg : List (BitString n)) : BitString n × BitString n :=
  (iv, cbcMacBlocks g iv msg)

/-- **Random-IV CBC-MAC forgery attack ([KatzLindell2020], Exercise 4.14(b), p. 142)**: given
  `(iv, t)` for message `[0]`, outputs message `1^n` with modified IV `iv + 1^n` and tag `t`. -/
def cbcRandomIVAttack (tag : BitString n × BitString n) :
    BitString n × (BitString n × BitString n) :=
  ((1 : BitString n), (tag.1 + 1, tag.2))

/-- `cbcRandomIVAttack` produces a fresh 1-block message `1^n ≠ 0` whose random-IV CBC-MAC tag
  (`cbcRandomIVMac`) validates for every `iv` and `g` whenever `0 < n` ([KatzLindell2020],
  Exercise 4.14(b), p. 142). -/
theorem cbcRandomIVAttack_valid (hn : 0 < n) (g : BitString n → BitString n) (iv : BitString n)
    {message iv' tag : BitString n}
    (h : cbcRandomIVAttack (cbcRandomIVMac g iv [0]) = (message, iv', tag)) :
    message ≠ 0 ∧ cbcRandomIVMac g iv' [message] = (iv', tag) := by
  simp only [cbcRandomIVAttack, cbcRandomIVMac, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact ⟨(zero_ne_one_of_pos hn).symm, by simp [cbcRandomIVMac]⟩

/-- Insecure CBC-MAC variant that appends `encodeLength (msg.length * n)` at the end of `msg`
  ([KatzLindell2020], Exercise 4.15, p. 142). -/
def lengthAppendedCBC (g : BitString n → BitString n)
    (encodeLength : ℕ → List (BitString n)) (msg : List (BitString n)) : BitString n :=
  cbcMacBlocks g 0 (msg ++ encodeLength (msg.length * n))

/-- **Append-length CBC-MAC forgery attack ([KatzLindell2020], Exercise 4.15, p. 142)**: queries
  `[0]`, `[1^n]`, and `[0] ++ encodeLength n ++ [t]`, and forges
  `[1^n] ++ encodeLength n ++ [u]`. -/
def cbcLengthSuffixAttack (encodeLength : ℕ → List (BitString n))
    (oracle : List (BitString n) → BitString n) : ForgeryTrace (List (BitString n)) (BitString n) :=
  let z : BitString n := 0
  let o : BitString n := 1
  let t := oracle [z]
  let u := oracle [o]
  let query := [z] ++ encodeLength n ++ [t]
  ⟨[[z], [o], query], [o] ++ encodeLength n ++ [u], oracle query⟩

/-- `cbcLengthSuffixAttack` succeeds with `3` queries against `lengthAppendedCBC` for every
  `encodeLength` and `g` whenever `0 < n` ([KatzLindell2020], Exercise 4.15, p. 142). -/
theorem cbcLengthSuffixAttack_valid_any_encoding (hn : 0 < n)
    (encodeLength : ℕ → List (BitString n)) (g : BitString n → BitString n) :
    (cbcLengthSuffixAttack encodeLength (lengthAppendedCBC g encodeLength)).queries.length = 3 ∧
      (cbcLengthSuffixAttack encodeLength (lengthAppendedCBC g encodeLength)).Valid
        (lengthAppendedCBC g encodeLength) := by
  have hzo : (0 : BitString n) ≠ 1 := zero_ne_one_of_pos hn
  refine ⟨rfl, ?_, by simp [cbcLengthSuffixAttack, lengthAppendedCBC]⟩
  simp only [cbcLengthSuffixAttack, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h1 | h2 | h3)
  · have hlen := congrArg List.length h1
    simp at hlen
  · have hlen := congrArg List.length h2
    simp at hlen
  · have hhead := congrArg List.head? h3
    simp [Ne.symm hzo] at hhead

/-- For a single-block length encoding and `4 ≤ n`, all queries and the forged message of
  `cbcLengthSuffixAttack` also satisfy the `< 2^n` bit-length bound ([KatzLindell2020], Exercise
  4.15, p. 142). -/
theorem cbcLengthSuffixAttack_valid (hn : 4 ≤ n) (encodeBlock : ℕ → BitString n)
    (g : BitString n → BitString n) :
    (cbcLengthSuffixAttack ([encodeBlock ·])
        (lengthAppendedCBC g ([encodeBlock ·]))).queries.length = 3 ∧
      (∀ q ∈ (cbcLengthSuffixAttack ([encodeBlock ·])
          (lengthAppendedCBC g ([encodeBlock ·]))).queries, q.length * n < 2 ^ n) ∧
      (cbcLengthSuffixAttack ([encodeBlock ·])
        (lengthAppendedCBC g ([encodeBlock ·]))).message.length * n < 2 ^ n ∧
      (cbcLengthSuffixAttack ([encodeBlock ·])
        (lengthAppendedCBC g ([encodeBlock ·]))).Valid
        (lengthAppendedCBC g ([encodeBlock ·])) := by
  have hpow (m : ℕ) (hm : 4 ≤ m) : 3 * m < 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      rw [pow_succ]
      omega
  have hp := hpow n hn
  have hp1 : n < 2 ^ n := by omega
  have hvalid := cbcLengthSuffixAttack_valid_any_encoding (by omega) ([encodeBlock ·]) g
  refine ⟨hvalid.1, ?_, by simp [cbcLengthSuffixAttack, hp], hvalid.2⟩
  intro q hq
  simp only [cbcLengthSuffixAttack, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp [hp1, hp]

/-- Insecure zero-padded CBC-MAC for messages of length at most `ℓ * 2^n` bits: right-pad with
  `false` bits to length `ℓ * 2^n` (`List.rightpad`), then split into the `(ℓ * 2^n) / n` blocks of
  `BitString.padBlocks` (the floor block count; exact when `n ∣ ℓ * 2^n`) ([KatzLindell2020],
  Exercise 4.16, p. 142). -/
def zeroPadCBC (g : BitString n → BitString n) (ℓ : ℕ) (m : List Bool) : BitString n :=
  cbcMacBlocks g 0 (BitString.padBlocks n (ℓ * 2 ^ n) (List.rightpad (ℓ * 2 ^ n) false m))

/-- **Zero-padded CBC-MAC forgery attack ([KatzLindell2020], Exercise 4.16, p. 142)**: queries
  `[true]` and outputs the distinct message `[true, false]` with the same tag. -/
def zeroPadAttack (oracle : List Bool → BitString n) : ForgeryTrace (List Bool) (BitString n) :=
  ⟨[[true]], [true, false], oracle [true]⟩

/-- For any `L ≥ 2`, right-padding `[true]` and `[true, false]` with `false` to length `L`
  produces the same bit string. -/
theorem rightpad_false_true_collide (L : ℕ) (hL : 2 ≤ L) :
    List.rightpad L false [true] = List.rightpad L false [true, false] := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  simp [List.rightpad, List.replicate_succ]

/-- `zeroPadAttack` succeeds with `1` query against `zeroPadCBC` for every `0 < n`, `0 < ℓ`, and
  `g` ([KatzLindell2020], Exercise 4.16, p. 142). -/
theorem zeroPadAttack_valid {ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) (g : BitString n → BitString n) :
    (zeroPadAttack (zeroPadCBC g ℓ)).queries.length = 1 ∧
      (∀ q ∈ (zeroPadAttack (zeroPadCBC g ℓ)).queries, q.length ≤ ℓ * 2 ^ n) ∧
      (zeroPadAttack (zeroPadCBC g ℓ)).message.length ≤ ℓ * 2 ^ n ∧
      (zeroPadAttack (zeroPadCBC g ℓ)).Valid (zeroPadCBC g ℓ) := by
  have hpow : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
  have h2 : 2 ≤ ℓ * 2 ^ n := (by omega : 2 ≤ 1 * 2 ^ n).trans (Nat.mul_le_mul_right _ hℓ)
  refine ⟨rfl, ?_, by simpa [zeroPadAttack] using h2, by simp [zeroPadAttack], ?_⟩
  · intro q hq
    simp only [zeroPadAttack, List.mem_singleton] at hq
    subst hq
    exact le_trans (by decide) h2
  · simp only [zeroPadAttack, zeroPadCBC]
    rw [rightpad_false_true_collide _ h2]
end Cslib.Crypto
