/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IndexedAction
public import CslibFrontier.Foundations.Data.BitString.AvoidBalls
public import Cslib.Computability.Circuit.Boolean.Counting
import CslibFrontier.Foundations.Data.BitString.ThreeProbeCover
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.Data.Nat.Factorial
import Mathlib.Tactic.Ring

/-!
# Choosing a seed against indexed actions

List the output words of the actions and increase their forbidden radii by the
covering radius. Choose a word outside these balls by conditional counting, then
decode it once. The selected seed can depend on the entire family. We charge the
gates of the action only. Enumerating the actions can take exponential time.

## Main definitions

* `Cslib.Circuits.Boolean.indexedSeed`: decodes a word avoiding enlarged Hamming balls around
  the listed indexed actions.

## Main results

* `Cslib.Circuits.Boolean.hammingDist_indexedSeed`: verifies the selector given a
  decoder and an explicit action table, allowing a different radius for each action.
* `Cslib.Circuits.Boolean.exists_threeProbe_far_family`: uses the three-read cover
  to handle several gate budgets and error thresholds with one seed.
  This specialization is existential in the code, decoder and enumeration.
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

variable {X δ κ : Type*} [Fintype δ] [Fintype κ] {n w m : ℕ}

/-- Decode a word that avoids enlarged balls around the listed outputs. The
actions may repeat. The seed is deterministic given the decoder and the table. -/
def indexedSeed (decode : BitString n → X) (t : ℕ) (code : δ → Fin n ↪ BitString w)
    (halt value : δ → BitString m) (resume : δ → Fin n → BooleanFunction m → Bool)
    (act : κ → BooleanFunction (w + m)) (errors : κ → ℕ) : X :=
  decode (BitString.avoidBalls (fun z : δ × κ =>
    runIndexedAction (code z.1) (halt z.1) (value z.1) (resume z.1) (act z.2))
    (fun z => errors z.2 + t))

/-- The same decoded seed attains every requested distance for every continuation.
No distinctness hypothesis on the two queries is needed for this direction. -/
theorem hammingDist_indexedSeed (F : X → BitString n) (decode : BitString n → X)
    (t : ℕ) (hdecode : ∀ y, hammingDist (F (decode y)) y ≤ t)
    (code : δ → Fin n ↪ BitString w) (halt value : δ → BitString m)
    (resume : δ → Fin n → BooleanFunction m → Bool) (act : κ → BooleanFunction (w + m))
    (errors : κ → ℕ)
    (h : Fintype.card δ * (∑ i, BitString.ballSize n (errors i + t)) < 2 ^ n)
    (j : δ) (i : κ) :
    errors i < hammingDist (runIndexedAction (code j) (halt j) (value j) (resume j) (act i))
      (F (indexedSeed decode t code halt value resume act errors)) := by
  let p := fun z : δ × κ =>
    runIndexedAction (code z.1) (halt z.1) (value z.1) (resume z.1) (act z.2)
  let r := fun z : δ × κ => errors z.2 + t
  have hvol : (∑ z, BitString.ballSize n (r z)) < 2 ^ n := by
    simpa only [Fintype.sum_prod_type, r, sum_const, card_univ, smul_eq_mul] using h
  let y := BitString.avoidBalls p r
  have far : errors i + t < hammingDist y (p (j, i)) :=
    BitString.hammingDist_avoidBalls p r hvol (j, i)
  exact ForMathlib.lt_hammingDist_of_add_lt (add_comm (errors i) t ▸ far)
    ((hammingDist_comm _ _).trans_le (hdecode y))

/-- A three-read encoder of full block length has a decoder of radius `t`. Apply
the missing-word bound to the complement of each singleton. -/
private theorem threeProbe_decoder (a b t : ℕ) (ha : t * (3 * (2 ^ b - (b + 1))) ≤ a)
    (hn : n = a + t * b) :
    ∃ (F : BitString a → BitString n) (decode : BitString n → BitString a),
      (∀ i, ∃ p q r : Option (Fin a), ∀ x, F x i =
        (p.elim false x ^^ q.elim false x ^^ r.elim false x)) ∧
      ∀ y, hammingDist (F (decode y)) y ≤ t := by
  classical
  obtain ⟨F, reads, cover⟩ :=
    BitString.exists_threeProbe_near_missing (α := Fin a) (β := Fin n) b t
      (by simpa using ha) (by simp [hn])
  have hit (y : BitString n) : ∃ x, hammingDist (F x) y ≤ t := by
    have hcard : #(univ.erase y) < 2 ^ (Fintype.card (Fin a) + t * b) := by
      simp [BitString, hn]
    obtain ⟨x, z, hz, hx⟩ := cover _ hcard
    have he : z = y := by simpa using hz
    exact ⟨x, he ▸ hx⟩
  choose decode hd using hit
  exact ⟨F, decode, reads, hd⟩

/-- For a fixed three-read XOR map, one seed defeats all the listed gate budgets
`s k`, allowing up to `e k` errors at budget `k`. Each term charges the actual number
of inexpensive De Morgan functions. Both the interface family and the budgets may
depend on the map but are chosen before the seed. -/
theorem exists_threeProbe_far_family (a b t : ℕ) (ha : t * (3 * (2 ^ b - (b + 1))) ≤ a)
    (hn : n = a + t * b) :
    ∃ F : BitString a → BitString n,
      (∀ i, ∃ p q r : Option (Fin a), ∀ x, F x i =
        (p.elim false x ^^ q.elim false x ^^ r.elim false x)) ∧
      ∀ {δ K : Type*} [Fintype δ] [Fintype K] {w m : ℕ} (code : δ → Fin n ↪ BitString w)
        (halt value : δ → BitString m) (resume : δ → Fin n → BooleanFunction m → Bool)
        (s e : K → ℕ),
        Fintype.card δ * (∑ k, (computableFunctions (w + m) (s k)).ncard *
          BitString.ballSize n (e k + t)) < 2 ^ n →
        ∃ x, ∀ (j : δ) (k : K) (f : BooleanFunction (w + m)),
          complexity interpretation (single f) ≤ s k →
          e k < hammingDist (runIndexedAction (code j) (halt j) (value j) (resume j) f) (F x) := by
  classical
  obtain ⟨F, decode, reads, hd⟩ := threeProbe_decoder a b t ha hn
  refine ⟨F, reads, ?_⟩
  intro δ K _ _ w m code halt value resume s e hcount
  let small (k : K) := (computableFunctions (w + m) (s k)).toFinite.toFinset
  let I := Σ k : K, ↥(small k)
  let act := fun z : I => z.2.val
  let errors := fun z : I => e z.1
  have hv : Fintype.card δ * (∑ z : I, BitString.ballSize n (errors z + t)) < 2 ^ n := by
    have hs (k : K) : #(small k) = (computableFunctions (w + m) (s k)).ncard :=
      (Set.ncard_eq_toFinset_card (computableFunctions (w + m) (s k))).symm
    simpa only [I, errors, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_coe,
      smul_eq_mul, hs] using hcount
  refine ⟨indexedSeed decode t code halt value resume act errors, fun j k f hf => ?_⟩
  have hmem : f ∈ small k := (Set.Finite.mem_toFinset _).mpr
    (mem_computableFunctions.mpr (complexity_le_iff.mp hf))
  exact hammingDist_indexedSeed F decode t hd code halt value resume act errors hv j
    ⟨k, f, hmem⟩

-- For the numerical example, retain the factorial saving in the circuit count.
private theorem gateCount (d s u g : ℕ) (hu : s + 1 ≤ 2 ^ u) (hd : d + s ≤ 2 ^ u)
    (hg : 3 * (5 * (d + s + 1) ^ 2) ≤ 2 ^ g * s) :
    (computableFunctions d s).ncard ≤ 2 ^ (u + g * s + u) := by
  have hp : (5 * (d + s + 1) ^ 2) ^ s ≤ (2 ^ g) ^ s * s.factorial := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := s) (by decide : 0 < 3))
    rw [← mul_pow]
    refine (Nat.pow_le_pow_left hg s).trans ?_
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ (Nat.pow_self_le_three_pow_mul_factorial s)).trans_eq
      (by ring)
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos s)
  refine (card_computableFunctions_mul_factorial_le d s).trans ?_
  refine (Nat.mul_le_mul (Nat.mul_le_mul hu hp) hd).trans_eq ?_
  rw [pow_add, pow_add, pow_mul]
  ring

-- Choose b = 2^k. Each group of h factors (1 + 1/b) costs at most one bit.
private theorem volumeBound (n r k h u : ℕ) (hn : n ≤ h * u)
    (hg : (2 ^ k + 1) ^ h ≤ 2 * (2 ^ k) ^ h) :
    BitString.ballSize n r ≤ 2 ^ (u + k * r) := by
  have hb := Nat.two_pow_pos k
  have hp : (2 ^ k + 1) ^ n ≤ 2 ^ u * (2 ^ k) ^ n := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hn
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := v) hb)
    rw [mul_assoc, ← pow_add, ← hv]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ (2 ^ k)) v)).trans ?_
    rw [← pow_add, ← hv, pow_mul, pow_mul]
    simpa only [mul_pow] using Nat.pow_le_pow_left hg u
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := n) hb)
  refine (Cslib.sum_range_choose_mul_pow_le (2 ^ k) n r hb).trans
    ((Nat.mul_le_mul_left _ hp).trans_eq ?_)
  rw [pow_add, pow_mul]
  ring

private theorem twoBudgets {d A B k u v n : ℕ} (hd : d ≤ 2 ^ k)
    (ha : A ≤ 2 ^ u) (hb : B ≤ 2 ^ v) (h : k + (max u v + 1) < n) :
    d * (A + B) < 2 ^ n := by
  have ha' := ha.trans (Nat.pow_le_pow_right (by decide) (le_max_left u v))
  have hb' := hb.trans (Nat.pow_le_pow_right (by decide) (le_max_right u v))
  refine (Nat.mul_le_mul hd (Nat.add_le_add ha' hb')).trans_lt ?_
  rw [← Nat.mul_two, ← pow_succ, ← pow_add]
  exact Nat.pow_lt_pow_right (by decide) h

-- Use Boolean indices for the two budgets. The exact budget forbids distance zero.
private theorem twoThresholds (a b t n w m s e S D : ℕ)
    (ha : t * (3 * (2 ^ b - (b + 1))) ≤ a) (hn : n = a + t * b)
    (hcount : D * ((computableFunctions (w + m) s).ncard * BitString.ballSize n (e + t) +
      (computableFunctions (w + m) S).ncard * BitString.ballSize n t) < 2 ^ n) :
    ∃ F : BitString a → BitString n,
      (∀ i, ∃ p q r : Option (Fin a), ∀ x, F x i =
        (p.elim false x ^^ q.elim false x ^^ r.elim false x)) ∧
      ∀ {δ : Type*} [Fintype δ], Fintype.card δ ≤ D →
        ∀ (code : δ → Fin n ↪ BitString w) (halt value : δ → BitString m)
          (resume : δ → Fin n → BooleanFunction m → Bool),
          ∃ x, ∀ j (f : BooleanFunction (w + m)),
            let out := runIndexedAction (code j) (halt j) (value j) (resume j) f
            (complexity interpretation (single f) ≤ s → e < hammingDist out (F x)) ∧
            (out = F x → S < complexity interpretation (single f)) := by
  obtain ⟨F, reads, H⟩ := exists_threeProbe_far_family a b t ha hn
  refine ⟨F, reads, ?_⟩
  intro δ _ hd code halt value resume
  obtain ⟨x, hx⟩ := H code halt value resume
    (fun b : Bool => if b then s else S) (fun b => if b then e else 0)
    (by
      rw [Fintype.sum_bool]
      simpa only [ite_true, Bool.false_eq_true, ite_false, zero_add] using
        (Nat.mul_le_mul_right _ hd).trans_lt hcount)
  refine ⟨x, fun j f => ⟨hx j true f, fun heq => ?_⟩⟩
  exact lt_of_not_ge fun hc => (hammingDist_pos.mp (hx j false f hc)) heq

-- One seed simultaneously defeats exact computation and a smaller budget
-- with 1,250,000 errors. All the numerical side conditions are integer bounds.
private example :
    ∃ F : BitString 16477216 → BitString 16777216,
      (∀ i, ∃ p q r : Option (Fin 16477216), ∀ x, F x i =
        (p.elim false x ^^ q.elim false x ^^ r.elim false x)) ∧
      ∀ {δ : Type*} [Fintype δ], Fintype.card δ ≤ 2 ^ 780000 →
        ∀ (code : δ → Fin 16777216 ↪ BitString 24) (halt value : δ → BitString 1)
          (resume : δ → Fin 16777216 → BooleanFunction 1 → Bool),
          ∃ x, ∀ j (f : BooleanFunction (24 + 1)),
            let out := runIndexedAction (code j) (halt j) (value j) (resume j) f
            (complexity interpretation (single f) ≤ 400000 → 1250000 < hammingDist out (F x)) ∧
            (out = F x → 640000 < complexity interpretation (single f)) := by
  refine twoThresholds 16477216 6 50000 16777216 24 1 400000 1250000 640000 (2 ^ 780000)
    (by decide) (by decide) ?_
  have ha := Nat.mul_le_mul (gateCount 25 400000 19 23 (by decide) (by decide) (by decide))
    (volumeBound 16777216 1300000 4 11 1525202 (by decide) (by decide))
  have hb := Nat.mul_le_mul (gateCount 25 640000 20 24 (by decide) (by decide) (by decide))
    (volumeBound 16777216 50000 8 128 131072 (by decide) (by decide))
  exact twoBudgets (le_refl (2 ^ 780000)) (ha.trans_eq (pow_add 2 _ _).symm)
    (hb.trans_eq (pow_add 2 _ _).symm) (by decide)

end Cslib.Circuits.Boolean
