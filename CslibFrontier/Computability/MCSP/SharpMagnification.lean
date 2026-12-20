/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CriticalPath
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.MCSP.Restrictions
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Probability.HashFamily
public import Cslib.Computability.Circuit.Full
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Sharp Hardness Magnification and Explicit Obstructions over Full `B₂` (CLY22)

This module formalizes the probabilistic-circuit and explicit-obstruction bootstrapping framework of
Chen, Li, and Yang (CCC 2022, ECCC TR22-086) over the complete two-input Boolean basis `B₂`
(`Cslib.Circuits.fullSignature 2 Bool` / `fullInterpretation`):

1. **Explicit obstructions and probabilistic `B₂` lower bounds (§1.2.1, §4.3–4.4, Lemma 4.10):**
   An explicit obstruction `IsB2Obstruction s S target` rules out every `B₂` circuit of size at
   most `s` on the finite point set `S`. By the probabilistic averaging argument
   (`not_computesWithError_of_isB2Obstruction`, Lemma 4.10), any language agreeing with `target`
   on `S` cannot be computed by `ProbabilisticB2Circuit`s of size `s` within error `< 1 / |S|`.

2. **Explicit `2n - 2` obstruction and sparse-`P` lower bound (Theorem 1.4, Corollary 4.9,
   Lemma 4.8, Corollary 4.11):**
   For `clyTarget n x := decide (hammingWeight x = 1 ∨ hammingWeight x = n)`, the weight-bounded
   set `clyObstructionSet n` has size at most `2 * n ^ 2` (`card_clyObstructionSet_le`),
   `clyTarget n` is `(n + 1)`-sparse (`card_acceptingTables_clyTarget`), and
   `clySparseLanguage ∈ P encBits` (`clySparseLanguage_mem_P`). Applying
   `exists_lt_pair_not_isAndType_or_not_isXorType` to the all-`false` and all-`true` corners shows
   `IsB2Obstruction (2 * n - 3) (clyObstructionSet n) (clyTarget n)`
   (`isB2Obstruction_clyObstructionSet`), yielding an unconditional `2n - 2` probabilistic `B₂`
   circuit lower bound below error `1 / (2 * n ^ 2)` (`clyTarget_not_computesWithError`).

3. **Sharp hash-based bootstrapping and MCSP magnification (§4.1–4.3, Lemma 4.2, Theorems 4.1,
   4.3, and 4.5):**
   Given any `ε`-almost-universal `B₂` hash family `AlmostUniversalHashB2 n m sizeH ε`, small `B₂`
   or De Morgan circuits for the hashed image `hashedImage f H v` yield a
   `ProbabilisticB2Circuit n (sizeH + sizeD)` computing `f` with one-sided error at most
   `|acceptingTables f| * ε` (`exists_probabilisticB2Circuit_of_almostUniversalHash`, Lemma 4.2).
   Contrapositively, probabilistic `B₂` hardness of `f` (including `GapMCSP` separators and
   `mcspSquare`) or an explicit obstruction `IsB2Obstruction (sizeH + sizeD) S target` with
   `|S| * (|S| - 1) * ε < 1` forces hard small-input hashed slices
   (`exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2`,
   `exists_seed_hashedObstruction_hard`, `mcspSquare_hashedImage_hard_of_probabilisticB2_hard`).

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP.Restrictions Cslib.BitString
open Cslib.Probability Finset Turing.MultiTapeTM
open scoped ENNReal NNReal

section ProbabilisticCircuits

/-- A finite input-output set `S` is a `B₂` obstruction against size `s` for `target` if every
single-output `B₂` circuit of size at most `s` errs on some point of `S`. -/
def IsB2Obstruction {n : ℕ} (s : ℕ) (S : Finset (BitString n))
    (target : BitString n → Bool) : Prop :=
  ∀ c : Circuit (fullSignature 2 Bool) n 1, c.size ≤ s →
    ∃ x ∈ S, c.eval fullInterpretation x 0 ≠ target x

/-- A probabilistic `B₂` circuit of size at most `s` on `n` inputs, represented as a uniform
distribution over a finite nonempty seed type of deterministic `B₂` circuits. -/
structure ProbabilisticB2Circuit (n s : ℕ) where
  /-- Type of random seeds indexing the circuit distribution. -/
  seed : Type
  [fintype : Fintype seed]
  [nonempty : Nonempty seed]
  /-- Deterministic `B₂` circuit evaluated on each random seed. -/
  circuit : seed → Circuit (fullSignature 2 Bool) n 1
  /-- Every circuit in the support has size at most `s`. -/
  size_le : ∀ r, (circuit r).size ≤ s

attribute [instance] ProbabilisticB2Circuit.fintype ProbabilisticB2Circuit.nonempty

/-- Number of random seeds on which `P` errs on input `x` relative to `f`. -/
noncomputable def errorCount {n s : ℕ} (P : ProbabilisticB2Circuit n s)
    (f : BitString n → Bool) (x : BitString n) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter fun r : P.seed => (P.circuit r).eval fullInterpretation x 0 ≠ f x).card

/-- Error probability of `P` on input `x` relative to `f`. -/
noncomputable def errorProb {n s : ℕ} (P : ProbabilisticB2Circuit n s)
    (f : BitString n → Bool) (x : BitString n) : ℝ :=
  (errorCount P f x : ℝ) / (Fintype.card P.seed : ℝ)

/-- `P` computes `f` with two-sided error at most `ε` if `errorProb P f x ≤ ε` on every input. -/
def ComputesWithError {n s : ℕ} (P : ProbabilisticB2Circuit n s)
    (f : BitString n → Bool) (ε : ℝ) : Prop :=
  ∀ x : BitString n, errorProb P f x ≤ ε

/-- `P` computes `f` with one-sided error at most `ε` if `yes`-inputs always output `true` and
`no`-inputs err with probability at most `ε`. -/
def ComputesWithOneSidedError {n s : ℕ} (P : ProbabilisticB2Circuit n s)
    (f : BitString n → Bool) (ε : ℝ) : Prop :=
  (∀ x : BitString n, f x = true → ∀ r : P.seed, (P.circuit r).eval fullInterpretation x 0 = true) ∧
    (∀ x : BitString n, f x = false → errorProb P f x ≤ ε)

/-- The error probability of any probabilistic `B₂` circuit is at most `1`. -/
theorem errorProb_le_one {n s : ℕ} (P : ProbabilisticB2Circuit n s)
    (f : BitString n → Bool) (x : BitString n) : errorProb P f x ≤ 1 := by
  classical
  rw [errorProb, div_le_one (Nat.cast_pos.mpr Fintype.card_pos), errorCount]
  exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-- The error probability on `x` is `1` exactly when every seed errs on `x`. -/
theorem errorProb_eq_one_iff {n s : ℕ} (P : ProbabilisticB2Circuit n s)
    (f : BitString n → Bool) (x : BitString n) :
    errorProb P f x = 1 ↔
      ∀ r : P.seed, (P.circuit r).eval fullInterpretation x 0 ≠ f x := by
  classical
  rw [errorProb, errorCount, div_eq_iff (Nat.cast_pos.mpr Fintype.card_pos).ne', one_mul,
    ← Finset.card_univ]
  exact (Nat.cast_inj (R := ℝ)).trans (Finset.card_filter_eq_iff.trans (by simp))

/-- `ComputesWithOneSidedError` is perfect acceptance on `yes`-inputs together with an error bound
on `no`-inputs. -/
theorem computesWithOneSidedError_iff {n s : ℕ} (P : ProbabilisticB2Circuit n s)
    (f : BitString n → Bool) (ε : ℝ) :
    ComputesWithOneSidedError P f ε ↔
      (∀ x : BitString n, f x = true → ∀ r : P.seed,
        (P.circuit r).eval fullInterpretation x 0 = true) ∧
        (∀ x : BitString n, f x = false → errorProb P f x ≤ ε) :=
  Iff.rfl

/-- Double-counting pigeonhole: if the total number of bad pairs `(a, b)` over `a ∈ S` is strictly
less than `|β|`, some `b : β` avoids `R a b` for all `a ∈ S`. -/
private theorem exists_forall_not_of_sum_card_filter_lt {α β : Type*} [Fintype β]
    {S : Finset α} {R : α → β → Prop} [∀ a b, Decidable (R a b)]
    (h : ∑ a ∈ S, (Finset.univ.filter (R a)).card < Fintype.card β) :
    ∃ b : β, ∀ a ∈ S, ¬ R a b := by
  have hsum : ∑ b : β, (S.filter (R · b)).card < ∑ _b : β, 1 := by
    simpa only [Finset.card_filter, Finset.sum_comm (s := S), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one] using h
  obtain ⟨b, -, hb⟩ := Finset.exists_lt_of_sum_lt hsum
  exact ⟨b, Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hb))⟩

/-- **CLY22 Lemma 4.10 (averaging argument):** if `S` is a nonempty `B₂` obstruction against size
`s` for `target`, and `f` agrees with `target` on `S`, then no `ProbabilisticB2Circuit` of size
`s` computes `f` with error `< 1 / |S|`. -/
theorem not_computesWithError_of_isB2Obstruction {n s : ℕ}
    {S : Finset (BitString n)} {target f : BitString n → Bool} {ε : ℝ}
    (hObs : IsB2Obstruction s S target) (hS : S.Nonempty)
    (hAgree : ∀ x ∈ S, f x = target x) (hε : ε < 1 / (S.card : ℝ))
    (P : ProbabilisticB2Circuit n s) : ¬ ComputesWithError P f ε := by
  classical
  intro hComp
  have hmul : ∀ x ∈ S, S.card * errorCount P f x < Fintype.card P.seed := fun x _ => by
    have hlt : errorProb P f x < 1 / (S.card : ℝ) := (hComp x).trans_lt hε
    rw [errorProb, div_lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)
      (Nat.cast_pos.mpr hS.card_pos), one_mul, mul_comm, ← Nat.cast_mul] at hlt
    exact_mod_cast hlt
  have hsumLt := Finset.sum_lt_sum_of_nonempty hS hmul
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsumLt
  obtain ⟨r, hr⟩ := exists_forall_not_of_sum_card_filter_lt (Nat.lt_of_mul_lt_mul_left hsumLt)
  obtain ⟨x, hxS, hxne⟩ := hObs (P.circuit r) (P.size_le r)
  exact hr x hxS fun heq => hxne (heq.trans (hAgree x hxS))

end ProbabilisticCircuits

section ExplicitObstruction

/-- CLY22 explicit `O(n)`-sparse target function in `P`: inputs of Hamming weight `1` or `n`. -/
def clyTarget (n : ℕ) (x : BitString n) : Bool :=
  decide (weight x = 1 ∨ weight x = n)

/-- CLY22 explicit obstruction set: words of Hamming weight in `{0, 1, 2, n - 2, n - 1, n}`. -/
def clyObstructionSet (n : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun x => weight x ∈ ({0, 1, 2, n - 2, n - 1, n} : Finset ℕ)

private theorem weight_update2_const {n : ℕ} (c : Bool) {x y : Fin n} (hxy : x ≠ y)
    (bx by_ : Bool) :
    weight (Function.update (Function.update (fun _ : Fin n => c) x bx) y by_) =
      (n - 2) * c.toNat + bx.toNat + by_.toNat := by
  rw [weight_eq_sum_toNat, ← Finset.add_sum_erase _ _ (Finset.mem_univ y),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase y).erase x,
      (Function.update (Function.update (fun _ : Fin n => c) x bx) y by_ i).toNat =
      (n - 2) * c.toNat := by
    calc ∑ i ∈ (Finset.univ.erase y).erase x,
            (Function.update (Function.update (fun _ : Fin n => c) x bx) y by_ i).toNat
        = ∑ _i ∈ (Finset.univ.erase y).erase x, c.toNat := Finset.sum_congr rfl fun i hi => by
            simp [Finset.mem_erase.mp hi, Finset.mem_erase.mp (Finset.mem_erase.mp hi).2]
      _ = (n - 2) * c.toNat := by simp [Finset.card_erase_of_mem, hxy, Nat.sub_sub]
  simp [hrest, hxy, add_comm, add_left_comm]

/-- Sparsity of `clyTarget n`: at most `n + 1` inputs are accepted. -/
theorem card_acceptingTables_clyTarget (n : ℕ) :
    (acceptingTables (clyTarget n)).card ≤ n + 1 := by
  let w1 := Finset.univ.filter fun x : BitString n => weight x = 1
  let wn := Finset.univ.filter fun x : BitString n => weight x = n
  have hsub : acceptingTables (clyTarget n) ⊆ w1 ∪ wn := fun x hx => by
    simpa [w1, wn, clyTarget] using hx
  have hc1 : w1.card ≤ n := by simpa [w1] using (card_filter_weight_eq (ι := Fin n) 1).le
  have hcn : wn.card ≤ 1 := by simpa [wn] using (card_filter_weight_eq (ι := Fin n) n).le
  finset_card

/-- The CLY22 obstruction set is nonempty. -/
theorem clyObstructionSet_nonempty (n : ℕ) : (clyObstructionSet n).Nonempty :=
  ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [weight_eq_sum_toNat]⟩⟩

/-- Size bound on the CLY22 obstruction set: `|(clyObstructionSet n)| ≤ 2 * n ^ 2` (`4 ≤ n`). -/
theorem card_clyObstructionSet_le {n : ℕ} (hn : 4 ≤ n) :
    (clyObstructionSet n).card ≤ 2 * n ^ 2 := by
  let slice := fun k => Finset.univ.filter fun x : BitString n => weight x = k
  let lo := ({0, 1, 2} : Finset ℕ).biUnion slice
  let hi := ({n - 2, n - 1, n} : Finset ℕ).biUnion slice
  have hsub : clyObstructionSet n ⊆ lo ∪ hi := fun x hx => by
    rcases by simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (Finset.mem_filter.mp hx).2 with h | h | h | h | h | h <;> simp [lo, hi, slice, h]
  have hlo : lo.card ≤ 1 + (n + n.choose 2) :=
    Finset.card_biUnion_le.trans (by simp [slice, card_filter_weight_eq])
  have hhi : hi.card ≤ n.choose 2 + (n + 1) := by
    refine Finset.card_biUnion_le.trans ?_
    simp [slice, card_filter_weight_eq, show n - 2 ≠ n - 1 by omega, show n - 2 ≠ n by omega,
      show n - 1 ≠ n by omega, Nat.choose_symm (show 2 ≤ n by omega),
      Nat.choose_symm (show 1 ≤ n by omega)]
  have hch2 : 2 * n.choose 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have hlin : 2 * n + 2 ≤ n * n := by nlinarith
  rw [Nat.pow_two]
  finset_card

/-- **CLY22 Corollary 4.9 / Lemma 4.8:** for `4 ≤ n`, `clyObstructionSet n` is an explicit `B₂`
obstruction against circuits of size `2 * n - 3`. -/
theorem isB2Obstruction_clyObstructionSet {n : ℕ} (hn : 4 ≤ n) :
    IsB2Obstruction (2 * n - 3) (clyObstructionSet n) (clyTarget n) := by
  intro c hcSize
  by_contra! hAll
  let f : BitString n → Bool := fun x => c.eval fullInterpretation x 0
  have hlt : complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2 := by
    have := complexity_le_of_computes (I := fullInterpretation (k := 2)) c
      ((Circuit.computes_single_iff (f := f)).mpr fun _ => rfl)
    omega
  obtain ⟨x, y, hxy, hRes⟩ :=
    Cslib.Circuits.Boolean.exists_lt_pair_not_isAndType_or_not_isXorType (by omega) hlt
  have hagree (b bx by_ : Bool) :
      f (Function.update (Function.update (fun _ : Fin n => b) x bx) y by_) =
        decide ((n - 2) * b.toNat + bx.toNat + by_.toNat = 1 ∨
          (n - 2) * b.toNat + bx.toNat + by_.toNat = n) := by
    have hw := weight_update2_const b hxy.ne bx by_
    have hmem : Function.update (Function.update (fun _ : Fin n => b) x bx) y by_ ∈
        clyObstructionSet n := by
      simp only [clyObstructionSet, Finset.mem_filter, Finset.mem_univ, true_and, hw]
      cases b <;> cases bx <;> cases by_ <;> simp <;> omega
    exact (hAll _ hmem).trans (by rw [clyTarget, hw])
  rcases hRes with hNoAnd | hNoXor
  · apply hNoAnd (fun _ => true)
    rw [show (fun bx by_ =>
        f (Function.update (Function.update (fun _ : Fin n => true) x bx) y by_)) =
        fun bx by_ => bx && by_ from funext fun bx => funext fun by_ => by
          rw [hagree true bx by_]
          cases bx <;> cases by_ <;> simp <;> omega]
    decide
  · apply hNoXor (fun _ => false)
    rw [show (fun bx by_ =>
        f (Function.update (Function.update (fun _ : Fin n => false) x bx) y by_)) =
        fun bx by_ => bx ^^ by_ from funext fun bx => funext fun by_ => by
          rw [hagree false bx by_]
          cases bx <;> cases by_ <;> simp <;> omega]
    decide

/-- **CLY22 Theorem 1.4 / Corollary 4.11:** for `4 ≤ n`, `clyTarget n` cannot be computed by
probabilistic `B₂` circuits of size `2 * n - 3` (i.e., `2n - 2` lower bound) within error
`< 1 / (2 * n ^ 2)`. -/
theorem clyTarget_not_computesWithError {n : ℕ} (hn : 4 ≤ n) {ε : ℝ}
    (hε : ε < 1 / (2 * (n : ℝ) ^ 2)) (P : ProbabilisticB2Circuit n (2 * n - 3)) :
    ¬ ComputesWithError P (clyTarget n) ε := by
  have hlt : ε < 1 / ((clyObstructionSet n).card : ℝ) :=
    hε.trans_le <| one_div_le_one_div_of_le
      (Nat.cast_pos.mpr (clyObstructionSet_nonempty n).card_pos)
      (by exact_mod_cast card_clyObstructionSet_le hn)
  exact not_computesWithError_of_isB2Obstruction (isB2Obstruction_clyObstructionSet hn)
    (clyObstructionSet_nonempty n) (fun _ _ => rfl) hlt P

/-- The uniform `(n + 1)`-sparse language whose `n`-bit slice is `clyTarget n`. -/
def clySparseLanguage : Set (List Bool) :=
  {w | w.count true = 1 ∨ w.count true = w.length}

/-- The `n`-bit slice of `clySparseLanguage` is `clyTarget n`. -/
theorem clySparseLanguage_slice (n : ℕ) :
    Language.slice (clySparseLanguage : Language Bool) n = clyTarget n := by
  funext x
  rw [Bool.eq_iff_iff, @Language.slice_eq_true_iff Bool clySparseLanguage n x, clyTarget,
    decide_eq_true_eq]
  change ((List.ofFn x).count true = 1 ∨ (List.ofFn x).count true = (List.ofFn x).length) ↔ _
  simp [weight]

/-- The `(n + 1)`-sparse hard language `clySparseLanguage` belongs to `P`. -/
theorem clySparseLanguage_mem_P :
    clySparseLanguage ∈ Cslib.Complexity.P Turing.MultiTapeTM.encBits :=
  Cslib.Complexity.mem_P.mpr
    ⟨fun w : List Bool => (w.count true == 1) || (w.count true == w.length),
      by polytime, fun w => by simp [clySparseLanguage, Bool.or_eq_true, beq_iff_eq]⟩

end ExplicitObstruction

section SharpMagnification

/-- An `ε`-almost-universal hash family from `BitString n` to `BitString m`, realized by `B₂`
circuits of size at most `sizeBound`. -/
structure AlmostUniversalHashB2 (n m sizeBound : ℕ) (ε : ℝ≥0) where
  /-- Type of hash seeds indexing the family. -/
  seed : Type
  [fintype : Fintype seed]
  [nonempty : Nonempty seed]
  /-- Multi-output `B₂` circuit computing the hash function for seed `v`. -/
  circuit : seed → Circuit (fullSignature 2 Bool) n m
  /-- Every hash circuit in the family has size at most `sizeBound`. -/
  size_le : ∀ v, (circuit v).size ≤ sizeBound
  /-- Pairwise collision probability over a uniform random seed is at most `ε`. -/
  universal : IsUniversalHash (PMF.uniformOfFintype seed)
    (fun v x => (circuit v).eval fullInterpretation x) ε

attribute [instance] AlmostUniversalHashB2.fintype AlmostUniversalHashB2.nonempty

open Classical in
/-- The hashed acceptance image of `f` under seed `v` of `H`. -/
noncomputable def hashedImage {n m sizeH : ℕ} {ε : ℝ≥0}
    (f : BitString n → Bool) (H : AlmostUniversalHashB2 n m sizeH ε) (v : H.seed) :
    BitString m → Bool :=
  fun h => decide (∃ x : BitString n, f x = true ∧ (H.circuit v).eval fullInterpretation x = h)

open Classical in
/-- The hashed target induced on an obstruction set `S`. -/
noncomputable def hashedObstructionTarget {n m sizeH : ℕ} {ε : ℝ≥0}
    (S : Finset (BitString n)) (target : BitString n → Bool)
    (H : AlmostUniversalHashB2 n m sizeH ε) (v : H.seed) : BitString m → Bool :=
  fun h => decide (∃ x ∈ S, target x = true ∧ (H.circuit v).eval fullInterpretation x = h)

/-- Characterization of `hashedImage f H v h = true`. -/
@[simp] theorem hashedImage_eq_true_iff {n m sizeH : ℕ} {ε : ℝ≥0}
    {f : BitString n → Bool} {H : AlmostUniversalHashB2 n m sizeH ε} {v : H.seed}
    {h : BitString m} :
    hashedImage f H v h = true ↔
      ∃ x : BitString n, f x = true ∧ (H.circuit v).eval fullInterpretation x = h := by
  classical
  simp [hashedImage]

/-- Characterization of `hashedObstructionTarget S target H v h = true`. -/
@[simp] theorem hashedObstructionTarget_eq_true_iff {n m sizeH : ℕ} {ε : ℝ≥0}
    {S : Finset (BitString n)} {target : BitString n → Bool}
    {H : AlmostUniversalHashB2 n m sizeH ε} {v : H.seed} {h : BitString m} :
    hashedObstructionTarget S target H v h = true ↔
      ∃ x ∈ S, target x = true ∧ (H.circuit v).eval fullInterpretation x = h := by
  classical
  simp [hashedObstructionTarget]

private theorem exists_b2Circuit_of_deMorgan {m : ℕ} (c : Circuit Boolean.signature m 1) :
    ∃ d : Circuit (fullSignature 2 Bool) m 1,
      d.eval fullInterpretation = c.eval Boolean.interpretation ∧ d.size ≤ c.size := by
  have hsim : (fullInterpretation (k := 2)).SimulatesWithCost Boolean.interpretation (fun _ => 1) :=
    fullInterpretation_simulatesWithCost Boolean.interpretation (fun op => by cases op <;> simp)
  simpa only [one_mul] using c.exists_simulation_le hsim

/-- **CLY22 Lemma 4.2 + oracle replacement:** if every hashed slice `hashedImage f H v` admits a
`B₂` circuit of size at most `sizeD`, then `f` admits a `ProbabilisticB2Circuit` of size at most
`sizeH + sizeD` with one-sided error at most `S * ε`. -/
theorem exists_probabilisticB2Circuit_of_almostUniversalHash {n m sizeH sizeD S : ℕ} {ε : ℝ≥0}
    {f : BitString n → Bool} (H : AlmostUniversalHashB2 n m sizeH ε)
    (hSparse : (acceptingTables f).card ≤ S)
    (hSlice : ∀ v : H.seed, ∃ d : Circuit (fullSignature 2 Bool) m 1,
      d.Computes fullInterpretation (single (hashedImage f H v)) ∧ d.size ≤ sizeD) :
    ∃ P : ProbabilisticB2Circuit n (sizeH + sizeD),
      ComputesWithOneSidedError P f ((S : ℝ) * (ε : ℝ)) := by
  classical
  choose d hdComp hdSize using hSlice
  let P : ProbabilisticB2Circuit n (sizeH + sizeD) :=
    ⟨H.seed, fun v => (d v).comp (H.circuit v), fun v => by
      rw [Circuit.size_comp]
      exact Nat.add_le_add (H.size_le v) (hdSize v)⟩
  refine ⟨P, fun x hx v => ?_, fun x hx => ?_⟩
  · simpa only [P, Circuit.eval_comp, congrFun (hdComp v _) 0, single, hashedImage_eq_true_iff]
      using ⟨x, hx, rfl⟩
  · let col : BitString n → Finset H.seed := fun y => Finset.univ.filter fun v : H.seed =>
      (H.circuit v).eval fullInterpretation x = (H.circuit v).eval fullInterpretation y
    have hsub : (Finset.univ.filter fun v : H.seed =>
        (P.circuit v).eval fullInterpretation x 0 ≠ f x) ⊆ (acceptingTables f).biUnion col := by
      intro v hv
      have htrue : hashedImage f H v ((H.circuit v).eval fullInterpretation x) = true := by
        have hne := (Finset.mem_filter.mp hv).2
        have hval := congrFun (hdComp v ((H.circuit v).eval fullInterpretation x)) 0
        simpa only [P, Circuit.eval_comp, hval, single, hx, ne_eq, Bool.not_eq_false] using hne
      obtain ⟨y, hy, heq⟩ := hashedImage_eq_true_iff.mp htrue
      exact Finset.mem_biUnion.mpr ⟨y, mem_acceptingTables.mpr hy,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩
    have hcardNat : errorCount P f x ≤ ∑ y ∈ acceptingTables f, (col y).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc errorProb P f x
        ≤ ∑ y ∈ acceptingTables f, ((col y).card : ℝ) / (Fintype.card H.seed : ℝ) := by
          rw [errorProb, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcardNat) (Nat.cast_nonneg _)
      _ ≤ ∑ _y ∈ acceptingTables f, (ε : ℝ) := Finset.sum_le_sum fun y hy => by
          have hxy : x ≠ y := fun h => Bool.false_ne_true (hx ▸ h ▸ mem_acceptingTables.mp hy)
          simpa using H.universal.card_filter_le ENNReal.coe_ne_top hxy
      _ = ((acceptingTables f).card : ℝ) * (ε : ℝ) := by simp
      _ ≤ (S : ℝ) * (ε : ℝ) := by gcongr

/-- Transfer De Morgan upper bounds on hashed slices to a `ProbabilisticB2Circuit` for `f`. -/
theorem exists_probabilisticB2Circuit_of_deMorgan_hashedImage {n m sizeH sizeD S : ℕ} {ε : ℝ≥0}
    {f : BitString n → Bool} (H : AlmostUniversalHashB2 n m sizeH ε)
    (hSparse : (acceptingTables f).card ≤ S)
    (hDM : ∀ v : H.seed, complexity Boolean.interpretation (single (hashedImage f H v)) ≤ sizeD) :
    ∃ P : ProbabilisticB2Circuit n (sizeH + sizeD),
      ComputesWithOneSidedError P f ((S : ℝ) * (ε : ℝ)) := by
  refine exists_probabilisticB2Circuit_of_almostUniversalHash H hSparse fun v => ?_
  obtain ⟨c, hc, hcs⟩ := exists_computes_size_eq_complexity
    (I := Boolean.interpretation) (f := single (hashedImage f H v))
  obtain ⟨d, hdEq, hdSize⟩ := exists_b2Circuit_of_deMorgan c
  exact ⟨d, fun x => (congrFun hdEq x).trans (hc x), hdSize.trans (hcs ▸ hDM v)⟩

/-- **CLY22 Theorem 4.1 contrapositive core:** if no `ProbabilisticB2Circuit` of size
`sizeH + sizeD` computes `f` with one-sided error `≤ S * ε`, then some hashed slice
`hashedImage f H v` has De Morgan circuit complexity strictly greater than `sizeD`. -/
theorem exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 {n m sizeH sizeD S : ℕ}
    {ε : ℝ≥0} {f : BitString n → Bool} (H : AlmostUniversalHashB2 n m sizeH ε)
    (hSparse : (acceptingTables f).card ≤ S)
    (hHard : ∀ P : ProbabilisticB2Circuit n (sizeH + sizeD),
      ¬ ComputesWithOneSidedError P f ((S : ℝ) * (ε : ℝ))) :
    ∃ v : H.seed, sizeD < complexity Boolean.interpretation (single (hashedImage f H v)) := by
  by_contra! hAll
  obtain ⟨P, hP⟩ := exists_probabilisticB2Circuit_of_deMorgan_hashedImage H hSparse hAll
  exact hHard P hP

/-- **CLY22 injective-hash lemma (§4.3):** if `|S| * (|S| - 1) * ε < 1`, some seed `v : H.seed`
maps `S` injectively under `H.circuit v`. -/
theorem exists_injective_seed_of_almostUniversalHash {n m sizeH : ℕ} {ε : ℝ≥0}
    {S : Finset (BitString n)} (H : AlmostUniversalHashB2 n m sizeH ε)
    (hEps : ((S.card * (S.card - 1) : ℕ) : ℝ) * (ε : ℝ) < 1) :
    ∃ v : H.seed, Set.InjOn (fun x => (H.circuit v).eval fullInterpretation x) S := by
  classical
  have hsumReal : (∑ p ∈ S.offDiag, (Finset.univ.filter fun v : H.seed =>
      (H.circuit v).eval fullInterpretation p.1 =
        (H.circuit v).eval fullInterpretation p.2).card : ℝ) < Fintype.card H.seed := by
    rw [← div_lt_one (Nat.cast_pos.mpr Fintype.card_pos), Finset.sum_div]
    calc ∑ p ∈ S.offDiag, ((Finset.univ.filter fun v : H.seed =>
            (H.circuit v).eval fullInterpretation p.1 =
              (H.circuit v).eval fullInterpretation p.2).card : ℝ) / (Fintype.card H.seed : ℝ)
        ≤ ∑ _p ∈ S.offDiag, (ε : ℝ) := Finset.sum_le_sum fun p hp => by
            simpa using H.universal.card_filter_le ENNReal.coe_ne_top (Finset.mem_offDiag.mp hp).2.2
      _ = ((S.card * (S.card - 1) : ℕ) : ℝ) * (ε : ℝ) := by
            simp [Finset.offDiag_card, Nat.mul_sub_left_distrib]
      _ < 1 := hEps
  obtain ⟨v, hv⟩ := exists_forall_not_of_sum_card_filter_lt (by exact_mod_cast hsumReal)
  exact ⟨v, fun x hx y hy heq =>
    by_contra fun hxy => hv (x, y) (Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩) heq⟩

/-- **CLY22 Theorem 4.5 contrapositive core:** an explicit obstruction
`IsB2Obstruction (sizeH + sizeD) S target` together with an almost-universal `B₂` hash family with
`|S| * (|S| - 1) * ε < 1` forces some hashed target slice `hashedObstructionTarget S target H v`
to require `B₂` (and De Morgan) circuits of size strictly greater than `sizeD`. -/
theorem exists_seed_hashedObstruction_hard {n m sizeH sizeD : ℕ} {ε : ℝ≥0}
    {S : Finset (BitString n)} {target : BitString n → Bool}
    (H : AlmostUniversalHashB2 n m sizeH ε)
    (hObs : IsB2Obstruction (sizeH + sizeD) S target)
    (hEps : ((S.card * (S.card - 1) : ℕ) : ℝ) * (ε : ℝ) < 1) :
    ∃ v : H.seed,
      sizeD < complexity (fullInterpretation (k := 2))
        (single (hashedObstructionTarget S target H v)) ∧
      sizeD < complexity Boolean.interpretation
        (single (hashedObstructionTarget S target H v)) := by
  classical
  obtain ⟨v, hvInj⟩ := exists_injective_seed_of_almostUniversalHash H hEps
  have hB2 : sizeD < complexity (fullInterpretation (k := 2))
      (single (hashedObstructionTarget S target H v)) := by
    by_contra! hle
    obtain ⟨d, hdComp, hdSize⟩ := exists_computes_size_eq_complexity
      (I := fullInterpretation (k := 2)) (f := single (hashedObstructionTarget S target H v))
    obtain ⟨x, hxS, hxne⟩ := hObs (d.comp (H.circuit v))
      ((Circuit.size_comp d (H.circuit v)).trans_le (Nat.add_le_add (H.size_le v) (hdSize ▸ hle)))
    apply hxne
    rw [Circuit.eval_comp, congrFun (hdComp _) 0, single, Bool.eq_iff_iff,
      hashedObstructionTarget_eq_true_iff]
    exact ⟨fun ⟨y, hyS, hyT, heq⟩ => hvInj hyS hxS heq ▸ hyT, fun ht => ⟨x, hxS, ht, rfl⟩⟩
  have hDM : sizeD < complexity Boolean.interpretation
      (single (hashedObstructionTarget S target H v)) := by
    obtain ⟨c, hcComp, hcSize⟩ := exists_computes_size_eq_complexity
      (I := Boolean.interpretation) (f := single (hashedObstructionTarget S target H v))
    obtain ⟨d, hdEq, hdSize⟩ := exists_b2Circuit_of_deMorgan c
    have hdB2 := complexity_le_of_computes (I := fullInterpretation (k := 2)) d
      (fun x => (congrFun hdEq x).trans (hcComp x))
    omega
  exact ⟨v, hB2, hDM⟩

/-- **Gap-MCSP magnification bridge:** if no `ProbabilisticB2Circuit` of size `sizeH + sizeD`
separates `GapMCSP[s₁, s₂]` at truth-table length `2 ^ m` with one-sided error `≤ 2 ^ B * ε`
(say, by failing on an exact separator `F`), then some hashed slice `hashedImage F H v` has De
Morgan circuit complexity strictly greater than `sizeD`. -/
theorem gapMCSP_hashedImage_hard_of_probabilisticB2_hard {s₂ : ℕ → ℕ} {m k sizeH sizeD : ℕ}
    {ε : ℝ≥0} (H : AlmostUniversalHashB2 (2 ^ m) k sizeH ε)
    (F : BitString (2 ^ m) → Bool)
    (hNo : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.noSet s₂ → F T = false)
    (hHard : ∀ P : ProbabilisticB2Circuit (2 ^ m) (sizeH + sizeD),
      ¬ ComputesWithOneSidedError P F
        (((2 ^ computableFunctionsLogBound m (s₂ m) : ℕ) : ℝ) * (ε : ℝ))) :
    ∃ v : H.seed, sizeD < complexity Boolean.interpretation (single (hashedImage F H v)) :=
  exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H
    (card_accepting_le_of_rejects_noSet hNo) hHard

/-- **`mcspSquare` magnification bridge:** if `mcspSquare m` has no `ProbabilisticB2Circuit` of
size `sizeH + sizeD` with one-sided error `≤ 2 ^ descriptionBitBound m * ε`, then some hashed
slice `hashedImage (mcspSquare m) H v` has De Morgan circuit complexity `> sizeD`. -/
theorem mcspSquare_hashedImage_hard_of_probabilisticB2_hard {m k sizeH sizeD : ℕ} {ε : ℝ≥0}
    (H : AlmostUniversalHashB2 (2 ^ m) k sizeH ε)
    (hHard : ∀ P : ProbabilisticB2Circuit (2 ^ m) (sizeH + sizeD),
      ¬ ComputesWithOneSidedError P (mcspSquare m)
        (((2 ^ descriptionBitBound m : ℕ) : ℝ) * (ε : ℝ))) :
    ∃ v : H.seed,
      sizeD < complexity Boolean.interpretation (single (hashedImage (mcspSquare m) H v)) :=
  exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H
    (card_accepting_mcspSquare_le m) hHard

end SharpMagnification

end Cslib.MCSP.SharpMagnification
