/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.ParityCells
public import CslibFrontier.Computability.Complexity.Classes.PP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.EncLen

/-!
# The tally language of cells is in `⊕P^{PP^A}`

For every oracle `A`, the tally language `Cslib.Complexity.xorMajorityLanguage A` of the xor of
majorities of cells lies in `⊕P` relative to a language in `PP^A`
(`Cslib.Complexity.xorMajorityLanguage_mem_parityP_ppOracle`), as in [Fortnow2026Oracle,
Problem 5.5]:

* the language `Cslib.Complexity.blockLanguage A` of the words `u` followed by `|u|` copies of
  `true`, such that at least half of the cells `delimit u ++ v` are in `A`, is in `PP^A`: a
  certificate of the verifier `Cslib.Complexity.blockVerifier A` is read as a word `v` of the length
  of `u`, and it is accepted when it is all `true`, a spare certificate that makes a tie a majority,
  or when the cell is in `A` (`Cslib.Complexity.blockWord_mem_blockLanguage_iff`);
* the number of blocks of a level with a majority is counted by one request per word `u`
  (`Cslib.Complexity.nextVerifier`), whose parity is the xor of the block majorities.

## Main definitions

* `Cslib.Complexity.blockVerifier`, `Cslib.Complexity.blockLanguage`: the `PP^A` language of blocks
  with a majority of cells in `A`.
* `Cslib.Complexity.nextVerifier`: the `⊕P` verifier counting the words with a block majority.

## Main results

* `Cslib.Complexity.blockLanguage_mem_PPWithOracle`: the block language is in `PP^A`.
* `Cslib.Complexity.xorMajorityLanguage_mem_parityP_ppOracle`: the tally language is in `⊕P^{PP^A}`.

## References

* [L. Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder
  For*][Fortnow2026Oracle], Problem 5.5
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Cslib.Encoding Cslib.BitString Finset

attribute [local fun_prop] ComputableInOWithOutput.eq'

/-- The word that asks about a block: `u` framed and followed by `|u|` copies of `true`. -/
def blockWord (u : List Bool) : List Bool := delimit u ++ List.replicate u.length true

open Classical in
/-- **The `PP^A` verifier of a block.** On the word `y = blockWord u` and a certificate `w`, it
reads the first `|u|` bits `v` of `w`, and accepts when `v` is all `true`, or when the cell
`delimit u ++ v` is in `A`. -/
noncomputable def blockVerifier (A : Set (List Bool)) (x : List Bool × List Bool) : Bool :=
  decide (x.2.take (dropDelimited x.1).length = dropDelimited x.1) ||
    decide (delimit (undelimit x.1) ++ x.2.take (dropDelimited x.1).length ∈ A)

open Classical in
/-- The words `y` that the verifier `Cslib.Complexity.blockVerifier A` accepts by majority of its
certificates of length `|y|`. -/
noncomputable def blockLanguage (A : Set (List Bool)) : Set (List Bool) :=
  {y | 2 ^ y.length < 2 * acceptCount (blockVerifier A) y y.length}

private theorem computableInPolyTime_blockQuery :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      delimit (undelimit x.1) ++ x.2.take (dropDelimited x.1).length) (encProd encBits encBits)
      encBits := by
  fun_prop

private theorem computableInPolyTime_blockSpare :
    ComputableInPolyTime (fun pair : (List Bool × List Bool) × Bool =>
      decide (pair.1.2.take (dropDelimited pair.1.1).length = dropDelimited pair.1.1) ||
        pair.2) (encProd (encProd encBits encBits) encBool) encBool := by
  fun_prop

open Classical in
/-- The block verifier is computable in polynomial time relative to `A`: one request, the cell. -/
theorem computableInPolyTimeWithOracle_blockVerifier (A : Set (List Bool)) :
    ComputableInPolyTimeWithOracle A (blockVerifier A) (encProd encBits encBits) encBool :=
  ComputableInPolyTimeWithOracle.map_with
    (f := fun x : List Bool × List Bool => decide (delimit (undelimit x.1) ++
      x.2.take (dropDelimited x.1).length ∈ A))
    (g := fun x b => decide (x.2.take (dropDelimited x.1).length = dropDelimited x.1) || b)
    ((computableInPolyTimeWithOracle_mem A).preprocess computableInPolyTime_blockQuery)
    computableInPolyTime_blockSpare

/-- **The block language is in `PP^A`.** -/
theorem blockLanguage_mem_PPWithOracle (A : Set (List Bool)) :
    blockLanguage A ∈ PPWithOracle A encBits :=
  ⟨Polynomial.X, blockVerifier A, computableInPolyTimeWithOracle_blockVerifier A,
    fun y => by simp [blockLanguage]⟩

theorem length_blockWord (u : List Bool) : (blockWord u).length = 3 * u.length + 1 := by
  enc_len [blockWord]

theorem undelimit_blockWord (u : List Bool) : undelimit (blockWord u) = u :=
  undelimit_delimit_append _ _

theorem dropDelimited_blockWord (u : List Bool) :
    dropDelimited (blockWord u) = List.replicate u.length true :=
  dropDelimited_delimit_append _ _

/-- The spare certificate adds one to the count of the certificates that satisfy a property. -/
private theorem card_filter_spare (N : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    #{v : Fin N → Bool | List.ofFn v = List.replicate N true ∨ P (List.ofFn v)} =
      1 + #{v : Fin N → Bool | v ≠ (fun _ => true) ∧ P (List.ofFn v)} := by
  classical
  have hset : (Finset.univ.filter fun v : Fin N → Bool =>
      List.ofFn v = List.replicate N true ∨ P (List.ofFn v)) =
      insert (fun _ => true) (Finset.univ.filter fun v : Fin N → Bool =>
        v ≠ (fun _ => true) ∧ P (List.ofFn v)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ← List.ofFn_const,
      List.ofFn_inj]
    by_cases hv : v = fun _ => true <;> simp [hv]
  rw [hset, Finset.card_insert_of_notMem (by simp), add_comm]

open Classical in
/-- **A block is in the block language exactly when at least half of its cells are in `A`.** The
spare certificate makes a count of `2 ^ m` cells, half of the `2 ^ (m + 1) - 1` of a block rounded
up, a majority. -/
theorem blockWord_mem_blockLanguage_iff (A : Set (List Bool)) (m : ℕ) (i : Fin (levelSize m)) :
    blockWord (levelWord m i) ∈ blockLanguage A ↔
      2 ^ m ≤ #{j : Fin (levelSize m) | delimit (levelWord m i) ++ levelWord m j ∈ A} := by
  set u := levelWord m i with hu
  have hN : u.length = m + 1 := length_levelWord m i
  have hk : u.length ≤ (blockWord u).length := by rw [length_blockWord]; omega
  have hexp : (blockWord u).length - u.length = 2 * m + 3 := by
    rw [length_blockWord, hN]
    omega
  have hV : ∀ w, blockVerifier A (blockWord u, w) =
      (fun x : Unit × List Bool => decide (x.2 = List.replicate u.length true) ||
        decide (delimit u ++ x.2 ∈ A)) ((), w.take u.length) := fun w => by
    simp [blockVerifier, undelimit_blockWord, dropDelimited_blockWord]
  have hcount : acceptCount (blockVerifier A) (blockWord u) (blockWord u).length =
      2 ^ (2 * m + 3) * (1 + #{j : Fin (levelSize m) | delimit u ++ levelWord m j ∈ A}) := by
    rw [acceptCount_eq_two_pow_mul_of_take (b := ())
      (V := fun x : Unit × List Bool => decide (x.2 = List.replicate u.length true) ||
        decide (delimit u ++ x.2 ∈ A)) hk hV, hexp,
      card_filter_levelWord m (fun w => delimit u ++ w ∈ A), hN]
    congr 1
    rw [← card_filter_spare (m + 1) (fun w => delimit u ++ w ∈ A)]
    simp only [acceptCount, Bool.or_eq_true, decide_eq_true_eq]
  have h2 : 2 ^ (3 * (m + 1) + 1) = 2 ^ (2 * m + 3) * 2 ^ (m + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : 0 < 2 ^ (2 * m + 3) := by positivity
  have hlen : (blockWord u).length = 3 * (m + 1) + 1 := by rw [length_blockWord, hN]
  rw [hlen] at hcount
  simp only [blockLanguage, Set.mem_ofPred_eq, hcount, hlen]
  rw [h2, pow_succ 2 m]
  set c := #{j : Fin (levelSize m) | delimit u ++ levelWord m j ∈ A}
  have h3 : 2 * (2 ^ (2 * m + 3) * (1 + c)) = 2 ^ (2 * m + 3) * (2 * (1 + c)) := by ring
  have h4 : 2 ^ (2 * m + 3) * (2 ^ m * 2) = 2 ^ (2 * m + 3) * (2 * 2 ^ m) := by ring
  rw [h3, h4, Nat.mul_lt_mul_left hpos]
  omega

/-- The query of the `⊕P` verifier: the block of the word `z`, of the length of the instance plus
one. -/
def nextQuery (x : ℕ × List Bool) : List Bool := delimit x.2 ++ List.replicate (x.1 + 1) true

open Classical in
/-- **The `⊕P` verifier.** On the unary instance `m` and a certificate `z`, it asks the oracle
about the block `z`, unless `z` is all `true`, which is not a block of the level. -/
noncomputable def nextVerifier (B : Set (List Bool)) (x : ℕ × List Bool) : Bool :=
  !decide (x.2 = List.replicate (x.1 + 1) true) && decide (nextQuery x ∈ B)

private theorem computableInPolyTime_nextQuery :
    ComputableInPolyTime nextQuery (encProd encUnary encBits) encBits := by
  have hn : ComputableInPolyTime (fun x : ℕ × List Bool => x.1 + 1) (encProd encUnary encBits)
      encUnary := by fun_prop
  have hrep : ComputableInPolyTime (fun x : ℕ × List Bool => List.replicate (x.1 + 1) true)
      (encProd encUnary encBits) encBits := (ComputableInPolyTime.bitsReplicate true).comp hn
  unfold nextQuery
  fun_prop

private theorem computableInPolyTime_nextSpare :
    ComputableInPolyTime (fun pair : (ℕ × List Bool) × Bool =>
      !decide (pair.1.2 = List.replicate (pair.1.1 + 1) true) && pair.2)
      (encProd (encProd encUnary encBits) encBool) encBool := by
  have hn : ComputableInPolyTime (fun pair : (ℕ × List Bool) × Bool => pair.1.1 + 1)
      (encProd (encProd encUnary encBits) encBool) encUnary := by fun_prop
  have hrep : ComputableInPolyTime (fun pair : (ℕ × List Bool) × Bool =>
      List.replicate (pair.1.1 + 1) true)
      (encProd (encProd encUnary encBits) encBool) encBits :=
    (ComputableInPolyTime.bitsReplicate true).comp hn
  fun_prop

open Classical in
/-- The `⊕P` verifier is computable in polynomial time relative to `B`: one request. -/
theorem computableInPolyTimeWithOracle_nextVerifier (B : Set (List Bool)) :
    ComputableInPolyTimeWithOracle B (nextVerifier B) (encProd encUnary encBits) encBool :=
  ComputableInPolyTimeWithOracle.map_with
    (f := fun x : ℕ × List Bool => decide (nextQuery x ∈ B))
    (g := fun x b => !decide (x.2 = List.replicate (x.1 + 1) true) && b)
    ((computableInPolyTimeWithOracle_mem B).preprocess computableInPolyTime_nextQuery)
    computableInPolyTime_nextSpare

open Classical in
/-- **The count of the `⊕P` verifier.** The certificates of length `m + 1` that it accepts are the
words of a block of the level `m` whose block is in `B`. -/
theorem acceptCount_nextVerifier (B : Set (List Bool)) (m : ℕ) :
    acceptCount (nextVerifier B) m (m + 1) =
      #{i : Fin (levelSize m) | blockWord (levelWord m i) ∈ B} := by
  have hiff (z : Fin (m + 1) → Bool) : nextVerifier B (m, List.ofFn z) = true ↔
      (z ≠ fun _ => true) ∧ blockWord (List.ofFn z) ∈ B := by
    have hq : nextQuery (m, List.ofFn z) = blockWord (List.ofFn z) := by
      simp [nextQuery, blockWord]
    simp only [nextVerifier, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, hq, ← List.ofFn_const, List.ofFn_inj, ne_eq]
  rw [card_filter_levelWord m (fun w => blockWord w ∈ B)]
  simp only [acceptCount, hiff]

open Classical in
/-- **The tally language is in `⊕P^{PP^A}`.** For every oracle `A`, some language `B` in `PP^A`
makes the tally language of the xor of majorities of cells a language in `⊕P^B`
[Fortnow2026Oracle, Problem 5.5]. -/
theorem xorMajorityLanguage_mem_parityP_ppOracle (A : Set (List Bool)) :
    ∃ B ∈ PPWithOracle A encBits, xorMajorityLanguage A ∈ ParityPWithOracle B encUnary := by
  refine ⟨blockLanguage A, blockLanguage_mem_PPWithOracle A,
    fun m => acceptCount (nextVerifier (blockLanguage A)) m (m + 1),
    ⟨Polynomial.X + Polynomial.C 1, nextVerifier (blockLanguage A),
      computableInPolyTimeWithOracle_nextVerifier _, fun m => by simp⟩, fun m => ?_⟩
  beta_reduce
  rw [acceptCount_nextVerifier, mem_xorMajorityLanguage_iff]
  simp only [blockWord_mem_blockLanguage_iff]

end Cslib.Complexity
