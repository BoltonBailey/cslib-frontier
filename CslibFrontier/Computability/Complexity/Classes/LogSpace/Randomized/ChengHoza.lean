/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.CoRL
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.HittingSet
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.CoinReplay
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Nisan
import CslibFrontier.Computability.Complexity.Classes.Space.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.InputBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Correctness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.FairCoin.Clocked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Space
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cheng–Hoza hitting-set-to-derandomization bridge (`RL = L`, `coRL = L`, `BPL = L`)

Formalizes Cheng and Hoza's theorem [ChengHoza2020, Theorem 1.3], [ChengHoza2022, Theorem 1.3]
directly on canonical multi-tape probabilistic and deterministic Turing machines
(`Turing.MultiTapePTM`, `Turing.MultiTapeTM`, `Cslib.Complexity.{L, RL, coRL, BPL}`):

* `Cslib.Complexity.HittingSetGenerator`: space-bounded hitting-set generators for standard-order
  read-once branching programs (`Cslib.BranchingPrograms.ReadOnceProgram n (Fin n) Bool`), with
  explicit seed length `seedLen`, accuracy threshold `eps < 1`, and deterministic space-bounded
  computability of both `seedLen` and individual output bits (`HSGBitQuery`).
* `Cslib.Complexity.identityHSG`: concrete unconditional non-vacuity witness (`seedLen = id`,
  `eps = 0`) certifying that `HittingSetGenerator` is satisfiable on native machines.
* `Cslib.Complexity.RL_eq_L_of_hsg` and `Cslib.Complexity.coRL_eq_L_of_hsg`: any hitting-set
  generator with logarithmic seed length (`O(log n)`) implies `RL enc = L enc` and
  `coRL enc = L enc` (reusing canonical `Cslib.Complexity.coRL` from `Randomized.CoRL`) for every
  injective binary encoding `enc`, via one-sided amplification
  (`Cslib.Complexity.mem_RL_iff_error_le`), coin replay
  (`Turing.MultiTapePTM.replayCoins_inSpace_context`), and seed enumeration
  (`Turing.MultiTapeTM.ComputableInSpaceWithOutput.anyWith`).
* `Cslib.Complexity.BPL_eq_L_of_hsg`: full Cheng–Hoza white-box local-consistency derandomization
  on canonical `MultiTapePTM`s. For any `A ∈ BPL enc`, the compact configuration box defines a
  total read-once branching program `compactCoinProgram` whose transitions are `coinSuccID` and
  whose uniform acceptance probability equals the machine's acceptance probability. Enumerating
  the `2 ^ O(log n) = poly(n)` seeds `z` of a logarithmic-seed hitting-set generator `G`, testing
  exact integer local consistency `6 * N * dist(2 * m * δ_{u,v} + c₀ + c₁, 2 * c) ≤ m` across all
  `N²` layered vertex pairs, and comparing `2 * acceptCountEst(z) > m` decides `A` in deterministic
  logarithmic space. Completeness and soundness follow from
  `Cslib.BranchingPrograms.ReadOnceProgram.chengHoza_estimate_of_hittingSet`.

## Main definitions

* `Cslib.Complexity.HSGBitQuery`, `Cslib.Complexity.encHSGBitQuery`: query record and encoding for
  a single hitting-set generator output bit.
* `Cslib.Complexity.HittingSetGenerator`, `Cslib.Complexity.HittingSetGenerator.HasLogSeedLength`:
  space-bounded ROBP hitting-set generators and logarithmic seed length.
* `Cslib.Complexity.identityHSG`: trivial full-seed (`seedLen n = n`, `eps = 0`) witness.

## Main results

* `Cslib.Complexity.HittingSetGenerator.hits_of_le`: hitting extends to arbitrary finite-state
  programs of length and width at most `n`.
* `Cslib.Complexity.RL_eq_L_of_hsg`: logarithmic-seed HSGs for ROBPs imply `RL enc = L enc`.
* `Cslib.Complexity.coRL_eq_L_of_hsg`: logarithmic-seed HSGs for ROBPs imply `coRL enc = L enc`.
* `Cslib.Complexity.BPL_eq_L_of_hsg`: Cheng–Hoza (CCC 2020, Theorem 1.3; ToC 2022, Theorem 1.3) —
  logarithmic-seed HSGs for ROBPs imply `BPL enc = L enc`.

## References

* [K. Cheng, W. M. Hoza, *Hitting Sets Give Two-Sided Derandomization of Small Space*]
  [ChengHoza2020]
* [K. Cheng, W. M. Hoza, *Hitting Sets Give Two-Sided Derandomization of Small Space*]
  [ChengHoza2022]
* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 7.7][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open _root_.Turing.MultiTapeNTM.ConfigurationGraph _root_.Turing.MultiTapePTM.ConfigurationGraph
open Cslib.BranchingPrograms Finset
open scoped BigOperators

/-! ### 1. Space-bounded ROBP hitting-set generators and `identityHSG` -/

/-- Query arguments for evaluating one output bit of a hitting-set generator: scale parameter
`param`, binary-packed seed `seed`, and output bit position `index`. -/
structure HSGBitQuery where
  /-- Length and width scale parameter `n`. -/
  param : ℕ
  /-- Binary-packed seed `z < 2 ^ seedLen param`. -/
  seed : ℕ
  /-- Output bit index `j < param`. -/
  index : ℕ

/-- Framed binary natural encoding of `HSGBitQuery` in declaration order (`param`, `seed`,
`index`). -/
enc_structure encHSGBitQuery : HSGBitQuery logspace where
  param : encNat, seed : encNat, index : encNat

/-- A **space-bounded hitting-set generator for standard-order read-once branching programs**
[ChengHoza2020, Section 2], [ChengHoza2022]:
for each scale `n`, it maps binary seeds `z < 2 ^ seedLen n` to `n`-bit words
`fun j => bit ⟨n, z, j.val⟩` that hit every `ReadOnceProgram n (Fin n) Bool` with acceptance
probability strictly exceeding `eps < 1`. Both `seedLen` (in `O(log n)` space) and individual
output bits (in space linear in the binary query plus `seedLen param`) are deterministically
computable on canonical multi-tape Turing machines. -/
structure HittingSetGenerator where
  /-- Seed length `s(n)` at scale `n`. -/
  seedLen : ℕ → ℕ
  /-- Output bit `bit ⟨n, z, j⟩` at scale `n`, packed seed `z`, and bit index `j`. -/
  bit : HSGBitQuery → Bool
  /-- Hitting accuracy threshold `ε < 1`: every ROBP with acceptance probability `> ε` is hit. -/
  eps : ℝ
  /-- The accuracy threshold is strictly less than `1`. -/
  eps_lt_one : eps < 1
  /-- Deterministic logarithmic-space computability of `seedLen` in its binary input. -/
  seedLen_inSpace :
    ComputableInSpaceWithOutput seedLen encNat encNat fun n => (encNat n).length
  /-- Deterministic space-bounded computability of each output bit. -/
  bit_inSpace :
    ComputableInSpaceWithOutput bit encHSGBitQuery encBool
      fun q => (encHSGBitQuery q).length + seedLen q.param
  /-- Hitting guarantee on length-`n`, width-`n` standard-order read-once branching programs. -/
  hits : ∀ (n : ℕ) (P : ReadOnceProgram n (Fin n) Bool),
    eps < P.acceptProb → ∃ z < 2 ^ seedLen n, P.eval (fun j => bit ⟨n, z, j.val⟩) = true

/-- A hitting-set generator has **logarithmic seed length** `O(log n)` when
`seedLen n ≤ c * (Nat.log2 n + 1)` for a fixed constant `c`. -/
@[expose] def HittingSetGenerator.HasLogSeedLength (G : HittingSetGenerator) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, G.seedLen n ≤ c * (Nat.log2 n + 1)

/-- Hitting extends to any finite-state read-once branching program whose length `L` and width
`|S|` are both at most `n`. -/
theorem HittingSetGenerator.hits_of_le (G : HittingSetGenerator) {L n : ℕ} {S : Type*}
    [Fintype S] (P : ReadOnceProgram L S Bool) (hL : L ≤ n) (hw : Fintype.card S ≤ n)
    (hprob : G.eps < P.acceptProb) :
    ∃ z < 2 ^ G.seedLen n, P.eval (fun j : Fin L => G.bit ⟨n, z, j.val⟩) = true := by
  have hpad : G.eps < (P.pad hL hw).acceptProb := by
    rw [P.acceptProb_pad hL hw]
    exact hprob
  obtain ⟨z, hz, heval⟩ := G.hits n (P.pad hL hw) hpad
  rw [P.eval_pad hL hw] at heval
  exact ⟨z, hz, heval⟩

private theorem packBits_spec : ∀ (n : ℕ) (x : Fin n → Bool),
    let z := ∑ j : Fin n, if x j then 2 ^ j.val else 0
    z < 2 ^ n ∧ ∀ j : Fin n, z.testBit j.val = x j
  | 0, _ => ⟨by simp, fun j => j.elim0⟩
  | n + 1, x => by
    have ih := packBits_spec n (fun j : Fin n => x j.castSucc)
    set z₀ := ∑ j : Fin n, if x j.castSucc then 2 ^ j.val else 0
    have hsum : (∑ j : Fin (n + 1), if x j then 2 ^ j.val else 0) =
        z₀ + if x (Fin.last n) then 2 ^ n else 0 := by
      simpa only [Fin.val_castSucc, Fin.val_last] using
        Fin.sum_univ_castSucc (fun j : Fin (n + 1) => if x j then 2 ^ j.val else 0)
    rw [hsum]
    have hlt : z₀ + (if x (Fin.last n) then 2 ^ n else 0) < 2 ^ (n + 1) := by
      rw [pow_succ']
      split_ifs <;> omega
    refine ⟨hlt, fun j => Fin.lastCases ?_ (fun i => ?_) j⟩
    · cases hx : x (Fin.last n)
      · simpa only [Fin.val_last, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hx] using
          Nat.testBit_lt_two_pow ih.1
      · simp only [Fin.val_last, ↓reduceIte, Nat.add_comm z₀, Nat.testBit_two_pow_add_eq,
          Nat.testBit_lt_two_pow ih.1, Bool.not_false]
    · cases hx : x (Fin.last n)
      · simpa only [Fin.val_castSucc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using ih.2 i
      · simp only [Fin.val_castSucc, ↓reduceIte, Nat.add_comm z₀, Nat.testBit_two_pow_add_gt i.isLt,
          ih.2 i]

/-- **Concrete unconditional witness for `HittingSetGenerator`**: the identity generator
(`seedLen n = n`, `bit ⟨_, z, j⟩ = z.testBit j`, `eps = 0`) enumerating all `2 ^ n` binary strings
of length `n`. Certifies non-vacuity of `HittingSetGenerator` on native Turing machines. -/
def identityHSG : HittingSetGenerator where
  seedLen := id
  bit q := q.seed.testBit q.index
  eps := 0
  eps_lt_one := by norm_num
  seedLen_inSpace := budget_id (.refl _)
  bit_inSpace :=
    (by space :
      ComputableInSpaceWithOutput (fun q : HSGBitQuery => q.seed.testBit q.index) encHSGBitQuery
      encBool fun q => (encHSGBitQuery q).length).mono_le fun _ => Nat.le_add_right _ _
  hits n P hprob := by
    obtain ⟨x, hx⟩ := P.acceptProb_pos_iff.mp hprob
    obtain ⟨hlt, hbit⟩ := packBits_spec n x
    refine ⟨∑ j : Fin n, if x j then 2 ^ j.val else 0, hlt, ?_⟩
    have hfun : (fun j : Fin n => (∑ i : Fin n, if x i then 2 ^ i.val else 0).testBit j.val) = x :=
      funext hbit
    rwa [hfun]

@[simp] theorem identityHSG_seedLen (n : ℕ) : identityHSG.seedLen n = n := by rfl

@[simp] theorem identityHSG_bit (q : HSGBitQuery) :
    identityHSG.bit q = q.seed.testBit q.index := by rfl

@[simp] theorem identityHSG_eps : identityHSG.eps = 0 := by rfl

/-! ### 3. Shared logarithmic-space arithmetic helpers -/

private theorem nat_log2_le_of_le_two_pow {x k : ℕ} (h : x ≤ 2 ^ k) : Nat.log2 x ≤ k := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow Nat.one_lt_two k)

private theorem nat_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

private theorem nat_log2_poly_le (C E n : ℕ) :
    Nat.log2 (C * (n + 2) ^ E + C) ≤ (Nat.size C + 2 * E + 2) * (Nat.log2 n + 1) := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have hC : C ≤ 2 ^ Nat.size C := (Nat.lt_size_self C).le
  have hn : n + 2 ≤ 2 ^ (2 * (Nat.log 2 n + 1)) := by nat_log
  have : Nat.size C + 2 * (Nat.log 2 n + 1) * E + 1 ≤
      (Nat.size C + 2 * E + 2) * (Nat.log 2 n + 1) := by nlinarith
  nat_log

private theorem polyClock_le_mul_pow (d n : ℕ) :
    polyClock d n ≤ 2 ^ (d + 1) * (n + 2) ^ d := by
  unfold polyClock
  have h1 : 2 * (n + 1) ≤ 2 * (n + 2) := by omega
  calc 2 * (2 * (n + 1)) ^ d ≤ 2 * (2 * (n + 2)) ^ d :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 d)
    _ = 2 ^ (d + 1) * (n + 2) ^ d := by rw [mul_pow, pow_succ']; ring

private theorem polyClock_pos (d n : ℕ) : 0 < polyClock d n := by
  unfold polyClock
  have : 0 < (2 * (n + 1)) ^ d := pow_pos (by omega) d
  omega

private theorem hsg_seedLen_poly_le (G : HittingSetGenerator) {cG : ℕ}
    (hG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1))
    {C E s n : ℕ} (hs : s ≤ C * (n + 2) ^ E + C) :
    G.seedLen s ≤ cG * (Nat.size C + 2 * E + 3) * (Nat.log2 n + 1) := by
  have hlog : Nat.log2 s ≤ (Nat.size C + 2 * E + 2) * (Nat.log2 n + 1) :=
    (nat_log2_mono hs).trans (nat_log2_poly_le C E n)
  have h1 := hG s
  nlinarith

private theorem hsg_seedLen_budget (G : HittingSetGenerator) {α : Type} {enc : α ↪ List Bool}
    {S : α → ℕ} {f : α → ℕ} (hf : ComputableInSpaceWithOutput f enc encNat S) :
    ComputableInSpaceWithOutput (fun a => G.seedLen (f a)) enc encNat S :=
  budget_comp_linear G.seedLen_inSpace hf

private theorem hsg_bit_budget (G : HittingSetGenerator) {cG : ℕ}
    (hG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1))
    {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {param seed index : α → ℕ}
    (hparam : ComputableInSpaceWithOutput param enc encNat S)
    (hseed : ComputableInSpaceWithOutput seed enc encNat S)
    (hindex : ComputableInSpaceWithOutput index enc encNat S) :
    ComputableInSpaceWithOutput (fun a => G.bit ⟨param a, seed a, index a⟩) enc encBool S := by
  have hq := encHSGBitQuery_mk_budget hparam hseed hindex
  obtain ⟨cq, hcq⟩ := hq.length_le
  obtain ⟨cp, hcp⟩ := hparam.length_le
  refine budget_comp G.bit_inSpace hq ⟨cq + cG * (cp + 1) + cG, fun a => ?_⟩
  have hlogp : Nat.log2 (param a) ≤ (encNat (param a)).length :=
    length_encNat_eq_size (param a) ▸ nat_log2_le_of_le_two_pow (Nat.lt_size_self (param a)).le
  have := hcq a
  have := hcp a
  have := hG (param a)
  nlinarith

private abbrev chLogBudget {α : Type} (enc : α ↪ List Bool) (a : α) : ℕ :=
  Nat.log2 (enc a).length + 1

private theorem liftLogBudget_pair {ρ α β : Type} {encR : ρ ↪ List Bool}
    {enc : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInSpaceWithOutput f enc encB (chLogBudget enc)) :
    ComputableInSpaceWithOutput (fun p : ρ × α => f p.2) (encProd encR enc) encB
      fun p => (encR p.1).length + chLogBudget enc p.2 :=
  hf.comp_logSpace_context (ComputableInLogSpace.snd encR enc)
    (.of_le fun _ => Nat.le_add_left _ _) fun _ => Nat.le_succ _

private theorem weaken_pair_log {ρ α β : Type} {encR : ρ ↪ List Bool}
    {enc : α ↪ List Bool} {encB : β ↪ List Bool} {f : ρ × α → β}
    (hf : ComputableInSpaceWithOutput f (encProd encR enc) encB
      fun p => ((encR p.1).length + chLogBudget enc p.2) + Nat.log2 (encProd encR enc p).length) :
    ComputableInSpaceWithOutput f (encProd encR enc) encB
      fun p => (encR p.1).length + chLogBudget enc p.2 :=
  hf.weaken ⟨3, fun p => by
    have := log2_length_encProd_le encR enc p
    dsimp only [chLogBudget] at this ⊢; omega⟩

private abbrev chTripleBudget {ρ α : Type} (encR : ρ ↪ List Bool) (enc : α ↪ List Bool)
    (q : ℕ × (ρ × α)) : ℕ :=
  let (i, (r, a)) := q
  2 * (encNat i).length + 2 * (encR r).length + chLogBudget enc a + 4

private theorem chTriple_log_le {ρ α : Type} (encR : ρ ↪ List Bool) (enc : α ↪ List Bool)
    (q : ℕ × (ρ × α)) :
    Nat.log2 (encProd encNat (encProd encR enc) q).length ≤ chTripleBudget encR enc q := by
  rcases q with ⟨i, r, a⟩
  have h1 := log2_length_encProd_le encNat (encProd encR enc) (i, (r, a))
  have h2 := log2_length_encProd_le encR enc (r, a)
  dsimp only [chTripleBudget, chLogBudget] at h1 h2 ⊢; omega

private theorem chTriple_getA {ρ α : Type} (encR : ρ ↪ List Bool) (enc : α ↪ List Bool) :
    ComputableInLogSpace (fun q : ℕ × (ρ × α) => let (_, (_, a)) := q; a)
      (encProd encNat (encProd encR enc)) enc :=
  (ComputableInLogSpace.snd encR enc).comp' (ComputableInLogSpace.snd encNat (encProd encR enc))

private theorem chTriple_lift {ρ α β : Type} {encR : ρ ↪ List Bool} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInSpaceWithOutput f enc encB (chLogBudget enc)) :
    ComputableInSpaceWithOutput (fun q : ℕ × (ρ × α) => let (_, (_, a)) := q; f a)
      (encProd encNat (encProd encR enc)) encB (chTripleBudget encR enc) :=
  (hf.comp_logSpace (chTriple_getA encR enc)).weaken ⟨2, fun q => by
    have := chTriple_log_le encR enc q
    rcases q with ⟨_, _, _⟩; dsimp only [chTripleBudget] at this ⊢; omega⟩

private theorem chTriple_fst {ρ α : Type} (encR : ρ ↪ List Bool) (enc : α ↪ List Bool) :
    ComputableInSpaceWithOutput (fun q : ℕ × (ρ × α) => q.1)
      (encProd encNat (encProd encR enc)) encNat (chTripleBudget encR enc) :=
  ((ComputableInLogSpace.fst encNat (encProd encR enc)).inSpace_context
    (.of_le fun ⟨_, _, _⟩ => Nat.le_add_right _ _)).mono_le fun ⟨i, r, a⟩ => by
      have := log2_length_encProd_le encR enc (r, a)
      dsimp only [chTripleBudget, chLogBudget] at this ⊢; omega

private theorem chTriple_mid {ρ α : Type} (encR : ρ ↪ List Bool) (enc : α ↪ List Bool) :
    ComputableInSpaceWithOutput (fun q : ℕ × (ρ × α) => let (_, (r, _)) := q; r)
      (encProd encNat (encProd encR enc)) encR (chTripleBudget encR enc) :=
  ((budget_id (enc := encR) (.refl _)).comp_logSpace
    ((ComputableInLogSpace.fst encR enc).comp'
      (ComputableInLogSpace.snd encNat (encProd encR enc)))).weaken
    ⟨2, fun q => by
      have := chTriple_log_le encR enc q
      rcases q with ⟨_, _, _⟩; dsimp only [chTripleBudget] at this ⊢; omega⟩

private theorem chTriple_inputBit {ρ α : Type} (encR : ρ ↪ List Bool) (enc : α ↪ List Bool) :
    ComputableInSpaceWithOutput
      (fun p : ℕ × (ℕ × (ρ × α)) => let (pos, (_, (_, a))) := p; (enc a)[pos]?)
      (encProd encNat (encProd encNat (encProd encR enc))) (encOption encBool)
      (fun p => (encNat p.1).length + chTripleBudget encR enc p.2) :=
  (ComputableInSpaceWithOutput.inputBit enc).comp_logSpace_context
    (f := fun p : ℕ × (ℕ × (ρ × α)) => let (pos, (_, (_, a))) := p; (pos, a))
    (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
      ((chTriple_getA encR enc).comp' (ComputableInLogSpace.snd _ _)))
    (.of_le fun ⟨_, _, _, _⟩ => by dsimp only [chTripleBudget, chLogBudget]; omega)
    (chTriple_log_le encR enc)

private theorem inSpace_of_chTripleCtx {ρ α β : Type} {encR : ρ ↪ List Bool}
    {enc : α ↪ List Bool} {encB : β ↪ List Bool} {f : ℕ × (ρ × α) → β}
    (hf : ComputableInSpaceWithOutput f (encProd encNat (encProd encR enc)) encB
      (chTripleBudget encR enc)) :
    ComputableInSpaceWithOutput f (encProd encNat (encProd encR enc)) encB
      fun q => let (i, (r, a)) := q; (encNat i).length + ((encR r).length + chLogBudget enc a) :=
  hf.weaken ⟨4, fun ⟨_, _, _⟩ => by dsimp only [chTripleBudget]; omega⟩

private theorem mem_L_of_hsg_seedSearch (G : HittingSetGenerator) (hlog : G.HasLogSeedLength)
    {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {scale : α → ℕ} {pred : ℕ × α → Bool}
    (hscale : ComputableInSpaceWithOutput scale enc encNat (chLogBudget enc))
    (hpoly : ∃ C E : ℕ, ∀ a, scale a ≤ C * ((enc a).length + 2) ^ E + C)
    (hpred : ComputableInSpaceWithOutput pred (encProd encNat enc) encBool
      fun p => (encNat p.1).length + chLogBudget enc p.2)
    (hiff : ∀ a, a ∈ A ↔ ∃ z < 2 ^ G.seedLen (scale a), pred (z, a) = true) :
    A ∈ L enc := by
  obtain ⟨cG, hcG⟩ := hlog
  obtain ⟨C, E, hSc⟩ := hpoly
  have hnumSeeds : ComputableInSpaceWithOutput (fun a => 2 ^ G.seedLen (scale a)) enc encNat
      (chLogBudget enc) :=
    budget_twoPow (hsg_seedLen_budget G hscale)
      ⟨cG * (Nat.size C + 2 * E + 3), fun a =>
        (hsg_seedLen_poly_le G hcG (hSc a)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  have hdecider := hnumSeeds.anyWith hpred
  refine mem_L_iff_mem_DSPACE.mpr (DSPACE_mono_of_le_mul_add (C := 2)
    (s₁ := fun n => (Nat.log2 n + 1) + Nat.log2 n) (fun n => by omega) ?_)
  convert setOf_mem_DSPACE_of_computableInSpace hdecider
    (s := fun n => (Nat.log2 n + 1) + Nat.log2 n) fun _ => le_rfl using 1
  ext a
  simpa only [Set.mem_ofPred_eq, List.any_eq_true, List.mem_range] using hiff a

/-! ### 4. Direct HSG → `RL = L` and `coRL = L` on canonical `MultiTapePTM` -/

private theorem exists_pos_inv_lt {ε : ℝ} (hε : ε < 1) :
    ∃ K : ℕ, 0 < K ∧ (1 : ℝ) / K < 1 - ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ε))
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  have hpos : 0 < 1 - ε := by linarith
  have hlt : 1 / (1 - ε) < ((n + 1 : ℕ) : ℝ) := by cast_linarith
  rw [div_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ hpos).mp hlt]

private theorem exists_amp_exponent {ε : ℝ} (hε : ε < 1) :
    ∃ r : ℕ, 1 ≤ r ∧ ε < 1 - (1 / 2 : ℝ) ^ r := by
  obtain ⟨K, hK, hK_inv⟩ := exists_pos_inv_lt hε
  refine ⟨K, hK, ?_⟩
  have hinv : (1 / 2 : ℝ) ^ K < (1 : ℝ) / K := by
    rw [one_div, inv_pow, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
    exact_mod_cast Nat.lt_two_pow_self (n := K)
  linarith

private theorem acceptProb_eq_acceptCoins_div {k n : ℕ} {State S : Type}
    (M : MultiTapePTM k Bool State) (w : List Bool) (P : ReadOnceProgram n S Bool)
    (heval : ∀ y : Fin n → Bool, P.eval y = true ↔
      (M.stepCoins (List.ofFn y) (M.toNTM.initCfg w)).Halted ∧
        (M.stepCoins (List.ofFn y) (M.toNTM.initCfg w)).output = [true]) :
    P.acceptProb = (M.acceptCoins w n : ℝ) / 2 ^ n := by
  classical
  unfold ReadOnceProgram.acceptProb ReadOnceProgram.acceptCount MultiTapePTM.acceptCoins
  exact congrArg (fun c : ℕ => (c : ℝ) / 2 ^ n)
    (congrArg Finset.card (Finset.filter_congr fun y _ => heval y))

/-- **Logarithmic-seed ROBP hitting-set generators imply `RL = L`** [ChengHoza2020]:
if `G` is a space-bounded hitting-set generator for standard-order read-once branching programs
with seed length `O(log n)` and accuracy threshold `ε < 1`, then `RL enc = L enc` for every
injective binary encoding `enc`. -/
theorem RL_eq_L_of_hsg (G : HittingSetGenerator) (hlog : G.HasLogSeedLength)
    {α : Type} (enc : α ↪ List Bool) : RL enc = L enc := by
  refine Set.Subset.antisymm ?_ L_subset_RL
  intro A hA
  obtain ⟨cG, hcG⟩ := hlog
  obtain ⟨r, hr1, hrε⟩ := exists_amp_exponent G.eps_lt_one
  obtain ⟨k, State, hfin, M, c, hM⟩ := (mem_RL_iff_error_le hr1).mp hA
  let _ : Finite State := hfin
  set d := MultiTapeNTM.logSpaceClockExponent k State c
  let T (a : α) : ℕ := polyClock d (enc a).length
  have hT_budget : ComputableInSpaceWithOutput T enc encNat (chLogBudget enc) :=
    polyClock_budget d (inputLength_inSpace enc)
  have hcoin : ComputableInSpaceWithOutput
      (fun q : ℕ × (ℕ × α) => let (j, (z, a)) := q; G.bit ⟨T a, z, j⟩)
      (encProd encNat (encProd encNat enc)) encBool
      fun q => let (j, (z, a)) := q; (encNat j).length + ((encNat z).length + chLogBudget enc a) :=
    inSpace_of_chTripleCtx
      (hsg_bit_budget G hcG (chTriple_lift hT_budget) (chTriple_mid encNat enc)
        (chTriple_fst encNat enc))
  have hrep := M.replayCoins_inSpace_context c (fun a => (hM a).1)
    (liftLogBudget_pair (encR := encNat) hT_budget) hcoin fun _ => Nat.le_succ _
  refine mem_L_of_hsg_seedSearch G ⟨cG, hcG⟩ hT_budget
    ⟨2 ^ (d + 1), d, fun a => (polyClock_le_mul_pow d (enc a).length).trans (Nat.le_add_right _ _)⟩
    hrep fun a => ?_
  simp only [decide_eq_true_eq]
  obtain ⟨hs, t, ht, hacc, hrej⟩ := hM a
  have hpoly := MultiTapeNTM.viewCountBound_log_le_polyClock k State c (enc a).length
  have htime : M.toNTM.RunsInTime (enc a) (T a) :=
    (MultiTapeNTM.runsInTime_of_runsInSpace hs ht).mono hpoly
  constructor
  · intro ha
    obtain ⟨V, hreach, hV, hcard⟩ := M.exists_finset_reachable hs
    have hinit : M.toNTM.initView (enc a) ∈ V := (hreach _).mpr .refl
    have hVle : Fintype.card V ≤ T a := Fintype.card_coe V ▸ hcard.trans hpoly
    have hprob_eq := acceptProb_eq_acceptCoins_div M (enc a) (M.coinProgram hV hinit (T a))
      fun w => M.eval_coinProgram_iff hV hinit w
    have haccT := (M.two_pow_mul_le_iff ht htime (2 ^ r - 1) (2 ^ r)).mp (hacc ha)
    have hprob_ge : 1 - (1 / 2 : ℝ) ^ r ≤ (M.coinProgram hV hinit (T a)).acceptProb := by
      have heq : 1 - (1 / 2 : ℝ) ^ r = ((2 : ℝ) ^ r - 1) / 2 ^ r := by
        rw [sub_div, div_self (by positivity), one_div, inv_pow, one_div]
      rw [hprob_eq, heq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : ((2 ^ r - 1 : ℕ) : ℝ) * 2 ^ (T a) ≤
          2 ^ r * (M.acceptCoins (enc a) (T a) : ℝ) := by exact_mod_cast haccT
      rw [Nat.cast_sub Nat.one_le_two_pow] at hcast
      push_cast at hcast
      linarith
    obtain ⟨z, hz, heval⟩ := G.hits_of_le (M.coinProgram hV hinit (T a)) le_rfl hVle
      (lt_of_lt_of_le hrε hprob_ge)
    exact ⟨z, hz, (M.eval_coinProgram_iff hV hinit _).mp heval⟩
  · rintro ⟨z, _, hhalt, hout⟩
    by_contra ha
    have hzeroT : M.acceptCoins (enc a) (T a) = 0 :=
      Nat.le_zero.mp (by
        simpa using (M.mul_le_two_pow_iff ht htime 0 1).mp (by simp [hrej ha]))
    have hpos : 0 < M.acceptCoins (enc a) (T a) := by
      classical
      exact Finset.card_pos.mpr ⟨fun j : Fin (T a) => G.bit ⟨T a, z, j.val⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhalt, hout⟩⟩
    omega

/-- **Logarithmic-seed ROBP hitting-set generators imply `coRL = L`** [ChengHoza2020]. -/
theorem coRL_eq_L_of_hsg (G : HittingSetGenerator) (hlog : G.HasLogSeedLength)
    {α : Type} (enc : α ↪ List Bool) : coRL enc = L enc := by
  ext A
  rw [mem_coRL_iff_compl_mem_RL, RL_eq_L_of_hsg G hlog enc]
  exact ⟨fun h => compl_compl A ▸ compl_mem_L h, compl_mem_L⟩

/-! ### 5. Compact-box read-once branching program of a fair-coin logspace machine -/

section CompactCoinProgram

variable {k : ℕ} {State : Type} [Fintype State]

/-- Total read-once branching program on the compact configuration box: every ID steps
deterministically via `coinSuccID` and accepts when `bad` holds. -/
private noncomputable def compactCoinProgram (M : MultiTapePTM k Bool State) (B : ℕ) (hB : 0 < B)
    (w : List Bool) (start : Fin (vertexBound (k := k) B)) (n : ℕ) :
    ReadOnceProgram n (Fin (vertexBound (k := k) B)) Bool where
  start := start
  step _ q bit :=
    ⟨coinSuccID M B w.length q.val w[queryIndex (k := k) B q.val]? bit,
      coinSuccID_lt M hB w.length q.val _ bit⟩
  accept q := bad (k := k) (State := State) B w.length q.val

private theorem radix_pos_of_radixExponent (c n : ℕ) :
    0 < radix (radixExponent State c) n :=
  pow_pos (by omega) _

private theorem vertexBound_pos_of_pos {B : ℕ} (hB : 0 < B) :
    0 < vertexBound (k := k) B :=
  pow_pos hB _

private theorem queryIndex_lt {B : ℕ} (hB : 0 < B) (u : ℕ) :
    queryIndex (k := k) B u < B := by
  unfold queryIndex readRegisters Cslib.Radix.component
  rw [Cslib.Radix.digit_eq_div_pow_mod]
  exact (Nat.sub_le _ 1).trans_lt (Nat.mod_lt _ hB)

private theorem eval_compactCoinProgram_iff (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (n : ℕ)
    (y : Fin n → Bool) :
    let B := radix (radixExponent State c) w.length
    have hB : 0 < B := radix_pos_of_radixExponent (State := State) c w.length
    let start : Fin (vertexBound (k := k) B) :=
      ⟨startID M.toNTM B, by
        rw [← vertexID_init M.toNTM B w]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
    (compactCoinProgram M B hB w start n).eval y = true ↔
      (M.stepCoins (List.ofFn y) (M.toNTM.initCfg w)).Halted ∧
        (M.stepCoins (List.ofFn y) (M.toNTM.initCfg w)).output = [true] := by
  intro B hB start
  let viewAt (t : ℕ) : FiniteCfg k Bool State :=
    ((List.ofFn y).take t).foldl M.viewCoinStep (M.toNTM.initView w)
  have hreach (t : ℕ) :
      Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) (viewAt t) :=
    M.reflTransGen_viewStep_toNTM_iff.mpr ⟨_, rfl⟩
  have hfit (t : ℕ) : Fits B (registers (viewAt t)) :=
    fits_of_runsInSpace c hs (hreach t)
  have hin (t : ℕ) : (viewAt t).input = w := input_of_reachable (hreach t)
  have hpref : ∀ t ≤ n,
      (compactCoinProgram M B hB w start n).prefixState t y =
        ⟨vertexID B (viewAt t), vertexID_lt (hfit t)⟩ := by
    intro t ht
    induction t with
    | zero =>
      exact Fin.ext (by simp [compactCoinProgram, start, viewAt, vertexID_init])
    | succ t ih =>
      have htn : t < n := Nat.lt_of_succ_le ht
      rw [ReadOnceProgram.prefixState_succ, dite_eq_left htn, ih htn.le]
      have hview : viewAt (t + 1) = M.viewCoinStep (viewAt t) (y ⟨t, htn⟩) := by
        simp [viewAt, List.take_add_one, htn]
      have hsucc := coinSuccID_vertexID M (y ⟨t, htn⟩) (hfit t) (hview ▸ hfit (t + 1))
      rw [hin t] at hsucc
      exact Fin.ext (hsucc.trans (congrArg (vertexID B) hview.symm))
  have hfin := ReadOnceProgram.prefixState_length _ y ▸ hpref n le_rfl
  rw [ReadOnceProgram.eval, hfin]
  have hbad := hin n ▸ bad_vertexID (k := k) (hfit n)
  have hview_n : viewAt n = (List.ofFn y).foldl M.viewCoinStep (M.toNTM.initView w) := by
    simp [viewAt, List.take_of_length_le]
  dsimp only [compactCoinProgram]
  rw [hbad, hview_n, M.stepCoins_accepts_iff_foldl_viewCoinStep w (List.ofFn y)]

private theorem acceptProb_compactCoinProgram (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (n : ℕ) :
    let B := radix (radixExponent State c) w.length
    have hB : 0 < B := radix_pos_of_radixExponent (State := State) c w.length
    let start : Fin (vertexBound (k := k) B) :=
      ⟨startID M.toNTM B, by
        rw [← vertexID_init M.toNTM B w]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
    (compactCoinProgram M B hB w start n).acceptProb =
      (M.acceptCoins w n : ℝ) / 2 ^ n :=
  acceptProb_eq_acceptCoins_div M w _ fun y => eval_compactCoinProgram_iff M c hs n y

end CompactCoinProgram

/-! ### 6. Full Cheng–Hoza (CCC 2020 / ToC 2022, Theorem 1.3): HSG → `BPL = L` -/

/-- Packed query `(seed, u, v)` for counting empirical walks from layered vertex `u` to `v`. -/
private structure CHSeedPair where
  /-- Packed seed `z < 2 ^ G.seedLen scale`. -/
  seed : ℕ
  /-- Row-major layered source vertex `u = i * w + q`. -/
  u : ℕ
  /-- Row-major layered target vertex `v = j * w + t`. -/
  v : ℕ

/-- Framed binary natural encoding of `CHSeedPair`. -/
private enc_structure encCHSeedPair : CHSeedPair logspace where
  seed : encNat, u : encNat, v : encNat

/-- Registers for replaying `j - i` steps of `coinSuccID` on a single empirical walk sample. -/
private structure CHWalkRegs where
  /-- Number of steps `j - i` to replay. -/
  bound : ℕ
  /-- Input word length `|enc a|`. -/
  len : ℕ
  /-- Compact configuration radix `B`. -/
  radix : ℕ
  /-- Generator scale parameter `P_scale`. -/
  scale : ℕ
  /-- Packed seed `z`. -/
  seed : ℕ
  /-- Starting bit index in the generator output for layer `i`. -/
  baseBit : ℕ
  /-- Current step counter `0 ≤ stepIdx ≤ bound`. -/
  stepIdx : ℕ
  /-- Current compact vertex ID `< vertexBound B`. -/
  curID : ℕ
  /-- Input position queried by `curID`. -/
  query : ℕ

/-- Framed binary natural encoding of `CHWalkRegs`. -/
private enc_structure encCHWalkRegs : CHWalkRegs logspace where
  bound : encNat, len : encNat, radix : encNat, scale : encNat, seed : encNat,
  baseBit : encNat, stepIdx : encNat, curID : encNat, query : encNat

section ChengHozaBPL

variable {k : ℕ} {State : Type} [Fintype State]

/-- Row-major bijection `LayeredVertex T (Fin w) ≃ Fin ((T + 1) * w)`. -/
private def rowMajorEquiv (T w : ℕ) (hw : 0 < w) :
    LayeredVertex T (Fin w) ≃ Fin ((T + 1) * w) where
  toFun p := ⟨p.1.val * w + p.2.val, by
    have h1 : p.1.val + 1 ≤ T + 1 := p.1.isLt
    have h2 : p.2.val < w := p.2.isLt
    nlinarith⟩
  invFun idx :=
    (⟨idx.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm (T + 1) w ▸ idx.isLt)⟩,
     ⟨idx.val % w, Nat.mod_lt _ hw⟩)
  left_inv p := by
    rcases p with ⟨i, q⟩
    have hdiv : (i.val * w + q.val) / w = i.val := by
      rw [Nat.mul_comm i.val w, Nat.mul_add_div hw, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
    have hmod : (i.val * w + q.val) % w = q.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.isLt]
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  right_inv idx := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx.val w

/-- Row-major bijection matching `Fintype.card (Fin w)` in the codomain type. -/
private def rowMajorCardEquiv (T w : ℕ) (hw : 0 < w) :
    LayeredVertex T (Fin w) ≃ Fin ((T + 1) * Fintype.card (Fin w)) :=
  (rowMajorEquiv T w hw).trans
    (Fin.castOrderIso (by rw [Fintype.card_fin])).toEquiv

private theorem rowMajorCardEquiv_val (T w : ℕ) (hw : 0 < w)
    (p : LayeredVertex T (Fin w)) :
    (rowMajorCardEquiv T w hw p).val = p.1.val * w + p.2.val := rfl

private theorem rowMajorCardEquiv_symm_fst (T w : ℕ) (hw : 0 < w)
    (u : Fin ((T + 1) * Fintype.card (Fin w))) :
    ((rowMajorCardEquiv T w hw).symm u).1.val = u.val / w := rfl

private theorem rowMajorCardEquiv_symm_snd (T w : ℕ) (hw : 0 < w)
    (u : Fin ((T + 1) * Fintype.card (Fin w))) :
    ((rowMajorCardEquiv T w hw).symm u).2.val = u.val % w := rfl

private abbrev chT (d len : ℕ) : ℕ := polyClock d len
private abbrev chB (D len : ℕ) : ℕ := radix D len
private abbrev chW (k D len : ℕ) : ℕ := vertexBound (k := k) (chB D len)
private abbrev chN (k d D len : ℕ) : ℕ := (chT d len + 1) * chW k D len
private abbrev chM (k d D K len : ℕ) : ℕ := 144 * K * chN k d D len ^ 4 + 1
private abbrev chScale (k d D K len : ℕ) : ℕ :=
  chN k d D len * chN k d D len * chM k d D K len * chT d len +
    ((chM k d D K len + 1) * chW k D len + 1)

private theorem chScale_poly_bound (k d D K : ℕ) :
    ∃ C E : ℕ, ∀ len : ℕ, chScale k d D K len ≤ C * (len + 2) ^ E + C := by
  let R := Fintype.card (Register k)
  let e := d + D * R
  let cT := 2 ^ (d + 1) + 1
  let cM := 144 * K * cT ^ 4 + 1
  refine ⟨cT ^ 3 * cM + cM + 2, 7 * e, fun len => ?_⟩
  set b := len + 2
  have hb : 1 ≤ b := by omega
  have hT : chT d len + 1 ≤ cT * b ^ d := by
    have := polyClock_le_mul_pow d len
    have := Nat.one_le_pow d b hb
    dsimp only [chT, cT, b] at *
    nlinarith
  have hW : chW k D len = b ^ (D * R) := vertexBound_eq_pow (k := k) D len
  have hN : chN k d D len ≤ cT * b ^ e := by
    calc chN k d D len = (chT d len + 1) * b ^ (D * R) := by rw [chN, hW]
      _ ≤ (cT * b ^ d) * b ^ (D * R) := Nat.mul_le_mul_right _ hT
      _ = cT * b ^ e := by rw [mul_assoc, ← pow_add]
  have hM : chM k d D K len ≤ cM * b ^ (4 * e) := by
    have hN4 : chN k d D len ^ 4 ≤ cT ^ 4 * b ^ (4 * e) := by
      calc chN k d D len ^ 4 ≤ (cT * b ^ e) ^ 4 := Nat.pow_le_pow_left hN 4
        _ = cT ^ 4 * b ^ (4 * e) := by rw [mul_pow, ← pow_mul, mul_comm e 4]
    have := Nat.one_le_pow (4 * e) b hb
    dsimp only [chM, cM]
    nlinarith
  have hT1 : chT d len ≤ cT * b ^ e :=
    (Nat.le_succ _).trans (hT.trans (Nat.mul_le_mul_left cT (Nat.pow_le_pow_right hb (by omega))))
  have hterm1 : chN k d D len * chN k d D len * chM k d D K len * chT d len ≤
      cT ^ 3 * cM * b ^ (7 * e) := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hN hN) hM) hT1
    have hpow : b ^ e * b ^ e * b ^ (4 * e) * b ^ e = b ^ (7 * e) := by
      rw [← pow_add, ← pow_add, ← pow_add, show e + e + 4 * e + e = 7 * e by omega]
    calc _ ≤ cT ^ 3 * cM * (b ^ e * b ^ e * b ^ (4 * e) * b ^ e) := by linarith
      _ = cT ^ 3 * cM * b ^ (7 * e) := by rw [hpow]
  have hterm2 : (chM k d D K len + 1) * chW k D len + 1 ≤ (cM + 2) * b ^ (7 * e) := by
    have h1 := Nat.one_le_pow (4 * e) b hb
    have h2 := Nat.one_le_pow (7 * e) b hb
    have hM1 : chM k d D K len + 1 ≤ (cM + 1) * b ^ (4 * e) := by nlinarith
    have hmul := Nat.mul_le_mul hM1 hW.le
    have hpow : b ^ (4 * e) * b ^ (D * R) ≤ b ^ (7 * e) :=
      (pow_add b (4 * e) (D * R)).symm.trans_le (Nat.pow_le_pow_right hb (by omega))
    nlinarith
  have hsplit : (cT ^ 3 * cM + cM + 2) * b ^ (7 * e) =
      cT ^ 3 * cM * b ^ (7 * e) + (cM + 2) * b ^ (7 * e) := by ring
  dsimp only [chScale]
  omega

/-- One step of the single-walk replay loop. -/
private noncomputable def chWalkStep (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {β : Type} (w : β → List Bool) (q : CHWalkRegs × β) : Option CHWalkRegs :=
  let r := q.1
  if r.stepIdx < r.bound then
    let bit := G.bit ⟨r.scale, r.seed, r.baseBit + r.stepIdx⟩
    let nextID := coinSuccID M r.radix r.len r.curID (w q.2)[r.query]? bit
    some ⟨r.bound, r.len, r.radix, r.scale, r.seed, r.baseBit, r.stepIdx + 1, nextID,
      queryIndex (k := k) r.radix nextID⟩
  else none

private theorem chWalkStep_inSpace (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {cG : ℕ} (hcG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1))
    {β : Type} {encB : β ↪ List Bool} {w : β → List Bool} {S : β → ℕ}
    (hbit : ComputableInSpaceWithOutput (fun q : ℕ × β => (w q.2)[q.1]?) (encProd encNat encB)
      (encOption encBool) fun q => (encNat q.1).length + S q.2)
    (hlog : ∀ b, Nat.log2 (encB b).length ≤ S b) :
    ComputableInSpaceWithOutput (chWalkStep M G w) (encProd encCHWalkRegs encB)
      (encOption encCHWalkRegs)
      fun q => (encCHWalkRegs q.1).length + S q.2 := by
  let Bq (q : CHWalkRegs × β) : ℕ := (encCHWalkRegs q.1).length + S q.2
  have hreg :
    ComputableInSpaceWithOutput (fun q : CHWalkRegs × β => q.1) (encProd encCHWalkRegs encB)
      encCHWalkRegs Bq :=
    ((ComputableInLogSpace.fst encCHWalkRegs encB).inSpace_context
      (.of_le fun _ => Nat.le_add_right _ _)).mono_le fun q => by
        dsimp only [Bq]; linarith [hlog q.2]
  have hsym : ComputableInSpaceWithOutput (fun q : CHWalkRegs × β => (w q.2)[q.1.query]?)
      (encProd encCHWalkRegs encB) (encOption encBool) Bq :=
    hbit.comp_logSpace_context (f := fun q : CHWalkRegs × β => (q.1.query, q.2)) (by fun_prop)
      (.of_le fun q => by
        simp only [encCHWalkRegs_apply, encCHWalkRegsFields, length_encProd]; omega)
      hlog
  have hcoin := hsg_bit_budget G hcG (enc := encProd encCHWalkRegs encB) (S := Bq)
    (param := fun q : CHWalkRegs × β => q.1.scale) (seed := fun q => q.1.seed)
    (index := fun q => q.1.baseBit + q.1.stepIdx) (by space) (by space) (by space)
  have hnext := coinSuccID_budget M (B := fun q : CHWalkRegs × β => q.1.radix)
    (n := fun q => q.1.len) (u := fun q => q.1.curID) (by space) (by space) (by space) hsym hcoin
  have := queryIndex_budget (k := k) (B := fun q : CHWalkRegs × β => q.1.radix) (by space) hnext
  space [chWalkStep]

/-- Pure specification of replaying `steps` coin transitions from vertex ID `startID`. -/
private noncomputable def chWalkID (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (w : List Bool) (B scale seed baseBit startID : ℕ) : ℕ → ℕ
  | 0 => startID
  | t + 1 =>
    let cur := chWalkID M G w B scale seed baseBit startID t
    coinSuccID M B w.length cur w[queryIndex (k := k) B cur]? (G.bit ⟨scale, seed, baseBit + t⟩)

private theorem chWalkID_lt (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (w : List Bool) {B : ℕ} (hB : 0 < B) (scale seed baseBit startID : ℕ)
    (hstart : startID < vertexBound (k := k) B) (t : ℕ) :
    chWalkID M G w B scale seed baseBit startID t < vertexBound (k := k) B := by
  cases t with
  | zero => exact hstart
  | succ t => exact coinSuccID_lt M hB w.length _ _ _

private theorem chWalkID_eq_runBetween (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (w : List Bool) {B : ℕ} (hB : 0 < B) (start : Fin (vertexBound (k := k) B))
    (T scale seed baseBit : ℕ) (i j : Fin (T + 1)) (q : Fin (vertexBound (k := k) B))
    (hij : i.val ≤ j.val) (y : Fin T → Bool)
    (hy : ∀ (t : ℕ) (ht : i.val + t < j.val),
      G.bit ⟨scale, seed, baseBit + t⟩ = y ⟨i.val + t, by have := j.isLt; omega⟩) :
    chWalkID M G w B scale seed baseBit q.val (j.val - i.val) =
      ((compactCoinProgram M B hB w start T).runBetween i j q y).val := by
  suffices hgen : ∀ d (hd : i.val + d ≤ j.val),
      chWalkID M G w B scale seed baseBit q.val d =
        ((compactCoinProgram M B hB w start T).runBetween i
          ⟨i.val + d, hd.trans_lt j.isLt⟩ q y).val by
    simpa only [Nat.add_sub_cancel' hij, Fin.eta] using
      hgen (j.val - i.val) (Nat.add_sub_cancel' hij).le
  intro d hd
  induction d with
  | zero => simp [chWalkID, ReadOnceProgram.runBetween_self]
  | succ d ih =>
    have hltT : i.val + d < T := Nat.lt_of_succ_le (hd.trans (Nat.lt_succ_iff.mp j.isLt))
    rw [chWalkID, ih (by omega), hy d (by omega)]
    unfold ReadOnceProgram.runBetween
    rw [show i.val + (d + 1) - i.val = d + 1 by omega, show i.val + d - i.val = d by omega,
      Fin.foldl_succ_last]
    simp only [Fin.val_last, Fin.val_castSucc, dite_eq_left hltT, compactCoinProgram]

private theorem abs_nat_sub_eq_dist (a b : ℕ) : |(a : ℝ) - (b : ℝ)| = (Nat.dist a b : ℝ) := by
  unfold Nat.dist
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, abs_of_nonpos (by cast_linarith)]
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg (by cast_linarith)]

private theorem ch_lc_entry_iff {N m d c c0 c1 : ℕ} (hN : 0 < N) (hm : 0 < m) :
    6 * N * Nat.dist (2 * m * d + c0 + c1) (2 * c) ≤ m ↔
      |(d : ℝ) - (c : ℝ) / m + ((c0 : ℝ) / m + (c1 : ℝ) / m) / 2| ≤ 1 / (12 * (N : ℝ)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hval : (d : ℝ) - (c : ℝ) / m + ((c0 : ℝ) / m + (c1 : ℝ) / m) / 2 =
      (((2 * m * d + c0 + c1 : ℕ) : ℝ) - ((2 * c : ℕ) : ℝ)) / (2 * (m : ℝ)) := by
    push_cast
    field_simp [hm'.ne']
    ring
  rw [hval, abs_div, abs_nat_sub_eq_dist, abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> cast_linarith

/-- Pure single-walk predicate for sample `r` of seed-pair `sp` on instance `a`. -/
private noncomputable def chWalkTarget (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (d D K : ℕ) {α : Type} (enc : α ↪ List Bool) (p : ℕ × (CHSeedPair × α)) : Bool :=
  let (r, (sp, a)) := p
  let len := (enc a).length
  let i := sp.u / chW k D len
  let q0 := sp.u % chW k D len
  let j := sp.v / chW k D len
  let t := sp.v % chW k D len
  let baseBit := (((sp.u * chN k d D len + sp.v) * chM k d D K len + r) * chT d len + i)
  if i ≤ j then
    decide (chWalkID M G (enc a) (chB D len) (chScale k d D K len) sp.seed baseBit q0 (j - i) = t)
  else false

/-- Empirical walk count for seed-pair `sp` across `r < chM`. -/
private noncomputable def chEmpCount (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (d D K : ℕ) {α : Type} (enc : α ↪ List Bool) (p : CHSeedPair × α) : ℕ :=
  (List.range (chM k d D K (enc p.2).length)).countP fun r =>
    chWalkTarget M G d D K enc (r, p)

/-- Local-consistency check on flattened pair index `idx < N * N`. -/
private noncomputable def chLocalEntryOK (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (d D K : ℕ) {α : Type} (enc : α ↪ List Bool) (q : ℕ × (ℕ × α)) : Bool :=
  let (idx, (z, a)) := q
  let len := (enc a).length
  let N := chN k d D len
  let w := chW k D len
  let B := chB D len
  let m := chM k d D K len
  let u := idx / N
  let v := idx % N
  let i := u / w
  let st := u % w
  let cCur := chEmpCount M G d D K enc (⟨z, u, v⟩, a)
  let diag := if u = v then 1 else 0
  if i < chT d len then
    let sym := (enc a)[queryIndex (k := k) B st]?
    let q0 := coinSuccID M B len st sym false
    let q1 := coinSuccID M B len st sym true
    let c0 := chEmpCount M G d D K enc (⟨z, (i + 1) * w + q0, v⟩, a)
    let c1 := chEmpCount M G d D K enc (⟨z, (i + 1) * w + q1, v⟩, a)
    let lhs := 2 * m * diag + c0 + c1
    let rhs := 2 * cCur
    decide (6 * N * Nat.dist lhs rhs ≤ m)
  else
    decide (12 * N * Nat.dist (m * diag) cCur ≤ m)

/-- All-pairs local consistency check for seed `z` on instance `a`. -/
private noncomputable def chIsLC (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (d D K : ℕ) {α : Type} (enc : α ↪ List Bool) (p : ℕ × α) : Bool :=
  !((List.range (chN k d D (enc p.2).length * chN k d D (enc p.2).length)).any fun idx =>
    !(chLocalEntryOK M G d D K enc (idx, p)))

/-- Acceptance-count term for final state `t < chW`. -/
private noncomputable def chAccTerm (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (d D K : ℕ) {α : Type} (enc : α ↪ List Bool) (q : ℕ × (ℕ × α)) : ℕ :=
  let (t, (z, a)) := q
  let len := (enc a).length
  if bad (k := k) (State := State) (chB D len) len t then
    chEmpCount M G d D K enc
      (⟨z, startID M.toNTM (chB D len), chT d len * chW k D len + t⟩, a)
  else 0

/-- Empirical acceptance count estimate summed over accepting final states. -/
private noncomputable def chAcceptCountEst (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (d D K : ℕ) {α : Type} (enc : α ↪ List Bool) (p : ℕ × α) : ℕ :=
  ∑ t ∈ Finset.range (chW k D (enc p.2).length), chAccTerm M G d D K enc (t, p)

private theorem chSchedule_budgets {α : Type} (enc : α ↪ List Bool) (k d D K : ℕ) :
    let S_log (a : α) : ℕ := Nat.log2 (enc a).length + 1
    ComputableInSpaceWithOutput (fun a => chT d (enc a).length) enc encNat S_log ∧
    ComputableInSpaceWithOutput (fun a => chB D (enc a).length) enc encNat S_log ∧
    ComputableInSpaceWithOutput (fun a => chW k D (enc a).length) enc encNat S_log ∧
    ComputableInSpaceWithOutput (fun a => chN k d D (enc a).length) enc encNat S_log ∧
    ComputableInSpaceWithOutput (fun a => chM k d D K (enc a).length) enc encNat S_log ∧
    ComputableInSpaceWithOutput (fun a => chScale k d D K (enc a).length) enc encNat S_log := by
  have hlen := inputLength_inSpace enc
  have hT := polyClock_budget d hlen
  have hB := radix_budget D hlen
  have hW := vertexBound_budget (k := k) hB
  have hN : ComputableInSpaceWithOutput (fun a => chN k d D (enc a).length) enc encNat
      fun a => Nat.log2 (enc a).length + 1 := by space [chN]
  have hm : ComputableInSpaceWithOutput (fun a => chM k d D K (enc a).length) enc encNat
      fun a => Nat.log2 (enc a).length + 1 := by space [chM]
  exact ⟨hT, hB, hW, hN, hm, by space [chScale]⟩

private theorem chSchedule_triple_budgets {ρ α : Type} (encR : ρ ↪ List Bool)
    (enc : α ↪ List Bool) (k d D K : ℕ) :
    let encG : ℕ × (ρ × α) ↪ List Bool := encProd encNat (encProd encR enc)
    let SG := chTripleBudget encR enc
    ComputableInSpaceWithOutput (fun q : ℕ × (ρ × α) => let (_, (_, a)) := q; (enc a).length)
      encG encNat SG ∧
    ComputableInSpaceWithOutput (fun q : ℕ × (ρ × α) => let (_, (_, a)) := q; chT d (enc a).length)
      encG encNat SG ∧
    ComputableInSpaceWithOutput (fun q : ℕ × (ρ × α) => let (_, (_, a)) := q; chB D (enc a).length)
      encG encNat SG ∧
    ComputableInSpaceWithOutput
      (fun q : ℕ × (ρ × α) => let (_, (_, a)) := q; chW k D (enc a).length)
      encG encNat SG ∧
    ComputableInSpaceWithOutput
      (fun q : ℕ × (ρ × α) => let (_, (_, a)) := q; chN k d D (enc a).length)
      encG encNat SG ∧
    ComputableInSpaceWithOutput
      (fun q : ℕ × (ρ × α) => let (_, (_, a)) := q; chM k d D K (enc a).length)
      encG encNat SG ∧
    ComputableInSpaceWithOutput
      (fun q : ℕ × (ρ × α) => let (_, (_, a)) := q; chScale k d D K (enc a).length)
      encG encNat SG := by
  obtain ⟨hT, hB, hW, hN, hm, hSc⟩ := chSchedule_budgets enc k d D K
  exact ⟨chTriple_lift (inputLength_inSpace enc), chTriple_lift hT, chTriple_lift hB,
    chTriple_lift hW, chTriple_lift hN, chTriple_lift hm, chTriple_lift hSc⟩

/-- Private structured view of `ℕ × (CHSeedPair × α)` used inside `chWalkTarget_inSpace`,
eliminating repeated `.2.1` / `.2.2` projection chains. -/
private structure CHWalkIn (α : Type) where
  /-- Sample index `r < chM`. -/
  round : ℕ
  /-- Seed and layered endpoint pair `(seed, u, v)`. -/
  seedPair : CHSeedPair
  /-- Input instance `a`. -/
  input : α

/-- Private right-nested `encProd` encoding of `CHWalkIn α`, agreeing bit-for-bit with
`encProd encNat (encProd encCHSeedPair enc)`. -/
private enc_structure encCHWalkIn (α : Type) (enc : α ↪ List Bool) : CHWalkIn α where
  round : encNat,
  seedPair : encCHSeedPair,
  input : enc

private theorem chWalkTarget_inSpace (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {cG : ℕ} (hcG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1)) (c d K : ℕ)
    {α : Type} (enc : α ↪ List Bool) :
    let D := radixExponent State c
    ComputableInSpaceWithOutput (chWalkTarget M G d D K enc)
      (encProd encNat (encProd encCHSeedPair enc)) encBool
      fun p => let (r, (sp, a)) := p;
        (encNat r).length + ((encCHSeedPair sp).length + chLogBudget enc a) := by
  intro D
  apply inSpace_of_chTripleCtx
  let encB : CHWalkIn α ↪ List Bool := encCHWalkIn α enc
  let SB (p : CHWalkIn α) : ℕ := chTripleBudget encCHSeedPair enc (p.round, p.seedPair, p.input)
  obtain ⟨hlen_t, hT_t, hB_t, hW_t, hN_t, hm_t, hScale_t⟩ :=
    chSchedule_triple_budgets encCHSeedPair enc k d D K
  let lift {β : Type} {e : β ↪ List Bool} {f : ℕ × CHSeedPair × α → β}
      (h : ComputableInSpaceWithOutput f (encProd encNat (encProd encCHSeedPair enc)) e
        (chTripleBudget encCHSeedPair enc)) :
      ComputableInSpaceWithOutput (fun p : CHWalkIn α => f (p.round, p.seedPair, p.input))
        encB e SB :=
    h.of_encIn_eq (fun p : CHWalkIn α => (p.round, p.seedPair, p.input)) fun _ => rfl
  have := lift hlen_t
  have := lift hT_t
  have hB_B := lift hB_t
  have hW_B := lift hW_t
  have := lift hN_t
  have := lift hm_t
  have := lift hScale_t
  have := lift (chTriple_fst encCHSeedPair enc)
  have := lift (chTriple_mid encCHSeedPair enc)
  let regsAt (p : CHWalkIn α) (s : ℕ) : CHWalkRegs :=
    let len := (enc p.input).length
    let baseBit := (((p.seedPair.u * chN k d D len + p.seedPair.v) * chM k d D K len + p.round) *
      chT d len + p.seedPair.u / chW k D len)
    let cur := chWalkID M G (enc p.input) (chB D len) (chScale k d D K len) p.seedPair.seed
      baseBit (p.seedPair.u % chW k D len) s
    ⟨p.seedPair.v / chW k D len - p.seedPair.u / chW k D len, len, chB D len,
      chScale k d D K len, p.seedPair.seed, baseBit, s, cur, queryIndex (k := k) (chB D len) cur⟩
  have hinit_B :
      ComputableInSpaceWithOutput (fun p : CHWalkIn α => regsAt p 0) encB encCHWalkRegs SB := by
    have := queryIndex_budget (k := k) hB_B (by space : ComputableInSpaceWithOutput
      (fun p : CHWalkIn α => p.seedPair.u % chW k D (enc p.input).length) encB encNat SB)
    space [regsAt, chWalkID]
  have hlogB (p : CHWalkIn α) : (encB p).length.log2 ≤ SB p :=
    chTriple_log_le encCHSeedPair enc (p.round, p.seedPair, p.input)
  have hstep_B := chWalkStep_inSpace M G hcG (encB := encB) (S := SB)
    (w := fun p : CHWalkIn α => enc p.input)
    ((chTriple_inputBit encCHSeedPair enc).of_encIn_eq (encIn' := encProd encNat encB)
      (fun q : ℕ × CHWalkIn α => (q.1, q.2.round, q.2.seedPair, q.2.input)) fun _ => rfl)
    hlogB
  obtain ⟨cInit, hcInit⟩ := hinit_B.length_le
  obtain ⟨cB, hcB⟩ := hB_B.length_le
  obtain ⟨cW, hcW⟩ := hW_B.length_le
  let Kreg := cInit + cB + cW + 2
  have hT_regs (p : CHWalkIn α) (s : ℕ)
      (hs : s ≤ p.seedPair.v / chW k D (enc p.input).length -
        p.seedPair.u / chW k D (enc p.input).length) :
      (encCHWalkRegs (regsAt p s)).length + SB p ≤ (18 * Kreg + 2) * (SB p + 1) + 20 := by
    have hB_pos : 0 < chB D (enc p.input).length := radix_pos_of_radixExponent (State := State) c _
    have hW_pos : 0 < chW k D (enc p.input).length := vertexBound_pos_of_pos (k := k) hB_pos
    have h0 := hcInit p
    have h1 := hcB p
    have h2 := hcW p
    have hs_len : (encNat s).length ≤ (encNat (regsAt p s).bound).length := length_encNat_mono hs
    have hcur_len : (encNat (regsAt p s).curID).length ≤
        (encNat (chW k D (enc p.input).length)).length :=
      length_encNat_mono (chWalkID_lt M G (enc p.input) hB_pos _ _ _ _ (Nat.mod_lt _ hW_pos) s).le
    have hq_len : (encNat (regsAt p s).query).length ≤
        (encNat (chB D (enc p.input).length)).length :=
      length_encNat_mono (queryIndex_lt hB_pos _).le
    simp only [regsAt, chWalkID, encCHWalkRegs_apply, encCHWalkRegsFields,
      length_encProd] at h0 hcur_len hq_len hs_len ⊢
    dsimp only [Kreg, SB] at *
    nlinarith
  have hcurFin : ComputableInSpaceWithOutput _ encB encNat SB :=
    encCHWalkRegs_curID_budget ((ComputableInSpaceWithOutput.loopWith
      (step := chWalkStep M G fun p : CHWalkIn α => enc p.input)
      (T := fun q => (encCHWalkRegs q.1).length + SB q.2)
      (B := fun p => (18 * Kreg + 2) * (SB p + 1) + 20)
      regsAt
      (fun p => p.seedPair.v / chW k D (enc p.input).length -
        p.seedPair.u / chW k D (enc p.input).length)
      hinit_B hstep_B (fun _ => rfl)
      (fun _ _ hs => by simp only [chWalkStep, regsAt, ite_eq_left hs, chWalkID])
      (fun _ => by simp only [chWalkStep, regsAt, Nat.lt_irrefl, ↓reduceIte])
      hT_regs).weaken ⟨18 * Kreg + 25, fun p => by
        have := hlogB p
        nlinarith⟩)
  have hstruct :
      ComputableInSpaceWithOutput
        (fun p : CHWalkIn α => chWalkTarget M G d D K enc (p.round, p.seedPair, p.input))
        encB encBool SB :=
    (by space : ComputableInSpaceWithOutput (fun p : CHWalkIn α =>
      if p.seedPair.u / chW k D (enc p.input).length ≤
          p.seedPair.v / chW k D (enc p.input).length then
        decide ((regsAt p (p.seedPair.v / chW k D (enc p.input).length -
          p.seedPair.u / chW k D (enc p.input).length)).curID =
          p.seedPair.v % chW k D (enc p.input).length)
      else false) encB encBool SB).of_enc_eq fun ⟨_, _, _⟩ => rfl
  exact hstruct.of_encIn_eq (encIn' := encProd encNat (encProd encCHSeedPair enc))
    (fun q : ℕ × CHSeedPair × α => ⟨q.1, q.2.1, q.2.2⟩) fun _ => rfl

private theorem chEmpCount_inSpace (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {cG : ℕ} (hcG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1)) (c d K : ℕ)
    {α : Type} (enc : α ↪ List Bool) :
    let D := radixExponent State c
    ComputableInSpaceWithOutput (chEmpCount M G d D K enc) (encProd encCHSeedPair enc) encNat
      fun p => (encCHSeedPair p.1).length + chLogBudget enc p.2 := by
  intro D
  obtain ⟨_, _, _, _, hm_S, _⟩ := chSchedule_budgets enc k d D K
  exact weaken_pair_log ((liftLogBudget_pair (encR := encCHSeedPair) hm_S).countWith
    (chWalkTarget_inSpace M G hcG c d K enc))

private theorem chEmpCount_triple_inSpace (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {cG : ℕ} (hcG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1)) (c d K : ℕ)
    {ρ α : Type} {encR : ρ ↪ List Bool} {enc : α ↪ List Bool}
    {sp : ℕ × (ρ × α) → CHSeedPair}
    (hsp : ComputableInSpaceWithOutput sp (encProd encNat (encProd encR enc)) encCHSeedPair
      (chTripleBudget encR enc)) :
    ComputableInSpaceWithOutput
      (fun q => let (_, (_, a)) := q; chEmpCount M G d (radixExponent State c) K enc (sp q, a))
      (encProd encNat (encProd encR enc)) encNat (chTripleBudget encR enc) := by
  have hg := (chEmpCount_inSpace M G hcG c d K enc).comp_logSpace_context
    (f := fun p : CHSeedPair × (ℕ × (ρ × α)) => let (s, (_, (_, a))) := p; (s, a))
    (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
      ((chTriple_getA encR enc).comp' (ComputableInLogSpace.snd _ _)))
    (.of_le fun ⟨_, _, _, _⟩ => by dsimp only [chTripleBudget]; omega)
    (chTriple_log_le encR enc)
  exact (bindWith hsp hg).weaken ⟨3, fun q => by
    have := chTriple_log_le encR enc q; dsimp only; omega⟩

private theorem chEmpCount_eq (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (c d K : ℕ) {α : Type} (enc : α ↪ List Bool) (a : α)
    (hs : M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1))) (z : ℕ)
    (u v : Fin ((chT d (enc a).length + 1) *
      Fintype.card (Fin (chW k (radixExponent State c) (enc a).length)))) :
    let D := radixExponent State c
    let len := (enc a).length
    have hB : 0 < chB D len := radix_pos_of_radixExponent (State := State) c len
    have hW : 0 < chW k D len := vertexBound_pos_of_pos (k := k) hB
    let start : Fin (chW k D len) :=
      ⟨startID M.toNTM (chB D len), by
        rw [← vertexID_init M.toNTM (chB D len) (enc a)]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
    let P := compactCoinProgram M (chB D len) hB (enc a) start (chT d len)
    let eV := rowMajorCardEquiv (chT d len) (chW k D len) hW
    let Nc := (chT d len + 1) * Fintype.card (Fin (chW k D len))
    let gVec : Fin (Nc * Nc * chM k d D K len * chT d len) → Bool :=
      fun idx => G.bit ⟨chScale k d D K len, z, idx.val⟩
    chEmpCount M G d D K enc (⟨z, u.val, v.val⟩, a) =
      P.empiricalWalkCount eV (chM k d D K len) gVec (eV.symm u) (eV.symm v) := by
  intro D len hB hW start P eV Nc gVec
  have hNc : Nc = chN k d D len := by simp only [Nc, Fintype.card_fin, chN]
  unfold chEmpCount ReadOnceProgram.empiricalWalkCount
  rw [List.countP_range_eq_card_filter]
  refine congrArg Finset.card (Finset.filter_congr fun r _ => Bool.eq_iff_iff.mp ?_)
  dsimp only [chWalkTarget, ReadOnceProgram.reaches]
  have hui : (eV.symm u).1.val = u.val / chW k D len := rowMajorCardEquiv_symm_fst _ _ hW u
  have huq : (eV.symm u).2.val = u.val % chW k D len := rowMajorCardEquiv_symm_snd _ _ hW u
  have hvj : (eV.symm v).1.val = v.val / chW k D len := rowMajorCardEquiv_symm_fst _ _ hW v
  have hvt : (eV.symm v).2.val = v.val % chW k D len := rowMajorCardEquiv_symm_snd _ _ hW v
  by_cases hij : u.val / chW k D len ≤ v.val / chW k D len
  · have hij' : (eV.symm u).1 ≤ (eV.symm v).1 := Fin.le_def.mpr (by omega)
    rw [ite_eq_left hij, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have hwalk := chWalkID_eq_runBetween M G (enc a) hB start (chT d len) (chScale k d D K len) z
      (((u.val * chN k d D len + v.val) * chM k d D K len + r.val) * chT d len +
        u.val / chW k D len)
      (eV.symm u).1 (eV.symm v).1 (eV.symm u).2 (by omega)
      (fun j : Fin (chT d len) => gVec (blockIndex Nc (chM k d D K len) (chT d len)
        (eV (eV.symm u)) (eV (eV.symm v)) r j))
      (fun t _ => by
        dsimp only [gVec, blockIndex]
        congr 1
        simp only [Equiv.apply_symm_apply]
        congr 1
        rw [hui]
        simp only [Nc, Fintype.card_fin, chN]
        omega)
    rw [hui, huq, hvj] at hwalk
    dsimp only [len] at hwalk hvt ⊢
    rw [hwalk, Fin.ext_iff]
    simp only [hij', true_and]
    rfl
  · have hij' : ¬ (eV.symm u).1 ≤ (eV.symm v).1 := fun h => by
      have := Fin.le_def.mp h
      omega
    dsimp only [len] at hij
    simp only [ite_eq_right hij, hij', false_and, decide_false]

private theorem chLocalEntry_combine {γ : Type} {encG : γ ↪ List Bool} {SG : γ → ℕ}
    {N m i T u v cCur c0 c1 : γ → ℕ}
    (hN : ComputableInSpaceWithOutput N encG encNat SG)
    (hm : ComputableInSpaceWithOutput m encG encNat SG)
    (hi : ComputableInSpaceWithOutput i encG encNat SG)
    (hT : ComputableInSpaceWithOutput T encG encNat SG)
    (hu : ComputableInSpaceWithOutput u encG encNat SG)
    (hv : ComputableInSpaceWithOutput v encG encNat SG)
    (hcur : ComputableInSpaceWithOutput cCur encG encNat SG)
    (h0 : ComputableInSpaceWithOutput c0 encG encNat SG)
    (h1 : ComputableInSpaceWithOutput c1 encG encNat SG) :
    ComputableInSpaceWithOutput (fun q =>
      let d := if u q = v q then 1 else 0
      if i q < T q then
        decide (6 * N q * Nat.dist (2 * m q * d + c0 q + c1 q) (2 * cCur q) ≤ m q)
      else decide (12 * N q * Nat.dist (m q * d) (cCur q) ≤ m q)) encG encBool SG := by
  space [Nat.dist]

private theorem chIsLC_inSpace (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {cG : ℕ} (hcG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1)) (c d K : ℕ)
    {α : Type} (enc : α ↪ List Bool) :
    let D := radixExponent State c
    ComputableInSpaceWithOutput (chIsLC M G d D K enc) (encProd encNat enc) encBool
      fun p => (encNat p.1).length + chLogBudget enc p.2 := by
  intro D
  obtain ⟨_, _, _, hN_S, _, _⟩ := chSchedule_budgets enc k d D K
  have hlocalEntry : ComputableInSpaceWithOutput (chLocalEntryOK M G d D K enc)
      (encProd encNat (encProd encNat enc)) encBool
      fun q => let (idx, (z, a)) := q;
        (encNat idx).length + ((encNat z).length + chLogBudget enc a) := by
    apply inSpace_of_chTripleCtx
    obtain ⟨hlen_G, hT_G, hB_G, hW_G, hN_G, hm_G, _⟩ :=
      chSchedule_triple_budgets encNat enc k d D K
    have hidx_G := chTriple_fst encNat enc
    have hz_G := chTriple_mid encNat enc
    have hu_G := budget_natDiv hidx_G hN_G
    have hv_G := budget_natMod hidx_G hN_G
    have hi_G := budget_natDiv hu_G hW_G
    have hst_G := budget_natMod hu_G hW_G
    have hsym_G :
      ComputableInSpaceWithOutput _ (encProd encNat (encProd encNat enc)) (encOption encBool)
        (chTripleBudget encNat enc) :=
      (bindWith (queryIndex_budget (k := k) hB_G hst_G)
        (chTriple_inputBit encNat enc)).weaken ⟨3, fun q => by
          have := chTriple_log_le encNat enc q
          dsimp only
          omega⟩
    have hq0_G := coinSuccID_budget M hB_G hlen_G hst_G hsym_G (budget_const false)
    have hq1_G := coinSuccID_budget M hB_G hlen_G hst_G hsym_G (budget_const true)
    have hcCur_G := chEmpCount_triple_inSpace M G hcG c d K (encCHSeedPair_mk_budget hz_G hu_G hv_G)
    have hc0_G := chEmpCount_triple_inSpace M G hcG c d K
      (encCHSeedPair_mk_budget hz_G (budget_natAdd (budget_natMul (budget_natSucc hi_G) hW_G) hq0_G)
        hv_G)
    have hc1_G := chEmpCount_triple_inSpace M G hcG c d K
      (encCHSeedPair_mk_budget hz_G (budget_natAdd (budget_natMul (budget_natSucc hi_G) hW_G) hq1_G)
        hv_G)
    exact (chLocalEntry_combine hN_G hm_G hi_G hT_G hu_G hv_G hcCur_G hc0_G hc1_G).of_enc_eq
      fun ⟨_, _, _⟩ => rfl
  have hnotEntry : ComputableInSpaceWithOutput
      (fun q : ℕ × (ℕ × α) => !(chLocalEntryOK M G d D K enc q))
      (encProd encNat (encProd encNat enc)) encBool
      fun q => let (idx, (z, a)) := q;
        (encNat idx).length + ((encNat z).length + chLogBudget enc a) := by space
  have := (liftLogBudget_pair (encR := encNat) (budget_natMul hN_S hN_S)).anyWith hnotEntry
  exact weaken_pair_log (by space [chIsLC])

private theorem chIsLC_iff (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (c d K : ℕ) {α : Type} (enc : α ↪ List Bool) (a : α)
    (hs : M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1))) (z : ℕ) :
    let D := radixExponent State c
    let len := (enc a).length
    have hB : 0 < chB D len := radix_pos_of_radixExponent (State := State) c len
    have hW : 0 < chW k D len := vertexBound_pos_of_pos (k := k) hB
    let start : Fin (chW k D len) :=
      ⟨startID M.toNTM (chB D len), by
        rw [← vertexID_init M.toNTM (chB D len) (enc a)]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
    let P := compactCoinProgram M (chB D len) hB (enc a) start (chT d len)
    let eV := rowMajorCardEquiv (chT d len) (chW k D len) hW
    let Nc := (chT d len + 1) * Fintype.card (Fin (chW k D len))
    let gVec : Fin (Nc * Nc * chM k d D K len * chT d len) → Bool :=
      fun idx => G.bit ⟨chScale k d D K len, z, idx.val⟩
    letI : Nonempty (LayeredVertex (chT d len) (Fin (chW k D len))) := ⟨(0, start)⟩
    chIsLC M G d D K enc (z, a) = true ↔
      matrixMaxNorm (1 - P.layeredLaplacian * P.empiricalWalkMatrix eV (chM k d D K len) gVec) ≤
        1 / (12 * (chN k d D len : ℝ)) := by
  intro D len hB hW start P eV Nc gVec
  let _ : Nonempty (LayeredVertex (chT d len) (Fin (chW k D len))) := ⟨(0, start)⟩
  have hNc : Nc = chN k d D len := by simp only [Nc, Fintype.card_fin, chN]
  have hN_pos : 0 < chN k d D len := Nat.mul_pos (Nat.succ_pos _) hW
  have hm_pos : 0 < chM k d D K len := Nat.succ_pos _
  have hisLC_all : chIsLC M G d D K enc (z, a) = true ↔
      ∀ idx < chN k d D len * chN k d D len,
        chLocalEntryOK M G d D K enc (idx, (z, a)) = true := by
    simp [chIsLC, len]
  rw [matrixMaxNorm_le_iff, hisLC_all]
  have hentry (u v : Fin Nc) :
      chLocalEntryOK M G d D K enc (u.val * chN k d D len + v.val, (z, a)) = true ↔
        |(1 - P.layeredLaplacian * P.empiricalWalkMatrix eV (chM k d D K len) gVec)
          (eV.symm u) (eV.symm v)| ≤ 1 / (12 * (chN k d D len : ℝ)) := by
    have hv_lt : v.val < chN k d D len := hNc ▸ v.isLt
    have hdivN : (u.val * chN k d D len + v.val) / chN k d D len = u.val := by
      rw [Nat.mul_comm u.val, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hv_lt, Nat.add_zero]
    have hmodN : (u.val * chN k d D len + v.val) % chN k d D len = v.val :=
      Nat.mul_add_mod_of_lt hv_lt
    have hd : (if eV.symm u = eV.symm v then (1 : ℝ) else 0) =
        ((if u.val = v.val then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      simp [Fin.ext_iff]
    have hcCur : P.empiricalWalkMatrix eV (chM k d D K len) gVec (eV.symm u) (eV.symm v) =
        (chEmpCount M G d D K enc (⟨z, u.val, v.val⟩, a) : ℝ) / chM k d D K len := by
      rw [ReadOnceProgram.empiricalWalkMatrix, chEmpCount_eq M G c d K enc a hs z u v]
    have hui : (eV.symm u).1.val = u.val / chW k D len := rowMajorCardEquiv_symm_fst _ _ hW u
    have hust : (eV.symm u).2.val = u.val % chW k D len := rowMajorCardEquiv_symm_snd _ _ hW u
    rw [P.one_sub_layeredLaplacian_mul_apply]
    dsimp only [chLocalEntryOK]
    rw [hdivN, hmodN, hcCur]
    set cCur := chEmpCount M G d D K enc (⟨z, u.val, v.val⟩, a)
    set d0 : ℕ := if u.val = v.val then 1 else 0
    by_cases hi : u.val / chW k D len < chT d len
    · rw [ite_eq_left hi, dite_eq_left (hui ▸ hi), decide_eq_true_eq, hd]
      let qb (b : Bool) := coinSuccID M (chB D len) len (u.val % chW k D len)
        (enc a)[queryIndex (k := k) (chB D len) (u.val % chW k D len)]? b
      have hcb (b : Bool) :
          P.empiricalWalkMatrix eV (chM k d D K len) gVec
            (⟨(eV.symm u).1.val + 1, by omega⟩,
              P.step ⟨(eV.symm u).1.val, hui ▸ hi⟩ (eV.symm u).2 b) (eV.symm v) =
            (chEmpCount M G d D K enc
              (⟨z, (u.val / chW k D len + 1) * chW k D len + qb b, v.val⟩, a) : ℝ) /
              chM k d D K len := by
        have hqb_lt : qb b < chW k D len := coinSuccID_lt M hB _ _ _ b
        have hub_lt : (u.val / chW k D len + 1) * chW k D len + qb b < Nc := by
          refine lt_of_lt_of_eq ?_ hNc.symm
          have : u.val / chW k D len + 2 ≤ chT d len + 1 := by omega
          dsimp only [chN]
          nlinarith
        have hstepb : (⟨(eV.symm u).1.val + 1, by omega⟩,
            P.step ⟨(eV.symm u).1.val, hui ▸ hi⟩ (eV.symm u).2 b) =
            eV.symm ⟨(u.val / chW k D len + 1) * chW k D len + qb b, hub_lt⟩ := by
          apply eV.injective
          apply Fin.ext
          simp only [Equiv.apply_symm_apply, eV, rowMajorCardEquiv_val, hui, hust, P,
            compactCoinProgram, qb, len]
        rw [hstepb, ReadOnceProgram.empiricalWalkMatrix, chEmpCount_eq M G c d K enc a hs z
          ⟨(u.val / chW k D len + 1) * chW k D len + qb b, hub_lt⟩ v]
      rw [hcb false, hcb true]
      exact ch_lc_entry_iff hN_pos hm_pos
    · rw [ite_eq_right hi, dite_eq_right (hui ▸ hi), add_zero, decide_eq_true_eq, hd]
      have h0 := ch_lc_entry_iff (d := d0) (c := cCur) (c0 := 0) (c1 := 0) hN_pos hm_pos
      have hdist : 6 * chN k d D len * Nat.dist (2 * chM k d D K len * d0 + 0 + 0) (2 * cCur) =
          12 * chN k d D len * Nat.dist (chM k d D K len * d0) cCur := by
        rw [Nat.add_zero, mul_assoc 2, Nat.dist_mul_left]
        ring
      rw [hdist] at h0
      simpa only [Nat.cast_zero, zero_div, add_zero] using h0
  constructor
  · intro hall uV vV
    have hidx_lt : (eV uV).val * chN k d D len + (eV vV).val < chN k d D len * chN k d D len := by
      have hu : (eV uV).val + 1 ≤ chN k d D len := hNc ▸ (eV uV).isLt
      have hv : (eV vV).val < chN k d D len := hNc ▸ (eV vV).isLt
      nlinarith
    have h := (hentry (eV uV) (eV vV)).mp (hall _ hidx_lt)
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  · intro hall idx hidx
    let u : Fin Nc := ⟨idx / chN k d D len, hNc.symm ▸ Nat.div_lt_of_lt_mul hidx⟩
    let v : Fin Nc := ⟨idx % chN k d D len, hNc.symm ▸ Nat.mod_lt _ hN_pos⟩
    have heq : u.val * chN k d D len + v.val = idx := Nat.div_add_mod' idx (chN k d D len)
    exact heq ▸ (hentry u v).mpr (hall (eV.symm u) (eV.symm v))

private theorem chAcceptCountEst_inSpace (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {cG : ℕ} (hcG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1)) (c d K : ℕ)
    {α : Type} (enc : α ↪ List Bool) :
    let D := radixExponent State c
    ComputableInSpaceWithOutput (chAcceptCountEst M G d D K enc) (encProd encNat enc) encNat
      fun p => (encNat p.1).length + chLogBudget enc p.2 := by
  intro D
  obtain ⟨_, hB_S, hW_S, _, hm_S, _⟩ := chSchedule_budgets enc k d D K
  have haccTerm : ComputableInSpaceWithOutput (chAccTerm M G d D K enc)
      (encProd encNat (encProd encNat enc)) encNat
      fun q => let (t, (z, a)) := q;
        (encNat t).length + ((encNat z).length + chLogBudget enc a) := by
    apply inSpace_of_chTripleCtx
    obtain ⟨hlen_G, hT_G, hB_G, hW_G, _, _, _⟩ :=
      chSchedule_triple_budgets encNat enc k d D K
    have ht_G := chTriple_fst encNat enc
    have hz_G := chTriple_mid encNat enc
    have hstart_G := chTriple_lift (encR := encNat) (startID_budget M.toNTM hB_S)
    have := bad_budget (k := k) (State := State) hB_G hlen_G ht_G
    have := chEmpCount_triple_inSpace M G hcG c d K
      (encCHSeedPair_mk_budget hz_G hstart_G (budget_natAdd (budget_natMul hT_G hW_G) ht_G))
    space [chAccTerm]
  obtain ⟨cwm, hcwm⟩ := (budget_natMul hW_S hm_S).length_le
  have hsum_le : (fun p : ℕ × α => (encNat (chAcceptCountEst M G d D K enc p)).length) ≼
      fun p : ℕ × α => (encNat p.1).length + chLogBudget enc p.2 := by
    refine ⟨cwm, fun p => ?_⟩
    have hle : chAcceptCountEst M G d D K enc p ≤
        chW k D (enc p.2).length * chM k d D K (enc p.2).length :=
      (Finset.sum_le_sum fun t _ => by
        dsimp only [chAccTerm]
        split_ifs
        · exact List.countP_le_length.trans_eq List.length_range
        · exact Nat.zero_le _).trans_eq (by simp)
    exact (length_encNat_mono hle).trans
      ((hcwm p.2).trans (Nat.mul_le_mul_left cwm (Nat.add_le_add_right (Nat.le_add_left _ _) 1)))
  exact weaken_pair_log ((liftLogBudget_pair (encR := encNat) hW_S).sumWith haccTerm hsum_le)

private theorem chAcceptCountEst_eq (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (c d K : ℕ) {α : Type} (enc : α ↪ List Bool) (a : α)
    (hs : M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1))) (z : ℕ) :
    let D := radixExponent State c
    let len := (enc a).length
    have hB : 0 < chB D len := radix_pos_of_radixExponent (State := State) c len
    have hW : 0 < chW k D len := vertexBound_pos_of_pos (k := k) hB
    let start : Fin (chW k D len) :=
      ⟨startID M.toNTM (chB D len), by
        rw [← vertexID_init M.toNTM (chB D len) (enc a)]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
    let P := compactCoinProgram M (chB D len) hB (enc a) start (chT d len)
    let eV := rowMajorCardEquiv (chT d len) (chW k D len) hW
    let Nc := (chT d len + 1) * Fintype.card (Fin (chW k D len))
    let gVec : Fin (Nc * Nc * chM k d D K len * chT d len) → Bool :=
      fun idx => G.bit ⟨chScale k d D K len, z, idx.val⟩
    (chAcceptCountEst M G d D K enc (z, a) : ℝ) / chM k d D K len =
      P.empiricalAcceptProb eV (chM k d D K len) gVec := by
  intro D len hB hW start P eV Nc gVec
  unfold chAcceptCountEst ReadOnceProgram.empiricalAcceptProb ReadOnceProgram.empiricalWalkMatrix
  rw [Nat.cast_sum, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only [chAccTerm, len]
  rw [show P.accept t = bad (k := k) (State := State) (chB D (enc a).length) (enc a).length t.val
    from rfl]
  by_cases hb : bad (k := k) (State := State) (chB D (enc a).length) (enc a).length t.val = true
  · rw [ite_eq_left hb, ite_eq_left hb]
    have hu : (eV (0, start)).val = startID M.toNTM (chB D (enc a).length) := by
      simp [eV, rowMajorCardEquiv_val, start, len]
    have hv : (eV (Fin.last (chT d len), t)).val =
        chT d (enc a).length * chW k D (enc a).length + t.val := by
      simp [eV, rowMajorCardEquiv_val, len]
    have hcnt := chEmpCount_eq M G c d K enc a hs z (eV (0, start)) (eV (Fin.last (chT d len), t))
    dsimp only [eV, len] at hcnt hu hv ⊢
    rw [hu, hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hcnt
    exact congrArg (fun n : ℕ => (n : ℝ) / chM k d D K (enc a).length) hcnt
  · rw [ite_eq_right hb, ite_eq_right hb, Nat.cast_zero, zero_div]

private theorem chM_chebyshev_lt {N K : ℕ} {ε : ℝ} (hN : 0 < N) (hK : 0 < K)
    (hK_inv : (1 : ℝ) / K < 1 - ε) :
    let m : ℕ := 144 * K * N ^ 4 + 1
    let γ : ℝ := (1 / 12 : ℝ) / (2 * N)
    (N : ℝ) ^ 2 / (4 * (m : ℝ) * γ ^ 2) < 1 - ε := by
  intro m γ
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hsimp : (N : ℝ) ^ 2 / (4 * (m : ℝ) * γ ^ 2) = 144 * (N : ℝ) ^ 4 / (m : ℝ) := by
    dsimp only [γ]
    field_simp [hN'.ne', hm'.ne']
    ring
  rw [hsimp]
  refine lt_trans ?_ hK_inv
  rw [div_lt_div_iff₀ hm' (Nat.cast_pos.mpr hK), one_mul]
  exact_mod_cast (by rw [mul_right_comm]; exact Nat.lt_succ_self _ : 144 * N ^ 4 * K < m)

/-- **Cheng–Hoza (CCC 2020, Theorem 1.3; ToC 2022, Theorem 1.3)**:
if there exists a space-bounded hitting-set generator `G` for standard-order read-once branching
programs with logarithmic seed length `O(log n)` and accuracy threshold `ε < 1`, then
`BPL enc = L enc` for every injective binary encoding `enc`. -/
theorem BPL_eq_L_of_hsg (G : HittingSetGenerator) (hlog : G.HasLogSeedLength)
    {α : Type} (enc : α ↪ List Bool) : BPL enc = L enc := by
  refine Set.Subset.antisymm ?_ L_subset_BPL
  intro A hA
  obtain ⟨cG, hcG⟩ := hlog
  obtain ⟨k, State, hfin, M, c, d, hlogM, hacc⟩ := exists_polyClock_of_mem_BPL hA
  let _ : Finite State := hfin
  let _ : Fintype State := Fintype.ofFinite State
  set D := radixExponent State c
  obtain ⟨K, hK_pos, hK_inv⟩ := exists_pos_inv_lt G.eps_lt_one
  obtain ⟨_, _, _, _, hm_S, hScale_S⟩ := chSchedule_budgets enc k d D K
  obtain ⟨C_sc, E_sc, hSc_poly⟩ := chScale_poly_bound k d D K
  have := liftLogBudget_pair (encR := encNat) hm_S
  have := chAcceptCountEst_inSpace M G hcG c d K enc
  have := chIsLC_inSpace M G hcG c d K enc
  have hseedGood : ComputableInSpaceWithOutput
      (fun p : ℕ × α =>
        chIsLC M G d D K enc p &&
          decide (chM k d D K (enc p.2).length < 2 * chAcceptCountEst M G d D K enc p))
      (encProd encNat enc) encBool fun p => (encNat p.1).length + chLogBudget enc p.2 := by space
  refine mem_L_of_hsg_seedSearch G ⟨cG, hcG⟩ hScale_S
    ⟨C_sc, E_sc, fun a => hSc_poly (enc a).length⟩ hseedGood fun a => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  let len := (enc a).length
  have hB : 0 < chB D len := radix_pos_of_radixExponent (State := State) c len
  have hW : 0 < chW k D len := vertexBound_pos_of_pos (k := k) hB
  have hT : 0 < chT d len := polyClock_pos d len
  have hN : 0 < chN k d D len := Nat.mul_pos (Nat.succ_pos _) hW
  have hm : 0 < chM k d D K len := Nat.succ_pos _
  let start : Fin (chW k D len) :=
    ⟨startID M.toNTM (chB D len), by
      rw [← vertexID_init M.toNTM (chB D len) (enc a)]
      exact vertexID_lt (fits_of_runsInSpace c (hlogM.runsInSpace a) .refl)⟩
  let P := compactCoinProgram M (chB D len) hB (enc a) start (chT d len)
  let eV := rowMajorCardEquiv (chT d len) (chW k D len) hW
  let Nc := (chT d len + 1) * Fintype.card (Fin (chW k D len))
  let _ : Nonempty (LayeredVertex (chT d len) (Fin (chW k D len))) := ⟨(0, start)⟩
  have hP_prob := acceptProb_compactCoinProgram M c (hlogM.runsInSpace a) (chT d len)
  have hN_card : Nc = chN k d D len := by simp only [Nc, Fintype.card_fin, chN]
  have hma_pos : (0 : ℝ) < chM k d D K len := Nat.cast_pos.mpr hm
  let H : Finset (Fin (Nc * Nc * chM k d D K len * chT d len) → Bool) :=
    (Finset.range (2 ^ G.seedLen (chScale k d D K len))).image
      fun z idx => G.bit ⟨chScale k d D K len, z, idx.val⟩
  have hH : ∀ Q : ReadOnceProgram (Nc * Nc * chM k d D K len * chT d len)
      (Option (Fin (chM k d D K len + 1) × Fin (chW k D len))) Bool,
      G.eps < Q.acceptProb → ∃ x ∈ H, Q.eval x = true := by
    intro Q hQ
    have hL_le : Nc * Nc * chM k d D K len * chT d len ≤ chScale k d D K len :=
      hN_card ▸ Nat.le_add_right _ _
    have hw_le : Fintype.card (Option (Fin (chM k d D K len + 1) × Fin (chW k D len))) ≤
        chScale k d D K len := by
      rw [ReadOnceProgram.card_state_accuracyVerifierROBP, Fintype.card_fin]
      exact Nat.le_add_left _ _
    obtain ⟨z, hz, heval⟩ := G.hits_of_le Q hL_le hw_le hQ
    exact ⟨_, Finset.mem_image.mpr ⟨z, Finset.mem_range.mpr hz, rfl⟩, heval⟩
  have hCH := P.chengHoza_estimate_of_hittingSet (eV := eV) hm hT (by norm_num : (0 : ℝ) < 1 / 12)
    (by simpa only [Fintype.card_fin] using chM_chebyshev_lt hN hK_pos hK_inv) hH
  have h2γ : 2 * ((1 / 12 : ℝ) / (2 * (Nc : ℝ))) = 1 / (12 * (chN k d D len : ℝ)) := by
    rw [hN_card]
    field_simp [(Nat.cast_pos.mpr hN : (0 : ℝ) < _).ne']
  have hsound (z : ℕ) (hzLC : chIsLC M G d D K enc (z, a) = true) :
      |(chAcceptCountEst M G d D K enc (z, a) : ℝ) / chM k d D K len - P.acceptProb| ≤ 1 / 12 := by
    rw [chAcceptCountEst_eq M G c d K enc a (hlogM.runsInSpace a) z]
    exact hCH.2 _ (h2γ.symm ▸ (chIsLC_iff M G c d K enc a (hlogM.runsInSpace a) z).mp hzLC)
  have hgt_iff (z : ℕ) :
      (1 : ℝ) / 2 < (chAcceptCountEst M G d D K enc (z, a) : ℝ) / chM k d D K len ↔
        chM k d D K len < 2 * chAcceptCountEst M G d D K enc (z, a) := by
    rw [div_lt_div_iff₀ (by norm_num) hma_pos, one_mul, mul_comm]
    exact_mod_cast Iff.rfl
  have h2T_pos : (0 : ℝ) < 2 ^ (chT d len) := by positivity
  constructor
  · intro ha
    obtain ⟨x, hxH, hxlc⟩ := hCH.1
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxH
    have hzLC := (chIsLC_iff M G c d K enc a (hlogM.runsInSpace a) z).mpr (h2γ ▸ hxlc)
    have hge23 : (2 : ℝ) / 3 ≤ P.acceptProb := by
      rw [hP_prob, div_le_div_iff₀ (by norm_num) h2T_pos, mul_comm _ (3 : ℝ)]
      exact_mod_cast (hacc a).1 ha
    exact ⟨z, Finset.mem_range.mp hz, hzLC,
      (hgt_iff z).mp (by linarith only [(abs_le.mp (hsound z hzLC)).1, hge23])⟩
  · rintro ⟨z, _, hzLC, hgt_nat⟩
    by_contra ha
    have hle13 : P.acceptProb ≤ 1 / 3 := by
      rw [hP_prob, div_le_div_iff₀ h2T_pos (by norm_num), one_mul, mul_comm]
      exact_mod_cast (hacc a).2 ha
    linarith only [(abs_le.mp (hsound z hzLC)).2, hle13, (hgt_iff z).mpr hgt_nat]

end ChengHozaBPL

end Cslib.Complexity
