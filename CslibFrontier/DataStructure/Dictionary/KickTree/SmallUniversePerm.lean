/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.FeistelPerm
public import CslibFrontier.Probability.UniformEmbedding
import CslibFrontier.Probability.KWiseIndependent.Coupling
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Probability.StatisticalDistance.Event
public import CslibFrontier.Tactic.WramOmega.Init
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.WramOmega

/-!
# Unbalanced Naor–Reingold Feistel blocks and Arbitman–Naor–Segev sharding

This module constructs unbalanced 3-round Feistel Naor–Reingold blocks and `t`-round compositions on
`Fin (2 ^ a')` ([NaorReingold1999], Sections 3.2, 5.2, 6, and 8), combines them with the
Arbitman–Naor–Segev 1-round Feistel shard router (`caseBEquiv`, [ArbitmanNaorSegev2010], Section 5.2
construction for intra-shard injectivity and Section 5.4 Claim 5.7 for bin load bounds), and proves
abstract `k`-tuple statistical-distance contraction and intra-shard suffix bijectivity for
`CslibFrontier.DataStructure.Dictionary.KickTree.QuotientPerm`.

## Main definitions

* `Cslib.DataStructure.Dictionary.KickTree.nrHalfLow`,
  `Cslib.DataStructure.Dictionary.KickTree.nrHalfHigh`,
  `Cslib.DataStructure.Dictionary.KickTree.nrHalfLow_six_mul`,
  `Cslib.DataStructure.Dictionary.KickTree.nrHalfHigh_six_mul`,
  `Cslib.DataStructure.Dictionary.KickTree.nrSplitEquiv`,
  `Cslib.DataStructure.Dictionary.KickTree.NRBlockFuncs`,
  `Cslib.DataStructure.Dictionary.KickTree.nrBlockEquiv`,
  `Cslib.DataStructure.Dictionary.KickTree.nrComposedEquiv`,
  `Cslib.DataStructure.Dictionary.KickTree.NRBlockSeed`,
  `Cslib.DataStructure.Dictionary.KickTree.nrBlockSeedDist`,
  `Cslib.DataStructure.Dictionary.KickTree.NRComposedSeed`,
  `Cslib.DataStructure.Dictionary.KickTree.nrComposedSeedDist`: unbalanced 3-round Feistel
  Naor–Reingold blocks and composed permutation laws.
* `Cslib.DataStructure.Dictionary.KickTree.CaseBRounds`,
  `Cslib.DataStructure.Dictionary.KickTree.caseBEquiv`,
  `Cslib.DataStructure.Dictionary.KickTree.bucketShard`,
  `Cslib.DataStructure.Dictionary.KickTree.bucketLocal`,
  `Cslib.DataStructure.Dictionary.KickTree.keySuffix`,
  `Cslib.DataStructure.Dictionary.KickTree.caseBShard`,
  `Cslib.DataStructure.Dictionary.KickTree.intraShardSuffixSet`: Case B sharded bijection and
  intra-shard suffix preimage.

## Main results

* `Cslib.DataStructure.Dictionary.KickTree.dist_permTupleKernel_nrBlock_le`,
  `Cslib.DataStructure.Dictionary.KickTree.dist_permTupleKernel_nrComposed_le`: single-block and
  `t`-composed Naor–Reingold `k`-tuple statistical-distance bounds.
* `Cslib.DataStructure.Dictionary.KickTree.injOn_yR_of_caseBShard_eq`,
  `Cslib.DataStructure.Dictionary.KickTree.dist_caseB_shardTuple_le`: intra-shard suffix injectivity
  and abstract Case B shard-tuple statistical-distance transfer.

## References

* [M. Naor and O. Reingold, *On the Construction of Pseudorandom Permutations: Luby–Rackoff
  Revisited*][NaorReingold1999]
* [Y. Arbitman, M. Naor and G. Segev, *Backyard Cuckoo Hashing: Constant Worst-Case Operations
  with a Succinct Representation*][ArbitmanNaorSegev2010]
-/

public section

namespace Cslib.DataStructure.Dictionary.KickTree

open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.FeistelPerm
open Cslib.Probability Cslib.Probability.PMF Finset Fintype
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ## Section 1: Single-block Naor–Reingold Feistel permutations -/

/-- Low-half bit-width `⌊a' / 2⌋` of an unbalanced Naor–Reingold block on `Fin (2 ^ a')`. -/
@[expose, wram_arith] def nrHalfLow (a' : ℕ) : ℕ := a' / 2

/-- High-half bit-width `a' - ⌊a' / 2⌋ = ⌈a' / 2⌉` of an unbalanced Naor–Reingold block. -/
@[expose, wram_arith] def nrHalfHigh (a' : ℕ) : ℕ := a' - a' / 2

theorem nrHalfLow_le (a' : ℕ) : nrHalfLow a' ≤ a' := Nat.div_le_self a' 2

theorem nrHalfLow_add_nrHalfHigh (a' : ℕ) : nrHalfLow a' + nrHalfHigh a' = a' :=
  Nat.add_sub_of_le (nrHalfLow_le a')

theorem nrHalfLow_le_nrHalfHigh (a' : ℕ) : nrHalfLow a' ≤ nrHalfHigh a' := by wram_omega

/-- Even-width lower NR half width `nrHalfLow (6 * ell) = 3 * ell`. -/
theorem nrHalfLow_six_mul (ell : ℕ) : nrHalfLow (6 * ell) = 3 * ell := by wram_omega

/-- Even-width upper NR half width `nrHalfHigh (6 * ell) = 3 * ell`. -/
theorem nrHalfHigh_six_mul (ell : ℕ) : nrHalfHigh (6 * ell) = 3 * ell := by wram_omega

/-- Split `Fin (2 ^ a') ≃ Fin (2 ^ ⌊a' / 2⌋) × Fin (2 ^ ⌈a' / 2⌉)` into low and high halves. -/
@[expose] def nrSplitEquiv (a' : ℕ) :
    Fin (2 ^ a') ≃ Fin (2 ^ nrHalfLow a') × Fin (2 ^ nrHalfHigh a') :=
  bitDomainEquiv (nrHalfLow_le a')

/-- Round-function triple `(f₀, f₁, f₂)` for one unbalanced 3-round Feistel Naor–Reingold block on
`Fin (2 ^ a')` ([NaorReingold1999], Definition 3.1, Section 5.2, and Section 6 Definition 6.1). -/
structure NRBlockFuncs (a' : ℕ) where
  /-- Pre-whitening Feistel round function `Fin (2 ^ ⌊a'/2⌋) → Fin (2 ^ ⌈a'/2⌉)`. -/
  f₀ : Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')
  /-- Middle Feistel round function `Fin (2 ^ ⌈a'/2⌉) → Fin (2 ^ ⌊a'/2⌋)`. -/
  f₁ : Fin (2 ^ nrHalfHigh a') → Fin (2 ^ nrHalfLow a')
  /-- Final Feistel round function `Fin (2 ^ ⌊a'/2⌋) → Fin (2 ^ ⌈a'/2⌉)`. -/
  f₂ : Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')

/-- Reversing `f₀` and `f₂` in an `NRBlockFuncs` inverts the 3-round Feistel block. -/
@[expose] def NRBlockFuncs.rev {a' : ℕ} (blk : NRBlockFuncs a') : NRBlockFuncs a' :=
  ⟨blk.f₂, blk.f₁, blk.f₀⟩

@[simp] theorem NRBlockFuncs.rev_rev {a' : ℕ} (blk : NRBlockFuncs a') : blk.rev.rev = blk := rfl

/-- Pair-domain 3-round Feistel Naor–Reingold permutation. -/
@[expose] def nrPairBlock {a' : ℕ} (blk : NRBlockFuncs a') :
    Equiv.Perm (Fin (2 ^ nrHalfLow a') × Fin (2 ^ nrHalfHigh a')) :=
  (feistelRightEquiv blk.f₀).trans ((feistelPairEquiv blk.f₁).trans (feistelRightEquiv blk.f₂))

@[simp] theorem nrPairBlock_symm {a' : ℕ} (blk : NRBlockFuncs a') :
    (nrPairBlock blk).symm = nrPairBlock blk.rev :=
  Equiv.ext fun _ => by simp [nrPairBlock, NRBlockFuncs.rev]

/-- Flat 3-round Feistel Naor–Reingold permutation on `Fin (2 ^ a')`. -/
@[expose] def nrBlockEquiv (a' : ℕ) (blk : NRBlockFuncs a') : Equiv.Perm (Fin (2 ^ a')) :=
  (nrSplitEquiv a').symm.permCongr (nrPairBlock blk)

@[simp] theorem nrBlockEquiv_symm (a' : ℕ) (blk : NRBlockFuncs a') :
    (nrBlockEquiv a' blk).symm = nrBlockEquiv a' blk.rev :=
  Equiv.ext fun _ => by simp [nrBlockEquiv, Equiv.permCongr_def]

/-- Composition of `t` Naor–Reingold blocks on `Fin (2 ^ a')` in index order `0, 1, …, t - 1`. -/
def nrComposedEquiv (a' : ℕ) : (t : ℕ) → (Fin t → NRBlockFuncs a') → Equiv.Perm (Fin (2 ^ a'))
  | 0, _ => Equiv.refl (Fin (2 ^ a'))
  | t + 1, blks =>
    (nrComposedEquiv a' t (fun i => blks i.castSucc)).trans (nrBlockEquiv a' (blks (Fin.last t)))

@[simp] theorem nrComposedEquiv_zero (a' : ℕ) (blks : Fin 0 → NRBlockFuncs a') :
    nrComposedEquiv a' 0 blks = Equiv.refl (Fin (2 ^ a')) := by rfl

@[simp] theorem nrComposedEquiv_succ (a' t : ℕ) (blks : Fin (t + 1) → NRBlockFuncs a') :
    nrComposedEquiv a' (t + 1) blks =
      (nrComposedEquiv a' t (fun i => blks i.castSucc)).trans
        (nrBlockEquiv a' (blks (Fin.last t))) := by rfl

theorem nrComposedEquiv_succ_left (a' : ℕ) :
    ∀ (t : ℕ) (blks : Fin (t + 1) → NRBlockFuncs a'),
      nrComposedEquiv a' (t + 1) blks =
        (nrBlockEquiv a' (blks 0)).trans (nrComposedEquiv a' t (fun i => blks i.succ))
  | 0, _ => Equiv.ext fun _ => by simp [nrComposedEquiv]
  | t + 1, blks => by
    rw [nrComposedEquiv_succ, nrComposedEquiv_succ_left a' t]
    exact Equiv.ext fun _ => by
      simp only [nrComposedEquiv_succ, Equiv.trans_apply, Fin.castSucc_zero, Fin.succ_castSucc,
        Fin.succ_last]

@[simp] theorem nrComposedEquiv_symm (a' : ℕ) :
    ∀ (t : ℕ) (blks : Fin t → NRBlockFuncs a'),
      (nrComposedEquiv a' t blks).symm =
        nrComposedEquiv a' t (fun i => (blks (Fin.rev i)).rev)
  | 0, _ => by rfl
  | t + 1, blks => by
    rw [nrComposedEquiv_succ_left]
    exact Equiv.ext fun _ => by
      simp [nrComposedEquiv, nrComposedEquiv_symm a' t, Fin.rev_castSucc]

/-- Composing `t` Naor–Reingold blocks whose round functions are all identically zero equals
`Equiv.refl (Fin (2 ^ a'))`. -/
theorem nrComposedEquiv_zero_blocks (a' : ℕ) :
    ∀ (t : ℕ) (blks : Fin t → NRBlockFuncs a'),
      (∀ r x, (blks r).f₀ x = 0) → (∀ r x, (blks r).f₁ x = 0) → (∀ r x, (blks r).f₂ x = 0) →
      nrComposedEquiv a' t blks = Equiv.refl (Fin (2 ^ a'))
  | 0, _, _, _, _ => rfl
  | t + 1, blks, hf₀, hf₁, hf₂ => by
    rw [nrComposedEquiv_succ,
      nrComposedEquiv_zero_blocks a' t _ (fun _ => hf₀ _) (fun _ => hf₁ _) (fun _ => hf₂ _),
      Equiv.refl_trans]
    exact Equiv.ext fun _ => by
      simp [nrBlockEquiv, nrPairBlock, feistelPair, feistelHead, hf₀, hf₁, hf₂]

/-- Seed triple `(s₀, s₁, s₂)` for one Naor–Reingold block over seed spaces `ι₀, ι₁, ι₂`. -/
structure NRBlockSeed (ι₀ ι₁ ι₂ : Type*) where
  /-- Pre-whitening round seed. -/
  s₀ : ι₀
  /-- Middle round seed. -/
  s₁ : ι₁
  /-- Final round seed. -/
  s₂ : ι₂

/-- Equivalence between `NRBlockSeed ι₀ ι₁ ι₂` and `ι₀ × ι₁ × ι₂`. -/
def nrBlockSeedEquivProd (ι₀ ι₁ ι₂ : Type*) : NRBlockSeed ι₀ ι₁ ι₂ ≃ ι₀ × ι₁ × ι₂ where
  toFun s := (s.s₀, s.s₁, s.s₂)
  invFun | (s₀, s₁, s₂) => ⟨s₀, s₁, s₂⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] :
    Fintype (NRBlockSeed ι₀ ι₁ ι₂) :=
  Fintype.ofEquiv (ι₀ × ι₁ × ι₂) (nrBlockSeedEquivProd ι₀ ι₁ ι₂).symm

instance {ι₀ ι₁ ι₂ : Type*} [Nonempty ι₀] [Nonempty ι₁] [Nonempty ι₂] :
    Nonempty (NRBlockSeed ι₀ ι₁ ι₂) :=
  ⟨⟨Classical.arbitrary ι₀, Classical.arbitrary ι₁, Classical.arbitrary ι₂⟩⟩

/-- Random Naor–Reingold block on `Fin (2 ^ a')` induced by uniform independent seeds in
`NRBlockSeed ι₀ ι₁ ι₂`. -/
noncomputable def nrBlockSeedDist {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Nonempty ι₀]
    [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (a' : ℕ)
    (h₀ : ι₀ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a'))
    (h₁ : ι₁ → Fin (2 ^ nrHalfHigh a') → Fin (2 ^ nrHalfLow a'))
    (h₂ : ι₂ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')) :
    PMF (Equiv.Perm (Fin (2 ^ a'))) :=
  (PMF.uniformOfFintype (NRBlockSeed ι₀ ι₁ ι₂)).map
    fun s => nrBlockEquiv a' ⟨h₀ s.s₀, h₁ s.s₁, h₂ s.s₂⟩

theorem nrBlockSeedDist_eq {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Nonempty ι₀]
    [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂] (a' : ℕ)
    (h₀ : ι₀ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a'))
    (h₁ : ι₁ → Fin (2 ^ nrHalfHigh a') → Fin (2 ^ nrHalfLow a'))
    (h₂ : ι₂ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')) :
    nrBlockSeedDist a' h₀ h₁ h₂ =
      (PMF.uniformOfFintype (NRBlockSeed ι₀ ι₁ ι₂)).map
        fun s => nrBlockEquiv a' ⟨h₀ s.s₀, h₁ s.s₁, h₂ s.s₂⟩ := by rfl

/-- **Single-block Naor–Reingold `k`-tuple statistical-distance bound** ([NaorReingold1999],
Section 3.2 Definition 3.1, Section 5.2, Section 6 Definition 6.1, and Section 8 Corollary 8.1,
printed pp. 38, 49–50, 52, 60–61 / PDF pp. 10, 21–22, 24, 32–33).

Per Definition 2.10 item 2 of [NaorReingold1999], the uniform embedding distribution
`PMF.uniformOfFintype (T ↪ Fin (2 ^ a'))` models the uniform distribution on tuples of distinct
elements, and this theorem bounds distinguishing advantage from that ideal distribution. -/
theorem dist_permTupleKernel_nrBlock_le {ι₀ ι₁ ι₂ T : Type*}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype T]
    {a' k : ℕ}
    {h₀ : ι₀ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')}
    {h₁ : ι₁ → Fin (2 ^ nrHalfHigh a') → Fin (2 ^ nrHalfLow a')}
    {h₂ : ι₂ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')}
    (hh₀ : IsKWiseIndependentHash 2 h₀)
    (hh₁ : IsKWiseIndependentHash k h₁)
    (hh₂ : IsKWiseIndependentHash k h₂)
    (hT : Fintype.card T ≤ k) (x : T ↪ Fin (2 ^ a')) :
    haveI : Nonempty ι₀ := hh₀.nonempty
    haveI : Nonempty ι₁ := hh₁.nonempty
    haveI : Nonempty ι₂ := hh₂.nonempty
    haveI : Nonempty (T ↪ Fin (2 ^ a')) := ⟨x⟩
    dist (permTupleKernel (nrBlockSeedDist a' h₀ h₁ h₂) x)
      (PMF.uniformOfFintype (T ↪ Fin (2 ^ a'))) ≤
      3 * ((Fintype.card T * (Fintype.card T - 1) : ℕ) : ℝ) /
        (2 * (2 ^ nrHalfLow a' : ℝ)) := by
  classical
  rcases (⟨hh₀.nonempty, hh₁.nonempty, hh₂.nonempty, ⟨x⟩⟩ :
    Nonempty ι₀ ∧ Nonempty ι₁ ∧ Nonempty ι₂ ∧ Nonempty (T ↪ Fin (2 ^ a'))) with ⟨_, _, _, _⟩
  let B (b : ℕ) : ℝ := ((Fintype.card T * (Fintype.card T - 1) : ℕ) : ℝ) / (2 * (2 ^ b : ℝ))
  let splitFun := (Equiv.arrowCongr (Equiv.refl T) (nrSplitEquiv a')).trans
    (Equiv.arrowProdEquivProdArrow T _ _)
  let eRL := x.trans ((nrSplitEquiv a').trans (Equiv.prodComm _ _)).toEmbedding
  let R₁ (s₀ : ι₀) (i : T) := feistelHead (h₀ s₀) (eRL i)
  let U₁ := PMF.uniformOfFintype (T → Fin (2 ^ nrHalfLow a'))
  have hdiv {b : ℕ} (hb : nrHalfLow a' ≤ b) : B b ≤ B (nrHalfLow a') :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_le_pow_right two_pos hb) two_pos.le)
  rw [← dist_map_of_injective _ _ DFunLike.coe_injective]
  refine (dist_triangle _ (PMF.uniformOfFintype (T → Fin (2 ^ a'))) _).trans
    ((add_le_add (b := B (nrHalfHigh a') + B (nrHalfLow a')) (d := B a') ?_ ?_).trans ?_)
  · rw [← dist_map_of_injective _ _ splitFun.injective,
      uniformOfFintype_map_equiv splitFun, ← uniformOfFintype_prod]
    refine (congrArg (dist · _) (show _ =
        (PMF.uniformOfFintype ι₀).bind fun s₀ => (PMF.uniformOfFintype ι₁).bind fun s₁ =>
          (PMF.uniformOfFintype ι₂).map fun s₂ =>
            let l i := (eRL i).2 ^^^ h₁ s₁ (R₁ s₀ i)
            (l, fun i => R₁ s₀ i ^^^ h₂ s₂ (l i)) by
      rw [permTupleKernel_eq, nrBlockSeedDist, PMF.map_comp, PMF.map_comp]
      relabel_uniform (nrBlockSeedEquivProd ι₀ ι₁ ι₂)
      simp [splitFun, nrBlockEquiv, nrPairBlock, feistelPair, feistelHead, eRL, R₁,
        nrBlockSeedEquivProd])).trans_le ?_
    refine (dist_bind_of_good _ _ _ {s₀ | Function.Injective (R₁ s₀)} (b := B (nrHalfLow a'))
      (div_nonneg (Nat.cast_nonneg _) (by positivity)) fun s₀ hR₁ => ?_).trans ?_
    · refine (congrArg (dist · _) (show _ = U₁.bind fun l => ((PMF.uniformOfFintype ι₂).map
          fun s₂ i => R₁ s₀ i ^^^ h₂ s₂ (l i)).map (l, ·) by
        dsimp only [U₁]
        rw [← map_xor_restrict_eq_uniform hh₁ hT (fun i => (eRL i).2) hR₁, PMF.bind_map]
        simp only [Function.comp_def, PMF.map_comp])).trans_le ?_
      refine le_trans ?_ (by simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
        prob_not_injective_uniform_le T (Fin (2 ^ nrHalfLow a')))
      refine (CloseTo.coupledWithin ?_).dist_le (toOuterMeasure_ne_top _ _)
      simpa only [add_zero] using CloseTo.bind_of_bad U₁ {l | ¬ Function.Injective l} (δ := 0)
        fun l _ hl => by
          rw [map_xor_restrict_eq_uniform hh₂ hT (R₁ s₀) (not_not.mp hl)]
          exact CloseTo.refl _
    · gcongr
      rw [toOuterMeasure_uniformOfFintype_toReal]
      simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, coe_map, coe_univ, ← Set.injOn_univ,
        ← eRL.injective.injOn.comp_iff, Function.comp_def, card_map, card_univ,
        dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, R₁, B] using
        dens_not_injOn_feistelHead_le (hh₀.isPairwiseIndependentHash le_rfl)
          ((univ : Finset T).map eRL)
  · rw [dist_comm]
    simpa [B] using dist_uniform_embedding_to_fun (T := T) (α := Fin (2 ^ a'))
      (Fintype.card_le_of_injective x x.injective)
  · rw [mul_div_assoc]
    linarith [hdiv (nrHalfLow_le_nrHalfHigh a'), hdiv (nrHalfLow_le a')]


/-! ## Section 2: Composed Naor–Reingold blocks and Case B sharded bijection -/

/-- Seed tuple `Fin t → NRBlockSeed ι₀ ι₁ ι₂` for `t` independent Naor–Reingold blocks. -/
structure NRComposedSeed (t : ℕ) (ι₀ ι₁ ι₂ : Type*) where
  /-- Per-round block seeds. -/
  blocks : Fin t → NRBlockSeed ι₀ ι₁ ι₂

/-- Equivalence between `NRComposedSeed t ι₀ ι₁ ι₂` and `Fin t → NRBlockSeed ι₀ ι₁ ι₂`. -/
def nrComposedSeedEquivFun (t : ℕ) (ι₀ ι₁ ι₂ : Type*) :
    NRComposedSeed t ι₀ ι₁ ι₂ ≃ (Fin t → NRBlockSeed ι₀ ι₁ ι₂) where
  toFun s := s.blocks
  invFun f := ⟨f⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl

instance {t : ℕ} {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] :
    Fintype (NRComposedSeed t ι₀ ι₁ ι₂) :=
  Fintype.ofEquiv (Fin t → NRBlockSeed ι₀ ι₁ ι₂) (nrComposedSeedEquivFun t ι₀ ι₁ ι₂).symm

instance {t : ℕ} {ι₀ ι₁ ι₂ : Type*} [Nonempty ι₀] [Nonempty ι₁] [Nonempty ι₂] :
    Nonempty (NRComposedSeed t ι₀ ι₁ ι₂) :=
  ⟨⟨fun _ => Classical.arbitrary (NRBlockSeed ι₀ ι₁ ι₂)⟩⟩

/-- Random `t`-composed Naor–Reingold permutation on `Fin (2 ^ a')` under a uniform
`NRComposedSeed`. -/
noncomputable def nrComposedSeedDist {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Nonempty ι₀]
    [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (a' t : ℕ)
    (h₀ : ι₀ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a'))
    (h₁ : ι₁ → Fin (2 ^ nrHalfHigh a') → Fin (2 ^ nrHalfLow a'))
    (h₂ : ι₂ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')) :
    PMF (Equiv.Perm (Fin (2 ^ a'))) :=
  (PMF.uniformOfFintype (NRComposedSeed t ι₀ ι₁ ι₂)).map fun s =>
    nrComposedEquiv a' t (fun r => ⟨h₀ (s.blocks r).s₀, h₁ (s.blocks r).s₁, h₂ (s.blocks r).s₂⟩)

theorem nrComposedSeedDist_eq {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Nonempty ι₀]
    [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (a' t : ℕ)
    (h₀ : ι₀ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a'))
    (h₁ : ι₁ → Fin (2 ^ nrHalfHigh a') → Fin (2 ^ nrHalfLow a'))
    (h₂ : ι₂ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')) :
    nrComposedSeedDist a' t h₀ h₁ h₂ =
      (PMF.uniformOfFintype (NRComposedSeed t ι₀ ι₁ ι₂)).map fun s =>
        nrComposedEquiv a' t
          (fun r => ⟨h₀ (s.blocks r).s₀, h₁ (s.blocks r).s₁, h₂ (s.blocks r).s₂⟩) := by rfl

theorem nrComposedSeedDist_eq_composePermDist {ι₀ ι₁ ι₂ : Type*}
    [Fintype ι₀] [Nonempty ι₀] [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (a' : ℕ)
    (h₀ : ι₀ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a'))
    (h₁ : ι₁ → Fin (2 ^ nrHalfHigh a') → Fin (2 ^ nrHalfLow a'))
    (h₂ : ι₂ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')) :
    ∀ t : ℕ,
      nrComposedSeedDist a' t h₀ h₁ h₂ =
        composePermDist t (fun _ => nrBlockSeedDist a' h₀ h₁ h₂)
  | 0 => by
    simp only [nrComposedSeedDist_eq, composePermDist_zero, nrComposedEquiv_zero]
    exact PMF.map_const _ (Equiv.refl (Fin (2 ^ a')))
  | t + 1 => by
    rw [nrComposedSeedDist_eq, composePermDist_succ, ← nrComposedSeedDist_eq_composePermDist]
    simp only [nrComposedSeedDist_eq, nrBlockSeedDist_eq, PMF.bind_map, Function.comp_def]
    relabel_uniform ((nrComposedSeedEquivFun (t + 1) ι₀ ι₁ ι₂).trans <|
      (Fin.snocEquiv fun _ => NRBlockSeed ι₀ ι₁ ι₂).symm.trans <|
        (Equiv.prodComm _ _).trans <|
          Equiv.prodCongr (nrComposedSeedEquivFun t ι₀ ι₁ ι₂).symm (Equiv.refl _))

/-- **`t`-composed Naor–Reingold `k`-tuple statistical-distance contraction**: composing `t ≥ 1`
independent 3-round Feistel Naor–Reingold blocks with `2`-wise independent `h₀` and `k`-wise
independent `h₁, h₂` achieves statistical distance at most
`(1 / 2) * (3 * k ^ 2 / 2 ^ ⌊a' / 2⌋) ^ t` from uniform on `T ↪ Fin (2 ^ a')`. -/
theorem dist_permTupleKernel_nrComposed_le {ι₀ ι₁ ι₂ T : Type*}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype T]
    {a' t k : ℕ} (ht : 1 ≤ t)
    {h₀ : ι₀ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')}
    {h₁ : ι₁ → Fin (2 ^ nrHalfHigh a') → Fin (2 ^ nrHalfLow a')}
    {h₂ : ι₂ → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')}
    (hh₀ : IsKWiseIndependentHash 2 h₀)
    (hh₁ : IsKWiseIndependentHash k h₁)
    (hh₂ : IsKWiseIndependentHash k h₂)
    (hT : Fintype.card T ≤ k) (x : T ↪ Fin (2 ^ a')) :
    haveI : Nonempty ι₀ := hh₀.nonempty
    haveI : Nonempty ι₁ := hh₁.nonempty
    haveI : Nonempty ι₂ := hh₂.nonempty
    haveI : Nonempty (T ↪ Fin (2 ^ a')) := ⟨x⟩
    dist (permTupleKernel (nrComposedSeedDist a' t h₀ h₁ h₂) x)
      (PMF.uniformOfFintype (T ↪ Fin (2 ^ a'))) ≤
      (1 / 2 : ℝ) * (3 * (k : ℝ) ^ 2 / (2 ^ nrHalfLow a' : ℝ)) ^ t := by
  rcases (⟨hh₀.nonempty, hh₁.nonempty, hh₂.nonempty, ⟨x⟩⟩ :
    Nonempty ι₀ ∧ Nonempty ι₁ ∧ Nonempty ι₂ ∧ Nonempty (T ↪ Fin (2 ^ a'))) with ⟨_, _, _, _⟩
  rw [nrComposedSeedDist_eq_composePermDist]
  refine (dist_permTupleKernel_composePermDist_le ht _
    (δ := 3 * (k : ℝ) ^ 2 / (2 * (2 ^ nrHalfLow a' : ℝ))) (fun _ y =>
      (dist_permTupleKernel_nrBlock_le hh₀ hh₁ hh₂ hT y).trans (by
        gcongr
        exact_mod_cast (Nat.mul_le_mul hT ((Nat.sub_le _ _).trans hT)).trans_eq (sq k).symm))
    x).trans_eq ?_
  rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- Shard-index bit-width `⌊m / 2⌋` for Arbitman–Naor–Segev 1-round Feistel sharding in Case B. -/
@[wram_arith]
abbrev shardBits (m : ℕ) : ℕ := m / 2

/-- Intra-shard local bucket bit-width `m - shardBits m = ⌈m / 2⌉` in Case B. -/
@[wram_arith]
abbrev localBucketBits (m : ℕ) : ℕ := m - shardBits m

/-- Right-coordinate suffix bit-width `a' = a - ⌊m / 2⌋` permuted by Naor–Reingold in Case B. -/
@[wram_arith]
abbrev suffixBits (a m : ℕ) : ℕ := a - shardBits m

theorem shardBits_le_bucketBits (m : ℕ) : shardBits m ≤ m := Nat.div_le_self m 2

theorem shardBits_le_of_le {a m : ℕ} (hma : m ≤ a) : shardBits m ≤ a :=
  (shardBits_le_bucketBits m).trans hma

theorem localBucketBits_le_suffixBits {a m : ℕ} (hma : m ≤ a) :
    localBucketBits m ≤ suffixBits a m := by wram_omega

theorem suffixBits_sub_localBucketBits {a m : ℕ} (hma : m ≤ a) :
    suffixBits a m - localBucketBits m = a - m := by wram_omega

/-- Round-function bundle for Case B: 1-round Feistel shard router `fShard` plus `t` composed
3-round Feistel Naor–Reingold blocks on `Fin (2 ^ suffixBits a m)`. -/
structure CaseBRounds (a m t : ℕ) where
  /-- Arbitman–Naor–Segev 1-round Feistel shard function `Fin (2 ^ a') → Fin (2 ^ ⌊m / 2⌋)`. -/
  fShard : Fin (2 ^ suffixBits a m) → Fin (2 ^ shardBits m)
  /-- `t` Naor–Reingold 3-round Feistel blocks on `Fin (2 ^ a')`. -/
  nrBlocks : Fin t → NRBlockFuncs (suffixBits a m)

/-- Split `Fin (2 ^ suffixBits a m) ≃ Fin (2 ^ localBucketBits m) × Fin (2 ^ (a - m))`. -/
@[expose] def suffixSplitEquiv {a m : ℕ} (hma : m ≤ a) :
    Fin (2 ^ suffixBits a m) ≃ Fin (2 ^ localBucketBits m) × Fin (2 ^ (a - m)) :=
  (bitDomainEquiv (localBucketBits_le_suffixBits hma)).trans
    (Equiv.prodCongr (Equiv.refl _)
      (finCongr (pow_congr_right (suffixBits_sub_localBucketBits hma))))
where
  pow_congr_right {x y : ℕ} (h : x = y) : 2 ^ x = 2 ^ y := congrArg (2 ^ ·) h

/-- Combine `(shard, (localBucket, quot))` into `(Fin (2 ^ m)) × (Fin (2 ^ (a - m)))`. -/
@[expose] def shardLocalMergeEquiv (a m : ℕ) :
    Fin (2 ^ shardBits m) × (Fin (2 ^ localBucketBits m) × Fin (2 ^ (a - m))) ≃
      Fin (2 ^ m) × Fin (2 ^ (a - m)) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (bitDomainEquiv (shardBits_le_bucketBits m)).symm (Equiv.refl _))

/-- Case B bijection `(u : Fin (2 ^ a)) ≃ Fin (2 ^ m) × Fin (2 ^ (a - m))`:
1-round Feistel shard `σ = x_L ^^^ fShard y_R` followed by `t`-round Naor–Reingold permutation
`z = nrComposedEquiv a' t nrBlocks y_R` split into `(localBucket, quot)`. -/
@[expose] def caseBEquiv {a m t : ℕ} (hma : m ≤ a) (r : CaseBRounds a m t) :
    Fin (2 ^ a) ≃ Fin (2 ^ m) × Fin (2 ^ (a - m)) :=
  (bitDomainEquiv (shardBits_le_of_le hma)).trans <|
    (feistelPairEquiv r.fShard).trans <|
      (Equiv.prodCongr (Equiv.refl _)
        ((nrComposedEquiv (suffixBits a m) t r.nrBlocks).trans (suffixSplitEquiv hma))).trans
        (shardLocalMergeEquiv a m)

/-- Shard index `σ : Fin (2 ^ shardBits m)` extracted from a `Fin (2 ^ m)` bucket index. -/
@[expose] def bucketShard (m : ℕ) (b : Fin (2 ^ m)) : Fin (2 ^ shardBits m) :=
  (bitDomainEquiv (shardBits_le_bucketBits m) b).1

/-- Local intra-shard bucket `Fin (2 ^ localBucketBits m)` extracted from `b : Fin (2 ^ m)`. -/
@[expose] def bucketLocal (m : ℕ) (b : Fin (2 ^ m)) : Fin (2 ^ localBucketBits m) :=
  (bitDomainEquiv (shardBits_le_bucketBits m) b).2

/-- Right-coordinate suffix `y_R : Fin (2 ^ suffixBits a m)` of `u : Fin (2 ^ a)`. -/
@[expose] def keySuffix {a m : ℕ} (hma : m ≤ a) (u : Fin (2 ^ a)) : Fin (2 ^ suffixBits a m) :=
  (bitDomainEquiv (shardBits_le_of_le hma) u).2

/-- Shard `σ(u) = x_L ^^^ fShard y_R` assigned to `u` by `caseBEquiv`. -/
@[expose] def caseBShard {a m t : ℕ} (hma : m ≤ a) (r : CaseBRounds a m t) (u : Fin (2 ^ a)) :
    Fin (2 ^ shardBits m) :=
  bucketShard m (caseBEquiv hma r u).1

@[simp] theorem caseBShard_eq_feistelHead {a m t : ℕ} (hma : m ≤ a) (r : CaseBRounds a m t)
    (u : Fin (2 ^ a)) :
    caseBShard hma r u = feistelHead r.fShard (bitDomainEquiv (shardBits_le_of_le hma) u) := by
  unfold caseBShard bucketShard caseBEquiv shardLocalMergeEquiv
  simp [Equiv.trans_apply, Equiv.prodCongr_apply, feistelPair]

/-- **Deterministic shard collision-freedom** ([ArbitmanNaorSegev2010], `arXiv:0912.5424v3`,
Section 5.2 construction, PDF pp. 21–23 / printed pp. 20–22): for every `CaseBRounds` `r` and shard
`σ : Fin (2 ^ shardBits m)`, the suffix projection `keySuffix hma` (`y_R`) is strictly injective on
all keys routed into shard `σ`. (Section 5.4 Claim 5.7 provides bin load bounds for this
construction.) -/
theorem injOn_yR_of_caseBShard_eq {a m t : ℕ} (hma : m ≤ a) (r : CaseBRounds a m t)
    (σ : Fin (2 ^ shardBits m)) :
    Set.InjOn (keySuffix hma) {u : Fin (2 ^ a) | caseBShard hma r u = σ} := by
  intro u₁ hu₁ u₂ hu₂ hsuf
  rw [Set.mem_ofPred_eq, caseBShard_eq_feistelHead] at hu₁ hu₂
  exact (bitDomainEquiv (shardBits_le_of_le hma)).injective
    (eq_of_feistelHead_eq_of_snd_eq (hu₁.trans hu₂.symm) hsuf)

/-- **Abstract Case B shard-tuple statistical-distance transfer**: on any `T : Finset (Fin (2 ^ a))`
with `#T ≤ κ` and `yEmb : T ↪ Fin (2 ^ suffixBits a m)`, under a `(1 - δ_top)`-good top seed
`τ ∈ GoodTop`, the joint distribution of `(shard(u), nrPerm(y_R u), aux(u))_{u ∈ T}` is within
`δ_top + (1 / 2) * (3 * κ ^ 2 / 2 ^ ⌊a' / 2⌋) ^ t` of `Uniform × UniformInj × Uniform`. -/
theorem dist_caseB_shardTuple_le {Top ι_sh ι₀ ι₁ ι₂ ι_aux : Type*}
    [Fintype Top] [Nonempty Top] [Fintype ι_sh] [Nonempty ι_sh]
    [Fintype ι₀] [Nonempty ι₀] [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    [Fintype ι_aux] [Nonempty ι_aux]
    {a m b_aux t κ : ℕ} (hma : m ≤ a) (ht : 1 ≤ t)
    (h_sh : Top → ι_sh → Fin (2 ^ suffixBits a m) → Fin (2 ^ shardBits m))
    (h_nr₀ : Top → ι₀ →
      Fin (2 ^ nrHalfLow (suffixBits a m)) → Fin (2 ^ nrHalfHigh (suffixBits a m)))
    (h_nr₁ : Top → ι₁ →
      Fin (2 ^ nrHalfHigh (suffixBits a m)) → Fin (2 ^ nrHalfLow (suffixBits a m)))
    (h_nr₂ : Top → ι₂ →
      Fin (2 ^ nrHalfLow (suffixBits a m)) → Fin (2 ^ nrHalfHigh (suffixBits a m)))
    (h_aux : Top → ι_aux → Fin (2 ^ a) → Fin (2 ^ b_aux))
    {T : Finset (Fin (2 ^ a))} (hT : #T ≤ κ)
    (yEmb : T ↪ Fin (2 ^ suffixBits a m))
    (GoodTop : Set Top) {δ_top : ℝ}
    (hδ_top : ((PMF.uniformOfFintype Top).toOuterMeasure GoodTopᶜ).toReal ≤ δ_top)
    (hgood_sh : ∀ τ ∈ GoodTop, IsKWiseIndependentHash κ (h_sh τ))
    (hgood_nr₀ : ∀ τ ∈ GoodTop, IsKWiseIndependentHash 2 (h_nr₀ τ))
    (hgood_nr₁ : ∀ τ ∈ GoodTop, IsKWiseIndependentHash κ (h_nr₁ τ))
    (hgood_nr₂ : ∀ τ ∈ GoodTop, IsKWiseIndependentHash κ (h_nr₂ τ))
    (hgood_aux : ∀ τ ∈ GoodTop, IsKWiseIndependentHash κ (h_aux τ)) :
    haveI : Nonempty (T ↪ Fin (2 ^ suffixBits a m)) := ⟨yEmb⟩
    dist (((PMF.uniformOfFintype Top).bind fun τ =>
        (PMF.uniformOfFintype ι_sh).bind fun s_sh =>
          (nrComposedSeedDist (suffixBits a m) t (h_nr₀ τ) (h_nr₁ τ) (h_nr₂ τ)).bind fun π =>
            (PMF.uniformOfFintype ι_aux).map fun s_aux =>
              ((fun u : T => (bitDomainEquiv (shardBits_le_of_le hma) u.val).1 ^^^
                  h_sh τ s_sh (yEmb u)),
                ((Equiv.refl T).embeddingCongr π yEmb, fun u : T => h_aux τ s_aux u.val))))
      (PMF.uniformOfFintype
        ((T → Fin (2 ^ shardBits m)) ×
          ((T ↪ Fin (2 ^ suffixBits a m)) × (T → Fin (2 ^ b_aux))))) ≤
      δ_top +
        (1 / 2 : ℝ) * (3 * (κ : ℝ) ^ 2 / (2 ^ nrHalfLow (suffixBits a m) : ℝ)) ^ t := by
  classical
  have : Nonempty (T ↪ Fin (2 ^ suffixBits a m)) := ⟨yEmb⟩
  let U_sh := PMF.uniformOfFintype (T → Fin (2 ^ shardBits m))
  let U_nr := PMF.uniformOfFintype (T ↪ Fin (2 ^ suffixBits a m))
  let U_aux := PMF.uniformOfFintype (T → Fin (2 ^ b_aux))
  let K (e : T ↪ Fin (2 ^ suffixBits a m)) :=
    U_sh.bind fun f_sh => U_aux.map fun f_aux => (f_sh, (e, f_aux))
  have hT_card : Fintype.card T ≤ κ := by simpa using hT
  refine (dist_bind_of_good _ _ _ GoodTop
    (b := (1 / 2 : ℝ) * (3 * (κ : ℝ) ^ 2 / (2 ^ nrHalfLow (suffixBits a m) : ℝ)) ^ t)
    (by positivity) fun τ hτ => ?_).trans (by linarith)
  let μ_nr := permTupleKernel (nrComposedSeedDist (suffixBits a m) t
    (h_nr₀ τ) (h_nr₁ τ) (h_nr₂ τ)) yEmb
  refine (congrArg₂ dist (show _ = μ_nr.bind K by
    dsimp only [μ_nr, K, U_sh, U_aux]
    rw [PMF.bind_comm, permTupleKernel_eq, PMF.bind_map]
    simp only [Function.comp_def,
      ← map_xor_restrict_eq_uniform (hgood_sh τ hτ) hT_card
        (fun u : T => (bitDomainEquiv (shardBits_le_of_le hma) u.val).1) yEmb.injective,
      ← uniformOfFintype_map_of_isKWise ((hgood_aux τ hτ).comp Subtype.val_injective) hT_card,
      PMF.bind_map, PMF.map_comp])
    (show _ = U_nr.bind K by
      rw [show U_nr.bind K = _ from PMF.bind_comm ..]
      dsimp only [U_sh, U_nr, U_aux]
      relabel_uniform (Equiv.refl _))).trans_le ?_
  exact (dist_bind_le μ_nr U_nr K).trans
    (dist_permTupleKernel_nrComposed_le ht (hgood_nr₀ τ hτ) (hgood_nr₁ τ hτ)
      (hgood_nr₂ τ hτ) hT_card yEmb)

/-- Suffix-space preimage `(B.image (bucketLocal m) ×ˢ univ)` of an intra-shard bucket set `B`. -/
def intraShardSuffixSet {a m : ℕ} (hma : m ≤ a) [DecidableEq (Fin (2 ^ localBucketBits m))]
    (B : Finset (Fin (2 ^ m))) : Finset (Fin (2 ^ suffixBits a m)) :=
  (B.image (bucketLocal m) ×ˢ (univ : Finset (Fin (2 ^ (a - m))))).map
    (suffixSplitEquiv hma).symm.toEmbedding

theorem mem_intraShardSuffixSet_iff {a m : ℕ} (hma : m ≤ a)
    (σ : Fin (2 ^ shardBits m)) {B : Finset (Fin (2 ^ m))}
    (hB : ∀ b ∈ B, bucketShard m b = σ)
    (sh : Fin (2 ^ shardBits m)) (z : Fin (2 ^ suffixBits a m)) :
    (shardLocalMergeEquiv a m (sh, suffixSplitEquiv hma z)).1 ∈ B ↔
      sh = σ ∧ z ∈ intraShardSuffixSet hma B := by
  let eB := bitDomainEquiv (shardBits_le_bucketBits m)
  change eB.symm (sh, (suffixSplitEquiv hma z).1) ∈ B ↔ _
  simp only [intraShardSuffixSet, mem_map, Equiv.coe_toEmbedding, mem_product, mem_image,
    mem_univ, and_true, Equiv.symm_apply_eq]
  refine ⟨fun hmem => ⟨by simpa [bucketShard, eB] using hB _ hmem,
      ⟨_, ⟨_, hmem, by simp [bucketLocal, eB]⟩, rfl⟩⟩, ?_⟩
  rintro ⟨rfl, _, ⟨b, hb, hloc⟩, heq⟩
  rwa [(Equiv.symm_apply_eq eB).mpr (Prod.ext (hB b hb).symm
    ((congrArg Prod.fst heq).symm.trans hloc.symm))]

theorem card_intraShardSuffixSet {a m : ℕ} (hma : m ≤ a)
    (σ : Fin (2 ^ shardBits m)) {B : Finset (Fin (2 ^ m))}
    (hB : ∀ b ∈ B, bucketShard m b = σ) :
    #(intraShardSuffixSet hma B) = #B * 2 ^ (a - m) := by
  rw [intraShardSuffixSet, card_map, card_product, card_univ, Fintype.card_fin,
    card_image_of_injOn (f := bucketLocal m) fun b₁ hb₁ b₂ hb₂ hloc =>
      (bitDomainEquiv _).injective (Prod.ext ((hB b₁ hb₁).trans (hB b₂ hb₂).symm) hloc)]

theorem prob_shardTuple_event_eq {T : Type*} [Fintype T] [DecidableEq T]
    {a m b_aux : ℕ} [Nonempty (T ↪ Fin (2 ^ suffixBits a m))]
    (σ : Fin (2 ^ shardBits m))
    (Q : T → Finset (Fin (2 ^ suffixBits a m)))
    (A : T → Finset (Fin (2 ^ b_aux))) :
    ((PMF.uniformOfFintype
        ((T → Fin (2 ^ shardBits m)) ×
          ((T ↪ Fin (2 ^ suffixBits a m)) × (T → Fin (2 ^ b_aux))))).toOuterMeasure
      {p | let (sh, emb, aux) := p; ∀ i : T, sh i = σ ∧ emb i ∈ Q i ∧ aux i ∈ A i}).toReal =
      ((1 : ℝ) / (2 ^ shardBits m : ℝ)) ^ Fintype.card T *
        ((PMF.uniformOfFintype (T ↪ Fin (2 ^ suffixBits a m))).toOuterMeasure
          {e | ∀ i : T, e i ∈ Q i}).toReal *
        (∏ i : T, ((#(A i) : ℝ) / (2 ^ b_aux : ℝ))) := by
  classical
  rw [toOuterMeasure_uniformOfFintype_toReal, toOuterMeasure_uniformOfFintype_toReal]
  have hfilt : (univ.filter fun p => ∀ i : T, p.1 i = σ ∧ p.2.1 i ∈ Q i ∧ p.2.2 i ∈ A i) =
      ({fun _ => σ} : Finset (T → Fin (2 ^ shardBits m))) ×ˢ
        ((univ.filter fun e : T ↪ Fin (2 ^ suffixBits a m) => ∀ i, e i ∈ Q i) ×ˢ
          Fintype.piFinset A) :=
    Finset.ext fun ⟨_, _, _⟩ => by
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, funext_iff,
        Fintype.mem_piFinset, forall_and]
  simp only [Set.mem_ofPred_eq, hfilt, card_product, card_singleton, Fintype.card_piFinset,
    Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod, one_div_pow,
    Finset.prod_div_distrib]
  ring

end Cslib.DataStructure.Dictionary.KickTree
