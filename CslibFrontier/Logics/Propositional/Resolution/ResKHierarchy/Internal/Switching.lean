/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy.BlockRestriction
public import CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy.XorLift
public import CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound.SwitchingLemma
public import CslibFrontier.Logics.Propositional.Resolution.Restrict
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal block-projection, pebble-lifting, and switching-lemma primitives

Provides the deterministic block-projection characterization (`projectedLiteral`,
`mem_restrictBy_xorLiftCNF`, `liftDuplicatorStrategy`), `blockProb` calculus helpers, multi-block
term-satisfaction probability bounds (`blockProb_forall_not_termSatBy_le`), and block-cover
decision-tree lifting (`substBlocks`, `hasShallowTree_of_blockCover`) consumed by
`CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy`.
-/

public section

namespace Cslib.Logic.PL.ResKHierarchy.Internal

open Cslib.BitString Finset

/-! ### Deterministic block projection and pebble-strategy lifting -/

/-- Parity of the `k` fixed coordinates in block `v` under `ω`. -/
private def blockParity {V : Type*} {k : ℕ} (ω : V → BlockSample k) (v : V) : Bool :=
  parityOn (Finset.univ.erase (ω v).freeCoord) (ω v).bits

/-- Pull a total assignment `τ` on `V × Fin (k + 1)` back to `V` via the projected block parity. -/
private def projectAssign {V : Type*} {k : ℕ} (ω : V → BlockSample k)
    (τ : V × Fin (k + 1) → Bool) (v : V) : Bool :=
  xor (blockParity ω v) (τ (v, (ω v).freeCoord))

/-- Literal renaming + polarity flip induced by `ω` on a single literal of the base formula. -/
def projectedLiteral {V : Type*} {k : ℕ} (ω : V → BlockSample k) (l : Literal V) :
    Literal (V × Fin (k + 1)) :=
  ((l.1, (ω l.1).freeCoord), xor (blockParity ω l.1) l.2)

private theorem filter_forbidBlock_eq {V : Type*} {k : ℕ} (ω : V → BlockSample k)
    (v : V) (pol : Bool) {a : Fin (k + 1) → Bool} (ha : parity (k + 1) a = !pol)
    (hunsat : ∀ l ∈ forbidBlock v a, blockRestrict ω l.1 ≠ some l.2) :
    (forbidBlock v a).filter (fun l => decide (blockRestrict ω l.1 = none)) =
      [projectedLiteral ω (v, pol)] := by
  have hagree : ∀ r : Fin (k + 1), r ≠ (ω v).freeCoord → a r = (ω v).bits r := fun r hr => by
    have hne := hunsat _ (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩)
    simp only [blockRestrict, hr, ↓reduceIte, ne_eq, Option.some.injEq] at hne
    cases h1 : (ω v).bits r <;> cases h2 : a r <;> simp_all
  have hoth : parityOn (Finset.univ.erase (ω v).freeCoord) a = blockParity ω v :=
    parityOn_congr fun r hr => hagree r (Finset.ne_of_mem_erase hr)
  have hbit : (!a (ω v).freeCoord) = xor (blockParity ω v) pol := by
    have hsp := parityOn_eq_xor_erase (Finset.mem_univ (ω v).freeCoord) a
    rw [← parity, ha, hoth] at hsp
    revert hsp
    cases a (ω v).freeCoord <;> cases blockParity ω v <;> cases pol <;> decide
  have hfilt : ((List.finRange (k + 1)).filter fun r => decide (r = (ω v).freeCoord)) =
      [(ω v).freeCoord] :=
    List.perm_singleton.1 <|
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange (k + 1)).filter _)
        (List.nodup_singleton _)).2 (by simp)
  rw [forbidBlock, List.filter_map,
    List.filter_congr (q := fun r => decide (r = (ω v).freeCoord)) fun r _ => by
      by_cases hr : r = (ω v).freeCoord <;> simp [blockRestrict, hr],
    hfilt, List.map_singleton, hbit]
  rfl

private theorem filter_xorLiftClause_eq {V : Type*} {k : ℕ} (ω : V → BlockSample k) :
    ∀ {c : Clause V} {d : Clause (V × Fin (k + 1))},
      d ∈ xorLiftClause k c →
      (∀ l ∈ d, blockRestrict ω l.1 ≠ some l.2) →
      d.filter (fun l => decide (blockRestrict ω l.1 = none)) = c.map (projectedLiteral ω)
  | [], d, hd, _ => by
    simp only [xorLiftClause, List.mem_singleton] at hd
    subst hd
    rfl
  | (v, pol) :: rest, d, hd, hunsat => by
    simp only [xorLiftClause, List.mem_flatMap, List.mem_map, mem_xorVecs] at hd
    obtain ⟨a, ha, d', hd', rfl⟩ := hd
    rw [List.filter_append,
      filter_forbidBlock_eq ω v pol ha fun l hl => hunsat l (List.mem_append_left _ hl),
      filter_xorLiftClause_eq ω hd' fun l hl => hunsat l (List.mem_append_right _ hl)]
    rfl

/-- Every clause of `(xorLiftCNF k φ).restrictBy (blockRestrict ω)` is the projected image of some
clause of `φ`. -/
theorem mem_restrictBy_xorLiftCNF {V : Type*} {k : ℕ} {φ : CNF V} (ω : V → BlockSample k)
    {c' : Clause (V × Fin (k + 1))} (hc' : c' ∈ (xorLiftCNF k φ).restrictBy (blockRestrict ω)) :
    ∃ c ∈ φ, c' = c.map (projectedLiteral ω) := by
  obtain ⟨d, hd, hunsat, rfl⟩ := CNF.mem_restrictBy.1 hc'
  obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.1 hd
  exact ⟨c, hc, filter_xorLiftClause_eq ω hd' hunsat⟩

private abbrev liftDuplicatorMem {V : Type*} [DecidableEq V] {k W : ℕ} {φ : CNF V}
    (S : CNF.DuplicatorStrategy φ W) (ω : V → BlockSample k)
    (τ : V × Fin (k + 1) → Bool) (d : Finset (V × Fin (k + 1))) : Prop :=
  d.card ≤ W ∧ S.Mem (projectAssign ω τ) (d.image Prod.fst)

/-- Deterministic `DuplicatorStrategy` preservation under every block-projecting restriction. -/
def liftDuplicatorStrategy {V : Type*} [DecidableEq V] {k W : ℕ} {φ : CNF V}
    (S : CNF.DuplicatorStrategy φ W) (ω : V → BlockSample k) :
    CNF.DuplicatorStrategy ((xorLiftCNF k φ).restrictBy (blockRestrict ω)) W where
  Mem := liftDuplicatorMem S ω
  nonempty := by
    obtain ⟨σ, d, hSd⟩ := S.nonempty
    refine ⟨fun p => xor (blockParity ω p.1) (σ p.1), d.image fun v => (v, (ω v).freeCoord),
      Finset.card_image_le.trans (S.card_le hSd), ?_⟩
    have himg : (d.image fun v => (v, (ω v).freeCoord)).image Prod.fst = d := by
      ext v
      simp
    have heq : projectAssign ω (fun p => xor (blockParity ω p.1) (σ p.1)) = σ :=
      funext fun v => Bool.bne_self_left _ _
    rwa [himg, heq]
  card_le h := h.1
  restrict h hed :=
    ⟨(Finset.card_le_card hed).trans h.1, S.restrict h.2 (Finset.image_subset_image hed)⟩
  extend {τ d} h hlt p := by
    obtain ⟨σ', hσ'_agree, hS'⟩ := S.extend h.2 (Finset.card_image_le.trans_lt hlt) p.1
    let τ' : V × Fin (k + 1) → Bool := fun q =>
      if q ∈ d then τ q else xor (blockParity ω q.1) (σ' q.1)
    refine ⟨τ', fun x hx => by simp [τ', hx], (Finset.card_insert_le _ _).trans hlt, ?_⟩
    rw [Finset.image_insert]
    have hfun_eq : projectAssign ω τ' = σ' := funext fun u => by
      by_cases hmem : (u, (ω u).freeCoord) ∈ d
      · simp only [projectAssign, τ', hmem, ↓reduceIte]
        exact (hσ'_agree u (Finset.mem_image.2 ⟨_, hmem, rfl⟩)).symm
      · simp only [projectAssign, τ', hmem, ↓reduceIte]
        exact Bool.bne_self_left _ _
    rwa [hfun_eq]
  not_falsifies h c' hc' hf := by
    obtain ⟨c, hc, rfl⟩ := mem_restrictBy_xorLiftCNF ω hc'
    refine S.not_falsifies h.2 c hc fun l hl => ?_
    have hfl := hf (projectedLiteral ω l) (List.mem_map.2 ⟨l, hl, rfl⟩)
    refine ⟨Finset.mem_image.2 ⟨(l.1, (ω l.1).freeCoord), hfl.1, rfl⟩, fun heq => hfl.2 ?_⟩
    simp only [projectedLiteral]
    rw [← heq]
    exact (Bool.bne_self_left _ _).symm

/-! ### `blockProb` calculus -/

section BlockProb

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Pointwise-equivalent events have equal `blockProb`. -/
lemma blockProb_eq_of_iff {P Q : (V → BlockSample k) → Prop} (hPQ : ∀ ω, P ω ↔ Q ω) :
    blockProb P = blockProb Q :=
  congrArg blockProb (funext fun ω => propext (hPQ ω))

/-- Monotonicity of `blockProb` under pointwise implication. -/
lemma blockProb_mono {P Q : (V → BlockSample k) → Prop} (hPQ : ∀ ω, P ω → Q ω) :
    blockProb P ≤ blockProb Q :=
  ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono hPQ)

private lemma blockProb_eq_one_of_forall {P : (V → BlockSample k) → Prop} (h : ∀ ω, P ω) :
    blockProb P = 1 := by
  rw [blockProb, Set.eq_univ_iff_forall.mpr h, PMF.toOuterMeasure_apply, Set.indicator_univ,
    PMF.tsum_coe, ENNReal.toReal_one]

/-- An impossible event has `blockProb = 0`. -/
lemma blockProb_eq_zero_of_not {P : (V → BlockSample k) → Prop} (h : ∀ ω, ¬ P ω) :
    blockProb P = 0 := by
  simp [blockProb, Set.eq_empty_iff_forall_notMem.mpr h]

private lemma blockProb_not (P : (V → BlockSample k) → Prop) :
    blockProb (fun ω => ¬ P ω) = 1 - blockProb P :=
  Probability.PMF.toOuterMeasure_toReal_compl
    (Probability.PMF.uniformOfFintype (V → BlockSample k)) {ω | P ω}

private lemma blockProb_and_of_disjoint {S T : Finset V} (hST : Disjoint S T)
    {P Q : (V → BlockSample k) → Prop}
    (hP : ∀ ω₁ ω₂, (∀ v ∈ S, ω₁ v = ω₂ v) → (P ω₁ ↔ P ω₂))
    (hQ : ∀ ω₁ ω₂, (∀ v ∈ T, ω₁ v = ω₂ v) → (Q ω₁ ↔ Q ω₂)) :
    blockProb (fun ω => P ω ∧ Q ω) = blockProb P * blockProb Q := by
  simp only [blockProb, ← Probability.PMF.pi_uniformOfFintype]
  rw [Set.ofPred_and,
    Probability.PMF.toOuterMeasure_pi_inter_eq_mul _ (Finset.disjoint_coe.mpr hST)
      (fun _ _ h => propext (hP _ _ h)) (fun _ _ h => propext (hQ _ _ h)),
    ENNReal.toReal_mul]

/-- Finite union bound for `blockProb`. -/
lemma blockProb_exists_le {ι : Type*} [Fintype ι] (P : ι → (V → BlockSample k) → Prop) :
    blockProb (fun ω => ∃ a, P a ω) ≤ ∑ a : ι, blockProb (P a) := by
  unfold blockProb
  rw [Set.ofPred_exists]
  simpa only [Finset.mem_univ, Set.iUnion_true] using
    Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
      (Probability.PMF.uniformOfFintype _) Finset.univ fun a => {ω | P a ω}

/-- Any event of probability `< 1` fails on at least one outcome `ω`. -/
lemma exists_not_of_blockProb_lt_one {P : (V → BlockSample k) → Prop}
    (hlt : blockProb P < 1) : ∃ ω : V → BlockSample k, ¬ P ω := by
  by_contra hnone
  push Not at hnone
  linarith [blockProb_eq_one_of_forall hnone]

end BlockProb

/-! ### Block-disjoint term satisfaction probability -/

/-- The set of blocks `v : V` touched by a term `t : Term (V × Fin (k + 1))`. -/
private abbrev termBlocks {V : Type*} [DecidableEq V] {k : ℕ}
    (t : Term (V × Fin (k + 1))) : Finset V :=
  SBI.termKeys (fun l => l.1.1) t

private lemma termSatBy_congr_blocks {V : Type*} [DecidableEq V] {k : ℕ}
    {t : Term (V × Fin (k + 1))} {ω₁ ω₂ : V → BlockSample k}
    (h : ∀ v ∈ termBlocks t, ω₁ v = ω₂ v) :
    SBI.termSatisfiedBy (blockRestrict ω₁) t ↔ SBI.termSatisfiedBy (blockRestrict ω₂) t := by
  refine forall₂_congr fun l hl => ?_
  simp [blockRestrict, h l.1.1 (List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩))]

private lemma card_goodBlockSample {k : ℕ} (coords : Finset (Fin (k + 1)))
    (reqBit : Fin (k + 1) → Bool)
    [d : DecidablePred (fun s : BlockSample k =>
      s.freeCoord ∉ coords ∧ ∀ r ∈ coords, s.bits r = reqBit r)] :
    (@Finset.filter (BlockSample k)
      (fun s => s.freeCoord ∉ coords ∧ ∀ r ∈ coords, s.bits r = reqBit r) d Finset.univ).card =
      (k + 1 - coords.card) * 2 ^ (k + 1 - coords.card) := by
  classical
  let R0 : Finset (Fin (k + 1)) := Finset.univ \ coords
  rw [← Fintype.card_subtype]
  have e : {s : BlockSample k // s.freeCoord ∉ coords ∧ ∀ r ∈ coords, s.bits r = reqBit r} ≃
      R0 × (R0 → Bool) :=
    { toFun := fun ⟨s, hs⟩ =>
        (⟨s.freeCoord, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hs.1⟩⟩, fun r => s.bits r.val)
      invFun := fun ⟨f, b⟩ =>
        ⟨⟨f.val, fun r => if h : r ∈ coords then reqBit r else
          b ⟨r, Finset.mem_sdiff.2 ⟨Finset.mem_univ r, h⟩⟩⟩,
          (Finset.mem_sdiff.1 f.property).2, fun r hr => by simp [hr]⟩
      left_inv := fun ⟨s, hs⟩ => Subtype.ext (BlockSample.ext rfl (funext fun r => by
        dsimp only
        split_ifs with h
        · exact (hs.2 r h).symm
        · rfl))
      right_inv := fun ⟨f, b⟩ => Prod.ext (Subtype.ext rfl) (funext fun r => by
        simp [(Finset.mem_sdiff.1 r.property).2]) }
  simp [Fintype.card_congr e, R0]

private lemma singleBlock_ratio_ge {k m : ℕ} (hm : m ≤ k) :
    (1 / (2 * (k + 1) : ℝ)) ^ m ≤
      ((k + 1 - m : ℕ) : ℝ) * ((2 ^ (k + 1 - m) : ℕ) : ℝ) /
        (((k + 1 : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)) := by
  by_cases h0 : m = 0
  · simp only [h0, pow_zero, Nat.sub_zero]
    rw [div_self (by positivity)]
  · rw [one_div, inv_pow, le_div_iff₀ (by positivity), ← div_eq_inv_mul,
      div_le_iff₀ (by positivity)]
    have hnat : (k + 1) * 2 ^ (k + 1) ≤ (k + 1 - m) * 2 ^ (k + 1 - m) * (2 * (k + 1)) ^ m := by
      rw [show 2 ^ (k + 1) = 2 ^ (k + 1 - m) * 2 ^ m by
        rw [← pow_add, Nat.sub_add_cancel (by omega)], mul_pow]
      have h1 := Nat.mul_le_mul (by omega : 1 ≤ k + 1 - m) (Nat.le_self_pow h0 (k + 1))
      have h2 := Nat.mul_le_mul_right (2 ^ (k + 1 - m) * 2 ^ m) h1
      linarith
    have hR : ((k + 1 : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) ≤
        ((k + 1 - m : ℕ) : ℝ) * ((2 ^ (k + 1 - m) : ℕ) : ℝ) *
          ((2 * (k + 1) : ℕ) : ℝ) ^ m := by exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hR

private lemma blockProb_termSatBy_ge {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (t : Term (V × Fin (k + 1))) (hnd : (t.map Prod.fst).Nodup) (hlen : t.length ≤ k) :
    (1 / (2 * (k + 1) : ℝ)) ^ t.length ≤ blockProb (fun ω => SBI.termSatisfiedBy (blockRestrict
      ω) t) := by
  classical
  let tf (v : V) : Finset (Literal (V × Fin (k + 1))) := t.toFinset.filter fun l => l.1.1 = v
  let coords (v : V) : Finset (Fin (k + 1)) := (tf v).image fun l => l.1.2
  let reqBit (v : V) (r : Fin (k + 1)) : Bool :=
    if h : ∃ l ∈ tf v, l.1.2 = r then h.choose.2 else false
  let E (v : V) : Set (BlockSample k) :=
    {s | s.freeCoord ∉ coords v ∧ ∀ r ∈ coords v, s.bits r = reqBit v r}
  have hinj : ∀ l₁ ∈ t, ∀ l₂ ∈ t, l₁.1 = l₂.1 → l₁ = l₂ :=
    (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnd)).1 hnd
  have hreq : ∀ l ∈ t, reqBit l.1.1 l.1.2 = l.2 := fun l hl => by
    have hltf : l ∈ tf l.1.1 := Finset.mem_filter.2 ⟨List.mem_toFinset.2 hl, rfl⟩
    have hex : ∃ l' ∈ tf l.1.1, l'.1.2 = l.1.2 := ⟨l, hltf, rfl⟩
    simp only [reqBit, hex, ↓reduceDIte]
    have h1 := Finset.mem_filter.1 hex.choose_spec.1
    exact congrArg Prod.snd (hinj _ (List.mem_toFinset.1 h1.1) l hl
      (Prod.ext h1.2 hex.choose_spec.2))
  have hsat_iff (ω : V → BlockSample k) :
      SBI.termSatisfiedBy (blockRestrict ω) t ↔
        ∀ l ∈ t, l.1.2 ≠ (ω l.1.1).freeCoord ∧ (ω l.1.1).bits l.1.2 = l.2 :=
    forall₂_congr fun l _ => by
      simp only [blockRestrict]
      split_ifs <;> simp_all
  have hset : {ω : V → BlockSample k | SBI.termSatisfiedBy (blockRestrict ω) t} =
      {ω | ∀ v, ω v ∈ E v} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hsat_iff, E, coords, tf, Finset.mem_image, Finset.mem_filter,
      List.mem_toFinset]
    constructor
    · intro hsat v
      refine ⟨fun ⟨l, ⟨hl, hlv⟩, hr⟩ => (hsat l hl).1 (hlv ▸ hr), ?_⟩
      rintro r ⟨l, ⟨hl, rfl⟩, rfl⟩
      rw [hreq l hl]
      exact (hsat l hl).2
    · intro hE l hl
      refine ⟨fun h => (hE l.1.1).1 ⟨l, ⟨hl, rfl⟩, h⟩, ?_⟩
      rw [← hreq l hl]
      exact (hE l.1.1).2 l.1.2 ⟨l, ⟨hl, rfl⟩, rfl⟩
  have hcard_eq (v : V) : (coords v).card = (tf v).card :=
    Finset.card_image_of_injOn fun l₁ h₁ l₂ h₂ heq => by
      simp only [Finset.mem_coe, tf, Finset.mem_filter, List.mem_toFinset] at h₁ h₂
      exact hinj l₁ h₁.1 l₂ h₂.1 (Prod.ext (h₁.2.trans h₂.2.symm) heq)
  have hsum : ∑ v : V, (coords v).card = t.length := by
    simp only [hcard_eq, tf]
    rw [Finset.sum_card_fiberwise_eq_card_filter,
      Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _,
      List.toFinset_card_of_nodup (List.Nodup.of_map _ hnd)]
  rw [blockProb, hset, ← Probability.PMF.pi_uniformOfFintype,
    Probability.PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod, ← hsum,
    ← Finset.prod_pow_eq_pow_sum]
  gcongr with v _
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [E, Set.mem_ofPred_eq]
  rw [card_goodBlockSample, card_blockSample, Nat.cast_mul, Nat.cast_mul]
  have hle : (coords v).card ≤ k :=
    ((Finset.single_le_sum (f := fun u => (coords u).card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)).trans_eq hsum).trans hlen
  exact singleBlock_ratio_ge hle

/-- For pairwise block-disjoint terms `ts`, each of length `≤ j ≤ k`, the probability that none is
satisfied is at most `(1 - (1 / (2 * (k + 1))) ^ j) ^ ts.length`. -/
lemma blockProb_forall_not_termSatBy_le {V : Type*} [Fintype V] [DecidableEq V] {k j : ℕ}
    (hj : j ≤ k) (ts : List (Term (V × Fin (k + 1))))
    (htspec : ∀ t ∈ ts, (t.map Prod.fst).Nodup ∧ t.length ≤ j)
    (hpw : ts.Pairwise fun t₁ t₂ =>
      Disjoint (SBI.termKeys (fun ((v, _), _) => v) t₁)
        (SBI.termKeys (fun ((v, _), _) => v) t₂)) :
    blockProb (fun ω => ∀ t ∈ ts, ¬ SBI.termSatisfiedBy (blockRestrict ω) t) ≤
      (1 - (1 / (2 * (k + 1) : ℝ)) ^ j) ^ ts.length := by
  classical
  induction ts with
  | nil =>
    rw [blockProb_eq_one_of_forall fun _ _ h => absurd h List.not_mem_nil]
    simp
  | cons t rest ih =>
    rw [List.pairwise_cons] at hpw
    have hdisj : Disjoint (termBlocks t) (rest.toFinset.biUnion termBlocks) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun u hu => hpw.1 u (List.mem_toFinset.1 hu)
    rw [blockProb_eq_of_iff (fun _ => List.forall_mem_cons),
      blockProb_and_of_disjoint hdisj
        (fun _ _ h => not_congr (termSatBy_congr_blocks h))
        (fun _ _ hω => forall₂_congr fun u hu => not_congr (termSatBy_congr_blocks fun v hv =>
          hω v (Finset.mem_biUnion.2 ⟨u, List.mem_toFinset.2 hu, hv⟩))),
      blockProb_not, List.length_cons, pow_succ']
    have hq_le1 : (1 / (2 * (k + 1) : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1)))
    have hts := htspec t List.mem_cons_self
    have hsat_ge : (1 / (2 * (k + 1) : ℝ)) ^ j ≤
        blockProb (fun ω => SBI.termSatisfiedBy (blockRestrict ω) t) :=
      (pow_le_pow_of_le_one (by positivity) hq_le1 hts.2).trans
        (blockProb_termSatBy_ge t hts.1 (hts.2.trans hj))
    have h2 := ih (fun u hu => htspec u (List.mem_cons_of_mem t hu)) hpw.2
    have hle1 : (1 / (2 * (k + 1) : ℝ)) ^ j ≤ 1 := pow_le_one₀ (by positivity) hq_le1
    exact mul_le_mul (by linarith) h2 ENNReal.toReal_nonneg (by linarith)

/-! ### Block-cover substitution and decision-tree query lifting -/

/-- Substitute an assignment `α : B → Fin (k + 1) → Bool` to all blocks in `B`. -/
def substBlocks {V : Type*} [DecidableEq V] {k : ℕ}
    (F : DNF (V × Fin (k + 1))) (B : Finset V) (α : B → Fin (k + 1) → Bool) :
    DNF (V × Fin (k + 1)) :=
  F.filterMap fun t =>
    if ∀ l ∈ t, match l with | ((v, r), b) => ∀ h : v ∈ B, α ⟨v, h⟩ r = b then
      some (t.filter fun ((v, _), _) => decide (v ∉ B))
    else
      none

/-- Substituting a hitting block set `B` reduces DNF term width by at least `1`. -/
lemma substBlocks_termWidth_le {V : Type*} [DecidableEq V] {k j : ℕ}
    {F : DNF (V × Fin (k + 1))} {B : Finset V}
    (hj : ∀ t ∈ F, t.length ≤ j + 1)
    (hcov : ∀ t ∈ F, ∃ l ∈ t, match l with | ((v, _), _) => v ∈ B)
    (α : B → Fin (k + 1) → Bool) :
    DNF.termWidth (substBlocks F B α) ≤ j := by
  rw [DNF.termWidth_le_iff]
  intro t' ht'
  obtain ⟨t, htF, hspec⟩ := List.mem_filterMap.1 ht'
  split_ifs at hspec with hok
  · cases hspec
    obtain ⟨l, hl, hlB⟩ := hcov t htF
    have hlt : (t.filter fun x => decide (x.1.1 ∉ B)).length < t.length :=
      List.length_filter_lt_length_iff_exists.2 ⟨l, hl, by simp [hlB]⟩
    exact (List.toFinset_card_le _).trans (Nat.le_of_lt_succ (hlt.trans_le (hj t htF)))

private lemma eval_substBlocks {V : Type*} [DecidableEq V] {k : ℕ}
    (F : DNF (V × Fin (k + 1))) (B : Finset V) (α : B → Fin (k + 1) → Bool)
    {x : V × Fin (k + 1) → Bool} (hx : ∀ v (hv : v ∈ B) r, x (v, r) = α ⟨v, hv⟩ r) :
    (substBlocks F B α).eval x = F.eval x := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨t', ht', hev'⟩
    obtain ⟨t, htF, hspec⟩ := List.mem_filterMap.1 ht'
    split_ifs at hspec with hok
    · cases hspec
      refine ⟨t, htF, (Term.eval_eq_true_iff x t).2 fun l hl => ?_⟩
      by_cases hlB : l.1.1 ∈ B
      · rw [hx l.1.1 hlB l.1.2, hok l hl hlB]
      · exact (Term.eval_eq_true_iff x _).1 hev' l (List.mem_filter.2 ⟨hl, by simp [hlB]⟩)
  · rintro ⟨t, htF, hev⟩
    have hok : ∀ l ∈ t, ∀ h : l.1.1 ∈ B, α ⟨l.1.1, h⟩ l.1.2 = l.2 := fun l hl h => by
      rw [← hx l.1.1 h l.1.2]
      exact (Term.eval_eq_true_iff x t).1 hev l hl
    refine ⟨t.filter fun l => decide (l.1.1 ∉ B),
      List.mem_filterMap.2 ⟨t, htF, ite_eq_left_iff.2 fun h => absurd hok h⟩,
      (Term.eval_eq_true_iff x _).2 fun l hl =>
        (Term.eval_eq_true_iff x t).1 hev l (List.mem_filter.1 hl).1⟩

private def queryBlocks {V : Type*} [DecidableEq V] {k : ℕ} (ω : V → BlockSample k) :
    List V → ((V → Fin (k + 1) → Bool) → DecisionTree (V × Fin (k + 1)) Bool) →
      (V → Fin (k + 1) → Bool) → DecisionTree (V × Fin (k + 1)) Bool
  | [], leafTree, acc => leafTree acc
  | v :: rest, leafTree, acc =>
    let r₀ := (ω v).freeCoord
    let row (b : Bool) : Fin (k + 1) → Bool := fun r => if r = r₀ then b else (ω v).bits r
    DecisionTree.node (v, r₀)
      (queryBlocks ω rest leafTree (Function.update acc v (row false)))
      (queryBlocks ω rest leafTree (Function.update acc v (row true)))

private lemma depth_queryBlocks_le {V : Type*} [DecidableEq V] {k : ℕ} (ω : V → BlockSample k)
    (h : ℕ) :
    ∀ (L : List V) (leafTree : (V → Fin (k + 1) → Bool) → DecisionTree (V × Fin (k + 1)) Bool)
      (acc : V → Fin (k + 1) → Bool),
      (∀ α, (leafTree α).depth ≤ h) →
      (queryBlocks ω L leafTree acc).depth ≤ L.length + h
  | [], leafTree, acc, hleaf => by simp [queryBlocks, hleaf acc]
  | v :: rest, leafTree, acc, hleaf => by
    simp only [queryBlocks, DecisionTree.depth, List.length_cons]
    have h0 := depth_queryBlocks_le ω h rest leafTree
      (Function.update acc v fun r => if r = (ω v).freeCoord then false else (ω v).bits r) hleaf
    have h1 := depth_queryBlocks_le ω h rest leafTree
      (Function.update acc v fun r => if r = (ω v).freeCoord then true else (ω v).bits r) hleaf
    omega

private lemma eval_queryBlocks {V : Type*} [DecidableEq V] {k : ℕ} (ω : V → BlockSample k) :
    ∀ (L : List V) (leafTree : (V → Fin (k + 1) → Bool) → DecisionTree (V × Fin (k + 1)) Bool)
      (acc : V → Fin (k + 1) → Bool) (x : V × Fin (k + 1) → Bool),
      ∃ α : V → Fin (k + 1) → Bool,
        (∀ v ∈ L, ∀ r, α v r = (blockRestrict ω).fill x (v, r)) ∧
        (∀ v ∉ L, α v = acc v) ∧
        (queryBlocks ω L leafTree acc).eval x = (leafTree α).eval x
  | [], leafTree, acc, _ => ⟨acc, by simp, fun _ _ => rfl, rfl⟩
  | v :: rest, leafTree, acc, x => by
    simp only [queryBlocks, DecisionTree.eval]
    let r₀ := (ω v).freeCoord
    let row (b : Bool) : Fin (k + 1) → Bool := fun r => if r = r₀ then b else (ω v).bits r
    obtain ⟨α, hαL, hαout, hev⟩ :=
      eval_queryBlocks ω rest leafTree (Function.update acc v (row (x (v, r₀)))) x
    refine ⟨α, fun u hu r => ?_, fun u hu => ?_, ?_⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · by_cases hur : u ∈ rest
        · exact hαL u hur r
        · rw [hαout u hur, Function.update_self]
          by_cases hr : r = r₀ <;> simp [row, hr, PartialAssignment.fill, blockRestrict, r₀]
      · exact hαL u hu r
    · rw [hαout u fun h => hu (List.mem_cons_of_mem v h),
        Function.update_of_ne fun h : u = v => hu (h ▸ List.mem_cons_self)]
    · cases hx : x (v, r₀) <;> simpa only [hx, Bool.cond_false, Bool.cond_true] using hev

/-- Lifting shallow decision trees across every assignment to a hitting block set `B` of size
`≤ c` adds at most `c` queries. -/
lemma hasShallowTree_of_blockCover {V : Type*} [DecidableEq V] {k c h : ℕ}
    {F : DNF (V × Fin (k + 1))} {ω : V → BlockSample k} {B : Finset V} (hBcard : B.card ≤ c)
    (hall : ∀ α : B → Fin (k + 1) → Bool,
      SBI.HasShallowTree (substBlocks F B α) (blockRestrict ω) h) :
    SBI.HasShallowTree F (blockRestrict ω) (c + h) := by
  choose T hTd hTc using hall
  let leafTree : (V → Fin (k + 1) → Bool) → DecisionTree (V × Fin (k + 1)) Bool :=
    fun acc => T fun v => acc v.val
  refine ⟨queryBlocks ω B.toList leafTree (fun _ _ => false), ?_, fun x => ?_⟩
  · have hdepth := depth_queryBlocks_le ω h B.toList leafTree (fun _ _ => false)
      fun acc => hTd (fun v => acc v.val)
    rw [Finset.length_toList] at hdepth
    exact hdepth.trans (Nat.add_le_add_right hBcard h)
  · obtain ⟨α, hαL, -, hev⟩ := eval_queryBlocks ω B.toList leafTree (fun _ _ => false) x
    rw [hev, hTc (fun v => α v.val) x]
    exact eval_substBlocks F B (fun v => α v.val) fun v hv r =>
      (hαL v (Finset.mem_toList.2 hv) r).symm

end Cslib.Logic.PL.ResKHierarchy.Internal
