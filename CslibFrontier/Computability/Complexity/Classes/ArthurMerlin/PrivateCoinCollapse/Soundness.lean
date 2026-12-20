/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.SoundnessBatch
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the 2-message private-coin decoupled interactive protocol

Completes uniform soundness `soundness_acceptCount_le` for
`Cslib.Complexity.PrivateCoinCollapse.InstanceSpec`: conditions on `Msg_{-b}` (hiding `i_b`, `r_b`,
and `u_b^rev`) to bound the Batch-B heavy-query guessing rate `𝔼[W_b^heavy] ≤ 2 · 2^(-24)`, applies
Markov's inequality and the Batch-A/`U_b` concentration bounds from `SoundnessBatch`, and concludes
that every deterministic prover is accepted on at most `1 / 3` of all coins.

All definitions and theorems in this module are original formalizations.
-/

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Generic finite Markov and product marginal helpers -/

private lemma markov_dens_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ)
    (hf0 : ∀ ω, 0 ≤ f ω) {c M : ℝ} (hc : 0 < c)
    (hexp : (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ) ≤ M) [DecidablePred fun ω => c ≤ f ω] :
    (Finset.dens {ω : Ω | c ≤ f ω} : ℝ) ≤ M / c := by
  let S : Finset Ω := Finset.univ.filter fun ω => c ≤ f ω
  have hmark : (#S : ℝ) * c ≤ ∑ ω : Ω, f ω := by
    calc (#S : ℝ) * c = ∑ _ω ∈ S, c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ S, f ω := Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω : Ω, f ω := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun ω _ _ => hf0 ω
  have hc0 : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv := div_le_div_of_nonneg_right hmark hc0.le
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
  change (#S : ℝ) / (Fintype.card Ω : ℝ) ≤ M / c
  rw [le_div_iff₀ hc]
  calc (#S : ℝ) / (Fintype.card Ω : ℝ) * c
      = (#S : ℝ) * c / (Fintype.card Ω : ℝ) := by ring
    _ ≤ (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ) := hdiv
    _ ≤ M := hexp

private lemma dens_prod_fst_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Nonempty Ω₂] {P₁ : Ω₁ → Prop} [DecidablePred P₁]
    [DecidablePred fun p : Ω₁ × Ω₂ => P₁ p.1] {δ : ℝ}
    (h1 : (Finset.dens {x : Ω₁ | P₁ x} : ℝ) ≤ δ) :
    (Finset.dens {p : Ω₁ × Ω₂ | P₁ p.1} : ℝ) ≤ δ := by
  have hc2 : (Fintype.card Ω₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : #{p : Ω₁ × Ω₂ | P₁ p.1} = #{x : Ω₁ | P₁ x} * Fintype.card Ω₂ := by
    rw [show Finset.univ.filter (fun p : Ω₁ × Ω₂ => P₁ p.1) =
        (Finset.univ.filter P₁) ×ˢ (Finset.univ : Finset Ω₂) from by
      ext ⟨_, _⟩; simp [Finset.mem_product]]
    simp
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    Fintype.card_prod, Nat.cast_mul, hcard, Nat.cast_mul, mul_div_mul_right _ _ hc2]
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast] at h1
  exact h1

private lemma dens_prod_snd_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Nonempty Ω₁] {P₂ : Ω₂ → Prop} [DecidablePred P₂]
    [DecidablePred fun p : Ω₁ × Ω₂ => P₂ p.2] {δ : ℝ}
    (h2 : (Finset.dens {y : Ω₂ | P₂ y} : ℝ) ≤ δ) :
    (Finset.dens {p : Ω₁ × Ω₂ | P₂ p.2} : ℝ) ≤ δ := by
  have hc1 : (Fintype.card Ω₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : #{p : Ω₁ × Ω₂ | P₂ p.2} = Fintype.card Ω₁ * #{y : Ω₂ | P₂ y} := by
    rw [show Finset.univ.filter (fun p : Ω₁ × Ω₂ => P₂ p.2) =
        (Finset.univ : Finset Ω₁) ×ˢ (Finset.univ.filter P₂) from by
      ext ⟨_, _⟩; simp [Finset.mem_product]]
    simp
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    Fintype.card_prod, Nat.cast_mul, hcard, Nat.cast_mul, mul_div_mul_left _ _ hc1]
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast] at h2
  exact h2

/-! ### Batch B `wHeavy` conditioning and expectation bound -/

private lemma sum_card_spool_queryRange (spec : InstanceSpec) :
    ∑ ys ∈ queryRange spec, #(spool spec ys) = spec.q * 2 ^ spec.m := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin spec.q × BitString spec.m)))
    (t := queryRange spec) (f := fun p : Fin spec.q × BitString spec.m => spec.Q p.1 p.2)
    (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hcard : Fintype.card (Fin spec.q × BitString spec.m) = spec.q * 2 ^ spec.m := by
    simp [Fintype.card_prod]
  rw [Finset.card_univ, hcard] at h
  exact h.symm

private lemma outerMeasure_union3_le {Ω : Type*} (μ : MeasureTheory.OuterMeasure Ω)
    (S₁ S₂ S₃ : Set Ω) :
    μ ((S₁ ∪ S₂) ∪ S₃) ≤ μ S₁ + μ S₂ + μ S₃ :=
  (MeasureTheory.measure_union_le (μ := μ) (S₁ ∪ S₂) S₃).trans
    (add_le_add (MeasureTheory.measure_union_le (μ := μ) S₁ S₂) le_rfl)

private def msg1ReplaceB {q m P : ℕ} (msg : Msg1 q m P) (b : Fin (paramNB q))
    (val : Option ((List Bool × ℕ) × List Bool × List Bool)) : Msg1 q m P :=
  { piHatNums := msg.piHatNums
    j := msg.j
    aActive := msg.aActive
    bActive := fun b' => if b' = b then val else msg.bActive b' }

private def bWithCoord {q m P : ℕ} (b : Fin (paramNB q))
    (bc : BTrialCoins q m P)
    (bOther : ∀ _k : {x : Fin (paramNB q) // x ≠ b}, BTrialCoins q m P) :
    Fin (paramNB q) → BTrialCoins q m P :=
  (piSplitCoord (α := fun _ : Fin (paramNB q) => BTrialCoins q m P) b).symm (bc, bOther)

private lemma bWithCoord_eq {q m P : ℕ} (b : Fin (paramNB q)) (bc : BTrialCoins q m P)
    (bOther : ∀ _k : {x : Fin (paramNB q) // x ≠ b}, BTrialCoins q m P) :
    bWithCoord b bc bOther b = bc := by
  dsimp only [bWithCoord, piSplitCoord]; simp

private lemma bWithCoord_ne {q m P : ℕ} {b b' : Fin (paramNB q)} (hb' : b' ≠ b)
    (bc : BTrialCoins q m P)
    (bOther : ∀ _k : {x : Fin (paramNB q) // x ≠ b}, BTrialCoins q m P) :
    bWithCoord b bc bOther b' = bOther ⟨b', hb'⟩ := by
  dsimp only [bWithCoord, piSplitCoord]; simp [hb']

private lemma wHeavy_bWithCoord (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
    (b : Fin (paramNB spec.q)) (bc : BTrialCoins spec.q spec.m spec.P)
    (bOther : ∀ _k : {x : Fin (paramNB spec.q) // x ≠ b}, BTrialCoins spec.q spec.m spec.P)
    (m2 : Msg2 spec.q spec.m) :
    wHeavy spec ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩ m2 b =
      (isActiveHeavy spec piCoins (modIdx (paramR_pos spec.hq) jCoin)
        (spec.Q (modIdx spec.hq bc.idx) bc.rand) &&
      decide (m2.bGuess b = (modIdx spec.hq bc.idx, bc.rand))) := by
  dsimp only [wHeavy]
  simp only [bWithCoord_eq]

private def bActiveEntry (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (bc : BTrialCoins spec.q spec.m spec.P) :
    Option ((List Bool × ℕ) × List Bool × List Bool) :=
  let i_b := modIdx spec.hq bc.idx
  let r_b := bc.rand
  let ys := spec.Q i_b r_b
  if isActive spec piCoins j ys then
    let H := takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf ys)) bc.hashSeed
    let u := toeplitzMul H (embedIdx spec.q spec.m i_b r_b)
    some (ys, List.ofFn H, List.ofFn u)
  else none

private lemma msg1_eq_replaceB (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
    (b : Fin (paramNB spec.q))
    (bOther : ∀ _b' : {b' : Fin (paramNB spec.q) // b' ≠ b}, BTrialCoins spec.q spec.m spec.P)
    (ys : List Bool × ℕ)
    (ha : isActive spec piCoins (modIdx (paramR_pos spec.hq) jCoin) ys = true)
    (s : BitString (paramWH spec.q spec.m))
    (v : BitString (paramKi spec.q spec.P)) (r : BitString spec.m)
    (hys : spec.Q (modIdx spec.hq v) r = ys) :
    let j := modIdx (paramR_pos spec.hq) jCoin
    let defBC : BTrialCoins spec.q spec.m spec.P := Classical.arbitrary _
    let baseMsg := msg1OfCoins spec ⟨piCoins, jCoin, aTrials, bWithCoord b defBC bOther⟩
    let bc : BTrialCoins spec.q spec.m spec.P := ⟨v, r, s⟩
    let c : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩
    let H := takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf ys)) s
    let u := toeplitzMul H (embedIdx spec.q spec.m (modIdx spec.hq v) r)
    msg1OfCoins spec c = msg1ReplaceB baseMsg b (some (ys, List.ofFn H, List.ofFn u)) := by
  subst hys
  intro j defBC baseMsg bc c H u
  change Msg1.mk baseMsg.piHatNums baseMsg.j baseMsg.aActive
      (fun b' => bActiveEntry spec piCoins j (c.bTrials b')) =
    Msg1.mk baseMsg.piHatNums baseMsg.j baseMsg.aActive
      (fun b' => if b' = b then some (spec.Q (modIdx spec.hq v) r, List.ofFn H, List.ofFn u)
        else bActiveEntry spec piCoins j (bWithCoord b defBC bOther b'))
  refine congrArg (Msg1.mk baseMsg.piHatNums baseMsg.j baseMsg.aActive) (funext fun b' => ?_)
  by_cases hb' : b' = b
  · subst hb'
    simp only [c, ↓reduceIte]
    have hb_eq : bActiveEntry spec piCoins j (bWithCoord b' bc bOther b') =
        bActiveEntry spec piCoins j bc :=
      congrArg (bActiveEntry spec piCoins j) (bWithCoord_eq b' bc bOther)
    rw [hb_eq]
    dsimp only [bActiveEntry, bc]
    simp only [show isActive spec piCoins j (spec.Q (modIdx spec.hq v) r) = true from ha,
      ↓reduceIte, H, u]
  · simp only [c, hb', ↓reduceIte]
    exact congrArg (bActiveEntry spec piCoins j)
      ((bWithCoord_ne hb' bc bOther).trans (bWithCoord_ne hb' defBC bOther).symm)

private lemma card_wHeavy_fiber_ys_le (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
    (b : Fin (paramNB spec.q))
    (bOther : ∀ _b' : {b' : Fin (paramNB spec.q) // b' ≠ b}, BTrialCoins spec.q spec.m spec.P)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m)
    (s : BitString (paramWH spec.q spec.m)) (ys : List Bool × ℕ) (L : ℕ)
    (hL : L = ellNat spec piCoins (modIdx (paramR_pos spec.hq) jCoin) (spec.tagOf ys))
    (hact : isActiveHeavy spec piCoins (modIdx (paramR_pos spec.hq) jCoin) ys = true) :
    #{p : BitString (paramKi spec.q spec.P) × BitString spec.m |
        spec.Q (modIdx spec.hq p.1) p.2 = ys ∧
        (let c : Coins spec.q spec.m spec.P :=
          ⟨piCoins, jCoin, aTrials, bWithCoord b ⟨p.1, p.2, s⟩ bOther⟩
         wHeavy spec c (Pstar (msg1OfCoins spec c)) b = true)} ≤
      2 ^ L * (2 ^ paramKi spec.q spec.P / spec.q + 1) := by
  classical
  let j := modIdx (paramR_pos spec.hq) jCoin
  have ha : isActive spec piCoins j ys = true := by
    dsimp only [isActiveHeavy] at hact
    exact (Bool.and_eq_true _ _ |>.mp hact).1
  let defBC : BTrialCoins spec.q spec.m spec.P := Classical.arbitrary _
  let baseMsg := msg1OfCoins spec ⟨piCoins, jCoin, aTrials, bWithCoord b defBC bOther⟩
  have hL_seed : L + paramMtot spec.q spec.m - 1 ≤ paramWH spec.q spec.m :=
    hL ▸ ellNat_seed_le_WH spec piCoins j (spec.tagOf ys)
  let H := takeBits hL_seed s
  have hH_list : List.ofFn H =
      List.ofFn (takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf ys)) s) := by
    cases hL; rfl
  let G : Finset (Fin spec.q × BitString spec.m) :=
    Finset.univ.image fun u : BitString L =>
      (Pstar (msg1ReplaceB baseMsg b (some (ys, List.ofFn H, List.ofFn u)))).bGuess b
  have hG_le : #G ≤ 2 ^ L := Finset.card_image_le.trans (by simp)
  let Aset : Finset (BitString (paramKi spec.q spec.P) × BitString spec.m) :=
    Finset.univ.filter fun p =>
      spec.Q (modIdx spec.hq p.1) p.2 = ys ∧
        (let c : Coins spec.q spec.m spec.P :=
          ⟨piCoins, jCoin, aTrials, bWithCoord b ⟨p.1, p.2, s⟩ bOther⟩
         wHeavy spec c (Pstar (msg1OfCoins spec c)) b = true)
  let Fset (ir : Fin spec.q × BitString spec.m) :
      Finset (BitString (paramKi spec.q spec.P) × BitString spec.m) :=
    Finset.univ.filter fun p => modIdx spec.hq p.1 = ir.1 ∧ p.2 = ir.2
  have hsub : Aset ⊆ G.biUnion Fset := by
    intro ⟨v, r⟩ hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨_, hys, hw⟩
    dsimp only at hw
    rw [wHeavy_bWithCoord] at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    have hmsg := msg1_eq_replaceB spec piCoins jCoin aTrials b bOther ys ha s v r hys
    let u0 : BitString L := toeplitzMul H (embedIdx spec.q spec.m (modIdx spec.hq v) r)
    have hu0 : List.ofFn u0 = List.ofFn (toeplitzMul
        (takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf ys)) s)
        (embedIdx spec.q spec.m (modIdx spec.hq v) r)) := by
      dsimp only [u0]; cases hL; rfl
    have hir : (modIdx spec.hq v, r) ∈ G := by
      refine Finset.mem_image.mpr ⟨u0, Finset.mem_univ _, ?_⟩
      rw [hH_list, hu0, ← hmsg]
      exact hw.2
    exact Finset.mem_biUnion.mpr ⟨(modIdx spec.hq v, r), hir,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  have hfiber (ir : Fin spec.q × BitString spec.m) :
      #(Fset ir) ≤ 2 ^ paramKi spec.q spec.P / spec.q + 1 := by
    have hcard_le : #(Fset ir) ≤
        #{v : BitString (paramKi spec.q spec.P) | modIdx spec.hq v = ir.1} := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_)
      · simp only [Fset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1
      · simp only [Fset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
    exact hcard_le.trans (card_filter_binaryValue_mod_eq_le spec.hq ir.1)
  change #Aset ≤ _
  calc #Aset
      ≤ #(G.biUnion Fset) := Finset.card_le_card hsub
    _ ≤ ∑ ir ∈ G, #(Fset ir) := Finset.card_biUnion_le
    _ ≤ ∑ _ir ∈ G, (2 ^ paramKi spec.q spec.P / spec.q + 1) :=
        Finset.sum_le_sum fun ir _ => hfiber ir
    _ = #G * (2 ^ paramKi spec.q spec.P / spec.q + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ L * (2 ^ paramKi spec.q spec.P / spec.q + 1) := Nat.mul_le_mul_right _ hG_le

private lemma sum_Hset_two_pow_ell_mul_le (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) :
    (∑ ys ∈ (queryRange spec).filter (fun ys => isActiveHeavy spec piCoins j ys = true),
        2 ^ ellNat spec piCoins j (spec.tagOf ys)) * 2 ^ paramB spec.q ≤
      spec.q * 2 ^ spec.m := by
  let Hset : Finset (List Bool × ℕ) :=
    (queryRange spec).filter fun ys => isActiveHeavy spec piCoins j ys = true
  have hpt (ys : List Bool × ℕ) (hys : ys ∈ Hset) :
      2 ^ ellNat spec piCoins j (spec.tagOf ys) * 2 ^ paramB spec.q ≤ #(spool spec ys) := by
    have hact := (Finset.mem_filter.mp hys).2
    dsimp only [isActiveHeavy] at hact
    have hpow := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hact).2
    rwa [← pow_add]
  calc (∑ ys ∈ Hset, 2 ^ ellNat spec piCoins j (spec.tagOf ys)) * 2 ^ paramB spec.q
      = ∑ ys ∈ Hset, 2 ^ ellNat spec piCoins j (spec.tagOf ys) * 2 ^ paramB spec.q :=
          Finset.sum_mul _ _ _
    _ ≤ ∑ ys ∈ Hset, #(spool spec ys) := Finset.sum_le_sum hpt
    _ ≤ ∑ ys ∈ queryRange spec, #(spool spec ys) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = spec.q * 2 ^ spec.m := sum_card_spool_queryRange spec

private lemma card_wHeavy_slice_s_le (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
    (b : Fin (paramNB spec.q))
    (bOther : ∀ _b' : {b' : Fin (paramNB spec.q) // b' ≠ b}, BTrialCoins spec.q spec.m spec.P)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m)
    (s : BitString (paramWH spec.q spec.m)) :
    let j := modIdx (paramR_pos spec.hq) jCoin
    #{p : BitString (paramKi spec.q spec.P) × BitString spec.m |
      let c : Coins spec.q spec.m spec.P :=
        ⟨piCoins, jCoin, aTrials, bWithCoord b ⟨p.1, p.2, s⟩ bOther⟩
      wHeavy spec c (Pstar (msg1OfCoins spec c)) b = true} ≤
    (∑ ys ∈ (queryRange spec).filter (fun ys => isActiveHeavy spec piCoins j ys = true),
        2 ^ ellNat spec piCoins j (spec.tagOf ys)) *
      (2 ^ paramKi spec.q spec.P / spec.q + 1) := by
  classical
  let j := modIdx (paramR_pos spec.hq) jCoin
  let Hset : Finset (List Bool × ℕ) :=
    (queryRange spec).filter fun ys => isActiveHeavy spec piCoins j ys = true
  have hsub : Finset.univ.filter (fun p : BitString (paramKi spec.q spec.P) × BitString spec.m =>
      let c : Coins spec.q spec.m spec.P :=
        ⟨piCoins, jCoin, aTrials, bWithCoord b ⟨p.1, p.2, s⟩ bOther⟩
      wHeavy spec c (Pstar (msg1OfCoins spec c)) b = true) ⊆
      Hset.biUnion fun ys =>
        Finset.univ.filter (fun p : BitString (paramKi spec.q spec.P) × BitString spec.m =>
          spec.Q (modIdx spec.hq p.1) p.2 = ys ∧
          (let c : Coins spec.q spec.m spec.P :=
            ⟨piCoins, jCoin, aTrials, bWithCoord b ⟨p.1, p.2, s⟩ bOther⟩
           wHeavy spec c (Pstar (msg1OfCoins spec c)) b = true)) := by
    intro ⟨v, r⟩ hp
    rw [Finset.mem_filter] at hp
    have hw := hp.2; dsimp only at hw; rw [wHeavy_bWithCoord] at hw
    simp only [Bool.and_eq_true] at hw
    exact Finset.mem_biUnion.mpr ⟨spec.Q (modIdx spec.hq v) r,
      Finset.mem_filter.mpr ⟨mem_queryRange_Q spec (modIdx spec.hq v) r, hw.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hp.2⟩⟩
  calc #{p | _}
      ≤ #(Hset.biUnion fun ys => _) := Finset.card_le_card hsub
    _ ≤ ∑ ys ∈ Hset, #{p | _} := Finset.card_biUnion_le
    _ ≤ ∑ ys ∈ Hset, 2 ^ ellNat spec piCoins j (spec.tagOf ys) *
          (2 ^ paramKi spec.q spec.P / spec.q + 1) :=
        Finset.sum_le_sum fun ys hys => card_wHeavy_fiber_ys_le spec piCoins jCoin aTrials b
          bOther Pstar s ys (ellNat spec piCoins j (spec.tagOf ys)) rfl
          (Finset.mem_filter.mp hys).2
    _ = (∑ ys ∈ Hset, 2 ^ ellNat spec piCoins j (spec.tagOf ys)) *
          (2 ^ paramKi spec.q spec.P / spec.q + 1) := (Finset.sum_mul _ _ _).symm

private lemma sum_bTrial_wHeavy_eq_sum_s (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
    (b : Fin (paramNB spec.q))
    (bOther : ∀ _b' : {b' : Fin (paramNB spec.q) // b' ≠ b}, BTrialCoins spec.q spec.m spec.P)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m) :
    (∑ bc : BTrialCoins spec.q spec.m spec.P,
      (let c : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩
       (wHeavy spec c (Pstar (msg1OfCoins spec c)) b).toNat)) =
      ∑ s : BitString (paramWH spec.q spec.m),
        #{p : BitString (paramKi spec.q spec.P) × BitString spec.m |
          let c : Coins spec.q spec.m spec.P :=
            ⟨piCoins, jCoin, aTrials, bWithCoord b ⟨p.1, p.2, s⟩ bOther⟩
          wHeavy spec c (Pstar (msg1OfCoins spec c)) b = true} := by
  classical
  let eB : BTrialCoins spec.q spec.m spec.P ≃
      BitString (paramWH spec.q spec.m) ×
        (BitString (paramKi spec.q spec.P) × BitString spec.m) :=
    { toFun := fun bc => (bc.hashSeed, (bc.idx, bc.rand))
      invFun := fun p => ⟨p.2.1, p.2.2, p.1⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.sum_equiv eB _ (fun x =>
    (let c : Coins spec.q spec.m spec.P :=
      ⟨piCoins, jCoin, aTrials, bWithCoord b ⟨x.2.1, x.2.2, x.1⟩ bOther⟩
     (wHeavy spec c (Pstar (msg1OfCoins spec c)) b).toNat)) (fun ⟨_, _, _⟩ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  cases wHeavy spec ⟨piCoins, jCoin, aTrials, bWithCoord b ⟨p.1, p.2, s⟩ bOther⟩ _ b <;> rfl

private lemma card_wHeavy_slice_le (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
    (b : Fin (paramNB spec.q))
    (bOther : ∀ _b' : {b' : Fin (paramNB spec.q) // b' ≠ b}, BTrialCoins spec.q spec.m spec.P)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m) :
    (spec.q : ℝ) * (∑ bc : BTrialCoins spec.q spec.m spec.P,
        (let c : Coins spec.q spec.m spec.P :=
          ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩
         ((wHeavy spec c (Pstar (msg1OfCoins spec c)) b).toNat : ℝ))) /
        (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) ≤
      2 * (2 : ℝ)⁻¹ ^ 24 := by
  classical
  let j := modIdx (paramR_pos spec.hq) jCoin
  let Hset : Finset (List Bool × ℕ) :=
    (queryRange spec).filter fun ys => isActiveHeavy spec piCoins j ys = true
  have hsum_nat : (∑ bc : BTrialCoins spec.q spec.m spec.P,
      (let c : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩
       (wHeavy spec c (Pstar (msg1OfCoins spec c)) b).toNat)) ≤
      2 ^ paramWH spec.q spec.m *
        ((∑ ys ∈ Hset, 2 ^ ellNat spec piCoins j (spec.tagOf ys)) *
          (2 ^ paramKi spec.q spec.P / spec.q + 1)) := by
    rw [sum_bTrial_wHeavy_eq_sum_s]
    calc ∑ s : BitString (paramWH spec.q spec.m), #{p | _}
        ≤ ∑ _s : BitString (paramWH spec.q spec.m),
            ((∑ ys ∈ Hset, 2 ^ ellNat spec piCoins j (spec.tagOf ys)) *
              (2 ^ paramKi spec.q spec.P / spec.q + 1)) :=
          Finset.sum_le_sum fun s _ =>
          card_wHeavy_slice_s_le spec piCoins jCoin aTrials b bOther Pstar s
      _ = 2 ^ paramWH spec.q spec.m * _ := by simp [Finset.sum_const]
  have hsum_L := sum_Hset_two_pow_ell_mul_le spec piCoins j
  have hsum_mul_B : (∑ bc : BTrialCoins spec.q spec.m spec.P,
      (let c : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩
       (wHeavy spec c (Pstar (msg1OfCoins spec c)) b).toNat)) * 2 ^ paramB spec.q ≤
      2 ^ paramWH spec.q spec.m *
        (spec.q * 2 ^ spec.m * (2 ^ paramKi spec.q spec.P / spec.q + 1)) := by
    calc _ ≤ 2 ^ paramWH spec.q spec.m * ((∑ ys ∈ Hset, 2 ^ ellNat spec piCoins j (spec.tagOf ys)) *
            (2 ^ paramKi spec.q spec.P / spec.q + 1)) * 2 ^ paramB spec.q :=
          Nat.mul_le_mul_right _ hsum_nat
      _ = 2 ^ paramWH spec.q spec.m * ((∑ ys ∈ Hset, 2 ^ ellNat spec piCoins j (spec.tagOf ys)) *
            2 ^ paramB spec.q * (2 ^ paramKi spec.q spec.P / spec.q + 1)) := by ring
      _ ≤ 2 ^ paramWH spec.q spec.m * (spec.q * 2 ^ spec.m *
            (2 ^ paramKi spec.q spec.P / spec.q + 1)) := by gcongr
  have hq0 : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  have hdiv : ((2 ^ paramKi spec.q spec.P / spec.q : ℕ) : ℝ) ≤
      (2 : ℝ) ^ paramKi spec.q spec.P / (spec.q : ℝ) := by
    rw [le_div_iff₀ hq0]; exact_mod_cast Nat.div_mul_le_self (2 ^ paramKi spec.q spec.P) spec.q
  have hnatR : (∑ bc : BTrialCoins spec.q spec.m spec.P,
      (let c : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩
       ((wHeavy spec c (Pstar (msg1OfCoins spec c)) b).toNat : ℝ))) *
      (2 : ℝ) ^ paramB spec.q ≤
      (2 : ℝ) ^ paramWH spec.q spec.m * ((spec.q : ℝ) * (2 : ℝ) ^ spec.m *
        ((2 : ℝ) ^ paramKi spec.q spec.P / (spec.q : ℝ) + 1)) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsum_mul_B
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_add,
      Nat.cast_one] at h
    exact h.trans (by gcongr)
  have hcardB : (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) =
      (2 : ℝ) ^ paramWH spec.q spec.m * ((2 : ℝ) ^ spec.m * (2 : ℝ) ^ paramKi spec.q spec.P) := by
    rw [card_bTrialCoins, pow_add, pow_add]; push_cast; ring
  have hBpos : (0 : ℝ) < (2 : ℝ) ^ paramB spec.q := by positivity
  have hWHpos : (0 : ℝ) < (2 : ℝ) ^ paramWH spec.q spec.m := by positivity
  have hmpos : (0 : ℝ) < (2 : ℝ) ^ spec.m := by positivity
  have hKipos : (0 : ℝ) < (2 : ℝ) ^ paramKi spec.q spec.P := by positivity
  have hqKi1 : (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P ≤ 1 := by
    have := q_sq_div_two_pow_Ki_le spec.q spec.P
    have hq1 : (1 : ℝ) ≤ spec.q := by exact_mod_cast spec.hq
    nlinarith
  have halg : (1 + (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) *
      ((spec.q : ℝ) * (2 : ℝ)⁻¹ ^ paramB spec.q) *
      ((2 : ℝ) ^ paramWH spec.q spec.m * ((2 : ℝ) ^ spec.m * (2 : ℝ) ^ paramKi spec.q spec.P)) =
      (spec.q : ℝ) * ((2 : ℝ) ^ paramWH spec.q spec.m * ((spec.q : ℝ) * (2 : ℝ) ^ spec.m *
        ((2 : ℝ) ^ paramKi spec.q spec.P / (spec.q : ℝ) + 1))) / (2 : ℝ) ^ paramB spec.q := by
    rw [inv_pow]; field_simp
  have hdiv_le : (spec.q : ℝ) * (∑ bc : BTrialCoins spec.q spec.m spec.P,
      (let c : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩
       ((wHeavy spec c (Pstar (msg1OfCoins spec c)) b).toNat : ℝ))) /
      (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) ≤
      (1 + (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) *
        ((spec.q : ℝ) * (2 : ℝ)⁻¹ ^ paramB spec.q) := by
    rw [hcardB, div_le_iff₀ (by positivity), halg, le_div_iff₀ hBpos]; nlinarith
  exact hdiv_le.trans (mul_le_mul (by linarith) (q_mul_two_pow_inv_paramB_le spec.q)
    (by positivity) (by positivity))

private lemma expect_wHeavy_le (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m) :
    (∑ p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P),
      batchWHAvg spec piCoins jCoin p₂.1 p₂.2 Pstar) /
      (Fintype.card ((Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P)) : ℝ) ≤
      2 * (2 : ℝ)⁻¹ ^ 24 := by
  have hNB0 : (0 : ℝ) < paramNB spec.q := Nat.cast_pos.mpr (paramNB_pos spec.hq)
  have hA0 : (0 : ℝ) < Fintype.card (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hBT0 : (0 : ℝ) < Fintype.card (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsingle (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
      (b : Fin (paramNB spec.q)) :
      (∑ bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P,
        (spec.q : ℝ) * ((wHeavy spec ⟨piCoins, jCoin, aTrials, bTrials⟩
          (Pstar (msg1OfCoins spec ⟨piCoins, jCoin, aTrials, bTrials⟩)) b).toNat : ℝ)) /
        (Fintype.card (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) : ℝ) ≤
      2 * (2 : ℝ)⁻¹ ^ 24 :=
    avg_piSplitCoord_le _ _ b fun bOther => by
      rw [← Finset.mul_sum]
      exact card_wHeavy_slice_le spec piCoins jCoin aTrials b bOther Pstar
  have ha_avg (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) :
      (∑ bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P,
        batchWHAvg spec piCoins jCoin aTrials bTrials Pstar) /
        (Fintype.card (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) : ℝ) ≤
      2 * (2 : ℝ)⁻¹ ^ 24 := by
    have hrew : ∑ bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P,
        batchWHAvg spec piCoins jCoin aTrials bTrials Pstar =
        (∑ b : Fin (paramNB spec.q),
          ∑ bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P,
            (spec.q : ℝ) * ((wHeavy spec ⟨piCoins, jCoin, aTrials, bTrials⟩
              (Pstar (msg1OfCoins spec ⟨piCoins, jCoin, aTrials, bTrials⟩)) b).toNat : ℝ)) /
          (paramNB spec.q : ℝ) := by
      simp only [batchWHAvg, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hsum_b : ∑ b : Fin (paramNB spec.q),
        ∑ bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P,
          (spec.q : ℝ) * ((wHeavy spec ⟨piCoins, jCoin, aTrials, bTrials⟩
            (Pstar (msg1OfCoins spec ⟨piCoins, jCoin, aTrials, bTrials⟩)) b).toNat : ℝ) ≤
        (paramNB spec.q : ℝ) * ((2 * (2 : ℝ)⁻¹ ^ 24) *
        (Fintype.card (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) : ℝ)) := by
      calc ∑ b : Fin (paramNB spec.q), _
          ≤ ∑ _b : Fin (paramNB spec.q), (2 * (2 : ℝ)⁻¹ ^ 24) *
              (Fintype.card (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) : ℝ) :=
            Finset.sum_le_sum fun b _ => (div_le_iff₀ hBT0).1 (hsingle aTrials b)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_le_iff₀ hBT0, hrew, div_le_iff₀ hNB0]; nlinarith
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (mul_pos hA0 hBT0)]
  calc ∑ aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m,
        ∑ bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P,
          batchWHAvg spec piCoins jCoin aTrials bTrials Pstar
      ≤ ∑ _aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m, (2 * (2 : ℝ)⁻¹ ^ 24) *
          (Fintype.card (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) : ℝ) :=
        Finset.sum_le_sum fun aTrials _ => (div_le_iff₀ hBT0).1 (ha_avg aTrials)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma dens_filter_badWHeavy_sound_le (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m)
    [DecidablePred fun p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) =>
      50 / 1000 ≤ batchWHAvg spec piCoins jCoin p₂.1 p₂.2 Pstar] :
    (Finset.dens {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
      50 / 1000 ≤ batchWHAvg spec piCoins jCoin p₂.1 p₂.2 Pstar} : ℝ) ≤
      40 * (2 : ℝ)⁻¹ ^ 24 := by
  let f : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
      (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) → ℝ :=
    fun p₂ => batchWHAvg spec piCoins jCoin p₂.1 p₂.2 Pstar
  have hf0 : ∀ p₂, 0 ≤ f p₂ := fun p₂ => by
    dsimp only [f, batchWHAvg]
    have := spec.hq; positivity
  have hmk := markov_dens_le f hf0 (c := (50 / 1000 : ℝ)) (M := 2 * (2 : ℝ)⁻¹ ^ 24)
    (by norm_num) (expect_wHeavy_le spec piCoins jCoin Pstar)
  linarith

/-! ### Main soundness theorem -/

private noncomputable def proverRejects (spec : InstanceSpec)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m)
    (c : Coins spec.q spec.m spec.P) : Bool :=
  !(verifierAccepts spec c (Pstar (msg1OfCoins spec c)))

private lemma soundness_bad_event_subset (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (O : GoodOracleAt spec piCoins (modIdx (paramR_pos spec.hq) jCoin))
    (hgap : muACond spec O.oracle + (spec.q : ℝ) * muBCond spec O.oracle - (spec.q : ℝ) ≤ 1 / 3)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m) :
    let j := modIdx (paramR_pos spec.hq) jCoin
    {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
        ¬ (proverRejects spec Pstar ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true)} ⊆
      ({p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
          (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
          muACond spec O.oracle + 50 / 1000 ≤ batchABarAvg spec piCoins j O.oracle p₂.1} ∪
        {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
          (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
          (spec.q : ℝ) * muBCond spec O.oracle + 50 / 1000 ≤
            batchUBAvg spec piCoins j O.oracle p₂.2}) ∪
      {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
        50 / 1000 ≤ batchWHAvg spec piCoins jCoin p₂.1 p₂.2 Pstar} := by
  intro j ⟨aT, bT⟩ hnot
  rw [Set.mem_ofPred_eq] at hnot
  by_contra hnone
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnone
  let c' : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aT, bT⟩
  have hA_le : (muANum spec c' (Pstar (msg1OfCoins spec c')) : ℝ) / (paramNA spec.q : ℝ) ≤
      batchABarAvg spec piCoins j O.oracle aT := by
    have hNA0 : (0 : ℝ) < paramNA spec.q := Nat.cast_pos.mpr (paramNA_pos spec.q)
    dsimp only [muANum, batchABarAvg]
    refine div_le_div_of_nonneg_right ?_ hNA0.le
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun a _ => Nat.cast_le.mpr
      (monotoneLinear_mono _ fun i hi => tildeA_le_aBar spec c' _ O.oracle a i hi)
  have hB_le : (spec.q : ℝ) * ((muBNum spec c' (Pstar (msg1OfCoins spec c')) : ℝ) /
      (paramNB spec.q : ℝ)) ≤
      batchUBAvg spec piCoins j O.oracle bT + batchWHAvg spec piCoins jCoin aT bT Pstar := by
    have hNB0 : (0 : ℝ) < paramNB spec.q := Nat.cast_pos.mpr (paramNB_pos spec.hq)
    have hq0 : (0 : ℝ) ≤ spec.q := Nat.cast_nonneg _
    have hsum_z : (muBNum spec c' (Pstar (msg1OfCoins spec c')) : ℝ) ≤
        ∑ b, ((uB spec piCoins j O.oracle (bT b)).toNat : ℝ) +
        ∑ b, ((wHeavy spec c' (Pstar (msg1OfCoins spec c')) b).toNat : ℝ) := by
      dsimp only [muBNum]; rw [Nat.cast_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b _ => by exact_mod_cast zB_toNat_le_uB_add_wHeavy spec c' _ O b
    dsimp only [batchUBAvg, batchWHAvg]
    have hd := div_le_div_of_nonneg_right hsum_z hNB0.le
    rw [add_div] at hd; nlinarith
  have hB_lt : (spec.q : ℝ) * ((muBNum spec c' (Pstar (msg1OfCoins spec c')) : ℝ) /
      (paramNB spec.q : ℝ)) < (spec.q : ℝ) * muBCond spec O.oracle + 100 / 1000 :=
    by linarith [hB_le, hnone.1.2, hnone.2]
  have hacc_false := verifierAccepts_eq_false_of_real_bounds spec c' _
    (lt_of_le_of_lt hA_le hnone.1.1) hB_lt hgap
  apply hnot; dsimp only [proverRejects]; rw [hacc_false]; rfl

private lemma soundness_good_fiber_ge (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (hmid : GoodMid spec (piHatNum spec piCoins) (modIdx (paramR_pos spec.hq) jCoin))
    (O : GoodOracleAt spec piCoins (modIdx (paramR_pos spec.hq) jCoin))
    (hgap_raw : ((∑ r : BitString spec.m,
      (spec.F r (fun i => O.oracle (spec.Q i r))).toNat : ℕ) : ℝ) / (2 : ℝ) ^ spec.m ≤ 1 / 3)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m)
    [DecidablePred fun p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) =>
      proverRejects spec Pstar ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true] :
    (999 / 1000 : ℝ) ≤ (Finset.dens {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
      proverRejects spec Pstar ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true} : ℝ) := by
  classical
  let j := modIdx (paramR_pos spec.hq) jCoin
  have hgap : muACond spec O.oracle + (spec.q : ℝ) * muBCond spec O.oracle - (spec.q : ℝ) ≤
      1 / 3 := (muACond_add_q_mul_muBCond_eq spec O.oracle).symm ▸ hgap_raw
  have hliftA : (Finset.dens {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
      (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
      muACond spec O.oracle + 50 / 1000 ≤ batchABarAvg spec piCoins j O.oracle p₂.1} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ 24 :=
    dens_prod_fst_le
      (P₁ := fun aTrials => muACond spec O.oracle + 50 / 1000 ≤
        batchABarAvg spec piCoins j O.oracle aTrials)
      (dens_filter_badA_sound_le piCoins j O)
  have hliftUB : (Finset.dens {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
      (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
      (spec.q : ℝ) * muBCond spec O.oracle + 50 / 1000 ≤
        batchUBAvg spec piCoins j O.oracle p₂.2} : ℝ) ≤ (2 : ℝ)⁻¹ ^ 19 :=
    dens_prod_snd_le
      (P₂ := fun bTrials => (spec.q : ℝ) * muBCond spec O.oracle + 50 / 1000 ≤
        batchUBAvg spec piCoins j O.oracle bTrials)
      (dens_filter_badUB_sound_le piCoins hmid O)
  have hWH := dens_filter_badWHeavy_sound_le spec piCoins jCoin Pstar
  have hsub_bad := soundness_bad_event_subset spec piCoins jCoin O hgap Pstar
  rw [dens_eq_toOuterMeasure_uniformOfFintype] at hliftA hliftUB hWH
  have hbad_le : (Finset.dens {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
      ¬ (proverRejects spec Pstar ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true)} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ 24 + (2 : ℝ)⁻¹ ^ 19 + 40 * (2 : ℝ)⁻¹ ^ 24 := by
    rw [dens_eq_toOuterMeasure_uniformOfFintype]
    let Ω₂ := (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
      (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P)
    let μ := (PMF.uniformOfFintype Ω₂).toOuterMeasure
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩, toOuterMeasure_ne_top _ _⟩)
      ((MeasureTheory.measure_mono hsub_bad).trans (outerMeasure_union3_le μ _ _ _))
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _,
        toOuterMeasure_ne_top _ _⟩) (toOuterMeasure_ne_top _ _),
      ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] at hto
    simpa only [μ, Ω₂] using hto.trans (add_le_add (add_le_add hliftA hliftUB) hWH)
  have hgood_eq := dens_compl_eq_one_sub
    (fun p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
      (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) =>
      proverRejects spec Pstar ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true)
  have hnum : (2 : ℝ)⁻¹ ^ 24 + (2 : ℝ)⁻¹ ^ 19 + 40 * (2 : ℝ)⁻¹ ^ 24 ≤ 1 / 1000 := by norm_num
  linarith

/-- **Uniform soundness**: if every good `(piCoins, j)` admits a valid oracle witness whose
`BPP_∥` acceptance probability is at most `1 / 3`, then every deterministic prover convinces the
verifier on at most `1 / 3` of all coins. -/
theorem soundness_acceptCount_le (spec : InstanceSpec)
    (hwit : ∀ piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P,
      ∀ jCoin : BitString (paramKj spec.q),
        let j := modIdx (paramR_pos spec.hq) jCoin
        GoodPi spec piCoins → GoodMid spec (piHatNum spec piCoins) j →
          ∃ O : GoodOracleAt spec piCoins j,
            ((∑ r : BitString spec.m,
              (spec.F r (fun i => O.oracle (spec.Q i r))).toNat : ℕ) : ℝ) /
              (2 : ℝ) ^ spec.m ≤ 1 / 3)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m) :
    3 * #{c : Coins spec.q spec.m spec.P |
        verifierAccepts spec c (Pstar (msg1OfCoins spec c)) = true} ≤
      Fintype.card (Coins spec.q spec.m spec.P) := by
  classical
  have hrej : 2 * Fintype.card (Coins spec.q spec.m spec.P) ≤
      3 * #{c : Coins spec.q spec.m spec.P | proverRejects spec Pstar c = true} := by
    refine coins_two_thirds_of_good_fiber spec
      (fun p₁ p₂ => proverRejects spec Pstar ⟨p₁.1, p₁.2, p₂.1, p₂.2⟩ = true)
      (proverRejects spec Pstar) (fun _ _ h => h) (fun piCoins jCoin hpi hmid => ?_)
    obtain ⟨O, hgap_raw⟩ := hwit piCoins jCoin hpi hmid
    convert soundness_good_fiber_ge spec piCoins jCoin hmid O hgap_raw Pstar
  have hpart : #{c : Coins spec.q spec.m spec.P |
        verifierAccepts spec c (Pstar (msg1OfCoins spec c)) = true} +
      #{c : Coins spec.q spec.m spec.P | proverRejects spec Pstar c = true} =
      Fintype.card (Coins spec.q spec.m spec.P) := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Coins _ _ _)))
      (p := fun c => verifierAccepts spec c (Pstar (msg1OfCoins spec c)) = true)
    have hnot : #{c : Coins spec.q spec.m spec.P |
        ¬ (verifierAccepts spec c (Pstar (msg1OfCoins spec c)) = true)} =
        #{c : Coins spec.q spec.m spec.P | proverRejects spec Pstar c = true} := by
      refine congrArg Finset.card (Finset.ext fun c => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, proverRejects]
      cases hacc : verifierAccepts spec c (Pstar (msg1OfCoins spec c)) <;> simp [hacc]
    exact hnot ▸ hsum
  omega

end Cslib.Complexity.PrivateCoinCollapse
