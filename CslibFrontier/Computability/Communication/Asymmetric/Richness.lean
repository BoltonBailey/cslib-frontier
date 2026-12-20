/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Asymmetric.CellProbe
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Uniform

/-!
# The MNSW98 Richness Lemma and exponential asymmetric / static cell-probe lower bounds

This module formalizes the deterministic and one-sided randomized Richness Lemmas of
[Miltersen, Nisan, Safra and Wigderson, Section 3.1, Lemma 5][MiltersenNisanSafraWigderson1998],
together with their asymmetric communication and static cell-probe lower bounds for Index,
Asymmetric Set Disjointness, and Partial Match.

## Main definitions

* `Cslib.Communication.IsRich`: `(u, v)`-richness of a Boolean matrix.
* `Cslib.Communication.indexFun`, `Cslib.Communication.asymDisj`,
  `Cslib.Communication.partialMatch`: explicit hard problems for asymmetric communication and
  static data structures.

## Main results

* `Cslib.Communication.Protocol.richness_lemma`,
  `Cslib.Communication.PublicCoin.oneSided_richness_lemma`: deterministic and one-sided public-coin
  Richness Lemmas.
* `Cslib.Communication.indexFun_asym_lower_bound`,
  `Cslib.Communication.indexFun_staticCellProbe_lower_bound`: Index lower bounds.
* `Cslib.Communication.asymDisj_asym_lower_bound`,
  `Cslib.Communication.asymDisj_staticCellProbe_lower_bound`: Asymmetric Set Disjointness lower
  bounds.
* `Cslib.Communication.partialMatch_asym_lower_bound_of_disj`,
  `Cslib.Communication.partialMatch_asym_lower_bound_of_index`,
  `Cslib.Communication.partialMatch_staticCellProbe_lower_bound_of_disj`,
  `Cslib.Communication.partialMatch_staticCellProbe_lower_bound_of_index`: Partial Match lower
  bounds in both regimes.

## References

* [P. B. Miltersen, N. Nisan, S. Safra, A. Wigderson, *On Data Structures and Asymmetric
  Communication Complexity*][MiltersenNisanSafraWigderson1998]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.Probability
open scoped BigOperators

/-- A Boolean matrix `f : X → Y → Bool` is **`(u, v)`-rich** when at least `v` columns `y : Y`
each contain at least `u` `true`-entries
[Miltersen, Nisan, Safra and Wigderson, Section 3.1][MiltersenNisanSafraWigderson1998]. -/
@[expose]
def IsRich {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) (u v : ℕ) : Prop :=
  v ≤ #{y : Y | u ≤ #{x : X | f x y = true}}

/-- Doubling step for richness bounds: `(n + 1) / 2 ≤ 2 ^ k' * c` with `k' + 1 ≤ k` yields
`n ≤ 2 ^ k * c`. -/
private theorem le_two_pow_mul_of_half {n k' k c : ℕ}
    (h : (n + 1) / 2 ≤ 2 ^ k' * c) (hk : k' + 1 ≤ k) : n ≤ 2 ^ k * c := by
  nlinarith [pow_succ' 2 k' ▸ Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk,
    show n ≤ 2 * ((n + 1) / 2) by omega]

/-- Two-way pigeonhole for a finset covered by two Boolean-indexed pieces. -/
private theorem exists_bool_half_le_card {α : Type*} [DecidableEq α] {m : ℕ}
    {A : Finset α} {G : Bool → Finset α} (hm : m ≤ A.card)
    (hcov : A ⊆ G false ∪ G true) : ∃ b, (m + 1) / 2 ≤ (G b).card := by
  have := hm.trans ((card_le_card hcov).trans (card_union_le _ _))
  exact if h0 : (m + 1) / 2 ≤ (G false).card then ⟨false, h0⟩ else ⟨true, by omega⟩

/-- Sub-rectangle inductive form of the MNSW98 Richness Lemma. -/
private theorem richness_lemma_aux {X Y : Type*} (p : Protocol X Y Bool)
    (S : Finset X) (T : Finset Y) (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hrich : v ≤ (T.filter fun y => u ≤ (S.filter fun x => p.run x y = true).card).card) :
    ∃ (A : Finset X) (B : Finset Y), A ⊆ S ∧ B ⊆ T ∧
      (∀ x ∈ A, ∀ y ∈ B, p.run x y = true) ∧
      u ≤ 2 ^ p.aliceBits * A.card ∧
      v ≤ 2 ^ (p.aliceBits + p.bobBits) * B.card := by
  classical
  match p with
  | .output false =>
      obtain ⟨_, hy₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le hv hrich)
      simpa [show ¬ u ≤ 0 by omega] using (mem_filter.mp hy₀).2
  | .output true =>
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le hv hrich)
      exact ⟨S, T, subset_rfl, subset_rfl, fun _ _ _ _ => rfl,
        by simpa using (mem_filter.mp hy₀).2,
        by simpa using hrich.trans (card_filter_le _ _)⟩
  | .bob send p₀ p₁ =>
      obtain ⟨b, hb⟩ := exists_bool_half_le_card hrich
        (G := fun b => (T.filter fun y => send y = b).filter fun y =>
          u ≤ (S.filter fun x => (cond b p₁ p₀).run x y = true).card)
        fun y hy => by cases hsy : send y <;> simp_all
      obtain ⟨A, B, hAS, hBT, hacc, hA, hB⟩ :=
        richness_lemma_aux (cond b p₁ p₀) S _ u ((v + 1) / 2) hu (by omega) hb
      refine ⟨A, B, hAS, hBT.trans (filter_subset _ _),
        fun x hx y hy => by
          cases b <;> simpa [Protocol.run_bob, (mem_filter.mp (hBT hy)).2] using hacc x hx y hy,
        hA.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by cases b <;> simp))),
        le_two_pow_mul_of_half hB (by
          cases b <;> simp only [Bool.cond_false, Bool.cond_true,
            Protocol.aliceBits_bob, Protocol.bobBits_bob] <;> omega)⟩
  | .alice send p₀ p₁ =>
      obtain ⟨b, hb⟩ := exists_bool_half_le_card hrich
        (G := fun b => T.filter fun y =>
          (u + 1) / 2 ≤ ((S.filter fun x => send x = b).filter fun x =>
            (cond b p₁ p₀).run x y = true).card) fun y hy => by
          obtain ⟨c, hc⟩ := exists_bool_half_le_card (mem_filter.mp hy).2
            (G := fun c => (S.filter fun x => send x = c).filter fun x =>
              (cond c p₁ p₀).run x y = true)
            fun x hx => by cases hsx : send x <;> simp_all
          cases c <;> simp_all
      obtain ⟨A, B, hAS, hBT, hacc, hA, hB⟩ :=
        richness_lemma_aux (cond b p₁ p₀) _ T ((u + 1) / 2) ((v + 1) / 2) (by omega) (by omega) hb
      refine ⟨A, B, hAS.trans (filter_subset _ _), hBT,
        fun x hx y hy => by
          cases b <;> simpa [Protocol.run_alice, (mem_filter.mp (hAS hx)).2] using hacc x hx y hy,
        le_two_pow_mul_of_half hA (by
          cases b <;>
            simp only [Bool.cond_false, Bool.cond_true, Protocol.aliceBits_alice] <;> omega),
        le_two_pow_mul_of_half hB (by
          cases b <;> simp only [Bool.cond_false, Bool.cond_true,
            Protocol.aliceBits_alice, Protocol.bobBits_alice] <;> omega)⟩
termination_by p
decreasing_by
  all_goals cases b
  all_goals simp_wf
  all_goals omega

/-- **MNSW98 Richness Lemma** (deterministic step)
[Miltersen, Nisan, Safra and Wigderson, Section 3.1, Lemma 5 and
Appendix][MiltersenNisanSafraWigderson1998]:
if a `(u, v)`-rich Boolean function `f : X → Y → Bool` (`1 ≤ u`, `1 ≤ v`) is computed by a
deterministic `Protocol X Y Bool` `p`, then `f` contains a monochromatic `1`-rectangle `A × B`
satisfying `u ≤ 2 ^ p.aliceBits * A.card` and `v ≤ 2 ^ (p.aliceBits + p.bobBits) * B.card`. -/
theorem Protocol.richness_lemma {X Y : Type*} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hrich : IsRich f u v)
    (p : Protocol X Y Bool) (hp : ∀ x y, p.run x y = f x y) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, f x y = true) ∧
      u ≤ 2 ^ p.aliceBits * A.card ∧
      v ≤ 2 ^ (p.aliceBits + p.bobBits) * B.card := by
  obtain ⟨A, B, -, -, hacc, hA, hB⟩ := richness_lemma_aux p univ univ u v hu hv
    (by simpa only [IsRich, hp] using hrich)
  exact ⟨A, B, fun x hx y hy => (hp x y).symm.trans (hacc x hx y hy), hA, hB⟩

/-- **One-sided-error public-coin Richness Lemma**
[Miltersen, Nisan, Safra and Wigderson, Section 3.1, Lemma 5][MiltersenNisanSafraWigderson1998]:
if `μ : PublicCoin X Y Bool` uses at most `a` Alice bits and `b` Bob bits on its support, never
accepts a `false`-entry of `f`, and errs with probability at most `1 / 2` on every `true`-entry of
`(u, v)`-rich `f` (`4 ≤ u`, `4 ≤ v`), then `f` contains a monochromatic `1`-rectangle `A × B` with
`u ≤ 8 * 2 ^ a * A.card` and `v ≤ 8 * 2 ^ (a + b) * B.card`. -/
theorem PublicCoin.oneSided_richness_lemma {X Y : Type*} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {u v a b : ℕ} (hu : 4 ≤ u) (hv : 4 ≤ v) (hrich : IsRich f u v)
    (μ : PublicCoin X Y Bool)
    (hbits : ∀ p ∈ μ.support, p.aliceBits ≤ a ∧ p.bobBits ≤ b)
    (hzero : ∀ p ∈ μ.support, ∀ x y, p.run x y = true → f x y = true)
    (herr : ∀ x y, f x y = true → μ.errorProb (fun x y z => f x y = z) x y ≤ 1 / 2) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, f x y = true) ∧
      u ≤ 8 * 2 ^ a * A.card ∧
      v ≤ 8 * 2 ^ (a + b) * B.card := by
  classical
  set R : Finset Y := univ.filter fun y => u ≤ #{x : X | f x y = true}
  let Sy (y : Y) : Finset X :=
    if hy : y ∈ R then (exists_subset_card_eq (mem_filter.mp hy).2).choose else ∅
  have hSy {y : Y} (hy : y ∈ R) : Sy y ⊆ univ.filter (fun x => f x y = true) ∧ (Sy y).card = u := by
    simpa only [Sy, dite_eq_left hy] using (exists_subset_card_eq (mem_filter.mp hy).2).choose_spec
  let swapEmb : (Σ _ : Y, X) ↪ X × Y :=
    ⟨fun p => (p.2, p.1), fun _ _ h => Sigma.ext (Prod.mk.inj h).2 (heq_of_eq (Prod.mk.inj h).1)⟩
  let M : Finset (X × Y) := (R.sigma Sy).map swapEmb
  have hM_card : M.card = R.card * u := by
    rw [card_map, card_sigma, Finset.sum_congr rfl fun y hy => (hSy hy).2, sum_const, smul_eq_mul]
  have hM_true {xy} (hxy : xy ∈ M) : f xy.1 xy.2 = true := by
    rcases mem_map.mp hxy with ⟨⟨y, x⟩, hmem, rfl⟩
    exact (mem_filter.mp ((hSy (mem_sigma.mp hmem).1).1 (mem_sigma.mp hmem).2)).2
  have hM_ne : M.Nonempty :=
    Finset.card_pos.mp (hM_card ▸ Nat.mul_pos (lt_of_lt_of_le (by omega) hrich) (by omega))
  obtain ⟨p, hp_supp, hp_err⟩ := RandomizedCost.Solves.exists_distributionalError_le
    (C := Protocol.randomizedCost X Y Bool) (A := (↑M : Set (X × Y)))
    (fun xy hxy => herr xy.1 xy.2 (hM_true hxy)) (ν := PMF.uniformOfFinset M hM_ne)
    (fun xy hxy => by simpa [PMF.mem_support_uniformOfFinset_iff] using hxy)
  have hacc_count : R.card * u ≤ 2 * (M.filter fun xy => p.run xy.1 xy.2 = true).card := by
    rw [RandomizedCost.distributionalError, PMF.errorProb,
      PMF.toOuterMeasure_uniformOfFinset_toReal, div_le_iff₀ (Nat.cast_pos.mpr hM_ne.card_pos),
      filter_congr (q := fun xy => ¬ p.run xy.1 xy.2 = true) fun xy hxy => by
        simp [Protocol.randomizedCost, hM_true hxy, eq_comm (a := true)]] at hp_err
    have hfail : 2 * (M.filter fun xy => ¬ p.run xy.1 xy.2 = true).card ≤ M.card := by
      exact_mod_cast (show (2 : ℝ) * (M.filter fun xy => ¬ p.run xy.1 xy.2 = true).card ≤ M.card by
        linarith)
    have hpart := Finset.card_filter_add_card_filter_not (s := M) (fun xy => p.run xy.1 xy.2 = true)
    omega
  set G : Finset Y := R.filter fun y => u / 4 ≤ #{x : X | p.run x y = true}
  have hG_ge : v / 4 ≤ G.card := by
    have hfilt_eq : (M.filter fun xy => p.run xy.1 xy.2 = true).card =
        ∑ y ∈ R, ((Sy y).filter fun x => p.run x y = true).card := by
      rw [Finset.filter_map, card_map, ← card_sigma]
      congr 1
      ext ⟨y, x⟩
      simp only [mem_filter, mem_sigma, and_assoc]
      rfl
    have hacc_upper : ∑ y ∈ R, ((Sy y).filter fun x => p.run x y = true).card ≤
        G.card * u + R.card * (u / 4) := by
      rw [← Finset.sum_filter_add_sum_filter_not R (fun y => u / 4 ≤ #{x : X | p.run x y = true})]
      refine add_le_add
        (Finset.sum_le_card_nsmul _ _ u fun y hy =>
          (card_filter_le _ _).trans (hSy (mem_filter.mp hy).1).2.le)
        ((Finset.sum_le_card_nsmul _ _ (u / 4) fun y hy => Nat.le_of_lt (lt_of_le_of_lt
          (card_le_card (filter_subset_filter _ (subset_univ _)))
          (lt_of_not_ge (mem_filter.mp hy).2))).trans
          (Nat.mul_le_mul_right (u / 4) (card_filter_le _ _)))
    exact Nat.div_le_of_le_mul (hrich.trans
      (show R.card ≤ 4 * G.card by nlinarith [Nat.mul_div_le u 4]))
  obtain ⟨A, B, -, -, hacc, hA, hB⟩ := richness_lemma_aux p univ univ (u / 4) (v / 4) (by omega)
    (by omega) (hG_ge.trans (card_le_card fun y hy =>
      mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2⟩))
  obtain ⟨hpa, hpb⟩ := hbits p hp_supp
  have hscale {w k k' c : ℕ} (hw : 4 ≤ w) (h : w / 4 ≤ 2 ^ k * c) (hk : k ≤ k') :
      w ≤ 8 * 2 ^ k' * c := by
    nlinarith [Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk, show w ≤ 8 * (w / 4) by omega]
  exact ⟨A, B, fun x hx y hy => hzero p hp_supp x y (hacc x hx y hy),
    hscale hu hA hpa, hscale hv hB (Nat.add_le_add hpa hpb)⟩

/-! ### Richness Lemma applications: Index, Asymmetric Set Disjointness, and Partial Match -/

/-- The **Index** function on `n` bits: Alice holds `i : Fin n`, Bob holds `y : BitString n`,
output is `y i`. -/
@[expose]
def indexFun (n : ℕ) (i : Fin n) (y : BitString n) : Bool :=
  y i

/-- At least `2 ^ (n - 1)` strings in `BitString n` (`1 ≤ n`) have at least `(n + 1) / 2` `true`
bits (by the bit-flip involution `y ↦ (! ·) ∘ y`). -/
theorem indexFun_isRich {n : ℕ} (hn : 1 ≤ n) :
    IsRich (indexFun n) ((n + 1) / 2) (2 ^ (n - 1)) := by
  set H : Finset (BitString n) := univ.filter fun y => (n + 1) / 2 ≤ #{i : Fin n | y i = true}
  let flip : BitString n → BitString n := fun y i => !y i
  have hflip : Function.Involutive flip := fun y => funext fun i => Bool.not_not (y i)
  have hcov : (univ : Finset (BitString n)) ⊆ H ∪ H.image flip := fun y _ => by
    by_cases hy : y ∈ H
    · exact mem_union_left _ hy
    · refine mem_union_right _ (mem_image.mpr ⟨flip y, mem_filter.mpr ⟨mem_univ _, ?_⟩, hflip y⟩)
      have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => y i = true)
      have hcard : #{i : Fin n | flip y i = true} = #{i : Fin n | ¬ y i = true} :=
        congrArg Finset.card (Finset.filter_congr fun i _ => by simp [flip])
      simp only [H, mem_filter, mem_univ, true_and, card_univ, Fintype.card_fin] at hy hpart
      omega
  have hle := (card_le_card hcov).trans (card_union_le _ _)
  rw [card_image_of_injective _ hflip.injective] at hle
  simp only [card_univ, BitString, Fintype.card_pi, Fintype.card_bool, prod_const,
    Fintype.card_fin] at hle
  change 2 ^ (n - 1) ≤ H.card
  have : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  omega

private theorem card_le_of_bitString_fixed_on {n c : ℕ} {B : Finset (BitString n)}
    {U : Finset (Fin n)} {b₀ : Bool}
    (hB : 2 ^ (n - 1) ≤ 2 ^ c * B.card)
    (hfix : ∀ y ∈ B, ∀ i ∈ U, y i = b₀) :
    U.card ≤ c + 1 := by
  classical
  have hB_le : B.card ≤ 2 ^ (n - U.card) := by
    simpa [Fintype.card_pi, card_compl, Fintype.card_fin] using
      Fintype.card_le_of_injective (fun y : B => fun i : ↥Uᶜ => y.val i.val)
        fun y₁ y₂ h => Subtype.ext (funext fun i =>
          if hi : i ∈ U then (hfix _ y₁.prop _ hi).trans (hfix _ y₂.prop _ hi).symm
          else congrFun h ⟨i, mem_compl.mpr hi⟩)
  have h2 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp
    (hB.trans ((Nat.mul_le_mul_left _ hB_le).trans_eq (pow_add 2 c _).symm))
  have hUn : U.card ≤ n := by simpa using card_le_univ U
  omega

/-- **Asymmetric communication lower bound for Index**
(cf. [Miltersen, Nisan, Safra and Wigderson, Section 3.2,
Theorem 7][MiltersenNisanSafraWigderson1998]):
every deterministic `Protocol` computing `indexFun n` (`1 ≤ n`) satisfies
`n ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1)`. -/
theorem indexFun_asym_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (p : Protocol (Fin n) (BitString n) Bool) (hp : ∀ i y, p.run i y = indexFun n i y) :
    n ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1) := by
  obtain ⟨A, B, hacc, hA, hB⟩ :=
    p.richness_lemma (by omega) (Nat.one_le_pow _ 2 (by omega)) (indexFun_isRich hn) hp
  exact (le_two_pow_mul_of_half hA le_rfl).trans
    (Nat.mul_le_mul_left _ (card_le_of_bitString_fixed_on hB fun y hy i hi => hacc i hi y hy))

/-- **Static cell-probe lower bound for Index**: every `t`-probe `StaticCellProbe` (`0 < S`)
answering `indexFun n` (`1 ≤ n`) satisfies
`n ≤ 2 ^ (t * Nat.clog 2 S + 2) * (t * Nat.clog 2 S + t * w + 2)`. -/
theorem indexFun_staticCellProbe_lower_bound {n S w t : ℕ} (hn : 1 ≤ n) (hS : 0 < S)
    (ds : StaticCellProbe (Fin n) (BitString n) Bool S w) (hrun : ds.RunsInProbes t)
    (hds : ∀ i y, ds.eval i y = indexFun n i y) :
    n ≤ 2 ^ (t * Nat.clog 2 S + 2) * (t * Nat.clog 2 S + t * w + 2) := by
  have ha := ds.aliceBits_toProtocol_le hS t
  have hb := ds.bobBits_toProtocol_le hS t
  exact (indexFun_asym_lower_bound hn (ds.toProtocol hS t) fun i y =>
    (ds.run_toProtocol hS hrun i y).trans (hds i y)).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (by omega))

/-- **Asymmetric Set Disjointness**: Alice holds a `k`-element subset `x ⊆ Fin n`, Bob holds a
characteristic vector `y : BitString n`, output is `true` iff `∀ i ∈ x, y i = false`. -/
@[expose]
def asymDisj (n k : ℕ) (x : {s : Finset (Fin n) // s.card = k}) (y : BitString n) : Bool :=
  decide (∀ i ∈ x.val, y i = false)

/-- `asymDisj n k` is `(Nat.choose (n / 2) k, 2 ^ (n - 1))`-rich (`1 ≤ n`). -/
theorem asymDisj_isRich {n k : ℕ} (hn : 1 ≤ n) :
    IsRich (asymDisj n k) (Nat.choose (n / 2) k) (2 ^ (n - 1)) := by
  refine (indexFun_isRich hn).trans (Finset.card_le_card_of_injOn (fun y i => !y i)
    (fun y hy => mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩))
    (fun _ _ _ _ h => funext fun i => by simpa using congrFun h i))
  set Z : Finset (Fin n) := univ.filter fun i => (!y i) = false
  have himg : (univ.filter fun x : {s : Finset (Fin n) // s.card = k} =>
      asymDisj n k x (fun i => !y i) = true).image Subtype.val = Z.powersetCard k := by
    ext s
    simp only [mem_image, mem_filter, mem_univ, true_and, asymDisj, decide_eq_true_eq,
      mem_powersetCard, subset_iff, Z]
    exact ⟨fun ⟨⟨_, ht⟩, h, rfl⟩ => ⟨h, ht⟩, fun ⟨h, ht⟩ => ⟨⟨s, ht⟩, h, rfl⟩⟩
  rw [← card_image_of_injective _ Subtype.val_injective, himg, Finset.card_powersetCard]
  refine Nat.choose_le_choose k ?_
  have hcnt : Z.card = #{i : Fin n | indexFun n i y = true} :=
    congrArg Finset.card (Finset.filter_congr fun i _ => by simp [indexFun])
  have := (mem_filter.mp (mem_coe.mp hy)).2
  omega

/-- **Exponential asymmetric communication lower bound for Asymmetric Set Disjointness**
(cf. [Miltersen, Nisan, Safra and Wigderson, Section 3.3,
Theorem 9][MiltersenNisanSafraWigderson1998]):
every deterministic `Protocol` computing `asymDisj n k` (`1 ≤ n`, `k ≤ n / 2`) satisfies
`(n / 2 - k) ^ k ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k`. -/
theorem asymDisj_asym_lower_bound {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2)
    (p : Protocol {s : Finset (Fin n) // s.card = k} (BitString n) Bool)
    (hp : ∀ x y, p.run x y = asymDisj n k x y) :
    (n / 2 - k) ^ k ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k := by
  classical
  obtain ⟨A, B, hacc, hA, hB⟩ := p.richness_lemma (Nat.choose_pos hk)
    (Nat.one_le_pow _ 2 (by omega)) (asymDisj_isRich hn) hp
  set U : Finset (Fin n) := A.biUnion Subtype.val
  have hA_le_choose : A.card ≤ Nat.choose U.card k := by
    rw [← Finset.card_powersetCard, ← card_image_of_injective A Subtype.val_injective]
    exact card_le_card fun s hs => let ⟨x, hx, h⟩ := mem_image.mp hs
      h ▸ mem_powersetCard.mpr ⟨fun i hi => mem_biUnion.mpr ⟨x, hx, hi⟩, x.prop⟩
  have hU_le_ab : U.card ≤ p.aliceBits + p.bobBits + 1 :=
    card_le_of_bitString_fixed_on hB fun y hy i hi => let ⟨x, hxA, hix⟩ := mem_biUnion.mp hi
      (decide_eq_true_eq.mp (hacc x hxA y hy)) i hix
  calc (n / 2 - k) ^ k
      ≤ (n / 2 + 1 - k) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (n / 2).descFactorial k := Nat.pow_sub_le_descFactorial (n / 2) k
    _ ≤ 2 ^ p.aliceBits * U.card.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
          mul_left_comm]
        exact Nat.mul_le_mul_left _ (hA.trans (Nat.mul_le_mul_left _ hA_le_choose))
    _ ≤ 2 ^ p.aliceBits * U.card ^ k := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow U.card k)
    _ ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU_le_ab k)

/-- **Static cell-probe lower bound for Asymmetric Set Disjointness**: every `t`-probe
`StaticCellProbe` (`0 < S`) answering `asymDisj n k` (`1 ≤ n`, `k ≤ n / 2`) satisfies
`(n / 2 - k) ^ k ≤ 2 ^ (t * Nat.clog 2 S + 1) * (t * Nat.clog 2 S + t * w + 2) ^ k`. -/
theorem asymDisj_staticCellProbe_lower_bound {n k S w t : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2)
    (hS : 0 < S) (ds : StaticCellProbe {s : Finset (Fin n) // s.card = k} (BitString n) Bool S w)
    (hrun : ds.RunsInProbes t) (hds : ∀ x y, ds.eval x y = asymDisj n k x y) :
    (n / 2 - k) ^ k ≤ 2 ^ (t * Nat.clog 2 S + 1) * (t * Nat.clog 2 S + t * w + 2) ^ k := by
  have ha := ds.aliceBits_toProtocol_le hS t
  have hb := ds.bobBits_toProtocol_le hS t
  exact (asymDisj_asym_lower_bound hn hk (ds.toProtocol hS t) fun x y =>
    (ds.run_toProtocol hS hrun x y).trans (hds x y)).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ha) (Nat.pow_le_pow_left (by omega) k))

/-- **Partial Match** on `d` strings of length `m`: Alice holds a query `q : Fin m → Option Bool`
(`none` = wildcard `*`, `some b` = required bit `b`), Bob holds `D : Fin d → BitString m`,
output is `true` iff some string `D j` matches `q` on all non-wildcard coordinates
[Miltersen, Nisan, Safra and Wigderson, Section 2][MiltersenNisanSafraWigderson1998]. -/
@[expose]
def partialMatch (m d : ℕ) (q : Fin m → Option Bool) (D : Fin d → BitString m) : Bool :=
  decide (∃ j : Fin d, ∀ i : Fin m, ∀ b : Bool, q i = some b → D j i = b)

/-- **Asymmetric communication lower bound for Partial Match (disjointness regime)**: for every
`1 ≤ d`, `1 ≤ m`, `k ≤ m / 2`, every `Protocol` computing `partialMatch m d` satisfies
`(m / 2 - k) ^ k ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k`. -/
theorem partialMatch_asym_lower_bound_of_disj {m d k : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : k ≤ m / 2)
    (p : Protocol (Fin m → Option Bool) (Fin d → BitString m) Bool)
    (hp : ∀ q D, p.run q D = partialMatch m d q D) :
    (m / 2 - k) ^ k ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k := by
  let φ : {s : Finset (Fin m) // s.card = k} → (Fin m → Option Bool) :=
    fun x i => if i ∈ x.val then some false else none
  have hlb := asymDisj_asym_lower_bound hm hk (p.comap φ fun y _ => y) fun x y => by
    rw [Protocol.run_comap, hp, Bool.eq_iff_iff]
    simp only [partialMatch, asymDisj, φ, decide_eq_true_eq]
    refine ⟨fun ⟨_, hj⟩ i hi => hj i false (by simp [hi]), fun h => ⟨⟨0, hd⟩, fun i b hb => ?_⟩⟩
    split_ifs at hb with hi
    simp_all
  simpa only [Protocol.aliceBits_comap, Protocol.bobBits_comap] using hlb

/-- **Asymmetric communication lower bound for Partial Match (index regime)**: for every `1 ≤ n`
and `Nat.clog 2 n + 1 ≤ m`, every `Protocol` computing `partialMatch m n` satisfies
`n ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1)`. -/
theorem partialMatch_asym_lower_bound_of_index {m n : ℕ} (hn : 1 ≤ n) (hm : Nat.clog 2 n + 1 ≤ m)
    (p : Protocol (Fin m → Option Bool) (Fin n → BitString m) Bool)
    (hp : ∀ q D, p.run q D = partialMatch m n q D) :
    n ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1) := by
  let φ : Fin n → (Fin m → Option Bool) := fun i k =>
    if h : k.val < Nat.clog 2 n then some (BitString.indexBits i ⟨k.val, h⟩)
    else if k.val = Nat.clog 2 n then some true else none
  let ψ : BitString n → (Fin n → BitString m) := fun y j k =>
    if h : k.val < Nat.clog 2 n then BitString.indexBits j ⟨k.val, h⟩
    else if k.val = Nat.clog 2 n then y j else false
  have hlb := indexFun_asym_lower_bound hn (p.comap φ ψ) fun i y => by
    rw [Protocol.run_comap, hp, Bool.eq_iff_iff]
    simp only [partialMatch, indexFun, decide_eq_true_eq]
    refine ⟨fun ⟨j, hj⟩ => ?_, fun hyi => ⟨i, fun k b hb => ?_⟩⟩
    · obtain rfl : j = i := BitString.indexBits_injective (funext fun r => by
        simpa [ψ, r.isLt] using hj ⟨r.val, lt_of_lt_of_le r.isLt (by omega)⟩
          (BitString.indexBits i r) (by simp [φ, r.isLt]))
      simpa [ψ] using hj ⟨Nat.clog 2 n, by omega⟩ true (by simp [φ])
    · dsimp only [φ] at hb
      split_ifs at hb with hlt heq <;> cases hb
      · simp [ψ, hlt]
      · simp [ψ, heq, hyi]
  simpa only [Protocol.aliceBits_comap, Protocol.bobBits_comap] using hlb

/-- **Static cell-probe lower bound for Partial Match (disjointness regime)**. -/
theorem partialMatch_staticCellProbe_lower_bound_of_disj {m d k S w t : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : k ≤ m / 2) (hS : 0 < S)
    (ds : StaticCellProbe (Fin m → Option Bool) (Fin d → BitString m) Bool S w)
    (hrun : ds.RunsInProbes t) (hds : ∀ q D, ds.eval q D = partialMatch m d q D) :
    (m / 2 - k) ^ k ≤ 2 ^ (t * Nat.clog 2 S + 1) * (t * Nat.clog 2 S + t * w + 2) ^ k := by
  have ha := ds.aliceBits_toProtocol_le hS t
  have hb := ds.bobBits_toProtocol_le hS t
  exact (partialMatch_asym_lower_bound_of_disj hm hd hk (ds.toProtocol hS t) fun q D =>
    (ds.run_toProtocol hS hrun q D).trans (hds q D)).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ha) (Nat.pow_le_pow_left (by omega) k))

/-- **Static cell-probe lower bound for Partial Match (index regime)**. -/
theorem partialMatch_staticCellProbe_lower_bound_of_index {m n S w t : ℕ}
    (hn : 1 ≤ n) (hm : Nat.clog 2 n + 1 ≤ m) (hS : 0 < S)
    (ds : StaticCellProbe (Fin m → Option Bool) (Fin n → BitString m) Bool S w)
    (hrun : ds.RunsInProbes t) (hds : ∀ q D, ds.eval q D = partialMatch m n q D) :
    n ≤ 2 ^ (t * Nat.clog 2 S + 2) * (t * Nat.clog 2 S + t * w + 2) := by
  have ha := ds.aliceBits_toProtocol_le hS t
  have hb := ds.bobBits_toProtocol_le hS t
  exact (partialMatch_asym_lower_bound_of_index hn hm (ds.toProtocol hS t) fun q D =>
    (ds.run_toProtocol hS hrun q D).trans (hds q D)).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (by omega))

end Cslib.Communication
