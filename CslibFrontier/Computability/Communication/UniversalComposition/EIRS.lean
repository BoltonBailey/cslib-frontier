/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize
public import CslibFrontier.Computability.Communication.KRWUniversal
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Computability.Communication.UniversalComposition.CostModel
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Ring

/-!
# Unconditional GMWW17 / Koroth–Meir and EIRS01 / Håstad–Wigderson composition lower bounds

This module proves unconditional protocol leaf-count and communication-depth lower bounds for
`KWUniversalCompose f n` (`KW_f ⋄_{KRW} U_n`), `KRWUniversalCompose m n` (`U_m ⋄_{KRW} U_n`),
and `KRWIterUniversalRel [m, n]`
[EdmondsImpagliazzoRudichSgall2001, HastadWigderson1993, GavinskyMeirWeinsteinWigderson2017,
KorothMeir2018].

## Main results

* `Cslib.Communication.two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose`,
  `.two_pow_mul_formulaSize_le_mul_minLeafCount_kwUniversalCompose`:
  `2 ^ n * formulaSize f ≤ 4 * m * p.leafCount` for every protocol solving
  `KWUniversalCompose f n` [GavinskyMeirWeinsteinWigderson2017, KorothMeir2018].
* `Cslib.Communication.clog_formulaSize_add_le_ecomplexity_kwUniversalCompose`,
  `.formulaDepth_div_four_add_le_ecomplexity_kwUniversalCompose`,
  `.exists_hard_function_formulaDepth_add_le_ecomplexity_kwUniversalCompose`:
  `log₂ L(f) + n - O(log m)`, Spira `D(f)/4 + n - O(log m)`, and Shannon-hard slope-1
  `D(f) + n - O(log m)` depth lower bounds [Spira1971].
* `Cslib.Communication.exists_add_le_ecomplexity_krwUniversalCompose`,
  `.exists_add_le_ecomplexity_krwIterUniversalRel_pair`: unconditional `m + n - O(log m)` lower
  bounds on `KRWUniversalCompose m n` and `KRWIterUniversalRel [m, n]`
  [EdmondsImpagliazzoRudichSgall2001, HastadWigderson1993].

## References

* [J. Edmonds, R. Impagliazzo, S. Rudich, and J. Sgall, *Communication complexity towards lower
  bounds on circuit depth*][EdmondsImpagliazzoRudichSgall2001]
* [D. Gavinsky, O. Meir, O. Weinstein, and A. Wigderson, *Toward Better Formula Lower Bounds: The
  Composition of a Function and a Universal Relation*][GavinskyMeirWeinsteinWigderson2017]
* [J. Håstad and A. Wigderson, *Composition of the Universal Relation*][HastadWigderson1993]
* [S. Koroth and O. Meir, *Improved Composition Theorems for Functions and
  Relations*][KorothMeir2018]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.BooleanFunction Cslib.Circuits Cslib.Circuits.Boolean
open scoped Cslib.Circuits

section GMWWComposition

/-- Minimum leaf size of a De Morgan formula separating `A` (evaluating to `true`) from `B`
(evaluating to `false`). Automatically `0` whenever `A = ∅` or `B = ∅`. -/
private noncomputable def sepLeafSize {m : ℕ} (A B : Set (BitString m)) : ℕ :=
  sInf {k : ℕ | ∃ F : Formula Boolean.signature m, F.leafSize = k ∧
    (∀ x ∈ A, F.eval Boolean.interpretation x = true) ∧
    (∀ y ∈ B, F.eval Boolean.interpretation y = false)}

private theorem sepLeafSize_le {m : ℕ} {A B : Set (BitString m)} (F : Formula Boolean.signature m)
    (hA : ∀ x ∈ A, F.eval Boolean.interpretation x = true)
    (hB : ∀ y ∈ B, F.eval Boolean.interpretation y = false) :
    sepLeafSize A B ≤ F.leafSize :=
  Nat.sInf_le ⟨F, rfl, hA, hB⟩

private theorem exists_sepLeafSize_eq {m : ℕ} {A B : Set (BitString m)} (hdisj : Disjoint A B) :
    ∃ F : Formula Boolean.signature m, F.leafSize = sepLeafSize A B ∧
      (∀ x ∈ A, F.eval Boolean.interpretation x = true) ∧
      (∀ y ∈ B, F.eval Boolean.interpretation y = false) := by
  classical
  refine Nat.sInf_mem (s := {k | ∃ F : Formula Boolean.signature m, F.leafSize = k ∧
    (∀ x ∈ A, F.eval Boolean.interpretation x = true) ∧
    (∀ y ∈ B, F.eval Boolean.interpretation y = false)}) ?_
  obtain ⟨F, hF, _⟩ := exists_computes_leafSize_eq (fun x : BitString m => decide (x ∈ A))
  exact ⟨F.leafSize, F, rfl, fun x hx => by simp [hF x, hx],
    fun y hy => by simp [hF y, Set.disjoint_right.mp hdisj hy]⟩

private theorem sepLeafSize_le_sum_leaves {m : ℕ} {X' Y' Z' : Type*}
    (q : Protocol X' Y' Z') (fX : BitString m → X') (fY : BitString m → Y')
    (A B : Set (BitString m)) (hdisj : Disjoint A B) :
    sepLeafSize A B ≤ ∑ i : Fin q.leafCount,
      sepLeafSize (A ∩ {u | fX u ∈ q.leafAlice i}) (B ∩ {v | fY v ∈ q.leafBob i}) := by
  have hex (i : Fin q.leafCount) := exists_sepLeafSize_eq
    (hdisj.mono Set.inter_subset_left Set.inter_subset_left :
      Disjoint (A ∩ {u | fX u ∈ q.leafAlice i}) (B ∩ {v | fY v ∈ q.leafBob i}))
  choose Fs hL hA hB using hex
  suffices ∃ F : Formula Boolean.signature m, F.leafSize = ∑ i, (Fs i).leafSize ∧
      (∀ u, (∀ i, fX u ∈ q.leafAlice i → (Fs i).eval Boolean.interpretation u = true) →
        F.eval Boolean.interpretation u = true) ∧
      (∀ v, (∀ i, fY v ∈ q.leafBob i → (Fs i).eval Boolean.interpretation v = false) →
        F.eval Boolean.interpretation v = false) by
    obtain ⟨F, hFL, hFA, hFB⟩ := this
    exact (sepLeafSize_le F (fun u hu => hFA u fun i hi => hA i u ⟨hu, hi⟩)
      (fun v hv => hFB v fun i hi => hB i v ⟨hv, hi⟩)).trans_eq (by simp [hFL, hL])
  clear hL hA hB A B hdisj
  induction q with
  | output _ =>
    exact ⟨Fs ⟨0, Nat.zero_lt_one⟩,
      (Fin.sum_univ_one fun i : Fin 1 => (Fs i).leafSize).symm,
      fun u h => h ⟨0, Nat.zero_lt_one⟩ trivial,
      fun v h => h ⟨0, Nat.zero_lt_one⟩ trivial⟩
  | alice send q₀ q₁ ih₀ ih₁ =>
    obtain ⟨F₀, hL₀, hA₀, hB₀⟩ := ih₀ (Fs ∘ Fin.castAdd _)
    obtain ⟨F₁, hL₁, hA₁, hB₁⟩ := ih₁ (Fs ∘ Fin.natAdd _)
    refine ⟨F₀.or F₁, ?_, fun u h => ?_, fun v h => by
        simp [hB₀ v fun i hi => h _ (by simpa [Protocol.leafBob_alice_castAdd] using hi),
          hB₁ v fun i hi => h _ (by simpa [Protocol.leafBob_alice_natAdd] using hi)]⟩
    · rw [Formula.leafSize_or, hL₀, hL₁]
      exact (Fin.sum_univ_add (f := fun i : Fin (q₀.leafCount + q₁.leafCount) =>
        (Fs i).leafSize)).symm
    · cases hs : send (fX u)
      · simp [hA₀ u fun i hi => h _ (by simpa [Protocol.leafAlice_alice_castAdd, hs] using hi)]
      · simp [hA₁ u fun i hi => h _ (by simpa [Protocol.leafAlice_alice_natAdd, hs] using hi)]
  | bob send q₀ q₁ ih₀ ih₁ =>
    obtain ⟨F₀, hL₀, hA₀, hB₀⟩ := ih₀ (Fs ∘ Fin.castAdd _)
    obtain ⟨F₁, hL₁, hA₁, hB₁⟩ := ih₁ (Fs ∘ Fin.natAdd _)
    refine ⟨F₀.and F₁, ?_, fun u h => by
        simp [hA₀ u fun i hi => h _ (by simpa [Protocol.leafAlice_bob_castAdd] using hi),
          hA₁ u fun i hi => h _ (by simpa [Protocol.leafAlice_bob_natAdd] using hi)],
      fun v h => ?_⟩
    · rw [Formula.leafSize_and, hL₀, hL₁]
      exact (Fin.sum_univ_add (f := fun i : Fin (q₀.leafCount + q₁.leafCount) =>
        (Fs i).leafSize)).symm
    · cases hs : send (fY v)
      · simp [hB₀ v fun i hi => h _ (by simpa [Protocol.leafBob_bob_castAdd, hs] using hi)]
      · simp [hB₁ v fun i hi => h _ (by simpa [Protocol.leafBob_bob_natAdd, hs] using hi)]

/-- **Core GMWW17 / Koroth–Meir recursive leaf-completion bound (pure `ℕ`):**
if `2 * m ≤ 2 ^ n` and every pair `(a, b) ∈ A × B` shares a differing active outer coordinate
`i ∈ S` with equal inner block `a.2 i = b.2 i`, then summing `sepLeafSize` over all `(2 ^ n) ^ #S`
assignments `W` on `S` satisfies
`2 ^ n * ∑ W, sepLeafSize (A^{W, z}) (B^{W, z}) ≤ 2 * m * (2 ^ n) ^ #S`. -/
private theorem sum_sepLeafSize_le_of_forall_exists_eq_on {m n : ℕ} (h2m : 2 * m ≤ 2 ^ n) :
    ∀ (k : ℕ) (S : Finset (Fin m)), S.card = k →
      ∀ (A B : Set (BitString m × (Fin m → BitString n))),
        (∀ a ∈ A, ∀ b ∈ B, ∃ i ∈ S, a.1 i ≠ b.1 i ∧ a.2 i = b.2 i) →
        ∀ (z : Fin m → BitString n),
          2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
            sepLeafSize {u : BitString m | (u, krwSplice S z W) ∈ A}
              {v : BitString m | (v, krwSplice S z W) ∈ B} ≤
            2 * m * (2 ^ n) ^ k
  | 0, S, hcard, A, B, hAB, z => by
    obtain rfl := Finset.card_eq_zero.mp hcard
    suffices ∀ W : {i : Fin m // i ∈ (∅ : Finset (Fin m))} → BitString n,
        sepLeafSize {u | (u, krwSplice ∅ z W) ∈ A} {v | (v, krwSplice ∅ z W) ∈ B} = 0 by
      simp [this]
    refine fun W => Nat.eq_zero_of_le_zero ?_
    by_cases hA : ∃ u, (u, krwSplice ∅ z W) ∈ A
    · obtain ⟨u, hu⟩ := hA
      exact sepLeafSize_le (.const true) (by simp) fun v hv =>
        (Finset.notMem_empty _ (hAB _ hu _ hv).choose_spec.1).elim
    · exact sepLeafSize_le (.const false) (fun u hu => (hA ⟨u, hu⟩).elim) (by simp)
  | k + 1, S, hcard, A, B, hAB, z => by
    classical
    rcases Set.eq_empty_or_nonempty B with rfl | ⟨b₀, hb₀⟩
    · rw [Finset.sum_eq_zero fun W _ =>
        Nat.eq_zero_of_le_zero <| sepLeafSize_le (.const true) (by simp) (by simp)]
      simp
    let sl (X : Set (BitString m × (Fin m → BitString n))) (W : Fin m → BitString n) :=
      {u : BitString m | (u, W) ∈ X}
    let Ai (i : Fin m) := {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}
    let Brec (i : Fin m) := {b ∈ B | b.1 i ≠ b₀.1 i}
    have hdisj_W (W : Fin m → BitString n) : Disjoint (sl A W) (sl B W) :=
      Set.disjoint_left.mpr fun u huA huB => (hAB (u, W) huA (u, W) huB).choose_spec.2.1 rfl
    have hstep1 (W : {i : Fin m // i ∈ S} → BitString n) :
        sepLeafSize (sl A (krwSplice S z W)) (sl B (krwSplice S z W)) ≤
          ∑ i ∈ S, sepLeafSize (sl (Ai i) (krwSplice S z W)) (sl B (krwSplice S z W)) := by
      choose F hL hFA hFB using fun i : Fin m => exists_sepLeafSize_eq
        (A := sl (Ai i) (krwSplice S z W)) (B := sl B (krwSplice S z W))
        ((hdisj_W (krwSplice S z W)).mono_left fun _ h => h.1)
      refine (sepLeafSize_le (Formula.orList (S.toList.map F)) (fun u hu => ?_)
        (fun v hv => by simp [hFB _ v hv])).trans_eq (by simp [List.map_map, Function.comp_def, hL])
      obtain ⟨i, hiS, hne, heq⟩ := hAB (u, krwSplice S z W) hu b₀ hb₀
      simpa [List.any_eq_true] using ⟨i, hiS, hFA i u ⟨hu, hne, heq⟩⟩
    have hcoord (i : Fin m) (hiS : i ∈ S) :
        2 ^ n * ∑ W : {j : Fin m // j ∈ S} → BitString n,
          sepLeafSize (sl (Ai i) (krwSplice S z W)) (sl B (krwSplice S z W)) ≤
          (2 ^ n + 2 * m) * (2 ^ n) ^ k := by
      let z' : Fin m → BitString n := Function.update z i (b₀.2 i)
      have hcard_erase : (S.erase i).card = k := by
        rw [Finset.card_erase_of_mem hiS, hcard, Nat.add_sub_cancel]
      have hAB_rec : ∀ a ∈ Ai i, ∀ b ∈ Brec i,
          ∃ j ∈ S.erase i, a.1 j ≠ b.1 j ∧ a.2 j = b.2 j := fun a ha b hb => by
        obtain ⟨j, hjS, hne, heq⟩ := hAB a ha.1 b hb.1
        refine ⟨j, Finset.mem_erase.mpr ⟨?_, hjS⟩, hne, heq⟩
        rintro rfl
        exact hne ((by decide : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y) _ _ _ ha.2.1 hb.2)
      rw [← Equiv.sum_comp (krwSplitSubMatrix i hiS).symm, Fintype.sum_prod_type,
        Finset.sum_eq_single (b₀.2 i)]
      · simp_rw [krwSplice_splitSubMatrix_symm hiS]
        have hstep (W' : {j : Fin m // j ∈ S.erase i} → BitString n) :
            sepLeafSize (sl (Ai i) (krwSplice (S.erase i) z' W'))
              (sl B (krwSplice (S.erase i) z' W')) ≤
              1 + sepLeafSize (sl (Ai i) (krwSplice (S.erase i) z' W'))
                (sl (Brec i) (krwSplice (S.erase i) z' W')) := by
          obtain ⟨F, hL, hFA, hFB⟩ := exists_sepLeafSize_eq
            (A := sl (Ai i) (krwSplice (S.erase i) z' W'))
            (B := sl (Brec i) (krwSplice (S.erase i) z' W'))
            ((hdisj_W (krwSplice (S.erase i) z' W')).mono (fun _ h => h.1) (fun _ h => h.1))
          exact (sepLeafSize_le ((Formula.literal b₀.1 i).not.and F)
            (fun u hu => by simp [hu.2.1, hFA u hu])
            (fun v hv => if hvi : v i = b₀.1 i then by simp [hvi]
              else by simp [hFB v ⟨hv, hvi⟩])).trans_eq (by simp [hL])
        calc 2 ^ n * ∑ W', sepLeafSize (sl (Ai i) (krwSplice (S.erase i) z' W'))
                (sl B (krwSplice (S.erase i) z' W'))
            ≤ 2 ^ n * ∑ W', (1 + sepLeafSize (sl (Ai i) (krwSplice (S.erase i) z' W'))
                (sl (Brec i) (krwSplice (S.erase i) z' W'))) :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W' _ => hstep W')
          _ = 2 ^ n * (2 ^ n) ^ k + 2 ^ n * ∑ W',
                sepLeafSize (sl (Ai i) (krwSplice (S.erase i) z' W'))
                  (sl (Brec i) (krwSplice (S.erase i) z' W')) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
                Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                Fintype.card_coe, hcard_erase, Nat.mul_add]
          _ ≤ 2 ^ n * (2 ^ n) ^ k + 2 * m * (2 ^ n) ^ k :=
              Nat.add_le_add_left (sum_sepLeafSize_le_of_forall_exists_eq_on h2m k
                (S.erase i) hcard_erase (Ai i) (Brec i) hAB_rec z') _
          _ = (2 ^ n + 2 * m) * (2 ^ n) ^ k := by ring
      · exact fun x _ hxne => Finset.sum_eq_zero fun W' _ => Nat.eq_zero_of_le_zero <|
          sepLeafSize_le (.const false) (fun u hu => (hxne <| by
            simpa only [sl, Set.mem_ofPred_eq, Ai, krwSplice, krwSplitSubMatrix,
              Equiv.coe_fn_symm_mk, hiS, ↓reduceDIte] using hu.2.2).elim) (by simp)
      · exact fun hnot => (hnot (Finset.mem_univ _)).elim
    calc 2 ^ n * ∑ W, sepLeafSize (sl A (krwSplice S z W)) (sl B (krwSplice S z W))
        ≤ ∑ i ∈ S, 2 ^ n *
            ∑ W, sepLeafSize (sl (Ai i) (krwSplice S z W)) (sl B (krwSplice S z W)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => hstep1 W)
      _ ≤ ∑ _i ∈ S, (2 ^ n + 2 * m) * (2 ^ n) ^ k := Finset.sum_le_sum hcoord
      _ = S.card * ((2 ^ n + 2 * m) * (2 ^ n) ^ k) := by simp [Finset.sum_const]
      _ ≤ m * ((2 ^ n + 2 ^ n) * (2 ^ n) ^ k) := by
          gcongr
          exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
      _ = 2 * m * (2 ^ n) ^ (k + 1) := by
          rw [pow_succ]
          ring

private theorem one_le_of_surjective {m : ℕ} {f : BooleanFunction m}
    (hf : Function.Surjective f) : 1 ≤ m := by
  rcases m with _ | m
  · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ : (∃ x, f x = true) ∧ (∃ y, f y = false) := ⟨hf true, hf false⟩
    exact Bool.noConfusion (hx.symm.trans (Subsingleton.elim x y ▸ hy))
  · exact Nat.succ_pos m

/-- **Unconditional GMWW17 / Koroth–Meir Protocol Leaf-Count Composition Theorem**
[GavinskyMeirWeinsteinWigderson2017, KorothMeir2018]: for every `m, n : ℕ`,
every `f : BooleanFunction m`, and every deterministic protocol `p` solving
`KWUniversalCompose f n` (`KW_f ⋄_{KRW} U_n`), `2 ^ n * formulaSize f ≤ 4 * m * p.leafCount`. -/
theorem two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose {m n : ℕ}
    {f : BooleanFunction m}
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    (hp : p.Solves (KWUniversalCompose f n) Set.univ Set.univ) :
    2 ^ n * formulaSize f ≤ 4 * m * p.leafCount := by
  by_cases h2m : 2 * m ≤ 2 ^ n
  · let A₀ : Set (BitString m) := {x | f x = true}
    let B₀ : Set (BitString m) := {y | f y = false}
    have hdisj : Disjoint A₀ B₀ := Set.disjoint_left.mpr fun _ hx hy =>
      Bool.noConfusion (hx.symm.trans hy)
    obtain ⟨F, hL, hA, hB⟩ := exists_sepLeafSize_eq hdisj
    have hfs_le : formulaSize f ≤ sepLeafSize A₀ B₀ := hL ▸ formulaSize_le fun x => by
      cases hfx : f x
      · exact hB x hfx
      · exact hA x hfx
    refine (Nat.mul_le_mul_left _ hfs_le).trans ?_
    rw [show 4 * m = 2 * (2 * m) by ring]
    refine two_pow_mul_cost_le_of_bit_bound sepLeafSize A₀ B₀ p.leafCount
      p.leafAlice p.leafBob p.leafOutput
      (fun W => sepLeafSize_le_sum_leaves p (·, W) (·, W) A₀ B₀ hdisj) (2 * m) fun r c => ?_
    let out := p.leafOutput r
    let Ar := {a : BitString m × (Fin m → BitString n) |
      a.1 ∈ A₀ ∧ a ∈ p.leafAlice r ∧ a.2 out.1 out.2 = c}
    let Br := {b : BitString m × (Fin m → BitString n) |
      b.1 ∈ B₀ ∧ b ∈ p.leafBob r ∧ b.2 out.1 out.2 = c}
    have hAB : ∀ a ∈ Ar, ∀ b ∈ Br,
        ∃ i ∈ (Finset.univ : Finset (Fin m)), a.1 i ≠ b.1 i ∧ a.2 i = b.2 i := by
      intro a ha b hb
      by_contra! hnone
      exact (kwUniversalCompose_iff.mp
        (hp.solves_leafOutput r a ⟨trivial, ha.2.1⟩ b ⟨trivial, hb.2.1⟩))
        ⟨ha.1, hb.1, fun i hi => hnone i (Finset.mem_univ i) hi⟩ (ha.2.2.trans hb.2.2.symm)
    let eUniv : ({i : Fin m // i ∈ (Finset.univ : Finset (Fin m))} → BitString n) ≃
        (Fin m → BitString n) :=
      { toFun := fun W j => W ⟨j, Finset.mem_univ j⟩, invFun := fun W j => W j.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eUniv]
    refine (le_of_eq (congrArg (2 ^ n * ·) (Finset.sum_congr rfl fun W _ => ?_))).trans
      (sum_sepLeafSize_le_of_forall_exists_eq_on h2m m Finset.univ (by simp) Ar Br hAB
        fun _ _ => false)
    have hfeq : krwSplice Finset.univ (fun _ _ => false) W = eUniv W :=
      funext fun j => by simp [krwSplice, eUniv]
    rw [hfeq]
    rfl
  · by_cases hf : Function.Surjective f
    · have hm : 1 ≤ m := one_le_of_surjective hf
      have : NeZero m := ⟨by omega⟩
      obtain ⟨q, hq, _, hcnt⟩ := exists_kwProtocol_of_kwUniversalCompose hp
      have hfs_le : formulaSize f ≤ p.leafCount := Nat.cast_le.mp <| by
        rw [formulaSize_eq_minLeafCount hf, ← hcnt]
        exact Protocol.minLeafCount_le_leafCount hq
      exact Nat.mul_le_mul (by omega : 2 ^ n ≤ 4 * m) hfs_le
    · simp [formulaSize_eq_zero_of_not_surjective hf]

/-- **Unconditional GMWW17 / Koroth–Meir `minLeafCount` Lower Bound**
[GavinskyMeirWeinsteinWigderson2017, KorothMeir2018]: for every `m, n : ℕ`
and `f : BooleanFunction m`,
`2 ^ n * formulaSize f ≤ 4 * m * minLeafCount (KWUniversalCompose f n) Set.univ Set.univ`. -/
theorem two_pow_mul_formulaSize_le_mul_minLeafCount_kwUniversalCompose {m n : ℕ}
    (f : BooleanFunction m) :
    ((2 ^ n * formulaSize f : ℕ) : ℕ∞) ≤
      (4 * m : ℕ) * Protocol.minLeafCount (KWUniversalCompose f n) Set.univ Set.univ := by
  by_cases hf : Function.Surjective f
  · have hm : 1 ≤ m := one_le_of_surjective hf
    by_cases htop : Protocol.minLeafCount (KWUniversalCompose f n) Set.univ Set.univ = ⊤
    · have hne : ((4 * m : ℕ) : ℕ∞) ≠ 0 := by exact_mod_cast (by omega : 4 * m ≠ 0)
      rw [htop, ENat.mul_top hne]
      exact le_top
    · obtain ⟨p, hp, hcnt⟩ := Protocol.exists_solves_leafCount_eq_minLeafCount htop
      rw [← hcnt]
      exact_mod_cast two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose hp
  · simp [formulaSize_eq_zero_of_not_surjective hf]

/-- **Unconditional GMWW17 / Koroth–Meir Communication Depth Composition Theorem (all `m, n`)**
[GavinskyMeirWeinsteinWigderson2017, KorothMeir2018]: for **every** `m, n : ℕ` and **every**
surjective (non-constant) Boolean function `f : BooleanFunction m`,
`Nat.clog 2 (formulaSize f) + n ≤ CC(KW_f ⋄_{KRW} U_n) + Nat.clog 2 (4 * m) + 1`. -/
theorem clog_formulaSize_add_le_ecomplexity_kwUniversalCompose {m n : ℕ}
    {f : BooleanFunction m} (hf : Function.Surjective f) :
    ((Nat.clog 2 (formulaSize f) + n : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ +
        ((Nat.clog 2 (4 * m) + 1 : ℕ) : ℕ∞) := by
  have hm : 1 ≤ m := one_le_of_surjective hf
  have : NeZero m := ⟨by omega⟩
  rw [Protocol.ecomplexity, ENat.iInf_add]
  refine le_iInf fun ⟨p, hp⟩ => ?_
  dsimp only
  norm_cast
  have hleaf := two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose hp
  have hdepth := p.leafCount_le_two_pow_depth
  have hfs_pos : 1 ≤ formulaSize f := Nat.cast_le.mp <| by
    rw [formulaSize_eq_minLeafCount hf, Protocol.le_minLeafCount_iff]
    exact fun q _ => Nat.cast_le.mpr q.leafCount_pos
  have hclog : Nat.clog 2 (formulaSize f) + n ≤ Nat.clog 2 (4 * m) + p.depth := by
    rw [← Nat.clog_mul_base_pow one_lt_two (by omega) n]
    refine Nat.clog_le_of_le_pow ?_
    rw [mul_comm]
    nat_log
  omega

/-- **Unconditional general-`f` formula-depth composition (`D(f)/4 + n - O(log m)`):** combining
`clog_formulaSize_add_le_ecomplexity_kwUniversalCompose` with Spira's balancing theorem
(`formulaDepth f ≤ 4 * Nat.clog 2 (formulaSize f)`) [Spira1971] gives full linear `+ n` alongside
`D(f) / 4` for **every** surjective Boolean function `f : BooleanFunction m` and **every**
`n ≥ 1` (upgrading `KRWUniversal.lean`'s elementary `max (formulaDepth f) n` envelope). -/
theorem formulaDepth_div_four_add_le_ecomplexity_kwUniversalCompose {m n : ℕ}
    (hn : 1 ≤ n) {f : BooleanFunction m} (hf : Function.Surjective f) :
    (formulaDepth f : ℝ) / 4 + (n : ℝ) ≤
      ((Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ).toNat : ℝ) +
        ((Nat.clog 2 (4 * m) + 1 : ℕ) : ℝ) := by
  have hne : Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (ecomplexity_kwUniversalCompose_le (one_le_of_surjective hf) hn f)
  have hnat : Nat.clog 2 (formulaSize f) + n ≤
      (Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ).toNat +
        (Nat.clog 2 (4 * m) + 1) := by
    have hgmww := clog_formulaSize_add_le_ecomplexity_kwUniversalCompose (n := n) hf
    rwa [← ENat.natCast_toNat hne, ← Nat.cast_add, Nat.cast_le] at hgmww
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  have hspira : formulaDepth f ≤ 4 * Nat.clog 2 (formulaSize f) :=
    hL ▸ formulaDepth_le_four_mul_clog hF
  cast_linarith [hnat, hspira]

/-- **Shannon-hard slope-`1` `KW_f ⋄_{KRW} U_n` lower bound (`D(f) + n - O(log m)`):**
for all sufficiently large `m`, there exists a Shannon-hard surjective `f : BooleanFunction m`
satisfying `formulaDepth f + n ≤ CC(KW_f ⋄_{KRW} U_n) + O(log m)` for **every** `n : ℕ`. -/
theorem exists_hard_function_formulaDepth_add_le_ecomplexity_kwUniversalCompose :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∃ f : BooleanFunction m,
      Function.Surjective f ∧
      2 ^ m < 3 * m * formulaSize f ∧
      m ≤ formulaDepth f + Nat.clog 2 (3 * m) ∧
      ∀ n : ℕ,
        ((formulaDepth f + n : ℕ) : ℕ∞) ≤
          Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ +
            ((Nat.clog 2 (3 * m) + Nat.clog 2 m + Nat.clog 2 (4 * m) + 2 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := exists_hard_function_formulaSize
  refine ⟨B, fun m hm => ?_⟩
  obtain ⟨f, hf⟩ := hB m hm
  have hsurj : Function.Surjective f := by
    by_contra hns
    rw [formulaSize_eq_zero_of_not_surjective hns, Nat.mul_zero] at hf
    exact Nat.not_lt_zero _ hf
  have hm1 : 1 ≤ m := one_le_of_surjective hsurj
  have hclog_fs : m ≤ Nat.clog 2 (formulaSize f) + Nat.clog 2 (3 * m) := by
    have h3 : 3 * m * formulaSize f ≤ 2 ^ (Nat.clog 2 (3 * m) + Nat.clog 2 (formulaSize f)) := by
      nat_log
    have hexp := (Nat.pow_lt_pow_iff_right one_lt_two).mp (hf.trans_le h3)
    omega
  have hclog_le_fd : Nat.clog 2 (formulaSize f) ≤ formulaDepth f := by
    obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_le_two_pow_formulaDepth f
    exact Nat.clog_le_of_le_pow ((formulaSize_le hF).trans hL)
  have hfd_ub : formulaDepth f ≤ m - 1 + Nat.clog 2 m := Nat.cast_le.mp
    ((formulaDepth_le_ecomplexity_universalRel f).trans (ecomplexity_universalRel_le hm1))
  refine ⟨f, hsurj, hf, by omega, fun n => ?_⟩
  have hgmww := clog_formulaSize_add_le_ecomplexity_kwUniversalCompose (n := n) hsurj
  calc ((formulaDepth f + n : ℕ) : ℕ∞)
      ≤ ((Nat.clog 2 (formulaSize f) + n : ℕ) : ℕ∞) +
          ((Nat.clog 2 (3 * m) + Nat.clog 2 m : ℕ) : ℕ∞) := by
        norm_cast
        omega
    _ ≤ (Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ +
          ((Nat.clog 2 (4 * m) + 1 : ℕ) : ℕ∞)) +
          ((Nat.clog 2 (3 * m) + Nat.clog 2 m : ℕ) : ℕ∞) := add_le_add hgmww le_rfl
    _ ≤ _ := by
        rw [add_assoc]
        refine add_le_add le_rfl ?_
        norm_cast
        omega

/-- **Unconditional EIRS01 / Håstad–Wigderson Universal-Relation Composition Lower Bound**
[EdmondsImpagliazzoRudichSgall2001, HastadWigderson1993, GavinskyMeirWeinsteinWigderson2017]:
for all sufficiently large `m` and all `n : ℕ`,
`m + n ≤ CC(U_m ⋄_{KRW} U_n) + Nat.clog 2 (12 * m ^ 2) + 1`. -/
theorem exists_add_le_ecomplexity_krwUniversalCompose :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ n : ℕ,
      ((m + n : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ +
          ((Nat.clog 2 (12 * m ^ 2) + 1 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := exists_hard_function_formulaSize
  refine ⟨B, fun m hm n => ?_⟩
  obtain ⟨f, hf⟩ := hB m hm
  rw [Protocol.ecomplexity, ENat.iInf_add]
  refine le_iInf fun ⟨p, hp⟩ => ?_
  dsimp only
  norm_cast
  have hpkw : p.Solves (KWUniversalCompose f n) Set.univ Set.univ := fun a _ b _ =>
    kwUniversalCompose_iff.mpr fun ⟨ha, hb, hcons⟩ =>
      krwUniversalCompose_iff.mp (hp a trivial b trivial)
        ⟨fun heq => Bool.noConfusion (ha.symm.trans (heq ▸ hb)), hcons⟩
  have hleaf := two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose hpkw
  have hdepth := p.leafCount_le_two_pow_depth
  have hlt : 2 ^ (m + n) < 2 ^ (Nat.clog 2 (12 * m ^ 2) + p.depth) := by
    calc 2 ^ (m + n)
        = 2 ^ m * 2 ^ n := pow_add 2 m n
      _ < 3 * m * formulaSize f * 2 ^ n := Nat.mul_lt_mul_of_pos_right hf Nat.one_le_two_pow
      _ = 3 * m * (2 ^ n * formulaSize f) := by ring
      _ ≤ 3 * m * (4 * m * p.leafCount) := Nat.mul_le_mul_left _ hleaf
      _ = 12 * m ^ 2 * p.leafCount := by ring
      _ ≤ 2 ^ (Nat.clog 2 (12 * m ^ 2) + p.depth) := by nat_log
  have hexp := (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
  omega

/-- **Unconditional two-level `KRWIterUniversalRel [m, n]` lower bound:** transfers
`exists_add_le_ecomplexity_krwUniversalCompose` verbatim through
`ecomplexity_krwIterUniversalRel_pair_eq`. -/
theorem exists_add_le_ecomplexity_krwIterUniversalRel_pair :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ n : ℕ,
      ((m + n : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (KRWIterUniversalRel [m, n]) Set.univ Set.univ +
          ((Nat.clog 2 (12 * m ^ 2) + 1 : ℕ) : ℕ∞) := by
  simpa only [ecomplexity_krwIterUniversalRel_pair_eq] using
    exists_add_le_ecomplexity_krwUniversalCompose

end GMWWComposition

end Cslib.Communication
