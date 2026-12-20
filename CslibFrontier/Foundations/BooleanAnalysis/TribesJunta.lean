/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.TribesInfluence
import CslibFrontier.Foundations.Data.BitString.AgreeExpect
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Tactic.LinarithCast

/-!
# Tribes is far from every small junta

Every Boolean function `g` on the `n = s w` bits of the nearly balanced Tribes function
`Tribes_{w,s}`, `s = tribesSize w`, that depends only on a set `J` of at most `3 n / 4` coordinates
is `1 / 256`-far from Tribes (`Cslib.BitString.one_div_256_le_hammingDist_tribes_div`). This is
[O'Donnell, Exercise 4.15][ODonnell2014], which asks for some universal constant `ε₀ > 0`; the
constant `1 / 256` and the following proof are ours.

At least a quarter of the tribes, say the set `T`, have a coordinate `c j` outside `J`. For
`j ∈ T`, consider the event that the other bits of tribe `j` are `true`, every other tribe of `T`
has a `false` bit off its free coordinate, and every tribe outside `T` has a `false` bit. On it,
Tribes is the bit `c j`; flipping that bit keeps the event and `g`, and flips Tribes, so `g`
disagrees with Tribes on half of it. The events for distinct tribes of `T` are disjoint, and each
has probability `2 ^ (-(w - 1)) (1 - 2 ^ (-(w - 1))) ^ (|T| - 1) (1 - 2 ^ (-w)) ^ (s - |T|)` by the
independence of the tribes (`Cslib.BitString.expect_prod_tribe`). Bernoulli's inequality and
`2 ^ (w - 1) ≤ s ≤ 4 |T|`, `s < 2 ^ w` bound the total disagreement below by `1 / 256`.

Since Tribes has total influence at most `2 w` (`Cslib.BitString.totalInfluence_tribes_le`), this
shows that the exponential junta size in Friedgut's junta theorem is necessary
[O'Donnell, Exercise 9.26][ODonnell2014] [Friedgut1998]: for every `K ≥ 4` there is a Boolean
function of total influence at most `K` that is `1 / 256`-close to no function of at most
`(3 / 16) 2 ^ (K / 2)` coordinates
(`Cslib.BitString.exists_totalInfluence_le_lt_card_of_dependsOn`), against the
`3 · 2 ^ (8 K / ε)` coordinates of
`Cslib.BitString.exists_card_le_three_mul_two_rpow_dependsOn_hammingDist_div_le`. The explicit
constants are ours.

## Main results

* `Cslib.BitString.one_div_256_le_hammingDist_tribes_div`: Tribes is `1 / 256`-far from every
  function of at most `3 n / 4` of its `n` coordinates.
* `Cslib.BitString.exists_totalInfluence_le_lt_card_of_dependsOn`: the exponential junta size in
  Friedgut's junta theorem is necessary.

## References

* [E. Friedgut, *Boolean functions with low average sensitivity depend on few
  coordinates*][Friedgut1998]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

variable {w s : ℕ}

section Junta

variable {J : Finset (Fin (s * w))}

/-- The tribes not entirely inside `J`. -/
private def looseTribes (w : ℕ) (J : Finset (Fin (s * w))) : Finset (Fin s) :=
  univ.filter fun j => ∃ i, finProdFinEquiv (j, i) ∉ J

/-- If `J` has at most `3 / 4` of the coordinates, then at least a quarter of the tribes are not
inside `J`. -/
private theorem le_four_mul_card_looseTribes (hw : 0 < w) (hJ : 4 * #J ≤ 3 * (s * w)) :
    s ≤ 4 * #(looseTribes w J) := by
  have hsum : ∑ _ : Fin s, w ≤ ∑ j, ((if j ∈ looseTribes w J then w else 0) + #(tribePart J j)) :=
    sum_le_sum fun j _ => by
      by_cases hj : j ∈ looseTribes w J
      · simp [hj]
      · have hj' : ∀ i, finProdFinEquiv (j, i) ∈ J := by simpa [looseTribes] using hj
        simp [hj, eq_univ_iff_forall.2 fun i => mem_tribePart.2 (hj' i)]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib, sum_ite_mem,
    univ_inter, ← card_eq_sum_card_tribePart] at hsum
  nlinarith

/-- The per-tribe condition of the event that bit `c j` of tribe `j` is pivotal: the other bits of
tribe `j` are `true`, each other tribe of `T` has a `false` bit off its own free bit, and each tribe
outside `T` has a `false` bit. -/
private abbrev pivClause (T : Finset (Fin s)) (c : Fin s → Fin w) (j j' : Fin s)
    (z : Fin w → Bool) : Prop :=
  if j' = j then ∀ i ∈ univ.erase (c j), z i = true
  else ∃ i ∈ (if j' ∈ T then univ.erase (c j') else univ), z i = false

/-- The event that bit `c j` of tribe `j` is pivotal. -/
private abbrev pivEvent (T : Finset (Fin s)) (c : Fin s → Fin w) (j : Fin s)
    (x : BitString (s * w)) : Prop :=
  ∀ j', pivClause T c j j' (fun i => x (finProdFinEquiv (j', i)))

variable {T : Finset (Fin s)} {c : Fin s → Fin w}

/-- Setting the free bit of tribe `j` keeps its pivotality event. -/
private theorem pivEvent_update (j : Fin s) (x : BitString (s * w)) (b : Bool) :
    pivEvent T c j (update x (finProdFinEquiv (j, c j)) b) ↔ pivEvent T c j x := by
  refine forall_congr' fun j' => ?_
  rcases eq_or_ne j' j with rfl | hj'
  · simp only [pivClause, ite_true]
    refine forall₂_congr fun i hi => ?_
    rw [update_of_ne fun h => ne_of_mem_erase hi (by simpa using finProdFinEquiv.injective h)]
  · exact iff_of_eq (congrArg (pivClause T c j j') (funext fun i =>
      update_of_ne (fun h => hj' (congrArg Prod.fst (finProdFinEquiv.injective h))) b x))

/-- On its pivotality event, Tribes is the free bit of tribe `j`. -/
private theorem tribes_eq_of_pivEvent {j : Fin s} {x : BitString (s * w)}
    (hx : pivEvent T c j x) : tribes w s x = x (finProdFinEquiv (j, c j)) := by
  have hself := by simpa only [pivClause, ite_true, mem_erase, mem_univ, and_true] using hx j
  rw [tribes]
  cases hb : x (finProdFinEquiv (j, c j))
  · refine decide_eq_false fun ⟨j', hj'⟩ => ?_
    rcases eq_or_ne j' j with rfl | hjj
    · exact Bool.false_ne_true (hb.symm.trans (hj' (c j')))
    · obtain ⟨i, _, hi⟩ := by simpa only [pivClause, hjj, ite_false] using hx j'
      exact Bool.false_ne_true (hi.symm.trans (hj' i))
  · exact decide_eq_true ⟨j, fun i => if hi : i = c j then hi ▸ hb else hself i hi⟩

/-- The probability of the pivotality event of a tribe of `T`. -/
private theorem expect_pivEvent {j : Fin s} (hj : j ∈ T) :
    𝔼 x, (if pivEvent T c j x then (1 : ℝ) else 0) =
      2⁻¹ ^ (w - 1) * ((1 - 2⁻¹ ^ (w - 1)) ^ (#T - 1) * (1 - 2⁻¹ ^ w) ^ (s - #T)) := by
  rw [expect_congr rfl fun x _ => (by simp [pivEvent, Fintype.prod_boole] :
        (if pivEvent T c j x then (1 : ℝ) else 0) =
          ∏ j', if pivClause T c j j' (fun i => x (finProdFinEquiv (j', i))) then 1 else 0),
    expect_prod_tribe fun j' z => if pivClause T c j j' z then (1 : ℝ) else 0,
    ← prod_mul_prod_compl T, ← mul_prod_erase T _ hj, mul_assoc]
  simp only [pivClause, ite_true, expect_ite_forall_mem_eq, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]
  refine congrArg (2⁻¹ ^ (w - 1) * ·) (congrArg₂ (· * ·) ?_ ?_)
  · rw [prod_eq_pow_card (b := 1 - 2⁻¹ ^ (w - 1)) fun j' hj' => by
      simp only [ne_of_mem_erase hj', mem_of_mem_erase hj', ite_false, ite_true,
        expect_ite_exists_mem_eq, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin],
      card_erase_of_mem hj]
  · rw [prod_eq_pow_card (b := 1 - 2⁻¹ ^ w) fun j' hj' => by
      have hnot : j' ∉ T := mem_compl.1 hj'
      simp only [show j' ≠ j from fun h => hnot (h ▸ hj), hnot, ite_false,
        expect_ite_exists_mem_eq, card_univ, Fintype.card_fin],
      card_compl, Fintype.card_fin]

/-- A function of the coordinates `J` disagrees with Tribes on half of each pivotality event of a
tribe of `T` whose free bit is outside `J`, and these events are disjoint. -/
private theorem card_mul_le_hammingDist_tribes_div {g : BitString (s * w) → Bool}
    (hc : ∀ j ∈ T, finProdFinEquiv (j, c j) ∉ J) (hg : DependsOn g (J : Set (Fin (s * w)))) :
    #T * (2⁻¹ ^ (w - 1) * ((1 - 2⁻¹ ^ (w - 1)) ^ (#T - 1) * (1 - 2⁻¹ ^ w) ^ (s - #T)) / 2) ≤
      (hammingDist (tribes w s) g : ℝ) / 2 ^ (s * w) := by
  have hhalf (j : Fin s) (hj : j ∈ T) :
      2 * 𝔼 x, (if pivEvent T c j x then (if tribes w s x ≠ g x then (1 : ℝ) else 0) else 0) =
        𝔼 x, if pivEvent T c j x then 1 else 0 := by
    let k := finProdFinEquiv (j, c j)
    let F x : ℝ := if pivEvent T c j x then (if tribes w s x ≠ g x then 1 else 0) else 0
    have hadd : 𝔼 x, (F (update x k (!x k)) + F x) = 𝔼 x, if pivEvent T c j x then 1 else 0 :=
      expect_congr rfl fun x _ => by
        dsimp only [F]
        by_cases hx : pivEvent T c j x
        · have hx' := (pivEvent_update j x (!x k)).2 hx
          rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx',
            hg fun m hm => update_of_ne (fun h : m = k => hc j hj (h ▸ hm : k ∈ J)) _ x,
            tribes_eq_of_pivEvent hx, tribes_eq_of_pivEvent hx', update_self]
          cases x k <;> cases g x <;> norm_num
        · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right ((pivEvent_update j x _).not.2 hx),
            add_zero]
    rw [expect_add_distrib, Fintype.expect_equiv
      (Involutive.toPerm (fun x : BitString (s * w) => update x k (!x k)) fun x => by simp)
      (fun x => F (update x k (!x k))) F fun _ => rfl] at hadd
    linarith
  calc (#T : ℝ) *
        (2⁻¹ ^ (w - 1) * ((1 - 2⁻¹ ^ (w - 1)) ^ (#T - 1) * (1 - 2⁻¹ ^ w) ^ (s - #T)) / 2)
      = ∑ j ∈ T, 𝔼 x, if pivEvent T c j x then
          (if tribes w s x ≠ g x then (1 : ℝ) else 0) else 0 := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun j hj => by
          linarith [hhalf j hj, expect_pivEvent (T := T) (c := c) hj]
    _ = 𝔼 x, ∑ j ∈ T, if pivEvent T c j x then (if tribes w s x ≠ g x then (1 : ℝ) else 0) else 0 :=
        (expect_sum_comm ..).symm
    _ ≤ 𝔼 x, (if tribes w s x ≠ g x then (1 : ℝ) else 0) := expect_le_expect fun x _ => by
        split_ifs
        · rw [sum_boole]
          exact_mod_cast card_le_one.2 fun j₁ h₁ j₂ h₂ => by
            by_contra hne'
            have h1 := by simpa only [pivClause, ite_true] using (mem_filter.1 h₁).2 j₁
            obtain ⟨i, hi, hxi⟩ := by
              simpa only [pivClause, hne', (mem_filter.1 h₁).1, ite_false, ite_true] using
                (mem_filter.1 h₂).2 j₁
            exact Bool.false_ne_true (hxi.symm.trans (h1 i hi))
        · simp
    _ = _ := by simpa using (hammingDist_div_eq_expect (𝕜 := ℝ) (tribes w s) g).symm

/-- The numerical estimate: with `2 ^ (w - 1) ≤ s ≤ 4 t`, `t ≤ s < 2 ^ w` and
`(1 - 2 ^ (-w)) ^ s ≥ 1 / 2`, the disagreement bound is at least `1 / 256`. -/
private theorem one_div_256_le_card_mul (hw : 1 ≤ w) (hs₁ : 2 ^ (w - 1) ≤ s) (hs₂ : s < 2 ^ w)
    (hq : 1 / 2 ≤ (1 - (2⁻¹ : ℝ) ^ w) ^ s) {t : ℕ} (ht : s ≤ 4 * t) (hts : t ≤ s) :
    (1 / 256 : ℝ) ≤
      t * (2⁻¹ ^ (w - 1) * ((1 - 2⁻¹ ^ (w - 1)) ^ (t - 1) * (1 - 2⁻¹ ^ w) ^ (s - t)) / 2) := by
  set y : ℝ := 2⁻¹ ^ (w - 1) with hy
  have hy1 : y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hA : 1 / 2 ≤ (1 - (2⁻¹ : ℝ) ^ w) ^ (s - t) :=
    hq.trans (pow_le_pow_of_le_one (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num)))
      (sub_le_self _ (by positivity)) (Nat.sub_le _ _))
  have hB : 1 / 4 ≤ t * y := by
    rw [hy, inv_pow, le_mul_inv_iff₀ (by positivity)]
    cast_linarith [hs₁.trans ht]
  have hTn : t - 1 ≤ 4 * tribesSize (w - 1) := by
    rcases Nat.lt_or_ge w 2 with hw2 | hw2
    · obtain rfl : w = 1 := by omega
      omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hw2
      have h2 := two_pow_sub_one_le_tribesSize (w := m + 1) (by omega)
      rw [pow_add] at hs₂
      rw [Nat.add_sub_cancel] at h2
      rw [show m + 2 - 1 = m + 1 from rfl]
      omega
  have hC : 1 / 16 ≤ (1 - y) ^ (t - 1) :=
    calc (1 / 16 : ℝ) = (1 / 2) ^ 4 := by norm_num
      _ ≤ ((1 - y) ^ tribesSize (w - 1)) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) (one_div_two_le_pow_tribesSize (w - 1)) 4
      _ = (1 - y) ^ (4 * tribesSize (w - 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ (1 - y) ^ (t - 1) :=
          pow_le_pow_of_le_one (by linarith) (sub_le_self _ (by positivity)) hTn
  have hC0 : 0 ≤ (1 - y) ^ (t - 1) := pow_nonneg (by linarith) _
  calc (1 / 256 : ℝ) = (1 / 4) * ((1 / 16) * (1 / 2)) / 2 := by norm_num
    _ ≤ (t * y) * ((1 - y) ^ (t - 1) * (1 - 2⁻¹ ^ w) ^ (s - t)) / 2 := by gcongr
    _ = t * (y * ((1 - y) ^ (t - 1) * (1 - 2⁻¹ ^ w) ^ (s - t)) / 2) := by ring

end Junta

/-- **Tribes is far from every `(3 / 4) n`-junta** [O'Donnell, Exercise 4.15][ODonnell2014]: on
`n = s w` bits with `s = tribesSize w` and `w ≥ 1`, every Boolean function that depends only on a
set `J` of at most `3 n / 4` coordinates disagrees with Tribes on at least a `1 / 256` fraction of
the inputs. O'Donnell asks for some universal constant; the constant `1 / 256` and its proof are
ours. -/
theorem one_div_256_le_hammingDist_tribes_div {J : Finset (Fin (tribesSize w * w))}
    {g : BitString (tribesSize w * w) → Bool} (hw : 1 ≤ w)
    (hJ : 4 * #J ≤ 3 * (tribesSize w * w))
    (hg : DependsOn g (J : Set (Fin (tribesSize w * w)))) :
    1 / 256 ≤ (hammingDist (tribes w (tribesSize w)) g : ℝ) / 2 ^ (tribesSize w * w) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  choose! c hc using fun j (hj : j ∈ looseTribes w J) => (mem_filter.1 hj).2
  exact (one_div_256_le_card_mul hw (two_pow_sub_one_le_tribesSize hw)
    (tribesSize_lt_two_pow w) (one_div_two_le_pow_tribesSize w)
    (le_four_mul_card_looseTribes hw hJ)
    (by simpa using card_le_univ (looseTribes w J))).trans
    (card_mul_le_hammingDist_tribes_div hc hg)

/-- **The exponential in Friedgut's junta theorem is necessary**
[O'Donnell, Exercise 9.26][ODonnell2014] [Friedgut1998]: for every `K ≥ 4` there is a Boolean
function of total influence at most `K` such that every function of a set `J` of coordinates that
is `1 / 256`-close to it has `|J| > (3 / 16) 2 ^ (K / 2)`. The witness is the nearly balanced
Tribes with `w = ⌊K / 2⌋`. Compare the upper bound `3 · 2 ^ (8 K / ε)` of
`Cslib.BitString.exists_card_le_three_mul_two_rpow_dependsOn_hammingDist_div_le`. The explicit
constants are ours. -/
theorem exists_totalInfluence_le_lt_card_of_dependsOn {K : ℝ} (hK : 4 ≤ K) :
    ∃ (n : ℕ) (f : BitString n → Bool), totalInfluence (fun x => signVal (f x)) ≤ K ∧
      ∀ (J : Finset (Fin n)) (g : BitString n → Bool), DependsOn g (J : Set (Fin n)) →
        (hammingDist f g : ℝ) / 2 ^ n < 1 / 256 → 3 / 16 * (2 : ℝ) ^ (K / 2) < #J := by
  set w : ℕ := ⌊K / 2⌋₊
  have hw2' : 2 ≤ w := Nat.le_floor (by linarith)
  refine ⟨tribesSize w * w, tribes w (tribesSize w),
    (totalInfluence_tribes_le w).trans (by linarith [Nat.floor_le (show 0 ≤ K / 2 by linarith)]),
    fun J g hg hdist => ?_⟩
  by_contra! hJ
  refine hdist.not_ge (one_div_256_le_hammingDist_tribes_div (by omega) ?_ hg)
  have h1 : (2 : ℝ) ^ (K / 2) ≤ 4 * 2 ^ (w - 1) := by
    rw [show (4 : ℝ) * 2 ^ (w - 1) = (2 : ℝ) ^ (w + 1) by
      rw [show w + 1 = (w - 1) + 2 by omega, pow_add]
      ring]
    simpa [← Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.lt_floor_add_one (K / 2)).le
  exact_mod_cast (show (4 * #J : ℝ) ≤ 3 * (tribesSize w * w) by
    cast_nlinarith [hw2', two_pow_sub_one_le_tribesSize (w := w) (by omega)])

end Cslib.BitString
