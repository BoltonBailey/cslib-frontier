/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.SymbolicDynamics.Marker
public import CslibFrontier.Computability.SymbolicDynamics.MarkovShift

import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.FixedWidth
import CslibFrontier.Foundations.Data.List.Flatten
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbordered Marker Words and Marker-Free Codewords in Mixing Markov Shifts

Constructs the combinatorial coding apparatus needed inside an essential mixing one-step Markov
shift `markovShift T` whenever a nonempty subshift `X` satisfies
`X.topEntropy < (markovShift T).topEntropy`:

1. A primitive closed walk `u` at a base vertex `v₀` and a closed walk `a` at `v₀` of length
   `≥ N` (the uniform mixing gap) that never occurs in `u^∞`.
2. Codeword families `codewords L` of length-`L` closed walks at `v₀` (for all `L ≥ D^2`) built
   by concatenating closed walks of lengths `D` and `D + 1` beginning with `a`, achieving
   exponential growth rate `η₂ > h(X)` while uniformly forbidding every `(D + 1 + |a|)`-factor
   of `u^∞`.
3. A threshold `Q₀ ≥ D^2` (independent of the marker repetition count `R`) such that for every
   period `q ≥ Q₀`, the shift-invariant set `SafePeriodic T u hu (D + 1 + |a|) q` has at least
   `X.leastPeriodCount q` points of least period `q`.
4. An unbordered marker word `m` (the Lyndon rotation of `a u^R a u^R a u^{2R}`) that contains
   `a`, `u^R`, and `a` in order, so that `m` can never occur in any codeword, in any point of
   `SafePeriodic`, in any periodic point of period `< Q₀`, or straddling any length-`N` bridge
   into or out of those regions.

## Main definitions

* `Cslib.SymbolicDynamics.SafePeriodic`: shift-invariant set of period-`q` points in
  `markovShift T` avoiding length-`M` factors of `u^∞`.
* `Cslib.SymbolicDynamics.MarkerCodeData`: bundled marker word, bridge function, codeword family,
  and non-occurrence guarantees for a mixing Markov shift target.

## Main results

* `Cslib.SymbolicDynamics.exists_markerCodeData`: constructs `MarkerCodeData X T` whenever
  `X.Nonempty` and `X.topEntropy < (markovShift T).topEntropy`.

## References

* [W. Krieger, *On the subsystems of topological Markov chains*][Krieger1982]
* [D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*][LindMarcus1995]
-/

public section

open Cslib.ForMathlib.List (flatMap_injective_of_forall_length_eq)

namespace Cslib.SymbolicDynamics

open Cslib.Combinatorics.Words (IsPrimitive)

section RepeatAndWalks

variable {V : Type*}

theorem block_periodicSeq_flatten_replicate (u : List V) (hu : 0 < u.length) (r : ℕ) :
    block (periodicSeq u hu) 0 (r * u.length) = (List.replicate r u).flatten := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_flatten_replicate]
  by_cases hk : k < r * u.length
  · rw [List.getElem?_eq_getElem (by rw [length_block]; exact hk), getElem_block]
    simp only [hk, ↓reduceIte, List.getElem?_eq_getElem (Nat.mod_lt k hu), zero_add, periodicSeq]
    congr 2
  · rw [List.getElem?_eq_none (by rw [length_block]; omega)]
    simp only [hk, ↓reduceIte]

private theorem isClosedWalk_append {T : V → V → Prop} {u v : List V}
    (hu : IsClosedWalk T u) (hv : IsClosedWalk T v)
    (hv0 : v[0]'hv.choose = u[0]'hu.choose) :
    IsClosedWalk T (u ++ v) := by
  rcases hu with ⟨hu0, huw, huc⟩
  rcases hv with ⟨hv0', hvw, hvc⟩
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [isWalk_append_iff]
    exact ⟨huw, hvw, fun _ _ => hv0 ▸ huc⟩
  · rw [List.getElem_append_right (by simp; omega), List.getElem_append_left hu0]
    have hidx : u.length + v.length - 1 - u.length = v.length - 1 := by omega
    simpa [hidx, hv0] using hvc

private theorem isClosedWalk_flatten_replicate {T : V → V → Prop} {u : List V}
    (hu : IsClosedWalk T u) {r : ℕ} (hr : 1 ≤ r) :
    IsClosedWalk T (List.replicate r u).flatten ∧
      (List.replicate r u).flatten[0]'(by
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
        exact Nat.mul_pos (by omega) hu.choose) =
        u[0]'hu.choose := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      exact ⟨by simpa using hu, by simp⟩
    · rcases ih (by omega) with ⟨ihw, ih0⟩
      refine ⟨?_, ?_⟩
      · rw [List.replicate_succ, List.flatten_cons]
        exact isClosedWalk_append hu ihw ih0
      · simp only [List.replicate_succ, List.flatten_cons]
        rw [List.getElem_append_left hu.choose]

private theorem isClosedWalk_rotate {T : V → V → Prop} {w : List V} (hw : IsClosedWalk T w)
    (k : ℕ) :
    IsClosedWalk T (w.rotate k) := by
  rcases hw with ⟨hpos, hwalk, hclose⟩
  have hlen : (w.rotate k).length = w.length := List.length_rotate w k
  refine ⟨hlen ▸ hpos, ?_, ?_⟩
  · intro i hi
    rw [List.getElem_rotate, List.getElem_rotate]
    have hlt : i + 1 < w.length := hlen ▸ hi
    let r := (i + k) % w.length
    have hrlt : r < w.length := Nat.mod_lt _ hpos
    by_cases hlast : r + 1 < w.length
    · have hnext : (i + 1 + k) % w.length = r + 1 := by
        have h1 : i + 1 + k = (i + k) + 1 := by omega
        rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < w.length)]
        · exact Nat.mod_eq_of_lt hlast
      simpa [r, hnext] using hwalk r hlast
    · have hreq : r = w.length - 1 := by omega
      have hnext : (i + 1 + k) % w.length = 0 := by
        have hdiv := Nat.div_add_mod (i + k) w.length
        have hw1 : (i + k) % w.length + 1 = w.length := by dsimp [r] at hreq; omega
        have h2 : i + 1 + k = w.length * ((i + k) / w.length + 1) := by
          calc i + 1 + k = w.length * ((i + k) / w.length) + ((i + k) % w.length + 1) := by omega
            _ = w.length * ((i + k) / w.length) + w.length := by rw [hw1]
            _ = w.length * ((i + k) / w.length + 1) := by ring
        rw [h2, Nat.mul_mod_right]
      simpa [r, hreq, hnext] using hclose
  · rw [List.getElem_rotate, List.getElem_rotate]
    have hidx1 : (w.rotate k).length - 1 = w.length - 1 := by rw [hlen]
    simp only [hidx1, zero_add]
    let r := (w.length - 1 + k) % w.length
    have hrlt : r < w.length := Nat.mod_lt _ hpos
    by_cases hlast : r + 1 < w.length
    · have hkmod : k % w.length = r + 1 := by
        have h1 : k + w.length = (w.length - 1 + k) + 1 := by omega
        have h2 : k % w.length = ((w.length - 1 + k) + 1) % w.length := by
          rw [← h1, Nat.add_mod_right]
        rw [h2, Nat.add_mod]
        have h1lt : 1 % w.length = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1lt]
        exact Nat.mod_eq_of_lt hlast
      simpa [r, hkmod] using hwalk r hlast
    · have hreq : r = w.length - 1 := by omega
      have hkmod : k % w.length = 0 := by
        have hdiv := Nat.div_add_mod (w.length - 1 + k) w.length
        have hw1 : (w.length - 1 + k) % w.length + 1 = w.length := by dsimp [r] at hreq; omega
        have h2 : k + w.length = w.length * ((w.length - 1 + k) / w.length + 1) := by
          calc k + w.length
              = w.length * ((w.length - 1 + k) / w.length) +
                  ((w.length - 1 + k) % w.length + 1) := by omega
            _ = w.length * ((w.length - 1 + k) / w.length) + w.length := by rw [hw1]
            _ = w.length * ((w.length - 1 + k) / w.length + 1) := by ring
        have h3 : (k + w.length) % w.length = 0 := by rw [h2, Nat.mul_mod_right]
        rwa [Nat.add_mod_right] at h3
      simpa [r, hreq, hkmod] using hclose

end RepeatAndWalks

section Construction

variable {A V : Type*}

private theorem isPeriodic_periodicSeq_of_rotate_eq {w : List V} (hw : 0 < w.length)
    {k : ℕ} (hk0 : 0 < k) (hrot : w.rotate k = w) :
    IsPeriodic (periodicSeq w hw) k := by
  refine ⟨hk0, fun i => ?_⟩
  have hpos_z : (0 : ℤ) < w.length := Int.natCast_pos.mpr hw
  let r := (i % (w.length : ℤ)).toNat
  have hr0 : 0 ≤ i % (w.length : ℤ) := Int.emod_nonneg i (ne_of_gt hpos_z)
  have hrlt : r < w.length := by
    have := Int.emod_lt_of_pos i hpos_z
    dsimp only [r]
    omega
  have hmod : ((i + k) % (w.length : ℤ)).toNat = (r + k) % w.length := by
    have hdiv := Int.mul_ediv_add_emod i (w.length : ℤ)
    have hrZ : (r : ℤ) = i % (w.length : ℤ) := Int.toNat_of_nonneg hr0
    have h1 : i + k = (w.length : ℤ) * (i / (w.length : ℤ)) + ((r + k : ℕ) : ℤ) := by
      push_cast
      linarith
    rw [h1, Int.mul_add_emod_self_left, ← Int.natCast_emod, Int.toNat_natCast]
  have hget := congrArg (fun l => l[r]?) hrot
  rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; exact hrlt),
    List.getElem?_eq_getElem hrlt, List.getElem_rotate] at hget
  simp only [periodicSeq, hmod]
  exact Option.some.inj hget

/-- The shift-invariant set of periodic points of least period `q` in `markovShift T` that avoid
every length-`M` factor of `periodicSeq u hu`. -/
@[expose] def SafePeriodic (T : V → V → Prop) (u : List V) (hu : 0 < u.length)
    (M q : ℕ) : Set (ℤ → V) :=
  {y : ℤ → V | y ∈ markovShift T ∧ HasLeastPeriod y q ∧
    ∀ s : ℤ, ¬ OccursIn (block y s M) (periodicSeq u hu)}

theorem safePeriodic_shiftBy_iff (T : V → V → Prop) (u : List V) (hu : 0 < u.length)
    (M q : ℕ) (k : ℤ) (y : ℤ → V) :
    shiftBy k y ∈ SafePeriodic T u hu M q ↔ y ∈ SafePeriodic T u hu M q := by
  simp only [SafePeriodic, Set.mem_ofPred_eq, (markovShift T).shiftBy_mem_iff,
    hasLeastPeriod_shiftBy_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun s => ?_⟩
    have := h3 (s - k)
    rwa [block_shiftBy, sub_add_cancel] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun s => ?_⟩
    rw [block_shiftBy]
    exact h3 (s + k)

/-- Step 1: inside a positive-entropy essential mixing Markov shift, construct a base vertex `v₀`,
a primitive closed walk `u` at `v₀`, and a closed walk `a` at `v₀` of length `≥ N` that never
occurs in `periodicSeq u`. -/
private theorem exists_primitive_and_escape [Finite V] {T : V → V → Prop}
    (hEss : IsEssential T) (hMix : (markovShift T).IsMixing)
    (hposEnt : ((0 : ℝ) : WithBot ℝ) < (markovShift T).topEntropy) :
    ∃ (N : ℕ) (bridge : V → V → List V) (v₀ : V) (u a : List V)
      (hu : IsClosedWalk T u) (ha : IsClosedWalk T a),
      1 ≤ N ∧
      (∀ x y, (bridge x y).length = N) ∧
      (∀ x y, IsWalk T ([x] ++ bridge x y ++ [y])) ∧
      u[0]'hu.choose = v₀ ∧ IsPrimitive u ∧
      a[0]'ha.choose = v₀ ∧ N ≤ a.length ∧
      ¬ OccursIn a (periodicSeq u hu.choose) := by
  classical
  have hYne : ((markovShift T) : Set (ℤ → V)).Nonempty := by
    by_contra h
    have hbot := (Subshift.topEntropy_eq_bot_iff (markovShift T)).mpr
      (Set.not_nonempty_iff_eq_empty.mp h)
    rw [hbot] at hposEnt
    exact not_lt_bot hposEnt
  rcases hYne with ⟨y₀, _⟩
  let v₀ : V := y₀ 0
  rcases exists_uniform_mixing hEss hMix with ⟨N, hN1, hNmix⟩
  choose bridge hblen hbwalk using fun x y => hNmix x y N le_rfl
  let c : List V := [v₀] ++ bridge v₀ v₀
  have hc_closed : IsClosedWalk T c := by
    refine isClosedWalk_append_bridge_closed (isWalk_singleton T v₀) (by simp) ?_
    simpa using hbwalk v₀ v₀
  let yc : ℤ → V := periodicSeq c hc_closed.choose
  have hyc_mem : yc ∈ markovShift T := periodicSeq_mem_markovShift hc_closed
  rcases exists_hasLeastPeriod_of_isPeriodic (isPeriodic_periodicSeq c hc_closed.choose) with
    ⟨p, _, hlp⟩
  let u : List V := block yc 0 p
  have hulen : u.length = p := length_block yc 0 p
  have hupos : 0 < u.length := hulen ▸ hlp.left.left
  have hu_closed : IsClosedWalk T u := by
    refine ⟨hupos,
      isWalk_of_mem_language_markovShift ((markovShift T).block_mem_language hyc_mem 0 p), ?_⟩
    have h1 : u[u.length - 1]'(by omega) = yc ((p - 1 : ℕ) : ℤ) := by
      simp [u, hulen]
    have h2 : u[0]'hupos = yc 0 := by simp [u]
    have h3 : yc (((p - 1 : ℕ) : ℤ) + 1) = yc 0 := by
      have hp1 : ((p - 1 : ℕ) : ℤ) + 1 = 0 + (p : ℤ) := by have := hlp.left.left; omega
      dsimp only [yc]
      rw [hp1, hlp.left.right 0]
    rw [h1, h2, ← h3]
    exact (mem_markovShift.mp hyc_mem) _
  have hu0 : u[0]'hu_closed.choose = v₀ := by
    simp only [u, getElem_block, zero_add, Nat.cast_zero, yc, periodicSeq]
    simp [c]
  have hyc_eq : periodicSeq u hu_closed.choose = yc := by
    refine isPeriodic_eq_of_block_eq (isPeriodic_periodicSeq u hu_closed.choose)
      (hulen ▸ hlp.left) 0 ?_
    rw [block_periodicSeq_zero, hulen]
  have hu_prim : IsPrimitive u :=
    ⟨hupos, fun k hk0 hkl hrot =>
      hlp.right k hk0 (hulen ▸ hkl) (by
        change IsPeriodic yc k
        rw [← hyc_eq]
        exact isPeriodic_periodicSeq_of_rotate_eq hu_closed.choose hk0 hrot)⟩
  -- Pick a block `z` of length `K` in `markovShift T` that does not occur in `periodicSeq u`.
  rcases Subshift.tendsto_log_blockCount_div (X := markovShift T)
    ⟨yc, hyc_mem⟩ with ⟨hY, hhY, _⟩
  have hYpos : 0 < hY := by rwa [hhY, WithBot.coe_lt_coe] at hposEnt
  have hev := Subshift.eventually_exp_le_blockCount (X := markovShift T) (r := hY / 2)
    (by rw [hhY, WithBot.coe_lt_coe]; linarith)
  have hev_gt : ∀ᶠ K : ℕ in Filter.atTop, (p : ℝ) < Real.exp ((hY / 2) * K) := by
    have hlim : Filter.Tendsto (fun K : ℕ => Real.exp ((hY / 2) * K)) Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop)
    exact hlim.eventually_gt_atTop (p : ℝ)
  rcases ((hev.and hev_gt).and (Filter.eventually_ge_atTop 1)).exists with ⟨K, ⟨hKexp, hKp⟩, hK1⟩
  have hKcard : p < (markovShift T).blockCount K := by
    have : (p : ℝ) < ((markovShift T).blockCount K : ℝ) := lt_of_lt_of_le hKp hKexp
    exact_mod_cast this
  have hfinK : ((markovShift T).blocks K).Finite := (markovShift T).blocks_finite K
  let perBlocks : Finset (List V) :=
    (Finset.range p).image fun (r : ℕ) => block (periodicSeq u hu_closed.choose) (r : ℤ) K
  have hper_le : perBlocks.card ≤ p :=
    Finset.card_image_le.trans (by simp)
  have hYfin_card : hfinK.toFinset.card = (markovShift T).blockCount K :=
    (markovShift T).card_toFinset_blocks K
  have hnot_sub : ¬ (hfinK.toFinset ⊆ perBlocks) := fun hsub => by
    have := (Finset.card_le_card hsub).trans hper_le
    omega
  rcases Finset.not_subset.mp hnot_sub with ⟨z, hzY, hzNotPer⟩
  have hzblk : z ∈ (markovShift T).blocks K := (Set.Finite.mem_toFinset hfinK).mp hzY
  have hzpos : 0 < z.length := by rw [hzblk.right]; omega
  have hzwalk : IsWalk T z := isWalk_of_mem_language_markovShift hzblk.left
  have hz_not_occ : ¬ OccursIn z (periodicSeq u hu_closed.choose) := by
    rintro ⟨i, hi⟩
    refine hzNotPer (Finset.mem_image.mpr ?_)
    have hpos_p : (0 : ℤ) < p := Int.natCast_pos.mpr hlp.left.left
    let r : ℤ := i % p
    have hr0 : 0 ≤ r := Int.emod_nonneg i (ne_of_gt hpos_p)
    have hrlt : r < p := Int.emod_lt_of_pos i hpos_p
    refine ⟨r.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← hi, hzblk.right, block_eq_iff]
    intro k hk
    have hdiv := Int.mul_ediv_add_emod i p
    have hrZ : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hshift : i + k = (r.toNat + k : ℤ) + (i / p) * p := by dsimp only [r] at *; linarith
    rw [hshift, hyc_eq]
    dsimp only [yc]
    rw [isPeriodic_add_mul hlp.left]
  -- Build closed walk `a := [v₀] ++ bridge v₀ z[0] ++ z ++ bridge z.last v₀`.
  let aPre : List V := [v₀] ++ bridge v₀ (z[0]'hzpos) ++ z
  have haPre_walk : IsWalk T aPre :=
    isWalk_append_bridge_append (isWalk_singleton T v₀) hzwalk (by simp) hzpos
      (by simpa using hbwalk v₀ (z[0]'hzpos))
  have haPre_pos : 0 < aPre.length := by simp [aPre]
  have haPre_0 : aPre[0]'haPre_pos = v₀ := by simp [aPre]
  have haPre_last : aPre[aPre.length - 1]'(by omega) = z[z.length - 1]'(by omega) := by
    dsimp only [aPre]
    rw [List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega
  let a : List V := aPre ++ bridge (z[z.length - 1]'(by omega)) v₀
  have ha_closed : IsClosedWalk T a := by
    refine isClosedWalk_append_bridge_closed haPre_walk haPre_pos ?_
    rw [haPre_last, haPre_0]
    exact hbwalk _ _
  have ha0 : a[0]'ha_closed.choose = v₀ := by
    dsimp only [a]
    rw [List.getElem_append_left haPre_pos, haPre_0]
  have haz : z <:+: a := ⟨[v₀] ++ bridge v₀ (z[0]'hzpos), bridge (z[z.length - 1]'(by omega)) v₀, by
    simp [a, aPre, List.append_assoc]⟩
  have ha_not_occ : ¬ OccursIn a (periodicSeq u hu_closed.choose) := fun hocc =>
    hz_not_occ (occursIn_of_infix haz hocc)
  have ha_len : N ≤ a.length := by
    simp [a, aPre, hblen]; omega
  exact ⟨N, bridge, v₀, u, a, hu_closed, ha_closed, hN1, hblen, hbwalk, hu0, hu_prim, ha0, ha_len,
    ha_not_occ⟩

open Classical in
/-- Step 2: closed walks of length `L` starting with `a` (for `L ≥ a.length + 2 * N + 1`) inject
from `(markovShift T).blocks (L - a.length - 2 * N)`. -/
private theorem card_closedWalks_prefix [Finite V] {T : V → V → Prop}
    (hEss : IsEssential T) {N : ℕ} (bridge : V → V → List V)
    (hblen : ∀ x y, (bridge x y).length = N)
    (hbwalk : ∀ x y, IsWalk T ([x] ++ bridge x y ++ [y]))
    {v₀ : V} {a : List V} (ha : IsClosedWalk T a) (ha0 : a[0]'ha.choose = v₀)
    {L : ℕ} (hL : a.length + 2 * N + 1 ≤ L) :
    let W : Finset (List V) :=
      ((markovShift T).blocks_finite L).toFinset.filter fun w =>
        IsClosedWalk T w ∧ w.take a.length = a
    (markovShift T).blockCount (L - a.length - 2 * N) ≤ W.card := by
  intro W
  have hapos : 0 < a.length := ha.choose
  let m := L - a.length - 2 * N
  have hm1 : 1 ≤ m := by
    dsimp only [m]
    omega
  have hfinM : ((markovShift T).blocks m).Finite := (markovShift T).blocks_finite m
  let enc : List V → List V := fun b =>
    if hb : 0 < b.length then
      a ++ bridge (a[a.length - 1]'(by omega)) (b[0]'hb) ++ b ++
        bridge (b[b.length - 1]'(by omega)) v₀
    else []
  have hmaps : ∀ b ∈ hfinM.toFinset, enc b ∈ W := by
    intro b hb
    have hbm : b ∈ (markovShift T).blocks m := (Set.Finite.mem_toFinset hfinM).mp hb
    have hbpos : 0 < b.length := by
      rw [hbm.right]
      omega
    have hbwalk_b : IsWalk T b := isWalk_of_mem_language_markovShift hbm.left
    have hpre_walk : IsWalk T (a ++ bridge (a[a.length - 1]'(by omega)) (b[0]'hbpos) ++ b) :=
      isWalk_append_bridge_append ha.choose_spec.left hbwalk_b hapos hbpos (hbwalk _ _)
    have hpre_pos : 0 < (a ++ bridge (a[a.length - 1]'(by omega)) (b[0]'hbpos) ++ b).length := by
      simp only [List.length_append]
      omega
    have hpre_0 :
        (a ++ bridge (a[a.length - 1]'(by omega)) (b[0]'hbpos) ++ b)[0]'hpre_pos = v₀ := by
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left hapos, ha0]
    have hpre_last : (a ++ bridge (a[a.length - 1]'(by omega)) (b[0]'hbpos) ++ b)[
        (a ++ bridge (a[a.length - 1]'(by omega)) (b[0]'hbpos) ++ b).length - 1]'(by omega) =
        b[b.length - 1]'(by omega) := by
      rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
      congr 1
      simp only [List.length_append]
      omega
    have hclosed : IsClosedWalk T (enc b) := by
      simp only [enc, hbpos, ↓reduceDIte]
      refine isClosedWalk_append_bridge_closed hpre_walk hpre_pos ?_
      rw [hpre_last, hpre_0]
      exact hbwalk _ _
    have hlen : (enc b).length = L := by
      simp only [enc, hbpos, ↓reduceDIte, List.length_append, hblen]
      rw [hbm.right]
      dsimp only [m]
      omega
    have htake : (enc b).take a.length = a := by
      simp only [enc, hbpos, ↓reduceDIte, List.append_assoc]
      exact List.take_left
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset ((markovShift T).blocks_finite L)).mpr
      ⟨mem_language_markovShift_of_isWalk hEss (by rw [hlen]; omega) hclosed.choose_spec.left,
        hlen⟩, hclosed, htake⟩
  have hinj : Set.InjOn enc (hfinM.toFinset : Set (List V)) := by
    intro b₁ hb₁ b₂ hb₂ heq
    have hb₁m : b₁ ∈ (markovShift T).blocks m := (Set.Finite.mem_toFinset hfinM).mp hb₁
    have hb₂m : b₂ ∈ (markovShift T).blocks m := (Set.Finite.mem_toFinset hfinM).mp hb₂
    have hp₁ : 0 < b₁.length := by
      rw [hb₁m.right]
      omega
    have hp₂ : 0 < b₂.length := by
      rw [hb₂m.right]
      omega
    have hdrop := congrArg (fun l => (l.drop (a.length + N)).take m) heq
    have hrec : ∀ (b : List V) (hb : 0 < b.length), b.length = m →
        ((enc b).drop (a.length + N)).take m = b := by
      intro b hb hbl
      simp only [enc, hb, ↓reduceDIte]
      have h1 : (a ++ bridge (a[a.length - 1]'(by omega)) (b[0]'hb)).length = a.length + N := by
        simp [hblen]
      rw [List.append_assoc (a ++ bridge _ _), List.drop_left' h1, ← hbl, List.take_left]
    rw [hrec b₁ hp₁ hb₁m.right, hrec b₂ hp₂ hb₂m.right] at hdrop
    exact hdrop
  have hcardM : (markovShift T).blockCount m = hfinM.toFinset.card :=
    ((markovShift T).card_toFinset_blocks m).symm
  rw [hcardM, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
    exact hmaps b hb

private theorem ofFn_flatten_length {d q : ℕ} {S : Finset (List V)}
    (hlen : ∀ w ∈ S, w.length = d) (f : Fin q → S) :
    (List.ofFn fun i => (f i).val).flatten.length = q * d := by
  have hflat : (List.ofFn fun i => (f i).val).flatten = (List.ofFn f).flatMap Subtype.val := by
    rw [List.flatMap_def, List.map_ofFn]
    rfl
  rw [hflat, List.length_flatMap_of_forall_length_eq (fun w _ => hlen w.val w.property),
    List.length_ofFn]

private theorem ofFn_flatten_inj {d q : ℕ} (hd : 0 < d) {S : Finset (List V)}
    (hlen : ∀ w ∈ S, w.length = d) {f₁ f₂ : Fin q → S}
    (heq : (List.ofFn fun i => (f₁ i).val).flatten =
      (List.ofFn fun i => (f₂ i).val).flatten) : f₁ = f₂ := by
  have hflat (f : Fin q → S) :
      (List.ofFn fun i => (f i).val).flatten = (List.ofFn f).flatMap Subtype.val := by
    rw [List.flatMap_def, List.map_ofFn]
    rfl
  rw [hflat f₁, hflat f₂] at heq
  have hlist : List.ofFn f₁ = List.ofFn f₂ :=
    flatMap_injective_of_forall_length_eq hd
      (fun w : S => hlen w.val w.property) Subtype.val_injective heq
  funext i
  have := congrArg (fun l => l[i.val]?) hlist
  simpa [i.isLt] using this

private theorem isClosedWalk_flatten_at {T : V → V → Prop} {v₀ : V} (ws : List (List V))
    (hne : ws ≠ [])
    (hclosed : ∀ w ∈ ws, ∃ hw : IsClosedWalk T w, w[0]'hw.choose = v₀) :
    ∃ hw : IsClosedWalk T ws.flatten, ws.flatten[0]'hw.choose = v₀ := by
  induction ws with
  | nil => exact (hne rfl).elim
  | cons w ws ih =>
    rcases hclosed w List.mem_cons_self with ⟨hw, hw0⟩
    cases ws with
    | nil =>
      simpa using ⟨hw, hw0⟩
    | cons w' ws' =>
      rcases ih (List.cons_ne_nil _ _) (fun u hu => hclosed u (List.mem_cons_of_mem w hu)) with
        ⟨htl, htl0⟩
      refine ⟨isClosedWalk_append hw htl (htl0.trans hw0.symm), ?_⟩
      simp only [List.flatten_cons]
      rw [List.getElem_append_left hw.choose]
      exact hw0

/-- Every subword of length `D + 1 + a.length` inside a concatenation of pieces of lengths
`D` or `D + 1` (each beginning with `a`) contains `a` as an infix. -/
private theorem prefix_occurs_in_piece_concat {D : ℕ} {a : List V} (hapos : 0 < a.length)
    (hDa : a.length ≤ D) {ws : List (List V)}
    (hlen : ∀ w ∈ ws, w.length = D ∨ w.length = D + 1)
    (hpref : ∀ w ∈ ws, w.take a.length = a)
    {s : ℕ} (hs : s + (D + 1 + a.length) ≤ ws.flatten.length) :
    a <:+: (ws.flatten.drop s).take (D + 1 + a.length) := by
  induction ws generalizing s with
  | nil => simp at hs
  | cons w ws ih =>
    simp only [List.flatten_cons, List.length_append] at hs ⊢
    have hwlen := hlen w List.mem_cons_self
    by_cases hsw : w.length ≤ s
    · rw [List.drop_append, List.drop_eq_nil_of_le hsw, List.nil_append]
      exact ih (fun u hu => hlen u (List.mem_cons_of_mem w hu))
        (fun u hu => hpref u (List.mem_cons_of_mem w hu)) (by omega)
    · -- `s < w.length`: the next piece in `ws` starts at offset `w.length - s ≤ D + 1`.
      cases ws with
      | nil =>
        simp only [List.flatten_nil, List.length_nil, add_zero] at hs
        rcases hwlen with h | h <;> omega
      | cons w' ws' =>
        have hw'len := hlen w' (List.mem_cons_of_mem w List.mem_cons_self)
        have hw'pref := hpref w' (List.mem_cons_of_mem w List.mem_cons_self)
        have hgap : w.length - s ≤ D + 1 := by rcases hwlen with h | h <;> omega
        have hdrop' : (w ++ (w' :: ws').flatten).drop s = w.drop s ++ w' ++ ws'.flatten := by
          rw [List.drop_append, List.flatten_cons, List.append_assoc]
          have h0 : s - w.length = 0 := by omega
          simp [h0]
        rw [hdrop']
        have hdl : (w.drop s).length = w.length - s := List.length_drop
        have ha_eq : (((w.drop s ++ w' ++ ws'.flatten).take (D + 1 + a.length)).drop
            (w.length - s)).take a.length = a := by
          rw [List.drop_take, List.take_take, List.append_assoc, List.drop_left' hdl]
          have hmin : min a.length (D + 1 + a.length - (w.length - s)) = a.length := by omega
          rw [hmin, List.take_append_of_le_length (by rcases hw'len with h | h <;> omega), hw'pref]
        have hinf : (((w.drop s ++ w' ++ ws'.flatten).take (D + 1 + a.length)).drop
            (w.length - s)).take a.length <:+:
            (w.drop s ++ w' ++ ws'.flatten).take (D + 1 + a.length) :=
          (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
        rwa [ha_eq] at hinf

/-- The periodic extension of any nonempty concatenation of pieces of lengths `D` or `D + 1`
starting with `a` has `a` occurring in every block of length `D + 1 + a.length`. -/
private theorem prefix_occurs_in_periodic_piece_concat {D : ℕ} {a : List V} (hapos : 0 < a.length)
    (hDa : a.length ≤ D) {ws : List (List V)}
    (hlen : ∀ w ∈ ws, w.length = D ∨ w.length = D + 1)
    (hpref : ∀ w ∈ ws, w.take a.length = a)
    (hcpos : 0 < ws.flatten.length) (s : ℤ) :
    a <:+: block (periodicSeq ws.flatten hcpos) s (D + 1 + a.length) := by
  have hpos_z : (0 : ℤ) < ws.flatten.length := Int.natCast_pos.mpr hcpos
  let r : ℕ := (s % (ws.flatten.length : ℤ)).toNat
  have hrlt : r < ws.flatten.length := by
    have h0 : 0 ≤ s % (ws.flatten.length : ℤ) := Int.emod_nonneg s (ne_of_gt hpos_z)
    have hlt : s % (ws.flatten.length : ℤ) < ws.flatten.length := Int.emod_lt_of_pos s hpos_z
    dsimp only [r]; omega
  let reps : ℕ := D + 1 + a.length + 2
  have hblk_eq : block (periodicSeq ws.flatten hcpos) s (D + 1 + a.length) =
      (((List.replicate reps ws.flatten).flatten).drop r).take (D + 1 + a.length) := by
    have hlen_rep : (List.replicate reps ws.flatten).flatten.length = reps * ws.flatten.length := by
      simp
    have hbound : r + (D + 1 + a.length) ≤ reps * ws.flatten.length := by
      dsimp only [reps]; nlinarith
    apply List.ext_getElem?
    intro k
    by_cases hk : k < D + 1 + a.length
    · rw [List.getElem?_eq_getElem (by rw [length_block]; exact hk), getElem_block,
        List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_flatten_replicate]
      have hlt : r + k < reps * ws.flatten.length := by omega
      simp only [hlt, ↓reduceIte, List.getElem?_eq_getElem (Nat.mod_lt _ hcpos), periodicSeq]
      congr 2
      have hdiv := Int.mul_ediv_add_emod s (ws.flatten.length : ℤ)
      have hr0 : 0 ≤ s % (ws.flatten.length : ℤ) := Int.emod_nonneg s (ne_of_gt hpos_z)
      have hrZ : (r : ℤ) = s % (ws.flatten.length : ℤ) := Int.toNat_of_nonneg hr0
      have h1 : s + k = (ws.flatten.length : ℤ) * (s / (ws.flatten.length : ℤ)) +
          ((r + k : ℕ) : ℤ) := by push_cast; linarith
      rw [h1, Int.mul_add_emod_self_left, ← Int.natCast_emod, Int.toNat_natCast]
    · rw [List.getElem?_eq_none (by rw [length_block]; omega),
        List.getElem?_eq_none (by simp [hlen_rep]; omega)]
  rw [hblk_eq]
  have hrep_flat : ∀ k : ℕ, (List.replicate k ws.flatten).flatten =
      ((List.replicate k ws).flatten).flatten := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]
  rw [hrep_flat reps]
  have hmem_rep : ∀ w ∈ (List.replicate reps ws).flatten, w ∈ ws := by
    intro w hw
    rcases List.mem_flatten.mp hw with ⟨l, hl, hwl⟩
    exact (List.eq_of_mem_replicate hl) ▸ hwl
  refine prefix_occurs_in_piece_concat hapos hDa (fun w hw => hlen w (hmem_rep w hw))
    (fun w hw => hpref w (hmem_rep w hw)) ?_
  rw [← hrep_flat reps, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  dsimp only [reps]; nlinarith

/-- Step 5: the closed walk `w₀ = a u^R a u^R a u^{2R}` is primitive whenever `R * p` is large
and `a` does not occur in `u^∞`. -/
private theorem isPrimitive_triple_marker {u a : List V} (hu : 0 < u.length)
    (ha_not_u : ¬ OccursIn a (periodicSeq u hu))
    {R : ℕ} (hR : 2 * a.length + u.length + 1 ≤ R * u.length) :
    IsPrimitive (a ++ (List.replicate R u).flatten ++ a ++ (List.replicate R u).flatten ++ a ++
      (List.replicate (2 * R) u).flatten) := by
  let p := u.length
  let L := a.length
  let Rp := R * p
  have hRp : 2 * L + p + 1 ≤ Rp := hR
  let w₀ := a ++ (List.replicate R u).flatten ++ a ++ (List.replicate R u).flatten ++ a ++
    (List.replicate (2 * R) u).flatten
  have hw₀len : w₀.length = 3 * L + 4 * Rp := by
    simp only [w₀, List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul, p, L, Rp]
    ring
  have hw₀pos : 0 < w₀.length := by
    rw [hw₀len]
    omega
  refine ⟨hw₀pos, fun k hk0 hkl hrot => ?_⟩
  let y₀ := periodicSeq w₀ hw₀pos
  have hy₀_perP : IsPeriodic y₀ w₀.length := isPeriodic_periodicSeq w₀ hw₀pos
  have hy₀_perK : IsPeriodic y₀ k := isPeriodic_periodicSeq_of_rotate_eq hw₀pos hk0 hrot
  -- Replace `k` by `g = Nat.gcd k w₀.length` (so `g ∣ w₀.length` and `g ≤ w₀.length / 2`).
  let g := Nat.gcd k w₀.length
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left w₀.length hk0
  have hgdvd : g ∣ w₀.length := Nat.gcd_dvd_right k w₀.length
  have hglt : g < w₀.length := lt_of_le_of_lt (Nat.le_of_dvd hk0 (Nat.gcd_dvd_left k w₀.length)) hkl
  have hgle : 2 * g ≤ w₀.length := by
    rcases hgdvd with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      by_contra hqlt
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl
      · exact (ne_of_gt hw₀pos) (by simpa using hq)
      · exact (ne_of_gt hglt) (by simpa using hq)
    nlinarith
  have hy₀_perG : IsPeriodic y₀ g := isPeriodic_gcd hy₀_perK hy₀_perP
  -- Locate the `2R`-run of `u` in `y₀` at `pos₃ = 3 * L + 2 * Rp`.
  let pos₃ : ℕ := 3 * L + 2 * Rp
  have h2Rp : 2 * R * p = 2 * Rp := by
    dsimp only [Rp]
    ring
  have hpos₃_u : block y₀ (pos₃ : ℤ) (2 * Rp) = (List.replicate (2 * R) u).flatten := by
    have h1 : block y₀ 0 w₀.length = w₀ := block_periodicSeq_zero w₀ hw₀pos
    have h2 := congrArg (List.drop pos₃) h1
    rw [block_drop, zero_add] at h2
    have hlen_sub : w₀.length - pos₃ = 2 * Rp := by
      rw [hw₀len]
      dsimp only [pos₃]
      omega
    rw [hlen_sub] at h2
    have hpre_len : (a ++ (List.replicate R u).flatten ++ a ++
        (List.replicate R u).flatten ++ a).length = pos₃ := by
      simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
        smul_eq_mul, pos₃, L, p, Rp]
      ring
    rw [List.drop_left' hpre_len] at h2
    exact h2
  -- Locate copy 1 of `a` at `0` (and `w₀.length`) and copy 2 of `a` at `w₀.length + L + Rp`.
  have ha_at_0 : block y₀ 0 L = a := by
    have h1 := congrArg (List.take L) (block_periodicSeq_zero w₀ hw₀pos)
    rw [block_take, Nat.min_eq_left (by rw [hw₀len]; omega)] at h1
    rw [h1]
    simp only [w₀, List.append_assoc]
    exact List.take_left
  have ha_at_P : block y₀ (w₀.length : ℤ) L = a := by
    rw [← ha_at_0, block_eq_iff]
    intro j _
    rw [zero_add, add_comm, hy₀_perP.right]
  have ha_at_P2 : block y₀ ((w₀.length + L + Rp : ℕ) : ℤ) L = a := by
    have h1 := congrArg (fun l => (l.drop (L + Rp)).take L) (block_periodicSeq_zero w₀ hw₀pos)
    rw [block_drop, block_take, zero_add, Nat.min_eq_left (by rw [hw₀len]; omega)] at h1
    have hpref : (a ++ (List.replicate R u).flatten).length = L + Rp := by simp [L, p, Rp]
    have hdrop : (w₀.drop (L + Rp)).take L = a := by
      simp only [w₀, List.append_assoc]
      rw [← List.append_assoc a (List.replicate R u).flatten, List.drop_left' hpref, List.take_left]
    rw [hdrop] at h1
    rw [← h1, block_eq_iff]
    intro j _
    have hcast : ((w₀.length + L + Rp : ℕ) : ℤ) + j =
        (((L + Rp : ℕ) : ℤ) + j) + (w₀.length : ℤ) := by
      push_cast
      ring
    rw [hcast, hy₀_perP.right]
  -- Now split into three elementary `omega` cases on `g`:
  by_cases hg1 : g < L
  · -- Case 1: `g < L`: Fine–Wilf on `[pos₃, pos₃ + 2 * Rp)` forces `y₀ = shift (periodicSeq u)`.
    have hblk_u : block y₀ (pos₃ : ℤ) (g + p) =
        block (shiftBy (-(pos₃ : ℤ)) (periodicSeq u hu)) (pos₃ : ℤ) (g + p) := by
      have htake := congrArg (List.take (g + p)) hpos₃_u
      rw [block_take, Nat.min_eq_left (by omega : g + p ≤ 2 * Rp)] at htake
      rw [htake, block_shiftBy, add_neg_cancel]
      have hrep := congrArg (List.take (g + p)) (block_periodicSeq_flatten_replicate u hu (2 * R))
      rw [h2Rp, block_take, Nat.min_eq_left (by omega : g + p ≤ 2 * Rp)] at hrep
      exact hrep.symm
    have hper_sh : IsPeriodic (shiftBy (-(pos₃ : ℤ)) (periodicSeq u hu)) p :=
      (isPeriodic_shiftBy_iff _ _ _).mpr (isPeriodic_periodicSeq u hu)
    have heq := isPeriodic_eq_of_block_eq_add hy₀_perG hper_sh (pos₃ : ℤ) hblk_u
    have ha_occ : OccursIn a (shiftBy (-(pos₃ : ℤ)) (periodicSeq u hu)) :=
      ⟨0, by
        rw [← heq]
        exact ha_at_0⟩
    exact ha_not_u ((occursIn_shiftBy_iff _ _ _).mp ha_occ)
  · -- Cases 2 & 3: `L ≤ g ≤ w₀.length / 2`. Shifted `[pos₃ + g, pos₃ + g + 2 * Rp)` is `u^(2R)`.
    have hsh_u : block y₀ ((pos₃ + g : ℕ) : ℤ) (2 * Rp) = (List.replicate (2 * R) u).flatten := by
      rw [← hpos₃_u, block_eq_iff]
      intro j _
      have hcast : ((pos₃ + g : ℕ) : ℤ) + j = ((pos₃ : ℤ) + j) + (g : ℤ) := by
        push_cast
        ring
      rw [hcast, hy₀_perG.right]
    have hsh_in_u : OccursIn (block y₀ ((pos₃ + g : ℕ) : ℤ) (2 * Rp)) (periodicSeq u hu) := by
      rw [hsh_u]
      exact ⟨0, by
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
        exact block_periodicSeq_flatten_replicate u hu (2 * R)⟩
    have hcontra_at : ∀ t : ℕ, pos₃ + g ≤ t → t + L ≤ pos₃ + g + 2 * Rp →
        block y₀ (t : ℤ) L = a → False := by
      intro t ht1 ht2 hblk
      let off : ℕ := t - (pos₃ + g)
      have hinf : block y₀ (t : ℤ) L <:+: block y₀ ((pos₃ + g : ℕ) : ℤ) (2 * Rp) := by
        have heq : block y₀ (t : ℤ) L =
            ((block y₀ ((pos₃ + g : ℕ) : ℤ) (2 * Rp)).drop off).take L := by
          rw [block_drop, block_take, Nat.min_eq_left (by dsimp only [off]; omega)]
          have hidx : ((pos₃ + g : ℕ) : ℤ) + off = (t : ℤ) := by dsimp only [off]; omega
          rw [hidx]
        rw [heq]
        exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
      exact ha_not_u (occursIn_of_infix (hblk ▸ hinf) hsh_in_u)
    by_cases hg2 : g ≤ 2 * Rp
    · exact hcontra_at w₀.length (by rw [hw₀len]; dsimp only [pos₃]; omega)
        (by rw [hw₀len]; dsimp only [pos₃]; omega) ha_at_P
    · have hgle' : 2 * g ≤ 3 * L + 4 * Rp := hw₀len ▸ hgle
      exact hcontra_at (w₀.length + L + Rp) (by rw [hw₀len]; dsimp only [pos₃]; omega)
        (by rw [hw₀len]; dsimp only [pos₃]; omega) ha_at_P2

/-- Any cyclic rotation of `a u^R a u^R a u^{2R}` contains `a`, `u^R`, and `a` in order. -/
private theorem rotation_contains_a_uR_a {u a : List V} {R k₀ : ℕ}
    (hk₀ : k₀ < (a ++ (List.replicate R u).flatten ++ a ++ (List.replicate R u).flatten ++ a ++
      (List.replicate (2 * R) u).flatten).length) :
    let w₀ := a ++ (List.replicate R u).flatten ++ a ++ (List.replicate R u).flatten ++ a ++
      (List.replicate (2 * R) u).flatten
    let m := w₀.rotate k₀
    ∃ offL offU offR : ℕ,
      offL + a.length ≤ offU ∧
      offU + R * u.length ≤ offR ∧
      offR + a.length ≤ m.length ∧
      (m.drop offL).take a.length = a ∧
      (m.drop offU).take (R * u.length) = (List.replicate R u).flatten ∧
      (m.drop offR).take a.length = a := by
  intro w₀ m
  let p := u.length
  let L := a.length
  let Rp := R * p
  let A₁ := a ++ (List.replicate R u).flatten
  let A₂ := a ++ (List.replicate R u).flatten
  let A₃ := a ++ (List.replicate (2 * R) u).flatten
  have hw₀eq : w₀ = A₁ ++ A₂ ++ A₃ := by simp [w₀, A₁, A₂, A₃, List.append_assoc]
  have hA₁len : A₁.length = L + Rp := by simp [A₁, L, p, Rp]
  have hA₃len : A₃.length = L + 2 * Rp := by
    simp only [A₃, List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul, L, p, Rp]
    ring
  have hw₀len : w₀.length = 3 * L + 4 * Rp := by
    rw [hw₀eq, List.length_append, List.length_append, hA₁len, hA₃len]
    ring
  have hmlen : m.length = w₀.length := List.length_rotate w₀ k₀
  have hk₀lt : k₀ < w₀.length := hk₀
  have hm_slice : m = ((w₀ ++ w₀).drop k₀).take w₀.length := by
    dsimp only [m]
    rw [List.rotate_eq_drop_append_take hk₀lt.le]
    have hdrop : (w₀ ++ w₀).drop k₀ = w₀.drop k₀ ++ w₀ := List.drop_append_of_le_length hk₀lt.le
    have hlen_le : (w₀.drop k₀).length ≤ w₀.length := by
      rw [List.length_drop]
      omega
    have hsub : w₀.length - (w₀.drop k₀).length = k₀ := by
      rw [List.length_drop]
      omega
    conv_rhs => rw [hdrop, List.take_append, List.take_of_length_le hlen_le, hsub]
  -- Extract any subword of `w₀ ++ w₀` lying inside `[k₀, k₀ + w₀.length)`.
  have hsub : ∀ (pos len : ℕ) (sub : List V),
      k₀ ≤ pos → pos + len ≤ k₀ + w₀.length →
      ((w₀ ++ w₀).drop pos).take len = sub →
      (m.drop (pos - k₀)).take len = sub := by
    intro pos len sub h1 h2 heq
    rw [hm_slice, List.drop_take, List.drop_drop, List.take_take]
    have ha : k₀ + (pos - k₀) = pos := by omega
    have hb : min len (w₀.length - (pos - k₀)) = len := by omega
    rw [ha, hb, heq]
  have hw₂ : w₀ ++ w₀ = A₁ ++ A₂ ++ A₃ ++ A₁ ++ A₂ ++ A₃ := by
    rw [hw₀eq]
    simp [List.append_assoc]
  have hRp_eq : R * u.length = Rp := rfl
  have hL_eq : a.length = L := rfl
  have hA₃_pref : ((w₀ ++ w₀).drop (2 * L + 2 * Rp)).take L = a := by
    rw [hw₂]
    simp only [List.append_assoc, A₃]
    have hpre : (A₁ ++ A₂).length = 2 * L + 2 * Rp := by
      rw [List.length_append, hA₁len]
      ring
    rw [← List.append_assoc A₁ A₂, List.drop_left' hpre, List.take_left]
  have hw₀_pref : ((w₀ ++ w₀).drop w₀.length).take L = a := by
    rw [List.drop_left' rfl]
    simp only [w₀, List.append_assoc]
    exact List.take_left
  -- Helper: check subwords of `w₀ ++ w₀` at explicit offsets.
  by_cases hc1 : k₀ ≤ L + Rp
  · -- Arc `A₂ ++ a` sits at `[L + Rp, 3 * L + 2 * Rp)` inside `w₀`.
    refine ⟨L + Rp - k₀, 2 * L + Rp - k₀, 2 * L + 2 * Rp - k₀,
      by omega, by omega, by omega, ?_, ?_, ?_⟩
    · refine hsub (L + Rp) L a (by omega) (by omega) ?_
      rw [hw₂]
      simp only [List.append_assoc, A₂]
      rw [List.drop_left' hA₁len, List.take_left]
    · refine hsub (2 * L + Rp) Rp (List.replicate R u).flatten (by omega) (by omega) ?_
      rw [hw₂]
      simp only [List.append_assoc, A₂]
      have hpre : (A₁ ++ a).length = 2 * L + Rp := by
        rw [List.length_append, hA₁len, hL_eq]
        ring
      rw [← List.append_assoc A₁ a, List.drop_left' hpre, List.take_left' (by simp [p, Rp])]
    · exact hsub (2 * L + 2 * Rp) L a (by omega) (by omega) hA₃_pref
  · by_cases hc2 : k₀ ≤ 2 * L + 2 * Rp
    · -- Arc `A₃ ++ a` sits at `[2 * L + 2 * Rp, 4 * L + 4 * Rp)` inside `w₀ ++ w₀`.
      refine ⟨2 * L + 2 * Rp - k₀, 3 * L + 2 * Rp - k₀, 3 * L + 4 * Rp - k₀,
        by omega, by omega, by omega, ?_, ?_, ?_⟩
      · exact hsub (2 * L + 2 * Rp) L a (by omega) (by omega) hA₃_pref
      · refine hsub (3 * L + 2 * Rp) Rp (List.replicate R u).flatten (by omega) (by omega) ?_
        rw [hw₂]
        simp only [List.append_assoc, A₃, show 2 * R = R + R by ring, List.replicate_add,
          List.flatten_append]
        have hpre : ((A₁ ++ A₂) ++ a).length = 3 * L + 2 * Rp := by
          rw [List.length_append, List.length_append, hA₁len, hL_eq]
          ring
        rw [← List.append_assoc A₁ A₂, ← List.append_assoc (A₁ ++ A₂) a,
          List.drop_left' hpre, List.take_left' (by simp [p, Rp])]
      · exact hsub (3 * L + 4 * Rp) L a (by omega) (by omega) (hw₀len ▸ hw₀_pref)
    · -- Arc `A₁ ++ a` (in second copy of `w₀`) sits at `[w₀.length, w₀.length + 2 * L + Rp)`.
      have hk₀_bd : k₀ < 3 * L + 4 * Rp := hw₀len ▸ hk₀lt
      refine ⟨w₀.length - k₀, w₀.length + L - k₀, w₀.length + L + Rp - k₀,
        by omega, by omega, by omega, ?_, ?_, ?_⟩
      · exact hsub w₀.length L a (by omega) (by omega) hw₀_pref
      · refine hsub (w₀.length + L) Rp (List.replicate R u).flatten (by omega) (by omega) ?_
        have hsplit : w₀ ++ w₀ = (w₀ ++ a) ++ ((List.replicate R u).flatten ++ A₂ ++ A₃) := by
          calc w₀ ++ w₀ = w₀ ++ (A₁ ++ A₂ ++ A₃) := by rw [hw₀eq]
            _ = (w₀ ++ a) ++ ((List.replicate R u).flatten ++ A₂ ++ A₃) := by
                simp [A₁, List.append_assoc]
        rw [hsplit, List.drop_left' (by simp [L]), List.append_assoc,
          List.take_left' (by simp [p, Rp])]
      · refine hsub (w₀.length + L + Rp) L a (by omega) (by omega) ?_
        have hsplit : w₀ ++ w₀ = (w₀ ++ A₁) ++ (a ++ (List.replicate R u).flatten ++ A₃) := by
          calc w₀ ++ w₀ = w₀ ++ (A₁ ++ A₂ ++ A₃) := by rw [hw₀eq]
            _ = (w₀ ++ A₁) ++ (a ++ (List.replicate R u).flatten ++ A₃) := by
                simp [A₂, List.append_assoc]
        have hpre : (w₀ ++ A₁).length = w₀.length + L + Rp := by
          rw [List.length_append, hA₁len]
          omega
        rw [hsplit, List.drop_left' hpre, List.append_assoc, List.take_left]

/-- Bundled marker word, mixing bridge, codeword family, and high-period safe sets for a mixing
Markov shift `markovShift T` of strictly higher entropy than `X`. -/
structure MarkerCodeData {A V : Type*} [Finite A] (X : Subshift A) (T : V → V → Prop) where
  /-- Uniform mixing gap `N ≥ 1`. -/
  N : ℕ
  /-- `1 ≤ N`. -/
  hN1 : 1 ≤ N
  /-- Fixed length-`N` mixing bridge between any two vertices. -/
  bridge : V → V → List V
  /-- Every bridge has length `N`. -/
  hblen : ∀ x y, (bridge x y).length = N
  /-- Every bridge forms a legal walk from `x` to `y`. -/
  hbwalk : ∀ x y, IsWalk T ([x] ++ bridge x y ++ [y])
  /-- Base vertex for all closed walks. -/
  v₀ : V
  /-- Primitive closed walk `u` at `v₀`. -/
  u : List V
  /-- `u` is a closed walk. -/
  hu : IsClosedWalk T u
  /-- Escape closed walk `a` at `v₀` of length `≥ N` avoiding `u^∞`. -/
  a : List V
  /-- `N ≤ a.length`. -/
  ha_len : N ≤ a.length
  /-- `a` does not occur in `periodicSeq u`. -/
  ha_not_u : ¬ OccursIn a (periodicSeq u hu.choose)
  /-- Base codeword length `D`. -/
  D : ℕ
  /-- Exponential growth rate `η₂ > h(X)`. -/
  η₂ : ℝ
  /-- Strict gap `X.topEntropy < η₂`. -/
  hη₂_gt : X.topEntropy < (η₂ : WithBot ℝ)
  /-- Codeword set of length-`L` closed walks at `v₀` for `L ≥ D * D`. -/
  codewords : ℕ → Finset (List V)
  /-- Every codeword has length `L`, is a closed walk starting at `v₀`, and avoids
  `(D + 1 + a.length)`-factors of `u^∞`. -/
  hcode_mem : ∀ {L : ℕ}, D * D ≤ L → ∀ c ∈ codewords L,
    c.length = L ∧ ∃ hc : IsClosedWalk T c, c[0]'hc.choose = v₀ ∧
      ∀ s : ℕ, s + (D + 1 + a.length) ≤ c.length →
        ¬ OccursIn ((c.drop s).take (D + 1 + a.length)) (periodicSeq u hu.choose)
  /-- Exponential lower bound on `codewords L`. -/
  hcode_card : ∀ {L : ℕ}, D * D ≤ L → Real.exp (η₂ * L) ≤ ((codewords L).card : ℝ)
  /-- Period threshold `Q₀` above which `SafePeriodic` dominates `X.leastPeriodCount`. -/
  Q₀ : ℕ
  /-- `X.leastPeriodCount q ≤ Nat.card (SafePeriodic ... q)` for all `q ≥ Q₀`. -/
  hQ₀_safe : ∀ q : ℕ, Q₀ ≤ q →
    X.leastPeriodCount q ≤ Nat.card (SafePeriodic T u hu.choose (D + 1 + a.length) q)
  /-- Repetition count `R` for the marker word. -/
  R : ℕ
  /-- `R * u.length` exceeds both `Q₀ + u.length` and `D + 1 + a.length`. -/
  hR_large : max (Q₀ + u.length) (D + 1 + a.length) ≤ R * u.length
  /-- The unbordered marker word `m`. -/
  m : List V
  /-- `m` is a closed walk (hence nonempty and a legal walk). -/
  hm_closed : IsClosedWalk T m
  /-- `m` is completely unbordered. -/
  hm_unbordered : IsUnbordered m
  /-- Left `a` offset inside `m`. -/
  offL : ℕ
  /-- `u^R` offset inside `m`. -/
  offU : ℕ
  /-- Right `a` offset inside `m`. -/
  offR : ℕ
  /-- `a` sits before `u^R` inside `m`. -/
  hoffL : offL + a.length ≤ offU
  /-- `u^R` sits before the right `a` inside `m`. -/
  hoffU : offU + R * u.length ≤ offR
  /-- Right `a` fits inside `m`. -/
  hoffR : offR + a.length ≤ m.length
  /-- Left `a` slice of `m`. -/
  hm_aL : (m.drop offL).take a.length = a
  /-- Middle `u^R` slice of `m`. -/
  hm_uR : (m.drop offU).take (R * u.length) = (List.replicate R u).flatten
  /-- Right `a` slice of `m`. -/
  hm_aR : (m.drop offR).take a.length = a

/-- Exponentially large family of marker-free closed-walk codewords of every length `L ≥ D^2`
in an essential Markov shift with uniform mixing bridges: each codeword is a closed walk starting
at `v₀` avoiding `(D + 1 + a.length)`-factors of `u^∞` both internally and periodically, with
cardinality at least `exp (η₂ * L)`. -/
private theorem exists_safeCodewords [Finite V] {T : V → V → Prop}
    (hEss : IsEssential T) {N : ℕ} (bridge : V → V → List V)
    (hblen : ∀ x y, (bridge x y).length = N)
    (hbwalk : ∀ x y, IsWalk T ([x] ++ bridge x y ++ [y]))
    {v₀ : V} {u a : List V} (hu : 0 < u.length) (ha : IsClosedWalk T a)
    (ha0 : a[0]'ha.choose = v₀) (ha_not_u : ¬ OccursIn a (periodicSeq u hu))
    {η₂ : ℝ} (hη₂_lt : (η₂ : WithBot ℝ) < (markovShift T).topEntropy) :
    ∃ (D : ℕ) (codewords : ℕ → Finset (List V)),
      (∀ {L : ℕ}, D * D ≤ L → ∀ c ∈ codewords L,
        c.length = L ∧
        ∃ hc : IsClosedWalk T c,
          c[0]'hc.choose = v₀ ∧
          (∀ s : ℕ, s + (D + 1 + a.length) ≤ c.length →
            ¬ OccursIn ((c.drop s).take (D + 1 + a.length)) (periodicSeq u hu)) ∧
          (∀ s : ℤ, ¬ OccursIn (block (periodicSeq c hc.choose) s (D + 1 + a.length))
            (periodicSeq u hu))) ∧
      (∀ {L : ℕ}, D * D ≤ L → Real.exp (η₂ * L) ≤ ((codewords L).card : ℝ)) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hYne : ((markovShift T) : Set (ℤ → V)).Nonempty := by
    by_contra h
    have hbot := (Subshift.topEntropy_eq_bot_iff (markovShift T)).mpr
      (Set.not_nonempty_iff_eq_empty.mp h)
    rw [hbot] at hη₂_lt
    exact not_lt_bot hη₂_lt
  rcases Subshift.tendsto_log_blockCount_div hYne with ⟨hY, hhY, _⟩
  have hη₂Y : η₂ < hY := by rwa [hhY, WithBot.coe_lt_coe] at hη₂_lt
  let η₃ : ℝ := (η₂ + hY) / 2
  have hη₂η₃ : η₂ < η₃ := by dsimp only [η₃]; linarith
  have hη₃Y : η₃ < hY := by dsimp only [η₃]; linarith
  let offset : ℕ := a.length + 2 * N
  have hevY := Subshift.eventually_exp_le_blockCount (X := markovShift T) (r := η₃)
    (by rw [hhY, WithBot.coe_lt_coe]; exact hη₃Y)
  let W (d : ℕ) : Finset (List V) :=
    ((markovShift T).blocks_finite d).toFinset.filter fun w =>
      IsClosedWalk T w ∧ w.take a.length = a
  have hev_card : ∀ᶠ d : ℕ in Filter.atTop, Real.exp (η₂ * d) ≤ ((W d).card : ℝ) := by
    have hlim : Filter.Tendsto (fun d : ℕ => (η₃ - η₂) * d) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    have ht : Filter.Tendsto (fun d : ℕ => d - offset) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + offset, fun d hd => by omega⟩
    filter_upwards [hlim.eventually_ge_atTop (η₃ * offset), ht.eventually hevY,
      Filter.eventually_ge_atTop (offset + 2)] with d hd hYd hdoff
    have hcast : ((d - offset : ℕ) : ℝ) = (d : ℝ) - offset := Nat.cast_sub (by omega)
    have hexp : Real.exp (η₂ * d) ≤ Real.exp (η₃ * ((d - offset : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (by rw [hcast]; linarith)
    have hc := card_closedWalks_prefix hEss bridge hblen hbwalk ha ha0 (L := d)
      (by dsimp only [offset] at hdoff; omega)
    have hsub : d - a.length - 2 * N = d - offset := by dsimp only [offset]; omega
    rw [hsub] at hc
    exact (hexp.trans hYd).trans (by exact_mod_cast hc)
  rcases Filter.eventually_atTop.mp (hev_card.and (Filter.eventually_ge_atTop (offset + 2))) with
    ⟨D, hD⟩
  have hDge : offset + 2 ≤ D := (hD D le_rfl).right
  have hDa : a.length ≤ D := by dsimp only [offset] at hDge; omega
  have hD2 : 2 ≤ D := by omega
  let WD : Finset (List V) := W D
  let WD1 : Finset (List V) := W (D + 1)
  have hWD_card : Real.exp (η₂ * D) ≤ (WD.card : ℝ) := (hD D le_rfl).left
  have hWD1_card : Real.exp (η₂ * ((D + 1 : ℕ) : ℝ)) ≤ (WD1.card : ℝ) :=
    (hD (D + 1) (Nat.le_succ D)).left
  let concatPieces (q₁ q₂ : ℕ) (p : (Fin q₁ → WD) × (Fin q₂ → WD1)) : List V :=
    (List.ofFn fun i => (p.fst i).val).flatten ++ (List.ofFn fun j => (p.snd j).val).flatten
  let codewords (L : ℕ) : Finset (List V) :=
    if D * D ≤ L then
      let q₁ := L / D - L % D
      let q₂ := L % D
      (Finset.univ : Finset ((Fin q₁ → WD) × (Fin q₂ → WD1))).image (concatPieces q₁ q₂)
    else ∅
  have hpiece_spec : ∀ {d : ℕ} {w : List V},
      w ∈ ((markovShift T).blocks_finite d).toFinset.filter
        (fun w => IsClosedWalk T w ∧ w.take a.length = a) →
      w.length = d ∧ ∃ hw : IsClosedWalk T w, w[0]'hw.choose = v₀ ∧ w.take a.length = a := by
    intro d w hw
    rcases Finset.mem_filter.mp hw with ⟨hblk, hcl, htake⟩
    have hlen : w.length = d := ((Set.Finite.mem_toFinset _).mp hblk).right
    refine ⟨hlen, hcl, ?_, htake⟩
    have h0 : w[0]'hcl.choose = a[0]'ha.choose := by
      have := congrArg (fun l => l[0]?) htake
      simp only [List.getElem?_take, ha.choose, ↓reduceIte, List.getElem?_eq_getElem hcl.choose,
        List.getElem?_eq_getElem ha.choose] at this
      exact Option.some.inj this
    exact h0.trans ha0
  have hdecomp : ∀ {L : ℕ}, D * D ≤ L →
      1 ≤ L / D - L % D ∧ (L / D - L % D) * D + (L % D) * (D + 1) = L := by
    intro L hL
    have hqdiv : D * (L / D) + L % D = L := Nat.div_add_mod L D
    have hqge : D ≤ L / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hL)
    have hmodlt : L % D < D := Nat.mod_lt L (by omega)
    refine ⟨by omega, ?_⟩
    have h1 : (L / D - L % D) + L % D = L / D := by omega
    calc (L / D - L % D) * D + L % D * (D + 1)
        = D * ((L / D - L % D) + L % D) + L % D := by ring
      _ = D * (L / D) + L % D := by rw [h1]
      _ = L := hqdiv
  refine ⟨D, codewords, ?_, ?_⟩
  · intro L hL c hc
    simp only [codewords, hL, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨⟨f₁, f₂⟩, rfl⟩
    let q₁ := L / D - L % D
    let q₂ := L % D
    rcases hdecomp hL with ⟨hq1_pos, hsum⟩
    let ws₁ := List.ofFn fun i : Fin q₁ => (f₁ i).val
    let ws₂ := List.ofFn fun j : Fin q₂ => (f₂ j).val
    let ws := ws₁ ++ ws₂
    have hne : ws ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [ws, ws₁, List.length_append, List.length_ofFn, List.length_nil] at this
      omega
    have hws : ∀ w ∈ ws, (w.length = D ∨ w.length = D + 1) ∧
        ∃ hw : IsClosedWalk T w, w[0]'hw.choose = v₀ ∧ w.take a.length = a := by
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · rcases List.mem_ofFn.mp h1 with ⟨i, rfl⟩
        rcases hpiece_spec (f₁ i).property with ⟨hl, hw'⟩
        exact ⟨Or.inl hl, hw'⟩
      · rcases List.mem_ofFn.mp h2 with ⟨j, rfl⟩
        rcases hpiece_spec (f₂ j).property with ⟨hl, hw'⟩
        exact ⟨Or.inr hl, hw'⟩
    have hflat : ws.flatten = concatPieces q₁ q₂ (f₁, f₂) := by
      dsimp only [ws, concatPieces]
      rw [List.flatten_append]
    have hclen : ws.flatten.length = L := by
      rw [List.flatten_append, List.length_append,
        ofFn_flatten_length (fun _ hw => (hpiece_spec hw).left),
        ofFn_flatten_length (fun _ hw => (hpiece_spec hw).left)]
      exact hsum
    rcases isClosedWalk_flatten_at ws hne (fun w hw => by
      rcases (hws w hw).right with ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩) with ⟨hcl, hcl0⟩
    rw [← hflat]
    refine ⟨hclen, hcl, hcl0, fun s hs hocc => ?_, fun s hocc => ?_⟩
    · have hinf := prefix_occurs_in_piece_concat ha.choose hDa (fun w hw => (hws w hw).left)
        (fun w hw => (hws w hw).right.choose_spec.right) hs
      exact ha_not_u (occursIn_of_infix hinf hocc)
    · have hinf := prefix_occurs_in_periodic_piece_concat ha.choose hDa
        (fun w hw => (hws w hw).left)
        (fun w hw => (hws w hw).right.choose_spec.right) hcl.choose s
      exact ha_not_u (occursIn_of_infix hinf hocc)
  · intro L hL
    let q₁ := L / D - L % D
    let q₂ := L % D
    have hsum : q₁ * D + q₂ * (D + 1) = L := (hdecomp hL).right
    have hinj : Function.Injective (concatPieces q₁ q₂) := by
      intro p₁ p₂ heq
      have hl1 : ∀ f : Fin q₁ → WD, (List.ofFn fun i => (f i).val).flatten.length = q₁ * D :=
        ofFn_flatten_length fun _ hw => (hpiece_spec hw).left
      have hfst_flat : (List.ofFn fun i => (p₁.fst i).val).flatten =
          (List.ofFn fun i => (p₂.fst i).val).flatten := by
        have ht := congrArg (List.take (q₁ * D)) heq
        simp only [concatPieces] at ht
        rwa [List.take_left' (hl1 p₁.fst), List.take_left' (hl1 p₂.fst)] at ht
      have hsnd_flat : (List.ofFn fun j => (p₁.snd j).val).flatten =
          (List.ofFn fun j => (p₂.snd j).val).flatten := by
        have hd := congrArg (List.drop (q₁ * D)) heq
        simp only [concatPieces] at hd
        rwa [List.drop_left' (hl1 p₁.fst), List.drop_left' (hl1 p₂.fst)] at hd
      exact Prod.ext
        (ofFn_flatten_inj (by omega) (fun _ hw => (hpiece_spec hw).left) hfst_flat)
        (ofFn_flatten_inj (by omega) (fun _ hw => (hpiece_spec hw).left) hsnd_flat)
    have hcard_eq : (codewords L).card = WD.card ^ q₁ * WD1.card ^ q₂ := by
      simp only [codewords, hL, ↓reduceIte]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_coe, Fintype.card_coe]
    rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have hexp_eq : Real.exp (η₂ * L) =
        (Real.exp (η₂ * D)) ^ q₁ * (Real.exp (η₂ * ((D + 1 : ℕ) : ℝ))) ^ q₂ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      have hsumR : (q₁ : ℝ) * D + (q₂ : ℝ) * ((D + 1 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast hsum
      rw [← hsumR]
      ring
    rw [hexp_eq]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hWD_card q₁)
      (pow_le_pow_left₀ (Real.exp_pos _).le hWD1_card q₂)
      (pow_nonneg (Real.exp_pos _).le q₂) (pow_nonneg (Nat.cast_nonneg _) q₁)

/-- Among any finite set `S` of length-`q` closed walks in `markovShift T`, at most
`q * (markovShift T).blockCount (q / 2)` words fail to have exact least period `q`. -/
private theorem card_nonPrimitive_closedWalks_le [Finite V] {T : V → V → Prop} {q : ℕ}
    (S : Finset (List V)) (hS : ∀ c ∈ S, c.length = q ∧ IsClosedWalk T c) :
    open Classical in
    (S.filter fun c => ¬ ∃ hc : 0 < c.length, HasLeastPeriod (periodicSeq c hc) q).card ≤
      q * (markovShift T).blockCount (q / 2) := by
  classical
  let badC : Finset (List V) :=
    S.filter fun c => ¬ ∃ hc : 0 < c.length, HasLeastPeriod (periodicSeq c hc) q
  have hbad_mem : ∀ c ∈ badC, ∃ d : ℕ, 1 ≤ d ∧ d ≤ q / 2 ∧
      c.take d ∈ (markovShift T).blocks d ∧ ∀ k < q, c[k]? = c[k % d]? := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, hnotLP⟩
    rcases hS c hcS with ⟨hclen, hcl⟩
    have hcpos : 0 < c.length := hcl.choose
    have hq : 1 ≤ q := hclen ▸ hcpos
    have hper : IsPeriodic (periodicSeq c hcpos) q := hclen ▸ isPeriodic_periodicSeq c hcpos
    rcases exists_hasLeastPeriod_of_isPeriodic hper with ⟨d, hdvd, hdlp⟩
    have hdlt : d < q := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_dvd hq hdvd) with hlt | rfl
      · exact hlt
      · exact (hnotLP ⟨hcpos, hdlp⟩).elim
    have hdle : d ≤ q / 2 := by
      rcases hdvd with ⟨m, hm⟩
      have hm2 : 2 ≤ m := by
        by_contra hm_lt
        have : m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl
        · exact (ne_of_gt hq) (by simpa using hm)
        · exact (ne_of_gt hdlt) (by simpa using hm)
      have h2d : 2 * d ≤ q := by nlinarith
      omega
    have htake_mem : c.take d ∈ (markovShift T).blocks d := by
      refine ⟨?_, by simp [hclen]; omega⟩
      have hmemY : periodicSeq c hcpos ∈ markovShift T := periodicSeq_mem_markovShift hcl
      have hblk : block (periodicSeq c hcpos) 0 d = c.take d := by
        have h0 := congrArg (List.take d) (block_periodicSeq_zero c hcpos)
        rwa [block_take, Nat.min_eq_left (by omega)] at h0
      rw [← hblk]
      exact (markovShift T).block_mem_language hmemY 0 d
    refine ⟨d, hdlp.left.left, hdle, htake_mem, fun k hk => ?_⟩
    have hk' : k % d < q := lt_of_lt_of_le (Nat.mod_lt k hdlp.left.left) (by omega)
    rw [List.getElem?_eq_getElem (hclen.symm ▸ hk), List.getElem?_eq_getElem (hclen.symm ▸ hk')]
    congr 1
    rw [← periodicSeq_natCast hcpos (hclen.symm ▸ hk),
      ← periodicSeq_natCast hcpos (hclen.symm ▸ hk')]
    have hdiv : d * (k / d) + k % d = k := Nat.div_add_mod k d
    have hcast : (k : ℤ) = ((k % d : ℕ) : ℤ) + ((k / d : ℕ) : ℤ) * (d : ℤ) := by
      have : (d : ℤ) * (k / d : ℕ) + (k % d : ℕ) = (k : ℤ) := by exact_mod_cast hdiv
      linarith
    rw [hcast, isPeriodic_add_mul hdlp.left]
  let bucket' (d : ℕ) : Finset (List V) :=
    badC.filter fun c => c.take d ∈ (markovShift T).blocks d ∧ ∀ k < q, c[k]? = c[k % d]?
  have hbad_sub : badC ⊆ (Finset.Icc 1 (q / 2)).biUnion bucket' := by
    intro c hc
    rcases hbad_mem c hc with ⟨d, hd1, hdle, htake, hget⟩
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdle⟩,
      Finset.mem_filter.mpr ⟨hc, htake, hget⟩⟩
  have hbucket_le : ∀ d ∈ Finset.Icc 1 (q / 2),
      (bucket' d).card ≤ (markovShift T).blockCount (q / 2) := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdle⟩
    have hinj : Set.InjOn (fun c : List V => c.take d) (bucket' d : Set (List V)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rcases Finset.mem_filter.mp hc₁ with ⟨hc₁b, _, hper₁⟩
      rcases Finset.mem_filter.mp hc₂ with ⟨hc₂b, _, hper₂⟩
      have hl₁ := (hS c₁ (Finset.mem_filter.mp hc₁b).left).left
      have hl₂ := (hS c₂ (Finset.mem_filter.mp hc₂b).left).left
      apply List.ext_getElem (hl₁.trans hl₂.symm)
      intro k hk₁ _
      have hk : k < q := hl₁ ▸ hk₁
      have hmodlt : k % d < d := Nat.mod_lt k (by omega)
      have htk := congrArg (fun l => l[k % d]?) heq
      simp only [List.getElem?_take, hmodlt, ↓reduceIte] at htk
      have hopt : c₁[k]? = c₂[k]? := (hper₁ k hk).trans (htk.trans (hper₂ k hk).symm)
      rw [List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem (hl₂.symm ▸ hk)] at hopt
      exact Option.some.inj hopt
    have hfinD : ((markovShift T).blocks d).Finite := (markovShift T).blocks_finite d
    have hsubD : (bucket' d).image (fun c => c.take d) ⊆ hfinD.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨c, hc, rfl⟩
      exact (Set.Finite.mem_toFinset hfinD).mpr (Finset.mem_filter.mp hc).right.left
    calc (bucket' d).card
        = ((bucket' d).image (fun c => c.take d)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ hfinD.toFinset.card := Finset.card_le_card hsubD
      _ = (markovShift T).blockCount d := (markovShift T).card_toFinset_blocks d
      _ ≤ (markovShift T).blockCount (q / 2) := (markovShift T).blockCount_le_of_le hdle
  calc badC.card
      ≤ ((Finset.Icc 1 (q / 2)).biUnion bucket').card := Finset.card_le_card hbad_sub
    _ ≤ ∑ d ∈ Finset.Icc 1 (q / 2), (bucket' d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ Finset.Icc 1 (q / 2), (markovShift T).blockCount (q / 2) :=
        Finset.sum_le_sum hbucket_le
    _ = (Finset.Icc 1 (q / 2)).card * (markovShift T).blockCount (q / 2) := by simp
    _ ≤ q * (markovShift T).blockCount (q / 2) := by
        refine Nat.mul_le_mul_right _ ?_
        simp only [Nat.card_Icc]
        omega

/-- Elementary asymptotic dominance: whenever `α < η` and `β < η`, eventually
`exp (α * q) + q * exp (β * q) ≤ exp (η * q)`. -/
private theorem eventually_exp_add_mul_exp_le {α β η : ℝ} (hα : α < η) (hβ : β < η) :
    ∀ᶠ q : ℕ in Filter.atTop,
      Real.exp (α * q) + (q : ℝ) * Real.exp (β * q) ≤ Real.exp (η * q) := by
  have h1 : Filter.Tendsto (fun q : ℕ => Real.exp ((η - α) * q)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop)
  have h2 : ∀ᶠ q : ℕ in Filter.atTop, 2 * (q : ℝ) ≤ Real.exp ((η - β) * q) := by
    have hc : 0 < η - β := by linarith
    have hlim : Filter.Tendsto (fun q : ℕ => ((η - β) ^ 2 / 4) * (q : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually_ge_atTop 2] with q hq
    let x : ℝ := (η - β) * (q : ℝ) / 2
    have hx0 : 0 ≤ x := by dsimp only [x]; positivity
    have hexp1 : x ≤ Real.exp x := le_trans (by linarith) (Real.add_one_le_exp x)
    have hexp2 : x ^ 2 ≤ Real.exp ((η - β) * (q : ℝ)) := by
      calc x ^ 2
          ≤ (Real.exp x) ^ 2 := pow_le_pow_left₀ hx0 hexp1 2
        _ = Real.exp (x + x) := by rw [sq, Real.exp_add]
        _ = Real.exp ((η - β) * (q : ℝ)) := by congr 1; dsimp only [x]; ring
    have hquad : 2 * (q : ℝ) ≤ x ^ 2 := by
      have hsq : x ^ 2 = (((η - β) ^ 2 / 4) * (q : ℝ)) * (q : ℝ) := by dsimp only [x]; ring
      rw [hsq]
      exact mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg q)
    exact hquad.trans hexp2
  filter_upwards [h1.eventually_ge_atTop 2, h2] with q hq1 hq2'
  have hpart1 : 2 * Real.exp (α * q) ≤ Real.exp (η * q) := by
    calc 2 * Real.exp (α * q)
        ≤ Real.exp ((η - α) * q) * Real.exp (α * q) :=
          mul_le_mul_of_nonneg_right hq1 (Real.exp_pos _).le
      _ = Real.exp (η * q) := by rw [← Real.exp_add]; congr 1; ring
  have hpart2 : 2 * ((q : ℝ) * Real.exp (β * q)) ≤ Real.exp (η * q) := by
    calc 2 * ((q : ℝ) * Real.exp (β * q))
        = (2 * (q : ℝ)) * Real.exp (β * q) := by ring
      _ ≤ Real.exp ((η - β) * q) * Real.exp (β * q) :=
          mul_le_mul_of_nonneg_right hq2' (Real.exp_pos _).le
      _ = Real.exp (η * q) := by rw [← Real.exp_add]; congr 1; ring
  linarith

/-- Existence of `MarkerCodeData X T` whenever `X` is nonempty and
`X.topEntropy < (markovShift T).topEntropy` for an essential mixing Markov shift. -/
theorem exists_markerCodeData [Finite A] [Finite V] {X : Subshift A} {T : V → V → Prop}
    (hEss : IsEssential T) (hMix : (markovShift T).IsMixing)
    (hXne : (X : Set (ℤ → A)).Nonempty)
    (hEnt : X.topEntropy < (markovShift T).topEntropy) :
    Nonempty (MarkerCodeData X T) := by
  classical
  have hYne : ((markovShift T) : Set (ℤ → V)).Nonempty := by
    by_contra h
    have hbot := (Subshift.topEntropy_eq_bot_iff (markovShift T)).mpr
      (Set.not_nonempty_iff_eq_empty.mp h)
    rw [hbot] at hEnt
    exact not_lt_bot hEnt
  rcases Subshift.tendsto_log_blockCount_div hXne with ⟨hX, hhX, _⟩
  rcases Subshift.tendsto_log_blockCount_div hYne with ⟨hY, hhY, _⟩
  have hXnonneg : 0 ≤ hX := by
    have := Subshift.topEntropy_nonneg hXne
    rwa [hhX, WithBot.coe_le_coe] at this
  have hXY : hX < hY := by rwa [hhX, hhY, WithBot.coe_lt_coe] at hEnt
  have hYpos : 0 < hY := lt_of_le_of_lt hXnonneg hXY
  -- Step 1: obtain mixing bridge, primitive closed walk `u`, and escape walk `a`.
  rcases exists_primitive_and_escape hEss hMix (by rw [hhY, WithBot.coe_lt_coe]; exact hYpos) with
    ⟨N, bridge, v₀, u, a, hu, ha, hN1, hblen, hbwalk, hu0, _, ha0, ha_len, ha_not_u⟩
  let μ : ℝ := max hX (2 / 3 * hY)
  have hμY : μ < hY := max_lt hXY (by linarith)
  let η₂ : ℝ := (2 * μ + hY) / 3
  have hμη₂ : μ < η₂ := by
    dsimp only [η₂]
    linarith
  have hη₂Y : η₂ < hY := by
    dsimp only [η₂]
    linarith
  have hXη₂ : hX < η₂ := lt_of_le_of_lt (le_max_left _ _) hμη₂
  have h23η₂ : 2 / 3 * hY < η₂ := lt_of_le_of_lt (le_max_right _ _) hμη₂
  -- Step 2: obtain `D` and safe codewords of cardinality `≥ exp(η₂ * L)`.
  rcases exists_safeCodewords hEss bridge hblen hbwalk hu.choose ha ha0 ha_not_u
      (by rw [hhY, WithBot.coe_lt_coe]; exact hη₂Y) with
    ⟨D, codewords, hcode_all, hcode_card⟩
  -- Step 3: find `Q₀ ≥ D * D` so `X.leastPeriodCount q ≤ Nat.card (SafePeriodic ...)` for `q ≥ Q₀`.
  let lamX : ℝ := (hX + η₂) / 2
  have hXlamX : hX < lamX := by dsimp only [lamX]; linarith
  let γ : ℝ := (hY / 2 + η₂) / 2
  have hY2γ : hY / 2 < γ := by dsimp only [γ]; linarith
  have hγη₂ : γ < η₂ := by dsimp only [γ]; linarith
  have hevX := Subshift.eventually_blockCount_le_exp (X := X) (r := lamX)
    (by rw [hhX, WithBot.coe_lt_coe]; exact hXlamX)
  have hevY_up := Subshift.eventually_blockCount_le_exp (X := markovShift T) (r := 2 * γ)
    (by rw [hhY, WithBot.coe_lt_coe]; linarith)
  have hev_dom := eventually_exp_add_mul_exp_le (α := lamX) (by dsimp only [lamX]; linarith) hγη₂
  have hevY_half : ∀ᶠ q : ℕ in Filter.atTop,
      ((markovShift T).blockCount (q / 2) : ℝ) ≤ Real.exp (2 * γ * ((q / 2 : ℕ) : ℝ)) := by
    have ht : Filter.Tendsto (fun q : ℕ => q / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun q hq => by omega⟩
    exact ht.eventually hevY_up
  have hallQ : ∀ᶠ q : ℕ in Filter.atTop,
      D * D ≤ q ∧ (X.blockCount q : ℝ) ≤ Real.exp (lamX * q) ∧
      ((markovShift T).blockCount (q / 2) : ℝ) ≤ Real.exp (2 * γ * ((q / 2 : ℕ) : ℝ)) ∧
      Real.exp (lamX * q) + (q : ℝ) * Real.exp (γ * q) ≤ Real.exp (η₂ * q) := by
    filter_upwards [Filter.eventually_ge_atTop (D * D), hevX, hevY_half, hev_dom] with q h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rcases Filter.eventually_atTop.mp hallQ with ⟨Q₀, hQ₀⟩
  have hQ₀_safe : ∀ q : ℕ, Q₀ ≤ q →
      X.leastPeriodCount q ≤ Nat.card (SafePeriodic T u hu.choose (D + 1 + a.length) q) := by
    intro q hq
    rcases hQ₀ q hq with ⟨hqDD, hXle, hYhalf, hdom⟩
    let goodC : Finset (List V) := (codewords q).filter fun c =>
      ∃ hc : 0 < c.length, HasLeastPeriod (periodicSeq c hc) q
    let badC : Finset (List V) := (codewords q).filter fun c =>
      ¬ ∃ hc : 0 < c.length, HasLeastPeriod (periodicSeq c hc) q
    have hsplit : (codewords q).card = goodC.card + badC.card := by
      simpa [goodC, badC] using (Finset.card_filter_add_card_filter_not (s := codewords q)
        (p := fun c => ∃ hc : 0 < c.length, HasLeastPeriod (periodicSeq c hc) q)).symm
    have hbad_le : badC.card ≤ q * (markovShift T).blockCount (q / 2) :=
      card_nonPrimitive_closedWalks_le (codewords q) fun c hc => by
        rcases hcode_all hqDD c hc with ⟨hl, hcl, _⟩
        exact ⟨hl, hcl⟩
    have hgood_le : goodC.card ≤ Nat.card (SafePeriodic T u hu.choose (D + 1 + a.length) q) := by
      have hfinS : (SafePeriodic T u hu.choose (D + 1 + a.length) q).Finite :=
        ((markovShift T).finite_hasLeastPeriod q).subset fun _ hy => ⟨hy.left, hy.right.left⟩
      have _ : Finite (SafePeriodic T u hu.choose (D + 1 + a.length) q) := hfinS.to_subtype
      let inj : goodC → SafePeriodic T u hu.choose (D + 1 + a.length) q := fun c =>
        let hc := (Finset.mem_filter.mp c.property).right
        let hcCode := (Finset.mem_filter.mp c.property).left
        ⟨periodicSeq c.val hc.choose, by
          rcases hcode_all hqDD c.val hcCode with ⟨_, hcl, _, _, hperAvoid⟩
          exact ⟨periodicSeq_mem_markovShift hcl, hc.choose_spec, hperAvoid⟩⟩
      have hinj : Function.Injective inj := by
        intro c₁ c₂ heq
        apply Subtype.ext
        have h1 := (hcode_all hqDD c₁.val (Finset.mem_filter.mp c₁.property).left).left
        have h2 := (hcode_all hqDD c₂.val (Finset.mem_filter.mp c₂.property).left).left
        have hblk := congrArg (fun y => block y.val 0 q) heq
        dsimp only [inj] at hblk
        have hblk1 := (congrArg (block (periodicSeq c₁.val
          (Finset.mem_filter.mp c₁.property).right.choose) 0) h1.symm).trans
            (block_periodicSeq_zero c₁.val _)
        have hblk2 := (congrArg (block (periodicSeq c₂.val
          (Finset.mem_filter.mp c₂.property).right.choose) 0) h2.symm).trans
            (block_periodicSeq_zero c₂.val _)
        exact hblk1.symm.trans (hblk.trans hblk2)
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective inj hinj
    have hXper_le : X.leastPeriodCount q ≤ X.blockCount q := X.leastPeriodCount_le_blockCount q
    have hγhalf : 2 * γ * ((q / 2 : ℕ) : ℝ) ≤ γ * q := by
      have hle : (2 : ℝ) * ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.mul_div_le q 2
      rw [show 2 * γ * ((q / 2 : ℕ) : ℝ) = γ * ((2 : ℝ) * ((q / 2 : ℕ) : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hle (by linarith)
    have hYhalf' : ((markovShift T).blockCount (q / 2) : ℝ) ≤ Real.exp (γ * q) :=
      hYhalf.trans (Real.exp_le_exp.mpr hγhalf)
    have hineqR : (X.blockCount q : ℝ) + (badC.card : ℝ) ≤ ((codewords q).card : ℝ) := by
      have hbadR : (badC.card : ℝ) ≤ (q : ℝ) * Real.exp (γ * q) := by
        calc (badC.card : ℝ)
            ≤ (q : ℝ) * ((markovShift T).blockCount (q / 2) : ℝ) := by exact_mod_cast hbad_le
          _ ≤ (q : ℝ) * Real.exp (γ * q) := mul_le_mul_of_nonneg_left hYhalf' (Nat.cast_nonneg q)
      linarith [hcode_card hqDD]
    have hineqN : X.blockCount q + badC.card ≤ (codewords q).card := by exact_mod_cast hineqR
    omega
  -- Step 4: choose `R` and build the unbordered Lyndon marker word `m`.
  let M_R : ℕ := max (Q₀ + u.length) (D + 1 + a.length) + 2 * a.length + 2 * N + 2 * u.length + 1
  let R : ℕ := M_R + 1
  have hR_pos : 1 ≤ R := by
    dsimp only [R]
    omega
  have hRp_ge : M_R ≤ R * u.length := by
    have hu1 : 1 ≤ u.length := hu.choose
    dsimp only [R]
    nlinarith
  let w₀ : List V := a ++ (List.replicate R u).flatten ++ a ++ (List.replicate R u).flatten ++ a ++
    (List.replicate (2 * R) u).flatten
  have huR_cl := isClosedWalk_flatten_replicate hu hR_pos
  have hu2R_cl := isClosedWalk_flatten_replicate hu (by omega : 1 ≤ 2 * R)
  have hw₀_cl : IsClosedWalk T w₀ := by
    have hflat : w₀ = [a, (List.replicate R u).flatten, a, (List.replicate R u).flatten, a,
        (List.replicate (2 * R) u).flatten].flatten := by
      simp [w₀, List.append_assoc]
    rw [hflat]
    have ⟨hcl, _⟩ := isClosedWalk_flatten_at (T := T) (v₀ := v₀)
      [a, (List.replicate R u).flatten, a, (List.replicate R u).flatten, a,
        (List.replicate (2 * R) u).flatten] (List.cons_ne_nil _ _)
      fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨ha, ha0⟩
        · exact ⟨huR_cl.left, huR_cl.right.trans hu0⟩
        · exact ⟨ha, ha0⟩
        · exact ⟨huR_cl.left, huR_cl.right.trans hu0⟩
        · exact ⟨ha, ha0⟩
        · exact ⟨hu2R_cl.left, hu2R_cl.right.trans hu0⟩
    exact hcl
  have hw₀_prim : IsPrimitive w₀ :=
    isPrimitive_triple_marker hu.choose ha_not_u (by dsimp only [M_R] at hRp_ge; omega)
  rcases exists_unbordered_rotation hw₀_prim with ⟨k₀, hk₀, hm_unb⟩
  let m := w₀.rotate k₀
  have hm_cl : IsClosedWalk T m := isClosedWalk_rotate hw₀_cl k₀
  rcases rotation_contains_a_uR_a hk₀ with
    ⟨offL, offU, offR, hoffL, hoffU, hoffR, hm_aL, hm_uR, hm_aR⟩
  exact ⟨{
    N := N
    hN1 := hN1
    bridge := bridge
    hblen := hblen
    hbwalk := hbwalk
    v₀ := v₀
    u := u
    hu := hu
    a := a
    ha_len := ha_len
    ha_not_u := ha_not_u
    D := D
    η₂ := η₂
    hη₂_gt := by rw [hhX, WithBot.coe_lt_coe]; exact hXη₂
    codewords := codewords
    hcode_mem := fun hL c hc => by
      rcases hcode_all hL c hc with ⟨hl, hcl, h0, hno, _⟩
      exact ⟨hl, hcl, h0, hno⟩
    hcode_card := hcode_card
    Q₀ := Q₀
    hQ₀_safe := hQ₀_safe
    R := R
    hR_large := by dsimp only [M_R] at hRp_ge; omega
    m := m
    hm_closed := hm_cl
    hm_unbordered := hm_unb
    offL := offL
    offU := offU
    offR := offR
    hoffL := hoffL
    hoffU := hoffU
    hoffR := hoffR
    hm_aL := hm_aL
    hm_uR := hm_uR
    hm_aR := hm_aR
  }⟩

end Construction

end Cslib.SymbolicDynamics
