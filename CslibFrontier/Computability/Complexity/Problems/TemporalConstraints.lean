/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.Sym.Sym2
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Squeeze
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Positions
import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.PolyTime

/-!
# Temporal constraint satisfaction

A temporal constraint satisfaction problem has variables for points in time, and each constraint
says that the time between two of them lies in one of several intervals, for example "between `30`
and `40` minutes, or at least `60`". With one interval for every constraint this is a simple
temporal network, for which `Algorithms.TemporalNetworks.SimpleTemporalNetwork` decides consistency.
Here a constraint can have any number of intervals, and to decide whether there are times that meet
all constraints is `NP`-complete. It remains so if no constraint has more than two intervals and no
two constraints are about the same two variables.

## Proof

Shortening every long gap between consecutive times makes them at most exponential in the length of
the input (`CSTN.squeeze`). As the endpoints of the intervals are integers, the times can then be
rounded down. This gives natural numbers that can serve as a certificate.

The reduction is from `ThreeColoring`. Every vertex has a variable, which takes a value from `1` to
`3`, and the values of adjacent vertices differ by `1` or `2`.

## Relation to the source

The theorems are (i) and (ii) of Theorem 4.1 in [DechterMeiriPearl1991][DechterMeiriPearl1991],
where the result is attributed to E. Davis.

* The source states `NP`-hardness. Membership in `NP` is added here.
* The endpoints are integers, in binary, and can be missing. The source does not fix an encoding.
* The source has real times. Here they lie in any linearly ordered ring, such as the real numbers,
  the rational numbers or the integers.
* The source has one constraint for two variables, as in `IsTwoInterval`. In `npComplete` there can
  be several, and in both theorems a variable can have a constraint with itself. The networks that
  the reduction gives have neither.
* A constraint on a single variable is one on its distance from a variable for the start, as in the
  source. That variable has no special role here, as only distances matter.
* The source assumes that the intervals of a constraint are disjoint. Here they need not be, but
  they are in the networks that the reduction gives.
* For (i) the source gives a vertex the values `1`, `2` and `3` as three intervals, and for (ii) two
  variables. As integers suffice, the single interval from `1` to `3` does for both.

## Main definitions

* `TemporalCSP`: a list of constraints, with the encoding `TemporalCSP.enc`.
* `TemporalCSP.IsConsistent`: some times meet all constraints.
* `TemporalCSP.IsTwoInterval`: at most one constraint for two variables, with at most two intervals.

## Main results

* `TemporalCSP.isConsistent_iff_int`: integer times suffice.
* `TemporalCSP.npComplete`: deciding consistency is `NP`-complete.
* `TemporalCSP.twoInterval_npComplete`: this is so with at most two intervals.

## References

* [R. Dechter, I. Meiri and J. Pearl, *Temporal Constraint Networks*][DechterMeiriPearl1991],
  Section 2 and Theorem 4.1.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM
open Algorithms.TemporalNetworks.CSTN

namespace TemporalCSP

/-- A closed interval with integers as endpoints. An endpoint can be missing. -/
structure Interval where
  /-- The lower bound, if there is one. -/
  lower : Option ℤ
  /-- The upper bound, if there is one. -/
  upper : Option ℤ
  deriving DecidableEq, Repr

/-- `x` lies in the interval. -/
@[expose] def Interval.Contains {K : Type*} [IntCast K] [LE K] (I : Interval) (x : K) : Prop :=
  (∀ a ∈ I.lower, (a : K) ≤ x) ∧ ∀ b ∈ I.upper, x ≤ b

/-- The time from `source` to `target` lies in one of the intervals. -/
structure Constraint where
  /-- The variable from which the time is measured. -/
  source : ℕ
  /-- The variable to which the time is measured. -/
  target : ℕ
  /-- The intervals to choose from. -/
  intervals : List Interval
  deriving DecidableEq, Repr

/-- Both endpoints in signed binary after a `true`. A missing endpoint is the empty word. -/
enc_structure encInterval : Interval where
  lower : (encSilentOption encIntBin), upper : (encSilentOption encIntBin)

/-- Both variables in binary, and the list of intervals. -/
enc_structure encConstraint : Constraint where
  source : encNat, target : encNat, intervals : (encList encInterval)

attribute [local fun_prop] encInterval_lower_polyTime encInterval_upper_polyTime
  encInterval_mk_polyTime encConstraint_source_polyTime encConstraint_target_polyTime
  encConstraint_intervals_polyTime encConstraint_mk_polyTime

end TemporalCSP

open TemporalCSP

/-- A list of constraints, with numbers as variables. -/
abbrev TemporalCSP := List Constraint

namespace TemporalCSP

/-- The encoding of a list of constraints. -/
abbrev enc : TemporalCSP ↪ List Bool := encList encConstraint

/-- The times `t` meet every constraint: the distance lies in one of the intervals. -/
@[expose] def Meets {K : Type*} [AddGroupWithOne K] [LE K] (N : TemporalCSP) (t : ℕ → K) : Prop :=
  ∀ c ∈ N, ∃ I ∈ c.intervals, I.Contains (t c.target - t c.source)

/-- Some times in `K` meet all constraints. -/
@[expose] def IsConsistent (K : Type*) [AddGroupWithOne K] [LE K] (N : TemporalCSP) : Prop :=
  ∃ t : ℕ → K, N.Meets t

/-- There is at most one constraint for two variables, and it has at most two intervals. -/
@[expose] def IsTwoInterval (N : TemporalCSP) : Prop :=
  N.Pairwise (fun c d => s(c.source, c.target) ≠ s(d.source, d.target)) ∧
    ∀ c ∈ N, c.intervals.length ≤ 2

/-! ### Membership in `NP` -/

/-- The variables of the constraints. -/
private def vars (N : TemporalCSP) : List ℕ := N.flatMap fun c => [c.source, c.target]

/-- The time of `v` in a list with the times of all variables. -/
private def timeOf (N : TemporalCSP) (w : List ℕ) (v : ℕ) : ℤ := w.getD (N.vars.idxOf v) 0

/-- Whether the listed times meet all constraints. -/
private def check (p : TemporalCSP × List ℕ) : Bool :=
  p.1.all fun c => c.intervals.any fun I =>
    (!I.lower.isSome ||
      decide (I.lower.getD 0 ≤ timeOf p.1 p.2 c.target - timeOf p.1 p.2 c.source)) &&
    (!I.upper.isSome ||
      decide (timeOf p.1 p.2 c.target - timeOf p.1 p.2 c.source ≤ I.upper.getD 0))

private theorem computableInPolyTime_check :
    ComputableInPolyTime check (encProd enc (encList encNat)) encBool := by
  unfold check timeOf vars
  fun_prop

private theorem check_iff {N : TemporalCSP} {w : List ℕ} :
    check (N, w) = true ↔ N.Meets (timeOf N w) := by
  simp only [check, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, Meets, Interval.Contains, Int.cast_id]
  refine forall₂_congr fun c _ => exists_congr fun I => and_congr_right fun _ => ?_
  rcases I with ⟨_ | a, _ | b⟩ <;> simp

/-- An endpoint is at most exponential in the length of the encoding. -/
private theorem abs_le {N : TemporalCSP} {c : Constraint} (hc : c ∈ N) {I : Interval}
    (hI : I ∈ c.intervals) {a : ℤ} (ha : a ∈ I.lower ∨ a ∈ I.upper) :
    |a| ≤ (2 ^ (enc N).length : ℕ) := by
  have h₁ : (encIntBin a).length ≤ (encInterval I).length := by
    rcases ha with h | h
    · refine le_trans ?_ (encInterval_lower_length_le I)
      simp [Option.mem_def.mp h]
    · refine le_trans ?_ (encInterval_upper_length_le I)
      simp [Option.mem_def.mp h]
  have h₂ := h₁.trans ((length_le_encList_of_mem _ hI).trans
    ((encConstraint_intervals_length_le c).trans (length_le_encList_of_mem _ hc)))
  rw [length_encIntBin] at h₂
  change _ ≤ (enc N).length at h₂
  rw [Int.abs_eq_natAbs]
  exact_mod_cast ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))).le

private theorem length_vars (N : TemporalCSP) : N.vars.length ≤ 2 * (enc N).length := by
  have : N.length ≤ (enc N).length := length_le_length_encList encConstraint N
  have h : N.vars.length = 2 * N.length := by simp [vars, List.length_flatMap, mul_comm]
  omega

/-- Consistent constraints are met by natural numbers of polynomial length: the integer parts of the
times after every long gap is shortened. -/
private theorem exists_nat {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {N : TemporalCSP} (h : N.IsConsistent K) : ∃ f : ℕ → ℕ, N.Meets (fun v => (f v : ℤ)) ∧
      ∀ v ∈ N.vars, (encNat (f v)).length ≤ 2 * (enc N).length + 1 := by
  classical
  obtain ⟨t, ht⟩ := h
  set L := (enc N).length with hL
  let M : K := (2 ^ L : ℕ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  let g : ℕ → K := fun v => squeeze M (N.vars.toFinset.image t) (t v)
  have hmem : ∀ v ∈ N.vars, t v ∈ N.vars.toFinset.image t := fun v hv =>
    Finset.mem_image_of_mem t (List.mem_toFinset.mpr hv)
  have hle : ∀ v ∈ N.vars, g v ≤ ((2 * L * 2 ^ L : ℕ) : K) := fun v hv => by
    refine (squeeze_le_nsmul hM (hmem v hv) (n := 2 * L)
      (Finset.card_image_le.trans ((List.toFinset_card_le _).trans (length_vars N)))).trans ?_
    rw [nsmul_eq_mul, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  let f : ℕ → ℕ := fun v => Nat.findGreatest (fun n => (n : K) ≤ g v) (2 * L * 2 ^ L)
  have hf : ∀ v ∈ N.vars, (f v : K) ≤ g v := fun v hv =>
    Nat.findGreatest_spec (P := fun n : ℕ => (n : K) ≤ g v) (Nat.zero_le _)
      (by simpa using squeeze_nonneg hM (hmem v hv))
  have key : ∀ u ∈ N.vars, ∀ v ∈ N.vars, ∀ b : ℤ, |b| ≤ (2 ^ L : ℕ) → t v - t u ≤ b →
      (f v : ℤ) ≤ f u + b := fun u hu v hv b hb h => by
    have h₁ : g v ≤ g u + b := by
      have := squeeze_le_add hM (hmem u hu) (hmem v hv) (w := ((b : K) : WithTop K))
        (WithTop.coe_le_coe.mpr (by
          have := Int.cast_le (R := K) |>.mpr (_root_.abs_le.mp hb).1
          simpa [M] using this))
        (by exact_mod_cast sub_le_iff_le_add'.mp h)
      exact_mod_cast this
    by_contra! hlt
    have h₂ : ((f v - b : ℤ) : K) ≤ g u := by
      push_cast
      exact sub_le_iff_le_add.mpr ((hf v hv).trans h₁)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := f v - b) (by omega)
    rw [hn] at h₂
    have h₃ : (n : K) ≤ g u := by exact_mod_cast h₂
    have : n ≤ f u := Nat.le_findGreatest (Nat.cast_le.mp (h₃.trans (hle u hu))) h₃
    omega
  refine ⟨f, fun c hc => ?_, fun v hv => length_encNat_le_of_lt_two_pow ?_⟩
  · obtain ⟨I, hI, h₁, h₂⟩ := ht c hc
    have hs : c.source ∈ N.vars := List.mem_flatMap.mpr ⟨c, hc, by simp⟩
    have hd : c.target ∈ N.vars := List.mem_flatMap.mpr ⟨c, hc, by simp⟩
    refine ⟨I, hI, fun a ha => ?_, fun b hb => ?_⟩ <;> simp only [Int.cast_id]
    · have := key _ hd _ hs (-a) (by rw [abs_neg]; exact abs_le hc hI (.inl ha))
        (by simpa using neg_le_neg (h₁ a ha))
      omega
    · have := key _ hs _ hd b (abs_le hc hI (.inr hb)) (h₂ b hb)
      omega
  · calc f v ≤ (2 * L) * 2 ^ L := Nat.findGreatest_le _
      _ < (2 * 2 ^ L) * 2 ^ L := by have := Nat.lt_two_pow_self (n := L); gcongr
      _ = 2 ^ (2 * L + 1) := by ring

/-- As the endpoints are integers, it does not matter whether times are integers or, for example,
real numbers. -/
theorem isConsistent_iff_int {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {N : TemporalCSP} : N.IsConsistent K ↔ N.IsConsistent ℤ := by
  refine ⟨fun h => let ⟨f, hf, _⟩ := exists_nat h; ⟨_, hf⟩, fun ⟨t, ht⟩ => ?_⟩
  refine ⟨fun v => t v, fun c hc => ?_⟩
  obtain ⟨I, hI, h₁, h₂⟩ := ht c hc
  refine ⟨I, hI, fun a ha => ?_, fun b hb => ?_⟩ <;> beta_reduce <;> rw [← Int.cast_sub]
  exacts [Int.cast_le.mpr (h₁ a ha), Int.cast_le.mpr (h₂ b hb)]

/-- Consistent constraints have a short certificate. -/
private theorem exists_check {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {N : TemporalCSP} (h : N.IsConsistent K) : ∃ w : List ℕ, check (N, w) = true ∧
      (encList encNat w).length ≤ 2 * (enc N).length * (2 * (2 * (enc N).length + 1) + 1) := by
  obtain ⟨f, hf, hl⟩ := exists_nat h
  have ht : ∀ v ∈ N.vars, timeOf N (N.vars.map f) v = f v := fun v hv => by
    simp [timeOf, List.getD_eq_getElem?_getD, hv]
  refine ⟨N.vars.map f, check_iff.mpr fun c hc => ?_,
    length_encList_le_mul encNat (by rw [List.length_map]; exact length_vars N) (by simpa using hl)⟩
  rw [ht _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩), ht _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩)]
  exact hf c hc

/-! ### Hardness -/

/-- The constraint for a vertex: its variable takes a value from `1` to `3` after variable `0`. -/
private def ofVertex (v : ℕ) : Constraint := ⟨0, v + 1, [⟨some 1, some 3⟩]⟩

/-- The constraint for an edge: the values of its ends differ by `1` or `2`. -/
private def ofEdge (e : ℕ × ℕ) : Constraint :=
  ⟨e.1 + 1, e.2 + 1, [⟨some (-2), some (-1)⟩, ⟨some 1, some 2⟩]⟩

/-- The constraints for a graph. -/
private def ofGraph (G : Graph) : TemporalCSP :=
  G.distinctVertices.map ofVertex ++ G.edgeList.map ofEdge

@[local fun_prop]
private theorem computableInPolyTime_ofVertex :
    ComputableInPolyTime ofVertex encNat encConstraint := by
  unfold ofVertex
  exact encConstraint_mk_polyTime (.const _) (by fun_prop) (.const _)

@[local fun_prop]
private theorem computableInPolyTime_ofEdge :
    ComputableInPolyTime ofEdge (encProd encNat encNat) encConstraint := by
  unfold ofEdge
  exact encConstraint_mk_polyTime (by fun_prop) (by fun_prop) (.const _)

private theorem computableInPolyTime_ofGraph : ComputableInPolyTime ofGraph encGraph enc := by
  have := Graph.computableInPolyTime_edgeList
  unfold ofGraph
  fun_prop

private theorem isTwoInterval_ofGraph (G : Graph) : (ofGraph G).IsTwoInterval := by
  refine ⟨List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, fun c hc => ?_⟩
  · exact List.pairwise_map.mpr (G.nodup_distinctVertices.imp fun h => by simpa [ofVertex] using h)
  · refine List.pairwise_map.mpr (G.pairwise_edgeList.imp fun {e e'} h => ?_)
    simp only [ofEdge, ne_eq, Sym2.eq_iff, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at h ⊢
    omega
  · intro c hc d hd
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hd
    simp only [ofVertex, ofEdge, ne_eq, Sym2.eq_iff]
    omega
  · rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc <;>
      simp [ofVertex, ofEdge]

private theorem isConsistent_ofGraph (G : Graph) :
    (ofGraph G).IsConsistent ℤ ↔ G ∈ ThreeColoring := by
  rw [mem_KColoring_iff]
  constructor
  · rintro ⟨t, ht⟩
    have hv : ∀ v ∈ G.vertices, 1 ≤ t (v + 1) - t 0 ∧ t (v + 1) - t 0 ≤ 3 := fun v hv => by
      simpa [Interval.Contains, ofVertex] using ht _ (List.mem_append_left _
        (List.mem_map_of_mem (Graph.mem_distinctVertices.mpr hv)))
    have he : ∀ e ∈ G.edgeList, t (e.1 + 1) ≠ t (e.2 + 1) := fun e he h => by
      have := ht _ (List.mem_append_right _ (List.mem_map_of_mem he))
      simp [Interval.Contains, ofEdge, h] at this
    refine ⟨fun v => (t (v + 1) - t 0 - 1).toNat, fun v h => ?_, fun u hu v hv' ha h => ?_⟩
    · have := hv v h
      dsimp only
      omega
    · have h₁ := hv u hu
      have h₂ := hv v hv'
      have h₃ : t (u + 1) = t (v + 1) := by dsimp only at h; omega
      rcases Graph.exists_mem_edgeList (u := ⟨u, hu⟩) (v := ⟨v, hv'⟩) (Graph.induced_adj.mpr ha)
        with h | h
      exacts [he _ h h₃, he _ h h₃.symm]
  · rintro ⟨c, hc, ha⟩
    refine ⟨fun v => if v = 0 then 0 else c (v - 1) + 1, fun d hd => ?_⟩
    rcases List.mem_append.mp hd with hd | hd <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    · have := hc e (Graph.mem_distinctVertices.mp he)
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp [Interval.Contains, ofVertex]
      omega
    · obtain ⟨he, hne, hu, hv⟩ := Graph.of_mem_edgeList he
      have h₁ := hc _ hu
      have h₂ := hc _ hv
      have h₃ := ha _ hu _ hv (Graph.toSimpleGraph_adj.mpr ⟨hne, .inl he⟩)
      simp [Interval.Contains, ofEdge]
      omega

/-! ### Completeness -/

/-- The two variables of every constraint, the smaller one first. -/
private def pairs (N : TemporalCSP) : List (ℕ × ℕ) :=
  N.map fun c => if c.source ≤ c.target then (c.source, c.target) else (c.target, c.source)

/-- Whether the constraints have the form `IsTwoInterval`. -/
private def checkTwo (N : TemporalCSP) : Bool :=
  decide (N.pairs.dedup = N.pairs) && N.all fun c => decide (c.intervals.length ≤ 2)

private theorem computableInPolyTime_checkTwo : ComputableInPolyTime checkTwo enc encBool := by
  have h : ComputableInPolyTime pairs enc (encList (encProd encNat encNat)) := by
    unfold pairs
    fun_prop
  unfold checkTwo
  fun_prop

private theorem checkTwo_iff {N : TemporalCSP} : checkTwo N = true ↔ N.IsTwoInterval := by
  simp only [checkTwo, pairs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.dedup_eq_self, IsTwoInterval, List.Nodup, List.pairwise_map]
  refine and_congr_left fun _ => ⟨fun h => h.imp ?_, fun h => h.imp ?_⟩ <;> intro c d h <;>
    simp only [ne_eq, Sym2.eq_iff] at h ⊢ <;> split_ifs at h ⊢ <;>
    simp only [Prod.mk.injEq] at h ⊢ <;> omega

variable (K : Type*) [Ring K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Consistency is in `NP`, also together with a condition that is easy to test. -/
private theorem mem_NP_aux {A : Set TemporalCSP} {test : TemporalCSP → Bool}
    (ht : ComputableInPolyTime test enc encBool)
    (hA : ∀ N, N ∈ A ↔ test N = true ∧ N.IsConsistent K) : A ∈ NP enc := by
  refine mem_NP_of_check (check := fun p => test p.1 && check p)
    (p := 2 * Polynomial.X * (2 * (2 * Polynomial.X + 1) + 1)) (.list .nat) ?_
    (fun N w h => ?_) fun N h => ?_
  · have := computableInPolyTime_check
    fun_prop
  · obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    exact (hA N).mpr ⟨h₁, isConsistent_iff_int.mpr ⟨_, check_iff.mp h₂⟩⟩
  · obtain ⟨h₁, h₂⟩ := (hA N).mp h
    obtain ⟨w, hw, hl⟩ := exists_check h₂
    exact ⟨w, by simp [h₁, hw], by simpa using hl⟩

/-- **Deciding whether temporal constraints are consistent is `NP`-complete**
[DechterMeiriPearl1991]. -/
theorem npComplete : NPComplete enc {N | N.IsConsistent K} :=
  ⟨mem_NP_aux K (.const true) (by simp),
    ThreeColoring_npHard.trans ⟨ofGraph, computableInPolyTime_ofGraph, fun G =>
      ((isConsistent_iff_int (K := K)).trans (isConsistent_ofGraph G)).symm⟩⟩

/-- **Consistency is `NP`-complete with at most two intervals for every two variables**
[DechterMeiriPearl1991]. -/
theorem twoInterval_npComplete :
    NPComplete enc {N | N.IsTwoInterval ∧ N.IsConsistent K} :=
  ⟨mem_NP_aux K computableInPolyTime_checkTwo fun _ => and_congr_left fun _ => checkTwo_iff.symm,
    ThreeColoring_npHard.trans ⟨ofGraph, computableInPolyTime_ofGraph, fun G =>
      ((and_iff_right (isTwoInterval_ofGraph G)).trans
        ((isConsistent_iff_int (K := K)).trans (isConsistent_ofGraph G))).symm⟩⟩

/-! ### Examples -/

/-- `1` comes `30` to `40` after `0`, or at least `60` after it, and `2` at most `10` after `1`. -/
private def trip (a : ℤ) : TemporalCSP :=
  [⟨0, 1, [⟨some 30, some 40⟩, ⟨some 60, none⟩]⟩, ⟨1, 2, [⟨some 0, some 10⟩]⟩,
    ⟨0, 2, [⟨some a, some a⟩]⟩]

/-- The first interval has to be chosen. -/
private example : (trip 45).IsConsistent ℤ := ⟨_, (check_iff (w := [0, 38, 38, 45])).mp (by decide)⟩

/-- Neither interval allows `55`. -/
private example : ¬ (trip 55).IsConsistent ℚ := by
  rw [isConsistent_iff_int]
  rintro ⟨t, ht⟩
  simp only [Meets, trip, List.forall_mem_cons, List.exists_mem_cons_iff, Interval.Contains] at ht
  simp at ht
  omega

/-- A constraint without intervals cannot be met, and no constraints are always met. -/
private example : ¬ IsConsistent ℤ [⟨0, 1, []⟩] ∧ IsConsistent ℤ [] := by
  simp [IsConsistent, Meets]

/-- Two constraints for the same variables, in either direction, are not allowed. -/
private example : ¬ IsTwoInterval [⟨0, 1, []⟩, ⟨1, 0, []⟩] := by
  simp [IsTwoInterval]

end TemporalCSP

end Cslib.Complexity
