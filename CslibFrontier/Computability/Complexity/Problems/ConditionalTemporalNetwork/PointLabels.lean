/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Discrete
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Referee
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Labels on time-points can be replaced by constraints

In a conditional temporal network a time-point can have a label, and then it is only executed in the
scenarios that satisfy the label. This file reduces the question whether such a network has a viable
dynamic strategy to networks in which only constraints have labels, with integer times.

## Proof

In the new network everything is executed, but late if it is not executed in the given one. The new
constraints say that a time-point that is executed comes

* later than the observations in its label, and
* earlier than everything that is not executed.

Every dynamic strategy of the given network can be extended to such times
(`LabeledCSTN.IsDynamic.onlyUsesPast_fill`), and every strategy with such times is one for the given
network (`LabeledCSTN.isDynamic_of_showsExecuted`). With integer times, later means at least `1`
later. If times are in an ordered field, all bounds are first multiplied by a number `R` for which
integer times are enough (`ConditionalTemporalNetwork.Discrete`).

## Relation to the literature

The idea is that of [CairoHunsbergerPosenatoRizzi2017, Definition 18 and
Theorem 19][CairoHunsbergerPosenatoRizzi2017]: constraints with negated literals put everything that
is not executed after a horizon `h`, at `h + 1` in the proof. The differences are:

* The source assumes that the network is well defined, and then a time-point comes after the
  observations in its label. Here this is not assumed, and the first kind of constraints says it.
  The given constraints also get the labels of their time-points, which the source does not need.
* The source compares every time-point with the horizon. Here the second kind of constraints
  compares pairs of time-points.
* The source keeps the bounds and real times. Here the new network has integer times, and the
  reduction takes polynomial time.

For well defined networks the source also shows that the labels of time-points can be dropped
without new constraints (Definition 20 and Theorem 26). That is not proved here.

## Main results

* `Cslib.Complexity.PointLabeledNetwork.dynamicallyConsistentStrict_reducible`,
  `Cslib.Complexity.PointLabeledNetwork.dynamicallyConsistentStrict_int_reducible`: the reductions,
  for times in an ordered field and for integer times.

## References

* [Cairo, Hunsberger, Posenato and Rizzi, *A Streamlined Model of Conditional Simple Temporal
  Networks*][CairoHunsbergerPosenatoRizzi2017], Definitions 18 and 20, Theorems 19 and 26.
* [M. Cairo and R. Rizzi, *Dynamic Controllability of Conditional Simple Temporal Networks Is
  PSPACE-complete*][CairoRizzi2016], whose algorithm handles labels on time-points directly.
-/

namespace Cslib.Complexity.PointLabeledNetwork

open Turing.MultiTapeTM Algorithms.TemporalNetworks ConditionalNetwork

/-! ### The reduction -/

/-- The literals in the label of `x`. -/
private def literals (N : PointLabeledNetwork) (x : ℕ) : List (ℕ × Bool) :=
  (List.range N.network.observations.length).flatMap fun p =>
    [(p, true), (p, false)].filter fun l => N.labels.lookup (x, p) == some l.2

private theorem mem_literals {N : PointLabeledNetwork} {x : ℕ} {l : ℕ × Bool} :
    l ∈ N.literals x ↔
      l.1 < N.network.observations.length ∧ N.labels.lookup (x, l.1) = some l.2 := by
  obtain ⟨p, b⟩ := l
  simp only [literals, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, beq_iff_eq]
  constructor
  · rintro ⟨q, hq, h | h, h'⟩ <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨hq, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨p, h, by cases b <;> simp, h'⟩

/-- The given constraints, with the labels of their time-points and with bounds in units of
`1 / R`. -/
private def scaled (R : ℕ) (N : PointLabeledNetwork) : List ConditionalConstraint :=
  N.network.constraints.map fun c => ⟨c.source, c.target, c.bound * R,
    c.label ++ (N.literals c.source ++ N.literals c.target)⟩

/-- If `x` is executed, it comes later than the observations in its label. The minimum changes
nothing, since literals are for smaller numbers, but it bounds the index for the running time. -/
private def after (N : PointLabeledNetwork) (x : ℕ) : List ConditionalConstraint :=
  (N.literals x).map fun l => ⟨x, N.network.observations.getD
    (min N.network.observations.length l.1) 0, -1, N.literals x⟩

/-- If `x` is executed and `y` is not, then `y` comes later. There is one constraint for every
literal in the label of `y` that can be false. -/
private def before (N : PointLabeledNetwork) (x y : ℕ) : List ConditionalConstraint :=
  (N.literals y).map fun l => ⟨y, x, -1, (l.1, !l.2) :: N.literals x⟩

/-- The constraints that show what is executed. -/
private def order (N : PointLabeledNetwork) : List ConditionalConstraint :=
  N.network.points.flatMap fun x => N.after x ++ N.network.points.flatMap (N.before x)

/-- The network in which everything is executed, with bounds in units of `1 / R`. -/
private def compile (R : ℕ) (N : PointLabeledNetwork) : ConditionalNetwork where
  zero := N.network.zero
  observations := N.network.observations
  others := N.network.others
  constraints := N.scaled R ++ N.order

/-! ### Correctness -/

variable {N : PointLabeledNetwork} {K : Type*} [LinearOrder K]

private theorem isExecuted_iff [IntCast K] {s} {x : N.network.Point} :
    (N.toLabeledCSTN K).IsExecuted s x ↔
      ∀ p b, ((p : Fin N.network.observations.length).val, b) ∈ N.literals x.val → s p = b :=
  forall₂_congr fun p b => by simp [mem_literals, toLabeledCSTN]

/-- Times meet the new constraints if and only if they meet the given ones and show what is
executed. -/
private theorem compile_iff {R : ℕ}
    {s : Fin N.network.observations.length → Bool} {t : N.network.Point → ℤ} :
    (∀ c ∈ (N.compile R).constraints, ∀ x y : N.network.Point, x.val = c.source → y.val = c.target →
      (∀ p b, ((p : Fin N.network.observations.length).val, b) ∈ c.label → s p = b) →
        t y ≤ t x + c.bound) ↔
    N.MeetsScaled R s t ∧ (N.toLabeledCSTN ℤ).ShowsExecuted s t := by
  simp only [compile, scaled, order, after, PointLabeledNetwork.before, List.forall_mem_append,
    List.forall_mem_map, List.forall_mem_flatMap]
  refine and_congr (forall₂_congr fun c _ => ?_) ?_
  · refine forall₂_congr fun x y => forall₂_congr fun hx hy => ?_
    simp only [List.mem_append, or_imp, forall_and, isExecuted_iff, hx, hy, and_imp]
  · constructor
    · intro h x hx
      obtain ⟨h1, h2⟩ := h x.val x.property
      rw [isExecuted_iff] at hx
      refine ⟨fun p hp => ?_, fun y hy => ?_⟩
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hp
        have := h1 (p.val, b) (mem_literals.mpr ⟨p.isLt, hb⟩) x (N.network.obs p) rfl
          (by simp [ConditionalNetwork.obs]) hx
        simp only [toLabeledCSTN]
        omega
      · rw [isExecuted_iff] at hy
        push Not at hy
        obtain ⟨p, b, hb, hne⟩ := hy
        have := h2 y.val y.property (p.val, b) hb y x rfl rfl fun q b' hq => by
          simp only [List.mem_cons, Prod.mk.injEq] at hq
          rcases hq with ⟨h, rfl⟩ | h
          · obtain rfl : q = p := Fin.ext h
            cases b <;> simpa using hne
          · exact hx q b' h
        omega
    · intro h v hv
      refine ⟨fun l hl x y hx hy hs => ?_, fun w hw l hl y x hy hx hs => ?_⟩
      · obtain ⟨hlt, hl⟩ := mem_literals.mp hl
        have := (h x (isExecuted_iff.mpr (hx ▸ hs))).1 ⟨l.1, hlt⟩ (by
          simp only [toLabeledCSTN]; rw [hx, hl]; simp)
        have he : y = N.network.obs ⟨l.1, hlt⟩ := Subtype.ext (by
          rw [hy]; simp [min_eq_right hlt.le, ConditionalNetwork.obs, hlt])
        simp only [toLabeledCSTN] at this
        rw [he]; omega
      · have hlt := (mem_literals.mp hl).1
        have := (h x (isExecuted_iff.mpr fun p b hp =>
          hs p b (List.mem_cons_of_mem _ (hx ▸ hp)))).2 y fun hy' => by
            have h1 := isExecuted_iff.mp hy' ⟨l.1, hlt⟩ l.2 (by rw [hy]; exact hl)
            have h2 := hs ⟨l.1, hlt⟩ (!l.2) List.mem_cons_self
            rw [h1] at h2; cases h3 : l.2 <;> simp [h3] at h2
        omega

private theorem compile_mem_iff {R : ℕ} :
    N.compile R ∈ ConditionalNetwork.dynamicallyConsistentStrict ℤ ↔
      N.network.observations.Nodup ∧
      ∃ σ : (Fin N.network.observations.length → Bool) → N.network.Point → ℤ,
        (∀ s, N.MeetsScaled R s (σ s) ∧ (N.toLabeledCSTN ℤ).ShowsExecuted s (σ s)) ∧
          OnlyUsesPast N.network.obs σ :=
  and_congr_right fun _ => exists_congr fun _ =>
    and_congr (ConditionalNetwork.isViable_iff.trans (forall_congr' fun _ => compile_iff))
      (LabeledCSTN.isDynamic_iff_onlyUsesPast ConditionalNetwork.isExecuted)

/-! ### Polynomial time -/

private theorem poly_literals {γ : Type} {encIn : γ ↪ List Bool} {N : γ → PointLabeledNetwork}
    {x : γ → ℕ} (hN : ComputableInPolyTime N encIn enc) (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun g => (N g).literals (x g)) encIn
      (encList (encProd encNat encBool)) := by
  unfold literals
  polytime

private theorem poly_scaled {R : PointLabeledNetwork → ℕ}
    (hR : ComputableInPolyTime R enc encNat) :
    ComputableInPolyTime (fun N => scaled (R N) N) enc (encList encConditionalConstraint) := by
  have h1 := poly_literals (encIn := encProd enc encConditionalConstraint) (N := fun q => q.1)
    (x := fun q => q.2.source) (by polytime) (by polytime)
  have h2 := poly_literals (encIn := encProd enc encConditionalConstraint) (N := fun q => q.1)
    (x := fun q => q.2.target) (by polytime) (by polytime)
  have h3 : ComputableInPolyTime (fun q : PointLabeledNetwork × ConditionalConstraint =>
      q.2.bound * (R q.1 : ℤ)) (encProd enc encConditionalConstraint) encIntBin :=
    ComputableInPolyTime.intBin_mul.comp ((by polytime : ComputableInPolyTime
      (fun q : PointLabeledNetwork × ConditionalConstraint => q.2.bound)
      (encProd enc encConditionalConstraint) encIntBin).prod
        (ComputableInPolyTime.intBin_natCast.comp (hR.comp (.fst _ _))))
  unfold scaled
  polytime

private theorem poly_after : ComputableInPolyTime (fun q : PointLabeledNetwork × ℕ => q.1.after q.2)
    (encProd enc encNat) (encList encConditionalConstraint) := by
  have h1 := poly_literals (encIn := encProd enc encNat) (N := fun q => q.1)
    (x := fun q => q.2) (by polytime) (by polytime)
  have h2 : ComputableInPolyTime (fun q : (PointLabeledNetwork × ℕ) × (ℕ × Bool) =>
      q.1.1.network.observations.getD (min q.1.1.network.observations.length q.2.1) 0)
      (encProd (encProd enc encNat) (encProd encNat encBool)) encNat :=
    ComputableInPolyTime.listGetDWithInput (by polytime)
      (ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime)) 0
  unfold after
  polytime

private theorem poly_before : ComputableInPolyTime
    (fun q : (PointLabeledNetwork × ℕ) × ℕ => q.1.1.before q.1.2 q.2)
    (encProd (encProd enc encNat) encNat) (encList encConditionalConstraint) := by
  have h1 := poly_literals (encIn := encProd (encProd enc encNat) encNat) (N := fun q => q.1.1)
    (x := fun q => q.1.2) (by polytime) (by polytime)
  have h2 := poly_literals (encIn := encProd (encProd enc encNat) encNat) (N := fun q => q.1.1)
    (x := fun q => q.2) (by polytime) (by polytime)
  have h3 : ComputableInPolyTime (fun r : ((PointLabeledNetwork × ℕ) × ℕ) × (ℕ × Bool) =>
      (r.2.1, !r.2.2) :: r.1.1.1.literals r.1.1.2)
      (encProd (encProd (encProd enc encNat) encNat) (encProd encNat encBool))
      (encList (encProd encNat encBool)) := by
    have := h1.comp (.fst _ (encProd encNat encBool))
    polytime
  unfold PointLabeledNetwork.before
  polytime

private theorem poly_compile {R : PointLabeledNetwork → ℕ}
    (hR : ComputableInPolyTime R enc encNat) :
    ComputableInPolyTime (fun N => N.compile (R N)) enc ConditionalNetwork.enc := by
  have hp := computableInPolyTime_points.comp
    (by polytime : ComputableInPolyTime PointLabeledNetwork.network enc ConditionalNetwork.enc)
  have h1 := poly_scaled hR
  have h2 := poly_after
  have h3 : ComputableInPolyTime (fun q : PointLabeledNetwork × ℕ =>
      q.1.network.points.flatMap (q.1.before q.2)) (encProd enc encNat)
      (encList encConditionalConstraint) :=
    ComputableInPolyTime.flatMapWithInput (hp.comp (.fst _ _)) poly_before
  have h4 : ComputableInPolyTime order enc (encList encConditionalConstraint) :=
    ComputableInPolyTime.flatMapWithInput hp (by polytime)
  unfold compile
  polytime

/-! ### The results -/

/-- **Labels on time-points can be replaced by constraints and scaled bounds**, if times are in an
ordered field. The new network has integer times. -/
public theorem dynamicallyConsistentStrict_reducible (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : PolyTimeReducible enc ConditionalNetwork.enc
      (dynamicallyConsistentStrict K) (ConditionalNetwork.dynamicallyConsistentStrict ℤ) :=
  ⟨fun N => N.compile N.network.resolution,
    poly_compile (computableInPolyTime_resolution.comp (by polytime)), fun _ =>
      (and_congr_right fun _ => isDynamicallyConsistent_iff_scaled card_lt_resolution).trans
        compile_mem_iff.symm⟩

/-- **Labels on time-points can be replaced by constraints**, if times are integers. -/
public theorem dynamicallyConsistentStrict_int_reducible : PolyTimeReducible enc
    ConditionalNetwork.enc (dynamicallyConsistentStrict ℤ)
      (ConditionalNetwork.dynamicallyConsistentStrict ℤ) :=
  ⟨compile 1, poly_compile (.const 1), fun _ =>
    (and_congr_right fun _ => isDynamicallyConsistent_int_iff).trans compile_mem_iff.symm⟩

end Cslib.Complexity.PointLabeledNetwork
