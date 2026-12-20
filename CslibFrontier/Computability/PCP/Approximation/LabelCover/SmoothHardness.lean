/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Smooth
import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time hardness of smooth, large-image Label Cover

This module certifies polynomial-time compilation of `Cslib.PCP.Encoded.LabelCoverSmooth.reduce`
and composes it with loop removal (`Cslib.PCP.Encoded.Graph.deloop`), parallel repetition
(`Cslib.PCP.Encoded.LabelCoverRepetition.pow`), and `Cslib.Complexity.GapTwoCSP_npHard` to prove
NP-hardness of smooth, large-image Label Cover (`Cslib.Complexity.GapSmoothLabelCover`) for every
soundness `s ∈ (0, 1)`, smoothness `ζ > 0`, and minimum projection image cardinality `minImg`.

1. **Polynomial-time certification**: for each fixed finite alphabet `α`, pair list `pairs`,
   symbols `a, b`, and smoothness parameter `t`, `LabelCoverSmooth.reduce pairs a b t` is
   polynomial-time from `Graph.encoding encConstraintTable` to
   `Graph.encoding (encPi (encSmoothRight t encA))` (`LabelCoverSmooth.isPolyTime_reduce`),
   matching the input encoding of `LabelCoverRepetition.isPolyTime_pow`.
2. **Smooth, large-image Label Cover hardness**: `GapSmoothLabelCover β γ s ζ minImg` restricts
   `GapLabelCover β γ 1 s` to `ζ`-smooth instances whose edge projections all have image size at
   least `minImg`. Composing `Graph.deloop`, `LabelCoverSmooth.reduce`, and
   `LabelCoverRepetition.pow k` reduces `GapTwoCSP α (1 - ε)` (`ε ≤ 1 / 2`) to
   `GapSmoothLabelCover` with smoothness `1 / (t + 1)`, image size `((|α| ^ 2) ^ t) ^ k`, and
   Holenstein's explicit soundness bound (`polyTimeReducible_GapTwoCSP_GapSmoothLabelCover_pow`).
   Instantiating with `GapTwoCSP_npHard` gives explicit parameter hardness
   (`GapSmoothLabelCover_npHard_pow`) and arbitrary-parameter existential hardness
   (`exists_GapSmoothLabelCover_npHard`).

**Scope.** This module supplies the NP-hard smooth, large-image Label Cover source problem for
Håstad's Theorem 6.5 (perfect-completeness MAX-E3SAT hardness, #8364), with Holenstein's explicit
parallel-repetition constants [Holenstein2009] on top of Dinur's PCP [Dinur2007]; the downstream
MAX-E3SAT reduction is not proved here.

## Main definitions

* `Cslib.PCP.Encoded.LabelCoverSmooth.encSmoothRight`: encoding of right labels
  `(Fin t → α × α) × α` of the smooth incidence graph.
* `Cslib.Complexity.GapSmoothLabelCover`: promise problem for smooth, large-image Label Cover.

## Main results

* `Cslib.PCP.Encoded.LabelCoverSmooth.isPolyTime_reduce`: polynomial-time smooth incidence
  reduction.
* `Cslib.Complexity.polyTimeReducible_GapTwoCSP_GapSmoothLabelCover_pow`: binary CSP reduces to
  `k`-fold repeated smooth, large-image Label Cover.
* `Cslib.Complexity.GapSmoothLabelCover_npHard_pow`: explicit NP-hardness at smoothness
  `1 / (t + 1)`, image size `(128 ^ (2 * t)) ^ k`, and Holenstein soundness.
* `Cslib.Complexity.exists_GapSmoothLabelCover_npHard`: NP-hardness of
  `GapSmoothLabelCover β γ s ζ minImg` for arbitrary `s ∈ (0, 1)`, `ζ > 0`, and `minImg`.

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001]
* [R. Raz, *A parallel repetition theorem*][Raz1998]
* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
* [I. Dinur, *The PCP theorem by gap amplification*][Dinur2007]
-/

public section

namespace Cslib.PCP.Encoded.LabelCoverSmooth

open Turing.MultiTapeTM ComputableInPolyTime

/-- Encoding of a right label `(z, c) : (Fin t → α × α) × α` of the smooth incidence graph:
the framed `t`-tuple table of symbol pairs (each pair framed on its first component and unframed
on its second), followed by the unframed endpoint symbol `c`. -/
noncomputable abbrev encSmoothRight {α : Type} (t : ℕ) (encA : α ↪ List Bool) :
    (Fin t → α × α) × α ↪ List Bool :=
  encProd (encPi (encProd encA encA)) encA

private theorem isPolyTime_tupleCode {ι : Type} {encIn : ι ↪ List Bool} :
    ∀ (k : ℕ) {f : ι → Fin k → ℕ},
      (∀ i, ComputableInPolyTime (fun x => f x i) encIn encUnary) →
      ComputableInPolyTime (fun x => LabelCoverRepetition.tupleCode k (f x)) encIn encUnary
  | 0, _, _ => by polytime [LabelCoverRepetition.tupleCode]
  | k + 1, _, hf => by
    have h0 := hf 0
    have htail := isPolyTime_tupleCode k fun j => hf j.succ
    polytime [LabelCoverRepetition.tupleCode]

private theorem isPolyTime_tuples {α : Type} (encA : α ↪ List Bool) :
    ∀ k : ℕ, ComputableInPolyTime (LabelCoverRepetition.tuples (α := α) k)
      (encList encA) (encList (encPi encA))
  | 0 => const [Fin.elim0]
  | k + 1 => by
    have hcons : ComputableInPolyTime (fun p : α × (Fin k → α) => Fin.cons p.1 p.2)
        (encProd encA (encPi encA)) (encPi encA) :=
      pi fun i => Fin.cases (by polytime) (fun j => by polytime) i
    have ih := isPolyTime_tuples encA k
    simp only [LabelCoverRepetition.tuples]
    polytime

private theorem isPolyTime_smoothEdge {α : Type} [Fintype α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) (encA : α ↪ List Bool) (j : Fin (t + 1)) (s : Bool) :
    ComputableInPolyTime
      (fun e : Fin (t + 1) → Edge (α → α → Bool) × ℕ => smoothEdge pairs fallback e j s)
      (encPi (encProd (Edge.encoding encConstraintTable) encUnary))
      (Edge.encoding (encPi (encSmoothRight t encA))) := by
  have hsub := isPolyTime_tupleCode
    (encIn := encPi (encProd (Edge.encoding (encConstraintTable (α := α))) encUnary))
    t (f := fun e r => (e (j.succAbove r)).2) fun r => by polytime
  exact Edge.encoding_mk_polyTime _ (isPolyTime_tupleCode (t + 1) fun i => by polytime)
    (by cases s <;> polytime)
    ((of_finite (α := α → α → Bool) (encIn := encConstraintTable)
      (encOut := encPi (encSmoothRight t encA)) fun R (y : Fin (t + 1) → α × α) =>
        (fun r : Fin t => y (j.succAbove r),
          if s then (LabelCoverIncidence.repair pairs fallback R (y j)).2
          else (LabelCoverIncidence.repair pairs fallback R (y j)).1)).comp (by polytime))

private theorem isPolyTime_smoothIncidence {α : Type} [Fintype α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) (encA : α ↪ List Bool) :
    ComputableInPolyTime (smoothIncidence pairs fallback t)
      (Graph.encoding encConstraintTable) (Graph.encoding (encPi (encSmoothRight t encA))) := by
  have (n : ℕ) := isPolyTime_tupleCode n (encIn := Graph.encoding (encConstraintTable (α := α)))
    (f := fun G _ => G.edges.length) fun _ => by polytime
  have := (isPolyTime_tuples (encProd (Edge.encoding (encConstraintTable (α := α))) encUnary)
    (t + 1)).comp (by polytime : ComputableInPolyTime
      (fun G : Graph (α → α → Bool) => G.edges.zipIdx) _ _)
  have (j : Fin (t + 1)) (s : Bool) := isPolyTime_smoothEdge pairs fallback t encA j s
  polytime [smoothIncidence]

/-- **The smooth, large-image incidence reduction is polynomial-time** for every fixed finite
alphabet `α`, pair list `pairs`, fallback symbols `a, b`, and smoothness parameter `t`, under the
framed graph and finite-table encodings. -/
@[fun_prop]
theorem isPolyTime_reduce {α : Type} [Fintype α] [DecidableEq α] (pairs : List (α × α))
    (a b : α) (t : ℕ) (encA : α ↪ List Bool) :
    ComputableInPolyTime (reduce pairs a b t)
      (Graph.encoding encConstraintTable) (Graph.encoding (encPi (encSmoothRight t encA))) := by
  have : ComputableInPolyTime (fun R : α → α → Bool => !(pairs.any fun p => R p.1 p.2))
      (encPi (encPi encBool)) encBool := of_finite _
  exact (by polytime [encConstraintTable] : ComputableInPolyTime
      (fun G : Graph (α → α → Bool) =>
        G.edges.any fun d => !(pairs.any fun p => d.constraint p.1 p.2))
      (Graph.encoding encConstraintTable) encBool).ite
    (const _) (isPolyTime_smoothIncidence pairs (a, a) t encA)

end Cslib.PCP.Encoded.LabelCoverSmooth

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded LabelCoverRepetition LabelCoverSmooth Turing.MultiTapeTM

/-- The gap problem of **smooth, large-image Label Cover** with left labels `β`, right labels `γ`,
perfect completeness `1`, soundness `s`, smoothness `ζ`, and minimum projection image cardinality
`minImg`: `GapLabelCover β γ 1 s` restricted to `ζ`-smooth instances in which every edge projection
has image of size at least `minImg`. -/
@[expose] noncomputable def GapSmoothLabelCover (β γ : Type) [Fintype β] [DecidableEq γ]
    (s ζ : ℝ) (minImg : ℕ) : PromiseProblem (Graph (β → γ)) :=
  (GapLabelCover β γ 1 s).restrict
    {g | g.IsSmooth ζ ∧ ∀ d ∈ g.edges, minImg ≤ (Finset.univ.image d.constraint).card}

/-- The yes-instances of `GapSmoothLabelCover` are the satisfiable `ζ`-smooth Label Cover
instances whose edge projections all have image cardinality at least `minImg`. -/
theorem mem_yes_GapSmoothLabelCover {β γ : Type} [Fintype β] [DecidableEq γ] {s ζ : ℝ}
    {minImg : ℕ} {g : Graph (β → γ)} :
    g ∈ (GapSmoothLabelCover β γ s ζ minImg).yes ↔
      (g.toGraph projectionEval).Satisfiable ∧ g.IsSmooth ζ ∧
        ∀ d ∈ g.edges, minImg ≤ (Finset.univ.image d.constraint).card := by
  rw [GapSmoothLabelCover, PromiseProblem.yes_restrict, Set.mem_inter_iff, GapLabelCover,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq, ← ConstraintGraph.unsatVal_eq_zero_iff]
  have := (g.toGraph projectionEval).unsatVal_nonneg
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩⟩

/-- For `s < 1`, the no-instances of `GapSmoothLabelCover` are the `ζ`-smooth, `minImg`-image
Label Cover instances whose satisfaction value `1 - unsatVal` is at most `s`. -/
theorem mem_no_GapSmoothLabelCover {β γ : Type} [Fintype β] [DecidableEq γ] {s ζ : ℝ}
    {minImg : ℕ} (hs : s < 1) {g : Graph (β → γ)} :
    g ∈ (GapSmoothLabelCover β γ s ζ minImg).no ↔
      1 - (g.toGraph projectionEval).unsatVal ≤ s ∧ g.IsSmooth ζ ∧
        ∀ d ∈ g.edges, minImg ≤ (Finset.univ.image d.constraint).card := by
  simp only [GapSmoothLabelCover, PromiseProblem.no_restrict, Set.mem_inter_iff, GapLabelCover,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => (1 : ℝ)) (s := fun _ => s) hs,
    Set.mem_ofPred_eq]

/-- **Binary CSP reduces to repeated smooth, large-image Label Cover.** For a finite alphabet `α`
with two distinct symbols, `ε ≤ 1 / 2`, smoothness parameter `t`, and `k ≥ 1` parallel
repetition rounds, composing loop removal (`Graph.deloop`), smooth incidence
(`LabelCoverSmooth.reduce`), and `k`-fold repetition (`LabelCoverRepetition.pow k`) reduces
`GapTwoCSP α (1 - ε)` to `GapSmoothLabelCover` with smoothness `1 / (t + 1)`, projection image
cardinality at least `((|α| ^ 2) ^ t) ^ k`, and Holenstein soundness
`(1 - (ε / 2)³ / 6000) ^ (k / log₂ (|β₀| · |γ₀|))`. -/
theorem polyTimeReducible_GapTwoCSP_GapSmoothLabelCover_pow {α : Type} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (encA : α ↪ List Bool) {ε : ℝ} (hε2 : ε ≤ 1 / 2)
    (t : ℕ) {k : ℕ} (hk : 0 < k) :
    PromiseProblem.PolyTimeReducible (Graph.encoding encConstraintTable)
      (Graph.encoding (encPi (encPi (LabelCoverSmooth.encSmoothRight t encA))))
      (GapTwoCSP α (1 - ε))
      (GapSmoothLabelCover
        (Fin k → Fin (t + 1) → α × α)
        (Fin k → (Fin t → α × α) × α)
        ((1 - (ε / 2) ^ 3 / 6000) ^
          ((k : ℝ) / Real.logb 2
            (Fintype.card (Fin (t + 1) → α × α) * Fintype.card ((Fin t → α × α) × α))))
        (1 / ((t : ℝ) + 1))
        (((Fintype.card α ^ 2) ^ t) ^ k)) := by
  let : Nonempty α := ⟨a⟩
  let pairs : List (α × α) := Finset.univ.toList
  have hcard : 2 ≤ Fintype.card (Fin (t + 1) → α × α) * Fintype.card ((Fin t → α × α) × α) := by
    rw [Fintype.card_prod, ← Nat.mul_assoc]
    exact Nat.le_trans (Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos))
  have hsm (g) := isSmooth_pow k (isSmooth_reduce pairs a b t (Graph.deloop g))
  have himg (g) := card_image_pow_ge k (card_image_reduce_ge pairs a b t (Graph.deloop g))
  refine ⟨fun g => pow k (reduce pairs a b t (Graph.deloop g)),
    (isPolyTime_pow (encSmoothRight t encA) k).comp
      ((isPolyTime_reduce pairs a b t encA).comp Graph.isPolyTime_deloop),
    fun g hg => mem_yes_GapSmoothLabelCover.mpr
      ⟨satisfiable_pow k (satisfiable_reduce pairs (by simp [pairs]) a b t
         ((Graph.satisfiable_deloop_iff g).mpr (mem_yes_GapTwoCSP.mp hg))), hsm g, himg g⟩,
    fun g hg => ?_⟩
  rw [GapTwoCSP, PromiseProblem.mem_no_gapMax] at hg
  have hε : 0 < ε := by linarith [hg.2]
  exact (mem_no_GapSmoothLabelCover (Real.rpow_lt_one
    (by linarith [pow_le_one₀ (n := 3) (by linarith : (0 : ℝ) ≤ ε / 2) (by linarith : ε / 2 ≤ 1)])
    (by linarith [pow_pos (half_pos hε) 3])
    (div_pos (Nat.cast_pos.2 hk)
      (Real.logb_pos one_lt_two (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hcard))))).mpr
    ⟨one_sub_unsatVal_pow_le (noParallelEdges_reduce pairs a b t (Graph.isLoopless_deloop g)) hcard
       ((le_min (by linarith [hg.1]) (by linarith)).trans
         (Graph.unsatVal_deloop g ▸ min_half_unsatVal_le_reduce pairs a b
           (by simp [pairs]) hab t (Graph.deloop g))) k, hsm g, himg g⟩

/-- **Smooth, large-image Label Cover is NP-hard at explicit Holenstein parameters** for every
`t : ℕ` and `k ≥ 1`: smoothness `1 / (t + 1)`, projection image cardinality at least
`(128 ^ (2 * t)) ^ k`, and soundness `(1 - 1 / (6000 * 2 ^ 186)) ^ (k / (28 * t + 21))`, over
`k`-tuples of the `t`-smooth incidence alphabets built from Dinur's `128`-symbol PCP alphabet
`Bool × (Fin 6 → Bool)` (`GapTwoCSP_npHard`). -/
theorem GapSmoothLabelCover_npHard_pow (t : ℕ) {k : ℕ} (hk : 0 < k) :
    PromiseProblem.NPHard
      (Graph.encoding
        (encPi (encPi (LabelCoverSmooth.encSmoothRight t (encProd encBool (encPi encBool))))))
      (GapSmoothLabelCover
        (Fin k → Fin (t + 1) → (Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool)))
        (Fin k → (Fin t → (Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool))) ×
          (Bool × (Fin 6 → Bool)))
        ((1 - 1 / (6000 * 2 ^ 186)) ^ ((k : ℝ) / (28 * (t : ℝ) + 21)))
        (1 / ((t : ℝ) + 1))
        ((128 ^ (2 * t)) ^ k)) := by
  let A := Bool × (Fin 6 → Bool)
  have hred := polyTimeReducible_GapTwoCSP_GapSmoothLabelCover_pow
    (false, fun _ : Fin 6 => false) (true, fun _ : Fin 6 => false) (by decide)
    (encProd encBool (encPi encBool)) (ε := 1 / 2 ^ 61) (by norm_num) t hk
  have hc : Fintype.card A = 2 ^ 7 := by simp [A]
  rw [show (Fintype.card (Fin (t + 1) → A × A) : ℝ) * Fintype.card ((Fin t → A × A) × A) =
      (2 : ℝ) ^ (28 * t + 21) by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, hc, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_add, ← pow_mul]
    congr 1
    ring, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, hc, show (2 ^ 7 : ℕ) = 128 by norm_num, ← pow_mul 128 2 t,
    show (1 - (1 / 2 ^ 61 / 2 : ℝ) ^ 3 / 6000) = 1 - 1 / (6000 * 2 ^ 186) by norm_num] at hred
  convert GapTwoCSP_npHard.trans hred

/-- **Smooth, large-image Label Cover is NP-hard at arbitrarily strong parameters**: for every
soundness `s ∈ (0, 1)`, smoothness `ζ > 0`, and minimum projection image cardinality `minImg : ℕ`,
there exist finite nonempty alphabets `β, γ` with decidable equality and an encoding `encG` such
that `GapSmoothLabelCover β γ s ζ minImg` is NP-hard. -/
theorem exists_GapSmoothLabelCover_npHard {s ζ : ℝ} (hs : 0 < s) (hs1 : s < 1) (hζ : 0 < ζ)
    (minImg : ℕ) :
    ∃ (β γ : Type) (_ : Fintype β) (_ : DecidableEq β) (_ : Nonempty β)
      (_ : Fintype γ) (_ : DecidableEq γ) (_ : Nonempty γ) (encG : γ ↪ List Bool),
      PromiseProblem.NPHard (Graph.encoding (encPi encG))
        (GapSmoothLabelCover β γ s ζ minImg) := by
  let t : ℕ := Nat.ceil (1 / ζ) + 1
  have hζ_le : 1 / ((t : ℝ) + 1) ≤ ζ := (div_le_iff₀ (by positivity)).2 <| by
    nlinarith [Nat.le_ceil (1 / ζ), div_mul_cancel₀ (1 : ℝ) hζ.ne',
      (Nat.cast_le (α := ℝ).mpr (Nat.le_succ (Nat.ceil (1 / ζ))))]
  set c : ℝ := 1 - 1 / (6000 * 2 ^ 186)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs (by norm_num [c] : c < 1)
  let m : ℕ := n + minImg + 1
  let k : ℕ := (28 * t + 21) * m
  have hs_pow : c ^ ((k : ℝ) / (28 * (t : ℝ) + 21)) ≤ s := by
    rw [show (k : ℝ) / (28 * (t : ℝ) + 21) = m by
      push_cast [k]
      exact mul_div_cancel_left₀ (m : ℝ) (by positivity), Real.rpow_natCast]
    exact (pow_le_pow_of_le_one (by norm_num [c]) (by norm_num [c]) (by omega)).trans hn.le
  have himg_le : minImg ≤ (128 ^ (2 * t)) ^ k :=
    (Nat.le_trans (by omega : minImg ≤ m) (Nat.le_mul_of_pos_left m (by omega))).trans <|
      Nat.lt_two_pow_self.le.trans <|
        Nat.pow_le_pow_left ((by omega : 2 ≤ 128).trans (Nat.le_self_pow (by omega) 128)) k
  let A := Bool × (Fin 6 → Bool)
  exact ⟨Fin k → Fin (t + 1) → A × A, Fin k → (Fin t → A × A) × A,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    encPi (encSmoothRight t (encProd encBool (encPi encBool))),
    (GapSmoothLabelCover_npHard_pow t (by positivity)).mono
      (fun _ hg => let ⟨h₁, h₂, h₃⟩ := mem_yes_GapSmoothLabelCover.mp hg
        mem_yes_GapSmoothLabelCover.mpr ⟨h₁, h₂.mono hζ_le, fun d hd => himg_le.trans (h₃ d hd)⟩)
      (fun _ hg => let ⟨h₁, h₂, h₃⟩ := (mem_no_GapSmoothLabelCover (hs_pow.trans_lt hs1)).mp hg
        (mem_no_GapSmoothLabelCover hs1).mpr
          ⟨h₁.trans hs_pow, h₂.mono hζ_le, fun d hd => himg_le.trans (h₃ d hd)⟩)⟩

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let β := Fin 2 → Bool × Bool
    let γ := (Fin 1 → Bool × Bool) × Bool
    let P := GapSmoothLabelCover β γ (3 / 4) (1 / 2) 4
    (∃ g ∈ P.yes, g.edges ≠ []) ∧ (∃ g ∈ P.no, g.edges ≠ []) ∧
      ∃ g ∈ (GapLabelCover β γ 1 (3 / 4)).yes, g ∉ P.yes := by
  let pairs : List (Bool × Bool) :=
    [(false, false), (false, true), (true, false), (true, true)]
  have hpairs : ∀ p, p ∈ pairs := by rintro ⟨_ | _, _ | _⟩ <;> simp [pairs]
  let Gyes : Graph (Bool → Bool → Bool) := ⟨2, [⟨0, 1, fun x y => decide (x = y)⟩]⟩
  let Hyes := LabelCoverSmooth.reduce pairs false true 1 Gyes
  let Hno := LabelCoverSmooth.reduce pairs false true 1 (LabelCoverSmooth.badGraph false true)
  let Gconst : Graph ((Fin 2 → Bool × Bool) → (Fin 1 → Bool × Bool) × Bool) :=
    ⟨1, [⟨0, 0, fun _ => (fun _ => (false, false), false)⟩]⟩
  refine ⟨⟨Hyes, ?_, ?_⟩, ⟨Hno, ?_, ?_⟩, ⟨Gconst, ?_, ?_⟩⟩
  · refine mem_yes_GapSmoothLabelCover.mpr ⟨?_, ?_, ?_⟩
    · exact LabelCoverSmooth.satisfiable_reduce pairs hpairs false true 1
        ⟨fun _ => false, fun i => by
          fin_cases i
          rfl⟩
    · have h := LabelCoverSmooth.isSmooth_reduce pairs false true 1 Gyes
      norm_num at h
      exact h
    · simpa using LabelCoverSmooth.card_image_reduce_ge pairs false true 1 Gyes
  · intro hnil
    have hlen := congrArg List.length hnil
    simp [Hyes, LabelCoverSmooth.reduce, LabelCoverSmooth.smoothIncidence, Gyes, pairs] at hlen
  · refine (mem_no_GapSmoothLabelCover (by norm_num)).mpr ⟨?_, ?_, ?_⟩
    · have h := LabelCoverSmooth.min_half_unsatVal_le_reduce pairs false true (by simp [pairs])
        (by decide) 1 (LabelCoverSmooth.badGraph false true)
      rw [LabelCoverSmooth.unsatVal_badGraph false true (by decide)] at h
      norm_num at h
      linarith
    · have h := LabelCoverSmooth.isSmooth_reduce pairs false true 1
        (LabelCoverSmooth.badGraph false true)
      norm_num at h
      exact h
    · simpa using LabelCoverSmooth.card_image_reduce_ge pairs false true 1
        (LabelCoverSmooth.badGraph false true)
  · intro hnil
    have hlen := congrArg List.length hnil
    simp [Hno, LabelCoverSmooth.reduce, LabelCoverSmooth.smoothIncidence,
      LabelCoverSmooth.badGraph, pairs] at hlen
  · rw [GapLabelCover, PromiseProblem.mem_yes_gapMax,
      (ConstraintGraph.unsatVal_eq_zero_iff _).mpr]
    · norm_num
    · exact (satisfiable_toGraph_projectionEval_iff _).mpr
        ⟨fun _ _ => (false, false), fun _ => (fun _ => (false, false), false), fun d hd => by
          simp only [Gconst, List.mem_singleton] at hd
          rw [hd]⟩
  · intro hmem
    have himg := (mem_yes_GapSmoothLabelCover.mp hmem).2.2
      ⟨0, 0, fun _ => (fun _ => (false, false), false)⟩ (by simp [Gconst])
    dsimp only at himg
    have hcard : (Finset.univ.image
        (fun _ : Fin 2 → Bool × Bool => (fun _ : Fin 1 => (false, false), false))).card = 1 := by
      simp [Finset.image_const]
    omega

end Cslib.Complexity
