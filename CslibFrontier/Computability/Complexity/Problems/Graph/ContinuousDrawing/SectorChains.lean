/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.CappedStars
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.OriginalFaces
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SectorEscapes
import CslibFrontier.Foundations.Topology.Path
import CslibFrontier.Foundations.Topology.RelativeComponents
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Compatible exits on a sequence of shrinking circles

Local finiteness lets one choose compatible original sector exits across a
whole sequence of scales, using the existence of arbitrarily long finite
families of exits. Taking these accesses at every dart identifies each sector
with the original complement component of its face orbit.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Filter Metric Set
open Cslib.ForMathlib.IsOpen (joinedIn_iff_connectedComponentIn_eq)
open Cslib.ForMathlib.Path (trans_mem_of_ne_zero trans_mem_of_ne_one)

open scoped Topology

private theorem exists_sequence_of_finite_chains {A : ℕ → Type*} [∀ n, Finite (A n)]
    (step : ∀ n, A (n + 1) → A n → Prop)
    (hchain : ∀ N : ℕ, ∃ f : ∀ n, n ≤ N → A n,
      ∀ n (hn : n + 1 ≤ N), step n (f (n + 1) hn) (f n (Nat.le_of_succ_le hn))) :
    ∃ f : ∀ n, A n, ∀ n, step n (f (n + 1)) (f n) := by
  classical
  have available (n : ℕ) : Nonempty (A n) := by
    obtain ⟨f, _⟩ := hchain n
    exact ⟨f n le_rfl⟩
  let : ∀ n, TopologicalSpace (A n) := fun _ => ⊥
  let : ∀ n, DiscreteTopology (A n) := fun n => discreteTopology_bot (A n)
  let good (n : ℕ) : Set (∀ m, A m) := {f | step n (f (n + 1)) (f n)}
  have hclosed (n : ℕ) : IsClosed (good n) :=
    (isClosed_discrete _ : IsClosed {p : A (n + 1) × A n | step n p.1 p.2}).preimage
      ((continuous_apply (n + 1)).prodMk (continuous_apply n))
  have hfinite (s : Finset ℕ) : (⋂ n ∈ s, good n).Nonempty := by
    let N := s.sup Nat.succ
    obtain ⟨f, hf⟩ := hchain N
    refine ⟨fun n => if h : n ≤ N then f n h else Classical.choice (available n), ?_⟩
    simp only [mem_iInter]
    intro n hn
    have hn' : n + 1 ≤ N := Finset.le_sup (f := Nat.succ) hn
    change step n (dite (n + 1 ≤ N) (f (n + 1)) _) (dite (n ≤ N) (f n) _)
    simpa only [dite_eq_left hn', dite_eq_left (Nat.le_of_succ_le hn')] using hf n hn'
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  exact ⟨f, fun n => mem_iInter.mp hf n⟩

private theorem exists_path_through_shrinking_joins {X : Type*} [PseudoMetricSpace X]
    {U : Set X} {c : X} (y : ℕ → X) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hrAnti : Antitone r)
    (hj : ∀ n, JoinedIn (ball c (r n) ∩ U) (y (n + 1)) (y n)) :
    ∃ p : Path c (y 0), ∀ t : unitInterval, t ≠ 0 → p t ∈ ball c (r 0) ∩ U := by
  classical
  let a (n : ℕ) := (1 / 2 : ℝ) ^ n
  have ha : StrictAnti a := pow_right_strictAnti₀ (by norm_num) (by norm_num)
  have ha₀ (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha₁ (n : ℕ) : a n ≤ 1 := ha.antitone (Nat.zero_le n)
  let u (n : ℕ) (t : ℝ) := (t - a (n + 1)) / (a n - a (n + 1))
  let piece (n : ℕ) (t : ℝ) := (hj n).somePath.extend (u n t)
  have hgap (n : ℕ) : 0 < a n - a (n + 1) := sub_pos.mpr (ha (Nat.lt_succ_self n))
  have hparam (n : ℕ) {t : ℝ} (ht : t ∈ Icc (a (n + 1)) (a n)) : u n t ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) (hgap n).le,
      (div_le_one (hgap n)).mpr (sub_le_sub_right ht.2 _)⟩
  have hleft (n : ℕ) : piece n (a (n + 1)) = y (n + 1) := by
    simp [piece, u]
  have hright (n : ℕ) : piece n (a n) = y n := by
    simp [piece, u, (hgap n).ne']
  let f (t : ℝ) :=
    if h : ∃ n, a (n + 1) ≤ t then piece (Nat.find h) t else c
  have hf₀ : f 0 = c := dite_eq_right (not_exists.mpr fun n => (ha₀ (n + 1)).not_ge)
  have hpiece (n : ℕ) {t : ℝ} (ht : t ∈ Icc (a (n + 1)) (a n)) : f t = piece n t := by
    have ex : ∃ n, a (n + 1) ≤ t := ⟨n, ht.1⟩
    dsimp only [f]
    rw [dite_eq_left ex]
    let k := Nat.find ex
    have hk : k ≤ n := Nat.find_min' ex ht.1
    rcases hk.eq_or_lt with he | hlt
    · rw [show Nat.find ex = n from he]
    · have he : k + 1 = n := by
        refine le_antisymm hlt (le_of_not_gt fun hn => ?_)
        exact (ht.2.trans_lt (ha hn)).not_ge (Nat.find_spec ex)
      subst n
      have ht₀ : t = a (k + 1) := le_antisymm ht.2 (Nat.find_spec ex)
      change piece k t = piece (k + 1) t
      rw [ht₀, hleft k, hright (k + 1)]
  have hcover {t : ℝ} (ht : t ∈ Icc 0 1) (ht₀ : 0 < t) :
      ∃ n, t ∈ Icc (a (n + 1)) (a n) := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ht₀ (by norm_num : (1 / 2 : ℝ) < 1)
    have ex : ∃ n, a (n + 1) ≤ t := ⟨N, (ha (Nat.lt_succ_self N)).le.trans hN.le⟩
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    cases he : Nat.find ex with
    | zero => exact ht.2
    | succ n => exact le_of_not_ge (Nat.find_min ex (by omega : n < Nat.find ex))
  have hp_cont (n : ℕ) : ContinuousOn f (Icc (a (n + 1)) (a n)) :=
    ((hj n).somePath.continuous_extend.comp
      ((continuous_id.sub continuous_const).div_const _)).continuousOn.congr
        (fun _ ht => hpiece n ht)
  have htrunc (n : ℕ) : ContinuousOn f (Icc (a n) 1) := by
    induction n with
    | zero => exact (hp_cont 0).mono (Icc_subset_Icc_left (ha₁ 1))
    | succ n ih =>
      rw [← Icc_union_Icc_eq_Icc (ha (Nat.lt_succ_self n)).le (ha₁ n)]
      exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨hp_cont n, ih⟩
  have hmem (n : ℕ) {t : ℝ} (ht : t ∈ Icc (a (n + 1)) (a n)) :
      f t ∈ ball c (r n) ∩ U := by
    rw [hpiece n ht]
    simpa only [piece, Path.extend_apply _ (hparam n ht)] using
      (hj n).somePath_mem ⟨u n t, hparam n ht⟩
  have hf : ContinuousOn f (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with hzero | hpos
    · subst t
      apply Metric.continuousWithinAt_iff.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr ε hε
      refine ⟨a N, ha₀ N, fun z hz hdist => ?_⟩
      rcases hz.1.eq_or_lt with he | hz₀
      · simpa only [← he, dist_self] using hε
      obtain ⟨n, hn⟩ := hcover hz hz₀
      have hzN : z < a N := by
        simpa only [dist_zero_right, Real.norm_of_nonneg hz.1] using hdist
      have hNn : N ≤ n := by
        by_contra! hlt
        exact hzN.not_ge ((ha.antitone (Nat.succ_le_of_lt hlt)).trans hn.1)
      rw [hf₀]
      exact (mem_ball.mp (hmem n hn).1).trans_le ((le_abs_self (r n)).trans (by
        simpa only [Real.dist_eq, sub_zero] using (hN n hNn).le))
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
      have hnear : Icc (a n) 1 ∈ 𝓝[Icc 0 1] t :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Ioi (a n), isOpen_Ioi.mem_nhds hn, fun _ hz => ⟨hz.1.le, hz.2.2⟩⟩
      exact (htrunc n t ⟨hn.le, ht.2⟩).mono_of_mem_nhdsWithin hnear
  have hf₁ : f 1 = y 0 :=
    (hpiece 0 ⟨ha₁ 1, le_rfl⟩).trans (hright 0)
  refine ⟨Path.ofLine hf hf₀ hf₁, fun t ht => ?_⟩
  have ht₀ : 0 < (t : ℝ) := t.property.1.lt_of_ne fun he => ht (Subtype.ext he.symm)
  obtain ⟨n, hn⟩ := hcover t.property ht₀
  exact ⟨ball_subset_ball (hrAnti (Nat.zero_le n)) (hmem n hn).1, (hmem n hn).2⟩

variable {G : Graph} {D : ContinuousDrawing G}

/-- The shrinking sequence of local components gives an access in each
prescribed sector at every sufficiently small cut. -/
private theorem IsEmbedding.exists_vertex_sector_accesses (h : D.IsEmbedding)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ (η : RotationSystem G) (ε : ℝ), 0 < ε ∧
      (∀ cuts : D.DiskCuts, (∀ w ∈ G.vertices, cuts.radius w < ε) → cuts.ClockwiseOrder η) ∧
      ∀ d : {d : G.Dart // d.vertex = v}, ∃ (z : ℂ) (p : Path (D.vertex v) z),
        (∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) ∧
        ∃ δ > (0 : ℝ), ∀ cuts : D.DiskCuts, cuts.radius v < δ →
          ∃ s : unitInterval, p s ∈ sphere (D.vertex v) (cuts.radius v) ∧
            (∀ u : unitInterval, s < u → cuts.radius v < dist (p u) (D.vertex v)) ∧
            cuts.InVertexSector η d.val ((p s - D.vertex v).arg : Real.Angle) := by
  obtain ⟨η, ε, _, hε, hrotation, R, hR, x, _, _, _, _, hsector, hexit⟩ :=
    h.exists_joined_vertex_sector_exits hG hv
  obtain ⟨L, hL, hlocal⟩ := h.exists_finite_local_components hG hv
  let B := min R L
  have hB : 0 < B := lt_min hR hL
  let Radius := Ioc (0 : ℝ) B
  choose δ hδ hfinite using fun s : Radius =>
    hlocal s.val ⟨s.property.1, s.property.2.trans (min_le_right _ _)⟩
  let next (s : Radius) : Radius :=
    ⟨δ s / 2, half_pos (hδ s).1,
      (half_lt_self (hδ s).1).le.trans ((hδ s).2.trans s.property.2)⟩
  let ρ : ℕ → Radius := Nat.rec ⟨B, hB, le_rfl⟩ fun _ s => next s
  let r (n : ℕ) : ℝ := (ρ n).val
  let s (n : ℕ) : Ioc (0 : ℝ) R :=
    ⟨r n, (ρ n).property.1, (ρ n).property.2.trans (min_le_left _ _)⟩
  have hstep (n : ℕ) : r (n + 1) ≤ r n / 2 := by
    change δ (ρ n) / 2 ≤ r n / 2
    linarith [(hδ (ρ n)).2]
  have hrδ (n : ℕ) : r (n + 1) < δ (ρ n) := half_lt_self (hδ (ρ n)).1
  have hrlt (n : ℕ) : r (n + 1) < r n := (hrδ n).trans_le (hδ (ρ n)).2
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdecay : Tendsto (fun n => (1 / 2 : ℝ) ^ n * r 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using hpow.mul_const (r 0)
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdecay
      (fun n => (ρ n).property.1.le)
      (fun n => le_geom (by norm_num) n fun k _ => by linarith [hstep k])
  refine ⟨η, ε, hε, hrotation, fun d => ?_⟩
  let c := D.vertex v
  let U (n : ℕ) := ball c (r n) \ D.support
  let Local (n : ℕ) := {C : Set ℂ | ∃ z ∈ ball c (δ (ρ n)) \ D.support,
    connectedComponentIn (U n) z = C}
  have : ∀ n, Finite (Local n) := fun n => hfinite (ρ n)
  let a : {d : G.Dart // d.vertex = v} :=
    ⟨η.rotate d.val, (η.vertex_rotate d.val).trans d.property⟩
  let Marked (n : ℕ) := {C : Local n | ∃ y ∈ C.val,
    ∃ w ∈ sphere c (r n), (η.rotate d.val ≠ d.val →
      sbtw ((x (s n) a - c).arg : Real.Angle) ((w - c).arg : Real.Angle)
        ((x (s n) d - c).arg : Real.Angle)) ∧ ∃ p : Path y w,
      (∀ t, p t ∉ D.support) ∧ ∀ t : unitInterval, t ≠ 1 → p t ∈ ball c (r n)}
  have : ∀ n, Finite (Marked n) := fun _ => inferInstance
  have hprefix (N : ℕ) : ∃ f : ∀ n, n ≤ N → Marked n,
      ∀ n (hn : n + 1 ≤ N), (f (n + 1) hn).val.val ⊆ (f n (Nat.le_of_succ_le hn)).val.val := by
    let radius (i : Fin (N + 2)) := s i.val
    obtain ⟨exit, hexits, hj, hp, hs⟩ := hexit radius
    let index (n : ℕ) (hn : n ≤ N) : Fin (N + 2) := ⟨n, by omega⟩
    let inner (n : ℕ) (hn : n ≤ N) : Fin (N + 2) := ⟨n + 1, by omega⟩
    let y (n : ℕ) (hn : n ≤ N) := exit d (inner n hn)
    have hy (n : ℕ) (hn : n ≤ N) : y n hn ∈ sphere c (r (n + 1)) \ D.support :=
      hexits d (inner n hn)
    have hyδ (n : ℕ) (hn : n ≤ N) : y n hn ∈ ball c (δ (ρ n)) \ D.support :=
      ⟨mem_ball.mpr ((mem_sphere.mp (hy n hn).1).trans_lt (hrδ n)), (hy n hn).2⟩
    have hyU (n : ℕ) (hn : n ≤ N) : y n hn ∈ U n :=
      ⟨ball_subset_ball (hδ (ρ n)).2 (hyδ n hn).1, (hyδ n hn).2⟩
    let f (n : ℕ) (hn : n ≤ N) : Marked n :=
      ⟨⟨connectedComponentIn (U n) (y n hn), y n hn, hyδ n hn, rfl⟩,
        y n hn, mem_connectedComponentIn (hyU n hn), exit d (index n hn),
        (hexits d (index n hn)).1, fun hfix => by
          simpa only [ite_eq_right hfix] using hs d (index n hn),
        hp d (inner n hn) (index n hn) (hrlt n)⟩
    refine ⟨f, fun n hn => ?_⟩
    let hn₀ := Nat.le_of_succ_le hn
    have hjoin : JoinedIn (U n) (y (n + 1) hn) (y n hn₀) :=
      hj d (inner (n + 1) hn) (inner n hn₀) (index n hn₀)
        ((hrlt (n + 1)).trans (hrlt n)) (hrlt n)
    change connectedComponentIn (U (n + 1)) (y (n + 1) hn) ⊆
      connectedComponentIn (U n) (y n hn₀)
    rw [← Cslib.ForMathlib.JoinedIn.connectedComponentIn_eq hjoin]
    exact connectedComponentIn_mono _
      (fun _ hz => ⟨ball_subset_ball (hrlt n).le hz.1, hz.2⟩)
  obtain ⟨F, hF⟩ := exists_sequence_of_finite_chains
    (fun n (X : Marked (n + 1)) (Y : Marked n) => X.val.val ⊆ Y.val.val) hprefix
  choose y hmem houter using fun n => (F n).property
  have hj (n : ℕ) : JoinedIn (U n) (y (n + 1)) (y n) := by
    obtain ⟨z, hz, he⟩ := (F n).val.property
    have hopen : IsOpen (U n) := isOpen_ball.sdiff D.isCompact_support.isClosed
    have ha : y (n + 1) ∈ connectedComponentIn (U n) z := he.symm ▸ hF n (hmem (n + 1))
    have hb : y n ∈ connectedComponentIn (U n) z := he.symm ▸ hmem n
    exact (joinedIn_iff_connectedComponentIn_eq hopen
      (connectedComponentIn_subset _ _ ha) (connectedComponentIn_subset _ _ hb)).mpr
        ((connectedComponentIn_eq ha).symm.trans (connectedComponentIn_eq hb))
  obtain ⟨p, hp⟩ := exists_path_through_shrinking_joins (U := D.supportᶜ) y r hlim
    (antitone_nat_of_succ_le fun n => (hrlt n).le) hj
  obtain ⟨z, hz, hzmark, q, hqFree, hqBall⟩ := houter 0
  have hpBall (t : unitInterval) : p t ∈ ball c (r 0) := by
    by_cases ht : t = 0
    · rw [ht, p.source]
      exact mem_ball_self (ρ 0).property.1
    · exact (hp t ht).1
  have havoid (t : unitInterval) (ht : t ≠ 0) : (p.trans q) t ∉ D.support :=
    trans_mem_of_ne_zero (fun t ht => (hp t ht).2) hqFree ht
  exact ⟨z, p.trans q, havoid,
    hsector (s 0) d hz (p.trans q) havoid (fun _ ht => trans_mem_of_ne_one hpBall hqBall ht)
      hzmark⟩

/-- Every dart's clockwise sector has an access into the original complement component
assigned to its face orbit. The accesses realize their prescribed sectors on a common
choice of cuts and on every smaller choice, with one radius bound for all darts. -/
theorem IsEmbedding.exists_face_map_with_sector_accesses (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hE : G.edges ≠ []) :
    ∃ (cuts : D.DiskCuts) (r : RotationSystem G) (ε : ℝ)
      (f : r.Face → {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C})
      (x : G.Dart → ℂ) (p : ∀ d, Path (D.vertex d.vertex) (x d)),
      0 < ε ∧ (∀ v ∈ G.vertices, cuts.radius v < ε) ∧
      (∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < ε) → Q.ClockwiseOrder r) ∧
      r.NumericalGenusZero ∧ Function.Surjective f ∧
      (∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        (f (Quotient.mk _ d) = f (Quotient.mk _ e) ↔ r.faceNext.SameCycle d e)) ∧
      (∀ d (t : unitInterval), t ≠ 0 → p d t ∉ D.support) ∧
      (∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < ε) →
        ∀ d, ∃ t : unitInterval, p d t ∈ sphere (D.vertex d.vertex) (Q.radius d.vertex) ∧
          (∀ u : unitInterval, t < u → Q.radius d.vertex < dist (p d u) (D.vertex d.vertex)) ∧
          Q.InVertexSector r d ((p d t - D.vertex d.vertex).arg : Real.Angle)) ∧
      ∀ d, (f (Quotient.mk _ d)).val = connectedComponentIn D.supportᶜ (x d) := by
  have haccess (d : G.Dart) :
      ∃ (r : RotationSystem G) (ε : ℝ) (x : ℂ) (p : Path (D.vertex d.vertex) x),
        0 < ε ∧
        (∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < ε) → Q.ClockwiseOrder r) ∧
        (∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) ∧
        ∀ Q : D.DiskCuts, Q.radius d.vertex < ε →
          ∃ t : unitInterval, p t ∈ sphere (D.vertex d.vertex) (Q.radius d.vertex) ∧
            (∀ u : unitInterval, t < u → Q.radius d.vertex < dist (p u) (D.vertex d.vertex)) ∧
            Q.InVertexSector r d ((p t - D.vertex d.vertex).arg : Real.Angle) := by
    obtain ⟨r, ε, hε, hclock, hlocal⟩ :=
      h.exists_vertex_sector_accesses hG (RotationSystem.vertex_mem hG d)
    obtain ⟨z, p, hp, δ, hδ, hsector⟩ := hlocal ⟨d, rfl⟩
    exact ⟨r, min ε δ, z, p, lt_min hε hδ,
      fun Q hQ => hclock Q (fun v hv => (hQ v hv).trans_le (min_le_left ε δ)), hp,
      fun Q hQ => hsector Q (hQ.trans_le (min_le_right ε δ))⟩
  choose rotation radius x p hpos hclock hfree hsector using haccess
  obtain ⟨δ, hδ, hδlt⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hpos
  simp only [zero_add] at hδlt
  obtain ⟨cuts, r, f, label, ε, hε, hsmall, hstable, hgenus, hsurj, hsame, hvertex, hlast, hface⟩ :=
    h.exists_face_map_complement hG hE hδ id x p hfree
  have hlabel (d : G.Dart) : label d = d := by
    have hv := RotationSystem.vertex_mem hG d
    have hcut (v : ℕ) (hv : v ∈ G.vertices) : cuts.radius v < radius d :=
      (hsmall v hv).trans_le (hε.2.trans (hδlt d).le)
    have hrot := (hclock d cuts hcut).rotate_eq (hstable cuts hsmall) d
    obtain ⟨s, hs, hsAfter, hsSector⟩ := hsector d cuts (hcut _ hv)
    obtain ⟨t, ht, htAfter, htSector⟩ := hlast cuts hsmall d
    have he : s = t := le_antisymm
      (le_of_not_gt fun h => (htAfter s h).ne (mem_sphere.mp hs).symm)
      (le_of_not_gt fun h => (hsAfter t h).ne (mem_sphere.mp ht).symm)
    have hs₀ : s ≠ 0 := by
      intro he
      have hdist := mem_sphere.mp hs
      rw [he, (p d).source, dist_self] at hdist
      exact (cuts.radius_pos _ hv).ne' hdist.symm
    obtain ⟨b, _, hb⟩ := cuts.existsUnique_vertexSector h (hstable cuts hsmall) d
      (cuts.direction_ne_of_mem_sphere_of_notMem_support hs (hfree d s hs₀))
    have hds : cuts.InVertexSector r d ((p d s - D.vertex d.vertex).arg : Real.Angle) := by
      simpa only [DiskCuts.InVertexSector, hrot] using hsSector
    exact (hb (label d) ⟨hvertex d, he.symm ▸ htSector⟩).trans (hb d ⟨rfl, hds⟩).symm
  refine ⟨cuts, r, ε, f, x, p, hε.1, hsmall, hstable, hgenus, hsurj, hsame, hfree, ?_, ?_⟩
  · intro Q hQ d
    simpa only [id_eq, hlabel d] using hlast Q hQ d
  · intro d
    simpa only [hlabel d] using hface d

end Cslib.Complexity.Graph.ContinuousDrawing
