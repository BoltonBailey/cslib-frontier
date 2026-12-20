/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.FlatTable
public import CslibFrontier.Foundations.Geometry.CAT0.ResidualPower
import CslibFrontier.Foundations.Geometry.CAT0.GridHomogeneity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous limits of nearly flat grids

This is a deterministic extraction step in the proof of Lemma 6.2 of
[OpenAI2026HamiltonianPermanent]. The input here is a supply of arbitrarily large grids with
controlled defects and one-coordinate changes. The paper starts with a probability law.
We use finite coordinate selection before taking limits of the resulting distance tables.

## Main definitions

* `GoodGrid` records a placement, an origin and a set of good coordinates.
* `GoodGrid.bc` measures the cross term of two changes at the origin.

## Main results

* `exists_realizedIn_with_kernel` preserves a closed constraint on the cross terms.
* `exists_decomposition` splits a limiting profile into power-realizable and Euclidean parts.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 6.2, `build/product.tex` lines 157–190.
-/

public section

open Finset Filter Topology

namespace Cslib.CAT0.GridExtract

variable {α β γ : Type*} {f : α → β}

private theorem extend_piecewise [DecidableEq α] [DecidableEq β] (hf : Function.Injective f)
    (J : Finset α) (u w : α → γ) (e' : β → γ) :
    Function.extend f (J.piecewise u w) e' =
      (J.map ⟨f, hf⟩).piecewise (Function.extend f u e') (Function.extend f w e') := by
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    simp [Finset.piecewise, hf.extend_apply]
  · simp [Finset.piecewise, Function.extend_apply' _ _ _ hb]

/-- Restricting a table along an injection of coordinates preserves the defect bound
on the corresponding pair of disjoint blocks. -/
private theorem tableDefect_extend_le [DecidableEq α] [DecidableEq β] (hf : Function.Injective f)
    (o : β → γ) (t : (β → γ) → (β → γ) → ℝ) {δ : ℝ} (J S : Finset α) (hJS : Disjoint J S)
    (h : let I := J.map ⟨f, hf⟩
         let T := S.map ⟨f, hf⟩
         Disjoint I T → ∀ u v w y : β → γ, FlatTable.tableDefect t (I.piecewise u w)
           (I.piecewise u (T.piecewise y w)) (I.piecewise v (T.piecewise y w))
           (I.piecewise v w) ≤ δ) (u v w y : α → γ) :
    FlatTable.tableDefect (fun p q => t (Function.extend f p o) (Function.extend f q o))
      (J.piecewise u w) (J.piecewise u (S.piecewise y w))
      (J.piecewise v (S.piecewise y w)) (J.piecewise v w) ≤ δ := by
  unfold FlatTable.tableDefect
  simp only [extend_piecewise hf]
  exact h ((Finset.disjoint_map _).2 hJS) _ _ _ _

private theorem extend_origin {e' : β → γ} {o : γ} (hf : Function.Injective f)
    (ho : ∀ a, e' (f a) = o) : Function.extend f (fun _ => o) e' = e' := by
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [hf.extend_apply, ho]
  · rw [Function.extend_apply' _ _ _ hb]

universe u

/-- A *good grid* at precision `δ` with `N` good coordinates: a grid in a member of the class, an
origin word and a set `G` of at least `N` coordinates such that the squares spanned by blocks in
`G` have defect at most `δ`, one-coordinate changes in `G` are at most `δ` longer (in square) than
at the origin, and the profiles at the origin of the coordinates in `G` lie in `K`. -/
structure GoodGrid (M : HadamardClass) (A : Type*) (K : Set (A → A → ℝ)) (δ : ℝ) (N : ℕ) where
  /-- The coordinates. -/
  ι : Type u
  [dι : DecidableEq ι]
  /-- The space. -/
  Y : Type
  [met : MetricSpace Y]
  mem : M.Mem Y
  /-- The grid. -/
  g : (ι → A) → Y
  /-- The origin. -/
  o : ι → A
  /-- The good coordinates. -/
  G : Finset ι
  card_le : N ≤ G.card
  flat : ∀ J S : Finset ι, J ⊆ G → S ⊆ G → Disjoint J S → ∀ u v x y : ι → A,
    FlatTable.tableDefect (fun p q => dist (g p) (g q)) (J.piecewise u x)
      (J.piecewise u (S.piecewise y x)) (J.piecewise v (S.piecewise y x)) (J.piecewise v x) ≤ δ
  one : ∀ i ∈ G, ∀ (x : ι → A) (a b : A),
    dist (g (Function.update x i a)) (g (Function.update x i b)) ^ 2 ≤
      dist (g (Function.update o i a)) (g (Function.update o i b)) ^ 2 + δ
  prof : ∀ i ∈ G, (fun a b => dist (g (Function.update o i a)) (g (Function.update o i b))) ∈ K

attribute [instance] GoodGrid.dι GoodGrid.met

/-- **Words differing in few coordinates** are close: if one-coordinate changes are at most `c`,
words that agree off `T` are at most `|T| c` apart. -/
private theorem dist_le_card_mul {m : ℕ} {A Y : Type*} [PseudoMetricSpace Y]
    {x : (Fin m → A) → Y} {c : ℝ}
    (hc : ∀ (w : Fin m → A) i a b,
      dist (x (Function.update w i a)) (x (Function.update w i b)) ≤ c) :
    ∀ (T : Finset (Fin m)) (w w' : Fin m → A), (∀ i ∉ T, w i = w' i) →
      dist (x w) (x w') ≤ T.card * c := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro w w' h
    simp [funext fun i => h i (Finset.notMem_empty i)]
  | insert i T hi ih =>
    intro w w' h
    set w'' := Function.update w' i (w i)
    have h1 : dist (x w) (x w'') ≤ T.card * c := ih w w'' fun k hk => by
      by_cases hki : k = i <;> simp_all [w'']
    have h2 : dist (x w'') (x w') ≤ c := Function.update_eq_self i w' ▸ hc w' i (w i) (w' i)
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (dist_triangle _ (x w'') _).trans (add_le_add h1 h2)

namespace GoodGrid

variable {M : HadamardClass} {A : Type*} {K : Set (A → A → ℝ)} {δ : ℝ} {N : ℕ}

/-- The profile at the origin of a coordinate. -/
@[expose] noncomputable def pr (Gd : GoodGrid M A K δ N) (i : Gd.ι) (a b : A) : ℝ :=
  dist (Gd.g (Function.update Gd.o i a)) (Gd.g (Function.update Gd.o i b))

/-- The cross term at the origin of two coordinates. -/
@[expose] noncomputable def bc (Gd : GoodGrid M A K δ N) (i j : Gd.ι) (u v : A × A) : ℝ :=
  (dist (Gd.g (Function.update (Function.update Gd.o i u.1) j v.1))
      (Gd.g (Function.update (Function.update Gd.o i u.2) j v.2)) ^ 2 -
    Gd.pr i u.1 u.2 ^ 2 - Gd.pr j v.1 v.2 ^ 2) / 2

variable {R : ℝ}

private theorem pr_le (Gd : GoodGrid M A K δ N) (hKR : ∀ d ∈ K, ∀ a b, d a b ≤ R) {i : Gd.ι}
    (hi : i ∈ Gd.G) (a b : A) : Gd.pr i a b ≤ R :=
  hKR _ (Gd.prof i hi) a b

/-- One-coordinate changes of good coordinates are at most `R + 1`. -/
private theorem dist_update_le (Gd : GoodGrid M A K δ N) (hR : 0 ≤ R)
    (hKR : ∀ d ∈ K, ∀ a b, d a b ≤ R)
    (hδ : δ ≤ 1) {i : Gd.ι} (hi : i ∈ Gd.G) (x : Gd.ι → A) (a b : A) :
    dist (Gd.g (Function.update x i a)) (Gd.g (Function.update x i b)) ≤ R + 1 :=
  (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 <| by
    have h1 : dist (Gd.g (Function.update x i a)) (Gd.g (Function.update x i b)) ^ 2 ≤
        Gd.pr i a b ^ 2 + δ := Gd.one i hi x a b
    nlinarith [Gd.pr_le hKR hi a b, show 0 ≤ Gd.pr i a b from dist_nonneg]

/-- Cross terms of good coordinates are bounded. -/
private theorem abs_bc_le (Gd : GoodGrid M A K δ N) (hR : 0 ≤ R) (hKR : ∀ d ∈ K, ∀ a b, d a b ≤ R)
    (hδ : δ ≤ 1) {i j : Gd.ι} (hi : i ∈ Gd.G) (hj : j ∈ Gd.G) (hij : i ≠ j) (u v : A × A) :
    |Gd.bc i j u v| ≤ 2 * (R + 1) ^ 2 := by
  have d1 := Gd.dist_update_le hR hKR hδ hi (Function.update Gd.o j v.1) u.1 u.2
  rw [Function.update_comm hij.symm, Function.update_comm hij.symm] at d1
  have d2 := Gd.dist_update_le hR hKR hδ hj (Function.update Gd.o i u.2) v.1 v.2
  have htri := dist_triangle (Gd.g (Function.update (Function.update Gd.o i u.1) j v.1))
    (Gd.g (Function.update (Function.update Gd.o i u.2) j v.1))
    (Gd.g (Function.update (Function.update Gd.o i u.2) j v.2))
  rw [bc, abs_le]
  constructor <;> nlinarith [Gd.pr_le hKR hi u.1 u.2, Gd.pr_le hKR hj v.1 v.2,
    show 0 ≤ Gd.pr i u.1 u.2 from dist_nonneg, show 0 ≤ Gd.pr j v.1 v.2 from dist_nonneg,
    dist_nonneg (x := Gd.g (Function.update (Function.update Gd.o i u.1) j v.1))
      (y := Gd.g (Function.update (Function.update Gd.o i u.2) j v.2))]

end GoodGrid

private theorem exists_fin_grid_mem {M : HadamardClass} {A : Type*} [Finite A]
    {K : Set (A → A → ℝ)} {R : ℝ} (hR : 0 ≤ R) (hKR : ∀ d ∈ K, ∀ a b, d a b ≤ R)
    {δ h : ℝ} (hδ : δ ≤ 1) (hh : 0 < h) (n : ℕ) {L : Set (A × A → A × A → ℝ)}
    (supply : ∀ N : ℕ, ∃ Gd : GoodGrid M A K δ N,
      ∀ i ∈ Gd.G, ∀ j ∈ Gd.G, i ≠ j → Gd.bc i j ∈ L) :
    ∃ (Y : Type) (_ : MetricSpace Y) (x : (Fin (n + 2) → A) → Y) (o : A) (d : A → A → ℝ)
      (B : A × A → A × A → ℝ), B ∈ L ∧ M.Mem Y ∧ d ∈ K ∧
      (∀ J S : Finset (Fin (n + 2)), Disjoint J S → ∀ u v w y : Fin (n + 2) → A,
        FlatTable.tableDefect (fun p q => dist (x p) (x q)) (J.piecewise u w)
          (J.piecewise u (S.piecewise y w)) (J.piecewise v (S.piecewise y w))
          (J.piecewise v w) ≤ δ) ∧
      (∀ i a b, |dist (x (Function.update (Function.const _ o) i a))
        (x (Function.update (Function.const _ o) i b)) - d a b| < h) ∧
      (∀ i j, i < j → ∀ a b c e : A,
        |dist (x (Function.update (Function.update (Function.const _ o) i a) j c))
            (x (Function.update (Function.update (Function.const _ o) i b) j e)) ^ 2 -
          dist (x (Function.update (Function.const _ o) i a))
            (x (Function.update (Function.const _ o) i b)) ^ 2 -
          dist (x (Function.update (Function.const _ o) j c))
            (x (Function.update (Function.const _ o) j e)) ^ 2 - 2 * B (a, b) (c, e)| < 2 * h) ∧
      (∀ w i a b, dist (x (Function.update w i a)) (x (Function.update w i b)) ≤ R + 1) ∧
      (∀ u v, |B u v| ≤ 2 * (R + 1) ^ 2) := by
  classical
  obtain ⟨N, hN⟩ := exists_homogeneous_coordinates A (A × A) ((A × A) × (A × A)) R
    (2 * (R + 1) ^ 2) hh (n + 2)
  obtain ⟨Gd, hL⟩ := supply N
  let _ : LinearOrder Gd.G := LinearOrder.lift' (Fintype.equivFin Gd.G)
    (Fintype.equivFin Gd.G).injective
  obtain ⟨e, ho, hp, hq⟩ := hN (ι := Gd.G) (by rw [Fintype.card_coe]; exact Gd.card_le)
    (fun i => Gd.o i) (fun i p => Gd.pr i p.1 p.2) (fun i j p => Gd.bc i j p.1 p.2)
    (fun i p => by rw [abs_of_nonneg (show 0 ≤ Gd.pr i p.1 p.2 from dist_nonneg)]
                   exact Gd.pr_le hKR i.property _ _)
    (fun i j hij p => Gd.abs_bc_le hR hKR hδ i.property j.property
      (Subtype.val_injective.ne hij.ne) _ _)
  let ε : Fin (n + 2) → Gd.ι := fun i => (e i).val
  have hεG : ∀ i, ε i ∈ Gd.G := fun i => (e i).property
  have hεinj : Function.Injective ε := Subtype.val_injective.comp e.injective
  have h01 : (0 : Fin (n + 2)) < 1 := Fin.zero_lt_one
  let o := Gd.o (ε 0)
  set ext : (Fin (n + 2) → A) → Gd.ι → A := fun w => Function.extend ε w Gd.o
  have hext0 : ext (Function.const _ o) = Gd.o := extend_origin hεinj fun i => ho i 0
  have hextu (w i a) : ext (Function.update w i a) = Function.update (ext w) (ε i) a :=
    hεinj.extend_update w Gd.o i a
  refine ⟨Gd.Y, inferInstance, fun w => Gd.g (ext w), o, Gd.pr (ε 0),
    Gd.bc (ε 0) (ε 1), hL _ (hεG _) _ (hεG _) (hεinj.ne h01.ne),
    Gd.mem, Gd.prof _ (hεG 0), fun J S hJS => ?_, fun i a b => by
      simpa only [hextu, hext0, GoodGrid.pr] using hp i 0 (a, b), fun i j hij a b c e' => ?_,
    fun w i a b => by simpa only [hextu] using Gd.dist_update_le hR hKR hδ (hεG i) _ a b,
    fun u v => Gd.abs_bc_le hR hKR hδ (hεG 0) (hεG 1) (hεinj.ne h01.ne) u v⟩
  · have sub (T : Finset (Fin (n + 2))) : T.map ⟨ε, hεinj⟩ ⊆ Gd.G := fun z hz =>
      let ⟨i, _, hi⟩ := Finset.mem_map.1 hz
      hi ▸ hεG i
    exact tableDefect_extend_le hεinj Gd.o (fun p q => dist (Gd.g p) (Gd.g q))
      J S hJS (Gd.flat _ _ (sub J) (sub S))
  · have hlt := hq i j 0 1 hij h01 ((a, b), (c, e'))
    simp only [hextu, hext0, GoodGrid.bc, GoodGrid.pr, abs_lt] at hlt ⊢
    exact ⟨by linarith, by linarith⟩

/-- A sequence within `ε k → 0` of a convergent sequence converges to the same limit. -/
private theorem tendsto_of_abs_sub_le {u v ε : ℕ → ℝ} {L : ℝ} (hv : Tendsto v atTop (𝓝 L))
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ k, |u k - v k| ≤ ε k) : Tendsto u atTop (𝓝 L) := by
  have h0 : Tendsto (fun k => u k - v k) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact h k) hε
  simpa using h0.add hv

/-- Extraction also preserves any closed constraint on the two-coordinate cross terms
of distinct good coordinates. -/
theorem exists_realizedIn_with_kernel {M : HadamardClass} {A : Type*} [Finite A]
    {K : Set (A → A → ℝ)} (hK : IsCompact K)
    {L : Set (A × A → A × A → ℝ)} (hL : IsClosed L)
    (H : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ Gd : GoodGrid M A K δ N,
      ∀ i ∈ Gd.G, ∀ j ∈ Gd.G, i ≠ j → Gd.bc i j ∈ L) :
    ∃ d ∈ K, ∃ B ∈ L, HomGrid.RealizedIn M (fun p => d p.1 p.2 ^ 2) B ∧
      (∀ u v, B (Prod.swap u) v = -B u v) ∧ (∀ u v, B u (Prod.swap v) = -B u v) := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R := max R₀ 0
  have hKR (d) (hd : d ∈ K) (a b) : d a b ≤ R :=
    (Real.le_norm_self _).trans ((norm_le_pi_norm (d a) b).trans
      ((norm_le_pi_norm d a).trans ((hR₀ d hd).trans (le_max_left _ _))))
  choose Y inst x o d B hBL hY hdK hflat hprof hcross hone hB using fun n : ℕ =>
    exists_fin_grid_mem (le_max_right R₀ 0) hKR
      ((div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
        (le_add_of_nonneg_left (Nat.cast_nonneg n)))
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) n
      (H (1 / ((n : ℝ) + 1)) (by positivity))
  -- a subsequence with constant origin letter
  obtain ⟨o₀, hinf⟩ := Finite.exists_infinite_fiber o
  obtain ⟨φ₁, hφ₁, ho₁⟩ := Filter.extraction_of_frequently_atTop
    ((Nat.frequently_atTop_iff_infinite (p := fun n => o n = o₀)).2 (Set.infinite_coe_iff.1 hinf))
  -- a subsequence along which the profiles and kernels converge
  let Q := 2 * (R + 1) ^ 2
  obtain ⟨⟨dL, BL⟩, ⟨hdLK, -, hBLL⟩, φ₂, hφ₂, hlim⟩ :=
    (hK.prod (isCompact_Icc (a := fun _ _ => -Q)
      (b := fun _ _ => Q) |>.inter_right hL)).tendsto_subseq
      (x := fun m => (d (φ₁ m), B (φ₁ m)))
      fun m => ⟨hdK (φ₁ m), ⟨fun u v => (abs_le.mp (hB (φ₁ m) u v)).1,
        fun u v => (abs_le.mp (hB (φ₁ m) u v)).2⟩, hBL (φ₁ m)⟩
  set φ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  suffices hs : ∀ s, (∃ (Y : Type) (_ : MetricSpace Y) (x : (Fin s → A) → Y), M.Mem Y ∧
      ∀ u w, dist (x u) (x w) ^ 2 =
        HomGrid.gramSq (fun p => dL p.1 p.2 ^ 2) BL fun i => (u i, w i)) ∧
      (2 ≤ s → (∀ u v, BL (Prod.swap u) v = -BL u v) ∧
        (∀ u v, BL u (Prod.swap v) = -BL u v)) from
    ⟨dL, hdLK, BL, hBLL, fun s => (hs s).1, ((hs 2).2 le_rfl).1, ((hs 2).2 le_rfl).2⟩
  intro s
  -- the tables of the first `s` coordinates
  set n : ℕ → ℕ := fun m => φ (m + s)
  let emb (m : ℕ) : Fin s ↪ Fin (n m + 2) :=
    Fin.castLEEmb ((Nat.le_add_left s m).trans ((hφ.id_le _).trans (Nat.le_add_right _ _)))
  set ext : ∀ m, (Fin s → A) → Fin (n m + 2) → A :=
    fun m w => Function.extend (emb m) w (Function.const _ o₀)
  set t : ℕ → (Fin s → A) → (Fin s → A) → ℝ :=
    fun m w w' => dist (x (n m) (ext m w)) (x (n m) (ext m w'))
  have hext0 (m) : ext m (Function.const _ o₀) = Function.const _ o₀ := Function.extend_const _ _
  have horig (m) : o (n m) = o₀ := ho₁ (φ₂ (m + s))
  -- uniform bound
  have hT (m) : t m ∈ Set.Icc 0 (fun _ _ => s * (R + 1)) :=
    ⟨fun _ _ => dist_nonneg, fun w w' => by
      simpa using dist_le_card_mul (x := x (n m)) (hone (n m)) (univ.map (emb m)) (ext m w)
        (ext m w') fun i hi => by
          have hi' : ¬∃ a, emb m a = i := fun ⟨a, ha⟩ => hi (Finset.mem_map.2 ⟨a, mem_univ _, ha⟩)
          simp only [ext, Function.extend_apply' _ _ _ hi']⟩
  obtain ⟨t₀, -, ψ, hψ, htlim⟩ := isCompact_Icc.tendsto_subseq hT
  have hlim' w w' := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htlim w) w'
  have hsub : Tendsto (fun k => ψ k + s) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hψ.tendsto_atTop
  have hδ : Tendsto (fun k => 1 / ((n (ψ k) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.tendsto_atTop.comp hsub)
  have hextu (m w i a) : ext m (Function.update w i a) =
      Function.update (ext m w) (emb m i) a := (emb m).injective.extend_update w _ i a
  have hprof' (i a b) : Tendsto (fun k => t (ψ k) (Function.update (Function.const _ o₀) i a)
      (Function.update (Function.const _ o₀) i b)) atTop (𝓝 (dL a b)) :=
    tendsto_of_abs_sub_le (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (show Tendsto (fun k => d (n (ψ k))) atTop (𝓝 dL) from hlim.fst_nhds.comp hsub) a) b)
      hδ fun k => by
        simpa only [t, hextu, hext0, horig] using (hprof (n (ψ k)) (emb _ i) a b).le
  refine FlatTable.exists_realization_of_tendsto (Function.const _ o₀) (fun p => dL p.1 p.2 ^ 2) BL
    (t := fun k => t (ψ k)) (fun k => HadamardClass.allowed_dist (hY _) _) hlim' hδ
    (fun k J S hJS => tableDefect_extend_le (emb (ψ k)).injective (Function.const _ o₀)
      (fun p q => dist (x (n (ψ k)) p) (x (n (ψ k)) q)) J S hJS (hflat _ _ _))
    (fun i a b => congrArg (· ^ 2) (tendsto_nhds_unique (hlim' _ _) (hprof' i a b)))
    fun i j hij a b c e => tendsto_nhds_unique ((hlim' _ _).pow 2) (tendsto_of_abs_sub_le
      ((((hprof' i a b).pow 2).add ((hprof' j c e).pow 2)).add
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (show Tendsto (fun k => B (n (ψ k))) atTop (𝓝 BL)
          from hlim.snd_nhds.comp hsub) (a, b))
          (c, e)).const_mul 2)) (by simpa using hδ.const_mul 2) fun k => by
        simpa only [Function.comp_apply, t, hextu, hext0, horig, ← sub_sub, one_div] using
          (hcross (n (ψ k)) (emb _ i) (emb _ j) hij a b c e).le)

/-- Deterministic decomposition step for [OpenAI2026HamiltonianPermanent, Lemma 6.2].
Arbitrarily large good grids with vanishing error yield a profile in the compact set
that splits into a power-realizable table and Euclidean distances. -/
theorem exists_decomposition {M : HadamardClass} {A : Type*} [Fintype A]
    {K : Set (A → A → ℝ)} (hK : IsCompact K)
    (H : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, Nonempty (GoodGrid M A K δ N)) :
    ∃ d ∈ K, ∃ (ρ : A → A → ℝ) (v : A → EuclideanSpace ℝ (A × A)), M.PowerRealizable ρ ∧
      ∀ a b, d a b ^ 2 = ρ a b ^ 2 + ‖v b - v a‖ ^ 2 := by
  obtain ⟨d, hd, B, -, hRe, hodd, hodd'⟩ := exists_realizedIn_with_kernel hK
    (L := Set.univ) isClosed_univ (fun δ hδ N => ⟨(H δ hδ N).some, by simp⟩)
  obtain ⟨v, hv, hle⟩ := hRe.realized.exists_vectors hodd hodd'
  refine ⟨d, hd, _, v, hRe.powerRealizable hv, fun a b => ?_⟩
  rw [HomGrid.resid, Real.sq_sqrt (by linarith [hle a b])]
  ring

end Cslib.CAT0.GridExtract
