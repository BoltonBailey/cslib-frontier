/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.PairwiseIndependentHash.FrameRetention
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyAccess
public import Mathlib.Algebra.Order.Floor.Div

/-!
# Rate grid, frame marginals, and role coordinates for H4 rank environments

One supplied prime serves every stage of this `H = 4`, `r = 1` client on the `q = 16` rate grid.
The environment `Environment P J` contains all `J` independent rank roles and no salt coordinates.
Finite exponent and identifier horizons (`Horizon P`) are explicit hypotheses.

This module defines the rate grid (`rate`, `side`, `gridMass`), role profiles (`RoleProfile`),
request admissibility (`Admissible`), copy padding (`padNat`), spectator splits (`Spectators`,
`terminalSplit`), and primitive single-frame and full-environment retention laws
(`frame_retention_of_injective`, `retention`, `retention_environment_ident`, `density`,
`mixed_pair_density`, `independent`, `padding_law`). It drops `RowFourthMoment` and
conditional-walk dependencies (which live in `HierarchyRankWalk`).

## Main definitions

* `Environment`: the entire product of rank frames.
* `Horizon`: finite exponent and identifier admissibility.
* `Spectators`, `terminalSplit`: separating the terminal frame from all spectator coordinates.
* `RoleProfile`, `Admissible`: distinct source/midpoint/terminal roles and request admissibility.
* `padNat`: natural radix padding before field reduction.

## Main results

* `frame_retention_of_injective`: single-frame retention constants `(1, 16, 32, 8)` for any
  injective identifier map.
* `retention_environment_ident`: full-environment detector channels on fixed independent roles.
* `density`, `mixed_pair_density`, `independent`, `padding_law`: exact marginal, pair, and
  affine-invariance laws.
-/

public section
namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix
open Finset Cslib Cslib.Probability Matrix Cslib.LogSpaceDerandomization
  Cslib.LogSpaceDerandomization.HierarchyParams
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]
variable {V : Type*}

instance : Nonempty (Frame P 4 1) := Frame.nonempty (by decide)

/-- The full product of independent four-dimensional rank frames. -/
abbrev Environment (P J : ℕ) := Fin J → FrameChannel P 4 1

/-- An actual hierarchy channel on the fixed rank roles and field-valued suffixes. -/
abbrev Channel (P J : ℕ) := CorrectionRowTask.Channel (Fin J) (List (ZMod P))

/-- All spectator frames, including every role other than the terminal. -/
abbrev Spectators (P J : ℕ) (t : Fin J) := {j : Fin J // j ≠ t} → FrameChannel P 4 1

/-- The actual `Ω` is equivalent to `Γ × Ζ`, not `Ω × Ω`. -/
@[expose] def terminalSplit (t : Fin J) :
    Environment P J ≃ Spectators P J t × FrameChannel P 4 1 :=
  (Equiv.piSplitAt t (fun _ : Fin J => FrameChannel P 4 1)).trans (Equiv.prodComm _ _)

/-- Operational source-grid rate: exponent `k` means `16 ^ -k`. -/
@[expose] noncomputable def rate (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹ ^ 4

/-- The logarithm of a rate. -/
theorem logb_rate (k : ℕ) : Real.logb 2 (rate k) = -(4 * (k : ℝ)) := by
  rw [rate, inv_pow, Real.logb_inv, ← pow_mul, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  ring

/-- Natural side; ceiling division gives the exact finite-grid side. -/
@[expose] def side (P k : ℕ) : ℕ := P ⌈/⌉ (2 ^ k)

/-- Ceiling division agrees with the semantic real ceiling on the exponent grid. -/
theorem side_eq_ceil (P k : ℕ) : side P k = ⌈(P : ℝ) * ((2 : ℝ) ^ k)⁻¹⌉₊ := by
  refine Nat.le_antisymm ((ceilDiv_le_iff_le_mul (by positivity)).2 ?_) (Nat.ceil_le.2 ?_)
  · have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).1 (Nat.le_ceil ((P : ℝ) / 2 ^ k))
    rw [div_eq_mul_inv, mul_comm] at hh
    exact_mod_cast hh
  · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast le_smul_ceilDiv (by positivity : 0 < 2 ^ k) (b := P)

/-- The supplied prime is admissible only through the declared finite horizon. -/
structure Horizon (P : ℕ) where
  /-- Largest admitted rate exponent. -/
  maxExponent : ℕ
  /-- Largest admitted natural identifier. -/
  maxIdentifier : ℕ
  /-- The smallest queried side has an admissible real lower bound. -/
  side_admissible : 2 ^ maxExponent ≤ P
  /-- Natural identifiers fit before field reduction. -/
  identifier_admissible : maxIdentifier < P

/-- A finite horizon is satisfiable for every supplied prime. Larger horizons
retain their explicit side and identifier premises rather than a global claim. -/
@[expose] def zeroHorizon : Horizon P where
  maxExponent := 0
  maxIdentifier := P - 1
  side_admissible := by simpa only [pow_zero] using (Fact.out : P.Prime).one_le
  identifier_admissible := Nat.sub_lt (Fact.out : P.Prime).pos (by decide)

/-- Every grid side is positive for a positive supplied modulus. -/
@[positivity_lemma]
theorem side_pos (P k : ℕ) (hP : 0 < P) : 0 < side P k :=
  Nat.pos_of_ne_zero fun h => hP.not_ge <| by
    dsimp only [side] at h
    simpa [smul_eq_mul, h] using le_smul_ceilDiv (Nat.pow_pos two_pos : 0 < 2 ^ k) (b := P)

/-- Grid sides never exceed the supplied modulus. -/
theorem side_le (P k : ℕ) : side P k ≤ P :=
  (ceilDiv_le_iff_le_mul (by positivity)).2 (Nat.le_mul_of_pos_left _ (by positivity))

/-- The sides are antitone in the exponent. -/
theorem side_anti {P a b : ℕ} (h : a ≤ b) : side P b ≤ side P a := by
  rw [side_eq_ceil, side_eq_ceil]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)) (Nat.cast_nonneg P))

instance side_neZero (k : ℕ) : NeZero (side P k) :=
  ⟨(side_pos P k (Fact.out : P.Prime).pos).ne'⟩

/-- Exact grid frame mass; all prime and rounding dependence is visible. -/
@[expose] noncomputable def gridMass (P k : ℕ) : ℝ := ((side P k : ℝ) / P) ^ 4

/-- The masses of two exponents differ by at most the fourth power of the ratio of their
scales. -/
theorem gridMass_div_le {a k : ℕ} (h : a ≤ k) :
    gridMass P a / gridMass P k ≤ ((2 : ℝ) ^ (k - a)) ^ 4 := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hk := side_pos P k (Fact.out : P.Prime).pos
  have hk' : (0 : ℝ) < side P k := by exact_mod_cast hk
  have hside : (side P a : ℝ) ≤ 2 ^ (k - a) * side P k := by
    have h₁ : side P a ≤ 2 ^ (k - a) * side P k := by
      refine (ceilDiv_le_iff_le_mul (by positivity)).2 ?_
      have h₂ : P ≤ 2 ^ k * side P k := by
        have := le_smul_ceilDiv (by positivity : 0 < 2 ^ k) (b := P)
        simpa [smul_eq_mul, side] using this
      refine h₂.trans_eq ?_
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    exact_mod_cast h₁
  rw [gridMass, gridMass, ← div_pow, div_div_div_cancel_right₀ hP.ne']
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hk').2 hside) 4

/-- Retention with exact natural exponents, existing padded identifiers, fixed roles. -/
@[expose] def retains (D : ZMod P) (role : Fin J) (k : ℕ) (suffix : List (ZMod P))
    (σ : Environment P J) (x : ZMod P) : Prop :=
  frameRetains P 4 (side P k) (σ role) (CopyPadding.identifier D suffix x)

/-- Actual Request channels use real rates; the natural side is specified separately
by a grid certificate, rather than computed using a runtime fourth root. -/
@[expose] noncomputable def gridChannel (role : Fin J) (k : ℕ) (suffix : List (ZMod P)) :
    Channel P J :=
  ⟨role, rate k, suffix⟩

/-- Every unconditioned role is a full side-`P` slice at the public identifier zero. -/
@[expose] def pairSide (s t : Fin J) (Ls Lt : ℕ) (j : Fin J) : ℕ :=
  if j = s then Ls else if j = t then Lt else P

/-- Condition source and terminal at their identifiers; spectators use public identifier zero. -/
@[expose] def pairId (s t : Fin J) (a b : ZMod P) (j : Fin J) : ZMod P :=
  if j = s then a else if j = t then b else 0

/-- Source retention in the full rank environment. -/
@[expose] def X (s : Fin J) (Ls : ℕ) (a : V → ZMod P)
    (σ : Environment P J) (x : V) : Prop :=
  frameRetains P 4 Ls (σ s) (a x)

/-- Terminal retention in the same full rank environment. -/
@[expose] def Y (t : Fin J) (Lt : ℕ) (b : V → ZMod P)
    (σ : Environment P J) (z : V) : Prop :=
  frameRetains P 4 Lt (σ t) (b z)

noncomputable instance (s : Fin J) (L : ℕ) (a : V → ZMod P)
    (σ : Environment P J) (x : V) : Decidable (X s L a σ x) := Classical.propDecidable _
noncomputable instance (s : Fin J) (L : ℕ) (a : V → ZMod P)
    (σ : Environment P J) (x : V) : Decidable (Y s L a σ x) := Classical.propDecidable _

/-- Every frame is retained by the full side-`P` box. -/
theorem full_retains (A : FrameChannel P 4 1) (a : ZMod P) :
    frameRetains P 4 P A a :=
  mem_retentionBox.2 fun _ => ZMod.val_lt _

omit [Fact P.Prime] in
/-- Every coordinate side is bounded by the shared prime. -/
theorem pairSide_le (s t : Fin J) (Ls Lt : ℕ) (hs : Ls ≤ P) (ht : Lt ≤ P) :
    ∀ j, pairSide (P := P) s t Ls Lt j ≤ P := fun j => by
  simp only [pairSide]
  split_ifs <;> first | assumption | exact le_rfl

instance pairSide_neZero (s t : Fin J) (Ls Lt : ℕ) [NeZero Ls] [NeZero Lt] :
    ∀ j, NeZero (pairSide (P := P) s t Ls Lt j) := fun j =>
  ⟨by dsimp [pairSide]; split_ifs <;> exact NeZero.ne _⟩

/-- The public-id full slice for a spectator role is an equality, not a
nonempty witness hiding a frozen coordinate. -/
theorem free_role (s t j : Fin J) (hjs : j ≠ s) (hjt : j ≠ t)
    (Ls Lt : ℕ) (a b : ZMod P) :
    pairSide (P := P) s t Ls Lt j = P ∧ pairId s t a b j = 0 := by
  simp [pairSide, pairId, hjs, hjt]

/-- Semantic extension to the actual real-rate Request interface. Executable clients
supply the natural exponent; this extension is used only in the mathematical model. -/
@[expose] noncomputable def semanticSide (P : ℕ) (b : ℝ) : ℕ :=
  ⌈(P : ℝ) * b ^ ((4 : ℝ)⁻¹)⌉₊

/-- The semantic fourth-root side agrees with natural ceiling division on the rate grid. -/
theorem semanticSide_grid (P k : ℕ) : semanticSide P (rate k) = side P k := by
  rw [semanticSide, side_eq_ceil, rate]
  congr 2
  simpa using Real.pow_rpow_inv_natCast (x := ((2 : ℝ) ^ k)⁻¹) (n := 4) (by positivity) (by decide)

/-- Interpret actual real-rate hierarchy channels on the full rank environment. -/
@[expose] noncomputable def channels (D : ZMod P) (role : Fin J) (b : ℝ)
    (suffix : List (ZMod P)) (σ : Environment P J) (x : ZMod P) : Prop :=
  frameRetains P 4 (semanticSide P b) (σ role) (CopyPadding.identifier D suffix x)

noncomputable instance (D : ZMod P) (role : Fin J) (b : ℝ)
    (suffix : List (ZMod P)) (σ : Environment P J) (x : ZMod P) :
    Decidable (channels D role b suffix σ x) := Classical.propDecidable _

/-- An actual grid channel has the natural exponent retention predicate. -/
theorem grid_retains (D : ZMod P) (role : Fin J) (k : ℕ)
    (suffix : List (ZMod P)) (σ : Environment P J) (x : ZMod P) :
    (gridChannel role k suffix).retains (channels D) σ x ↔
      retains D role k suffix σ x := by
  simp only [gridChannel, CorrectionRowTask.Channel.retains, channels,
    semanticSide_grid, retains]

/-- Every finite grid rate is positive. -/
@[positivity_lemma]
theorem rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

/-- Increasing the exponent narrows the grid rate. -/
theorem rate_antitone : Antitone rate := fun _ _ hab =>
  pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two hab)) 4

/-- Usage minima correspond to maxima of natural exponents. -/
theorem rate_min (k l : ℕ) : min (rate k) (rate l) = rate (max k l) :=
  (rate_antitone.map_max).symm

/-- The fourth-power dyadic grid is the hierarchy source grid with `q = 16`. -/
theorem rate_eq_source_grid (k : ℕ) : rate k = (16 : ℝ)⁻¹ ^ k := by
  rw [rate, inv_pow, ← pow_mul, Nat.mul_comm, pow_mul, inv_pow]
  norm_num

/-- The source grid has exactly the requested adjacent-bin ratio. -/
theorem adjacent_rate_ratio (k : ℕ) : rate k / rate (k + 1) = 16 := by
  rw [rate_eq_source_grid, rate_eq_source_grid, pow_succ]
  field_simp

/-- Each rate is sixteen times the next one. -/
theorem rate_succ (k : ℕ) : rate k = 16 * rate (k + 1) := by
  rw [rate_eq_source_grid, rate_eq_source_grid, pow_succ]
  ring

omit [Fact P.Prime] in
/-- The declared exponent horizon supplies the frame side lower bound. -/
theorem horizon_admissible (H : Horizon P) {k : ℕ} (hk : k ≤ H.maxExponent) :
    1 ≤ (P : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
  rw [← div_eq_mul_inv, one_le_div (by positivity)]
  exact_mod_cast (le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk) H.side_admissible)

/-- On the declared exponent horizon, the frame mass `(side P k / P) ^ 4` is at most `16` times
the grid rate. -/
theorem side_div_pow_four_le (H : Horizon P) {k : ℕ} (hk : k ≤ H.maxExponent) :
    ((side P k : ℝ) / P) ^ 4 ≤ 16 * rate k := by
  have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
  simpa only [← side_eq_ceil, rate, h16] using
    (affineRetains_rates (P := P) (H := 4) (horizon_admissible H hk)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))).2.2.1

/-- Single-frame detector channel laws for any injective identifier map into `ZMod P`,
with constants `(1, 16, 32, 8)` independent of `P` and the stage. -/
theorem frame_retention_of_injective {W : Type*} {ident : W → ZMod P}
    (hident : Function.Injective ident) (H : Horizon P) {k : ℕ} (hk : k ≤ H.maxExponent) :
    RetentionChannels
      (fun A : FrameChannel P 4 1 => fun x => frameRetains P 4 (side P k) A (ident x))
      (fun A : FrameChannel P 4 1 => fun x => frameRetains P 4 (side P k) A (ident x))
      (rate k) (((side P k : ℝ) / P) ^ 4) 1 16 32 8 := by
  have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
  have h32 : (2 : ℝ) ^ (4 + 1) = 32 := by norm_num
  simpa only [← side_eq_ceil, rate, h16, h32] using
    retentionChannels_frameRetains_of_lt hident (H := 4) (r := 1) (by decide) (by decide)
      (horizon_admissible H hk) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

/-- Frame detector constants are exactly `(1, 16, 32, 8)`, independently of `P` and stage. -/
theorem retention {D : ZMod P} (hD : D ≠ 0) (suffix : List (ZMod P))
    (H : Horizon P) {k : ℕ} (hk : k ≤ H.maxExponent) :
    RetentionChannels
      (fun A : FrameChannel P 4 1 => fun x => frameRetains P 4 (side P k) A
        (CopyPadding.identifier D suffix x))
      (fun A : FrameChannel P 4 1 => fun x => frameRetains P 4 (side P k) A
        (CopyPadding.identifier D suffix x))
      (rate k) ((((side P k : ℕ) : ℝ) / P) ^ 4) 1 16 32 8 :=
  frame_retention_of_injective (CopyPadding.identifier_injective hD suffix) H hk

open Classical in
/-- Exact marginal density of one frame. -/
theorem dens_frame {L : ℕ} (hL : L ≤ P) (a : ZMod P) :
    (dens {A : FrameChannel P 4 1 | frameRetains P 4 L A a} : ℝ) = ((L : ℝ) / P) ^ 4 := by
  rw [dens_eval_mem_retentionBox (P := P) (H := 4) (r := 1) (by decide) hL a]
  push_cast; rfl

/-- Exact full-environment marginal density, valid also for unconditioned roles. -/
theorem density (role : Fin J) (L : ℕ) (hL : L ≤ P) (a : ZMod P) :
    (dens {σ : Environment P J | frameRetains P 4 L (σ role) a} : ℝ) = ((L : ℝ) / P) ^ 4 := by
  classical
  rw [dens_filter_pi_eval role (fun A : FrameChannel P 4 1 => frameRetains P 4 L A a),
    dens_frame hL]

open Classical in
/-- The mixed rank / usage pair law of one frame, at any usage side. -/
theorem frame_pair_density (H : Horizon P) {k : ℕ} (hk : k ≤ H.maxExponent) (Lt : ℕ)
    (hLt : Lt ≤ P) {w y : ZMod P} (hwy : w ≠ y) :
    (dens {A : FrameChannel P 4 1 | frameRetains P 4 (side P k) A w ∧ frameRetains P 4 Lt A y} :
      ℝ) ≤ 32 * rate k * dens {A : FrameChannel P 4 1 | frameRetains P 4 Lt A y} := by
  rw [dens_frame hLt]
  refine (dens_eval_mem_and_eval_mem_le (P := P) (H := 4) (r := 1)
    (by decide) (side_le P k) hLt hwy).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h32 : 0 ≤ 32 * rate k * ((Lt : ℝ) / P) ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (side_div_pow_four_le H hk)
      (pow_nonneg (div_nonneg (Nat.cast_nonneg Lt) (Nat.cast_nonneg P)) 4),
    mul_le_mul_of_nonneg_left (one_div_two_le_frameDensity (P := P) (H := 4) (r := 1) (by decide))
      h32]

/-- Concrete mixed rank / usage pair law from frame conditioning, not unrestricted
seed independence. Usage may have any other positive side; only rank's admissible
source-grid exponent contributes `32 * rate k`. -/
theorem mixed_pair_density (role : Fin J) (H : Horizon P) {k : ℕ}
    (hk : k ≤ H.maxExponent) (Lt : ℕ) (hLt : Lt ≤ P) {w y : ZMod P} (hwy : w ≠ y) :
    (dens {σ : Environment P J |
      frameRetains P 4 (side P k) (σ role) w ∧ frameRetains P 4 Lt (σ role) y} : ℝ) ≤
      32 * rate k * dens {σ : Environment P J | frameRetains P 4 Lt (σ role) y} := by
  classical
  rw [dens_filter_pi_eval role (fun A : FrameChannel P 4 1 =>
    frameRetains P 4 (side P k) A w ∧ frameRetains P 4 Lt A y),
    dens_filter_pi_eval role (fun A : FrameChannel P 4 1 => frameRetains P 4 Lt A y)]
  exact frame_pair_density H hk Lt hLt hwy

/-- The mixed rank/usage density bound as a count bound, with injective copy padding. -/
theorem mixed_pair_count (role : Fin J) (H : Horizon P) {k : ℕ}
    (hk : k ≤ H.maxExponent) (Lt : ℕ) (hLt : Lt ≤ P)
    {D : ZMod P} (hD : D ≠ 0) (suffix : List (ZMod P)) {w y : ZMod P} (hwy : w ≠ y) :
    (#{σ : Environment P J |
      frameRetains P 4 Lt (σ role) (CopyPadding.identifier D suffix y) ∧
      frameRetains P 4 (side P k) (σ role) (CopyPadding.identifier D suffix w)} : ℝ) ≤
      32 * rate k * #{σ : Environment P J |
        frameRetains P 4 Lt (σ role) (CopyPadding.identifier D suffix y)} := by
  classical
  exact card_filter_and_le_of_dens_le
    (mixed_pair_density role H hk Lt hLt ((CopyPadding.identifier_injective hD suffix).ne hwy))

/-- Independent role coordinates remain independent for all mixed rates and suffixes. -/
theorem independent (s t : Fin J) (hst : t ≠ s) (Ls Lt : ℕ)
    (a b : ZMod P) :
    dens {σ : Environment P J | frameRetains P 4 Ls (σ s) a ∧
      frameRetains P 4 Lt (σ t) b} =
      dens {A : FrameChannel P 4 1 | frameRetains P 4 Ls A a} *
      dens {A : FrameChannel P 4 1 | frameRetains P 4 Lt A b} := by
  classical
  exact dens_filter_pi_eval_and_pi_eval (Role := Fin J) (A := FrameChannel P 4 1) hst
    (fun A => frameRetains P 4 Ls A a) (fun A => frameRetains P 4 Lt A b)

/-- Copy traversal agrees with the actual radix-copy identifier, including inherited padding. -/
theorem copy_retains (D : ℕ) (ch : Channel P J) (σ : Environment P J)
    (n m l : ℕ) (hD : D = m + 1) (x : Fin (n * (m + 1) ^ l)) (j : Fin (m + 1)) :
    (ch.throughCopy (j : ZMod P)).retains (channels (D : ZMod P)) σ (x : ZMod P) ↔
      ch.retains (channels (D : ZMod P)) σ
        ((((radixCopyEquiv n m l).symm (toLex (x, j))).val : ℕ) : ZMod P) := by
  subst D
  change frameRetains P 4 _ _ _ ↔ frameRetains P 4 _ _ _
  simp [CorrectionRowTask.Channel.throughCopy, CopyPadding.identifier_radixCopy]

/-- A fixed independent role product, reused unchanged at every stage. -/
structure RoleProfile (J : ℕ) where
  /-- Rank coordinate conditioning the source vertex. -/
  source : Fin J
  /-- Independent rank coordinate used at product midpoints. -/
  midpoint : Fin J
  /-- Rank coordinate conditioning the terminal vertex. -/
  terminal : Fin J
  source_midpoint : source ≠ midpoint
  source_terminal : source ≠ terminal
  midpoint_terminal : midpoint ≠ terminal

/-- Three distinct roles for source, midpoint and terminal. -/
@[expose] def threeRoles : RoleProfile 3 := ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- Precisely the role / suffix frame condition needed by a normalized row request. -/
@[expose] def Admissible {k : ℕ} (r : HierarchyTask.Request k (Fin J) (ZMod P)) : Prop :=
  r.source.role ≠ r.terminal.role ∧ r.usage.role = r.terminal.role ∧
    r.usage.suffix = r.terminal.suffix

instance {k : ℕ} (r : HierarchyTask.Request k (Fin J) (ZMod P)) :
    Decidable (Admissible r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

omit [Fact P.Prime] in
/-- Actual residual requests preserve distinct roles, including source release to
midpoint in the right child and the separate negative endpoint correction. -/
theorem raw_admissible {k : ℕ} (R : RoleProfile J) (l bin : ℕ)
    (ks km kt kb : ℕ) (ss sm st : List (ZMod P))
    (r : HierarchyTask.Request k (Fin J) (ZMod P))
    (hr : r ∈ (HierarchyTask.rawRequests l bin .residual
      (gridChannel R.source ks ss) (gridChannel R.midpoint km sm)
      (gridChannel R.terminal kt st) (rate kb)).calls) : Admissible r := by
  simp only [HierarchyTask.rawRequests, HierarchyTask.RawRequests.calls,
    Option.toList_some, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (rfl | rfl | rfl) | rfl <;>
    simp [Admissible, gridChannel,
      R.source_midpoint, R.source_terminal, R.midpoint_terminal]

omit [Fact P.Prime] in
/-- Copy source / terminal symbols prepend to the inherited suffix, on the actual
weight and residual-normalized constructors. -/
theorem copy_admissible {k : ℕ} (R : RoleProfile J) (l bin : ℕ)
    (ks kt kf kb : ℕ) (ss st : List (ZMod P)) (i j : ZMod P)
    (r : HierarchyTask.Request k (Fin J) (ZMod P))
    (hr : r ∈ HierarchyTask.routedCopyRequests l bin
      (gridChannel R.source ks ss) (gridChannel R.terminal kt st) (rate kf) (rate kb) i j) :
    Admissible r ∧ r.source.suffix = i :: ss ∧ r.terminal.suffix = j :: st := by
  simp only [HierarchyTask.routedCopyRequests, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact ⟨⟨R.source_terminal, rfl, rfl⟩, rfl, rfl⟩

omit [Fact P.Prime] in
/-- Every actual residual request stays on the natural-exponent grid (the usage min is a max
of exponents, and no other role is allocated), and raw call construction preserves a supplied
finite exponent horizon. This is local call closure, not closure of every estimator guard /
enumeration query. -/
theorem raw_grid_bounded {k : ℕ} (R : RoleProfile J) (l bin K ks km kt kb : ℕ)
    (hs : ks ≤ K) (hm : km ≤ K) (ht : kt ≤ K) (hb : kb ≤ K)
    (ss sm st : List (ZMod P)) (r : HierarchyTask.Request k (Fin J) (ZMod P))
    (hr : r ∈ (HierarchyTask.rawRequests l bin .residual
      (gridChannel R.source ks ss) (gridChannel R.midpoint km sm)
      (gridChannel R.terminal kt st) (rate kb)).calls) :
    ∃ es et eu, es ≤ K ∧ et ≤ K ∧ eu ≤ K ∧ r.source.rate = rate es ∧
      r.terminal.rate = rate et ∧ r.usage.rate = rate eu := by
  simp only [HierarchyTask.rawRequests, HierarchyTask.RawRequests.calls,
    Option.toList_some, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (rfl | rfl | rfl) | rfl
  · exact ⟨ks, kb, max kt kb, hs, hb, max_le ht hb, rfl, rfl, rate_min kt kb⟩
  · exact ⟨ks, km, km, hs, hm, hm, rfl, rfl, rfl⟩
  · exact ⟨km, kb, max kt kb, hm, hb, max_le ht hb, rfl, rfl, rate_min kt kb⟩
  · exact ⟨ks, km, max kt km, hs, hm, max_le ht hm, rfl, rfl, rate_min kt km⟩

/-- Remove copy padding from a retention test by permuting the frame seed. -/
theorem frameRetains_identifier {H r : ℕ} {D : ZMod P} (hD : D ≠ 0) (L : ℕ)
    (suffix : List (ZMod P)) (A : FrameChannel P H r) (v : ZMod P) :
    frameRetains P H L A (CopyPadding.identifier D suffix v) ↔
      frameRetains P H L (FrameChannel.affineSubstEquiv (CopyPadding.identifier D suffix 0)
        (pow_ne_zero suffix.length hD) A) v := by
  unfold frameRetains
  rw [FrameChannel.affineSubstEquiv_apply, FrameChannel.eval_affineSubst,
    ← CopyPadding.identifier_affine D suffix v]

/-- Local channel predicate for the existing source / terminal product normalization. -/
@[expose] noncomputable def coordinate (D : ZMod P) (ch : Channel P J)
    (A : FrameChannel P 4 1) (v : ZMod P) : Prop :=
  frameRetains P 4 (semanticSide P ch.rate) A (CopyPadding.identifier D ch.suffix v)

noncomputable instance (D : ZMod P) (ch : Channel P J)
    (A : FrameChannel P 4 1) (v : ZMod P) : Decidable (coordinate D ch A v) :=
  Classical.propDecidable _

/-- For `N ≤ H.maxIdentifier + 1`, `D ≠ 0` and one fixed suffix, padding in `ZMod P` is injective
on the naturals below `N`: these unpadded naturals are below `P`, so their casts are distinct, and
`CopyPadding.identifier_injective` applies. That a padded natural stays below `P` is the separate
`padNat_lt_prime`, under its own bound on the padded range. -/
theorem bounded_identifier_injective (H : Horizon P) {N : ℕ} (hN : N ≤ H.maxIdentifier + 1)
    {D : ZMod P} (hD : D ≠ 0) (suffix : List (ZMod P)) :
    Function.Injective (fun x : Fin N => CopyPadding.identifier D suffix (x : ZMod P)) := by
  refine (CopyPadding.identifier_injective hD suffix).comp fun x y h => Fin.ext ?_
  have := H.identifier_admissible
  simpa only [ZMod.val_natCast_of_lt (by omega : x.val < P),
    ZMod.val_natCast_of_lt (by omega : y.val < P)] using congrArg ZMod.val h

/-- Natural radix padding before any field reduction. -/
@[expose] def padNat (D : ℕ) (suffix : List ℕ) (x : ℕ) : ℕ :=
  suffix.foldl (fun x j => D * x + j) x

/-- Natural copy padding commutes with reduction to the supplied field. -/
theorem padNat_cast (D x : ℕ) (suffix : List ℕ) :
    (padNat D suffix x : ZMod P) =
      CopyPadding.identifier (D : ZMod P) (suffix.map fun j => (j : ZMod P)) (x : ZMod P) := by
  induction suffix generalizing x with
  | nil => rfl
  | cons j suffix ih =>
    change (padNat D suffix (D * x + j) : ZMod P) =
      CopyPadding.identifier (D : ZMod P) (suffix.map fun j => (j : ZMod P))
        ((D : ZMod P) * (x : ZMod P) + (j : ZMod P))
    simpa only [Nat.cast_add, Nat.cast_mul] using ih (D * x + j)

/-- A bounded suffix preserves the natural radix domain bound. -/
theorem padNat_bound {D n x : ℕ} (hx : x < n) (suffix : List ℕ)
    (hd : ∀ j ∈ suffix, j < D) : padNat D suffix x < n * D ^ suffix.length := by
  induction suffix generalizing n x with
  | nil => simpa [padNat] using hx
  | cons j suffix ih =>
    have hstart : D * x + j < n * D := by nlinarith [hd j List.mem_cons_self]
    simpa only [padNat, List.foldl_cons, List.length_cons, pow_succ,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      ih hstart fun _ hj => hd _ (List.mem_cons_of_mem _ hj)

omit [Fact P.Prime] in
/-- Finite-horizon no-wrap condition charges both stage growth and copy suffix
length before the prime is supplied. It says nothing about unbounded stages. -/
theorem padNat_lt_prime (H : Horizon P) {D n x : ℕ} (hx : x < n) (suffix : List ℕ)
    (hd : ∀ j ∈ suffix, j < D) (hb : n * D ^ suffix.length ≤ H.maxIdentifier + 1) :
    padNat D suffix x < P :=
  (padNat_bound hx suffix hd).trans_le (hb.trans H.identifier_admissible)

/-- The hierarchy detector interface lifted to fixed independent role coordinates.
Both padded identifier maps may differ, but must be injective on this stage. -/
theorem retention_environment_ident {V : Type*} (s t : Fin J)
    (is it : V → ZMod P) (his : Function.Injective is) (hit : Function.Injective it)
    (H : Horizon P) {k : ℕ} (hk : k ≤ H.maxExponent) :
    RetentionChannels
      (fun (σ : Environment P J) v => frameRetains P 4 (side P k) (σ s) (is v))
      (fun (σ : Environment P J) v => frameRetains P 4 (side P k) (σ t) (it v))
      (rate k) (((side P k : ℝ) / P) ^ 4) 1 16 32 8 := by
  have hs := frame_retention_of_injective his H hk
  have ht := frame_retention_of_injective hit H hk
  exact RetentionChannels.pi_eval
    ⟨hs.dens_X, ht.dens_Y, hs.lower, hs.upper, ht.pair, hs.tail⟩ s t

/-- Exact density of any actual channel whose real rate has a natural grid
certificate; no density oracle remains in importance weights. -/
theorem channel_density (D : ZMod P) (ch : Channel P J) (k : ℕ)
    (hk : ch.rate = rate k) (v : ZMod P) :
    (dens {σ : Environment P J | ch.retains (channels D) σ v} : ℝ) =
      ((side P k : ℝ) / P) ^ 4 := by
  classical
  simp only [CorrectionRowTask.Channel.retains, channels, hk, semanticSide_grid]
  exact density ch.role _ (side_le P k) _

/-- Actual importance ratios are ratios of the two exact frame densities. -/
theorem usageRatio_grid {k : ℕ} (D : ZMod P) (endpoint : Channel P J)
    (r : HierarchyTask.Request k (Fin J) (ZMod P)) (ke ku : ℕ)
    (he : endpoint.rate = rate ke) (hu : r.usage.rate = rate ku) (y : ZMod P) :
    HierarchyTask.usageRatio (channels D) endpoint r y =
      ((side P ke : ℝ) / P) ^ 4 / ((side P ku : ℝ) / P) ^ 4 := by
  rw [HierarchyTask.usageRatio, channel_density D endpoint ke he,
    channel_density D r.usage ku hu]

/-- Joint padding invariance includes every independent role, at the same `P`. -/
theorem padding_law {D : ZMod P} (hD : D ≠ 0) (suffix : List (ZMod P))
    (E : (Fin J → ZMod P → Fin 4 → ZMod P) → Prop) [DecidablePred E] :
    dens {σ : Environment P J | E (fun c x => (σ c).eval (CopyPadding.identifier D suffix x))} =
      dens {σ : Environment P J | E (fun c => (σ c).eval)} := by
  rw [← dens_pi_eval_comp_affine (H := 4) (r := 1) (pow_ne_zero suffix.length hD)
    (CopyPadding.identifier D suffix 0) E]
  exact congrArg dens <| filter_congr fun σ _ => iff_of_eq <| congrArg E <|
    funext₂ fun c x => congrArg (σ c).eval (CopyPadding.identifier_affine D suffix x)

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
