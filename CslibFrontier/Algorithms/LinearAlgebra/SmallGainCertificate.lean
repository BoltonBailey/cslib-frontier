/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
public import CslibFrontier.Foundations.Analysis.ODE.Feedback

/-!
# Kernel-checked small-gain certificates on frequency bands

The small-gain theorem `LTISystem.feedback_isHurwitz_of_norm_loop_le` needs a bound
`|σ H₂(iω) H₁(iω)| ≤ ρ < 1` for every real `ω`. For rational SISO models this module certifies
such a bound band by band with the gain checks of
`CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate`.

A list of bands with lower edges `lo₀ = 0, lo₁, …, lo_k` stands for `[lo₀, lo₁], [lo₁, lo₂], …,
[lo_k, ∞)` in `|ω|` (`Cslib.LinearAlgebra.coverBands`); every real `ω` lies in one of them
(`Cslib.LinearAlgebra.exists_mem_coverBands`). The edges need not be increasing: a band whose
upper edge lies below its lower edge is empty, and the covering argument does not need it.

* **Loop gain** (`Cslib.LinearAlgebra.loopGainCheck`). Each band carries upper bounds `g₁`, `g₂` on
  `|H₁|²` and `|H₂|²`, checked by `RatLTI.gainLe` on that band, and `σ² g₁ g₂ < 1`. Since the two
  bounds hold on the same band, their product bounds the loop gain there; the peaks of `|H₁|` and
  `|H₂|` may lie in different bands, so the check can succeed where the product of the two peak
  gains exceeds `1`.
* **Gain below one** (`Cslib.LinearAlgebra.gainBelowOneCheck`). Each band carries a bound `g < 1`
  on `|H|²`; this certifies `|H(iω)| ≤ ρ < 1` for all `ω`, the hypothesis of the robust-stability
  form `LTISystem.feedback_isHurwitz_of_norm_le`.

Both checks are Boolean functions closed by `decide +kernel`. They concern the transfer functions
only: the Hurwitz property of the two state matrices is a separate certificate (for instance
`Cslib.LinearAlgebra.LyapunovCert.isExponentiallyStable_of_check`), as is well-posedness.

## Main definitions

* `Cslib.LinearAlgebra.coverBands`
* `Cslib.LinearAlgebra.LoopBand`, `Cslib.LinearAlgebra.loopGainCheck`
* `Cslib.LinearAlgebra.GainBand`, `Cslib.LinearAlgebra.gainBelowOneCheck`

## Main results

* `Cslib.LinearAlgebra.exists_mem_coverBands`: the bands cover the frequency axis.
* `Cslib.LinearAlgebra.RatLTI.feedback_isHurwitz_of_loopGainCheck`: an accepted loop-gain
  certificate and Hurwitz state matrices give an internally stable loop.
* `Cslib.LinearAlgebra.RatLTI.feedback_isHurwitz_of_gainBelowOneCheck`: an accepted certificate
  `|H₁| < 1` gives an internally stable loop with every stable `S₂` of gain at most `1`, for
  `|σ| ≤ 1`.
-/

public section

open Complex

namespace Cslib.LinearAlgebra

/-! ### Covering the frequency axis -/

section Cover

variable {α : Type*} (lo : α → ℚ)

/-- The bands of a list of band records with lower edges `lo a₀, …, lo a_k`:
`[lo a₀, lo a₁], …, [lo a_{k-1}, lo a_k], [lo a_k, ∞)` in `|ω|`, each paired with its record. -/
@[expose] def coverBands : List α → List (FreqBand × α)
  | [] => []
  | [a] => [(⟨lo a, none⟩, a)]
  | a :: b :: rest => (⟨lo a, some (lo b)⟩, a) :: coverBands (b :: rest)

variable {lo}

private theorem exists_mem_coverBands_aux (ω : ℝ) :
    ∀ (a : α) (l : List α), (lo a : ℝ) ≤ |ω| → ∃ x ∈ coverBands lo (a :: l), x.1.Mem ω
  | a, [], h => ⟨(⟨lo a, none⟩, a), by simp [coverBands], h, by simp⟩
  | a, b :: rest, h => by
    by_cases hb : |ω| ≤ (lo b : ℝ)
    · exact ⟨(⟨lo a, some (lo b)⟩, a), by simp [coverBands], h, by simpa using hb⟩
    · obtain ⟨x, hx, hxω⟩ := exists_mem_coverBands_aux ω b rest (le_of_lt (not_le.1 hb))
      exact ⟨x, by simp only [coverBands]; exact List.mem_cons_of_mem _ hx, hxω⟩

/-- **The bands cover the frequency axis.** If the first lower edge is `0`, every real `ω` lies
in one of the bands. -/
theorem exists_mem_coverBands {l : List α} (h : (l.head?.map lo) = some 0) (ω : ℝ) :
    ∃ x ∈ coverBands lo l, x.1.Mem ω := by
  obtain _ | ⟨a, l⟩ := l
  · simp at h
  · simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h
    exact exists_mem_coverBands_aux ω a l (by rw [h]; simp)

end Cover

/-- A finite family of reals each below `1` has a common bound below `1`. -/
private theorem exists_lt_one_forall_le {β : Type*} (f : β → ℝ) :
    ∀ l : List β, (∀ b ∈ l, f b < 1) → ∃ r < 1, ∀ b ∈ l, f b ≤ r
  | [], _ => ⟨0, one_pos, by simp⟩
  | b :: l, h => by
    obtain ⟨r, hr, hl⟩ := exists_lt_one_forall_le f l fun c hc => h c (List.mem_cons_of_mem _ hc)
    refine ⟨max (f b) r, max_lt (h b (by simp)) hr, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact le_max_left _ _
    · exact (hl c hc).trans (le_max_right _ _)

/-- `√r < 1` for every real `r < 1`. -/
private theorem sqrt_lt_one {r : ℝ} (h : r < 1) : Real.sqrt r < 1 :=
  (Real.sqrt_lt' one_pos).2 (by simpa using h)

/-! ### Banded certificates -/

/-- One band of a loop-gain certificate: it starts at `|ω| = lo`, ends where the next band of
the list starts (or extends to `∞`), and carries upper bounds `gain₁Sq` on `|H₁|²` and `gain₂Sq`
on `|H₂|²`. -/
structure LoopBand where
  /-- The lower edge of the band. -/
  lo : ℚ
  /-- The upper bound on `|H₁ (i ω)|²` on the band. -/
  gain₁Sq : ℚ
  /-- The upper bound on `|H₂ (i ω)|²` on the band. -/
  gain₂Sq : ℚ

/-- **The banded loop-gain check** for the SISO loop of `G₁` and `G₂` with sign `σ`: the first
band starts at `0`, and on each band of `coverBands LoopBand.lo bands` both gain bounds are
accepted by `RatLTI.gainLe` and `σ² g₁ g₂ < 1`. -/
@[expose] def loopGainCheck {n₁ n₂ : ℕ} (G₁ : RatLTI n₁ 1 1) (G₂ : RatLTI n₂ 1 1) (σ : ℚ)
    (bands : List LoopBand) : Bool :=
  decide (bands.head?.map LoopBand.lo = some 0) &&
    (coverBands LoopBand.lo bands).all fun ⟨B, b⟩ =>
      G₁.gainLe 0 0 B b.gain₁Sq && G₂.gainLe 0 0 B b.gain₂Sq &&
        decide (σ * σ * (b.gain₁Sq * b.gain₂Sq) < 1)

/-- One band of a certificate `|H| < 1`: it starts at `|ω| = lo`, ends where the next band
starts (or extends to `∞`), and carries an upper bound `gainSq` on `|H|²`. -/
structure GainBand where
  /-- The lower edge of the band. -/
  lo : ℚ
  /-- The upper bound on `|H (i ω)|²` on the band. -/
  gainSq : ℚ

/-- **The banded check `|H| < 1`**: the first band starts at `0`, and on each band the bound is
accepted by `RatLTI.gainLe` and is below `1`. -/
@[expose] def gainBelowOneCheck {n : ℕ} (G : RatLTI n 1 1) (bands : List GainBand) : Bool :=
  decide (bands.head?.map GainBand.lo = some 0) &&
    (coverBands GainBand.lo bands).all fun ⟨B, b⟩ =>
      G.gainLe 0 0 B b.gainSq && decide (b.gainSq < 1)

namespace RatLTI

variable {n n₁ n₂ : ℕ}

/-- **Soundness of the loop-gain check**: there is `ρ < 1` with `|σ H₂(iω) H₁(iω)| ≤ ρ` for
every real `ω`. -/
theorem norm_loop_le_of_loopGainCheck {G₁ : RatLTI n₁ 1 1} {G₂ : RatLTI n₂ 1 1} {σ : ℚ}
    {bands : List LoopBand} (h : loopGainCheck G₁ G₂ σ bands = true) :
    ∃ ρ < 1, ∀ ω : ℝ, ‖((σ : ℝ) : ℂ) * (G₂.toSystem.transferFunction (ω * I) 0 0 *
      G₁.toSystem.transferFunction (ω * I) 0 0)‖ ≤ ρ := by
  simp only [loopGainCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h0, hb⟩ := h
  obtain ⟨r, hr, hle⟩ := exists_lt_one_forall_le
    (fun x : FreqBand × LoopBand => ((σ * σ * (x.2.gain₁Sq * x.2.gain₂Sq) : ℚ) : ℝ))
    (coverBands LoopBand.lo bands) fun x hx => by
      have := (hb x hx).2
      exact_mod_cast this
  refine ⟨Real.sqrt r, sqrt_lt_one hr, fun ω => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨⟨B, b⟩, hx, hω⟩ := exists_mem_coverBands h0 ω
  obtain ⟨⟨h₁, h₂⟩, -⟩ := hb _ hx
  have e₁ := G₁.sq_norm_le_of_gainLe h₁ hω
  have e₂ := G₂.sq_norm_le_of_gainLe h₂ hω
  refine le_trans ?_ (hle _ hx)
  rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc (σ : ℝ) ^ 2 * (‖G₂.toSystem.transferFunction (ω * I) 0 0‖ ^ 2 *
        ‖G₁.toSystem.transferFunction (ω * I) 0 0‖ ^ 2) ≤
        (σ : ℝ) ^ 2 * ((b.gain₂Sq : ℝ) * b.gain₁Sq) := by
        gcongr
        exact (sq_nonneg _).trans e₂
    _ = ((σ * σ * (b.gain₁Sq * b.gain₂Sq) : ℚ) : ℝ) := by push_cast; ring

/-- **Soundness of the check `|H| < 1`**: there is `ρ < 1` with `|H(iω)| ≤ ρ` for every real
`ω`. -/
theorem norm_le_of_gainBelowOneCheck {G : RatLTI n 1 1} {bands : List GainBand}
    (h : gainBelowOneCheck G bands = true) :
    ∃ ρ < 1, ∀ ω : ℝ, ‖G.toSystem.transferFunction (ω * I) 0 0‖ ≤ ρ := by
  simp only [gainBelowOneCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h0, hb⟩ := h
  obtain ⟨r, hr, hle⟩ := exists_lt_one_forall_le
    (fun x : FreqBand × GainBand => ((x.2.gainSq : ℚ) : ℝ))
    (coverBands GainBand.lo bands) fun x hx => by exact_mod_cast (hb x hx).2
  refine ⟨Real.sqrt r, sqrt_lt_one hr, fun ω => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨⟨B, b⟩, hx, hω⟩ := exists_mem_coverBands h0 ω
  exact (G.sq_norm_le_of_gainLe (hb _ hx).1 hω).trans (hle _ hx)

/-- **Banded small gain.** If the state matrices of the SISO models `G₁` and `G₂` are Hurwitz,
the loop with sign (or gain) `σ` is well-posed, and the banded loop-gain check accepts, then the
closed loop is internally stable: its state matrix is Hurwitz. -/
theorem feedback_isHurwitz_of_loopGainCheck {G₁ : RatLTI n₁ 1 1} {G₂ : RatLTI n₂ 1 1}
    {σ : ℚ} {bands : List LoopBand} (hw : G₁.toSystem.WellPosed G₂.toSystem σ)
    (h₁ : G₁.toSystem.A.IsHurwitz) (h₂ : G₂.toSystem.A.IsHurwitz)
    (h : loopGainCheck G₁ G₂ σ bands = true) :
    (G₁.toSystem.feedback G₂.toSystem σ hw).A.IsHurwitz := by
  obtain ⟨ρ, hρ, hL⟩ := norm_loop_le_of_loopGainCheck h
  exact LTISystem.feedback_isHurwitz_of_norm_loop_le hw h₁ h₂ hρ hL

/-- **Banded small gain against a unit-bounded block.** If the state matrix of the SISO model
`G` is Hurwitz and the check `|H| < 1` accepts, then for every SISO system `Δ` with a Hurwitz
state matrix and `|Δ(iω)| ≤ 1` for all `ω`, every well-posed feedback loop of `G` and `Δ` with
`|σ| ≤ 1` is internally stable: the supplied realization has a Hurwitz state matrix. With `G` a
model of `-W₂ T` this is the small-gain step of the sufficiency proof of the robust-stability
test for multiplicative uncertainty; relating the realization to the perturbed plant–controller
loop is client work (see `LTISystem.feedback_isHurwitz_of_norm_le`). -/
theorem feedback_isHurwitz_of_gainBelowOneCheck {G : RatLTI n 1 1} {bands : List GainBand}
    {k : Type*} [Fintype k] [DecidableEq k] {Δ : LTISystem k (Fin 1) (Fin 1)} {σ : ℝ}
    (hw : G.toSystem.WellPosed Δ σ) (hG : G.toSystem.A.IsHurwitz) (hΔ : Δ.A.IsHurwitz)
    (hσ : |σ| ≤ 1) (hΔ1 : ∀ ω : ℝ, ‖Δ.transferFunction (ω * I) 0 0‖ ≤ 1)
    (h : gainBelowOneCheck G bands = true) :
    (G.toSystem.feedback Δ σ hw).A.IsHurwitz := by
  obtain ⟨ρ, hρ, hG1⟩ := norm_le_of_gainBelowOneCheck h
  exact LTISystem.feedback_isHurwitz_of_norm_le hw hG hΔ hσ hρ hG1 hΔ1

end RatLTI

end Cslib.LinearAlgebra
