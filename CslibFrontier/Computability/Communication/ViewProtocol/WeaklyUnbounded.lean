/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.ViewProtocol
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weakly-unbounded-error view-indexed communication complexity (`PP^{cc}`)

For any view-indexed communication model (`ViewProtocol` with observation map
`view : ∀ i : ι, Ω → V i`), this module defines the canonical continuous weakly-unbounded-error
(`PP`) public-coin communication complexity `ViewProtocol.PublicCoin.ppComplexity` (and its
total-function shorthand `ViewProtocol.PublicCoin.ppComplexityFun`) valued in `ℝ≥0∞`
[BabaiFranklSimon1986], [BuhrmanVereshchaginDeWolf2007]:

`PP(view, R, A) = ⨅ { c + log₂ (1 / (2 γ)) }`

over all `c : ℕ`, `γ ∈ (0, 1 / 2]`, and public-coin protocols `μ` of depth at most `c` solving `R`
on `A` with worst-case error at most `1 / 2 - γ` (returning `⊤` when no such protocol exists).

With this continuous cost formula, a zero-error (`γ = 1 / 2`) deterministic protocol of depth `c`
contributes `c + log₂ 1 = c` (rather than `c + 1`), so `PP(view, R, A) ≤ D(view, R, A)`
(`ppComplexity_le_protocol`) and every constant function has cost `0` (`ppComplexityFun_const`).
Both two-party `Communication.PublicCoin.ppComplexityFun` (at `twoPartyView`) and multiparty
number-on-forehead `NOF.PublicCoin.ppComplexityFun` (at `NOF.view`) specialize this single
definition.

## Main definitions

* `Cslib.Communication.ViewProtocol.PublicCoin.ppComplexity`: weakly-unbounded-error (`PP`)
  public-coin communication complexity of a Boolean relation on a promise set under `view`.
* `Cslib.Communication.ViewProtocol.PublicCoin.ppComplexityFun`: weakly-unbounded-error (`PP`)
  public-coin communication complexity of a total Boolean function under `view`.

## Main results

* `Cslib.Communication.ViewProtocol.PublicCoin.ppComplexity_eq_iInf_ecomplexity`: equivalence
  between protocol-quantified and `ecomplexity`-quantified infima.
* `Cslib.Communication.ViewProtocol.PublicCoin.ppComplexity_le_protocol`,
  `Cslib.Communication.ViewProtocol.PublicCoin.ppComplexityFun_le_depth`,
  `Cslib.Communication.ViewProtocol.PublicCoin.ppComplexityFun_const`: exact zero-error
  deterministic upper bounds (`c`, not `c + 1`).
* `Cslib.Communication.ViewProtocol.PublicCoin.ppComplexity_reindex_le`,
  `Cslib.Communication.ViewProtocol.PublicCoin.ppComplexityFun_equiv`,
  `Cslib.Communication.ViewProtocol.PublicCoin.ppComplexityFun_not`: view-map pullback
  monotonicity, view-system equivalence invariance, and Boolean negation invariance.

## References

* [L. Babai, P. Frankl, J. Simon, *Complexity classes in communication complexity
  theory*][BabaiFranklSimon1986]
* [H. Buhrman, N. Vereshchagin, R. de Wolf, *On computation and communication with small
  bias*][BuhrmanVereshchaginDeWolf2007]
-/

public section

namespace Cslib.Communication.ViewProtocol.PublicCoin

open Probability
open scoped ENNReal

universe u u' v v' r r'

variable {ι : Type u} {V : ι → Type v} {Ω : Type r}

/-- For advantage `γ ∈ (0, 1 / 2]`, the logarithmic advantage penalty `log₂ (1 / (2 γ))` is
nonnegative. -/
theorem logb_inv_two_mul_nonneg {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    0 ≤ Real.logb 2 (1 / (2 * γ)) :=
  Real.logb_nonneg one_lt_two (by rw [one_le_div (by positivity)]; linarith)

/-- **Weakly-unbounded-error (`PP`) view-indexed public-coin communication complexity** of a
Boolean relation `R` on promise set `A` under observation map `view`, valued in `ℝ≥0∞`
[BabaiFranklSimon1986], [BuhrmanVereshchaginDeWolf2007]:
`PP(view, R, A) = ⨅ { c + log₂ (1 / (2 γ)) }` over public-coin protocols of depth at most `c`
solving `R` on `A` with worst-case error at most `1 / 2 - γ` (`0 < γ ≤ 1 / 2`), returning `⊤`
when no such protocol exists.

A zero-error (`γ = 1 / 2`) deterministic protocol of depth `c` contributes `c + log₂ 1 = c`. -/
@[expose] noncomputable def ppComplexity (view : ∀ i : ι, Ω → V i) (R : Ω → Bool → Prop)
    (A : Set Ω) : ℝ≥0∞ :=
  ⨅ (c : ℕ) (γ : ℝ) (μ : PublicCoin V Bool)
    (_ : 0 < γ) (_ : γ ≤ 1 / 2) (_ : μ.depth ≤ c) (_ : μ.Solves view (1 / 2 - γ) R A),
    ENNReal.ofReal ((c : ℝ) + Real.logb 2 (1 / (2 * γ)))

/-- Weakly-unbounded-error (`PP`) view-indexed public-coin communication complexity of a total
Boolean function `f : Ω → Bool` under observation map `view`, valued in `ℝ≥0∞`. -/
noncomputable abbrev ppComplexityFun (view : ∀ i : ι, Ω → V i) (f : Ω → Bool) : ℝ≥0∞ :=
  ppComplexity view (fun ω b => f ω = b) Set.univ

variable {view : ∀ i : ι, Ω → V i} {R : Ω → Bool → Prop} {A A' : Set Ω} {f : Ω → Bool}

/-- Upper bound on `ppComplexity` from any valid public-coin protocol. -/
theorem ppComplexity_le {c : ℕ} {γ : ℝ} {μ : PublicCoin V Bool} (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (hc : μ.depth ≤ c) (hμ : μ.Solves view (1 / 2 - γ) R A) :
    ppComplexity view R A ≤ ENNReal.ofReal ((c : ℝ) + Real.logb 2 (1 / (2 * γ))) :=
  iInf_le_of_le c <| iInf_le_of_le γ <| iInf_le_of_le μ <|
    iInf_le_of_le hγ <| iInf_le_of_le hγ1 <| iInf_le_of_le hc <| iInf_le _ hμ

/-- Upper bound on `ppComplexity` from a bounded-error complexity bound `ecomplexity ≤ c`. -/
theorem ppComplexity_le_of_ecomplexity_le {c : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (hc : ecomplexity view (1 / 2 - γ) R A ≤ c) :
    ppComplexity view R A ≤ ENNReal.ofReal ((c : ℝ) + Real.logb 2 (1 / (2 * γ))) := by
  obtain ⟨μ, hμ, hd⟩ := ecomplexity_le_iff.mp hc
  exact ppComplexity_le hγ hγ1 hd hμ

theorem le_ppComplexity_iff {k : ℝ≥0∞} :
    k ≤ ppComplexity view R A ↔
      ∀ (c : ℕ) (γ : ℝ) (μ : PublicCoin V Bool),
        0 < γ → γ ≤ 1 / 2 → μ.depth ≤ c → μ.Solves view (1 / 2 - γ) R A →
          k ≤ ENNReal.ofReal ((c : ℝ) + Real.logb 2 (1 / (2 * γ))) := by
  simp only [ppComplexity, le_iInf_iff]

theorem ppComplexity_lt_iff {k : ℝ≥0∞} :
    ppComplexity view R A < k ↔
      ∃ (c : ℕ) (γ : ℝ) (μ : PublicCoin V Bool),
        0 < γ ∧ γ ≤ 1 / 2 ∧ μ.depth ≤ c ∧ μ.Solves view (1 / 2 - γ) R A ∧
          ENNReal.ofReal ((c : ℝ) + Real.logb 2 (1 / (2 * γ))) < k := by
  simp only [ppComplexity, iInf_lt_iff, exists_prop]

/-- Equivalence between protocol-quantified `ppComplexity` and the infimum over bounded-error
public-coin complexity bounds `ecomplexity view (1 / 2 - γ) R A ≤ c`. -/
theorem ppComplexity_eq_iInf_ecomplexity :
    ppComplexity view R A =
      ⨅ (c : ℕ) (γ : ℝ) (_ : 0 < γ) (_ : γ ≤ 1 / 2) (_ : ecomplexity view (1 / 2 - γ) R A ≤ c),
        ENNReal.ofReal ((c : ℝ) + Real.logb 2 (1 / (2 * γ))) := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun _ => le_iInf fun _ => le_iInf fun hγ => le_iInf fun hγ1 =>
      le_iInf fun hc => ppComplexity_le_of_ecomplexity_le hγ hγ1 hc
  · rw [le_ppComplexity_iff]
    intro c γ μ hγ hγ1 hc hμ
    exact iInf_le_of_le c <| iInf_le_of_le γ <| iInf_le_of_le hγ <| iInf_le_of_le hγ1 <|
      iInf_le _ (ecomplexity_le_iff.mpr ⟨μ, hμ, hc⟩)

/-- If no public-coin protocol solves `R` on `A` with positive advantage `γ ∈ (0, 1 / 2]`, then
`ppComplexity view R A = ⊤`. -/
theorem ppComplexity_eq_top_of_not_solvable
    (h : ∀ (c : ℕ) (γ : ℝ) (μ : PublicCoin V Bool),
      0 < γ → γ ≤ 1 / 2 → μ.depth ≤ c → ¬ μ.Solves view (1 / 2 - γ) R A) :
    ppComplexity view R A = ⊤ :=
  eq_top_iff.mpr <| le_ppComplexity_iff.mpr fun c γ μ hγ hγ1 hc hμ =>
    (h c γ μ hγ hγ1 hc hμ).elim

theorem ppComplexity_mono (hA : A' ⊆ A) : ppComplexity view R A' ≤ ppComplexity view R A :=
  le_ppComplexity_iff.mpr fun _ _ _ hγ hγ1 hc hμ =>
    ppComplexity_le hγ hγ1 hc (hμ.mono le_rfl hA)

/-- A zero-error deterministic protocol of depth `d` witnesses `ppComplexity ≤ d` (paying `d`, not
`d + 1`). -/
theorem ppComplexity_le_depth {p : ViewProtocol V Bool} (hp : p.Solves view R A) :
    ppComplexity view R A ≤ p.depth := by
  have hsol : PublicCoin.Solves view (PMF.pure p) (1 / 2 - 1 / 2) R A := by
    rw [sub_self]
    exact solves_pure hp le_rfl
  refine (ppComplexity_le (c := p.depth) (γ := 1 / 2) (μ := PMF.pure p)
    (by norm_num) le_rfl (by simp) hsol).trans_eq ?_
  have hlog : Real.logb 2 (1 / (2 * (1 / 2 : ℝ))) = 0 := by norm_num
  rw [hlog, add_zero, ENNReal.ofReal_natCast]

/-- Weakly-unbounded-error communication complexity is at most deterministic communication
complexity (`γ = 1 / 2` contributes `log₂ 1 = 0`). -/
theorem ppComplexity_le_protocol :
    ppComplexity view R A ≤ (ViewProtocol.ecomplexity view R A).toENNReal := by
  cases h : ViewProtocol.ecomplexity view R A with
  | top => simp
  | coe c =>
    rw [ENat.toENNReal_coe]
    obtain ⟨p, hp, hdepth⟩ := ViewProtocol.ecomplexity_le_iff.mp h.le
    exact (ppComplexity_le_depth hp).trans (Nat.cast_le.mpr hdepth)

/-- A deterministic protocol computing `f` with depth `d` witnesses `ppComplexityFun view f ≤ d`. -/
theorem ppComplexityFun_le_depth {p : ViewProtocol V Bool} (hp : p.run view = f) :
    ppComplexityFun view f ≤ p.depth :=
  ppComplexity_le_depth fun ω _ => (congrFun hp ω).symm

/-- Every constant Boolean function has zero weakly-unbounded-error complexity. -/
theorem ppComplexityFun_const (view : ∀ i : ι, Ω → V i) (b : Bool) :
    ppComplexityFun view (fun _ => b) = 0 :=
  le_antisymm
    (by
      have h : (output b : ViewProtocol V Bool).run view = fun _ => b := funext fun _ => rfl
      simpa using ppComplexityFun_le_depth h)
    bot_le

/-- Pulling a relation back along a commuting view-system map `(e, g, h)` does not increase
weakly-unbounded-error public-coin communication complexity. -/
theorem ppComplexity_reindex_le {ι' : Type u'} {V' : ι' → Type v'} {Ω' : Type r'}
    {view' : ∀ i', Ω' → V' i'} (e : ι → ι') (g : ∀ i, V' (e i) → V i) (h : Ω' → Ω)
    (hcomm : ∀ i ω', g i (view' (e i) ω') = view i (h ω'))
    {A' : Set Ω'} (hA : Set.MapsTo h A' A) :
    ppComplexity view' (fun ω' b => R (h ω') b) A' ≤ ppComplexity view R A := by
  rw [ppComplexity_eq_iInf_ecomplexity, ppComplexity_eq_iInf_ecomplexity]
  refine le_iInf fun c => le_iInf fun γ => le_iInf fun hγ => le_iInf fun hγ1 => le_iInf fun hc => ?_
  have hle := (ecomplexity_reindex_le e g h hcomm hA).trans hc
  exact iInf_le_of_le c <| iInf_le_of_le γ <| iInf_le_of_le hγ <| iInf_le_of_le hγ1 <| iInf_le _ hle

/-- View-system equivalences preserve `ppComplexityFun`. -/
theorem ppComplexityFun_equiv {ι' : Type u'} {V' : ι' → Type v'} {Ω' : Type r'}
    (view : ∀ i : ι, Ω → V i) (view' : ∀ i' : ι', Ω' → V' i')
    (e : ι ≃ ι') (h : Ω ≃ Ω') (g : ∀ i, V i ≃ V' (e i))
    (hcomm : ∀ i ω, view' (e i) (h ω) = g i (view i ω))
    (f : Ω → Bool) :
    ppComplexityFun view' (fun ω' => f (h.symm ω')) = ppComplexityFun view f := by
  refine le_antisymm ?_ ?_
  · exact ppComplexity_reindex_le (view := view) (view' := view')
      (R := fun ω b => f ω = b) e (fun i v' => (g i).symm v') h.symm
      (fun i ω' => by
        apply (g i).injective
        rw [Equiv.apply_symm_apply, ← hcomm, Equiv.apply_symm_apply])
      (Set.mapsTo_univ _ Set.univ)
  · have hle := ppComplexity_reindex_le (view := view') (view' := view)
      (R := fun ω' b => f (h.symm ω') = b) e.symm
      (fun i' v => e.apply_symm_apply i' ▸ g (e.symm i') v) h
      (fun i' ω => by
        have hcast : ∀ {j : ι'} (hj : j = i'), hj ▸ view' j (h ω) = view' i' (h ω) := by
          rintro _ rfl; rfl
        rw [← hcomm (e.symm i') ω]
        exact hcast (e.apply_symm_apply i'))
      (Set.mapsTo_univ _ Set.univ)
    simpa only [Equiv.symm_apply_apply] using hle

/-- Negating a Boolean function leaves its weakly-unbounded-error public-coin communication
complexity unchanged. -/
theorem ppComplexityFun_not (view : ∀ i : ι, Ω → V i) (f : Ω → Bool) :
    ppComplexityFun view (fun ω => !(f ω)) = ppComplexityFun view f := by
  simp only [ppComplexityFun, ppComplexity_eq_iInf_ecomplexity]
  refine iInf_congr fun c => iInf_congr fun γ => iInf_congr fun _ => iInf_congr fun _ => ?_
  have heq : ecomplexity view (1 / 2 - γ) (fun ω b => (!f ω) = b) Set.univ =
      ecomplexity view (1 / 2 - γ) (fun ω b => f ω = b) Set.univ :=
    ecomplexityFun_not view (1 / 2 - γ) f
  rw [heq]

end Cslib.Communication.ViewProtocol.PublicCoin
