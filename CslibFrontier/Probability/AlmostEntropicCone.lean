/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.NonShannon
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast

/-!
# Closed Convex Cone Structure and Non-Polyhedrality of the Almost-Entropic Cone

This module builds directly on `CslibFrontier/Probability/NonShannon.lean` in namespace
`Cslib.Probability.PMF` to establish two structural theorems about the entropic region
`EntropicRegion n` ($\Gamma^*_n$) and the almost-entropic cone `AlmostEntropicCone n`
($\overline{\Gamma^*_n}$) for finite-alphabet random variables.

## Main results

1. **Closed convex cone structure** ([ZhangYeung1997], paywalled; cited as `[44, Theorem 1]` in
   [MatusCsirmaz2016], `arXiv:1310.5957v1`, §1, p. 1, and restated in [ZhangYeung1998], §I,
   p. 1442, and §IV, Lemma 3, p. 1448):
   - `zero_mem_entropicRegion`, `entropicRegion_add_mem`, `entropicRegion_nsmul_mem`:
     `EntropicRegion n` contains `0` and is closed under vector addition (independent product of
     tuples) and `ℕ`-scalar multiplication.
   - `almostEntropicCone_zero_mem`, `almostEntropicCone_add_mem`, `almostEntropicCone_smul_mem`,
     `convex_almostEntropicCone`: `AlmostEntropicCone n` contains `0` and is closed under vector
     addition and nonnegative real scalar multiplication, and is therefore a closed convex cone.
   - `IsPolymatroid.comp_image_perm`, `entropicRegion_perm_mem`, `almostEntropicCone_perm_mem`:
     `IsPolymatroid`, `EntropicRegion n`, and `AlmostEntropicCone n` are closed under coordinate
     permutations `S ↦ h (S.image φ)`.

2. **Non-polyhedrality for all `n ≥ 4`** ([Matus2007], paywalled; consulted via
   [DoughertyFreilingZeger2011], `arXiv:1104.3602v1`, §IX, p. 20, and [MatusCsirmaz2016],
   `arXiv:1310.5957v1`, §1, p. 2):
   - `exists_polymatroid_not_almostEntropic_of_finset`: for every `n ≥ 4` and every finite family
     of linear information inequalities `w : Fin m → (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ` valid on
     `AlmostEntropicCone n`, there exists a Shannon polymatroid `h` (`IsPolymatroid h`)
     satisfying `0 ≤ w i h` for every `i` yet `h ∉ AlmostEntropicCone n`.
   - `almostEntropicCone_not_polyhedral` and `entropicRegion_not_polyhedral`: for every `n ≥ 4`,
     neither `AlmostEntropicCone n` nor `EntropicRegion n` equals a finite intersection of closed
     affine half-spaces `{h | ∀ i : Fin m, c i ≤ w i h}`.

### Proof Architecture for Non-Polyhedrality

The proof pairs `matusFirst_ineq_almostEntropic` (from `CslibFrontier/Probability/NonShannon.lean`)
with the 1-parameter family of 4-variable binary distributions $(X, Y, X \wedge Y, X \vee Y)$ for
i.i.d. $\mathrm{Bernoulli}(p)$ bits $X, Y$ ($p \in (0, 1/2)$). Writing $e_1$ and $e_2$ for the
entropic vectors of $(X, Y, \bot, (X, Y))$ and $(X, Y, \bot, X \oplus Y)$ on uniform bits and
setting $h_0 := e_1 + e_2 \in \Gamma^*_4$, we have $h_0 + v = \text{vamos4Vec}$ where
$$h_p = (h_2(p) - 2p(1-p))\, e_1 + 2p(1-p)\, e_2 + p^2 \log_2(1/p)\, v + o(p^2 \log_2(1/p))$$
as $p \to 0^+$. Any linear functional $L$ nonnegative on $\Gamma^*_4$ with $L(h_0) = 0$ vanishes
on both $e_1$ and $e_2$, hence satisfies $L(v) = \lim_{p \to 0^+} L(h_p)/(p^2 \log_2(1/p)) \ge 0$.
Meanwhile, for every $t \in (0, 1]$, $g_t := (1 - t)\, h_0 + t\, \text{vamos4Vec}$ is a Shannon
polymatroid with `matusFirstExpr s g_t = 1 - (s + 1) t < 0` for $s > 1/t$, so
$g_t \notin \overline{\Gamma^*_4}$. Choosing $t > 0$ small enough yields a polymatroid $g_t$
satisfying any given finite family of valid linear inequalities yet lying outside
$\overline{\Gamma^*_4}$; lifting coordinates via `Fin.castLE hn` extends the result to all
$n \ge 4$.

## References

- [ZhangYeung1997] Z. Zhang and R. W. Yeung, *A non-Shannon-type conditional inequality of
  information quantities*, IEEE Trans. Inform. Theory 43(6):1982–1986, 1997 (paywalled; consulted
  via [ZhangYeung1998], §I p. 1442 and §IV Lemma 3 p. 1448, and [MatusCsirmaz2016],
  `arXiv:1310.5957v1`, §1, p. 1).
- [ZhangYeung1998] Z. Zhang and R. W. Yeung, *On characterization of entropy function via
  information inequalities*, IEEE Trans. Inform. Theory 44(4):1440–1452, 1998.
- [Matus2007] F. Matúš, *Infinitely many information inequalities*, IEEE ISIT 2007, pp. 41–44
  (paywalled; consulted via [DoughertyFreilingZeger2011], §IX, p. 20, and [MatusCsirmaz2016],
  §1, p. 2).
- [DoughertyFreilingZeger2011] R. Dougherty, C. Freiling, and K. Zeger, *Non-Shannon information
  inequalities in four random variables*, `arXiv:1104.3602v1`, 2011.
- [MatusCsirmaz2016] F. Matúš and L. Csirmaz, *Entropy region and convolution*, IEEE Trans.
  Inform. Theory 62(11):6007–6018, 2016 (`arXiv:1310.5957v1`).
-/

namespace Cslib.Probability.PMF

open Filter Topology
open scoped ENNReal unitInterval

public section

/-! ### Section 1: Closed Convex Cone Structure of `AlmostEntropicCone n` -/

private theorem entVec_empty {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) : entVec P ∅ = 0 :=
  (entVec_isPolymatroid P).empty_eq

/-- The zero vector belongs to `EntropicRegion n`, witnessed by a constant `PUnit`-valued tuple. -/
theorem zero_mem_entropicRegion (n : ℕ) : (0 : Finset (Fin n) → ℝ) ∈ EntropicRegion n := by
  refine ⟨fun _ => PUnit, inferInstance, PMF.pure (fun _ => PUnit.unit), ?_⟩
  funext S
  exact entropy_eq_zero_of_subsingleton_support _ fun _ _ _ _ => Subsingleton.elim _ _

/-- `EntropicRegion n` is closed under addition, via the independent product of two tuples. -/
theorem entropicRegion_add_mem {n : ℕ} {h₁ h₂ : Finset (Fin n) → ℝ}
    (hh₁ : h₁ ∈ EntropicRegion n) (hh₂ : h₂ ∈ EntropicRegion n) :
    h₁ + h₂ ∈ EntropicRegion n := by
  rcases hh₁ with ⟨α₁, _, P₁, rfl⟩
  rcases hh₂ with ⟨α₂, _, P₂, rfl⟩
  let Q : PMF (∀ i, α₁ i × α₂ i) :=
    (P₁.bind fun x => P₂.map (x, ·)).map fun p i => (p.1 i, p.2 i)
  refine ⟨fun i => α₁ i × α₂ i, inferInstance, Q, funext fun S => ?_⟩
  let e : (∀ i : ↥S, α₁ i × α₂ i) → (∀ i : ↥S, α₁ i) × (∀ i : ↥S, α₂ i) :=
    fun z => (fun i => (z i).1, fun i => (z i).2)
  have he : Function.Injective e := fun _ _ h => funext fun i =>
    Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)
  have hlaw : (Q.map S.restrict).map e =
      (P₁.map S.restrict).bind fun a => (P₂.map S.restrict).map (a, ·) := by
    simp only [Q, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    rfl
  change entropy (Q.map S.restrict) = entropy (P₁.map S.restrict) + entropy (P₂.map S.restrict)
  rw [← entropy_map_of_injective _ he, hlaw, entropy_prod]

/-- `EntropicRegion n` is closed under `ℕ`-scalar multiplication. -/
theorem entropicRegion_nsmul_mem {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) : ∀ k : ℕ, (k : ℝ) • h ∈ EntropicRegion n
  | 0 => by simpa only [Nat.cast_zero, zero_smul] using zero_mem_entropicRegion n
  | k + 1 => by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      exact entropicRegion_add_mem (entropicRegion_nsmul_mem hh k) hh

/-- The zero vector belongs to `AlmostEntropicCone n`. -/
theorem almostEntropicCone_zero_mem (n : ℕ) :
    (0 : Finset (Fin n) → ℝ) ∈ AlmostEntropicCone n :=
  subset_closure (zero_mem_entropicRegion n)

/-- `AlmostEntropicCone n` is closed under addition. -/
theorem almostEntropicCone_add_mem {n : ℕ} {h₁ h₂ : Finset (Fin n) → ℝ}
    (hh₁ : h₁ ∈ AlmostEntropicCone n) (hh₂ : h₂ ∈ AlmostEntropicCone n) :
    h₁ + h₂ ∈ AlmostEntropicCone n := by
  have hpair : (h₁, h₂) ∈ closure (EntropicRegion n ×ˢ EntropicRegion n) := by
    rw [closure_prod_eq]
    exact ⟨hh₁, hh₂⟩
  have hmem := image_closure_subset_closure_image
    (f := fun p : (Finset (Fin n) → ℝ) × (Finset (Fin n) → ℝ) => p.1 + p.2)
    continuous_add ⟨(h₁, h₂), hpair, rfl⟩
  refine closure_mono ?_ hmem
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  exact entropicRegion_add_mem ha hb

private theorem entVec_bernoulliMask {n : ℕ} {β : Fin n → Type} [∀ i, Finite (β i)]
    (Q : PMF (∀ i, β i)) (p : I) :
    let Y : PMF (∀ i, Option (β i)) :=
      (coin p).bind fun b =>
        if b then Q.map (fun x i => some (x i)) else PMF.pure (fun _ => none)
    ∀ S : Finset (Fin n),
      entVec Y S =
        if S.Nonempty then Real.binEntropy p / Real.log 2 + (p : ℝ) * entVec Q S else 0 := by
  intro Y S
  split_ifs with hS
  · obtain ⟨i₀, hi₀⟩ := hS
    let e : (∀ i : ↥S, Option (β i)) → Bool × (∀ i : ↥S, Option (β i)) :=
      fun z => ((z ⟨i₀, hi₀⟩).isSome, z)
    have he : Function.Injective e := fun _ _ h => congrArg Prod.snd h
    let kernel : Bool → PMF (∀ i : ↥S, Option (β i)) := fun b =>
      if b then (Q.map S.restrict).map (fun x i => some (x i)) else PMF.pure (fun _ => none)
    have hlaw : (Y.map S.restrict).map e =
        (coin p).bind fun b => (kernel b).map (b, ·) := by
      simp only [Y, PMF.map_comp, PMF.map_bind]
      congr 1
      funext b
      cases b
      · simp only [kernel, Bool.false_eq_true, ↓reduceIte, PMF.map_comp, PMF.pure_map,
          Function.comp_def, e]
        rfl
      · simp only [kernel, ↓reduceIte, PMF.map_comp]
        rfl
    have htrue : entropy (kernel true) = entVec Q S :=
      entropy_map_of_injective _ fun _ _ h => funext fun i => Option.some.inj (congrFun h i)
    change entropy (Y.map S.restrict) = Real.binEntropy p / Real.log 2 + (p : ℝ) * entVec Q S
    rw [← entropy_map_of_injective _ he, hlaw, entropy_bind_pair, entropy_coin, Fintype.sum_bool,
      htrue, show entropy (kernel false) = 0 from entropy_pure _, mul_zero, add_zero,
      coin_apply_toReal, ite_eq_left rfl]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    exact entVec_empty Y

private theorem entropicRegion_smul_mem_closure {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) {c : ℝ} (hc : 0 ≤ c) :
    c • h ∈ AlmostEntropicCone n := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa only [zero_smul] using almostEntropicCone_zero_mem n
  · let m : ℕ → ℕ := fun k => k + Nat.ceil c + 1
    let p : ℕ → ℝ := fun k => c / (m k : ℝ)
    have hm_pos (k : ℕ) : (0 : ℝ) < m k := by positivity
    have hp1 (k : ℕ) : p k ≤ 1 := (div_le_one (hm_pos k)).mpr <| by
      have : c ≤ Nat.ceil c := Nat.le_ceil c
      dsimp only [m]
      cast_linarith
    have hseq : ∀ k, ∃ g ∈ EntropicRegion n,
        ∀ S : Finset (Fin n),
          g S = if S.Nonempty then Real.binEntropy (p k) / Real.log 2 + c * h S else 0 := by
      intro k
      obtain ⟨β, _, Q, hQ⟩ := entropicRegion_nsmul_mem hh (m k)
      let pk : I := ⟨p k, div_nonneg hc (hm_pos k).le, hp1 k⟩
      let Y : PMF (∀ i, Option (β i)) :=
        (coin pk).bind fun b =>
          if b then Q.map (fun x i => some (x i)) else PMF.pure (fun _ => none)
      refine ⟨entVec Y, ⟨fun i => Option (β i), inferInstance, Y, rfl⟩, fun S => ?_⟩
      rw [entVec_bernoulliMask Q pk S, hQ]
      split_ifs
      · simp only [Pi.smul_apply, smul_eq_mul, pk, p]
        field_simp [(hm_pos k).ne']
      · rfl
    choose g hg_mem hg_eq using hseq
    have hp_zero : Tendsto p atTop (nhds 0) := by
      have hm_top : Tendsto (fun k : ℕ => (m k : ℝ)) atTop atTop :=
        tendsto_atTop_mono (fun k => by
          dsimp only [m]
          cast_linarith) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hm_top
    have hlim : Tendsto g atTop (nhds (c • h)) := by
      rw [tendsto_pi_nhds]
      intro S
      simp only [hg_eq _ S, Pi.smul_apply, smul_eq_mul]
      split_ifs with hS
      · simpa only [Function.comp_apply, Real.binEntropy_zero, zero_div, zero_add] using
          (((Real.binEntropy_continuous.tendsto 0).comp hp_zero).div_const (Real.log 2)).add
            tendsto_const_nhds
      · rcases hh with ⟨α, _, P, rfl⟩
        rw [Finset.not_nonempty_iff_eq_empty.mp hS, entVec_empty, mul_zero]
        exact tendsto_const_nhds
    exact mem_closure_of_tendsto hlim (Eventually.of_forall hg_mem)

/-- `AlmostEntropicCone n` is closed under multiplication by nonnegative real scalars
([ZhangYeung1997], paywalled; cited as `[44, Theorem 1]` in [MatusCsirmaz2016],
`arXiv:1310.5957v1`, §1, p. 1, and restated in [ZhangYeung1998], §I, p. 1442, and
§IV, Lemma 3, p. 1448). -/
theorem almostEntropicCone_smul_mem {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {h : Finset (Fin n) → ℝ} (hh : h ∈ AlmostEntropicCone n) :
    c • h ∈ AlmostEntropicCone n :=
  closure_minimal (t := {v : Finset (Fin n) → ℝ | c • v ∈ AlmostEntropicCone n})
    (fun _ hv => entropicRegion_smul_mem_closure hv hc)
    (isClosed_closure.preimage (continuous_const_smul c)) hh

/-- `AlmostEntropicCone n` is convex (together with `almostEntropicCone_zero_mem`,
`almostEntropicCone_add_mem`, and `almostEntropicCone_smul_mem`, it is a closed convex cone;
[ZhangYeung1997], paywalled; cited as `[44, Theorem 1]` in [MatusCsirmaz2016],
`arXiv:1310.5957v1`, §1, p. 1, and restated in [ZhangYeung1998], §I, p. 1442, and
§IV, Lemma 3, p. 1448). -/
theorem convex_almostEntropicCone (n : ℕ) : Convex ℝ (AlmostEntropicCone n) :=
  fun _ hx _ hy _ _ ha hb _ =>
    almostEntropicCone_add_mem (almostEntropicCone_smul_mem ha hx)
      (almostEntropicCone_smul_mem hb hy)

/-- Coordinate permutation preserves Shannon polymatroids: if `h` is a polymatroid and
`φ : Equiv.Perm (Fin n)`, then `S ↦ h (S.image φ)` is also a polymatroid. -/
theorem IsPolymatroid.comp_image_perm {n : ℕ} {h : Finset (Fin n) → ℝ} (hh : IsPolymatroid h)
    (φ : Equiv.Perm (Fin n)) :
    IsPolymatroid (fun S : Finset (Fin n) => h (S.image φ)) where
  empty_eq := by simp [hh.empty_eq]
  mono hST := hh.mono (Finset.image_subset_image hST)
  submod S T := by
    rw [Finset.image_union, Finset.image_inter _ _ φ.injective]
    exact hh.submod _ _

/-- `EntropicRegion n` is closed under coordinate permutations `S ↦ h (S.image φ)`. -/
theorem entropicRegion_perm_mem {n : ℕ} (φ : Equiv.Perm (Fin n))
    {h : Finset (Fin n) → ℝ} (hh : h ∈ EntropicRegion n) :
    (fun S : Finset (Fin n) => h (S.image φ)) ∈ EntropicRegion n := by
  rcases hh with ⟨α, hfin, P, rfl⟩
  let Q : PMF (∀ i : Fin n, α (φ i)) := P.map fun x i => x (φ i)
  refine ⟨fun i => α (φ i), fun i => hfin (φ i), Q, funext fun S => ?_⟩
  have hmem {j : Fin n} (hj : j ∈ S.image φ) : φ.symm j ∈ S := by
    rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
    simpa only [Equiv.symm_apply_apply] using ha
  let e : (∀ i : ↥S, α (φ i.val)) → (∀ j : ↥(S.image φ), α j.val) := fun y j =>
    cast (congrArg α (φ.apply_symm_apply j.val)) (y ⟨φ.symm j.val, hmem j.property⟩)
  have he : Function.Injective e := fun _ _ hy => funext fun ⟨i, hi⟩ => by
    have hraw := (Equiv.cast (congrArg α (φ.apply_symm_apply (φ i)))).injective
      (congrFun hy ⟨φ i, Finset.mem_image_of_mem φ hi⟩)
    exact (Subtype.ext (φ.symm_apply_apply i) : (⟨φ.symm (φ i), _⟩ : ↥S) = ⟨i, hi⟩) ▸ hraw
  have hlaw : (Q.map S.restrict).map e = P.map (S.image φ).restrict := by
    have hcast : ∀ (x : ∀ i : Fin n, α i) (a b : Fin n) (hab : a = b),
        cast (congrArg α hab) (x a) = x b := by
      rintro x a _ rfl
      rfl
    simp only [Q, PMF.map_comp]
    congr 1
    funext x ⟨j, hj⟩
    exact hcast x (φ (φ.symm j)) j (φ.apply_symm_apply j)
  change entropy (Q.map S.restrict) = entropy (P.map (S.image φ).restrict)
  rw [← entropy_map_of_injective _ he, hlaw]

/-- `AlmostEntropicCone n` is closed under coordinate permutations `S ↦ h (S.image φ)`. -/
theorem almostEntropicCone_perm_mem {n : ℕ} (φ : Equiv.Perm (Fin n))
    {h : Finset (Fin n) → ℝ} (hh : h ∈ AlmostEntropicCone n) :
    (fun S : Finset (Fin n) => h (S.image φ)) ∈ AlmostEntropicCone n :=
  closure_minimal
    (t := {v : Finset (Fin n) → ℝ |
      (fun S : Finset (Fin n) => v (S.image φ)) ∈ AlmostEntropicCone n})
    (fun _ hv => subset_closure (entropicRegion_perm_mem φ hv))
    (isClosed_closure.preimage
      (by fun_prop : Continuous fun v : Finset (Fin n) → ℝ =>
        fun S : Finset (Fin n) => v (S.image φ))) hh

/-! ### Section 2: Lifted 4-Variable Entropic Witnesses and Non-Polyhedrality for `n ≥ 4` -/

private def restrict4 {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) : Finset (Fin 4) :=
  Finset.univ.filter fun i : Fin 4 => (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin n) ∈ S

private def lift4Vec {n : ℕ} (hn : 4 ≤ n) (h : Finset (Fin 4) → ℝ) : Finset (Fin n) → ℝ :=
  fun S => h (restrict4 hn S)

private def padAlphabet {n : ℕ} (α : Fin 4 → Type) (i : Fin n) : Type :=
  if hi : i.val < 4 then α ⟨i.val, hi⟩ else PUnit

private instance instFinitePadAlphabet {n : ℕ} (α : Fin 4 → Type) [∀ i, Finite (α i)]
    (i : Fin n) : Finite (padAlphabet α i) := by
  unfold padAlphabet
  split_ifs <;> infer_instance

private theorem lift4Vec_mem_entropicRegion {n : ℕ} (hn : 4 ≤ n) {h : Finset (Fin 4) → ℝ}
    (hh : h ∈ EntropicRegion 4) : lift4Vec hn h ∈ EntropicRegion n := by
  rcases hh with ⟨α, hfin, P, rfl⟩
  let embed : (∀ i : Fin 4, α i) → (∀ i : Fin n, padAlphabet α i) := fun x i =>
    if hi : i.val < 4 then cast (by simp [padAlphabet, hi]) (x ⟨i.val, hi⟩)
    else cast (by simp [padAlphabet, hi]) PUnit.unit
  let Q : PMF (∀ i : Fin n, padAlphabet α i) := P.map embed
  refine ⟨padAlphabet α, inferInstance, Q, ?_⟩
  funext S
  let S₄ : Finset (Fin 4) := restrict4 hn S
  let e : (∀ j : ↥S₄, α j) → (∀ i : ↥S, padAlphabet α i.val) := fun y ⟨i, hi⟩ =>
    if hlt : i.val < 4 then
      cast (by simp [padAlphabet, hlt])
        (y ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    else cast (by simp [padAlphabet, hlt]) PUnit.unit
  have he : Function.Injective e := fun y₁ y₂ heq => funext fun ⟨j, hj⟩ => by
    have hi : (⟨j.val, lt_of_lt_of_le j.isLt hn⟩ : Fin n) ∈ S := (Finset.mem_filter.mp hj).2
    have hval := congrFun heq ⟨⟨j.val, lt_of_lt_of_le j.isLt hn⟩, hi⟩
    simp only [e, j.isLt, ↓reduceDIte] at hval
    exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq hval).trans (cast_heq _ _)))
  have hlaw : Q.map S.restrict = (P.map S₄.restrict).map e := by
    simp only [Q, PMF.map_comp]
    rfl
  change entVec Q S = entVec P S₄
  unfold entVec
  rw [hlaw, entropy_map_of_injective _ he]

private def e1Nat4 (S : Finset (Fin 4)) : ℕ :=
  if S = ∅ ∨ S = {2} then 0
  else if S = {0} ∨ S = {1} ∨ S = {0, 2} ∨ S = {1, 2} then 1
  else 2

private def e2Nat4 (S : Finset (Fin 4)) : ℕ :=
  if S = ∅ ∨ S = {2} then 0
  else if S = {0} ∨ S = {1} ∨ S = {3} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = {2, 3} then 1
  else 2

private def e1Vec4 (S : Finset (Fin 4)) : ℝ := (e1Nat4 S : ℝ)

private def e2Vec4 (S : Finset (Fin 4)) : ℝ := (e2Nat4 S : ℝ)

private def h0Nat4 (S : Finset (Fin 4)) : ℕ := e1Nat4 S + e2Nat4 S

private def h0Vec4 : Finset (Fin 4) → ℝ := e1Vec4 + e2Vec4

private theorem h0Vec4_eq_nat (S : Finset (Fin 4)) : h0Vec4 S = (h0Nat4 S : ℝ) := by
  simp [h0Vec4, h0Nat4, e1Vec4, e2Vec4]

private def vVec4 : Finset (Fin 4) → ℝ := vamos4Vec - h0Vec4

private theorem uniform_pair_map_entropy {β : Type} [Finite β] [DecidableEq β]
    (f : Bool × Bool → β) {k : ℕ} (hk : k ≤ 2)
    (hfib : ∀ xy, (Finset.univ.filter fun xy' => f xy' = f xy).card = 2 ^ (2 - k)) :
    entropy ((PMF.uniformOfFintype (Bool × Bool)).map f) = (k : ℝ) := by
  have : Fintype β := Fintype.ofFinite β
  let p := (PMF.uniformOfFintype (Bool × Bool)).map f
  have hp (y : β) : (p y).toReal = 0 ∨ (p y).toReal = ((2 : ℝ) ^ k)⁻¹ := by
    by_cases hy : ∃ xy, f xy = y
    · right
      rcases hy with ⟨xy, rfl⟩
      simp only [p, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
        eq_comm (a := f xy), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfib xy]
      ennreal_to_real
      have hpow : (2 : ℝ) ^ (2 - k) * (2 : ℝ) ^ k = 4 := by
        rw [← pow_add, Nat.sub_add_cancel hk]
        norm_num
      have hcard : (Fintype.card (Bool × Bool) : ℝ) = 4 := by norm_num
      rw [hcard]
      field_simp
      cast_linarith
    · left
      push Not at hy
      simp [p, PMF.map_apply, eq_comm (a := y), hy]
  have hterm (y : β) : Real.negMulLog (p y).toReal = (p y).toReal * ((k : ℝ) * Real.log 2) := by
    rcases hp y with h0 | hval
    · rw [h0, Real.negMulLog_zero, zero_mul]
    · rw [hval, Real.negMulLog, Real.log_inv, Real.log_pow]
      ring
  change entropy p = _
  rw [entropy_eq_sum]
  simp_rw [hterm, ← Finset.sum_mul, sum_toReal]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

private theorem e1Vec4_mem_entropicRegion : e1Vec4 ∈ EntropicRegion 4 := by
  let enc : Bool × Bool → Fin 4 → Bool × Bool :=
    fun xy => ![(xy.1, false), (xy.2, false), (false, false), xy]
  refine ⟨fun _ => Bool × Bool, inferInstance, (PMF.uniformOfFintype (Bool × Bool)).map enc,
    funext fun S => ?_⟩
  change entropy (((PMF.uniformOfFintype (Bool × Bool)).map enc).map S.restrict) = (e1Nat4 S : ℝ)
  rw [PMF.map_comp]
  exact uniform_pair_map_entropy (S.restrict ∘ enc)
    ((show ∀ T, e1Nat4 T ≤ 2 by decide) S)
    ((show ∀ T xy, (Finset.univ.filter fun xy' =>
      (T.restrict ∘ enc) xy' = (T.restrict ∘ enc) xy).card = 2 ^ (2 - e1Nat4 T) by decide) S)

private theorem e2Vec4_mem_entropicRegion : e2Vec4 ∈ EntropicRegion 4 := by
  let enc : Bool × Bool → Fin 4 → Bool := fun xy => ![xy.1, xy.2, false, xor xy.1 xy.2]
  refine ⟨fun _ => Bool, inferInstance, (PMF.uniformOfFintype (Bool × Bool)).map enc,
    funext fun S => ?_⟩
  change entropy (((PMF.uniformOfFintype (Bool × Bool)).map enc).map S.restrict) = (e2Nat4 S : ℝ)
  rw [PMF.map_comp]
  exact uniform_pair_map_entropy (S.restrict ∘ enc)
    ((show ∀ T, e2Nat4 T ≤ 2 by decide) S)
    ((show ∀ T xy, (Finset.univ.filter fun xy' =>
      (T.restrict ∘ enc) xy' = (T.restrict ∘ enc) xy).card = 2 ^ (2 - e2Nat4 T) by decide) S)

private theorem h0Vec4_mem_entropicRegion : h0Vec4 ∈ EntropicRegion 4 :=
  entropicRegion_add_mem e1Vec4_mem_entropicRegion e2Vec4_mem_entropicRegion

private theorem matusFirstExpr_convex_combo {n : ℕ} (hn : 4 ≤ n) (s : ℕ) (t : ℝ) :
    let h0 := lift4Vec hn h0Vec4
    let g := (1 - t) • h0 + t • vamosVec hn
    let e := Fin.castLE hn
    matusFirstExpr s g {e 0} {e 1} {e 2} {e 3} = 1 - ((s : ℝ) + 1) * t := by
  intro h0 g e
  have hval (T : Finset (Fin 4)) : g (T.map ⟨e, Fin.castLE_injective hn⟩) =
      (1 - t) * h0Vec4 T + t * vamos4Vec T := by
    have hpre : restrict4 hn (T.map ⟨e, Fin.castLE_injective hn⟩) = T := by
      ext j
      simp only [restrict4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, ha, h⟩ => Fin.castLE_injective hn h ▸ ha, fun hj => ⟨j, hj, rfl⟩⟩
    change (1 - t) * h0Vec4 (restrict4 hn _) + t * vamos4Vec (restrict4 hn _) = _
    rw [hpre]
  have hlin : matusFirstExpr s g {e 0} {e 1} {e 2} {e 3} =
      (1 - t) * matusFirstExpr s h0Vec4 {0} {1} {2} {3} +
        t * matusFirstExpr s vamos4Vec {0} {1} {2} {3} := by
    have hu (T₁ T₂ : Finset (Fin 4)) :
        T₁.map ⟨e, Fin.castLE_injective hn⟩ ∪ T₂.map ⟨e, Fin.castLE_injective hn⟩ =
          (T₁ ∪ T₂).map ⟨e, Fin.castLE_injective hn⟩ := (Finset.map_union _ _).symm
    have hs (i : Fin 4) : ({e i} : Finset (Fin n)) = ({i} : Finset (Fin 4)).map
        ⟨e, Fin.castLE_injective hn⟩ := by simp
    unfold matusFirstExpr ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [hs, hu, hval]
    ring
  have hcmi (X Y Z : Finset (Fin 4)) (k : ℤ)
      (h : (h0Nat4 (X ∪ Z) : ℤ) + h0Nat4 (Y ∪ Z) - h0Nat4 Z - h0Nat4 (X ∪ Y ∪ Z) = k) :
      vecCondMutualInfo h0Vec4 X Y Z = k := by
    unfold vecCondMutualInfo
    simp only [h0Vec4_eq_nat]
    exact_mod_cast h
  have hm0 : matusFirstExpr s h0Vec4 {0} {1} {2} {3} = 1 := by
    have hmi : (h0Nat4 {0} : ℤ) + h0Nat4 {1} - h0Nat4 ({0} ∪ {1}) -
        (h0Nat4 {2} + h0Nat4 {3} - h0Nat4 ({2} ∪ {3})) = 0 := by decide
    have hing : ingletonExpr h0Vec4 {2} {3} {0} {1} = 0 := by
      unfold ingletonExpr
      rw [hcmi {2} {3} {0} 0 (by decide), hcmi {2} {3} {1} 0 (by decide)]
      unfold vecMutualInfo
      simp only [h0Vec4_eq_nat]
      have hmiR : ((h0Nat4 {0} : ℤ) + h0Nat4 {1} - h0Nat4 ({0} ∪ {1}) -
          (h0Nat4 {2} + h0Nat4 {3} - h0Nat4 ({2} ∪ {3})) : ℝ) = 0 := by exact_mod_cast hmi
      cast_linarith
    unfold matusFirstExpr
    rw [hing, hcmi {0} {3} {2} 1 (by decide), hcmi {2} {3} {0} 0 (by decide),
      hcmi {0} {2} {3} 0 (by decide)]
    norm_num
  rw [hlin, hm0, matusFirstExpr_vamos4Vec]
  ring

private theorem convex_combo_not_mem_almostEntropic {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t) :
    (1 - t) • lift4Vec hn h0Vec4 + t • vamosVec hn ∉ AlmostEntropicCone n := by
  intro hmem
  obtain ⟨s, hs⟩ := exists_nat_gt (1 / t)
  have hst : 1 < (s : ℝ) * t := (div_lt_iff₀ ht).mp hs
  have hge := matusFirst_ineq_almostEntropic s hmem
    {Fin.castLE hn 0} {Fin.castLE hn 1} {Fin.castLE hn 2} {Fin.castLE hn 3}
  rw [matusFirstExpr_convex_combo hn s t] at hge
  linarith

/-! ### Section 3: Exact Entropies and Asymptotics of `(X, Y, X ∧ Y, X ∨ Y)` -/

private noncomputable def bernPairPMF (p : I) : PMF (Bool × Bool) :=
  (coin p).bind fun x => (coin p).map (x, ·)

private def pairWeight (p : ℝ) (xy : Bool × Bool) : ℝ :=
  (if xy.1 then p else 1 - p) * (if xy.2 then p else 1 - p)

private theorem pairWeight_nonneg (p : I) (xy : Bool × Bool) : 0 ≤ pairWeight p xy := by
  rcases xy with ⟨x, y⟩
  have hp0 : 0 ≤ (p : ℝ) := p.property.1
  have hp1 : (p : ℝ) ≤ 1 := p.property.2
  cases x <;> cases y <;> simp only [pairWeight, ↓reduceIte, Bool.false_eq_true] <;> nlinarith

private theorem bernPairPMF_apply (p : I) (xy : Bool × Bool) :
    bernPairPMF p xy = ENNReal.ofReal (pairWeight p xy) := by
  rcases xy with ⟨x, y⟩
  simp only [bernPairPMF, pairWeight, PMF.bind_apply, PMF.map_apply, coin_apply,
    tsum_fintype, Fintype.sum_bool, Prod.mk.injEq]
  cases x <;> cases y <;> simp [ENNReal.ofReal_mul, p.property.1, sub_nonneg.mpr p.property.2]

private def andOrTuple (xy : Bool × Bool) : Fin 4 → Bool :=
  ![xy.1, xy.2, xy.1 && xy.2, xy.1 || xy.2]

private noncomputable def bernAndOrPMF (p : I) : PMF (Fin 4 → Bool) :=
  (bernPairPMF p).map andOrTuple

private theorem entVec_bernAndOr_of_ker {γ : Type} [Fintype γ] [DecidableEq γ]
    (p : I) (S : Finset (Fin 4)) (c : Bool × Bool → γ)
    (hker : ∀ x y, (S.restrict ∘ andOrTuple) x = (S.restrict ∘ andOrTuple) y ↔ c x = c y) :
    entVec (bernAndOrPMF p) S =
      (∑ y : γ, Real.negMulLog (∑ xy : Bool × Bool, if c xy = y then pairWeight p xy else 0)) /
        Real.log 2 := by
  let f : Bool × Bool → (↥S → Bool) := S.restrict ∘ andOrTuple
  let g : Set.range c → (↥S → Bool) := fun y => f (Classical.choose y.property)
  have hg : Function.Injective g := fun y₁ y₂ h => Subtype.ext <| by
    have := (hker _ _).mp h
    rwa [Classical.choose_spec y₁.property, Classical.choose_spec y₂.property] at this
  have hcomp : (bernPairPMF p).map f =
      ((bernPairPMF p).map (Set.rangeFactorization c)).map g := by
    rw [PMF.map_comp]
    congr 1
    funext xy
    exact (hker _ _).mpr (Classical.choose_spec (Set.mem_range_self xy)).symm
  have hval : (bernPairPMF p).map c =
      ((bernPairPMF p).map (Set.rangeFactorization c)).map Subtype.val := by
    rw [PMF.map_comp]
    rfl
  have happly (y : γ) : ((bernPairPMF p).map c y).toReal =
      ∑ xy : Bool × Bool, if c xy = y then pairWeight p xy else 0 := by
    simp only [PMF.map_apply, bernPairPMF_apply, tsum_fintype, eq_comm (a := y)]
    rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun xy _ => pairWeight_nonneg p xy,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun xy _ => pairWeight_nonneg p xy),
      Finset.sum_filter]
  change entropy (((bernPairPMF p).map andOrTuple).map S.restrict) = _
  rw [PMF.map_comp, hcomp, entropy_map_of_injective _ hg,
    ← entropy_map_of_injective _ Subtype.val_injective, ← hval, entropy_eq_sum]
  simp_rw [happly]

private def bernAndOrTag (S : Finset (Fin 4)) : Fin 8 :=
  match decide (0 ∈ S), decide (1 ∈ S), decide (2 ∈ S), decide (3 ∈ S) with
  | false, false, false, false => 0
  | true, false, false, false | false, true, false, false => 1
  | false, false, true, false => 2
  | false, false, false, true => 3
  | true, false, true, false | false, true, true, false => 4
  | true, false, false, true | false, true, false, true => 5
  | false, false, true, true => 6
  | _, _, _, _ => 7

private noncomputable def bernAndOrEnt (p : ℝ) (S : Finset (Fin 4)) : ℝ :=
  match bernAndOrTag S with
  | 0 => 0
  | 1 => Real.binEntropy p / Real.log 2
  | 2 => Real.binEntropy (p ^ 2) / Real.log 2
  | 3 => Real.binEntropy (2 * p - p ^ 2) / Real.log 2
  | 4 => (1 + p) * (Real.binEntropy p / Real.log 2)
  | 5 => (2 - p) * (Real.binEntropy p / Real.log 2)
  | 6 => 2 * (Real.binEntropy p / Real.log 2) - 2 * p * (1 - p)
  | 7 => 2 * (Real.binEntropy p / Real.log 2)

private theorem entVec_bernAndOrPMF (p : I) :
    entVec (bernAndOrPMF p) = bernAndOrEnt p := by
  funext S
  by_cases hE : S = ∅
  · subst hE
    simp only [bernAndOrEnt, show bernAndOrTag ∅ = 0 by decide]
    exact entVec_empty _
  · by_cases hmid : S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3} ∨
        S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 3} ∨ S = {1, 3} ∨ S = {2, 3}
    · have hk (T : Finset (Fin 4)) (c : Bool × Bool → Fin 3) h := entVec_bernAndOr_of_ker p T c h
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      rcases hmid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      on_goal 1 => rw [hk _ (fun xy => if xy.1 then 0 else 1) (by decide)]
      on_goal 2 => rw [hk _ (fun xy => if xy.2 then 0 else 1) (by decide)]
      on_goal 3 => rw [hk _ (fun xy => if xy.1 && xy.2 then 0 else 1) (by decide)]
      on_goal 4 => rw [hk _ (fun xy => if xy.1 || xy.2 then 0 else 1) (by decide)]
      on_goal 5 => rw [hk _ (fun xy => if !xy.1 then 0 else if !xy.2 then 1 else 2) (by decide)]
      on_goal 6 => rw [hk _ (fun xy => if !xy.2 then 0 else if !xy.1 then 1 else 2) (by decide)]
      on_goal 7 => rw [hk _ (fun xy => if xy.1 then 0 else if xy.2 then 1 else 2) (by decide)]
      on_goal 8 => rw [hk _ (fun xy => if xy.2 then 0 else if xy.1 then 1 else 2) (by decide)]
      on_goal 9 => rw [hk _
        (fun xy => if !(xy.1 || xy.2) then 0 else if !(xy.1 && xy.2) then 1 else 2) (by decide)]
      all_goals
        simp only [Fin.sum_univ_three, Fintype.sum_prod_type, Fintype.sum_bool,
          bernAndOrEnt, bernAndOrTag, pairWeight, Finset.mem_insert, Finset.mem_singleton,
          Fin.isValue, Fin.reduceEq, or_false, or_true, decide_true, decide_false, Bool.true_and,
          Bool.false_and, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, Real.negMulLog_zero,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      on_goal 4 =>
        rw [show (1 - (p : ℝ)) * (1 - p) = 1 - (2 * p - p ^ 2) by ring,
          show (p : ℝ) * p + p * (1 - p) + (1 - p) * p = 2 * p - p ^ 2 by ring]
      on_goal 3 =>
        rw [show (p : ℝ) * p = p ^ 2 by ring,
          show (p : ℝ) * (1 - p) + ((1 - p) * p + (1 - p) * (1 - p)) = 1 - p ^ 2 by ring]
      all_goals
        try rw [show (1 - (p : ℝ)) * p + (1 - p) * (1 - p) = 1 - p by ring]
        try rw [show (p : ℝ) * (1 - p) + (1 - p) * (1 - p) = 1 - p by ring]
        try rw [show (p : ℝ) * p + p * (1 - p) = p by ring]
        try rw [show (p : ℝ) * p + (1 - p) * p = p by ring]
        try rw [show (p : ℝ) * (1 - p) + (1 - p) * p = 2 * ((p : ℝ) * (1 - p)) by ring]
      all_goals
        simp only [Real.negMulLog_mul]
        try rw [show Real.negMulLog 2 = -(2 * Real.log 2) by simp [Real.negMulLog]]
        field_simp [hlog2]
        ring
    · have hinj : Function.Injective (S.restrict ∘ andOrTuple) := by
        clear * - hE hmid
        revert S
        decide
      have htag : bernAndOrTag S = 7 := by
        clear * - hE hmid
        revert S
        decide
      simp only [bernAndOrEnt, htag]
      rw [entVec, bernAndOrPMF, PMF.map_comp, entropy_map_of_injective _ hinj,
        bernPairPMF, entropy_prod, entropy_coin]
      ring

private theorem bernAndOrEnt_mem_entropicRegion (p : I) :
    bernAndOrEnt p ∈ EntropicRegion 4 :=
  ⟨fun _ => Bool, inferInstance, bernAndOrPMF p, entVec_bernAndOrPMF p⟩

/-! ### Section 4: Asymptotic Convergence of the Residual to `vamos4Vec - h0Vec4` -/

private noncomputable def residual4 (p : ℝ) : Finset (Fin 4) → ℝ :=
  bernAndOrEnt p -
    ((Real.binEntropy p / Real.log 2 - 2 * p * (1 - p)) • e1Vec4 + (2 * p * (1 - p)) • e2Vec4)

private noncomputable def pSeq (k : ℕ) : ℝ := ((k : ℝ) + 3)⁻¹

private theorem pSeq_pos (k : ℕ) : 0 < pSeq k := by
  unfold pSeq; positivity

private theorem pSeq_lt_one (k : ℕ) : pSeq k < 1 := by
  unfold pSeq
  rw [inv_lt_one_iff₀]
  right
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem tendsto_pSeq_zero : Tendsto pSeq atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

private theorem tendsto_log_inv_pSeq : Tendsto (fun k => Real.log (1 / pSeq k)) atTop atTop := by
  have h : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  refine h.congr fun k => ?_
  simp [pSeq]

private theorem tendsto_log_one_sub_div {u : ℕ → ℝ} (hu0 : Tendsto u atTop (nhds 0))
    (hupos : ∀ k, 0 < u k) :
    Tendsto (fun k => Real.log (1 - u k) / u k) atTop (nhds (-1)) := by
  have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
  have hd : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
    simpa only [sub_zero, div_one] using h1.log (by norm_num)
  have hslope := hd.tendsto_slope_zero
  have hu_nhds : Tendsto u atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu0
      (Eventually.of_forall fun k => (hupos k).ne')
  refine (hslope.comp hu_nhds).congr fun k => ?_
  simp only [Function.comp_def, smul_eq_mul, zero_add, sub_zero, Real.log_one, div_eq_inv_mul]

private theorem tendsto_binEnt_pow_div_scale (d : ℕ) (hd : d ≠ 0) :
    Tendsto (fun k => (Real.binEntropy (pSeq k ^ d) / Real.log 2) /
        (pSeq k ^ d * Real.logb 2 (1 / pSeq k)))
      atTop (nhds (d : ℝ)) := by
  have hpd_zero : Tendsto (fun k => pSeq k ^ d) atTop (nhds 0) := by
    simpa only [zero_pow hd] using tendsto_pSeq_zero.pow d
  have hnum : Tendsto (fun k => -(1 - pSeq k ^ d) * (Real.log (1 - pSeq k ^ d) / pSeq k ^ d))
      atTop (nhds 1) := by
    simpa only [sub_zero, mul_neg, mul_one, neg_neg] using
      (tendsto_const_nhds.sub hpd_zero).neg.mul
        (tendsto_log_one_sub_div hpd_zero fun k => pow_pos (pSeq_pos k) d)
  have htail := hnum.div_atTop tendsto_log_inv_pSeq
  have hsum : Tendsto (fun k =>
      (d : ℝ) + -(1 - pSeq k ^ d) * (Real.log (1 - pSeq k ^ d) / pSeq k ^ d) /
        Real.log (1 / pSeq k))
      atTop (nhds (d : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (d : ℝ))).add htail
  refine hsum.congr fun k => ?_
  have hpk : pSeq k ^ d ≠ 0 := (pow_pos (pSeq_pos k) d).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogp : Real.log (1 / pSeq k) ≠ 0 :=
    (Real.log_pos ((one_lt_div (pSeq_pos k)).mpr (pSeq_lt_one k))).ne'
  have hneg : -Real.log (pSeq k) = Real.log (1 / pSeq k) := by rw [one_div, Real.log_inv]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog Real.logb
  rw [Real.log_pow]
  field_simp [hpk, hlog2, hlogp]
  rw [← hneg]
  ring

private theorem tendsto_binEnt_div_plog :
    Tendsto (fun k => (Real.binEntropy (pSeq k) / Real.log 2) /
        (pSeq k * Real.logb 2 (1 / pSeq k))) atTop (nhds 1) := by
  simpa only [pow_one, Nat.cast_one] using tendsto_binEnt_pow_div_scale 1 one_ne_zero

private theorem tendsto_binEnt_sq_div_scale :
    Tendsto (fun k => (Real.binEntropy (pSeq k ^ 2) / Real.log 2) /
        (pSeq k ^ 2 * Real.logb 2 (1 / pSeq k)))
      atTop (nhds 2) := by
  simpa only [Nat.cast_ofNat] using tendsto_binEnt_pow_div_scale 2 two_ne_zero

private theorem tendsto_rD_div_scale :
    Tendsto (fun k =>
      (Real.binEntropy (2 * pSeq k - pSeq k ^ 2) / Real.log 2 -
          (2 * (Real.binEntropy (pSeq k) / Real.log 2) - 2 * pSeq k * (1 - pSeq k))) /
        (pSeq k ^ 2 * Real.logb 2 (1 / pSeq k))) atTop (nhds (-1)) := by
  have hhalf_zero : Tendsto (fun k => pSeq k / 2) atTop (nhds 0) := by
    simpa only [zero_div] using tendsto_pSeq_zero.div_const 2
  have h1 := tendsto_log_one_sub_div hhalf_zero fun k => by linarith [pSeq_pos k]
  have h2 := tendsto_log_one_sub_div tendsto_pSeq_zero pSeq_pos
  have hnum : Tendsto (fun k =>
      (-Real.log 2 - ((2 - pSeq k) / 2) * (Real.log (1 - pSeq k / 2) / (pSeq k / 2)) +
        2 * (1 - pSeq k) * (Real.log (1 - pSeq k) / pSeq k))) atTop
      (nhds (-Real.log 2 - ((2 - 0) / 2) * (-1) + 2 * (1 - 0) * (-1))) :=
    (tendsto_const_nhds.sub
      (((tendsto_const_nhds.sub tendsto_pSeq_zero).div_const 2).mul h1)).add
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_pSeq_zero)).mul h2)
  have htail := hnum.div_atTop tendsto_log_inv_pSeq
  have hsum : Tendsto (fun k =>
      -1 + (-Real.log 2 - ((2 - pSeq k) / 2) * (Real.log (1 - pSeq k / 2) / (pSeq k / 2)) +
        2 * (1 - pSeq k) * (Real.log (1 - pSeq k) / pSeq k)) / Real.log (1 / pSeq k))
      atTop (nhds (-1)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (-1 : ℝ))).add htail
  refine hsum.congr fun k => ?_
  have hpk : 0 < pSeq k := pSeq_pos k
  have h1mhalf : 0 < 1 - pSeq k / 2 := by linarith [pSeq_lt_one k]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogp : Real.log (1 / pSeq k) ≠ 0 :=
    (Real.log_pos ((one_lt_div hpk).mpr (pSeq_lt_one k))).ne'
  have hlog_prod : Real.log (2 * pSeq k - pSeq k ^ 2) =
      Real.log (pSeq k) + Real.log 2 + Real.log (1 - pSeq k / 2) := by
    rw [show 2 * pSeq k - pSeq k ^ 2 = pSeq k * (2 * (1 - pSeq k / 2)) by ring,
      Real.log_mul hpk.ne' (by positivity), Real.log_mul two_ne_zero h1mhalf.ne', add_assoc]
  have hlog_sq : Real.log (1 - (2 * pSeq k - pSeq k ^ 2)) = 2 * Real.log (1 - pSeq k) := by
    rw [show 1 - (2 * pSeq k - pSeq k ^ 2) = (1 - pSeq k) ^ 2 by ring, Real.log_pow]
    norm_num
  have hneg : -Real.log (pSeq k) = Real.log (1 / pSeq k) := by rw [one_div, Real.log_inv]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog Real.logb
  rw [hlog_prod, hlog_sq]
  field_simp [hpk.ne', hlog2, hlogp]
  rw [← hneg]
  ring

private theorem tendsto_residual4_div_scale (S : Finset (Fin 4)) :
    Tendsto (fun k => residual4 (pSeq k) S / (pSeq k ^ 2 * Real.logb 2 (1 / pSeq k)))
      atTop (nhds (vVec4 S)) := by
  have htab : (e1Nat4 S, e2Nat4 S, vamos4Nat S) =
      match bernAndOrTag S with
      | 0 => (0, 0, 0) | 1 => (1, 1, 2) | 2 => (0, 0, 2) | 3 => (2, 1, 2)
      | 4 => (1, 1, 3) | 5 => (2, 2, 3) | 6 => (2, 1, 3) | 7 => (2, 2, 4) := by
    revert S
    decide
  have hlogb_ne (k : ℕ) : Real.logb 2 (1 / pSeq k) ≠ 0 :=
    (Real.logb_pos (by norm_num) ((one_lt_div (pSeq_pos k)).mpr (pSeq_lt_one k))).ne'
  have hv_eq : vVec4 S = (vamos4Nat S : ℝ) - ((e1Nat4 S : ℝ) + (e2Nat4 S : ℝ)) := by
    change vamos4Vec S - h0Vec4 S = _
    rw [vamos4Vec_eq_nat, h0Vec4_eq_nat]
    simp [h0Nat4]
  dsimp only [residual4, bernAndOrEnt, e1Vec4, e2Vec4, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [hv_eq]
  generalize htag : bernAndOrTag S = tag at htab ⊢
  fin_cases tag <;> simp only [Prod.mk.injEq] at htab <;> obtain ⟨he1, he2, hv⟩ := htab <;>
    rw [he1, he2, hv]
  · simp only [Nat.cast_zero, add_zero, sub_self, mul_zero]
    simpa only [zero_div] using (tendsto_const_nhds (x := (0 : ℝ)))
  · rw [show (2 : ℕ) - ((1 : ℕ) + (1 : ℕ) : ℝ) = 0 by norm_num]
    refine tendsto_const_nhds.congr fun k => ?_
    simp only [Nat.cast_one, mul_one]
    ring
  · rw [show (2 : ℕ) - ((0 : ℕ) + (0 : ℕ) : ℝ) = 2 by norm_num]
    refine tendsto_binEnt_sq_div_scale.congr fun k => congrArg (· / _) ?_
    simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]
  · rw [show (2 : ℕ) - ((2 : ℕ) + (1 : ℕ) : ℝ) = -1 by norm_num]
    refine tendsto_rD_div_scale.congr fun k => congrArg (· / _) ?_
    push_cast
    ring
  · rw [show (3 : ℕ) - ((1 : ℕ) + (1 : ℕ) : ℝ) = 1 by norm_num]
    refine tendsto_binEnt_div_plog.congr fun k => ?_
    have hpk := (pSeq_pos k).ne'
    have hlb := hlogb_ne k
    push_cast
    field_simp
    ring
  · rw [show (3 : ℕ) - ((2 : ℕ) + (2 : ℕ) : ℝ) = -1 by norm_num]
    refine tendsto_binEnt_div_plog.neg.congr fun k => ?_
    have hpk := (pSeq_pos k).ne'
    have hlb := hlogb_ne k
    push_cast
    field_simp
    ring
  · rw [show (3 : ℕ) - ((2 : ℕ) + (1 : ℕ) : ℝ) = 0 by norm_num]
    refine tendsto_const_nhds.congr fun k => ?_
    push_cast
    ring
  · rw [show (4 : ℕ) - ((2 : ℕ) + (2 : ℕ) : ℝ) = 0 by norm_num]
    refine tendsto_const_nhds.congr fun k => ?_
    push_cast
    ring

/-! ### Section 5: Non-Polyhedrality Theorems for All `n ≥ 4` -/

private theorem linear_nonneg_on_vamos_sub_h0 {n : ℕ} (hn : 4 ≤ n)
    (L : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ h ∈ EntropicRegion n, 0 ≤ L h)
    (hL0 : L (lift4Vec hn h0Vec4) = 0) :
    0 ≤ L (lift4Vec hn vVec4) := by
  have he1_nn : 0 ≤ L (lift4Vec hn e1Vec4) :=
    hL _ (lift4Vec_mem_entropicRegion hn e1Vec4_mem_entropicRegion)
  have he2_nn : 0 ≤ L (lift4Vec hn e2Vec4) :=
    hL _ (lift4Vec_mem_entropicRegion hn e2Vec4_mem_entropicRegion)
  have hsum0 : L (lift4Vec hn e1Vec4) + L (lift4Vec hn e2Vec4) = 0 := by
    rw [← map_add]
    exact hL0
  have he1_0 : L (lift4Vec hn e1Vec4) = 0 := by linarith
  have he2_0 : L (lift4Vec hn e2Vec4) = 0 := by linarith
  let scale : ℕ → ℝ := fun k => pSeq k ^ 2 * Real.logb 2 (1 / pSeq k)
  have hscale_pos : ∀ k, 0 < scale k := fun k =>
    mul_pos (sq_pos_of_pos (pSeq_pos k))
      (Real.logb_pos (by norm_num) ((one_lt_div (pSeq_pos k)).mpr (pSeq_lt_one k)))
  have hL_nn : ∀ k, 0 ≤ L ((scale k)⁻¹ • lift4Vec hn (residual4 (pSeq k))) := by
    intro k
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr (hscale_pos k).le) ?_
    have hres : lift4Vec hn (residual4 (pSeq k)) =
        lift4Vec hn (bernAndOrEnt (pSeq k)) -
          ((Real.binEntropy (pSeq k) / Real.log 2 - 2 * pSeq k * (1 - pSeq k)) •
              lift4Vec hn e1Vec4 +
            (2 * pSeq k * (1 - pSeq k)) • lift4Vec hn e2Vec4) := rfl
    rw [hres, map_sub, map_add, map_smul, map_smul, he1_0, he2_0]
    simp only [smul_eq_mul, mul_zero, add_zero, sub_zero]
    exact hL _ (lift4Vec_mem_entropicRegion hn
      (bernAndOrEnt_mem_entropicRegion ⟨pSeq k, (pSeq_pos k).le, (pSeq_lt_one k).le⟩))
  have hvec_lim : Tendsto (fun k => (scale k)⁻¹ • lift4Vec hn (residual4 (pSeq k)))
      atTop (nhds (lift4Vec hn vVec4)) := by
    rw [tendsto_pi_nhds]
    intro S
    refine (tendsto_residual4_div_scale (restrict4 hn S)).congr fun k => ?_
    simp only [Pi.smul_apply, smul_eq_mul, lift4Vec, scale, div_eq_inv_mul]
  exact ge_of_tendsto' ((L.continuous_of_finiteDimensional.tendsto _).comp hvec_lim) hL_nn

/-- **Matúš's (2007) finite-family incompleteness theorem for all `n ≥ 4`** ([Matus2007],
paywalled; consulted via [DoughertyFreilingZeger2011], `arXiv:1104.3602v1`, §IX, p. 20, and
[MatusCsirmaz2016], `arXiv:1310.5957v1`, §1, p. 2): no finite family of valid linear information
inequalities cuts out `AlmostEntropicCone n` inside the Shannon polymatroid cone
`{h | IsPolymatroid h}`. -/
theorem exists_polymatroid_not_almostEntropic_of_finset {n : ℕ} (hn : 4 ≤ n)
    {m : ℕ} (w : Fin m → (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ)
    (hw : ∀ i, ∀ h ∈ AlmostEntropicCone n, 0 ≤ w i h) :
    ∃ h : Finset (Fin n) → ℝ,
      IsPolymatroid h ∧ (∀ i, 0 ≤ w i h) ∧ h ∉ AlmostEntropicCone n := by
  let h0 := lift4Vec hn h0Vec4
  let v := lift4Vec hn vVec4
  let posIdx : Finset (Fin m) := Finset.univ.filter fun i => 0 < w i h0
  let bound : Fin m → ℝ := fun i => w i h0 / (|w i v| + 1)
  let t : ℝ :=
    if hne : posIdx.Nonempty then min 1 (posIdx.inf' hne bound) else 1
  have ht_pos : 0 < t := by
    dsimp only [t]
    split_ifs with hne
    · refine lt_min zero_lt_one ((Finset.lt_inf'_iff hne).mpr fun i hi => ?_)
      exact div_pos (Finset.mem_filter.mp hi).2 (by positivity)
    · exact zero_lt_one
  have ht_le1 : t ≤ 1 := by
    dsimp only [t]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have ht_le (i : Fin m) (hi : 0 < w i h0) : t ≤ bound i := by
    have hmem : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hne : posIdx.Nonempty := ⟨i, hmem⟩
    dsimp only [t]
    simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le bound hmem)
  let g : Finset (Fin n) → ℝ := (1 - t) • h0 + t • vamosVec hn
  have hg_eq : g = h0 + t • v := funext fun S => by
    change (1 - t) * h0 S + t * lift4Vec hn vamos4Vec S =
      h0 S + t * (lift4Vec hn vamos4Vec S - h0 S)
    ring
  refine ⟨g, ?_, ?_, convex_combo_not_mem_almostEntropic hn ht_pos⟩
  · have hh0_pm : IsPolymatroid h0 := by
      rcases lift4Vec_mem_entropicRegion hn h0Vec4_mem_entropicRegion with ⟨_, _, P, hP⟩
      dsimp only [h0]
      rw [← hP]
      exact entVec_isPolymatroid P
    exact (hh0_pm.smul (sub_nonneg.mpr ht_le1)).add ((vamosVec_isPolymatroid hn).smul ht_pos.le)
  · intro i
    rw [hg_eq, map_add, map_smul, smul_eq_mul]
    have h0_nn : 0 ≤ w i h0 := hw i h0 (subset_closure (lift4Vec_mem_entropicRegion hn
      h0Vec4_mem_entropicRegion))
    rcases eq_or_lt_of_le h0_nn with h0_eq | h0_pos
    · rw [← h0_eq, zero_add]
      exact mul_nonneg ht_pos.le (linear_nonneg_on_vamos_sub_h0 hn (w i)
        (fun _ hh => hw i _ (subset_closure hh)) h0_eq.symm)
    · have hmul : t * (|w i v| + 1) ≤ w i h0 := (le_div_iff₀ (by positivity)).mp (ht_le i h0_pos)
      nlinarith [neg_abs_le (w i v)]

private theorem linear_nonneg_of_affine_cone {n : ℕ}
    {S : Set (Finset (Fin n) → ℝ)} (hEnt : EntropicRegion n ⊆ S)
    (w : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (hS : ∀ h ∈ S, c ≤ w h)
    {h : Finset (Fin n) → ℝ} (hh : h ∈ EntropicRegion n) : 0 ≤ w h := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := exists_nat_gt ((-c) / (-w h))
  have hmul : -c < (k : ℝ) * (-w h) := (div_lt_iff₀ (neg_pos.mpr hlt)).mp hk
  have hge := hS _ (hEnt (entropicRegion_nsmul_mem hh k))
  rw [map_smul, smul_eq_mul] at hge
  linarith

/-- **Matúš's (2007) Non-Polyhedrality Theorem for all `n ≥ 4`** ([Matus2007], paywalled;
consulted via [DoughertyFreilingZeger2011], `arXiv:1104.3602v1`, §IX, p. 20, and
[MatusCsirmaz2016], `arXiv:1310.5957v1`, §1, p. 2): `AlmostEntropicCone n` is not a finite
intersection of closed affine half-spaces. -/
theorem almostEntropicCone_not_polyhedral {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ (m : ℕ) (w : Fin m → (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ) (c : Fin m → ℝ),
      AlmostEntropicCone n = {h | ∀ i, c i ≤ w i h} := by
  rintro ⟨m, w, c, hEq⟩
  have hc0 (i : Fin m) : c i ≤ 0 := by
    have h0 := hEq ▸ almostEntropicCone_zero_mem n
    simpa only [map_zero] using h0 i
  have hw_nn : ∀ i, ∀ h ∈ AlmostEntropicCone n, 0 ≤ w i h := fun i _ hh =>
    closure_minimal (s := EntropicRegion n) (t := {v | 0 ≤ w i v})
      (fun _ hv => linear_nonneg_of_affine_cone (S := AlmostEntropicCone n) subset_closure
        (w i) (c i) (fun _ hu => (hEq ▸ hu) i) hv)
      (isClosed_le continuous_const (w i).continuous_of_finiteDimensional) hh
  obtain ⟨h, _, hwh, hnot⟩ := exists_polymatroid_not_almostEntropic_of_finset hn w hw_nn
  exact hnot (hEq.symm ▸ fun i => (hc0 i).trans (hwh i))

/-- **Non-polyhedrality of `EntropicRegion n` for all `n ≥ 4`**: `EntropicRegion n` is likewise
not a finite intersection of closed affine half-spaces. -/
theorem entropicRegion_not_polyhedral {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ (m : ℕ) (w : Fin m → (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ) (c : Fin m → ℝ),
      EntropicRegion n = {h | ∀ i, c i ≤ w i h} := by
  rintro ⟨m, w, c, hEq⟩
  have hclosed : IsClosed (EntropicRegion n) := by
    rw [hEq, Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (w i).continuous_of_finiteDimensional
  exact almostEntropicCone_not_polyhedral hn ⟨m, w, c, by
    rw [AlmostEntropicCone, hclosed.closure_eq, hEq]⟩

end

end Cslib.Probability.PMF
