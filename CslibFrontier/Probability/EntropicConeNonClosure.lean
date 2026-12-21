/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.AlmostEntropicCone
public import CslibFrontier.Probability.SubspaceRankEntropy
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.MethodOfTypes
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SuppCases

/-!
# Non-Closure of the Entropic Region, Conditional Ingleton, and Chan–Yeung Group Density

This module extends `CslibFrontier/Probability/AlmostEntropicCone.lean` and
`CslibFrontier/Probability/SubspaceRankEntropy.lean` in namespace `Cslib.Probability.PMF` with
three structural results on the entropic region `EntropicRegion n` ($\Gamma^*_n$), the
almost-entropic cone `AlmostEntropicCone n` ($\overline{\Gamma^*_n}$), and the group-characterizable
region `GroupCharacterizableRegion n` ($\Upsilon_n$):

1. **Non-closure of the entropic region for all $n \ge 3$** ([ZhangYeung1997]):
   - `entropic_xor3_eq_logb_nat`: if $h \in \Gamma^*_n$ has three coordinates $i, j, k$ with
     $h\{i\} = h\{j\} = h\{k\} = c$ and
     $h\{i, j\} = h\{i, k\} = h\{j, k\} = h\{i, j, k\} = 2c$, then $c = \log_2 m$ for some
     positive integer $m$.
   - `entropicRegion_ssubset_almostEntropic`: $\Gamma^*_n \subsetneq \overline{\Gamma^*_n}$ for
     every $n \ge 3$, witnessed by $\frac{1}{2} h_{\mathrm{XOR3}}$ since
     $\sqrt{2} \notin \mathbb{N}$.

2. **Essentially conditional Ingleton inequality `(I5')`** ([KacedRomashchenko2013],
   `arXiv:1207.5742v4`, §III-B Corollary 1 `(I5')` p. 8, and §IV-A Theorem 3 & Claim 5 eq. (9)
   pp. 9, 11):
   - `ingleton_of_condMutualInfo_eq_zero`: every $h \in \overline{\Gamma^*_n}$ satisfying
     $I(C; D \mid A) = 0$ and $I(A; C \mid D) = 0$ obeys Ingleton's inequality
     $0 \le \square(C, D; A, B)$ (as the $s \to \infty$ limit of `matusFirst_ineq_almostEntropic`).
   - `ingleton_condMutualInfo_not_relaxable`: for every $n \ge 4$ and all real multipliers
     $l_1, l_2 \in \mathbb{R}$, there exists $h \in \Gamma^*_n$ with
     $\square(C, D; A, B) + l_1 I(C; D \mid A) + l_2 I(A; C \mid D) < 0$, proved via
     the 4-atom binary distribution of [KacedRomashchenko2013], Claim 5, p. 11.

3. **Chan–Yeung group density and linear-inequality equivalence** ([ChanYeung2002], §IV Theorem 4.1
   & Corollary 4.1 pp. 1993–1994, and §V eqs. (21)–(25) p. 1994):
   - `entropicRegion_approx_groupCharacterizable`: every $h \in \Gamma^*_n$ is the limit of
     $(1 / (k + 1)) \cdot g_k$ for $g_k \in \Upsilon_n$, constructed via coordinate stabilizers in
     $\mathrm{Sym}(\mathrm{Fin}\, (k + 1))$ acting on empirical type classes.
   - `closure_cone_groupCharacterizable_eq_almostEntropic`:
     $\overline{\mathrm{cone}(\Upsilon_n)} = \overline{\Gamma^*_n}$.
   - `linear_ineq_groupCharacterizable_iff_almostEntropic` and
     `linear_ineq_groupCharacterizable_iff_entropic`: a homogeneous linear inequality
     $0 \le \sum_S c_S h(S)$ holds on `GroupCharacterizableRegion n` if and only if it holds on
     `EntropicRegion n`, if and only if it holds on `AlmostEntropicCone n`.

## References

- [ZhangYeung1997] Z. Zhang and R. W. Yeung, *A non-Shannon-type conditional inequality of
  information quantities*, IEEE Trans. Inform. Theory 43(6):1982–1986, 1997.
- [ChanYeung2002] T. H. Chan and R. W. Yeung, *On a relation between information inequalities and
  group theory*, IEEE Trans. Inform. Theory 48(7):1992–1995, 2002 (MIT 6.454 PDF, §IV Theorem 4.1
  & Corollary 4.1 pp. 1993–1994, §V eqs. (21)–(25) p. 1994).
- [KacedRomashchenko2013] T. Kaced and A. Romashchenko, *Conditional information inequalities for
  entropic and almost entropic points*, IEEE Trans. Inform. Theory 59(11):7149–7167, 2013
  (`arXiv:1207.5742v4`, §III-B Corollary 1 `(I5')` p. 8, §IV-A Theorem 3 & Claim 5 eq. (9)
  pp. 9, 11).
-/

public section

namespace Cslib.Probability.PMF

open Filter Topology
open scoped BigOperators ENNReal

/-! ### Section 1: Non-Closure of `EntropicRegion n` (`n ≥ 3`) -/

section NonClosure

private lemma mem_support_of_mutualInfo_eq_zero {δ ε : Type*} [Finite δ] [Finite ε]
    (Q : PMF (δ × ε)) (hQ : mutualInfo Q = 0) {a : δ} {b : ε}
    (ha : a ∈ (Q.map Prod.fst).support) (hb : b ∈ (Q.map Prod.snd).support) :
    (a, b) ∈ Q.support := by
  change Q (a, b) ≠ 0
  rw [mutualInfo_eq_zero_apply_eq_mul Q hQ a b]
  exact mul_ne_zero ha hb

private lemma xor3_pmf_const_on_support {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (P : PMF ((α × β) × γ))
    (hXY : mutualInfo (P.map Prod.fst) = 0)
    (hXZ : mutualInfo (P.map fun t => (t.1.1, t.2)) = 0)
    (hYZ : mutualInfo (P.map fun t => (t.1.2, t.2)) = 0)
    (hZ : conditionalEntropy P = 0)
    (hX : conditionalEntropy (P.map fun t => ((t.1.2, t.2), t.1.1)) = 0) :
    ∀ x₁ x₂ : α, x₁ ∈ (P.map fun t => t.1.1).support →
      x₂ ∈ (P.map fun t => t.1.1).support →
      (P.map fun t => t.1.1) x₁ = (P.map fun t => t.1.1) x₂ := by
  intro x₁ x₂ hx₁ hx₂
  have heq_x_z : ∀ (x : α) (y : β) (z : γ), ((x, y), z) ∈ P.support →
      (P.map fun t => t.1.1) x = (P.map Prod.snd) z := fun x y z hmem => by
    have h1 := conditionalEntropy_eq_zero_apply_eq_fst P hZ hmem
    have h2 := mutualInfo_eq_zero_apply_eq_mul (P.map Prod.fst) hXY x y
    have h3 := conditionalEntropy_eq_zero_apply_eq_fst _ hX
      ((PMF.mem_support_map_iff _ _ _).mpr ⟨((x, y), z), hmem, rfl⟩)
    have h4 : (P.map fun t => ((t.1.2, t.2), t.1.1)) ((y, z), x) = P ((x, y), z) :=
      map_apply_eq_of_unique P (a₀ := ((x, y), z)) rfl fun ⟨⟨_, _⟩, _⟩ _ h => by cases h; rfl
    have h5 := mutualInfo_eq_zero_apply_eq_mul (P.map fun t => (t.1.2, t.2)) hYZ y z
    simp only [PMF.map_comp, Function.comp_def] at h2 h3 h5
    exact (ENNReal.mul_right_inj
      ((PMF.mem_support_map_iff _ _ _).mpr ⟨((x, y), z), hmem, rfl⟩)
      (PMF.apply_ne_top _ y)).mp <| by rw [mul_comm, ← h2, ← h1, ← h4, h3, h5]
  obtain ⟨y₀, hy₀⟩ := (P.map fun t => t.1.2).support_nonempty
  have hxy₀ : (x₁, y₀) ∈ (P.map Prod.fst).support := mem_support_of_mutualInfo_eq_zero _ hXY
    (by simpa only [PMF.map_comp, Function.comp_def] using hx₁)
    (by simpa only [PMF.map_comp, Function.comp_def] using hy₀)
  supp_cases hxy₀ with ⟨⟨⟨x₁', y₀'⟩, z₀⟩, hmem₁, rfl, rfl⟩
  have hz₀ : z₀ ∈ (P.map Prod.snd).support :=
    (PMF.mem_support_map_iff Prod.snd P z₀).mpr ⟨((x₁, y₀), z₀), hmem₁, rfl⟩
  have hxz₀ : (x₂, z₀) ∈ (P.map fun t => (t.1.1, t.2)).support :=
    mem_support_of_mutualInfo_eq_zero _ hXZ
      (by simpa only [PMF.map_comp, Function.comp_def] using hx₂)
      (by simpa only [PMF.map_comp, Function.comp_def] using hz₀)
  supp_cases hxz₀ with ⟨⟨⟨x₂', y₁⟩, z₀'⟩, hmem₂, rfl, rfl⟩
  exact (heq_x_z x₁ y₀ z₀' hmem₁).trans (heq_x_z x₂' y₁ z₀' hmem₂).symm

private lemma entropy_eq_logb_card_of_const_on_support {α : Type*} [Finite α] (p : PMF α)
    (hconst : ∀ x y : α, x ∈ p.support → y ∈ p.support → p x = p y) :
    ∃ m : ℕ, 1 ≤ m ∧ entropy p = Real.logb 2 (m : ℝ) := by
  classical
  let := Fintype.ofFinite α
  let s : Finset α := Finset.univ.filter fun x => x ∈ p.support
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hs : s.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  have hsum : (s.card : ℝ≥0∞) * p x₀ = 1 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_congr rfl fun x hx => (hconst x x₀ (Finset.mem_filter.mp hx).2 hx₀).symm,
      Finset.sum_subset (Finset.subset_univ s) fun x _ hx => by simpa [s] using hx]
    exact (tsum_fintype (f := fun x => p x)).symm.trans p.tsum_coe
  have hpx₀ : p x₀ = (s.card : ℝ≥0∞)⁻¹ := by
    have hne : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    rw [← ENNReal.mul_left_inj hne (ENNReal.natCast_ne_top _), mul_comm (p x₀), hsum,
      ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)]
  have hp_eq : p = PMF.uniformOfFinset s hs := PMF.ext fun x => by
    by_cases hx : x ∈ s
    · simp [PMF.uniformOfFinset_apply, hx, hconst x x₀ (Finset.mem_filter.mp hx).2 hx₀, hpx₀]
    · simp [PMF.uniformOfFinset_apply, hx, show p x = 0 by simpa [s] using hx]
  exact ⟨s.card, hs.card_pos, hp_eq ▸ entropy_uniformOfFinset s hs⟩

/-- **Three-variable pairwise-independent functional-determination uniformity lemma**
([ZhangYeung1997]): if an entropic vector `h ∈ EntropicRegion n` has three coordinates `i, j, k`
satisfying `h {i} = h {j} = h {k} = c` and
`h ({i} ∪ {j}) = h ({i} ∪ {k}) = h ({j} ∪ {k}) = h ({i} ∪ {j} ∪ {k}) = 2 * c`,
then `c = Real.logb 2 m` for some positive integer `m`. -/
theorem entropic_xor3_eq_logb_nat {n : ℕ} {h : Finset (Fin n) → ℝ} (hh : h ∈ EntropicRegion n)
    {i j k : Fin n} (c : ℝ)
    (hi : h {i} = c) (hj : h {j} = c) (hk : h {k} = c)
    (hij : h ({i} ∪ {j}) = 2 * c) (hik : h ({i} ∪ {k}) = 2 * c)
    (hjk : h ({j} ∪ {k}) = 2 * c) (hijk : h ({i} ∪ {j} ∪ {k}) = 2 * c) :
    ∃ m : ℕ, 1 ≤ m ∧ c = Real.logb 2 (m : ℝ) := by
  rcases hh with ⟨α, hfin, P, rfl⟩
  let P3 : PMF ((α i × α j) × α k) := P.map fun x => ((x i, x j), x k)
  rw [entVec_singleton] at hi hj hk
  rw [Finset.singleton_union, entVec_pair] at hij hik hjk
  rw [Finset.union_assoc, Finset.singleton_union, Finset.singleton_union, entVec_triple] at hijk
  have hP3_ent : entropy P3 = 2 * c :=
    (entropy_map_eq_of_comp P (F := fun x => ((x i, x j), x k))
      (Equiv.prodAssoc (α i) (α j) (α k)).injective fun _ _ => rfl).symm.trans hijk
  have hXY : mutualInfo (P3.map Prod.fst) = 0 := by
    simp only [P3, PMF.map_comp, Function.comp_def, mutualInfo_map]; linarith
  have hXZ : mutualInfo (P3.map fun t => (t.1.1, t.2)) = 0 := by
    simp only [P3, PMF.map_comp, Function.comp_def, mutualInfo_map]; linarith
  have hYZ : mutualInfo (P3.map fun t => (t.1.2, t.2)) = 0 := by
    simp only [P3, PMF.map_comp, Function.comp_def, mutualInfo_map]; linarith
  have hZ : conditionalEntropy P3 = 0 := by
    have h1 := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy P3
    have h2 := mutualInfo_map P (fun x => (x i, x j)) (fun x => x k)
    simp only [P3, PMF.map_comp, Function.comp_def] at h1
    linarith
  have hX : conditionalEntropy (P3.map fun t => ((t.1.2, t.2), t.1.1)) = 0 := by
    have h1 := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy
      (P3.map fun t => ((t.1.2, t.2), t.1.1))
    have h2 := mutualInfo_map P (fun x => (x j, x k)) (fun x => x i)
    have h3 : entropy (P.map fun x => ((x j, x k), x i)) = 2 * c :=
      (entropy_map_eq_of_comp P (F := fun x => ((x i, x j), x k))
        (e := fun t : (α i × α j) × α k => ((t.1.2, t.2), t.1.1))
        (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by cases h; rfl) fun _ _ => rfl).trans hP3_ent
    simp only [P3, PMF.map_comp, Function.comp_def] at h1 ⊢
    linarith
  obtain ⟨m, hm1, hm_eq⟩ := entropy_eq_logb_card_of_const_on_support (P3.map fun t => t.1.1)
    (xor3_pmf_const_on_support P3 hXY hXZ hYZ hZ hX)
  exact ⟨m, hm1, by simpa only [P3, PMF.map_comp, Function.comp_def, hi] using hm_eq⟩

private noncomputable def xor3PMF (n : ℕ) : PMF (Fin n → Bool) :=
  (PMF.uniformOfFintype (Bool × Bool)).map fun q r =>
    if r.val = 0 then q.1 else if r.val = 1 then q.2 else if r.val = 2 then xor q.1 q.2 else false

private lemma xor3PMF_singletons {n : ℕ} (hn : 3 ≤ n) :
    entVec (xor3PMF n) {⟨0, by omega⟩} = 1 ∧
    entVec (xor3PMF n) {⟨1, by omega⟩} = 1 ∧
    entVec (xor3PMF n) {⟨2, by omega⟩} = 1 := by
  have hunif : ∀ f : Bool × Bool → Bool,
      (∀ b : Bool, (Finset.univ.filter fun q : Bool × Bool => f q = b).card = 2) →
      entropy ((PMF.uniformOfFintype (Bool × Bool)).map f) = 1 := fun f hc => by
    have h : (PMF.uniformOfFintype (Bool × Bool)).map f = PMF.uniformOfFintype Bool := by
      ext b
      simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_prod,
        Fintype.card_bool, eq_comm (a := b), ← Finset.sum_filter, Finset.sum_const, hc b,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [h, entropy_uniform, Fintype.card_bool]
    exact Real.logb_self_eq_one (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [entVec_singleton, xor3PMF, PMF.map_comp]
     refine hunif _ ?_
     simp only [Function.comp_def, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
       OfNat.ofNat_ne_one]
     decide)

private lemma xor3PMF_pairs_and_triple {n : ℕ} (hn : 3 ≤ n) :
    entVec (xor3PMF n) ({⟨0, by omega⟩} ∪ {⟨1, by omega⟩}) = 2 ∧
    entVec (xor3PMF n) ({⟨0, by omega⟩} ∪ {⟨2, by omega⟩}) = 2 ∧
    entVec (xor3PMF n) ({⟨1, by omega⟩} ∪ {⟨2, by omega⟩}) = 2 ∧
    entVec (xor3PMF n) ({⟨0, by omega⟩} ∪ {⟨1, by omega⟩} ∪ {⟨2, by omega⟩}) = 2 := by
  have hlog4 : ∀ {β : Type} [Finite β] (f : Bool × Bool → β), Function.Injective f →
      entropy ((PMF.uniformOfFintype (Bool × Bool)).map f) = 2 := fun f hf => by
    rw [entropy_map_of_injective _ hf, entropy_uniform, Fintype.card_prod, Fintype.card_bool]
    real_log [Real.logb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.singleton_union, entVec_pair, xor3PMF, PMF.map_comp]
    refine hlog4 _ ?_
    simp only [Function.comp_def, ↓reduceIte, Nat.one_ne_zero]
    decide
  · rw [Finset.singleton_union, entVec_pair, xor3PMF, PMF.map_comp]
    refine hlog4 _ ?_
    simp only [Function.comp_def, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    decide
  · rw [Finset.singleton_union, entVec_pair, xor3PMF, PMF.map_comp]
    refine hlog4 _ ?_
    simp only [Function.comp_def, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one]
    decide
  · rw [Finset.union_assoc, Finset.singleton_union, Finset.singleton_union, entVec_triple,
      xor3PMF, PMF.map_comp]
    refine hlog4 _ ?_
    simp only [Function.comp_def, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one]
    decide

/-- **Non-closure of the entropic region for all `n ≥ 3`** ([ZhangYeung1997]):
`EntropicRegion n ⊂ AlmostEntropicCone n` ($\Gamma^*_n \subsetneq \overline{\Gamma^*_n}$),
witnessed by `(1 / 2) • entVec (xor3PMF n)`. -/
theorem entropicRegion_ssubset_almostEntropic {n : ℕ} (hn : 3 ≤ n) :
    EntropicRegion n ⊂ AlmostEntropicCone n := by
  refine ⟨subset_closure, fun hsub => ?_⟩
  let h : Finset (Fin n) → ℝ := (1 / 2 : ℝ) • entVec (xor3PMF n)
  have hh_ent : h ∈ EntropicRegion n := hsub <|
    almostEntropicCone_smul_mem (by norm_num)
      (subset_closure ⟨fun _ => Bool, inferInstance, xor3PMF n, rfl⟩)
  obtain ⟨hs0, hs1, hs2⟩ := xor3PMF_singletons hn
  obtain ⟨hp01, hp02, hp12, ht012⟩ := xor3PMF_pairs_and_triple hn
  obtain ⟨m, hm1, hm_log⟩ := entropic_xor3_eq_logb_nat hh_ent
    (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (k := ⟨2, by omega⟩) (1 / 2)
    (by simp [h, hs0]) (by simp [h, hs1]) (by simp [h, hs2])
    (by simp only [h, Pi.smul_apply, smul_eq_mul, hp01]; norm_num)
    (by simp only [h, Pi.smul_apply, smul_eq_mul, hp02]; norm_num)
    (by simp only [h, Pi.smul_apply, smul_eq_mul, hp12]; norm_num)
    (by simp only [h, Pi.smul_apply, smul_eq_mul, ht012]; norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm2 : m ^ 2 = 2 := by
    exact_mod_cast (by real_log [Real.logb, hm_log] : (m : ℝ) ^ (2 : ℕ) = 2)
  rcases m with _ | _ | m <;> nlinarith

end NonClosure

/-! ### Section 2: Kaced–Romashchenko (2013) Essentially Conditional Ingleton `(I5')` -/

section ConditionalIngleton

/-- **Conditional Ingleton inequality `(I5')` on `AlmostEntropicCone n`**
([KacedRomashchenko2013], `arXiv:1207.5742v4`, §III-B, Corollary 1 `(I5')`, p. 8):
every `h ∈ AlmostEntropicCone n` satisfying `I(C; D | A) = 0` and `I(A; C | D) = 0` obeys
Ingleton's inequality `0 ≤ ingletonExpr h C D A B`. -/
theorem ingleton_of_condMutualInfo_eq_zero {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n))
    (h1 : vecCondMutualInfo h C D A = 0) (h2 : vecCondMutualInfo h A C D = 0) :
    0 ≤ ingletonExpr h C D A B := by
  by_contra hneg
  push Not at hneg
  obtain ⟨s, hs⟩ := exists_nat_gt (vecCondMutualInfo h A D C / (-ingletonExpr h C D A B))
  have hm := matusFirst_ineq_almostEntropic s hh A B C D
  rw [matusFirstExpr, h1, h2] at hm
  have := (div_lt_iff₀ (by linarith : 0 < -ingletonExpr h C D A B)).mp hs
  linarith

private noncomputable def krClaim5BasePMF (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    PMF (Fin 4) :=
  PMF.ofFintype
    (fun k : Fin 4 =>
      match k.val with
      | 0 => ENNReal.ofReal (1 / 2 - ε)
      | 1 => ENNReal.ofReal (1 / 2 - ε)
      | 2 => ENNReal.ofReal ε
      | _ => ENNReal.ofReal ε)
    (by
      rw [Fin.sum_univ_four]
      change ENNReal.ofReal (1 / 2 - ε) + ENNReal.ofReal (1 / 2 - ε) +
        ENNReal.ofReal ε + ENNReal.ofReal ε = 1
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) hε0.le,
        ← ENNReal.ofReal_add (by linarith) hε0.le,
        show (1 / 2 - ε) + (1 / 2 - ε) + ε + ε = 1 by ring, ENNReal.ofReal_one])

private def krClaim5Tuple {n : ℕ} (k : Fin 4) (r : Fin n) : Bool :=
  match k.val with
  | 0 => false
  | 1 => r.val = 0 ∨ r.val = 3
  | 2 => r.val = 1 ∨ r.val = 2
  | _ => r.val = 0 ∨ r.val = 1

private noncomputable def krClaim5PMF {n : ℕ} (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    PMF (Fin n → Bool) :=
  (krClaim5BasePMF ε hε0 hε1).map krClaim5Tuple

private lemma krClaim5Base_apply (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (krClaim5BasePMF ε hε0 hε1 0).toReal = 1 / 2 - ε ∧
    (krClaim5BasePMF ε hε0 hε1 1).toReal = 1 / 2 - ε ∧
    (krClaim5BasePMF ε hε0 hε1 2).toReal = ε ∧
    (krClaim5BasePMF ε hε0 hε1 3).toReal = ε :=
  ⟨ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
   ENNReal.toReal_ofReal hε0.le, ENNReal.toReal_ofReal hε0.le⟩

private lemma entropy_krClaim5_map {β : Type*} [Fintype β] [DecidableEq β]
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (f : Fin 4 → β) :
    entropy ((krClaim5BasePMF ε hε0 hε1).map f) =
      (∑ y : β, Real.negMulLog (∑ k : Fin 4,
        if f k = y then (krClaim5BasePMF ε hε0 hε1 k).toReal else 0)) / Real.log 2 := by
  rw [entropy_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun k _ => by split_ifs <;> simp [PMF.apply_ne_top]]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eq_comm (a := y)]
  split_ifs <;> simp

private lemma krClaim5_info_identities {n : ℕ} (hn : 4 ≤ n) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let h := entVec (krClaim5PMF (n := n) ε hε0 hε1)
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let i3 : Fin n := ⟨3, by omega⟩
    vecCondMutualInfo h {i2} {i3} {i0} = 0 ∧
    ingletonExpr h {i2} {i3} {i0} {i1} =
      -((Real.negMulLog (1 - ε) + Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2)) /
        Real.log 2) ∧
    vecCondMutualInfo h {i0} {i2} {i3} =
      (2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2 - ε)) /
        Real.log 2 := by
  intro h i0 i1 i2 i3
  obtain ⟨h0, h1, h2, h3⟩ := krClaim5Base_apply ε hε0 hε1
  have hs (a : Fin n) := (rfl : h {a} = _).trans <|
    (entVec_singleton _ a).trans <| (congrArg entropy (PMF.map_comp ..)).trans
      (entropy_krClaim5_map ε hε0 hε1 _)
  have hp (a b : Fin n) := (rfl : h ({a} ∪ {b}) = _).trans <|
    (congrArg (entVec _) (Finset.singleton_union ..)).trans <| (entVec_pair _ a b).trans <|
      (congrArg entropy (PMF.map_comp ..)).trans (entropy_krClaim5_map ε hε0 hε1 _)
  have ht (a b c : Fin n) := (rfl : h ({a} ∪ {b} ∪ {c}) = _).trans <|
    (congrArg (entVec _) (by rw [Finset.union_assoc, Finset.singleton_union,
      Finset.singleton_union] : {a} ∪ {b} ∪ {c} = {a, b, c})).trans <|
      (entVec_triple _ a b c).trans <| (congrArg entropy (PMF.map_comp ..)).trans
        (entropy_krClaim5_map ε hε0 hε1 _)
  have hICDA : vecCondMutualInfo h {i2} {i3} {i0} = 0 := by
    rw [vecCondMutualInfo, hp, hp, hs, ht]
    simp [Fintype.sum_prod_type, Fin.sum_univ_four, krClaim5Tuple, i0, i2, i3, h0, h1, h2, h3,
      Real.negMulLog_zero]
    ring
  have hICDB : vecCondMutualInfo h {i2} {i3} {i1} = 0 := by
    rw [vecCondMutualInfo, hp, hp, hs, ht]
    simp [Fintype.sum_prod_type, Fin.sum_univ_four, krClaim5Tuple, i1, i2, i3, h0, h1, h2, h3,
      Real.negMulLog_zero]
    ring
  have hI01 : vecMutualInfo h {i0} {i1} = 0 := by
    rw [vecMutualInfo, hs, hs, hp]
    simp [Fintype.sum_prod_type, Fin.sum_univ_four, krClaim5Tuple, i0, i1, h0, h1, h2, h3,
      Real.negMulLog, show ε + ε = 2 * ε by ring,
      show 2⁻¹ - ε + (2⁻¹ - ε) = 2 * (2⁻¹ - ε) by ring,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hε0.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : (2⁻¹ - ε : ℝ) ≠ 0)]
    ring
  refine ⟨hICDA, ?_, ?_⟩
  · rw [ingletonExpr, hICDA, hICDB, hI01, vecMutualInfo, hs, hs, hp]
    simp [Fintype.sum_prod_type, Fin.sum_univ_four, krClaim5Tuple, i2, i3, h0, h1, h2, h3,
      Real.negMulLog_zero, show (2⁻¹ - ε) + (2⁻¹ - ε) + ε = 1 - ε by ring]
    ring
  · rw [vecCondMutualInfo, Finset.union_comm {i0} {i3}, hp, hp, hs, ht]
    simp [Fintype.sum_prod_type, Fin.sum_univ_four, krClaim5Tuple, i0, i2, i3, h0, h1, h2, h3,
      Real.negMulLog_zero]
    ring

private lemma krClaim5_log_bounds (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ε * Real.log 2 - 3 * ε ^ 2 ≤
      Real.negMulLog (1 - ε) + Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2) ∧
    0 ≤ 2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2 - ε) ∧
    2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2 - ε) ≤
      4 * ε ^ 2 := by
  have hlog_p : Real.log (2⁻¹ + ε) = Real.log (1 + 2 * ε) - Real.log 2 := by
    rw [show (2⁻¹ : ℝ) + ε = (1 + 2 * ε) / 2 by ring, Real.log_div (by linarith) (by norm_num)]
  have hlog_m : Real.log (2⁻¹ - ε) = Real.log (1 - 2 * ε) - Real.log 2 := by
    rw [show (2⁻¹ : ℝ) - ε = (1 - 2 * ε) / 2 by ring, Real.log_div (by linarith) (by norm_num)]
  have hle1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - ε)
  have hle2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * ε)
  have hle3 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - 2 * ε)
  simp only [Real.negMulLog, hlog_p, hlog_m, one_div, Real.log_inv]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hle1 (by linarith : 0 ≤ 1 - ε),
      mul_le_mul_of_nonneg_left hle2 (by linarith : 0 ≤ 2⁻¹ + ε)]
  · nlinarith [mul_le_mul_of_nonneg_left
        (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + 2 * ε)) (by linarith : 0 ≤ 2⁻¹ + ε),
      mul_le_mul_of_nonneg_left
        (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - 2 * ε)) (by linarith : 0 ≤ 2⁻¹ - ε),
      mul_inv_cancel₀ (show (1 + 2 * ε : ℝ) ≠ 0 by linarith),
      mul_inv_cancel₀ (show (1 - 2 * ε : ℝ) ≠ 0 by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left hle2 (by linarith : 0 ≤ 2⁻¹ + ε),
      mul_le_mul_of_nonneg_left hle3 (by linarith : 0 ≤ 2⁻¹ - ε)]

/-- **Non-relaxability of conditional Ingleton `(I5')` on `EntropicRegion n`**
([KacedRomashchenko2013], `arXiv:1207.5742v4`, §IV-A, Theorem 3 & Claim 5, eq. (9), pp. 9, 11):
for every `n ≥ 4` and all real multipliers `l₁ l₂ : ℝ`, there exists `h ∈ EntropicRegion n`
violating the linear relaxation `0 ≤ □(C, D; A, B) + l₁ · I(C; D | A) + l₂ · I(A; C | D)`. -/
theorem ingleton_condMutualInfo_not_relaxable {n : ℕ} (hn : 4 ≤ n) (l₁ l₂ : ℝ) :
    ∃ h ∈ EntropicRegion n,
      ingletonExpr h {⟨2, by omega⟩} {⟨3, by omega⟩} {⟨0, by omega⟩} {⟨1, by omega⟩} +
        l₁ * vecCondMutualInfo h {⟨2, by omega⟩} {⟨3, by omega⟩} {⟨0, by omega⟩} +
        l₂ * vecCondMutualInfo h {⟨0, by omega⟩} {⟨2, by omega⟩} {⟨3, by omega⟩} < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := 3 + 4 * |l₂|
  let ε : ℝ := min (1 / 4) (Real.log 2 / (2 * c))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hlog2 (by positivity))
  have hε1 : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨entVec (krClaim5PMF (n := n) ε hε0 hε1),
    ⟨fun _ => Bool, inferInstance, krClaim5PMF ε hε0 hε1, rfl⟩, ?_⟩
  obtain ⟨hICDA, hIng, hIACD⟩ := krClaim5_info_identities hn ε hε0 hε1
  obtain ⟨hLB, hNN, hUB⟩ := krClaim5_log_bounds ε hε0 hε1
  rw [hICDA, hIng, hIACD, mul_zero, add_zero]
  set A := Real.negMulLog (1 - ε) + Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2)
  set B := 2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2 - ε)
  have hmul_c : (3 + 4 * |l₂|) * ε ≤ Real.log 2 / 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mp
      (min_le_right (1 / 4 : ℝ) (Real.log 2 / (2 * c)))]
  have hl2_le : l₂ * B ≤ |l₂| * (4 * ε ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self l₂) hNN).trans
      (mul_le_mul_of_nonneg_left hUB (abs_nonneg l₂))
  rw [show -(A / Real.log 2) + l₂ * (B / Real.log 2) = (-A + l₂ * B) / Real.log 2 by ring]
  exact div_neg_of_neg_of_pos (by nlinarith [mul_le_mul_of_nonneg_right hmul_c hε0.le]) hlog2

end ConditionalIngleton

/-! ### Section 3: Chan–Yeung (2002) Group Density & Linear-Inequality Equivalence -/

section ChanYeungDensity

private def permCoordStab {n N : ℕ} {α : Fin n → Type} (x₀ : Fin N → ∀ i, α i) (i : Fin n) :
    Subgroup (Equiv.Perm (Fin N)) where
  carrier := {π | ∀ t, x₀ (π t) i = x₀ t i}
  mul_mem' h1 h2 t := by rw [Equiv.Perm.mul_apply, h1, h2]
  one_mem' _ := rfl
  inv_mem' {π} h t := by simpa using (h (π⁻¹ t)).symm

private def margCount {n : ℕ} {α : Fin n → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (count : (∀ i, α i) → ℕ) (S : Finset (Fin n)) (v : ∀ i : ↥S, α i) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x : ∀ i, α i => S.restrict x = v), count x

private lemma margCount_sum {n : ℕ} {α : Fin n → Type} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {N : ℕ} (count : (∀ i, α i) → ℕ) (hsum : ∑ x, count x = N)
    (S : Finset (Fin n)) : ∑ v : ∀ i : ↥S, α i, margCount count S v = N :=
  (Finset.sum_fiberwise_of_maps_to (g := S.restrict) (fun _ _ => Finset.mem_univ _) count).trans
    hsum

private lemma fiber_card_restrict_eq_margCount {n N : ℕ} {α : Fin n → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {count : (∀ i, α i) → ℕ} {x₀ : Fin N → ∀ i, α i} (hx₀ : x₀ ∈ typeClass N count)
    (S : Finset (Fin n)) (v : ∀ i : ↥S, α i) :
    (Finset.univ.filter fun t : Fin N => S.restrict (x₀ t) = v).card = margCount count S v := by
  rw [Finset.card_eq_sum_card_fiberwise (f := x₀)
    (t := Finset.univ.filter fun x : ∀ i, α i => S.restrict x = v)
    (fun _ ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← mem_typeClass_iff.mp hx₀ x]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact (Finset.mem_filter.mp hx).2

private lemma card_quotient_permCoordStab_eq_typeClass {n N : ℕ} {α : Fin n → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {count : (∀ i, α i) → ℕ} {x₀ : Fin N → ∀ i, α i} (hx₀ : x₀ ∈ typeClass N count)
    (S : Finset (Fin n)) :
    let K : Subgroup (Equiv.Perm (Fin N)) := ⨅ i ∈ S, permCoordStab x₀ i
    Nat.card (Equiv.Perm (Fin N) ⧸ K) = (typeClass N (margCount count S)).card := by
  classical
  intro K
  have hmemK : ∀ π : Equiv.Perm (Fin N),
      π ∈ K ↔ ∀ t, S.restrict (x₀ (π t)) = S.restrict (x₀ t) := fun π => by
    simp only [K, Subgroup.mem_iInf, permCoordStab, Subgroup.mem_mk, funext_iff, Finset.restrict]
    exact ⟨fun h t i => h i.val i.property t, fun h i hi t => h t ⟨i, hi⟩⟩
  let Φ : Equiv.Perm (Fin N) → ↥(typeClass N (margCount count S)) := fun π =>
    ⟨fun t => S.restrict (x₀ (π⁻¹ t)), mem_typeClass_iff.mpr fun v =>
      (Finset.card_bij (fun t _ => π⁻¹ t)
        (fun _ ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ _ _ h => π⁻¹.injective h)
        (fun t ht => ⟨π t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp ht).2⟩, π.symm_apply_apply t⟩)).trans
        (fiber_card_restrict_eq_margCount hx₀ S v)⟩
  let f : Equiv.Perm (Fin N) ⧸ K → ↥(typeClass N (margCount count S)) :=
    Quotient.lift Φ fun _ π₂ hrel => Subtype.ext <| funext fun t => by
      simpa [Φ, Equiv.Perm.mul_apply] using
        (hmemK _).mp (QuotientGroup.leftRel_apply.mp hrel) (π₂⁻¹ t)
  have hf_inj : Function.Injective f := fun q₁ q₂ h =>
    Quotient.inductionOn₂ q₁ q₂ (fun _ π₂ h => Quotient.sound <|
      (QuotientGroup.leftRel_apply ..).mpr <| (hmemK _).mpr fun t => by
        simpa [f, Φ, Equiv.Perm.mul_apply] using congrFun (congrArg Subtype.val h) (π₂ t)) h
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ => by
    let e : ∀ v, {t : Fin N // y t = v} ≃ {t : Fin N // S.restrict (x₀ t) = v} := fun v =>
      Classical.choice <| Fintype.card_eq.mp <| by
        rw [Fintype.card_subtype, Fintype.card_subtype, mem_typeClass_iff.mp hy v,
          fiber_card_restrict_eq_margCount hx₀ S v]
    let σ : Equiv.Perm (Fin N) :=
      (Equiv.sigmaFiberEquiv y).symm.trans
        ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv fun t => S.restrict (x₀ t)))
    refine ⟨Quotient.mk _ σ⁻¹, Subtype.ext <| funext fun t => ?_⟩
    change S.restrict (x₀ ((σ⁻¹)⁻¹ t)) = y t
    rw [inv_inv]
    exact (e (y t) ⟨t, rfl⟩).property
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_coe]

private lemma groupEntVec_permCoordStab_eq_logb_typeClass {n N : ℕ} {α : Fin n → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {count : (∀ i, α i) → ℕ} {x₀ : Fin N → ∀ i, α i} (hx₀ : x₀ ∈ typeClass N count)
    (S : Finset (Fin n)) :
    groupEntVec (Equiv.Perm (Fin N)) (permCoordStab x₀) S =
      Real.logb 2 ((typeClass N (margCount count S)).card : ℝ) := by
  simp only [groupEntVec, Subgroup.index_eq_card, card_quotient_permCoordStab_eq_typeClass hx₀ S]

private lemma empiricalPMF_map_restrict {n N : ℕ} {α : Fin n → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (hN : 0 < N)
    (count : (∀ i, α i) → ℕ) (hsum : ∑ x, count x = N) (S : Finset (Fin n)) :
    (empiricalPMF N hN count hsum).map S.restrict =
      empiricalPMF N hN (margCount count S) (margCount_sum count hsum S) := by
  ext v
  simp only [PMF.map_apply, tsum_fintype, empiricalPMF_apply, margCount, eq_comm (a := v)]
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← Finset.sum_div]
  simp

private lemma abs_groupEntVec_div_sub_entVec_le {n N : ℕ} {α : Fin n → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (hN : 0 < N)
    (count : (∀ i, α i) → ℕ) (hsum : ∑ x, count x = N)
    {x₀ : Fin N → ∀ i, α i} (hx₀ : x₀ ∈ typeClass N count) (S : Finset (Fin n)) :
    |(N : ℝ)⁻¹ * groupEntVec (Equiv.Perm (Fin N)) (permCoordStab x₀) S -
        entVec (empiricalPMF N hN count hsum) S| ≤
      (Fintype.card (∀ i : ↥S, α i) : ℝ) * Real.logb 2 (N + 1 : ℝ) / (N : ℝ) := by
  let P := empiricalPMF N hN (margCount count S) (margCount_sum count hsum S)
  let d : ℝ := Fintype.card (∀ i : ↥S, α i)
  rw [groupEntVec_permCoordStab_eq_logb_typeClass hx₀ S,
    show entVec (empiricalPMF N hN count hsum) S = entropy P by
      simp only [entVec, empiricalPMF_map_restrict, P]]
  have hsand := typeClass_entropy_sandwich N hN (margCount count S) (margCount_sum count hsum S)
  dsimp only at hsand
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcard_pos : (0 : ℝ) < ((typeClass N (margCount count S)).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hsand.1
  have hlog_u : Real.logb 2 ((typeClass N (margCount count S)).card : ℝ) ≤ (N : ℝ) * entropy P := by
    real_log [Real.logb, hsand.2]
  have hlog_l : -(d * Real.logb 2 (N + 1 : ℝ)) + (N : ℝ) * entropy P ≤
      Real.logb 2 ((typeClass N (margCount count S)).card : ℝ) := by
    real_log [Real.logb, hsand.1]
  have hlogN_nn : 0 ≤ Real.logb 2 (N + 1 : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  refine abs_le.mpr ⟨le_of_mul_le_mul_left ?_ hNpos, le_of_mul_le_mul_left ?_ hNpos⟩ <;>
    (field_simp [hNpos.ne']
     linarith [show 0 ≤ d * Real.logb 2 (N + 1 : ℝ) by positivity])

private lemma tendsto_logb_add_one_div (c : ℝ) :
    Tendsto (fun k : ℕ => c * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ))
      atTop (nhds 0) := by
  have hlog : ∀ k : ℕ, 0 ≤ Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ∧
      Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ≤
        2 / (Real.log 2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) := fun k => by
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) (by linarith), ?_⟩
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) by positivity)
    have h3 : Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
          Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ)]⟩
    have hln : Real.log (((k + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      real_log [h1, h3]
    rw [Real.logb, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
      mul_le_mul_of_nonneg_right hln
        (by positivity : 0 ≤ Real.log 2 * Real.sqrt ((k + 1 : ℕ) : ℝ))]
  simpa [mul_div_assoc] using (tendsto_const_nhds (x := c)).mul <|
    squeeze_zero (fun k => (hlog k).1) (fun k => (hlog k).2) <| by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul <|
        tendsto_inv_atTop_zero.comp <| (Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul_atTop
          (Real.log_pos (by norm_num))

/-- **Chan–Yeung Group-Characterizable Approximation Theorem** ([ChanYeung2002], §IV, Theorem 4.1,
pp. 1993–1994): for every `h ∈ EntropicRegion n`, there exists a sequence of group-characterizable
entropy vectors `g : ℕ → (Finset (Fin n) → ℝ)` with `g k ∈ GroupCharacterizableRegion n` such that
`((k + 1 : ℕ) : ℝ)⁻¹ • g k → h` as `k → ∞`. -/
theorem entropicRegion_approx_groupCharacterizable {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) :
    ∃ g : ℕ → (Finset (Fin n) → ℝ),
      (∀ k, g k ∈ GroupCharacterizableRegion n) ∧
      Tendsto (fun k => (((k + 1 : ℕ) : ℝ)⁻¹) • g k) atTop (nhds h) := by
  classical
  rcases hh with ⟨α, hfin, P, rfl⟩
  let := fun i => Fintype.ofFinite (α i)
  obtain ⟨ω₀, _⟩ := P.support_nonempty
  let count : ℕ → (∀ i, α i) → ℕ := fun k => roundCount P ω₀ (k + 1)
  have hsum : ∀ k, ∑ ω, count k ω = k + 1 := fun k => roundCount_sum P ω₀ (k + 1)
  let x₀ : ∀ k, Fin (k + 1) → ∀ i, α i :=
    fun k => Classical.choose (typeClass_nonempty (k + 1) (count k) (hsum k))
  let g : ℕ → (Finset (Fin n) → ℝ) := fun k =>
    groupEntVec (Equiv.Perm (Fin (k + 1))) (permCoordStab (x₀ k))
  refine ⟨g, fun k => ⟨Equiv.Perm (Fin (k + 1)), inferInstance, inferInstance,
    permCoordStab (x₀ k), rfl⟩, tendsto_pi_nhds.mpr fun S => ?_⟩
  let Q : ℕ → PMF (∀ i, α i) := fun k => empiricalPMF (k + 1) (Nat.succ_pos k) (count k) (hsum k)
  have hsum_v : ∀ (μ : PMF (∀ i, α i)) (v : ∀ i : ↥S, α i),
      (μ.map S.restrict v).toReal =
        ∑ x ∈ Finset.univ.filter (fun x : ∀ i, α i => S.restrict x = v), (μ x).toReal :=
    fun μ v => by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]]
      simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, eq_comm (a := v), ← Finset.sum_filter]
  have hQ_tend : Tendsto (fun k => entVec (Q k) S) atTop (nhds (entVec P S)) := by
    simp_rw [entVec, entropy_eq_sum]
    exact (tendsto_finsetSum _ fun v _ => Real.continuous_negMulLog.continuousAt.tendsto.comp <| by
      simp_rw [hsum_v]
      exact tendsto_finsetSum _ fun x _ => tendsto_empiricalPMF_roundCount P ω₀ x).div_const _
  have hdiff_tend : Tendsto (fun k => (((k + 1 : ℕ) : ℝ)⁻¹) * g k S - entVec (Q k) S)
      atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      simpa only [sub_zero, Real.norm_eq_abs] using squeeze_zero (fun _ => abs_nonneg _)
        (fun k => abs_groupEntVec_div_sub_entVec_le (Nat.succ_pos k) (count k) (hsum k)
          (Classical.choose_spec (typeClass_nonempty (k + 1) (count k) (hsum k))) S)
        (tendsto_logb_add_one_div (Fintype.card (∀ i : ↥S, α i) : ℝ))
  simpa [Pi.smul_apply, smul_eq_mul] using hdiff_tend.add hQ_tend

/-- **Chan–Yeung Cone Closure Theorem** ([ChanYeung2002], §IV, Corollary 4.1, p. 1994):
the closure of the nonnegative cone generated by `GroupCharacterizableRegion n` equals
`AlmostEntropicCone n`. -/
theorem closure_cone_groupCharacterizable_eq_almostEntropic (n : ℕ) :
    closure {h : Finset (Fin n) → ℝ |
      ∃ c : ℝ, 0 ≤ c ∧ ∃ g ∈ GroupCharacterizableRegion n, h = c • g} =
      AlmostEntropicCone n := by
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_minimal ?_ isClosed_closure)
  · rintro h ⟨c, hc, g, hg, rfl⟩
    exact almostEntropicCone_smul_mem hc (subset_closure (groupCharacterizable_subset_entropic hg))
  · intro h hh
    obtain ⟨g, hg, htend⟩ := entropicRegion_approx_groupCharacterizable hh
    exact mem_closure_of_tendsto htend <| Eventually.of_forall fun k =>
      ⟨((k + 1 : ℕ) : ℝ)⁻¹, by positivity, g k, hg k, rfl⟩

/-- **Chan–Yeung Linear-Inequality Equivalence on `AlmostEntropicCone n`** ([ChanYeung2002], §V,
eqs. (21)–(25), p. 1994): a homogeneous linear inequality `0 ≤ ∑ S, c S * h S` holds for all
group-characterizable vectors `g ∈ GroupCharacterizableRegion n` if and only if it holds for all
almost-entropic vectors `h ∈ AlmostEntropicCone n`. -/
theorem linear_ineq_groupCharacterizable_iff_almostEntropic {n : ℕ}
    (c : Finset (Fin n) → ℝ) :
    (∀ g ∈ GroupCharacterizableRegion n, 0 ≤ ∑ S : Finset (Fin n), c S * g S) ↔
      (∀ h ∈ AlmostEntropicCone n, 0 ≤ ∑ S : Finset (Fin n), c S * h S) := by
  refine ⟨fun hgrp h hh => ?_,
    fun halm g hg => halm g (subset_closure (groupCharacterizable_subset_entropic hg))⟩
  rw [← closure_cone_groupCharacterizable_eq_almostEntropic n] at hh
  refine closure_minimal (fun v hv => ?_)
    (isClosed_le continuous_const
      (continuous_finsetSum _ fun S _ => continuous_const.mul (continuous_apply S))) hh
  rcases hv with ⟨t, ht, g, hg, rfl⟩
  change 0 ≤ ∑ S : Finset (Fin n), c S * (t • g) S
  simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum] using
    mul_nonneg ht (hgrp g hg)

/-- **Chan–Yeung Linear-Inequality Equivalence on `EntropicRegion n`** ([ChanYeung2002], §V,
eqs. (21)–(25), p. 1994): a homogeneous linear inequality `0 ≤ ∑ S, c S * h S` holds for all
group-characterizable vectors `g ∈ GroupCharacterizableRegion n` if and only if it holds for all
entropic vectors `h ∈ EntropicRegion n`. -/
theorem linear_ineq_groupCharacterizable_iff_entropic {n : ℕ}
    (c : Finset (Fin n) → ℝ) :
    (∀ g ∈ GroupCharacterizableRegion n, 0 ≤ ∑ S : Finset (Fin n), c S * g S) ↔
      (∀ h ∈ EntropicRegion n, 0 ≤ ∑ S : Finset (Fin n), c S * h S) :=
  ⟨fun hgrp h hh => (linear_ineq_groupCharacterizable_iff_almostEntropic c).mp hgrp h
      (subset_closure hh),
   fun hent g hg => hent g (groupCharacterizable_subset_entropic hg)⟩

end ChanYeungDensity

end Cslib.Probability.PMF
