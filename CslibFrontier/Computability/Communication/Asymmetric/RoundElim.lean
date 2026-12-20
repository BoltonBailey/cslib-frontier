/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Asymmetric.Protocol
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.SuppCases

/-!
# Deterministic and information-theoretic distributional Round Elimination Lemmas

This module formalizes the exact deterministic Round Elimination Lemmas
(`det_round_elim_alice_prefix`, `det_round_elim_bob`) and the information-theoretic distributional
Round Elimination Lemmas (`dist_round_elim_alice_prefix`, `dist_round_elim_bob`) of
[Sen and Venkatesh, Section 4.1, Lemma 4][SenVenkatesh2008], strengthening
[Miltersen, Nisan, Safra and Wigderson, Section 4.1, Lemma 11][MiltersenNisanSafraWigderson1998].

Using the exact KL chain rule on `k`-fold i.i.d. distributions conditioned on an `a`-bit message,
Pinsker's inequality (`Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div`), and
statistical-distance score bounds (`Cslib.Probability.PMF.abs_sum_mul_sub_le_of_nonneg`),
eliminating an `a`-bit Alice message on `aliceElimPrefix k f` (or a `b`-bit Bob message on
`bobElim k f`) adds distributional error at most `√(a * Real.log 2 / (2 * k))`.

## Main definitions

* `Cslib.Communication.PrefixBobInput`, `Cslib.Communication.aliceElimPrefix`,
  `Cslib.Communication.bobElim`: `k`-fold selection problems.
* `Cslib.Communication.aliceElimDist`, `Cslib.Communication.bobElimDist`: `k`-fold selection
  distributions.

## Main results

* `Cslib.Communication.det_round_elim_alice_prefix`, `Cslib.Communication.det_round_elim_bob`:
  zero-error deterministic Round Elimination Lemmas.
* `Cslib.Communication.dist_round_elim_alice_prefix`, `Cslib.Communication.dist_round_elim_bob`:
  information-theoretic distributional Round Elimination Lemmas.

## References

* [P. B. Miltersen, N. Nisan, S. Safra, A. Wigderson, *On Data Structures and Asymmetric
  Communication Complexity*][MiltersenNisanSafraWigderson1998]
* [P. Sen, S. Venkatesh, *Lower Bounds for Predecessor Searching in the Cell Probe
  Model*][SenVenkatesh2008]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF

/-- Bob's input type in the `k`-fold Alice-prefix selection problem `aliceElimPrefix k f`:
an index `i : Fin k`, a prefix `prev : (j : Fin k) → j < i → X`, and an input `y : Y`. -/
abbrev PrefixBobInput (k : ℕ) (X Y : Type*) : Type _ :=
  (i : Fin k) × ((j : Fin k) → j < i → X) × Y

/-- The `k`-fold Alice-prefix selection problem `f^(k, A)`
[Miltersen, Nisan, Safra and Wigderson, Section 4.1][MiltersenNisanSafraWigderson1998]: Alice holds
`x : Fin k → X`, Bob holds `⟨i, prev, y⟩`, output is `f (x i) y`. -/
@[expose]
def aliceElimPrefix {X Y Z : Type*} (k : ℕ) (f : X → Y → Z)
    (x : Fin k → X) : PrefixBobInput k X Y → Z
  | ⟨i, _, y⟩ => f (x i) y

/-- The `k`-fold Bob-selection problem `f^(k, B)`: Alice holds `(i, x) : Fin k × X`, Bob holds
`y : Fin k → Y`, output is `f x (y i)`. -/
@[expose]
def bobElim {X Y Z : Type*} (k : ℕ) (f : X → Y → Z)
    (axIn : Fin k × X) (y : Fin k → Y) : Z :=
  f axIn.2 (y axIn.1)

/-! ### Exact deterministic Round Elimination -/

/-- **Exact deterministic Alice-first Round Elimination**: if `2 ^ a ≤ k` and a `(t + 1)`-round
Alice-first `AsymProto` computes `aliceElimPrefix k f` on every consistent input pair, then there
is a `t`-round Bob-first `AsymProto` computing `f` with zero error. -/
theorem det_round_elim_alice_prefix {X Y Z : Type*} [Nonempty X] {a b t k : ℕ}
    (hk : 2 ^ a ≤ k) (f : X → Y → Z)
    (P : AsymProto (Fin k → X) (PrefixBobInput k X Y) Z a b (t + 1) true)
    (hP : ∀ (x : Fin k → X) (i : Fin k) (y : Y),
      P.run x ⟨i, fun j _ => x j, y⟩ = f (x i) y) :
    ∃ P' : AsymProto X Y Z a b t false, ∀ x y, P'.run x y = f x y := by
  classical
  cases P with
  | output z =>
      exact ⟨.output z, fun x y => by
        simpa using hP (fun _ => x) ⟨0, lt_of_lt_of_le (Nat.two_pow_pos a) hk⟩ y⟩
  | alice send next =>
      let reach (r : ℕ) (p : Fin k → X) : Finset (BitString a) :=
        univ.filter fun m => ∃ full : Fin k → X,
          (∀ j : Fin k, j.val < r → full j = p j) ∧ send full = m
      have hmem (r) (p) : send p ∈ reach r p := mem_filter.mpr ⟨mem_univ _, p, fun _ _ => rfl, rfl⟩
      by_contra hno
      obtain ⟨x₀⟩ := ‹Nonempty X›
      have hbuild : ∀ r ≤ k, ∃ p : Fin k → X, (reach r p).card + r ≤ 2 ^ a := by
        intro r hr
        induction r with
        | zero =>
            exact ⟨fun _ => x₀, by simpa [BitString] using card_le_univ (reach 0 fun _ => x₀)⟩
        | succ r ih =>
            obtain ⟨p, hp⟩ := ih (by omega)
            have ⟨xBad, hxBad⟩ : ∃ xBad : X, ∀ full : Fin k → X,
                (∀ j : Fin k, j.val < r → full j = p j) →
                full ⟨r, hr⟩ = xBad → send full ≠ send p := by
              by_contra hall
              push Not at hall
              choose ext hext using hall
              refine hno ⟨(next (send p)).comap ext fun y => ⟨⟨r, hr⟩, fun j _ => p j, y⟩,
                fun x y => ?_⟩
              simpa only [AsymProto.run_comap, AsymProto.run_alice, (hext x).2.2, (hext x).2.1,
                show (fun j (_ : j < ⟨r, hr⟩) => ext x j) = (fun j _ => p j) from
                  funext fun j => funext fun hj => (hext x).1 j hj] using hP (ext x) ⟨r, hr⟩ y
            let p' := Function.update p ⟨r, hr⟩ xBad
            have hsub : reach (r + 1) p' ⊆ (reach r p).erase (send p) := by
              intro m hm
              rcases (mem_filter.mp hm).2 with ⟨full, hfull, rfl⟩
              have hpref : ∀ j : Fin k, j.val < r → full j = p j := fun j hj => by
                simpa [p', Fin.ne_of_lt (show j < ⟨r, hr⟩ from hj)] using hfull j (by omega)
              exact mem_erase.mpr
                ⟨hxBad full hpref (by simpa [p'] using hfull ⟨r, hr⟩ (Nat.lt_succ_self r)),
                  mem_filter.mpr ⟨mem_univ _, full, hpref, rfl⟩⟩
            have := lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem (hmem r p))
            exact ⟨p', by omega⟩
      obtain ⟨p, hp⟩ := hbuild k le_rfl
      have := Finset.card_pos.mpr ⟨send p, hmem k p⟩
      omega

/-- **Exact deterministic Bob-first Round Elimination**: if `2 ^ b ≤ k` and a `(t + 1)`-round
Bob-first `AsymProto` computes `bobElim k f`, then there is a `t`-round Alice-first `AsymProto`
computing `f` with zero error. Obtained directly from `det_round_elim_alice_prefix` via
`AsymProto.swapPlayers`. -/
theorem det_round_elim_bob {X Y Z : Type*} [Nonempty Y] {a b t k : ℕ}
    (hk : 2 ^ b ≤ k) (f : X → Y → Z)
    (P : AsymProto (Fin k × X) (Fin k → Y) Z a b (t + 1) false)
    (hP : ∀ (i : Fin k) (x : X) (y : Fin k → Y), P.run (i, x) y = f x (y i)) :
    ∃ P' : AsymProto X Y Z a b t true, ∀ x y, P'.run x y = f x y := by
  obtain ⟨Q, hQ⟩ := det_round_elim_alice_prefix hk (fun y x => f x y)
    (P.swapPlayers.comap id fun ⟨i, _, x⟩ => (i, x))
    fun y i x => by simpa [AsymProto.run_comap, AsymProto.run_swapPlayers] using hP i x y
  exact ⟨Q.swapPlayers, fun x y => by simpa [AsymProto.run_swapPlayers] using hQ y x⟩

/-! ### Information-theoretic distributional Round Elimination -/

/-- The `k`-fold Alice-prefix selection distribution `aliceElimDist k ν`: draw `x ~ (ν.map fst)^k`
independently, draw `i ~ Unif(Fin k)`, draw `y ~ PMF.conditionalSnd ν (x i)`, and output
`(x, ⟨i, fun j _ => x j, y⟩)`. -/
noncomputable def aliceElimDist {X Y : Type*} [Fintype X]
    (k : ℕ) (hk : 0 < k) (ν : PMF (X × Y)) :
    PMF ((Fin k → X) × PrefixBobInput k X Y) :=
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (PMF.pi fun _ : Fin k => ν.map Prod.fst).bind fun x =>
    (PMF.uniformOfFintype (Fin k)).bind fun i =>
      (PMF.conditionalSnd ν (x i)).map fun y => (x, ⟨i, fun j _ => x j, y⟩)

/-- The `k`-fold Bob-selection distribution `bobElimDist k ν`: draw `y ~ (ν.map snd)^k`
independently, draw `i ~ Unif(Fin k)`, draw `x ~ PMF.conditionalSnd (ν.map Prod.swap) (y i)`,
and output `((i, x), y)`. -/
noncomputable def bobElimDist {X Y : Type*} [Fintype Y]
    (k : ℕ) (hk : 0 < k) (ν : PMF (X × Y)) :
    PMF ((Fin k × X) × (Fin k → Y)) :=
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (PMF.pi fun _ : Fin k => ν.map Prod.snd).bind fun y =>
    (PMF.uniformOfFintype (Fin k)).bind fun i =>
      (PMF.conditionalSnd (ν.map Prod.swap) (y i)).map fun x => ((i, x), y)

/-- Every point in the support of `aliceElimDist k hk ν` has consistent prefix
`prev = (fun j _ => x j)` and second coordinate in `(ν.map Prod.snd).support`. -/
theorem mem_support_aliceElimDist {X Y : Type*} [Fintype X] {k : ℕ} (hk : 0 < k)
    (ν : PMF (X × Y)) {x : Fin k → X} {i : Fin k} {prev : (j : Fin k) → j < i → X} {y : Y}
    (hq : (x, ⟨i, prev, y⟩) ∈ (aliceElimDist k hk ν).support) :
    prev = (fun j _ => x j) ∧ y ∈ (ν.map Prod.snd).support := by
  supp_cases hq [aliceElimDist] with ⟨x', _, i', y', hy', rfl, hbob⟩
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj hbob
  rcases Prod.mk.inj (eq_of_heq h2) with ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  by_cases hxi : x' i' ∈ (ν.map Prod.fst).support
  · exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨(x' i', y'), (PMF.mem_support_conditionalSnd_iff ν (x' i') hxi y').mp hy', rfl⟩
  · simpa only [PMF.conditionalSnd,
      dite_eq_right (show x' i' ∉ (ν.bind fun p => PMF.pure p.1).support from hxi)] using hy'

/-- Every tuple `yvec` in the support of `bobElimDist k hk ν` has every coordinate in
`(ν.map Prod.snd).support`. -/
theorem mem_support_bobElimDist {X Y : Type*} [Fintype Y] {k : ℕ} (hk : 0 < k)
    (ν : PMF (X × Y)) {j : Fin k} {x : X} {yvec : Fin k → Y}
    (hq : ((j, x), yvec) ∈ (bobElimDist k hk ν).support) :
    ∀ j' : Fin k, yvec j' ∈ (ν.map Prod.snd).support := by
  supp_cases hq [bobElimDist] with ⟨yvec', hyvec', j', x', _, _, rfl⟩
  exact (PMF.mem_support_pi_iff (fun _ : Fin k => ν.map Prod.snd) yvec').mp hyvec'

/-- **Distributional Round Elimination Lemma (Alice speaks first)**
([Sen and Venkatesh, Section 4.1, Lemma 4][SenVenkatesh2008], strengthening
[Miltersen, Nisan, Safra and Wigderson, Section 4.1, Lemma 11][MiltersenNisanSafraWigderson1998]):
if a `(t + 1)`-round Alice-first `[a, b]`-bit protocol `P` solves `aliceElimPrefix k f` with
distributional error at most `ε` under `aliceElimDist k hk ν`, then there exists a deterministic
`t`-round Bob-first `[a, b]`-bit protocol `P'` solving `f` with distributional error at most
`ε + √(a * Real.log 2 / (2 * k))` under `ν`. -/
theorem dist_round_elim_alice_prefix {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Z]
    {a b t k : ℕ} (hk : 0 < k) (ν : PMF (X × Y)) (f : X → Y → Z)
    (P : AsymProto (Fin k → X) (PrefixBobInput k X Y) Z a b (t + 1) true) {ε : ℝ}
    (hP : P.distError (aliceElimDist k hk ν) (aliceElimPrefix k f) ≤ ε) :
    ∃ P' : AsymProto X Y Z a b t false,
      P'.distError ν f ≤ ε + Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  cases P with
  | output z =>
      have hmarg : (aliceElimDist k hk ν).map (fun p => (p.1 p.2.1, p.2.2.2)) = ν := by
        simp only [aliceElimDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
        rw [PMF.bind_comm]
        exact (congrArg _ (funext fun i => (PMF.bind_map _ (fun x : Fin k → X => x i)
          (fun u => (PMF.conditionalSnd ν u).map (u, ·))).symm.trans
          (by rw [PMF.pi_map_eval, PMF.bind_conditionalSnd]))).trans (PMF.bind_const _ _)
      exact ⟨.output z, ((hmarg ▸ PMF.sum_map_mul (aliceElimDist k hk ν)
        (fun p => (p.1 p.2.1, p.2.2.2)) (fun xy => if z = f xy.1 xy.2 then (0 : ℝ) else 1)).trans_le
        hP).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))⟩
  | alice send next =>
      set μ : PMF X := ν.map Prod.fst
      set P0 : PMF (Fin k → X) := PMF.pi fun _ : Fin k => μ
      let Q := Σ i : Fin k, BitString a × ((j : Fin k) → j < i → X)
      let joint (i : Fin k) := P0.map fun x => ((send x, fun j (_ : j < i) => x j), x i)
      let jointAll : PMF (Q × X) :=
        (PMF.uniformOfFintype (Fin k)).bind fun i => (joint i).map fun p => (⟨i, p.1⟩, p.2)
      set w := jointAll.map Prod.fst
      let jointProd := w.bind fun q => μ.map (q, ·)
      have hjointAll_snd : jointAll.map Prod.snd = μ := by
        simp only [jointAll, joint, P0, PMF.map_bind, PMF.map_comp, Function.comp_def,
          PMF.pi_map_eval, PMF.bind_const]
      have htv : dist jointAll jointProd ≤ Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
        let _ : MeasurableSpace Q := ⊤
        let _ : MeasurableSpace X := ⊤
        let H (r : ℕ) := PMF.entropy (P0.map fun x =>
          (send x, fun j : Fin k => if j.val < r then some (x j) else none))
        have hstep (i : Fin k) : PMF.conditionalEntropy (joint i) = H (i.val + 1) - H i.val :=
          congrArg₂ (· - ·)
            (PMF.entropy_map_eq_of_eq_iff P0 _ _ fun x y => by
              simp only [Prod.mk.injEq, funext_iff, Nat.lt_succ_iff_lt_or_eq]
              grind)
            ((congrArg PMF.entropy (PMF.map_comp ..)).trans
              (PMF.entropy_map_eq_of_eq_iff P0 _ _ fun x y => by
                simp only [Function.comp_def, Prod.mk.injEq, funext_iff]
                grind))
        have hcond : PMF.entropy jointAll - PMF.entropy (jointAll.map Prod.fst) =
            PMF.entropy μ - PMF.entropy (P0.map send) / (k : ℝ) := by
          rw [← PMF.conditionalEntropy, PMF.conditionalEntropy_bind_sigma,
            PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin]
          simp_rw [hstep]
          rw [Fin.sum_univ_eq_sum_range fun r => H (r + 1) - H r, Finset.sum_range_sub H,
            show H k = PMF.entropy P0 from PMF.entropy_map_of_injective P0 fun x y h =>
              funext fun j => by simpa [j.isLt] using congrFun (congrArg Prod.snd h) j,
            PMF.entropy_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            show H 0 = PMF.entropy (P0.map send) from
              PMF.entropy_map_eq_of_eq_iff P0 _ send fun _ _ => by simp,
            sub_div, mul_div_cancel_left₀ _ (Nat.cast_pos (α := ℝ).mpr hk).ne']
        refine (PMF.dist_le_sqrt_toReal_klDiv_div_two (by
          simpa only [jointProd, hjointAll_snd] using
            PMF.support_subset_bind_map_prodMk jointAll)).trans (Real.sqrt_le_sqrt ?_)
        have hmi := hjointAll_snd ▸ PMF.entropy_map_fst_add_entropy_map_snd_sub_entropy jointAll
        rw [PMF.toMeasure_bind_pair, show (InformationTheory.klDiv jointAll.toMeasure
            (w.toMeasure.prod μ.toMeasure)).toReal =
              PMF.entropy (P0.map send) / (k : ℝ) * Real.log 2
            from ((eq_div_iff (Real.log_pos (by norm_num)).ne').mp (by linarith)).symm,
          div_mul_eq_mul_div, div_div, mul_comm (k : ℝ) 2]
        gcongr
        simpa [BitString, Real.logb_pow, Real.logb_self_eq_one] using
          PMF.entropy_le_log_card (P0.map send)
      let errOf (q : Q) (full : Fin k → X) (u : X) : ℝ :=
        ∑ y : Y, (PMF.conditionalSnd ν u y).toReal *
          if (next q.2.1).run full ⟨q.1, q.2.2, y⟩ = f u y then 0 else 1
      have hbest q u := Finset.exists_min_image univ (fun full => errOf q full u)
        ⟨fun _ => μ.support_nonempty.choose, mem_univ _⟩
      let P' (q : Q) := (next q.2.1).comap (fun u => (hbest q u).choose) (fun y => ⟨q.1, q.2.2, y⟩)
      let score (p : Q × X) := errOf p.1 (hbest p.1 p.2).choose p.2
      have hprod_eq : ∑ q, (w q).toReal * (P' q).distError ν f =
          ∑ p, (jointProd p).toReal * score p := by
        simp only [jointProd, PMF.sum_bind_mul, PMF.sum_map_mul, score]
        refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
        conv_lhs => rw [AsymProto.distError, ← PMF.bind_conditionalSnd ν]
        simp only [PMF.sum_bind_mul, PMF.sum_map_mul, P', AsymProto.run_comap, errOf, μ]
      have hdiff := PMF.abs_sum_mul_sub_le_of_nonneg jointAll jointProd score (bound := 1)
        (fun _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
        (fun _ => PMF.sum_mul_le _ _ 1 fun _ => by split_ifs <;> norm_num)
      have herr_le : ∑ p, (jointAll p).toReal * score p ≤ ε := by
        simp only [jointAll, joint, PMF.sum_bind_mul, PMF.sum_map_mul, score]
        refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left ((hbest _ (x i)).choose_spec.2 x (mem_univ x))
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans (le_trans (le_of_eq ?_) hP)
        simp only [AsymProto.distError, aliceElimDist, PMF.sum_bind_mul, PMF.sum_map_mul,
          AsymProto.run_alice, aliceElimPrefix]
        rw [Finset.sum_congr rfl fun _ _ => Finset.mul_sum .., Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ =>
          (Finset.sum_congr rfl fun _ _ => mul_left_comm ..).trans (Finset.mul_sum ..).symm
      obtain ⟨q₀, -, hq₀⟩ := Finset.exists_min_image univ (fun q => (P' q).distError ν f)
        ⟨w.support_nonempty.choose, mem_univ _⟩
      have hmin : (P' q₀).distError ν f ≤ ∑ q, (w q).toReal * (P' q).distError ν f := by
        simpa only [← Finset.sum_mul, PMF.sum_toReal, one_mul] using
          Finset.sum_le_sum (s := univ) fun q _ =>
            mul_le_mul_of_nonneg_left (hq₀ q (mem_univ q)) (ENNReal.toReal_nonneg (a := w q))
      exact ⟨P' q₀, by linarith [abs_le.mp hdiff]⟩

/-- **MNSW98 Distributional Round Elimination Lemma (Bob speaks first)**: obtained directly by
applying `dist_round_elim_alice_prefix` to `P.swapPlayers` (ignoring Bob's prefix). -/
theorem dist_round_elim_bob {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Z]
    {a b t k : ℕ} (hk : 0 < k) (ν : PMF (X × Y)) (f : X → Y → Z)
    (P : AsymProto (Fin k × X) (Fin k → Y) Z a b (t + 1) false) {ε : ℝ}
    (hP : P.distError (bobElimDist k hk ν) (bobElim k f) ≤ ε) :
    ∃ P' : AsymProto X Y Z a b t true,
      P'.distError ν f ≤ ε + Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  have hmap : (aliceElimDist k hk (ν.map Prod.swap)).map (fun (y, ⟨i, _, x⟩) => (y, (i, x))) =
      (bobElimDist k hk ν).map Prod.swap := by
    simp only [aliceElimDist, bobElimDist, PMF.map_bind, PMF.map_comp]
    rfl
  obtain ⟨Q, hQ⟩ := dist_round_elim_alice_prefix hk (ν.map Prod.swap) (fun y x => f x y)
    (P.swapPlayers.comap id fun ⟨i, _, x⟩ => (i, x)) <| by
      have h1 := AsymProto.distError_comap id (fun (⟨i, _, x⟩ : PrefixBobInput k Y X) => (i, x))
        P.swapPlayers (aliceElimDist k hk (ν.map Prod.swap)) (fun y ax => bobElim k f ax y)
      simp only [id_eq, hmap, AsymProto.distError_swapPlayers] at h1
      exact h1.trans_le hP
  refine ⟨Q.swapPlayers, ?_⟩
  have hswap2 : (ν.map Prod.swap).map Prod.swap = ν := by
    rw [PMF.map_comp, show Prod.swap ∘ Prod.swap = id from funext fun ⟨_, _⟩ => rfl, PMF.map_id]
  simpa only [← AsymProto.distError_swapPlayers Q (ν.map Prod.swap), hswap2] using hQ

end Cslib.Communication
