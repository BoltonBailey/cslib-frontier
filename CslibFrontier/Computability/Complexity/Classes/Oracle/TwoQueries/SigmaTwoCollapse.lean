/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.HardTable
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Refinement
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.WinWin
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Basic
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Parameters
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProofSystem
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Sigma2Form
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.PH.OracleNP
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# `Σ₂ ⊆ P^{NP}` from the two-queries hypothesis

[Fortnow2026, Section 6]. Assume `P^{NP[1]} = P^{NP[2]}`. Then `P^{NP} = P^{NP[1]}` and
`PH = S₂P ⊆ ZPP^{NP}` [Theorem 2: Buhrman and Fortnow; Cai], and it suffices to show `Σ₂ ⊆ P^{NP}`.
For `A ∈ Σ₂` with `x ∈ A ⇔ ∃ y, f (x, y) ∉ SAT`, the algorithm is: (1) if one of the `NP`
predicates `T₀`, `T₁` of Lemma 8 holds, output the bit; (2) otherwise run the algorithm of the
win-win Lemma 10 (`WinWin`) on `x`, a bound `h` and a power of two `L` with `h ^ d ≤ L ≤ h ^ (2 d)`,
and ask the final `NP` question that its outcome gives: the value of `A (x)`, or
`∃ y, V (u, f (x, y)) = 0` for a gap `u`, or `∃ y, V* (f (x, y)) = 0` where `V*` runs the verifier
of Corollary 9 on the outputs of the generator `F (z*, ·)` of Theorem 3, for the hard truth table
`z*`.

The result is conditional on four hypotheses. Two come from Theorem 2 of the paper, which is in
the literature and not in the library: `PNPCollapse`, which gives the two-queries hypothesis
`P^{NP[2]} ⊆ P^{NP[1]}` (`PNPCollapse.twoQueryHypothesis`), and `Σ₂ ⊆ ZPP^{NP}`. One is Theorem 3
(`HardTablePRG`), which the paper takes from published constructions of generators. The last is
Lemma 10 (`WinWin`, Section 5), a result of the unrefereed preprint itself, which is not proved
here.

## Main results

* `Cslib.Complexity.TwoQueries.sigma_two_subset_PNP`: `Σ₂ ⊆ P^{NP}`, assuming the hypotheses above.
* `Cslib.Complexity.TwoQueries.sigma_two_subset_PNPOne`: `Σ₂ ⊆ P^{NP[1]}`, by `PNPCollapse`.
* `Cslib.Complexity.TwoQueries.PH_eq_PNPOne`: **Theorem 1**, `PH = P^{NP[1]}`, under the same
  hypotheses.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInPolyTime Cslib

local notation "𝒮" => (encCNF '' SAT : Set Str)

/-- The last `NP` question of the algorithm of Section 6, on the outcome `o` of the win-win
algorithm (the first two bits say which case holds), a witness `y`, and the seed test `s`. -/
private def finalCheck (V : Str × Str → Bool) (f : Str × Str → Str) (s : Str → Str → Str → Bool)
    (x : Str) (o : Bool × Bool × Str) (y : Str) : Bool :=
  (!o.1 && o.2.1) || (o.1 && !o.2.1 && !V (o.2.2, f (x, y))) ||
    (o.1 && o.2.1 && !s x o.2.2 (f (x, y)))

/-- **The final question on the outcome of the win-win algorithm.** Whatever the outcome
`(o₁, o₂, u)` is, the question `∃ y, finalCheck V f s x (o₁, o₂, u) y` has the answer `x ∈ A`,
given what each of the three cases of the outcome says: the value `o₂` of `A (x)`, a gap `u` that
`V` decides on the formulas `f (x, y)`, and a hard truth table `u` for which the seed test `s`
decides them. -/
private theorem exists_finalCheck_iff {A : Set Str} {V : Str × Str → Bool} {f : Str × Str → Str}
    {s : Str → Str → Str → Bool} {ℓ : Polynomial ℕ} {x : Str} {o₁ o₂ : Bool} {u : Str}
    (hfA : x ∈ A ↔ ∃ y : Str, y.length = ℓ.eval x.length ∧ f (x, y) ∉ 𝒮)
    (hval : o₁ = false → (o₂ = true ↔ x ∈ A))
    (hgap : o₁ = true → o₂ = false → ∀ y : Str, y.length = ℓ.eval x.length →
      (V (u, f (x, y)) = true ↔ f (x, y) ∈ 𝒮))
    (hhard : o₁ = true → o₂ = true → ∀ y : Str, y.length = ℓ.eval x.length →
      (s x u (f (x, y)) = true ↔ f (x, y) ∈ 𝒮)) :
    (∃ y : Str, y.length = ℓ.eval x.length ∧ finalCheck V f s x (o₁, o₂, u) y = true) ↔
      x ∈ A := by
  have hex : ∃ y : Str, y.length = ℓ.eval x.length :=
    ⟨List.replicate (ℓ.eval x.length) false, List.length_replicate⟩
  cases o₁ <;> cases o₂
  · simpa [finalCheck] using hval rfl
  · simpa [finalCheck, hex] using hval rfl
  · rw [hfA]
    exact exists_congr fun y => and_congr_right fun hy => by
      simpa [finalCheck] using (hgap rfl rfl y hy).not
  · rw [hfA]
    exact exists_congr fun y => and_congr_right fun hy => by
      simpa [finalCheck] using (hhard rfl rfl y hy).not

/-- The set of outcomes and inputs for which the last question has a witness is in `NP`. -/
private theorem finalCheck_mem_NP {V : Str × Str → Bool} {f : Str × Str → Str}
    {s : Str → Str → Str → Bool} {ℓ : Polynomial ℕ}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool)
    (hf : ComputableInPolyTime f (encProd encBits encBits) encBits)
    (hs : ComputableInPolyTime (fun t : Str × Str × Str => s t.1 t.2.1 t.2.2)
      (encProd encBits (encProd encBits encBits)) encBool) :
    {w : Str × Bool × Bool × Str | ∃ y : Str, y.length = ℓ.eval w.1.length ∧
      finalCheck V f s w.1 w.2 y = true} ∈
      NP (encProd encBits (encProd encBool (encProd encBool encBits))) := by
  have _ := unary_eval ℓ
  have hBP : {u : (Str × Bool × Bool × Str) × Str |
      u.2.length = ℓ.eval u.1.1.length ∧ finalCheck V f s u.1.1 u.1.2 u.2 = true} ∈
      P (encProd (encProd encBits (encProd encBool (encProd encBool encBits))) encBits) := by
    refine ⟨fun u => decide (u.2.length = ℓ.eval u.1.1.length) &&
      finalCheck V f s u.1.1 u.1.2 u.2, ?_, fun u => by simp⟩
    unfold finalCheck
    polytime
  have h := mem_NP_setOf_exists_mem (enc := encProd encBits (encProd encBool
    (encProd encBool encBits))) Decoder.bits (P_subset_NP hBP) ℓ
  convert h using 1
  ext w
  simp only [Set.mem_ofPred_eq, encBits_apply]
  exact exists_congr fun y => ⟨fun ⟨hy, hP⟩ => ⟨hy ▸ Polynomial.eval_mono ℓ (by enc_len), hy, hP⟩,
    fun ⟨_, hy, hP⟩ => ⟨hy, hP⟩⟩

/-- **The oracle algorithm of Section 6 from its pieces.** Let `T₀`, `T₁` be `NP` predicates that
decide `A` where they hold, and `alg` an oracle algorithm, run on `(x, h x, L x)` for
polynomial-time `h` and `L` in unary, whose outcome lies in an `NP` set `Fset` exactly when
`x ∈ A`, whenever neither predicate holds. Then `A` is in `P^{NP}`: it is decided by
`T₁ ∪ (T₀ᶜ ∩ {x | (x, alg (x, h x, L x)) ∈ Fset})`. -/
private theorem mem_PWithOracle_of_outcome {A : Set Str} {T : Bool → Set Str}
    {Fset : Set (Str × Bool × Bool × Str)} {alg : Str × ℕ × ℕ → Bool × Bool × Str}
    {h L : Str → ℕ} (hT : ∀ b, T b ∈ NP encBits) (hTA : ∀ b, ∀ x ∈ T b, x ∈ A ↔ b = true)
    (hF : Fset ∈ NP (encProd encBits (encProd encBool (encProd encBool encBits))))
    (halg : ComputableInPolyTimeWithOracle 𝒮 alg (encProd encBits (encProd encUnary encUnary))
      (encProd encBool (encProd encBool encBits)))
    (hh : ComputableInPolyTime h encBits encUnary) (hL : ComputableInPolyTime L encBits encUnary)
    (hcorrect : ∀ x, x ∉ T false → x ∉ T true → ((x, alg (x, h x, L x)) ∈ Fset ↔ x ∈ A)) :
    A ∈ PWithOracle 𝒮 encBits := by
  -- everything in `NP` is in `P^{NP}`
  have hNPo : ∀ {α : Type} {enc : α ↪ List Bool} {L : Set α}, L ∈ NP enc →
      L ∈ PWithOracle 𝒮 enc := fun h =>
    PWithOracleQueries_subset_PWithOracle (NP_subset_PWithOracleQueries_image_SAT _ h)
  have hFx : {x : Str | (x, alg (x, h x, L x)) ∈ Fset} ∈ PWithOracle 𝒮 encBits := by
    obtain ⟨g, hg, hgF⟩ := hNPo hF
    have hin : ComputableInPolyTime (fun x : Str => (x, h x, L x)) encBits
        (encProd encBits (encProd encUnary encUnary)) :=
      ComputableInPolyTime.prod ComputableInPolyTime.id' (hh.prod hL)
    exact ⟨fun x => g (x, alg (x, h x, L x)), hg.comp (ComputableInPolyTimeWithOracle.prod
      (ComputableInPolyTime.id'.computableInPolyTimeWithOracle 𝒮)
      (halg.comp (hin.computableInPolyTimeWithOracle 𝒮))), fun x => hgF _⟩
  have hAeq : A = T true ∪ ((T false)ᶜ ∩ {x | (x, alg (x, h x, L x)) ∈ Fset}) := by
    ext x
    by_cases hx1 : x ∈ T true <;> by_cases hx0 : x ∈ T false <;>
      simp_all [hTA true x, hTA false x, hcorrect x]
  rw [hAeq]
  exact union_mem_PWithOracle (hNPo (hT true))
    (inter_mem_PWithOracle (compl_mem_PWithOracle (hNPo (hT false))) hFx)

/-- A polynomial that dominates the bounds that the parameters of Section 6 have to meet: the size
of the circuit for the test of the verifier, the number of random bits, the bound `hmin` of the
win-win lemma and the length `m` of the requests. -/
private theorem exists_dominating (c a' : ℕ) (rl m hmin : Polynomial ℕ) :
    ∃ W : Polynomial ℕ, ∀ n, c * (2 * n + 1 + m.eval n + 1) ^ a' ≤ W.eval n ∧
      rl.eval (2 * n + 1 + m.eval n) ≤ W.eval n ∧ hmin.eval n ≤ W.eval n ∧
      m.eval n ≤ W.eval n :=
  ⟨.C c * (2 * .X + 1 + m + 1) ^ a' + rl.comp (2 * .X + 1 + m) + hmin + m, fun n => by
    simp [Polynomial.eval_comp]
    omega⟩

/-- For `h = 2 ^ (S a)`: `h ^ d = 2 ^ (d S a)`, which is at most `h ^ (2 d)`. -/
private theorem pow_pow_bounds (S d a : ℕ) :
    (2 ^ (S * a)) ^ d = 2 ^ (d * S * a) ∧ 2 ^ (d * S * a) ≤ (2 ^ (S * a)) ^ (2 * d) := by
  have h : (2 ^ (S * a)) ^ d = 2 ^ (d * S * a) := by
    rw [← pow_mul]
    congr 1
    ring
  exact ⟨h, h.symm.le.trans (Nat.pow_le_pow_right (by positivity) (by omega))⟩

/-- **`Σ₂ ⊆ P^{NP}` under the two-queries hypothesis** [Fortnow2026, Section 6].

This is conditional on four hypotheses that are not proved here: `PNPCollapse` and
`Σ₂ ⊆ ZPP^{NP}` (the two parts of Theorem 2, due to Buhrman and Fortnow and to [Cai2007]),
`HardTablePRG` (Theorem 3 of the paper, from published constructions of generators), and `WinWin`
(Lemma 10 of the paper), which is a result of the unrefereed preprint itself. -/
theorem sigma_two_subset_PNP (HP : PNPCollapse)
    (HZ : SigmaP 2 encBits ⊆ ZPPNP encBits) (HW : WinWin) (HG : HardTablePRG) :
    SigmaP 2 encBits ⊆ PWithOracle 𝒮 encBits := by
  intro A hA
  obtain ⟨ℓ, m, f, hf, hflen, hfA⟩ := sigma_two_normal_form hA
  obtain ⟨E, V, hE, hEs, hV, hVs, hVc⟩ := gap_decoding HP.twoQueryHypothesis
  obtain ⟨rl, q, T, hq, hqlen, hT, hTA, hsamp⟩ := sampling HP hE hEs (HZ hA) m
  obtain ⟨d₀, hd⟩ := HW E hE hEs A (SigmaP_subset_PSPACE 2 hA)
  obtain ⟨d, hd1, hdd⟩ : ∃ d : ℕ, 1 ≤ d ∧ d₀ ≤ d := ⟨max d₀ 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨hmin, alg, halg, hspec⟩ := hd d hdd
  obtain ⟨a, b, F, ha, hF, k₀, hPRG⟩ := HG (4 * d) (by omega)
  obtain ⟨c, a', hc⟩ := exists_complexity_requestTest_le rl hV hq
  obtain ⟨Wp, hWp⟩ := exists_dominating c a' rl m hmin
  obtain ⟨S, hSge, hWS, hTwo, hLpt, hseedpt, hbudget⟩ :=
    exists_parameters (W := fun n => Wp.eval n) (by fun_prop) k₀ d a b
  -- the parameters: `S = s (n)`, `k = d S`, `N = 2 ^ k`, `h = 2 ^ (a S)` and `L = 2 ^ (a k)`
  have hpp := fun n => pow_pow_bounds (S n) d a
  have hSk : ∀ n, S n ≤ d * S n := fun n => Nat.le_mul_of_pos_left _ hd1
  have hSh : ∀ n, 2 ^ S n ≤ 2 ^ (S n * a) := fun n =>
    Nat.pow_le_pow_right Nat.two_pos (Nat.le_mul_of_pos_right _ ha)
  -- the algorithm and the final check are computed in polynomial time
  have hST := computableInPolyTime_seedTest (F := F) (V := V) (q := q)
    (m := fun n => b * (d * S n)) (r := fun n => rl.eval n) hF hV hq hseedpt (unary_eval rl)
    hbudget
  refine mem_PWithOracle_of_outcome (h := fun x => 2 ^ (S x.length * a))
    (L := fun x => d * S x.length * a) hT hTA
    (finalCheck_mem_NP (ℓ := ℓ) (s := fun x zs z =>
      seedTest F V q (b * (d * S x.length)) (rl.eval x.length) x zs z) hV hf hST) halg hTwo
    hLpt fun x hx0 hx1 => ?_
  obtain ⟨o₁, o₂, u, hO⟩ : ∃ o₁ o₂ u,
      alg (x, 2 ^ (S x.length * a), d * S x.length * a) = (o₁, o₂, u) := ⟨_, _, _, rfl⟩
  have hWx := hWp x.length
  have hW := (hWS x.length).trans (hSh x.length)
  have hW' := (hWS x.length).trans (Nat.pow_le_pow_right Nat.two_pos (hSk x.length))
  have hk := (hSge x.length).trans (hSk x.length)
  obtain ⟨hval, hgap, hhard⟩ := hspec x _ _ (hWx.2.2.1.trans hW) (hpp _).1.le (hpp _).2 o₁ o₂ u hO
  simp only [Set.mem_ofPred_eq, hO]
  refine exists_finalCheck_iff (hfA x) hval (fun h1 h2 y hy => ?_) fun h1 h2 y hy => ?_
  · -- a gap
    obtain ⟨hlen, hu1, hu2⟩ := hgap h1 h2
    exact hVc _ _ hu1 hu2 (((hflen x y hy).trans (hWx.2.2.2.trans hW)).trans hlen)
  · -- a hard truth table
    obtain ⟨hulen, hhardu⟩ := hhard h1 h2
    obtain ⟨hlenF, hfool⟩ := hPRG (d * S x.length) (by omega) u hulen fun t ht =>
      hhardu t <| (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp <| by rwa [← pow_mul, (hpp _).1]
    exact seedTest_eq_true_iff_of_sampling hVs hVc (hqlen x) (hsamp x hx0 hx1)
      (hc x _) (hflen x y hy) (by omega) (hWx.2.1.trans hW') (hWx.1.trans hW') hlenF
      hfool

/-- **`Σ₂ ⊆ P^{NP[1]}` under the two-queries hypothesis** [Fortnow2026, Section 6].

Conditional on the same four hypotheses as `sigma_two_subset_PNP`, one of which, `PNPCollapse`
(`P^{NP} ⊆ P^{NP[1]}`), turns the oracle algorithm into one with a single request. -/
theorem sigma_two_subset_PNPOne (HP : PNPCollapse)
    (HZ : SigmaP 2 encBits ⊆ ZPPNP encBits) (HW : WinWin) (HG : HardTablePRG) :
    SigmaP 2 encBits ⊆ PWithOracleQueries 𝒮 (fun _ => 1) encBits :=
  (sigma_two_subset_PNP HP HZ HW HG).trans HP

/-- **Theorem 1 of [Fortnow2026]: `P^{NP[1]} = P^{NP[2]}` collapses the polynomial hierarchy to
`P^{NP[1]}`.**

This is conditional on four hypotheses that are not proved here: Theorem 2 of the paper
(`PNPCollapse`, which gives the two-queries hypothesis, and `Σ₂ ⊆ ZPP^{NP}`), Theorem 3
(`HardTablePRG`) and Lemma 10 (`WinWin`), a result of the unrefereed preprint itself. The
hypotheses give `Σ₂ ⊆ P^{NP[1]}` by `sigma_two_subset_PNPOne`; since
`P^{NP[1]} ⊆ P^{NP} ⊆ Σ₂ ∩ Π₂`, the hierarchy collapses to `Σ₂`, which is `P^{NP[1]}`. -/
theorem PH_eq_PNPOne (HP : PNPCollapse)
    (HZ : SigmaP 2 encBits ⊆ ZPPNP encBits) (HW : WinWin) (HG : HardTablePRG) :
    PH encBits = PWithOracleQueries 𝒮 (fun _ => 1) encBits := by
  have hS2 := sigma_two_subset_PNP HP HZ HW HG
  have hP2 : PWithOracle 𝒮 encBits ⊆ SigmaP 2 encBits ∩ PiP 2 encBits :=
    PWithOracle_subset_SigmaP_two_inter_PiP_two image_SAT_mem_NP
  have hPi : PiP 2 encBits = SigmaP 2 encBits := by
    refine PiP_eq_SigmaP_of_PiP_subset_SigmaP fun A hA => ?_
    have h := compl_mem_SigmaP_iff.mpr (hP2 (hS2 (compl_mem_SigmaP_iff.mpr hA))).2
    simpa only [compl_compl] using h
  rw [PH_eq_SigmaP_of_PiP_encBits_eq_SigmaP (by norm_num) hPi]
  refine Set.Subset.antisymm (sigma_two_subset_PNPOne HP HZ HW HG) fun A hA => ?_
  exact (hP2 (PWithOracleQueries_subset_PWithOracle hA)).1

end Cslib.Complexity.TwoQueries
