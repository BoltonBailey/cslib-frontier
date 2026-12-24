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
# Section 6 assembly step for `Σ₂ ⊆ P^{NP}` and `PH = P^{NP[1]}`

This module formalizes only the Section 6 assembly step of [Fortnow2026], falling short of
Theorem 1 (`TwoQueryHypothesis → PH encBits = PWithOracleQueries (encCNF '' SAT) (fun _ => 1)
encBits`). Theorem 1 remains open until `TwoQueryHypothesis → PNPCollapse`,
`TwoQueryHypothesis → SigmaP 2 encBits ⊆ ZPPNP encBits`, `HardTablePRG`, and `WinWin` are proved.
In particular, `SigmaP 2 encBits ⊆ ZPPNP encBits` is passed here as an unconditional collapse
premise rather than derived from `TwoQueryHypothesis`, and `WinWin` (Section 5, Lemma 10) is the
main technical lemma of the unrefereed preprint [Fortnow2026] itself, recorded only as an unproved
`Prop` definition.

After [Fortnow2026, Section 6], given those four premises, for `A ∈ Σ₂` in normal form
`x ∈ A ↔ ∃ y, f (x, y) ∉ SAT`, the `P^{NP}` algorithm checks whether one of the `NP` predicates
`T₀`, `T₁` of Lemma 8 holds (outputting that bit), and otherwise runs the oracle algorithm assumed
by `WinWin` on `(x, h, ℓ)` with `h ^ d ≤ 2 ^ ℓ ≤ h ^ (2 * d)` and asks one final `NP` question
(`finalCheck`) according to its three-case outcome: the direct answer bit for `A (x)`,
`∃ y, V (u, f (x, y)) = false` for a gap `u`, or `∃ y, V* (f (x, y)) = false` where `V*` evaluates
the Corollary 9 test across all seeds of the `HardTablePRG` generator `F (u, ·)`.

## Main results

* `Cslib.Complexity.TwoQueries.sigma_two_subset_PNP_of_pnpCollapse_of_winWin`: Section 6 assembly
  step of [Fortnow2026] (falling short of Theorem 1, which remains open), deriving `Σ₂ ⊆ P^{NP}`
  from `PNPCollapse`, `SigmaP 2 encBits ⊆ ZPPNP encBits`, `WinWin`, and `HardTablePRG`.
* `Cslib.Complexity.TwoQueries.sigma_two_subset_PNPOne_of_pnpCollapse_of_winWin`: Section 6
  assembly step of [Fortnow2026] (falling short of Theorem 1, which remains open), deriving
  `Σ₂ ⊆ P^{NP[1]}` from the same four unproved premises via `PNPCollapse`.
* `Cslib.Complexity.TwoQueries.PH_eq_PNPOne_of_pnpCollapse_of_winWin`: Section 6 assembly step of
  [Fortnow2026] (falling short of Theorem 1, which remains open), deriving `PH = P^{NP[1]}` from
  `PNPCollapse`, `SigmaP 2 encBits ⊆ ZPPNP encBits`, `WinWin`, and `HardTablePRG`; Theorem 1 stays
  open until `TwoQueryHypothesis → PNPCollapse`,
  `TwoQueryHypothesis → SigmaP 2 encBits ⊆ ZPPNP encBits`, `HardTablePRG`, and `WinWin` are proved.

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

/-- **Section 6 assembly step for `Σ₂ ⊆ P^{NP}` (falling short of Theorem 1, which remains open)**,
formalizing a step of [Fortnow2026, Section 6] after assuming its four unproved components.

This theorem does not prove `TwoQueryHypothesis → SigmaP 2 encBits ⊆ PWithOracle 𝒮 encBits` or
Theorem 1 of [Fortnow2026]; Theorem 1 remains open until `TwoQueryHypothesis → PNPCollapse`
(Buhrman-Fortnow 1999), `TwoQueryHypothesis → SigmaP 2 encBits ⊆ ZPPNP encBits` (Buhrman-Fortnow
and [Cai2007]), `HardTablePRG` (Theorem 3, from published PRG constructions), and `WinWin`
(Section 5, Lemma 10 of the unrefereed preprint [Fortnow2026] itself) are proved. Assuming those
four premises directly, it combines `sigma_two_normal_form`, `gap_decoding`, `sampling`,
`exists_parameters`, and `seedTest_eq_true_iff_of_sampling` to derive `Σ₂ ⊆ P^{NP}`. -/
theorem sigma_two_subset_PNP_of_pnpCollapse_of_winWin (HP : PNPCollapse)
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

/-- **Section 6 assembly step for `Σ₂ ⊆ P^{NP[1]}` (falling short of Theorem 1, which remains
open)**, formalizing a step of [Fortnow2026, Section 6] after assuming its four unproved
components.

This theorem falls short of Theorem 1 of [Fortnow2026], which remains open until
`TwoQueryHypothesis → PNPCollapse`, `TwoQueryHypothesis → SigmaP 2 encBits ⊆ ZPPNP encBits`,
`HardTablePRG`, and `WinWin` are proved. Assuming those four premises directly, it composes
`sigma_two_subset_PNP_of_pnpCollapse_of_winWin` with `PNPCollapse` (`P^{NP} ⊆ P^{NP[1]}`). -/
theorem sigma_two_subset_PNPOne_of_pnpCollapse_of_winWin (HP : PNPCollapse)
    (HZ : SigmaP 2 encBits ⊆ ZPPNP encBits) (HW : WinWin) (HG : HardTablePRG) :
    SigmaP 2 encBits ⊆ PWithOracleQueries 𝒮 (fun _ => 1) encBits :=
  (sigma_two_subset_PNP_of_pnpCollapse_of_winWin HP HZ HW HG).trans HP

/-- **Section 6 assembly step for `PH = P^{NP[1]}` (falling short of Theorem 1, which remains
open)**, formalizing only a step of [Fortnow2026, Section 6] after assuming its four unproved
components.

This theorem does not prove Theorem 1 of [Fortnow2026]
(`TwoQueryHypothesis → PH encBits = PWithOracleQueries 𝒮 (fun _ => 1) encBits`); Theorem 1 remains
open until `TwoQueryHypothesis → PNPCollapse` (Buhrman-Fortnow 1999),
`TwoQueryHypothesis → SigmaP 2 encBits ⊆ ZPPNP encBits` (Buhrman-Fortnow and [Cai2007]; here `HZ`
is passed as an unconditional inclusion), `HardTablePRG` (Theorem 3), and `WinWin` (Section 5,
Lemma 10 of [Fortnow2026]) are proved. From those four hypotheses it obtains `Σ₂ ⊆ P^{NP[1]}` via
`sigma_two_subset_PNPOne_of_pnpCollapse_of_winWin`, collapses `Π₂ = Σ₂` via `P^{NP} ⊆ Σ₂ ∩ Π₂`,
and concludes `PH = P^{NP[1]}`. -/
theorem PH_eq_PNPOne_of_pnpCollapse_of_winWin (HP : PNPCollapse)
    (HZ : SigmaP 2 encBits ⊆ ZPPNP encBits) (HW : WinWin) (HG : HardTablePRG) :
    PH encBits = PWithOracleQueries 𝒮 (fun _ => 1) encBits := by
  have hS2 := sigma_two_subset_PNP_of_pnpCollapse_of_winWin HP HZ HW HG
  have hP2 : PWithOracle 𝒮 encBits ⊆ SigmaP 2 encBits ∩ PiP 2 encBits :=
    PWithOracle_subset_SigmaP_two_inter_PiP_two image_SAT_mem_NP
  have hPi : PiP 2 encBits = SigmaP 2 encBits := by
    refine PiP_eq_SigmaP_of_PiP_subset_SigmaP fun A hA => ?_
    have h := compl_mem_SigmaP_iff.mpr (hP2 (hS2 (compl_mem_SigmaP_iff.mpr hA))).2
    simpa only [compl_compl] using h
  rw [PH_eq_SigmaP_of_PiP_encBits_eq_SigmaP (by norm_num) hPi]
  refine Set.Subset.antisymm (sigma_two_subset_PNPOne_of_pnpCollapse_of_winWin HP HZ HW HG)
    fun A hA => ?_
  exact (hP2 (PWithOracleQueries_subset_PWithOracle hA)).1

section UnitWitnesses

/-- Concrete formula family for testing `finalCheck`: unsatisfiable (`encCNF [[]]`) only on
`([true], [true])`, and satisfiable (`encCNF []`) everywhere else. -/
private def fcFormula (p : Str × Str) : Str :=
  if p.1 = [true] ∧ p.2 = [true] then encCNF [[]] else encCNF []

/-- Concrete gap and seed decision predicate for testing `finalCheck` at tag `[true, false]`. -/
private def fcTest (p : Str × Str) : Bool :=
  decide (p.1 = [true, false] ∧ p.2 = encCNF [])

private theorem fcFormula_mem_iff (x y : Str) :
    fcFormula (x, y) ∈ 𝒮 ↔ ¬(x = [true] ∧ y = [true]) := by
  unfold fcFormula
  dsimp only
  split_ifs with h
  · simp only [h, and_self, not_true_eq_false, iff_false]
    rintro ⟨φ, ⟨σ, hσ⟩, he⟩
    obtain rfl := encCNF.injective he
    cases hσ
  · simp only [h, not_false_eq_true, iff_true]
    exact ⟨[], ⟨fun _ => false, rfl⟩, rfl⟩

private theorem mem_singleton_true_iff_fcFormula (x : Str) :
    x ∈ ({[true]} : Set Str) ↔
      ∃ y : Str, y.length = (1 : Polynomial ℕ).eval x.length ∧ fcFormula (x, y) ∉ 𝒮 := by
  simp only [Set.mem_singleton_iff, Polynomial.eval_one, fcFormula_mem_iff, not_not]
  exact ⟨fun hx => ⟨[true], rfl, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩

private theorem fcTest_eq_true_iff (x y : Str) :
    fcTest ([true, false], fcFormula (x, y)) = true ↔ fcFormula (x, y) ∈ 𝒮 := by
  rw [fcFormula_mem_iff]
  unfold fcTest fcFormula
  dsimp only
  split_ifs with h
  · simp only [h, and_self, not_true_eq_false, iff_false, decide_eq_true_eq, not_and]
    intro _ hEq
    cases encCNF.injective hEq
  · simp only [h, not_false_eq_true, decide_eq_true_eq, and_self]

-- Positive unit witnesses exercising `exists_finalCheck_iff` across all three `WinWin` outcome
-- branches `(false, b, _)`, `(true, false, u)`, and `(true, true, u)` on `x ∈ A` and `x ∉ A`.
private example :
    (∃ y : Str, y.length = (1 : Polynomial ℕ).eval [true].length ∧
      finalCheck fcTest fcFormula (fun _ u z => fcTest (u, z))
        [true] (false, true, []) y = true) ∧
    ¬(∃ y : Str, y.length = (1 : Polynomial ℕ).eval [false].length ∧
      finalCheck fcTest fcFormula (fun _ u z => fcTest (u, z))
        [false] (false, false, []) y = true) ∧
    (∃ y : Str, y.length = (1 : Polynomial ℕ).eval [true].length ∧
      finalCheck fcTest fcFormula (fun _ u z => fcTest (u, z))
        [true] (true, false, [true, false]) y = true) ∧
    ¬(∃ y : Str, y.length = (1 : Polynomial ℕ).eval [false].length ∧
      finalCheck fcTest fcFormula (fun _ u z => fcTest (u, z))
        [false] (true, false, [true, false]) y = true) ∧
    (∃ y : Str, y.length = (1 : Polynomial ℕ).eval [true].length ∧
      finalCheck fcTest fcFormula (fun _ u z => fcTest (u, z))
        [true] (true, true, [true, false]) y = true) ∧
    ¬(∃ y : Str, y.length = (1 : Polynomial ℕ).eval [false].length ∧
      finalCheck fcTest fcFormula (fun _ u z => fcTest (u, z))
        [false] (true, true, [true, false]) y = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (exists_finalCheck_iff (A := ({[true]} : Set Str)) (V := fcTest)
      (s := fun _ u z => fcTest (u, z)) (o₁ := false) (o₂ := true) (u := [])
      (mem_singleton_true_iff_fcFormula [true])
      (fun _ => by decide) (fun h => nomatch h) (fun h => nomatch h)).mpr rfl
  · rw [exists_finalCheck_iff (A := ({[true]} : Set Str)) (V := fcTest)
      (s := fun _ u z => fcTest (u, z)) (o₁ := false) (o₂ := false) (u := [])
      (mem_singleton_true_iff_fcFormula [false])
      (fun _ => by decide) (fun h => nomatch h) (fun h => nomatch h)]
    decide
  · exact (exists_finalCheck_iff (A := ({[true]} : Set Str)) (V := fcTest)
      (s := fun _ u z => fcTest (u, z)) (o₁ := true) (o₂ := false) (u := [true, false])
      (mem_singleton_true_iff_fcFormula [true])
      (fun h => nomatch h) (fun _ _ y _ => fcTest_eq_true_iff [true] y)
      (fun _ h => nomatch h)).mpr rfl
  · rw [exists_finalCheck_iff (A := ({[true]} : Set Str)) (V := fcTest)
      (s := fun _ u z => fcTest (u, z)) (o₁ := true) (o₂ := false) (u := [true, false])
      (mem_singleton_true_iff_fcFormula [false])
      (fun h => nomatch h) (fun _ _ y _ => fcTest_eq_true_iff [false] y)
      (fun _ h => nomatch h)]
    decide
  · exact (exists_finalCheck_iff (A := ({[true]} : Set Str)) (V := fcTest)
      (s := fun _ u z => fcTest (u, z)) (o₁ := true) (o₂ := true) (u := [true, false])
      (mem_singleton_true_iff_fcFormula [true])
      (fun h => nomatch h) (fun _ h => nomatch h)
      (fun _ _ y _ => fcTest_eq_true_iff [true] y)).mpr rfl
  · rw [exists_finalCheck_iff (A := ({[true]} : Set Str)) (V := fcTest)
      (s := fun _ u z => fcTest (u, z)) (o₁ := true) (o₂ := true) (u := [true, false])
      (mem_singleton_true_iff_fcFormula [false])
      (fun h => nomatch h) (fun _ h => nomatch h)
      (fun _ _ y _ => fcTest_eq_true_iff [false] y)]
    decide

-- Negative unit witnesses: the `exists_finalCheck_iff` equivalence fails across all three
-- branches when the direct-value bit, branch-tag negation, `!V` negation, or `!s` negation flips.
private example :
    ¬((∃ y : Str, y.length = (1 : Polynomial ℕ).eval [true].length ∧
        finalCheck fcTest fcFormula (fun _ u z => fcTest (u, z))
          [true] (false, false, []) y = true) ↔ [true] ∈ ({[true]} : Set Str)) ∧
    ¬((∃ y : Str, y.length = (1 : Polynomial ℕ).eval [false].length ∧
        finalCheck fcTest fcFormula (fun _ u z => fcTest (u, z))
          [false] (true, true, []) y = true) ↔ [false] ∈ ({[true]} : Set Str)) ∧
    ¬((∃ y : Str, y.length = (1 : Polynomial ℕ).eval [false].length ∧
        finalCheck (fun p => !fcTest p) fcFormula (fun _ u z => fcTest (u, z))
          [false] (true, false, [true, false]) y = true) ↔ [false] ∈ ({[true]} : Set Str)) ∧
    ¬((∃ y : Str, y.length = (1 : Polynomial ℕ).eval [false].length ∧
        finalCheck fcTest fcFormula (fun _ u z => !fcTest (u, z))
          [false] (true, true, [true, false]) y = true) ↔ [false] ∈ ({[true]} : Set Str)) := by
  have hlen : [false].length = (1 : Polynomial ℕ).eval [false].length := by
    simp only [Polynomial.eval_one]
    rfl
  have hfc : fcTest ([true, false], fcFormula ([false], [false])) = true :=
    (fcTest_eq_true_iff [false] [false]).mpr ((fcFormula_mem_iff [false] [false]).mpr (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hiff
    obtain ⟨y, _, hy⟩ := hiff.mpr rfl
    simp only [finalCheck, Bool.not_false, Bool.and_false, Bool.false_and, Bool.or_self,
      Bool.false_eq_true] at hy
  · intro hiff
    have hmem : [false] ∈ ({[true]} : Set Str) :=
      hiff.mp ⟨[false], hlen, by
        simp only [finalCheck, fcTest, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
        decide⟩
    exact absurd hmem (by decide)
  · intro hiff
    have hmem : [false] ∈ ({[true]} : Set Str) :=
      hiff.mp ⟨[false], hlen, by
        simp only [finalCheck, hfc, Bool.not_true, Bool.not_false, Bool.false_and,
          Bool.true_and, Bool.false_or, Bool.or_false]⟩
    exact absurd hmem (by decide)
  · intro hiff
    have hmem : [false] ∈ ({[true]} : Set Str) :=
      hiff.mp ⟨[false], hlen, by
        simp only [finalCheck, hfc, Bool.not_true, Bool.not_false, Bool.false_and,
          Bool.true_and, Bool.false_or]⟩
    exact absurd hmem (by decide)

end UnitWitnesses

end Cslib.Complexity.TwoQueries
