/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.PH.OracleCollapse
public import CslibFrontier.Computability.Complexity.Classes.Sparse
public import CslibFrontier.Computability.Complexity.Problems.GraphIsomorphism
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Closure
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.GraphNonIsomorphism
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.ListOracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.OracleNP
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction -- shake: keep
import CslibFrontier.Computability.Complexity.Classes.Sparse.Turing
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Low and high hierarchies within `NP`

Schöning's low and high hierarchies classify languages `A ∈ NP` by the power they add to levels of
the polynomial hierarchy [Schöning][Schoening1983]:

* `Cslib.Complexity.LowP k`: the languages `A ∈ NP` with `Σₖ^A ⊆ Σₖ` (equivalently `Σₖ^A = Σₖ`
  for every instance encoding).
* `Cslib.Complexity.HighP k`: the languages `A ∈ NP` with `Σₖ₊₁ ⊆ Σₖ^A` (equivalently
  `Σₖ^A = Σₖ₊₁` for `k ≥ 1`, and `NP ⊆ P^A` for `k = 0`).

Unlike [Schöning, Definition 4.1, p. 20][Schoening1983], which restricts `L_k` and `H_k` to
nontrivial `NP` languages (excluding `∅` and the universal language), `LowP` and `HighP` include
both `∅` and `Set.univ` (for instance, `HighP_eq_NP_iff` uses `∅`). Moreover, following the remark
after Theorem 4.2 in [Schöning, p. 21][Schoening1983], `HighP 0 = {A ∈ NP | SAT ∈ P^A}` implements
the Turing-complete **variant** of the original polynomial-time many-one-complete `H₀` of
[Schöning, Definition 4.1, p. 20][Schoening1983] (containing every Karp-complete `NP` language).

Both hierarchies are monotone (`LowP_mono`, `HighP_mono`), start at `LowP 0 = P`,
`LowP 1 = NP ∩ coNP`, and the `HighP 0 = {A ∈ NP | SAT ∈ P^A}` variant, and stay disjoint at level
`k` if and only if `PH ≠ Σₖ` (`disjoint_LowP_HighP_iff`, `PH_eq_SigmaP_of_mem_LowP_inter_HighP`).

Two classical placements in the low hierarchy follow:

1. **Ko and Schöning** [KoSchoening1985]:
   * Every sparse language in `NP` lies in `LowP 2` (`NP_inter_SPARSE_subset_LowP_two`). Guessing
     the finite list of all short members of `S` together with their `NP` certificates and checking
     completeness universally eliminates the oracle from any `Σ₂^S` verifier.
   * Every language in `NP ∩ P/poly` lies in `LowP 3` (`NP_inter_PPolyOn_subset_LowP_three`).
     Guessing polynomial circuit advice for `A`, certifying it against `A`'s `NP` verifier in `Π₂`,
     and replaying the oracle verifier against the advice simulates `Σ₃^A` in `Σ₃`.
2. **Schöning** [Schoening1988]:
   * Every language in `NP ∩ coAM` lies in `LowP 2`
     ([Schöning, Theorem 4.4, pp. 320–321][Schoening1988], `NP_inter_coAM_subset_LowP_two`),
     proved via the supporting formal simulation lemma
     `NPWithOracle_subset_AM_of_mem_NP_of_mem_coAM` (`NP^A ⊆ AM` for every instance encoding, using
     canonical transcript replay and amplified shared prefix coins rather than the simultaneous
     XOR-shift amplification of
     [Schöning, Proposition 4.2 and Claim 4.3, pp. 319–320][Schoening1988]).
   * Because `GraphIsomorphism ∈ NP` and `GraphNonIsomorphism ∈ AM`, the encoded graph isomorphism
     language lies in `LowP 2` ([Schöning, Corollary 4.5, p. 321][Schoening1988],
     `image_GraphIsomorphism_mem_LowP_two`; proved via the Goldwasser–Sipser set lower bound for
     `GraphNonIsomorphism ∈ AM` rather than [Schöning, Theorem 3.5, pp. 317–318][Schoening1988]).

## Main definitions

* `Cslib.Complexity.LowP`, `Cslib.Complexity.HighP`: Schöning's low and high hierarchies in `NP`
  (extended to include `∅` and `Set.univ`, with the `HighP 0` Turing-complete variant).

## Main results

* `Cslib.Complexity.LowP_mono`, `Cslib.Complexity.HighP_mono`: monotonicity of both hierarchies.
* `Cslib.Complexity.LowP_zero`, `Cslib.Complexity.LowP_one`,
  `Cslib.Complexity.mem_HighP_zero_iff_SAT_mem_PWithOracle`,
  `Cslib.Complexity.NPComplete.mem_HighP_zero`: base characterizations (with `HighP 0` as the
  Turing-complete variant of `H₀`).
* `Cslib.Complexity.SigmaPWithOracle_eq_SigmaP_of_mem_LowP`,
  `Cslib.Complexity.SigmaP_succ_subset_SigmaPWithOracle_of_mem_HighP`,
  `Cslib.Complexity.SigmaPWithOracle_eq_SigmaP_succ_of_mem_HighP`: arbitrary-encoding transfers.
* `Cslib.Complexity.PH_eq_SigmaP_of_mem_LowP_inter_HighP`,
  `Cslib.Complexity.disjoint_LowP_HighP_iff`, `Cslib.Complexity.LowP_eq_NP_iff`,
  `Cslib.Complexity.HighP_eq_NP_iff`: Schöning's collapse and disjointness theorems.
* `Cslib.Complexity.NP_inter_SPARSE_subset_LowP_two`,
  `Cslib.Complexity.NP_inter_PPolyOn_subset_LowP_three`: Ko–Schöning theorems.
* `Cslib.Complexity.NPWithOracle_subset_AM_of_mem_NP_of_mem_coAM`: formal simulation lemma
  (`NP^A ⊆ AM`) supporting Schöning's `coAM` lowness theorem.
* `Cslib.Complexity.NP_inter_coAM_subset_LowP_two`,
  `Cslib.Complexity.image_GraphIsomorphism_mem_LowP_two`: Schöning's `coAM` and graph isomorphism
  lowness theorems.

## References

* [U. Schöning, *A Low and a High Hierarchy within NP*][Schoening1983]
* [K.-I Ko, U. Schöning, *On Circuit-Size Complexity and the Low Hierarchy in NP*][KoSchoening1985]
* [U. Schöning, *Graph Isomorphism is in the Low Hierarchy*][Schoening1988]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Circuits.Boolean BitString

variable {α : Type} {enc : α ↪ List Bool}

/-! ### Relativized polynomial-hierarchy infrastructure -/

/-- The universal level `k` relative to an oracle `O`. -/
private def PiPWithOracle (O : Set (List Bool)) (k : ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (ps : List (Polynomial ℕ)) (V : α × List Bool → Bool), ps.length = k ∧
    ComputableInPolyTimeWithOracle O V (encProd enc encBits) encBool ∧
      IsAlternatingVerifier enc false ps V L}

private theorem SigmaPWithOracle_zero (O : Set (List Bool)) (enc : α ↪ List Bool) :
    SigmaPWithOracle O 0 enc = PWithOracle O enc := by
  ext L
  constructor
  · rintro ⟨ps, V, hk, hV, hL⟩
    obtain rfl := List.length_eq_zero_iff.1 hk
    exact ⟨fun a => V (a, []), hV.preprocess (.prod .id' (.const [])),
      fun a => by simpa using hL a⟩
  · rintro ⟨f, hf, hL⟩
    exact ⟨[], fun x => f x.1, rfl, hf.preprocess (.fst enc encBits),
      fun a => by simpa using hL a⟩

private theorem SigmaPWithOracle_one (O : Set (List Bool)) (enc : α ↪ List Bool) :
    SigmaPWithOracle O 1 enc = NPWithOracle O enc := by
  ext L
  rw [mem_NPWithOracle]
  constructor
  · rintro ⟨ps, V, hk, hV, hL⟩
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hk
    exact ⟨p, V, hV, isAlternatingVerifier_true_singleton.1 hL⟩
  · rintro ⟨p, V, hV, hL⟩
    exact ⟨[p], V, rfl, hV, isAlternatingVerifier_true_singleton.2 hL⟩

private theorem SigmaP_subset_SigmaPWithOracle (O : Set (List Bool)) (k : ℕ)
    (enc : α ↪ List Bool) : SigmaP k enc ⊆ SigmaPWithOracle O k enc :=
  fun _ ⟨ps, V, hk, hV, hL⟩ => ⟨ps, V, hk, hV.computableInPolyTimeWithOracle O, hL⟩

private theorem compl_mem_PiPWithOracle_iff {O : Set (List Bool)} {k : ℕ} {L : Set α} :
    Lᶜ ∈ PiPWithOracle O k enc ↔ L ∈ SigmaPWithOracle O k enc := by
  constructor
  · rintro ⟨ps, V, hk, hV, hL⟩
    exact ⟨ps, fun x => !V x, hk, hV.map (by fun_prop), by simpa using hL.compl⟩
  · rintro ⟨ps, V, hk, hV, hL⟩
    exact ⟨ps, fun x => !V x, hk, hV.map (by fun_prop), hL.compl⟩

private theorem compl_mem_SigmaPWithOracle_iff {O : Set (List Bool)} {k : ℕ} {L : Set α} :
    Lᶜ ∈ SigmaPWithOracle O k enc ↔ L ∈ PiPWithOracle O k enc := by
  simpa only [compl_compl] using (compl_mem_PiPWithOracle_iff (O := O) (k := k) (L := Lᶜ)).symm

private theorem exists_mem_PiPWithOracle_of_mem_SigmaPWithOracle_succ {O : Set (List Bool)}
    {k : ℕ} {L : Set α} (hL : L ∈ SigmaPWithOracle O (k + 1) enc) :
    ∃ (p : Polynomial ℕ) (B : Set (α × List Bool)), B ∈ PiPWithOracle O k (encProd enc encBits) ∧
      L = {a | ∃ w : List Bool, w.length = p.eval (enc a).length ∧ (a, w) ∈ B} := by
  obtain ⟨ps, V, hlen, hV, hLV⟩ := hL
  obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  obtain ⟨B, g, hg, hB, hLB⟩ := hLV.peel
  exact ⟨p, B, ⟨ps, V ∘ g, by simpa using hlen, hV.preprocess hg, hB⟩, Set.ext hLB⟩

private theorem mem_SigmaPWithOracle_succ_of_exists_PiPWithOracle {O : Set (List Bool)}
    {k : ℕ} {p : Polynomial ℕ} {B : Set (α × List Bool)}
    (hB : B ∈ PiPWithOracle O k (encProd enc encBits)) :
    {a | ∃ w : List Bool, w.length = p.eval (enc a).length ∧ (a, w) ∈ B} ∈
      SigmaPWithOracle O (k + 1) enc := by
  obtain ⟨ps, V, hps, hV, hBV⟩ := hB
  let L : Polynomial ℕ := 2 * Polynomial.X + 1 + p
  have hL (a : α) (w : List Bool) (hw : w.length = p.eval (enc a).length) :
      (encProd enc encBits (a, w)).length = L.eval (enc a).length := by
    simp only [length_encProd, encBits_apply, hw, L, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  refine ⟨p :: ps.map (·.comp L),
    fun x => V ((x.1, x.2.take (p.eval (enc x.1).length)), x.2.drop (p.eval (enc x.1).length)),
    by simp [hps], hV.preprocess (by polytime), fun a => ?_⟩
  simp only [Set.mem_ofPred_eq, List.map_cons, alternation_true_cons, List.map_map,
    Function.comp_def, Polynomial.eval_comp]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  rw [hBV (a, w), hL a w hw]
  exact alternation_congr fun v => by
    simp only [List.take_left' hw, List.drop_left' hw]

private theorem preimage_enc_mem_SigmaPWithOracle {O : Set (List Bool)} {k : ℕ}
    {B : Set (List Bool)} (hB : B ∈ SigmaPWithOracle O k encBits) :
    enc ⁻¹' B ∈ SigmaPWithOracle O k enc := by
  obtain ⟨ps, V, hps, hV, hBV⟩ := hB
  exact ⟨ps, fun x => V (enc x.1, x.2), hps, hV.preprocess (.of_eq fun _ => rfl),
    fun a => hBV (enc a)⟩

private theorem exists_mem_SigmaPWithOracle_encBits_preimage {O : Set (List Bool)} {k : ℕ}
    {L : Set α} (hL : L ∈ SigmaPWithOracle O k enc) :
    ∃ B ∈ SigmaPWithOracle O k encBits, enc ⁻¹' B = L := by
  obtain ⟨ps, V, hps, hV, hLV⟩ := hL
  obtain ⟨g, hg, hgV⟩ := hV.exists_bool_extension
  let W : List Bool × List Bool → Bool := fun p => g (encProd encBits encBits p)
  have hW : ComputableInPolyTimeWithOracle O W (encProd encBits encBits) encBool :=
    hg.preprocess (.of_eq fun _ => rfl)
  refine ⟨{u | Alternation true (ps.map fun p => p.eval u.length) fun w => W (u, w) = true},
    ⟨ps, W, hps, hW, fun _ => Iff.rfl⟩, Set.ext fun a => ?_⟩
  exact (alternation_congr fun w => by rw [show W (enc a, w) = V (a, w) from hgV (a, w)]).trans
    (hLV a).symm

private theorem SigmaPWithOracle_subset_SigmaP_of_encBits {O : Set (List Bool)} {k : ℕ}
    (h : SigmaPWithOracle O k encBits ⊆ SigmaP k encBits) (enc : α ↪ List Bool) :
    SigmaPWithOracle O k enc ⊆ SigmaP k enc := fun _ hL => by
  obtain ⟨B, hB, rfl⟩ := exists_mem_SigmaPWithOracle_encBits_preimage hL
  exact (show PolyTimeReducible enc encBits (enc ⁻¹' B) B from
    ⟨enc, by fun_prop, fun _ => Iff.rfl⟩).mem_SigmaP (h hB)

private theorem SigmaP_subset_SigmaPWithOracle_of_encBits {O : Set (List Bool)} {k j : ℕ}
    (h : SigmaP j encBits ⊆ SigmaPWithOracle O k encBits) (enc : α ↪ List Bool) :
    SigmaP j enc ⊆ SigmaPWithOracle O k enc := fun _ hL => by
  obtain ⟨B, hB, rfl⟩ := exists_mem_SigmaP_encBits_preimage hL
  exact preimage_enc_mem_SigmaPWithOracle (h hB)

private theorem SigmaPWithOracle_subset_SigmaP_succ_of_mem_NP {A : Set (List Bool)}
    (hA : A ∈ NP encBits) {k : ℕ} (hk : 1 ≤ k) :
    ∀ {β : Type} (encB : β ↪ List Bool), SigmaPWithOracle A k encB ⊆ SigmaP (k + 1) encB := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction j with
  | zero =>
    intro _ encB
    rw [SigmaPWithOracle_one]
    exact NPWithOracle_subset_SigmaP_succ (k := 1) (SigmaP_one ▸ hA)
  | succ j ih =>
    intro _ encB L hL
    obtain ⟨p, B, hB, rfl⟩ := exists_mem_PiPWithOracle_of_mem_SigmaPWithOracle_succ hL
    have hBc : Bᶜ ∈ SigmaP (j + 1 + 1) (encProd encB encBits) :=
      ih (encProd encB encBits) (compl_mem_SigmaPWithOracle_iff.mpr hB)
    exact mem_SigmaP_succ_iff.mpr ⟨p, B, compl_mem_SigmaP_iff.mp hBc, rfl⟩

private theorem mem_PiP_of_mem_P {k : ℕ} {L : Set α} (hL : L ∈ P enc) : L ∈ PiP k enc :=
  PiP_mono (Nat.zero_le k) (by simpa only [PiP_zero] using hL)

private theorem mem_SigmaP_of_mem_P {k : ℕ} {L : Set α} (hL : L ∈ P enc) : L ∈ SigmaP k enc :=
  SigmaP_mono (Nat.zero_le k) (by simpa only [SigmaP_zero] using hL)

private theorem exists_undelimit_eq_of_length_le {w : List Bool} {n : ℕ} (hw : w.length ≤ n) :
    ∃ u : List Bool, u.length = 2 * n + 1 ∧ undelimit u = w ∧
      delimit w ++ dropDelimited u = u :=
  ⟨delimit w ++ List.replicate (2 * n + 1 - (delimit w).length) false, by enc_len,
    undelimit_delimit_append .., by rw [dropDelimited_delimit_append]⟩

/-- Shared `Π₁` completeness test for `NP` sets on short words (used in both Ko–Schöning
theorems): testing `∀ z, |z| ≤ m(|x.1|) → z ∈ A → test (x, z) = true` lies in `Π₁`. -/
private theorem forall_short_mem_NP_imp_mem_PiP_one {A : Set (List Bool)} (hA : A ∈ NP encBits)
    (m : Polynomial ℕ) {test : (List Bool × List Bool) × List Bool → Bool}
    (htest : ComputableInPolyTime test (encProd (encProd encBits encBits) encBits) encBool) :
    {x : List Bool × List Bool | ∀ z : List Bool, z.length ≤ m.eval x.1.length →
      z ∈ A → test (x, z) = true} ∈ PiP 1 (encProd encBits encBits) := by
  obtain ⟨pA, VA, hVA, hAV⟩ := mem_NP.mp hA
  rw [PiP_one_eq_coNP, mem_coNP]
  have hcomp : {x : List Bool × List Bool | ∃ zc : List Bool × List Bool,
      zc.1.length ≤ m.eval x.1.length ∧ zc.2.length = pA.eval zc.1.length ∧ VA zc = true ∧
        test (x, zc.1) = false} ∈ NP (encProd encBits encBits) := by
    refine mem_NP_of_witness (p := 2 * m + 1 + pA.comp m) (Decoder.pair .bits .bits)
      (check := fun y => decide (y.2.1.length ≤ m.eval y.1.1.length) &&
        decide (y.2.2.length = pA.eval y.2.1.length) && VA y.2 && !test (y.1, y.2.1))
      (by polytime) (fun _ _ => by simp [and_assoc]) fun x zc hzc => ⟨zc, hzc, ?_⟩
    have h1 : m.eval x.1.length ≤ m.eval (encProd encBits encBits x).length :=
      m.eval_mono (length_le_encProd_left encBits encBits x)
    have h2 : pA.eval zc.1.length ≤ (pA.comp m).eval (encProd encBits encBits x).length :=
      (pA.eval_mono (hzc.1.trans h1)).trans_eq (Polynomial.eval_comp ..).symm
    simp only [length_encProd, encBits_apply, hzc.2.1, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_one] at h1 h2 ⊢
    omega
  convert hcomp using 1
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Bool.not_eq_true, hAV]
  exact ⟨fun ⟨z, hz, ⟨c, hc, hVc⟩, hf⟩ => ⟨(z, c), hz, hc, hVc, hf⟩,
    fun ⟨⟨z, c⟩, hz, hc, hVc, hf⟩ => ⟨z, hz, ⟨c, hc, hVc⟩, hf⟩⟩

/-! ### Schöning's low and high hierarchies in `NP` -/

/-- The `k`-th level of Schöning's low hierarchy within `NP`
[Schöning, Definition 4.1, p. 20][Schoening1983]: languages `A ∈ NP encBits` whose oracle adds no
power to `Σₖ` (`Σₖ^A ⊆ Σₖ`). Unlike Definition 4.1, which restricts to nontrivial `NP` languages,
`LowP k` includes both `∅` and `Set.univ`. -/
@[expose]
def LowP (k : ℕ) : Set (Set (List Bool)) :=
  {A | A ∈ NP encBits ∧ SigmaPWithOracle A k encBits ⊆ SigmaP k encBits}

/-- The `k`-th level of Schöning's high hierarchy within `NP`
[Schöning, Definition 4.1, p. 20][Schoening1983]: languages `A ∈ NP encBits` whose oracle raises
`Σₖ` to contain `Σₖ₊₁` (`Σₖ₊₁ ⊆ Σₖ^A`). Following the remark in
[Schöning, p. 21][Schoening1983], at `k = 0` this implements the Turing-complete **variant**
`{A ∈ NP encBits | SAT ∈ P^A}` (`mem_HighP_zero_iff_SAT_mem_PWithOracle`) rather than the original
polynomial-time many-one-complete `H₀` of Definition 4.1 (p. 20); moreover, unlike Definition 4.1,
`HighP k` includes both `∅` and `Set.univ`. -/
@[expose]
def HighP (k : ℕ) : Set (Set (List Bool)) :=
  {A | A ∈ NP encBits ∧ SigmaP (k + 1) encBits ⊆ SigmaPWithOracle A k encBits}

/-- Membership in `LowP k` transfers `Σₖ^A = Σₖ` to every instance encoding. -/
theorem SigmaPWithOracle_eq_SigmaP_of_mem_LowP {k : ℕ} {A : Set (List Bool)} (hA : A ∈ LowP k)
    (enc : α ↪ List Bool) : SigmaPWithOracle A k enc = SigmaP k enc :=
  (SigmaPWithOracle_subset_SigmaP_of_encBits hA.2 enc).antisymm
    (SigmaP_subset_SigmaPWithOracle A k enc)

/-- Membership in `HighP k` transfers `Σₖ₊₁ ⊆ Σₖ^A` to every instance encoding (including `k = 0`,
where `Σ₀^A = P^A` need not lie in `Σ₁ = NP`). -/
theorem SigmaP_succ_subset_SigmaPWithOracle_of_mem_HighP {k : ℕ} {A : Set (List Bool)}
    (hA : A ∈ HighP k) (enc : α ↪ List Bool) : SigmaP (k + 1) enc ⊆ SigmaPWithOracle A k enc :=
  SigmaP_subset_SigmaPWithOracle_of_encBits hA.2 enc

/-- For `k ≥ 1`, membership in `HighP k` gives `Σₖ^A = Σₖ₊₁` at every instance encoding. -/
theorem SigmaPWithOracle_eq_SigmaP_succ_of_mem_HighP {k : ℕ} (hk : 1 ≤ k) {A : Set (List Bool)}
    (hA : A ∈ HighP k) (enc : α ↪ List Bool) : SigmaPWithOracle A k enc = SigmaP (k + 1) enc :=
  (SigmaPWithOracle_subset_SigmaP_succ_of_mem_NP hA.1 hk enc).antisymm
    (SigmaP_succ_subset_SigmaPWithOracle_of_mem_HighP hA enc)

/-- **Monotonicity of the low hierarchy:** `LowP k ⊆ LowP (k + 1)`
[Schöning, Theorem 4.2(i), pp. 20–21][Schoening1983] (extended to include `∅` and `Set.univ`). -/
theorem LowP_mono : Monotone LowP :=
  monotone_nat_of_le_succ fun k A hA => ⟨hA.1, fun L hL => by
    obtain ⟨p, B, hB, rfl⟩ := exists_mem_PiPWithOracle_of_mem_SigmaPWithOracle_succ hL
    have hBc : Bᶜ ∈ SigmaP k (encProd encBits encBits) :=
      (SigmaPWithOracle_eq_SigmaP_of_mem_LowP hA _).subset
        (compl_mem_SigmaPWithOracle_iff.mpr hB)
    exact mem_SigmaP_succ_iff.mpr ⟨p, B, compl_mem_SigmaP_iff.mp hBc, rfl⟩⟩

/-- **Monotonicity of the high hierarchy:** `HighP k ⊆ HighP (k + 1)`
[Schöning, Theorem 4.2(ii), pp. 20–21][Schoening1983] (extended to the `k = 0` Turing-complete
variant of p. 21 and to include `∅` and `Set.univ`). -/
theorem HighP_mono : Monotone HighP :=
  monotone_nat_of_le_succ fun k A hA => ⟨hA.1, fun L hL => by
    obtain ⟨p, B, hB, rfl⟩ := mem_SigmaP_succ_iff.mp hL
    have hBc : Bᶜ ∈ SigmaPWithOracle A k (encProd encBits encBits) :=
      SigmaP_succ_subset_SigmaPWithOracle_of_mem_HighP hA _ (compl_mem_SigmaP_iff.mpr hB)
    exact mem_SigmaPWithOracle_succ_of_exists_PiPWithOracle
      (compl_mem_SigmaPWithOracle_iff.mp hBc)⟩

/-- **Base level `Low₀ = P`** [Schöning, Theorem 4.2(i), pp. 20–21][Schoening1983] (extended to
include `∅` and `Set.univ`). -/
theorem LowP_zero : LowP 0 = P encBits := by
  ext A
  simp only [LowP, Set.mem_ofPred_eq, SigmaPWithOracle_zero, SigmaP_zero]
  exact ⟨fun h => h.2 (mem_PWithOracle_self A),
    fun h => ⟨P_subset_NP h, (PWithOracle_eq_P h encBits).subset⟩⟩

/-- **First low level `Low₁ = NP ∩ coNP`** [Schöning, Theorem 5.1, p. 24][Schoening1983] (extended
to include `∅` and `Set.univ`). -/
theorem LowP_one : LowP 1 = NP encBits ∩ coNP encBits := by
  ext A
  simp only [LowP, Set.mem_ofPred_eq, SigmaPWithOracle_one, SigmaP_one]
  constructor
  · intro h
    exact NPWithOracle_eq_NP_iff.mp (h.2.antisymm (NP_subset_NPWithOracle A encBits))
  · intro h
    exact ⟨h.1, (NPWithOracle_eq_NP_iff.mpr h).subset⟩

/-- **Variant base high level `High₀`:** characterizes `HighP 0` as the `NP` languages (including
`∅` and `Set.univ`) to which `SAT` Turing-reduces. This implements the Turing-complete variant
noted in the remark on [Schöning, p. 21][Schoening1983], rather than the original many-one-complete
`H₀` of [Schöning, Definition 4.1, p. 20][Schoening1983]. -/
theorem mem_HighP_zero_iff_SAT_mem_PWithOracle {A : Set (List Bool)} :
    A ∈ HighP 0 ↔ A ∈ NP encBits ∧ SAT ∈ PWithOracle A encCNF := by
  simp only [HighP, Set.mem_ofPred_eq, Nat.zero_add, SigmaP_one, SigmaPWithOracle_zero]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun hSAT L hL =>
      (CookLevin.SAT_npHard encBits L hL).mem_PWithOracle hSAT⟩
  have htr : SigmaP 1 encCNF ⊆ SigmaPWithOracle A 0 encCNF :=
    SigmaP_subset_SigmaPWithOracle_of_encBits (by simpa [SigmaP_one, SigmaPWithOracle_zero] using h)
      encCNF
  simpa [SigmaP_one, SigmaPWithOracle_zero] using htr (SigmaP_one.symm ▸ CookLevin.SAT_npComplete.1)

/-- Every Karp-complete `NP` language lies in the `HighP 0` Turing-complete variant (corresponding
to the original many-one-complete `H₀` of [Schöning, Definition 4.1, p. 20][Schoening1983]). -/
theorem NPComplete.mem_HighP_zero {A : Set (List Bool)} (hA : NPComplete encBits A) :
    A ∈ HighP 0 :=
  mem_HighP_zero_iff_SAT_mem_PWithOracle.mpr
    ⟨hA.1, (hA.2 encCNF SAT CookLevin.SAT_npComplete.1).mem_PWithOracle (mem_PWithOracle_self A)⟩

/-- **Schöning's collapse theorem** [Schöning, Theorem 4.3, p. 21][Schoening1983]: if some language
lies in both `LowP k` and `HighP k` (including the `k = 0` variant and `∅`/`Set.univ`), then
`PH = Σₖ` for every instance encoding. -/
theorem PH_eq_SigmaP_of_mem_LowP_inter_HighP {k : ℕ} {A : Set (List Bool)}
    (hA : A ∈ LowP k ∩ HighP k) (enc : α ↪ List Bool) : PH enc = SigmaP k enc :=
  PH_eq_SigmaP_of_SigmaP_succ_encBits_eq_SigmaP
    ((hA.2.2.trans hA.1.2).antisymm (SigmaP_subset_SigmaP_succ k))

/-- **Schöning's full-lowness criterion** [Schöning, Theorem 4.3, p. 21][Schoening1983]:
`LowP k = NP` if and only if `PH = Σₖ` (on the extended hierarchies including `∅` and
`Set.univ`). -/
theorem LowP_eq_NP_iff {k : ℕ} : LowP k = NP encBits ↔ PH encBits = SigmaP k encBits := by
  constructor
  · intro h
    have hsat_high : encCNF '' SAT ∈ HighP k :=
      HighP_mono (Nat.zero_le k)
        (mem_HighP_zero_iff_SAT_mem_PWithOracle.mpr
          ⟨image_SAT_mem_NP,
            (show PolyTimeReducible encCNF encBits SAT (encCNF '' SAT) from
              ⟨encCNF, by fun_prop, fun φ => by simp [encCNF.injective.eq_iff]⟩).mem_PWithOracle
              (mem_PWithOracle_self _)⟩)
    exact PH_eq_SigmaP_of_mem_LowP_inter_HighP ⟨h.symm ▸ image_SAT_mem_NP, hsat_high⟩ encBits
  · intro h
    have hsucc : SigmaP (k + 1) encBits = SigmaP k encBits :=
      SigmaP_succ_eq_SigmaP_of_PH_eq_SigmaP h
    refine Set.Subset.antisymm (fun _ hA => hA.1) fun A hA => ⟨hA, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [SigmaPWithOracle_zero, SigmaP_zero]
      rw [Nat.zero_add, SigmaP_one, SigmaP_zero] at hsucc
      exact (PWithOracle_eq_P (hsucc.subset hA) encBits).subset
    · exact (SigmaPWithOracle_subset_SigmaP_succ_of_mem_NP hA hk encBits).trans hsucc.subset

/-- **Schöning's full-highness criterion** [Schöning, Theorem 4.3, p. 21][Schoening1983]:
`HighP k = NP` if and only if `PH = Σₖ` (on the extended hierarchies including `∅` and `Set.univ`;
the forward direction uses `∅ ∈ LowP k`). -/
theorem HighP_eq_NP_iff {k : ℕ} : HighP k = NP encBits ↔ PH encBits = SigmaP k encBits := by
  constructor
  · intro h
    have hempty_low : (∅ : Set (List Bool)) ∈ LowP k :=
      LowP_mono (Nat.zero_le k) (LowP_zero.symm ▸ empty_mem_P)
    exact PH_eq_SigmaP_of_mem_LowP_inter_HighP
      ⟨hempty_low, h.symm ▸ P_subset_NP empty_mem_P⟩ encBits
  · intro h
    have hsucc : SigmaP (k + 1) encBits = SigmaP k encBits :=
      SigmaP_succ_eq_SigmaP_of_PH_eq_SigmaP h
    exact Set.Subset.antisymm (fun _ hA => hA.1) fun A hA =>
      ⟨hA, hsucc.subset.trans (SigmaP_subset_SigmaPWithOracle A k encBits)⟩

/-- **Schöning's disjointness theorem** [Schöning, Theorem 4.3, p. 21][Schoening1983]: `LowP k` and
`HighP k` are disjoint if and only if `PH ≠ Σₖ` (on the extended hierarchies including `∅` and
`Set.univ`). -/
theorem disjoint_LowP_HighP_iff {k : ℕ} :
    Disjoint (LowP k) (HighP k) ↔ PH encBits ≠ SigmaP k encBits := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  refine not_congr ⟨fun ⟨A, hA⟩ => PH_eq_SigmaP_of_mem_LowP_inter_HighP hA encBits, fun h => ?_⟩
  exact ⟨∅, (LowP_eq_NP_iff.mpr h).symm ▸ P_subset_NP empty_mem_P,
    (HighP_eq_NP_iff.mpr h).symm ▸ P_subset_NP empty_mem_P⟩

/-! ### Ko–Schöning: `NP ∩ SPARSE ⊆ Low₂` -/

/-- Witness decoder for `(w₁, pairs)` in the Ko–Schöning `Σ₂` simulation of `Σ₂^S`. -/
private def sparseWitnessDecoder :
    Decoder (encProd encBits (encList (encProd encBits encBits))) :=
  Decoder.pair .bits (Decoder.list (Decoder.pair .bits .bits))

private def sparseWitnessDec (u : List Bool) : List Bool × List (List Bool × List Bool) :=
  sparseWitnessDecoder.decode (undelimit u)

@[local fun_prop]
private theorem computableInPolyTime_sparseWitnessDec :
    ComputableInPolyTime sparseWitnessDec encBits
      (encProd encBits (encList (encProd encBits encBits))) :=
  sparseWitnessDecoder.computableInPolyTime.comp ComputableInPolyTime.undelimit

/-- Deterministic prefix check for a sparse-oracle witness `(w₁, pairs)`: `u` is a framed witness
whose `w₁` has length `p₁(|a|)` and whose `pairs` each certify a member of `S` of length at most
`m(|a|)`. -/
private def sparseWitnessCheck (p₁ m pS : Polynomial ℕ) (VS : List Bool × List Bool → Bool)
    (x : List Bool × List Bool) : Bool :=
  let wp := sparseWitnessDec x.2
  decide (delimit (encProd encBits (encList (encProd encBits encBits)) wp) ++
      dropDelimited x.2 = x.2) &&
    decide (wp.1.length = p₁.eval x.1.length) &&
    wp.2.all fun sc =>
      decide (sc.1.length ≤ m.eval x.1.length) &&
        decide (sc.2.length = pS.eval sc.1.length) && VS sc

/-- Every sparse `S ∈ NP` has a polynomially short certified listing of all members of length at
most `m(|a|)` paired with any word `w₁` of length `p₁(|a|)`. -/
private theorem exists_sparse_witness_pair {S : Set (List Bool)} {p₁ m pS : Polynomial ℕ}
    {VS : List Bool × List Bool → Bool} {c d : ℕ}
    (hSV : ∀ s, s ∈ S ↔ ∃ w : List Bool, w.length = pS.eval s.length ∧ VS (s, w) = true)
    (hcensus : ∀ n, (shortMembers S n).length ≤ c * (n + 1) ^ d)
    (a w₁ : List Bool) (hw₁ : w₁.length = p₁.eval a.length) :
    ∃ pairs : List (List Bool × List Bool),
      pairs.map Prod.fst = shortMembers S (m.eval a.length) ∧
      (∀ sc ∈ pairs, sc.1.length ≤ m.eval a.length ∧ sc.2.length = pS.eval sc.1.length ∧
        VS sc = true) ∧
      (encProd encBits (encList (encProd encBits encBits)) (w₁, pairs)).length ≤
        (2 * p₁ + 1 + Polynomial.C c * (m + 1) ^ d * (4 * m + 2 * pS.comp m + 3)).eval
          a.length := by
  classical
  let pairs := (shortMembers S (m.eval a.length)).map fun s =>
    (s, if hs : s ∈ S then ((hSV s).1 hs).choose else [])
  have hpairs : ∀ sc ∈ pairs, sc.1.length ≤ m.eval a.length ∧ sc.2.length = pS.eval sc.1.length ∧
      VS sc = true := fun sc hsc => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsc
    have hmem := mem_shortMembers.mp hs
    simpa [hmem.1] using ⟨hmem.2, ((hSV s).1 hmem.1).choose_spec⟩
  refine ⟨pairs, by simp [pairs, List.map_map, Function.comp_def], hpairs, ?_⟩
  have hlist : (encList (encProd encBits encBits) pairs).length ≤
      c * (m.eval a.length + 1) ^ d *
        (4 * m.eval a.length + 2 * pS.eval (m.eval a.length) + 3) := by
    rw [length_encList]
    refine (List.sum_map_le_length_mul fun sc hsc => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [pairs] using hcensus (m.eval a.length)))
    have hsc1 := (hpairs sc hsc).1
    have hpS := pS.eval_mono hsc1
    enc_len [(hpairs sc hsc).2.1]
  rw [length_encProd, encBits_apply, hw₁]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_ofNat]
  omega

/-- **Ko–Schöning theorem for sparse sets** [KoSchoening1985]: every sparse language in `NP` lies
in `LowP 2`. -/
theorem NP_inter_SPARSE_subset_LowP_two : NP encBits ∩ SPARSE encBits ⊆ LowP 2 := by
  rintro S ⟨hS, hsparse⟩
  refine ⟨hS, fun L ⟨ps, V, hps, hV, hLV⟩ => ?_⟩
  obtain ⟨p₁, p₂, rfl⟩ := List.length_eq_two.1 hps
  obtain ⟨F, q, hF, hFS⟩ := hV.exists_listOracle_bool
  obtain ⟨pS, VS, hVS, hSV⟩ := mem_NP.mp hS
  obtain ⟨c, d, hcensus⟩ := exists_length_shortMembers_le hsparse
  let m : Polynomial ℕ := q.comp (2 * Polynomial.X + 1 + (p₁ + p₂))
  let P₀ : Polynomial ℕ := 2 * p₁ + 1 + Polynomial.C c * (m + 1) ^ d * (4 * m + 2 * pS.comp m + 3)
  have hB₀ : {x : List Bool × List Bool | sparseWitnessCheck p₁ m pS VS x = true} ∈
      PiP 1 (encProd encBits encBits) :=
    mem_PiP_of_mem_P ⟨_, by polytime [sparseWitnessCheck], fun _ => Iff.rfl⟩
  have hB₁ : {x : List Bool × List Bool | ∀ w₂ : List Bool, w₂.length = p₂.eval x.1.length →
      F ((x.1, (sparseWitnessDec x.2).1 ++ w₂), (sparseWitnessDec x.2).2.map Prod.fst) = true} ∈
      PiP 1 (encProd encBits encBits) :=
    mem_PiP_of_forall_length (enc := encProd encBits encBits) (k := 1) le_rfl
      (N := fun x => p₂.eval x.1.length) (by fun_prop)
      (C := {y | F ((y.1.1, (sparseWitnessDec y.1.2).1 ++ y.2),
        (sparseWitnessDec y.1.2).2.map Prod.fst) = true})
      (mem_PiP_of_mem_P ⟨_, by polytime, fun _ => Iff.rfl⟩)
  have hB₂ : {x : List Bool × List Bool | ∀ s : List Bool, s.length ≤ m.eval x.1.length →
      s ∈ S → s ∈ (sparseWitnessDec x.2).2.map Prod.fst} ∈ PiP 1 (encProd encBits encBits) := by
    convert forall_short_mem_NP_imp_mem_PiP_one hS m
      (test := fun y => ((sparseWitnessDec y.1.2).2.map Prod.fst).any fun s => decide (s = y.2))
      (by polytime) using 1
    ext x
    simp
  refine mem_SigmaP_succ_iff.mpr ⟨2 * P₀ + 1, _, inter_mem_PiP hB₀ (inter_mem_PiP hB₁ hB₂), ?_⟩
  ext a
  simp only [hLV a, encBits_apply, List.map_cons, List.map_nil, alternation_true_cons,
    alternation_false_cons, alternation_nil, List.append_nil, Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine ⟨fun ⟨w₁, hw₁, hall⟩ => ?_, fun ⟨u, _, hcheck, hFok, hcomp⟩ => ?_⟩
  · obtain ⟨pairs, hmap, hpairs, hlen⟩ :=
      exists_sparse_witness_pair (m := m) hSV hcensus a w₁ hw₁
    obtain ⟨u, hu, hund, hdrop⟩ := exists_undelimit_eq_of_length_le hlen
    have hdecu : sparseWitnessDec u = (w₁, pairs) := by
      rw [sparseWitnessDec, hund, sparseWitnessDecoder.decode_enc]
    refine ⟨u, by simpa only [P₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one] using hu, ?_, fun w₂ hw₂ => ?_, fun s hs hmem =>
        hdecu ▸ hmap ▸ mem_shortMembers.mpr ⟨hmem, hs⟩⟩
    · simp only [sparseWitnessCheck, hdecu, hdrop, hw₁, decide_true, Bool.and_eq_true,
        List.all_eq_true, true_and]
      exact fun sc hsc => by simpa [and_assoc] using hpairs sc hsc
    · rw [hdecu, hmap, hFS (a, w₁ ++ w₂) _ fun w hw => by
        have hq : q.eval (encProd encBits encBits (a, w₁ ++ w₂)).length = m.eval a.length := by
          simp [m, hw₁, hw₂]
        simp [mem_shortMembers, hq ▸ hw]]
      exact hall w₂ hw₂
  · simp only [sparseWitnessCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
    obtain ⟨⟨-, hw₁⟩, hpairs⟩ := hcheck
    refine ⟨(sparseWitnessDec u).1, hw₁, fun w₂ hw₂ => ?_⟩
    rw [← hFS (a, (sparseWitnessDec u).1 ++ w₂) _ fun w hw => by
      have hqm : q.eval (encProd encBits encBits (a, (sparseWitnessDec u).1 ++ w₂)).length =
          m.eval a.length := by
        simp [m, hw₁, hw₂]
      exact ⟨fun hmem => let ⟨sc, hsc, hscw⟩ := List.mem_map.mp hmem
          hscw ▸ (hSV sc.1).2 ⟨sc.2, (hpairs sc hsc).1.2, (hpairs sc hsc).2⟩,
        hcomp w (hqm ▸ hw)⟩]
    exact hFok w₂ hw₂

/-! ### Ko–Schöning: `NP ∩ P/poly ⊆ Low₃` -/

/-- Replay check for an oracle machine against guessed circuit advice `α`: `t` is the canonical
oracle reply transcript answered by `evalAdvice (S.eval |a|) (W.eval |a|) α`, and the replayed
output is `[true]`. -/
private def adviceReplayCheck {k mSt : ℕ}
    (machine : Turing.MultiTapePTM k Bool (Fin mSt) Unit) (S W : Polynomial ℕ)
    (a w₁ α w₂ w₃ t : List Bool) : Bool :=
  let inp := encProd encBits encBits (a, w₁ ++ (w₂ ++ w₃))
  decide (machine.replayOutput inp t = [true]) &&
    (List.range t.length).all fun i =>
      let cfg := machine.replayPrefix inp t i
      decide (t.getD i false =
        if (machine.pendingQuery cfg).isSome then
          evalAdvice (S.eval a.length) (W.eval a.length) α (machine.pendingRequest cfg)
        else false)

@[local fun_prop]
private theorem computableInPolyTime_adviceReplayCheck {k mSt : ℕ}
    (machine : Turing.MultiTapePTM k Bool (Fin mSt) Unit) (p₁ p₃ S W : Polynomial ℕ) :
    ComputableInPolyTime (fun z : ((List Bool × List Bool) × List Bool) × List Bool =>
      adviceReplayCheck machine S W z.1.1.1 (z.1.1.2.take (p₁.eval z.1.1.1.length))
        (z.1.1.2.drop (p₁.eval z.1.1.1.length)) z.1.2 (z.2.take (p₃.eval z.1.1.1.length))
        (z.2.drop (p₃.eval z.1.1.1.length)))
      (encProd (encProd (encProd encBits encBits) encBits) encBits) encBool := by
  have _ := machine.computableInPolyTime_replayOutput
  have harg : ComputableInPolyTime
      (fun y : (((List Bool × List Bool) × List Bool) × List Bool) × ℕ =>
        ((encProd encBits encBits (y.1.1.1.1,
            y.1.1.1.2.take (p₁.eval y.1.1.1.1.length) ++
              (y.1.1.2 ++ y.1.2.take (p₃.eval y.1.1.1.1.length))),
          y.1.2.drop (p₃.eval y.1.1.1.1.length)), y.2))
      (encProd (encProd (encProd (encProd encBits encBits) encBits) encBits) encUnary)
      Turing.MultiTapePTM.encReplayArgs := by polytime
  have _ := machine.replayPrefix_isQuery_pt.comp harg
  have _ := machine.replayPrefix_pendingRequest_pt.comp harg
  polytime [adviceReplayCheck]

open Classical in
private theorem adviceReplayCheck_iff {A : Set (List Bool)} {k mSt : ℕ}
    {machine : Turing.MultiTapePTM k Bool (Fin mSt) Unit} {S W : Polynomial ℕ}
    {a w₁ α w₂ w₃ t : List Bool} {b : Bool}
    (hout : machine.replayOutput (encProd encBits encBits (a, w₁ ++ (w₂ ++ w₃)))
      (machine.oracleReplies (fun q => decide (q ∈ A)) t.length
        (encProd encBits encBits (a, w₁ ++ (w₂ ++ w₃)))) = encBool b)
    (hadv : ∀ q : List Bool, q.length ≤ t.length →
      (evalAdvice (S.eval a.length) (W.eval a.length) α q = true ↔ q ∈ A)) :
    adviceReplayCheck machine S W a w₁ α w₂ w₃ t = true ↔
      b = true ∧ t = machine.oracleReplies (fun q => decide (q ∈ A)) t.length
        (encProd encBits encBits (a, w₁ ++ (w₂ ++ w₃))) := by
  set inp := encProd encBits encBits (a, w₁ ++ (w₂ ++ w₃))
  simp only [adviceReplayCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  have hcan : (∀ i < t.length, t.getD i false =
      if (machine.pendingQuery (machine.replayPrefix inp t i)).isSome then
        evalAdvice (S.eval a.length) (W.eval a.length) α
          (machine.pendingRequest (machine.replayPrefix inp t i))
      else false) ↔ t = machine.oracleReplies (fun q => decide (q ∈ A)) t.length inp := by
    rw [machine.eq_oracleReplies_iff]
    refine forall₂_congr fun i hi => ?_
    have hq := (machine.length_pendingRequest_replayPrefix_le inp t i).trans (Nat.min_le_right _ _)
    rw [Bool.eq_iff_iff.mpr ((hadv _ hq).trans decide_eq_true_iff.symm)]
  rw [hcan]
  exact ⟨fun ⟨hrep, ht⟩ => ⟨by rw [ht, hout] at hrep; cases b <;> simp [encBool_apply] at hrep ⊢,
      ht⟩,
    fun ⟨hb, ht⟩ => ⟨by rw [ht, hout, hb]; rfl, ht⟩⟩

private theorem forall_short_iff_mem_NP_mem_PiP_two {A : Set (List Bool)} (hA : A ∈ NP encBits)
    (m : Polynomial ℕ) {test : (List Bool × List Bool) × List Bool → Bool}
    (htest : ComputableInPolyTime test (encProd (encProd encBits encBits) encBits) encBool) :
    {x : List Bool × List Bool | ∀ z : List Bool, z.length ≤ m.eval x.1.length →
      (test (x, z) = true ↔ z ∈ A)} ∈ PiP 2 (encProd encBits encBits) := by
  have h1 : _ ∈ PiP 2 (encProd encBits encBits) :=
    PiP_mono (by omega : 1 ≤ 2) (forall_short_mem_NP_imp_mem_PiP_one hA m htest)
  have h2 : {x : List Bool × List Bool | ∀ w : List Bool, w.length = (2 * m + 1).eval x.1.length →
      (undelimit w).length ≤ m.eval x.1.length →
        test (x, undelimit w) = true → undelimit w ∈ A} ∈ PiP 2 (encProd encBits encBits) := by
    refine mem_PiP_of_forall_length (enc := encProd encBits encBits) (k := 2) (by omega)
      (N := fun x => (2 * m + 1).eval x.1.length) (by fun_prop)
      (C := {y | (undelimit y.2).length ≤ m.eval y.1.1.length →
        test (y.1, undelimit y.2) = true → undelimit y.2 ∈ A}) ?_
    have hguard : {y : (List Bool × List Bool) × List Bool |
        !(decide ((undelimit y.2).length ≤ m.eval y.1.1.length) &&
          test (y.1, undelimit y.2)) = true} ∈
        SigmaP 1 (encProd (encProd encBits encBits) encBits) :=
      mem_SigmaP_of_mem_P ⟨_, by polytime, fun _ => Iff.rfl⟩
    have hmemA : {y : (List Bool × List Bool) × List Bool | undelimit y.2 ∈ A} ∈
        SigmaP 1 (encProd (encProd encBits encBits) encBits) :=
      (show PolyTimeReducible (encProd (encProd encBits encBits) encBits) encBits _ A from
        ⟨fun y => undelimit y.2, by polytime, fun _ => Iff.rfl⟩).mem_SigmaP (SigmaP_one ▸ hA)
    convert SigmaP_subset_PiP_succ 1 (union_mem_SigmaP hguard hmemA) using 1
    ext y
    simp [or_iff_not_imp_left, and_imp]
  convert inter_mem_PiP h1 h2 using 1
  ext x
  refine ⟨fun h => ⟨fun z hz hza => (h z hz).2 hza, fun w _ hzw ht => (h _ hzw).1 ht⟩,
    fun ⟨hc, hs⟩ z hz => ⟨fun ht => ?_, hc z hz⟩⟩
  obtain ⟨w, hw, hund, -⟩ := exists_undelimit_eq_of_length_le hz
  exact hund ▸ hs w (by simpa using hw) (by simpa [hund] using hz) (by simpa [hund] using ht)

/-- **Ko–Schöning theorem for `P/poly`** [KoSchoening1985]: every language in `NP ∩ P/poly` lies in
`LowP 3`. -/
theorem NP_inter_PPolyOn_subset_LowP_three : NP encBits ∩ PPolyOn encBits ⊆ LowP 3 := by
  classical
  rintro A ⟨hA, Lpp, hLpp, hAL⟩
  obtain rfl : A = Lpp := Set.ext hAL
  refine ⟨hA, fun L ⟨ps, V, hps, hV, hLV⟩ => ?_⟩
  obtain ⟨p₁, p₂, p₃, rfl⟩ : ∃ p₁ p₂ p₃, ps = [p₁, p₂, p₃] := by
    rcases ps with _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, _ | _⟩⟩⟩ <;> simp at hps
    exact ⟨p₁, p₂, p₃, rfl⟩
  obtain ⟨k, mSt, machine, T, hout⟩ := hV.exists_replayOutput
  let m : Polynomial ℕ := T.comp (2 * Polynomial.X + 1 + (p₁ + p₂ + p₃))
  obtain ⟨S, W, Padv, adv, hlen_adv, -, heval_adv⟩ := PPoly.exists_evalAdvice hLpp m
  have hC₁ : {x : List Bool × List Bool | ∀ z : List Bool, z.length ≤ m.eval x.1.length →
      (evalAdvice (S.eval x.1.length) (W.eval x.1.length)
        (x.2.drop (p₁.eval x.1.length)) z = true ↔ z ∈ A)} ∈ PiP 2 (encProd encBits encBits) :=
    forall_short_iff_mem_NP_mem_PiP_two hA m
      (test := fun y : (List Bool × List Bool) × List Bool =>
        evalAdvice (S.eval y.1.1.length) (W.eval y.1.1.length)
          (y.1.2.drop (p₁.eval y.1.1.length)) y.2) (by polytime)
  have hC₂ : {x : List Bool × List Bool | ∀ w₂ : List Bool, w₂.length = p₂.eval x.1.length →
      ∃ wt : List Bool, wt.length = (p₃ + m).eval x.1.length ∧
        adviceReplayCheck machine S W x.1 (x.2.take (p₁.eval x.1.length))
          (x.2.drop (p₁.eval x.1.length)) w₂ (wt.take (p₃.eval x.1.length))
          (wt.drop (p₃.eval x.1.length)) = true} ∈ PiP 2 (encProd encBits encBits) :=
    mem_PiP_of_forall_length (enc := encProd encBits encBits) (k := 2) (by omega)
      (N := fun x => p₂.eval x.1.length) (by fun_prop) (SigmaP_subset_PiP_succ 1
        (mem_SigmaP_of_exists_length (enc := encProd (encProd encBits encBits) encBits) (k := 1)
          le_rfl (N := fun y => (p₃ + m).eval y.1.1.length) (by fun_prop)
          (C := {z | adviceReplayCheck machine S W z.1.1.1 (z.1.1.2.take (p₁.eval z.1.1.1.length))
            (z.1.1.2.drop (p₁.eval z.1.1.1.length)) z.1.2 (z.2.take (p₃.eval z.1.1.1.length))
            (z.2.drop (p₃.eval z.1.1.1.length)) = true})
          (mem_SigmaP_of_mem_P ⟨_, computableInPolyTime_adviceReplayCheck machine p₁ p₃ S W,
            fun _ => Iff.rfl⟩)))
  refine mem_SigmaP_succ_iff.mpr ⟨p₁ + Padv, _, inter_mem_PiP hC₁ hC₂, ?_⟩
  ext a
  simp only [hLV a, encBits_apply, List.map_cons, List.map_nil, alternation_true_cons,
    alternation_false_cons, alternation_nil, List.append_nil, Set.mem_ofPred_eq, Set.mem_inter_iff]
  have hTm {w₁ w₂ w₃ : List Bool} (h₁ : w₁.length = p₁.eval a.length)
      (h₂ : w₂.length = p₂.eval a.length) (h₃ : w₃.length = p₃.eval a.length) :
      T.eval (encProd encBits encBits (a, w₁ ++ (w₂ ++ w₃))).length = m.eval a.length := by
    simp [m, h₁, h₂, h₃, add_assoc]
  refine ⟨fun ⟨w₁, hw₁, hall⟩ => ⟨w₁ ++ adv a.length, by simp [hw₁, hlen_adv],
      fun z hz => by rw [List.drop_left' hw₁]; exact heval_adv a.length z hz, fun w₂ hw₂ => ?_⟩,
    fun ⟨u, hu, hadv, h3⟩ => ?_⟩
  · obtain ⟨w₃, hw₃, hVw⟩ := hall w₂ hw₂
    let t := machine.oracleReplies (fun q => decide (q ∈ A)) (m.eval a.length)
      (encProd encBits encBits (a, w₁ ++ (w₂ ++ w₃)))
    have ht : t.length = m.eval a.length := machine.length_oracleReplies ..
    refine ⟨w₃ ++ t, by simp [hw₃, ht], ?_⟩
    rw [List.take_left' hw₁, List.drop_left' hw₁, List.take_left' hw₃, List.drop_left' hw₃]
    exact (adviceReplayCheck_iff (ht.symm ▸ hTm hw₁ hw₂ hw₃ ▸ hout (a, w₁ ++ (w₂ ++ w₃)))
      fun q hq => heval_adv a.length q (ht ▸ hq)).2 ⟨hVw, by rw [ht]⟩
  · have hw₁ : (u.take (p₁.eval a.length)).length = p₁.eval a.length := by simp [hu]
    refine ⟨u.take (p₁.eval a.length), hw₁, fun w₂ hw₂ => ?_⟩
    obtain ⟨wt, hwt, hrep⟩ := h3 w₂ hw₂
    have hw₃ : (wt.take (p₃.eval a.length)).length = p₃.eval a.length := by simp [hwt]
    have ht : (wt.drop (p₃.eval a.length)).length = m.eval a.length := by simp [hwt]
    exact ⟨wt.take (p₃.eval a.length), hw₃, ((adviceReplayCheck_iff
      (ht.symm ▸ hTm hw₁ hw₂ hw₃ ▸ hout (a, u.take (p₁.eval a.length) ++ (w₂ ++ wt.take _)))
      fun q hq => hadv q (ht ▸ hq)).1 hrep).1⟩

/-! ### Schöning: `NP ∩ coAM ⊆ Low₂` and `GraphIsomorphism ∈ Low₂` -/

private theorem oracleTranscriptNo_mem_AM {t : ℕ} {Control Operation : Type}
    [DecidableEq Operation] [Finite Control] [Finite Operation]
    {machine : Turing.MultiTapePTM t Bool Control Operation} {A : Set (List Bool)}
    (hA : A ∈ coAM encBits) : oracleTranscriptNo machine enc A ∈ AM (encProd enc encBits) := by
  have _ := machine.replayPrefix_isQuery_pt
  have _ := machine.replayPrefix_pendingRequest_pt
  let G : Set ((α × List Bool) × ℕ) := {y | y.1.2.getD y.2 false = true ∨
    (machine.pendingQuery (machine.replayPrefix (enc y.1.1) y.1.2 y.2)).isSome = false}
  have hG : G ∈ P (encProd (encProd enc encBits) encUnary) := by
    have hq : ComputableInPolyTime
        (fun y : (α × List Bool) × ℕ =>
          (machine.pendingQuery (machine.replayPrefix (enc y.1.1) y.1.2 y.2)).isSome)
        (encProd (encProd enc encBits) encUnary) encBool := by polytime
    exact ⟨fun y => y.1.2.getD y.2 false ||
      !(machine.pendingQuery (machine.replayPrefix (enc y.1.1) y.1.2 y.2)).isSome,
      by fun_prop, by simp [G]⟩
  have hR : {y : (α × List Bool) × ℕ |
      machine.pendingRequest (machine.replayPrefix (enc y.1.1) y.1.2 y.2) ∈ Aᶜ} ∈
      AM (encProd (encProd enc encBits) encUnary) :=
    (show PolyTimeReducible _ encBits _ Aᶜ from
      ⟨fun y => machine.pendingRequest (machine.replayPrefix (enc y.1.1) y.1.2 y.2),
        by polytime, fun _ => Iff.rfl⟩).mem_AM hA
  convert mem_AM_of_forall_lt (by fun_prop : ComputableInPolyTime
    (fun x : α × List Bool => x.2.length) (encProd enc encBits) encUnary)
    (union_mem_AM_of_mem_P hG hR) using 1
  ext x
  simp only [mem_oracleTranscriptNo, Set.mem_ofPred_eq, Set.mem_union, G, Set.mem_compl_iff]
  refine forall₂_congr fun i _ => ?_
  cases x.2.getD i false <;>
    cases (machine.pendingQuery (machine.replayPrefix (enc x.1) x.2 i)).isSome <;> simp

open Classical in
/-- **Formal simulation lemma (`NP^A ⊆ AM`) supporting Schöning's `coAM` lowness theorem**
([Schöning, Proposition 4.2 and Claim 4.3, pp. 319–320, supporting Theorem 4.4][Schoening1988]): if
`A ∈ NP ∩ coAM`, then every language in `NP^A` lies in `AM`, for every instance encoding. Rather
than the paper's simultaneous XOR-shift amplification, this proof verifies canonical adaptive oracle
transcripts (`yes` replies in `NP`, `no` replies in `AM` via amplified shared prefix coins). -/
theorem NPWithOracle_subset_AM_of_mem_NP_of_mem_coAM {A : Set (List Bool)}
    (hA_np : A ∈ NP encBits) (hA_coam : A ∈ coAM encBits) (enc : α ↪ List Bool) :
    NPWithOracle A enc ⊆ AM enc := by
  have hP : ∀ {β : Type} (encB : β ↪ List Bool), PWithOracle A encB ⊆ AM encB := by
    rintro β encB L ⟨f, hf, hL⟩
    obtain ⟨k, m, machine, T, hout⟩ := hf.exists_replayOutput
    have _ := machine.computableInPolyTime_replayOutput
    have hgood : {x : β × List Bool | machine.replayOutput (encB x.1) x.2 = [true]} ∈
        P (encProd encB encBits) :=
      ⟨fun x => decide (machine.replayOutput (encB x.1) x.2 = [true]), by polytime, by simp⟩
    have hB : {x : β × List Bool | machine.replayOutput (encB x.1) x.2 = [true]} ∩
        (oracleTranscriptYes machine encB A ∩ oracleTranscriptNo machine encB A) ∈
        AM (encProd encB encBits) :=
      inter_mem_AM_of_mem_P hgood
        (inter_mem_AM_of_mem_NP (oracleTranscriptYes_mem_NP hA_np)
          (oracleTranscriptNo_mem_AM hA_coam))
    convert mem_AM_of_exists hB T using 1
    ext a
    simp only [Set.mem_ofPred_eq, hL a]
    constructor
    · intro hfa
      refine ⟨machine.oracleReplies (fun q => decide (q ∈ A)) (T.eval (encB a).length) (encB a),
        machine.length_oracleReplies .., ?_, ?_⟩
      · change machine.replayOutput (encB a) _ = [true]
        rw [hout, hfa]
        rfl
      · exact mem_oracleTranscriptYes_inter_oracleTranscriptNo.mpr
          (by rw [machine.length_oracleReplies])
    · rintro ⟨t, ht, hrep, hYN⟩
      have heq := mem_oracleTranscriptYes_inter_oracleTranscriptNo.mp hYN
      dsimp only at heq
      change machine.replayOutput (encB a) t = [true] at hrep
      rw [heq, ht, hout] at hrep
      cases hfa : f a <;> simp [hfa, encBool_apply] at hrep ⊢
  intro L hL
  obtain ⟨p, V, hV, hLV⟩ := mem_NPWithOracle.1 hL
  have hVP : {x : α × List Bool | V x = true} ∈ PWithOracle A (encProd enc encBits) :=
    ⟨V, hV, fun _ => Iff.rfl⟩
  convert mem_AM_of_exists (hP (encProd enc encBits) hVP) p using 1
  exact Set.ext hLV

/-- **Schöning's `NP ∩ coAM ⊆ Low₂` theorem** [Schöning, Theorem 4.4, pp. 320–321][Schoening1988]:
deduced from the supporting simulation `NPWithOracle_subset_AM_of_mem_NP_of_mem_coAM` and
`AM ⊆ Π₂` (`AM_subset_PiP_two`). -/
theorem NP_inter_coAM_subset_LowP_two : NP encBits ∩ coAM encBits ⊆ LowP 2 := by
  rintro A ⟨hA_np, hA_coam⟩
  refine ⟨hA_np, fun L hL => ?_⟩
  obtain ⟨p, B, hB, rfl⟩ := exists_mem_PiPWithOracle_of_mem_SigmaPWithOracle_succ hL
  have hBc_np : Bᶜ ∈ NPWithOracle A (encProd encBits encBits) :=
    SigmaPWithOracle_one A _ ▸ compl_mem_SigmaPWithOracle_iff.mpr hB
  have hBc_pi : Bᶜ ∈ PiP 2 (encProd encBits encBits) :=
    AM_subset_PiP_two (NPWithOracle_subset_AM_of_mem_NP_of_mem_coAM hA_np hA_coam _ hBc_np)
  exact mem_SigmaP_of_exists (by omega : 1 ≤ 2) (compl_mem_PiP_iff.mp hBc_pi) p

private def decoderGraph : Decoder encGraph :=
  (Decoder.pair (Decoder.list .nat) (Decoder.list (Decoder.pair .nat .nat))).map
    (fun p => ⟨p.1, p.2⟩) (fun G => (G.vertices, G.edges)) (fun _ => rfl) (fun _ => rfl)

private def decoderGraphIsomorphism : Decoder encGraphIsomorphism :=
  (Decoder.pair decoderGraph decoderGraph).map
    (fun p => ⟨p.1, p.2⟩) (fun x => (x.first, x.second)) (fun _ => rfl) (fun _ => rfl)

/-- **Graph isomorphism lies in `Low₂`** [Schöning, Corollary 4.5, p. 321][Schoening1988]: the
encoded graph isomorphism language lies in `NP ∩ coAM` (via `GraphIsomorphism.mem_NP` and
`GraphNonIsomorphism.mem_AM`, using the Goldwasser–Sipser set lower bound on
relabelling–automorphism pairs rather than [Schöning, Theorem 3.5, pp. 317–318][Schoening1988]),
and hence in `LowP 2`. -/
theorem image_GraphIsomorphism_mem_LowP_two :
    encGraphIsomorphism '' GraphIsomorphism ∈ LowP 2 :=
  NP_inter_coAM_subset_LowP_two
    ⟨mem_NP_image decoderGraphIsomorphism GraphIsomorphism.mem_NP,
      mem_coAM_image decoderGraphIsomorphism GraphNonIsomorphism.mem_AM⟩

end Cslib.Complexity
