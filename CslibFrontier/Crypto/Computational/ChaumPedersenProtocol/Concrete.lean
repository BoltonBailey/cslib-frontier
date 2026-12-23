/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge
import CslibFrontier.Crypto.Computational.LinearSigmaProtocol.Concrete
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security for the Chaum–Pedersen protocol

This module specializes the concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` security
framework of `CslibFrontier.Crypto.Protocols.SigmaProtocol.Concrete` to
`PrimeOrderGroupFamily.chaumPedersenProbFamily`. The honest prover uses fair coins for its
commitment. The verifier draws exactly uniform challenges in the games below. In the extraction
bound, the extractor instead samples challenges with fair coins and pays for the approximation.

* **Concrete Attack Game 20.4 SHVZK under parallel repetition**:
  `indistinguishableWithin_chvzkGame_chaumPedersenProb_parallelRepetition` establishes
  `2 * (k n) * (1 / 2) ^ n` concrete indistinguishability under `k`-fold parallel repetition against
  `parallelSimulator F.chaumPedersenSimulator`.
* **Concrete `k`-fold parallel soundness amplification**:
  `succWithin_acceptanceGame_chaumPedersenProb_parallelRepetition` gives the exact
  `Game.SuccWithin` bound `(1 / F.order (d n)) ^ (k n)` against `MaliciousProver` in
  `acceptanceGame` on false Diffie–Hellman triples.
* **Conditional Rule-2 PoK transfer step**:
  `succWithin_bind_acceptanceGame_chaumPedersenProb_of_reduction_within` transfers a
  `Game.SuccWithin` bound `ε_ext` on `knowledgeExtractor` (over statement distribution `μ`,
  fair-coin challenge sampler `familySampleExp`, extractor word map `schnorrExtractWord`,
  and separate extractor resource predicate `(WithinExt, mapRes)`) to
  `1 / F.order (d n) + 2 * (1 / 2) ^ n + √(ε_ext n (mapRes n r))` in `acceptanceGame`
  (`#4088`, `#5285`, `#5293`).
* **Tightness and prover efficiency**: `chaumPedersenZeroProver` reads `(v, w)`
  from its encoded input statement word, guesses a fixed challenge tuple `c₀`, and responds `0` with
  commitment `(-c₀ i j • v, -c₀ i j • w)`. It succeeds with probability at least
  `(1 / F.order (d n)) ^ (k n)` on every statement, including false DH triples. This rules out
  smaller bounds at budgets that admit the prover. Its PPT proof requires polynomial-time
  computation of the repetition count and challenge schedule.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.chaumPedersenZeroProver`: explicit word-reading prover that
  guesses a fixed challenge tuple `c₀` and responds `0` in `k`-fold parallel Chaum–Pedersen
  (exposed, with defining equations `chaumPedersenZeroProver_commit_eq` and
  `chaumPedersenZeroProver_respond_eq`).

## Main results

In namespace `Cslib.Crypto.PrimeOrderGroupFamily`:

* `indistinguishableWithin_chvzkGame_chaumPedersenProb_parallelRepetition`
* `succWithin_acceptanceGame_chaumPedersenProb_parallelRepetition`
* `succWithin_bind_acceptanceGame_chaumPedersenProb_of_reduction_within`
* `isPPT_chaumPedersenZeroProver`
* `le_succProbability_acceptanceGame_chaumPedersenZeroProver`,
  `not_succWithin_acceptanceGame_chaumPedersenProb_lt`
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Protocols Protocols.SigmaProtocol Interactive Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Concrete Attack Game 20.4 SHVZK under parallel repetition -/

section ConcreteSHVZK

/-- Concrete Attack Game 20.4 indistinguishability for `k`-fold parallel repetition of the
Chaum–Pedersen protocol with a fair-coin prover
`(F.chaumPedersenProbFamily i).parallelRepetition (k i.1)`
against `parallelSimulator F.chaumPedersenSimulator (fun i => k i.1)`: advantage is at most
`2 * (k n : ℝ≥0) * (1 / 2) ^ n`. -/
theorem indistinguishableWithin_chvzkGame_chaumPedersenProb_parallelRepetition
    {σ : Type} {Resource : Type*} (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × F.Desc) (fun i => ZMod (F.order i.2))
        (fun i => F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2)
        (fun i => Fin (k i.1) → F.Carrier i.2 × F.Carrier i.2)
        (fun i => Fin (k i.1) → ZMod (F.order i.2))
        (fun i => Fin (k i.1) → ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame (fun i => (F.chaumPedersenProbFamily i).parallelRepetition (k i.1))
        (fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w)
        (fun n => (setup n).map (n, ·)))
      (chvzkSimGame
        (fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w)
        (fun n => (setup n).map (n, ·))
        (parallelSimulator F.chaumPedersenSimulator fun i => k i.1))
      Within (fun n _ => 2 * (k n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) := by
  refine (F.indistinguishableWithin_chvzkGame_linearProbFamily_parallelRepetition
    (ψ := fun j (s : F.Carrier j.2 × F.Carrier j.2 × F.Carrier j.2) =>
      (LinearMap.toSpanSingleton (ZMod (F.order j.2)) (F.Carrier j.2) (F.generator j.2)).prod
        (LinearMap.toSpanSingleton (ZMod (F.order j.2)) (F.Carrier j.2) s.1))
    (u := fun _ => Prod.snd) (ι := fun _ => Function.Embedding.refl _)
    setup (fun i => k i.1) k (fun i => F.efficientSpecialHVZK_chaumPedersen_ideal.specialHVZK i)
    F.simulatorRealizedBy_chaumPedersenSimulator (fun _ _ _ => le_rfl)
    (εS := fun n _ => (1 / 2 : ℝ≥0) ^ n) fun n _ d _ => by simp).mono fun n _ => ?_
  ring_nf
  exact le_rfl

end ConcreteSHVZK

/-! ### Concrete parallel soundness and PoK transfer -/

section ConcreteSoundness

/-- Concrete `Game.SuccWithin` soundness bound `(1 / F.order (d n)) ^ (k n)` for `k`-fold parallel
Chaum–Pedersen with exactly uniform challenges against `MaliciousProver` on any family of false
Diffie–Hellman triples `(u n, v n, w n)`. -/
theorem succWithin_acceptanceGame_chaumPedersenProb_parallelRepetition {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc)
    {y : ∀ n, F.Carrier (d n) × F.Carrier (d n) × F.Carrier (d n)}
    (hy : ∀ n, let (u, v, w) := y n
      ¬ ∃ β : ZMod (F.order (d n)), β • F.generator (d n) = v ∧ β • u = w)
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop} :
    Game.SuccWithin
      (fun A n => acceptanceGame (fun i => (F.chaumPedersenProbFamily i).parallelRepetition (k i.1))
        (F.chaumPedersenEncoding.parallelRepetition fun i => k i.1) A (n, d n) (y n)
        (PMF.uniformOfFintype (Fin (k n) → ZMod (F.order (d n)))))
      Within (fun n _ => (1 / (F.order (d n) : ℝ≥0)) ^ (k n)) := by
  simpa only [ZMod.card] using
    succWithin_acceptanceGame_parallelRepetition
      (P := F.chaumPedersenProbFamily) (enc := F.chaumPedersenEncoding)
      (R := fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w)
      F.efficientSpecialSoundness_chaumPedersenProb.specialSoundness
      (fun i => k i.1) (idx := fun n => (n, d n)) hy (Within := Within)

/-- Conditional Rule-2 PoK algebraic transfer step (not a standalone cited headline; tracked in
`#4088`, `#5285`, `#5293`; see `policy/statements.md`, "Faithful headlines"): over a statement
distribution `μ n : PMF (F.Carrier (d n) × F.Carrier (d n) × F.Carrier (d n))`, using the fair-coin
challenge sampler `fun i => F.familySampleExp i.1 i.2` (`1 / 2 ^ n`-close to uniform) and extractor
`F.schnorrExtractWord`, a `Game.SuccWithin` bound `ε_ext n (mapRes n r)` on `knowledgeExtractor`
under `(WithinExt, mapRes)` yields average acceptance probability at most
`1 / F.order (d n) + 2 * (1 / 2) ^ n + √(ε_ext n (mapRes n r))` in `acceptanceGame` for
`chaumPedersenProbFamily`. Meaningful computational bounds on `ε_ext` require `WithinExt` to charge
adversary descriptions and runtime budgets rather than transitions alone (`#5285`). -/
theorem succWithin_bind_acceptanceGame_chaumPedersenProb_of_reduction_within
    {Resource ExtResource : Type*} (d : ℕ → F.Desc)
    (μ : ∀ n, PMF (F.Carrier (d n) × F.Carrier (d n) × F.Carrier (d n)))
    {WithinAcc : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop}
    {WithinExt : ℕ → ExtResource → ((ℕ × F.Desc) × List Bool → ProbComp (List Bool)) → Prop}
    (mapRes : ℕ → Resource → ExtResource)
    {ε_ext : ℕ → ExtResource → ℝ≥0}
    (hmap : ∀ n r A, WithinAcc n r A →
      WithinExt n (mapRes n r)
        (knowledgeExtractor F.chaumPedersenEncoding (fun i => F.familySampleExp i.1 i.2)
          F.schnorrExtractWord A))
    (hext : Game.SuccWithin
      (fun E n => (μ n).bind fun y =>
        extractionGame F.chaumPedersenEncoding (fun i => F.encScalar i.2)
          (fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w) E (n, d n) y)
      WithinExt ε_ext) :
    Game.SuccWithin
      (fun A n => (μ n).bind fun y =>
        acceptanceGame F.chaumPedersenProbFamily F.chaumPedersenEncoding A
          (n, d n) y (PMF.uniformOfFintype (ZMod (F.order (d n)))))
      WithinAcc
      (fun n r =>
        1 / (F.order (d n) : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ n +
          ⟨√(ε_ext n (mapRes n r)), Real.sqrt_nonneg _⟩) := by
  simpa only [ZMod.card] using
    succWithin_bind_acceptanceGame_of_reduction_within
      (P := F.chaumPedersenProbFamily) (enc := F.chaumPedersenEncoding)
      (encW := fun i => F.encScalar i.2)
      F.efficientSpecialSoundness_chaumPedersenProb.specialSoundness
      F.extractorRealizedBy_chaumPedersen
      (fun i => F.familySampleExp i.1 i.2) (idx := fun n => (n, d n)) μ
      (mapRes := mapRes) (δ := fun n _ => (1 / 2 : ℝ≥0) ^ n)
      (fun n _ => by simpa [one_div_pow] using F.closeTo_uniform_familySampleExp n (d n))
      hmap hext

end ConcreteSoundness

/-! ### Tightness and non-vacuity boundary refutations -/

section BoundaryRefutations

/-- Explicit word-reading prover that reads `(v, w)` from its input statement word, guesses a fixed
challenge tuple `c₀ i` in `k i.1`-fold parallel Chaum–Pedersen, computes commitment words
`(-c₀ i j • v, -c₀ i j • w)` via `F.smul`, and responds `0` on every coordinate. -/
@[expose] def chaumPedersenZeroProver (k : ℕ → ℕ)
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2)) :
    MaliciousProver (ℕ × F.Desc) where
  commit i yWord :=
    let vWord := undelimit (dropDelimited yWord)
    let wWord := dropDelimited (dropDelimited yWord)
    let ts := (List.range (k i.1)).map fun j =>
      let e := F.order i.2 - if h : j < k i.1 then (c₀ i ⟨j, h⟩).val else 0
      encProd encBits encBits (F.smul (i.2, e, vWord), F.smul (i.2, e, wWord))
    pure (encList encBits ts, [])
  respond i _ _ :=
    pure (encList encBits (List.replicate (k i.1) (encNat 0)))

/-- When the repetition count `k` and challenge schedule `c₀` are computable in polynomial time,
`F.chaumPedersenZeroProver k c₀` is uniform strict PPT. -/
theorem isPPT_chaumPedersenZeroProver {k : ℕ → ℕ}
    {c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2)}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hc₀ : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × ℕ => if h : p.2 < k p.1.1 then (c₀ p.1 ⟨p.2, h⟩).val else 0)
      (encProd F.chaumPedersenEncoding.index encUnary) encNat) :
    (F.chaumPedersenZeroProver k c₀).IsPPT F.chaumPedersenEncoding.index where
  commit := by realize_ppt [chaumPedersenZeroProver, chaumPedersenEncoding]
  respond := by realize_ppt [chaumPedersenZeroProver, chaumPedersenEncoding]

/-- On an encoded Chaum–Pedersen statement `(u, v, w)`, the commitment stage of
`F.chaumPedersenZeroProver k c₀` deterministically returns the `k`-fold parallel commitment
encoding of `fun j => (-c₀ i j • v, -c₀ i j • w)` together with an empty state word. -/
theorem chaumPedersenZeroProver_commit_eq (k : ℕ → ℕ)
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2))
    (i : ℕ × F.Desc) (u v w : F.Carrier i.2) :
    (F.chaumPedersenZeroProver k c₀).commit i (F.chaumPedersenEncoding.statement i (u, v, w)) =
      pure ((F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).commitment i
        (fun j => (-c₀ i j • v, -c₀ i j • w)), []) := by
  have hvy : undelimit (dropDelimited (F.chaumPedersenEncoding.statement i (u, v, w))) =
      F.encode i.2 v := by
    simp [chaumPedersenEncoding, encodeEmbedding]
  have hwy : dropDelimited (dropDelimited (F.chaumPedersenEncoding.statement i (u, v, w))) =
      F.encode i.2 w := by
    simp [chaumPedersenEncoding, encodeEmbedding]
  have hsmul (j : Fin (k i.1)) (x : F.Carrier i.2) :
      F.smul (i.2, F.order i.2 - (c₀ i j).val, F.encode i.2 x) =
        F.encode i.2 (-c₀ i j • x) := by
    rw [F.smul_encode, Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val,
      zero_sub]
  have hlist :
      (List.range (k i.1)).map (fun j =>
          let e := F.order i.2 - if h : j < k i.1 then (c₀ i ⟨j, h⟩).val else 0
          encProd encBits encBits
            (F.smul (i.2, e, F.encode i.2 v), F.smul (i.2, e, F.encode i.2 w))) =
        List.ofFn fun j : Fin (k i.1) =>
          (F.chaumPedersenEncoding.commitment i) (-c₀ i j • v, -c₀ i j • w) := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hjk : j < k i.1 := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      dite_eq_left_of_eq_true (eq_true hjk), hsmul ⟨j, hjk⟩, chaumPedersenEncoding, encodeEmbedding]
    rfl
  have hrhs :
      (F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).commitment i
          (fun j => (-c₀ i j • v, -c₀ i j • w)) =
        encList encBits (List.ofFn fun j : Fin (k i.1) =>
          (F.chaumPedersenEncoding.commitment i) (-c₀ i j • v, -c₀ i j • w)) := by
    rw [Encoding.parallelRepetition, encFinFn_apply, encList_eq_encList_bits_map, List.map_ofFn]
    rfl
  dsimp only [chaumPedersenZeroProver]
  rw [hvy, hwy, hlist, hrhs]

/-- For every state word `sWord` and challenge word `cWord`, the response stage of
`F.chaumPedersenZeroProver k c₀` deterministically returns the `k`-fold parallel response
encoding of `0`. -/
theorem chaumPedersenZeroProver_respond_eq (k : ℕ → ℕ)
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2))
    (i : ℕ × F.Desc) (sWord cWord : List Bool) :
    (F.chaumPedersenZeroProver k c₀).respond i sWord cWord =
      pure ((F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).response i 0) := by
  have hz0 : encNat 0 = F.chaumPedersenEncoding.response i 0 := by
    simp [chaumPedersenEncoding, encScalar, ZMod.val_zero]
  have hlist : List.replicate (k i.1) (encNat 0) =
      List.ofFn fun _ : Fin (k i.1) => F.chaumPedersenEncoding.response i 0 := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp [List.getElem_replicate, hz0]
  have hrhs : (F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).response i 0 =
      encList encBits (List.ofFn fun _ : Fin (k i.1) =>
        F.chaumPedersenEncoding.response i 0) := by
    rw [Encoding.parallelRepetition, encFinFn_apply, encList_eq_encList_bits_map, List.map_ofFn]
    rfl
  dsimp only [chaumPedersenZeroProver]
  rw [hlist, hrhs]

/-- `chaumPedersenZeroProver` is accepted by the verifier of `k`-fold parallel Chaum–Pedersen with
probability at least `(1 / F.order i.2) ^ (k i.1)` on every statement `y`, showing the
`(1 / q) ^ k` soundness bound is tight even on false DH triples. -/
theorem le_succProbability_acceptanceGame_chaumPedersenZeroProver
    {i : ℕ × F.Desc} (k : ℕ → ℕ) (y : F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2)
    (c₀ : ∀ j : ℕ × F.Desc, Fin (k j.1) → ZMod (F.order j.2)) :
    (1 / (F.order i.2 : ℝ≥0)) ^ (k i.1) ≤
      Game.succProbability
        (acceptanceGame (fun j => (F.chaumPedersenProbFamily j).parallelRepetition (k j.1))
          (F.chaumPedersenEncoding.parallelRepetition fun j => k j.1)
          (F.chaumPedersenZeroProver k c₀) i y
          (PMF.uniformOfFintype (Fin (k i.1) → ZMod (F.order i.2)))) := by
  obtain ⟨u, v, w⟩ := y
  let encP := F.chaumPedersenEncoding.parallelRepetition fun j => k j.1
  let Ppar := fun j => (F.chaumPedersenProbFamily j).parallelRepetition (k j.1)
  have hwin : AcceptsWord Ppar encP i (u, v, w)
      (encP.commitment i fun j => (-c₀ i j • v, -c₀ i j • w))
      (c₀ i) (encP.response i 0) := by
    refine ⟨_, _, rfl, rfl, parallelRepetition_accepts_iff.mpr fun j => ?_⟩
    simp only [chaumPedersenProbFamily, linearProbFamily_accepts_iff]
    ext <;> simp
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, one_div, inv_pow] using
    inv_card_le_succProbability_acceptanceGame_of_word (P := Ppar) (enc := encP)
      (F.chaumPedersenZeroProver k c₀)
      (F.chaumPedersenZeroProver_commit_eq k c₀ i u v w)
      (F.chaumPedersenZeroProver_respond_eq k c₀ i _ _) hwin

/-- Non-vacuity tightness refutation: for `ε n₀ r₀ < (1 / F.order (d n₀)) ^ (k n₀)` where
`chaumPedersenZeroProver` is within `Within n₀ r₀`, `Game.SuccWithin` fails for `k`-fold
parallel Chaum–Pedersen with exactly uniform challenges. -/
theorem not_succWithin_acceptanceGame_chaumPedersenProb_lt {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc)
    (y : ∀ n, F.Carrier (d n) × F.Carrier (d n) × F.Carrier (d n))
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2))
    {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀ (F.chaumPedersenZeroProver k c₀))
    (hlt : ε n₀ r₀ < (1 / (F.order (d n₀) : ℝ≥0)) ^ (k n₀)) :
    ¬ Game.SuccWithin
      (fun A n => acceptanceGame (fun j => (F.chaumPedersenProbFamily j).parallelRepetition (k j.1))
        (F.chaumPedersenEncoding.parallelRepetition fun j => k j.1) A (n, d n) (y n)
        (PMF.uniformOfFintype (Fin (k n) → ZMod (F.order (d n)))))
      Within ε := by
  intro hsucc
  exact hlt.not_ge ((F.le_succProbability_acceptanceGame_chaumPedersenZeroProver (i := (n₀, d n₀))
    k (y n₀) c₀).trans (hsucc n₀ r₀ (F.chaumPedersenZeroProver k c₀) hw))

end BoundaryRefutations

end Cslib.Crypto.PrimeOrderGroupFamily
