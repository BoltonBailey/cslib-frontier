/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.HashAndSign
public import CslibFrontier.Crypto.Computational.MerkleDamgard.Concrete
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete security bounds and sharpness for hash-and-sign

Original concrete-security infrastructure (`#4088`, `#5285`) building on
`CslibFrontier.Crypto.Computational.HashAndSign` and
`CslibFrontier.Crypto.Computational.CollisionResistant.Concrete`:

1. **Query preservation, concrete `Game.SuccWithin` transfers, and finite-control unpacking:**
   * `withinAllQueries_baseForger`: `HashAndSign.baseForger` preserves `Game.WithinAllQueries`
     query budgets (`q ↦ q`).
   * `succWithin_eufCmaGame_of_reduction`: conditional concrete `Game.SuccWithin` transfer helper
     combining signature EUF-CMA and hash collision bounds. Callers supply the reduction-membership
     hypotheses `hmapSig` and `hmapCol`; per `#5285`, both `SigWithin` and `ColWithin` must
     constrain finite-control / encoded description size (work-tape and control-state counts, not
     merely `Game.WithinAllQueries`, halting-step counts alone, or asymptotic
     `IsPPT`/`IsOraclePPT`) for non-trivial bounds.
   * `exists_controlProfile_collisionFinder`, `exists_succProbability_eufCmaGame_le_of_control`,
     `wordEUFCMA_of_concrete`: extract a single `n`-independent `ControlTime.ControlProfile`
     witness `B` per `(S, H, adversary)` for `HashAndSign.collisionFinder` via
     `ControlTime.exists_withinControlProfile_of_isPPTOn` (while `baseForger` remains unmapped and
     an explicit adversary-budget-to-`ControlProfile` overhead map with oracle finite-control
     lifting remains open under `#4088`/`#5285`), and recover asymptotic
     `WordSignatureScheme.EUFCMA` from concrete bounds on finite-control / computational signature
     classes (via `collisionResistantForOn_of_controlWithin`).
2. **Concrete Merkle–Damgård hash-and-sign composition (`2 ≤ n`):**
   * `succProbability_eufCmaGame_merkleDamgard_le`,
     `exists_succProbability_eufCmaGame_merkleDamgard_le_of_control`, and
     `wordEUFCMA_merkleDamgard_of_concrete`: compose the concrete hash-and-sign reduction with
     `succProbability_collisionGame_merkleDamgard_le` using the one-bit-per-block transform
     `merkleDamgard` (`2 ≤ n`), rather than length-strengthened `lengthStrengthenedMD`
     ([BonehShoup2023], Theorem 8.3, p. 297).
     `exists_succProbability_eufCmaGame_merkleDamgard_le_of_control` extracts
     `B : ControlProfile` existentially per `(S, h, adversary)` (fixed across `n` and `εh`,
     not uniform across `adversary`) while `baseForger` stays unmapped (`#4088`/`#5285`), and
     `wordEUFCMA_merkleDamgard_of_concrete` requires `SigWithin` to constrain finite control /
     encoded description size per `#5285`.
3. **`1`-query colliding-hash breaks, `n = 0` boundary, and sharpness witnesses:**
   * `not_succWithin_eufCmaGame_of_collision`: at any parameter `n`, a single distinct message pair
     `(m₀, m₁)` colliding under every `n`-bit key `s` (`∀ s, s.length = n → H s m₀ = H s m₁`)
     yields a `1`-query break (`HashAndSign.succProbability_eufCmaGame_fixedCollisionForger`,
     probability `1`), refuting any `Game.SuccWithin` bound `< 1` even when `S` is `EUFCMA`-secure.
   * `succProbability_eufCmaGame_zero`, `not_succWithin_eufCmaGame_zero`: at `n = 0`, any
     length-preserving hash `H` maps every message to `[]`, so `WordSignatureScheme.fixedPairForger`
     wins with probability `1` using `1` query for every `(S, H)`. Non-trivial `< 1` bounds for
     `HashAndSign.scheme` against resource classes admitting this `1`-query forger (with
     `bound 0` covering `S`'s `0`-bit signatures) therefore require `1 ≤ n`.

## Main results

* `Cslib.Crypto.HashAndSign.withinAllQueries_baseForger`: exact query preservation for
  `baseForger`.
* `Cslib.Crypto.HashAndSign.succWithin_eufCmaGame_of_reduction`: conditional concrete
  `SuccWithin` transfer helper.
* `Cslib.Crypto.HashAndSign.exists_controlProfile_collisionFinder`,
  `Cslib.Crypto.HashAndSign.exists_succProbability_eufCmaGame_le_of_control`,
  `Cslib.Crypto.HashAndSign.wordEUFCMA_of_concrete`: per-adversary finite-control collision bound
  unpacking and asymptotic `EUFCMA` recovery.
* `Cslib.Crypto.HashAndSign.succProbability_eufCmaGame_merkleDamgard_le`,
  `Cslib.Crypto.HashAndSign.exists_succProbability_eufCmaGame_merkleDamgard_le_of_control`,
  `Cslib.Crypto.HashAndSign.wordEUFCMA_merkleDamgard_of_concrete`: concrete and
  concrete-to-asymptotic Merkle–Damgård hash-and-sign bounds (`merkleDamgard`, `2 ≤ n`).
* `Cslib.Crypto.HashAndSign.not_succWithin_eufCmaGame_of_collision`,
  `Cslib.Crypto.HashAndSign.succProbability_eufCmaGame_zero`,
  `Cslib.Crypto.HashAndSign.not_succWithin_eufCmaGame_zero`: `1`-query collision breaks, `n = 0`
  boundary, and concrete sharpness refutations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.4 (Theorem 8.3, p. 297; contrasting `lengthStrengthenedMD` against one-bit-per-block
  `merkleDamgard`) and Sections 13.1–13.2 (Theorem 13.1, p. 533).
* Background on `HashAndSign` via [J. Katz, Y. Lindell][KatzLindell2020].
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

namespace HashAndSign

section ConcreteReduction

/-! ### Query preservation, concrete `SuccWithin` bounds, and finite-control unpacking -/

/-- `baseForger` preserves input-uniform query budgets (`Game.WithinAllQueries n q`) without adding
any extra signing queries. -/
theorem withinAllQueries_baseForger (H : List Bool → List Bool → List Bool) (bound : ℕ → ℕ)
    {adversary : Forger} {n q : ℕ} (h : Game.WithinAllQueries n q adversary) :
    Game.WithinAllQueries n q (baseForger H bound adversary) := fun pk₀ =>
  isQueryBounded_baseForger H bound adversary fun s _ =>
    h (encProd encBits encBits (pk₀, s))

/-- **Conditional concrete `Game.SuccWithin` transfer helper for `HashAndSign.scheme` (`#4088`,
`#5285`):** not a self-contained concrete security reduction, since callers supply the
reduction-membership hypotheses `hmapSig` (for `baseForger`) and `hmapCol` (for
`collisionFinder`) alongside the signature-length bound `hbound`. Combines `hSig` and `hCol`
additively into a `Game.SuccWithin` bound for `(scheme S H hH hlen).eufCmaGame`.

Per `#5285`, instantiate both `SigWithin` and `ColWithin` with computational resource classes
constraining finite control / encoded description size (work-tape and control-state counts, rather
than `Game.WithinAllQueries`, halting-step counts alone, or asymptotic `IsPPT`/`IsOraclePPT`)
so `εSig` and `εCol` are non-trivial. -/
theorem succWithin_eufCmaGame_of_reduction
    {TargetResource SigResource ColResource : Type*}
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {SigWithin : ℕ → SigResource → Forger → Prop}
    {ColWithin : ℕ → ColResource → CollisionFinder → Prop}
    {εSig : ℕ → SigResource → ℝ≥0} {εCol : ℕ → ColResource → ℝ≥0}
    (hSig : Game.SuccWithin (fun F m => ProbComp.eval (S.eufCmaGame F m)) SigWithin εSig)
    (hCol : Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame H (fun _ _ => true) A m)) ColWithin εCol)
    (mapSig : ℕ → TargetResource → SigResource)
    (mapCol : ℕ → TargetResource → ColResource)
    (hmapSig : ∀ n r A, TargetWithin n r A → SigWithin n (mapSig n r) (baseForger H bound A))
    (hmapCol : ∀ n r A, TargetWithin n r A →
      ColWithin n (mapCol n r) (collisionFinder S H hH hlen A)) :
    Game.SuccWithin (fun A m => ProbComp.eval ((scheme S H hH hlen).eufCmaGame A m))
      TargetWithin (fun n r => εSig n (mapSig n r) + εCol n (mapCol n r)) := by
  intro n r adversary hw
  exact (succProbability_eufCmaGame_le S H hH hlen adversary n (hbound n)).trans
    (add_le_add
      (hSig n (mapSig n r) (baseForger H bound adversary) (hmapSig n r adversary hw))
      (hCol n (mapCol n r) (collisionFinder S H hH hlen adversary) (hmapCol n r adversary hw)))

/-- Every uniform `IsOraclePPT` forger induces a single `n`-independent polynomially bounded
finite-control `ControlProfile` for `collisionFinder S H hH hlen adversary`. -/
theorem exists_controlProfile_collisionFinder (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinCollisionControl encBits n B (collisionFinder S H hH hlen adversary) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_collisionFinder S H hH hlen hadversary)

/-- **Per-adversary existential finite-control bound for `HashAndSign.scheme` (`#4088`, `#5285`):**
given any `IsOraclePPT` forger `adversary`, extracts a single polynomially bounded `ControlProfile`
`B` (fixed across `εCol` and `n`, but depending existentially on `S`, `H`, and `adversary`) such
that every `Game.SuccWithin` bound `εCol` against finite-control collision finders yields `εCol n B`
as the collision error term. Here `baseForger` stays unmapped; constructing an explicit
adversary-budget-to-`ControlProfile` overhead map (with oracle finite-control lifting) remains open.
-/
theorem exists_succProbability_eufCmaGame_le_of_control (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {εCol : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin
          (fun A m => ProbComp.eval (collisionGame H (fun _ _ => true) A m))
          (WithinCollisionControl encBits) εCol →
        ∀ n,
          Game.succProbability (ProbComp.eval ((scheme S H hH hlen).eufCmaGame adversary n)) ≤
            Game.succProbability
              (ProbComp.eval (S.eufCmaGame (baseForger H bound adversary) n)) + εCol n B := by
  obtain ⟨B, hB, hw⟩ := exists_controlProfile_collisionFinder S H hH hlen hadversary
  refine ⟨B, hB, fun {εCol} hCol n => ?_⟩
  exact (succProbability_eufCmaGame_le S H hH hlen adversary n (hbound n)).trans
    (add_le_add le_rfl (hCol n B (collisionFinder S H hH hlen adversary) (hw n)))

/-- Asymptotic `SignatureScheme.EUFCMA` recovery from finite-control / computational `SuccWithin`
bounds on `S.eufCmaGame`. -/
private theorem signatureEUFCMA_of_succWithin {SigResource : Type*}
    {S : SignatureScheme} {SigWithin : ℕ → SigResource → Forger → Prop}
    {εSig : ℕ → SigResource → ℝ≥0}
    (hSig : Game.SuccWithin (fun F m => ProbComp.eval (S.eufCmaGame F m)) SigWithin εSig)
    (hSigAsymp : ∀ F : Forger, IsOraclePPT (encProd encBits encBits) F →
      ∃ r : ℕ → SigResource,
        (∀ᶠ n in Filter.atTop, SigWithin n (r n) F) ∧ Negligible fun n => εSig n (r n)) :
    S.EUFCMA :=
  SignatureScheme.EUFCMA.of_negligible fun F hF => by
    obtain ⟨r, hwithin, hneg⟩ := hSigAsymp F hF
    exact negligible_of_eventually_le hneg (hwithin.mono fun n hn => hSig n (r n) F hn)

/-- Asymptotic `CollisionResistantOn` recovery from finite-control `WithinCollisionControl encBits`
bounds on `collisionGame`. -/
private theorem collisionResistantOn_of_controlWithin {H : List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {ε : ℕ → ControlProfile → ℝ≥0}
    (hCR : Game.SuccWithin (fun A m => ProbComp.eval (collisionGame H valid A m))
      (WithinCollisionControl encBits) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    CollisionResistantOn H valid := by
  refine collisionResistantForOn_of_controlWithin (fun n B A hw => ?_) hneg
  simpa only [collisionGameFor_sampleList_eq] using hCR n B A hw

/-- **Concrete-to-asymptotic `EUFCMA` recovery for `HashAndSign.scheme`:** if every `IsOraclePPT`
forger against `S` stays eventually within a negligible schedule under `(SigWithin, εSig)`
(requiring a computational resource class `SigWithin` bounding finite control / encoded description
size per `#5285`, not merely halting steps or `Game.WithinAllQueries`), and `H` satisfies a
finite-control `WithinCollisionControl encBits` bound `εCol` that is negligible on every
polynomially bounded step profile, then `(scheme S H hH hlen).EUFCMA` holds. -/
theorem wordEUFCMA_of_concrete {SigResource : Type*}
    {S : SignatureScheme} {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {SigWithin : ℕ → SigResource → Forger → Prop} {εSig : ℕ → SigResource → ℝ≥0}
    (hSig : Game.SuccWithin (fun F m => ProbComp.eval (S.eufCmaGame F m)) SigWithin εSig)
    (hSigAsymp : ∀ F : Forger, IsOraclePPT (encProd encBits encBits) F →
      ∃ r : ℕ → SigResource,
        (∀ᶠ n in Filter.atTop, SigWithin n (r n) F) ∧ Negligible fun n => εSig n (r n))
    {εCol : ℕ → ControlProfile → ℝ≥0}
    (hCol : Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame H (fun _ _ => true) A m))
      (WithinCollisionControl encBits) εCol)
    (hColNeg : ∀ B : ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => εCol n B) :
    (scheme S H hH hlen).EUFCMA :=
  (signatureEUFCMA_of_succWithin hSig hSigAsymp).wordEUFCMA_hashAndSign
    (collisionResistantOn_of_controlWithin hCol hColNeg) hH hlen

end ConcreteReduction

section MerkleDamgardComposition

/-! ### Concrete Merkle–Damgård hash-and-sign composition (`2 ≤ n`) -/

/-- **Concrete Merkle–Damgård hash-and-sign reduction (`2 ≤ n`):** composes
`HashAndSign.succProbability_eufCmaGame_le` with `succProbability_collisionGame_merkleDamgard_le`,
reducing EUF-CMA against `HashAndSign.scheme S (merkleDamgard h)` directly to EUF-CMA against `S`
and `2n → n` compression collision finding against `h`. Uses the one-bit-per-block encoding
`merkleDamgard h` (`2 ≤ n`) rather than length-strengthened `lengthStrengthenedMD`
([BonehShoup2023], Theorem 8.3, p. 297). -/
theorem succProbability_eufCmaGame_merkleDamgard_le (S : SignatureScheme)
    (h : List Bool → List Bool → List Bool)
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length)
    {bound : ℕ → ℕ} {n : ℕ}
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    (adversary : Forger) (hn : 2 ≤ n) :
    Game.succProbability
        (ProbComp.eval
          ((scheme S (merkleDamgard h) (computableInPolyTime_merkleDamgard hh hlen)
            (fun k _ => length_merkleDamgard (hlen k))).eufCmaGame adversary n)) ≤
      Game.succProbability
        (ProbComp.eval
          (S.eufCmaGame (baseForger (merkleDamgard h) bound adversary) n)) +
      Game.succProbability
        (ProbComp.eval
          (collisionGame h validCompressionInput
            (merkleDamgardWrapper h
              (collisionFinder S (merkleDamgard h) (computableInPolyTime_merkleDamgard hh hlen)
                (fun k _ => length_merkleDamgard (hlen k)) adversary)) n)) := by
  refine (succProbability_eufCmaGame_le S (merkleDamgard h)
    (computableInPolyTime_merkleDamgard hh hlen) (fun k _ => length_merkleDamgard (hlen k))
    adversary n hbound).trans ?_
  refine add_le_add le_rfl ?_
  exact succProbability_collisionGame_merkleDamgard_le
    (fun k x hk hx => (hlen k x (hk ▸ hx)).trans hk) _ hn

/-- **Per-adversary existential finite-control Merkle–Damgård hash-and-sign bound (`2 ≤ n`):**
extracts a single polynomially bounded `ControlProfile` `B` (fixed across `n` and `εh`, but
depending existentially on `S`, `h`, and `adversary` rather than uniformly across `adversary`)
witnessing the `2n → n` compression collision term against `WithinCollisionControl encBits`. Here
`baseForger` stays unmapped; an explicit adversary-budget-to-`ControlProfile` overhead map (with
oracle finite-control lifting) remains open under `#4088`/`#5285`. Uses one-bit-per-block
`merkleDamgard h` rather than length-strengthened `lengthStrengthenedMD`
([BonehShoup2023], Theorem 8.3, p. 297). -/
theorem exists_succProbability_eufCmaGame_merkleDamgard_le_of_control (S : SignatureScheme)
    (h : List Bool → List Bool → List Bool)
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ {n : ℕ}, 2 ≤ n → ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {εh : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (fun A m => ProbComp.eval (collisionGame h validCompressionInput A m))
          (WithinCollisionControl encBits) εh →
        ∀ {n : ℕ}, 2 ≤ n →
          Game.succProbability
              (ProbComp.eval
                ((scheme S (merkleDamgard h) (computableInPolyTime_merkleDamgard hh hlen)
                  (fun k _ => length_merkleDamgard (hlen k))).eufCmaGame adversary n)) ≤
            Game.succProbability
              (ProbComp.eval
                (S.eufCmaGame (baseForger (merkleDamgard h) bound adversary) n)) + εh n B := by
  have hcolPPT : IsPPT (encProd encBits encBits)
      (merkleDamgardWrapper h
        (collisionFinder S (merkleDamgard h) (computableInPolyTime_merkleDamgard hh hlen)
          (fun k _ => length_merkleDamgard (hlen k)) adversary)) :=
    isPPT_merkleDamgardWrapper hh hlen
      (isPPT_collisionFinder S (merkleDamgard h) (computableInPolyTime_merkleDamgard hh hlen)
        (fun k _ => length_merkleDamgard (hlen k)) hadversary)
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hcolPPT
  refine ⟨B, hB, fun {εh} hComp {n} hn => ?_⟩
  exact (succProbability_eufCmaGame_merkleDamgard_le S h hh hlen (hbound hn)
    adversary hn).trans (add_le_add le_rfl (hComp n B _ (hw n)))

/-- **Concrete-to-asymptotic Merkle–Damgård `EUFCMA` recovery:** recovers asymptotic `EUFCMA` of
`HashAndSign.scheme S (merkleDamgard h)` from concrete signature security `(SigWithin, εSig)`
against `S` (where per `#5285` `SigWithin` must constrain finite control / encoded description size,
not merely halting steps or `Game.WithinAllQueries`) and finite-control
`WithinCollisionControl encBits` bounds on the `2n → n` compression function `h`. Uses
one-bit-per-block `merkleDamgard h` rather than length-strengthened `lengthStrengthenedMD`
([BonehShoup2023], Theorem 8.3, p. 297). -/
theorem wordEUFCMA_merkleDamgard_of_concrete {SigResource : Type*}
    {S : SignatureScheme} {h : List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length)
    {SigWithin : ℕ → SigResource → Forger → Prop} {εSig : ℕ → SigResource → ℝ≥0}
    (hSig : Game.SuccWithin (fun F m => ProbComp.eval (S.eufCmaGame F m)) SigWithin εSig)
    (hSigAsymp : ∀ F : Forger, IsOraclePPT (encProd encBits encBits) F →
      ∃ r : ℕ → SigResource,
        (∀ᶠ n in Filter.atTop, SigWithin n (r n) F) ∧ Negligible fun n => εSig n (r n))
    {εh : ℕ → ControlProfile → ℝ≥0}
    (hComp : Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame h validCompressionInput A m))
      (WithinCollisionControl encBits) εh)
    (hCompNeg : ∀ B : ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => εh n B) :
    (scheme S (merkleDamgard h) (computableInPolyTime_merkleDamgard hh hlen)
      (fun k _ => length_merkleDamgard (hlen k))).EUFCMA :=
  (signatureEUFCMA_of_succWithin hSig hSigAsymp).wordEUFCMA_merkleDamgard
    ⟨hh, hlen, collisionResistantOn_of_controlWithin hComp hCompNeg⟩

end MerkleDamgardComposition

section SharpnessAndAttacks

/-! ### `1`-query colliding-hash breaks, `n = 0` boundary, and sharpness witnesses -/

/-- **Concrete `Game.SuccWithin` sharpness refutation:** if `(m₀, m₁)` collides under every `n`-bit
hash key `s` and `Within n r` admits `WordSignatureScheme.fixedPairForger bound m₀ m₁`, no concrete
bound `ε n r < 1` can hold for `HashAndSign.scheme S H hH hlen` (even when `S` is `EUFCMA`-secure).
-/
theorem not_succWithin_eufCmaGame_of_collision {Resource : Type*}
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    (n : ℕ) {bound : ℕ → ℕ}
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (r : Resource) {m₀ m₁ : List Bool} (hne : m₁ ≠ m₀)
    (hcoll : ∀ s : List Bool, s.length = n → H s m₀ = H s m₁)
    (hadmit : Within n r (WordSignatureScheme.fixedPairForger bound m₀ m₁))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval ((scheme S H hH hlen).eufCmaGame A m)) Within ε :=
  Game.SuccWithin.not_of_lt n r (WordSignatureScheme.fixedPairForger bound m₀ m₁) hadmit <| by
    rw [succProbability_eufCmaGame_fixedCollisionForger S H hH hlen hbound hne hcoll]
    exact hε

/-- **Unconditional `n = 0` boundary (`= 1` with `1` query):** for every `(S, H)` satisfying `hlen`,
at `n = 0` every `0`-bit key hashes every word to `[]`, so there exists a `1`-query `IsOraclePPT`
forger achieving EUF-CMA success probability `1` at `n = 0`. -/
theorem succProbability_eufCmaGame_zero (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length) :
    ∃ A : Forger, IsOraclePPT (encProd encBits encBits) A ∧
      Game.WithinAllQueries 0 1 A ∧
      Game.succProbability (ProbComp.eval ((scheme S H hH hlen).eufCmaGame A 0)) = 1 := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S.exists_sign_length_bound_of_length_eq
  refine ⟨WordSignatureScheme.fixedPairForger bound [false] [true],
    WordSignatureScheme.isOraclePPT_fixedPairForger hboundPoly [false] [true],
    fun pk => WordSignatureScheme.isQueryBounded_fixedPairForger bound [false] [true] 0 pk, ?_⟩
  refine succProbability_eufCmaGame_fixedCollisionForger S H hH hlen (hbound 0)
    (by decide) fun s hs => ?_
  have h0 : (H s [false]).length = 0 := (hlen s [false]).trans hs
  have h1 : (H s [true]).length = 0 := (hlen s [true]).trans hs
  rw [List.eq_nil_of_length_eq_zero h0, List.eq_nil_of_length_eq_zero h1]

/-- **Concrete `n = 0` refutation:** for every `(S, H)` satisfying `hlen` and every `bound` with
`hbound` covering `S`'s `0`-bit signatures at `bound 0`, no concrete bound `ε 0 r < 1` can hold
whenever `Within 0 r` admits `WordSignatureScheme.fixedPairForger bound [false] [true]`. Non-trivial
concrete bounds `< 1` for `HashAndSign.scheme` against resource classes admitting this `1`-query
forger (with such a `bound 0`) therefore require `1 ≤ n`. -/
theorem not_succWithin_eufCmaGame_zero {Resource : Type*}
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen 0)).support,
      ∀ msg : List Bool, msg.length = 0 →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound 0)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (r : Resource)
    (hadmit : Within 0 r (WordSignatureScheme.fixedPairForger bound [false] [true]))
    (hε : ε 0 r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval ((scheme S H hH hlen).eufCmaGame A m)) Within ε :=
  not_succWithin_eufCmaGame_of_collision S H hH hlen 0 hbound r (by decide)
    (fun s hs => by
      have h0 : (H s [false]).length = 0 := (hlen s [false]).trans hs
      have h1 : (H s [true]).length = 0 := (hlen s [true]).trans hs
      rw [List.eq_nil_of_length_eq_zero h0, List.eq_nil_of_length_eq_zero h1])
    hadmit hε

end SharpnessAndAttacks

end HashAndSign

end Cslib.Crypto
