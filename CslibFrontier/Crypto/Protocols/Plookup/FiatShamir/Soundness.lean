/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.Reduction
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.GoodCache
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Non-Interactive Plookup over KZG in the Random Oracle Model: AGM Soundness

Original formalization combining the ROM sampling-closeness and bad-insertion bounds
(`Plookup.FiatShamir.BadCache`), good-cache algebraic extractor (`Plookup.FiatShamir.GoodCache`),
and uniform strict-PPT transcript-binding reduction (`Plookup.FiatShamir.Reduction`) to prove
concrete and asymptotic AGM + ROM soundness for bit-string word-level Fiat–Shamir Plookup
(`plookupFS_soundGame_le`, `plookupFSSound_of_qsdhHard`).

## Scope

* **Relation to `CslibFrontier.Crypto.Protocols.Plookup.FiatShamir`**: `Plookup.FiatShamir` treats
  the algebraic / known-polynomial `Q`-query lazy-ROM model over group elements and `DegBoundPoly`;
  this module completes the bit-string word-level uniform strict-PPT AGM-to-`QSDHHard` Fiat–Shamir
  soundness reduction built across `Plookup.FiatShamir.{Completeness,PolyBounds,Reduction,BadCache,
  GoodCache}`.
* **Soundness model and assumptions**: `plookupFSSound_of_qsdhHard` holds in the AGM + lazy ROM for
  every uniform strict-PPT algebraic prover (`PlookupFSAlgebraicProver.IsPPT`) under
  `BonehBoyenSig.QSDHHard P spec.setup` and polynomially bounded setup descriptor lengths.
* **No primary-source locator claims**: `[GabizonWilliamson2020]` and `[FiatShamir1986]` are
  background references motivating an original formalization; no primary-source section/page
  locators or `register_result` entry are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.PlookupFSSound`: asymptotic AGM + ROM soundness property.

## Main results

* `Cslib.Crypto.Protocols.Plookup.plookupFS_soundGame_le`: concrete ROM + KZG-transcript-binding
  and `qsdhGuessGen` soundness inequality.
* `Cslib.Crypto.Protocols.Plookup.plookupFSSound_of_qsdhHard`: Fiat–Shamir Plookup AGM + ROM
  soundness theorem under `BonehBoyenSig.QSDHHard` and polynomial setup descriptor length.

## References

Background references motivating Fiat–Shamir KZG-Plookup (primary-source text was not inspected for
theorem or section locators; this formalization is original):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Fiat and A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986], CRYPTO 1986.
-/

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Probability RandomOracle Turing.MultiTapeTM
open Cslib.Crypto Protocols.KZG Cslib.ProbOracleComp
open scoped BigOperators ENNReal NNReal

section SoundnessInROM

private noncomputable abbrev fsQSDHInput (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) : BonehBoyenSig.QSDHInput P :=
  ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩

private noncomputable def fsMemoizeChallenges (q : ℕ) [NeZero q] (pubBytes : List Bool)
    (prf : PlookupFSProof) (cache₀ : List (PlookupFSQuery × ZMod q)) :
    PMF (ZMod q × List (PlookupFSQuery × ZMod q)) :=
  let dist : PlookupFSQuery → PMF (ZMod q) := fun _ => PMF.uniformOfFintype (ZMod q)
  let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes prf
  (memoize dist kβ cache₀).bind fun p₁ =>
  (memoize dist kγ p₁.2).bind fun p₂ =>
  (memoize dist kv p₂.2).bind fun p₃ =>
  memoize dist kζ p₃.2

private noncomputable def fsSoundBody (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupFSAlgebraicProver P) (n : ℕ) (desc : P.G₀.Desc)
    (τ : ZMod (P.G₀.order desc)) : PMF Bool :=
  let _ : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  let inp := fsQSDHInput P spec n desc τ
  let pub := fsPubInput P spec n inp
  let pubBytes := (encPlookupKZGPublicInput P) pub
  (runWith (fun arg => fsSoundStep P desc (spec.tSrs n) inp.powers arg.1 arg.2)
      (prover.run n pub) []).bind fun (algPrf, cache₀) =>
    (fsMemoizeChallenges (P.G₀.order desc) pubBytes algPrf.proof cache₀).bind fun p₄ =>
      let ro : PlookupFSQuery → ZMod (P.G₀.order desc) := fun k => (p₄.2.lookup k).getD 0
      PMF.pure (@decide (IsPlookupFSCheat P spec n desc τ pubBytes algPrf ro)
        (Classical.propDecidable _))

private noncomputable def fsBindBody (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupFSAlgebraicProver P) (n : ℕ) (desc : P.G₀.Desc)
    (τ : ZMod (P.G₀.order desc)) : PMF Bool :=
  (ProbComp.eval (plookupFSToTranscriptBind P spec prover n (fsQSDHInput P spec n desc τ))).bind
    fun out => PMF.pure (@decide (IsEncodedPlookupKZGTranscriptBreak P desc (spec.tSrs n) τ out)
      (Classical.propDecidable _))

private noncomputable def fsExtractBreak (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (inp : BonehBoyenSig.QSDHInput P) (x : PlookupFSAlgProof × FSCacheWord) :
    PlookupTranscriptBreak :=
  match findDisagreeingRep (P.G₀.order inp.desc) inp.powers.length x.1 x.2 with
  | none => buildHonestBreak P spec n inp x.1 x.2
  | some (p₁, p₂) =>
      let pt := (pairConflictPoint (P.G₀.order inp.desc) inp.powers.length p₁ p₂).getD 0
      buildConflictBreak P inp.desc inp.powers p₁.1 p₁.2 p₂.2 pt

private theorem runWith_fsCombinedComp_cheat_le (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P) (n : ℕ)
    (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) :
    let inp := fsQSDHInput P spec n desc τ
    let pub := fsPubInput P spec n inp
    let pubBytes := (encPlookupKZGPublicInput P) pub
    fsSoundBody P spec prover n desc τ true ≤
      (runWith (fun arg => fsSoundStep P desc (spec.tSrs n) inp.powers arg.1 arg.2)
          (fsCombinedComp pubBytes (prover.run n pub)) []).toOuterMeasure
        {x | IsPlookupFSCheat P spec n desc τ pubBytes x.1 (fun k => (x.2.lookup k).getD 0)} := by
  intro inp pub pubBytes
  classical
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  rw [fsSoundBody, run_fsCombinedComp_handler, PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  refine Cslib.Probability.PMF.tsum_mul_mono_support _ fun ⟨algPrf, cache₀⟩ _ => ?_
  by_cases hrep : IsValidPlookupAlgCommits P desc (spec.tSrs n) inp.powers
      algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃
  · obtain ⟨hv1, hv2, hv3, hv4⟩ :=
      (isValidPlookupAlgCommits_spec P desc (spec.tSrs n) inp.powers pubBytes algPrf hrep).2
    have hstep : ∀ (qs : PlookupFSAlgQuery) (c : List (PlookupFSQuery × ZMod (P.G₀.order desc))),
        isValidAlgQueryWord P desc (spec.tSrs n) inp.powers qs = true →
        fsSoundStep P desc (spec.tSrs n) inp.powers () (encPlookupFSAlgQuery qs) c =
          (memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order desc))) qs.toFSQuery c).map
            fun p => (encNat p.1.val, p.2) := fun qs c hv => by
      rw [fsSoundStep, (decodePlookupFSAlgQuery_eq_some_iff _ qs).mpr rfl]
      simp only [hv, ↓reduceIte]
    refine le_of_eq ?_
    dsimp only [PlookupFSAlgProof.toChallengeAlgQueries]
    rw [Cslib.Probability.PMF.bind_pure_decide_apply_true]
    simp only [hstep _ _ hv1, hstep _ _ hv2, hstep _ _ hv3, hstep _ _ hv4,
      PlookupFSAlgQuery.toFSQuery, PMF.bind_map, PMF.map_comp, Function.comp_def,
      fsMemoizeChallenges, plookupFSChallengeQueries, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_map_apply]
    rfl
  · rw [Cslib.Probability.PMF.bind_pure_decide_apply_true]
    refine (le_of_eq ?_).trans zero_le
    exact (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr
      (Set.disjoint_left.mpr fun _ _ hc => hrep hc.1)

private theorem lookup_isSome_of_mem_support_fsUnifStep (P : PairingGroupFamily)
    (desc : P.G₀.Desc) (tSrs : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc))
    {qs : PlookupFSAlgQuery} (hv : isValidAlgQueryWord P desc tSrs powers qs = true)
    {c c' : FSCacheWord} {a : List Bool}
    (hx : (a, c') ∈ (fsUnifStep P desc powers (encPlookupFSAlgQuery qs) c).support) :
    (c'.lookup qs.toFSQuery).isSome = true ∧
      ∀ k, (c.lookup k).isSome = true → (c'.lookup k).isSome = true := by
  have hdec := (decodePlookupFSAlgQuery_eq_some_iff _ qs).mpr rfl
  rcases mem_support_fsUnifStep P desc tSrs powers hlen hp _ c hx with
    ⟨rfl, hhit⟩ | ⟨aq, _, hd, _, _, rfl⟩
  · exact ⟨hhit qs hdec hv, fun _ hk => hk⟩
  · obtain rfl := Option.some.inj (hd.symm.trans hdec)
    refine ⟨by simp, fun k hk => ?_⟩
    simp only [List.lookup_cons]
    cases k == aq.toFSQuery <;> simp [hk]

private theorem fsUnifStep_combined_keys_mem (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc)) (pubBytes : List Bool)
    (comp : FunctionOracleComp Unit PlookupFSAlgProof) {algPrf : PlookupFSAlgProof}
    {c₄ : FSCacheWord}
    (hmem : (algPrf, c₄) ∈ (runWith (fun (_, b) s => fsUnifStep P desc powers b s)
      (fsCombinedComp pubBytes comp) []).support)
    (hrep : IsValidPlookupAlgCommits P desc tSrs powers
      algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃) :
    let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes algPrf.proof
    (∃ p, c₄.lookup kβ = some p) ∧ (∃ p, c₄.lookup kγ = some p) ∧
      (∃ p, c₄.lookup kv = some p) ∧ (∃ p, c₄.lookup kζ = some p) := by
  rw [run_fsCombinedComp_handler] at hmem
  supp_cases hmem with
    ⟨⟨alg', c₀⟩, _, ⟨_, c₁⟩, h1, ⟨_, c₂⟩, h2, ⟨_, c₃⟩, h3, ⟨_, c₄'⟩, h4, h1e, h2e⟩
  dsimp only at h1e h2e
  subst alg' c₄'
  obtain ⟨hv1, hv2, hv3, hv4⟩ :=
    (isValidPlookupAlgCommits_spec P desc tSrs powers pubBytes algPrf hrep).2
  obtain ⟨s1, _⟩ := lookup_isSome_of_mem_support_fsUnifStep P desc tSrs powers hlen hp hv1 h1
  obtain ⟨s2, m2⟩ := lookup_isSome_of_mem_support_fsUnifStep P desc tSrs powers hlen hp hv2 h2
  obtain ⟨s3, m3⟩ := lookup_isSome_of_mem_support_fsUnifStep P desc tSrs powers hlen hp hv3 h3
  obtain ⟨s4, m4⟩ := lookup_isSome_of_mem_support_fsUnifStep P desc tSrs powers hlen hp hv4 h4
  simp only [plookupFSChallengeQueries, ← Option.isSome_iff_exists]
  exact ⟨m4 _ (m3 _ (m2 _ s1)), m4 _ (m3 _ s2), m4 _ s3, s4⟩

private theorem plookupFSToTranscriptBind_eval_eq (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P) (n : ℕ)
    (inp : BonehBoyenSig.QSDHInput P) :
    let pubBytes := (encPlookupKZGPublicInput P) (fsPubInput P spec n inp)
    ProbComp.eval (plookupFSToTranscriptBind P spec prover n inp) =
      (runWith (fun (_, b) s => ProbComp.eval (fsSampleExpStep P n inp.desc inp.powers b s))
        (fsCombinedComp pubBytes (prover.run n (fsPubInput P spec n inp))) []).map
        (fsExtractBreak P spec n inp) := by
  intro pubBytes
  simp only [plookupFSToTranscriptBind, ProbComp.eval_bind, ProbComp.eval_pure,
    fsRunProver_eval_eq, run_fsCombinedComp_handler, PMF.map_bind, PMF.map_comp, pubBytes]
  simp_rw [← PMF.bind_pure_comp, Function.comp_def]
  rfl

private theorem fsUnifStep_combined_cheat_le (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P) (n Q : ℕ)
    (desc : P.G₀.Desc) (hdesc : desc ∈ (spec.setup n).support) (τ : ZMod (P.G₀.order desc))
    (hqt : 2 * spec.d n + 2 < P.G₀.order desc) (hle : spec.tSrs n + 1 ≤ P.G₀.order desc)
    (hlen : (P.G₀.powerTable desc (spec.tSrs n) τ).length = spec.tSrs n + 1)
    (hpow : ∀ e ∈ P.G₀.powerTable desc (spec.tSrs n) τ, e ∈ Set.range (P.G₀.encode desc))
    (hQ : (prover.run n (fsPubInput P spec n (fsQSDHInput P spec n desc τ))).IsQueryBounded Q) :
    let q := P.G₀.order desc
    let tSrs := spec.tSrs n
    let inp := fsQSDHInput P spec n desc τ
    let pub := fsPubInput P spec n inp
    let pubBytes := (encPlookupKZGPublicInput P) pub
    (runWith (fun (_, b) s => fsUnifStep P desc inp.powers b s)
        (fsCombinedComp pubBytes (prover.run n pub)) []).toOuterMeasure
        {x | IsPlookupFSCheat P spec n desc τ pubBytes x.1
          fun k => ((repCache q x.2).lookup k).getD 0} ≤
      (ProbComp.eval (plookupFSToTranscriptBind P spec prover n inp)).toOuterMeasure
          {out | IsEncodedPlookupKZGTranscriptBreak P desc tSrs τ out} +
        (((Q + 4 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n +
          ((Q + 4 : ℕ) * (4 * spec.d n + 3 * tSrs + 3 * Q + 17) : ℕ) / (q : ℝ≥0∞)) := by
  intro q tSrs inp pub pubBytes
  have : Fact q.Prime := ⟨P.G₀.prime_order desc⟩
  let prog := fsCombinedComp pubBytes (prover.run n pub)
  let tP := plookupInterp (spec.d n) (spec.ω n desc : ZMod q) (plookupTableVec spec n desc)
  let Ebad : Set (PlookupFSAlgProof × FSCacheWord) :=
    {x | BadCache tSrs (spec.d n) (spec.ω n desc : ZMod q) (plookupTableVec spec n desc) tP x.2}
  let Ebrk : Set (PlookupFSAlgProof × FSCacheWord) :=
    {x | IsEncodedPlookupKZGTranscriptBreak P desc tSrs τ (fsExtractBreak P spec n inp x)}
  let μ := runWith (fun (_, b) s => fsUnifStep P desc inp.powers b s) prog []
  have hsplit : μ.toOuterMeasure {x | IsPlookupFSCheat P spec n desc τ pubBytes x.1
      fun k => ((repCache q x.2).lookup k).getD 0} ≤
      μ.toOuterMeasure Ebad + μ.toOuterMeasure Ebrk :=
    (μ.toOuterMeasure_mono fun ⟨algPrf, c₄⟩ ⟨⟨hrep, hver, hviol⟩, hmem⟩ => by
      by_cases hbad : (algPrf, c₄) ∈ Ebad
      · exact Or.inl hbad
      · refine Or.inr ?_
        have hc := cacheRepsValid_runWith_fsUnifStep P desc tSrs inp.powers hlen hpow prog hmem
        cases hfind : findDisagreeingRep (P.G₀.order inp.desc) inp.powers.length algPrf c₄ with
        | some _ =>
            simpa only [Ebrk, Set.mem_ofPred_eq, fsExtractBreak, hfind] using
              conflictBreak_sound P desc tSrs τ algPrf c₄ hrep hc hfind
        | none =>
            by_contra hnobrk
            exact not_badCache_contradiction P spec n desc hdesc τ hqt hle algPrf c₄ hrep hc hbad
              hfind (fsUnifStep_combined_keys_mem P desc tSrs inp.powers hlen hpow pubBytes
                (prover.run n pub) hmem hrep) hver hviol
              (by simpa only [Ebrk, Set.mem_ofPred_eq, fsExtractBreak, hfind] using hnobrk)).trans
      (MeasureTheory.measure_union_le Ebad Ebrk)
  have hprog := isQueryBounded_fsCombinedComp pubBytes hQ
  have hbadBound := toOuterMeasure_runWith_fsUnifStep_bad_le P desc tSrs (spec.d n) inp.powers
    hlen hpow (spec.ω n desc : ZMod q) (plookupTableVec spec n desc) (tP := tP)
    ((natDegree_plookupInterp_le _).trans (spec.d_le_tSrs n)) prog hprog
  have hclose := (closeTo_runWith_fsSampleExp_fsUnif P n desc inp.powers hprog).symm Ebrk
  rw [plookupFSToTranscriptBind_eval_eq, PMF.toOuterMeasure_map_apply]
  rw [mul_one_div] at hclose
  rw [show (Q + 4) * (4 * spec.d n + 3 * tSrs + 3 * (Q + 4) + 5) =
      (Q + 4) * (4 * spec.d n + 3 * tSrs + 3 * Q + 17) by ring] at hbadBound
  exact hsplit.trans ((add_le_add hbadBound hclose).trans_eq
    ((add_comm _ _).trans (add_assoc _ _ _)))

private theorem fsSoundBody_le_transcriptBindBody (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P) (n Q : ℕ)
    (desc : P.G₀.Desc) (hdesc : desc ∈ (spec.setup n).support) (τ : ZMod (P.G₀.order desc))
    (hQ : (prover.run n (fsPubInput P spec n (fsQSDHInput P spec n desc τ))).IsQueryBounded Q) :
    fsSoundBody P spec prover n desc τ true ≤ fsBindBody P spec prover n desc τ true +
      (((Q + 4 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n +
        ((Q + 4 : ℕ) * (4 * spec.d n + 3 * spec.tSrs n + 3 * Q + 17) : ℕ) /
          (P.G₀.order desc : ℝ≥0∞)) := by
  by_cases hcond : 2 * spec.d n + 2 < P.G₀.order desc ∧ spec.tSrs n + 1 ≤ P.G₀.order desc
  · have hlen := P.G₀.length_powerTable desc (spec.tSrs n) τ
    have hpow : ∀ e ∈ P.G₀.powerTable desc (spec.tSrs n) τ, e ∈ Set.range (P.G₀.encode desc) :=
      fun e he => let ⟨i, hi, h⟩ := List.mem_iff_getElem.mp he
        ⟨_, (P.G₀.getElem_powerTable desc (spec.tSrs n) τ hi).symm.trans h⟩
    have h1 := runWith_fsCombinedComp_cheat_le P spec prover n desc τ
    dsimp only at h1
    rw [← runWith_fsUnif_eq_fsSound P desc (spec.tSrs n) _ hlen hpow,
      PMF.toOuterMeasure_map_apply] at h1
    refine h1.trans ((fsUnifStep_combined_cheat_le P spec prover n Q desc hdesc τ
      hcond.1 hcond.2 hlen hpow hQ).trans_eq ?_)
    classical
    rw [fsBindBody, Cslib.Probability.PMF.bind_pure_decide_apply_true]
  · have hqle : P.G₀.order desc ≤ (Q + 4) * (4 * spec.d n + 3 * spec.tSrs n + 3 * Q + 17) :=
      (by omega : P.G₀.order desc ≤ 4 * spec.d n + 3 * spec.tSrs n + 3 * Q + 17).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    have hone : (1 : ℝ≥0∞) ≤
        ((Q + 4) * (4 * spec.d n + 3 * spec.tSrs n + 3 * Q + 17) : ℕ) /
          (P.G₀.order desc : ℝ≥0∞) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (P.G₀.prime_order desc).ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))).mpr
        (by simpa only [one_mul] using Nat.cast_le.mpr hqle)
    exact (PMF.coe_le_one _ true).trans (hone.trans (le_add_self.trans le_add_self))

public section

/-- Asymptotic Fiat–Shamir Plookup AGM + ROM soundness: every uniform strict-PPT algebraic prover
wins `plookupFSSoundGame` with at most negligible probability. -/
@[expose] def PlookupFSSound (P : PairingGroupFamily) (spec : PlookupKZGSpec P) : Prop :=
  ∀ prover : PlookupFSAlgebraicProver P, prover.IsPPT →
    Negligible fun n => Game.succProbability (plookupFSSoundGame P spec prover n)

/-- Concrete ROM + KZG-transcript-binding soundness inequality for Fiat–Shamir Plookup:
any prover making at most `Q` ROM queries on every supported instance wins `plookupFSSoundGame`
with probability at most the transcript-binding win probability of `plookupFSToTranscriptBind`
plus the `(Q + 4) / 2^n` ROM statistical-closeness loss and the `(Q + 4) * (...) / q`
bad-insertion escape loss bounded via `qsdhGuessGen`. -/
theorem plookupFS_soundGame_le (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupFSAlgebraicProver P) (n Q : ℕ)
    (hQ : ∀ desc ∈ (spec.setup n).support, ∀ τ : ZMod (P.G₀.order desc),
      (prover.run n (fsPubInput P spec n
        ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ,
          P.G₁.encode desc (τ • P.G₁.generator desc)⟩)).IsQueryBounded Q) :
    (plookupFSSoundGame P spec prover n).succProbability ≤
      (plookupKZGTranscriptBindGame P spec.tSrs spec.setup
        (plookupFSToTranscriptBind P spec prover) n).succProbability +
        (((Q + 4 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
          (((Q + 4 : ℕ) * (4 * spec.d n + 3 * spec.tSrs n + 3 * Q + 17) : ℕ) : ℝ≥0) *
            (BonehBoyenSig.qsdhGame P spec.tSrs spec.setup
              (BonehBoyenSig.qsdhGuessGen P) n).succProbability) := by
  let A : ℕ := (Q + 4) * (4 * spec.d n + 3 * spec.tSrs n + 3 * Q + 17)
  let ε : ℝ≥0∞ := ((Q + 4 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n
  rw [← ENNReal.coe_le_coe]
  simp only [ENNReal.coe_add, ENNReal.coe_mul, Game.coe_succProbability_ennreal,
    ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_pow, ENNReal.coe_natCast,
    ENNReal.coe_ofNat, BonehBoyenSig.qsdhGame_qsdhGuessGen_apply_true]
  simp only [plookupFSSoundGame, plookupKZGTranscriptBindGame, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine (Cslib.Probability.PMF.tsum_mul_mono_support (spec.setup n)
    (g := fun desc => ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind
        (fsBindBody P spec prover n desc)) true +
      ((A : ℝ≥0∞) * (P.G₀.order desc : ℝ≥0∞)⁻¹ + ε)) fun desc hd => ?_).trans_eq ?_
  · refine Cslib.Probability.PMF.bind_apply_le_add_const_on_support _ true fun τ _ => ?_
    rw [add_comm _ ε]
    simpa only [fsSoundBody, fsMemoizeChallenges, fsQSDHInput, fsPubInput, PMF.bind_bind,
      div_eq_mul_inv, A, ε] using
      fsSoundBody_le_transcriptBindBody P spec prover n Q desc hd τ (hQ desc hd τ)
  · simp_rw [mul_add (spec.setup n _) _ (_ + ε)]
    rw [tsum_add, Cslib.Probability.PMF.tsum_mul_affine, add_comm ((A : ℝ≥0∞) * _)]
    rfl

end

private theorem fsPubInput_queryBound_of_descBound (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P) (hprover : prover.IsPPT)
    {upper : ℕ → ℕ} (hupper : PolynomiallyBounded upper)
    (hdescLen : ∀ n, ∀ desc ∈ (spec.setup n).support, (P.G₀.encDesc desc).length ≤ upper n) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧
      ∀ n, ∀ desc ∈ (spec.setup n).support, ∀ τ : ZMod (P.G₀.order desc),
        (prover.run n (fsPubInput P spec n (fsQSDHInput P spec n desc τ))).IsQueryBounded
          (Q n) := by
  obtain ⟨c0, k0, hb0⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c1, k1, hb1⟩ := P.G₁.toFamily.exists_length_encode_le
  let encIn := encProd encUnary (encProd P.G₀.encDesc (encProd (encList encBits) encBits))
  have hn : ComputableInPolyTime Prod.fst encIn encUnary := by realize_ppt
  have hpubPT : ComputableInPolyTime
      (fun x : ℕ × (P.G₀.Desc × List (List Bool) × List Bool) =>
        (x.1, fsPubInput P spec x.1 ⟨x.2.1, x.2.2.1, x.2.2.2⟩))
      encIn (encProd encUnary (encPlookupKZGPublicInput P)) :=
    hn.prod (computableInPolyTime_fsPubInput P spec hn
      (BonehBoyenSig.encQSDHInput_mk_polyTime P (by realize_ppt) (by realize_ppt) (by realize_ppt)))
  obtain ⟨cPub, dPub, hpubLen⟩ := hpubPT.polyBounded_length.exists_le
  obtain ⟨cQ, dQ, hqB⟩ := hprover.query_bounds
  let bound0 : ℕ → ℕ := fun n => c0 * (upper n + 1) ^ k0
  let bound1 : ℕ → ℕ := fun n => c1 * (upper n + 1) ^ k1
  let inpLen : ℕ → ℕ := fun n =>
    2 * n + 1 + (2 * upper n + 1 +
      (2 * ((spec.tSrs n + 1) * (2 * bound0 n + 1)) + 1 + bound1 n))
  let pubCap : ℕ → ℕ := fun n => cPub * (inpLen n + 1) ^ dPub
  let Q : ℕ → ℕ := fun n => cQ * (pubCap n + 1) ^ dQ
  have _htSrs := spec.tSrs_poly
  have hQpoly : PolynomiallyBounded Q := by
    dsimp only [Q, pubCap, inpLen, bound0, bound1]
    fun_prop
  refine ⟨Q, hQpoly, fun n desc hd τ => ?_⟩
  let powers := P.G₀.powerTable desc (spec.tSrs n) τ
  let uWord := P.G₁.encode desc (τ • P.G₁.generator desc)
  have hdu := hdescLen n desc hd
  have hpowList : (encList encBits powers).length ≤ (spec.tSrs n + 1) * (2 * bound0 n + 1) :=
    (length_encList_le encBits powers fun w hw => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      simpa [Turing.MultiTapeTM.encBits_apply] using
        (hb0 desc (τ ^ i • P.G₀.generator desc)).trans
          (Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (Nat.add_le_add_right hdu 1) k0))).trans
      (Nat.mul_le_mul_right _ (by simp [powers]))
  have huLen : uWord.length ≤ bound1 n := (hb1 desc _).trans
    (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left (Nat.add_le_add_right hdu 1) k1))
  have hinpLe : (encIn (n, desc, powers, uWord)).length ≤ inpLen n := by
    simp only [encIn, inpLen, length_encProd, encUnary_apply, List.length_replicate,
      Turing.MultiTapeTM.encBits_apply]
    omega
  have hpubLe : ((encProd encUnary (encPlookupKZGPublicInput P))
      (n, fsPubInput P spec n ⟨desc, powers, uWord⟩)).length ≤ pubCap n :=
    (hpubLen (n, desc, powers, uWord)).trans
      (Nat.mul_le_mul_left cPub (Nat.pow_le_pow_left (Nat.add_le_add_right hinpLe 1) dPub))
  exact (hqB (n, fsPubInput P spec n ⟨desc, powers, uWord⟩)).1.mono
    (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (Nat.add_le_add_right hpubLe 1) dQ))

public section

/-- Fiat–Shamir Plookup soundness in the random-oracle and algebraic group models under
`BonehBoyenSig.QSDHHard` and polynomially bounded setup descriptor lengths: no uniform strict-PPT
algebraic prover can cheat in `plookupFSSoundGame` except with negligible probability. -/
theorem plookupFSSound_of_qsdhHard (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (hdescPoly : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ desc ∈ (spec.setup n).support, (P.G₀.encDesc desc).length ≤ upper n)
    (hQSDH : BonehBoyenSig.QSDHHard P spec.setup) :
    PlookupFSSound P spec := by
  intro prover hprover
  obtain ⟨upper, hupper, hdescLen⟩ := hdescPoly
  obtain ⟨Q, hQpoly, hQ⟩ := fsPubInput_queryBound_of_descBound P spec prover hprover hupper hdescLen
  have hbind : Negligible fun n => (plookupKZGTranscriptBindGame P spec.tSrs spec.setup
      (plookupFSToTranscriptBind P spec prover) n).succProbability :=
    negligible_plookupKZGTranscriptBindGame_of_qsdhHard P spec.tSrs spec.tSrs_poly spec.setup
      hQSDH (isPPT_plookupFSToTranscriptBind P spec prover hprover)
  have hguess : Negligible fun n => (BonehBoyenSig.qsdhGame P spec.tSrs spec.setup
      (BonehBoyenSig.qsdhGuessGen P) n).succProbability :=
    hQSDH spec.tSrs spec.tSrs_poly (BonehBoyenSig.qsdhGuessGen P)
      (BonehBoyenSig.isPPT_qsdhGuessGen P)
  have hdPoly : PolynomiallyBounded spec.d :=
    spec.tSrs_poly.mono_of_le fun n => Nat.le_trans (Nat.le_succ _) (spec.d_le_tSrs n)
  have htSrsPoly : PolynomiallyBounded spec.tSrs := spec.tSrs_poly
  negligible using fun n => plookupFS_soundGame_le P spec prover n (Q n) (hQ n)

end

end SoundnessInROM

end Cslib.Crypto.Protocols.Plookup
