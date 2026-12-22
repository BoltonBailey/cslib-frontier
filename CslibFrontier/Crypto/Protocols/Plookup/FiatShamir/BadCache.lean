/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.PolyBounds
public import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.Reduction
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-!
# Non-Interactive Plookup over KZG: Bad-Cache and Sampling-Closeness Bounds

Original formalization (Part 2 of the word-level / bit-string Fiat–Shamir compilation toward
`#13158` Item 3) establishing the ROM statistical-closeness bound between `fsSampleExpStep` and
uniform field sampling (`closeTo_runWith_fsSampleExp_fsUnif`), cache projection equivalence to
`fsSoundStep` (`runWith_fsUnif_eq_fsSound`), representation consistency (`CacheRepsValid`), and the
unconditional until-bad failure bound `toOuterMeasure_runWith_fsUnifStep_bad_le` over the algebraic
Fiat–Shamir cache.

## Scope

Key model boundaries of this module:

* **Staged Part 2 of `#13158` Item 3**: bridges the PPT reduction cache (`fsSampleExpStep` in
  `Plookup.FiatShamir.Reduction`) to the idealized uniform cache (`fsUnifStep`) and sound lazy-ROM
  step (`fsSoundStep`), and bounds the cumulative bad-challenge event `BadCache` using the
  unconditional bivariate and 4-coordinate tensor Schwartz–Zippel lemmas from
  `Plookup.FiatShamir.PolyBounds` (consuming no field-size side condition `4 * d + 4 < q`).
* **Downstream consumers**: supplies `fsCombinedComp`, `fsUnifStep`, `repCache`, `BadCache`,
  `CacheRepsValid`, and their closeness/soundness/invariant theorems to the good-cache extractor
  and final AGM + ROM soundness theorem in Part 3 under `#13158`.
* **No primary-source locator claims**: `[GabizonWilliamson2020]` and `[FiatShamir1986]` are
  background references motivating an original formalization under `#13158`; no primary-source
  section/page locators or `register_result` entry are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.fsCombinedComp`: sequential prover plus four challenge queries.
* `Cslib.Crypto.Protocols.Plookup.fsUnifStep`: uniform random-oracle cache handler.
* `Cslib.Crypto.Protocols.Plookup.repCache`: projection from `FSCacheWord` to plain `ZMod q` cache.
* `Cslib.Crypto.Protocols.Plookup.BadCache`: cumulative bad-challenge predicate over a cache.
* `Cslib.Crypto.Protocols.Plookup.CacheRepsValid`: valid algebraic-representation cache invariant.

## Main results

* `Cslib.Crypto.Protocols.Plookup.closeTo_runWith_fsSampleExp_fsUnif`:
  `1 / 2^n` per-query closeness between `fsSampleExpStep` and `fsUnifStep`.
* `Cslib.Crypto.Protocols.Plookup.runWith_fsUnif_eq_fsSound`: projection of `fsUnifStep` onto
  `fsSoundStep`.
* `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_runWith_fsUnifStep_bad_le`: unconditional
  union/until-bad bound `≤ K * (4 * d + 3 * tSrs + 3 * K + 5) / q`.
* `Cslib.Crypto.Protocols.Plookup.cacheRepsValid_runWith_fsUnifStep`: support-wide preservation of
  `CacheRepsValid`.

## References

Background references motivating Fiat–Shamir KZG-Plookup (primary-source text was not inspected for
theorem or section locators; this formalization is original):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Fiat and A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986], CRYPTO 1986.
-/

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Probability RandomOracle Turing.MultiTapeTM Cslib.Crypto Cslib.ProbOracleComp
open scoped BigOperators ENNReal

section SoundnessInROM

open Cslib.Crypto Cslib.Probability Cslib.ProbOracleComp
open Turing.MultiTapeTM Cslib.Encoding
open scoped BigOperators ENNReal NNReal

/-- Instrument an algebraic prover computation by explicitly querying all four derived transcript
challenges after the prover outputs a proof. -/
@[expose] public noncomputable def fsCombinedComp (pubBytes : List Bool)
    (comp : FunctionOracleComp Unit PlookupFSAlgProof) :
    FunctionOracleComp Unit PlookupFSAlgProof := do
  let algPrf ← comp
  let (qs1, qs2, qs3, qs4) := algPrf.toChallengeAlgQueries pubBytes
  let _ ← ProbOracleComp.query ((), encPlookupFSAlgQuery qs1)
  let _ ← ProbOracleComp.query ((), encPlookupFSAlgQuery qs2)
  let _ ← ProbOracleComp.query ((), encPlookupFSAlgQuery qs3)
  let _ ← ProbOracleComp.query ((), encPlookupFSAlgQuery qs4)
  return algPrf

/-- Query bound for `fsCombinedComp`: appends four challenge queries to `comp`. -/
public theorem isQueryBounded_fsCombinedComp (pubBytes : List Bool)
    {comp : FunctionOracleComp Unit PlookupFSAlgProof} {Q : ℕ} (hQ : comp.IsQueryBounded Q) :
    (fsCombinedComp pubBytes comp).IsQueryBounded (Q + 4) := by
  unfold fsCombinedComp
  refine hQ.bind fun algPrf => ?_
  dsimp only [PlookupFSAlgProof.toChallengeAlgQueries]
  exact ((IsQueryBounded.query _).bind fun _ =>
    (IsQueryBounded.query _).bind fun _ =>
    (IsQueryBounded.query _).bind fun _ =>
    (IsQueryBounded.query _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Unfolding `runWith` over `fsCombinedComp` into `runWith` over `comp` followed by four handler
steps. -/
public theorem run_fsCombinedComp_handler {State : Type}
    (h : Unit × List Bool → StateT State PMF (List Bool)) (pubBytes : List Bool)
    (comp : FunctionOracleComp Unit PlookupFSAlgProof) (s : State) :
    runWith h (fsCombinedComp pubBytes comp) s =
      (runWith h comp s).bind fun (algPrf, cache₀) =>
        let (qs1, qs2, qs3, qs4) := algPrf.toChallengeAlgQueries pubBytes
        (h ((), encPlookupFSAlgQuery qs1) cache₀).bind fun (_, c₁) =>
        (h ((), encPlookupFSAlgQuery qs2) c₁).bind fun (_, c₂) =>
        (h ((), encPlookupFSAlgQuery qs3) c₂).bind fun (_, c₃) =>
        (h ((), encPlookupFSAlgQuery qs4) c₃).map fun (_, c₄) => (algPrf, c₄) := by
  simp only [fsCombinedComp, runWith_bind, runWith_query, runWith_pure]
  rfl

/-- Idealized uniform `ZMod q` random-oracle cache handler corresponding to `fsSampleExpStep`. -/
@[expose] public noncomputable def fsUnifStep (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (powers : List (List Bool)) (argBits : List Bool) (cache : FSCacheWord) :
    PMF (List Bool × FSCacheWord) :=
  haveI : NeZero (P.G₀.order desc) := ⟨Nat.Prime.ne_zero (P.G₀.prime_order desc)⟩
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map fun r =>
    fsCacheStep P desc powers argBits r.val cache

/-- Every step in the support of `fsUnifStep` either leaves `cache` unchanged (with any valid
canonically decoded query already present in `cache`) or prepends a freshly sampled entry for a
valid uncached query. -/
public theorem mem_support_fsUnifStep (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc)) (argBits : List Bool)
    (cache : FSCacheWord) {a : List Bool} {c' : FSCacheWord}
    (hx : (a, c') ∈ (fsUnifStep P desc powers argBits cache).support) :
    (c' = cache ∧ ∀ aq, decodePlookupFSAlgQuery argBits = some aq →
        isValidAlgQueryWord P desc tSrs powers aq = true →
        (cache.lookup aq.toFSQuery).isSome = true) ∨
      ∃ (aq : PlookupFSAlgQuery) (r : ZMod (P.G₀.order desc)),
        decodePlookupFSAlgQuery argBits = some aq ∧
          isValidAlgQueryWord P desc tSrs powers aq = true ∧
          cache.lookup aq.toFSQuery = none ∧
          c' = (aq.toFSQuery, aq, r.val) :: cache := by
  have : NeZero (P.G₀.order desc) := ⟨Nat.Prime.ne_zero (P.G₀.prime_order desc)⟩
  simp only [fsUnifStep, PMF.mem_support_map_iff] at hx
  obtain ⟨r, _, hreq⟩ := hx
  rw [fsCacheStep_eq_sound P desc tSrs powers hlen hp] at hreq
  cases hopt : decodePlookupFSAlgQuery argBits with
  | none =>
      rw [hopt] at hreq
      exact Or.inl ⟨(Prod.mk.inj hreq.symm).2, fun _ h => nomatch h⟩
  | some aq =>
      rw [hopt] at hreq
      by_cases hv : isValidAlgQueryWord P desc tSrs powers aq = true
      · simp only [hv, ↓reduceIte] at hreq
        cases hlu : cache.lookup aq.toFSQuery with
        | some p' =>
            rw [hlu] at hreq
            exact Or.inl ⟨(Prod.mk.inj hreq.symm).2,
              fun _ h _ => by simp [← Option.some.inj h, hlu]⟩
        | none =>
            rw [hlu] at hreq
            exact Or.inr ⟨aq, r, rfl, hv, hlu, (Prod.mk.inj hreq.symm).2⟩
      · have hvf : isValidAlgQueryWord P desc tSrs powers aq = false := Bool.eq_false_iff.mpr hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hreq
        exact Or.inl ⟨(Prod.mk.inj hreq.symm).2,
          fun _ h hv' => absurd ((Option.some.inj h).symm ▸ hv') hv⟩

private theorem closeTo_fsSampleExpStep_fsUnifStep (P : PairingGroupFamily) (n : ℕ)
    (desc : P.G₀.Desc) (powers : List (List Bool)) (argBits : List Bool) (cache : FSCacheWord) :
    CloseTo (ProbComp.eval (fsSampleExpStep P n desc powers argBits cache))
      (fsUnifStep P desc powers argBits cache) (1 / (2 : ℝ≥0∞) ^ n) := by
  have : NeZero (P.G₀.order desc) := ⟨Nat.Prime.ne_zero (P.G₀.prime_order desc)⟩
  have hcast : ((ProbComp.eval (P.G₀.sampleExp n desc)).map
      (fun r : ℕ => ((r : ZMod (P.G₀.order desc)).val))) =
      ProbComp.eval (P.G₀.sampleExp n desc) := by
    ext r
    have hsupp : ∀ a ∈ (ProbComp.eval (P.G₀.sampleExp n desc)).support,
        ((a : ZMod (P.G₀.order desc)).val) = a := fun a ha =>
      ZMod.val_natCast_of_lt (P.G₀.lt_order_of_mem_support_sampleExp ha)
    rw [PMF.map_apply]
    refine (tsum_eq_single r fun a ha => ?_).trans ?_
    · by_cases hmem : a ∈ (ProbComp.eval (P.G₀.sampleExp n desc)).support
      · simp [hsupp a hmem, ha.symm]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
    · by_cases hmem : r ∈ (ProbComp.eval (P.G₀.sampleExp n desc)).support
      · simp [hsupp r hmem]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
  have hbase : CloseTo (ProbComp.eval (P.G₀.sampleExp n desc))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map ZMod.val) (1 / (2 : ℝ≥0∞) ^ n) := by
    have hc := (P.G₀.closeTo_uniform_sampleExp n desc).symm.map ZMod.val
    have hcast' : PMF.map (ZMod.val : ZMod (P.G₀.order desc) → ℕ)
        (PMF.map (Nat.cast : ℕ → ZMod (P.G₀.order desc)) (ProbComp.eval (P.G₀.sampleExp n desc))) =
        ProbComp.eval (P.G₀.sampleExp n desc) := by
      simpa only [PMF.map_comp, Function.comp_def] using hcast
    rw [hcast', ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat] at hc
    exact hc
  simpa only [fsSampleExpStep_eval_eq, fsUnifStep, PMF.map_comp,
    Function.comp_def] using hbase.map (fun r => fsCacheStep P desc powers argBits r cache)

/-- `Q`-query statistical closeness between `fsSampleExpStep` and `fsUnifStep` within
`Q * (1 / 2 ^ n)`. -/
public theorem closeTo_runWith_fsSampleExp_fsUnif (P : PairingGroupFamily) (n : ℕ)
    (desc : P.G₀.Desc) (powers : List (List Bool))
    {prog : FunctionOracleComp Unit PlookupFSAlgProof} {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    CloseTo (runWith (fun (_, b) s => ProbComp.eval (fsSampleExpStep P n desc powers b s)) prog [])
      (runWith (fun (_, b) s => fsUnifStep P desc powers b s) prog [])
      ((Q : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ n)) := by
  let cost : ℕ ⊕ Unit × List Bool → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hsim := OracleComp.closeTo_run_interpret_simulation cost
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (fun (_, b) s => ProbComp.eval (fsSampleExpStep P n desc powers b s)))
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (fun (_, b) s => fsUnifStep P desc powers b s))
    PMF.pure (1 / (2 : ℝ≥0∞) ^ n) (fun q s => by
      cases q with
      | inl m => simp [cost]
      | inr req =>
          simpa [cost, PMF.pure_bind, PMF.bind_pure, PMF.bind_pure_comp] using
            closeTo_fsSampleExpStep_fsUnifStep P n desc powers req.2 s)
    prog hQ []
  simpa only [runWith_eq_run_interpret, PMF.pure_map, Function.comp_def, Prod.mk.eta,
    PMF.bind_pure, PMF.pure_bind] using hsim

/-- Project an algebraic query cache down to its plain `(PlookupFSQuery, ZMod q)` challenge map. -/
@[expose] public def repCache (q : ℕ) : FSCacheWord → List (PlookupFSQuery × ZMod q) :=
  List.map fun (k, _, r) => (k, (r : ZMod q))

/-- Lookup on `repCache q cache` maps the cached natural value to `ZMod q`. -/
public theorem lookup_repCache (q : ℕ) (k : PlookupFSQuery) :
    ∀ cache : FSCacheWord,
      (repCache q cache).lookup k = (cache.lookup k).map fun (_, r) => (r : ZMod q)
  | [] => rfl
  | (k', aq', r') :: tl => by
      by_cases h : k = k'
      · subst h
        simp [repCache]
      · simp only [repCache, List.map_cons, List.lookup_cons, beq_false_of_ne h]
        exact lookup_repCache q k tl

/-- Projecting the cache of `runWith fsUnifStep` via `repCache` yields exact equality with
`runWith fsSoundStep`. -/
public theorem runWith_fsUnif_eq_fsSound (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc))
    (prog : FunctionOracleComp Unit PlookupFSAlgProof) :
    (runWith (fun (_, b) s => fsUnifStep P desc powers b s) prog []).map
        (fun (a, s) => (a, repCache (P.G₀.order desc) s)) =
      runWith (fun arg => fsSoundStep P desc tSrs powers arg.1 arg.2) prog [] := by
  have : NeZero (P.G₀.order desc) := ⟨Nat.Prime.ne_zero (P.G₀.prime_order desc)⟩
  refine runWith_map_state_of_invariant
    (fun (_, b) s => fsUnifStep P desc powers b s)
    (fun arg => fsSoundStep P desc tSrs powers arg.1 arg.2)
    (repCache (P.G₀.order desc))
    (fun cache => ∀ e ∈ cache, (fun (_, _, s) => s < P.G₀.order desc) e)
    (fun (_, b) s hs _ _ hm => by
      rcases mem_support_fsUnifStep P desc tSrs powers hlen hp b s hm with ⟨rfl, _⟩ |
        ⟨aq, r, _, _, _, rfl⟩
      · exact hs
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ZMod.val_lt r
        · exact hs e he')
    (fun (_, b) s hs => by
      have hconst : ∀ x : List Bool × List (PlookupFSQuery × ZMod (P.G₀.order desc)),
          (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map (fun _ => x) = PMF.pure x :=
        fun _ => PMF.map_const _ _
      simp only [fsUnifStep, fsCacheStep_eq_sound P desc tSrs powers hlen hp,
        PMF.map_comp, Function.comp_def]
      cases hopt : decodePlookupFSAlgQuery b with
      | none => simp [fsSoundStep, hopt, hconst]
      | some aq =>
          by_cases hv : isValidAlgQueryWord P desc tSrs powers aq = true
          · simp only [fsSoundStep, hopt, hv, ↓reduceIte, memoize, lookup_repCache]
            cases hlu : s.lookup aq.toFSQuery with
            | none =>
                simp only [repCache, Option.map_none, List.map_cons, ZMod.natCast_zmod_val,
                  PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind,
                  PMF.pure_bind, Function.comp_def]
            | some p =>
                have hr : p.2 < P.G₀.order desc := hs _ (List.mem_of_lookup_eq_some hlu)
                simp [hconst, PMF.monad_pure_eq_pure, ZMod.val_natCast_of_lt hr]
          · simp [fsSoundStep, hopt, hv, hconst])
    prog [] (fun _ h => by cases h)

/-- If two degree-`≤ tSrs` coefficient lists for the same commitment word agree at every index in
`[0, tSrs + 1)` with `tSrs + 1 ≤ q`, they represent the same polynomial in `(ZMod q)[X]`. -/
public theorem eq_of_pairConflictPoint_none {q tSrs : ℕ} [Fact (Nat.Prime q)]
    (hle : tSrs + 1 ≤ q) (c : List Bool) {cs₁ cs₂ : List ℕ}
    (hl₁ : cs₁.length ≤ tSrs + 1) (hl₂ : cs₂.length ≤ tSrs + 1)
    (hnone : pairConflictPoint q (tSrs + 1) (c, cs₁) (c, cs₂) = none) :
    ofNatCoeffList q cs₁ = ofNatCoeffList q cs₂ := by
  classical
  simp only [pairConflictPoint, beq_self_eq_true, ↓reduceIte, List.find?_eq_none,
    List.mem_range, decide_eq_true_eq, not_not] at hnone
  let p₁ := ofNatCoeffList q cs₁
  let p₂ := ofNatCoeffList q cs₂
  have hdeg : (p₁ - p₂).natDegree ≤ tSrs := (natDegree_sub_le p₁ p₂).trans
    (max_le
      ((natDegree_ofCoeffList_le _).trans (by
        simp
        omega))
      ((natDegree_ofCoeffList_le _).trans (by
        simp
        omega)))
  by_contra hne
  have hroots : ∀ k : Fin (tSrs + 1), (k.val : ZMod q) ∈ (p₁ - p₂).roots := fun k =>
    (mem_roots (sub_ne_zero.mpr hne)).mpr (by
      have hk := congrArg (Nat.cast : ℕ → ZMod q) (hnone k.val k.isLt)
      have he₁ := (PairingGroupFamily.polyDivLinear_negModNat_spec (q := q) k.val cs₁).2
      have he₂ := (PairingGroupFamily.polyDivLinear_negModNat_spec (q := q) k.val cs₂).2
      simp only [evalModWord, he₁, he₂] at hk
      simp [hk])
  have hinj : Function.Injective (fun k : Fin (tSrs + 1) => (k.val : ZMod q)) := fun a b hab =>
    Fin.ext (by
      have ha : (a.val : ZMod q).val = a.val := ZMod.val_natCast_of_lt (lt_of_lt_of_le a.isLt hle)
      have hb : (b.val : ZMod q).val = b.val := ZMod.val_natCast_of_lt (lt_of_lt_of_le b.isLt hle)
      exact ha.symm.trans ((congrArg ZMod.val hab).trans hb))
  have hcard : tSrs + 1 ≤ (p₁ - p₂).roots.card := by
    refine le_trans ?_ (Multiset.toFinset_card_le _)
    rw [← Finset.card_fin (tSrs + 1), ← Finset.card_image_of_injective Finset.univ hinj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr fun k _ =>
      Multiset.mem_toFinset.mpr (hroots k))
  have hbound := Polynomial.card_roots' (p₁ - p₂)
  omega

private theorem toOuterMeasure_of_imp_guard {α : Type*} (μ : PMF α) {S : Set α} {P : Prop}
    {Q : α → Prop} {c : ℝ≥0∞} (hsub : ∀ a ∈ S, P ∧ Q a)
    (h : P → μ.toOuterMeasure {a | Q a} ≤ c) :
    μ.toOuterMeasure S ≤ c := by
  by_cases hP : P
  · exact (μ.toOuterMeasure.mono fun a ha => (hsub a ha).2).trans (h hP)
  · have hem : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha => hP (hsub a ha).1
    rw [hem]
    simp

private theorem toOuterMeasure_exists_list_le {α β : Type*} (m : PMF β) {l : List α}
    {P : α → β → Prop} {c : ℝ≥0∞} (hc : ∀ a ∈ l, m.toOuterMeasure {b | P a b} ≤ c) :
    m.toOuterMeasure {b | ∃ a ∈ l, P a b} ≤ (l.length : ℝ≥0∞) * c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      have hsub : {b | ∃ x ∈ a :: tl, P x b} ⊆ {b | P a b} ∪ {b | ∃ x ∈ tl, P x b} := by
        intro b hb
        rcases hb with ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | htl
        · exact Or.inl hpx
        · exact Or.inr ⟨x, htl, hpx⟩
      refine (m.toOuterMeasure.mono hsub).trans
        ((MeasureTheory.measure_union_le (μ := m.toOuterMeasure) _ _).trans ?_)
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (add_le_add (hc a (by simp)) (ih fun x hx => hc x (by simp [hx]))).trans_eq
        (add_comm _ _)

/-- Algebraic `f` polynomial carried by a Fiat–Shamir query. -/
@[expose] public noncomputable def algPolyF {q : ℕ} (aq : PlookupFSAlgQuery) : (ZMod q)[X] :=
  match aq with
  | .beta _ _ _ _ csF _ _ => ofNatCoeffList q csF
  | .gamma _ _ _ _ csF _ _ => ofNatCoeffList q csF
  | .v _ _ _ _ _ csF _ _ _ => ofNatCoeffList q csF
  | .zeta _ _ _ _ _ _ csF _ _ _ _ => ofNatCoeffList q csF

/-- Algebraic `h₁` polynomial carried by a Fiat–Shamir query. -/
@[expose] public noncomputable def algPolyH1 {q : ℕ} (aq : PlookupFSAlgQuery) : (ZMod q)[X] :=
  match aq with
  | .beta _ _ _ _ _ csH1 _ => ofNatCoeffList q csH1
  | .gamma _ _ _ _ _ csH1 _ => ofNatCoeffList q csH1
  | .v _ _ _ _ _ _ csH1 _ _ => ofNatCoeffList q csH1
  | .zeta _ _ _ _ _ _ _ csH1 _ _ _ => ofNatCoeffList q csH1

/-- Algebraic `h₂` polynomial carried by a Fiat–Shamir query. -/
@[expose] public noncomputable def algPolyH2 {q : ℕ} (aq : PlookupFSAlgQuery) : (ZMod q)[X] :=
  match aq with
  | .beta _ _ _ _ _ _ csH2 => ofNatCoeffList q csH2
  | .gamma _ _ _ _ _ _ csH2 => ofNatCoeffList q csH2
  | .v _ _ _ _ _ _ _ csH2 _ => ofNatCoeffList q csH2
  | .zeta _ _ _ _ _ _ _ _ csH2 _ _ => ofNatCoeffList q csH2

/-- Algebraic `Z` polynomial carried by `.v`/`.zeta` queries (and `0` for round-1 queries). -/
@[expose] public noncomputable def algPolyZ {q : ℕ} : PlookupFSAlgQuery → (ZMod q)[X]
  | .v _ _ _ _ _ _ _ _ csZ => ofNatCoeffList q csZ
  | .zeta _ _ _ _ _ _ _ _ _ csZ _ => ofNatCoeffList q csZ
  | _ => 0

/-- Algebraic quotient `Q` polynomial carried by `.zeta` queries (and `0` otherwise). -/
@[expose] public noncomputable def algPolyQ {q : ℕ} : PlookupFSAlgQuery → (ZMod q)[X]
  | .zeta _ _ _ _ _ _ _ _ _ _ csQ => ofNatCoeffList q csQ
  | _ => 0

/-- Degree bound `≤ tSrs` (`coeffs.length ≤ tSrs + 1`) for every polynomial in `aq`. -/
@[expose] public def algDegLE (tSrs : ℕ) (aq : PlookupFSAlgQuery) : Prop :=
  match aq with
  | .beta _ _ _ _ csF csH1 csH2 =>
      csF.length ≤ tSrs + 1 ∧ csH1.length ≤ tSrs + 1 ∧ csH2.length ≤ tSrs + 1
  | .gamma _ _ _ _ csF csH1 csH2 =>
      csF.length ≤ tSrs + 1 ∧ csH1.length ≤ tSrs + 1 ∧ csH2.length ≤ tSrs + 1
  | .v _ _ _ _ _ csF csH1 csH2 csZ =>
      csF.length ≤ tSrs + 1 ∧ csH1.length ≤ tSrs + 1 ∧ csH2.length ≤ tSrs + 1 ∧
        csZ.length ≤ tSrs + 1
  | .zeta _ _ _ _ _ _ csF csH1 csH2 csZ csQ =>
      csF.length ≤ tSrs + 1 ∧ csH1.length ≤ tSrs + 1 ∧ csH2.length ≤ tSrs + 1 ∧
        csZ.length ≤ tSrs + 1 ∧ csQ.length ≤ tSrs + 1

private theorem natDegree_algPolys_le {q tSrs : ℕ} {aq : PlookupFSAlgQuery}
    (hdeg : algDegLE tSrs aq) :
    (algPolyF (q := q) aq).natDegree ≤ tSrs ∧
      (algPolyH1 (q := q) aq).natDegree ≤ tSrs ∧
      (algPolyH2 (q := q) aq).natDegree ≤ tSrs ∧
      (algPolyZ (q := q) aq).natDegree ≤ tSrs ∧
      (algPolyQ (q := q) aq).natDegree ≤ tSrs := by
  have hlen : ∀ cs : List ℕ, cs.length ≤ tSrs + 1 → (ofNatCoeffList q cs).natDegree ≤ tSrs :=
    fun cs h => (natDegree_ofCoeffList_le _).trans (by
      simp only [List.length_map]
      omega)
  cases aq with
  | beta _ _ _ _ csF csH1 csH2 =>
      rcases hdeg with ⟨h1, h2, h3⟩
      exact ⟨hlen csF h1, hlen csH1 h2, hlen csH2 h3, by simp [algPolyZ], by simp [algPolyQ]⟩
  | gamma _ _ _ _ csF csH1 csH2 =>
      rcases hdeg with ⟨h1, h2, h3⟩
      exact ⟨hlen csF h1, hlen csH1 h2, hlen csH2 h3, by simp [algPolyZ], by simp [algPolyQ]⟩
  | v _ _ _ _ _ csF csH1 csH2 csZ =>
      rcases hdeg with ⟨h1, h2, h3, h4⟩
      exact ⟨hlen csF h1, hlen csH1 h2, hlen csH2 h3, hlen csZ h4, by simp [algPolyQ]⟩
  | zeta _ _ _ _ _ _ csF csH1 csH2 csZ csQ =>
      rcases hdeg with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨hlen csF h1, hlen csH1 h2, hlen csH2 h3, hlen csZ h4, hlen csQ h5⟩

/-- Unpack `isValidAlgQueryWord = true` into per-pair `IsValidKZGAlgebraicRep` and `algDegLE`. -/
public theorem isValidAlgQueryWord_spec (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (powers : List (List Bool)) {aq : PlookupFSAlgQuery}
    (hv : isValidAlgQueryWord P desc tSrs powers aq = true) :
    (∀ p ∈ aq.commitPairs, IsValidKZGAlgebraicRep P desc tSrs powers p.1 p.2) ∧
      algDegLE tSrs aq := by
  have hall := List.all_eq_true.mp hv
  have hrep : ∀ p ∈ aq.commitPairs, IsValidKZGAlgebraicRep P desc tSrs powers p.1 p.2 := by
    intro p hp
    have hbp := hall p hp
    simp only [isValidKZGAlgRepWord, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbp
    exact hbp
  refine ⟨hrep, ?_⟩
  cases aq with
  | beta _ commF commH1 commH2 csF csH1 csH2 | gamma _ commF commH1 commH2 csF csH1 csH2 =>
      exact ⟨(hrep (commF, csF) (by simp [PlookupFSAlgQuery.commitPairs])).1,
        (hrep (commH1, csH1) (by simp [PlookupFSAlgQuery.commitPairs])).1,
        (hrep (commH2, csH2) (by simp [PlookupFSAlgQuery.commitPairs])).1⟩
  | v _ commF commH1 commH2 commZ csF csH1 csH2 csZ =>
      exact ⟨(hrep (commF, csF) (by simp [PlookupFSAlgQuery.commitPairs])).1,
        (hrep (commH1, csH1) (by simp [PlookupFSAlgQuery.commitPairs])).1,
        (hrep (commH2, csH2) (by simp [PlookupFSAlgQuery.commitPairs])).1,
        (hrep (commZ, csZ) (by simp [PlookupFSAlgQuery.commitPairs])).1⟩
  | zeta _ commF commH1 commH2 commZ commQ csF csH1 csH2 csZ csQ =>
      exact ⟨(hrep (commF, csF) (by simp [PlookupFSAlgQuery.commitPairs])).1,
        (hrep (commH1, csH1) (by simp [PlookupFSAlgQuery.commitPairs])).1,
        (hrep (commH2, csH2) (by simp [PlookupFSAlgQuery.commitPairs])).1,
        (hrep (commZ, csZ) (by simp [PlookupFSAlgQuery.commitPairs])).1,
        (hrep (commQ, csQ) (by simp [PlookupFSAlgQuery.commitPairs])).1⟩

/-- Unpack `IsValidPlookupAlgCommits` into per-pair representations and validity of all four
derived challenge algebraic queries. -/
public theorem isValidPlookupAlgCommits_spec (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (powers : List (List Bool)) (pubBytes : List Bool) (alg : PlookupFSAlgProof)
    (hrep : IsValidPlookupAlgCommits P desc tSrs powers
      alg.toCommit₁ alg.toCommit₂ alg.toCommit₃) :
    (∀ p ∈ alg.commitPairs, IsValidKZGAlgebraicRep P desc tSrs powers p.1 p.2) ∧
      let (q1, q2, q3, q4) := alg.toChallengeAlgQueries pubBytes
      isValidAlgQueryWord P desc tSrs powers q1 = true ∧
        isValidAlgQueryWord P desc tSrs powers q2 = true ∧
        isValidAlgQueryWord P desc tSrs powers q3 = true ∧
        isValidAlgQueryWord P desc tSrs powers q4 = true := by
  rcases hrep with ⟨hF, hH1, hH2, hZ, hQ⟩
  have hrep1 : ∀ p ∈ alg.commitPairs, IsValidKZGAlgebraicRep P desc tSrs powers p.1 p.2 := by
    intro p hp
    simp only [PlookupFSAlgProof.commitPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hpair : ∀ {comm : List Bool} {cs : List ℕ},
      IsValidKZGAlgebraicRep P desc tSrs powers comm cs →
      isValidKZGAlgRepWord P desc tSrs powers comm cs = true := fun h => by
    simp only [isValidKZGAlgRepWord, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact h
  dsimp only [PlookupFSAlgProof.toChallengeAlgQueries]
  refine ⟨hrep1, ?_, ?_, ?_, ?_⟩ <;>
    simp only [isValidAlgQueryWord, PlookupFSAlgQuery.commitPairs, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true]
  · exact ⟨hpair hF, hpair hH1, hpair hH2⟩
  · exact ⟨hpair hF, hpair hH1, hpair hH2⟩
  · exact ⟨hpair hF, hpair hH1, hpair hH2, hpair hZ⟩
  · exact ⟨hpair hF, hpair hH1, hpair hH2, hpair hZ, hpair hQ⟩

/-- Two algebraic queries share the same algebraic polynomials `(f, h₁, h₂)` over `ZMod q`. -/
@[expose] public def sameFH1H2 (q : ℕ) (a b : PlookupFSAlgQuery) : Prop :=
  algPolyF (q := q) a = algPolyF (q := q) b ∧
    algPolyH1 (q := q) a = algPolyH1 (q := q) b ∧
    algPolyH2 (q := q) a = algPolyH2 (q := q) b

/-- Two algebraic queries share `(f, h₁, h₂, Z)` over `ZMod q`. -/
@[expose] public def sameFH1H2Z (q : ℕ) (a b : PlookupFSAlgQuery) : Prop :=
  sameFH1H2 q a b ∧ algPolyZ (q := q) a = algPolyZ (q := q) b

/-- The algebraic `f` polynomial of `aq` takes at least one non-table value on the `d + 1` domain.
-/
@[expose] public def hasBadF {q : ℕ} (d : ℕ) (ω : ZMod q) (t : Fin (d + 2) → ZMod q)
    (aq : PlookupFSAlgQuery) : Prop :=
  ∃ i : Fin (d + 1), (algPolyF aq).eval (ω ^ i.val) ∉ Set.range t

/-- Modular aggregation tensor associated with an algebraic query over `(ZMod q)[X]`. -/
@[expose] public noncomputable def fsAggModOf {q : ℕ} [Fact (Nat.Prime q)] (d : ℕ) (ω : ZMod q)
    (tP : (ZMod q)[X]) (aq : PlookupFSAlgQuery) : Tensor4 (ZMod q)[X] :=
  aggModTensor d ω (algPolyF aq) tP (algPolyH1 aq) (algPolyH2 aq) (algPolyZ aq)

/-- Unreduced aggregation subtraction tensor associated with an algebraic query. -/
@[expose] public noncomputable def fsAggSubOf {q : ℕ} [Fact (Nat.Prime q)] (d : ℕ) (ω : ZMod q)
    (tP : (ZMod q)[X]) (aq : PlookupFSAlgQuery) : Tensor4 (ZMod q)[X] :=
  aggSubTensor d ω (algPolyF aq) tP (algPolyH1 aq) (algPolyH2 aq) (algPolyZ aq) (algPolyQ aq)

/-- Contract a polynomial tensor `T` using any cached `γ` and `β` challenges for `(p, f, h1, h2)`.
-/
@[expose] public noncomputable def sliceBGPoly {q : ℕ} (cache : FSCacheWord) (p f h1 h2 : List Bool)
    (T : Tensor4 (ZMod q)[X]) : Tensor4 (ZMod q)[X] :=
  let T1 := match (repCache q cache).lookup (.gamma p f h1 h2) with
    | some γ => sliceG (C γ) T | none => T
  match (repCache q cache).lookup (.beta p f h1 h2) with
  | some β => sliceB (C β) T1 | none => T1

/-- Contract a scalar tensor `T` using any cached `γ` and `β` challenges for `(p, f, h1, h2)`. -/
@[expose] public noncomputable def sliceBGScalar {q : ℕ} (cache : FSCacheWord)
    (p f h1 h2 : List Bool) (T : Tensor4 (ZMod q)) : Tensor4 (ZMod q) :=
  let T1 := match (repCache q cache).lookup (.gamma p f h1 h2) with
    | some γ => sliceG γ T | none => T
  match (repCache q cache).lookup (.beta p f h1 h2) with
  | some β => sliceB β T1 | none => T1

/-- Contract a polynomial tensor `T` using any cached `γ`, `β`, and `v` challenges. -/
@[expose] public noncomputable def sliceVBGPoly {q : ℕ} (cache : FSCacheWord)
    (p f h1 h2 z : List Bool) (T : Tensor4 (ZMod q)[X]) : Tensor4 (ZMod q)[X] :=
  let T2 := sliceBGPoly cache p f h1 h2 T
  match (repCache q cache).lookup (.v p f h1 h2 z) with
  | some v => sliceV (C v) T2 | none => T2

/-- Bivariate difference polynomial `diffBG` induced by the algebraic polynomials in `aq`. -/
@[expose] public noncomputable def badDiffBG {q d : ℕ} (ω : ZMod q) (t : Fin (d + 2) → ZMod q)
    (aq : PlookupFSAlgQuery) : (ZMod q)[X][X] :=
  diffBG (fun i : Fin (d + 1) => (algPolyF aq).eval (ω ^ i.val)) t
    (fun k : Fin (d + 2) => (algPolyH1 aq).eval (ω ^ k.val))
    (fun k : Fin (d + 2) => (algPolyH2 aq).eval (ω ^ k.val))

/-- Retroactive bad-event predicate triggered when a freshly sampled `β` kills a nonzero cached
slice from a later `.v`/`.zeta` entry `e`. -/
@[expose] public noncomputable def badEntryBeta {q : ℕ} [Fact (Nat.Prime q)] (d : ℕ) (ω : ZMod q)
    (tP : (ZMod q)[X]) (cache : FSCacheWord) (aq : PlookupFSAlgQuery)
    (p f h1 h2 : List Bool) (β : ZMod q)
    (e : PlookupFSQuery × (PlookupFSAlgQuery × ℕ)) : Prop :=
  match e with
  | (.v p' f' h1' h2' _, (aqV, rV)) =>
      p' = p ∧ f' = f ∧ h1' = h1 ∧ h2' = h2 ∧ sameFH1H2 q aq aqV ∧
        let T0 := sliceV (C (rV : ZMod q)) (fsAggModOf d ω tP aqV)
        let T1 := match (repCache q cache).lookup (.gamma p f h1 h2) with
          | some γ => sliceG (C γ) T0 | none => T0
        T1 ≠ 0 ∧ sliceB (C β) T1 = 0
  | (.zeta p' f' h1' h2' z' _, (aqZ, rZ)) =>
      p' = p ∧ f' = f ∧ h1' = h1 ∧ h2' = h2 ∧ sameFH1H2 q aq aqZ ∧
        let T0 := evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ)
        let T1 := match (repCache q cache).lookup (.gamma p f h1 h2) with
          | some γ => sliceG γ T0 | none => T0
        let T2 := match (repCache q cache).lookup (.v p f h1 h2 z') with
          | some v => sliceV v T1 | none => T1
        T2 ≠ 0 ∧ sliceB β T2 = 0
  | _ => False

/-- Retroactive bad-event predicate triggered when a freshly sampled `γ` kills a nonzero cached
slice from a later `.v`/`.zeta` entry `e`. -/
@[expose] public noncomputable def badEntryGamma {q : ℕ} [Fact (Nat.Prime q)] (d : ℕ) (ω : ZMod q)
    (tP : (ZMod q)[X]) (cache : FSCacheWord) (aq : PlookupFSAlgQuery)
    (p f h1 h2 : List Bool) (γ : ZMod q)
    (e : PlookupFSQuery × (PlookupFSAlgQuery × ℕ)) : Prop :=
  match e with
  | (.v p' f' h1' h2' _, (aqV, rV)) =>
      p' = p ∧ f' = f ∧ h1' = h1 ∧ h2' = h2 ∧ sameFH1H2 q aq aqV ∧
        let T0 := sliceV (C (rV : ZMod q)) (fsAggModOf d ω tP aqV)
        let T1 := match (repCache q cache).lookup (.beta p f h1 h2) with
          | some β => sliceB (C β) T0 | none => T0
        T1 ≠ 0 ∧ sliceG (C γ) T1 = 0
  | (.zeta p' f' h1' h2' z' _, (aqZ, rZ)) =>
      p' = p ∧ f' = f ∧ h1' = h1 ∧ h2' = h2 ∧ sameFH1H2 q aq aqZ ∧
        let T0 := evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ)
        let T1 := match (repCache q cache).lookup (.beta p f h1 h2) with
          | some β => sliceB β T0 | none => T0
        let T2 := match (repCache q cache).lookup (.v p f h1 h2 z') with
          | some v => sliceV v T1 | none => T1
        T2 ≠ 0 ∧ sliceG γ T2 = 0
  | _ => False

/-- Retroactive bad-event predicate triggered when a freshly sampled `v` kills a nonzero cached
`.zeta` evaluation slice `e`. -/
@[expose] public noncomputable def badEntryV {q : ℕ} [Fact (Nat.Prime q)] (d : ℕ) (ω : ZMod q)
    (tP : (ZMod q)[X]) (cache : FSCacheWord) (aq : PlookupFSAlgQuery)
    (p f h1 h2 z : List Bool) (v : ZMod q)
    (e : PlookupFSQuery × (PlookupFSAlgQuery × ℕ)) : Prop :=
  match e with
  | (.zeta p' f' h1' h2' z' _, (aqZ, rZ)) =>
      p' = p ∧ f' = f ∧ h1' = h1 ∧ h2' = h2 ∧ z' = z ∧ sameFH1H2Z q aq aqZ ∧
        let T1 := sliceBGScalar cache p f h1 h2
          (evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ))
        T1 ≠ 0 ∧ sliceV v T1 = 0
  | _ => False

/-- Bad random-oracle insertion event on query `aq` and reply `r` given existing `cache`. -/
@[expose] public noncomputable def BadInsertion {q : ℕ} [Fact (Nat.Prime q)]
    (tSrs d : ℕ) (ω : ZMod q) (t : Fin (d + 2) → ZMod q) (tP : (ZMod q)[X])
    (cache : FSCacheWord) (aq : PlookupFSAlgQuery) (r : ZMod q) : Prop :=
  let D := badDiffBG ω t aq
  let fV : Fin (d + 1) → ZMod q := fun i => (algPolyF aq).eval (ω ^ i.val)
  let h₁V : Fin (d + 2) → ZMod q := fun k => (algPolyH1 aq).eval (ω ^ k.val)
  let h₂V : Fin (d + 2) → ZMod q := fun k => (algPolyH2 aq).eval (ω ^ k.val)
  match aq with
  | .beta p f h1 h2 _ _ _ =>
      (hasBadF d ω t aq ∧ D ≠ 0 ∧ D.map (evalRingHom r) = 0) ∨
      (hasBadF d ω t aq ∧ match cache.lookup (.gamma p f h1 h2) with
      | some (_, rG) =>
          D.eval₂ (RingHom.id _) (C (rG : ZMod q)) ≠ 0 ∧
          plookupEvalLHS fV t r (rG : ZMod q) =
            plookupEvalRHS (plookupGlueS h₁V h₂V) r (rG : ZMod q)
      | none => False) ∨
      (∃ e ∈ cache, badEntryBeta d ω tP cache aq p f h1 h2 r e)
  | .gamma p f h1 h2 _ _ _ =>
      (hasBadF d ω t aq ∧ D ≠ 0 ∧ D.eval₂ (RingHom.id (ZMod q)[X]) (C r) = 0) ∨
      (hasBadF d ω t aq ∧ match cache.lookup (.beta p f h1 h2) with
      | some (_, rB) =>
          D.map (evalRingHom (rB : ZMod q)) ≠ 0 ∧
          plookupEvalLHS fV t (rB : ZMod q) r =
            plookupEvalRHS (plookupGlueS h₁V h₂V) (rB : ZMod q) r
      | none => False) ∨
      (∃ e ∈ cache, badEntryGamma d ω tP cache aq p f h1 h2 r e)
  | .v p f h1 h2 z _ _ _ _ =>
      (let M := sliceBGPoly cache p f h1 h2 (fsAggModOf d ω tP aq)
       M ≠ 0 ∧ sliceV (C r) M = 0) ∨
      (∃ e ∈ cache, badEntryV d ω tP cache aq p f h1 h2 z r e)
  | .zeta p f h1 h2 z _ _ _ _ _ _ =>
      algDegLE tSrs aq ∧ d + 1 ≤ tSrs ∧
        let P := sliceVBGPoly cache p f h1 h2 z (fsAggSubOf d ω tP aq)
        modTensor (X ^ (d + 2) - 1) P ≠ 0 ∧ evalTensor r P = 0

/-- Inductive invariant stating that at least one entry in the query cache incurred `BadInsertion`.
-/
@[expose] public noncomputable def BadCache {q : ℕ} [Fact (Nat.Prime q)] (tSrs d : ℕ) (ω : ZMod q)
    (t : Fin (d + 2) → ZMod q) (tP : (ZMod q)[X]) : FSCacheWord → Prop
  | [] => False
  | (_, aq, r) :: tl =>
      BadInsertion tSrs d ω t tP tl aq (r : ZMod q) ∨ BadCache tSrs d ω t tP tl

private theorem toOuterMeasure_badEntryBeta_le {q : ℕ} [Fact (Nat.Prime q)] (d : ℕ) (ω : ZMod q)
    (tP : (ZMod q)[X]) (cache : FSCacheWord) (aq : PlookupFSAlgQuery) (p f h1 h2 : List Bool)
    (e : PlookupFSQuery × (PlookupFSAlgQuery × ℕ)) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {β : ZMod q | badEntryBeta d ω tP cache aq p f h1 h2 β e} ≤
      (2 : ℝ≥0∞) / q := by
  rcases e with ⟨k, ⟨aq', r'⟩⟩
  cases k with
  | beta _ _ _ _ | gamma _ _ _ _ => simp [badEntryBeta]
  | v p' f' h1' h2' _ =>
      refine toOuterMeasure_of_imp_guard _ (fun _ hβ => hβ.2.2.2.2.2) fun hT => by
        simpa [ZMod.card] using toOuterMeasure_sliceB_poly_zero_le hT
  | zeta p' f' h1' h2' z' _ =>
      refine toOuterMeasure_of_imp_guard _ (fun _ hβ => hβ.2.2.2.2.2) fun hT => by
        simpa [ZMod.card] using toOuterMeasure_sliceB_zero_le hT

private theorem toOuterMeasure_badEntryGamma_le {q : ℕ} [Fact (Nat.Prime q)] (d : ℕ) (ω : ZMod q)
    (tP : (ZMod q)[X]) (cache : FSCacheWord) (aq : PlookupFSAlgQuery) (p f h1 h2 : List Bool)
    (e : PlookupFSQuery × (PlookupFSAlgQuery × ℕ)) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {γ : ZMod q | badEntryGamma d ω tP cache aq p f h1 h2 γ e} ≤
      (2 : ℝ≥0∞) / q := by
  rcases e with ⟨k, ⟨aq', r'⟩⟩
  cases k with
  | beta _ _ _ _ | gamma _ _ _ _ => simp [badEntryGamma]
  | v p' f' h1' h2' _ =>
      refine toOuterMeasure_of_imp_guard _ (fun _ hγ => hγ.2.2.2.2.2) fun hT => by
        simpa [ZMod.card] using toOuterMeasure_sliceG_poly_zero_le hT
  | zeta p' f' h1' h2' z' _ =>
      refine toOuterMeasure_of_imp_guard _ (fun _ hγ => hγ.2.2.2.2.2) fun hT => by
        simpa [ZMod.card] using toOuterMeasure_sliceG_zero_le hT

private theorem toOuterMeasure_badEntryV_le {q : ℕ} [Fact (Nat.Prime q)] (d : ℕ) (ω : ZMod q)
    (tP : (ZMod q)[X]) (cache : FSCacheWord) (aq : PlookupFSAlgQuery) (p f h1 h2 z : List Bool)
    (e : PlookupFSQuery × (PlookupFSAlgQuery × ℕ)) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {v : ZMod q | badEntryV d ω tP cache aq p f h1 h2 z v e} ≤
      (3 : ℝ≥0∞) / q := by
  rcases e with ⟨k, ⟨aq', r'⟩⟩
  cases k with
  | beta _ _ _ _ | gamma _ _ _ _ | v _ _ _ _ _ => simp [badEntryV]
  | zeta p' f' h1' h2' z' _ =>
      refine toOuterMeasure_of_imp_guard _ (fun _ hv => hv.2.2.2.2.2.2) fun hT => by
        simpa [ZMod.card] using toOuterMeasure_sliceV_zero_le hT

private theorem toOuterMeasure_badInsertion_round1_combine {q d : ℕ} (cache : FSCacheWord)
    {μ : PMF (ZMod q)} {E E1 E2 E3 : Set (ZMod q)} (hsub : E ⊆ E1 ∪ (E2 ∪ E3))
    (hE1 : μ.toOuterMeasure E1 ≤ ((2 * d + 2 : ℕ) : ℝ≥0∞) / q)
    (hE2 : μ.toOuterMeasure E2 ≤ ((2 * d + 2 : ℕ) : ℝ≥0∞) / q)
    (hE3 : μ.toOuterMeasure E3 ≤ (cache.length : ℝ≥0∞) * ((2 : ℝ≥0∞) / q)) :
    μ.toOuterMeasure E ≤ ((4 * d + 4 + 2 * cache.length : ℕ) : ℝ≥0∞) / q := by
  refine (μ.toOuterMeasure.mono hsub).trans
    ((MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _).trans ?_)
  refine (add_le_add hE1 ((MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _).trans
    (add_le_add hE2 hE3))).trans_eq ?_
  simp only [div_eq_mul_inv]
  push_cast
  ring

private theorem toOuterMeasure_badInsertion_beta_le {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    (ω : ZMod q) (t : Fin (d + 2) → ZMod q) (tP : (ZMod q)[X]) (cache : FSCacheWord)
    (p f h1 h2 : List Bool) (csF csH1 csH2 : List ℕ) :
    let aq := PlookupFSAlgQuery.beta p f h1 h2 csF csH1 csH2
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {r : ZMod q | BadInsertion tSrs d ω t tP cache aq r} ≤
      ((4 * d + 4 + 2 * cache.length : ℕ) : ℝ≥0∞) / q := by
  intro aq
  let μ := PMF.uniformOfFintype (ZMod q)
  dsimp only [BadInsertion]
  refine toOuterMeasure_badInsertion_round1_combine (d := d) cache
    (E1 := {r : ZMod q | hasBadF d ω t aq ∧ badDiffBG ω t aq ≠ 0 ∧
      (badDiffBG ω t aq).map (evalRingHom r) = 0})
    (E2 := {r : ZMod q | hasBadF d ω t aq ∧ match cache.lookup (.gamma p f h1 h2) with
      | some (_, rG) => (badDiffBG ω t aq).eval₂ (RingHom.id _) (C (rG : ZMod q)) ≠ 0 ∧
          plookupEvalLHS (fun i : Fin (d + 1) => (algPolyF aq).eval (ω ^ i.val)) t r
              (rG : ZMod q) =
            plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => (algPolyH1 aq).eval (ω ^ k.val))
              (fun k : Fin (d + 2) => (algPolyH2 aq).eval (ω ^ k.val))) r (rG : ZMod q)
      | none => False})
    (E3 := {r : ZMod q | ∃ e ∈ cache, badEntryBeta d ω tP cache aq p f h1 h2 r e})
    (fun _ hr => hr) ?_ ?_ ?_
  · refine toOuterMeasure_of_imp_guard μ (fun _ hr => hr.2) fun hne => by
      simpa [μ, ZMod.card, badDiffBG] using toOuterMeasure_diffBG_beta_zero_le hne
  · cases hlu : cache.lookup (.gamma p f h1 h2) with
    | none => simp
    | some pG =>
        refine toOuterMeasure_of_imp_guard μ (fun _ hr => hr.2) fun hne => by
          simpa [μ, ZMod.card, badDiffBG] using toOuterMeasure_diffBG_eval_gamma_le hne
  · exact toOuterMeasure_exists_list_le μ fun e _ =>
      toOuterMeasure_badEntryBeta_le d ω tP cache aq p f h1 h2 e

private theorem toOuterMeasure_badInsertion_gamma_le {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    (ω : ZMod q) (t : Fin (d + 2) → ZMod q) (tP : (ZMod q)[X]) (cache : FSCacheWord)
    (p f h1 h2 : List Bool) (csF csH1 csH2 : List ℕ) :
    let aq := PlookupFSAlgQuery.gamma p f h1 h2 csF csH1 csH2
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {r : ZMod q | BadInsertion tSrs d ω t tP cache aq r} ≤
      ((4 * d + 4 + 2 * cache.length : ℕ) : ℝ≥0∞) / q := by
  intro aq
  let μ := PMF.uniformOfFintype (ZMod q)
  dsimp only [BadInsertion]
  refine toOuterMeasure_badInsertion_round1_combine (d := d) cache
    (E1 := {r : ZMod q | hasBadF d ω t aq ∧ badDiffBG ω t aq ≠ 0 ∧
      (badDiffBG ω t aq).eval₂ (RingHom.id (ZMod q)[X]) (C r) = 0})
    (E2 := {r : ZMod q | hasBadF d ω t aq ∧ match cache.lookup (.beta p f h1 h2) with
      | some (_, rB) => (badDiffBG ω t aq).map (evalRingHom (rB : ZMod q)) ≠ 0 ∧
          plookupEvalLHS (fun i : Fin (d + 1) => (algPolyF aq).eval (ω ^ i.val)) t
              (rB : ZMod q) r =
            plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => (algPolyH1 aq).eval (ω ^ k.val))
              (fun k : Fin (d + 2) => (algPolyH2 aq).eval (ω ^ k.val))) (rB : ZMod q) r
      | none => False})
    (E3 := {r : ZMod q | ∃ e ∈ cache, badEntryGamma d ω tP cache aq p f h1 h2 r e})
    (fun _ hr => hr) ?_ ?_ ?_
  · refine toOuterMeasure_of_imp_guard μ (fun _ hr => hr.2) fun hne => by
      simpa [μ, ZMod.card, badDiffBG] using toOuterMeasure_diffBG_gamma_zero_le hne
  · cases hlu : cache.lookup (.beta p f h1 h2) with
    | none => simp
    | some pB =>
        refine toOuterMeasure_of_imp_guard μ (fun _ hr => hr.2) fun hne => by
          simpa [μ, ZMod.card, badDiffBG] using toOuterMeasure_diffBG_eval_beta_le hne
  · exact toOuterMeasure_exists_list_le μ fun e _ =>
      toOuterMeasure_badEntryGamma_le d ω tP cache aq p f h1 h2 e

private theorem toOuterMeasure_badInsertion_v_le {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    (ω : ZMod q) (t : Fin (d + 2) → ZMod q) (tP : (ZMod q)[X]) (cache : FSCacheWord)
    (p f h1 h2 z : List Bool) (csF csH1 csH2 csZ : List ℕ) :
    let aq := PlookupFSAlgQuery.v p f h1 h2 z csF csH1 csH2 csZ
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {r : ZMod q | BadInsertion tSrs d ω t tP cache aq r} ≤
      ((3 + 3 * cache.length : ℕ) : ℝ≥0∞) / q := by
  intro aq
  let μ := PMF.uniformOfFintype (ZMod q)
  let M := sliceBGPoly cache p f h1 h2 (fsAggModOf d ω tP aq)
  let E1 : Set (ZMod q) := {r | M ≠ 0 ∧ sliceV (C r) M = 0}
  let E2 : Set (ZMod q) := {r | ∃ e ∈ cache, badEntryV d ω tP cache aq p f h1 h2 z r e}
  have hE1 : μ.toOuterMeasure E1 ≤ (3 : ℝ≥0∞) / q :=
    toOuterMeasure_of_imp_guard μ (fun _ hr => hr) fun hM => by
      simpa [μ, ZMod.card] using toOuterMeasure_sliceV_poly_zero_le hM
  have hE2 : μ.toOuterMeasure E2 ≤ (cache.length : ℝ≥0∞) * ((3 : ℝ≥0∞) / q) :=
    toOuterMeasure_exists_list_le μ fun e _ =>
      toOuterMeasure_badEntryV_le d ω tP cache aq p f h1 h2 z e
  refine (μ.toOuterMeasure.mono (s₂ := E1 ∪ E2) fun _ hr => hr).trans
    ((MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _).trans ?_)
  refine (add_le_add hE1 hE2).trans_eq ?_
  simp only [div_eq_mul_inv]
  push_cast
  ring

private theorem toOuterMeasure_badInsertion_zeta_le {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    (ω : ZMod q) (t : Fin (d + 2) → ZMod q) {tP : (ZMod q)[X]} (htP : tP.natDegree ≤ tSrs)
    (cache : FSCacheWord) (p f h1 h2 z qc : List Bool) (csF csH1 csH2 csZ csQ : List ℕ) :
    let aq := PlookupFSAlgQuery.zeta p f h1 h2 z qc csF csH1 csH2 csZ csQ
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {r : ZMod q | BadInsertion tSrs d ω t tP cache aq r} ≤
      ((3 * tSrs + 1 : ℕ) : ℝ≥0∞) / q := by
  intro aq
  let μ := PMF.uniformOfFintype (ZMod q)
  let P := sliceVBGPoly cache p f h1 h2 z (fsAggSubOf d ω tP aq)
  dsimp only [BadInsertion]
  refine toOuterMeasure_of_imp_guard μ
    (P := algDegLE tSrs aq ∧ d + 1 ≤ tSrs ∧ modTensor (X ^ (d + 2) - 1) P ≠ 0)
    (Q := fun r => evalTensor r P = 0)
    (fun _ hr => ⟨⟨hr.1, hr.2.1, hr.2.2.1⟩, hr.2.2.2⟩) fun ⟨hdeg, hdle, hmod⟩ => ?_
  obtain ⟨hf, hh1, hh2, hz, hqP⟩ := natDegree_algPolys_le (q := q) hdeg
  have hqdeg : (algPolyQ (q := q) aq).natDegree + (d + 2) ≤ 3 * tSrs + 1 := by omega
  have hsubDeg : ∀ i a b, (fsAggSubOf d ω tP aq i a b).natDegree ≤ 3 * tSrs + 1 :=
    natDegree_aggSubTensor_le ω hdle hf htP hh1 hh2 hz hqdeg
  obtain ⟨_, _, hDegG⟩ := natDegree_slice_le hsubDeg
  have hDegBG : ∀ i a b,
      (sliceBGPoly cache p f h1 h2 (fsAggSubOf d ω tP aq) i a b).natDegree ≤ 3 * tSrs + 1 := by
    have hG : ∀ i a b,
        ((match (repCache q cache).lookup (PlookupFSQuery.gamma p f h1 h2) with
          | some γ => sliceG (C γ) (fsAggSubOf d ω tP aq)
          | none => fsAggSubOf d ω tP aq) i a b).natDegree ≤ 3 * tSrs + 1 := by
      cases (repCache q cache).lookup (PlookupFSQuery.gamma p f h1 h2) with
      | none => exact hsubDeg
      | some γ => exact hDegG γ
    obtain ⟨_, hB, _⟩ := natDegree_slice_le hG
    dsimp only [sliceBGPoly]
    cases (repCache q cache).lookup (PlookupFSQuery.beta p f h1 h2) with
    | none => exact hG
    | some β => exact hB β
  have hPdeg : ∀ i a b, (P i a b).natDegree ≤ 3 * tSrs + 1 := by
    dsimp only [P, sliceVBGPoly]
    obtain ⟨hV, _, _⟩ := natDegree_slice_le hDegBG
    cases (repCache q cache).lookup (PlookupFSQuery.v p f h1 h2 z) with
    | none => exact hDegBG
    | some v => exact hV v
  have hPne : P ≠ 0 := fun h0 => hmod (by rw [h0, modTensor_zero])
  simpa [ZMod.card] using toOuterMeasure_evalTensor_zero_le hPne hPdeg

private theorem toOuterMeasure_badInsertion_le {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    (ω : ZMod q) (t : Fin (d + 2) → ZMod q) {tP : (ZMod q)[X]}
    (htP : tP.natDegree ≤ tSrs) (cache : FSCacheWord) (aq : PlookupFSAlgQuery) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {r : ZMod q | BadInsertion tSrs d ω t tP cache aq r} ≤
      ((4 * d + 3 * tSrs + 5 + 3 * cache.length : ℕ) : ℝ≥0∞) / q := by
  cases aq with
  | beta p f h1 h2 csF csH1 csH2 =>
      refine (toOuterMeasure_badInsertion_beta_le ω t tP cache p f h1 h2 csF csH1 csH2).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _)
      omega
  | gamma p f h1 h2 csF csH1 csH2 =>
      refine (toOuterMeasure_badInsertion_gamma_le ω t tP cache p f h1 h2
        csF csH1 csH2).trans (ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _)
      omega
  | v p f h1 h2 z csF csH1 csH2 csZ =>
      refine (toOuterMeasure_badInsertion_v_le ω t tP cache p f h1 h2 z csF csH1 csH2 csZ).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _)
      omega
  | zeta p f h1 h2 z qc csF csH1 csH2 csZ csQ =>
      refine (toOuterMeasure_badInsertion_zeta_le ω t htP cache p f h1 h2 z qc
        csF csH1 csH2 csZ csQ).trans (ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _)
      omega

private theorem toOuterMeasure_fsUnifStep_bad_le (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs d : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc))
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    {tP : (ZMod (P.G₀.order desc))[X]} (htP : tP.natDegree ≤ tSrs)
    (arg : Unit × List Bool) (cache : FSCacheWord)
    (hgood : ¬ @BadCache (P.G₀.order desc) ⟨P.G₀.prime_order desc⟩ tSrs d ω t tP cache) :
    (fsUnifStep P desc powers arg.2 cache).toOuterMeasure
        {x | @BadCache (P.G₀.order desc) ⟨P.G₀.prime_order desc⟩ tSrs d ω t tP x.2} ≤
      ((4 * d + 3 * tSrs + 5 + 3 * cache.length : ℕ) : ℝ≥0∞) / (P.G₀.order desc) := by
  let q := P.G₀.order desc
  have : Fact q.Prime := ⟨P.G₀.prime_order desc⟩
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  have hdec : ∀ r : ℕ, fsCacheStep P desc powers arg.2 r cache =
      match decodePlookupFSAlgQuery arg.2 with
      | some aq =>
          if isValidAlgQueryWord P desc tSrs powers aq then
            match cache.lookup aq.toFSQuery with
            | some (_, r') => (encNat r', cache)
            | none => (encNat r, (aq.toFSQuery, aq, r) :: cache)
          else (encNat 0, cache)
      | none => (encNat 0, cache) :=
    fun r => fsCacheStep_eq_sound P desc tSrs powers hlen hp arg.2 r cache
  rw [fsUnifStep, PMF.toOuterMeasure_map_apply]
  cases hopt : decodePlookupFSAlgQuery arg.2 with
  | none =>
      have hempty : ((fun r : ZMod q => fsCacheStep P desc powers arg.2 r.val cache) ⁻¹'
          {x | BadCache tSrs d ω t tP x.2}) = ∅ := by
        ext r
        simp [hdec, hopt, hgood]
      rw [hempty]
      simp
  | some aq =>
      by_cases hv : isValidAlgQueryWord P desc tSrs powers aq = true
      · cases hlu : cache.lookup aq.toFSQuery with
        | some p' =>
            have hempty : ((fun r : ZMod q => fsCacheStep P desc powers arg.2 r.val cache) ⁻¹'
                {x | BadCache tSrs d ω t tP x.2}) = ∅ := by
              ext r
              simp [hdec, hopt, hv, hlu, hgood]
            rw [hempty]
            simp
        | none =>
            have heq : ((fun r : ZMod q => fsCacheStep P desc powers arg.2 r.val cache) ⁻¹'
                {x | BadCache tSrs d ω t tP x.2}) =
                {r : ZMod q | BadInsertion tSrs d ω t tP cache aq r} := by
              ext r
              simp [hdec, hopt, hv, hlu, BadCache, hgood]
            rw [heq]
            exact toOuterMeasure_badInsertion_le ω t htP cache aq
      · have hempty : ((fun r : ZMod q => fsCacheStep P desc powers arg.2 r.val cache) ⁻¹'
            {x | BadCache tSrs d ω t tP x.2}) = ∅ := by
          ext r
          simp [hdec, hopt, hv, hgood]
        rw [hempty]
        simp

private theorem length_le_of_mem_support_fsUnifStep (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc))
    (arg : Unit × List Bool) (cache : FSCacheWord) {x : List Bool × FSCacheWord}
    (hx : x ∈ (fsUnifStep P desc powers arg.2 cache).support) :
    x.2.length ≤ cache.length + 1 := by
  rcases x with ⟨a', c'⟩
  rcases mem_support_fsUnifStep P desc tSrs powers hlen hp arg.2 cache hx with ⟨rfl, _⟩ |
    ⟨_, _, _, _, _, rfl⟩
  · exact Nat.le_succ _
  · exact le_rfl

/-- **Unconditional until-bad bound** for a `K`-query algebraic prover running against
`fsUnifStep`: the probability that `BadCache` is triggered is at most
`K * (4 * d + 3 * tSrs + 3 * K + 5) / q`. -/
public theorem toOuterMeasure_runWith_fsUnifStep_bad_le (P : PairingGroupFamily)
    (desc : P.G₀.Desc) (tSrs d : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc))
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    {tP : (ZMod (P.G₀.order desc))[X]} (htP : tP.natDegree ≤ tSrs)
    (prog : FunctionOracleComp Unit PlookupFSAlgProof) {K : ℕ} (hK : prog.IsQueryBounded K) :
    (runWith (fun (_, b) s => fsUnifStep P desc powers b s) prog []).toOuterMeasure
        {x | @BadCache (P.G₀.order desc) ⟨P.G₀.prime_order desc⟩ tSrs d ω t tP x.2} ≤
      ((K * (4 * d + 3 * tSrs + 3 * K + 5) : ℕ) : ℝ≥0∞) / (P.G₀.order desc) := by
  let q := P.G₀.order desc
  have : Fact q.Prime := ⟨P.G₀.prime_order desc⟩
  let budget : FSCacheWord → ℝ≥0∞ :=
    fun c => ((4 * d + 3 * tSrs + 5 + 3 * c.length : ℕ) : ℝ≥0∞) / q
  have hbound := ProbOracleComp.toOuterMeasure_bad_le
    (handler := fun arg : Unit × List Bool => fun s => fsUnifStep P desc powers arg.2 s)
    (bad := BadCache tSrs d ω t tP)
    (fun _ => 1) budget ((3 : ℝ≥0∞) / q)
    (fun arg cache hgood => by
      simpa only [Nat.cast_one, one_mul, budget] using
        toOuterMeasure_fsUnifStep_bad_le P desc tSrs d powers hlen hp ω t htP arg cache hgood)
    (fun arg cache _ x hx _ => by
      have hlenx := length_le_of_mem_support_fsUnifStep P desc tSrs powers hlen hp arg cache hx
      have hle : 4 * d + 3 * tSrs + 5 + 3 * x.2.length ≤
          (4 * d + 3 * tSrs + 5 + 3 * cache.length) + 3 := by omega
      refine (ENNReal.div_le_div_right (Nat.cast_le.mpr hle) _).trans_eq ?_
      simp only [budget, div_eq_mul_inv]
      push_cast
      ring)
    hK hK (s := []) (fun h => h)
  refine hbound.trans_eq ?_
  simp only [budget, List.length_nil, mul_zero, add_zero, div_eq_mul_inv]
  push_cast
  ring

/-- Cache invariant asserting duplicate-free query keys and valid bounded algebraic query
representations with values `< q`. -/
@[expose] public def CacheRepsValid (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ)
    (powers : List (List Bool)) (c : FSCacheWord) : Prop :=
  (c.map Prod.fst).Nodup ∧
    ∀ k aq r, (k, (aq, r)) ∈ c →
      k = aq.toFSQuery ∧ isValidAlgQueryWord P desc tSrs powers aq = true ∧
        r < P.G₀.order desc

private theorem cacheRepsValid_fsUnifStep (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc)) (arg : Unit × List Bool)
    (c : FSCacheWord) (hc : CacheRepsValid P desc tSrs powers c)
    (a : List Bool) (c' : FSCacheWord) (hx : (a, c') ∈ (fsUnifStep P desc powers arg.2 c).support) :
    CacheRepsValid P desc tSrs powers c' := by
  rcases mem_support_fsUnifStep P desc tSrs powers hlen hp arg.2 c hx with ⟨rfl, _⟩ |
    ⟨aq, r, _, hv, hlu, rfl⟩
  · exact hc
  · refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hc.1⟩, fun k aq' r' hmem => ?_⟩
    · obtain ⟨⟨k', aq', r'⟩, h1, h2⟩ := List.mem_map.mp hmem
      dsimp only at h2
      subst h2
      have hsome : c.lookup aq.toFSQuery = some (aq', r') :=
        (List.lookup_eq_some_iff_mem hc.1).mpr h1
      rw [hlu] at hsome
      cases hsome
    · rcases List.mem_cons.mp hmem with h1 | h2
      · obtain ⟨rfl, hp2⟩ := Prod.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp2
        exact ⟨rfl, hv, ZMod.val_lt r⟩
      · exact hc.2 k aq' r' h2

/-- Support-wide preservation of `CacheRepsValid` across `runWith fsUnifStep`. -/
public theorem cacheRepsValid_runWith_fsUnifStep (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc))
    (prog : FunctionOracleComp Unit PlookupFSAlgProof) {algPrf : PlookupFSAlgProof}
    {c₄ : FSCacheWord}
    (hmem : (algPrf, c₄) ∈
      (runWith (fun (_, b) s => fsUnifStep P desc powers b s) prog []).support) :
    CacheRepsValid P desc tSrs powers c₄ :=
  runWith_invariant (fun (_, b) s => fsUnifStep P desc powers b s)
    (CacheRepsValid P desc tSrs powers)
    (fun arg c hc a c' hx => cacheRepsValid_fsUnifStep P desc tSrs powers hlen hp arg c hc a c' hx)
    prog [] ⟨List.nodup_nil, fun _ _ _ h => by cases h⟩ algPrf c₄ hmem

end SoundnessInROM

end Cslib.Crypto.Protocols.Plookup
