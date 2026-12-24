/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GPVIBE.MP12Concrete
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# Stateless `gpvIBE.keyGen` vs. Memoized `gpvIBEHandler` Analysis (`#13801` / `#1213`)

Compares the stateless `(gpvIBE T η H).keyGen` oracle (`IBE.lean`) against the memoized
`gpvIBEHandler` / `gpvIBEGame` security game (`IBESim.lean`). This module does NOT prove
IND-ID-CPA security of unrestricted `gpvIBEStatelessGame` (which is broken by repeated `Extract`
queries); instead it proves restricted positive equivalences, the reverse client-side
deduplication identity, and negative separations:

1. **Restricted positive equivalences**:
   * For any adversary querying `Extract(id)` at most once per identity `id`
     (`gpvExtractIndicator`), `gpvIBEStatelessGame` coincides identically with `gpvIBEGame`
     (`gpvIBEStatelessGame_eq_gpvIBEGame_of_distinctExtract`).
   * For `T.samplePre` pointwise deterministic on every syndrome, stateless and memoized games
     coincide identically for all adversaries (`gpvIBEStatelessGame_eq_of_deterministic`). Note
     that pointwise determinism `hdet` is incompatible with small pointwise `hpre` closeness for
     any non-point-mass `gpvCondPre` (forcing `ε_pre ≥ 1 - max_e Q e`), so it does not discharge
     `hpre` for discrete-Gaussian preimage distributions.
2. **Reverse client-side deduplication (NOT stateless IND-ID-CPA security)**:
   * The `noncomputable` client-side deduplication wrapper `gpvDedupExtractAdv` (stateful
     substitution `ProbOracleComp.simulateState gpvDedupHandler`, using `Classical`
     `Function.invFun`, with no `IsPPT` preservation lemma) preserves `QueryBounded q₁ q₂`
     (`gpvDedupExtractAdv_queryBounded`) and satisfies
     `gpvIBEStatelessGame T η (gpvDedupExtractAdv encID adv) bit = gpvIBEGame T η adv bit`
     (`gpvIBEStatelessGame_dedupExtractAdv_eq_gpvIBEGame`). This wrapper is lossless only with
     respect to memoized `gpvIBEGame` and represents the reverse reduction direction (stateless
     security implies memoized security):
     `gpvIBEStatelessGame_dedupExtractAdv_advantage_le_concreteError` and
     `gpvMPTrapdoorIdeal_stateless_dedupExtractAdv_advantage_le_concreteError` bound only
     client-deduplicated adversaries `gpvDedupExtractAdv encID adv`, NOT unrestricted adversaries
     in `gpvIBEStatelessGame`.
3. **Negative separations and repeated-`Extract` IND-ID-CPA break**:
   * An explicit `2`-query adversary `gpvRepeatExtractSepAdv` querying `Extract(0)` twice and
     returning `decide (e₁ = e₂)` separates `gpvIBEStatelessGameCore` from `gpvIBEGameCore`
     whenever some `kSampler u` has two distinct supported outputs
     (`gpvIBEStatelessGameCore_repeatSep_ne_memoized`), separates `gpvIBEStatelessGame` from
     `gpvIBEGame` whenever this happens for a single supported `T.trapGen` output
     (`gpvIBEStatelessGame_repeatSep_ne_memoized`), and does so on `gpvMPTrapdoorIdeal` in the
     decryptable `1 ≤ mbar` regime via a short `{-1, 0, 1}` kernel vector
     (`gpvMPTrapdoorIdeal_stateless_ne_memoized`).
   * An explicit `4`-query repeated-`Extract` lattice-difference attack
     (`gpvRepeatExtractAttackAdv`) on a zero-error correct `η = 1` trapdoor
     (`gpvRepeatExtractAttackTrapdoor`, `gpvRepeatExtractAttackTrapdoor_correct`) achieves
     IND-ID-CPA advantage at least `1 / 64` in `gpvIBEStatelessGame`
     (`advantage_gpvIBEStatelessGame_repeatExtractAttack_ge`) while `gpvDedupExtractAdv` drops its
     advantage to `0` (`advantage_gpvIBEStatelessGame_dedupExtractAdv_repeatExtractAttack_eq_zero`).

## Main definitions

* `Cslib.Crypto.GPVIBE.gpvIBEStatelessHandler`, `Cslib.Crypto.GPVIBE.gpvIBEStatelessGameCore`,
  `Cslib.Crypto.GPVIBE.gpvIBEStatelessGame`: stateless `keyGen` game matching `gpvIBE.keyGen`.
* `Cslib.Crypto.GPVIBE.gpvExtractIndicator`: per-identity extraction indicator query cost.
* `Cslib.Crypto.GPVIBE.gpvDedupHandler`, `Cslib.Crypto.GPVIBE.gpvDedupExtractComp`,
  `Cslib.Crypto.GPVIBE.gpvDedupEnc`, `Cslib.Crypto.GPVIBE.gpvDedupExtractAdv`: `noncomputable`
  client-side `Extract` deduplicator (lossless only relative to memoized `gpvIBEGame`).
* `Cslib.Crypto.GPVIBE.gpvRepeatExtractSepAdv`: explicit `2`-query stateless vs. memoized
  output-distribution separation adversary.
* `Cslib.Crypto.GPVIBE.gpvRepeatExtractAttackTrapdoor`,
  `Cslib.Crypto.GPVIBE.gpvRepeatExtractAttackAdv`: zero-error correct `η = 1` trapdoor and
  `4`-query repeated-`Extract` IND-ID-CPA attack adversary separating unrestricted
  `gpvIBEStatelessGame` from client-deduplicated / memoized security.

## Main results

* `Cslib.Crypto.GPVIBE.gpvIBEStatelessHandler_inl_eq_gpvIBE_keyGen`,
  `Cslib.Crypto.GPVIBE.gpvIBEStateless_runWith_eq_memoized`,
  `Cslib.Crypto.GPVIBE.gpvIBEStatelessGame_eq_gpvIBEGame_of_distinctExtract`: positive
  equivalence on distinct-identity queries.
* `Cslib.Crypto.GPVIBE.gpvIBEStatelessGameCore_eq_of_deterministic`,
  `Cslib.Crypto.GPVIBE.gpvIBEStatelessGame_eq_of_deterministic`: positive equivalence for
  pointwise-deterministic `kSampler` / `T.samplePre` (incompatible with small pointwise `hpre`
  for non-degenerate `gpvCondPre`).
* `Cslib.Crypto.GPVIBE.gpvDedupExtractAdv_queryBounded`,
  `Cslib.Crypto.GPVIBE.gpvIBEGame_gpvDedupExtractAdv_eq`,
  `Cslib.Crypto.GPVIBE.gpvIBEStatelessGame_dedupExtractAdv_eq_gpvIBEGame`: reverse client-side
  deduplication identity (`gpvIBEStatelessGame ... (gpvDedupExtractAdv ...) = gpvIBEGame`).
* `Cslib.Crypto.GPVIBE.gpvIBEStatelessGame_dedupExtractAdv_advantage_le_concreteError`,
  `Cslib.Crypto.GPVIBE.gpvMPTrapdoorIdeal_stateless_dedupExtractAdv_advantage_le_concreteError`:
  deduplicated-adversary-only bounds (NOT unrestricted stateless IND-ID-CPA security).
* `Cslib.Crypto.GPVIBE.gpvRepeatExtractSepAdv_queryBounded`,
  `Cslib.Crypto.GPVIBE.gpvIBEStatelessGameCore_repeatSep_ne_memoized`,
  `Cslib.Crypto.GPVIBE.gpvIBEStatelessGame_repeatSep_ne_memoized`,
  `Cslib.Crypto.GPVIBE.gpvMPTrapdoorIdeal_stateless_ne_memoized`: negative game-separation
  theorems.
* `Cslib.Crypto.GPVIBE.gpvRepeatExtractAttackTrapdoor_correct`,
  `Cslib.Crypto.GPVIBE.gpvRepeatExtractAttackAdv_queryBounded`,
  `Cslib.Crypto.GPVIBE.advantage_gpvIBEStatelessGame_repeatExtractAttack_ge`,
  `Cslib.Crypto.GPVIBE.advantage_gpvIBEStatelessGame_dedupExtractAdv_repeatExtractAttack_eq_zero`:
  negative repeated-`Extract` IND-ID-CPA break in `gpvIBEStatelessGame` collapsed to `0` by
  `gpvDedupExtractAdv`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008].
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev
open Cslib.Crypto.GPVSignature Cslib.Crypto.LWE.Trapdoor ProbabilityTheory
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### 1. Stateless `gpvIBE.keyGen` game and handler equivalence -/

section KeyGenReconciliation

/-- Stateless key-extraction handler mirroring `(gpvIBE T η H).keyGen`: every `.inl id`
extraction draws a fresh preimage from `kSampler u` while logging `id` in `kCache`. -/
@[expose] noncomputable def gpvIBEStatelessHandler {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID) PMF (GPVIBEOracleSpec n m w ID q)
  | .inl id => fun ⟨hCache, kCache⟩ =>
    (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
      (kSampler u).map fun e => (e, ⟨hCache', (id, e) :: kCache⟩)
  | .inr id => fun ⟨hCache, kCache⟩ =>
    (memoize (fun _ => hDist) id hCache).map fun (u, hCache') => (u, ⟨hCache', kCache⟩)

/-- Inner game loop matching `gpvIBEGameCore` with `gpvIBEStatelessHandler`. -/
@[expose] noncomputable def gpvIBEStatelessGameCore {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (η : ℕ) (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (hDist : PMF (Fin n → ZMod (2 ^ w))) (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (ProbOracleComp.runWith (gpvIBEStatelessHandler hDist kSampler) (adv.choose A) ⟨[], []⟩).bind
    fun (ch, st₁) => (memoize (fun _ => hDist) ch.idStar st₁.hCache).bind fun (uStar, hCache₁') =>
      (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then ch.m₁ else ch.m₀))).bind
        fun ct =>
          (ProbOracleComp.runWith (gpvIBEStatelessHandler hDist kSampler)
            (adv.guess ch.state ct) ⟨hCache₁', st₁.kCache⟩).map fun (b, st₂) =>
              if (st₂.kCache.lookup ch.idStar).isSome then false else b

/-- Real IND-ID-CPA game using stateless `(gpvIBE T η H).keyGen` extraction. -/
@[expose] noncomputable def gpvIBEStatelessGame {n m w : ℕ} {Trapdoor ID : Type} [DecidableEq ID]
    (T : GPVTrapdoor n m w Trapdoor) (η : ℕ) (adv : GPVIBEAdversary n m w ID) (bit : Bool) :
    Game :=
  (ProbComp.eval T.trapGen).bind fun (A, tr) =>
    gpvIBEStatelessGameCore η A (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
      (fun u => ProbComp.eval (T.samplePre tr u)) adv bit

/-- On fixed `tr`, whenever `st.hCache` is uncached at `id` or already caches `H id`,
`gpvIBEStatelessHandler (.inl id)` matches `(gpvIBE T η H).keyGen`. -/
theorem gpvIBEStatelessHandler_inl_eq_gpvIBE_keyGen {n m w η : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (H : ID → Fin n → ZMod (2 ^ w))
    (tr : Trapdoor) (id : ID) (st : GPVIBEState n m w ID)
    (hcache : ∀ u, st.hCache.lookup id = some u → u = H id) :
    (gpvIBEStatelessHandler (PMF.pure (H id)) (fun u => ProbComp.eval (T.samplePre tr u))
        (.inl id) st).map Prod.fst = ProbComp.eval ((gpvIBE T η H).keyGen tr id) := by
  rcases st with ⟨hCache, kCache⟩
  dsimp only [gpvIBEStatelessHandler, gpvIBE]
  cases hlk : hCache.lookup id with
  | none =>
    rw [memoize_of_none _ _ _ hlk]
    simp only [pmf_norm]
    exact PMF.map_id _
  | some u =>
    obtain rfl := hcache u hlk
    rw [memoize_of_some _ _ _ _ hlk]
    simp only [pmf_norm]
    exact PMF.map_id _

/-- Per-identity key-extraction indicator cost for distinct-query reasoning. -/
@[expose] def gpvExtractIndicator {ID : Type} [DecidableEq ID] (id : ID) :
    (ℕ ⊕ (ID ⊕ ID)) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun id' => if id' = id then 1 else 0) (fun _ => 0))

private theorem gpvIBEHandler_inl_kCache_none {n m w : ℕ} {ID : Type} [DecidableEq ID]
    {hDist : PMF (Fin n → ZMod (2 ^ w))} {kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)}
    {id : ID} {st st' : GPVIBEState n m w ID} {e : Fin m → ℤ} (hmiss : st.kCache.lookup id = none)
    (hm : (e, st') ∈ (gpvIBEHandler hDist kSampler (.inl id) st).support) :
    st'.kCache = (id, e) :: st.kCache := by
  rcases st with ⟨_, _⟩
  supp_cases hm [gpvIBEHandler, hmiss]
  rfl

private theorem gpvIBEHandler_inr_kCache {n m w : ℕ} {ID : Type} [DecidableEq ID]
    {hDist : PMF (Fin n → ZMod (2 ^ w))} {kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)}
    {id : ID} {st st' : GPVIBEState n m w ID} {u : Fin n → ZMod (2 ^ w)}
    (hm : (u, st') ∈ (gpvIBEHandler hDist kSampler (.inr id) st).support) :
    st'.kCache = st.kCache := by
  rcases st with ⟨_, _⟩
  supp_cases hm [gpvIBEHandler]
  rfl

/-- Any program querying `.inl id` at most once (and never for `id` in `st.kCache`) has identical
distribution under `gpvIBEStatelessHandler` and `gpvIBEHandler`. -/
theorem gpvIBEStateless_runWith_eq_memoized {n m w : ℕ} {ID α : Type} [DecidableEq ID]
    (hDist : PMF (Fin n → ZMod (2 ^ w))) (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α) (st : GPVIBEState n m w ID)
    (hfresh : ∀ id, OracleComp.IsCostBounded (gpvExtractIndicator id) prog
      (if (st.kCache.lookup id).isSome then 0 else 1)) :
    ProbOracleComp.runWith (gpvIBEStatelessHandler hDist kSampler) prog st =
      ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure a => simp [ProbOracleComp.runWith_pure]
  | sample_bind k cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
    exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r st fun id =>
      ((OracleComp.IsCostBounded.liftBind_iff.mp (hfresh id)).2 r).mono (Nat.sub_le _ _)
  | query_bind q cont ih =>
    rcases q with id' | id'
    · have hmiss : st.kCache.lookup id' = none := by
        have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hfresh id')).1
        simp only [gpvExtractIndicator, Sum.elim_inr, Sum.elim_inl, ↓reduceIte] at h1
        cases hk : st.kCache.lookup id'
        · rfl
        · simp [hk] at h1
      have hstep : gpvIBEStatelessHandler hDist kSampler (.inl id') st =
          gpvIBEHandler hDist kSampler (.inl id') st := by
        rcases st with ⟨_, _⟩
        simp only [gpvIBEStatelessHandler, gpvIBEHandler, hmiss]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨e, st'⟩ hm => ih e st' fun id => ?_
      have hc := (OracleComp.IsCostBounded.liftBind_iff.mp (hfresh id)).2 e
      rw [gpvIBEHandler_inl_kCache_none hmiss hm]
      by_cases hid : id' = id
      · subst hid
        simpa [gpvExtractIndicator, hmiss, List.lookup_cons_self] using hc
      · rw [List.lookup_cons, beq_false_of_ne (Ne.symm hid)]
        simpa [gpvExtractIndicator, hid] using hc
    · have hstep : gpvIBEStatelessHandler hDist kSampler (.inr id') st =
          gpvIBEHandler hDist kSampler (.inr id') st := by
        rcases st with ⟨_, _⟩
        rfl
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨u, st'⟩ hm => ih u st' fun id => ?_
      rw [gpvIBEHandler_inr_kCache hm]
      simpa [gpvExtractIndicator] using (OracleComp.IsCostBounded.liftBind_iff.mp (hfresh id)).2 u

/-- Exact equivalence `gpvIBEStatelessGame = gpvIBEGame` for pairwise distinct `.inl id` queries.
-/
theorem gpvIBEStatelessGame_eq_gpvIBEGame_of_distinctExtract
    {n m w η : ℕ} {Trapdoor ID : Type} [DecidableEq ID]
    (T : GPVTrapdoor n m w Trapdoor) (adv : GPVIBEAdversary n m w ID) (bit : Bool)
    (h1 : ∀ A id, OracleComp.IsCostBounded (gpvExtractIndicator id) (adv.choose A) 1)
    (h2 : ∀ A tr ch st₁,
      (ch, st₁) ∈ (ProbOracleComp.runWith (gpvIBEHandler
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (fun u => ProbComp.eval (T.samplePre tr u))) (adv.choose A) ⟨[], []⟩).support →
      ∀ ct id, OracleComp.IsCostBounded (gpvExtractIndicator id) (adv.guess ch.state ct)
        (if (st₁.kCache.lookup id).isSome then 0 else 1)) :
    gpvIBEStatelessGame T η adv bit = gpvIBEGame T η adv bit := by
  simp only [gpvIBEStatelessGame, gpvIBEStatelessGameCore, gpvIBEGame, gpvIBEGameCore]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨A, tr⟩ _ => ?_
  rw [gpvIBEStateless_runWith_eq_memoized _ _ (adv.choose A) ⟨[], []⟩ (fun id => h1 A id)]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, st₁⟩ hch =>
    PMF.bind_congr_on_support _ _ _ fun ⟨uStar, hCache₁'⟩ _ =>
      PMF.bind_congr_on_support _ _ _ fun ct _ => congrArg (PMF.map _)
        (gpvIBEStateless_runWith_eq_memoized _ _ (adv.guess ch.state ct) ⟨hCache₁', st₁.kCache⟩
          (fun id => h2 A tr ch st₁ hch ct id))

/-! ### 2. Deterministic-`samplePre` equivalence -/

private def gpvKCacheCompat {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (hDist : PMF (Fin n → ZMod (2 ^ w))) (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (st₁ st₂ : GPVIBEState n m w ID) : Prop :=
  st₁.hCache = st₂.hCache ∧ (∀ p ∈ st₂.hCache, p.2 ∈ hDist.support) ∧
    (∀ x, (st₁.kCache.lookup x).isSome = (st₂.kCache.lookup x).isSome) ∧
    (∀ x e, st₂.kCache.lookup x = some e →
      ∃ u ∈ hDist.support, st₂.hCache.lookup x = some u ∧ kSampler u = PMF.pure e)

private theorem runWith_bind_stateless_eq_memoized_of_det {n m w : ℕ} {ID α β : Type}
    [DecidableEq ID] (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (hdet : ∀ u ∈ hDist.support, ∃ e, kSampler u = PMF.pure e)
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α)
    (st₁ st₂ : GPVIBEState n m w ID) (hcompat : gpvKCacheCompat hDist kSampler st₁ st₂)
    (post₁ post₂ : α × GPVIBEState n m w ID → PMF β)
    (hpost : ∀ a s₁ s₂, gpvKCacheCompat hDist kSampler s₁ s₂ → post₁ (a, s₁) = post₂ (a, s₂)) :
    (ProbOracleComp.runWith (gpvIBEStatelessHandler hDist kSampler) prog st₁).bind post₁ =
      (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₂).bind post₂ := by
  induction prog using ProbOracleComp.induction generalizing st₁ st₂ with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    exact hpost a st₁ st₂ hcompat
  | sample_bind k cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.bind_bind,
      PMF.bind_bind]
    exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r st₁ st₂ hcompat
  | query_bind q cont ih =>
    rcases q with id | id
    · rcases hcompat with ⟨hh, hhc, hdom, hval⟩
      cases hlk : st₂.kCache.lookup id with
      | none =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          gpvIBEStatelessHandler, gpvIBEHandler, hlk, hh, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨u, hCache'⟩ hm => ?_
        obtain ⟨hlu, hpres, -⟩ := RandomOracle.mem_support_memoize_lookup _ id hm
        obtain ⟨hu, hhc'⟩ := RandomOracle.memoize_invariant _ (fun _ v => v ∈ hDist.support) id _
          hhc (fun _ hv => hv) _ hm
        obtain ⟨e₀, he₀⟩ := hdet u hu
        simp only [he₀, pmf_norm]
        refine ih e₀ ⟨hCache', (id, e₀) :: st₁.kCache⟩ ⟨hCache', (id, e₀) :: st₂.kCache⟩
          ⟨rfl, hhc', fun x => ?_, fun x e hx => ?_⟩
        · by_cases hx : x = id
          · subst hx
            simp [List.lookup_cons_self]
          · simp [List.lookup_cons, beq_false_of_ne hx, hdom x]
        · by_cases hxid : x = id
          · subst hxid
            simp only [List.lookup_cons_self, Option.some.injEq] at hx
            subst hx
            exact ⟨u, hu, hlu, he₀⟩
          · rw [List.lookup_cons, beq_false_of_ne hxid] at hx
            obtain ⟨u', hu', hlu', he'⟩ := hval x e hx
            exact ⟨u', hu', hpres x u' hlu', he'⟩
      | some e₀ =>
        obtain ⟨u, _, hlu, he₀⟩ := hval id e₀ hlk
        have hm₁ : memoize (fun _ => hDist) id st₁.hCache = PMF.pure (u, st₁.hCache) :=
          hh ▸ memoize_of_some _ _ _ _ hlu
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          gpvIBEStatelessHandler, gpvIBEHandler, hm₁, he₀, memoize_of_some _ _ _ _ hlu, hlk,
          pmf_norm]
        refine ih e₀ ⟨st₁.hCache, (id, e₀) :: st₁.kCache⟩ st₂ ⟨hh, hhc, fun x => ?_, hval⟩
        by_cases hx : x = id
        · subst hx
          simp [List.lookup_cons_self, hlk]
        · simp [List.lookup_cons, beq_false_of_ne hx, hdom x]
    · rcases hcompat with ⟨hh, hhc, hdom, hval⟩
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        gpvIBEStatelessHandler, gpvIBEHandler, hh, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨u, hCache'⟩ hm => ?_
      obtain ⟨-, hpres, -⟩ := RandomOracle.mem_support_memoize_lookup _ id hm
      obtain ⟨-, hhc'⟩ := RandomOracle.memoize_invariant _ (fun _ v => v ∈ hDist.support) id _
        hhc (fun _ hv => hv) _ hm
      exact ih u ⟨hCache', st₁.kCache⟩ ⟨hCache', st₂.kCache⟩ ⟨rfl, hhc', hdom, fun x e hx =>
        let ⟨u', hu', hlu', he'⟩ := hval x e hx
        ⟨u', hu', hpres x u' hlu', he'⟩⟩

/-- Exact equivalence `gpvIBEStatelessGameCore = gpvIBEGameCore` when `kSampler` is
deterministic on the support of `hDist`. -/
theorem gpvIBEStatelessGameCore_eq_of_deterministic {n m w η : ℕ} {ID : Type} [DecidableEq ID]
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (hdet : ∀ u ∈ hDist.support, ∃ e, kSampler u = PMF.pure e) (adv : GPVIBEAdversary n m w ID)
    (bit : Bool) :
    gpvIBEStatelessGameCore η A hDist kSampler adv bit =
      gpvIBEGameCore η A hDist kSampler adv bit := by
  dsimp only [gpvIBEStatelessGameCore, gpvIBEGameCore]
  refine runWith_bind_stateless_eq_memoized_of_det hDist kSampler hdet (adv.choose A)
    ⟨[], []⟩ ⟨[], []⟩ ⟨rfl, (fun _ h => by cases h), (fun _ => rfl), (fun _ _ h => by cases h)⟩
    _ _ fun ch s₁ s₂ ⟨hh, hhc, hdom, hval⟩ => ?_
  rw [hh]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨uStar, hCache₁'⟩ hm => ?_
  obtain ⟨-, hpres, -⟩ := RandomOracle.mem_support_memoize_lookup _ ch.idStar hm
  obtain ⟨-, hhc'⟩ := RandomOracle.memoize_invariant _ (fun _ v => v ∈ hDist.support) ch.idStar _
    hhc (fun _ hv => hv) _ hm
  refine PMF.bind_congr_on_support _ _ _ fun ct _ => ?_
  simp only [PMF.map, Function.comp_def]
  exact runWith_bind_stateless_eq_memoized_of_det hDist kSampler hdet (adv.guess ch.state ct)
    ⟨hCache₁', s₁.kCache⟩ ⟨hCache₁', s₂.kCache⟩
    ⟨rfl, hhc', hdom, fun x e hx =>
      let ⟨u', hu', hlu', he'⟩ := hval x e hx
      ⟨u', hu', hpres x u' hlu', he'⟩⟩
    _ _ fun b t₁ t₂ ⟨_, _, hdom', _⟩ => by simp only [hdom' ch.idStar]

/-- Exact equality `gpvIBEStatelessGame = gpvIBEGame` when `T.samplePre` is pointwise
deterministic on every supported `(A, tr)` and syndrome `u`. Caveat: pointwise determinism `hdet`
is incompatible with small pointwise `hpre` (`CloseTo (PMF.pure e) (gpvCondPre D A u) ε_pre` on
`{e}` forces `ε_pre ≥ 1 - gpvCondPre D A u e`), so this lemma does not combine with `hpre` for
non-degenerate discrete-Gaussian preimage laws (even under PRF-derandomized `samplePre` with the
PRF key stored inside `tr`). -/
theorem gpvIBEStatelessGame_eq_of_deterministic {n m w η : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (adv : GPVIBEAdversary n m w ID) (bit : Bool)
    (hdet : ∀ A tr, (A, tr) ∈ (ProbComp.eval T.trapGen).support →
      ∀ u, ∃ e, ProbComp.eval (T.samplePre tr u) = PMF.pure e) :
    gpvIBEStatelessGame T η adv bit = gpvIBEGame T η adv bit :=
  PMF.bind_congr_on_support _ _ _ fun ⟨A, tr⟩ htr =>
    gpvIBEStatelessGameCore_eq_of_deterministic A _ _ (fun u _ => hdet A tr htr u) adv bit

/-! ### 3. Client-side `Extract` deduplication wrapper (reverse reduction direction) -/

/-- Local client-side `Extract` cache handler: `.inl id` replies are memoized in the local cache
by `Cslib.memoize`, while `.inr id` (`H`) queries are forwarded unchanged. -/
@[expose] def gpvDedupHandler {n m w : ℕ} {ID : Type} [DecidableEq ID] :
    (q : ID ⊕ ID) → StateT (List (ID × (Fin m → ℤ)))
      (ProbOracleComp (GPVIBEOracleSpec n m w ID)) (GPVIBEOracleSpec n m w ID q)
  | .inl id => memoize (fun id =>
      (ProbOracleComp.query (spec := GPVIBEOracleSpec n m w ID) (.inl id) :
        ProbOracleComp (GPVIBEOracleSpec n m w ID) (Fin m → ℤ))) id
  | .inr id => StateT.lift (ProbOracleComp.query (spec := GPVIBEOracleSpec n m w ID) (.inr id))

/-- Local client-side deduplication transform: stateful substitution of `gpvDedupHandler` started
from the local `Extract` cache `cache`. -/
@[expose] def gpvDedupExtractComp {n m w : ℕ} {ID α : Type} [DecidableEq ID]
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α) (cache : List (ID × (Fin m → ℤ))) :
    ProbOracleComp (GPVIBEOracleSpec n m w ID) (α × List (ID × (Fin m → ℤ))) :=
  (ProbOracleComp.simulateState gpvDedupHandler prog).run cache

/-- `gpvDedupExtractComp` preserves every external-query cost budget (including
`IsQueryBounded`). -/
theorem isCostBounded_gpvDedupExtractComp {n m w : ℕ} {ID α : Type} [DecidableEq ID]
    (cost : ID ⊕ ID → ℕ) (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α)
    (cache : List (ID × (Fin m → ℤ))) {b : ℕ}
    (hb : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) prog b) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (gpvDedupExtractComp prog cache) b :=
  ProbOracleComp.IsCostBounded.run_interpret (fun
    | .inl id, s => by
      simp only [gpvDedupHandler, StateT.run]
      exact OracleComp.IsCostBounded.memoize _ id s
        (ProbOracleComp.isCostBounded_query cost (.inl id))
    | .inr id, s => (ProbOracleComp.isCostBounded_query cost (.inr id)).bind fun _ =>
        .pure _ 0) hb cache

private theorem isCostBounded_extractIndicator_gpvDedupExtractComp {n m w : ℕ} {ID α : Type}
    [DecidableEq ID] (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α)
    (cache : List (ID × (Fin m → ℤ))) (id : ID) :
    OracleComp.IsCostBounded (gpvExtractIndicator id) (gpvDedupExtractComp prog cache)
      (if (cache.lookup id).isSome then 0 else 1) := by
  induction prog using ProbOracleComp.induction generalizing cache with
  | pure a => exact .pure (a, cache) _
  | sample_bind k cont ih =>
    simp only [gpvDedupExtractComp, ProbOracleComp.simulateState_bind,
      ProbOracleComp.simulateState_sample, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    exact ((ProbOracleComp.isCostBounded_sample _ _).bind fun r => ih r cache).mono (by simp)
  | query_bind q cont ih =>
    simp only [gpvDedupExtractComp, ProbOracleComp.simulateState_bind,
      ProbOracleComp.simulateState_query, StateT.run_bind] at ih ⊢
    rcases q with id' | id'
    · cases hlk : cache.lookup id' with
      | some e =>
        rw [StateT.run, gpvDedupHandler, memoize_of_some _ _ _ _ hlk, pure_bind]
        exact ih e cache
      | none =>
        rw [StateT.run, gpvDedupHandler, memoize_of_none _ _ _ hlk]
        simp only [bind_assoc, pure_bind]
        refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun e => (ih e _).mono ?_⟩ <;>
          by_cases hid : id' = id
        · subst hid
          simp [gpvExtractIndicator, hlk]
        · simp [gpvExtractIndicator, hid]
        · subst hid
          simp [gpvExtractIndicator, hlk, List.lookup_cons_self]
        · rw [List.lookup_cons, beq_false_of_ne (Ne.symm hid)]
          simp [gpvExtractIndicator, hid]
    · simp only [gpvDedupHandler, StateT.run_lift, bind_assoc, pure_bind]
      refine ((ProbOracleComp.isCostBounded_query _ _).bind fun u => ih u cache).mono ?_
      simp

/-- Prefix-free encoding of the saved state and local `Extract` cache `(state, kCache)` across
the `choose`/`guess` boundary of `gpvDedupExtractAdv`. Layout: the delimited bit list `state`,
followed by the concatenated delimited codes of the cache entries `(id, e)` in list order, where
each entry is the delimited `encID id` followed by the framed binary integer list
`gpvEncodePre m e`. -/
abbrev gpvDedupEnc {m : ℕ} {ID : Type} (encID : ID ↪ List Bool) :
    (List Bool × List (ID × (Fin m → ℤ))) ↪ List Bool :=
  Cslib.Encoding.encProd Cslib.Encoding.encBits
    (Cslib.Encoding.encList (Cslib.Encoding.encProd encID ⟨gpvEncodePre m, fun _ _ h =>
      List.ofFn_injective ((Cslib.Encoding.encList Turing.MultiTapeTM.encIntBin).injective h)⟩))

/-- `noncomputable` client-side `Extract` deduplication wrapper (via `Classical`
`Function.invFun`, with no `IsPPT` preservation lemma). Lossless only with respect to memoized
`gpvIBEGame`: wrapping `adv` strips repeated fresh `samplePre` draws in `gpvIBEStatelessGame` and
can drop IND-ID-CPA advantage from non-trivial to `0`
(`advantage_gpvIBEStatelessGame_repeatExtractAttack_ge`,
`advantage_gpvIBEStatelessGame_dedupExtractAdv_repeatExtractAttack_eq_zero`). -/
@[expose] noncomputable def gpvDedupExtractAdv {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (encID : ID ↪ List Bool) (adv : GPVIBEAdversary n m w ID) : GPVIBEAdversary n m w ID where
  choose A := do
    let (ch, cache₁) ← gpvDedupExtractComp (adv.choose A) []
    return ⟨ch.idStar, ch.m₀, ch.m₁, gpvDedupEnc encID (ch.state, cache₁)⟩
  guess st ct :=
    let dec : List Bool × List (ID × (Fin m → ℤ)) :=
      open Classical in Function.invFun (gpvDedupEnc encID) st
    Prod.fst <$> gpvDedupExtractComp (adv.guess dec.1 ct) dec.2

/-- Exact `QueryBounded` preservation for `gpvDedupExtractAdv`. -/
theorem gpvDedupExtractAdv_queryBounded {n m w q₁ q₂ : ℕ} {ID : Type} [DecidableEq ID]
    (encID : ID ↪ List Bool) {adv : GPVIBEAdversary n m w ID} (hq : adv.QueryBounded q₁ q₂) :
    (gpvDedupExtractAdv encID adv).QueryBounded q₁ q₂ :=
  ⟨fun A => ((isCostBounded_gpvDedupExtractComp _ (adv.choose A) [] (hq.1 A)).bind fun _ =>
      .pure _ 0).mono (by simp),
    fun _ ct => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isCostBounded_gpvDedupExtractComp _ _ _ (hq.2 _ ct))⟩

private theorem gpvIBEHandler_preserves_kCache_in_hCache {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (hDist : PMF (Fin n → ZMod (2 ^ w))) (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (q : ID ⊕ ID) (st : GPVIBEState n m w ID)
    (hinv : ∀ p ∈ st.kCache, (st.hCache.lookup p.1).isSome)
    {v : GPVIBEOracleSpec n m w ID q} {st' : GPVIBEState n m w ID}
    (hm : (v, st') ∈ (gpvIBEHandler hDist kSampler q st).support) :
    ∀ p ∈ st'.kCache, (st'.hCache.lookup p.1).isSome := by
  rcases st with ⟨hCache, kCache⟩
  have lift_pres {hc hc' : List (ID × (Fin n → ZMod (2 ^ w)))}
      (hpr : ∀ x v, hc.lookup x = some v → hc'.lookup x = some v)
      {x} (hx : (hc.lookup x).isSome) : (hc'.lookup x).isSome :=
    let ⟨ux, hux⟩ := Option.isSome_iff_exists.mp hx
    by simp [hpr x ux hux]
  rcases q with id | id
  · obtain ⟨⟨u, hCache'⟩, hm0, hm1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
    obtain ⟨hlu, hpres, -⟩ := RandomOracle.mem_support_memoize_lookup (fun _ => hDist) id hm0
    cases hlk : kCache.lookup id with
    | none =>
      simp only [hlk, PMF.mem_support_map_iff] at hm1
      obtain ⟨e, -, ⟨⟩⟩ := hm1
      exact fun p hp' => (List.mem_cons.mp hp').elim (fun h => by
        subst h
        simp [hlu]) fun hx => lift_pres hpres (hinv _ hx)
    | some e₀ =>
      simp only [hlk, PMF.mem_support_pure_iff] at hm1
      cases hm1
      exact fun p hp' => lift_pres hpres (hinv p hp')
  · obtain ⟨⟨u, hCache'⟩, hm0, ⟨⟩⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    obtain ⟨_, hpres, -⟩ := RandomOracle.mem_support_memoize_lookup (fun _ => hDist) id hm0
    exact fun p hp' => lift_pres hpres (hinv p hp')

private theorem runWith_gpvDedupExtractComp_eq {n m w : ℕ} {ID α : Type} [DecidableEq ID]
    (hDist : PMF (Fin n → ZMod (2 ^ w))) (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α) (st : GPVIBEState n m w ID)
    (hinv : ∀ p ∈ st.kCache, (st.hCache.lookup p.1).isSome) :
    ProbOracleComp.runWith (gpvIBEHandler hDist kSampler)
        (gpvDedupExtractComp prog st.kCache) st =
      (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st).map
        fun (a, st') => ((a, st'.kCache), st') := by
  rw [gpvDedupExtractComp, ProbOracleComp.runWith_simulateState]
  refine (congrArg (PMF.map _) (ProbOracleComp.runWith_map_state_of_invariant
    (gpvIBEHandler hDist kSampler) _
    (fun st => (st.kCache, st)) (fun st => ∀ p ∈ st.kCache, (st.hCache.lookup p.1).isSome)
    (fun q s hs _ _ hm => gpvIBEHandler_preserves_kCache_in_hCache hDist kSampler q s hs hm)
    (fun q s hs => ?_) prog st hinv).symm).trans (PMF.map_comp _ _ _)
  rcases q with id | id
  · cases hlk : s.kCache.lookup id with
    | some e =>
      obtain ⟨u, hlu⟩ :=
        Option.isSome_iff_exists.mp (hs (id, e) (List.mem_of_lookup_eq_some hlk))
      rcases s with ⟨_, _⟩
      simp only [gpvDedupHandler, StateT.run, memoize_of_some _ _ _ _ hlk,
        ProbOracleComp.runWith_pure, gpvIBEHandler, memoize_of_some _ _ _ _ hlu, hlk, pmf_norm]
    | none =>
      simp only [gpvDedupHandler, StateT.run, memoize_of_none _ _ _ hlk,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨e, s'⟩ hm => ?_
      rw [gpvIBEHandler_inl_kCache_none hlk hm]
  · simp only [gpvDedupHandler, StateT.run, StateT.lift, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨u, s'⟩ hm => ?_
    rw [gpvIBEHandler_inr_kCache hm]

/-- Exact memoized-game preservation
`gpvIBEGame T η (gpvDedupExtractAdv encID adv) bit = gpvIBEGame T η adv bit`. -/
theorem gpvIBEGame_gpvDedupExtractAdv_eq {n m w η : ℕ} {Trapdoor ID : Type} [DecidableEq ID]
    (T : GPVTrapdoor n m w Trapdoor) (encID : ID ↪ List Bool)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) :
    gpvIBEGame T η (gpvDedupExtractAdv encID adv) bit = gpvIBEGame T η adv bit := by
  simp only [gpvIBEGame, gpvIBEGameCore, gpvDedupExtractAdv]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨A, tr⟩ _ => ?_
  have h1 := runWith_gpvDedupExtractComp_eq (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
    (fun u => ProbComp.eval (T.samplePre tr u)) (adv.choose A) (⟨[], []⟩ : GPVIBEState n m w ID)
    (fun _ h => by cases h)
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, h1, pmf_norm,
    Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, st₁⟩ hch => ?_
  have hinv0 := ProbOracleComp.runWith_invariant _
    (fun st => ∀ p ∈ st.kCache, (st.hCache.lookup p.1).isSome)
    (fun q s hs a s' hm => gpvIBEHandler_preserves_kCache_in_hCache _ _ q s hs hm)
    (adv.choose A) ⟨[], []⟩ (fun _ h => by cases h) ch st₁ hch
  refine PMF.bind_congr_on_support _ _ _ fun ⟨uStar, hCache₁'⟩ hm => ?_
  obtain ⟨_, hpres, -⟩ := RandomOracle.mem_support_memoize_lookup _ ch.idStar hm
  have hinv₁ : ∀ p ∈ st₁.kCache, (hCache₁'.lookup p.1).isSome := fun p hp =>
    let ⟨ux, hux⟩ := Option.isSome_iff_exists.mp (hinv0 p hp)
    by simp [hpres p.1 ux hux]
  refine PMF.bind_congr_on_support _ _ _ fun ct _ => ?_
  have hdec : (open Classical in Function.invFun (gpvDedupEnc encID (m := m))
      (gpvDedupEnc encID (ch.state, st₁.kCache))) = (ch.state, st₁.kCache) :=
    Function.leftInverse_invFun (gpvDedupEnc encID).injective _
  simp only [ProbOracleComp.runWith_map, PMF.map_comp, hdec, Function.comp_def]
  rw [runWith_gpvDedupExtractComp_eq _ _ (adv.guess ch.state ct) ⟨hCache₁', st₁.kCache⟩ hinv₁,
    PMF.map_comp]
  rfl

/-- Reverse-direction deduplication identity
`gpvIBEStatelessGame T η (gpvDedupExtractAdv encID adv) = gpvIBEGame T η adv`: lossless only with
respect to memoized `gpvIBEGame` (shows stateless security implies memoized security, NOT that
memoized security implies unrestricted stateless security). -/
theorem gpvIBEStatelessGame_dedupExtractAdv_eq_gpvIBEGame {n m w η : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (encID : ID ↪ List Bool)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) :
    gpvIBEStatelessGame T η (gpvDedupExtractAdv encID adv) bit = gpvIBEGame T η adv bit := by
  refine (gpvIBEStatelessGame_eq_gpvIBEGame_of_distinctExtract T (gpvDedupExtractAdv encID adv) bit
    (fun A id => by
      simpa only [gpvDedupExtractAdv] using
        ((isCostBounded_extractIndicator_gpvDedupExtractComp (adv.choose A) [] id).bind fun _ =>
          .pure _ 0).mono (by simp))
    (fun A tr ch st₁ hmem ct id => ?_)).trans (gpvIBEGame_gpvDedupExtractAdv_eq T encID adv bit)
  dsimp only [gpvDedupExtractAdv] at hmem ⊢
  have h1 := runWith_gpvDedupExtractComp_eq (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
    (fun u => ProbComp.eval (T.samplePre tr u)) (adv.choose A) (⟨[], []⟩ : GPVIBEState n m w ID)
    (fun _ h => by cases h)
  rw [ProbOracleComp.runWith_bind, h1] at hmem
  supp_cases hmem [ProbOracleComp.runWith_pure]
  rw [Function.leftInverse_invFun (gpvDedupEnc encID).injective _]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isCostBounded_extractIndicator_gpvDedupExtractComp (adv.guess _ ct) _ id)

/-- NOT IND-ID-CPA security of `gpvIBEStatelessGame` against unrestricted adversaries: this
deduplicated-adversary-only corollary bounds only client-deduplicated adversaries
`gpvDedupExtractAdv encID adv` (the reverse reduction direction, lossless only with respect to
memoized `gpvIBEGame`), whereas unrestricted `gpvIBEStatelessGame` is broken by repeated
`Extract` queries (`advantage_gpvIBEStatelessGame_repeatExtractAttack_ge`). -/
theorem gpvIBEStatelessGame_dedupExtractAdv_advantage_le_concreteError
    {n m w η q₁ q₂ : ℕ} {Trapdoor ID : Type} [DecidableEq ID]
    (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ)) (encID : ID ↪ List Bool)
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q₁ q₂)
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    Game.advantage
        (gpvIBEStatelessGame T η (gpvDedupExtractAdv encID adv) false)
        (gpvIBEStatelessGame T η (gpvDedupExtractAdv encID adv) true) ≤
      gpvIBEConcreteError q₁ q₂ ε_keyGen ε_pre ε_syn (gpvIBELWEProb η q₁ D adv) := by
  rw [gpvIBEStatelessGame_dedupExtractAdv_eq_gpvIBEGame,
    gpvIBEStatelessGame_dedupExtractAdv_eq_gpvIBEGame]
  exact gpvIBE_advantage_le_concreteError T D adv hq hkey hpre hsyn

/-- NOT IND-ID-CPA security of `gpvIBEStatelessGame` on `gpvMPTrapdoorIdeal` against unrestricted
adversaries: this deduplicated-adversary-only corollary pairs
`gpvMPTrapdoorIdeal_advantage_le_concreteError` with `gpvDedupExtractAdv`, bounding only
client-deduplicated adversaries (lossless only relative to memoized `gpvIBEGame`), whereas
unrestricted `gpvIBEStatelessGame` is broken by repeated `Extract` queries
(`advantage_gpvIBEStatelessGame_repeatExtractAttack_ge`). -/
theorem gpvMPTrapdoorIdeal_stateless_dedupExtractAdv_advantage_le_concreteError
    {n mbar w η_R bound N η q₁ q₂ : ℕ} (hN : 0 < N) (s : ℝ) (hs : 0 < s) (hηR : 1 ≤ η_R)
    (hbound : max 1 (n * w * η_R) ≤ bound)
    (htail : s * Real.sqrt (mbar + n * w : ℕ) ≤ (bound : ℝ))
    {ε ε_even : ℝ} (hε0 : 0 < ε) (hε2 : (1 + ε) ^ (mbar + n * w) < 2)
    (hεe0 : 0 < ε_even) (hεe1 : ε_even < 1)
    (hsη : Real.sqrt 5 * Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s)
    (hη2 : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε_even ≤ s)
    {ID : Type} [DecidableEq ID] (encID : ID ↪ List Bool)
    (adv : GPVIBEAdversary n (mbar + n * w) w ID) (hq : adv.QueryBounded q₁ q₂) :
    Game.advantage
        (gpvIBEStatelessGame (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs) η
          (gpvDedupExtractAdv encID adv) false)
        (gpvIBEStatelessGame (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs) η
          (gpvDedupExtractAdv encID adv) true) ≤
      gpvIBEConcreteError q₁ q₂ (lhlBound n mbar w) (gpvMPPreimageError n mbar w bound N ε)
        (gpvMPSyndromeError n mbar w ε_even)
        (gpvIBELWEProb η q₁ (gpvIntGaussian (mbar + n * w) s hs) adv) := by
  rw [gpvIBEStatelessGame_dedupExtractAdv_eq_gpvIBEGame,
    gpvIBEStatelessGame_dedupExtractAdv_eq_gpvIBEGame]
  exact gpvMPTrapdoorIdeal_advantage_le_concreteError hN s hs hηR hbound htail hε0 hε2 hεe0 hεe1
    hsη hη2 adv hq

/-! ### 4. Negative separation on repeated `Extract` queries -/

/-- Explicit 2-query adversary `gpvRepeatExtractSepAdv` querying `Extract(0)` twice and returning
`decide (e₁ = e₂)`. -/
@[expose] def gpvRepeatExtractSepAdv {n m w : ℕ} : GPVIBEAdversary n m w (Fin 2) where
  choose _ := do
    let e₁ ← ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (Fin 2)) (.inl 0)
    let e₂ ← ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (Fin 2)) (.inl 0)
    return ⟨1, false, true, [decide (e₁ = e₂)]⟩
  guess st _ := return match st with | b :: _ => b | [] => true

/-- `gpvRepeatExtractSepAdv` uses `2` queries in Phase 1 and `0` in Phase 2. -/
theorem gpvRepeatExtractSepAdv_queryBounded {n m w : ℕ} :
    (gpvRepeatExtractSepAdv (n := n) (m := m) (w := w)).QueryBounded 2 0 :=
  ⟨fun _ => (ProbOracleComp.isCostBounded_query _ (Sum.inl (0 : Fin 2))).bind fun _ =>
    (ProbOracleComp.isCostBounded_query _ (Sum.inl (0 : Fin 2))).bind fun _ => .pure _ 0,
    fun _ _ => .pure _ 0⟩

private theorem gpvIBEGameCore_repeatSep_eq_pure {n m w η : ℕ}
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (bit : Bool) :
    gpvIBEGameCore η A hDist kSampler gpvRepeatExtractSepAdv bit = PMF.pure true := by
  simp only [gpvIBEGameCore, gpvRepeatExtractSepAdv, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, gpvIBEHandler, memoize,
    List.lookup_nil, List.lookup_cons_self, pmf_norm, List.lookup_cons,
    show ((1 : Fin 2) == 0) = false from rfl, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, decide_true, PMF.bind_const]

/-- Under memoized `gpvIBEGameCore`, `gpvRepeatExtractSepAdv` outputs `true` w.p. `1`; under
stateless `gpvIBEStatelessGameCore`, probability is `< 1` whenever some `kSampler u` has 2
distinct outputs. -/
theorem gpvIBEStatelessGameCore_repeatSep_ne_memoized {n m w η : ℕ}
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (bit : Bool)
    (hsep : ∃ u ∈ hDist.support, ∃ e₁ ∈ (kSampler u).support,
      ∃ e₂ ∈ (kSampler u).support, e₁ ≠ e₂) :
    gpvIBEGameCore η A hDist kSampler gpvRepeatExtractSepAdv bit = PMF.pure true ∧
      gpvIBEStatelessGameCore η A hDist kSampler gpvRepeatExtractSepAdv bit true < 1 ∧
      gpvIBEStatelessGameCore η A hDist kSampler gpvRepeatExtractSepAdv bit ≠
        gpvIBEGameCore η A hDist kSampler gpvRepeatExtractSepAdv bit := by
  have hmem := gpvIBEGameCore_repeatSep_eq_pure (η := η) A hDist kSampler bit
  have hstat : gpvIBEStatelessGameCore η A hDist kSampler gpvRepeatExtractSepAdv bit true < 1 := by
    obtain ⟨u, hu, e₁, he₁, e₂, he₂, hne⟩ := hsep
    obtain ⟨uStar, huStar⟩ := hDist.support_nonempty
    let st₁ : GPVIBEState n m w (Fin 2) := ⟨[(0, u)], [(0, e₂), (0, e₁)]⟩
    have hc1 : (⟨1, false, true, [false]⟩, st₁) ∈ (ProbOracleComp.runWith
        (gpvIBEStatelessHandler hDist kSampler)
        (gpvRepeatExtractSepAdv.choose A) ⟨[], []⟩).support := by
      simp only [gpvRepeatExtractSepAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, gpvIBEStatelessHandler, memoize, List.lookup_nil,
        List.lookup_cons_self, pmf_norm]
      simp only [supp_norm, st₁]
      exact ⟨u, hu, e₁, he₁, e₂, he₂, by simp [decide_eq_false hne]⟩
    obtain ⟨ct, hct⟩ := (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩
      (if bit then true else false))).support_nonempty
    have hf : false ∈
        (gpvIBEStatelessGameCore η A hDist kSampler gpvRepeatExtractSepAdv bit).support := by
      simp only [gpvIBEStatelessGameCore, supp_norm, Cslib.RandomOracle.mem_support_memoize_iff]
      refine ⟨(⟨1, false, true, [false]⟩, st₁), hc1, (uStar, (1, uStar) :: st₁.hCache),
        Or.inr ⟨by simp [st₁, List.lookup_cons], huStar, rfl⟩,
        ct, hct, (false, ⟨(1, uStar) :: st₁.hCache, st₁.kCache⟩),
        by simp [gpvRepeatExtractSepAdv], by simp [st₁, List.lookup_cons]⟩
    have h1 := (gpvIBEStatelessGameCore η A hDist kSampler gpvRepeatExtractSepAdv bit).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h1
    ennreal_to_real at h1
    have hf_pos := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hf) (PMF.apply_ne_top _ _)
    rw [← ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith only [h1, hf_pos]
  exact ⟨hmem, hstat, fun heq => by
    rw [heq, hmem] at hstat
    simp only [PMF.pure_apply, ↓reduceIte] at hstat
    exact lt_irrefl 1 hstat⟩

/-- Game-level 2-query separation `gpvIBEStatelessGame ≠ gpvIBEGame` on any `GPVTrapdoor T`
such that, for some supported `T.trapGen` output, `T.samplePre` admits two distinct supported
preimages on some syndrome `u`. -/
theorem gpvIBEStatelessGame_repeatSep_ne_memoized {n m w η : ℕ} {Trapdoor : Type}
    (T : GPVTrapdoor n m w Trapdoor) (bit : Bool)
    (hsep : ∃ keys ∈ (ProbComp.eval T.trapGen).support, ∃ u,
      ∃ e₁ ∈ (ProbComp.eval (T.samplePre keys.2 u)).support,
      ∃ e₂ ∈ (ProbComp.eval (T.samplePre keys.2 u)).support, e₁ ≠ e₂) :
    gpvIBEStatelessGame T η gpvRepeatExtractSepAdv bit ≠
      gpvIBEGame T η gpvRepeatExtractSepAdv bit := by
  have hreal : gpvIBEGame T η gpvRepeatExtractSepAdv bit = PMF.pure true :=
    (PMF.bind_congr_on_support _ _ _ fun ⟨A, _⟩ _ =>
      gpvIBEGameCore_repeatSep_eq_pure A _ _ bit).trans (PMF.bind_const _ _)
  obtain ⟨⟨A₀, tr₀⟩, htr₀, u, e₁, he₁, e₂, he₂, hne⟩ := hsep
  have hstat := (gpvIBEStatelessGameCore_repeatSep_ne_memoized (η := η) A₀ _
    (fun u => ProbComp.eval (T.samplePre tr₀ u)) bit
    ⟨u, PMF.mem_support_uniformOfFintype u, e₁, he₁, e₂, he₂, hne⟩).2.1
  have hfalse : false ∈ (gpvIBEStatelessGameCore η A₀ (PMF.uniformOfFintype _)
      (fun u => ProbComp.eval (T.samplePre tr₀ u)) gpvRepeatExtractSepAdv bit).support := by
    by_contra hf
    have h0 : gpvIBEStatelessGameCore η A₀ (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (fun u => ProbComp.eval (T.samplePre tr₀ u)) gpvRepeatExtractSepAdv bit false = 0 :=
      not_not.mp ((PMF.mem_support_iff _ _).not.mp hf)
    have h1 := (gpvIBEStatelessGameCore η A₀ (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
      (fun u => ProbComp.eval (T.samplePre tr₀ u)) gpvRepeatExtractSepAdv bit).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, h0, add_zero] at h1
    exact lt_irrefl 1 (h1 ▸ hstat)
  intro heq
  have hs : false ∈ (gpvIBEStatelessGame T η gpvRepeatExtractSepAdv bit).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨(A₀, tr₀), htr₀, hfalse⟩
  rw [heq, hreal] at hs
  simp at hs

/-- Concrete 2-query separation `gpvIBEStatelessGame ≠ gpvIBEGame` on `gpvMPTrapdoorIdeal`
whenever `1 ≤ mbar` and the total preimage error `gpvMPPreimageError` (combining quantization,
off-center Gaussian tail, and `SampleD` smoothing bounds) is strictly below
`1 - 1 / (1 + e^{-π (mbar + n * w) / s²})`. Because the witness uses a short `{-1, 0, 1}` kernel
vector via pigeonhole rather than `2 ^ w · e₀`, this separation is jointly satisfiable with
`gpvMPTrapdoorIdeal_correct` at `η ≥ 1`. -/
theorem gpvMPTrapdoorIdeal_stateless_ne_memoized {n mbar w η_R bound N η : ℕ}
    (hN : 0 < N) (hmbar : 1 ≤ mbar) (s : ℝ) (hs : 0 < s)
    (hbound : max 1 (n * w * η_R) ≤ bound)
    (htail : s * Real.sqrt (mbar + n * w : ℕ) ≤ (bound : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : (1 + ε) ^ (mbar + n * w) < 2)
    (hsη : Real.sqrt 5 * Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s)
    (herr : (gpvMPPreimageError n mbar w bound N ε : ℝ) <
      1 - 1 / (1 + Real.exp (-Real.pi * (mbar + n * w : ℝ) / s ^ 2))) (bit : Bool) :
    gpvIBEStatelessGame (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs) η
        gpvRepeatExtractSepAdv bit ≠
      gpvIBEGame (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs) η
        gpvRepeatExtractSepAdv bit := by
  obtain ⟨⟨A, tr⟩, hkeys⟩ :=
    (ProbComp.eval (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).trapGen).support_nonempty
  refine gpvIBEStatelessGame_repeatSep_ne_memoized _ bit ⟨(A, tr), hkeys, 0, ?_⟩
  let P := ProbComp.eval ((gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).samplePre tr 0)
  have hz : castVector w (0 : Fin (mbar + n * w) → ℤ) ᵥ* A = 0 :=
    (congrArg (· ᵥ* A) (funext fun _ => Int.cast_zero)).trans (_root_.Matrix.zero_vecMul A)
  have hclose := gpvMPTrapdoorIdeal_hpre hN s hs hbound htail hε0 hε2 hsη (A, tr) hkeys 0
  rw [gpvCondPre_gpvIntGaussian_eq_cosetGaussian A s hs (t := 0) hz] at hclose
  obtain ⟨b₁, b₂, hbne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun b : Fin (mbar + n * w) → Bool => castVector w (fun i => if b i then (1 : ℤ) else 0) ᵥ* A)
      <| by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
      mul_comm w n]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  let x₀ : Fin (mbar + n * w) → ℤ := fun i => (if b₁ i then (1 : ℤ) else 0) - if b₂ i then 1 else 0
  have hx₀_lat : gpvIntToEuclid x₀ ∈ gpvKernelLattice A := (mem_gpvKernelLattice_iff A _).mpr
    ⟨x₀, by
      rw [show castVector w x₀ = _ - _ from funext fun _ => Int.cast_sub _ _,
        _root_.Matrix.sub_vecMul, sub_eq_zero]
      exact hfeq, rfl⟩
  have hx₀_ne : (0 : gpvKernelLattice A) ≠ ⟨gpvIntToEuclid x₀, hx₀_lat⟩ := fun h => by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hbne
    have hxi : ((x₀ i₀ : ℤ) : ℝ) = 0 := by
      simpa [gpvIntToEuclid] using (congrArg (fun z : gpvKernelLattice A => z.val i₀) h).symm
    cases hb1 : b₁ i₀ <;> cases hb2 : b₂ i₀ <;> simp [x₀, hb1, hb2] at hi₀ hxi
  have hnw : ‖gpvIntToEuclid x₀‖ ^ 2 ≤ (mbar + n * w : ℝ) := by
    simp only [EuclideanSpace.norm_sq_eq, gpvIntToEuclid, Real.norm_eq_abs, sq_abs]
    exact (Finset.sum_le_sum fun i _ => show ((x₀ i : ℤ) : ℝ) ^ 2 ≤ 1 by
      cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [x₀, hb1, hb2]).trans_eq (by simp)
  have hmass_ge : 1 + Real.exp (-Real.pi * (mbar + n * w : ℝ) / s ^ 2) ≤
      ZLattice.gaussianMass (gpvKernelLattice A) s 0 := by
    have hsum := (ZLattice.summable_gaussianWeight (gpvKernelLattice A) s hs 0).sum_le_tsum
      {0, ⟨gpvIntToEuclid x₀, hx₀_lat⟩} fun _ _ => (gaussianWeight_pos _ _).le
    rw [Finset.sum_pair hx₀_ne] at hsum
    refine le_trans ?_ hsum
    simp only [gaussianWeight, ZeroMemClass.coe_zero, sub_zero, norm_zero, zero_pow two_ne_zero,
      mul_zero, zero_div, Real.exp_zero, add_le_add_iff_left]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left hnw (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg s))
  obtain ⟨e₁, he₁⟩ := P.support_nonempty
  by_contra hno
  push Not at hno
  have hP_one : P e₁ = 1 := by
    rw [← P.tsum_coe, tsum_eq_single e₁]
    exact fun e he => not_not.mp fun hp => he (hno e₁ he₁ e ((PMF.mem_support_iff _ _).mpr hp)).symm
  have hQ_le : (gpvCosetGaussian A s hs 0 e₁).toReal ≤
      1 / (1 + Real.exp (-Real.pi * (mbar + n * w : ℝ) / s ^ 2)) := by
    rw [gpvCosetGaussian_apply s hs 0 e₁
        ((gpvMPTrapdoorIdeal_samplesShortPreimages n mbar w η_R bound N hN s hs hbound
          (A, tr) hkeys 0 e₁ he₁).1.trans hz.symm),
      show -gpvIntToEuclid (0 : Fin (mbar + n * w) → ℤ) = 0 from
        PiLp.ext fun _ => by simp [gpvIntToEuclid], gaussianWeight]
    have hgm := (ZLattice.gaussianMass_pos (gpvKernelLattice A) s hs 0).le
    ennreal_to_real
    exact div_le_div₀ zero_le_one (Real.exp_le_one_iff.mpr <| div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (sq_nonneg _)) (by positivity))
      (by positivity) hmass_ge
  have hcl := hclose {e₁}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton, hP_one] at hcl
  ennreal_to_real at hcl
  linarith only [hcl, hQ_le, herr]

/-! ### 5. Negative repeated-`Extract` IND-ID-CPA break in `gpvIBEStatelessGame` -/

private def gpvAttackMatrix : _root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 8)) :=
  _root_.Matrix.of ![![1], ![16]]

private def gpvAttackBasePreimageNat (v : ℕ) : Fin 2 → ℤ :=
  let r := v % 16
  let q := v / 16
  let r' : ℤ := if r ≤ 8 then (r : ℤ) else (r : ℤ) - 16
  let q1 := if r ≤ 8 then q else q + 1
  let q' : ℤ := if q1 ≤ 8 then (q1 : ℤ) else (q1 : ℤ) - 16
  ![r', q']

private def gpvAttackBasePreimage (u : Fin 1 → ZMod (2 ^ 8)) : Fin 2 → ℤ :=
  gpvAttackBasePreimageNat (u 0).val

private def gpvAttackShift (b₁ b₂ : Bool) : Fin 2 → ℤ :=
  match b₁, b₂ with
  | true, false => ![16, -1]
  | false, true => ![0, 16]
  | _, _ => 0

private theorem gpvAttackBasePreimage_spec (u : Fin 1 → ZMod (2 ^ 8)) :
    castVector 8 (gpvAttackBasePreimage u) ᵥ* gpvAttackMatrix = u ∧
      ∀ i, (gpvAttackBasePreimage u i).natAbs ≤ 8 := by
  have hnat : ∀ v < 256,
      ((gpvAttackBasePreimageNat v 0 : ZMod (2 ^ 8)) +
        (gpvAttackBasePreimageNat v 1 : ZMod (2 ^ 8)) * 16 = (v : ZMod (2 ^ 8))) ∧
      (∀ i, (gpvAttackBasePreimageNat v i).natAbs ≤ 8) := by
    intro v hvlt
    have hcast_eq : ∀ z : ℤ, z = (v : ℤ) ∨ z = (v : ℤ) - 256 →
        (z : ZMod (2 ^ 8)) = (v : ZMod (2 ^ 8)) := by
      rintro z (rfl | rfl)
      · exact Int.cast_natCast v
      · simp [show (256 : ZMod (2 ^ 8)) = 0 by decide]
    refine ⟨?_, fun i => ?_⟩
    · dsimp only [gpvAttackBasePreimageNat, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs <;>
        · rw [show (16 : ZMod (2 ^ 8)) = ((16 : ℤ) : ZMod (2 ^ 8)) from rfl, ← Int.cast_mul,
            ← Int.cast_add]
          apply hcast_eq
          omega
    · have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;>
        · dsimp only [gpvAttackBasePreimageNat, Matrix.cons_val_zero, Matrix.cons_val_one]
          split_ifs <;> omega
  obtain ⟨heq, hbd⟩ := hnat (u 0).val (ZMod.val_lt (u 0))
  refine ⟨funext fun j => ?_, hbd⟩
  rw [Fin.eq_zero j]
  simp only [castVector, gpvAttackBasePreimage, gpvAttackMatrix, _root_.Matrix.vecMul,
    dotProduct, Fin.sum_univ_two, _root_.Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one]
  exact heq.trans (ZMod.natCast_zmod_val (u 0))

private theorem gpvAttackShift_spec (b₁ b₂ : Bool) :
    castVector 8 (gpvAttackShift b₁ b₂) ᵥ* gpvAttackMatrix = 0 ∧
      ∀ i, (gpvAttackShift b₁ b₂ i).natAbs ≤ 16 := by
  refine ⟨funext fun j => ?_, fun i => ?_⟩
  · rw [Fin.eq_zero j]
    cases b₁ <;> cases b₂ <;> decide
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> cases b₁ <;> cases b₂ <;> decide

/-- Concrete zero-error correct `η = 1` trapdoor (`n = 1`, `m = 2`, `w = 8`, `A = [1; 16]`) whose
stateless preimage sampler adds random short kernel shifts `![16, -1]` or `![0, 16]`. -/
noncomputable def gpvRepeatExtractAttackTrapdoor : GPVTrapdoor 1 2 8 Unit where
  trapGen := pure (gpvAttackMatrix, ())
  samplePre _ u := do
    let b₁ ← ProbComp.uniform Bool
    let b₂ ← ProbComp.uniform Bool
    return gpvAttackBasePreimage u + gpvAttackShift b₁ b₂

/-- Zero-error correctness of `gpvRepeatExtractAttackTrapdoor` at nonzero LWE noise `η = 1`. -/
theorem gpvRepeatExtractAttackTrapdoor_correct (ID : Type) (H : ID → Fin 1 → ZMod (2 ^ 8)) :
    (gpvIBE gpvRepeatExtractAttackTrapdoor 1 H).Correct := by
  refine gpvIBE_correct gpvRepeatExtractAttackTrapdoor H (by decide) ?_
    (by decide : 4 * (2 * (24 * 1) + 1) < 2 ^ 8)
  intro keys hkeys u e he
  simp only [gpvRepeatExtractAttackTrapdoor, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hkeys
  subst hkeys
  simp only [gpvRepeatExtractAttackTrapdoor, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and,
    PMF.mem_support_pure_iff] at he
  obtain ⟨b₁, b₂, rfl⟩ := he
  obtain ⟨hbu, hbn⟩ := gpvAttackBasePreimage_spec u
  obtain ⟨hsu, hsn⟩ := gpvAttackShift_spec b₁ b₂
  refine ⟨?_, fun i => ?_⟩
  · rw [show castVector 8 (gpvAttackBasePreimage u + gpvAttackShift b₁ b₂) =
        castVector 8 (gpvAttackBasePreimage u) + castVector 8 (gpvAttackShift b₁ b₂) from
      funext fun i => Int.cast_add _ _, _root_.Matrix.add_vecMul, hbu, hsu, add_zero]
  · dsimp only [Pi.add_apply]
    have h1 := hbn i
    have h2 := hsn i
    have h3 := Int.natAbs_add_le (gpvAttackBasePreimage u i) (gpvAttackShift b₁ b₂ i)
    omega

private abbrev gpvAttackStateEnc :
    ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 1 → ZMod (2 ^ 8))) ↪ List Bool :=
  Cslib.Encoding.encProd
    ⟨gpvEncodePre 2, fun _ _ h =>
      List.ofFn_injective ((Cslib.Encoding.encList Turing.MultiTapeTM.encIntBin).injective h)⟩
    (Cslib.Encoding.encProd
      ⟨gpvEncodePre 2, fun _ _ h =>
        List.ofFn_injective ((Cslib.Encoding.encList Turing.MultiTapeTM.encIntBin).injective h)⟩
      ⟨gpvEncodeSyndrome 1 8, fun u₁ u₂ h => funext fun j => by
        have hm := congrArg (Cslib.Matrix.ofBinary 1 1 8) h
        rw [gpvEncodeSyndrome, gpvEncodeSyndrome, Cslib.Matrix.ofBinary_toBinary,
          Cslib.Matrix.ofBinary_toBinary] at hm
        exact congrFun (congrFun hm 0) j⟩)

/-- Explicit 4-query repeated-`Extract` lattice-difference IND-ID-CPA adversary: queries
`Extract(0)` three times to form kernel differences `v₁ = e₁ - e₀`, `v₂ = e₂ - e₀`, solves for the
LWE encryption noise `x₀` and secret `s₀` when `det(v₁, v₂) ≠ 0`, and decrypts the challenge
ciphertext for identity `1`. -/
noncomputable def gpvRepeatExtractAttackAdv : GPVIBEAdversary 1 2 8 (Fin 2) where
  choose _ := do
    let e₀ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 2 8 (Fin 2)) (.inl 0)
    let e₁ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 2 8 (Fin 2)) (.inl 0)
    let e₂ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 2 8 (Fin 2)) (.inl 0)
    let uStar ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 2 8 (Fin 2)) (.inr 1)
    return ⟨1, false, true, gpvAttackStateEnc (e₁ - e₀, e₂ - e₀, uStar)⟩
  guess st ct :=
    let (v₁, v₂, uStar) := open Classical in Function.invFun gpvAttackStateEnc st
    let det : ℤ := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
    if det = 0 then pure false
    else
      let c₁ := (castVector 8 v₁ ⬝ᵥ ct.vector).valMinAbs
      let c₂ := (castVector 8 v₂ ⬝ᵥ ct.vector).valMinAbs
      let x₀ : ℤ := (c₁ * v₂ 1 - c₂ * v₁ 1) / det
      let s₀ : ZMod (2 ^ 8) := ct.vector 0 - (x₀ : ZMod (2 ^ 8))
      pure (LWE.decode 8 (ct.scalar - uStar 0 * s₀))

/-- `gpvRepeatExtractAttackAdv` makes `4` queries in Phase 1 and `0` in Phase 2. -/
theorem gpvRepeatExtractAttackAdv_queryBounded : gpvRepeatExtractAttackAdv.QueryBounded 4 0 :=
  ⟨fun _ =>
    (ProbOracleComp.isCostBounded_query _ (Sum.inl (0 : Fin 2))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query _ (Sum.inl (0 : Fin 2))).bind fun _ =>
        (ProbOracleComp.isCostBounded_query _ (Sum.inl (0 : Fin 2))).bind fun _ =>
          (ProbOracleComp.isCostBounded_query _ (Sum.inr (1 : Fin 2))).bind fun _ => .pure _ 0,
    fun _ _ => by dsimp only [gpvRepeatExtractAttackAdv]; split_ifs <;> exact .pure _ 0⟩

private theorem gpvRepeatExtractAttackAdv_choose :
    gpvRepeatExtractAttackAdv.choose gpvAttackMatrix = do
      let e₀ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 2 8 (Fin 2)) (.inl 0)
      let e₁ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 2 8 (Fin 2)) (.inl 0)
      let e₂ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 2 8 (Fin 2)) (.inl 0)
      let uStar ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 2 8 (Fin 2)) (.inr 1)
      return ⟨1, false, true, gpvAttackStateEnc (e₁ - e₀, e₂ - e₀, uStar)⟩ :=
  rfl

private theorem gpvRepeatExtractAttackAdv_guess_eval {b₀₁ b₀₂ b₁₁ b₁₂ b₂₁ b₂₂ bit : Bool}
    {u uStar : Fin 1 → ZMod (2 ^ 8)} {ct : DualRegev.Ciphertext 2 8}
    (hct : ct ∈ (ProbComp.eval (DualRegev.encrypt 1 ⟨gpvAttackMatrix, uStar⟩ bit)).support) :
    let e₀ := gpvAttackBasePreimage u + gpvAttackShift b₀₁ b₀₂
    let e₁ := gpvAttackBasePreimage u + gpvAttackShift b₁₁ b₁₂
    let e₂ := gpvAttackBasePreimage u + gpvAttackShift b₂₁ b₂₂
    let v₁ := e₁ - e₀
    let v₂ := e₂ - e₀
    gpvRepeatExtractAttackAdv.guess (gpvAttackStateEnc (v₁, v₂, uStar)) ct =
      pure (if v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 then false else bit) := by
  intro e₀ e₁ e₂ v₁ v₂
  obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := DualRegev.mem_support_encrypt hct
  have hker (b₁ b₂ : Bool) :
      (castVector 8 (gpvAttackBasePreimage u + gpvAttackShift b₁ b₂ - e₀) ⬝ᵥ
        (DualRegev.encryptWithCoins ⟨gpvAttackMatrix, uStar⟩ bit s x x₀).vector).valMinAbs =
        (gpvAttackBasePreimage u + gpvAttackShift b₁ b₂ - e₀) 0 * x 0 +
          (gpvAttackBasePreimage u + gpvAttackShift b₁ b₂ - e₀) 1 * x 1 := by
    rw [show gpvAttackBasePreimage u + gpvAttackShift b₁ b₂ - e₀ =
      gpvAttackShift b₁ b₂ - gpvAttackShift b₀₁ b₀₂ from add_sub_add_left_eq_sub _ _ _]
    have ⟨⟨h1, hb1⟩, h0, hb0⟩ := And.intro (gpvAttackShift_spec b₁ b₂) (gpvAttackShift_spec b₀₁ b₀₂)
    set d := gpvAttackShift b₁ b₂ - gpvAttackShift b₀₁ b₀₂
    rw [DualRegev.encryptWithCoins, dotProduct_add, _root_.Matrix.dotProduct_mulVec,
      show castVector 8 d ᵥ* gpvAttackMatrix = 0 by
        rw [show castVector 8 d = castVector 8 (gpvAttackShift b₁ b₂) -
            castVector 8 (gpvAttackShift b₀₁ b₀₂) from funext fun _ => Int.cast_sub _ _,
          _root_.Matrix.sub_vecMul, h1, h0, sub_self],
      zero_dotProduct, zero_add,
      show castVector 8 d ⬝ᵥ castVector 8 x = ((d 0 * x 0 + d 1 * x 1 : ℤ) : ZMod (2 ^ 8)) by
        simp [castVector, dotProduct, Fin.sum_univ_two]]
    have hterm (i : Fin 2) : (d i * x i).natAbs ≤ 32 :=
      (Int.natAbs_mul _ _).trans_le <| Nat.mul_le_mul
        ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hb1 i) (hb0 i))) (hx i)
    refine Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt ?_
    have := (Int.natAbs_add_le (d 0 * x 0) (d 1 * x 1)).trans (Nat.add_le_add (hterm 0) (hterm 1))
    rw [Int.abs_eq_natAbs]
    omega
  dsimp only [gpvRepeatExtractAttackAdv]
  rw [Function.leftInverse_invFun gpvAttackStateEnc.injective]
  split_ifs with hdet
  · rfl
  · rw [show (castVector 8 v₁ ⬝ᵥ _).valMinAbs = v₁ 0 * x 0 + v₁ 1 * x 1 from hker b₁₁ b₁₂,
      show (castVector 8 v₂ ⬝ᵥ _).valMinAbs = v₂ 0 * x 0 + v₂ 1 * x 1 from hker b₂₁ b₂₂,
      show (v₁ 0 * x 0 + v₁ 1 * x 1) * v₂ 1 - (v₂ 0 * x 0 + v₂ 1 * x 1) * v₁ 1 =
          (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * x 0 by ring,
      Int.mul_ediv_cancel_left _ hdet,
      show _ - (x 0 : ZMod (2 ^ 8)) = s 0 by
        simp only [DualRegev.encryptWithCoins, Pi.add_apply, castVector, add_sub_cancel_right,
          gpvAttackMatrix, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          _root_.Matrix.of_apply, Matrix.cons_val_zero, one_mul],
      show _ - uStar 0 * s 0 = (((bit.toNat : ℤ) * 2 ^ (8 - 1) + x₀ : ℤ) : ZMod (2 ^ 8)) by
        simp only [DualRegev.encryptWithCoins, dotProduct, Fin.sum_univ_one, LWE.encodeBit]
        push_cast
        ring,
      LWE.decode_eq_of_error (by decide) bit x₀ (by omega)]

private theorem gpvIBEStatelessGame_repeatExtractAttack_eq (bit : Bool) :
    gpvIBEStatelessGame gpvRepeatExtractAttackTrapdoor 1 gpvRepeatExtractAttackAdv bit =
      (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).bind fun u =>
        (PMF.uniformOfFintype Bool).bind fun b₀₁ => (PMF.uniformOfFintype Bool).bind fun b₀₂ =>
          (PMF.uniformOfFintype Bool).bind fun b₁₁ => (PMF.uniformOfFintype Bool).bind fun b₁₂ =>
            (PMF.uniformOfFintype Bool).bind fun b₂₁ =>
              (PMF.uniformOfFintype Bool).bind fun b₂₂ =>
                let v₁ := (gpvAttackBasePreimage u + gpvAttackShift b₁₁ b₁₂) -
                  (gpvAttackBasePreimage u + gpvAttackShift b₀₁ b₀₂)
                let v₂ := (gpvAttackBasePreimage u + gpvAttackShift b₂₁ b₂₂) -
                  (gpvAttackBasePreimage u + gpvAttackShift b₀₁ b₀₂)
                PMF.pure (if v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 then false else bit) := by
  simp only [gpvIBEStatelessGame, gpvIBEStatelessGameCore, gpvRepeatExtractAttackTrapdoor,
    gpvRepeatExtractAttackAdv_choose, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, ProbComp.eval_uniform, gpvIBEStatelessHandler, memoize,
    List.lookup_nil, List.lookup_cons, show ((1 : Fin 2) == 0) = false from rfl,
    beq_self_eq_true, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun u _ =>
    PMF.bind_congr_on_support _ _ _ fun b₀₁ _ => PMF.bind_congr_on_support _ _ _ fun b₀₂ _ =>
      PMF.bind_congr_on_support _ _ _ fun b₁₁ _ => PMF.bind_congr_on_support _ _ _ fun b₁₂ _ =>
        PMF.bind_congr_on_support _ _ _ fun b₂₁ _ => PMF.bind_congr_on_support _ _ _ fun b₂₂ _ => ?_
  refine (PMF.bind_congr_on_support _ _ _ fun uStar _ =>
    (PMF.bind_congr_on_support _ _ _ fun ct hct => by
      have hct' : ct ∈ (ProbComp.eval (DualRegev.encrypt 1 ⟨gpvAttackMatrix, uStar⟩ bit)).support :=
        by cases bit <;> exact hct
      rw [gpvRepeatExtractAttackAdv_guess_eval (u := u) hct', ProbOracleComp.runWith_pure,
        PMF.pure_map]
      simp [List.lookup_cons]).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)

/-- Negative repeated-`Extract` IND-ID-CPA witness: in `gpvIBEStatelessGame` on zero-error correct
`gpvRepeatExtractAttackTrapdoor` (`η = 1`), `gpvRepeatExtractAttackAdv` achieves advantage at least
`1 / 64 > 0`. -/
theorem advantage_gpvIBEStatelessGame_repeatExtractAttack_ge :
    (1 / 64 : ℝ≥0) ≤
      Game.advantage
        (gpvIBEStatelessGame gpvRepeatExtractAttackTrapdoor 1 gpvRepeatExtractAttackAdv false)
        (gpvIBEStatelessGame gpvRepeatExtractAttackTrapdoor 1 gpvRepeatExtractAttackAdv true) := by
  have hfalse : gpvIBEStatelessGame gpvRepeatExtractAttackTrapdoor 1
      gpvRepeatExtractAttackAdv false = PMF.pure false := by
    rw [gpvIBEStatelessGame_repeatExtractAttack_eq false]
    simp only [ite_self, PMF.bind_const]
  rw [hfalse, Game.advantage_pure_false_left, ← ENNReal.coe_le_coe, Game.succProbability,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), gpvIBEStatelessGame_repeatExtractAttack_eq true]
  have hstep : ∀ u : Fin 1 → ZMod (2 ^ 8),
      ((1 / 64 : ℝ≥0) : ℝ≥0∞) ≤
        ((PMF.uniformOfFintype Bool).bind fun b₀₁ => (PMF.uniformOfFintype Bool).bind fun b₀₂ =>
          (PMF.uniformOfFintype Bool).bind fun b₁₁ => (PMF.uniformOfFintype Bool).bind fun b₁₂ =>
            (PMF.uniformOfFintype Bool).bind fun b₂₁ =>
              (PMF.uniformOfFintype Bool).bind fun b₂₂ =>
                let v₁ := (gpvAttackBasePreimage u + gpvAttackShift b₁₁ b₁₂) -
                  (gpvAttackBasePreimage u + gpvAttackShift b₀₁ b₀₂)
                let v₂ := (gpvAttackBasePreimage u + gpvAttackShift b₂₁ b₂₂) -
                  (gpvAttackBasePreimage u + gpvAttackShift b₀₁ b₀₂)
                PMF.pure (if v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 then false else true)) true := by
    intro u
    have hle6 : ∀ (f : Bool → PMF Bool) (b : Bool), (1 / 2 : ℝ≥0∞) * f b true ≤
        ((PMF.uniformOfFintype Bool).bind f) true := fun f b => by
      rw [PMF.bind_apply]
      refine le_trans ?_ (le_tsum (f := fun x => PMF.uniformOfFintype Bool x * f x true) b)
      simp [PMF.uniformOfFintype_apply]
    have h64 : ((1 / 64 : ℝ≥0) : ℝ≥0∞) =
        (1 / 2) * ((1 / 2) * ((1 / 2) * ((1 / 2) * ((1 / 2) * ((1 / 2) * 1))))) := by
      have hnn : (1 / 64 : ℝ≥0) =
          (1 / 2) * ((1 / 2) * ((1 / 2) * ((1 / 2) * ((1 / 2) * ((1 / 2) * 1))))) := by norm_num
      rw [hnn]
      simp [ENNReal.coe_mul]
    rw [h64]
    refine (mul_le_mul_right ?_ _).trans (hle6 _ false)
    refine (mul_le_mul_right ?_ _).trans (hle6 _ false)
    refine (mul_le_mul_right ?_ _).trans (hle6 _ true)
    refine (mul_le_mul_right ?_ _).trans (hle6 _ false)
    refine (mul_le_mul_right ?_ _).trans (hle6 _ false)
    refine (mul_le_mul_right ?_ _).trans (hle6 _ true)
    simp only [gpvAttackShift, Pi.add_apply, Pi.sub_apply, add_zero, add_sub_cancel_left,
      Matrix.cons_val_zero, Matrix.cons_val_one, PMF.pure_apply]
    norm_num
  rw [PMF.bind_apply]
  calc ((1 / 64 : ℝ≥0) : ℝ≥0∞)
      = ∑' u : Fin 1 → ZMod (2 ^ 8),
          PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8)) u * ((1 / 64 : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := tsum_le_tsum (fun u => mul_le_mul_right (hstep u) _)

/-- Client-side deduplication (`gpvDedupExtractAdv`) collapses `gpvRepeatExtractAttackAdv`'s
IND-ID-CPA advantage in `gpvIBEStatelessGame` from `≥ 1 / 64` to exact `0` (illustrating why
deduplicated-adversary bounds do not imply unrestricted stateless IND-ID-CPA security). -/
theorem advantage_gpvIBEStatelessGame_dedupExtractAdv_repeatExtractAttack_eq_zero
    (encID : Fin 2 ↪ List Bool) :
    Game.advantage
      (gpvIBEStatelessGame gpvRepeatExtractAttackTrapdoor 1
        (gpvDedupExtractAdv encID gpvRepeatExtractAttackAdv) false)
      (gpvIBEStatelessGame gpvRepeatExtractAttackTrapdoor 1
        (gpvDedupExtractAdv encID gpvRepeatExtractAttackAdv) true) = 0 := by
  rw [gpvIBEStatelessGame_dedupExtractAdv_eq_gpvIBEGame,
    gpvIBEStatelessGame_dedupExtractAdv_eq_gpvIBEGame]
  have hmem (bit : Bool) :
      gpvIBEGame gpvRepeatExtractAttackTrapdoor 1 gpvRepeatExtractAttackAdv bit =
        PMF.pure false := by
    have hguess (uStar : Fin 1 → ZMod (2 ^ 8)) (ct : DualRegev.Ciphertext 2 8) :
        gpvRepeatExtractAttackAdv.guess (gpvAttackStateEnc (0, 0, uStar)) ct = pure false := by
      dsimp only [gpvRepeatExtractAttackAdv]
      rw [Function.leftInverse_invFun gpvAttackStateEnc.injective]
      simp
    simp only [gpvIBEGame, gpvIBEGameCore, gpvRepeatExtractAttackTrapdoor,
      gpvRepeatExtractAttackAdv_choose, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, gpvIBEHandler, memoize, List.lookup_nil, List.lookup_cons,
      beq_self_eq_true, show ((1 : Fin 2) == 0) = false from rfl, sub_self, hguess,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pmf_norm, PMF.bind_const]
  rw [hmem false, hmem true, Game.advantage_self]

end KeyGenReconciliation

end Cslib.Crypto.GPVIBE
