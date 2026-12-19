/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Asymptotic
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM.FunctionOracle
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordSecurity
import CslibFrontier.Foundations.Control.Monad.StateT
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Asymptotic Classical-ROM Security of `MLKEMTransform` over Idealized K-PKE

This module proves asymptotic classical-ROM IND-CCA2 security (`MLKEMROMINDCCA`) for the
ML-KEM-style implicit-rejection transform `MLKEMTransform` over any efficient `WordPKE` that is
IND-CPA and negligibly `δ`-correct (`mlkem_rom_indcca2_of_indCPA`), and applies it as an
intermediate classical-ROM step to the idealized K-PKE family `kpke P` under `DecisionModuleLWEWith`
(`mlkemTransform_kpkeIdealCoins_romINDCCA_of_decisionModuleLWEWith`), combining:

1. Word-level `MLKEMTransform` oracle simulation and saved-coin replay
   (`CslibFrontier.Crypto.Protocols.KEM.MLKEM.FunctionOracle`),
2. Concrete `MLKEMTransform` ROM IND-CCA2 reduction to `FujisakiOkamoto.NotBot`
   (`CslibFrontier.Crypto.Protocols.KEM.MLKEM.FOTransform`),
3. Analytic Hoeffding K-PKE `δ`-correctness and negligibility
   (`CslibFrontier.Crypto.Protocols.KEM.MLKEM.Failure`), and
4. Asymptotic Decision Module-LWE IND-CPA security for idealized `kpke P`
   (`indCPA_kpkeIdealCoins_of_decisionModuleLWEWith` from
   `CslibFrontier.Crypto.Computational.SIS.MLKEM.Asymptotic`).

## Model boundary

This module establishes classical-ROM IND-CCA2 security for the idealized transform over `kpke P`,
not full `[NISTFIPS203]` ML-KEM security. Specifically, inherited from
`CslibFrontier.Crypto.Computational.SIS.MLKEM.{KPKE,Family,Asymptotic}` and
`CslibFrontier.Crypto.Protocols.KEM.MLKEM.{Failure,FOTransform,FunctionOracle}`:

* `kpke P` samples CBD errors from fair coins rather than seeded `PRF` expansion (#5293) and puts
  the full public matrix `A` in `pk` instead of a seed `ρ` expanded by `XOF` (#5293);
* `mlkem_rom_indcca2_of_indCPA` and
  `mlkemTransform_kpkeIdealCoins_romINDCCA_of_decisionModuleLWEWith` operate at the
  coefficient-word level without `ByteEncode` or FIPS 203 §7 input checks (#5204);
* `G` and `J` are modeled as classical independent random oracles on framed pairs `encMLKEMPair`,
  where `G` outputs `(K, r)` directly rather than expanding a seed via `PRF`, and `H` is a fixed
  polytime function with `(H n pk).length = hkLen n` (#5204).

## Implementation notes

* **Stepwise word-to-typed representation**: `represents_mlkemToFoWordComposed` proves
  `RandomOracle.Represents` under the product cache map `(mlkemCacheRep, WordPKE.cacheRep)` for
  each `MLKEMWordOp`, matching the lazy typed handler `mlkemToFoLazyHandler` with the composed
  word handler `mlkemFunctionOracleComposed`.
* **Four-oracle lazy-to-eager completion**: `eval_mlkemToFoLazy_eq_eager` flattens the four lazy
  caches `(gAux, jTbl, G_fo, H_fo)` into `MLKEMTotalSpec` and invokes
  `RandomOracle.eval_run_interpret_eq_complete_bind`, avoiding manual cache-independence invariants.
* **Asymptotic assembly**: `eval_romIndCcaGameWord_mlkemToFo_eq` equates the word FO game played
  by `mlkemToFoWordAdversary` to the typed FO game played by `mlkemToFoAdversary` on the saved-coin
  replay, letting `mlkem_rom_indcca2_of_indCPA` compose `mlkemTransform_indCcaRomAdvantage_le_fo`
  with `WordPKE.INDCPA.romINDCCA`.

## Main results

* `Cslib.Crypto.MLKEM.mlkem_rom_indcca2_of_indCPA`: **original** word-level classical-ROM IND-CCA2
  security of `MLKEMTransform` for any efficient `WordPKE` that is `WordPKE.INDCPA` and negligibly
  `δ`-correct (after `[HofheinzHoevelmannsKiltz2017]` §3 and `[NISTFIPS203]` §6–§7; #5204).
* `Cslib.Crypto.MLKEM.mlkemTransform_kpkeIdealCoins_romINDCCA_of_decisionModuleLWEWith`:
  intermediate asymptotic classical-ROM step for `MLKEMTransform` over idealized `kpke P` from
  the two `DecisionModuleLWEWith` assumptions and linear-exponent Hoeffding noise budgets
  (#5293, #5204).

## References

* `[NISTFIPS203]` §5–§7 (K-PKE and ML-KEM algorithms; no security game or proof).
* `[AvanziEtAl2021]` §4.3–§4.4, p. 19 and eq. (6) / footnote 3, pp. 21–22 (Module-LWER assumptions).
* `[HofheinzHoevelmannsKiltz2017]` §3 (Fujisaki–Okamoto implicit-rejection IND-CCA2 transform).
-/

public section

open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability Cslib.Probability.PMF
open Cslib.RandomOracle (Represents Represents.pure Represents.map_left)
open Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace Cslib.Crypto.MLKEM

private abbrev WMLKEMCache : Type :=
  MLKEMROCache (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

private abbrev WFOCache : Type :=
  ROCache (List Bool) (List Bool) (List Bool) (List Bool)

private noncomputable def mlkemToFoLazyHandlerGen {PK SK M R Hk Z CT K : Type}
    [DecidableEq Hk] [DecidableEq M] [DecidableEq Z] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK) (dk : ImplicitSK PK SK M) (cStar : CT)
    (q : MLKEMROQuery M Hk Z CT) :
    StateT (MLKEMROCache M R Hk Z CT K × ROCache M R CT K) ProbComp (MLKEMROResp R K q)
  | st => match q with
    | .G (m, h) =>
      if h = H pk then do
        let (r, ro1) ← S.romHandler (S.notBotDecaps dk) cStar (.G m) st.2
        let (k, ro2) ← S.romHandler (S.notBotDecaps dk) cStar
          (.H (false, m, S.pke.encDet pk m r)) ro1
        return ((k, r), (st.1, ro2))
      else do
        let (kr, g') ← (Cslib.memoize (fun _ => Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins)
          (m, h)).run st.1.gCache
        return (kr, ({ st.1 with gCache := g' }, st.2))
    | .J x => do
      let (k, j') ← (Cslib.memoize (fun _ => S.sampleKey) x).run st.1.jCache
      return (k, ({ st.1 with jCache := j' }, st.2))
    | .decaps c => do
      let (k, ro') ← S.romHandler (S.notBotDecaps dk) cStar (.decaps c) st.2
      return (k, (st.1, ro'))

/-! ### Stepwise representation for `mlkemToFoWordHandler` -/

section WordSimulation

variable (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)

private noncomputable def mlkemToFoLazyHandler
    (H_typed : List Bool → BitString (hkLen n)) (pk : List Bool)
    (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (cStar : P.Ciphertext n) :
    (q : MLKEMROQuery (BitString (P.msgLen n)) (BitString (hkLen n))
      (BitString (seedLen n)) (P.Ciphertext n)) →
    StateT (MLKEMROCache (BitString (P.msgLen n)) (BitString (P.coinLen n))
      (BitString (hkLen n)) (BitString (seedLen n)) (P.Ciphertext n) (BitString (keyLen n)) ×
      ROCache (BitString (P.msgLen n)) (BitString (P.coinLen n)) (P.Ciphertext n)
        (BitString (keyLen n))) ProbComp
      (MLKEMROResp (BitString (P.coinLen n)) (BitString (keyLen n)) q) :=
  mlkemToFoLazyHandlerGen (P.finiteScheme keyLen n) H_typed pk dk cStar

private theorem liftMLKEM_represents
    (oracle2 : CCAOp × List Bool → StateT WFOCache ProbComp (List Bool))
    {α' : Type} {f : α' → List Bool}
    (x' : StateT (MLKEMROCache (BitString (P.msgLen n)) (BitString (P.coinLen n))
        (BitString (hkLen n)) (BitString (seedLen n)) (P.Ciphertext n) (BitString (keyLen n)))
      ProbComp α')
    (x : StateT WMLKEMCache ProbComp (List Bool))
    (hx : Represents (mlkemCacheRep P hkLen seedLen keyLen n) f x' x) :
    Represents (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (WordPKE.cacheRep P keyLen n)) f
      (fun st => do
        let (a, s1') ← x' st.1
        return (a, (s1', st.2)))
      (fun st => do
        let ((out, s1'), s2') ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) oracle2)
          (ProbOracleComp.sample (x st.1))).run st.2
        return (out, (s1', s2'))) := by
  intro ⟨s1, s2⟩
  have hx' := hx s1
  have hl {β : Type} (c : ProbComp β) (s : WFOCache) :
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) oracle2)
        (ProbOracleComp.sample c)) s = (·, s) <$> c := by
    change (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) oracle2)
      (ProbOracleComp.sample c)).run s = (·, s) <$> c
    rw [ProbOracleComp.interpret_sample, OracleComp.run_interpret_lift, ProbComp.interpret_unifFin]
  dsimp only [Represents, StateT.run, Prod.map] at hx' ⊢
  rw [hl]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, _root_.PMF.map_bind,
    _root_.PMF.bind_map, ← hx']
  simp [_root_.PMF.map, Function.comp_def]

private theorem mlkemChallengeDecoder_pk (pk key ct : List Bool) :
    (mlkemChallengeDecoder.decode (Encryption.encKEMChallenge (pk, key, ct))).1 = pk := by
  simp only [mlkemChallengeDecoder, Encryption.encKEMChallenge]
  exact congrArg Prod.fst (mlkemChallengeDecoder.decode_enc (pk, key, ct))

private noncomputable def mlkemToFoWordStep (H : ℕ → List Bool → List Bool)
    (pk : List Bool) (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (cStar : P.Ciphertext n) (kStar : BitString (keyLen n)) (op : MLKEMWordOp) (w : List Bool) :
    Prop :=
  let ch := Encryption.encKEMChallenge (pk, List.ofFn kStar, cStar.val)
  let dkWord : ImplicitSK (List Bool) (List Bool) (List Bool) :=
    ⟨dk.sk, dk.pk, List.ofFn dk.fallback⟩
  Represents (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (WordPKE.cacheRep P keyLen n)) id
    (OracleComp.interpret (mlkemToFoLazyHandler P hkLen seedLen keyLen n
        (fun p => BitString.ofList _ (H n p)) pk dk cStar)
      (mlkemTypedQuery P hkLen seedLen keyLen n op w))
    (fun st => do
      let ((out, s1'), s2') ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (P.ccaFunctionOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val))
        (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch) (op, w) st.1)).run st.2
      return (out, (s1', s2')))

private theorem represents_mlkem_nil
    (oracle2 : CCAOp × List Bool → StateT WFOCache ProbComp (List Bool)) :
    Represents (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (WordPKE.cacheRep P keyLen n))
      id (pure ([] : List Bool)) (fun st => do
        let ((out, s1'), s2') ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) oracle2)
          (ProbOracleComp.sample (pure (([] : List Bool), st.1)))).run st.2
        return (out, (s1', s2'))) := by
  have hl := liftMLKEM_represents P hkLen seedLen keyLen n oracle2
    (pure ([] : List Bool)) (pure ([] : List Bool)) (Represents.pure (f := id) [])
  simp only [StateT.pure_apply, pure_bind, Prod.mk.eta] at hl
  exact hl

private theorem bind_represents_take {σ σ' α γ : Type} {rep : σ' → σ} (L : ℕ) (f : α → List Bool)
    (hTake : ∀ v, List.take L (f v) = f v) {x' : StateT σ' ProbComp α}
    {y : StateT σ ProbComp (List Bool)} (h : Represents rep id (f <$> x') y) (ro : σ')
    (F : List Bool → σ → PMF γ) :
    (ProbComp.eval (x' ro)).bind (fun p => F (f p.1) (rep p.2)) =
      (ProbComp.eval (y (rep ro))).bind fun q => F (List.take L q.1) q.2 := by
  have h' := h ro
  simp only [StateT.run_map, ProbComp.eval_map, _root_.PMF.map_comp,
    Function.comp_def, id_eq] at h'
  dsimp only [StateT.run] at h'
  have hcomp : (fun p : α × σ' => F (f p.1) (rep p.2)) =
      (fun q : List Bool × σ => F (List.take L q.1) q.2) ∘ fun p => (f p.1, rep p.2) :=
    funext fun p => by simp [hTake p.1]
  rw [hcomp, ← _root_.PMF.bind_map, h']

private theorem represents_mlkem_liftRo {P : WordPKE} {hkLen seedLen keyLen : ℕ → ℕ} {n : ℕ}
    {pk ch : List Bool} {dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n))}
    {cStar : P.Ciphertext n} {q : MLKEMROQuery (BitString (P.msgLen n)) (BitString (hkLen n))
      (BitString (seedLen n)) (P.Ciphertext n)}
    {skDummy : MLKEMTransform.DecapsKey (List Bool) (List Bool) (BitString (hkLen n))
      (BitString (seedLen n))}
    {f : MLKEMROResp (BitString (P.coinLen n)) (BitString (keyLen n)) q → List Bool}
    {x : StateT WMLKEMCache ProbComp (List Bool)}
    {H : ℕ → List Bool → List Bool} {wq : MLKEMWordOp × List Bool}
    (h_ro : Represents (mlkemCacheRep P hkLen seedLen keyLen n) f
      (mlkemRoHandler (P.finitePKE n) ($ᵗ BitString (keyLen n)) skDummy cStar q) x)
    (hlazy : ∀ st, mlkemToFoLazyHandler P hkLen seedLen keyLen n
        (fun p => BitString.ofList _ (H n p)) pk dk cStar q st = do
      let (a, s1') ← mlkemRoHandler (P.finitePKE n) ($ᵗ BitString (keyLen n)) skDummy cStar q st.1
      return (a, (s1', st.2)))
    (hw : ∀ st1, mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch) wq st1 =
      ProbOracleComp.sample (x st1)) :
    Represents (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (WordPKE.cacheRep P keyLen n)) id
      (f <$> OracleComp.interpret (mlkemToFoLazyHandler P hkLen seedLen keyLen n
          (fun p => BitString.ofList _ (H n p)) pk dk cStar) (OracleComp.query q))
      (fun st => do
        let ((out, s1'), s2') ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (P.ccaFunctionOracle keyLen n (P.decapsNotBot keyLen n
              ⟨dk.sk, dk.pk, List.ofFn dk.fallback⟩) cStar.val))
          (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch) wq st.1)).run st.2
        return (out, (s1', s2'))) := by
  simp only [OracleComp.interpret_query]
  refine Represents.map_left ?_
  have hl := liftMLKEM_represents P hkLen seedLen keyLen n
    (P.ccaFunctionOracle keyLen n (P.decapsNotBot keyLen n ⟨dk.sk, dk.pk, List.ofFn dk.fallback⟩)
      cStar.val) _ _ h_ro
  rw [funext hlazy]
  simpa only [funext hw, id_eq] using hl

open OracleComp ProbComp in
private theorem represents_mlkemToFoWord_G_hit (H : ℕ → List Bool → List Bool)
    (pk : List Bool) (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (hdk : dk.pk = pk) (cStar : P.Ciphertext n) (kStar : BitString (keyLen n))
    {w m h : List Bool} (hq : isMLKEMGQuery P hkLen n w = true)
    (hd : mlkemPairDecoder.decode w = (m, h)) (hm : m.length = P.msgLen n)
    (hpk1 : (h == H n pk) = true) :
    mlkemToFoWordStep P hkLen seedLen keyLen n H pk dk cStar kStar .G w := by
  intro ⟨s1, s2⟩
  -- Pull out the representation for the `G(m)` call on the FO cache `s2`.
  have hG := WordPKE.represents_ccaFunctionOracle_notBot (keyLen := keyLen) dk (hdk ▸ hfit) cStar
    .G m s2
  simp only [WordPKE.typedQuery, hm, ↓reduceIte, interpret_map, interpret_query, StateT.run_map,
    eval_map, _root_.PMF.map_comp, Function.comp_def, id_eq] at hG
  -- Unfold both the typed lazy handler and the word simulator on the hit branch `h = H n pk`.
  simp only [mlkemTypedQuery]
  rw [hd]
  simp only [mlkemToFoLazyHandler, mlkemToFoWordHandler, hq, ↓reduceIte, hd,
    mlkemChallengeDecoder_pk, hpk1, Bool.and_self, interpret_bind, interpret_map, interpret_query,
    interpret_pure, ProbOracleComp.interpret_query]
  unfold mlkemToFoLazyHandlerGen
  simp only [beq_iff_eq.mp hpk1, ↓reduceIte, StateT.run_bind, StateT.run_map, StateT.run_pure,
    Prod.map]
  dsimp only [StateT.run] at hG ⊢
  simp only [eval_bind, eval_map, eval_pure, id_eq, _root_.PMF.map, pmf_norm, Function.comp_def]
  rw [← hG, _root_.PMF.bind_map]
  -- Match the subsequent `H(false, m, Enc(pk, m; r))` call via `bind_represents_take`.
  congr 1 with a
  simp only [Function.comp_def, WordPKE.finiteScheme_pke, WordPKE.finitePKE]
  have hqH : P.isHQuery n (encHQuery (false, m, P.encDet n pk m (List.ofFn a.1))) = true := by
    simp only [WordPKE.isHQuery, hQueryDecoder.decode_enc, hm,
      hfit m (List.ofFn a.1) hm (by simp), beq_self_eq_true, decide_true, Bool.and_self]
  have hH := WordPKE.represents_ccaFunctionOracle_notBot (keyLen := keyLen) dk (hdk ▸ hfit) cStar .H
    (encHQuery (false, m, P.encDet n pk m (List.ofFn a.1)))
  simp only [WordPKE.typedQuery, WordPKE.typedHQuery, hqH, ↓reduceIte, hQueryDecoder.decode_enc,
    interpret_map, interpret_query] at hH
  rw [BitString.ofFn_ofList hm, bind_represents_take (keyLen n) List.ofFn
    (fun _ => List.take_of_length_le (by simp)) hH a.2 fun k ro2 => _root_.PMF.pure
      (encMLKEMPair (k, List.ofFn a.1), mlkemCacheRep P hkLen seedLen keyLen n s1, ro2)]
  simp [List.take_of_length_le]

open OracleComp in
private theorem represents_mlkemToFoWord_G (H : ℕ → List Bool → List Bool)
    (pk : List Bool) (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (hdk : dk.pk = pk) (hHpk : (H n pk).length = hkLen n) (cStar : P.Ciphertext n)
    (kStar : BitString (keyLen n)) (w : List Bool) :
    mlkemToFoWordStep P hkLen seedLen keyLen n H pk dk cStar kStar .G w := by
  by_cases hq : isMLKEMGQuery P hkLen n w = true
  · obtain ⟨hweq, hm, hh⟩ := isMLKEMGQuery_eq_true_iff.mp hq
    rcases hd : mlkemPairDecoder.decode w with ⟨m, h⟩
    simp only [hd] at hweq hm hh
    by_cases hpk1 : (h == H n pk) = true
    · exact represents_mlkemToFoWord_G_hit P hkLen seedLen keyLen n H pk dk hfit hdk cStar kStar
        hq hd hm hpk1
    · have hpk2 : BitString.ofList (hkLen n) h ≠ BitString.ofList (hkLen n) (H n pk) :=
        fun hc => hpk1 (beq_iff_eq.mpr (by rw [← BitString.ofFn_ofList hh,
          ← BitString.ofFn_ofList hHpk, hc]))
      have hg := represents_mlkemRo_G P hkLen seedLen keyLen n ⟨[], [], BitString.ofList _ h,
        fun _ => false⟩ cStar (BitString.ofList (P.msgLen n) m) (BitString.ofList (hkLen n) h)
      rw [BitString.ofFn_ofList hm, BitString.ofFn_ofList hh, hweq] at hg
      simp only [mlkemToFoWordStep, mlkemTypedQuery]
      rw [hd]
      simp only [hq, ↓reduceIte, interpret_map]
      exact represents_mlkem_liftRo hg
        (fun _ => by simp [mlkemToFoLazyHandler, mlkemToFoLazyHandlerGen, hpk2, mlkemRoHandler,
          WordPKE.finiteScheme, WordPKE.finitePKE])
        (fun _ => by
          dsimp only [mlkemToFoWordHandler]
          simp only [hq, hd, mlkemChallengeDecoder_pk, Bool.eq_false_iff.mpr hpk1, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte])
  · simp only [mlkemToFoWordStep, mlkemTypedQuery, mlkemToFoWordHandler, hq, Bool.false_eq_true,
      Bool.false_and, ↓reduceIte, interpret_pure, mlkemWordRO]
    exact represents_mlkem_nil P hkLen seedLen keyLen n _

open OracleComp in
private theorem represents_mlkemToFoWord_J (H : ℕ → List Bool → List Bool)
    (pk : List Bool) (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (cStar : P.Ciphertext n) (kStar : BitString (keyLen n)) (w : List Bool) :
    mlkemToFoWordStep P hkLen seedLen keyLen n H pk dk cStar kStar .J w := by
  by_cases hq : isMLKEMJQuery P seedLen n w = true
  · obtain ⟨hw, hz, hc⟩ := isMLKEMJQuery_eq_true_iff.mp hq
    rcases hd : mlkemPairDecoder.decode w with ⟨z', c⟩
    simp only [hd] at hw hz hc
    have hj := represents_mlkemRo_J P hkLen seedLen keyLen n ⟨[], [], fun _ => false,
      BitString.ofList _ z'⟩ cStar (BitString.ofList _ z') (P.toCiphertext n c)
    rw [BitString.ofFn_ofList hz, WordPKE.toCiphertext_val hc, hw] at hj
    simp only [mlkemToFoWordStep, mlkemTypedQuery]
    rw [hd]
    simp only [hq, ↓reduceIte, interpret_map]
    exact represents_mlkem_liftRo hj (fun _ => by simp [mlkemToFoLazyHandler, mlkemRoHandler,
      mlkemToFoLazyHandlerGen, WordPKE.finiteScheme]) (fun _ => by simp [mlkemToFoWordHandler])
  · simp only [mlkemToFoWordStep, mlkemTypedQuery, mlkemToFoWordHandler, hq, Bool.false_eq_true,
      ↓reduceIte, interpret_pure, mlkemWordRO]
    exact represents_mlkem_nil P hkLen seedLen keyLen n _

open OracleComp ProbComp in
private theorem represents_mlkemToFoWord_decaps (H : ℕ → List Bool → List Bool)
    (pk : List Bool) (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (hdk : dk.pk = pk) (cStar : P.Ciphertext n) (kStar : BitString (keyLen n)) (w : List Bool) :
    mlkemToFoWordStep P hkLen seedLen keyLen n H pk dk cStar kStar .decaps w := by
  dsimp only [mlkemToFoWordStep]
  by_cases hw : w.length ≤ P.ctLen n
  · intro ⟨s1, s2⟩
    have h := WordPKE.represents_ccaFunctionOracle_notBot (keyLen := keyLen) dk (hdk ▸ hfit) cStar
      .decaps w
    simp only [WordPKE.typedQuery, hw, ↓reduceIte, interpret_map, interpret_query] at h
    unfold mlkemTypedQuery mlkemToFoLazyHandler mlkemToFoLazyHandlerGen mlkemToFoWordHandler
    simp only [Prod.map, hw, ↓reduceIte, interpret_bind, interpret_map, interpret_query,
      interpret_pure, ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map,
      StateT.run_pure]
    dsimp only [StateT.run]
    simp only [eval_bind, eval_pure, id_eq, _root_.PMF.map, pmf_norm, Function.comp_def]
    exact bind_represents_take (keyLen n + 1) (fun v => encSilentOption encBits
      (Option.map List.ofFn v)) (fun v => by cases v <;> simp [encSilentOption_some,
        encSilentOption_none, List.take_of_length_le]) h s2 fun k ro => _root_.PMF.pure
      (k, mlkemCacheRep P hkLen seedLen keyLen n s1, ro)
  · have hc : w ≠ cStar.val := fun h => hw (h ▸ cStar.property)
    intro ⟨s1, s2⟩
    unfold mlkemTypedQuery mlkemToFoWordHandler WordPKE.ccaFunctionOracle WordPKE.withRO
      WordPKE.decapsNotBot
    simp only [Prod.map, hw, hc, ↓reduceIte, interpret_bind, interpret_map, interpret_pure,
      ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map, StateT.run_pure]
    dsimp only [StateT.run]
    simp [encSilentOption_none, _root_.PMF.map, pmf_norm, Function.comp_def]

private theorem represents_mlkemToFoWordComposed (H : ℕ → List Bool → List Bool)
    (pk : List Bool) (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (hdk : dk.pk = pk) (hHpk : (H n pk).length = hkLen n)
    (cStar : P.Ciphertext n) (kStar : BitString (keyLen n)) (op : MLKEMWordOp) (w : List Bool) :
    mlkemToFoWordStep P hkLen seedLen keyLen n H pk dk cStar kStar op w := by
  cases op
  · exact represents_mlkemToFoWord_G P hkLen seedLen keyLen n H pk dk hfit hdk hHpk cStar kStar w
  · exact represents_mlkemToFoWord_J P hkLen seedLen keyLen n H pk dk cStar kStar w
  · exact represents_mlkemToFoWord_decaps P hkLen seedLen keyLen n H pk dk hfit hdk cStar kStar w

end WordSimulation

/-! ### Four-oracle lazy-to-eager completion -/

section TotalCompletion

variable {PK SK M R Hk Z CT K : Type}

private noncomputable def secGTable [Fintype M] [Fintype Hk] [Finite R] [Finite K]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleKey : ProbComp K) :
    PMF (M × Hk → K × R) :=
  pi fun _ => ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins)

private noncomputable def secJTable [Fintype Z] [Fintype CT] [Finite K]
    (sampleKey : ProbComp K) : PMF (Z × CT → K) :=
  pi fun _ => ProbComp.eval sampleKey

private abbrev mlkemSum4
    (c1 : RandomOracle.Cache (fun _ : M × Hk => K × R))
    (c2 : RandomOracle.Cache (fun _ : Z × CT => K))
    (c3 : RandomOracle.Cache (fun _ : M => R))
    (c4 : RandomOracle.Cache (fun _ : Bool × M × CT => K)) :
    RandomOracle.Cache
      ((((fun _ : M × Hk => K × R) ⊕ₒ (fun _ : Z × CT => K)) ⊕ₒ
        (fun _ : M => R)) ⊕ₒ (fun _ : Bool × M × CT => K)) :=
  RandomOracle.Cache.sum (RandomOracle.Cache.sum (RandomOracle.Cache.sum c1 c2) c3) c4

private noncomputable def mlkemTotalTables [DecidableEq M] [DecidableEq Hk]
    [DecidableEq Z] [DecidableEq CT] (st : MLKEMROCache M R Hk Z CT K × ROCache M R CT K) :
    RandomOracle.Cache
      ((((fun _ : M × Hk => K × R) ⊕ₒ (fun _ : Z × CT => K)) ⊕ₒ
        (fun _ : M => R)) ⊕ₒ (fun _ : Bool × M × CT => K)) :=
  mlkemSum4 (RandomOracle.ofList st.1.gCache) (RandomOracle.ofList st.1.jCache)
    (RandomOracle.ofList st.2.gCache) (RandomOracle.ofList st.2.hCache)

private noncomputable def mlkemTotalHandler
    [DecidableEq Hk] [DecidableEq M] [DecidableEq Z] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) :
    (q : ((M × Hk ⊕ Z × CT) ⊕ M) ⊕ Bool × M × CT) →
      StateT (MLKEMROCache M R Hk Z CT K × ROCache M R CT K) ProbComp
        (((((fun _ : M × Hk => K × R) ⊕ₒ (fun _ : Z × CT => K)) ⊕ₒ
          (fun _ : M => R)) ⊕ₒ (fun _ : Bool × M × CT => K)) q) :=
  OracleComp.sumHandler
    (OracleComp.sumHandler
      (OracleComp.sumHandler
        (fun x => RandomOracle.zoomStateT (fun st => st.1.gCache)
          (fun st c => ({ st.1 with gCache := c }, st.2))
          (Cslib.memoize (fun _ => Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins) x))
        (fun x => RandomOracle.zoomStateT (fun st => st.1.jCache)
          (fun st c => ({ st.1 with jCache := c }, st.2))
          (Cslib.memoize (fun _ => S.sampleKey) x)))
      (fun m => RandomOracle.zoomStateT (fun st => st.2.gCache)
        (fun st c => (st.1, { st.2 with gCache := c }))
        (Cslib.memoize (fun _ => S.pke.sampleCoins) m)))
    (fun x => RandomOracle.zoomStateT (fun st => st.2.hCache)
      (fun st c => (st.1, { st.2 with hCache := c }))
      (Cslib.memoize (fun _ => S.sampleKey) x))

private abbrev MLKEMTotalSpec (M R Hk Z CT K : Type) :
    OracleSpec (((M × Hk ⊕ Z × CT) ⊕ M) ⊕ Bool × M × CT) :=
  (((fun _ : M × Hk => K × R) ⊕ₒ (fun _ : Z × CT => K)) ⊕ₒ
    (fun _ : M => R)) ⊕ₒ (fun _ : Bool × M × CT => K)

private def mlkemTotalProg [DecidableEq Hk] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK)
    (dk : ImplicitSK PK SK M) (cStar : CT) :
    (q : MLKEMROQuery M Hk Z CT) →
      OracleComp (MLKEMTotalSpec M R Hk Z CT K) (MLKEMROResp R K q)
  | .G (m, h) =>
    if h = H pk then do
      let r ← OracleComp.query (spec := MLKEMTotalSpec M R Hk Z CT K) (.inl (.inr m))
      let k ← OracleComp.query (spec := MLKEMTotalSpec M R Hk Z CT K)
        (.inr (false, m, S.pke.encDet pk m r))
      return (k, r)
    else OracleComp.query (spec := MLKEMTotalSpec M R Hk Z CT K) (.inl (.inl (.inl (m, h))))
  | .J x => OracleComp.query (spec := MLKEMTotalSpec M R Hk Z CT K) (.inl (.inl (.inr x)))
  | .decaps c =>
    if c = cStar then pure none
    else some <$> S.decapsNotBotM
      (fun m => OracleComp.query (spec := MLKEMTotalSpec M R Hk Z CT K) (.inl (.inr m)))
      (fun mc => OracleComp.query (spec := MLKEMTotalSpec M R Hk Z CT K) (.inr (false, mc))) dk c

open RandomOracle in
private theorem mlkemTotalHandler_answer
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) :
    ∀ q st,
      (ProbComp.eval (mlkemTotalHandler S q st)).map (fun z => (z.1, mlkemTotalTables z.2)) =
        RandomOracle.answer (OracleComp.sumHandler
          (OracleComp.sumHandler
            (OracleComp.sumHandler
              (fun _ : M × Hk => ProbComp.eval (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins))
              (fun _ : Z × CT => ProbComp.eval S.sampleKey))
            (fun _ : M => ProbComp.eval S.pke.sampleCoins))
          (fun _ : Bool × M × CT => ProbComp.eval S.sampleKey))
          q (mlkemTotalTables st) := by
  intro q st
  let f {α β : Type} [DecidableEq α] (l : List (α × β)) := RandomOracle.ofList l
  let z {α β : Type} [DecidableEq α] (p : _ → List (α × β)) (u : _ → List (α × β) → _)
      (d : ProbComp β) x m hm := eval_zoom_memoize_map p u d x st id mlkemTotalTables m hm
  rcases q with (((x | x) | x) | x) <;> simp only [mlkemTotalHandler, mlkemTotalTables,
    answer_sum_inl, answer_sum_inr, _root_.PMF.map_comp, Function.comp_def]
  · exact z (·.1.gCache) (fun s c => ({ s.1 with gCache := c }, s.2)) _ x (mlkemSum4 ·
      (f st.1.jCache) (f st.2.gCache) (f st.2.hCache)) fun _ => rfl
  · exact z (·.1.jCache) (fun s c => ({ s.1 with jCache := c }, s.2)) _ x (mlkemSum4
      (f st.1.gCache) · (f st.2.gCache) (f st.2.hCache)) fun _ => rfl
  · exact z (·.2.gCache) (fun s c => (s.1, { s.2 with gCache := c })) _ x (mlkemSum4
      (f st.1.gCache) (f st.1.jCache) · (f st.2.hCache)) fun _ => rfl
  · exact z (·.2.hCache) (fun s c => (s.1, { s.2 with hCache := c })) _ x (mlkemSum4
      (f st.1.gCache) (f st.1.jCache) (f st.2.gCache) ·) fun _ => rfl

open OracleComp RandomOracle _root_.Cslib.StateT in
private theorem mlkemToFoLazyHandlerGen_eq_interpret_total
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK) (dk : ImplicitSK PK SK M) (cStar : CT)
    (prog : OracleComp (MLKEMROResp R K) Bool) :
    OracleComp.interpret (mlkemToFoLazyHandlerGen S H pk dk cStar) prog =
      OracleComp.interpret (mlkemTotalHandler (Hk := Hk) (Z := Z) S)
        (OracleComp.interpret (mlkemTotalProg S H pk dk cStar) prog) := by
  refine (congrArg (interpret · prog) (funext fun q => funext fun st => ?_)).trans
    (interpret_interpret ..).symm
  cases q <;> dsimp only [mlkemToFoLazyHandlerGen, mlkemTotalProg, Scheme.romHandler, romProgram,
    ROQuery.dispatch]
  · split_ifs <;> simp [interpret_bind, interpret_query, mlkemTotalHandler, sumHandler, roHashG,
      roHashH, zoomStateT, StateT.run, bind_apply, map_apply]
  · simp [interpret_query, mlkemTotalHandler, sumHandler, zoomStateT, StateT.run]
  · split_ifs
    · rfl
    · simp only [interpret_map, Scheme.notBotDecaps, Scheme.decapsNotBotM_eq, map_apply]
      cases S.pke.dec dk.sk _
      · simp [interpret_query, sumHandler, mlkemTotalHandler, roHashH, zoomStateT]
      · simp only [interpret_bind, interpret_query, sumHandler, mlkemTotalHandler, roHashG,
          zoomStateT, bind_apply, ← bind_pure_comp, bind_assoc, pure_bind]
        congr 1 with ⟨r, g'⟩
        split_ifs <;> simp [interpret_query, zoomStateT, roHashH, sumHandler]

open OracleComp RandomOracle in
private theorem eval_mlkemToFoLazy_eq_eager
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK) (dk : ImplicitSK PK SK M) (cStar : CT)
    (mStar : M) (rStar : R) (kReal : K) (prog : OracleComp (MLKEMROResp R K) Bool) :
    (ProbComp.eval ((OracleComp.interpret (mlkemToFoLazyHandlerGen S H pk dk cStar) prog).run
        ({ gCache := [], jCache := [] },
          { gCache := [(mStar, rStar)],
            hCache := [((false, mStar, cStar), kReal)] }))).map Prod.fst =
      (secGTable (Hk := Hk) S.pke S.sampleKey).bind fun gAux =>
      (secJTable (Z := Z) S.sampleKey).bind fun jTbl =>
      (pi (Function.update (fun _ : M => ProbComp.eval S.pke.sampleCoins)
        mStar (_root_.PMF.pure rStar))).bind fun G_fo =>
      (pi (Function.update (fun _ : Bool × M × CT => ProbComp.eval S.sampleKey)
        (false, mStar, cStar) (_root_.PMF.pure kReal))).bind fun H_fo =>
        OracleComp.interpret (S.eagerHandler G_fo H_fo dk cStar)
          (OracleComp.interpret (mlkemToFoHandler S.pke.encDet H gAux jTbl pk) prog) := by
  -- Factor through `mlkemTotalHandler` and complete all four lazy tables eagerly.
  rw [mlkemToFoLazyHandlerGen_eq_interpret_total, eval_run_interpret_eq_complete_bind _ _
    mlkemTotalTables (mlkemTotalHandler_answer S)]
  dsimp only [mlkemTotalTables, mlkemSum4, secGTable, secJTable]
  rw [← complete_ofList_singleton (distribution := _) mStar rStar,
    ← complete_ofList_singleton (distribution := _) (false, mStar, cStar) kReal,
    ← complete_empty (distribution := _), ← complete_empty (distribution := _),
    ← ofList_nil, ← bind_complete_sum, ← bind_complete_sum, ← bind_complete_sum]
  congr 1 with T : 1
  -- Decompose the four-way completed table `T` and verify query-by-query agreement.
  have hT : (fun q => _root_.PMF.pure (T q)) =
      sumHandler (sumHandler (sumHandler (fun x => _root_.PMF.pure (T (.inl (.inl (.inl x))))) _)
        _) _ :=
    funext fun x => by rcases x with ((x | x) | x) | x <;> rfl
  rw [hT]
  simp_rw [interpret_interpret]
  refine congrArg (interpret · prog) (funext fun q => ?_)
  cases q <;> dsimp only [mlkemToFoHandler, mlkemTotalProg]
  · split_ifs <;> simp [Scheme.eagerHandler, ROQuery.dispatch]
  · simp
  · split_ifs with hc
    · simp [hc, Scheme.eagerHandler, ROQuery.dispatch]
    · simp only [hc, ↓reduceIte, interpret_map, interpret_query, Scheme.eagerHandler,
        ROQuery.dispatch, Scheme.decapsNotBotM_eq, Scheme.decapsNotBot_eq, decT_eq, encT]
      cases S.pke.dec dk.sk _ with
      | none => simp [interpret_query]
      | some m' =>
        simp only [interpret_bind, interpret_query, sumHandler, monad_bind_eq_bind,
          _root_.PMF.pure_bind]
        split_ifs with hre <;> simp [hre, interpret_query]

end TotalCompletion

/-! ### Equivalence of the word-level and typed FO reductions -/

section AsymptoticBridge

variable {P : WordPKE} {H : ℕ → List Bool → List Bool} {hkLen seedLen keyLen : ℕ → ℕ}

private theorem eval_play_mlkemToFo_eq_eager
    {n : ℕ} [Fintype (P.Ciphertext n)] {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ)
    (b : Bool) :
    ProbComp.eval
      ((mlkemToFoAdversary (P.finitePKE n).encDet (P.finitePKE n).sampleCoins
        (ProbComp.uniform (BitString (keyLen n))) (fun pk => BitString.ofList _ (H n pk))
        (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n)).play
        (P.finiteScheme keyLen n).roIndCcaGame b) =
      (ProbComp.eval
        (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).coins).bind
        fun ω =>
      (ProbComp.eval (P.finiteScheme keyLen n).keyGenNotBot).bind fun ⟨pk, dk⟩ =>
      (secGTable (P.finitePKE n) (P.finiteScheme keyLen n).sampleKey).bind fun gAux =>
      (secJTable (P.finiteScheme keyLen n).sampleKey).bind fun jTbl =>
      (P.finiteScheme keyLen n).coinTable.bind fun G_fo =>
      ((P.finiteScheme keyLen n).keyTable
        (Bool × BitString (P.msgLen n) × P.Ciphertext n)).bind fun H_fo =>
      (ProbComp.eval (P.finiteScheme keyLen n).sampleMsg).bind fun mStar =>
      (ProbComp.eval (P.finiteScheme keyLen n).sampleKey).bind fun kRand =>
        OracleComp.interpret
          ((P.finiteScheme keyLen n).eagerHandler G_fo H_fo dk
            ((P.finitePKE n).encDet pk mStar (G_fo mStar)))
          (OracleComp.interpret
            (mlkemToFoHandler (P.finitePKE n).encDet (fun pk => BitString.ofList _ (H n pk))
              gAux jTbl pk)
            ((mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).run ω
              ⟨pk, (P.finitePKE n).encDet pk mStar (G_fo mStar),
                if b then kRand else H_fo (false, mStar,
                  (P.finitePKE n).encDet pk mStar (G_fo mStar))⟩)) := by
  rw [RandomizedROAdversary.play, ProbComp.eval_bind]
  simp_rw [(P.finiteScheme keyLen n).eval_roIndCcaGame_eq_eagerIndCcaGame]
  dsimp only [mlkemToFoAdversary, Scheme.eagerIndCcaGame, Scheme.encapsNotBot,
    Scheme.encapsBot, encT, secGTable, secJTable]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, _root_.PMF.bind_bind, _root_.PMF.pure_bind,
    monad_bind_eq_bind]
  peel_binds ω pkdk
  rcases pkdk with ⟨pk, dk⟩
  rw [← pi_map_comp_equiv _ (Fintype.equivFin _), ← ProbComp.eval_replicateFin, _root_.PMF.bind_map]
  congr 1 with gAux : 1
  dsimp only [Function.comp_def]
  rw [← pi_map_comp_equiv _ (Fintype.equivFin _), ← ProbComp.eval_replicateFin, _root_.PMF.bind_map]
  rfl

private noncomputable def mlkemFunctionOracleComposed (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (dkWord : ImplicitSK (List Bool) (List Bool) (List Bool)) (cStar : P.Ciphertext n)
    (ch : List Bool) (q : MLKEMWordOp × List Bool)
    (st : WMLKEMCache × WFOCache) :
    ProbComp (List Bool × (WMLKEMCache × WFOCache)) := do
  let ((out, s1'), s2') ← (OracleComp.interpret (OracleComp.sumHandler
    (fun k => StateT.lift (ProbComp.unifFin k))
    (P.ccaFunctionOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val))
    (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch) q st.1)).run st.2
  return (out, (s1', s2'))

private theorem eval_mlkemToFoWordAdversary_eq_runWith {n : ℕ}
    {A : ℕ → List Bool → FunctionOracleComp MLKEMWordOp Bool}
    (dkWord : ImplicitSK (List Bool) (List Bool) (List Bool)) (cStar : P.Ciphertext n)
    (ch : List Bool) (roInit : WFOCache) :
    (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbComp.unifFin k))
        (P.ccaFunctionOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val))
        (mlkemToFoWordAdversary P H hkLen seedLen keyLen A n ch)).run roInit)).map Prod.fst =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval (mlkemFunctionOracleComposed P H hkLen seedLen keyLen n dkWord
          cStar ch q st))
        (A n ch) ({}, roInit)).map Prod.fst := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  simp only [mlkemToFoWordAdversary, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  rw [ProbOracleComp.runWith_run_interpret]
  dsimp only [mlkemFunctionOracleComposed]
  simp only [ProbOracleComp.eval_run_interpret_eq_runWith, pmf_norm, _root_.PMF.map,
    Function.comp_def]
  rfl

private theorem eval_run_mlkemToFoWord_eq
    (hHlen : ∀ n pk, (H n pk).length = hkLen n) {n : ℕ}
    [Fintype (P.Ciphertext n)] {A : ℕ → List Bool → FunctionOracleComp MLKEMWordOp Bool}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp)
    (c d keyC keyD : ℕ)
    (hreplay : MLKEMReplays P hkLen seedLen keyLen n A machine c d keyC keyD) (b : Bool)
    {pk sk : List Bool} (hkeys : (pk, sk) ∈ (ProbComp.eval (P.keyGen n)).support)
    (hfit' : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (fallback mStar : BitString (P.msgLen n)) (rStar : BitString (P.coinLen n))
    (kReal kRand : BitString (keyLen n)) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (P.ccaFunctionOracle keyLen n (P.decapsNotBot keyLen n ⟨sk, pk, List.ofFn fallback⟩)
          ((P.finitePKE n).encDet pk mStar rStar).val))
      (mlkemToFoWordAdversary P H hkLen seedLen keyLen A n
        (Encryption.encKEMChallenge (pk, if b = true then List.ofFn kRand else List.ofFn kReal,
          ((P.finitePKE n).encDet pk mStar rStar).val)))).run
      (WordPKE.cacheRep P keyLen n ⟨[(mStar, rStar)],
        [((false, mStar, (P.finitePKE n).encDet pk mStar rStar), kReal)]⟩))).bind
      (fun p => _root_.PMF.pure p.1) =
    (ProbComp.eval
      (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).coins).bind
      fun ω =>
    (secGTable (P.finitePKE n) (P.finiteScheme keyLen n).sampleKey).bind fun gAux =>
    (secJTable (P.finiteScheme keyLen n).sampleKey).bind fun jTbl =>
    (pi (Function.update
      (fun _ : BitString (P.msgLen n) => ProbComp.eval (P.finiteScheme keyLen n).pke.sampleCoins)
      mStar (_root_.PMF.pure rStar))).bind fun G_fo =>
    (pi (Function.update
      (fun _ : Bool × BitString (P.msgLen n) × P.Ciphertext n =>
        ProbComp.eval (P.finiteScheme keyLen n).sampleKey)
      (false, mStar, (P.finitePKE n).encDet pk mStar rStar)
      (_root_.PMF.pure kReal))).bind fun H_fo =>
      OracleComp.interpret
        ((P.finiteScheme keyLen n).eagerHandler G_fo H_fo ⟨sk, pk, fallback⟩
          ((P.finitePKE n).encDet pk mStar rStar))
        (OracleComp.interpret
          (mlkemToFoHandler (P.finitePKE n).encDet (fun pk => BitString.ofList _ (H n pk))
            gAux jTbl pk)
          ((mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).run ω
            ⟨pk, (P.finitePKE n).encDet pk mStar rStar, if b then kRand else kReal⟩)) := by
  let cStar := (P.finitePKE n).encDet pk mStar rStar
  let kCh := if b = true then kRand else kReal
  let ch := Encryption.encKEMChallenge (pk, List.ofFn kCh, cStar.val)
  change (_root_.PMF.map Prod.fst _ = _)
  rw [← apply_ite List.ofFn]
  -- Invoke `hreplay` on the represented product cache `(mlkemCacheRep, WordPKE.cacheRep)`.
  have hmem : (ch, ()) ∈ (ProbComp.eval (P.challengeWords keyLen n)).support := by
    simpa only [ch, cStar, WordPKE.finitePKE, WordPKE.toCiphertext_val
      (hfit' (List.ofFn mStar) (List.ofFn rStar) (by simp) (by simp))] using
      WordPKE.mem_support_challengeWords hkeys mStar rStar kCh
  have hrep := hreplay pk cStar kCh hmem (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n)
    (WordPKE.cacheRep P keyLen n)) (mlkemToFoLazyHandler P hkLen seedLen keyLen n
    (fun p => BitString.ofList _ (H n p)) pk ⟨sk, pk, fallback⟩ cStar)
    (mlkemFunctionOracleComposed P H hkLen seedLen keyLen n ⟨sk, pk, List.ofFn fallback⟩ cStar ch)
    (represents_mlkemToFoWordComposed P hkLen seedLen keyLen n H pk ⟨sk, pk, fallback⟩ hfit' rfl
      (hHlen n pk) cStar kCh)
    ({ gCache := [], jCache := [] }, ⟨[(mStar, rStar)], [((false, mStar, cStar), kReal)]⟩)
  rw [mlkemToFoLazyHandler] at hrep
  -- Rewrite the word run through `eval_mlkemToFoWordAdversary_eq_runWith`, then complete lazily.
  rw [eval_mlkemToFoWordAdversary_eq_runWith ⟨sk, pk, List.ofFn fallback⟩ cStar ch]
  erw [hrep, _root_.PMF.map_bind]
  congr 1 with ω : 1
  rw [_root_.PMF.map_comp]
  exact eval_mlkemToFoLazy_eq_eager (P.finiteScheme keyLen n) (fun p => BitString.ofList _ (H n p))
    pk ⟨sk, pk, fallback⟩ cStar mStar rStar kReal _

open WordPKE ProbComp Scheme in
private theorem eval_romIndCcaGameWord_mlkemToFo_eq (hfit : P.CiphertextFits)
    (hHlen : ∀ n pk, (H n pk).length = hkLen n) {n : ℕ} [Fintype (P.Ciphertext n)]
    {A : ℕ → List Bool → FunctionOracleComp MLKEMWordOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ)
    (hreplay : MLKEMReplays P hkLen seedLen keyLen n A machine c d keyC keyD) (b : Bool) :
    ProbComp.eval (P.romIndCcaGameWord keyLen (mlkemToFoWordAdversary P H hkLen seedLen keyLen A)
        b n) =
      ProbComp.eval ((mlkemToFoAdversary (P.finitePKE n).encDet (P.finitePKE n).sampleCoins
        (ProbComp.uniform (BitString (keyLen n))) (fun pk => BitString.ofList (hkLen n) (H n pk))
        (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n)).play
        (P.finiteScheme keyLen n).roIndCcaGame b) := by
  -- Expand both games and peel off key generation, fallback seed, and encapsulation setup.
  rw [eval_play_mlkemToFo_eq_eager machine c d keyC keyD b]
  unfold romIndCcaGameWord romIndCcaExperimentWord WordPKE.keyGenNotBot Scheme.keyGenNotBot
    scheme toExplicitCoin
  simp only [finiteScheme_pke, finitePKE_keyGen, finiteScheme_sampleMsg, BitString.eval_sampleList,
    BitString.uniformList_eq_map_ofFn, pmf_norm, Function.comp_def]
  rw [PMF.bind_comm (eval (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD
    n).coins)]
  peel_binds p fallback
  rcases p with ⟨pk, sk⟩
  have hfit' := hfit n pk sk p_mem
  simp only [eval_run_withRO_encaps (P := P) (keyLen := keyLen) hfit', pmf_norm]
  simp_rw [eval_run_mlkemToFoWord_eq hHlen machine c d keyC keyD hreplay b p_mem hfit']
  peel_binds mStar ω gAux jTbl
  -- Fold the programmed challenge entries `(mStar, rStar)` and `(false, mStar, cStar)` back into
  -- full product tables `G_fo` and `H_fo` via `bind_pi_update`.
  dsimp only [finiteScheme, finiteScheme_pke, finiteScheme_sampleKey, coinTable, keyTable]
  let enc r := (P.finitePKE n).encDet pk mStar r
  refine (congrArg _ (funext fun rStar => ?_)).trans (bind_pi_update (fun _ => eval
    (P.finitePKE n).sampleCoins) mStar fun rStar G_fo => (pi fun _ => eval (uniform (BitString
    (keyLen n)))).bind fun H_fo => (eval (uniform (BitString (keyLen n)))).bind fun kRand =>
    OracleComp.interpret ((P.finiteScheme keyLen n).eagerHandler G_fo H_fo ⟨sk, pk, fallback⟩
      (enc rStar)) (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet
      (fun p => BitString.ofList _ (H n p)) gAux jTbl pk) ((mlkemSavedCoinAdversary P hkLen
      seedLen keyLen machine c d keyC keyD n).run ω
      ⟨pk, enc rStar, if b then kRand else H_fo (false, mStar, enc rStar)⟩)))
  pmf_hoist (pi (Function.update (fun _ => eval (P.finitePKE n).sampleCoins) mStar
    (_root_.PMF.pure rStar)))
  congr 1 with G_fo : 1
  conv_lhs =>
    enter [2, kReal]
    rw [PMF.bind_comm]
  exact bind_pi_update (fun _ => eval (uniform (BitString (keyLen n)))) (false, mStar, enc _) _

private theorem mlkem_advantage_word_le (hfit : P.CiphertextFits)
    (hHlen : ∀ n pk, (H n pk).length = hkLen n) (n : ℕ) [Finite (P.Ciphertext n)]
    {A : ℕ → List Bool → FunctionOracleComp MLKEMWordOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ)
    (hreplay : MLKEMReplays P hkLen seedLen keyLen n A machine c d keyC keyD) :
    ((Game.advantage
        (ProbComp.eval (mlkemRomIndCcaGameWord P H hkLen seedLen keyLen A false n))
        (ProbComp.eval (mlkemRomIndCcaGameWord P H hkLen seedLen keyLen A true n)) : ℝ≥0) : ℝ) ≤
      (((Game.advantage
        (ProbComp.eval (P.romIndCcaGameWord keyLen
          (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) false n))
        (ProbComp.eval (P.romIndCcaGameWord keyLen
          (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) true n)) +
        2 * (savedCoinBudget c d keyC keyD n : ℝ≥0) * ((2 : ℝ≥0) ^ seedLen n)⁻¹ +
        2 * (savedCoinBudget c d keyC keyD n : ℝ≥0) * ((2 : ℝ≥0) ^ P.msgLen n)⁻¹ : ℝ≥0) : ℝ)) := by
  let : Fintype (P.Ciphertext n) := Fintype.ofFinite _
  -- Apply the concrete one-hop FO bound to the saved-coin replay adversary.
  have hq_t := mlkemSavedCoinAdversary_queryBounds P hkLen seedLen keyLen machine c d keyC keyD n
  have hAdv := mlkemTransform_indCcaRomAdvantage_le_fo (P.finitePKE n)
    (ProbComp.uniform (BitString (P.msgLen n))) (ProbComp.uniform (BitString (seedLen n)))
    (ProbComp.uniform (BitString (keyLen n)))
    (fun pk => BitString.ofList (hkLen n) (H n pk))
    (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n) hq_t
    (pMsg := ((2 : ℝ≥0) ^ P.msgLen n)⁻¹) (fun m => by
      simp [ProbComp.eval_uniform, Fintype.card_pi, Fintype.card_bool])
    (pSeed := ((2 : ℝ≥0) ^ seedLen n)⁻¹) (fun z => by
      simp [ProbComp.eval_uniform, Fintype.card_pi, Fintype.card_bool])
  have hscheme : P.finiteScheme keyLen n =
      ⟨P.finitePKE n, ProbComp.uniform (BitString (P.msgLen n)),
        ProbComp.uniform (BitString (keyLen n))⟩ := rfl
  -- Transport both typed games back to their word-level counterparts.
  dsimp only [mlkemIndCcaRomAdvantage, Scheme.indCcaRomAdvantage, Experiment.advantage] at hAdv
  rw [← hscheme] at hAdv
  rw [← eval_mlkemRomIndCcaGameWord_eq hfit hHlen machine c d keyC keyD hreplay false,
    ← eval_mlkemRomIndCcaGameWord_eq hfit hHlen machine c d keyC keyD hreplay true,
    ← eval_romIndCcaGameWord_mlkemToFo_eq hfit hHlen machine c d keyC keyD hreplay false,
    ← eval_romIndCcaGameWord_mlkemToFo_eq hfit hHlen machine c d keyC keyD hreplay true] at hAdv
  push_cast
  exact hAdv

end AsymptoticBridge

/-! ### Asymptotic classical-ROM IND-CCA2 security theorems -/

/-- **Word-level classical-ROM IND-CCA2 security of `MLKEMTransform` (original).**

For any efficient `WordPKE` that is `WordPKE.INDCPA` and negligibly `δ`-correct, `MLKEMTransform`
is classical-ROM IND-CCA2 secure (`MLKEMROMINDCCA`) in the word-level `(G, J)` RO model where
`G` outputs `(K, r)` directly on framed pairs `encMLKEMPair`, `J` acts on `encMLKEMPair`, and
`H` is a fixed polytime function with `(H n pk).length = hkLen n` (after
`[HofheinzHoevelmannsKiltz2017]` §3 and `[NISTFIPS203]` §6–§7; #5204). -/
theorem mlkem_rom_indcca2_of_indCPA {P : WordPKE} (hcpa : P.INDCPA) (hP : P.IsEfficient)
    (hfit : P.CiphertextFits) {H : ℕ → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : ℕ × List Bool => H p.1 p.2)
      (encProd encUnary encBits) encBits)
    {hkLen seedLen keyLen : ℕ → ℕ} (hHlen : ∀ n pk, (H n pk).length = hkLen n)
    (hseed : ComputableInPolyTime seedLen encUnary encUnary)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {δ : ℕ → ℝ≥0} (hδ : P.DeltaCorrect δ) (hδneg : Negligible δ)
    (hmsgNeg : Negligible fun n => ((2 : ℝ≥0) ^ P.msgLen n)⁻¹)
    (hseedNeg : Negligible fun n => ((2 : ℝ≥0) ^ seedLen n)⁻¹) :
    MLKEMROMINDCCA P H hkLen seedLen keyLen := by
  intro A hA
  -- Certify polytime `hkLen`, extract saved-coin replay, and apply `FO-notbot` ROM IND-CCA2.
  have hhk : ComputableInPolyTime hkLen encUnary encUnary :=
    (by fun_prop : ComputableInPolyTime (fun n => (H n []).length) encUnary encUnary).of_enc_eq
      fun n => congrArg encUnary (hHlen n []).symm
  obtain ⟨k, Control, _, machine, c, d, keyC, keyD, hreplay⟩ :=
    exists_mlkemSavedCoins hP hkeyLen hkLen seedLen hA
  have hfoNeg : Negligible (fun n => Game.advantage
      (ProbComp.eval (P.romIndCcaGameWord keyLen
        (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) false n))
      (ProbComp.eval (P.romIndCcaGameWord keyLen
        (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) true n))) :=
    (WordPKE.INDCPA.romINDCCA hcpa hP hkeyLen hfit hδ hδneg hmsgNeg)
      (mlkemToFoWordAdversary P H hkLen seedLen keyLen A)
      (isOraclePPT_mlkemToFoWordAdversary hP hH hhk hseed hkeyLen hA)
  -- Combine the FO advantage with the polynomial-query seed and message guessing terms.
  let q := savedCoinBudget c d keyC keyD
  have hqPoly : PolynomiallyBounded q := polynomiallyBounded_savedCoinBudget c d keyC keyD
  have hbound : Negligible fun n =>
      (Game.advantage
        (ProbComp.eval (P.romIndCcaGameWord keyLen
          (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) false n))
        (ProbComp.eval (P.romIndCcaGameWord keyLen
          (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) true n)) +
        2 * (q n : ℝ≥0) * ((2 : ℝ≥0) ^ seedLen n)⁻¹ +
        2 * (q n : ℝ≥0) * ((2 : ℝ≥0) ^ P.msgLen n)⁻¹) := by
    negligible
  negligible using fun n =>
    @mlkem_advantage_word_le P H hkLen seedLen keyLen hfit hHlen n inferInstance
      A k Control machine c d keyC keyD (hreplay n)

/-- **Asymptotic classical-ROM IND-CCA2 step for `MLKEMTransform` over idealized `kpke P`**: for
any polynomial-time K-PKE parameter family `P` satisfying the two `DecisionModuleLWEWith`
assumptions, exponential message and seed spaces, and linear-exponent Hoeffding noise budgets, the
coefficient-word `MLKEMTransform` family over `kpke P` is classical-ROM IND-CCA2 secure
(`MLKEMROMINDCCA`).

This is an intermediate classical-ROM result over the idealized fair-coin / unseeded-matrix scheme
`kpke P`, leaving seeded `PRF`/`XOF` key expansion (#5293) and `ByteEncode`/input-validation checks
(#5204) as follow-up work. -/
theorem mlkemTransform_kpkeIdealCoins_romINDCCA_of_decisionModuleLWEWith {P : ℕ → Params}
    [∀ κ, NeZero (P κ).q] (hP : ComputableInPolyTime P encUnary encParams)
    (hkey : DecisionModuleLWEWith (fun κ => (P κ).k) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁)
      (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁))
    (hct : DecisionModuleLWEWith (fun κ => (P κ).k + 1) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁)
      (fun κ => cbdLaw ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂))
    {B : ℕ → ℕ} {B₁ B₂ : ℕ → ℝ}
    (hB : ∀ κ, 4 * B κ + 2 < (P κ).q)
    (hsum : ∀ κ, B₁ κ + B₂ κ + (P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).dv + 1)) ≤ B κ)
    (hB₁ : ∀ κ, 0 < B₁ κ) (hB₂ : ∀ κ, 0 < B₂ κ)
    (htail1 : ∀ κ, (P κ).k * (P κ).n * (P κ).η₁ * (P κ).η₁ ≠ 0 →
      (κ : ℝ) ≤ B₁ κ ^ 2 / ((P κ).k * (P κ).n * (P κ).η₁ * (P κ).η₁ ^ 2))
    (htail2 : ∀ κ,
      (P κ).k * (P κ).n * (P κ).η₁ * ((P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).du + 1))) ≠ 0 →
      (κ : ℝ) ≤ B₂ κ ^ 2 /
        ((P κ).k * (P κ).n * (P κ).η₁ * ((P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).du + 1))) ^ 2))
    {H : ℕ → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : ℕ × List Bool => H p.1 p.2)
      (encProd encUnary encBits) encBits)
    {hkLen seedLen keyLen : ℕ → ℕ} (hHlen : ∀ n pk, (H n pk).length = hkLen n)
    (hseed : ComputableInPolyTime seedLen encUnary encUnary)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hmsgNeg : Negligible fun κ => ((2 : ℝ≥0) ^ (P κ).n)⁻¹)
    (hseedNeg : Negligible fun κ => ((2 : ℝ≥0) ^ seedLen κ)⁻¹) :
    MLKEMROMINDCCA (kpke P) H hkLen seedLen keyLen :=
  have ⟨hδ, hδneg⟩ := mlkem_family_deltaCorrect_negligible hP hB hsum hB₁ hB₂ htail1 htail2
  mlkem_rom_indcca2_of_indCPA (indCPA_kpkeIdealCoins_of_decisionModuleLWEWith hP hkey hct)
    (kpke_isEfficient hP) (kpke_ciphertextFits P) hH hHlen hseed hkeyLen hδ hδneg
    hmsgNeg hseedNeg

end Cslib.Crypto.MLKEM
