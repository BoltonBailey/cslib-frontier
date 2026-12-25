/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.DHPSI.Security.Defs
import CslibFrontier.Crypto.Protocols.DHPSI.Security.Hybrid
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT

/-!
# Protocol-specific hybrid bridges for 2-message and 3-message `DH-PSI` security

Instantiates the shared chronological DDH hybrid engine
(`CslibFrontier.Crypto.Protocols.DHPSI.Security.Hybrid`) to prove adaptive ROM semi-honest
security for all four word-level `DH-PSI` corruption models:

* `Client2` and `Server3` share a single parameterized peer-role bridge (`DHPSIPeerRole`) covering
  guess-input assembly, hybrid specification, top-hybrid alignment, ideal-world uniformity, and the
  four-step negligibility reduction.
* `Client3` follows deterministically from `Client2` via `dhpsiClient2To3Env` and a single
  collision-free finalization hop.
* `Server2` instantiates the hybrid engine with `keepQueries := []` and `randQueries := A₀`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhpsiClient2Secure`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhpsiClient3Secure`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhpsiServer2Secure`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhpsiServer3Secure`: adaptive ROM semi-honest security
  for 2-message and 3-message client and server corruption under DDH with polynomially bounded
  group descriptions.
-/

public section

namespace Cslib.Crypto.Protocols.DHPSI

open Cslib.Probability Cslib.RandomOracle Turing.MultiTapeTM OracleComp
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Shared view builders and game-hop combinators -/

section BridgeHelpers

variable (F : DecodablePrimeOrderGroupFamily)

private noncomputable abbrev dhpsiCanonQuery (d : F.Desc) (X : List (List Bool)) :
    FunctionOracleComp Unit (List (List Bool × List Bool)) :=
  dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords X)

private noncomputable abbrev dhpsiExpectedInvOrder (setup : ℕ → PMF F.Desc) (n : ℕ) : ℝ≥0 :=
  (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal

private noncomputable abbrev dhpsiRealMsg1 (d : F.Desc) (α : ℕ)
    (hA : List (List Bool × List Bool)) : List (List Bool) :=
  (dhpsiBlindWords F d α (hA.map Prod.snd)).getD []

private noncomputable abbrev dhpsiRealResp (d : F.Desc) (α β : ℕ)
    (hA hB : List (List Bool × List Bool)) : DHPSIServerResponseWord :=
  ((dhpsiDoubleBlindWords F d β (dhpsiRealMsg1 F d α hA)).bind fun echoed =>
    (dhpsiBlindWords F d β (hB.map Prod.snd)).map (DHPSIServerResponseWord.mk echoed)).getD
    ⟨[], []⟩

private noncomputable abbrev dhpsiSimResp (d : F.Desc) (α β : ℕ)
    (hA hB : List (List Bool × List Bool)) : DHPSIServerResponseWord :=
  ⟨dhpsiSimDoubleBlindWords F d β (dhpsiSimBlindWords F d α (hA.map Prod.snd)),
    dhpsiSimBlindWords F d β (hB.map Prod.snd)⟩

private theorem runWith_freeMPure {Query : Type} {spec : Query → Type} {State : Type}
    {α : Type} (oracle : (q : Query) → State → PMF (spec q × State)) (a : α) (s : State) :
    ProbOracleComp.runWith oracle (PFunctor.FreeM.pure a) s = PMF.pure (a, s) :=
  OracleComp.runWith_pure _ _ _

private theorem pmf_bind_snd {α β γ : Type} (μ : PMF (α × β)) (k : β → PMF γ) :
    (μ.bind fun p => k p.2) = (μ.map Prod.snd).bind k := by
  simp [PMF.bind_map, Function.comp_def]

private theorem choose_two_le_sq (k : ℕ) : k.choose 2 ≤ k * k := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))

private theorem negligible_expected_inv_order_mul {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup) {C : ℕ → ℕ} (hC : PolynomiallyBounded C) :
    Negligible fun n => (C n : ℝ≥0) * dhpsiExpectedInvOrder F setup n :=
  hDDH.negligible_expected_inv_order.polynomiallyBounded_mul hC

private noncomputable def dhpsiBuildInter (Desc : Type) (in' : DHPSIBuildInput Desc) :
    List (List Bool) :=
  dhpsiCanonInter (dhpsiCanonWords in'.choice.clientSet) (dhpsiCanonWords in'.choice.serverSet)

@[fun_prop] private theorem computableInPolyTime_dhpsiBuildInter :
    ComputableInPolyTime (dhpsiBuildInter F.Desc)
      (encDHPSIBuildInput F.Desc F.encDesc) (encList encBits) := by
  polytime [dhpsiBuildInter]

private noncomputable def dhpsiBuildReplayDouble (in' : DHPSIBuildInput F.Desc) :
    List DHPSIDoubleBlindedWord :=
  let msg :=
    dhpsiSimBlindWords F in'.groupParameters in'.localExp (in'.keepEntries.map fun e => e.2.1)
  let pairs := in'.keepEntries.map fun e =>
    (⟨dhpsiSimBlindWord F in'.groupParameters in'.localExp e.2.1, e.2.2.2⟩ : DHPSIDoubleBlindedWord)
  dhpsiReplayDoubleBlind pairs (dhpsiCanonWords msg)

@[fun_prop] private theorem computableInPolyTime_dhpsiBuildReplayDouble :
    ComputableInPolyTime (dhpsiBuildReplayDouble F)
      (encDHPSIBuildInput F.Desc F.encDesc) encDHPSIDoubleBlindedWords := by
  polytime [dhpsiBuildReplayDouble]

private noncomputable def dhpsiBuildMixedWords (Desc : Type) (in' : DHPSIBuildInput Desc) :
    List (List Bool) :=
  let inter := dhpsiBuildInter Desc in'
  let interBlinded :=
    (in'.keepEntries.filter fun e => decide (e.1 ∈ inter)).map fun e => e.2.2.1
  dhpsiCanonWords (interBlinded ++ in'.randWords)

@[fun_prop] private theorem computableInPolyTime_dhpsiBuildMixedWords :
    ComputableInPolyTime (dhpsiBuildMixedWords F.Desc)
      (encDHPSIBuildInput F.Desc F.encDesc) (encList encBits) := by
  polytime [dhpsiBuildMixedWords]

private theorem dhpsiBuildReplayDouble_eq (n : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    (ch : DHPSIChoice) (exp : ℕ) (hX : List (List Bool × List Bool))
    (randWords : List (List Bool)) :
    dhpsiBuildReplayDouble F ⟨n, d, ch, exp, dhpsiHybridKeepEntries F d a exp hX, randWords⟩ =
      dhpsiSimDoubleBlindWords F d a.val (dhpsiSimBlindWords F d exp (hX.map Prod.snd)) := by
  dsimp only [dhpsiBuildReplayDouble, dhpsiHybridKeepEntries]
  have hks : (hX.map fun p => (p.1, p.2, dhpsiSimBlindWord F d a.val p.2,
      dhpsiSimBlindWord F d (exp * a.val) p.2)).map (fun e => e.2.1) = hX.map Prod.snd := by
    simp [List.map_map, Function.comp_def]
  have hfn : (fun e : List Bool × List Bool × List Bool × List Bool =>
      (⟨dhpsiSimBlindWord F d exp e.2.1, e.2.2.2⟩ : DHPSIDoubleBlindedWord)) =
      fun (_, h, _, db) => ⟨dhpsiSimBlindWord F d exp h, db⟩ := funext fun ⟨_, _, _, _⟩ => rfl
  rw [hks, hfn]
  exact dhpsiReplayDoubleBlind_keepEntries_eq F d exp a.val hX

private theorem dhpsiBuildMixedWords_eq (n : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    (ch : DHPSIChoice) (exp : ℕ) (hX : List (List Bool × List Bool))
    (randWords : List (List Bool)) :
    dhpsiBuildMixedWords F.Desc ⟨n, d, ch, exp, dhpsiHybridKeepEntries F d a exp hX, randWords⟩ =
      dhpsiCanonWords (dhpsiSimBlindWords F d a.val ((hX.filter fun p =>
        decide (p.1 ∈ dhpsiCanonInter ch.clientSet ch.serverSet)).map Prod.snd) ++ randWords) := by
  dsimp only [dhpsiBuildMixedWords, dhpsiHybridKeepEntries, dhpsiBuildInter, dhpsiSimBlindWords]
  simp only [dhpsiCanonInter_canon_left, dhpsiCanonInter_canon_right]
  rw [List.filter_map, List.map_map, List.map_map]
  exact (dhpsiCanonWords_append_left _ randWords).symm

private theorem dhpsiBuildMixedWords_eq_blindWords_map_lookup (n : ℕ) (d : F.Desc)
    (a : ZMod (F.order d)) (ch : DHPSIChoice) (exp : ℕ)
    (keepSet peerSet : List (List Bool)) {hPairs : List (List Bool × List Bool)}
    {st₁ st₂ : List ((Unit × List Bool) × List Bool)}
    (hAfst : hPairs.map Prod.fst = dhpsiCanonWords keepSet)
    (hAmem : ∀ p ∈ hPairs, (((), p.1), p.2) ∈ st₁)
    (hinv₂ : dhpsiROInv F d st₂) (hsub : ∀ e ∈ st₁, e ∈ st₂)
    (hinter : dhpsiCanonInter ch.clientSet ch.serverSet = dhpsiCanonInter keepSet peerSet) :
    dhpsiBuildMixedWords F.Desc ⟨n, d, ch, exp, dhpsiHybridKeepEntries F d a exp hPairs,
      (dhpsiCanonDiff (dhpsiCanonWords peerSet) (dhpsiCanonWords keepSet)).map fun y =>
        dhpsiSimBlindWord F d a.val ((st₂.lookup ((), y)).getD [])⟩ =
      dhpsiSimBlindWords F d a.val
        ((dhpsiCanonWords peerSet).map fun y => (st₂.lookup ((), y)).getD []) := by
  rw [dhpsiBuildMixedWords_eq F n d a ch exp hPairs _,
    dhpsiBlindWords_eq_inter_diff F d a.val (fun y => (st₂.lookup ((), y)).getD []) keepSet peerSet]
  dsimp only [dhpsiSimBlindWords]
  rw [dhpsiCanonWords_append_left, dhpsiCanonWords_append_left, hinter]
  have hfilt : ((hPairs.filter fun p => decide (p.1 ∈ dhpsiCanonInter keepSet peerSet)).map
        Prod.snd).map (dhpsiSimBlindWord F d a.val) =
      (((dhpsiCanonWords keepSet).filter fun x =>
        decide (x ∈ dhpsiCanonInter keepSet peerSet)).map fun y =>
        (st₂.lookup ((), y)).getD []).map (dhpsiSimBlindWord F d a.val) := by
    rw [← hAfst, List.filter_map, List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_apply]
    rw [(List.lookup_eq_some_iff_mem hinv₂.1).mpr (hsub _ (hAmem p (List.mem_filter.mp hp).1)),
      Option.getD_some]
  rw [hfilt]

private noncomputable def dhpsiPrefixGameD {V : Type} (Z : DHPSIEnvironment F.Desc V)
    (mkIn : DHPSIChoice → List (List Bool × List Bool) → List (List Bool × List Bool) →
      ℕ → ℕ → DHPSIGuessInput F.Desc V) (n : ℕ) (d : F.Desc) : Game :=
  (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiPrefixComp F Z.choose true n d) []).bind
    fun p => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (Z.guess (mkIn p.1.1 p.1.2.1 p.1.2.2 α β)) p.2).map Prod.fst

private theorem dhpsiRound2_eq_prefixGameD {V : Type} (Z : DHPSIEnvironment F.Desc V)
    (n : ℕ) (d : F.Desc)
    (mkIn : DHPSIChoice → List (List Bool × List Bool) → List (List Bool × List Bool) →
      ℕ → ℕ → DHPSIGuessInput F.Desc V) :
    ((ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []).bind fun p =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
          (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiCanonQuery F d p.1.clientSet) p.2).bind
            fun q => (ProbOracleComp.runWith (dhpsiROOracle F d)
              (dhpsiCanonQuery F d p.1.serverSet) q.2).bind fun r =>
                (ProbOracleComp.runWith (dhpsiROOracle F d)
                  (Z.guess (mkIn p.1 q.1 r.1 α β)) r.2).map Prod.fst) =
      dhpsiPrefixGameD F Z mkIn n d := by
  unfold dhpsiPrefixGameD dhpsiPrefixComp
  simp only [↓reduceIte, runWith_norm, pmf_norm]
  pmf_swap

private theorem dhpsiPrefixGameD_advantage_noCol_le {V : Type}
    (Z : DHPSIEnvironment F.Desc V) {q_pre : ℕ} (n : ℕ) (d : F.Desc)
    (hq : (dhpsiPrefixComp F Z.choose true n d).IsQueryBounded q_pre)
    (mkIn₁ mkIn₂ : DHPSIChoice → List (List Bool × List Bool) →
      List (List Bool × List Bool) → ℕ → ℕ → DHPSIGuessInput F.Desc V)
    (heq : ∀ {ch hA hB st₂ α β},
      ((ch, hA, hB), st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiPrefixComp F Z.choose true n d) []).support →
      ¬ HasOutputCollision st₂ →
      ¬ dhpsiHasZeroOutput F d st₂ →
      α ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support →
      β ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support →
      mkIn₁ ch hA hB α β = mkIn₂ ch hA hB α β) :
    Game.advantage (dhpsiPrefixGameD F Z mkIn₁ n d) (dhpsiPrefixGameD F Z mkIn₂ n d) ≤
      ((q_pre + 1).choose 2 : ℝ≥0) / F.order d := by
  unfold dhpsiPrefixGameD
  refine advantage_bind_noCollision_le F d (dhpsiPrefixComp F Z.choose true n d) hq
    (fun r st => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
        (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess (mkIn₁ r.1 r.2.1 r.2.2 α β)) st).map
          Prod.fst)
    (fun r st => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
        (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess (mkIn₂ r.1 r.2.1 r.2.2 α β)) st).map
          Prod.fst)
    fun ⟨ch, hA, hB⟩ st₂ hmem hnc hnz =>
      Probability.PMF.bind_congr_on_support _ _ _ fun α hα =>
        Probability.PMF.bind_congr_on_support _ _ _ fun β hβ => by rw [heq hmem hnc hnz hα hβ]

private theorem advantage_choose_bind_unitExp_uniform_le_of_eq (G₁ G₂ : Game)
    (n : ℕ) (d : F.Desc) (choose : ℕ → F.Desc → FunctionOracleComp Unit DHPSIChoice)
    (g : DHPSIChoice × List ((Unit × List Bool) × List Bool) → ZMod (F.order d) → Game)
    (hR : G₂ = do
      let a ← PMF.uniformOfFintype (ZMod (F.order d))
      let p ← ProbOracleComp.runWith (dhpsiROOracle F d) (choose n d) []
      g p a)
    (hL : G₁ =
      (ProbOracleComp.runWith (dhpsiROOracle F d) (choose n d) []).bind fun p =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun e => g p (e : ZMod (F.order d))) :
    Game.advantage G₁ G₂ ≤ 1 / 2 ^ n + 1 / F.order d := by
  rw [hL, hR, PMF.bind_comm]
  exact (F.advantage_bind_sampleNonzeroExp_le n d fun a =>
    (ProbOracleComp.runWith (dhpsiROOracle F d) (choose n d) []).bind fun p => g p a).trans_eq
    (by simp only [one_div, add_comm])

private theorem negligible_dhpsi_four_step {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    {V : Type} (spec : DHPSIHybridSpec F V) (Q : ℕ → ℕ)
    {GReal GIdeal : ℕ → Game} {GRealD GNoColD : ℕ → F.Desc → Game}
    (hreal : ∀ n, GReal n = (setup n).bind (GRealD n))
    {q_pre : ℕ → ℕ} (hqpre : PolynomiallyBounded q_pre)
    (hnoCol : ∀ n, ∀ d ∈ (setup n).support,
      Game.advantage (GRealD n d) (GNoColD n d) ≤ ((q_pre n).choose 2 : ℝ≥0) / F.order d)
    (htop : ∀ n, ∀ d ∈ (setup n).support,
      Game.advantage (GNoColD n d) (dhpsiHybridGame F spec (Q n) n d) ≤
        1 / 2 ^ n + 1 / F.order d)
    (hhyb : Negligible fun n => Game.advantage ((setup n).bind (dhpsiHybridGame F spec (Q n) n))
      ((setup n).bind (dhpsiHybridGame F spec 0 n)))
    (hbot : Negligible fun n =>
      Game.advantage ((setup n).bind (dhpsiHybridGame F spec 0 n)) (GIdeal n)) :
    Negligible fun n => Game.advantage (GReal n) (GIdeal n) := by
  have hinv_pre := negligible_expected_inv_order_mul F hDDH (by fun_prop :
    PolynomiallyBounded fun n => q_pre n * q_pre n)
  have hinv_one : Negligible (dhpsiExpectedInvOrder F setup) := by
    simpa only [Nat.cast_one, one_mul] using
      negligible_expected_inv_order_mul F hDDH (by fun_prop : PolynomiallyBounded fun _ => 1)
  have hle : ∀ n, Game.advantage (GReal n) (GIdeal n) ≤
      ((q_pre n * q_pre n : ℕ) : ℝ≥0) * dhpsiExpectedInvOrder F setup n +
      (1 / 2 ^ n + dhpsiExpectedInvOrder F setup n) +
      Game.advantage ((setup n).bind (dhpsiHybridGame F spec (Q n) n))
        ((setup n).bind (dhpsiHybridGame F spec 0 n)) +
      Game.advantage ((setup n).bind (dhpsiHybridGame F spec 0 n)) (GIdeal n) := fun n => by
    have h1 : Game.advantage (GReal n) ((setup n).bind (GNoColD n)) ≤
        ((q_pre n * q_pre n : ℕ) : ℝ≥0) * dhpsiExpectedInvOrder F setup n := by
      rw [hreal n]
      exact F.toPrimeOrderGroupFamily.advantage_bind_le_mul_expected_inv_order (setup n) _ _ _
        fun d hd => (hnoCol n d hd).trans
          (div_le_div_of_nonneg_right
            (by exact_mod_cast choose_two_le_sq (q_pre n)) (by positivity))
    have h2 : Game.advantage ((setup n).bind (GNoColD n))
        ((setup n).bind (dhpsiHybridGame F spec (Q n) n)) ≤
        1 / 2 ^ n + dhpsiExpectedInvOrder F setup n := by
      simpa only [one_mul] using
        F.toPrimeOrderGroupFamily.advantage_bind_le_add_mul_expected_inv_order (setup n)
          (1 / 2 ^ n) 1 _ _ fun d hd => by
            simpa only [one_mul, ← div_eq_mul_inv] using htop n d hd
    game_trans (setup n).bind (GNoColD n), (setup n).bind (dhpsiHybridGame F spec (Q n) n),
      (setup n).bind (dhpsiHybridGame F spec 0 n) using [h1, h2, _, _]
    · exact le_rfl
    · exact le_rfl
    · exact le_of_eq (by ac_rfl)
  negligible using hle

private theorem negligible_dhpsi_bot_to_ideal {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    {GBotD GUniformD GIdealD : ℕ → F.Desc → Game} {GIdeal : ℕ → Game}
    (hideal : ∀ n, GIdeal n = (setup n).bind (GIdealD n))
    {q_c : ℕ → ℕ} (hqc_poly : PolynomiallyBounded q_c)
    (hbot : ∀ n, ∀ d ∈ (setup n).support,
      Game.advantage (GUniformD n d) (GBotD n d) ≤ (q_c n : ℝ≥0) / 2 ^ n)
    (hunif : ∀ n, ∀ d ∈ (setup n).support,
      Game.advantage (GIdealD n d) (GUniformD n d) ≤ 1 / 2 ^ n + 1 / F.order d) :
    Negligible fun n => Game.advantage ((setup n).bind (GBotD n)) (GIdeal n) := by
  have hinv_one : Negligible (dhpsiExpectedInvOrder F setup) := by
    simpa only [Nat.cast_one, one_mul] using
      negligible_expected_inv_order_mul F hDDH (by fun_prop : PolynomiallyBounded fun _ => 1)
  have hqc_neg : Negligible fun n => (q_c n : ℝ≥0) / 2 ^ n := hqc_poly.negligible_div_two_pow
  have hle : ∀ n, Game.advantage ((setup n).bind (GBotD n)) (GIdeal n) ≤
      (q_c n : ℝ≥0) / 2 ^ n + (1 / 2 ^ n + dhpsiExpectedInvOrder F setup n) := fun n => by
    rw [hideal n]
    have h1 : Game.advantage ((setup n).bind (GBotD n)) ((setup n).bind (GUniformD n)) ≤
        (q_c n : ℝ≥0) / 2 ^ n :=
      Game.advantage_bind_le_of_support _ _ _ fun d hd => by
        rw [Game.advantage_comm]
        exact hbot n d hd
    have h2 : Game.advantage ((setup n).bind (GUniformD n)) ((setup n).bind (GIdealD n)) ≤
        1 / 2 ^ n + dhpsiExpectedInvOrder F setup n := by
      simpa only [one_mul] using
        F.toPrimeOrderGroupFamily.advantage_bind_le_add_mul_expected_inv_order (setup n)
          (1 / 2 ^ n) 1 (GUniformD n) (GIdealD n) fun d hd => by
            rw [Game.advantage_comm]
            simpa only [one_mul, ← div_eq_mul_inv] using hunif n d hd
    game_trans (setup n).bind (GUniformD n) using [h1, h2]
  negligible using hle

private theorem dhpsiIdealUniformD_advantage_bot_le {V : Type}
    (G : Game) (spec : DHPSIHybridSpec F V) {q_c : ℕ} (n : ℕ) (d : F.Desc)
    (hG : G = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (ProbOracleComp.runWith (dhpsiROOracle F d) (spec.env.choose n d) []).bind fun p =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun e =>
          (ProbOracleComp.runWith (dhpsiROOracle F d)
            (dhpsiQueryHashes (dhpsiHashLen F d) (spec.keepQueries p.1)) p.2).bind fun q =>
            (ProbComp.eval (dhpsiSampleRandElems F n d
              (spec.randQueries p.1).length)).bind fun randElems =>
                PMF.map Prod.fst (ProbOracleComp.runWith (dhpsiROOracle F d)
                  (spec.env.guess (spec.buildGuessInput ⟨n, d, p.1, e,
                    dhpsiHybridKeepEntries F d a e q.1, randElems⟩)) q.2))
    (hqc : ∀ choice s, (choice, s) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (spec.env.choose n d) []).support →
      (spec.randQueries choice).length ≤ q_c) :
    Game.advantage G (dhpsiHybridGame F spec 0 n d) ≤ (q_c : ℝ≥0) / 2 ^ n := by
  rw [hG, dhpsiHybridGame_bot_eq]
  dsimp only [Bind.bind, Pure.pure]
  peel_binds a
  rw [runWith_dhpsiSpecStage1]
  peel_binds p
  rw [PMF.bind_comm]
  peel_binds q e
  rw [PMF.bind_map]
  exact (advantage_bind_dhpsiSampleRandElems_le F n d _ _).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hqc p.1 p.2 p_mem) (by positivity))

end BridgeHelpers

/-! ### Shared peer-role bridge for 2-message client and 3-message server security -/

section PeerRole

variable (F : DecodablePrimeOrderGroupFamily)

private structure DHPSIPeerRole (V : Type) where
  encV : V ↪ List Bool
  keepSet : DHPSIChoice → List (List Bool)
  peerSet : DHPSIChoice → List (List Bool)
  hkeep_poly : ComputableInPolyTime keepSet encDHPSIChoice (encList encBits)
  hpeer_poly : ComputableInPolyTime peerSet encDHPSIChoice (encList encBits)
  hkeep_len : ∀ c, (keepSet c).length ≤ (encDHPSIChoice c).length
  hpeer_len : ∀ c, (peerSet c).length ≤ (encDHPSIChoice c).length
  hinter_eq : ∀ c, dhpsiCanonInter c.clientSet c.serverSet =
    dhpsiCanonInter (keepSet c) (peerSet c)
  wrapView : List (List Bool) × ℕ × List DHPSIDoubleBlindedWord × List (List Bool) → V
  hwrap_poly : ComputableInPolyTime wrapView
    (encProd (encList encBits) (encProd encNat
      (encProd encDHPSIDoubleBlindedWords (encList encBits)))) encV
  serverOut : List (List Bool) → List (List Bool)
  hserverOut_poly : ComputableInPolyTime serverOut (encList encBits) (encList encBits)

private noncomputable def dhpsiPeerBuildGuessInput {V : Type} (role : DHPSIPeerRole V)
    (in' : DHPSIBuildInput F.Desc) : DHPSIGuessInput F.Desc V :=
  let inter := dhpsiBuildInter F.Desc in'
  ⟨in'.secParam, in'.groupParameters, in'.choice.state,
    role.wrapView (dhpsiCanonWords (role.keepSet in'.choice), in'.localExp,
      dhpsiBuildReplayDouble F in', dhpsiBuildMixedWords F.Desc in'),
    inter, role.serverOut inter⟩

private noncomputable def dhpsiPeerSpec {V : Type} (role : DHPSIPeerRole V)
    (Z : DHPSIEnvironment F.Desc V) (hZ : Z.IsPPT F.encDesc role.encV) :
    DHPSIHybridSpec F V where
  encV := role.encV
  env := Z
  henv := hZ
  keepQueries := fun c => dhpsiCanonWords (role.keepSet c)
  hkeep_poly := computableInPolyTime_dhpsiCanonWords role.hkeep_poly
  hkeep_len := fun c => (length_dhpsiCanonWords_le _).trans (role.hkeep_len c)
  hkeep_canon := fun _ => dhpsiCanonWords_idem _
  randQueries := fun c =>
    dhpsiCanonDiff (dhpsiCanonWords (role.peerSet c)) (dhpsiCanonWords (role.keepSet c))
  hrand_poly := computableInPolyTime_dhpsiCanonDiff
    (computableInPolyTime_dhpsiCanonWords role.hpeer_poly)
    (computableInPolyTime_dhpsiCanonWords role.hkeep_poly)
  hrand_len := fun c => (dhpsiCanonDiff_length_le _ _).trans
    ((length_dhpsiCanonWords_le _).trans (role.hpeer_len c))
  hrand_canon := fun _ => dhpsiCanonWords_idem _
  hrand_nodup := fun _ => nodup_dhpsiCanonDiff _ _
  hdisjoint := fun _ _ hx => by simp [mem_dhpsiCanonDiff, hx]
  buildGuessInput := dhpsiPeerBuildGuessInput F role
  hbuild_poly := by
    have hk := role.hkeep_poly
    have hw := role.hwrap_poly
    have hs := role.hserverOut_poly
    polytime [dhpsiPeerBuildGuessInput]

private noncomputable def dhpsiPeerRealUniformD {V : Type} (role : DHPSIPeerRole V)
    (Z : DHPSIEnvironment F.Desc V) (n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let (ch, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
  let (hK, st₁) ← ProbOracleComp.runWith (dhpsiROOracle F d)
    (dhpsiCanonQuery F d (role.keepSet ch)) st₀
  let e ← ProbComp.eval (F.sampleNonzeroExp n d)
  let (hP, st₂) ← ProbOracleComp.runWith (dhpsiROOracle F d)
    (dhpsiCanonQuery F d (role.peerSet ch)) st₁
  let echoed := dhpsiSimDoubleBlindWords F d a.val (dhpsiSimBlindWords F d e (hK.map Prod.snd))
  let peerMsg := dhpsiSimBlindWords F d a.val (hP.map Prod.snd)
  let inter := dhpsiCanonInter ch.clientSet ch.serverSet
  (ProbOracleComp.runWith (dhpsiROOracle F d)
    (Z.guess ⟨n, d, ch.state, role.wrapView (dhpsiCanonWords (role.keepSet ch), e, echoed, peerMsg),
      inter, role.serverOut inter⟩) st₂).map Prod.fst

private noncomputable def dhpsiPeerIdealCoreD {V : Type} (role : DHPSIPeerRole V)
    (Z : DHPSIEnvironment F.Desc V) (n : ℕ) (d : F.Desc) : Game := do
  let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
  let K₀ := dhpsiCanonWords (role.keepSet choice)
  let P₀ := dhpsiCanonWords (role.peerSet choice)
  let inter := dhpsiCanonInter choice.clientSet choice.serverSet
  let ((S₀, e₁, _, echoed, peerMsg), st₁) ← ProbOracleComp.runWith (dhpsiROOracle F d)
    (dhpsiPeerSimCore F ⟨n, d, K₀, inter, P₀.length⟩) st₀
  (ProbOracleComp.runWith (dhpsiROOracle F d)
    (Z.guess ⟨n, d, choice.state, role.wrapView (S₀, e₁, echoed, peerMsg), inter,
      role.serverOut inter⟩) st₁).map Prod.fst

private noncomputable def dhpsiPeerIdealUniformD {V : Type} (role : DHPSIPeerRole V)
    (Z : DHPSIEnvironment F.Desc V) (n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
  let K₀ := dhpsiCanonWords (role.keepSet choice)
  let inter := dhpsiCanonInter choice.clientSet choice.serverSet
  let e ← ProbComp.eval (F.sampleNonzeroExp n d)
  let (hK, st₁) ← ProbOracleComp.runWith (dhpsiROOracle F d)
    (dhpsiCanonQuery F d (role.keepSet choice)) st₀
  let randElems ← ProbComp.eval
    (dhpsiSampleRandElems F n d ((dhpsiCanonWords (role.peerSet choice)).length - inter.length))
  let echoed := dhpsiSimDoubleBlindWords F d a.val (dhpsiSimBlindWords F d e (hK.map Prod.snd))
  let interHashes := (hK.filter fun p => decide (p.1 ∈ inter)).map Prod.snd
  let peerMsg := dhpsiCanonWords (dhpsiSimBlindWords F d a.val interHashes ++ randElems)
  (ProbOracleComp.runWith (dhpsiROOracle F d)
    (Z.guess ⟨n, d, choice.state, role.wrapView (K₀, e, echoed, peerMsg), inter,
      role.serverOut inter⟩) st₁).map Prod.fst

private theorem dhpsiPeerIdeal_advantage_uniform_le {V : Type} (role : DHPSIPeerRole V)
    (Z : DHPSIEnvironment F.Desc V) (n : ℕ) (d : F.Desc) :
    Game.advantage (dhpsiPeerIdealCoreD F role Z n d)
      (dhpsiPeerIdealUniformD F role Z n d) ≤ 1 / 2 ^ n + 1 / F.order d := by
  refine advantage_choose_bind_unitExp_uniform_le_of_eq F _ _ n d Z.choose _ rfl ?_
  simp only [dhpsiPeerIdealCoreD, dhpsiPeerSimCore, Bind.bind, Pure.pure,
    ProbOracleComp.runWith_freeMBind, ProbOracleComp.runWith_sample, runWith_freeMPure,
    pmf_norm, dhpsiCanonWords_idem, dhpsiCanonWords_dhpsiCanonInter,
    dhpsiCanonInter_canon_left]
  refine congrArg (PMF.bind _) (funext fun ⟨ch, st₀⟩ => ?_)
  dsimp only
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun e => by
    simp [role.hinter_eq ch]))

private theorem dhpsiPeerIdealUniformD_advantage_bot_le {V : Type} (role : DHPSIPeerRole V)
    (Z : DHPSIEnvironment F.Desc V) (hZ : Z.IsPPT F.encDesc role.encV) {q_c : ℕ}
    (n : ℕ) (d : F.Desc)
    (hqc : ∀ choice s, (choice, s) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (Z.choose n d) []).support →
      ((dhpsiPeerSpec F role Z hZ).randQueries choice).length ≤ q_c) :
    Game.advantage (dhpsiPeerIdealUniformD F role Z n d)
      (dhpsiHybridGame F (dhpsiPeerSpec F role Z hZ) 0 n d) ≤ (q_c : ℝ≥0) / 2 ^ n := by
  refine dhpsiIdealUniformD_advantage_bot_le F _ (dhpsiPeerSpec F role Z hZ) n d ?_ hqc
  dsimp only [dhpsiPeerIdealUniformD, dhpsiPeerSpec, Bind.bind, Pure.pure]
  peel_binds a p e q
  rw [role.hinter_eq p.1, length_sub_dhpsiCanonInter_eq_length_diff]
  peel_binds randElems
  refine congrArg (PMF.map Prod.fst) (congrArg (ProbOracleComp.runWith (dhpsiROOracle F d) · q.2)
    (congrArg Z.guess ?_))
  dsimp only [dhpsiPeerBuildGuessInput, dhpsiBuildInter]
  rw [dhpsiBuildReplayDouble_eq F n d a p.1 e q.1 randElems,
    dhpsiBuildMixedWords_eq F n d a p.1 e q.1 randElems]
  simp [role.hinter_eq p.1]

private theorem dhpsiPeerRealUniform_eq_hybrid_top {V : Type} (role : DHPSIPeerRole V)
    (Z : DHPSIEnvironment F.Desc V) (hZ : Z.IsPPT F.encDesc role.encV) (L n : ℕ) (d : F.Desc)
    (hL : DHPSIStage2CacheBounded F (dhpsiPeerSpec F role Z hZ) n d L) :
    dhpsiPeerRealUniformD F role Z n d =
      dhpsiHybridGame F (dhpsiPeerSpec F role Z hZ) L n d := by
  rw [dhpsiHybridGame_top_eq F (dhpsiPeerSpec F role Z hZ) L n d hL]
  dsimp only [dhpsiPeerRealUniformD, Bind.bind, Pure.pure]
  peel_binds a
  rw [runWith_dhpsiSpecStage1]
  dsimp only [dhpsiPeerSpec]
  peel_binds st0 st1 e
  rcases st0 with ⟨ch, st₀⟩
  rcases st1 with ⟨hK, st₁⟩
  have hinv₀ := (dhpsiROInv_runWith F d (Z.choose n d) (dhpsiROInv_nil F d) st0_mem).1
  obtain ⟨hinv₁, -, hKfst, hKmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₀ st1_mem
  rw [dhpsiCanonWords_idem] at hKfst
  let k : List ((Unit × List Bool) × List Bool) → Game := fun st₂ =>
    let K₀ := dhpsiCanonWords (role.keepSet ch)
    let echoed := dhpsiSimDoubleBlindWords F d a.val (dhpsiSimBlindWords F d e (hK.map Prod.snd))
    let peerMsg := dhpsiSimBlindWords F d a.val
      ((dhpsiCanonWords (role.peerSet ch)).map fun y => (st₂.lookup ((), y)).getD [])
    let inter := dhpsiCanonInter ch.clientSet ch.serverSet
    (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess ⟨n, d, ch.state,
      role.wrapView (K₀, e, echoed, peerMsg), inter, role.serverOut inter⟩) st₂).map Prod.fst
  trans ((ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiCanonQuery F d (role.peerSet ch)) st₁).bind fun p => k p.2)
  · refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hP, st₂⟩ hm₂ => ?_
    obtain ⟨hinv₂, -, hPfst, hPmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₁ hm₂
    rw [dhpsiCanonWords_idem] at hPfst
    dsimp only [k]
    rw [pairs_eq_map_lookup_of_nodup hinv₂.1 hPfst Prod.snd hPmem]
  · rw [pmf_bind_snd _ k,
      runWith_dhpsiROOracle_queryHashes_filter_of_pairs F d _ (role.peerSet ch) hinv₁.1 hKfst hKmem,
      ← pmf_bind_snd]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st₂⟩ hm₂ => ?_
    obtain ⟨hinv₂, hsub, -, -⟩ := dhpsiQueryHashes_support_spec F d _ hinv₁ hm₂
    dsimp only [k, dhpsiPeerBuildGuessInput, dhpsiBuildInter]
    rw [dhpsiBuildReplayDouble_eq F n d a ch e hK _,
      dhpsiBuildMixedWords_eq_blindWords_map_lookup F n d a ch e (role.keepSet ch)
        (role.peerSet ch) hKfst hKmem hinv₂ hsub (role.hinter_eq ch)]
    simp

private theorem dhpsiPeerIdeal_map_eq_coreD {V : Type} (role : DHPSIPeerRole V)
    (Z : DHPSIEnvironment F.Desc V) (n : ℕ) (d : F.Desc) :
    (do
      let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
      let K₀ := dhpsiCanonWords (role.keepSet choice)
      let P₀ := dhpsiCanonWords (role.peerSet choice)
      let inter := dhpsiCanonInter (dhpsiCanonWords choice.clientSet)
        (dhpsiCanonWords choice.serverSet)
      let (view, st₁) ← ProbOracleComp.runWith (dhpsiROOracle F d)
        ((fun (S₀, e₁, _, echoed, peerMsg) => role.wrapView (S₀, e₁, echoed, peerMsg)) <$>
          dhpsiPeerSimCore F ⟨n, d, K₀, inter, P₀.length⟩) st₀
      (ProbOracleComp.runWith (dhpsiROOracle F d)
        (Z.guess ⟨n, d, choice.state, view, inter, role.serverOut inter⟩) st₁).map Prod.fst) =
      dhpsiPeerIdealCoreD F role Z n d := by
  simp only [dhpsiPeerIdealCoreD, Bind.bind, ProbOracleComp.runWith_map, PMF.bind_map,
    Function.comp_def, Prod.map, id_eq, dhpsiCanonInter_canon_left, dhpsiCanonInter_canon_right]

/-- Unified four-step adaptive-ROM security reduction for both `Client2` and `Server3`. -/
private theorem dhpsiPeerRole_negligible {V : Type} (role : DHPSIPeerRole V)
    (setup : ℕ → PMF F.Desc) (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d)
    (Z : DHPSIEnvironment F.Desc V) (hZ : Z.IsPPT F.encDesc role.encV)
    {GReal GIdeal : ℕ → Game} {GRealD GNoColD : ℕ → F.Desc → Game}
    (hreal : ∀ n, GReal n = (setup n).bind (GRealD n))
    (hideal : ∀ n, GIdeal n = (setup n).bind (dhpsiPeerIdealCoreD F role Z n))
    (hnoCol : ∀ n, ∀ d ∈ (setup n).support, ∀ {q_pre : ℕ},
      (dhpsiPrefixComp F Z.choose true n d).IsQueryBounded q_pre →
      Game.advantage (GRealD n d) (GNoColD n d) ≤ ((q_pre + 1).choose 2 : ℝ≥0) / F.order d)
    (htop : ∀ n, ∀ d ∈ (setup n).support,
      Game.advantage (GNoColD n d) (dhpsiPeerRealUniformD F role Z n d) ≤
        1 / 2 ^ n + 1 / F.order d) :
    Negligible fun n => Game.advantage (GReal n) (GIdeal n) := by
  let spec := dhpsiPeerSpec F role Z hZ
  obtain ⟨Q, q_c, -, -, hqc_poly, hL, hqc, hhyb⟩ :=
    negligible_advantage_dhpsiHybrid_of_DDH F setup hDDH hdesc spec
  obtain ⟨q_pre, hqpre_poly, hqpre⟩ := dhpsiPrefixComp_isQueryBounded F Z.choose hZ.1 true hdesc
  refine negligible_dhpsi_four_step F hDDH spec Q hreal (q_pre := fun n => q_pre n + 1)
    (by fun_prop)
    (fun n d hd => hnoCol n d hd (hqpre n d hd))
    (fun n d hd => by
      rw [← dhpsiPeerRealUniform_eq_hybrid_top F role Z hZ (Q n) n d (hL n d hd)]
      exact htop n d hd)
    hhyb (negligible_dhpsi_bot_to_ideal F hDDH hideal hqc_poly
      (fun n d hd => dhpsiPeerIdealUniformD_advantage_bot_le F role Z hZ n d (hqc n d hd))
      (fun n d _ => dhpsiPeerIdeal_advantage_uniform_le F role Z n d))

private def dhpsiClient2Role : DHPSIPeerRole DHPSIClientView2 where
  encV := encDHPSIClientView2
  keepSet := DHPSIChoice.clientSet
  peerSet := DHPSIChoice.serverSet
  hkeep_poly := by polytime
  hpeer_poly := by polytime
  hkeep_len := fun c => (Cslib.Encoding.length_le_length_encList encBits c.clientSet).trans
    (by enc_len [encDHPSIChoice_apply])
  hpeer_len := fun c => (Cslib.Encoding.length_le_length_encList encBits c.serverSet).trans
    (by enc_len [encDHPSIChoice_apply])
  hinter_eq := fun _ => rfl
  wrapView := fun (A₀, α, echoed, serverBlinded) => ⟨A₀, α, ⟨echoed, serverBlinded⟩⟩
  hwrap_poly := by polytime
  serverOut := fun _ => []
  hserverOut_poly := by polytime

private def dhpsiServer3Role : DHPSIPeerRole DHPSIServerView3 where
  encV := encDHPSIServerView3
  keepSet := DHPSIChoice.serverSet
  peerSet := DHPSIChoice.clientSet
  hkeep_poly := by polytime
  hpeer_poly := by polytime
  hkeep_len := fun c => (Cslib.Encoding.length_le_length_encList encBits c.serverSet).trans
    (by enc_len [encDHPSIChoice_apply])
  hpeer_len := fun c => (Cslib.Encoding.length_le_length_encList encBits c.clientSet).trans
    (by enc_len [encDHPSIChoice_apply])
  hinter_eq := fun c => dhpsiCanonInter_comm c.clientSet c.serverSet
  wrapView := fun (B₀, β, echoed₂, msg₁) => ⟨B₀, β, msg₁, echoed₂⟩
  hwrap_poly := by polytime
  serverOut := id
  hserverOut_poly := by polytime

end PeerRole

/-! ### 2-message and 3-message client security -/

section ClientSecurity

variable (F : DecodablePrimeOrderGroupFamily)

private theorem dhpsiClient2Real_eq_prefixGameD
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2) (n : ℕ) (d : F.Desc) :
    dhpsiClient2RealGame F (fun _ => PMF.pure d) Z n = dhpsiPrefixGameD F Z
      (fun ch hA hB α β => ⟨n, d, ch.state,
        ⟨dhpsiCanonWords ch.clientSet, α, dhpsiRealResp F d α β hA hB⟩,
        (dhpsiClientFinalizeWord F d α hA (dhpsiRealResp F d α β hA hB)).getD [], []⟩) n d := by
  rw [← dhpsiRound2_eq_prefixGameD]
  simp only [dhpsiClient2RealGame, dhpsiServerRound2Word, PMF.pure_bind,
    ProbOracleComp.runWith_freeMBind, ProbOracleComp.runWith_pure, PMF.bind_bind, Bind.bind]

private theorem dhpsiClient2Real_negligible (setup : ℕ → PMF F.Desc)
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d)
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2)
    (hZ : Z.IsPPT F.encDesc encDHPSIClientView2) :
    Negligible fun n =>
      Game.advantage (dhpsiClient2RealGame F setup Z n)
        (dhpsiClient2IdealGame F setup (dhpsiClient2Sim F) Z n) := by
  let mkNoCol n d (ch : DHPSIChoice) hA hB α β : DHPSIGuessInput F.Desc DHPSIClientView2 :=
    ⟨n, d, ch.state, ⟨dhpsiCanonWords ch.clientSet, α, dhpsiSimResp F d α β hA hB⟩,
      dhpsiCanonInter ch.clientSet ch.serverSet, []⟩
  refine dhpsiPeerRole_negligible F dhpsiClient2Role setup hDDH hdesc Z hZ
    (GRealD := fun n d => dhpsiClient2RealGame F (fun _ => PMF.pure d) Z n)
    (GNoColD := fun n d => dhpsiPrefixGameD F Z (mkNoCol n d) n d)
    (fun n => by simp [dhpsiClient2RealGame])
    (fun n => congrArg (PMF.bind (setup n)) (funext fun d =>
      dhpsiPeerIdeal_map_eq_coreD F dhpsiClient2Role Z n d))
    (fun n d _ _ hq => by
      rw [dhpsiClient2Real_eq_prefixGameD]
      exact dhpsiPrefixGameD_advantage_noCol_le F Z n d hq _ _
        fun hmem hnc hnz hα hβ => by
          obtain ⟨_, hresp, _, hcout, _⟩ :=
            dhpsiPrefixComp_noCol_finalize F Z.choose n d hmem hnc hnz hα hβ
          dsimp only [mkNoCol, dhpsiRealResp, dhpsiRealMsg1, dhpsiSimResp] at hresp hcout ⊢
          rw [hcout, hresp])
    (fun n d _ => advantage_choose_bind_unitExp_uniform_le_of_eq F _ _ n d Z.choose _ rfl (by
      rw [← dhpsiRound2_eq_prefixGameD]
      dsimp only [mkNoCol, dhpsiSimResp, dhpsiClient2Role, Bind.bind]
      refine congrArg (PMF.bind _) (funext fun ⟨ch, st₀⟩ => ?_)
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun β => ?_)
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun ⟨hA, st₁⟩ =>
        congrArg (PMF.bind _) (funext fun α => by simp))))

private noncomputable def dhpsiClient2To3Env (Z : DHPSIEnvironment F.Desc DHPSIClientView3) :
    DHPSIEnvironment F.Desc DHPSIClientView2 where
  choose := Z.choose
  guess := fun gIn => Z.guess ⟨gIn.secParam, gIn.groupParameters, gIn.state,
    ⟨gIn.view.clientSet, gIn.view.keyExp, gIn.view.response,
      (dhpsiClientRound3Word F gIn.groupParameters gIn.view.keyExp gIn.view.response).getD []⟩,
    gIn.clientOutput, gIn.clientOutput⟩

private theorem dhpsiClient3Real_advantage_client2_le
    (Z : DHPSIEnvironment F.Desc DHPSIClientView3) {q_pre : ℕ} (n : ℕ) (d : F.Desc)
    (hq : (dhpsiPrefixComp F Z.choose true n d).IsQueryBounded q_pre) :
    Game.advantage (dhpsiClient3RealGame F (fun _ => PMF.pure d) Z n)
      (dhpsiClient2RealGame F (fun _ => PMF.pure d) (dhpsiClient2To3Env F Z) n) ≤
      ((q_pre + 1).choose 2 : ℝ≥0) / F.order d := by
  rw [show dhpsiClient2RealGame F (fun _ => PMF.pure d) (dhpsiClient2To3Env F Z) n =
      dhpsiPrefixGameD F Z (fun ch hA hB α β => ⟨n, d, ch.state,
        ⟨dhpsiCanonWords ch.clientSet, α, dhpsiRealResp F d α β hA hB,
          (dhpsiClientRound3Word F d α (dhpsiRealResp F d α β hA hB)).getD []⟩,
        (dhpsiClientFinalizeWord F d α hA (dhpsiRealResp F d α β hA hB)).getD [],
        (dhpsiClientFinalizeWord F d α hA (dhpsiRealResp F d α β hA hB)).getD []⟩) n d by
      rw [dhpsiClient2Real_eq_prefixGameD]
      rfl,
    show dhpsiClient3RealGame F (fun _ => PMF.pure d) Z n = dhpsiPrefixGameD F Z
      (fun ch hA hB α β => ⟨n, d, ch.state,
        ⟨dhpsiCanonWords ch.clientSet, α, dhpsiRealResp F d α β hA hB,
          (dhpsiClientRound3Word F d α (dhpsiRealResp F d α β hA hB)).getD []⟩,
        (dhpsiClientFinalizeWord F d α hA (dhpsiRealResp F d α β hA hB)).getD [],
        (dhpsiServerFinalizeWord F d β hB
          ((dhpsiClientRound3Word F d α (dhpsiRealResp F d α β hA hB)).getD [])
          (dhpsiRealMsg1 F d α hA)).getD []⟩) n d by
      rw [← dhpsiRound2_eq_prefixGameD]
      simp only [dhpsiClient3RealGame, PMF.pure_bind, Bind.bind]]
  exact dhpsiPrefixGameD_advantage_noCol_le F Z n d hq _ _
    fun hmem hnc hnz hα hβ => by
      obtain ⟨_, _, _, h1, h2⟩ := dhpsiPrefixComp_noCol_finalize F Z.choose n d hmem hnc hnz hα hβ
      dsimp only [dhpsiRealResp, dhpsiRealMsg1] at h1 h2 ⊢
      rw [h1, h2]

end ClientSecurity

/-! ### 2-message and 3-message server security -/

section ServerSecurity

variable (F : DecodablePrimeOrderGroupFamily)

private noncomputable def dhpsiServer2BuildGuessInput (in' : DHPSIBuildInput F.Desc) :
    DHPSIGuessInput F.Desc DHPSIServerView2 :=
  ⟨in'.secParam, in'.groupParameters, in'.choice.state,
    ⟨dhpsiCanonWords in'.choice.serverSet, in'.localExp, dhpsiCanonWords in'.randWords⟩,
    dhpsiBuildInter F.Desc in', []⟩

private noncomputable def dhpsiServer2Spec (Z : DHPSIEnvironment F.Desc DHPSIServerView2)
    (hZ : Z.IsPPT F.encDesc encDHPSIServerView2) : DHPSIHybridSpec F DHPSIServerView2 where
  encV := encDHPSIServerView2
  env := Z
  henv := hZ
  keepQueries := fun _ => []
  hkeep_poly := by polytime
  hkeep_len := fun _ => by simp
  hkeep_canon := fun _ => rfl
  randQueries := fun c => dhpsiCanonWords c.clientSet
  hrand_poly := by polytime
  hrand_len := fun c => (length_dhpsiCanonWords_le c.clientSet).trans
    ((Cslib.Encoding.length_le_length_encList encBits c.clientSet).trans
      (by enc_len [encDHPSIChoice_apply]))
  hrand_canon := fun c => dhpsiCanonWords_idem c.clientSet
  hrand_nodup := fun c => nodup_dhpsiCanonWords c.clientSet
  hdisjoint := fun _ _ hx => by cases hx
  buildGuessInput := dhpsiServer2BuildGuessInput F
  hbuild_poly := by polytime [dhpsiServer2BuildGuessInput]

private theorem dhpsiServer2Real_top_le (Z : DHPSIEnvironment F.Desc DHPSIServerView2)
    (hZ : Z.IsPPT F.encDesc encDHPSIServerView2) (L n : ℕ) (d : F.Desc)
    (hL : DHPSIStage2CacheBounded F (dhpsiServer2Spec F Z hZ) n d L) :
    Game.advantage (dhpsiPrefixGameD F Z (fun ch hA _ α β => ⟨n, d, ch.state,
        ⟨dhpsiCanonWords ch.serverSet, β, dhpsiSimBlindWords F d α (hA.map Prod.snd)⟩,
        dhpsiCanonInter ch.clientSet ch.serverSet, []⟩) n d)
      (dhpsiHybridGame F (dhpsiServer2Spec F Z hZ) L n d) ≤ 1 / 2 ^ n + 1 / F.order d := by
  have htop : (do
      let α ← PMF.uniformOfFintype (ZMod (F.order d))
      let (ch, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
      let (hA, st₁) ← ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiCanonQuery F d ch.clientSet) st₀
      let β ← ProbComp.eval (F.sampleNonzeroExp n d)
      (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess ⟨n, d, ch.state,
        ⟨dhpsiCanonWords ch.serverSet, β, dhpsiSimBlindWords F d α.val (hA.map Prod.snd)⟩,
        dhpsiCanonInter ch.clientSet ch.serverSet, []⟩) st₁).map Prod.fst) =
      dhpsiHybridGame F (dhpsiServer2Spec F Z hZ) L n d := by
    rw [dhpsiHybridGame_top_eq F (dhpsiServer2Spec F Z hZ) L n d hL]
    dsimp only [dhpsiServer2Spec, Bind.bind, Pure.pure]
    peel_binds a
    rw [runWith_dhpsiSpecStage1]
    peel_binds st0
    rcases st0 with ⟨ch, st₀⟩
    rw [runWith_dhpsiROOracle_queryHashes_nil, PMF.pure_bind, PMF.bind_comm]
    peel_binds β st1
    rcases st1 with ⟨hA, st₁⟩
    have hinv₀ := (dhpsiROInv_runWith F d (Z.choose n d) (dhpsiROInv_nil F d) st0_mem).1
    obtain ⟨hinv₁, -, hAfst, hAmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₀ st1_mem
    rw [dhpsiCanonWords_idem] at hAfst
    dsimp only [dhpsiServer2BuildGuessInput, dhpsiBuildInter]
    rw [pairs_eq_map_lookup_of_nodup hinv₁.1 hAfst Prod.snd hAmem]
    simp [dhpsiSimBlindWords, List.map_map, Function.comp_def]
  rw [← htop]
  refine advantage_choose_bind_unitExp_uniform_le_of_eq F _ _ n d Z.choose _ rfl ?_
  rw [← dhpsiRound2_eq_prefixGameD]
  refine congrArg (PMF.bind _) (funext fun ⟨ch, st₀⟩ => congrArg (PMF.bind _) (funext fun α => ?_))
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ⟨hA, st₁⟩ => ?_)
  simp only [ZMod.val_natCast, dhpsiSimBlindWords_mod]
  exact congrArg (PMF.bind _) (funext fun _ =>
    RandomOracle.runWith_memoize_discard_prog _ (dhpsiCanonQuery F d ch.serverSet) _ st₁)

private theorem dhpsiServer2Ideal_bot_le (Z : DHPSIEnvironment F.Desc DHPSIServerView2)
    (hZ : Z.IsPPT F.encDesc encDHPSIServerView2) {q_c : ℕ} (n : ℕ) (d : F.Desc)
    (hqc : ∀ choice s, (choice, s) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (Z.choose n d) []).support →
      ((dhpsiServer2Spec F Z hZ).randQueries choice).length ≤ q_c) :
    Game.advantage (dhpsiHybridGame F (dhpsiServer2Spec F Z hZ) 0 n d)
      (dhpsiServer2IdealGame F (fun _ => PMF.pure d) (dhpsiServer2Sim F) Z n) ≤
      (q_c : ℝ≥0) / 2 ^ n := by
  rw [Game.advantage_comm]
  refine dhpsiIdealUniformD_advantage_bot_le F _ (dhpsiServer2Spec F Z hZ) n d ?_ hqc
  dsimp only [dhpsiServer2Spec, dhpsiServer2BuildGuessInput, dhpsiBuildInter]
  rw [PMF.bind_const]
  simp only [dhpsiServer2IdealGame, dhpsiServer2Sim, runWith_dhpsiROOracle_queryHashes_nil,
    Bind.bind, Pure.pure, ProbOracleComp.runWith_freeMBind, ProbOracleComp.runWith_sample,
    runWith_freeMPure, pmf_norm, dhpsiCanonWords_idem,
    dhpsiCanonInter_canon_left, dhpsiCanonInter_canon_right]

private theorem dhpsiServer3Real_top_le (Z : DHPSIEnvironment F.Desc DHPSIServerView3)
    (n : ℕ) (d : F.Desc) :
    Game.advantage (dhpsiPrefixGameD F Z (fun ch hA hB α β => ⟨n, d, ch.state,
        ⟨dhpsiCanonWords ch.serverSet, β, dhpsiSimBlindWords F d α (hA.map Prod.snd),
          dhpsiSimDoubleBlindWords F d α (dhpsiSimBlindWords F d β (hB.map Prod.snd))⟩,
        dhpsiCanonInter ch.clientSet ch.serverSet, dhpsiCanonInter ch.clientSet ch.serverSet⟩) n d)
      (dhpsiPeerRealUniformD F dhpsiServer3Role Z n d) ≤ 1 / 2 ^ n + 1 / F.order d := by
  have hswap : (do
      let a ← PMF.uniformOfFintype (ZMod (F.order d))
      let (ch, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
      let (hA, st₁) ← ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiCanonQuery F d ch.clientSet) st₀
      let (hB, st₂) ← ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiCanonQuery F d ch.serverSet) st₁
      let β ← ProbComp.eval (F.sampleNonzeroExp n d)
      let inter := dhpsiCanonInter ch.clientSet ch.serverSet
      (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess ⟨n, d, ch.state,
        ⟨dhpsiCanonWords ch.serverSet, β, dhpsiSimBlindWords F d a.val (hA.map Prod.snd),
          dhpsiSimDoubleBlindWords F d a.val (dhpsiSimBlindWords F d β (hB.map Prod.snd))⟩,
        inter, inter⟩) st₂).map Prod.fst) = dhpsiPeerRealUniformD F dhpsiServer3Role Z n d := by
    dsimp only [dhpsiPeerRealUniformD, dhpsiServer3Role, id_eq, Bind.bind]
    peel_binds a st0
    rcases st0 with ⟨ch, st₀⟩
    refine (runWith_dhpsiROOracle_queryHashes_comm_pairs F d ch.clientSet ch.serverSet
      (dhpsiROInv_runWith F d (Z.choose n d) (dhpsiROInv_nil F d) st0_mem).1
      (fun xs ys st₂ => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
        let inter := dhpsiCanonInter ch.clientSet ch.serverSet
        (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess ⟨n, d, ch.state,
          ⟨dhpsiCanonWords ch.serverSet, β, dhpsiSimBlindWords F d a.val xs,
            dhpsiSimDoubleBlindWords F d a.val (dhpsiSimBlindWords F d β ys)⟩,
          inter, inter⟩) st₂).map Prod.fst)
      (fun _ _ _ _ hl => congrArg (PMF.bind _) (funext fun _ =>
        RandomOracle.runWith_memoize_lookup_congr _ _ hl))).trans
      (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _))
  rw [← hswap]
  refine advantage_choose_bind_unitExp_uniform_le_of_eq F _ _ n d Z.choose _ rfl ?_
  rw [← dhpsiRound2_eq_prefixGameD]
  dsimp only [Bind.bind]
  refine congrArg (PMF.bind _) (funext fun ⟨ch, st₀⟩ => congrArg (PMF.bind _) (funext fun α => ?_))
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ⟨hA, st₁⟩ => ?_)
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun ⟨hB, st₂⟩ =>
    congrArg (PMF.bind _) (funext fun β => by simp))

end ServerSecurity

end Cslib.Crypto.Protocols.DHPSI

namespace Cslib.Crypto.PrimeOrderGroupFamily.DDH

open Cslib.Crypto.Protocols.DHPSI Cslib.Probability Cslib.RandomOracle OracleComp
open scoped NNReal ENNReal Cslib.Probability.PMF

/-- Under `DDH` with polynomially bounded sampled group descriptions, 2-message word-level
`DH-PSI` achieves adaptive ROM semi-honest client security. -/
theorem dhpsiClient2Secure {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    DHPSIClient2Secure F setup :=
  ⟨dhpsiClient2Sim F, isOraclePPTOn_dhpsiClient2Sim F, fun Z hZ =>
    dhpsiClient2Real_negligible F setup hDDH hdesc Z hZ⟩

/-- Under `DDH` with polynomially bounded sampled group descriptions, 3-message word-level
`DH-PSI` achieves adaptive ROM semi-honest client security. -/
theorem dhpsiClient3Secure {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    DHPSIClient3Secure F setup := by
  refine ⟨dhpsiClient3Sim F, isOraclePPTOn_dhpsiClient3Sim F, fun Z hZ => ?_⟩
  have hZ2 : (dhpsiClient2To3Env F Z).IsPPT F.encDesc encDHPSIClientView2 :=
    ⟨hZ.1, hZ.2.preprocess (by polytime)⟩
  have hideal_eq : ∀ n, dhpsiClient3IdealGame F setup (dhpsiClient3Sim F) Z n =
      dhpsiClient2IdealGame F setup (dhpsiClient2Sim F) (dhpsiClient2To3Env F Z) n := fun n => by
    simp only [dhpsiClient3IdealGame, dhpsiClient2IdealGame, dhpsiClient3Sim, dhpsiClient2To3Env,
      ProbOracleComp.runWith_freeMBind, runWith_freeMPure, Bind.bind, Pure.pure,
      PMF.bind_bind, PMF.pure_bind]
  have h2 := dhpsiClient2Real_negligible F setup hDDH hdesc (dhpsiClient2To3Env F Z) hZ2
  obtain ⟨q_pre, hqpre_poly, hqpre⟩ := dhpsiPrefixComp_isQueryBounded F Z.choose hZ.1 true hdesc
  have hinv := negligible_expected_inv_order_mul F hDDH (by fun_prop :
    PolynomiallyBounded fun n => (q_pre n + 1) * (q_pre n + 1))
  have hle : ∀ n, Game.advantage (dhpsiClient3RealGame F setup Z n)
      (dhpsiClient3IdealGame F setup (dhpsiClient3Sim F) Z n) ≤
      (((q_pre n + 1) * (q_pre n + 1) : ℕ) : ℝ≥0) * dhpsiExpectedInvOrder F setup n +
      Game.advantage (dhpsiClient2RealGame F setup (dhpsiClient2To3Env F Z) n)
        (dhpsiClient2IdealGame F setup (dhpsiClient2Sim F) (dhpsiClient2To3Env F Z) n) := by
    intro n
    rw [hideal_eq n]
    have hpt : Game.advantage (dhpsiClient3RealGame F setup Z n)
        (dhpsiClient2RealGame F setup (dhpsiClient2To3Env F Z) n) ≤
        (((q_pre n + 1) * (q_pre n + 1) : ℕ) : ℝ≥0) * dhpsiExpectedInvOrder F setup n := by
      rw [show dhpsiClient3RealGame F setup Z n = (setup n).bind fun d =>
            dhpsiClient3RealGame F (fun _ => PMF.pure d) Z n by simp [dhpsiClient3RealGame],
          show dhpsiClient2RealGame F setup (dhpsiClient2To3Env F Z) n = (setup n).bind fun d =>
            dhpsiClient2RealGame F (fun _ => PMF.pure d) (dhpsiClient2To3Env F Z) n by
            simp [dhpsiClient2RealGame]]
      exact F.toPrimeOrderGroupFamily.advantage_bind_le_mul_expected_inv_order (setup n) _ _ _
        fun d hd => (dhpsiClient3Real_advantage_client2_le F Z n d (hqpre n d hd)).trans
          (div_le_div_of_nonneg_right
            (by exact_mod_cast choose_two_le_sq (q_pre n + 1)) (by positivity))
    game_trans dhpsiClient2RealGame F setup (dhpsiClient2To3Env F Z) n using [hpt, _]
    · exact le_rfl
    · exact le_rfl
  negligible using hle

/-- Under `DDH` with polynomially bounded sampled group descriptions, 2-message word-level
`DH-PSI` achieves adaptive ROM semi-honest server security. -/
theorem dhpsiServer2Secure {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    DHPSIServer2Secure F setup := by
  refine ⟨dhpsiServer2Sim F, isOraclePPTOn_dhpsiServer2Sim F, fun Z hZ => ?_⟩
  let spec := dhpsiServer2Spec F Z hZ
  obtain ⟨Q, q_c, -, -, hqc_poly, hL, hqc, hhyb⟩ :=
    negligible_advantage_dhpsiHybrid_of_DDH F setup hDDH hdesc spec
  obtain ⟨q_pre, hqpre_poly, hqpre⟩ := dhpsiPrefixComp_isQueryBounded F Z.choose hZ.1 true hdesc
  let mkNoCol n d (ch : DHPSIChoice) (hA _ : List (List Bool × List Bool)) α β :
      DHPSIGuessInput F.Desc DHPSIServerView2 :=
    ⟨n, d, ch.state, ⟨dhpsiCanonWords ch.serverSet, β, dhpsiSimBlindWords F d α (hA.map Prod.snd)⟩,
      dhpsiCanonInter ch.clientSet ch.serverSet, []⟩
  refine negligible_dhpsi_four_step F hDDH spec Q
    (GRealD := fun n d => dhpsiServer2RealGame F (fun _ => PMF.pure d) Z n)
    (GNoColD := fun n d => dhpsiPrefixGameD F Z (mkNoCol n d) n d)
    (fun n => by simp [dhpsiServer2RealGame]) (q_pre := fun n => q_pre n + 1) (by fun_prop)
    (fun n d hd => by
      rw [show dhpsiServer2RealGame F (fun _ => PMF.pure d) Z n = dhpsiPrefixGameD F Z
          (fun ch hA hB α β => ⟨n, d, ch.state,
            ⟨dhpsiCanonWords ch.serverSet, β, dhpsiRealMsg1 F d α hA⟩,
            (dhpsiClientFinalizeWord F d α hA (dhpsiRealResp F d α β hA hB)).getD [], []⟩) n d by
        rw [← dhpsiRound2_eq_prefixGameD]
        simp only [dhpsiServer2RealGame, dhpsiServerRound2Word, PMF.pure_bind,
          ProbOracleComp.runWith_freeMBind, ProbOracleComp.runWith_pure, PMF.bind_bind, Bind.bind]]
      exact dhpsiPrefixGameD_advantage_noCol_le F Z n d (hqpre n d hd) _ _
        fun hmem hnc hnz hα hβ => by
          obtain ⟨hmsg, _, _, hcout, _⟩ :=
            dhpsiPrefixComp_noCol_finalize F Z.choose n d hmem hnc hnz hα hβ
          dsimp only [mkNoCol, dhpsiRealResp, dhpsiRealMsg1] at hmsg hcout ⊢
          rw [hcout, hmsg])
    (fun n d hd => dhpsiServer2Real_top_le F Z hZ (Q n) n d (hL n d hd)) hhyb ?_
  have hle : ∀ n, Game.advantage ((setup n).bind (dhpsiHybridGame F spec 0 n))
      (dhpsiServer2IdealGame F setup (dhpsiServer2Sim F) Z n) ≤ (q_c n : ℝ≥0) / 2 ^ n := fun n => by
    rw [show dhpsiServer2IdealGame F setup (dhpsiServer2Sim F) Z n = (setup n).bind fun d =>
        dhpsiServer2IdealGame F (fun _ => PMF.pure d) (dhpsiServer2Sim F) Z n by
      simp [dhpsiServer2IdealGame]]
    exact Game.advantage_bind_le_of_support _ _ _ fun d hd =>
      dhpsiServer2Ideal_bot_le F Z hZ n d (hqc n d hd)
  negligible using hle

/-- Under `DDH` with polynomially bounded sampled group descriptions, 3-message word-level
`DH-PSI` achieves adaptive ROM semi-honest server security. -/
theorem dhpsiServer3Secure {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    DHPSIServer3Secure F setup := by
  refine ⟨dhpsiServer3Sim F, isOraclePPTOn_dhpsiServer3Sim F, fun Z hZ => ?_⟩
  let mkNoCol n d (ch : DHPSIChoice) (hA hB : List (List Bool × List Bool)) α β :
      DHPSIGuessInput F.Desc DHPSIServerView3 :=
    ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.serverSet, β, dhpsiSimBlindWords F d α (hA.map Prod.snd),
        dhpsiSimDoubleBlindWords F d α (dhpsiSimBlindWords F d β (hB.map Prod.snd))⟩,
      dhpsiCanonInter ch.clientSet ch.serverSet, dhpsiCanonInter ch.clientSet ch.serverSet⟩
  refine dhpsiPeerRole_negligible F dhpsiServer3Role setup hDDH hdesc Z hZ
    (GRealD := fun n d => dhpsiServer3RealGame F (fun _ => PMF.pure d) Z n)
    (GNoColD := fun n d => dhpsiPrefixGameD F Z (mkNoCol n d) n d)
    (fun n => by simp [dhpsiServer3RealGame])
    (fun n => congrArg (PMF.bind (setup n)) (funext fun d =>
      dhpsiPeerIdeal_map_eq_coreD F dhpsiServer3Role Z n d))
    (fun n d _ _ hq => by
      rw [show dhpsiServer3RealGame F (fun _ => PMF.pure d) Z n = dhpsiPrefixGameD F Z
          (fun ch hA hB α β => ⟨n, d, ch.state,
            ⟨dhpsiCanonWords ch.serverSet, β, dhpsiRealMsg1 F d α hA,
              (dhpsiClientRound3Word F d α (dhpsiRealResp F d α β hA hB)).getD []⟩,
            (dhpsiClientFinalizeWord F d α hA (dhpsiRealResp F d α β hA hB)).getD [],
            (dhpsiServerFinalizeWord F d β hB
              ((dhpsiClientRound3Word F d α (dhpsiRealResp F d α β hA hB)).getD [])
              (dhpsiRealMsg1 F d α hA)).getD []⟩) n d by
        rw [← dhpsiRound2_eq_prefixGameD]
        simp only [dhpsiServer3RealGame, PMF.pure_bind, Bind.bind]]
      exact dhpsiPrefixGameD_advantage_noCol_le F Z n d hq _ _
        fun hmem hnc hnz hα hβ => by
          obtain ⟨hmsg, _, he2, h1, h2⟩ :=
            dhpsiPrefixComp_noCol_finalize F Z.choose n d hmem hnc hnz hα hβ
          dsimp only [mkNoCol, dhpsiRealResp, dhpsiRealMsg1] at hmsg he2 h1 h2 ⊢
          rw [h2, h1, he2, hmsg])
    (fun n d _ => dhpsiServer3Real_top_le F Z n d)

end Cslib.Crypto.PrimeOrderGroupFamily.DDH
