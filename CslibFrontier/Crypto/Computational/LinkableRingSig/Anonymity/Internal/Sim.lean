/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity.Defs
public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkExtractor
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Multi-DDH simulator, PPT certificate, and shared templates for LSAG anonymity

This internal module provides the shared two-stage anonymity game continuations
(`lsagAnonRunTail`, `lsagAnonIdealTail`), the idealized anonymity game
(`lsagAnonIdealInner`, `lsagAnonIdealGame`), the single-secret Multi-DDH distinguisher
(`lsagAnonHashSim`, `lsagAnonSimHandler`, `lsagAnonToMultiDDH`) with its uniform strict-PPT
certificate (`isPPT_lsagAnonToMultiDDH`), and shared query and encoding-length utilities
reused across the real-to-ideal and Multi-DDH proof modules.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonRunTail`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonIdealTail`:
  parameterized two-stage anonymity game continuations.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonIdealInner`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonIdealGame`:
  idealized random-oracle signer anonymity game.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonHashSim`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonSimHandler`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonToMultiDDH`:
  single-secret Multi-DDH distinguisher simulating the shared LSAG random oracle.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.LSAGAnonPhase1Bounds`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.LSAGAnonGuessBounds`:
  bundled query-count, ring-length, and output-length bounds for Phase 1 and Phase 2.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPT_lsagAnonToMultiDDH`:
  uniform strict-PPT certificate for `lsagAnonToMultiDDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.exists_lsagAnonChooseBounds`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonChallenge_lens`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.exists_guessBounds_of_sigLen`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.exists_setupEncodeBounds`:
  shared polynomial query and encoding-length bounds for Phase 1 and Phase 2.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Shared two-stage game continuations and idealized anonymity game -/

/-- Run Phase 2 of `adv` after sampling a challenge signature from `sigPMF`, forbidding queries on
the two challenge public keys `pk0, pk1`. -/
@[expose] noncomputable def lsagAnonRunTail (adv : WordLSAGAnonAdversary F) (n : ℕ)
    (h2 : (List Bool → Bool) → Bool × List Bool → StateT LSAGOracleState PMF (List Bool))
    (res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState)
    (sigPMF : PMF (WordLSAGSig × List (List Bool × List Bool))) : Game :=
  let (out1, st1) := res1
  let (chal, advState) := out1
  let pk0 := chal.ring.getD chal.idx0 []
  let pk1 := chal.ring.getD chal.idx1 []
  sigPMF.bind fun sigRes =>
    (ProbOracleComp.runWith (h2 (fun k => k == pk0 || k == pk1))
      (adv.guess (n, advState, sigRes.1)) { st1 with table := sigRes.2 }).bind
      fun res2 => PMF.pure res2.1

/-- Challenge-signing and Phase 2 continuation using keyless ideal signing `lsagSignIdeal` and
`lsagRestrictedIdealROHandler`. -/
@[expose] noncomputable def lsagAnonIdealTail (n : ℕ) (d : F.Desc) (m : ℕ)
    (hWord : List Bool) (pkList : List (List Bool)) (beta : ZMod (F.order d))
    (adv : WordLSAGAnonAdversary F) (bit : Bool)
    (res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState) : Game :=
  let (out1, st1) := res1
  let (chal, _) := out1
  if F.lsagAnonChallengeValid d hWord pkList st1 chal then
    let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
    F.lsagAnonRunTail adv n (F.lsagRestrictedIdealROHandler d m hWord pkList beta) res1
      (F.lsagSignIdeal d m hWord (F.smul (d, beta.val, pk)) chal.ring chal.msg st1.table)
  else PMF.pure false

/-- Inner idealized anonymity game for fixed `(d, beta, pkList)`. -/
@[expose] noncomputable def lsagAnonIdealInner (chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (beta : ZMod (F.order d)) (pkList : List (List Bool)) : Game :=
  let hWord := F.encode d (beta • F.generator d)
  (ProbOracleComp.runWith
    (F.lsagIdealROHandler d (chalBits n) hWord pkList beta)
    (adv.choose (n, ⟨d, hWord, pkList⟩)) {}).bind
    (F.lsagAnonIdealTail n d (chalBits n) hWord pkList beta adv bit)

/-- Idealized word-level LSAG signer anonymity game with uniform `(beta, sks)` and keyless
ideal signing. -/
@[expose] noncomputable def lsagAnonIdealGame (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let beta ← PMF.uniformOfFintype (ZMod (F.order d))
  let sks ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)
  let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
  F.lsagAnonIdealInner chalBits adv bit n d beta pkList

/-! ### DDH distinguisher and uniform strict-PPT certificate -/

/-- Closed `ProbComp` random-oracle `Hash` step matching `lsagHashStep`. -/
@[expose] noncomputable def lsagAnonHashSim (m : ℕ) (x : List Bool)
    (table : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) := do
  let c ← BitString.sampleList m
  let opt := table.find? fun p => p.1 == x
  return opt.elim (c, (x, c) :: table) (fun kv => (kv.2, table))

/-- Closed `ProbComp` simulator handler answering `Hash` via `lsagAnonHashSim` and `Sign` via
`lsagSampleIdealSign` using pre-computed `(pk, keyImage)` pairs from a Multi-DDH tuple. -/
@[expose] noncomputable def lsagAnonSimHandler (n : ℕ) (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (pkKeyImgs : List (List Bool × List Bool)) (forbid : List Bool → Bool)
    (q : Bool × List Bool) (st : LSAGOracleState) : ProbComp (List Bool × LSAGOracleState) :=
  if q.1 then do
    let res ← lsagAnonHashSim m q.2 st.table
    return (res.1, { st with table := res.2 })
  else
    let req := decoderWordLSAGSignReq.decode q.2
    let pk := req.ring.getD req.signerIdx []
    let opt := pkKeyImgs.find? fun p => p.1 == pk
    if !forbid pk && F.lsagSignPrecheck d hWord req.ring req.signerIdx && opt.isSome then do
      let res ← F.lsagSampleIdealSign n d m hWord (opt.getD ([], [])).2
        req.ring req.msg st.table
      return (encWordLSAGSig res.1,
        { table := res.2
          signedPairs := (req.ring, req.msg) :: st.signedPairs
          signedHonestKeys := pk :: st.signedHonestKeys })
    else pure ([], st)

/-- Single-secret Multi-DDH distinguisher induced by an LSAG anonymity adversary `adv` and
challenge bit `bit`. -/
@[expose] noncomputable def lsagAnonToMultiDDH (chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) :
    F.toPrimeOrderGroupFamily.SingleSecretMultiDDHDistinguisher := fun n d u pairs => do
  let hWord := F.encode d u
  let m := chalBits n
  let pkKeyImgs := pairs.map fun p => (F.encode d p.1, F.encode d p.2)
  let pkList := pkKeyImgs.map Prod.fst
  let res1 ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (F.lsagAnonSimHandler n d m hWord pkKeyImgs (fun _ => false)))
    (adv.choose (n, ⟨d, hWord, pkList⟩))).run {}
  let (chal, advState) := res1.1
  let pk0 := chal.ring.getD chal.idx0 []
  let pk1 := chal.ring.getD chal.idx1 []
  let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
  let opt := pkKeyImgs.find? fun p => p.1 == pk
  if F.lsagAnonChallengeValid d hWord pkList res1.2 chal && opt.isSome then
    let sigRes ← F.lsagSampleIdealSign n d m hWord (opt.getD ([], [])).2
      chal.ring chal.msg res1.2.table
    let res2 ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (F.lsagAnonSimHandler n d m hWord pkKeyImgs (fun k => k == pk0 || k == pk1)))
      (adv.guess (n, advState, sigRes.1))).run { res1.2 with table := sigRes.2 }
    return res2.1
  else
    return false

private structure LSAGAnonSimCtx (F : DecodablePrimeOrderGroupFamily) where
  secParam : ℕ
  desc : F.Desc
  chalBits : ℕ
  tagBase : List Bool
  pkKeyImgs : List (List Bool × List Bool)
  forbidKeys : List (List Bool)

private enc_structure encLSAGAnonSimCtx (F : DecodablePrimeOrderGroupFamily) :
    LSAGAnonSimCtx F where
  secParam : encUnary, desc : F.encDesc, chalBits : encUnary, tagBase : encBits,
  pkKeyImgs : (encList (encProd encBits encBits)), forbidKeys : (encList encBits)

private structure AnonDDHWord (F : PrimeOrderGroupFamily) where
  secParam : ℕ
  desc : F.Desc
  hWord : List Bool
  pkKeyImgs : List (List Bool × List Bool)

private enc_structure encAnonDDHWord (F : PrimeOrderGroupFamily) : AnonDDHWord F where
  secParam : encUnary, desc : F.encDesc, hWord : encBits,
  pkKeyImgs : (encList (encProd encBits encBits))

private def lsagAnonSignParams (p : LSAGAnonSimCtx F × List Bool) :
    LSAGSampleIdealSignParams F :=
  let req := decoderWordLSAGSignReq.decode p.2
  let opt := p.1.pkKeyImgs.find? fun kv => kv.1 == req.ring.getD req.signerIdx []
  ⟨p.1.secParam, p.1.desc, p.1.chalBits, p.1.tagBase, (opt.getD ([], [])).2, req.ring, req.msg⟩

private theorem computableInPolyTime_multiDDHToWord :
    ComputableInPolyTime
      (fun x : F.toPrimeOrderGroupFamily.SingleSecretMultiDDHInput =>
        (⟨x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic,
          x.pairs.map fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)⟩ :
          AnonDDHWord F.toPrimeOrderGroupFamily))
      F.toPrimeOrderGroupFamily.encSingleSecretMultiDDHInput
      (encAnonDDHWord F.toPrimeOrderGroupFamily) :=
  (ComputableInPolyTime.id'
    (encIn := F.toPrimeOrderGroupFamily.encSingleSecretMultiDDHInput)).of_enc_eq fun x => by
    simp only [PrimeOrderGroupFamily.encSingleSecretMultiDDHInput_apply, encAnonDDHWord_apply,
      encProd_apply, PrimeOrderGroupFamily.encList_encCarrierPair]
    rfl

private theorem isPPTOn_lsagSampleIdealSign_tuple :
    IsPPTOn
      (encProd encUnary (encProd F.encDesc (encProd encUnary
        (encProd encBits (encProd encBits (encProd (encList encBits)
          (encProd encBits encLSAGROTable)))))))
      (encProd encWordLSAGSig encLSAGROTable)
      (fun (n, d, m, hWord, keyImage, ring, msg, tbl) =>
        F.lsagSampleIdealSign n d m hWord keyImage ring msg tbl) :=
  F.isPPTOn_lsagSampleIdealSign.preprocess
    (prepare := fun (p : ℕ × F.Desc × ℕ × List Bool × List Bool × List (List Bool) ×
        List Bool × List (List Bool × List Bool)) =>
      (⟨⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1⟩,
        p.2.2.2.2.2.2.2⟩ : F.LSAGSampleIdealSignIn))
    (by realize_ppt)

private theorem lsagAnonHashSim_growth {m : ℕ} {x : List Bool}
    {table : List (List Bool × List Bool)} {ans : List Bool}
    {table' : List (List Bool × List Bool)}
    (hmem : (ans, table') ∈ (ProbComp.eval (lsagAnonHashSim m x table)).support) :
    (encList (encProd encBits encBits) table').length ≤
      (encList (encProd encBits encBits) table).length + 4 * x.length + 4 * m + 6 := by
  dsimp only [lsagAnonHashSim] at hmem
  supp_cases hmem with ⟨c, hc, heq⟩
  have hclen : c.length = m := by
    rw [BitString.eval_sampleList, BitString.uniformList] at hc
    supp_cases hc
    simp
  cases hfind : table.find? fun p => p.1 == x <;>
    simp only [hfind, Option.elim, Prod.mk.injEq] at heq
  · rcases heq with ⟨_, rfl⟩
    simp only [encList_cons, List.length_append, encProd_apply, encBits_apply, length_delimit,
      hclen]
    omega
  · rcases heq with ⟨_, rfl⟩
    omega

private theorem lsagAnonSimHandler_isPPT :
    IsPPTOn (encHandlerCall (encLSAGAnonSimCtx F) encBool encLSAGOracleState)
      (encProd encBits encLSAGOracleState)
      (fun ⟨ctx, req, st⟩ =>
        F.lsagAnonSimHandler ctx.secParam ctx.desc ctx.chalBits ctx.tagBase ctx.pkKeyImgs
          (fun k => ctx.forbidKeys.contains k) req st) := by
  have _ := F.isPPTOn_lsagSampleIdealSign_tuple
  unfold encHandlerCall lsagAnonSimHandler
  realize_ppt [lsagAnonHashSim]

private def lsagAnonGrowth (Cs Ds : ℕ) (p : LSAGAnonSimCtx F × List Bool) : ℕ :=
  let req := decoderWordLSAGSignReq.decode p.2
  10 * (p.2.length + 1) + 8 * p.1.chalBits +
    2 * Cs * ((encLSAGSampleIdealSignParams F (F.lsagAnonSignParams p)).length + 1) ^ Ds +
    8 * (encProd (encList encBits) encBits (req.ring, req.msg)).length +
    8 * (req.ring.getD req.signerIdx []).length + 40

private theorem lsagAnonSimHandler_growth {Cs Ds : ℕ}
    (hsTable : ∀ (n : ℕ) (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool)
      (ring : List (List Bool)) (msg : List Bool) (table : List (List Bool × List Bool))
      (sig : WordLSAGSig) (tbl' : List (List Bool × List Bool)),
      (sig, tbl') ∈ (F.lsagSampleIdealSign n d m hWord keyImage ring msg table).eval.support →
      (encList (encProd encBits encBits) tbl').length ≤
        (encList (encProd encBits encBits) table).length + Cs *
          ((encLSAGSampleIdealSignParams F ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) ^
            Ds)
    (ctx : LSAGAnonSimCtx F) (req : Bool × List Bool) (st : LSAGOracleState)
    {outWord : List Bool} {st' : LSAGOracleState}
    (hmem : (outWord, st') ∈ (ProbComp.eval (F.lsagAnonSimHandler ctx.secParam ctx.desc
      ctx.chalBits ctx.tagBase ctx.pkKeyImgs
      (fun k => ctx.forbidKeys.contains k) req st)).support) :
    (encLSAGOracleState st').length ≤
      (encLSAGOracleState st).length + F.lsagAnonGrowth Cs Ds (ctx, req.2) := by
  dsimp only [lsagAnonGrowth]
  rcases req with ⟨_ | _, word⟩
  · dsimp only [lsagAnonSimHandler] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte] at hmem
    split_ifs at hmem
    · supp_cases hmem with ⟨sigRes, hsign, _, rfl⟩
      have htbl := hsTable _ _ _ _ _ _ _ _ _ _ hsign
      rw [Nat.mul_assoc 2 Cs]
      change (encList (encProd encBits encBits) sigRes.2).length ≤
        (encList (encProd encBits encBits) st.table).length +
          Cs * ((encLSAGSampleIdealSignParams F (F.lsagAnonSignParams (ctx, word))).length + 1) ^ Ds
        at htbl
      generalize Cs * ((encLSAGSampleIdealSignParams F (F.lsagAnonSignParams (ctx, word))).length +
        1) ^ Ds = Q at htbl ⊢
      enc_len [encLSAGOracleState_apply, encLSAGROTable]
    · supp_cases hmem
      exact Nat.le_add_right _ _
  · dsimp only [lsagAnonSimHandler] at hmem
    simp only [↓reduceIte] at hmem
    supp_cases hmem with ⟨hres, hhash, _, rfl⟩
    have htbl := lsagAnonHashSim_growth hhash
    enc_len [encLSAGOracleState_apply, encLSAGROTable]

private theorem isPPTOn_runAnonSim {Caller α β : Type} {encC : Caller ↪ List Bool}
    {source : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Bool β}
    (hprogram : IsOraclePPTOn source output program)
    {mkCtx : Caller → LSAGAnonSimCtx F}
    (hmkCtx : ComputableInPolyTime mkCtx encC (encLSAGAnonSimCtx F))
    {prepare : Caller → α} (hprepare : ComputableInPolyTime prepare encC source)
    {initial : Caller → LSAGOracleState}
    (hinitial : ComputableInPolyTime initial encC encLSAGOracleState) :
    IsPPTOn encC (encProd output encLSAGOracleState) (fun c =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (F.lsagAnonSimHandler (mkCtx c).secParam (mkCtx c).desc (mkCtx c).chalBits
            (mkCtx c).tagBase (mkCtx c).pkKeyImgs (fun k => (mkCtx c).forbidKeys.contains k)))
        (program (prepare c))).run (initial c)) := by
  obtain ⟨Cs, Ds, hsTable⟩ := F.length_lsagSampleIdealSign_table_le
  have hgrowthOf : ComputableInPolyTime (F.lsagAnonGrowth Cs Ds)
      (encProd (encLSAGAnonSimCtx F) encBits) encUnary := by
    have _ : ComputableInPolyTime F.lsagAnonSignParams
        (encProd (encLSAGAnonSimCtx F) encBits) (encLSAGSampleIdealSignParams F) := by
      unfold lsagAnonSignParams
      realize_ppt
    unfold lsagAnonGrowth
    realize_ppt
  have hpair : ComputableInPolyTime (fun p : Caller × List Bool => (mkCtx p.1, p.2))
      (encProd encC encBits) (encProd (encLSAGAnonSimCtx F) encBits) :=
    (hmkCtx.comp (ComputableInPolyTime.fst encC encBits)).prod
      (ComputableInPolyTime.snd encC encBits)
  have hgrowth : PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
      (fun ⟨c, w⟩ => F.lsagAnonGrowth Cs Ds (mkCtx c, w)) := by
    simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      (hgrowthOf.comp hpair).polyBounded_length
  have hHandler : IsPPTOn (encHandlerCall encC encBool encLSAGOracleState)
      (encProd encBits encLSAGOracleState)
      (fun ⟨c, req, st⟩ =>
        F.lsagAnonSimHandler (mkCtx c).secParam (mkCtx c).desc (mkCtx c).chalBits
          (mkCtx c).tagBase (mkCtx c).pkKeyImgs (fun k => (mkCtx c).forbidKeys.contains k)
          req st) :=
    F.lsagAnonSimHandler_isPPT.preprocess
      ((hmkCtx.comp (ComputableInPolyTime.fst encC _)).prod
        (ComputableInPolyTime.snd encC _))
  exact hprogram.run_interpret_preprocess_of_bounded_growth
    (growth := fun c w => F.lsagAnonGrowth Cs Ds (mkCtx c, w))
    hprepare hHandler hinitial (fun _ _ => True) (fun _ => trivial) hgrowth
    fun c req st _ res hmem => ⟨trivial, F.lsagAnonSimHandler_growth hsTable _ req st hmem⟩

private abbrev AnonOut1 := (WordLSAGAnonChallenge × List Bool) × LSAGOracleState

private abbrev encAnonOut1 : AnonOut1 ↪ List Bool :=
  encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState

private abbrev AnonW3 (F : PrimeOrderGroupFamily) :=
  (AnonDDHWord F × AnonOut1) × (WordLSAGSig × List (List Bool × List Bool))

/-- `lsagAnonToMultiDDH` is a uniform strict-PPT single-secret Multi-DDH distinguisher whenever
`chalBits` is polynomial-time computable and `adv.IsPPT`. -/
theorem isPPT_lsagAnonToMultiDDH {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) (bit : Bool) :
    (F.lsagAnonToMultiDDH chalBits adv bit).IsPPT := by
  have _ := F.isPPTOn_lsagSampleIdealSign_tuple
  let p2Run : AnonW3 F.toPrimeOrderGroupFamily → ProbComp (Bool × LSAGOracleState) := fun r =>
    let w := r.1.1
    let out1 := r.1.2
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (F.lsagAnonSimHandler w.secParam w.desc (chalBits w.secParam) w.hWord w.pkKeyImgs
          (fun k => [out1.1.1.ring.getD out1.1.1.idx0 [],
            out1.1.1.ring.getD out1.1.1.idx1 []].contains k)))
      (adv.guess (w.secParam, out1.1.2, r.2.1))).run { out1.2 with table := r.2.2 }
  have hP1 : IsPPTOn (encAnonDDHWord F.toPrimeOrderGroupFamily) encAnonOut1
      (fun w : AnonDDHWord F.toPrimeOrderGroupFamily => (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (F.lsagAnonSimHandler w.secParam w.desc (chalBits w.secParam) w.hWord w.pkKeyImgs
            (fun _ => false)))
        (adv.choose (w.secParam, ⟨w.desc, w.hWord, w.pkKeyImgs.map Prod.fst⟩))).run {}) :=
    (F.isPPTOn_runAnonSim hPPT.choosePPT
      (mkCtx := fun w : AnonDDHWord F.toPrimeOrderGroupFamily =>
        ⟨w.secParam, w.desc, chalBits w.secParam, w.hWord, w.pkKeyImgs, []⟩)
      (prepare := fun w : AnonDDHWord F.toPrimeOrderGroupFamily =>
        (w.secParam, ⟨w.desc, w.hWord, w.pkKeyImgs.map Prod.fst⟩))
      (by realize_ppt) (by realize_ppt) (ComputableInPolyTime.const {})).congr fun _ => by simp
  have hP2 : IsPPTOn
      (encProd (encProd (encAnonDDHWord F.toPrimeOrderGroupFamily) encAnonOut1)
        (encProd encWordLSAGSig encLSAGROTable))
      (encProd encBool encLSAGOracleState) p2Run :=
    F.isPPTOn_runAnonSim hPPT.guessPPT
      (mkCtx := fun r : AnonW3 F.toPrimeOrderGroupFamily =>
        ⟨r.1.1.secParam, r.1.1.desc, chalBits r.1.1.secParam, r.1.1.hWord, r.1.1.pkKeyImgs,
          [r.1.2.1.1.ring.getD r.1.2.1.1.idx0 [], r.1.2.1.1.ring.getD r.1.2.1.1.idx1 []]⟩)
      (prepare := fun r : AnonW3 F.toPrimeOrderGroupFamily => (r.1.1.secParam, r.1.2.1.2, r.2.1))
      (initial := fun r : AnonW3 F.toPrimeOrderGroupFamily => { r.1.2.2 with table := r.2.2 })
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  let tailFn : AnonDDHWord F.toPrimeOrderGroupFamily → AnonOut1 → ProbComp Bool := fun w out1 =>
    let chalPk := out1.1.1.ring.getD (if bit then out1.1.1.idx1 else out1.1.1.idx0) []
    if F.lsagAnonChallengeValid w.desc w.hWord (w.pkKeyImgs.map Prod.fst) out1.2 out1.1.1 &&
        (w.pkKeyImgs.find? fun kv => kv.1 == chalPk).isSome then do
      let sigRes ← F.lsagSampleIdealSign w.secParam w.desc (chalBits w.secParam) w.hWord
        ((w.pkKeyImgs.find? fun kv => kv.1 == chalPk).getD ([], [])).2
        out1.1.1.ring out1.1.1.msg out1.2.table
      let res2 ← p2Run ((w, out1), sigRes)
      return res2.1
    else pure false
  have hTail : IsPPTOn (encProd (encAnonDDHWord F.toPrimeOrderGroupFamily) encAnonOut1) encBool
      (fun q : AnonDDHWord F.toPrimeOrderGroupFamily × AnonOut1 => tailFn q.1 q.2) := by
    dsimp only [tailFn]
    realize_ppt [lsagAnonChallengeValid]
  have hAll := (hP1.bind_with hTail).preprocess F.computableInPolyTime_multiDDHToWord
  rw [PrimeOrderGroupFamily.SingleSecretMultiDDHDistinguisher.isPPT_iff]
  refine hAll.congr fun x => congr_arg ProbComp.eval ?_
  have hforb : ∀ a b k : List Bool, ([a, b].contains k) = (k == a || k == b) := by
    intro a b k
    simp only [List.contains, List.elem_cons, List.elem_nil]
    cases k == a <;> cases k == b <;> rfl
  dsimp only [lsagAnonToMultiDDH, tailFn, p2Run]
  simp only [hforb]

/-! ### Shared polynomial query and encoding-length bounds -/

/-- Component length bounds extracted from an encoded Phase 1 output `(chal, st)`. -/
theorem lsagAnonChallenge_lens {chal : WordLSAGAnonChallenge} {st : List Bool} {B : ℕ}
    (h : (encProd encWordLSAGAnonChallenge encBits (chal, st)).length ≤ B) :
    chal.ring.length ≤ B ∧ (encList encBits chal.ring).length ≤ B ∧
      chal.msg.length ≤ B ∧ chal.idx0 ≤ B ∧ chal.idx1 ≤ B ∧ st.length ≤ B := by
  have hr : chal.ring.length ≤ (encList encBits chal.ring).length :=
    Turing.MultiTapeTM.length_le_length_encList encBits chal.ring
  have hlen : (encList encBits chal.ring).length + chal.msg.length +
      chal.idx0 + chal.idx1 + st.length ≤
      (encProd encWordLSAGAnonChallenge encBits (chal, st)).length := by
    enc_len [encWordLSAGAnonChallenge_apply]
  omega

/-- Bundled Phase 1 query-count, signing-ring-length, and output-length bounds for `adv.choose`. -/
@[expose] def LSAGAnonPhase1Bounds (adv : WordLSAGAnonAdversary F) (n : ℕ) (d : F.Desc)
    (hWord : List Bool) (pkList : List (List Bool)) (Q1 rm1 out1 : ℕ) : Prop :=
  let prog := adv.choose (n, ⟨d, hWord, pkList⟩)
  prog.IsQueryBounded Q1 ∧
  prog.QueriesSatisfy
    (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ rm1) ∧
  ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s₀ : Store) res1,
    res1 ∈ (ProbOracleComp.runWith oracle prog s₀).support →
      (encProd encWordLSAGAnonChallenge encBits res1.1).length ≤ out1

/-- Bundled Phase 2 query-count and signing-ring-length bounds for `adv.guess`. -/
@[expose] def LSAGAnonGuessBounds (adv : WordLSAGAnonAdversary F) (n Q2 rm2 : ℕ)
    (stWord : List Bool) (sig : WordLSAGSig) : Prop :=
  (adv.guess (n, stWord, sig)).IsQueryBounded Q2 ∧
  (adv.guess (n, stWord, sig)).QueriesSatisfy
    (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ rm2)

/-- Polynomial Phase 1 query-count, ring-length, and output-length bounds for a strict-PPT
anonymity adversary on ideal-distributed group inputs. -/
theorem exists_lsagAnonChooseBounds (setup : ℕ → PMF F.Desc) {ringSize : ℕ → ℕ}
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) :
    ∃ Q1 rm1 out1 : ℕ → ℕ,
      PolynomiallyBounded Q1 ∧ PolynomiallyBounded rm1 ∧ PolynomiallyBounded out1 ∧
      ∀ n, ∀ d ∈ (setup n).support,
        ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
          F.LSAGAnonPhase1Bounds adv n d (F.encode d (beta • F.generator d))
            (List.ofFn fun i => F.encode d (sks i • F.generator d)) (Q1 n) (rm1 n) (out1 n) := by
  obtain ⟨pubC, pubD, _, hIdeal⟩ :=
    F.exists_length_encWordLSAGPublicInput_both_le setup hdesc hring
  obtain ⟨cQ, dQ, hQB⟩ := hPPT.choosePPT.query_bounds
  obtain ⟨dc, dd, hReq⟩ := length_decoderWordLSAGSignReq_ring_le
  obtain ⟨cO, dO, hOut⟩ := hPPT.choosePPT.length_le
  let pubB : ℕ → ℕ := fun n => pubC * (n + 1) ^ pubD
  let Q1 : ℕ → ℕ := fun n => cQ * (pubB n + 1) ^ dQ
  let rm1 : ℕ → ℕ := fun n => dc * (Q1 n + 1) ^ dd
  let out1 : ℕ → ℕ := fun n => cO * (pubB n + 1) ^ dO
  refine ⟨Q1, rm1, out1, ?_, ?_, ?_, fun n d hdn beta sks => ?_⟩
  · dsimp [Q1, pubB]
    fun_prop
  · dsimp [rm1, Q1, pubB]
    fun_prop
  · dsimp [out1, pubB]
    fun_prop
  have hx := hIdeal n d hdn beta sks
  obtain ⟨hqb, hqs⟩ := hQB _
  have hQle : cQ * ((encProd encUnary (encWordLSAGPublicInput F)
      (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length + 1) ^ dQ ≤ Q1 n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) _)
  refine ⟨hqb.mono hQle, hqs.mono fun q hq _ => ?_, fun Store oracle s₀ res1 hmem => ?_⟩
  · exact (hReq q.2).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hq.trans hQle) 1) _))
  · exact (hOut _ Store oracle s₀ res1.2 res1.1 hmem).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) _))

/-- Polynomial Phase 2 query-count and ring-length bounds derived from bounds on the saved state
and challenge signature encodings. -/
theorem exists_guessBounds_of_sigLen {outLen1 sigLenB : ℕ → ℕ}
    (hout1 : PolynomiallyBounded outLen1) (hsig : PolynomiallyBounded sigLenB)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) :
    ∃ Q2 rm2 : ℕ → ℕ, PolynomiallyBounded Q2 ∧ PolynomiallyBounded rm2 ∧
      ∀ n (stWord : List Bool) (sig : WordLSAGSig),
        stWord.length ≤ outLen1 n → (encWordLSAGSig sig).length ≤ sigLenB n →
        F.LSAGAnonGuessBounds adv n (Q2 n) (rm2 n) stWord sig := by
  obtain ⟨cQ, dQ, hQB⟩ := hPPT.guessPPT.query_bounds
  obtain ⟨dc, dd, hReq⟩ := length_decoderWordLSAGSignReq_ring_le
  let inB : ℕ → ℕ := fun n => 2 * n + 2 * (2 * outLen1 n + sigLenB n + 2) + 2
  let Q2 : ℕ → ℕ := fun n => cQ * (inB n + 1) ^ dQ
  let rm2 : ℕ → ℕ := fun n => dc * (Q2 n + 1) ^ dd
  refine ⟨Q2, rm2, ?_, ?_, fun n stWord sig hst hsg => ?_⟩
  · dsimp [Q2, inB]
    fun_prop
  · dsimp [rm2, Q2, inB]
    fun_prop
  have hsg' : (delimit sig.keyImage ++ (delimit sig.c0 ++ encList encBits sig.resp)).length ≤
      sigLenB n := hsg
  have hin : (encProd encUnary (encProd encBits encWordLSAGSig) (n, stWord, sig)).length ≤
      inB n := by
    dsimp [inB]
    enc_len at hsg' ⊢
  obtain ⟨hqb, hqs⟩ := hQB (n, stWord, sig)
  have hQle : cQ * ((encProd encUnary (encProd encBits encWordLSAGSig)
      (n, stWord, sig)).length + 1) ^ dQ ≤ Q2 n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) _)
  exact ⟨hqb.mono hQle, hqs.mono fun q hq _ =>
    (hReq q.2).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hq.trans hQle) 1) _))⟩

/-- Polynomial bounds on group-element encodings and scalar bit-words over `setup`. -/
theorem exists_setupEncodeBounds (setup : ℕ → PMF F.Desc)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    ∃ elemB ordB : ℕ → ℕ, PolynomiallyBounded elemB ∧ PolynomiallyBounded ordB ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemB n) ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ s : ZMod (F.order d), s.val.bits.length ≤ ordB n) := by
  have ⟨cd, kd, hd⟩ := hdesc
  obtain ⟨ce, ke, he⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  obtain ⟨co, ko, ho⟩ :=
    F.toPrimeOrderGroupFamily.computableInPolyTime_order.polyBounded_length.exists_le
  let elemB : ℕ → ℕ := fun n => ce * (cd * (n + 1) ^ kd + 1) ^ ke
  let ordB : ℕ → ℕ := fun n => co * (cd * (n + 1) ^ kd + 1) ^ ko
  refine ⟨elemB, ordB, ?_, ?_, ?_, ?_⟩
  · dsimp [elemB]
    fun_prop
  · dsimp [ordB]
    fun_prop
  · intro n d hdn x
    refine (he d x).trans ?_
    dsimp [elemB]
    have := hd n d hdn
    gcongr
  · intro n d hdn s
    have hsz : (encNat s.val).length ≤ (encNat (F.order d)).length :=
      length_encNat_mono (Nat.le_of_lt (ZMod.val_lt s))
    have hord : s.val.bits.length ≤ co * ((F.encDesc d).length + 1) ^ ko := by
      simpa only [encNat_apply] using hsz.trans (ho d)
    refine hord.trans ?_
    dsimp [ordB]
    have := hd n d hdn
    gcongr

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
