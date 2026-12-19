/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityBase
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Stolen-Verifier Client-to-Server Separation for Bare Salted-Hash `PAKE-to-aPAKE`

This module proves that even in the local programmable random-oracle `(fpake, fro)`-hybrid model,
the bare salted-hash `PAKE-to-aPAKE` compiler (`pakeToApakeLocalProtocol`) without asymmetric
client-to-server authentication does **not** UC-realize unmodified `fapakeUniform`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.APAKE`):

On `C = {1}` (honest server `0`, corrupted client `1`), the `9`-call environment
`stolenVerifierImpersonateEnv` registers a random `κ`-bit password `pw` on honest server `0`,
triggers `compromiseFile`, steals `(salt, rw)` via `readPwdFile`, opens a server session, and uses
`rw` directly in `fpake.testPwd` + `fpake.newKey` + `deliverClientConfirm` to force honest server
`0` to accept a chosen session key `[]` with probability `1`. In `fapakeUniform`, `impersonate`
compromises only client sessions `(1, sid)` and never server sessions `(0, sid)`, so forcing
honest server `0` to output a key requires guessing `pw`, which succeeds with probability at most
`4 * pS.eval κ / 2 ^ κ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.stolenVerifierImpersonateEnv`: `9`-call local environment
  separating `pakeToApakeLocalProtocol` from unmodified `fapakeUniform` on `C = {1}` after
  `compromiseFile`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.stolenVerifierImpersonateEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_pakeToApakeLocal_stolenVerifier`: call-budget
  certificate and real-world execution analysis proving acceptance probability `1` against
  `pakeToApakeLocalProtocol`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_fapake_stolenVerifier_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.advantage_pakeToApakeLocal_stolenVerifier_ge`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.not_realizes_pakeToApakeLocal_fapake`: quantitative ideal
  upper bound, distinguishing advantage lower bound, and asymptotic stolen-verifier separation
  against unmodified `fapakeUniform`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability ForMathlib.List
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open scoped NNReal ENNReal

/-- `9`-call local-UC environment separating `pakeToApakeLocalProtocol` from unmodified
`fapakeUniform` on `C = {1}`: registers a random `κ`-bit password on honest server `0`, triggers
`compromiseFile`, steals `(salt, rw)`, opens a server session, uses `rw` in `fpake.testPwd` +
`fpake.newKey` + `deliverClientConfirm` to force honest server `0` to output `key []`, and polls
honest server `0`. -/
@[expose] def stolenVerifierImpersonateEnv :
    Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :=
  fun κ _ => do
    let pw ← ProbOracleComp.sample (BitString.uniformBits κ)
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (.inl (0, .storePwdFile ⟨[]⟩ pw))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (.inl (0, .compromiseFile ⟨[]⟩))
    let rFile ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (.inr (.inr (.outer (.readPwdFile ⟨[]⟩))))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (.inl (0, .serverSession ⟨[]⟩ ⟨[]⟩))
    match rFile with
    | .inr (.inl (.pwdFile (some (_, rw)))) =>
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (.inr (.inr (.sub 0 (.inr (.testPwd ⟨[]⟩ 0 rw)))))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (.inr (.inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0 (some { key := [], kcS := [], kcC := [] }))))))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (.inr (.inr (.outer (.deliverClientConfirm ⟨[]⟩ []))))
      let out ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (.inl (0, .poll ⟨[]⟩))
      return decide (out = some (.key []))
    | _ => return false

/-- `stolenVerifierImpersonateEnv` makes at most `9` calls per execution. -/
theorem stolenVerifierImpersonateEnv_polyBounded :
    stolenVerifierImpersonateEnv.PolyBounded 9 := fun κ _ => by
  rw [Polynomial.eval_ofNat, show (9 : ℕ) = 1 + (1 + (1 + (1 + (1 + 4)))) by norm_num]
  refine (Machine.isQueryBounded_sample (BitString.uniformBits_isQueryBounded κ)).bind fun _ => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun rFile => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ => ?_
  rcases rFile with _ | (nr | _) <;> try exact OracleComp.IsCostBounded.pure _ 4
  rcases nr with (_ | ⟨_, _⟩) | _ | _ | _ <;> try exact OracleComp.IsCostBounded.pure _ 4
  rw [show (4 : ℕ) = 1 + (1 + (1 + (1 + 0))) by norm_num]
  exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0

private theorem liftHetMultiParty_sample_bind' {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    {α β : Type} (p : ProbComp α)
    (k : α → ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) β) :
    liftHetMultiParty (NQ := NQ) (NR := NR) (ProbOracleComp.sample p >>= k) =
      ProbOracleComp.sample p >>= fun a => liftHetMultiParty (NQ := NQ) (NR := NR) (k a) := by
  rw [liftHetMultiParty_bind]
  refine congrArg (· >>= _) ?_
  change OracleComp.interpret _ (ProbOracleComp.sample p) = _
  rw [ProbOracleComp.interpret_sample, ← OracleComp.substitute_eq_interpret]
  rfl

/-- Subroutine state of `(fpakeBundle, froBits)` under static client corruption `C = {1}`. -/
private abbrev localC1SubState (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (pSt : PAKEState PAKEKeyBundle) (cache : List (PAKEtoAPAKEHashQuery × List Bool)) :
    (hetSessionRouter ({1} : Finset (Fin 2)) fun j =>
      pakeToApakeSubProtocols outLen keyLen kcLen j κ {1}).State :=
  fun j => match j with
    | 0 => pSt
    | 1 => { secParam := κ, cache := cache }

private abbrev localC1SubM (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) :=
  hetSessionRouter ({1} : Finset (Fin 2)) fun j =>
    pakeToApakeSubProtocols outLen keyLen kcLen j κ {1}

private abbrev localC1Wrap (saltLen : ℕ → ℕ) (κ : ℕ) :=
  pkgMultiHybridWrap
    (NQ := fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (hetReplyPkg 2 pakeToApakeSubOut pakeToApakeSubBackR).inj
    (pakeToApakeLocalHybrid true saltLen κ {1})

private theorem localC1_party0_run (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (x : APAKEInput) (s : PAKEtoAPAKEState)
    (sub : (localC1SubM outLen keyLen kcLen κ).State) :
    ((corruptRouter ({1} : Finset (Fin 2))
        (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})).handle (.inl (0, x))).run
        (s, sub) =
      Equiv.prodAssoc _ _ _ <$> (localC1SubM outLen keyLen kcLen κ).runFrom
        (liftHetMultiParty (((pakeToApakeLocalHybrid true saltLen κ {1}).handle
          (.inl (0, x))).run s)) sub := by
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [corruptRouter_handle_inl_of_notMem _ _ h01]
  rfl

private theorem localC1_outer_run (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (nq : PAKEtoAPAKENetQ) (s : PAKEtoAPAKEState)
    (sub : (localC1SubM outLen keyLen kcLen κ).State) :
    ((corruptRouter ({1} : Finset (Fin 2))
        (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})).handle
        (.inr (.inr (.outer nq)))).run (s, sub) =
      Prod.map Sum.inr id <$> (Equiv.prodAssoc _ _ _ <$>
        (localC1SubM outLen keyLen kcLen κ).runFrom
          (Prod.map Sum.inl id <$> liftHetMultiParty
            (((pakeToApakeLocalHybrid true saltLen κ {1}).handle (.inr nq)).run s)) sub) := by
  erw [corruptRouter_handle_inr_inr, StateT.run_map]
  change Prod.map Sum.inr id <$> (Equiv.prodAssoc _ _ _ <$>
    (localC1SubM outLen keyLen kcLen κ).runFrom
      (liftHetMultiParty (((Sum.inl : PAKEtoAPAKENetR → PAKEtoAPAKELocalNetR) <$>
        (pakeToApakeLocalHybrid true saltLen κ {1}).handle (.inr nq)).run s)) sub) = _
  erw [StateT.run_map, liftHetMultiParty_map]
  rfl

private theorem localC1_subPAKE_pure (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (q : Fin 2 × PAKEInput ⊕ RoutedNetQ 2 PAKEInput (PAKEBackQ PAKEKeyBundle))
    (pSt pSt' : PAKEState PAKEKeyBundle)
    (r : protocolSpec 2 PAKEInput (PAKEOutput PAKEKeyBundle)
      (RoutedNetQ 2 PAKEInput (PAKEBackQ PAKEKeyBundle))
      (RoutedNetR (PAKEOutput PAKEKeyBundle) PAKEBackR) q)
    (cache : List (PAKEtoAPAKEHashQuery × List Bool))
    (hq : ((corruptRouter ({1} : Finset (Fin 2))
        ((fpakeBundle keyLen kcLen).toProtocol κ {1})).handle q).run pSt = pure (r, pSt')) :
    ((localC1SubM outLen keyLen kcLen κ).handle ⟨0, q⟩).run
        (localC1SubState outLen keyLen kcLen κ pSt cache) =
      pure (r, localC1SubState outLen keyLen kcLen κ pSt' cache) := by
  change Prod.map id (Function.update (localC1SubState outLen keyLen kcLen κ pSt cache) 0) <$>
    ((corruptRouter ({1} : Finset (Fin 2))
      ((fpakeBundle keyLen kcLen).toProtocol κ {1})).handle q).run pSt = _
  rw [hq]
  erw [map_pure]
  dsimp only [Prod.map, id_eq]
  congr 2
  funext j
  fin_cases j <;> rfl

private theorem localC1_party0_pure (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (x : APAKEInput) (s s' : PAKEtoAPAKEState) (r : Option (APAKEOutput (List Bool)))
    (sub : (localC1SubM outLen keyLen kcLen κ).State)
    (hcore : ((pakeToApakeLocalHybrid true saltLen κ {1}).handle (.inl (0, x))).run s =
      pure (r, s')) :
    ((corruptRouter ({1} : Finset (Fin 2))
        (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})).handle (.inl (0, x))).run
        (s, sub) =
      pure (r, (s', sub)) := by
  rw [localC1_party0_run, hcore]
  erw [Machine.runFrom_pure, map_pure]
  rfl

private theorem localC1_sub0_pure (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (nq : RoutedNetQ 2 PAKEInput (PAKEBackQ PAKEKeyBundle))
    (s : PAKEtoAPAKEState)
    (sub sub' : (localC1SubM outLen keyLen kcLen κ).State)
    (r : RoutedNetR (PAKEOutput PAKEKeyBundle) PAKEBackR)
    (hsub : ((localC1SubM outLen keyLen kcLen κ).handle ⟨0, .inr nq⟩).run sub = pure (r, sub')) :
    ((corruptRouter ({1} : Finset (Fin 2))
        (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})).handle
        (.inr (.inr (.sub 0 nq)))).run (s, sub) =
      pure (.inr (.inr ⟨0, r⟩), (s, sub')) := by
  erw [corruptRouter_handle_inr_inr, StateT.run_map]
  change Prod.map Sum.inr id <$> (Equiv.prodAssoc _ _ _ <$>
    (localC1SubM outLen keyLen kcLen κ).runFrom
      (((localC1Wrap saltLen κ).handle (.inr (.sub 0 nq))).run s) sub) = _
  have hW : ((localC1Wrap saltLen κ).handle (.inr (.sub 0 nq))).run s =
      (fun r' => ((Sum.inr ⟨(0 : Fin 2), r'⟩ : PAKEtoAPAKELocalNetR), s)) <$>
        ProbOracleComp.query
          (spec := hetSessionSpec 2 pakeToApakeSubIn pakeToApakeSubOut
            (fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
            (fun j => RoutedNetR (pakeToApakeSubOut j) (pakeToApakeSubBackR j)))
          ⟨0, .inr nq⟩ := by
    dsimp only [localC1Wrap, pkgMultiHybridWrap, hetReplyPkg]
    erw [StateT.run_lift, bind_pure_comp, Functor.map_map]
  rw [hW]
  erw [Machine.runFrom_map, Machine.runFrom_query, hsub, map_pure]
  rfl

/-- Real-world registration step (`storePwdFile` at honest server `0`) for
`pakeToApakeLocalProtocol` on `C = {1}`: draws a fresh `salt` and `rw`, stores the file entry, and
caches `({ uid := ⟨[]⟩, salt, pw }, rw)` in `froBits`. -/
private theorem pakeToApakeLocal_C1_storePwdFile_handle
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool) :
    let M := corruptRouter ({1} : Finset (Fin 2))
      (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := false, clientCorrupt := true }
    let p0C1 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := false, corrupt1 := true }
    Machine.closeEval ((M.handle (.inl (0, .storePwdFile ⟨[]⟩ pw))).run
        ((s0, localC1SubState outLen keyLen kcLen κ p0C1 []) : M.State)) =
      (BitString.uniformList (saltLen κ)).bind fun salt =>
        let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
        (BitString.uniformList (outLen κ)).map fun rw =>
          (none, ((s0.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := false },
            localC1SubState outLen keyLen kcLen κ p0C1 [(hq, rw)]) : M.State)) := by
  intro M s0 p0C1
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  let sub0 := localC1SubState outLen keyLen kcLen κ p0C1 []
  have hcore : ((pakeToApakeLocalHybrid true saltLen κ {1}).handle
      (.inl (0, .storePwdFile ⟨[]⟩ pw))).run s0 =
      (ProbOracleComp.sample (BitString.uniformBits (saltLen κ)) >>= fun salt =>
        ProbOracleComp.query
          (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut)
          ⟨1, 0, { uid := ⟨[]⟩, salt := salt, pw := pw }⟩ >>= fun mrw =>
        pure (none,
          s0.setFile ⟨[]⟩ { salt := salt, rw := mrw.getD [], compromised := false })) := by
    simp [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h01, s0, PAKEtoAPAKEState.getFile]
  erw [localC1_party0_run, hcore, liftHetMultiParty_sample_bind']
  uc_norm
  rw [BitString.eval_uniformBits]
  refine congrArg ((BitString.uniformList (saltLen κ)).bind ·) (funext fun salt => ?_)
  have hsubRO : Machine.closeEval (((localC1SubM outLen keyLen kcLen κ).handle
      ⟨1, .inl (0, { uid := ⟨[]⟩, salt := salt, pw := pw })⟩).run sub0) =
      (BitString.uniformList (outLen κ)).map fun rw =>
        (some rw, localC1SubState outLen keyLen kcLen κ p0C1
          [({ uid := ⟨[]⟩, salt := salt, pw := pw }, rw)]) := by
    have hro0 : ((corruptRouter ({1} : Finset (Fin 2)) ((froBits outLen).toProtocol κ {1})).handle
        (.inl (0, { uid := ⟨[]⟩, salt := salt, pw := pw }))).run (sub0 1) =
        (fun rval => (some rval, (⟨κ, [({ uid := ⟨[]⟩, salt := salt, pw := pw }, rval)]⟩ :
          RandomOracleState PAKEtoAPAKEHashQuery (List Bool)))) <$>
          ProbOracleComp.sample (BitString.uniformBits (outLen κ)) := by
      simp [sub0, localC1SubState, corruptRouter, froBits, fro, evalRandomOracle,
        IdealFunctionality.toProtocol, StateT.run, h01, memoize, List.lookup_nil,
        ProbOracleComp.sample_map]
    change Machine.closeEval (Prod.map id (Function.update sub0 1) <$>
      ((corruptRouter ({1} : Finset (Fin 2)) ((froBits outLen).toProtocol κ {1})).handle
        (.inl (0, { uid := ⟨[]⟩, salt := salt, pw := pw }))).run (sub0 1)) = _
    erw [hro0]
    uc_norm
    rw [BitString.eval_uniformBits]
    exact congrArg (· <$> BitString.uniformList (outLen κ))
      (funext fun rval => Prod.ext rfl (funext fun j => by fin_cases j <;> rfl))
  erw [liftHetMultiParty_bind, liftHetMultiParty_query_inr]
  uc_norm
  erw [hsubRO]
  uc_norm
  refine congrArg ((BitString.uniformList (outLen κ)).bind ·) (funext fun rw => ?_)
  erw [show ∀ x, liftHetMultiParty (NQ := fun j => RoutedNetQ 2 (pakeToApakeSubIn j)
      (pakeToApakeSubBackQ j)) (NR := fun j => RoutedNetR (pakeToApakeSubOut j)
      (pakeToApakeSubBackR j)) (pure x) = pure x from fun _ => rfl,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Real-world server-session opening step (`serverSession` at honest server `0`) for
`pakeToApakeLocalProtocol` on `C = {1}`: records the server session and opens `fpakeBundle` on
`rw`. -/
private theorem pakeToApakeLocal_C1_serverSession_handle
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (salt rw : List Bool)
    (cache : List (PAKEtoAPAKEHashQuery × List Bool)) :
    let M := corruptRouter ({1} : Finset (Fin 2))
      (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := false, clientCorrupt := true }
    let s1 := s0.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := true }
    let s2 := s1.setServer ⟨[]⟩ { uid := ⟨[]⟩, salt := salt }
    let p0C1 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := false, corrupt1 := true }
    let p1 := p0C1.setRecord 0 ⟨[]⟩ { password := rw }
    (M.handle (.inl (0, .serverSession ⟨[]⟩ ⟨[]⟩))).run
        ((s1, localC1SubState outLen keyLen kcLen κ p0C1 cache) : M.State) =
      pure (none, ((s2, localC1SubState outLen keyLen kcLen κ p1 cache) : M.State)) := by
  intro M s0 s1 s2 p0C1 p1
  have hcore5 : ((pakeToApakeLocalHybrid true saltLen κ {1}).handle
      (.inl (0, .serverSession ⟨[]⟩ ⟨[]⟩))).run s1 =
      (ProbOracleComp.query
        (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut)
        ⟨0, 0, .newSession ⟨[]⟩ rw⟩ >>= fun _ =>
        pure ((none : Option (APAKEOutput (List Bool))), s2)) := by
    simp only [s2, s1, s0, pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run,
      PAKEtoAPAKEState.getFile, PAKEtoAPAKEState.setFile, PAKEtoAPAKEState.getServer,
      Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, List.lookup_cons_self,
      List.lookup_nil, upsertAssoc]
    erw [bind_pure_comp]
  rw [localC1_party0_run, hcore5]
  erw [liftHetMultiParty_bind, liftHetMultiParty_query_inr,
    Machine.runFrom_query_bind_of_pure (localC1SubM outLen keyLen kcLen κ)
      (localC1_subPAKE_pure outLen keyLen kcLen κ (.inl (0, .newSession ⟨[]⟩ rw))
        p0C1 p1 none cache (by
        simp [corruptRouter, fpakeBundle, fpake, fpakeOnInput, IdealFunctionality.toProtocol,
          StateT.run, p0C1, p1, PAKEState.isCorrupt, PAKEState.getRecord,
          ProbOracleComp.sample_pure])), Machine.runFrom_pure, map_pure]
  rfl

/-- Real-world client-confirmation step (`deliverClientConfirm ⟨[]⟩ []`) for
`pakeToApakeLocalProtocol` on `C = {1}` after `fpakeBundle` delivers the all-empty key bundle:
accepts and stores `outcome := some (.key [])` at honest server `0`. -/
private theorem pakeToApakeLocal_C1_deliverClientConfirm_handle
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (salt rw : List Bool)
    (cache : List (PAKEtoAPAKEHashQuery × List Bool)) :
    let M := corruptRouter ({1} : Finset (Fin 2))
      (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := false, clientCorrupt := true }
    let s1 := s0.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := true }
    let s2 := s1.setServer ⟨[]⟩ { uid := ⟨[]⟩, salt := salt }
    let s3 := s2.setServer ⟨[]⟩ { uid := ⟨[]⟩, salt := salt, outcome := some (.key []) }
    let eb : PAKEKeyBundle := { key := [], kcS := [], kcC := [] }
    let p0C1 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := false, corrupt1 := true }
    let p3 := p0C1.setRecord 0 ⟨[]⟩ { password := rw, status := .compromised, key := some eb }
    (M.handle (.inr (.inr (.outer (.deliverClientConfirm ⟨[]⟩ []))))).run
        ((s2, localC1SubState outLen keyLen kcLen κ p3 cache) : M.State) =
      pure (.inr (.inl (.ack true)),
        ((s3, localC1SubState outLen keyLen kcLen κ p3 cache) : M.State)) := by
  intro M s0 s1 s2 s3 eb p0C1 p3
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hcore8 : ((pakeToApakeLocalHybrid true saltLen κ {1}).handle
      (.inr (.deliverClientConfirm ⟨[]⟩ []))).run s2 =
      (ProbOracleComp.query
        (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut)
        ⟨0, 0, .poll ⟨[]⟩⟩ >>= fun out =>
        match extractBundle out with
        | some b => pure (.ack true, s2.setServer ⟨[]⟩
            { uid := ⟨[]⟩, salt := salt,
              outcome := some (if b.kcC = [] then .key b.key else .abort) })
        | none => pure (.ack false, s2)) := by
    simp [s2, pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run,
      PAKEtoAPAKEState.getServer, PAKEtoAPAKEState.setServer]
    rfl
  rw [localC1_outer_run, hcore8]
  erw [liftHetMultiParty_bind, liftHetMultiParty_query_inr, Machine.runFrom_map,
    Machine.runFrom_query_bind_of_pure (localC1SubM outLen keyLen kcLen κ)
      (localC1_subPAKE_pure outLen keyLen kcLen κ (.inl (0, .poll ⟨[]⟩))
        p3 p3 (some (.key eb)) cache (by
        simp [corruptRouter, fpakeBundle, fpake, fpakeOnInput, IdealFunctionality.toProtocol,
          StateT.run, h01, p3, p0C1, PAKEState.isCorrupt, PAKEState.getRecord, PAKEState.setRecord,
          upsertAssoc, ProbOracleComp.sample_pure]))]
  dsimp only [extractBundle, eb]
  erw [ite_eq_left rfl, Machine.runFrom_pure, map_pure]
  rfl

/-- Real-world execution of `stolenVerifierImpersonateEnv` against
`(pakeToApakeLocalProtocol, dummyAdversary)` on `C = {1}` outputs `true` with probability `1`. -/
theorem eval_exec_pakeToApakeLocal_stolenVerifier
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    (exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) {1} stolenVerifierImpersonateEnv κ z).eval = PMF.pure true := by
  let M := corruptRouter ({1} : Finset (Fin 2))
    (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})
  let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := false, clientCorrupt := true }
  let p0C1 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := false, corrupt1 := true }
  let sub0 := localC1SubState outLen keyLen kcLen κ p0C1 []
  let eb : PAKEKeyBundle := { key := [], kcS := [], kcC := [] }
  have hinit : M.init.eval = PMF.pure ((s0, sub0) : M.State) := by
    have hpi : ProbComp.eval (OracleComp.pi fun j =>
        (corruptRouter ({1} : Finset (Fin 2))
          (pakeToApakeSubProtocols outLen keyLen kcLen j κ {1})).init) = PMF.pure sub0 := by
      rw [show (fun j => (corruptRouter ({1} : Finset (Fin 2))
          (pakeToApakeSubProtocols outLen keyLen kcLen j κ {1})).init) =
          (fun j => pure (sub0 j)) from funext fun j => by fin_cases j <;> rfl]
      exact ProbComp.eval_pi_pure _
    change ProbComp.eval ((pakeToApakeLocalHybrid true saltLen κ {1}).init >>= fun s₁ =>
      (OracleComp.pi fun j => (corruptRouter ({1} : Finset (Fin 2))
        (pakeToApakeSubProtocols outLen keyLen kcLen j κ {1})).init) >>=
        fun s₂ => pure (s₁, s₂)) = _
    rw [ProbComp.eval_bind, show ProbComp.eval
        (pakeToApakeLocalHybrid true saltLen κ {1}).init = PMF.pure s0 from ProbComp.eval_pure _]
    erw [PMF.pure_bind, ProbComp.eval_bind, hpi, PMF.pure_bind, ProbComp.eval_pure]
    rfl
  rw [exec_dummyAdversary]
  change (M.run (stolenVerifierImpersonateEnv κ z)).eval = PMF.pure true
  rw [Machine.eval_run_of_init_pure M (stolenVerifierImpersonateEnv κ z) hinit]
  dsimp only [stolenVerifierImpersonateEnv]
  uc_norm
  rw [BitString.eval_uniformBits]
  drop_uniform with pw
  erw [pakeToApakeLocal_C1_storePwdFile_handle saltLen outLen keyLen kcLen κ pw, PMF.bind_bind]
  drop_uniform with salt
  erw [PMF.bind_map]
  drop_uniform with rw
  erw [Function.comp_apply]
  let cache := [(({ uid := ⟨[]⟩, salt := salt, pw := pw } : PAKEtoAPAKEHashQuery), rw)]
  let s1 := s0.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := true }
  let s2 := s1.setServer ⟨[]⟩ { uid := ⟨[]⟩, salt := salt }
  let s3 := s2.setServer ⟨[]⟩ { uid := ⟨[]⟩, salt := salt, outcome := some (.key []) }
  let p1 := p0C1.setRecord 0 ⟨[]⟩ { password := rw }
  let p2 := p0C1.setRecord 0 ⟨[]⟩ { password := rw, status := .compromised }
  let p3 := p0C1.setRecord 0 ⟨[]⟩ { password := rw, status := .compromised, key := some eb }
  have h3 := localC1_party0_pure saltLen outLen keyLen kcLen κ (.compromiseFile ⟨[]⟩)
    (s0.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := false }) s1 none
    (localC1SubState outLen keyLen kcLen κ p0C1 cache) (by
      simp [s1, s0, pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run,
        PAKEtoAPAKEState.getFile, PAKEtoAPAKEState.setFile, upsertAssoc])
  have h4 : (M.handle (.inr (.inr (.outer (.readPwdFile ⟨[]⟩))))).run
      (s1, localC1SubState outLen keyLen kcLen κ p0C1 cache) =
      pure (.inr (.inl (.pwdFile (some (salt, rw)))),
        (s1, localC1SubState outLen keyLen kcLen κ p0C1 cache)) := by
    rw [localC1_outer_run, show ((pakeToApakeLocalHybrid true saltLen κ {1}).handle
        (.inr (.readPwdFile ⟨[]⟩))).run s1 = pure (.pwdFile (some (salt, rw)), s1) by
      simp [s1, pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run,
        PAKEtoAPAKEState.getFile, PAKEtoAPAKEState.setFile]]
    erw [map_pure]
    rfl
  have h6 := localC1_sub0_pure saltLen outLen keyLen kcLen κ (.inr (.testPwd ⟨[]⟩ 0 rw)) s2 _ _ _
    (localC1_subPAKE_pure outLen keyLen kcLen κ (.inr (.inr (.testPwd ⟨[]⟩ 0 rw)))
      p1 p2 (.inr (.testResult true)) cache (by
      dsimp only [corruptRouter, routeNet, fpakeBundle, fpake, IdealFunctionality.toProtocol]
      rw [StateT.run_map]
      simp [StateT.run, fpakeOnBackdoor, p1, p2, p0C1, PAKEState.getRecord, PAKEState.setRecord,
        upsertAssoc, ProbOracleComp.sample_pure]))
  have h7 := localC1_sub0_pure saltLen outLen keyLen kcLen κ (.inr (.newKey ⟨[]⟩ 0 (some eb))) s2
    _ _ _ (localC1_subPAKE_pure outLen keyLen kcLen κ (.inr (.inr (.newKey ⟨[]⟩ 0 (some eb))))
      p2 p3 (.inr (.keyDelivered (some { status := .compromised, completed := true }))) cache (by
      dsimp only [corruptRouter, routeNet, fpakeBundle, fpake, IdealFunctionality.toProtocol]
      rw [StateT.run_map]
      simp [StateT.run, fpakeOnBackdoor, p2, p3, p0C1, PAKEState.getRecord, PAKEState.setRecord,
        upsertAssoc, ProbOracleComp.sample_pure]))
  have h9 := localC1_party0_pure saltLen outLen keyLen kcLen κ (.poll ⟨[]⟩) s3 s3 (some (.key []))
    (localC1SubState outLen keyLen kcLen κ p3 cache) (by
      simp [s3, pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run,
        PAKEtoAPAKEState.getServer, PAKEtoAPAKEState.setServer])
  dsimp only
  erw [h3]
  uc_norm
  erw [h4]
  uc_norm
  erw [pakeToApakeLocal_C1_serverSession_handle saltLen outLen keyLen kcLen κ salt rw cache]
  uc_norm
  dsimp only
  erw [h6]
  uc_norm
  erw [h7]
  uc_norm
  erw [pakeToApakeLocal_C1_deliverClientConfirm_handle saltLen outLen keyLen kcLen κ salt rw cache]
  uc_norm
  erw [h9]
  uc_norm
  simp

/-! ### Password-blind `C = {1}` `fapake` abstraction and ideal-world upper bound -/

/-- Abstract `C = {1}` state of `fapakeUniform` after `compromiseFile`: either no server session
is open (`none`), or server session `(0, ⟨[]⟩)` is open with flags `(interrupted, aborted)`. -/
private abbrev BlindC1State : Type := Option (Bool × Bool)

/-- Concrete `fapakeUniform` state corresponding to `BlindC1State` for a hidden password `pw`. -/
private def fapakeC1StateOf (κ : ℕ) (pw : List Bool) (st : BlindC1State) :
    APAKEState (List Bool) :=
  { secParam := κ
    serverCorrupt := false
    clientCorrupt := true
    files := [(⟨[]⟩, { password := pw, compromised := true })]
    sessions := match st with
      | none => []
      | some (interrupted, aborted) =>
        [({ party := 0, sid := ⟨[]⟩ },
          { uid := ⟨[]⟩
            password := none
            status := if interrupted then .interrupted else .fresh
            outcome := if aborted then some .abort else none })] }

/-- Password-blind transition of `fapakeUniform` on `C = {1}` after `compromiseFile`, returning the
routed answer, updated `BlindC1State`, and optional password guess extracted from `offlineTestPwd`
or `testPwd`. -/
private def blindFapakeC1Step (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
    (st : BlindC1State) :
    (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR × BlindC1State) × Option (List Bool) :=
  match q with
  | .inl _ => ((.inl none, st), none)
  | .inr .listFiles => ((.inr (.fileList [(⟨[]⟩, true)]), st), none)
  | .inr (.readFile uid) =>
    ((.inr (.fileStatus (if uid = ⟨[]⟩ then some true else none)), st), none)
  | .inr (.stealPwdFile _) => ((.inr (.fileStatus none), st), none)
  | .inr (.offlineTestPwd uid pwGuess) =>
    ((.inr (.testResult false), st), if uid = ⟨[]⟩ then some pwGuess else none)
  | .inr .listSessions =>
    match st with
    | none => ((.inr (.sessionList []), none), none)
    | some (interrupted, aborted) =>
      let v : APAKESessionView :=
        { uid := ⟨[]⟩
          status := if interrupted then .interrupted else .fresh
          completed := aborted }
      ((.inr (.sessionList [({ party := 0, sid := ⟨[]⟩ }, v)]), st), none)
  | .inr (.readSession sid p) =>
    match st with
    | some (interrupted, aborted) =>
      if p = 0 ∧ sid = ⟨[]⟩ then
        let v : APAKESessionView :=
          { uid := ⟨[]⟩
            status := if interrupted then .interrupted else .fresh
            completed := aborted }
        ((.inr (.sessionView (some v)), st), none)
      else ((.inr (.sessionView none), st), none)
    | none => ((.inr (.sessionView none), none), none)
  | .inr (.testPwd sid p pwGuess) =>
    match st with
    | some (false, false) =>
      if p = 0 ∧ sid = ⟨[]⟩ then
        ((.inr (.testResult false), some (true, false)), some pwGuess)
      else ((.inr (.testResult false), st), none)
    | _ => ((.inr (.testResult false), st), none)
  | .inr (.impersonate _ _) => ((.inr (.testResult false), st), none)
  | .inr (.abort sid p) | .inr (.newKey sid p _) =>
    match st with
    | some (interrupted, _) =>
      if p = 0 ∧ sid = ⟨[]⟩ then
        let v : APAKESessionView :=
          { uid := ⟨[]⟩
            status := if interrupted then .interrupted else .fresh
            completed := true }
        ((.inr (.keyDelivered (some v)), some (interrupted, true)), none)
      else ((.inr (.keyDelivered none), st), none)
    | none => ((.inr (.keyDelivered none), none), none)

/-- On `C = {1}` after `compromiseFile`, every routed query whose extracted password guess misses
`pw` agrees deterministically with `blindFapakeC1Step` and preserves `fapakeC1StateOf κ pw`. -/
private theorem handle_corruptRouter_fapake_C1_match (keyLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) (st : BlindC1State)
    (hno : (blindFapakeC1Step q st).2 ≠ some pw) :
    let ((r, st'), _) := blindFapakeC1Step q st
    Machine.closeEval (((corruptRouter ({1} : Finset (Fin 2))
        ((fapakeUniform keyLen).toProtocol κ {1})).handle (.inr q)).run (fapakeC1StateOf κ pw st)) =
      PMF.pure (r, fapakeC1StateOf κ pw st') := by
  have hkeyNe : ∀ {p : Fin 2} {sid : PAKESessionId}, ¬ (p = 0 ∧ sid = ⟨[]⟩) →
      ({ party := p, sid := sid } : PAKESessionKey) ≠ { party := 0, sid := ⟨[]⟩ } :=
    fun hp h => hp ⟨congrArg PAKESessionKey.party h, congrArg PAKESessionKey.sid h⟩
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · erw [closeEval_corruptRouter_inr_inl_notMem ({1} : Finset (Fin 2))
        ((fapakeUniform keyLen).toProtocol κ {1}) (i := 0) (by decide)]
      rfl
    · erw [closeEval_corruptRouter_inr_inl_mem ({1} : Finset (Fin 2))
        ((fapakeUniform keyLen).toProtocol κ {1}) (i := 1) (by decide)]
      rcases st with _ | ⟨i1, a1⟩
      all_goals
        simp [IdealFunctionality.toProtocol, fapakeUniform, fapake, StateT.run, fapakeOnInput,
          fapakeC1StateOf, APAKEState.isCorrupt, blindFapakeC1Step, ProbOracleComp.sample_pure,
          Machine.closeEval_pure]
        rfl
  · erw [corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map]
    dsimp only [IdealFunctionality.toProtocol, fapakeUniform, fapake, StateT.run]
    have hpure {r0 : APAKEBackR} {st' : BlindC1State}
        (h : fapakeOnBackdoor (fun κ => BitString.uniformBits (keyLen κ)) bq
          (fapakeC1StateOf κ pw st) = pure (r0, fapakeC1StateOf κ pw st')) :
        PMF.map (fun p : APAKEBackR × _ =>
            ((Sum.inr p.1 : RoutedNetR (APAKEOutput (List Bool)) APAKEBackR), p.2))
          (Machine.closeEval (ProbOracleComp.sample (fapakeOnBackdoor
            (fun κ => BitString.uniformBits (keyLen κ)) bq (fapakeC1StateOf κ pw st)))) =
          PMF.pure (.inr r0, fapakeC1StateOf κ pw st') := by
      rw [h, ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_map]
    cases bq with
    | listFiles | stealPwdFile _ | listSessions | impersonate sid _ =>
      rcases st with _ | ⟨i1, _ | _⟩
      all_goals
        apply hpure
        simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.fileViews, APAKEState.sessionViews,
          APAKESessionRecord.toView, APAKEState.getRecord, List.lookup_cons,
          beq_false_of_ne (hkeyNe (p := 1) (sid := _) (by simp)), blindFapakeC1Step]
    | readFile uid =>
      rcases st with _ | ⟨i1, a1⟩ <;> by_cases hu : uid = ⟨[]⟩
      all_goals
        apply hpure
        simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getFile, List.lookup_cons,
          beq_false_of_ne, blindFapakeC1Step, hu]
    | offlineTestPwd uid pwGuess =>
      rcases st with _ | ⟨i1, a1⟩ <;> by_cases hu : uid = ⟨[]⟩
      all_goals
        have hne : uid = ⟨[]⟩ → pwGuess ≠ pw := fun h he => hno (by simp [blindFapakeC1Step, h, he])
        apply hpure
        simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getFile, List.lookup_cons,
          beq_false_of_ne, blindFapakeC1Step, hu, hne]
    | readSession sid p | abort sid p | newKey sid p _ =>
      rcases st with _ | ⟨i1, a1⟩
      · apply hpure
        simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getView, APAKEState.getRecord,
          blindFapakeC1Step]
      · by_cases hp : p = 0 ∧ sid = ⟨[]⟩
        · rcases hp with ⟨rfl, rfl⟩
          cases i1 <;> cases a1
          all_goals
            simp only [blindFapakeC1Step, and_self, ↓reduceIte]
            apply hpure
            simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getView, APAKEState.getRecord,
              APAKEState.setRecord, APAKESessionRecord.toView, APAKEState.freshPartnerOutcome,
              APAKEState.isCorrupt, partner, upsertAssoc]
        · simp only [blindFapakeC1Step, hp, ↓reduceIte]
          apply hpure
          simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getView, APAKEState.getRecord,
            List.lookup_cons, beq_false_of_ne (hkeyNe hp)]
    | testPwd sid p pwGuess =>
      have hne : st = some (false, false) → p = 0 → sid = ⟨[]⟩ → pwGuess ≠ pw := by
        rintro rfl rfl rfl he
        exact hno (by simp [blindFapakeC1Step, he])
      rcases st with _ | ⟨i1, a1⟩
      · apply hpure
        simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getRecord, blindFapakeC1Step]
      · by_cases hp : p = 0 ∧ sid = ⟨[]⟩
        · rcases hp with ⟨rfl, rfl⟩
          cases i1 <;> cases a1
          all_goals
            simp only [blindFapakeC1Step, and_self, ↓reduceIte]
            apply hpure
            simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getRecord, APAKEState.setRecord,
              APAKEState.sessionPassword, APAKEState.getFile, upsertAssoc, beq_false_of_ne, hne]
        · cases i1 <;> cases a1
          all_goals
            simp only [blindFapakeC1Step, hp, ↓reduceIte]
            apply hpure
            simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getRecord, List.lookup_cons,
              beq_false_of_ne (hkeyNe hp)]

/-- Single-step routed network/backdoor transition of `fapakeUniform` on `C = {1}`. -/
private noncomputable def fapakeC1RealStep (keyLen : ℕ → ℕ) (κ : ℕ)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) (sF : APAKEState (List Bool)) :
    PMF (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) q × APAKEState (List Bool)) :=
  Machine.closeEval (((corruptRouter ({1} : Finset (Fin 2))
    ((fapakeUniform keyLen).toProtocol κ {1})).handle (.inr q)).run sF)

/-- Ideal-world execution unfolding of `stolenVerifierImpersonateEnv` against `fapakeUniform` on
`C = {1}` into four sequential `ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)` activations. -/
private theorem eval_exec_fapake_stolenVerifier_eq
    (keyLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    let qFile : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ := .inr (.outer (.readPwdFile ⟨[]⟩))
    let qTest : List Bool → RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      fun rw => .inr (.sub 0 (.inr (.testPwd ⟨[]⟩ 0 rw)))
    let qNewKey : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0 (some { key := [], kcS := [], kcC := [] }))))
    let qDeliv : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.outer (.deliverClientConfirm ⟨[]⟩ []))
    (exec (fapakeUniform keyLen).toProtocol S {1} stolenVerifierImpersonateEnv κ z).eval =
      (S κ {1}).init.eval.bind fun sS =>
        (BitString.uniformList κ).bind fun pw =>
          (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle qFile).run sS)
            (fapakeC1StateOf κ pw none)).bind fun ⟨⟨rFile, sS₁⟩, sF₁⟩ =>
            let sF₁' := (fapakeOnInput 0 (.serverSession ⟨[]⟩ ⟨[]⟩) sF₁).2
            match rFile with
            | .inr (.inl (.pwdFile (some (_, rw)))) =>
              (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
                (((S κ {1}).handle (qTest rw)).run sS₁) sF₁').bind fun ⟨⟨_, sS₂⟩, sF₂⟩ =>
                (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
                  (((S κ {1}).handle qNewKey).run sS₂) sF₂).bind fun ⟨⟨_, sS₃⟩, sF₃⟩ =>
                  (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
                    (((S κ {1}).handle qDeliv).run sS₃) sF₃).map fun ⟨_, sF₄⟩ =>
                    decide ((fapakeOnInput 0 (.poll ⟨[]⟩) sF₄).1 = some (.key []))
            | _ => PMF.pure false := by
  intro qFile qTest qNewKey qDeliv
  let M := execMachine (fapakeUniform keyLen).toProtocol S κ {1}
  let mkM (sS : (S κ {1}).State) (sF : APAKEState (List Bool)) : M.State := (sS, sF)
  have hparty (x : APAKEInput) (sSi : (S κ {1}).State) (sF : APAKEState (List Bool)) :
      (M.handle (.inl (0, x))).run (mkM sSi sF) =
      pure ((fapakeOnInput 0 x sF).1, mkM sSi (fapakeOnInput 0 x sF).2) := by
    erw [execMachine_handle_inl_of_notMem (fapakeUniform keyLen).toProtocol S κ {1}
      (i := 0) (by decide)]
    simp [IdealFunctionality.toProtocol, fapakeUniform, fapake, StateT.run,
      ProbOracleComp.sample_pure]
    rfl
  have hrunS (q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (sS : (S κ {1}).State) (sF : APAKEState (List Bool)) :
      Machine.closeEval ((M.handle (.inr q)).run (mkM sS sF)) =
        (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle q).run sS) sF).map
          fun x => (x.1.1, mkM x.1.2 x.2) := by
    erw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet]
    rfl
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hMinit : M.init.eval =
      (S κ {1}).init.eval.map fun sS =>
        mkM sS { secParam := κ, serverCorrupt := false, clientCorrupt := true } := by
    simp [M, mkM, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fapakeUniform, fapake, PMF.map]
  change M.init.eval.bind (fun st => PMF.map Prod.fst (Machine.closeEval
    (M.runFrom (stolenVerifierImpersonateEnv κ z) st))) = _
  rw [hMinit, PMF.bind_map]
  refine congrArg ((S κ {1}).init.eval.bind ·) (funext fun sS => ?_)
  dsimp only [Function.comp_def, stolenVerifierImpersonateEnv]
  uc_norm
  rw [BitString.eval_uniformBits]
  refine congrArg ((BitString.uniformList κ).bind ·) (funext fun pw => ?_)
  have hstep23 : (fapakeOnInput 0 (.compromiseFile ⟨[]⟩)
      (fapakeOnInput 0 (.storePwdFile ⟨[]⟩ pw)
        { secParam := κ, serverCorrupt := false, clientCorrupt := true }).2).2 =
      fapakeC1StateOf κ pw none := by
    simp [fapakeOnInput, fapakeC1StateOf, APAKEState.isCorrupt, APAKEState.getFile,
      APAKEState.setFile, upsertAssoc]
  rw [hparty]
  uc_norm
  rw [hparty]
  uc_norm
  rw [hstep23, hrunS]
  uc_norm
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨rFile, sS₁⟩, sF₁⟩ => ?_)
  rw [hparty]
  uc_norm
  rcases rFile with _ | (nr | _) <;>
    try solve | simp [Machine.runFrom_pure, Machine.closeEval_pure]
  rcases nr with (_ | ⟨_, rw⟩) | _ | _ | _ <;>
    try solve | simp [Machine.runFrom_pure, Machine.closeEval_pure]
  uc_norm
  rw [hrunS]
  uc_norm
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨_, sS₂⟩, sF₂⟩ => ?_)
  rw [hrunS]
  uc_norm
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨_, sS₃⟩, sF₃⟩ => ?_)
  rw [hrunS]
  uc_norm
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨_, sS₄⟩, sF₄⟩ => ?_)
  rw [hparty]
  uc_norm

/-- Password-blind transition kernel for `fapakeUniform` on `C = {1}` tracking extracted password
guesses in a watched list. -/
private noncomputable def fapakeC1BlindStep
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
    (st : BlindC1State × List (List Bool)) :
    PMF (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) q ×
      (BlindC1State × List (List Bool))) :=
  let ((r, st'), mw) := blindFapakeC1Step q st.1
  PMF.pure (r, (st', match mw with | some w => w :: st.2 | none => st.2))

/-- Support characterization of `fapakeC1BlindStep`: each step adds at most one watched password and
preserves all previously watched passwords. -/
private theorem mem_support_fapakeC1BlindStep
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
    (st : BlindC1State) (ws : List (List Bool))
    (r : netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) q)
    (st' : BlindC1State) (ws' : List (List Bool))
    (hm : (r, (st', ws')) ∈ (fapakeC1BlindStep q (st, ws)).support) :
    ws'.length ≤ ws.length + 1 ∧ (∀ pw, pw ∈ ws → pw ∈ ws') := by
  dsimp only [fapakeC1BlindStep] at hm
  supp_cases hm
  cases (blindFapakeC1Step q st).2 with
  | none => exact ⟨Nat.le_succ _, fun _ h => h⟩
  | some w => exact ⟨le_rfl, fun _ h => List.mem_cons_of_mem w h⟩

/-- Single-activation identical-until-bad coupling between `fapakeC1RealStep` and
`fapakeC1BlindStep` for any `fapakeUniform` adversary program on `C = {1}`. -/
private theorem runWith_fapakeC1_le_blind {α : Type} (keyLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
        (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR)) α)
    (st : BlindC1State) (ws : List (List Bool))
    (contR : α × APAKEState (List Bool) → PMF Bool)
    (contB : α × (BlindC1State × List (List Bool)) → PMF Bool)
    (hcont : ∀ a st' ws', pw ∉ ws' →
      contR (a, fapakeC1StateOf κ pw st') true ≤ contB (a, (st', ws')) true)
    (hone : ∀ a st' ws', pw ∈ ws' → contB (a, (st', ws')) true = 1) :
    ((ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) prog (fapakeC1StateOf κ pw st)).bind
        contR) true ≤
      ((ProbOracleComp.runWith fapakeC1BlindStep prog (st, ws)).bind contB) true := by
  refine runWith_le_blind_with_watched pw (fapakeC1RealStep keyLen κ) fapakeC1BlindStep
    (fun sR st0 => sR = fapakeC1StateOf κ pw st0)
    (fun nq st0 ws0 r st1 ws1 hm hmem => (mem_support_fapakeC1BlindStep nq st0 ws0 r st1 ws1 hm).2
      pw hmem)
    (fun nq sR st0 ws0 hrel _ => by
      subst hrel
      by_cases hhit : (blindFapakeC1Step nq st0).2 = some pw
      · exact .inl fun r st1 ws1 hm => by
          dsimp only [fapakeC1BlindStep] at hm
          supp_cases hm
          rw [hhit]
          exact List.mem_cons_self
      · refine .inr ⟨fun _ => ((blindFapakeC1Step nq st0).1.2,
            match (blindFapakeC1Step nq st0).2 with | some w => w :: ws0 | none => ws0),
          fun r sR' hm => ?_, ?_⟩
        · have hst := handle_corruptRouter_fapake_C1_match keyLen κ pw nq st0 hhit
          have hm' : (r, sR') ∈ (PMF.pure
              ((blindFapakeC1Step nq st0).1.1,
                fapakeC1StateOf κ pw (blindFapakeC1Step nq st0).1.2)).support :=
            hst ▸ hm
          supp_cases hm'
          rfl
        · have hst := handle_corruptRouter_fapake_C1_match keyLen κ pw nq st0 hhit
          dsimp only [fapakeC1RealStep, fapakeC1BlindStep] at hst ⊢
          erw [hst, PMF.pure_map])
    prog contR contB
    (fun a sR st0 ws0 hrel hnot => by subst hrel; exact hcont a st0 ws0 hnot) hone
    (fapakeC1StateOf κ pw st) st ws rfl

/-- Password-blind transition of `BlindC1State` when honest server `0` opens session `⟨[]⟩`. -/
private def openBlindServerC1 : BlindC1State → BlindC1State
  | none => some (false, false)
  | some x => some x

/-- Password-blind four-activation tail of `stolenVerifierImpersonateEnv` against `fapakeUniform`
on `C = {1}`, returning the final watched-password list. -/
private noncomputable def fapakeC1BlindTail
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (rFile : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
    (sS₁ : (S κ {1}).State) (st₁ : BlindC1State) (ws₁ : List (List Bool)) :
    PMF (List (List Bool)) :=
  match rFile with
  | .inr (.inl (.pwdFile (some (_, rw)))) =>
    let qTest : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.sub 0 (.inr (.testPwd ⟨[]⟩ 0 rw)))
    let qNewKey : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0 (some { key := [], kcS := [], kcC := [] }))))
    let qDeliv : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.outer (.deliverClientConfirm ⟨[]⟩ []))
    (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qTest).run sS₁)
      (openBlindServerC1 st₁, ws₁)).bind fun ⟨⟨_, sS₂⟩, st₂, ws₂⟩ =>
      (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qNewKey).run sS₂)
        (st₂, ws₂)).bind fun ⟨⟨_, sS₃⟩, st₃, ws₃⟩ =>
        (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qDeliv).run sS₃)
          (st₃, ws₃)).map fun ⟨_, _, ws₄⟩ => ws₄
  | _ => PMF.pure ws₁

/-- Password-blind four-activation chain of `stolenVerifierImpersonateEnv` against `fapakeUniform`
on `C = {1}`, collecting all offline and online password guesses made by `S`. -/
private noncomputable def fapakeC1BlindChain
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (sS : (S κ {1}).State) : PMF (List (List Bool)) :=
  let qFile : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ := .inr (.outer (.readPwdFile ⟨[]⟩))
  (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qFile).run sS)
    (none, [])).bind fun ⟨⟨rFile, sS₁⟩, st₁, ws₁⟩ => fapakeC1BlindTail S κ rFile sS₁ st₁ ws₁

/-- Every watched-password list emitted by `fapakeC1BlindChain` for a `pS`-bounded simulator `S`
has length at most `4 * pS.eval κ`. -/
private theorem fapakeC1BlindChain_watched_length_le
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (sS : (S κ {1}).State)
    (wsF : List (List Bool))
    (hm : wsF ∈ (fapakeC1BlindChain S κ sS).support) :
    wsF.length ≤ 4 * pS.eval κ := by
  dsimp only [fapakeC1BlindChain] at hm
  supp_cases hm with ⟨⟨⟨rFile, sS₁⟩, st₁, ws₁⟩, hm₁, hrest⟩
  have hlStep := fun q st0 w0 r st1 w1 h =>
    (mem_support_fapakeC1BlindStep q st0 w0 r st1 w1 h).1
  have hl₁ : ws₁.length ≤ pS.eval κ := by
    simpa using runWith_watched_length_le fapakeC1BlindStep hlStep
      (((S κ {1}).handle _).run sS) ((hS κ {1}).2 _ sS) none [] hm₁
  rcases rFile with _ | (nr | _) <;>
    try solve
      | dsimp only [fapakeC1BlindTail] at hrest
        supp_cases hrest
        omega
  rcases nr with (_ | ⟨_, rw⟩) | _ | _ | _ <;>
    try solve
      | dsimp only [fapakeC1BlindTail] at hrest
        supp_cases hrest
        omega
  dsimp only [fapakeC1BlindTail] at hrest
  supp_cases hrest with ⟨⟨⟨_, sS₂⟩, st₂, ws₂⟩, hm₂, hrest₂⟩
  rcases hrest₂ with ⟨⟨⟨_, sS₃⟩, st₃, ws₃⟩, hm₃, ⟨⟨_, sS₄⟩, st₄, ws₄⟩, hm₄, rfl⟩
  have hl₂ := runWith_watched_length_le fapakeC1BlindStep hlStep
    (((S κ {1}).handle _).run sS₁) ((hS κ {1}).2 _ sS₁) (openBlindServerC1 st₁) ws₁ hm₂
  have hl₃ := runWith_watched_length_le fapakeC1BlindStep hlStep
    (((S κ {1}).handle _).run sS₂) ((hS κ {1}).2 _ sS₂) st₂ ws₂ hm₃
  have hl₄ := runWith_watched_length_le fapakeC1BlindStep hlStep
    (((S κ {1}).handle _).run sS₃) ((hS κ {1}).2 _ sS₃) st₃ ws₃ hm₄
  dsimp only
  omega

/-- Per-password coupling: for every fixed password `pw`, the four-activation real execution of
`stolenVerifierImpersonateEnv` against `fapakeUniform` on `C = {1}` outputs `true` with probability
at most the probability that `pw` appears in the watched list of `fapakeC1BlindChain`. -/
private theorem fapakeC1_real_le_blindChain
    (keyLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (sS : (S κ {1}).State) (pw : List Bool) :
    let qFile : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ := .inr (.outer (.readPwdFile ⟨[]⟩))
    let qTest : List Bool → RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      fun rw => .inr (.sub 0 (.inr (.testPwd ⟨[]⟩ 0 rw)))
    let qNewKey : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0 (some { key := [], kcS := [], kcC := [] }))))
    let qDeliv : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.outer (.deliverClientConfirm ⟨[]⟩ []))
    ((ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle qFile).run sS)
      (fapakeC1StateOf κ pw none)).bind fun ⟨⟨rFile, sS₁⟩, sF₁⟩ =>
      let sF₁' := (fapakeOnInput 0 (.serverSession ⟨[]⟩ ⟨[]⟩) sF₁).2
      match rFile with
      | .inr (.inl (.pwdFile (some (_, rw)))) =>
        (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
          (((S κ {1}).handle (qTest rw)).run sS₁) sF₁').bind fun ⟨⟨_, sS₂⟩, sF₂⟩ =>
          (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
            (((S κ {1}).handle qNewKey).run sS₂) sF₂).bind fun ⟨⟨_, sS₃⟩, sF₃⟩ =>
            (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
              (((S κ {1}).handle qDeliv).run sS₃) sF₃).map fun ⟨_, sF₄⟩ =>
              decide ((fapakeOnInput 0 (.poll ⟨[]⟩) sF₄).1 = some (.key []))
      | _ => PMF.pure false) true ≤
    ((fapakeC1BlindChain S κ sS).bind fun ws =>
      if pw ∈ ws then PMF.pure true else PMF.pure false) true := by
  intro qFile qTest qNewKey qDeliv
  let chk (ws : List (List Bool)) : PMF Bool :=
    if pw ∈ ws then PMF.pure true else PMF.pure false
  have hstep : ∀ q' (cR : (S κ {1}).State → APAKEState (List Bool) → PMF Bool)
      (cB : (S κ {1}).State → BlindC1State → List (List Bool) → PMF Bool),
      (∀ s' st' ws', cR s' (fapakeC1StateOf κ pw st') true ≤ cB s' st' ws' true) →
      (∀ s' st' ws', pw ∈ ws' → cB s' st' ws' true = 1) →
      (∀ s' st' ws',
        ((ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle q').run s')
          (fapakeC1StateOf κ pw st')).bind fun ⟨⟨_, s1⟩, sF1⟩ => cR s1 sF1) true ≤
        ((ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle q').run s')
          (st', ws')).bind fun ⟨⟨_, s1⟩, st1, ws1⟩ => cB s1 st1 ws1) true) ∧
      (∀ s' st' ws', pw ∈ ws' →
        ((ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle q').run s')
          (st', ws')).bind fun ⟨⟨_, s1⟩, st1, ws1⟩ => cB s1 st1 ws1) true = 1) := by
    intro q' cR cB hle hone
    refine ⟨fun s' st' ws' => runWith_fapakeC1_le_blind keyLen κ pw _ st' ws' _ _
        (fun ⟨_, s1⟩ st1 ws1 _ => hle s1 st1 ws1) (fun ⟨_, s1⟩ st1 ws1 h => hone s1 st1 ws1 h),
      fun s' st' ws' hmem => runWith_bind_eq_one_of_mem pw fapakeC1BlindStep
        (fun nq s0 w0 r s1 w1 hm h => (mem_support_fapakeC1BlindStep nq s0 w0 r s1 w1 hm).2 pw h)
        _ (fun ⟨_, s1⟩ st1 ws1 h => hone s1 st1 ws1 h) _ st' ws' hmem⟩
  let r4 (s' : (S κ {1}).State) (sF : APAKEState (List Bool)) : PMF Bool :=
    (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle qDeliv).run s') sF).bind
      fun ⟨_, sF₄⟩ => PMF.pure (decide ((fapakeOnInput 0 (.poll ⟨[]⟩) sF₄).1 = some (.key [])))
  let r3 (s' : (S κ {1}).State) (sF : APAKEState (List Bool)) : PMF Bool :=
    (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle qNewKey).run s') sF).bind
      fun ⟨⟨_, s1⟩, sF1⟩ => r4 s1 sF1
  have h4 := hstep qDeliv
    (fun _ sF => PMF.pure (decide ((fapakeOnInput 0 (.poll ⟨[]⟩) sF).1 = some (.key []))))
    (fun _ _ ws => chk ws)
    (fun _ st₄ _ => by
      rcases st₄ with _ | ⟨_, _ | _⟩ <;>
        simp [fapakeC1StateOf, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getRecord])
    (fun _ _ _ h => by simp [chk, h])
  have h3 := hstep qNewKey r4 _ h4.1 h4.2
  have h2 (rw : List Bool) := hstep (qTest rw) r3 _ h3.1 h3.2
  have hserver (st₁ : BlindC1State) : (fapakeOnInput 0 (.serverSession ⟨[]⟩ ⟨[]⟩)
      (fapakeC1StateOf κ pw st₁)).2 = fapakeC1StateOf κ pw (openBlindServerC1 st₁) := by
    rcases st₁ with _ | ⟨i1, a1⟩ <;>
      simp [openBlindServerC1, fapakeOnInput, fapakeC1StateOf, APAKEState.isCorrupt,
        APAKEState.getFile, APAKEState.getRecord, APAKEState.setRecord, upsertAssoc]
  simpa only [fapakeC1BlindChain, PMF.bind_bind] using
    runWith_fapakeC1_le_blind keyLen κ pw (((S κ {1}).handle qFile).run sS) none [] _
      (fun ⟨⟨rFile, sS₁⟩, st₁, ws₁⟩ => (fapakeC1BlindTail S κ rFile sS₁ st₁ ws₁).bind chk)
      (fun ⟨rFile, sS₁⟩ st₁ ws₁ _ => by
        rcases rFile with _ | (nr | _) <;> try solve | simp
        rcases nr with (_ | ⟨_, rw⟩) | _ | _ | _ <;> try solve | simp
        dsimp only [fapakeC1BlindTail]
        rw [hserver st₁]
        simp only [pmf_norm]
        exact (h2 rw).1 sS₁ (openBlindServerC1 st₁) ws₁)
      (fun ⟨rFile, sS₁⟩ st₁ ws₁ hmem => by
        rcases rFile with _ | (nr | _) <;> try solve | simp [fapakeC1BlindTail, chk, hmem]
        rcases nr with (_ | ⟨_, rw⟩) | _ | _ | _ <;>
          try solve | simp [fapakeC1BlindTail, chk, hmem]
        dsimp only [fapakeC1BlindTail]
        simp only [pmf_norm]
        exact (h2 rw).2 sS₁ (openBlindServerC1 st₁) ws₁ hmem)

/-- Ideal-world upper bound for `stolenVerifierImpersonateEnv`: against `fapakeUniform` on
`C = {1}`, every `pS`-bounded simulator causes honest server `0` to output `key []` with
probability at most `4 * pS.eval κ / 2 ^ κ`. -/
theorem eval_exec_fapake_stolenVerifier_le
    (keyLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool) :
    (exec (fapakeUniform keyLen).toProtocol S {1} stolenVerifierImpersonateEnv κ z).eval true ≤
      (((4 * pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
  rw [eval_exec_fapake_stolenVerifier_eq keyLen S κ z, PMF.bind_apply]
  refine (tsum_le_tsum
      (g := fun sS => (S κ {1}).init.eval sS * (((4 * pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ))
      fun sS => mul_le_mul_right ?_ _).trans ?_
  · refine (?_ : _ ≤ ((BitString.uniformList κ).bind fun pw =>
        (fapakeC1BlindChain S κ sS).bind fun ws =>
          if pw ∈ ws then PMF.pure true else PMF.pure false) true).trans ?_
    · rw [PMF.bind_apply, PMF.bind_apply]
      exact tsum_le_tsum fun pw =>
        mul_le_mul_right (by simpa only using fapakeC1_real_le_blindChain keyLen S κ sS pw) _
    · simpa only [add_zero, id_eq] using bind_uniformList_blind_le κ (4 * pS.eval κ) 0
        (fapakeC1BlindChain S κ sS) id (fun _ _ => PMF.pure false)
        (fapakeC1BlindChain_watched_length_le S hS κ sS) (fun _ _ _ _ => by simp)
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Quantitative lower bound on the stolen-verifier distinguishing advantage of
`stolenVerifierImpersonateEnv`: `1 ≤ advantage + 4 * pS.eval κ / 2 ^ κ`. -/
theorem advantage_pakeToApakeLocal_stolenVerifier_ge
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool) :
    (1 : ℝ≥0) ≤
      advantage (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
        (fapakeUniform keyLen).toProtocol (dummyAdversary 2 _ _) S {1}
        stolenVerifierImpersonateEnv κ z +
      ((4 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  have hsucc : Game.succProbability (exec (fapakeUniform keyLen).toProtocol S {1}
      stolenVerifierImpersonateEnv κ z).eval ≤
      ((4 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
    ennreal_to_nnreal [Game.succProbability] using
      eval_exec_fapake_stolenVerifier_le keyLen S hS κ z
  rw [advantage, eval_exec_pakeToApakeLocal_stolenVerifier, Game.advantage_pure_true_left]
  calc
    (1 : ℝ≥0) = Game.failProbability (exec (fapakeUniform keyLen).toProtocol S {1}
        stolenVerifierImpersonateEnv κ z).eval +
      Game.succProbability (exec (fapakeUniform keyLen).toProtocol S {1}
        stolenVerifierImpersonateEnv κ z).eval := by
      rw [add_comm, Game.succProbability_add_failProbability]
    _ ≤ _ := add_le_add_right hsucc _

/-- **Stolen-verifier client-to-server separation:** bare salted-hash `pakeToApakeLocalProtocol`
without asymmetric client authentication does not UC-realize unmodified `fapakeUniform`. -/
theorem not_realizes_pakeToApakeLocal_fapake
    (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    ¬ Realizes (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
        (fapakeUniform keyLen) := by
  intro hreal
  obtain ⟨S, pS, hS, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν, hadv⟩ := hsim 9
  have hpoly : Negligible (fun κ => ((4 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
    have h2 : Negligible (fun κ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ κ) :=
      negligible_inv_two_pow_of_eventually_le (Filter.Eventually.of_forall fun _ => le_rfl)
    simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, mul_one_div] using (by negligible :
      Negligible (fun κ => (((4 * pS).eval κ : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ κ)))
  refine not_negligible_of_eventually_ge one_ne_zero (Filter.Eventually.of_forall fun κ => ?_)
    (hν.add hpoly)
  have ha := hadv {1} stolenVerifierImpersonateEnv stolenVerifierImpersonateEnv_polyBounded κ []
  exact (advantage_pakeToApakeLocal_stolenVerifier_ge saltLen outLen keyLen kcLen S hS κ []).trans
    (by dsimp only [Pi.add_apply]; gcongr)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
