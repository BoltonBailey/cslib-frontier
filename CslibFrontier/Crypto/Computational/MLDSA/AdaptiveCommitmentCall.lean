/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.ExpansionTrial
public import CslibFrontier.Crypto.Computational.MLDSA.RejectedCommitmentWrites
import CslibFrontier.Crypto.Computational.MLDSA.RandomXofMask
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import CslibFrontier.Languages.Probabilistic.Traverse.FindM
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Replacing the commitment reads of an adaptive ML-DSA signing request

Earlier attempts of the selected request read the native digest and later attempts install a
fresh digest on the same stream. On rejection, the next retry sees all earlier writes. At the
end of the request the forger resumes with its actual signing reply and residual quantum state.
We use the 814-attempt option in [NISTFIPS204], Appendix C, Table 3. The comparison of rejected
writes addresses the rejection bias described in [BarbosaEtAl2023], §3.1.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204.QuantumSigningForger
open Cslib.Probability Cslib.Quantum

private abbrev prob (p : PMF Bool) := (p true).toReal
private abbrev Row (s : Level) := ExpansionRow (maskPolyBytes s)

private def scanMasks (s : Level) (H : Xofs) (A : PublicMatrix s) (sk : PrivateKey s)
    (ys : List (SigningMask s)) {C : QuantumSigningForger} : Probe s (Boundary C) := fun x _ =>
  probePrefix s H sk.tr (fun m => ys.findSomeM? (attemptQuery H s sk A m.toList)) x

private theorem scanMasks_bounded {C : QuantumSigningForger} (s : Level) (H : Xofs) (A sk)
    (ys : List (SigningMask s)) (x : Boundary C) (rows) :
    (scanMasks s H A sk ys x rows).IsQueryBounded (1 + ys.length) :=
  probePrefix_bounded _ _ _ (fun m => by
    simpa only [Nat.mul_one] using OracleComp.IsCostBounded.findSomeM?
      (cost := fun _ => 1) (n := 1) (xs := ys) (f := attemptQuery H s sk A m.toList)
      (fun _ _ => .liftBind _ _ 0 fun _ => .pure _ _)) x

/-- Evaluate a list `ys` of native signing masks on `G` to produce a `Preparation` at `Boundary`. -/
@[expose] def scanned {C : QuantumSigningForger} (s : Level) (G : Xofs) (A : PublicMatrix s)
    (sk : PrivateKey s) (ys : List (SigningMask s)) : Boundary C → Preparation :=
  preparedPrefix G sk.tr fun m =>
    ys.findSome? fun y => terminalReply (G.attemptWithMask s sk A m y)

private theorem eval_scanMasks {C : QuantumSigningForger} (s : Level) (H : Xofs)
    (A sk ys) (D : DigestMap s) (x : Boundary C) (rows) :
    OracleComp.evalPure D (scanMasks s H A sk ys x rows) =
      scanned s (H.withDigestRegister s D) A sk ys x :=
  eval_probePrefix _ _ _ _ _ _ (fun m => by
    simp only [OracleComp.evalPure_findSomeM?,
      eval_attemptQuery H s D sk A m.toList m.toList_length]) x

private def nextPreparation (s : Level) (G : Xofs) (A : PublicMatrix s) (sk : PrivateKey s)
    (y : SigningMask s) : Preparation → Preparation
  | .answered r => .answered r
  | .ready m => match terminalReply (G.attemptWithMask s sk A (List.ofFn m) y) with
      | some r => .answered r
      | none => .ready m

private theorem scanned_snoc {C : QuantumSigningForger} (s : Level) (G : Xofs) (A sk)
    (ys : List (SigningMask s)) (y : SigningMask s) (x : Boundary C) :
    scanned s G A sk (ys ++ [y]) x = nextPreparation s G A sk y (scanned s G A sk ys x) := by
  rcases x with _ | ⟨q, k⟩
  · rfl
  · by_cases h : 255 < q.context.length
    · simp [scanned, preparedPrefix, h, nextPreparation]
    · simp only [scanned, preparedPrefix, h, ↓reduceIte, List.findSome?_append]
      set m := G.representativeFromTr sk.tr (formatMessage q.message q.context)
      have bits : List.ofFn (BitString.ofList 512 m) = m := BitString.ofFn_ofList (by
        simp [m, Xofs.representativeFromTr, Keccak.length_bytesToBitsLE, G.h256.length_read])
      cases ys.findSome? (fun y => terminalReply (G.attemptWithMask s sk A _ y)) <;> try rfl
      simp only [Option.none_or, List.findSome?_cons, List.findSome?_nil, nextPreparation, bits]
      cases terminalReply (G.attemptWithMask s sk A _ y) <;> rfl

/-- Conditional on its initial digest register and representative, the remaining randomized retry
loop induces a single binary POVM on every incoming quantum device state. -/
theorem retries_readout (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (sk : PrivateKey s) (m : BitString 512)
    (done : DigestMap s → Option (List Byte) → C.Device → Game)
    (test : ∀ T r, ∃ M : ReadoutTest C, ∀ d, done T r d = observe M d)
    (keep : Bool) (fuel : ℕ) (D : DigestMap s) :
    ∃ M : ReadoutTest C, ∀ d, runRegisterRetries
        (signingMaskLaw s.params (by cases s <;> decide)) (PMF.uniformOfFintype _)
        (maskCommitmentAddress s A m) (installedAttempt s H A sk m)
        (fun T r => done T r d) keep fuel D = observe M d := by
  classical
  induction fuel generalizing D with
  | zero => exact test D none
  | succ fuel ih =>
    choose Mf hMf using ih
    refine ⟨POVM.mixture (PMF.uniformOfFintype (BitString (8 * digestBytes s))) fun v =>
      POVM.mixture (signingMaskLaw s.params (by cases s <;> decide)) fun y =>
        (installedAttempt s H A sk m D y v).elim
          (Mf (if keep then Function.update D (maskCommitmentAddress s A m y) v else D))
          fun r => (test (Function.update D (maskCommitmentAddress s A m y) v) r).choose,
      fun d => ?_⟩
    simp only [runRegisterRetries, pmf_norm, observe, POVM.measureDensity_mixture]
    refine congrArg (PMF.bind _) (funext fun v => congrArg (PMF.bind _) (funext fun y => ?_))
    cases installedAttempt s H A sk m D y v <;>
      first | exact hMf _ d | exact (test _ _).choose_spec d

/-- Continuation after a selected signing call, bundled with its device readout POVM witness. -/
structure AfterCall (C : QuantumSigningForger) (s : Level) where
  /-- Evaluate the remaining program on the post-call register, device, log, and mask rows. -/
  run : DigestMap s → C.Program Forgery → C.Device → List Forgery →
    List (ExpansionRow (maskPolyBytes s)) → Game
  /-- For every classical post-call configuration, `run` is given by a binary POVM on `Device`. -/
  readout : ∀ T prog l t, ∃ M : ReadoutTest C, ∀ d, run T prog d l t = observe M d

private noncomputable def nativeAfter (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (keys : KeyPair) : AfterCall C s where
  run T := C.expansionContinuation s (H.withDigestRegister s T) A keys
  readout _ _ _ _ := scored_readout ..

/-- Resume from a paused `Boundary` and `Preparation` with `fuel` remaining fresh-digest write
attempts before handing off to `next`. -/
@[expose] noncomputable def resumeRetries (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (next : AfterCall C s) (sk : PrivateKey s) (D : DigestMap s)
    (fuel : ℕ) (x : Boundary C) (prep : Preparation) (l : List Forgery)
    (t : List (ExpansionRow (maskPolyBytes s))) (dev : C.Device) : Game :=
  match x with
  | .finished f => next.run D (.pure f) dev l t
  | .signing q k =>
    let done T r := next.run T
      (k r) dev (q.logReply r l) t.tail
    match prep with
    | .answered r => done D r
    | .ready m => runRegisterRetries (signingMaskLaw s.params (by cases s <;> decide))
        (PMF.uniformOfFintype _) (maskCommitmentAddress s A m) (installedAttempt s H A sk m)
        done true fuel D

private theorem resume_readout (C : QuantumSigningForger) (s : Level) (H A)
    (next : AfterCall C s) (sk)
    (D : DigestMap s) (fuel : ℕ) (x : Boundary C) (prep : Preparation) (l : List Forgery)
    (t : List (Row s)) :
    ∃ M : ReadoutTest C, ∀ d, C.resumeRetries s H A next sk D fuel x prep l t d = observe M d :=
  match x, prep with
  | .finished f, _ => next.readout D (.pure f) l t
  | .signing q k, .answered r => next.readout D (k r) (q.logReply r l) t.tail
  | .signing q k, .ready m =>
    retries_readout C s H A sk m _ (fun T r => next.readout T (k r) (q.logReply r l) t.tail)
      true fuel D

private noncomputable abbrev cutInteraction (C : QuantumSigningForger) (s : Level) (G : Xofs)
    (keys : KeyPair) (i : ℕ) (rows : List (Row s)) :=
  C.prefixInteraction s G keys (C.program keys.publicKey) i C.initialDevice [] rows

/-- Hybrid signing call `i`: scan native masks `ys` first, then run `fuel` fresh-digest write
attempts, and finally hand off to `next`. -/
@[expose] noncomputable def callWindow (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (keys : KeyPair) (sk : PrivateKey s) (next : AfterCall C s)
    (i : ℕ) (rows : List (ExpansionRow (maskPolyBytes s)))
    (ys : List (SigningMask s)) (fuel : ℕ) (D : DigestMap s) : Game :=
  let G := H.withDigestRegister s D
  (C.prefixInteraction s G keys (C.program keys.publicKey) i C.initialDevice [] rows).bind
    fun (x, (d, l), t) =>
      C.resumeRetries s H A next sk D fuel x (scanned s G A sk ys x) l t d

private noncomputable def middleTest (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (next : AfterCall C s) (sk : PrivateKey s)
    (fuel : ℕ) : ReplyTest s C (Boundary C) := fun y T x l t prep =>
  (C.resume_readout s H A next sk T fuel x
    (nextPreparation s (H.withDigestRegister s T) A sk y prep) l t).choose

private theorem stage_run (C : QuantumSigningForger) (s : Level) (H A keys sk)
    (next : AfterCall C s)
    (i : ℕ) (rows : List (Row s)) (ys : List (SigningMask s)) (fuel : ℕ) (D : DigestMap s)
    (w : Bool) (y : SigningMask s) (v : CommitmentDigest s) :
    stage s H D D A keys (cut (C := C) (C.program keys.publicKey) i) (scanMasks s H A sk ys)
        (C.middleTest s H A next sk fuel) C.initialDevice [] rows w y v =
      (C.cutInteraction s (H.withDigestRegister s D) keys i rows).bind fun (x, (dev, l), t) =>
        let p := scanned s (H.withDigestRegister s D) A sk ys x
        let T := if w && p.isReady then Function.update D (maskCommitmentAddress s A p.point y) v
          else D
        C.resumeRetries s H A next sk T fuel x (nextPreparation s (H.withDigestRegister s T)
          A sk y p) l t dev := by
  simp only [stage, before, scored, cutInteraction, prefixInteraction]
  refine congrArg (PMF.bind _ ·) (funext fun ⟨x, ⟨d, l⟩, t⟩ => ?_)
  rw [eval_scanMasks]
  exact ((C.resume_readout ..).choose_spec d).symm

private theorem read_stage (C : QuantumSigningForger) (s : Level) (H A keys sk)
    (next : AfterCall C s)
    (i : ℕ) (rows : List (Row s)) (ys : List (SigningMask s)) (fuel : ℕ) (D : DigestMap s)
    (y : SigningMask s) :
    stage s H D D A keys (cut (C := C) (C.program keys.publicKey) i) (scanMasks s H A sk ys)
        (C.middleTest s H A next sk fuel) C.initialDevice [] rows false y =
      fun _ => C.callWindow s H A keys sk next i rows (ys ++ [y]) fuel D :=
  funext fun _ => by
    simp only [stage_run, Bool.false_and, Bool.false_eq_true, ↓reduceIte, callWindow, scanned_snoc]

private theorem write_stage (C : QuantumSigningForger) (s : Level) (H A keys sk)
    (next : AfterCall C s)
    (i : ℕ) (rows : List (Row s)) (ys : List (SigningMask s)) (fuel : ℕ) (D : DigestMap s) :
    let μ := signingMaskLaw s.params (by cases s <;> decide)
    let V := PMF.uniformOfFintype (CommitmentDigest s)
    (V.bind fun v => μ.bind fun y =>
      stage s H D D A keys (cut (C := C) (C.program keys.publicKey) i) (scanMasks s H A sk ys)
        (C.middleTest s H A next sk fuel) C.initialDevice [] rows true y v) =
      C.callWindow s H A keys sk next i rows ys (fuel + 1) D := by
  simp only [stage_run, callWindow]
  pmf_swap with state
  rcases state with ⟨_ | ⟨q, k⟩, ⟨d, l⟩, t⟩
  · simp [scanned, preparedPrefix, Preparation.isReady, resumeRetries]
  · rcases scanned s (H.withDigestRegister s D) A sk ys (.signing q k) with _ | m
    · simp [Preparation.isReady, nextPreparation, resumeRetries]
    · simp only [Preparation.isReady, Bool.and_self, ↓reduceIte, Preparation.point,
        nextPreparation, resumeRetries, runRegisterRetries, pmf_norm, installedAttempt]
      pmf_swap with v y
      cases terminalReply ((H.withDigestRegister s _).attemptWithMask s sk A _ y) <;> rfl

private theorem window_step (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (keys : KeyPair) (sk : PrivateKey s) (next : AfterCall C s)
    (i : ℕ) (rows : List (Row s))
    (ys : List (SigningMask s)) (fuel : ℕ) {qH : ℕ} (hash : C.XofCallsLe qH) :
    let μ := signingMaskLaw s.params (by cases s <;> decide)
    let U := PMF.uniformOfFintype (DigestMap s)
    let δ := (commitmentGuessProbability s.params (by cases s <;> decide) A).toReal
    |prob (U.bind (C.callWindow s H A keys sk next i rows ys (fuel + 1))) -
      prob (μ.bind fun y => U.bind (C.callWindow s H A keys sk next i rows (ys ++ [y]) fuel))| ≤
        2 * (4 * qH * √δ + (815 * i + (1 + ys.length)) * δ) := by
  have h := refresh_after_prefix s H A keys (cut (C := C) (C.program keys.publicKey) i)
    (scanMasks s H A sk ys) (C.middleTest s H A next sk fuel) C.initialDevice [] rows
    (cut_cost (hash _) i) (cut_signing _ i) (scanMasks_bounded s H A sk ys)
  dsimp only at h
  pmf_hoist (occ := 1) (PMF.uniformOfFintype (CommitmentDigest s)) at h
  pmf_hoist (occ := 1) (PMF.uniformOfFintype (DigestMap s)) at h
  simpa only [write_stage, read_stage, PMF.bind_const, Nat.cast_add, Nat.cast_one, prob] using h

/-- Independent list of `k` signing masks drawn from `signingMaskLaw`. -/
noncomputable abbrev maskList (s : Level) (k : ℕ) : PMF (List (SigningMask s)) :=
  (PMF.iid (signingMaskLaw s.params (by cases s <;> decide)) k).map List.ofFn

/-- Convert `fuel` fresh-digest write attempts in `callWindow` into native mask reads across at
most 814 total attempts. -/
theorem all_windows (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (keys : KeyPair) (sk : PrivateKey s) (next : AfterCall C s)
    (i : ℕ) (rows : List (ExpansionRow (maskPolyBytes s)))
    (ys : List (SigningMask s)) (fuel : ℕ) (cap : ys.length + fuel ≤ 814) {qH : ℕ}
    (hash : C.XofCallsLe qH) :
    let U := PMF.uniformOfFintype (DigestMap s)
    let δ := (commitmentGuessProbability s.params (by cases s <;> decide) A).toReal
    |((U.bind (C.callWindow s H A keys sk next i rows ys fuel)) true).toReal -
      (((maskList s fuel).bind fun zs =>
        U.bind (C.callWindow s H A keys sk next i rows (ys ++ zs) 0)) true).toReal| ≤
      fuel * (2 * (4 * qH * √δ + (815 * i + 814) * δ)) := by
  intro U δ
  let μ := signingMaskLaw s.params (by cases s <;> decide)
  let B := 2 * (4 * qH * √δ + (815 * i + 814) * δ)
  let W zs k := U.bind (C.callWindow s H A keys sk next i rows zs k)
  induction fuel generalizing ys with
  | zero => simp [maskList, PMF.iid]
  | succ k ih =>
    rw [show ((maskList s (k + 1)).bind fun zs => W (ys ++ zs) 0) =
        μ.bind fun y => (maskList s k).bind fun zs => W (ys ++ y :: zs) 0 by
      simp only [maskList, PMF.iid, pmf_norm, List.ofFn_cons, μ]]
    refine (abs_sub_le _ (prob (μ.bind fun y => W (ys ++ [y]) k)) _).trans
      ((add_le_add (b := B) (d := k * B)
        ((C.window_step s H A keys sk next i rows ys k hash).trans ?_) ?_).trans_eq
        (by simp only [B, Nat.cast_add, Nat.cast_one]; ring))
    · dsimp only [B, δ]
      gcongr
      exact_mod_cast (by omega : 1 + ys.length ≤ 814)
    · exact (PMF.abs_bind_sub_le_meanAbsDiffAt μ true _ _).trans
        (PMF.sum_mul_le μ _ _ fun y => by
          simpa only [List.append_assoc, List.singleton_append] using
            ih (ys ++ [y]) (by simp; omega))

/-- Scanning 814 independent masks at a signing boundary agrees on average with serving that
signing call via `Xofs.signWithExpansionRow` on a uniform Algorithm 34 row. -/
theorem all_reads_sign (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (keys : KeyPair) (sk : PrivateKey s) (A : PublicMatrix s)
    (key : decodePrivate s keys.secretKey = some sk) (mat : H.expandA s sk.rho = some A)
    (next : AfterCall C s) (D : DigestMap s) (q : SigningQuery)
    (k : Option (List Byte) → C.Program Forgery) (d : C.Device) (l : List Forgery)
    (rest : List (ExpansionRow (maskPolyBytes s))) :
    let G := H.withDigestRegister s D
    let U := PMF.uniformOfFintype (ExpansionRow (maskPolyBytes s))
    (U.bind fun r => (maskList s 814).bind fun ys =>
      C.resumeRetries s H A next sk D 0 (.signing q k) (scanned s G A sk ys (.signing q k))
        l (r :: rest) d) =
      U.bind fun r =>
        let v := G.signWithExpansionRow s keys.secretKey q r
        next.run D (k v) d (q.logReply v l) rest := by
  intro G U
  by_cases large : 255 < q.context.length
  · simp [scanned, preparedPrefix, large, resumeRetries, Xofs.signWithExpansionRow,
      Nat.not_le.mpr large]
  · have hG : G.expandA s sk.rho = some A := (Xofs.expandA_congr (H := H) rfl s _).trans mat
    simp only [maskList, ← iid_maskFromRow s, PMF.map_comp, PMF.bind_map, Function.comp_def,
      scanned, preparedPrefix, large, ↓reduceIte, resumeRetries, runRegisterRetries, List.tail_cons,
      Xofs.signWithExpansionRow, Nat.le_of_not_gt large, guard, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, key, hG, ← tupleReply_row, tupleReply, rowMasks,
      Fin.findSome?_eq_findSome?_finRange, List.ofFn_eq_map, List.findSome?_map]
    refine (PMF.bind_const U _).trans (congrArg (PMF.bind U ·) (funext fun r => ?_))
    cases (List.finRange 814).findSome? _ <;> rfl

private theorem read_window_eq (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (keys : KeyPair) (sk : PrivateKey s) (A : PublicMatrix s)
    (key : decodePrivate s keys.secretKey = some sk) (mat : H.expandA s sk.rho = some A)
    {n : ℕ} (i : Fin n) (D : DigestMap s) :
    let U := PMF.uniformOfFintype (Fin n → Row s)
    let G := H.withDigestRegister s D
    (U.bind fun rows => (maskList s 814).bind fun ys =>
      C.callWindow s H A keys sk (C.nativeAfter s H A keys) i (List.ofFn rows) ys 0 D) =
    U.bind fun rows => C.expansionContinuation s G A keys (C.program keys.publicKey)
      C.initialDevice [] (List.ofFn rows) :=
  uniform_tape_eq s i
    (fun t => (maskList s 814).bind fun ys =>
      C.callWindow s H A keys sk (C.nativeAfter s H A keys) i t ys 0 D)
    (C.expansionContinuation s (H.withDigestRegister s D) A keys (C.program keys.publicKey)
      C.initialDevice []) fun _ rows len => len ▸ C.prefixRun_eq s _ keys A (maskList s 814)
    (fun ys x d l t => C.resumeRetries s H A (C.nativeAfter s H A keys) sk D 0 x
      (scanned s (H.withDigestRegister s D) A sk ys x) l t d) (fun _ _ _ _ _ => rfl) rows
    (fun q k d l =>
      C.all_reads_sign s H keys sk A key mat (C.nativeAfter s H A keys) D q k d l rows) _ _ _ _

/-- Run the native prefix up to signing request `i`, then execute the selected signing call
using `freshDigestSigningCall` and hand off to the native continuation. -/
@[expose] noncomputable def chosenCall (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (keys : KeyPair) (i : ℕ) (D : DigestMap s) (keep : Bool)
    (rows : List (ExpansionRow (maskPolyBytes s))) : Game :=
  let G := H.withDigestRegister s D
  (C.prefixInteraction s G keys (C.program keys.publicKey) i C.initialDevice [] rows).bind
    fun (x, (d, l), t) =>
      match x with
      | .finished f => C.expansionContinuation s G A keys (.pure f) d l t
      | .signing q k => C.freshDigestSigningCall s H keys q D keep k d l t.tail

private theorem write_window_eq (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (keys : KeyPair) (sk : PrivateKey s) (A : PublicMatrix s)
    (key : decodePrivate s keys.secretKey = some sk) (mat : H.expandA s sk.rho = some A)
    (i : ℕ) (D : DigestMap s) (rows : List (Row s)) :
    C.callWindow s H A keys sk (C.nativeAfter s H A keys) i rows [] 814 D =
      C.chosenCall s H A keys i D true rows := by
  refine congrArg (PMF.bind _) (funext fun
    | ⟨.finished _, _, _⟩ => rfl
    | ⟨.signing q k, _, _⟩ => by
      by_cases large : 255 < q.context.length <;>
        simp only [freshDigestSigningCall, key, mat, ↓reduceIte, scanned, preparedPrefix,
          resumeRetries, nativeAfter, retryCall, registerRequest, large, List.findSome?_nil])

/-- Any signing continuation reachable at `cut prog i` inherits the cost bound `K` of `prog`. -/
theorem cut_cost_after {C : QuantumSigningForger} {cost : Request C → ℕ}
    {prog : C.Program Forgery} {K : ℕ} (bounded : OracleComp.IsCostBounded cost prog K)
    (i : ℕ) {q : SigningQuery} {next : Option (List Byte) → C.Program Forgery}
    (reached : Boundary.signing q next ∈ OracleComp.supportWith (fun _ => Set.univ)
      (cut (C := C) prog i)) (r : Option (List Byte)) :
    OracleComp.IsCostBounded cost (next r) K := by
  induction prog generalizing i with
  | pure f => cases Set.mem_singleton_iff.mp reached
  | liftBind cmd k ih =>
    have sub b := ((OracleComp.IsCostBounded.liftBind_iff.mp bounded).2 b).mono (Nat.sub_le K _)
    match cmd, i with
    | .inr (.inr _), 0 => exact (Boundary.signing.inj (Set.mem_singleton_iff.mp reached)).2 ▸ sub r
    | .inl _, _ | .inr (.inl _), _ | .inr (.inr _), _ + 1 =>
      obtain ⟨b, hb⟩ := by simpa only [cut, OracleComp.supportWith, Set.mem_iUnion,
        Set.mem_univ, exists_prop, true_and] using reached
      exact ih b (sub b) _ hb

/-- Average a probability bound at a reachable signing boundary over the native prefix execution
that reaches it. -/
theorem cut_bind_gap (C : QuantumSigningForger) (s : Level) (G : Xofs) (keys : KeyPair)
    (i : ℕ) (rows : List (ExpansionRow (maskPolyBytes s)))
    (left right : Boundary C × (C.Device × List Forgery) ×
      List (ExpansionRow (maskPolyBytes s)) → Game)
    {e : ℝ}
    (bound : ∀ x d l t, x ∈ OracleComp.supportWith (fun _ => Set.univ)
      (cut (C := C) (C.program keys.publicKey) i) →
      |((left (x, (d, l), t)) true).toReal - ((right (x, (d, l), t)) true).toReal| ≤ e) :
    let past := C.prefixInteraction s G keys (C.program keys.publicKey) i C.initialDevice [] rows
    |((past.bind left) true).toReal - ((past.bind right) true).toReal| ≤ e := by
  intro past
  simpa only [Game.coe_advantage, Game.coe_succProbability] using
    Game.coe_advantage_bind_le_of_support past left right fun ⟨x, ⟨d, l⟩, t⟩ hx => by
      dsimp only [past, prefixInteraction] at hx
      rw [← OracleComp.runWith_eq_run_interpret] at hx
      simpa only [Game.coe_advantage, Game.coe_succProbability] using bound x d l t
        (OracleComp.mem_supportWith_of_mem_support_runWith _ (fun _ _ _ _ _ => trivial) hx)

private theorem erase_at_cut (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (keys : KeyPair) (sk : PrivateKey s) (A : PublicMatrix s)
    (key : decodePrivate s keys.secretKey = some sk) (mat : H.expandA s sk.rho = some A)
    {qH n : ℕ} (hash : C.XofCallsLe qH) (calls : C.SigningCallsLe n)
    (i : ℕ) (D : DigestMap s) (rows : List (Row s)) :
    let δ := (commitmentGuessProbability s.params (by cases s <;> decide) A).toReal
    |prob (C.chosenCall s H A keys i D true rows) -
      prob (C.chosenCall s H A keys i D false rows)| ≤ 814 * (4 * qH * √δ + (815 * n + 2) * δ) := by
  refine C.cut_bind_gap s _ keys i rows _ _ fun x d l t possible => ?_
  cases x with
  | finished _ => simpa only [sub_self, abs_zero] using mul_nonneg (by norm_num) (by positivity)
  | signing q k =>
    simpa only [Game.coe_succProbability, prob, key, mat, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.getD_some] using
      C.abs_freshDigestSigningCall_keep_sub_erase_le s H keys q D k d l t.tail
        (cut_cost_after (hash _) i possible) (cut_cost_after (calls _) i possible)

-- Average both comparisons with the same actual generated matrix. First pay for changing
-- ambient reads throughout the request, then for removing all the writes made on rejection.
private theorem conditioned_call_gap (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (keys : KeyPair) (sk : PrivateKey s) (A : PublicMatrix s)
    (key : decodePrivate s keys.secretKey = some sk) (mat : H.expandA s sk.rho = some A)
    {qH n : ℕ} (hash : C.XofCallsLe qH) (calls : C.SigningCallsLe n) (i : Fin n) :
    let rows := PMF.uniformOfFintype (Fin n → Row s)
    let U := PMF.uniformOfFintype (DigestMap s)
    let native := U.bind fun D => rows.bind fun rs =>
      C.expansionContinuation s (H.withDigestRegister s D) A keys (C.program keys.publicKey)
        C.initialDevice [] (List.ofFn rs)
    let programmed := rows.bind fun rs => U.bind fun D =>
      C.chosenCall s H A keys i D false (List.ofFn rs)
    let δ := (commitmentGuessProbability s.params (by cases s <;> decide) A).toReal
    |prob programmed - prob native| ≤
      814 * (4 * qH * √δ + (815 * n + 2) * δ) +
        814 * (2 * (4 * qH * √δ + (815 * i.val + 814) * δ)) := by
  intro rows U native programmed δ
  let fresh := rows.bind fun rs => U.bind fun D => C.chosenCall s H A keys i D true (List.ofFn rs)
  refine (abs_sub_le _ (prob fresh) _).trans (add_le_add ((abs_sub_comm ..).trans_le
    ((PMF.abs_bind_sub_le_meanAbsDiffAt rows true _ _).trans (PMF.sum_mul_le rows _ _ fun rs =>
      (PMF.abs_bind_sub_le_meanAbsDiffAt U true _ _).trans
        (PMF.sum_mul_le U _ _ fun D => C.erase_at_cut s H keys sk A key mat hash calls i D _)))) ?_)
  rw [show native = rows.bind fun rs => (maskList s 814).bind fun ys =>
      U.bind (C.callWindow s H A keys sk (C.nativeAfter s H A keys) i (List.ofFn rs) ys 0) by
    peel_binds D
    exact (C.read_window_eq s H keys sk A key mat i D).symm]
  exact (PMF.abs_bind_sub_le_meanAbsDiffAt rows true _ _).trans (PMF.sum_mul_le rows _ _ fun rs =>
    by simpa only [List.nil_append, ← C.write_window_eq s H keys sk A key mat i _ _,
      Nat.cast_ofNat, δ] using
      C.all_windows s H A keys sk (C.nativeAfter s H A keys) i (List.ofFn rs) [] 814 (by simp) hash)

/-- Serve the indexed signing request with the terminal-write handler from the public-pair
signing reduction. Other requests use the native private-expansion signer. Each attempted mask and
digest at the selected request is freshly sampled, all later queries and the verifier use
the resulting stream, and the verifier scores a forgery only on the fresh-digest branch. -/
@[expose] noncomputable def refreshedCallGame (C : QuantumSigningForger) (s : Level) (base : Xofs)
    (a b : ℕ) {n : ℕ} (i : Fin n) : Game := do
  let H ← base.uniformPrefixes a b
  let seed ← PMF.uniformOfFintype (FixedBytes 32)
  let some keys := H.keyGen s seed | return false
  let some A := H.expandA s (keys.publicKey.take 32) | return false
  let rows ← PMF.uniformOfFintype (Fin n → ExpansionRow (maskPolyBytes s))
  let D ← PMF.uniformOfFintype (DigestMap s)
  C.chosenCall s H A keys i D false (List.ofFn rows)

/-- Replacing every commitment read at a fixed index in an adaptive FIPS signing interaction with
the simulator's terminal-write signing service changes fresh-digest forgery probability by at
most the displayed seeded-matrix average. The two summands account for erasing rejected writes
and for refreshing the ambient digest after earlier coherent queries and native rejections. -/
theorem abs_refreshedCallGame_sub_freshExpansionGame_le (C : QuantumSigningForger)
    (s : Level) (base : Xofs) {a b n qH : ℕ} (ha : s.commitmentInputBits ≤ a)
    (hb : digestBytes s ≤ b) (calls : C.SigningCallsLe n) (hash : C.XofCallsLe qH)
    (i : Fin n) :
    let matrices := (base.uniformPrefixes a b).bind fun H =>
      (PMF.uniformOfFintype (FixedBytes 32)).map fun seed => do
        let keys ← H.keyGen s seed
        H.expandA s (keys.publicKey.take 32)
    let win := Game.succProbability (C.refreshedCallGame s base a b i)
    let orig := Game.succProbability (C.freshExpansionGame s base a b)
    |(win : ℝ) - (orig : ℝ)| ≤ ∑ A : Option (PublicMatrix s), (matrices A).toReal *
      (A.elim 0 fun M =>
        let δ := (commitmentGuessProbability s.params (by cases s <;> decide) M).toReal
        814 * (4 * qH * √δ + (815 * n + 2) * δ) +
          814 * (2 * (4 * qH * √δ + (815 * i.val + 814) * δ))) := by
  intro matrices win orig
  let U := PMF.uniformOfFintype (Fin n → Row s)
  let test (w : Bool) (H : Xofs) (seed : FixedBytes 32) : Game := match H.keyGen s seed with
    | some keys => if w then match H.expandA s (keys.publicKey.take 32) with
        | some A => U.bind fun rs => (PMF.uniformOfFintype (DigestMap s)).bind fun D =>
            C.chosenCall s H A keys i D false (List.ofFn rs)
        | _ => PMF.pure false
      else U.bind fun rs => C.commitmentTrialGame s H keys i 0 (List.ofFn rs) false
    | _ => PMF.pure false
  simp only [win, orig, ← C.expansionTrialGame_read_eq_freshExpansionGame s base ha hb calls i 0,
    refreshedCallGame, expansionTrialGame, Game.coe_succProbability, pmf_norm]
  refine seeded_gap_le s base a b test _ fun H seed => ?_
  rcases kg : H.keyGen s seed with _ | keys
  · simp [test, generatedMatrix, kg]
  · obtain ⟨_, pair, mat, pk, sk, _⟩ := privateKey_of_keyGen kg
    have pub : H.expandA s (keys.publicKey.take 32) = some pair.A := by
      rw [pk, take_encodePublic, mat]
    have read := C.read_at_generated s H seed keys kg i 0
    simp only [test, kg, pub, Bool.false_eq_true, ↓reduceIte, generatedMatrix, Option.bind_eq_bind,
      Option.bind_some, Option.elim_some,
      Xofs.expandA_congr (K := H.withDigestRegister s _) (H := H) rfl s] at read ⊢
    exact read ▸ C.conditioned_call_gap s H keys _ pair.A sk mat hash calls i

end Cslib.Crypto.MLDSA.FIPS204.QuantumSigningForger
