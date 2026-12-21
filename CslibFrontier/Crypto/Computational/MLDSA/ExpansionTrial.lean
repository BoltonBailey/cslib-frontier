/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.PriorCommitmentRefresh
import CslibFrontier.Crypto.Computational.MLDSA.RandomXofMask
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Refreshing a digest in the byte-row signing experiment

In the private-expansion experiment the nonce-indexed byte row supplies the masks for the capped
signer of [NISTFIPS204], Algorithms 7 and 34. Resampling one coordinate preserves the joint law
of all 814 scheduled masks. Stopping and resuming the adaptive controller at that attempt therefore
preserves its read-only forgery law. This yields an original bound on replacing one digest in the
seeded private-expansion experiment, averaged over its actual public matrices.
-/

public section
namespace Cslib.Crypto.MLDSA.FIPS204
open Cslib.Probability Cslib.Quantum

/-- Decode the 814 scheduled signing masks for a single signing call from a raw Algorithm 34 byte
row. -/
@[expose] def rowMasks (s : Level) (row : FixedBytes 2 → FixedBytes (maskPolyBytes s))
    (i : Fin 814) : Fin s.params.ℓ → Poly :=
  ringVectorCoeffs (maskFromRow s row (signingAttemptCounter s.params 0 i))

/-- Return the first terminal reply across an explicit tuple of 814 signing masks. -/
@[expose] def tupleReply (s : Level) (G : Xofs) (A : PublicMatrix s) (sk : PrivateKey s)
    (m : List Bool) (v : Fin 814 → Fin s.params.ℓ → Poly) : Option (List Byte) :=
  (Fin.findSome? fun i => terminalReply (G.attemptWithMask s sk A m (v i))).join

/-- Evaluating `tupleReply` on `rowMasks s r` equals `Xofs.signingRetries` on `maskFromRow s r`. -/
theorem tupleReply_row (s : Level) (G : Xofs) (A : PublicMatrix s) (sk : PrivateKey s)
    (m : List Bool) (r) :
    tupleReply s G A sk m (rowMasks s r) = G.signingRetries s sk A m (maskFromRow s r) := by
  rw [Xofs.signingRetries, firstAccepted_eq_terminal]
  rfl

private theorem find_updated (s : Level) (G : Xofs) (A : PublicMatrix s) (sk : PrivateKey s)
    (m : List Bool) (r) (j : Fin 814) (y : Fin s.params.ℓ → Poly) :
    tupleReply s G A sk m (Function.update (rowMasks s r) j y) =
    (match (List.finRange j.val).findSome? (fun i => terminalReply (G.attemptWithMask s sk A m
        (ringVectorCoeffs (maskFromRow s r (i.val * s.params.ℓ))))) with
    | some reply => reply
    | none => do
      let result ← G.attemptWithMask s sk A m y
      match result with
      | some sig => some sig
      | none =>
        firstAccepted s.params.ℓ (fun n => G.attemptWithMask s sk A m
          (ringVectorCoeffs (maskFromRow s r n))) (813 - j.val) ((j.val + 1) * s.params.ℓ)) := by
  let g n := G.attemptWithMask s sk A m (ringVectorCoeffs (maskFromRow s r n))
  let f k := if k = j.val then G.attemptWithMask s sk A m y else g (k * s.params.ℓ)
  rw [show tupleReply s G A sk m (Function.update (rowMasks s r) j y) =
      firstAccepted 1 f (j.val + (1 + (813 - j.val))) 0 by
    simp [show j.val + (1 + (813 - j.val)) = 814 by omega, firstAccepted_eq_terminal, tupleReply,
      f, g, Function.update_apply, Fin.ext_iff, rowMasks, signingAttemptCounter, apply_ite],
    firstAccepted_add, ← Fin.findSome?_eq_findSome?_finRange]
  simp only [f, Nat.zero_add, Nat.mul_one, fun i : Fin j.val => i.isLt.ne, ↓reduceIte]
  cases Fin.findSome? _ <;> try rfl
  simp only [Nat.one_add, firstAccepted_succ, ↓reduceIte]
  rcases G.attemptWithMask s sk A m y with _ | (_ | _) <;> try rfl
  simp only [firstAccepted_eq_terminal, Nat.mul_one, Nat.add_mul,
    fun i : Fin (813 - j.val) => (show j.val + 1 + i.val ≠ j.val by omega), ↓reduceIte]
  rfl

namespace QuantumSigningForger

private theorem afterTrial_read {C : QuantumSigningForger} (s : Level) (G : Xofs)
    (A : PublicMatrix s) (sk : PrivateKey s) (q : SigningQuery) (k : Option (List Byte) →
      C.Program Forgery) (j : Fin 814) (y : Fin s.params.ℓ → Poly) (r rows log) :
    let m := G.representativeFromTr sk.tr (formatMessage q.message q.context)
    let reply := if 255 < q.context.length then none else
      tupleReply s G A sk m (Function.update (rowMasks s r) j y)
    afterTrial s G A sk j y (.signing q k)
        (nativePreparation s G A sk j (.signing q k) (r :: rows)) log (r :: rows) =
      (k reply, q.logReply reply log, rows) := by
  intro m reply
  by_cases over : 255 < q.context.length
  · simp [afterTrial, nativePreparation, preparedPrefix, reply, over]
  · have bits : List.ofFn (BitString.ofList 512 m) = m := BitString.ofFn_ofList (by
      simp only [m, Xofs.representativeFromTr, Keccak.length_bytesToBitsLE, G.h256.length_read])
    simp only [afterTrial, nativePreparation, preparedPrefix, rowAttempt, reply, over, ↓reduceIte,
      List.headD_cons, List.tail_cons, find_updated]
    cases (List.finRange j.val).findSome? _
    · simp only [bits, m]
      rfl
    · rfl

/-- Continuation from a paused `Boundary` with its retained quantum device, signing log, and
remaining Algorithm 34 mask-expansion rows. -/
abbrev Resume (C : QuantumSigningForger) (s : Level) :=
  Boundary C → C.Device → List Forgery → List (ExpansionRow (maskPolyBytes s)) → Game

/-- Run the native private-expansion controller up to `cut prog i` and return the resulting
`Boundary`, device state, signing log, and unconsumed mask rows. -/
@[expose] noncomputable def prefixInteraction (C : QuantumSigningForger) (s : Level) (G : Xofs)
    (keys : KeyPair) (prog : C.Program Forgery) (i : ℕ) (dev : C.Device) (l : List Forgery)
    (t : List (ExpansionRow (maskPolyBytes s))) :=
  (OracleComp.interpret (OracleComp.withSampleListWhen isSigningCall
    (0 : ExpansionRow (maskPolyBytes s))
    (fun row => C.signingCommand G (fun q => G.signWithExpansionRow s keys.secretKey q row)))
    (cut (C := C) prog i)).run ((dev, l), t)

/-- Pause the native private-expansion controller before signing call `i` and hand the resulting
state to `resume`. -/
@[expose] noncomputable def prefixRun (C : QuantumSigningForger) (s : Level) (G : Xofs)
    (keys : KeyPair) (prog : C.Program Forgery) (i : ℕ) (dev : C.Device) (l : List Forgery)
    (t : List (ExpansionRow (maskPolyBytes s))) (resume : Resume C s) : Game :=
  (C.prefixInteraction s G keys prog i dev l t).bind fun (x, (d, log), rest) => resume x d log rest

/-- Unfold one `liftBind` step of `prefixRun` when `cut` pushes through `cmd`. -/
theorem prefixRun_step (C : QuantumSigningForger) (s : Level) (G keys)
    {cmd : Request C} (k : _ → C.Program Forgery) (i i' : ℕ)
    (push : cut (C := C) (.liftBind cmd k) i =
      .liftBind cmd (fun b => cut (C := C) (k b) i')) (dev log rows) (resume : Resume C s) :
    C.prefixRun s G keys (.liftBind cmd k) i dev log rows resume =
    ((OracleComp.withSampleListWhen isSigningCall (0 : ExpansionRow (maskPolyBytes s))
      (fun row => C.signingCommand G (fun q => G.signWithExpansionRow s keys.secretKey q row))
      cmd).run ((dev, log), rows)).bind fun (b, (d, l), t) =>
        C.prefixRun s G keys (k b) i' d l t resume := by
  have hbind : PFunctor.FreeM.liftBind cmd (fun b => cut (C := C) (k b) i') =
      (OracleComp.query cmd >>= fun b => cut (C := C) (k b) i') := rfl
  simp only [prefixRun, prefixInteraction, push, hbind, OracleComp.run_interpret_bind,
    OracleComp.run_interpret_query, pmf_norm]
  rfl

-- Past native replies depend only on the rows they have consumed. At a signing boundary all
-- those rows have been spent. Early termination leaves the unused rows before the suffix.
private theorem prefixRun_split (C : QuantumSigningForger) (s : Level) (G : Xofs) (keys : KeyPair)
    (prog : C.Program Forgery) (d : C.Device) (log : List Forgery)
    (pre suffix : List (ExpansionRow (maskPolyBytes s))) (resume : Resume C s) :
    C.prefixRun s G keys prog pre.length d log (pre ++ suffix) resume =
      C.prefixRun s G keys prog pre.length d log pre (fun x st l t =>
        resume x st l (match x with | .finished _ => t ++ suffix | .signing .. => suffix)) := by
  induction prog generalizing d log pre with
  | pure _ => simp [prefixRun, prefixInteraction, cut, PFunctor.FreeM.pure_eq_pure, pmf_norm]
  | liftBind cmd k ih =>
    rcases cmd with _ | _ | _
    on_goal 3 => rcases pre with _ | ⟨r, pre⟩
    on_goal 3 => simp only [List.length_nil, List.nil_append, prefixRun, prefixInteraction, cut,
      PFunctor.FreeM.pure_eq_pure, OracleComp.run_interpret_pure, pmf_norm]
    on_goal 3 => rw [List.length_cons, List.cons_append]
    all_goals
      rw [prefixRun_step _ _ _ _ _ _ pre.length, prefixRun_step _ _ _ _ _ _ pre.length] <;> try rfl
      simp only [OracleComp.withSampleListWhen, isSigningCall, Sum.elim_inl, Sum.elim_inr,
        Bool.false_eq_true, ↓reduceIte, OracleComp.withSampleList, List.headD_cons, StateT.run,
        List.tail_cons, signingCommand, OracleComp.sumHandler, pmf_norm]
      first | exact ih _ _ _ pre | exact congrArg _ (funext fun ⟨r, st, l⟩ => ih r st l pre)

private theorem cut_resume (C : QuantumSigningForger) :
    ∀ (prog : C.Program Forgery) (i : ℕ), (cut prog i >>= resumeProgram) = prog
  | .pure _, _ | .liftBind (.inr (.inr _)) _, 0 => rfl
  | .liftBind (.inl _) k, i | .liftBind (.inr (.inl _)) k, i
  | .liftBind (.inr (.inr _)) k, i + 1 =>
    congrArg (PFunctor.FreeM.liftBind _) (funext fun r => cut_resume C (k r) i)

/-- Replace a randomized continuation `resume y` at a signing boundary with `ref` when they agree
on finished boundaries and after averaging over the uniform row consumed at the boundary. -/
theorem prefixRun_mix {V : Type} (C : QuantumSigningForger) (s : Level)
    (G : Xofs) (keys : KeyPair) (μ : PMF V) (resume : V → Resume C s) (ref : Resume C s)
    (finish : ∀ y f d l t, resume y (.finished f) d l t = ref (.finished f) d l t)
    (rows : List (ExpansionRow (maskPolyBytes s)))
    (sign : ∀ q k d l, ((PMF.uniformOfFintype (ExpansionRow (maskPolyBytes s))).bind fun r =>
        μ.bind fun y => resume y (.signing q k) d l (r :: rows)) =
      (PMF.uniformOfFintype (ExpansionRow (maskPolyBytes s))).bind fun r =>
        ref (.signing q k) d l (r :: rows))
    (prog : C.Program Forgery) (dev : C.Device) (log : List Forgery)
    (pre : List (ExpansionRow (maskPolyBytes s))) :
    let U := PMF.uniformOfFintype (ExpansionRow (maskPolyBytes s))
    (U.bind fun r => μ.bind fun y =>
      C.prefixRun s G keys prog pre.length dev log (pre ++ r :: rows) (resume y)) =
    U.bind fun r => C.prefixRun s G keys prog pre.length dev log (pre ++ r :: rows) ref := by
  intro U
  simp only [prefixRun_split]
  unfold prefixRun
  pmf_hoist (C.prefixInteraction s G keys prog pre.length dev log pre)
  exact congrArg (PMF.bind _) (funext fun
    | ⟨.finished f, _, _⟩ => by simp [finish]
    | ⟨.signing q k, ⟨d, l⟩, _⟩ => sign q k d l)

/-- Identify `prefixRun` followed by a randomized continuation with `expansionContinuation` when
the continuation matches native signing on average over the uniform boundary row. -/
theorem prefixRun_eq {V : Type} (C : QuantumSigningForger) (s : Level) (G : Xofs)
    (keys : KeyPair) (A : PublicMatrix s) (μ : PMF V) (resume : V → Resume C s)
    (finish : ∀ y f d l t, resume y (.finished f) d l t =
      C.expansionContinuation s G A keys (.pure f) d l t)
    (rows : List (ExpansionRow (maskPolyBytes s)))
    (sign : ∀ q k d l, ((PMF.uniformOfFintype (ExpansionRow (maskPolyBytes s))).bind fun r =>
        μ.bind fun y => resume y (.signing q k) d l (r :: rows)) =
      (PMF.uniformOfFintype (ExpansionRow (maskPolyBytes s))).bind fun r =>
        let sig := G.signWithExpansionRow s keys.secretKey q r
        C.expansionContinuation s G A keys (k sig) d (q.logReply sig l) rows)
    (prog : C.Program Forgery) (dev : C.Device) (log : List Forgery)
    (pre : List (ExpansionRow (maskPolyBytes s))) :
    let U := PMF.uniformOfFintype (ExpansionRow (maskPolyBytes s))
    (U.bind fun r => μ.bind fun y =>
      C.prefixRun s G keys prog pre.length dev log (pre ++ r :: rows) (resume y)) =
    U.bind fun r => C.expansionContinuation s G A keys prog dev log (pre ++ r :: rows) := by
  intro U
  refine (prefixRun_mix C s G keys μ resume
    (fun x d l t => C.expansionContinuation s G A keys (resumeProgram x) d l t) finish rows
    (fun q k d l => ?_) prog dev log pre).trans (congrArg (PMF.bind _) (funext fun r => ?_))
  · have hq : resumeProgram (.signing q k) = (OracleComp.query (.inr (.inr q)) >>= k) := rfl
    simpa only [hq, expansionContinuation, scored_eq_measured,
      measured_sign (C := C) (ask := q) (k := k), tapeReply, List.headD_cons,
      List.tail_cons, PMF.pure_bind] using sign q k d l
  · conv_rhs => rw [← C.cut_resume prog pre.length]
    simp only [prefixRun, prefixInteraction, expansionContinuation, scored,
      OracleComp.run_interpret_bind, pmf_norm]

private noncomputable def readUntil (C : QuantumSigningForger) (s : Level) (G : Xofs)
    (A : PublicMatrix s) (keys : KeyPair) (sk : PrivateKey s) (prog : C.Program Forgery)
    (i : ℕ) (j : Fin 814) (dev : C.Device) (log : List Forgery)
    (rows : List (ExpansionRow (maskPolyBytes s))) (y : SigningMask s) : Game :=
  C.prefixRun s G keys prog i dev log rows fun x d l t =>
    let (next, signed, rest) := afterTrial s G A sk j y x (nativePreparation s G A sk j x t) l t
    C.expansionContinuation s G A keys next d signed rest

private theorem readUntil_eq (C : QuantumSigningForger) (s : Level) (G : Xofs) (keys : KeyPair)
    (sk : PrivateKey s) (A : PublicMatrix s) (key : decodePrivate s keys.secretKey = some sk)
    (mat : G.expandA s sk.rho = some A) (prog : C.Program Forgery)
    (j : Fin 814) (dev : C.Device) (log : List Forgery)
    (pre rows : List (ExpansionRow (maskPolyBytes s))) :
    let U := PMF.uniformOfFintype (ExpansionRow (maskPolyBytes s))
    let μ := signingMaskLaw s.params (by cases s <;> decide)
    (U.bind fun r => μ.bind fun y =>
      C.readUntil s G A keys sk prog pre.length j dev log (pre ++ r :: rows) y) =
    U.bind fun r => C.expansionContinuation s G A keys prog dev log (pre ++ r :: rows) := by
  classical
  refine prefixRun_eq _ _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) _ (fun q k dev log => ?_) _ _ _ _
  by_cases h : 255 < q.context.length
  · simp [afterTrial_read, h, Xofs.signWithExpansionRow, Nat.not_le.mpr h]
  · simp only [afterTrial_read, h, ↓reduceIte, Xofs.signWithExpansionRow, Nat.le_of_not_gt h,
      guard, Option.pure_def, Option.bind_eq_bind, Option.bind_some, key, mat, ← tupleReply_row]
    have law : (PMF.uniformOfFintype _).map (rowMasks s) = PMF.iid _ 814 := iid_maskFromRow s
    simpa only [← law, pmf_norm] using congrArg (PMF.bind · fun v =>
      let sig := tupleReply s G A sk (G.representativeFromTr sk.tr
        (formatMessage q.message q.context)) v
      C.expansionContinuation s G A keys (k sig) dev (q.logReply sig log) rows)
      (PMF.iid_bind_update (signingMaskLaw s.params (by cases s <;> decide)) j)

/-- Prove equality of two games averaged over a uniform `n`-row tape by proving equality after
averaging over the single row at index `i`. -/
theorem uniform_tape_eq (s : Level) {n : ℕ} (i : Fin n)
    (left right : List (ExpansionRow (maskPolyBytes s)) → Game)
    (same : ∀ pre rows, pre.length = i.val →
      ((PMF.uniformOfFintype (ExpansionRow (maskPolyBytes s))).bind fun r =>
        left (pre ++ r :: rows)) =
      (PMF.uniformOfFintype (ExpansionRow (maskPolyBytes s))).bind fun r =>
        right (pre ++ r :: rows)) :
    let U := PMF.uniformOfFintype (Fin n → ExpansionRow (maskPolyBytes s))
    (U.bind fun v => left (List.ofFn v)) = U.bind fun v => right (List.ofFn v) := by
  intro U
  have mix (f : List (ExpansionRow (maskPolyBytes s)) → Game) :=
    PMF.uniformOfFintype_bind_bind_adaptiveUpdate (κ := ExpansionRow (maskPolyBytes s))
      (fun (_ : Fin n → _) => i) (fun _ _ => rfl) (fun v => f (List.ofFn v))
  rw [← mix left, ← mix right]
  refine congrArg (PMF.bind U ·) (funext fun v => ?_)
  have split r : List.ofFn (Function.update v i r) =
      (List.ofFn v).take i.val ++ r :: (List.ofFn v).drop (i.val + 1) := by
    rw [← (List.set_eq_take_append_cons_drop ..).trans (ite_eq_left (by simp))]
    exact List.ext_getElem (by simp) fun _ _ _ => by
      simp [List.getElem_set, Function.update_apply, Fin.ext_iff, eq_comm]
  simpa only [split] using same _ _ (by simp)

/-- Averaging the read-only `commitmentTrialGame` over uniform row tapes recovers
`expansionContinuation` averaged over the uniform digest register. -/
theorem read_at_generated (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (seed : FixedBytes 32) (keys : KeyPair) (kg : H.keyGen s seed = some keys)
    {n : ℕ} (i : Fin n) (j : Fin 814) :
    let rows := PMF.uniformOfFintype (Fin n → ExpansionRow (maskPolyBytes s))
    (rows.bind fun rs => C.commitmentTrialGame s H keys i j (List.ofFn rs) false) =
      (PMF.uniformOfFintype (DigestMap s)).bind fun D =>
        let G := H.withDigestRegister s D
        match G.expandA s (keys.publicKey.take 32) with
        | some A => rows.bind fun rs => C.expansionContinuation s G A keys
            (C.program keys.publicKey) C.initialDevice [] (List.ofFn rs)
        | _ => PMF.pure false := by
  intro rows
  obtain ⟨_, pair, mat, pk, sk, _⟩ := privateKey_of_keyGen kg
  have pub : H.expandA s (keys.publicKey.take 32) = some pair.A := by
    rw [pk, take_encodePublic, mat]
  simp only [commitmentTrialGame, sk, mat, pmf_norm,
    Xofs.expandA_congr (K := H.withDigestRegister s _) (H := H) rfl s, pub]
  simp only [show ∀ priv D rs y v, C.nativeStage s H D pair.A priv keys i j rs false y v =
    C.readUntil s (H.withDigestRegister s D) pair.A keys priv (C.program keys.publicKey)
      i j C.initialDevice [] rs y from fun _ _ _ _ _ => rfl, PMF.bind_const]
  pmf_swap with D
  exact uniform_tape_eq s i
    (fun t => (signingMaskLaw s.params (by cases s <;> decide)).bind fun y =>
      C.readUntil s _ pair.A keys _ (C.program keys.publicKey) i j C.initialDevice [] t y)
    (C.expansionContinuation s _ pair.A keys (C.program keys.publicKey) C.initialDevice [])
    fun pre rows len => len ▸ C.readUntil_eq s _ keys _ pair.A sk
      ((Xofs.expandA_congr (K := H.withDigestRegister s D) (H := H) rfl ..).trans mat)
      (C.program keys.publicKey) j C.initialDevice [] pre rows

/-- The private-expansion signing experiment with one selected attempt. The actual seeded
setup and the entire private row tape are sampled before running the forger. At that attempt
the signer reads the shared digest, or writes a fresh digest and retains it on rejection. -/
@[expose] noncomputable def expansionTrialGame (C : QuantumSigningForger) (s : Level) (base : Xofs)
    (a b : ℕ) {n : ℕ} (i : Fin n) (j : Fin 814) (write : Bool) : Game := do
  let H ← base.uniformPrefixes a b
  let seed ← PMF.uniformOfFintype (FixedBytes 32)
  let some keys := H.keyGen s seed | return false
  let rows ← PMF.uniformOfFintype (Fin n → ExpansionRow (maskPolyBytes s))
  C.commitmentTrialGame s H keys i j (List.ofFn rows) write

/-- Reinstalling a uniform commitment digest register preserves any seeded game averaged over
`uniformPrefixes` when `a` and `b` cover the commitment input and digest widths. -/
theorem average_register (s : Level) (base : Xofs) {a b : ℕ}
    (ha : s.commitmentInputBits ≤ a) (hb : digestBytes s ≤ b)
    (source target : Xofs → FixedBytes 32 → Game)
    (law : ∀ H seed, source H seed = (PMF.uniformOfFintype (DigestMap s)).bind fun D =>
      target (H.withDigestRegister s D) seed) :
    let U := PMF.uniformOfFintype (FixedBytes 32)
    ((base.uniformPrefixes a b).bind fun H => U.bind (source H)) =
      (base.uniformPrefixes a b).bind fun H => U.bind (target H) := by
  intro U
  have reg := congrArg (PMF.bind · fun x => U.bind (target x.2))
    (base.uniformPrefixes_digestRegister s ha hb)
  simp only [pmf_norm] at reg
  rw [← reg, show source = _ from funext fun H => funext (law H)]
  pmf_swap


/-- Reading at the selected attempt has the exact fresh-digest forgery law of the original
private-expansion signer, for every covered request and retry index. The row is sampled even
when an earlier signature, fatal error, or early termination makes the selection unreachable. -/
theorem expansionTrialGame_read_eq_freshExpansionGame (C : QuantumSigningForger) (s : Level)
    (base : Xofs) {a b n : ℕ} (ha : s.commitmentInputBits ≤ a) (hb : digestBytes s ≤ b)
    (calls : C.SigningCallsLe n) (i : Fin n) (j : Fin 814) :
    C.expansionTrialGame s base a b i j false = C.freshExpansionGame s base a b := by
  rw [C.freshExpansionGame_eq_expansionContinuation s base a b calls]
  simp only [expansionTrialGame, pmf_norm]
  refine average_register s base ha hb _ _ fun H seed => ?_
  simp only [Xofs.keyGen_withDigestRegister]
  cases kg : H.keyGen s seed with
  | none => simp
  | some keys => exact C.read_at_generated s H seed keys kg i j

/-- Public matrix produced by `H.keyGen s seed` followed by `H.expandA`. -/
@[expose] def generatedMatrix (s : Level) (H : Xofs) (seed : FixedBytes 32) :
    Option (PublicMatrix s) := do
  let keys ← H.keyGen s seed
  H.expandA s (keys.publicKey.take 32)

/-- Average a per-oracle, per-seed probability difference bound controlled by `generatedMatrix` over
`uniformPrefixes` and uniform key-generation seeds. -/
theorem seeded_gap_le (s : Level) (base : Xofs) (a b : ℕ)
    (test : Bool → Xofs → FixedBytes 32 → Game) (cost : Option (PublicMatrix s) → ℝ)
    (point : ∀ H seed, |(test true H seed true).toReal - (test false H seed true).toReal| ≤
      cost (generatedMatrix s H seed)) :
    let law := PMF.uniformOfFintype (FixedBytes 32)
    let matrices := (base.uniformPrefixes a b).bind fun H => law.map (generatedMatrix s H)
    |(((base.uniformPrefixes a b).bind fun H => law.bind (test true H)) true).toReal -
      (((base.uniformPrefixes a b).bind fun H => law.bind (test false H)) true).toReal| ≤
      ∑ A, (matrices A).toReal * cost A := by
  classical
  intro law matrices
  unfold matrices
  rw [Xofs.uniformPrefixes_eq_independentTables]
  simp only [pmf_norm, PMF.sum_bind_mul, PMF.sum_map_mul]
  iterate 3
    refine (PMF.abs_bind_sub_le_meanAbsDiffAt _ true _ _).trans
      (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  exact point _ _

/-- At one attempt in the original private-expansion experiment, persistent reprogramming costs
the average of the prior-query bound under the actual seeded matrix distribution. Failed key
generation contributes zero. The same sampled streams are used for setup, signing, verification
and public queries. -/
theorem abs_expansionTrialGame_write_sub_freshExpansionGame_le (C : QuantumSigningForger)
    (s : Level) (base : Xofs) {a b n qH : ℕ} (ha : s.commitmentInputBits ≤ a)
    (hb : digestBytes s ≤ b) (calls : C.SigningCallsLe n) (hash : C.XofCallsLe qH)
    (i : Fin n) (j : Fin 814) :
    let matrices := (base.uniformPrefixes a b).bind fun H =>
      (PMF.uniformOfFintype (FixedBytes 32)).map fun seed => do
        let keys ← H.keyGen s seed
        H.expandA s (keys.publicKey.take 32)
    let win := Game.succProbability (C.expansionTrialGame s base a b i j true)
    let orig := Game.succProbability (C.freshExpansionGame s base a b)
    |(win : ℝ) - (orig : ℝ)| ≤ ∑ A : Option (PublicMatrix s), (matrices A).toReal *
      (A.elim 0 fun M =>
        let δ := (commitmentGuessProbability s.params (by cases s <;> decide) M).toReal
        2 * (4 * qH * √δ + (815 * i.val + (1 + j.val)) * δ)) := by
  classical
  intro matrices win orig
  let test (w : Bool) (H : Xofs) (seed : FixedBytes 32) : Game := match H.keyGen s seed with
    | some keys => (PMF.uniformOfFintype (Fin n → ExpansionRow (maskPolyBytes s))).bind fun rows =>
        C.commitmentTrialGame s H keys i j (List.ofFn rows) w
    | _ => PMF.pure false
  simp only [win, orig, ← C.expansionTrialGame_read_eq_freshExpansionGame s base ha hb calls i j,
    Game.coe_succProbability, expansionTrialGame, pmf_norm]
  refine seeded_gap_le s base a b test _ fun H seed => ?_
  rcases kg : H.keyGen s seed with _ | keys
  · simp [test, generatedMatrix, kg]
  · obtain ⟨_, pair, mat, pk, sk, _⟩ := privateKey_of_keyGen kg
    simp only [test, generatedMatrix, kg, pk, take_encodePublic, mat, Option.bind_eq_bind,
      Option.bind_some, Option.elim_some]
    refine (PMF.abs_bind_sub_le_meanAbsDiffAt _ true _ _).trans (PMF.sum_mul_le _ _ _ fun rs => ?_)
    simpa only [Game.coe_succProbability, sk, mat, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.getD_some] using
      C.abs_commitmentTrialGame_write_sub_read_le s H keys i j (List.ofFn rs) hash

end QuantumSigningForger

end Cslib.Crypto.MLDSA.FIPS204
