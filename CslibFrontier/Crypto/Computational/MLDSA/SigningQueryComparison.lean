/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.MaskSeedQuery
public import CslibFrontier.Probability.Hellinger
import CslibFrontier.Computability.Circuit.Quantum.Oracle.QueryDisturbance
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Foundations.Quantum.POVM.Mixture

/-!
# Comparing coherent SHAKE access in a signed ML-DSA game

Classical signing replies use the same oracle and tape in the two executions. Only the device's
coherent XOR table changes. Each charged probability reads the address in the background run.
[Bennett et al.][BBBV1997], §3.1, Theorem 3.3 bounds the Euclidean disturbance of a unitary
query computation. We extend that argument to measured acceptance probabilities with adaptive
classical signing, finite-support randomized replies and history-dependent query tables.
Each continuation induces a POVM on the retained state. Classical branching contracts the squared
difference of square roots of acceptance probabilities.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204.QuantumSigningForger

open Cslib.Quantum Cslib.Probability
open scoped ENNReal

/-- Binary POVM on the quantum registers of `C` used to read out continuation acceptance. -/
abbrev ReadoutTest (C : QuantumSigningForger) := POVM Bool ((Fin (Width C) → Bool) × Unit)

/-- Run a program `prog` with coherent queries to `H` and tape-driven classical signing `sign`,
then apply the terminal POVM `test` to the retained device state. -/
@[expose] noncomputable def scored {C : QuantumSigningForger} {α V : Type} [Zero V]
    (prog : Program C α) (H : Xofs) (sign : V → SigningQuery → Option (List Byte))
    (test : α → List Forgery → List V → ReadoutTest C) (dev : Device C)
    (log : List Forgery) (tape : List V) : PMF Bool :=
  ((OracleComp.interpret (OracleComp.withSampleListWhen isSigningCall (0 : V)
    (fun row => C.signingCommand H (sign row))) prog).run ((dev, log), tape)).bind
    fun (x, (st, log'), tape') => (test x log' tape').measureDensity st.density st.isDensityMatrix

/-- A single-wire computational-basis measurement factors as a Boolean law paired with its
post-measurement conditional device states. -/
theorem measure_map {C : QuantumSigningForger} (d : Device C) (wire : Fin (Width C)) :
    ∃ (p : PMF Bool) (next : Bool → Device C),
      d.measure (fun x => x wire) = p.map (fun y => (y, next y)) := by
  classical
  let p := (POVM.basis.measureDensity d.density d.isDensityMatrix).map (·.1 wire)
  refine ⟨p, fun y => if hy : y ∈ p.support then
    ⟨_, isDensityMatrix_normalize_classicalDensityBranch _ _ _ _ hy, d.serviceState⟩ else d, ?_⟩
  refine (PMF.bind_pure _).symm.trans ((DeviceState.measure_bind (· wire) d
    (fun y st => PMF.pure (y, st))).trans ?_)
  conv_rhs => rw [← PMF.bind_pure_comp, ← PMF.bindOnSupport_eq_bind]
  exact congrArg _ (funext fun _ => funext fun hy => by
    simp only [Function.comp_apply, dite_eq_left (show _ ∈ p.support from hy)]
    rfl)

private theorem test_instruction {C : QuantumSigningForger} (H : Xofs) (code : OracleGateCode)
    (M : ReadoutTest C) : ∃ E : ReadoutTest C, ∀ d : Device C,
      let next := d.instruction (H.queryTable C.addressBits C.responseBytes) code
      M.measureDensity next.density next.isDensityMatrix =
        E.measureDensity d.density d.isDensityMatrix := by
  cases h : code.toPlacedGate? (Width C) (H.queryTable C.addressBits C.responseBytes) with
  | none => exact ⟨M, fun d => by simp only [DeviceState.instruction_apply, h]⟩
  | some g => exact ⟨M.comap _ (onFirst (κ := Unit) g.matrix).property, fun d => by
      ext b
      simp only [POVM.measureDensity_apply, POVM.densityProb_comap, DeviceState.instruction_apply,
        h, DeviceState.evolve_density, coe_onFirst]⟩

/-- Pull a terminal readout POVM back through one device instruction, allowing the continuation to
depend on the classical measurement outcome. -/
theorem device_readout {C : QuantumSigningForger} {σ : Type} (G : Xofs)
    (cmd : DeviceRequest (Width C) Empty) (s : σ) (tail : List Bool → Device C → Game)
    (test : ∀ r, ∃ M : ReadoutTest C, ∀ d : Device C,
      tail r d = M.measureDensity d.density d.isDensityMatrix) :
    ∃ E : ReadoutTest C, ∀ d : Device C,
      ((C.deviceCommand G cmd (d, s)).bind fun (r, st, _) => tail r st) =
        E.measureDensity d.density d.isDensityMatrix := by
  choose M law using test
  cases cmd with
  | service op _ => exact op.elim
  | gate g => simpa only [deviceCommand, deviceHandler_gate, pmf_norm, law] using
      test_instruction G (.gate g) (M [])
  | query => simpa only [deviceCommand, deviceHandler_query, pmf_norm, law] using
      test_instruction G .query (M [])
  | measure wire => exact ⟨POVM.afterRead (·.1 wire) (M [·]), fun d => by
      simpa only [deviceCommand, deviceHandler_measure, pmf_norm, law,
        POVM.measureDensity_afterRead] using DeviceState.measure_bind (· wire) d
        fun y st => (M [y]).measureDensity st.density st.isDensityMatrix⟩

private noncomputable def basisScore {C : QuantumSigningForger}
    (f : (Fin (Width C) → Bool) × Unit → Bool) : ReadoutTest C :=
  POVM.afterRead f (fun y => POVM.const y)

private theorem basisScore_law {C : QuantumSigningForger}
    (f : (Fin (Width C) → Bool) × Unit → Bool) (d : Device C) :
    (basisScore f).measureDensity d.density d.isDensityMatrix =
      (POVM.basis.measureDensity d.density d.isDensityMatrix).map f := by
  simp [basisScore, POVM.measureDensity_afterRead, POVM.measureDensity_const]

/-- POVM implementing `addressRead` followed by a Boolean predicate `accept`. -/
noncomputable def addressTest (C : QuantumSigningForger)
    (accept : Option (Address C) → Bool) (found : Bool) : ReadoutTest C :=
  if found then
    let A := Fin.castLEEmb (Nat.le_add_right (C.addressBits + 2 + 8 * C.responseBytes) C.workQubits)
    basisScore fun z => accept (some
      ((queryRegisters (a := C.addressBits + 2) (b := 8 * C.responseBytes) A z.1).1))
  else POVM.const (accept none)

/-- Measuring with `addressTest` agrees with mapping `accept` over `addressRead`. -/
theorem addressTest_law (C : QuantumSigningForger) (accept : Option (Address C) → Bool)
    (found : Bool) (st : State C) :
    (addressRead C (found, st)).map accept =
      (addressTest C accept found).measureDensity st.1.density st.1.isDensityMatrix := by
  cases found <;> simp [addressTest, addressRead, basisScore_law, PMF.map_comp, Function.comp_def]

/-- Boolean indicator that `G` and `H` return different XOR query words at `addr`. -/
@[expose] noncomputable def changed (C : QuantumSigningForger) (G H : Xofs) (addr : Address C) :=
  decide (G.queryTable C.addressBits C.responseBytes addr ≠
    H.queryTable C.addressBits C.responseBytes addr)

/-- Coherent readout test detecting whether a query hits a changed table entry
    between `G` and `H`. -/
@[expose] noncomputable def detector (C : QuantumSigningForger) (G H : Xofs)
    (found : Bool) : ReadoutTest C :=
  addressTest C (fun a => a.any (changed C G H)) found

/-- Probability law of detecting a query-table difference between `G` and `H` at coherent query `j`
of the background run under `H`. -/
@[expose] noncomputable def hit {C : QuantumSigningForger} {α V : Type} [Zero V]
    (prog : Program C α)
    (G H : Xofs) (sign : V → SigningQuery → Option (List Byte)) (d : Device C)
    (log : List Forgery) (tape : List V) (j : ℕ) : PMF Bool :=
  scored (queryPrefix prog j) H sign (fun found _ _ => detector C G H found) d log tape

/-- Average hit probability over a random oracle `G i` is bounded by the pointwise address-change
bound `ε`. -/
theorem hit_mean_le {C : QuantumSigningForger} {α V ι : Type} [Zero V]
    (p : PMF ι) (G : ι → Xofs) (H : Xofs) (prog : Program C α)
    (sign : V → SigningQuery → Option (List Byte)) (dev : Device C) (log : List Forgery)
    (tape : List V) (j : ℕ) {ε : ℝ≥0∞}
    (bound : ∀ a : Option (Address C),
      (p.bind fun i => PMF.pure (a.any (changed C (G i) H))) true ≤ ε) :
    (p.bind fun i => hit prog (G i) H sign dev log tape j) true ≤ ε := by
  simp only [hit, scored]
  rw [PMF.bind_comm]
  refine PMF.bind_apply_le_on_support _ fun ⟨found, st, _⟩ _ => ?_
  simp only [detector, ← addressTest_law C _ found st, ← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  exact PMF.bind_apply_le_on_support _ fun a _ => bound a

private theorem single_gap (C : QuantumSigningForger) (G H : Xofs) (d : Device C)
    (M : ReadoutTest C) :
    let next := fun (T : Xofs) => d.instruction (T.queryTable C.addressBits C.responseBytes) .query
    PMF.sqSqrtDiffAt true (M.measureDensity (next G).density (next G).isDensityMatrix)
        (M.measureDensity (next H).density (next H).isDensityMatrix) ≤
      4 * (((detector C G H true).measureDensity d.density d.isDensityMatrix) true).toReal := by
  classical
  simp only [PMF.sqSqrtDiffAt, POVM.measureDensity_apply,
    ENNReal.toReal_ofReal (M.densityProb_nonneg (DeviceState.isDensityMatrix _).posSemidef true),
    detector, addressTest, ↓reduceIte, Option.any_some, basisScore_law]
  exact (d.sq_sqrt_query_readout_sub_le M true _ _).trans
    (xorQueryDisturbance_le _ _ _ d.isDensityMatrix)

section StatefulSigning

variable {C : QuantumSigningForger} {σ : Type}
  (sign : SigningQuery → σ → PMF (Option (List Byte) × σ)) (raw : σ → Xofs)

/-- Run `prog` under a stateful classical signing handler `sign` and state-dependent coherent XOF
`raw`, then measure the terminal device with `test`. -/
@[expose] noncomputable def measured (sign : SigningQuery → σ → PMF (Option (List Byte) × σ))
    (raw : σ → Xofs) {α : Type} (prog : Program C α)
    (test : α → σ → ReadoutTest C) (d : Device C) (st : σ) : PMF Bool :=
  (ProbOracleComp.runWith (C.statefulSigningCommands raw sign)
    prog (d, st)).bind fun (x, dev, t) => (test x t).measureDensity dev.density dev.isDensityMatrix

/-- Unfold one query-bind step of `measured`. -/
theorem measured_step {α : Type} {q : Request C} {k : _ → Program C α}
    (test : α → σ → ReadoutTest C) (d : Device C) (st : σ) :
    measured sign raw (OracleComp.query q >>= k) test d st =
      (OracleComp.sumHandler (m := StateT (Device C × σ) PMF)
        (fun n z => (ProbComp.unifOracle n).map (·, z))
        (C.statefulSigningCommands raw sign) q (d, st)).bind
        fun (x, dev, t) => measured sign raw (k x) test dev t := by
  simp only [measured, ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
    PMF.bind_bind]
  rfl

/-- Unfold a private coin-toss step of `measured`. -/
theorem measured_coin {α : Type} {coin : ℕ} {k : Fin (coin + 1) → Program C α}
    (test : α → σ → ReadoutTest C) (d : Device C) (st : σ) :
    measured sign raw (OracleComp.query (.inl coin) >>= k) test d st =
      (ProbComp.unifOracle coin).bind fun i => measured sign raw (k i) test d st := by
  simpa [OracleComp.sumHandler, pmf_norm] using
    measured_step sign raw (q := .inl coin) (k := k) test d st

/-- Unfold a coherent device-instruction step of `measured`. -/
theorem measured_device {α : Type} {cmd : DeviceRequest (Width C) Empty}
    {k : List Bool → Program C α} (test : α → σ → ReadoutTest C) (d : Device C) (st : σ) :
    measured sign raw (OracleComp.query (.inr (.inl cmd)) >>= k) test d st =
      (C.deviceCommand (raw st) cmd (d, st)).bind
        fun (r, dev, _) => measured sign raw (k r) test dev st := by
  simpa [statefulSigningCommands, OracleComp.sumHandler, deviceCommand, pmf_norm] using
    measured_step sign raw (q := .inr (.inl cmd)) (k := k) test d st

private theorem measured_query {α : Type} {k : List Bool → Program C α}
    (test : α → σ → ReadoutTest C) (d : Device C) (st : σ) :
    measured sign raw (OracleComp.query (.inr (.inl .query)) >>= k) test d st =
      measured sign raw (k []) test
        (d.instruction ((raw st).queryTable C.addressBits C.responseBytes) .query) st := by
  simpa [deviceCommand, deviceHandler_query, pmf_norm] using
    measured_device sign raw (cmd := .query) (k := k) test d st

/-- Unfold a classical signing-request step of `measured`. -/
theorem measured_sign {α : Type} {ask : SigningQuery}
    {k : Option (List Byte) → Program C α}
    (test : α → σ → ReadoutTest C) (d : Device C) (st : σ) :
    measured sign raw (OracleComp.query (.inr (.inr ask)) >>= k) test d st =
      (sign ask st).bind fun (r, t) =>
        measured sign raw (k r) test d t := by
  simpa [statefulSigningCommands, OracleComp.sumHandler, pmf_norm] using
    measured_step sign raw (q := .inr (.inr ask)) (k := k) test d st

private theorem measured_readout {α : Type}
    (finiteSign : ∀ q st, (sign q st).support.Finite) (p : Program C α)
    (test : α → σ → ReadoutTest C) (st : σ) :
    ∃ M : ReadoutTest C, ∀ d, measured sign raw p test d st =
      M.measureDensity d.density d.isDensityMatrix := by
  classical
  induction p generalizing st with
  | pure x => exact ⟨test x st, fun d => by simp [measured, interp_norm, pmf_norm]⟩
  | liftBind q k ih =>
    choose M eq using ih
    change ∃ M : ReadoutTest C, ∀ d, measured _ _ (OracleComp.query q >>= k) _ d st = _
    rcases q with coin | cmd | ask
    · exact ⟨POVM.mixture (ProbComp.unifOracle coin) (M · st), fun d => by
        simp only [measured_coin sign raw (k := k), eq, POVM.measureDensity_mixture]⟩
    · simpa only [measured_device sign raw (k := k)] using
        device_readout (raw st) cmd st _ fun r => ⟨M r st, eq r st⟩
    · let _ := (finiteSign ask st).fintype
      exact ⟨POVM.mixture ((sign ask st).bindOnSupport fun a ha =>
        PMF.pure (⟨a, ha⟩ : (sign ask st).support)) fun z => M z.val.fst z.val.snd, fun d => by
        simp only [measured_sign sign raw (k := k), eq, POVM.measureDensity_mixture,
          ← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport, PMF.pure_bindOnSupport]⟩

/-- Probability law of detecting a state-dependent query-table difference between `G` and `R` at
coherent query `j` under reference oracle `R`. -/
@[expose] noncomputable def changedAt {α : Type} (G R : σ → Xofs)
    (p : Program C α) (d : Device C) (st : σ) (j : ℕ) : PMF Bool :=
  measured sign R (queryPrefix p j)
    (fun b t => addressTest C (fun a => a.any (changed C (G t) (R t))) b) d st

private theorem measured_gap_step {α β : Type} (G R : σ → Xofs) {q : Request C}
    (hq : isXofQuery q = false) {k : _ → Program C α} {n : ℕ} (test : α → σ → ReadoutTest C)
    (d : Device C) (st : σ) (p : PMF β) (r : β → _) (d' : β → Device C) (st' : β → σ)
    (hM : ∀ (T : σ → Xofs) {γ : Type} (f : _ → Program C γ) (t : γ → σ → ReadoutTest C),
      measured sign T (OracleComp.query q >>= f) t d st =
        p.bind fun b => measured sign T (f (r b)) t (d' b) (st' b))
    (ih : ∀ b, PMF.sqSqrtDiffAt true (measured sign G (k (r b)) test (d' b) (st' b))
      (measured sign R (k (r b)) test (d' b) (st' b)) ≤
      4 * n * ∑ j ∈ Finset.range n, (changedAt sign G R (k (r b)) (d' b) (st' b) j true).toReal) :
    PMF.sqSqrtDiffAt true (measured sign G (OracleComp.query q >>= k) test d st)
        (measured sign R (OracleComp.query q >>= k) test d st) ≤
      4 * (n + (isXofQuery q).toNat : ℕ) * ∑ j ∈ Finset.range (n + (isXofQuery q).toNat),
        (changedAt sign G R (OracleComp.query q >>= k) d st j true).toReal := by
  have hq' j : queryPrefix (C := C) (.liftBind q k) j =
      .liftBind q fun x => queryPrefix (k x) j := by simp [queryPrefix, hq]
  have hskip j : changedAt sign G R (OracleComp.query q >>= k) d st j =
      p.bind fun b => changedAt sign G R (k (r b)) (d' b) (st' b) j :=
    (congrArg (measured sign R · _ d st) (hq' j)).trans (hM R _ _)
  simp only [hq, Bool.toNat_false, Nat.add_zero, hM, hskip]
  exact PMF.sqSqrtDiffAt_bind_le_mul_sum p true _ _ (Finset.range n) true _ ih

/-- BBBV query-magnitude comparison for stateful classical signing with history-dependent coherent
XOF tables `G` and `R`. -/
theorem measured_gap {α : Type}
    (finiteSign : ∀ q st, (sign q st).support.Finite) (G R : σ → Xofs)
    {p : Program C α} {m : ℕ}
    (cost : OracleComp.IsCostBounded (fun q => (isXofQuery q).toNat) p m)
    (test : α → σ → ReadoutTest C) (d : Device C) (st : σ) :
    PMF.sqSqrtDiffAt true (measured sign G p test d st) (measured sign R p test d st) ≤
      4 * m * ∑ j ∈ Finset.range m, (changedAt sign G R p d st j true).toReal := by
  classical
  induction cost generalizing d st with
  | pure x n =>
    simp only [measured, ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.sqSqrtDiffAt, sub_self,
      zero_pow two_ne_zero]
    positivity
  | liftBind q k n _ ih =>
    rcases q with coin | cmd | ask
    · exact measured_gap_step sign G R rfl test d st _ id (fun _ => d) (fun _ => st)
        (fun T _ f t => measured_coin sign T (k := f) t d st) fun b => ih b d st
    · cases cmd with
      | service op _ => exact op.elim
      | gate g =>
        exact measured_gap_step sign G R rfl test d st (PMF.pure ()) (fun _ => [])
          (fun _ => d.instruction ((R st).queryTable C.addressBits C.responseBytes) (.gate g))
          (fun _ => st) (fun T _ f t => by
            simpa [deviceCommand, deviceHandler_gate, DeviceState.instruction_apply,
              OracleGateCode.toPlacedGate?, pmf_norm] using
              measured_device sign T (cmd := .gate g) (k := f) t d st) fun _ => ih [] _ st
      | measure wire =>
        obtain ⟨r, next, hm⟩ := measure_map d wire
        exact measured_gap_step sign G R rfl test d st r ([·]) next (fun _ => st)
          (fun T _ f t => by
            simpa [deviceCommand, deviceHandler_measure, hm, pmf_norm] using
              measured_device sign T (cmd := .measure wire) (k := f) t d st) fun y => ih [y] _ st
      | query =>
        let r := d.instruction ((R st).queryTable C.addressBits C.responseBytes) .query
        obtain ⟨M, eq⟩ := measured_readout sign G finiteSign (k []) test st
        have hz : changedAt sign G R (OracleComp.query (.inr (.inl .query)) >>= k) d st 0 =
            (detector C (G st) (R st) true).measureDensity d.density d.isDensityMatrix := by
          change changedAt sign G R (.liftBind (.inr (.inl .query)) k) d st 0 = _
          simp [changedAt, queryPrefix, isXofQuery, measured, ProbOracleComp.runWith_pure, detector]
        have hs j : changedAt sign G R (OracleComp.query (.inr (.inl .query)) >>= k) d st (j + 1) =
            changedAt sign G R (k []) r st j :=
          measured_query sign R (k := fun x => queryPrefix (k x) j) _ d st
        simp only [measured_query (C := C) sign (k := k), isXofQuery, Bool.toNat_true,
          Finset.sum_range_succ', hs, hz, PMF.sqSqrtDiffAt, Nat.cast_add, Nat.cast_one]
        have alg {u v w x B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) (h1 : (u - v) ^ 2 ≤ 4 * x)
            (h2 : (v - w) ^ 2 ≤ 4 * n * B) : (u - w) ^ 2 ≤ 4 * (n + 1) * (B + x) := by
          have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
          nlinarith [le_of_sq_le_sq (a := 2 * (u - v) * (v - w)) (b := 4 * n * x + 4 * B)
            (by nlinarith [sq_nonneg (4 * n * x - 4 * B)]) (by positivity)]
        exact alg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
          (by simpa only [← eq, PMF.sqSqrtDiffAt] using single_gap C (G st) (R st) d M)
          (by simpa only [PMF.sqSqrtDiffAt] using ih [] r st)
    · exact measured_gap_step sign G R rfl test d st (sign ask st) Prod.fst (fun _ => d) Prod.snd
        (fun T _ f t => measured_sign sign T (k := f) t d st) fun b => ih b.1 d b.2

end StatefulSigning

/-- Stateful classical signing transition that consumes the head of a randomness tape and logs the
reply. -/
@[expose] noncomputable def tapeReply {V : Type} [Zero V]
    (sign : V → SigningQuery → Option (List Byte)) (q : SigningQuery)
    (st : List Forgery × List V) : PMF (Option (List Byte) × List Forgery × List V) :=
  let sig := sign (st.2.headD 0) q
  PMF.pure (sig, q.logReply sig st.1, st.2.tail)

/-- Express tape-driven `scored` as a `measured` execution with `tapeReply`. -/
theorem scored_eq_measured {C : QuantumSigningForger} {α V : Type} [Zero V]
    (p : Program C α) (T : Xofs) (sign : V → SigningQuery → Option (List Byte))
    (test : α → List Forgery → List V → ReadoutTest C) (d : Device C) (log : List Forgery)
    (tape : List V) :
    scored p T sign test d log tape =
      measured (tapeReply sign) (fun _ => T) p (fun x st => test x st.1 st.2) d (log, tape) := by
  have law := OracleComp.run_interpret_map_state
    (OracleComp.withSampleListWhen isSigningCall (0 : V) (fun row => C.signingCommand T (sign row)))
    (OracleComp.sumHandler (m := StateT (Device C × List Forgery × List V) PMF)
      (fun n => StateT.lift (ProbComp.unifOracle n))
      (C.statefulSigningCommands (fun _ => T) (tapeReply sign)))
    (fun z : (Device C × List Forgery) × List V => (z.1.1, z.1.2, z.2)) (fun q z => by
      rcases q with _ | _ | _ <;>
        simp [isSigningCall, OracleComp.withSampleListWhen, OracleComp.withSampleList,
          signingCommand, statefulSigningCommands, OracleComp.sumHandler, deviceCommand,
          tapeReply, StateT.lift, pmf_norm]) p ((d, log), tape)
  rw [scored, measured, ProbOracleComp.runWith_eq_run_interpret, ← law, PMF.bind_map]
  rfl

/-- Pull the terminal readout of a tape-driven adaptive execution back to a single POVM on the
incoming quantum register. -/
theorem scored_readout {C : QuantumSigningForger} {α V : Type} [Zero V]
    (prog : Program C α) (H : Xofs) (sign : V → SigningQuery → Option (List Byte))
    (test : α → List Forgery → List V → ReadoutTest C) (log : List Forgery) (tape : List V) :
    ∃ M : ReadoutTest C, ∀ d : Device C,
      scored prog H sign test d log tape = M.measureDensity d.density d.isDensityMatrix := by
  obtain ⟨M, hM⟩ := measured_readout (tapeReply sign) (fun _ => H)
    (fun _ _ => by simp [tapeReply]) prog (fun x st => test x st.1 st.2) (log, tape)
  exact ⟨M, fun d => (scored_eq_measured ..).trans (hM d)⟩

/-- BBBV query-magnitude bound comparing `scored` executions under coherent oracles `G` and `H`
with identical classical signing replies. -/
theorem scored_gap_le {C : QuantumSigningForger} {α V : Type} [Zero V]
    {prog : Program C α} {m : ℕ}
    (cost : OracleComp.IsCostBounded (fun q => (isXofQuery q).toNat) prog m)
    (G H : Xofs) (sign : V → SigningQuery → Option (List Byte))
    (test : α → List Forgery → List V → ReadoutTest C) (d : Device C) (log : List Forgery)
    (tape : List V) :
    PMF.sqSqrtDiffAt true (scored prog G sign test d log tape)
        (scored prog H sign test d log tape) ≤
      4 * m * ∑ j ∈ Finset.range m, (hit prog G H sign d log tape j true).toReal := by
  simpa only [hit, detector, scored_eq_measured, changedAt] using
    measured_gap (tapeReply sign) (fun _ _ => by simp [tapeReply]) (fun _ => G) (fun _ => H) cost
      (fun x st => test x st.1 st.2) d (log, tape)

/-- Every execution of the forger, for every published key, makes at most `m` coherent
queries to the shared XOFs. Classical signing and private gates have zero cost here. -/
@[expose] def XofCallsLe (C : QuantumSigningForger) (m : ℕ) : Prop :=
  ∀ pk, OracleComp.IsCostBounded (fun q => (isXofQuery q).toNat) (C.program pk) m

/-- Squared change in square-root success between the two complete signed mask-seed games.
Each summand measures the actual address before the corresponding call in the background
execution. Both sides retain the signing transcript and evaluate the same final event. -/
theorem maskSeedGame_sq_sqrt_sub_le (C : QuantumSigningForger) (s : Level) (base : Xofs)
    {a b n m : ℕ} (ha : 1024 ≤ a) (hb : 64 ≤ b)
    (hsize : n ≤ 2 ^ 256) (hm : C.XofCallsLe m) (score : SignedMatrixTrial s → Bool) :
    (√(Game.succProbability (C.maskSeedGame s base ha hb hsize true score) : ℝ) -
      √(Game.succProbability (C.maskSeedGame s base ha hb hsize false score) : ℝ)) ^ 2 ≤
      4 * m * ∑ j ∈ Finset.range m,
        (Game.succProbability (C.maskSeedQueryHit s base ha hb hsize j) : ℝ) := by
  classical
  simp only [Game.coe_succProbability, maskSeedGame, maskSeedQueryHit, withMaskSeedOracles,
    pmf_norm, Bool.false_eq_true, ↓reduceIte]
  refine (PMF.sqSqrtDiffAt_bind_le_mul_sum _ true _ _ _ true _ fun t =>
    PMF.sqSqrtDiffAt_bind_le_mul_sum _ true _ _ _ true _ fun seed =>
    PMF.sqSqrtDiffAt_bind_le_mul_sum _ true _ _ _ true _ fun _ =>
    PMF.sqSqrtDiffAt_bind_le_mul_sum _ true _ _ _ true _ fun pair => ?_)
  simp only [scoreWithSetup, scoreTranscript, actualAddress, addressLaw, withTrialSetup]
  cases pair.background.keyGen s seed with
  | none => simp [PMF.sqSqrtDiffAt, differs]
  | some keys =>
    dsimp only
    cases pair.shared.expandA s (keys.publicKey.take 32) with
    | none => simp [PMF.sqSqrtDiffAt, differs]
    | some A =>
      have eq : differs C pair = fun a => a.any (changed C pair.shared pair.background) :=
        funext fun a => by cases a <;> rfl
      have h := scored_gap_le (hm keys.publicKey) pair.shared pair.background
        (fun r q => pair.shared.sign s keys.secretKey q.message q.context r)
        (fun f log _ => POVM.const (score ⟨pair.shared, A, keys.publicKey, f, log⟩))
        C.initial.1 C.initial.2 (List.ofFn t)
      simp only [transcriptWithHedges, eq, pmf_norm, addressTest_law]
      simp only [scored, hit, detector, POVM.measureDensity_const] at h
      exact h

end Cslib.Crypto.MLDSA.FIPS204.QuantumSigningForger
