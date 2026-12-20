/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Predicates
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentWord
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict QPT of linking quantum UC environments

The typed link runs at each security parameter. One uniform word interpreter substitutes the
certified handler over a fixed finite channel alphabet. The handler reads at most one
bit for a device measurement. A separate cap bounds reachable replies from the machine
to its caller. The underlying oracle still uses the caller's original imported reply limit.
The two component certificates give elementary gates, zero initialization and the
polynomial bounds for sampling, activation and state growth.

## Main results

* `DepQEnvironmentOn.HasQPTController.link_of_reachable` transports the controller and
  gate restriction for any initialization policy preserved by interleaving.
* `queriesSatisfy_simulate_forward` preserves elementarity when routing port calls.
* `queriesSatisfy_simulate_wireMap` transports elementarity along a wire embedding.
* `queriesSatisfy_host_runFrom` and `queriesSatisfy_host_link` preserve elementarity from a
  given state and a sampled initial state, respectively.
* `DepQEnvironmentOn.IsQPT.link_of_reachable` preserves strict QPT given a
  polynomial-time cap on reachable replies.
* `DepQEnvironmentOn.IsQPT.link` derives the same certificate from a global reply bound.
* `QEnvironmentOn.IsQPT.link_of_reachable` and `QEnvironmentOn.IsQPT.link` use fixed ports.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-! ### Elementary unitaries of a linked program -/

section Elementary

variable {O : Type} {ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
  {E : ιE → Type}

/-- A handler that forwards device operations unchanged only has to establish the
elementary gate restriction for its port handlers. The latter may also map the reply. -/
theorem queriesSatisfy_simulate_forward {V α : Type}
    {handler : (q : QOp V ⊕ (Σ i, LI i ↪ V)) →
      ProbOracleComp (QPorts V LE E) (QPorts V LI I q)}
    {program : ProbOracleComp (QPorts V LI I) α}
    (h : OracleComp.QueriesSatisfy IsElementaryReq program)
    (device : ∀ op, handler (.inl op) =
      ProbOracleComp.query (spec := QPorts V LE E) (.inl op))
    (port : ∀ i e, OracleComp.QueriesSatisfy IsElementaryReq (handler (.inr ⟨i, e⟩))) :
    OracleComp.QueriesSatisfy IsElementaryReq (ProbOracleComp.simulate handler program) := by
  refine ProbOracleComp.QueriesSatisfy.simulate (handler := handler) h ?_
  rintro (op | ⟨i, e⟩) hq
  · rw [device]
    rcases op with ⟨_, _, _ | _⟩ <;> exact ProbOracleComp.QueriesSatisfy.query hq
  · exact port i e

/-- Renaming the wires of a program keeps its unitaries elementary. -/
theorem queriesSatisfy_simulate_wireMap {V V' ι α : Type} {LL Q : ι → Type} (f : V ↪ V')
    (program : ProbOracleComp (QPorts V LL Q) α)
    (h : OracleComp.QueriesSatisfy IsElementaryReq program) :
    OracleComp.QueriesSatisfy IsElementaryReq (ProbOracleComp.simulate (wireMap f) program) := by
  refine ProbOracleComp.QueriesSatisfy.simulate
    (p := fun r => IsElementaryReq (.inr r)) (p' := fun r => IsElementaryReq (.inr r))
    h ?_
  rintro (⟨k, w, U | _⟩ | ⟨g, e⟩) hq
  · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) hq
  · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) trivial
  · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inr _)) trivial

/-- Running the caller from any state preserves elementarity when both the caller
and every activation of its callee use elementary gates. -/
theorem queriesSatisfy_host_runFrom (M : QMachine O LI I LE E) (W : Type) {α : Type}
    (prog : ProbOracleComp (QPorts W LE E) α)
    (hprog : OracleComp.QueriesSatisfy IsElementaryReq prog)
    (hM : ∀ q s, OracleComp.QueriesSatisfy IsElementaryReq ((M.handle q).run s))
    (s : M.State) :
    OracleComp.QueriesSatisfy IsElementaryReq ((M.host W).runFrom prog s) := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a => exact OracleComp.QueriesSatisfy.pure _
  | sample_bind k cont ih =>
    obtain ⟨_, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    rw [Machine.runFrom_bind, Machine.runFrom_sample]
    exact OracleComp.QueriesSatisfy.bind
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.sample _))
      fun x => ih x.1 (hcont x.1) x.2
  | query_bind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    rw [Machine.runFrom_bind, Machine.runFrom_query]
    rcases q with op | ⟨q, e⟩
    · rw [QMachine.host_handle_inl]
      refine OracleComp.QueriesSatisfy.bind ?_ fun x => ih x.1 (hcont x.1) x.2
      rw [OracleComp.queriesSatisfy_map_iff]
      obtain ⟨k, w, U | _⟩ := op
      · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) hq
      · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) trivial
    · rw [QMachine.host_handle_inr]
      exact OracleComp.QueriesSatisfy.bind (queriesSatisfy_simulate_wireMap _ _ (hM q s))
        fun x => ih x.1 (hcont x.1) x.2

/-- **A linked program applies elementary unitaries only** when the caller and every activation
do. -/
theorem queriesSatisfy_host_link (M : QMachine O LI I LE E) (W : Type) {α : Type}
    (prog : ProbOracleComp (QPorts W LE E) α)
    (hprog : OracleComp.QueriesSatisfy IsElementaryReq prog)
    (hM : ∀ q s, OracleComp.QueriesSatisfy IsElementaryReq ((M.handle q).run s)) :
    OracleComp.QueriesSatisfy IsElementaryReq ((M.host W).link prog) :=
  OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun s =>
    (OracleComp.queriesSatisfy_map_iff _ _).mpr (queriesSatisfy_host_runFrom M W prog hprog hM s)

end Elementary

/-! ### Growing interfaces -/

section Growing

variable {n : ℕ} {O : ℕ → Type} {ιI ιS : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {L S : (κ : ℕ) → ιS κ → Type}
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (L κ) (S κ)}
  {iI : DepWordInterface I} {iS : DepWordInterface S}
  {cardI : (κ : ℕ) → ιI κ → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
  {cardS : (κ : ℕ) → ιS κ → ℕ} {lendS : ∀ κ q, L κ q ≃ Fin (cardS κ q)}
  [∀ κ, Wires (O κ)] {Z : DepQEnvironmentOn L S}

/-- A uniform controller can link a certified machine whenever reachable replies fit a
polynomial-time cap and interleaving preserves the required placement condition. Only
the placement condition depends on how the environment initializes its wires. -/
theorem DepQEnvironmentOn.HasQPTController.link_of_reachable
    {allowed : (∀ κ, WirePos (Z.Reg κ)) → Prop}
    {linked : (∀ κ, WirePos (Z.Reg κ ⊕ O κ)) → Prop}
    (hZ : Z.HasQPTController iS lendS allowed)
    (hM : QMachine.IsDepQPTFamily M iI iS lendI lendS)
    (C : Finset (Fin n)) (hfit : Computational.DepReplyCap M iI iS lendI C Z)
    (hinit : ∀ pos (q : ∀ κ, WirePos (O κ)), allowed pos →
      linked (fun κ => WirePos.interleave (pos κ) (q κ))) :
    (Z.link M C).HasQPTController iI lendI linked := by
  obtain ⟨cap, hcap, hreach⟩ := hfit
  obtain ⟨ownZ, hprog, helem, hallowed⟩ := hZ
  obtain ⟨cert⟩ := hM
  refine ⟨fun κ => WirePos.interleave (ownZ κ) (cert.own κ), ?_,
    fun κ z => queriesSatisfy_host_link _ _ _ (helem κ z) (cert.elementary κ C),
    hinit ownZ cert.own hallowed⟩
  let param : EnvParam → PPTParam n := fun e => ⟨e.secParam, e.replyBound, C⟩
  have hparam : ComputableInPolyTime param encEnvParam (encPPTParam n) := by realize_ppt [param]
  have hproj : ComputableInPolyTime
      (fun x : EnvParam × List Bool => (param x.1, (callDecoder.decode x.2).1))
      (encProd encEnvParam encBits) (encProd (encPPTParam n) encBits) := by
    have hd := callDecoder.computableInPolyTime
    realize_ppt
  refine (WordCodec.isOraclePPTOn_run
    (fun e => cert.codec (param e).secParam (param e).corrupted)
    (fun e => (M (param e).secParam (param e).corrupted).init)
    (fun e => qLinkHandleDepWith (List.take 1) M iI iS lendI lendS cert.own cert.codec (param e))
    (fun e w => cert.growth (param e) (callDecoder.decode w).1)
    (hprog.preprocess (prepare := fun e : EnvParam => ⟨e.secParam, cap e, e.aux⟩) (by realize_ppt))
    (cert.init.preprocess hparam)
    (isOraclePPTOn_qLinkHandleDep_take_one cert hparam)
    (cert.growth_poly.comp hproj.polyBounded_length)
    (fun e => cert.preserve_qLinkHandle (param e))).congr fun e State oracle s => ?_
  change _ = ProbOracleComp.runWith oracle (qLowerWith (iI.atParam e.secParam) _ _ _
    (((M e.secParam C).host (Z.Reg e.secParam)).link (Z e.secParam e.aux))) s
  simp only [Machine.link, qLowerWith_bind, qLowerWith_sample, qpt_simps,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun s0 hs0 => ?_
  exact (congrArg (PMF.map (Prod.map Prod.fst id))
    (runWith_qLinkHandleWith_of_repliesFit (List.take 1) (by simp) (fun _ => M e.secParam)
      (iI.atParam e.secParam) (iS.atParam e.secParam)
      (fun _ => lendI e.secParam) (fun _ => lendS e.secParam) (fun _ => cert.own e.secParam)
      (fun _ => cert.codec e.secParam) (param e) (cap e) (ownZ e.secParam)
      (Z e.secParam e.aux) oracle s0 s (hreach e _ State oracle s s0 hs0))).trans
    (PMF.map_comp ..)

/-- Linking preserves strict QPT when the caller's reachable replies admit a
polynomial-time cap. The cap must work for every device and imported oracle. -/
theorem DepQEnvironmentOn.IsQPT.link_of_reachable
    (hZ : Z.IsQPT iS lendS) (hM : QMachine.IsDepQPTFamily M iI iS lendI lendS)
    (C : Finset (Fin n)) (hfit : Computational.DepReplyCap M iI iS lendI C Z) :
    (Z.link M C).IsQPT iI lendI := by
  refine DepQEnvironmentOn.HasQPTController.link_of_reachable hZ hM C hfit ?_
  intro _ _ hzero κ z
  change zeroExtend (Z.init κ z) (Wires.card (O κ)) = _
  rw [hzero, zeroExtend_basis, zeroIndex_zeros]
  rfl

/-- A bound uniform in every activation also suffices to link growing ports. -/
theorem DepQEnvironmentOn.IsQPT.link
    (hZ : Z.IsQPT iS lendS) (hM : QMachine.IsDepQPTFamily M iI iS lendI lendS)
    (hMR : QMachine.IsDepReplyBounded M iI iS lendI) (C : Finset (Fin n)) :
    (Z.link M C).IsQPT iI lendI :=
  hZ.link_of_reachable hM C (Computational.DepReplyCap.of_global Z C hMR)

end Growing

/-! ### Fixed interfaces -/

variable {n : ℕ} {O : ℕ → Type} {ι ιI : Type} {L : ℕ → ι → Type} {S : ι → Type}
  {LI : ℕ → ιI → Type} {I : ιI → Type}

variable [∀ κ, Wires (O κ)] {Z : QEnvironmentOn L S} {iS : WordInterface S}
  {iI : WordInterface I} {cardS : ℕ → ι → ℕ} {lendS : ∀ κ s, L κ s ≃ Fin (cardS κ s)}
  {cardI : ℕ → ιI → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (L κ) S}

/-- Linking preserves strict QPT on fixed ports under a caller-specific reply cap. -/
theorem QEnvironmentOn.IsQPT.link_of_reachable
    (hZ : Z.IsQPT iS lendS) (hM : QMachine.IsQPTFamily M iI iS lendI lendS)
    (C : Finset (Fin n)) (hfit : Computational.QReplyCap M iI iS lendI C Z) :
    (Z.link M C).IsQPT iI lendI :=
  DepQEnvironmentOn.IsQPT.link_of_reachable
    (Z := .ofFixed Z) (M := M) (I := fun _ => I) (iI := .const iI) (iS := .const iS)
    (lendI := lendI) (lendS := lendS) hZ hM C hfit

/-- A uniform bound over all activations suffices to link fixed ports. -/
theorem QEnvironmentOn.IsQPT.link
    (hZ : Z.IsQPT iS lendS) (hM : QMachine.IsQPTFamily M iI iS lendI lendS)
    (hMR : QMachine.IsReplyBounded M iI iS lendI) (C : Finset (Fin n)) :
    (Z.link M C).IsQPT iI lendI :=
  hZ.link_of_reachable hM C (Computational.QReplyCap.of_global Z C hMR)

end Cslib.Crypto.Protocols.UC.Quantum
end
