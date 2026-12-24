/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Asynchronous FIFO Anonymous Ring Protocols and Rotational Waves

Asynchronous FIFO bidirectional (and unidirectional) anonymous oriented ring protocols on `Fin n`
and sequential round-robin FIFO waves preserving rotational uniformity (steps towards
[Angluin][Angluin1980b]).

## Main definitions

* `Cslib.Distributed.RingElection.RingDir`, `AnonAsyncOut`, `AnonAsyncProtocol`,
  `AnonAsyncProtocol.unidir`: asynchronous FIFO bidirectional (and unidirectional) anonymous ring
  protocols.
* `Cslib.Distributed.RingElection.AnonAsyncConfig`, `AnonEvent`, `AnonAsyncProtocol.lts`: global
  FIFO configurations, delivery events, and the labelled transition system of enabled deliveries.
* `Cslib.Distributed.RingElection.clockwiseWave`, `counterWave`, `rotSchedule`: sequential
  single-delivery FIFO waves preserving rotational invariance.

## Main results

* `Cslib.Distributed.RingElection.AnonAsyncProtocol.exec_shift_eq`: cyclic shift equivariance of
  asynchronous FIFO schedules.
* `Cslib.Distributed.RingElection.AnonAsyncProtocol.mtr_clockwiseWave_uniform`,
  `Cslib.Distributed.RingElection.AnonAsyncProtocol.mtr_counterWave_uniform`,
  `Cslib.Distributed.RingElection.AnonAsyncProtocol.enabled_step_of_ne`: sequential FIFO waves
  preserve rotational uniformity with explicit head-popping formulas and form valid `LTS.MTr`
  traces whenever directional queues are nonempty, while executing any distinct event preserves
  enabledness.

## References

* [D. Angluin, *Local and Global Properties in Networks of Processors*][Angluin1980b]
-/

public section

namespace Cslib.Distributed.RingElection

open Cslib

/-! ### Asynchronous FIFO anonymous ring protocols -/

/-- Ring traversal direction for asynchronous FIFO channels: `clockwise` (`i - 1 → i`) or
`counter` (`i + 1 → i`). -/
inductive RingDir where
  /-- Delivery along clockwise edge `i - 1 → i`. -/
  | clockwise
  /-- Delivery along counter-clockwise edge `i + 1 → i`. -/
  | counter
  deriving @[expose] DecidableEq

/-- Output of a single asynchronous message reception: updated local state together with outgoing
FIFO messages appended to counter-clockwise (`toPred`) and clockwise (`toSucc`) channels. -/
structure AnonAsyncOut (S M : Type*) where
  /-- Updated local state of the receiving processor. -/
  nextState : S
  /-- Messages appended to the outgoing counter-clockwise channel `i → i - 1`. -/
  toPred : List M
  /-- Messages appended to the outgoing clockwise channel `i → i + 1`. -/
  toSucc : List M
  deriving @[expose] DecidableEq

/-- A deterministic asynchronous FIFO protocol for an anonymous bidirectional ring. -/
structure AnonAsyncProtocol (S M : Type*) where
  /-- Common initial local state of every node. -/
  init : S
  /-- Initial messages queued on every outgoing counter-clockwise channel `i → i - 1`. -/
  initToPred : List M
  /-- Initial messages queued on every outgoing clockwise channel `i → i + 1`. -/
  initToSucc : List M
  /-- Handler invoked when receiving the head of incoming clockwise channel `i - 1 → i`. -/
  recvFromPred : S → M → AnonAsyncOut S M
  /-- Handler invoked when receiving the head of incoming counter-clockwise channel `i + 1 → i`. -/
  recvFromSucc : S → M → AnonAsyncOut S M
  /-- Boolean predicate indicating whether a node declares itself leader. -/
  isLeader : S → Bool

/-- Global configuration of an asynchronous bidirectional FIFO ring on `Fin n`. -/
@[ext]
structure AnonAsyncConfig (n : ℕ) (S M : Type*) where
  /-- Local state of each node `i : Fin n`. -/
  node : Fin n → S
  /-- Clockwise FIFO queue on directed edge `i → i + 1` (head is oldest, tail is newest). -/
  chanSucc : Fin n → List M
  /-- Counter-clockwise FIFO queue on directed edge `i → i - 1` (head is oldest, tail is newest). -/
  chanPred : Fin n → List M

/-- A single-message delivery event in an asynchronous ring, delivering the head of the `dir`
channel incident to `target`. -/
structure AnonEvent (n : ℕ) where
  /-- Direction of the channel from which `target` receives. -/
  dir : RingDir
  /-- Receiving node `target : Fin n`. -/
  target : Fin n
  deriving @[expose] DecidableEq

/-- Cyclically shift an `AnonEvent` by `+ k` mod `n`. -/
@[expose] def AnonEvent.shift {n : ℕ} (k : Fin n) (e : AnonEvent n) : AnonEvent n :=
  ⟨e.dir, e.target + k⟩

/-- Cyclically shift an `AnonAsyncConfig` by `+ k` mod `n`. -/
@[expose] def AnonAsyncConfig.shift {n : ℕ} {S M : Type*} (k : Fin n)
    (cfg : AnonAsyncConfig n S M) : AnonAsyncConfig n S M where
  node i := cfg.node (i + k)
  chanSucc i := cfg.chanSucc (i + k)
  chanPred i := cfg.chanPred (i + k)

/-- Whether delivery event `e` is enabled in configuration `cfg` (its source FIFO queue is
nonempty). -/
@[expose] def AnonAsyncConfig.Enabled {n : ℕ} [NeZero n] {S M : Type*}
    (cfg : AnonAsyncConfig n S M) (e : AnonEvent n) : Prop :=
  match e.dir with
  | .clockwise => cfg.chanSucc (e.target - 1) ≠ []
  | .counter => cfg.chanPred (e.target + 1) ≠ []

/-- A configuration is uniform (rotationally symmetric) with state `s`, clockwise queue `cs`, and
counter-clockwise queue `cp` at every node. -/
@[expose] def AnonAsyncConfig.IsUniform {n : ℕ} {S M : Type*}
    (cfg : AnonAsyncConfig n S M) (s : S) (cs cp : List M) : Prop :=
  (∀ i, cfg.node i = s) ∧ (∀ i, cfg.chanSucc i = cs) ∧ (∀ i, cfg.chanPred i = cp)

/-- Sequential clockwise FIFO wave delivering one message to each node `0, 1, …, n - 1` in order. -/
@[expose] def clockwiseWave (n : ℕ) : List (AnonEvent n) :=
  (List.finRange n).map (AnonEvent.mk .clockwise)

/-- Sequential counter-clockwise FIFO wave delivering one message to each node
`0, -1, -2, …` in order (the `i ↦ -i` reflection of `clockwiseWave`). -/
@[expose] def counterWave (n : ℕ) : List (AnonEvent n) :=
  (List.finRange n).map fun i => ⟨.counter, -i⟩

/-- Concatenation of sequential single-delivery FIFO waves for a list of directions. -/
@[expose] def rotSchedule (n : ℕ) (dirs : List RingDir) : List (AnonEvent n) :=
  dirs.flatMap fun d =>
    match d with
    | .clockwise => clockwiseWave n
    | .counter => counterWave n

namespace AnonAsyncProtocol

variable {S M : Type*} (P : AnonAsyncProtocol S M)

/-- Construct a unidirectional clockwise asynchronous FIFO protocol where messages travel only
along `i → i + 1` (each reception from `i - 1` produces `nextState` and outgoing messages
`sendSucc`). -/
@[expose] def unidir (init : S) (initMsgs : List M) (nextState : S → M → S)
    (sendSucc : S → M → List M) (isLeader : S → Bool) : AnonAsyncProtocol S M where
  init := init
  initToPred := []
  initToSucc := initMsgs
  recvFromPred s m := ⟨nextState s m, [], sendSucc s m⟩
  recvFromSucc s _ := ⟨s, [], []⟩
  isLeader := isLeader

/-- Initial uniform configuration of `P` on `Fin n`. -/
@[expose] def initConfig (n : ℕ) : AnonAsyncConfig n S M where
  node _ := P.init
  chanSucc _ := P.initToSucc
  chanPred _ := P.initToPred

/-- Deterministic single-event FIFO transition (no-op if the addressed incoming queue is empty). -/
@[expose] def step {n : ℕ} [NeZero n] (e : AnonEvent n) (cfg : AnonAsyncConfig n S M) :
    AnonAsyncConfig n S M :=
  match e.dir with
  | .clockwise =>
    match cfg.chanSucc (e.target - 1) with
    | [] => cfg
    | m :: rest =>
      let out := P.recvFromPred (cfg.node e.target) m
      let succ₁ := Function.update cfg.chanSucc (e.target - 1) rest
      { node := Function.update cfg.node e.target out.nextState
        chanSucc := Function.update succ₁ e.target (succ₁ e.target ++ out.toSucc)
        chanPred := Function.update cfg.chanPred e.target (cfg.chanPred e.target ++ out.toPred) }
  | .counter =>
    match cfg.chanPred (e.target + 1) with
    | [] => cfg
    | m :: rest =>
      let out := P.recvFromSucc (cfg.node e.target) m
      let pred₁ := Function.update cfg.chanPred (e.target + 1) rest
      { node := Function.update cfg.node e.target out.nextState
        chanSucc := Function.update cfg.chanSucc e.target (cfg.chanSucc e.target ++ out.toSucc)
        chanPred := Function.update pred₁ e.target (pred₁ e.target ++ out.toPred) }

/-- Execute a finite asynchronous schedule `sched` starting from `cfg`. -/
@[expose] def exec {n : ℕ} [NeZero n] (cfg : AnonAsyncConfig n S M) (sched : List (AnonEvent n)) :
    AnonAsyncConfig n S M :=
  sched.foldl (fun c e => P.step e c) cfg

private theorem exec_cons {n : ℕ} [NeZero n] (cfg : AnonAsyncConfig n S M) (e : AnonEvent n)
    (es : List (AnonEvent n)) :
    P.exec cfg (e :: es) = P.exec (P.step e cfg) es := rfl

/-- Executing any delivery event `e' ≠ e` preserves enabledness of `e`, because `step` pops only
from `e'`'s incoming queue and only appends to other queues. -/
theorem enabled_step_of_ne {n : ℕ} [NeZero n] {cfg : AnonAsyncConfig n S M}
    {e e' : AnonEvent n} (hne : e' ≠ e) (hen : cfg.Enabled e) :
    (P.step e' cfg).Enabled e := by
  rcases e with ⟨dir, t⟩
  rcases e' with ⟨dir', t'⟩
  cases dir' with
  | clockwise =>
    dsimp only [step]
    cases hq : cfg.chanSucc (t' - 1) with
    | nil => exact hen
    | cons m rest =>
      cases dir with
      | clockwise =>
        have ht : t' ≠ t := fun h => hne (by subst h; rfl)
        have hsub : t - 1 ≠ t' - 1 := fun h => ht (sub_left_inj.mp h).symm
        simp only [AnonAsyncConfig.Enabled, Function.update_apply, hsub, ↓reduceIte] at hen ⊢
        split_ifs with h1 h2
        · exact absurd (h1.trans h2) hsub
        · exact fun h => hen (h1 ▸ (List.append_eq_nil_iff.mp h).1)
        · exact hen
      | counter =>
        simp only [AnonAsyncConfig.Enabled, Function.update_apply] at hen ⊢
        split_ifs with h1
        · exact fun h => hen (h1 ▸ (List.append_eq_nil_iff.mp h).1)
        · exact hen
  | counter =>
    dsimp only [step]
    cases hq : cfg.chanPred (t' + 1) with
    | nil => exact hen
    | cons m rest =>
      cases dir with
      | clockwise =>
        simp only [AnonAsyncConfig.Enabled, Function.update_apply] at hen ⊢
        split_ifs with h1
        · exact fun h => hen (h1 ▸ (List.append_eq_nil_iff.mp h).1)
        · exact hen
      | counter =>
        have ht : t' ≠ t := fun h => hne (by subst h; rfl)
        have hadd : t + 1 ≠ t' + 1 := fun h => ht (add_right_cancel h).symm
        simp only [AnonAsyncConfig.Enabled, Function.update_apply, hadd, ↓reduceIte] at hen ⊢
        split_ifs with h1 h2
        · exact absurd (h1.trans h2) hadd
        · exact fun h => hen (h1 ▸ (List.append_eq_nil_iff.mp h).1)
        · exact hen

/-- Labelled transition system of enabled single-message FIFO deliveries on `Fin n`. -/
@[expose] def lts (n : ℕ) [NeZero n] : LTS (AnonAsyncConfig n S M) (AnonEvent n) where
  Tr cfg e cfg' := cfg.Enabled e ∧ cfg' = P.step e cfg

/-- Set of nodes declaring `isLeader = true` in configuration `cfg`. -/
@[expose] def configLeaders {n : ℕ} (cfg : AnonAsyncConfig n S M) : Finset (Fin n) :=
  Finset.univ.filter fun i => P.isLeader (cfg.node i) = true

private theorem update_shift {n : ℕ} {α : Type*} (f : Fin n → α) (a k : Fin n) (v : α)
    (i : Fin n) :
    Function.update (fun j => f (j + k)) a v i = Function.update f (a + k) v (i + k) := by
  simp only [Function.update_apply, add_right_cancel_iff]

private theorem step_shift_eq {n : ℕ} [NeZero n] (e : AnonEvent n) (k : Fin n)
    (cfg : AnonAsyncConfig n S M) :
    P.step e (cfg.shift k) = (P.step (e.shift k) cfg).shift k := by
  obtain ⟨dir, t⟩ := e
  cases dir
  · simp only [step, AnonEvent.shift, AnonAsyncConfig.shift]
    have hpred : t - 1 + k = t + k - 1 := (add_sub_right_comm t k 1).symm
    rw [hpred]
    cases hq : cfg.chanSucc (t + k - 1) with
    | nil => rfl
    | cons m rest =>
      refine AnonAsyncConfig.ext (funext (update_shift cfg.node t k _)) (funext fun i => ?_)
        (funext (update_shift cfg.chanPred t k _))
      dsimp only [AnonAsyncConfig.shift]
      have h1 : Function.update (fun j => cfg.chanSucc (j + k)) (t - 1) rest =
          fun j => Function.update cfg.chanSucc (t + k - 1) rest (j + k) :=
        funext fun j => hpred ▸ update_shift cfg.chanSucc (t - 1) k rest j
      rw [h1]
      exact update_shift (Function.update cfg.chanSucc (t + k - 1) rest) t k _ i
  · simp only [step, AnonEvent.shift, AnonAsyncConfig.shift]
    have hsucc : t + 1 + k = t + k + 1 := (add_right_comm t k 1).symm
    rw [hsucc]
    cases hq : cfg.chanPred (t + k + 1) with
    | nil => rfl
    | cons m rest =>
      refine AnonAsyncConfig.ext (funext (update_shift cfg.node t k _))
        (funext (update_shift cfg.chanSucc t k _)) (funext fun i => ?_)
      dsimp only [AnonAsyncConfig.shift]
      have h1 : Function.update (fun j => cfg.chanPred (j + k)) (t + 1) rest =
          fun j => Function.update cfg.chanPred (t + k + 1) rest (j + k) :=
        funext fun j => hsucc ▸ update_shift cfg.chanPred (t + 1) k rest j
      rw [h1]
      exact update_shift (Function.update cfg.chanPred (t + k + 1) rest) t k _ i

/-- Shifting node indices by `+ k` commutes with any finite asynchronous FIFO schedule on
`Fin n`. -/
theorem exec_shift_eq {n : ℕ} [NeZero n] (cfg : AnonAsyncConfig n S M) (k : Fin n)
    (sched : List (AnonEvent n)) :
    P.exec (cfg.shift k) sched = (P.exec cfg (sched.map (AnonEvent.shift k))).shift k := by
  induction sched generalizing cfg with
  | nil => rfl
  | cons e es ih =>
    simp only [exec_cons, List.map_cons]
    rw [P.step_shift_eq e k cfg, ih]

/-- Unified partial state invariant after firing clockwise deliveries `0, 1, …, k - 1` on `Fin n`
(for any `n ≥ 1` and `0 ≤ k ≤ n`) starting from a uniform configuration with clockwise queue
`m :: ms`: edge `i → i + 1` has had its head `m` popped iff `(i + 1).val < k`, and has had
`newSucc` appended iff `i.val < k`. -/
private def ClockWaveInv {n : ℕ} [NeZero n] (s s' : S) (m : M) (ms newSucc cp newPred : List M)
    (k : ℕ) (cfg : AnonAsyncConfig n S M) : Prop :=
  (∀ i : Fin n, cfg.node i = if i.val < k then s' else s) ∧
  (∀ i : Fin n, cfg.chanPred i = if i.val < k then cp ++ newPred else cp) ∧
  (∀ i : Fin n, cfg.chanSucc i =
    (if (i + 1).val < k then ms else m :: ms) ++ if i.val < k then newSucc else [])

private theorem step_clockwise_of_cons {n : ℕ} [NeZero n] {c : AnonAsyncConfig n S M}
    {t : Fin n} {m : M} {rest : List M} (hq : c.chanSucc (t - 1) = m :: rest) :
    let out := P.recvFromPred (c.node t) m
    (∀ i, (P.step ⟨.clockwise, t⟩ c).node i = if i = t then out.nextState else c.node i) ∧
    (∀ i, (P.step ⟨.clockwise, t⟩ c).chanPred i =
      if i = t then c.chanPred t ++ out.toPred else c.chanPred i) ∧
    (∀ i, (P.step ⟨.clockwise, t⟩ c).chanSucc i =
      (if i = t - 1 then rest else c.chanSucc i) ++ (if i = t then out.toSucc else [])) := by
  refine ⟨fun i => by simp only [step, hq, Function.update_apply],
    fun i => by simp only [step, hq, Function.update_apply], fun i => ?_⟩
  rcases eq_or_ne i t with rfl | hit
  · simp only [step, hq, Function.update_apply, ↓reduceIte]
  · simp only [step, hq, Function.update_apply, hit, ↓reduceIte, List.append_nil]

private theorem clockwiseWave_prefix_inv {n : ℕ} [NeZero n] {cfg : AnonAsyncConfig n S M}
    {s : S} {m : M} {ms cp : List M} (huni : cfg.IsUniform s (m :: ms) cp) :
    let out := P.recvFromPred s m
    ∀ k ≤ n, (P.lts n).MTr cfg ((clockwiseWave n).take k)
        (P.exec cfg ((clockwiseWave n).take k)) ∧
      ClockWaveInv s out.nextState m ms out.toSucc cp out.toPred k
        (P.exec cfg ((clockwiseWave n).take k)) := by
  intro out k hk
  have htake_map (j : ℕ) : (clockwiseWave n).take j =
      ((List.finRange n).take j).map (AnonEvent.mk .clockwise) := by
    simp [clockwiseWave, List.map_take]
  induction k with
  | zero =>
    refine ⟨LTS.MTr.refl, fun i => by simp [exec, huni.1 i],
      fun i => by simp [exec, huni.2.2 i], fun i => by simp [exec, huni.2.1 i]⟩
  | succ k ih =>
    obtain ⟨hmtr, hInode, hIpred, hIsucc⟩ := ih (Nat.le_of_succ_le hk)
    let t : Fin n := ⟨k, hk⟩
    have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [t] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using Nat.lt_of_succ_le hk)]
      simp [t]
    have hpref_succ : (clockwiseWave n).take (k + 1) =
        (clockwiseWave n).take k ++ [⟨.clockwise, t⟩] := by
      rw [htake_map, htake_map, htake, List.map_append, List.map_cons, List.map_nil]
    have hexec_succ :
        P.exec cfg ((clockwiseWave n).take (k + 1)) =
          P.step ⟨.clockwise, t⟩ (P.exec cfg ((clockwiseWave n).take k)) := by
      simp [hpref_succ, exec]
    have hc_node : (P.exec cfg ((clockwiseWave n).take k)).node t = s := by simpa [t] using hInode t
    have hc_pred : (P.exec cfg ((clockwiseWave n).take k)).chanPred t = cp := by
      simpa [t] using hIpred t
    have hc_succ : (P.exec cfg ((clockwiseWave n).take k)).chanSucc (t - 1) =
        m :: (ms ++ if (t - 1).val < k then out.toSucc else []) := by
      simpa [sub_add_cancel, t] using hIsucc (t - 1)
    have hen : (P.exec cfg ((clockwiseWave n).take k)).Enabled ⟨.clockwise, t⟩ := by
      simp [AnonAsyncConfig.Enabled, hc_succ]
    obtain ⟨hsn, hsp, hss⟩ := P.step_clockwise_of_cons hc_succ
    refine ⟨hexec_succ ▸ hpref_succ ▸ hmtr.stepR (P.lts n) ⟨hen, rfl⟩,
      fun i => ?_, fun i => ?_, fun i => ?_⟩
    · simp only [hexec_succ, hsn i, hc_node, hInode i, Fin.ext_iff, t]
      split_ifs <;> first | rfl | omega
    · simp only [hexec_succ, hsp i, hc_node, hc_pred, hIpred i, Fin.ext_iff, t]
      split_ifs <;> first | rfl | omega
    · rw [hexec_succ, hss i, hc_node, hIsucc i]
      have hpop : (if i = t - 1 then ms ++ if (t - 1).val < k then out.toSucc else []
          else (if (i + 1).val < k then ms else m :: ms) ++
            if i.val < k then out.toSucc else []) =
          (if (i + 1).val < k + 1 then ms else m :: ms) ++
            if i.val < k then out.toSucc else [] := by
        rcases eq_or_ne i (t - 1) with rfl | hne
        · simp only [↓reduceIte, sub_add_cancel, t, Nat.lt_add_one]
        · have hne' : (i + 1).val ≠ k := fun h => hne (eq_sub_of_add_eq (Fin.ext h))
          simp only [hne, ↓reduceIte, Nat.lt_succ_iff_lt_or_eq, hne', or_false]
      rw [hpop, List.append_assoc]
      congr 1
      by_cases hit : i = t
      · simp [hit, t, out]
      · have hne' : i.val ≠ k := fun h => hit (Fin.ext h)
        simp [hit, Nat.lt_succ_iff_lt_or_eq, hne']

/-- Executing `clockwiseWave n` from a uniform configuration with clockwise queue `m :: ms` is a
valid multi-step `LTS.MTr` trace that pops `m` from every clockwise queue and appends the handler
outputs uniformly. -/
theorem mtr_clockwiseWave_uniform {n : ℕ} [NeZero n] {cfg : AnonAsyncConfig n S M}
    {s : S} {m : M} {ms cp : List M} (huni : cfg.IsUniform s (m :: ms) cp) :
    (P.lts n).MTr cfg (clockwiseWave n) (P.exec cfg (clockwiseWave n)) ∧
      (P.exec cfg (clockwiseWave n)).IsUniform
        (P.recvFromPred s m).nextState
        (ms ++ (P.recvFromPred s m).toSucc)
        (cp ++ (P.recvFromPred s m).toPred) := by
  have hwave : (clockwiseWave n).take n = clockwiseWave n :=
    List.take_of_length_le (by simp [clockwiseWave])
  obtain ⟨hmtr, hInode, hIpred, hIsucc⟩ := P.clockwiseWave_prefix_inv huni n le_rfl
  rw [hwave] at hmtr hInode hIpred hIsucc
  exact ⟨hmtr, fun i => by simpa [i.isLt] using hInode i,
    fun i => by simpa [(i + 1).isLt, i.isLt] using hIsucc i,
    fun i => by simpa [i.isLt] using hIpred i⟩

/-- Dual protocol flipping `clockwise` and `counter`, used to transfer `mtr_clockwiseWave_uniform`
to `counterWave` by ring reversal `i ↦ -i` without duplicating the wave proof. -/
private def dual (P : AnonAsyncProtocol S M) : AnonAsyncProtocol S M where
  init := P.init
  initToPred := P.initToSucc
  initToSucc := P.initToPred
  recvFromPred s m :=
    let out := P.recvFromSucc s m
    ⟨out.nextState, out.toSucc, out.toPred⟩
  recvFromSucc s m :=
    let out := P.recvFromPred s m
    ⟨out.nextState, out.toSucc, out.toPred⟩
  isLeader := P.isLeader

private def reflectConfig {n : ℕ} (cfg : AnonAsyncConfig n S M) :
    AnonAsyncConfig n S M where
  node i := cfg.node (-i)
  chanSucc i := cfg.chanPred (-i)
  chanPred i := cfg.chanSucc (-i)

private theorem reflectConfig_involutive {n : ℕ} (cfg : AnonAsyncConfig n S M) :
    reflectConfig (reflectConfig cfg) = cfg := by
  simp only [reflectConfig, neg_neg]

private theorem update_neg {n : ℕ} {α : Type*} (f : Fin n → α) (a : Fin n) (v : α)
    (i : Fin n) :
    Function.update (fun j => f (-j)) a v (-i) = Function.update f (-a) v i := by
  simp only [Function.update_apply, neg_eq_iff_eq_neg, neg_neg]

private theorem step_counter_eq_dual {n : ℕ} [NeZero n] (t : Fin n)
    (cfg : AnonAsyncConfig n S M) :
    P.step ⟨.counter, t⟩ cfg =
      reflectConfig (P.dual.step ⟨.clockwise, -t⟩ (reflectConfig cfg)) := by
  have hsub : -t - 1 = -(t + 1) := (sub_eq_add_neg (-t) 1).trans (neg_add t 1).symm
  simp only [step, dual, reflectConfig, hsub, neg_neg]
  cases hq : cfg.chanPred (t + 1) with
  | nil => exact (reflectConfig_involutive cfg).symm
  | cons m rest =>
    dsimp only [reflectConfig]
    refine AnonAsyncConfig.ext (funext fun i => ?_) (funext fun i => ?_) (funext fun i => ?_)
    · simpa only [neg_neg] using (update_neg cfg.node (-t) _ i).symm
    · simpa only [neg_neg] using (update_neg cfg.chanSucc (-t) _ i).symm
    · have h1 : Function.update (fun j => cfg.chanPred (-j)) (-(t + 1)) rest =
          fun j => Function.update cfg.chanPred (t + 1) rest (-j) :=
        funext fun j => by simpa only [neg_neg] using update_neg cfg.chanPred (-(t + 1)) rest (-j)
      rw [h1]
      simpa only [neg_neg] using
        (update_neg (Function.update cfg.chanPred (t + 1) rest) (-t) _ i).symm

private theorem enabled_counter_iff_dual {n : ℕ} [NeZero n] (t : Fin n)
    (cfg : AnonAsyncConfig n S M) :
    cfg.Enabled ⟨.counter, t⟩ ↔ (reflectConfig cfg).Enabled ⟨.clockwise, -t⟩ := by
  have hsub : -t - 1 = -(t + 1) := (sub_eq_add_neg (-t) 1).trans (neg_add t 1).symm
  simp only [AnonAsyncConfig.Enabled, reflectConfig, hsub, neg_neg]

private theorem mtr_reflect_counter {n : ℕ} [NeZero n] {xs : List (Fin n)}
    {c₁ c₂ : AnonAsyncConfig n S M}
    (hmtr : (P.dual.lts n).MTr c₁ (xs.map (AnonEvent.mk .clockwise)) c₂) :
    (P.lts n).MTr (reflectConfig c₁) (xs.map fun i => ⟨.counter, -i⟩) (reflectConfig c₂) := by
  induction xs generalizing c₁ with
  | nil => exact match hmtr with | .refl => .refl
  | cons i is ih =>
    simp only [List.map_cons] at hmtr ⊢
    rcases LTS.MTr.cons_iff.mp hmtr with ⟨cmid, ⟨hen, rfl⟩, hrest⟩
    refine LTS.MTr.stepL ⟨?_, ?_⟩ (ih hrest)
    · rw [enabled_counter_iff_dual (-i) (reflectConfig c₁), neg_neg, reflectConfig_involutive]
      exact hen
    · rw [P.step_counter_eq_dual (-i) (reflectConfig c₁), neg_neg, reflectConfig_involutive]

private theorem eq_exec_of_mtr {n : ℕ} [NeZero n] {c₁ c₂ : AnonAsyncConfig n S M}
    {sched : List (AnonEvent n)} (hmtr : (P.lts n).MTr c₁ sched c₂) :
    c₂ = P.exec c₁ sched := by
  induction hmtr with
  | refl => rfl
  | stepL htr _ ih => exact ih.trans (by rw [exec_cons, htr.2])

/-- Executing `counterWave n` from a uniform configuration with counter-clockwise queue `m :: mp`
is a valid multi-step `LTS.MTr` trace that pops `m` from every counter-clockwise queue and appends
the handler outputs uniformly. -/
theorem mtr_counterWave_uniform {n : ℕ} [NeZero n] {cfg : AnonAsyncConfig n S M}
    {s : S} {m : M} {cs mp : List M} (huni : cfg.IsUniform s cs (m :: mp)) :
    (P.lts n).MTr cfg (counterWave n) (P.exec cfg (counterWave n)) ∧
      (P.exec cfg (counterWave n)).IsUniform
        (P.recvFromSucc s m).nextState
        (cs ++ (P.recvFromSucc s m).toSucc)
        (mp ++ (P.recvFromSucc s m).toPred) := by
  have hrefl : (reflectConfig cfg).IsUniform s (m :: mp) cs :=
    ⟨fun i => huni.1 (-i), fun i => huni.2.2 (-i), fun i => huni.2.1 (-i)⟩
  obtain ⟨hmtr_d, huni_d⟩ := P.dual.mtr_clockwiseWave_uniform hrefl
  have hmtr : (P.lts n).MTr cfg (counterWave n)
      (reflectConfig (P.dual.exec (reflectConfig cfg) (clockwiseWave n))) := by
    simpa only [counterWave, reflectConfig_involutive] using P.mtr_reflect_counter hmtr_d
  have hexec := P.eq_exec_of_mtr hmtr
  refine ⟨hexec ▸ hmtr, hexec ▸ ?_⟩
  exact ⟨fun i => huni_d.1 (-i), fun i => huni_d.2.2 (-i), fun i => huni_d.2.1 (-i)⟩

end AnonAsyncProtocol

end Cslib.Distributed.RingElection
