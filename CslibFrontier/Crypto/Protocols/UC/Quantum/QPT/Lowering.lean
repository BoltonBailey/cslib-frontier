/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.WirePos
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Program
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Lowering typed quantum programs to device words

A typed quantum program `ProbOracleComp (QPorts V LI I) α` acts on a register whose wires are named
by `V`, by device operations `QOp V` and by calls of a quantum port that lend wires. cslib's native
quantum device (`Cslib.Quantum.DeviceRequest`, `Cslib.Quantum.deviceWordHandler`) is a word oracle
with three channels (gate, query, measure): gate payloads are `encPhaseGateCode`, wire indices are
unary, and a measurement reads one wire. `qLowerWith` is the parallel of
`ProbOracleComp.lowerWith`: it places the register at the word positions `pos : WirePos V` and
lowers the program by `ProbOracleComp.simulate`, one typed call at a time.

## Modelling decisions

* **Partial lowering.** A unitary of a typed program is an arbitrary `Gate k`. It is lowered to one
  gate request when some elementary gate code denotes it at the positions of its wires
  (`CodeDenotes`), and to no request otherwise. To preserve semantics, the caller must
  establish `IsElementaryReq` for each request so that no unitary is skipped. Any elementary gate
  is denoted at every list of distinct positions (`Elementary.exists_codeDenotes`).
* **Gate codes.** The code of a unitary at given positions is explicit in the positions: one
  reference code per gate, chosen once at the positions `0, …, k - 1` (`refGateCode`), with its
  wires moved to the positions (`gateCodeAt`, by `PhaseGateCode.relabel`). The choice depends only
  on the gate.
* **Measurements.** A `k`-wire measurement is lowered to `k` single-wire measure requests, in the
  order of its wires (`measureBits`).
* **Port calls.** A port call sends the classical query word and the list of the lent wires'
  positions, each in unary, in the lending order `lend i : LI i ≃ Fin (lendCard i)`. Its reply is
  truncated to `limit` bits and decoded, as in `WordInterface.lowerQuery`.

## Main definitions

* `Elementary`, `CodeDenotes`: elementary gates, and a code denoting a gate at given positions.
* `refGateCode`, `gateCodeAt`: the code of a gate, at reference and at given positions.
* `measureBits`, `lowerOp`: one device operation as device words.
* `encPortCall`, `qLowerQuery`, `qLowerWith`: the lowered port-call encoding and lowering of a
  typed quantum program.
* `IsElementaryReq`: the side condition of the semantic bridge.

## Main results

* `qLowerWith_pure`, `qLowerWith_sample`, `qLowerWith_bind`, `qLowerWith_option_elim`,
  `qLowerWith_ite`, `support_qLowerWith_subset`: as `ProbOracleComp.lowerWith_*`.
* `qLowerWith_map_query_inr`, `qLowerWith_run_lift_map_query_inr`: lower a mapped typed port
  call (directly or lifted into `StateT`) to a single truncated channel query mapped through
  the reply transform.
* `Elementary.exists_codeDenotes`, `CodeDenotes.exists_toPlacedGate?`: elementary gates at any
  distinct positions, decoded on any register containing them.
* `codeDenotes_gateCodeAt`, `lowerOp_unitary`: an elementary unitary is lowered to the gate request
  of `gateCodeAt` at its wires' positions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-! ### Elementary gates and their codes -/

/-- **Elementary gates**: the gates denoted by cslib's well-formed gate codes with phase gates
(`PhaseGateCode`): Hadamard, NOT, CNOT, Toffoli, the phase gate `S`, its controlled form, and
their inverses. -/
@[expose]
def Elementary {k : ℕ} (U : Gate k) : Prop :=
  ∃ (N : ℕ) (c : PhaseGateCode) (g : PlacedGate N),
    PhaseGateCode.toPlacedGate? N c = some g ∧ (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨k, U⟩

/-- The gate code `c` denotes the gate `U` on the wires at the positions `wires`, in order. -/
@[expose]
def CodeDenotes {k : ℕ} (c : PhaseGateCode) (wires : Fin k → ℕ) (U : Gate k) : Prop :=
  ∃ (N : ℕ) (g : PlacedGate N), PhaseGateCode.toPlacedGate? N c = some g ∧
    (⟨g.arity, (g.gate, fun i => (g.wires i : ℕ))⟩ : Σ a, Gate a × (Fin a → ℕ)) =
      ⟨k, (U, wires)⟩

/-- **A code decodes on every register containing its positions**, to the gate it denotes. -/
theorem CodeDenotes.exists_toPlacedGate? {k m : ℕ} {c : PhaseGateCode} {wires : Fin k → ℕ}
    {U : Gate k} (h : CodeDenotes c wires U) (hm : ∀ i, wires i < m) :
    ∃ g : PlacedGate m, PhaseGateCode.toPlacedGate? m c = some g ∧
      (⟨g.arity, (g.gate, fun i => (g.wires i : ℕ))⟩ : Σ a, Gate a × (Fin a → ℕ)) =
        ⟨k, (U, wires)⟩ := by
  obtain ⟨N, g, hg, he⟩ := h
  obtain ⟨a, G, W⟩ := g
  obtain ⟨rfl, hGW⟩ := Sigma.mk.inj_iff.mp he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hGW)
  let w : Fin a ↪ Fin m :=
    ⟨fun i => ⟨W i, hm i⟩,
      fun _ _ h => W.injective (Fin.ext (congrArg (@Fin.val m) h))⟩
  have h := PhaseGateCode.toPlacedGate?_relabel_of_eq_some hg id w (fun _ => rfl)
  rw [PhaseGateCode.relabel_id] at h
  exact ⟨_, h, rfl⟩

/-- Relabel just the wires of a decoded gate to any distinct positions. -/
private theorem codeDenotes_relabel {k m : ℕ} {U : Gate k} {c : PhaseGateCode}
    {W : Fin k ↪ Fin m} (hg : PhaseGateCode.toPlacedGate? m c = some ⟨k, U, W⟩)
    (φ : ℕ → ℕ) (p : Fin k ↪ ℕ) (hp : ∀ i, φ (W i) = p i) :
    CodeDenotes (c.relabel φ) p U := by
  let w : Fin k ↪ Fin ((Finset.univ.sup fun i => p i) + 1) :=
    ⟨fun i => ⟨p i, Nat.lt_succ_of_le (Finset.le_sup (f := fun i => p i) (Finset.mem_univ i))⟩,
      fun _ _ h => p.injective (congrArg Fin.val h)⟩
  exact ⟨_, _, PhaseGateCode.toPlacedGate?_relabel_of_eq_some hg φ w hp, rfl⟩

/-- **An elementary gate is denoted at every list of distinct positions.** -/
theorem Elementary.exists_codeDenotes {k : ℕ} {U : Gate k} (hU : Elementary U)
    (p : Fin k ↪ ℕ) : ∃ c, CodeDenotes c p U := by
  classical
  obtain ⟨N, c, g, hg, he⟩ := hU
  obtain ⟨a, G, W⟩ := g
  obtain ⟨rfl, hG⟩ := Sigma.mk.inj_iff.mp he
  obtain rfl := eq_of_heq hG
  let embed : Fin a → ℕ := fun i => W i
  have hinj : Function.Injective embed := fun _ _ h => W.injective (Fin.ext h)
  let φ := Function.extend embed p (fun _ => 0)
  exact ⟨_, codeDenotes_relabel hg φ p (fun i => hinj.extend_apply _ _ i)⟩

/-- **A gate denoted by some code is elementary.** -/
theorem CodeDenotes.elementary {k : ℕ} {c : PhaseGateCode} {wires : Fin k → ℕ} {U : Gate k}
    (h : CodeDenotes c wires U) : Elementary U := by
  obtain ⟨N, g, hg, he⟩ := h
  exact ⟨N, c, g, hg,
    congrArg (fun x : Σ a, Gate a × (Fin a → ℕ) => (⟨x.1, x.2.1⟩ : Σ k, Gate k)) he⟩

/-- The reference code of a gate: a code denoting it at the positions `0, …, k - 1`, chosen once
per gate, when one exists. -/
noncomputable def refGateCode {k : ℕ} (U : Gate k) : PhaseGateCode :=
  open Classical in
  if h : ∃ c : PhaseGateCode, CodeDenotes c (fun i => (i : ℕ)) U then Classical.choose h
  else ⟨false, false, 0, []⟩

/-- The reference code of an elementary gate denotes it at the positions `0, …, k - 1`. -/
theorem codeDenotes_refGateCode {k : ℕ} {U : Gate k} (hU : Elementary U) :
    CodeDenotes (refGateCode U) (fun i => (i : ℕ)) U := by
  classical
  have h : ∃ c : PhaseGateCode, CodeDenotes c (fun i => (i : ℕ)) U :=
    hU.exists_codeDenotes Fin.valEmbedding
  unfold refGateCode
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- The gate code of `U` at the positions `p`: the reference code of `U` with its wire `i` moved to
`p i` by `PhaseGateCode.relabel`. Labels outside `Fin k` go to `0` and do not occur. -/
@[expose]
noncomputable def gateCodeAt {k : ℕ} (U : Gate k) (p : Fin k → ℕ) : PhaseGateCode :=
  (refGateCode U).relabel (fun n => if h : n < k then p ⟨n, h⟩ else 0)

/-- **The code of an elementary gate at distinct positions denotes it there.** -/
theorem codeDenotes_gateCodeAt {k : ℕ} {U : Gate k} (hU : Elementary U) (p : Fin k ↪ ℕ) :
    CodeDenotes (gateCodeAt U p) p U := by
  obtain ⟨N, g, hg, he⟩ := codeDenotes_refGateCode hU
  obtain ⟨a, G, W⟩ := g
  obtain ⟨rfl, hGW⟩ := Sigma.mk.inj_iff.mp he
  obtain ⟨rfl, hW⟩ := Prod.mk.inj (eq_of_heq hGW)
  let φ : ℕ → ℕ := fun n => if h : n < a then p ⟨n, h⟩ else 0
  apply codeDenotes_relabel hg φ p
  intro i
  have hi : (W i : ℕ) = i := congrFun hW i
  simp only [φ, hi, i.isLt, dite_true]

/-! ### One device operation as device words -/

/-- Measure the wires at the positions `p 0, …, p (k - 1)`, one single-wire request each, in
order. -/
@[expose]
def measureBits {Ch : Type} : (k : ℕ) → (Fin k → ℕ) →
    FunctionOracleComp (DeviceOperation ⊕ Ch) (Fin k → Bool)
  | 0, _ => pure Fin.elim0
  | k + 1, p => do
    let b ← DeviceProgram.requestBit (Operation := Ch) (.inl .measure) (encUnary (p 0))
    let rest ← measureBits k (fun i => p i.succ)
    pure (Fin.cons b rest : Fin (k + 1) → Bool)

/-- The gate code of a unitary at the positions of its wires: `gateCodeAt`. -/
@[expose]
noncomputable def lowerCode {V : Type} (pos : WirePos V) {k : ℕ} (w : Fin k ↪ V) (U : Gate k) :
    PhaseGateCode :=
  gateCodeAt U (fun i => pos (w i))

/-- The code denotes the gate, when some code does. -/
theorem codeDenotes_lowerCode {V : Type} (pos : WirePos V) {k : ℕ} (w : Fin k ↪ V) {U : Gate k}
    (h : ∃ c : PhaseGateCode, CodeDenotes c (fun i => pos (w i)) U) :
    CodeDenotes (lowerCode pos w U) (fun i => pos (w i)) U := by
  obtain ⟨c, hc⟩ := h
  exact codeDenotes_gateCodeAt hc.elementary (w.trans pos)

/-- One device operation of the register placed at `pos`, as device words: a unitary is one gate
request when a code denotes it at its wires' positions (and no request otherwise); a `k`-wire
measurement is `k` single-wire measure requests, in order. -/
@[expose]
noncomputable def lowerOp {V Ch : Type} (pos : WirePos V) :
    (op : QOp V) → FunctionOracleComp (DeviceOperation ⊕ Ch) (QDevice V op)
  | ⟨_, w, .unitary U⟩ =>
      open Classical in
      if ∃ c : PhaseGateCode, CodeDenotes c (fun i => pos (w i)) U then
        DeviceProgram.gate (Operation := Ch) (lowerCode pos w U)
      else pure ()
  | ⟨k, w, .measure⟩ => measureBits k (fun i => pos (w i))

/-- **An elementary unitary is lowered to one gate request**, carrying `gateCodeAt` at the positions
of its wires. -/
theorem lowerOp_unitary {V Ch : Type} (pos : WirePos V) {k : ℕ} (w : Fin k ↪ V) {U : Gate k}
    (hU : Elementary U) :
    lowerOp (Ch := Ch) pos ⟨k, w, .unitary U⟩ =
      DeviceProgram.gate (Operation := Ch) (gateCodeAt U (fun i => pos (w i))) := by
  have hex : ∃ c : PhaseGateCode, CodeDenotes c (fun i => pos (w i)) U :=
    hU.exists_codeDenotes (w.trans pos)
  simp only [lowerOp, hex, ↓reduceIte, lowerCode]

/-! ### The lowering -/

/-- The positions of the wires lent by a call lending `e`, in the lending order `lend`. -/
@[expose]
def lentPositions {V L : Type} (pos : WirePos V) {n : ℕ} (lend : L ≃ Fin n) (e : L ↪ V) :
    List ℕ :=
  List.ofFn fun j : Fin n => pos (e (lend.symm j))

/-- The number of lent wire positions equals the lending cardinality. -/
@[simp, scoped grind =]
theorem length_lentPositions {V L : Type} (pos : WirePos V) {n : ℕ} (lend : L ≃ Fin n)
    (e : L ↪ V) : (lentPositions pos lend e).length = n :=
  List.length_ofFn

/-- Indexed lookup of a lent wire position within the lending cardinality. -/
@[scoped grind =]
theorem getD_lentPositions {V L : Type} (pos : WirePos V) {n : ℕ} (lend : L ≃ Fin n)
    (e : L ↪ V) {j : ℕ} (hj : j < n) :
    (lentPositions pos lend e).getD j 0 = pos (e (lend.symm ⟨j, hj⟩)) := by
  simp [lentPositions, List.getD_eq_getElem?_getD, hj]

/-- The lent wires of a frame, re-lent in the frame's own lending order, are at `0 … L - 1`. -/
@[qpt_simps]
theorem lentPositions_frame_inr {O Λ : Type} (own : WirePos O) {L : ℕ}
    (lend : Λ ≃ Fin L) :
    lentPositions (WirePos.frame own L lend) lend Function.Embedding.inr = List.range L := by
  apply List.ext_getElem <;> simp [lentPositions]

/-- Encoding of a lowered quantum port call: the classical request word paired with the list of
lent wire positions in unary. -/
abbrev encPortCall : (List Bool × List ℕ) ↪ List Bool :=
  encProd encBits (encList encUnary)

/-- Lower one typed call of a quantum program: a device operation by `lowerOp`; a port call by its
channel request, carrying the query word and the lent positions in unary, in the lending order,
with the reply truncated to `limit` bits and decoded. -/
@[expose]
noncomputable def qLowerQuery {ιI V : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ) :
    (q : QOp V ⊕ (Σ i : ιI, LI i ↪ V)) →
      FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (QPorts V LI I q)
  | .inl op => lowerOp pos op
  | .inr ⟨i, e⟩ => iI.decodeReply i <$> (List.take limit <$>
      ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ iI.Channel) × List Bool =>
        List Bool)
        (.inr (iI.channel i), encPortCall (iI.request i, lentPositions pos (lend i) e)))

/-- Library construction (no cited definition): lower a typed quantum program on the register
placed at `pos` to a word program over the device channels and `iI.Channel`, via
`ProbOracleComp.simulate (qLowerQuery iI lend pos limit)`, keeping private samples private and
truncating each port reply to `limit` bits before decoding. The parallel of
`ProbOracleComp.lowerWith`. -/
@[expose]
noncomputable def qLowerWith {ιI V α : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ)
    (program : ProbOracleComp (QPorts V LI I) α) :
    FunctionOracleComp (DeviceOperation ⊕ iI.Channel) α :=
  ProbOracleComp.simulate (qLowerQuery iI lend pos limit) program

section Simp

variable {ιI V : Type} {LI I : ιI → Type} (iI : WordInterface I) {lendCard : ιI → ℕ}
  (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ)

/-- Library infrastructure (no cited result): lowering preserves deterministic `pure` outputs. -/
@[simp] theorem qLowerWith_pure {α : Type} (a : α) :
    qLowerWith iI lend pos limit (pure a) = pure a := rfl

/-- Library infrastructure (no cited result): lowering preserves private coin draws. -/
@[simp] theorem qLowerWith_sample {α : Type} (p : ProbComp α) :
    qLowerWith iI lend pos limit (ProbOracleComp.sample p) = ProbOracleComp.sample p :=
  ProbOracleComp.simulate_sample _ _

/-- Library infrastructure (no cited result): lowering distributes across sequential
composition. -/
@[simp] theorem qLowerWith_bind {α β : Type} (program : ProbOracleComp (QPorts V LI I) α)
    (next : α → ProbOracleComp (QPorts V LI I) β) :
    qLowerWith iI lend pos limit (program >>= next) =
      (qLowerWith iI lend pos limit program >>= fun a => qLowerWith iI lend pos limit (next a)) :=
  ProbOracleComp.simulate_bind _ _ _

/-- Library infrastructure (no cited result): lowering distributes over `Option.elim`. -/
@[simp] theorem qLowerWith_option_elim {α β : Type} (o : Option α)
    (n : ProbOracleComp (QPorts V LI I) β) (s : α → ProbOracleComp (QPorts V LI I) β) :
    qLowerWith iI lend pos limit (o.elim n s) =
      o.elim (qLowerWith iI lend pos limit n) (fun a => qLowerWith iI lend pos limit (s a)) := by
  cases o <;> rfl

/-- Library infrastructure (no cited result): lowering distributes over `ite`. -/
@[simp] theorem qLowerWith_ite {α : Type} (p : Prop) [Decidable p]
    (a b : ProbOracleComp (QPorts V LI I) α) :
    qLowerWith iI lend pos limit (if p then a else b) =
      if p then qLowerWith iI lend pos limit a else qLowerWith iI lend pos limit b :=
  apply_ite _ _ _ _

/-- Library infrastructure (no cited result): lowering a typed quantum program to words does not
enlarge its set of possible results. -/
theorem support_qLowerWith_subset {α : Type} (prog : ProbOracleComp (QPorts V LI I) α) :
    OracleComp.support (qLowerWith iI lend pos limit prog) ⊆ OracleComp.support prog :=
  ProbOracleComp.support_simulate_subset _ prog

end Simp

/-- Lowering a single typed device operation yields `lowerOp`. -/
@[qpt_simps]
theorem qLowerWith_query_inl {ιI V : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ)
    (op : QOp V) :
    qLowerWith (α := QDevice V op) iI lend pos limit
        (ProbOracleComp.query (spec := QPorts V LI I) (.inl op)) =
      lowerOp pos op :=
  ProbOracleComp.simulate_query _ _

/-- Lowering a single typed port call queries the channel with the encoded request and lent wire
positions, truncating and decoding the reply. -/
@[qpt_simps]
theorem qLowerWith_query_inr {ιI V : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ)
    (i : ιI) (e : LI i ↪ V) :
    qLowerWith (α := I i) iI lend pos limit
        (ProbOracleComp.query (spec := QPorts V LI I) (.inr ⟨i, e⟩)) =
      iI.decodeReply i <$> (List.take limit <$>
        ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ iI.Channel) × List Bool =>
          List Bool)
          (.inr (iI.channel i), encPortCall (iI.request i, lentPositions pos (lend i) e))) :=
  ProbOracleComp.simulate_query _ _

-- In a four-wire register, lend wire 3 before wire 1. The port sees [3, 1] even though the
-- device addresses increase in the opposite order. The reply still goes through the bit limit.
private example (ports : WordInterface (fun _ : Unit => Bool)) :
    qLowerWith (LI := fun _ => Fin 2) (lendCard := fun _ => 2) ports
      (fun _ => Equiv.refl _) (Fin.valEmbedding : Fin 4 ↪ ℕ) 1
      (ProbOracleComp.query (spec := QPorts (Fin 4) (fun _ => Fin 2) (fun _ : Unit => Bool))
        (.inr ⟨(), wire2 3 1 (by decide)⟩)) =
      ports.decodeReply () <$> (List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ ports.Channel) × List Bool =>
          List Bool)
          (.inr (ports.channel ()),
            encProd encBits (encList encUnary) (ports.request (), [3, 1]))) := by
  rw [qLowerWith_query_inr]
  rfl

/-- Lowering commutes with `Functor.map`. -/
@[qpt_simps]
theorem qLowerWith_map {ιJ V α β : Type} {LJ J : ιJ → Type} (iJ : WordInterface J)
    {lendCard : ιJ → ℕ} (lend : ∀ j, LJ j ≃ Fin (lendCard j)) (pos : WirePos V) (limit : ℕ)
    (f : α → β) (program : ProbOracleComp (QPorts V LJ J) α) :
    qLowerWith iJ lend pos limit (f <$> program) = f <$> qLowerWith iJ lend pos limit program :=
  ProbOracleComp.simulate_map _ _ _

/-- Lowering a mapped typed port call queries the channel with the encoded request and lent wire
positions, truncating, decoding, and mapping the reply. -/
theorem qLowerWith_map_query_inr {ιI V β : Type} {LI I : ιI → Type}
    (iI : WordInterface I) {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i))
    (pos : WirePos V) (limit : ℕ) (i : ιI) (e : LI i ↪ V) (f : I i → β) :
    qLowerWith iI lend pos limit
        (f <$> ProbOracleComp.query (spec := QPorts V LI I) (.inr ⟨i, e⟩)) =
      (fun w : List Bool => f (iI.decodeReply i (w.take limit))) <$>
        ProbOracleComp.query
          (spec := fun _ : (DeviceOperation ⊕ iI.Channel) × List Bool => List Bool)
          (.inr (iI.channel i), encPortCall (iI.request i, lentPositions pos (lend i) e)) :=
  (qLowerWith_map iI lend pos limit f _).trans
    ((congrArg _ (qLowerWith_query_inr iI lend pos limit i e)).trans
      ((Functor.map_map (f := FunctionOracleComp _) _ _ _).trans
        (Functor.map_map (f := FunctionOracleComp _) _ _ _)))

/-- Lowering a mapped typed port call lifted into `StateT` queries the channel with the encoded
request and lent wire positions, truncating, decoding, and mapping the reply while leaving the
state unchanged. -/
-- game-spelling: exempt[raw-statet-lift] (lowering lemma for StateT-lifted port queries)
theorem qLowerWith_run_lift_map_query_inr {ιI V σ β : Type} {LI I : ιI → Type}
    (iI : WordInterface I) {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i))
    (pos : WirePos V) (limit : ℕ) (i : ιI) (e : LI i ↪ V) (f : I i → β) (s : σ) :
    qLowerWith iI lend pos limit
        ((StateT.lift (m := ProbOracleComp (QPorts V LI I)) (σ := σ)
          (f <$> ProbOracleComp.query (spec := QPorts V LI I) (.inr ⟨i, e⟩))).run s) =
      (fun w : List Bool => (f (iI.decodeReply i (w.take limit)), s)) <$>
        ProbOracleComp.query
          (spec := fun _ : (DeviceOperation ⊕ iI.Channel) × List Bool => List Bool)
          (.inr (iI.channel i), encPortCall (iI.request i, lentPositions pos (lend i) e)) :=
  (congrArg (qLowerWith iI lend pos limit)
    (((StateT.run_lift _ _).trans (bind_pure_comp _ _)).trans (Functor.map_map _ _ _))).trans
    (qLowerWith_map_query_inr iI lend pos limit i e (fun r => (f r, s)))

/-- The side condition of the semantic bridge, the parallel of `hfit`: every unitary that the
program applies is elementary. Samples and port calls are unconstrained. -/
@[expose]
def IsElementaryReq {V ιI : Type} {LI : ιI → Type} :
    ℕ ⊕ (QOp V ⊕ (Σ i : ιI, LI i ↪ V)) → Prop :=
  Sum.elim (fun _ => True) fun
    | .inl ⟨_, _, .unitary U⟩ => Elementary U
    | _ => True

/-- The outer word translation, seen through `compWires`, where `QMachine.comp` puts the wires of
an outer activation: `outerShift_frame`. -/
@[scoped grind =_]
theorem outerShift_frame_compWires {OA OP Λ : Type} (ownA : WirePos OA) (ownP : WirePos OP)
    (L : ℕ) (lend : Λ ≃ Fin L) (x : OA ⊕ Λ) :
    outerShift L (WirePos.frame ownA L lend x) =
      WirePos.frame (WirePos.interleave ownA ownP) L lend (compWires (OP := OP) x) := by
  rw [outerShift_frame ownA ownP]
  rcases x with a | l <;> rfl

end Cslib.Crypto.Protocols.UC.Quantum
