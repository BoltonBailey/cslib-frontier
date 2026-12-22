/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedSetup

/-!
# Two controllers and a coherent query through the native global execution

One address wire selects the target (false) or a foreign session (true).
The oracle XORs its answer into a second wire. A third stays with the environment
and can be entangled with the address and answer. The endpoint's single Boolean
state records delivery. The adversary relays a private scheduling or programming
request. The environment also has its own direct route to the resource.

In the adaptive test, a foreign controller writes the measured answer between two
coherent reads. The target has two domains, one empty. The test compares the routed
execution with the explicit measurement law for every continuation.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammingTest

open Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC.GlobalPort
open UC.ProgrammableRO (Position Writes)
open Quantum.ProgrammableRO

abbrev Val (_ : Unit) := Bool
abbrev Word := Fin 2 ⊕ Fin 1
abbrev pair : Fin 2 ↪ Word := Function.Embedding.inl
abbrev Cmd := Unit ⊕ Writes Val
abbrev Result := RoutedNetR Unit (Unit ⊕ Bool)
abbrev LP (_ : ℕ) (_ : Fin 1 × Unit) := Empty
abbrev LC := controlLend Val (fun _ (_ : Unit) => Empty)
abbrev LG (_ : ℕ) := Lend (V := Val) 1 1
abbrev G := Reply Val
abbrev D := held false 1

def enc (_ : Unit) : Bool ↪ (Fin 1 → Bool) :=
  ⟨fun v _ => v, fun _ _ h => congrFun h 0⟩

def addr (x : Fin 1 → Bool) : Option (Bool × Unit) := some (x 0, ())

abbrev setup (_ : ℕ) := resource 1 enc addr

def delivery : QIdealFunctionality 1 Unit Unit Unit Unit LP (fun _ _ => Empty) where
  State := Bool
  init _ _ := pure false
  onInput _ _ _ st := pure (if st then some () else none, st)
  onBackdoor _ _ _ := pure ((), true)

abbrev target := wrap 1 1 false Val delivery

abbrev relay : Quantum.GlobalPort.ScopedAdv 1 D Position.party Unit Unit Cmd
    (Unit ⊕ Bool) Cmd Result LG G LP LC LC where
  Reg _ := Empty
  machine _ C := {
    State := Unit
    init := pure ()
    handle q st := (fun r => (r, st)) <$> ProbOracleComp.query
      (spec := QPorts (Empty ⊕ LC 0 q)
        (Sum.elim (Sum.elim (LP 0) (LC 0)) (Inside (access D Position.party C) (LG 0)))
        (netSpec (RoutedNetQ 1 Unit Cmd) Result ⊕ₒ Inside (access D Position.party C) G))
      (.inr ⟨.inl (.inr q), Function.Embedding.inr⟩) }

abbrev π := Quantum.GlobalPort.bindTarget (LG := LG) (B := G) (D := D) target
abbrev A := Quantum.GlobalPort.routeAccess relay
abbrev M := qgExecMachine (AdvQ := Cmd) (AdvR := Result) (LAdv := LC) setup π A 0 ∅
abbrev H := M.host Word
abbrev S := State Bool Val
abbrev joint := Word ⊕ ((Empty ⊕ Empty) ⊕ Empty)
abbrev line (d : Bool) (g : S) : H.State := (((), d), g)

def noWire : Empty ↪ Word := ⟨Empty.elim, fun x => nomatch x⟩

abbrev scope := outside D Position.party ∅
abbrev left := execSpec 1 Unit Unit Cmd Result
abbrev loans := Sum.elim (LP 0) (LC 0)
abbrev publicPort := QPorts Word (Sum.elim loans (Inside scope (LG 0)))
  (left ⊕ₒ Inside scope G)
abbrev publicOrigin : scope := ⟨.environment, trivial⟩
abbrev other : scope :=
  ⟨.component ⟨true, none⟩, outside_controller (by decide) _⟩

def read : ProbOracleComp publicPort Unit :=
  ProbOracleComp.query (spec := publicPort)
    (.inr ⟨.inr (publicOrigin, .eval), pair⟩)

def put (c : scope) (w : Writes Val) : ProbOracleComp publicPort Bool :=
  ProbOracleComp.query (spec := publicPort) (.inr ⟨.inr (c, .program w), noWire⟩)

def send : Cmd → ProbOracleComp publicPort Result
  | .inl x => ProbOracleComp.query (spec := publicPort) (.inr ⟨.inl (.inr (.inl x)), noWire⟩)
  | .inr w => ProbOracleComp.query (spec := publicPort) (.inr ⟨.inl (.inr (.inr w)), noWire⟩)

abbrev closed := QPorts joint (fun _ : Empty => Empty) OracleSpec.empty

def bound {α : Type} (p : ProbOracleComp publicPort α) (s : H.State) :
    ProbOracleComp closed (α × H.State) :=
  H.runFrom (ProbOracleComp.simulate (Quantum.GlobalPort.stamp
    (K := loans) (L := LG 0) (R := left) (B := G) scope) p) s

def gate (g : S) : ProbOracleComp closed Unit :=
  ProbOracleComp.query (spec := closed)
    (.inl ⟨2, pair.trans Function.Embedding.inl, .unitary (xorGate (g.answer enc addr))⟩)

def update (s : Bool) (w : Writes Val) (g : S) :=
  (g.program (n := 1) (.component ⟨s, none⟩) w).2

theorem read_run (d : Bool) (g : S) :
    bound read (line d g) = (fun _ => ((), line d g)) <$> gate g := by
  rfl

theorem other_run (d : Bool) (g : S) (w : Writes Val) :
    bound (put other w) (line d g) = pure (true, line d (update true w g)) := by
  rfl

theorem reject_run (d : Bool) (g : S) (w : Writes Val) :
    bound (put publicOrigin w) (line d g) = pure (false, line d g) := by
  rfl

theorem target_run (d : Bool) (g : S) (w : Writes Val) :
    bound (send (.inr w)) (line d g) =
      pure (.inr (.inr true), line d (update false w g)) := by
  rfl

theorem delivery_run (d : Bool) (g : S) :
    bound (send (.inl ())) (line d g) = pure (.inr (.inl ()), line true g) := by
  rfl

def entry (v : Bool) : Writes Val := [⟨(), v⟩]
def midway (g : S) := update true (entry false) g
def lastTable (g : S) :=
  update false (entry false) (update true (entry true) (midway g))

abbrev Transcript := Bool × Bool × Bool × Result × Result

/-- Read before any write, after a foreign write and a rejected direct write,
and after a second foreign write, a forwarded target write and delivery. -/
def schedule : ProbOracleComp publicPort Transcript := do
  read
  let r ← put other (entry false)
  let bad ← put publicOrigin (entry true)
  read
  let t ← put other (entry true)
  let x ← send (.inr (entry false))
  let d ← send (.inl ())
  read
  return (r, bad, t, x, d)

def observed : Transcript := (true, false, true, .inr (.inr true), .inr (.inl ()))

/-- The target and foreign entries are distinct after the final write. -/
theorem table_entries (g : S) :
    (lastTable g).lookup (false, ()) = false ∧
    (lastTable g).lookup (true, ()) = true ∧ (midway g).lookup (true, ()) = false := by
  exact ⟨rfl, rfl, rfl⟩

theorem bound_bind {α β : Type} (x : ProbOracleComp publicPort α)
    (f : α → ProbOracleComp publicPort β) (s : H.State) :
    bound (x >>= f) s = (bound x s >>= fun y => bound (f y.1) y.2) := by
  unfold bound
  erw [ProbOracleComp.simulate_bind, Machine.runFrom_bind]
  rfl

theorem bound_pure {α : Type} (x : α) (s : H.State) :
    bound (pure x) s = pure (x, s) := rfl

theorem schedule_bound (g : S) :
    bound schedule (line false g) = (do
      gate g
      gate (midway g)
      gate (lastTable g)
      return (observed, line true (lastTable g))) := by
  simp only [schedule, bound_bind, bound_pure, read_run, other_run, reject_run, target_run,
    delivery_run, bind_map_left, pure_bind]
  rfl

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

def evolve (g : S) (ρ : DeviceState (Wires.card joint) Ref Unit) :=
  ρ.evolve (place ((pair.trans Function.Embedding.inl).trans
    (Wires.equiv (W := joint)).toEmbedding) (xorGate (g.answer enc addr)))

theorem gate_law (g : S) (ρ : DeviceState (Wires.card joint) Ref Unit) :
    ProbOracleComp.runWith (closedHandler joint) (gate g) ρ =
      PMF.pure ((), evolve g ρ) := by
  unfold gate
  rw [ProbOracleComp.runWith_query]
  rfl

theorem schedule_law (g : S) (ρ : DeviceState (Wires.card joint) Ref Unit) :
    ProbOracleComp.runWith (closedHandler joint) (bound schedule (line false g)) ρ =
      PMF.pure ((observed, line true (lastTable g)),
        evolve (lastTable g) (evolve (midway g) (evolve g ρ))) := by
  rw [schedule_bound]
  simp only [ProbOracleComp.runWith_bind, gate_law, PMF.pure_bind, ProbOracleComp.runWith_pure]

abbrev Input := DeviceState (Wires.card Word) Unit Unit

def client (ρ : Input) (f : Transcript → ProbOracleComp publicPort Bool) :
    QGlobalEnvironment 1 Unit Unit Cmd Result (fun _ => Inside scope (LG 0)) (Inside scope G)
      LP LC where
  Reg _ := Word
  init _ _ := ρ
  prog _ _ := schedule >>= f

theorem continue_law (g : S) (ρ : DeviceState (Wires.card joint) Ref Unit)
    (f : Transcript → ProbOracleComp publicPort Bool) :
    ProbOracleComp.runWith (closedHandler joint)
      (Prod.fst <$> bound (schedule >>= f) (line false g)) ρ =
    ProbOracleComp.runWith (closedHandler joint)
      (Prod.fst <$> bound (f observed) (line true (lastTable g)))
      (evolve (lastTable g) (evolve (midway g) (evolve g ρ))) := by
  rw [bound_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, schedule_law,
    PMF.pure_bind, ProbOracleComp.runWith_map]

/-- The initial state pairs the setup draw with the idle endpoint and relay. -/
theorem init_line : M.init = line false <$> (setup 0).init := by
  erw [qgExecMachine_init]
  change (do
    let g ← (setup 0).init
    let d ← pure false
    let a ← pure ()
    pure ((a, d), g)) = _
  simp only [bind_pure_comp]
  rfl

/-- The joint state and every continuation agree, including the setup's initial coins.
The continuation may measure the caller's register or make additional global calls. -/
theorem execution (ρ : Input) (f : Transcript → ProbOracleComp publicPort Bool) :
    Quantum.GlobalPort.exec (LG := LG) (B := G) setup target relay ∅ (client ρ f) 0 [] =
      (setup 0).init.eval.bind fun g =>
        let σ := zeroExtend ρ (Wires.card ((Empty ⊕ Empty) ⊕ Empty))
        (ProbOracleComp.runWith (closedHandler joint)
          (Prod.fst <$> bound (f observed) (line true (lastTable g)))
          (evolve (lastTable g) (evolve (midway g) (evolve g σ)))).map Prod.fst := by
  unfold Quantum.GlobalPort.exec qgExec
  erw [QMachine.run_of_init_map _ _ _ _ _ init_line]
  exact congrArg (PMF.bind (setup 0).init.eval) (funext fun g =>
    congrArg (PMF.map Prod.fst) (continue_law g (zeroExtend ρ
      (Wires.card ((Empty ⊕ Empty) ⊕ Empty))) f))

namespace Adaptive

/-- The first matching value in the newest batch wins. The foreign batch and the
empty write leave that answer intact, and all four assignments still count. -/
example :
    let start : Routing.WriteLog Bool Val := .empty
    let first := start.record false (entry false)
    let overwritten := first.record false (entry true ++ entry false)
    let final := (overwritten.record true (entry false)).record false []
    final.lookup false () = some true ∧ final.lookup true () = some false ∧ final.size = 4 :=
  ⟨rfl, rfl, rfl⟩

/-- Lend only the answer wire, leaving the address and third caller wire untouched. -/
def answerWire : Fin 1 ↪ Word := ⟨fun _ => .inl 1, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Read the answer in the computational basis after the first coherent evaluation. -/
def observe : ProbOracleComp publicPort (Fin 1 → Bool) :=
  ProbOracleComp.query (spec := publicPort) (.inl ⟨1, answerWire, .measure⟩)

/-- The table after an accepted foreign write of the observed bit. -/
def after (g : S) (b : Bool) : S := update true (entry b) g

/-- The chosen bit is written to the foreign row alone. -/
theorem after_entries (g : S) (b : Bool) :
    (after g b).lookup (true, ()) = b ∧ (after g b).lookup (false, ()) = g.lookup (false, ()) :=
  ⟨rfl, rfl⟩

/-- The write value depends on the reply of the intermediate measurement. -/
def schedule : ProbOracleComp publicPort Bool := do
  read
  let x ← observe
  let _ ← put other (entry (x 0))
  read
  return x 0

/-- Put the measurement on the corresponding wire in the complete execution. -/
def measureAnswer : ProbOracleComp closed (Fin 1 → Bool) :=
  ProbOracleComp.query (spec := closed)
    (.inl ⟨1, answerWire.trans Function.Embedding.inl, .measure⟩)

theorem observe_run (d : Bool) (g : S) :
    bound observe (line d g) = (fun x => (x, line d g)) <$> measureAnswer := rfl

theorem schedule_bound (d : Bool) (g : S) :
    bound schedule (line d g) = (do
      gate g
      let x ← measureAnswer
      gate (after g (x 0))
      return (x 0, line d (after g (x 0)))) := by
  simp only [schedule, bound_bind, bound_pure, read_run, observe_run, other_run,
    bind_map_left, pure_bind, after]

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- Measure the answer in the joint register while retaining the full post-measurement state. -/
def outcome (ρ : DeviceState (Wires.card joint) Ref Unit) :
    PMF ((Fin 1 → Bool) × DeviceState (Wires.card joint) Ref Unit) :=
  ρ.measure (fun x => x ∘ ((answerWire.trans Function.Embedding.inl).trans
    (Wires.equiv (W := joint)).toEmbedding))

theorem measureAnswer_law (ρ : DeviceState (Wires.card joint) Ref Unit) :
    ProbOracleComp.runWith (closedHandler joint) measureAnswer ρ = outcome ρ := by
  rw [measureAnswer, ProbOracleComp.runWith_query]
  rfl

/-- The second coherent evaluation uses the table written on each measurement branch, on the
post-measurement state of that branch with its reference retained. -/
theorem schedule_law (d : Bool) (g : S) (ρ : DeviceState (Wires.card joint) Ref Unit) :
    ProbOracleComp.runWith (closedHandler joint) (bound schedule (line d g)) ρ =
      (outcome (evolve g ρ)).map fun (x, ρ') =>
        let g' := after g (x 0)
        ((x 0, line d g'), evolve g' ρ') := by
  rw [schedule_bound]
  simp only [ProbOracleComp.runWith_bind, gate_law, measureAnswer_law, PMF.pure_bind,
    ProbOracleComp.runWith_pure]
  rfl

/-- After the write and second evaluation, an arbitrary continuation can use the bit, the
entangled state, and the updated setup. -/
theorem continue_law (d : Bool) (g : S) (ρ : DeviceState (Wires.card joint) Ref Unit)
    (f : Bool → ProbOracleComp publicPort Bool) :
    ProbOracleComp.runWith (closedHandler joint)
      (Prod.fst <$> bound (schedule >>= f) (line d g)) ρ =
      (outcome (evolve g ρ)).bind fun (x, ρ') =>
        let g' := after g (x 0)
        ProbOracleComp.runWith (closedHandler joint)
          (Prod.fst <$> bound (f (x 0)) (line d g')) (evolve g' ρ') := by
  rw [bound_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, schedule_law,
    PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun (x, ρ') => ?_)
  exact (ProbOracleComp.runWith_map _ _ _ _).symm

/-- The mixed-session caller, with an arbitrary initial state and continuation. -/
def client (ρ : Input) (f : Bool → ProbOracleComp publicPort Bool) :
    QGlobalEnvironment 1 Unit Unit Cmd Result
      (fun _ => UC.GlobalPort.Inside scope (LG 0)) (UC.GlobalPort.Inside scope G) LP LC where
  Reg _ := Word
  init _ _ := ρ
  prog _ _ := schedule >>= f

/-- The observed bit controls a foreign write between two coherent reads.
The routed execution agrees with the explicit post-measurement law. -/
theorem routed_execution (ρ : Input) (f : Bool → ProbOracleComp publicPort Bool) :
    Quantum.GlobalPort.exec (LG := LG) (B := G)
        (fun _ => ProgrammableRO.Routing.routed false (fun _ => (0 : Fin 2)) 1 enc addr)
        target relay ∅ (client ρ f) 0 [] =
      (setup 0).init.eval.bind fun g =>
        let σ := zeroExtend ρ (Wires.card ((Empty ⊕ Empty) ⊕ Empty))
        ((outcome (evolve g σ)).bind fun (x, σ') =>
          let g' := after g (x 0)
          ProbOracleComp.runWith (closedHandler joint)
            (Prod.fst <$> bound (f (x 0)) (line false g')) (evolve g' σ')).map Prod.fst := by
  rw [ProgrammableRO.Routing.exec_eq false (fun _ => (0 : Fin 2)) 1 enc addr target relay ∅
    (client ρ f) 0 []]
  unfold Quantum.GlobalPort.exec qgExec
  erw [QMachine.run_of_init_map _ _ _ _ _ init_line]
  exact congrArg (PMF.bind (setup 0).init.eval) (funext fun g =>
    congrArg (PMF.map Prod.fst) (continue_law false g (zeroExtend ρ
      (Wires.card ((Empty ⊕ Empty) ⊕ Empty))) f))

end Adaptive

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammingTest
