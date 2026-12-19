/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.Client.MemoryStack
import CslibFrontier.Computability.WordRAM.Realization.Program
import CslibFrontier.DataStructure.Queue.Memory
import Mathlib.Tactic.FinCases

set_option linter.hashCommand false
set_option linter.privateModule false
/-! ## WordRAMRealize -/

section WordRAMRealizeSection

/-! `realize` on the memory-oracle stack and queue, matches, loops and failures.

The three stack statements are exactly those of `Realization.MemoryStack` (#2246), including
their local-work gradings; `realize` replaces the hand-assembled bind trees and leaves only the
fit and domain conditions. The queue's enqueue runs through `link` and the pair of stacks. The
failure tests pin the messages for unsupported forms. -/

namespace CslibFrontierTests.WordRAMRealize

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open MemoryStack

/-! ## The stack methods -/

example : Realizes .exact Stack.Memory.size layoutWords
    (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

example : Realizes .exact (fun d : Stack.Memory.Layout × ℕ => Stack.Memory.push d.1 d.2)
    pushWords (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding
    (fun w d s => d.1.Valid w d.1.items.length ∧ Stack.Memory.Inv d.1 s ∧
      s.mem d.1.count.base < d.1.items.length) (fun _ _ => 10) := by
  realize
  · exact hmem.fits_of_lt_frontier (h.2.1.item_lt h.2.2)
  · exact h.1.capacity_fits.of_le (by omega)

example : Realizes .exact Stack.Memory.pop layoutWords optionWords
    (fun w L s => L.Valid w L.items.length ∧ Stack.Memory.Inv L s) (fun _ _ => 19) := by
  realize
  · omega
  · exact hmem.fits_of_lt_frontier (h.2.item_lt (by have := h.2.count_le; omega))
  · exact h.1.count_length ▸ hwords 1

/-! ## The queue's enqueue, through `link` and the pair of stacks -/

/-- Both stack layouts, front first. -/
def queueWords : Stack.Memory.Layout × Stack.Memory.Layout ↪ (Fin 8 → ℕ) :=
  (layoutWords.prodMap layoutWords).trans (Fin.appendEquiv 4 4).toEmbedding

/-- Both layouts and the enqueued value. -/
def enqueueWords : (Stack.Memory.Layout × Stack.Memory.Layout) × ℕ ↪ (Fin 9 → ℕ) :=
  (queueWords.prodMap (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
    (Fin.appendEquiv 8 1).toEmbedding

example (w₀ C : ℕ) : Realizes .exact
    (fun d : (Stack.Memory.Layout × Stack.Memory.Layout) × ℕ =>
      (link (Methods.prod (Stack.Memory.methods d.1.1 w₀ C)
        (Stack.Memory.methods d.1.2 w₀ C)) (Queue.methods (.enqueue d.2)) : Memory.Prog Unit))
    enqueueWords (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding
    (fun w d s => d.1.2.Valid w d.1.2.items.length ∧ Stack.Memory.Inv d.1.2 s ∧
      s.mem d.1.2.count.base < d.1.2.items.length) (fun _ _ => 0) := by
  realize
  · exact hmem.fits_of_lt_frontier (h.2.1.item_lt h.2.2)
  · exact h.1.capacity_fits.of_le (by omega)

/-! ## A `match` on an optional answer -/

/-- Pop and return the successor of the top, or zero for an empty stack. -/
def popSucc (L : Stack.Memory.Layout) : Memory.Prog ℕ := do
  match ← Stack.Memory.pop L with
  | none => pure 0
  | some v => pure (v + 1)

/-- The `none` branch needs nothing; the `some` branch needs the successor to fit. -/
example : Realizes .exact popSucc layoutWords (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
    (fun w L s => L.Valid w L.items.length ∧ Stack.Memory.Inv L s ∧
      ∀ a < s.mem L.count.base, Fits w (s.mem (L.items.base + a) + 1)) (fun _ _ => 0) := by
  realize
  · omega
  · exact hmem.fits_of_lt_frontier (h.2.1.item_lt (by have := h.2.1.count_le; omega))
  · exact h.1.count_length ▸ hwords 1
  · by_cases hz : s.mem d.count.base = 0
    · simp [StateTransitionSpec.clientResult, Stack.Memory.runClient_pop_of_eq_zero _ s hz] at hc
    · simpa [StateTransitionSpec.clientResult, Stack.Memory.runClient_pop_of_pos _ s hz] using
        h.2.2 _ (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos)

/-! ## The standard basis and computed addresses -/

/-- Read the cell after a computed address, then store a product there. -/
def scaled (d : ℕ × ℕ) : Memory.Prog Unit := do
  let x ← Memory.read (d.1 + 1)
  Memory.write (d.1 + 1) (x * d.2 - d.2)

/-- Standard-basis subtraction is total, so only the fit of the sum and the product remain. -/
example : Realizes .standard scaled
    ((Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding.prodMap
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding |>.trans (Fin.appendEquiv 1 1).toEmbedding)
    (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding
    (fun w d s => Fits w (d.1 + 1) ∧ Fits w (s.mem (d.1 + 1) * d.2)) (fun _ _ => 0) := by
  realize
  · exact h.1
  · exact h.2

/-! ## Loops -/

/-- Two words. -/
abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) :=
  ((Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding.prodMap
    (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans (Fin.appendEquiv 1 1).toEmbedding

/-- Follow `n` pointers from `start`. -/
def chase (d : ℕ × ℕ) : Memory.Prog ℕ :=
  iterate (fun x : ℕ × ℕ => Memory.read x.2) d.1 d.2 d.1

/-- The loop receives a component of the environment; its domains are trivial. -/
example : Realizes .exact chase pairWords (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- Add the cell at `base + i` and advance. -/
def sumStep (x : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let v ← Memory.read (x.1 + x.2.1)
  pure (x.2.1 + 1, x.2.2 + v)

/-- Sum `n` cells from `base`, returning the final index and the sum. -/
def sumCells (d : ℕ × ℕ) : Memory.Prog (ℕ × ℕ) := iterate sumStep d.1 d.2 (0, 0)

/-- The loop's domain is the step's fit conditions along the iterations. -/
example : Realizes .exact sumCells pairWords pairWords
    (fun w d s => iterationSafe sumStep
      (fun w x s => Fits w (x.1 + x.2.1) ∧ Fits w (x.2.1 + 1) ∧
        Fits w (x.2.2 + s.mem (x.1 + x.2.1))) w d.1 d.2 (0, 0) s) (fun _ _ => 0) := by
  realize
  exact h

/-! ## A whole stack client, to a flat Word-RAM program

The client allocates a stack, pushes and pops. `realize` certifies it, allocation included; the
only work left is evaluating the allocation. `exists_init_program` then gives a flat program on the
native list input whose output is the encoding of `some v`, within a constant number of steps.
No instruction is stepped by hand. -/

/-- The four layout words, for a bind that returns a layout. -/
instance : WordEncoding Stack.Memory.Layout := ⟨4, layoutWords⟩

/-- Allocate a stack of capacity `c`, push `v`, and pop. -/
def roundTrip (d : ℕ × ℕ) : Memory.Prog (Option ℕ) := do
  let L ← Stack.Memory.allocLayout d.1
  Stack.Memory.push L d.2
  Stack.Memory.pop L

/-- The certificate. -/
theorem roundTrip_realizes : Realizes .exact roundTrip pairWords optionWords
    (fun w d s => Fits w (s.frontier + 1 + d.1)) (fun _ _ => 0) := by
  realize
  all_goals
    try simp only [show (Memory.spec 0).clientResult s (Stack.Memory.allocLayout d.1) =
        ⟨⟨s.frontier, 1⟩, ⟨s.frontier + 1, d.1⟩⟩ from rfl,
      show (Memory.spec 0).clientState s (Stack.Memory.allocLayout d.1) =
        ⟨clear s.mem s.frontier 1, s.frontier + 1 + d.1⟩ from rfl] at *
    try simp only [StateTransitionSpec.clientState, Stack.Memory.runClient_push,
      clear_of_owns (show (Block.mk s.frontier 1).Owns s.frontier from ⟨le_rfl, by simp⟩),
      Function.update_self] at *
  all_goals first | exact h.of_le (by omega) | omega

/-- From `State.init [c, v]`, the flat program outputs the encoding of `some v` within
`10 C + 1` steps, for one exchange factor `C`. -/
theorem roundTrip_program : ∃ n C : ℕ,
    ∃ emit : ∀ {r : ℕ}, (frontier : Fin r) → (Fin 2 → Fin r) → (Fin (2 + n + 1) → Fin r) →
      Code .exact r,
      ∀ {r : ℕ} (frontier : Fin r) (src : Fin 2 → Fin r) (tmp : Fin (2 + n + 1) → Fin r),
        Function.Injective src → Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
        (∀ j, tmp j ≠ frontier) → (∀ i, src i ≠ frontier) →
        ∀ (i : Fin 2) (w c v : ℕ), 1 ≤ c → Fits w (c + 4) → Fits w v →
          ∃ t, Executes w ((Code.seq (inputPrefix frontier (tmp (Fin.last (2 + n))) src)
              (emit frontier src tmp)).program (tmp (Fin.castAdd (n + 1) i)))
            (State.init [c, v]) (optionWords (some v) i) t ∧ t ≤ C * 10 + 1 := by
  obtain ⟨n, C, emit, he⟩ := roundTrip_realizes.exists_init_program (fun d => [d.1, d.2])
    (by intro d i; fin_cases i <;> rfl)
  refine ⟨n, C, emit, fun frontier src tmp hsrc htmp hd hf hs i w c v hc1 hc hv => ?_⟩
  have h3 : Fits w 3 := hc.of_le (by omega)
  have hvalid : (Memory.spec w).ValidHistory (Memory.State.init [c, v])
      ((Memory.spec w).clientHistory (Memory.State.init [c, v]) (roundTrip (c, v))) := by
    change (Memory.spec w).ValidHistory (Memory.State.init [c, v])
      [.alloc 1, .allocDirty c, .read 3, .write 4 v, .write 3 1, .read 3, .read 4, .write 3 0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · change Fits w (3 + 1)
      exact hc.of_le (by omega)
    · change Fits w (3 + 1 + c)
      exact hc.of_le (by omega)
    · change 3 < 3 + 1 + c
      omega
    · exact ⟨show 4 < 3 + 1 + c by omega, hv⟩
    · exact ⟨show 3 < 3 + 1 + c by omega, h3.of_le (by omega)⟩
    · change 3 < 3 + 1 + c
      omega
    · change 4 < 3 + 1 + c
      omega
    · exact ⟨show 3 < 3 + 1 + c by omega, fits_zero w⟩
  obtain ⟨t, ht, hle⟩ := he frontier src tmp hsrc htmp hd hf hs i w (c, v) le_rfl h3
    ⟨h3.of_le (by simp), fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [hc.of_le (by omega), hv]⟩
    (hc.of_le (by simp [Memory.State.init]; omega)) hvalid
  exact ⟨t, ht, hle.trans (by rfl)⟩

/-! ## Performance guards

Each certificate is stated for the client form as written, with its domain in the client's
terms, so the cost of `realize` follows the client's size. Before that, the domains of nested
binds were compared by unfolding the interpreter's runs. A bind whose first client ends in a
`match` then took about 800k heartbeats, and the adaptive stack controller about 212k. The
budgets below include the side conditions. -/

/-- Pop, reading an empty stack as zero. -/
def popWord (L : Stack.Memory.Layout) : Memory.Prog ℕ := do
  match ← Stack.Memory.pop L with
  | none => pure 0
  | some v => pure v

/-- Push `v` and pop it through `popWord`; on zero, push one and pop again. Both pops are binds
whose first client ends in a `match`. -/
def bounce (d : Stack.Memory.Layout × ℕ) : Memory.Prog ℕ := do
  Stack.Memory.push d.1 d.2
  let v ← popWord d.1
  if v = 0 then do
    Stack.Memory.push d.1 1
    popWord d.1
  else pure v

set_option maxHeartbeats 40000 in
-- Performance guard: about 8k heartbeats are needed; `realize` alone once took about 800k.
example : Realizes .exact bounce pushWords (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
    (fun w d s => d.1.Valid w 1 ∧ Stack.Memory.Inv d.1 s ∧ s.mem d.1.count.base = 0)
    (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hL, hI, h0⟩ := h
    have hne : d.1.items.base ≠ d.1.count.base := fun he =>
      hL.count_not_owns (he ▸ Block.owns_add (i := 0) (by rw [hL.items_length]; omega))
    have hlt : Fits w d.1.items.base := hmem.fits_of_lt_frontier (by
      simpa using hI.item_lt (i := 0) (by rw [hL.items_length]; omega))
    simp only [popWord, ← PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.runClient_bind,
      StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_pure', Stack.Memory.runClient_push,
      Stack.Memory.runClient_pop_of_pos, h0, Nat.add_zero, Nat.zero_add, Nat.sub_self, ne_eq,
      Nat.one_ne_zero, not_false_eq_true, Function.update_self, Function.update_of_ne hne,
      Function.update_idem] at *
    first | exact hlt | exact hL.capacity_fits | exact le_rfl

/-- The adaptive stack controller: allocate a stack of capacity one, push `n` and pop; on a zero
answer push one and pop again. -/
def controller (n : ℕ) : Memory.Prog ℕ := do
  let L ← Stack.Memory.allocLayout 1
  Stack.Memory.push L n
  match ← Stack.Memory.pop L with
  | none => pure 0
  | some v =>
    if v = 0 then
      (do
        Stack.Memory.push L 1
        match ← Stack.Memory.pop L with
        | none => pure 0
        | some u => pure u)
    else pure v

set_option maxHeartbeats 40000 in
-- Performance guard: about 11k heartbeats are needed; `realize` alone once took about 212k.
example : Realizes .exact controller (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
    (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding (fun w _ s => Fits w (s.frontier + 2))
    (fun _ _ => 0) := by
  realize
  all_goals
    try simp only [show (Memory.spec 0).clientResult s (Stack.Memory.allocLayout 1) =
        ⟨⟨s.frontier, 1⟩, ⟨s.frontier + 1, 1⟩⟩ from rfl,
      show (Memory.spec 0).clientState s (Stack.Memory.allocLayout 1) =
        ⟨clear s.mem s.frontier 1, s.frontier + 1 + 1⟩ from rfl] at *
    try simp only [
      clear_of_owns (show (Block.mk s.frontier 1).Owns s.frontier from ⟨le_rfl, by simp⟩),
      StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      Stack.Memory.runClient_push, Stack.Memory.runClient_pop_of_pos, Nat.zero_add,
      Nat.add_zero, Nat.sub_self, ne_eq, Nat.one_ne_zero, not_false_eq_true,
      Function.update_self, optionWords_some, Matrix.cons_val_zero, Matrix.cons_val_one] at *
    first | exact le_rfl | exact h.of_le (by omega)

/-! ## Failure messages -/

/-- A power has no glue rule. -/
def square (n : ℕ) : Memory.Prog ℕ := pure (n ^ 2)

/--
error: realize: cannot compute
  d ^ 2
from the live words
  d
-/
#guard_msgs in
example : Realizes .exact square (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
    (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- A non-strict comparison uses a native strict test with swapped alternatives. -/
def atMost (n : ℕ) : Memory.Prog ℕ := if n ≤ 3 then pure 0 else pure 1

example : Realizes .exact atMost (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
    (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding (fun w _ _ => Fits w 3)
    (fun _ _ => 0) := by
  realize
  all_goals first | exact h | exact h.of_le (by omega)

/-- Recursion on a runtime value is a loop. -/
def readMany : ℕ → Memory.Prog Unit
  | 0 => pure ()
  | n + 1 => do let _ ← Memory.read 0; readMany n

/--
error: realize: unsupported client form
  readMany d
Expected `bind`, `map`, `pure`, a memory query, `if` on a word comparison,
a `match` on an optional answer, `iterate` or `boundedWhile`.
Write recursion on a runtime value as one of these loops.
-/
#guard_msgs in
example : Realizes .exact readMany (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
    (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- A loop without a query has no memory charge to pay for its iterations. -/
def countUp (d : ℕ × ℕ) : Memory.Prog ℕ :=
  iterate (fun x : (ℕ × ℕ) × ℕ => pure (x.2 + 1)) d d.2 0

/-- The input's fitting count bounds every increment; the loop retains its control work. -/
example : Realizes .exact countUp pairWords (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
    (fun _ _ _ => True) (fun d _ => d.2) := by
  realize
  · have hi (n a : ℕ) (t : Memory.State) (ha : a + n ≤ d.2) :
        iterationSafe (fun x : (ℕ × ℕ) × ℕ => pure (x.2 + 1))
          (fun w x _ => True ∧ Fits w (x.2 + 1)) w d n a t := by
      induction n generalizing a t with
      | zero => trivial
      | succ n ih =>
        refine ⟨⟨trivial, (show Fits w d.2 from hwords 1).of_le (by omega)⟩, ?_⟩
        exact ih (a + 1) t (by omega)
    simpa only [true_and] using hi d.2 0 s (by omega)
  · exact (iterationWork_zero (fun x : (ℕ × ℕ) × ℕ => pure (x.2 + 1)) d d.2 0 s).le

/-- Allocation is certified in the exact basis. -/
def fresh (n : ℕ) : Memory.Prog ℕ := Memory.alloc n

/--
error: realize: allocation is certified in the exact basis;
supply a `Basis.exact.Simulates` witness or transfer with `Realizes.mapSimulates`
-/
#guard_msgs in
example : Realizes .standard fresh (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
    (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- Supplying `Basis.Simulates.exactStandard` lifts allocation into `Basis.standard`. -/
example : Realizes .standard fresh (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
    (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [Basis.Simulates.exactStandard]

/--
error: realize: the goal is not a `Realizes` certificate:
  True
-/
#guard_msgs in
example : True := by
  realize

/-! ## Core relaxations: local query-payment hypotheses and `with hv` -/

/-- A loop whose opaque step has a supplied `1 ≤ memoryCost` fact absorbs control work. -/
example (step : (ℕ × ℕ) × ℕ → Memory.Prog ℕ)
    (hStep : Realizes .exact step WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0))
    (hCost : ∀ x s, 1 ≤ memoryCost (step x) s) :
    Realizes .exact (fun ((a, b), n) => iterate step (a, b) n 0)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hStep, hCost]

/-- `realize with hv` retains the client's valid history in zero-work goals. -/
example : Realizes .exact (fun a : ℕ => Memory.write a (a + 1))
    WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize with hv
  exact hv.1.2

end CslibFrontierTests.WordRAMRealize

end WordRAMRealizeSection

/-! ## WordRAMRealizeAliases -/

section WordRAMRealizeAliasesSection

/-!
# Method certificates with aliased word-vector encodings

The caller uses literal vector encodings, while the local method certificate retains its
input and output abbreviations. Method selection must normalize those codomains before
composing the opaque call with a real memory query and result projection.
-/

namespace CslibFrontierTests.WordRAMRealizeAliases

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private abbrev Input := Fin 9 → ℕ
private abbrev Metadata := Fin 6 → ℕ

-- The same method certificate with literal vector types already works.
example (method : Input → Memory.Prog Metadata)
    (cert : Realizes .exact method (.refl (Fin 9 → ℕ)) (.refl (Fin 6 → ℕ))
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun d : (Fin 9 → ℕ) × ℕ => do
      let metadata ← method d.1
      let word ← Memory.read d.2
      pure (metadata 5, word))
      (appendWords (.refl (Fin 9 → ℕ)) (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

example (method : Input → Memory.Prog Metadata)
    (cert : Realizes .exact method (.refl Input) (.refl Metadata)
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun d : (Fin 9 → ℕ) × ℕ => do
      let metadata ← method d.1
      let word ← Memory.read d.2
      pure (metadata 5, word))
      (appendWords (.refl (Fin 9 → ℕ)) (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private abbrev Empty := Fin 0 → ℕ

-- Empty method inputs and outputs still compose; no dummy live word is required.
example (method : Empty → Memory.Prog Empty)
    (cert : Realizes .exact method (.refl Empty) (.refl Empty)
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun d : Fin 0 → ℕ => do
      let _ ← method d
      pure ()) (.refl (Fin 0 → ℕ))
      (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

end CslibFrontierTests.WordRAMRealizeAliases

end WordRAMRealizeAliasesSection

/-! ## WordRAMRealizeFriction -/

section WordRAMRealizeFrictionSection

/-! `realize` on the shapes reported while porting the #NFA sampler: loop domains stated for the
client's own step and environment (F3), loop-invariant environment glue computed once (F8),
discarded results (F10), query-paid loops whose body queries after a certified call (F4), named
projections and environment destructuring (F1, `realize … cases`), conditions shared by branches
(F2), and loop domains from entry-context invariants (`realize … using I`). -/


namespace CslibFrontierTests.WordRAMRealizeFriction

open Cslib.DataStructure Cslib.DataStructure.Memory Cslib.WordRAM Cslib.WordRAM.Realization

/-- Compare the word at `totals + k` with `c`, counting the words below and up to `c`. -/
def countStep : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((totals, c), (k, lt, le)) => do
    let v ← Memory.read (totals + k)
    if v < c then pure (k + 1, lt + 1, le + 1)
    else if v = c then pure (k + 1, lt, le + 1) else pure (k + 1, lt, le)

/-- The domain of `countStep`, by pattern matching. -/
def CountStepFits (w : ℕ) : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.State → Prop
  | ((totals, _), (k, lt, le)), _ =>
    Fits w (totals + k) ∧ Fits w (k + 1) ∧ Fits w (lt + 1) ∧ Fits w (le + 1)

/-- F1/F2: `realize … cases` names the environment's components, states the fit of `k + 1`, which
all three branches need, once, and closes the conditions that are conjuncts of the domain: here
all of them. -/
theorem realizes_countStep :
    Realizes .exact countStep WordEncoding.encode WordEncoding.encode CountStepFits
      (fun _ _ => 0) := by
  realize cases ⟨⟨totals, c⟩, ⟨k, lt, le⟩⟩

/-- Without the options, the conditions remain, one per branch. -/
example : Realizes .exact countStep WordEncoding.encode WordEncoding.encode CountStepFits
    (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨⟨totals, c⟩, ⟨k, lt, le⟩⟩ := d
    obtain ⟨h0, h1, h2, h3⟩ := h
    dsimp only at *
    assumption

/-- F8/F3: the loop environment `(totals, n / 2)` is computed once, before the loop. -/
def rankCount : ℕ × ℕ → Memory.Prog ℕ
  | (totals, n) => do
    let r ← iterate countStep (totals, n / 2) n (0, 0, 0)
    pure r.2.1

/-- The domain is the division's definedness and fit, once, and the loop's domain for
`countStep` itself at `(totals, n / 2)`: the spec of `countStep`'s loop applies as it is. -/
example : Realizes .exact rankCount WordEncoding.encode WordEncoding.encode
    (fun w d s => Fits w 2 ∧
      iterationSafe countStep CountStepFits w (d.1, d.2 / 2) d.2 (0, 0, 0) s)
    (fun _ _ => 0) := by
  set_option realize.stageLoopEnv true in
  set_option realize.clientLoopDomains true in
  realize [realizes_countStep]
  · decide
  · exact h.1
  · exact h.2

/-- With `realize.tidy`, the numeral condition and the conjuncts of the domain are closed too. -/
example : Realizes .exact rankCount WordEncoding.encode WordEncoding.encode
    (fun w d s => Fits w 2 ∧
      iterationSafe countStep CountStepFits w (d.1, d.2 / 2) d.2 (0, 0, 0) s)
    (fun _ _ => 0) := by
  set_option realize.tidy true in realize [realizes_countStep]

/-- Without the options, the domain is stated for the adapted body over the whole environment,
with the division's glue in every iteration. -/
example : Realizes .exact rankCount WordEncoding.encode WordEncoding.encode
    (fun w d s => Fits w 2 ∧
      iterationSafe countStep CountStepFits w (d.1, d.2 / 2) d.2 (0, 0, 0) s)
    (fun _ _ => 0) := by
  set_option realize.stageLoopEnv false in
  set_option realize.clientLoopDomains false in
  realize [realizes_countStep]
  exact iterationSafe_imp h.2 (fun _ => rfl) fun _ _ hs => ⟨⟨by decide, h.1⟩, hs⟩

/-- Zero fuel requires no certificate for the division in the unused loop environment. -/
example : Realizes .exact
    (fun d : ℕ × ℕ => iterate countStep (d.1, d.1 / d.2) 0 (0, 0, 0))
    WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [realizes_countStep]
  simp [iterationSafe]

/-- F10: discarded results do not enter later loop environments. -/
def twoLoops : ℕ × ℕ → Memory.Prog ℕ
  | (totals, n) => do
    let _ ← iterate countStep (totals, 0) n (0, 0, 0)
    let _ ← iterate countStep (totals, 1) n (0, 0, 0)
    pure n

example (hspec : ∀ w c s, iterationSafe countStep CountStepFits w c 0 (0, 0, 0) s) :
    Realizes .exact (fun d : ℕ × ℕ => twoLoops (d.1, 0)) WordEncoding.encode
      WordEncoding.encode (fun w _ _ => Fits w 1) (fun _ _ => 0) := by
  set_option realize.tidy true in realize [realizes_countStep]
  · exact hspec w _ s
  · exact hspec w _ _

/-- F4: the loop body begins with a loop and writes afterwards: it pays for its own control. -/
def countThenWrite : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((totals, out), j) => do
    let r ← iterate countStep (totals, j) j (0, 0, 0)
    Memory.write (out + j) r.2.1
    pure (j + 1)

example (h : Realizes .exact countThenWrite WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun d : (ℕ × ℕ) × ℕ => iterate countThenWrite d.1 d.2 0)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [h]

/-- The same loop without the structural query detection leaves the loop's control work. -/
example (h : Realizes .exact countThenWrite WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun d : (ℕ × ℕ) × ℕ => iterate countThenWrite d.1 d.2 0)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True)
      (fun d _ => d.2) := by
  set_option realize.queryPaidCalls false in realize [h]
  simp

/-! ## Omega-facing goals (F1, R7, R9, L3): the projection normal form -/

/-- Two words of an argument record. -/
structure Pair where
  /-- The first word. -/
  lo : ℕ
  /-- The second word. -/
  hi : ℕ

/-- R7/L3: `proj_nf` unfolds a let-bound structure, reduces the projections of literals and
names numeric projections, so that `omega` sees one atom per field. -/
example (e : Pair) (j : ℕ) (h : e.hi + j < 10) : True := by
  let se : Pair := ⟨e.hi + 1, j⟩
  have h₁ : se.lo + se.hi < 11 := by
    proj_nf
    omega
  have h₂ : (e.lo, (se.hi, e.hi)).2.1 = j := by
    proj_nf
    rfl
  trivial

/-- R9: a `match` on a structure (as a domain by pattern matching unfolds) is reduced to named
projections; `omega` then combines it with a hypothesis about `e.hi`. -/
example (e : Pair) (h : match e with | ⟨_, b⟩ => b < 3) (h' : 1 ≤ e.hi) : e.hi + e.hi < 6 := by
  proj_nf at h ⊢
  omega

/-- The domain of a sum over a tuple environment, by pattern matching. -/
def SumFits (w : ℕ) : (ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((a, _), j), _ => a + j < 2 ^ w

/-- F1/F7: the goal and the unfolded domain state the same named projections, so `omega` closes
the fit goal without destructuring the environment. -/
example : Realizes .exact (fun d : (ℕ × ℕ) × ℕ => (pure (d.1.1 + d.2) : Memory.Prog ℕ))
    WordEncoding.encode WordEncoding.encode
    (fun w d s => match d with | ((a, _), j) => a + j < 2 ^ w ∧ SumFits w d s)
    (fun _ _ => 0) := by
  realize
  unfold Fits
  omega

/-! ## Call arguments computed by a definition with an `if` (R12) -/

/-- An environment chosen by the parity of a counter, as a definition. -/
def pick (a b d : ℕ) : ℕ × ℕ := if d % 2 = 0 then (a, b) else (b, a)

/-- The definition is unfolded where it exposes a selection; the call is certified in both
branches, and the parity test leaves its definedness and fit. -/
example (m : ℕ × ℕ → Memory.Prog ℕ)
    (hm : Realizes .exact m WordEncoding.encode WordEncoding.encode (fun _ _ _ => True)
      (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ × ℕ => m (pick d.1 d.2.1 d.2.2))
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 2) (fun _ _ => 0) := by
  realize [hm]
  · decide
  · exact h

/-- A doubling step. -/
def dblStep : ℕ × ℕ → Memory.Prog ℕ
  | (_, b) => pure (2 * b)

/-- Its domain. -/
def DblFits (w : ℕ) (x : ℕ × ℕ) (_ : Memory.State) : Prop := Fits w (2 * x.2)

theorem realizes_dblStep :
    Realizes .exact dblStep WordEncoding.encode WordEncoding.encode DblFits (fun _ _ => 0) := by
  realize
  exact h

/-- R17: the loop's domain is stated for the client's own step `dblStep` and environment
`d.1 + 1` (`realize.clientLoopDomains`), so a loop lemma for `dblStep` applies with its
parameters inferred by first-order unification, without `(X := …)` or `fun _ => rfl`. -/
example (hloop : ∀ {w X n : ℕ} {s : Memory.State}, Fits w (2 ^ (n + 1)) →
      iterationSafe dblStep DblFits w X n 1 s) :
    Realizes .exact (fun d : ℕ × ℕ => iterate dblStep (d.1 + 1) d.2 1) WordEncoding.encode
      WordEncoding.encode (fun w d _ => Fits w (d.1 + 1) ∧ Fits w (2 ^ (d.2 + 1)))
      (fun d s => iterationWork dblStep (fun _ _ => 0) (d.1 + 1) d.2 1 s) := by
  set_option realize.stageLoopEnv true in realize [realizes_dblStep]
  · exact h.1
  · exact h.1.of_le (by omega)
  · exact hloop h.2

/-- The domain of an `iterate` loop from the invariant "after `k` iterations the state is `2 ^ k`
and the memory is unchanged" (`iterationSafe_of_invariant`). -/
example : Realizes .exact (fun d : ℕ × ℕ => iterate dblStep d.1 d.2 1) WordEncoding.encode
      WordEncoding.encode (fun w d _ => Fits w (2 ^ (d.2 + 1)))
      (fun d s => iterationWork dblStep (fun _ _ => 0) d.1 d.2 1 s) := by
  realize [realizes_dblStep] using fun k a t => a = 2 ^ k ∧ t = s
  · exact h.of_le (Nat.le_self_pow (by omega) _ |>.trans' (by omega))
  · exact ⟨rfl, rfl⟩
  · rintro k hk a t ⟨rfl, rfl⟩
    refine ⟨h.of_le ?_, ?_, ?_⟩
    · rw [← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · simp only [dblStep, client_simps, Nat.pow_succ']
    · simp only [dblStep, client_simps]

end CslibFrontierTests.WordRAMRealizeFriction

end WordRAMRealizeFrictionSection

/-! ## WordRAMRealizeValues -/

section WordRAMRealizeValuesSection

/-!
# Conditional results in memory-client programs

These clients retain their original `pure` expressions, including selections inside returned
constructors, natural minima/maxima and Boolean decisions. Their certificates must charge the
native branch and require fit and exact-operation safety only for the selected alternative.
-/


namespace CslibFrontierTests.WordRAMRealizeValues

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private abbrev word : ℕ ↪ (Fin 1 → ℕ) := WordEncoding.encode
private abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) := WordEncoding.encode
private abbrev boolWords : Bool ↪ (Fin 2 → ℕ) := WordEncoding.encode
private abbrev optionalPairWords : Option (ℕ × ℕ) ↪ (Fin 3 → ℕ) := WordEncoding.encode

private def selectedWords (P : ℕ → Prop) [DecidablePred P] : ℕ ↪ (Fin 2 → ℕ) where
  toFun n := ![if P n then 0 else 1, n]
  inj' := fun _ _ h => congrFun h 1

private def shiftedSelectionWords (P : ℕ → Prop) [DecidablePred P] : ℕ ↪ (Fin 2 → ℕ) where
  toFun n := ![(if P n then 0 else 1) + 1, n]
  inj' := fun _ _ h => congrFun h 1

-- Choices fixed before runtime remain constant instructions, even for an arbitrary predicate.
example (P : Prop) [Decidable P] : Realizes .exact
    (fun _ : ℕ => pure (if P then 0 else 1)) word word
    (fun w _ _ => Fits w (if P then 0 else 1)) (fun _ _ => 0) := by
  realize
  exact h

-- Only a fixed minimum's result must fit; neither comparison operand has to fit.
example (a b : ℕ) : Realizes .exact (fun _ : ℕ => pure (min a b)) word word
    (fun w _ _ => Fits w (min a b)) (fun _ _ => 0) := by
  realize
  exact h

-- Fixed selections must also stay constant when a sibling result needs a runtime branch.
example (P : Prop) [Decidable P] : Realizes .exact
    (fun d : ℕ × ℕ => pure (if P then 0 else 1, min d.1 d.2)) pairWords pairWords
    (fun w _ _ => Fits w (if P then 0 else 1)) (fun _ _ => 0) := by
  realize <;> exact h

example (a b : ℕ) : Realizes .exact
    (fun d : ℕ × ℕ => pure (min a b, max d.1 d.2)) pairWords pairWords
    (fun w _ _ => Fits w (min a b)) (fun _ _ => 0) := by
  realize <;> exact h

-- A choice supplied by the input encoding is already a live word, including in a mixed result.
example (P : ℕ → Prop) [DecidablePred P] : Realizes .exact
    (fun n : ℕ => pure (if P n then 0 else 1, max n 0)) (selectedWords P) pairWords
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- An already live arithmetic context must likewise stay opaque when a sibling needs branching.
example (P : ℕ → Prop) [DecidablePred P] : Realizes .exact
    (fun n : ℕ => pure ((if P n then 0 else 1) + 1, max n 0))
    (shiftedSelectionWords P) pairWords (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Returning a selected word does not require an explicit branch around the two `pure`s.
/-- A selected input word needs no fit premise beyond the encoded inputs. -/
theorem conditional_realizes : Realizes .exact
    (fun d : ℕ × ℕ => pure (if d.1 < d.2 then d.1 else d.2))
    (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- The choice may occur in a component of the result rather than at its outermost constructor.
example : Realizes .exact
    (fun d : ℕ × ℕ => pure (d.1, if d.1 = d.2 then d.1 else d.2)) pairWords pairWords
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- The option's presence tag is charged and must fit independently of its word payload.
example : Realizes .exact
    (fun d : ℕ × ℕ => pure (some (if d.1 < d.2 then (d.1, d.2) else (d.2, d.1))))
    pairWords optionalPairWords (fun w _ _ => Fits w 1) (fun _ _ => 0) := by
  realize <;> exact h

-- Minima and maxima select an input word; no successor or larger fitting envelope is needed.
example : Realizes .exact
    (fun d : ℕ × ℕ => pure (min d.1 d.2, max d.1 d.2)) pairWords pairWords
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- In particular, selecting at a maximal fitting word does not introduce an overflow boundary.
example : Fits 8 255 ∧
    (Memory.spec 8).clientResult (Memory.State.init [])
      (pure (min 255 0, max 255 0) : Memory.Prog (ℕ × ℕ)) = (0, 255) := by
  decide

-- Boolean source code is kept as a decision, with its conventional zero/one result encoding.
example : Realizes .exact (fun n : ℕ => pure (decide (n = 0))) word boolWords
    (fun w _ _ => Fits w 1) (fun _ _ => 0) := by
  realize
  exact h

-- An arithmetic comparison operand is computed and charged before the returned selection.
example : Realizes .exact
    (fun d : ℕ × ℕ => pure (if d.1 + 1 < d.2 then d.1 else d.2)) pairWords word
    (fun w d _ => Fits w (d.1 + 1)) (fun _ _ => 0) := by
  realize
  exact h

-- A zero divisor in the inactive branch does not prevent a valid selection.
example : Realizes .exact
    (fun d : ℕ × ℕ => pure (if d.2 = 0 then 0 else d.1 / d.2)) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  exact hc

-- Exact subtraction is defined on its chosen path, without a global subtraction hypothesis.
example : Realizes .exact
    (fun d : ℕ × ℕ => pure (if d.1 < d.2 then 0 else d.1 - d.2)) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  omega

-- Division by zero in the chosen alternative remains a genuine failure.
example : True := by
  fail_if_success
    have _ : Realizes .exact
        (fun d : ℕ × ℕ => pure (if d.2 = 0 then d.1 / d.2 else 0)) pairWords word
        (fun _ _ _ => True) (fun _ _ => 0) := by
      realize
      omega
  trivial

-- Selecting a newly computed word does not make overflow obligations disappear.
example : True := by
  fail_if_success
    have _ : Realizes .exact
        (fun n : ℕ => pure (if n = 0 then n + 1 else n)) word word
        (fun _ _ _ => True) (fun _ _ => 0) := by
      realize
  trivial

-- The standard basis retains its total division and truncated subtraction conventions.
example : Realizes .standard
    (fun d : ℕ × ℕ => pure (if d.2 = 0 then d.1 / d.2 else d.1 - d.2)) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- The stronger frontier-bounded judgment uses the same conditional-result normalization.
example : RealizesBounded .exact
    (fun d : ℕ × ℕ => pure (max d.1 d.2)) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Automatically staged method arguments use the same returned-choice rules.
example (method : ℕ → Memory.Prog ℕ)
    (cert : Realizes .exact method word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ => method (max d.1 d.2)) pairWords word
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- A certificate survives the definitionally equal direct/inherited `Pure` paths used by
-- the record interpreter; no method body is available for the tactic to unfold.
example (method : Pure Memory.Prog → ℕ → Memory.Prog ℕ)
    (cert : Realizes .exact (method (inferInstance : Pure Memory.Prog)) word word
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (method (inferInstance : Monad Memory.Prog).toApplicative.toPure)
      word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

@[instance_reducible] private def readingPure : Pure Memory.Prog where
  pure a := do
    let _ ← Memory.read 0
    pure a

-- This instance really adds a query and is not definitionally the certified one.
example (method : Pure Memory.Prog → ℕ → Memory.Prog ℕ)
    (_cert : Realizes .exact (method (inferInstance : Pure Memory.Prog)) word word
      (fun _ _ _ => True) (fun _ _ => 0)) : True := by
  fail_if_success
    have _ : Realizes .exact (method readingPure) word word
        (fun _ _ _ => True) (fun _ _ => 0) := by realize
  trivial

-- An arbitrary host predicate is not a certified machine comparison.
example (P : ℕ → Prop) [DecidablePred P] : True := by
  fail_if_success
    have _ : Realizes .exact
        (fun n : ℕ => pure (if P n then 1 else 0)) word word
        (fun w _ _ => Fits w 1) (fun _ _ => 0) := by
      realize
  trivial

end CslibFrontierTests.WordRAMRealizeValues

end WordRAMRealizeValuesSection

/-! ## WordRAMBoundedRealize -/

section WordRAMBoundedRealizeSection

/-! Frontier-bounded execution boundaries and `by realize` checks for `RealizesBounded`. -/

namespace CslibFrontierTests.WordRAMBoundedRealize

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The generic interpreter rejects loads and stores whose address equals the frontier. -/
example (w L : ℕ) (x : WordRAM.Data 2) (ha : x.regs 0 = L) :
    Cslib.Program.Code.eval (boundedInstructionSet w L .standard 2) 0 (Code.op (.load 1 0)) x =
        none ∧
      Cslib.Program.Code.eval (boundedInstructionSet w L .standard 2) 0 (Code.op (.store 0 1)) x =
        none := by
  simp [Cslib.Program.Code.eval, boundedInstructionSet, WordRAM.Op.BoundedAccess, ha]

/-- A register-only until-loop can execute at frontier zero. Copying the second register into the
first makes the loop exit on its next test, after four flat instructions. -/
example (w : ℕ) (x : WordRAM.Data 2) (hne : x.regs 0 ≠ x.regs 1) :
    ExecBoundedExact w 0 (.loopUntil (.eq 0 1) (.op (.copy 0 1)) : Code .standard 2)
      x (x.set 0 (x.regs 1)) 4 := by
  refine ExecBoundedExact.loopUntil_iter (y := x.set 0 (x.regs 1)) (m := 1) (n := 1) ?_ ?_ ?_
  · exact hne
  · exact .op trivial rfl
  · apply ExecBoundedExact.loopUntil_exit
    simp [Cond.holds_eq, WordRAM.Data.set_regs]

private abbrev singleWord : ℕ ↪ (Fin 1 → ℕ) :=
  (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding

private abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) :=
  appendWords singleWord singleWord

private def addToNext (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read d.1
  Memory.write (d.1 + 1) (v + d.2)
  Memory.read (d.1 + 1)

/-- `by realize` certifies the read, write, and readback under the two arithmetic fit bounds. -/
example :
    RealizesBounded .exact addToNext pairWords singleWord
      (fun w d s => Fits w (d.1 + 1) ∧ Fits w (s.mem d.1 + d.2))
      (fun _ _ => 0) := by
  realize
  all_goals first | exact h.1 | exact h.2

/-- `by realize` synthesizes `RealizesBounded` for `iterate` loops. -/
example :
    RealizesBounded .exact WordRAMRealize.chase pairWords singleWord
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- `by realize` certifies an `iterate` step that reads from a captured address. -/
example :
    RealizesBounded .exact
      (fun d : Fin 3 → ℕ => iterate (fun _ : Unit × ℕ => Memory.read (d 0)) () (d 1) (d 2))
      (.refl _) singleWord (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- `by realize` synthesizes `RealizesBounded` when a captured-word `iterate` step also invokes a
local `RealizesBounded` subroutine with nontrivial domain `P`. -/
example (m : ℕ × ℕ → Memory.Prog ℕ)
    (P : ℕ → ℕ × ℕ → Memory.State → Prop)
    (hm : RealizesBounded .exact m pairWords singleWord P (fun _ _ => 0)) :
    RealizesBounded .exact
      (fun d : Fin 3 → ℕ => iterate (fun _ : Unit × ℕ => do
        let v ← Memory.read (d 0)
        m (d 0, v)) () (d 1) (d 2))
      (.refl _) singleWord
      (fun w d s => iterationSafe
        (fun _ : Unit × ℕ => do
          let v ← Memory.read (d 0)
          m (d 0, v))
        (fun w _ s => P w (d 0, s.mem (d 0)) s) w () (d 1) (d 2) s)
      (fun _ _ => 0) := by
  realize
  exact h

private def readHelper (a : ℕ) : Memory.Prog ℕ := Memory.read a

private def branchAllocCallProg (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let base ← if d.1 < d.2 then Memory.alloc d.1 else Memory.allocDirty d.2
  readHelper base

/-- `by realize` synthesizes `RealizesBounded` across `branch₀`, `alloc`, `allocDirty`, and a local
`RealizesBounded` method (`reindex`), while ignoring raw `Realizes` hypotheses in context. -/
example
    (hsub : RealizesBounded .exact readHelper singleWord singleWord
      (fun _ _ _ => True) (fun _ _ => 0))
    (_hraw : Realizes .exact readHelper singleWord singleWord
      (fun _ _ _ => False) (fun _ _ => 0)) :
    RealizesBounded .exact branchAllocCallProg pairWords singleWord
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def countdownWhileProg (b : ℕ) : Memory.Prog ℕ := do
  let n ← Memory.read b
  boundedWhile (fun _ r => 0 < r) (fun (c, r) => do
    let _ ← Memory.read c
    pure (r - 1)) (b + 1) n n

/-- `by realize` synthesizes `RealizesBounded` for `boundedWhile`
(`while₀` + `consequence_valid`). -/
example :
    RealizesBounded .exact countdownWhileProg singleWord singleWord
      (fun w b _ => Fits w (b + 1)) (fun _ _ => 0) := by
  set_option realize.stageLoopEnv true in realize
  · exact h
  intro hv
  refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun r _ => r)
    (fun r _ _ hr hg => by omega) (fun r t _ hg _ => ⟨hg, trivial, ?_⟩) trivial le_rfl hv
  change r - 1 < r
  omega

end CslibFrontierTests.WordRAMBoundedRealize

end WordRAMBoundedRealizeSection
