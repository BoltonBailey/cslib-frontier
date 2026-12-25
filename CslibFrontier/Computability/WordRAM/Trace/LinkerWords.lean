/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BinaryPathCount
import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.SuppCases

/-!
# Guessing the linked bits of a processor wiring

A wiring diagram on `p` processors of `n` bits each pairs some of the `p * n` bit slots by links
and gives every slot a literal bit. Under an assignment of one bit to each link, a
processor bit reads the bit of its link if it is a link endpoint, and its literal otherwise
(`word`). The processor bits are stored row-major in a rectangle of memory cells (`address`).

A fixed ten-register word-RAM loop (`code`) reads the processor and bit offset of both endpoints
of each link from a tape, four words per link. For each link it draws one fair bit and writes it
to both endpoint cells. The final memory is that of a uniformly random link assignment
(`install`), and the loop makes exactly one fair binary choice per link. If the rectangle already
holds the literals, it ends up holding the processor words of the assignment. Distinct
assignments leave distinct memories.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.Diagram`: the links, as an embedding of their
  endpoints into the processor slots, and the literal of every slot.
* `Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.word`: the processor words under a link
  assignment.
* `Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.diagramWords`: the words of a family of
  diagrams, indexed by the family index and the link bits.
* `Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.address`: the row-major address of a
  processor bit.
* `Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.EndpointTape`,
  `Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.LiteralTape`: the input layout of the
  endpoint coordinates and of the literals.
* `Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.install`: the memory after the link bits are
  written to their endpoints.
* `Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.code`: the linker loop, started from the
  registers `initial` and running within `ticks` steps.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.exec`: the final memory of the linker is
  `install` of a uniformly random assignment, after exactly one fair binary choice per link.
* `Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.install_word`: over a literal tape, the
  installed memory holds the processor words of the assignment.
* `Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords.install_injective`: the installed memory
  determines the assignment.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, §16.2, proof of
  Lemma 16.2, “guess the linked bit values” (p. 66)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

open Cslib.Probability BinaryChoice GuessFrame

/-- The processor and bit offset of a processor bit. -/
abbrev Slot (p n : ℕ) := Fin p × Fin n

/-- A wiring of `p` processors of `n` bits by `links` links. No slot is the endpoint of two
links, or twice the endpoint of one link. -/
structure Diagram (p n links : ℕ) where
  /-- The slots of the two endpoints of every link. -/
  endpoint : (Fin links × Fin 2) ↪ Slot p n
  /-- The literal bit of each slot, read where the slot is not a link endpoint. -/
  literal : Slot p n → Bool

/-- The row-major address of a processor bit in the rectangle starting at `base`. -/
@[expose] def address {p n : ℕ} (base : ℕ) (site : Slot p n) : ℕ :=
  base + site.1.val * n + site.2.val

attribute [local wram_arith] address

/-- Every processor bit lies in the rectangle of `p * n` cells. -/
theorem address_lt {p n : ℕ} (base : ℕ) (site : Slot p n) : address base site < base + p * n := by
  have := site.1.isLt
  have := site.2.isLt
  stride_omega

/-- Distinct processor bits have distinct addresses. -/
theorem address_injective {p n : ℕ} (base : ℕ) :
    Function.Injective (address (p := p) (n := n) base) := by
  intro i j h
  have := i.2.isLt
  have := j.2.isLt
  unfold address at h
  exact Prod.ext (Fin.ext (by stride_omega)) (Fin.ext (by stride_omega))

/-- The bit of processor `i` at offset `j` under the link assignment `bits`: the bit of its link
at a link endpoint, and its literal elsewhere. -/
noncomputable def word {p n links : ℕ} (D : Diagram p n links)
    (bits : BitString links) (i : Fin p) (j : Fin n) : Bool :=
  Function.extend D.endpoint (fun e => bits e.1) D.literal (i, j)

/-- A link endpoint reads the bit of its link. -/
theorem word_endpoint {p n links : ℕ} (D : Diagram p n links) (bits : BitString links)
    (u : Fin links × Fin 2) : word D bits (D.endpoint u).1 (D.endpoint u).2 = bits u.1 :=
  D.endpoint.injective.extend_apply (fun e => bits e.1) D.literal u

/-- A slot that is not a link endpoint reads its literal. -/
theorem word_of_notMem {p n links : ℕ} (D : Diagram p n links) (bits : BitString links)
    (s : Slot p n) (hs : s ∉ Set.range D.endpoint) : word D bits s.1 s.2 = D.literal s :=
  Function.extend_apply' _ _ _ hs

/-- The words of a family of diagrams indexed by `BitString K`: the summand `⟨τ, bits⟩` is the
word of the diagram `Dg τ` under the link bits `bits`. -/
@[expose] noncomputable def diagramWords {K p n links : ℕ} (Dg : BitString K → Diagram p n links)
    (a : Σ _ : BitString K, BitString links) : Fin p → Fin n → Bool :=
  word (Dg a.1) a.2

/-- The endpoint tape at `src`: four words per link, the processor and the bit offset of each of
its two endpoints. -/
structure EndpointTape {p n links : ℕ} (D : Diagram p n links) (src : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The processor of an endpoint is the first word of its two-word record. -/
  processor : ∀ u : Fin links × Fin 2,
    mem (src + 4 * u.1.val + 2 * u.2.val) = (D.endpoint u).1.val
  /-- The bit offset of an endpoint is the second word of its record. -/
  slot : ∀ u : Fin links × Fin 2,
    mem (src + 4 * u.1.val + 2 * u.2.val + 1) = (D.endpoint u).2.val

/-- The rectangle at `base` holds the literal of every slot that is not a link endpoint. -/
@[expose] def LiteralTape {p n links : ℕ} (D : Diagram p n links) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ s, s ∉ Set.range D.endpoint → mem (address base s) = (D.literal s).toNat

/-- The memory `mem` with the bit of each link written at the addresses of both its endpoints. -/
noncomputable def install {p n links : ℕ} (D : Diagram p n links) (base : ℕ)
    (mem : ℕ → ℕ) (bits : BitString links) : ℕ → ℕ :=
  Function.extend (address base ∘ D.endpoint) (fun u => (bits u.1).toNat) mem

/-- Over a literal tape, the installed rectangle holds the processor words of the assignment. -/
theorem install_word {p n links : ℕ} (D : Diagram p n links) (base : ℕ)
    (mem : ℕ → ℕ) (hlit : LiteralTape D base mem) (bits : BitString links) (i : Fin p) (j : Fin n) :
    install D base mem bits (address base (i, j)) = (word D bits i j).toNat := by
  by_cases h : (i, j) ∈ Set.range D.endpoint
  · obtain ⟨u, hu⟩ := h
    have hw : word D bits i j = bits u.1 := by simpa only [hu] using word_endpoint D bits u
    rw [hw, ← hu, install,
      show address base (D.endpoint u) = (address base ∘ D.endpoint) u from rfl,
      ((address_injective base).comp D.endpoint.injective).extend_apply]
  · have ho : ¬∃ u, (address base ∘ D.endpoint) u = address base (i, j) :=
      fun ⟨u, hu⟩ => h ⟨u, address_injective base hu⟩
    rw [install, Function.extend_apply' _ _ _ ho, word_of_notMem D bits (i, j) h]
    exact hlit _ h

/-- Endpoints sharing an address must write the bit of the same link. -/
theorem slotValues {p n k : ℕ} {e : Fin k × Fin 2 → Slot p n}
    (he : Function.FactorsThrough Prod.fst e) (base : ℕ) (bits : BitString k) :
    Function.FactorsThrough (fun u => (bits u.1).toNat) (address base ∘ e) :=
  fun _ _ h => congrArg (fun i => (bits i).toNat) (he (address_injective base h))

/-- Reading either endpoint recovers the bit of a record, even for a self-link. -/
theorem installed_injective {p n k : ℕ} {e : Fin k × Fin 2 → Slot p n}
    (he : Function.FactorsThrough Prod.fst e) (base : ℕ) (mem : ℕ → ℕ) :
    Function.Injective fun bits : BitString k =>
      Function.extend (address base ∘ e) (fun u => (bits u.1).toNat) mem := by
  intro a b h
  funext i
  have hh := congrFun h ((address base ∘ e) (i, 0))
  dsimp only at hh
  rw [(slotValues he base a).extend_apply, (slotValues he base b).extend_apply] at hh
  exact (by decide : Function.Injective Bool.toNat) hh

/-- The installed memory determines the link assignment. -/
theorem install_injective {p n links : ℕ} (D : Diagram p n links) (base : ℕ) (mem : ℕ → ℕ) :
    Function.Injective (install D base mem) :=
  installed_injective (D.endpoint.injective.factorsThrough Prod.fst) base mem

/-- Installing changes no cell outside the link endpoints. -/
theorem install_unlinked {p n links : ℕ} (D : Diagram p n links) (base : ℕ) (mem : ℕ → ℕ)
    (bits : BitString links) {a : ℕ} (h : a ∉ Set.range (address base ∘ D.endpoint)) :
    install D base mem bits a = mem a :=
  Function.extend_apply' _ _ _ h

private abbrev cursor : Fin 10 := 0
private abbrev remaining : Fin 10 := 1
private abbrev baseReg : Fin 10 := 2
private abbrev width : Fin 10 := 3
private abbrev zero : Fin 10 := 4
private abbrev one : Fin 10 := 5
private abbrev left : Fin 10 := 6
private abbrev right : Fin 10 := 7
private abbrev offset : Fin 10 := 8
private abbrev bit : Fin 10 := 9

private def readEndpoint (d : Fin 10) : Code .exact 10 := ram_exact[
  d ← *cursor; d ← d * width; cursor ← cursor + one; offset ← *cursor;
  d ← d + offset; d ← baseReg + d; cursor ← cursor + one ]

private def readPair : Code .exact 10 := .seq (readEndpoint left) (readEndpoint right)
private def putBit : Code .exact 10 := ram_exact[
  *left ← bit; *right ← bit; remaining ← remaining - one ]
private def draw : Code .exact 10 := .seq (.rand bit one) putBit
private def body : Code .exact 10 := .seq readPair draw

/-- The linker loop: while links remain, read the addresses of both endpoints of the next link
from the tape, draw a fair bit and write it at both addresses. -/
def code : Code .exact 10 := .loop (.lt zero remaining) body

/-- The registers of the linker: the endpoint tape at `src`, the number of links, and the
rectangle at `base` of processors of `n` bits. -/
@[expose] def initial (src links base n : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![src, links, base, n, 0, 1, 0, 0, 0, 0], mem⟩

private structure State where
  cursor : ℕ
  remaining : ℕ
  left : ℕ
  right : ℕ
  offset : ℕ
  bit : ℕ
  mem : ℕ → ℕ

private def State.data (q : State) (base n : ℕ) : Data 10 :=
  ⟨![q.cursor, q.remaining, base, n, 0, 1, q.left, q.right, q.offset, q.bit], q.mem⟩

private def asState (x : Data 10) : State :=
  ⟨x.regs cursor, x.regs remaining, x.regs left, x.regs right, x.regs offset, x.regs bit, x.mem⟩

private theorem asState_data (q : State) (base n : ℕ) : asState (q.data base n) = q := by
  cases q
  rfl

private abbrev Pair (p n : ℕ) := Slot p n × Slot p n

private def Pair.slot {p n : ℕ} (a : Pair p n) (i : Fin 2) : Slot p n :=
  if i = 0 then a.1 else a.2

private def prepared {p n : ℕ} (q : State) (base : ℕ) (a : Pair p n) : State :=
  { q with
    cursor := q.cursor + 4
    left := address base a.1
    right := address base a.2
    offset := a.2.2.val }

private def writeState (q : State) (b : Bool) : State :=
  { q with
    remaining := q.remaining - 1
    bit := b.toNat
    mem := Function.update (Function.update q.mem q.left b.toNat) q.right b.toNat }

private def step {p n : ℕ} (q : State) (base : ℕ) (a : Pair p n) (b : Bool) : State :=
  writeState (prepared q base a) b

private theorem readPair_exec {p n w base : ℕ} (q : State) (a : Pair p n)
    (hsrc : Fits w (q.cursor + 4)) (hfit : Fits w (base + p * n))
    (h0 : q.mem q.cursor = a.1.1.val) (h1 : q.mem (q.cursor + 1) = a.1.2.val)
    (h2 : q.mem (q.cursor + 2) = a.2.1.val) (h3 : q.mem (q.cursor + 3) = a.2.2.val) :
    Exec w readPair (q.data base n) ((prepared q base a).data base n) 14 := by
  have hleft := hfit.of_le (address_lt base a.1).le
  have hright := hfit.of_le (address_lt base a.2).le
  unfold address at hleft hright
  have ho : (![q.cursor, q.remaining, base, n, 0, 1, q.left, q.right, q.offset, q.bit] :
      Fin 10 → ℕ) one = 1 := rfl
  have hw : (![q.cursor, q.remaining, base, n, 0, 1, q.left, q.right, q.offset, q.bit] :
      Fin 10 → ℕ) width = n := rfl
  have hb : (![q.cursor, q.remaining, base, n, 0, 1, q.left, q.right, q.offset, q.bit] :
      Fin 10 → ℕ) baseReg = base := rfl
  refine WP.Exact.exec ?_
  wram_exec [readPair, readEndpoint, State.data, ho, hw, hb, h0, h1, h2, h3]
  · apply Data.ext
    · funext i
      fin_cases i <;>
        first
        | rfl
        | exact (Nat.add_assoc base (a.1.1.val * n) a.1.2.val).symm
        | exact (Nat.add_assoc base (a.2.1.val * n) a.2.2.val).symm
    · rfl

private theorem putBit_exec {w base n : ℕ} (q : State) (b : Bool)
    (hp : 0 < q.remaining) (hc : Fits w q.remaining) :
    Exec w putBit ((q.data base n).set bit b.toNat) ((writeState q b).data base n) 3 := by
  refine WP.Exact.exec ?_
  wram_exec [putBit, State.data]
  · exact Data.ext (by funext i; fin_cases i <;> rfl) rfl
  · exact hp

private theorem draw_exec {w base n : ℕ} (q : State) (h₁ : Fits w 1)
    (hp : 0 < q.remaining) (hc : Fits w q.remaining) :
    ExecRand w draw (q.data base n)
      ((fun b : Fin 2 => ((writeState q (finTwoEquiv b)).data base n, 4)) <$>
        ProbComp.unifFin 1) := by
  let x := q.data base n
  let next (y : Data 10) : ProbComp (Data 10 × ℕ) :=
    pure ((writeState q (decide (y.regs bit = 1))).data base n, 3)
  have hrun := ExecRand.seq (ExecRand.rand (B := .exact) (dst := bit) (src := one) (x := x) h₁)
    (m₂ := next) fun a ha => by
      supp_cases ha with ⟨b, rfl⟩
      have hval : (finTwoEquiv b).toNat = b.val := by fin_cases b <;> rfl
      have htest : decide ((x.set bit b.val).regs bit = 1) = finTwoEquiv b := by
        fin_cases b <;> rfl
      simp only [next, htest]
      rw [← hval]
      exact (putBit_exec q (finTwoEquiv b) hp hc).execRand
  unfold draw
  convert hrun using 1
  simp only [next, ← bind_pure_comp, bind_assoc, pure_bind]
  exact congrArg (ProbComp.unifFin 1 >>= ·) (funext fun b => by fin_cases b <;> rfl)

private def Pair.row {p n : ℕ} (a : Pair p n) : Fin 4 → ℕ :=
  ![a.1.1.val, a.1.2.val, a.2.1.val, a.2.2.val]

private theorem body_exec {p n w base : ℕ} (q : State) (a : Pair p n)
    (hp : 0 < q.remaining) (hc : Fits w q.remaining)
    (hsrc : Fits w (q.cursor + 4)) (hfit : Fits w (base + p * n))
    (hin : ∀ f : Fin 4, q.mem (q.cursor + f.val) = a.row f) :
    ExecRand w body (q.data base n)
      ((fun b : Fin 2 => ((step q base a (finTwoEquiv b)).data base n, 18)) <$>
        ProbComp.unifFin 1) := by
  have h₁ : Fits w 1 := by fits
  have hread := readPair_exec q a hsrc hfit (hin 0) (hin 1) (hin 2) (hin 3)
  have h := hread.seqRand (draw_exec (base := base) (n := n) (prepared q base a) h₁ hp hc)
  unfold body
  convert h using 1
  simp only [Functor.map_map, step]

private def finish {p n : ℕ} (q : State) (base : ℕ) : {k : ℕ} →
    (Fin k → Pair p n) → BitString k → State
  | 0, _, _ => q
  | _ + 1, pairs, bits => finish (step q base (pairs 0) (bits 0)) base
      (pairs ∘ Fin.succ) (bits ∘ Fin.succ)

private theorem finish_cons {p n k : ℕ} (q : State) (base : ℕ) (pairs : Fin (k + 1) → Pair p n)
    (b : Bool) (bits : BitString k) :
    finish q base pairs (Fin.cons b bits) =
      finish (step q base (pairs 0) b) base (pairs ∘ Fin.succ) bits := by
  simp only [finish, Fin.cons_zero]
  rfl

private theorem step_mem {p n : ℕ} (q : State) (base : ℕ) (a : Pair p n) (b : Bool)
    {j : ℕ} (h₀ : j ≠ address base a.1) (h₁ : j ≠ address base a.2) :
    (step q base a b).mem j = q.mem j := by
  simp only [step, writeState, prepared, Function.update_of_ne h₀, Function.update_of_ne h₁]

private theorem loop_exec {p n w base k : ℕ} (q : State) (pairs : Fin k → Pair p n)
    (hcount : q.remaining = k) (hsep : q.cursor + 4 * k ≤ base) (hfit : Fits w (base + p * n))
    (hin : ∀ (i : Fin k) (f : Fin 4), q.mem (q.cursor + 4 * i.val + f.val) = (pairs i).row f) :
    ExecRand w code (q.data base n)
      ((fun bits => ((finish q base pairs bits).data base n, 20 * k + 2)) <$>
        PackedWords.orderedBits k) := by
  induction k generalizing q with
  | zero =>
    have hstop : ¬(Cond.lt zero remaining).Holds (q.data base n) := by
      change ¬ 0 < q.remaining
      omega
    simpa only [code, PackedWords.orderedBits_zero, finish, map_pure, Nat.mul_zero, Nat.zero_add]
      using (ExecRand.loop_exit (body := body) hstop)
  | succ k ih =>
    have hgo : (Cond.lt zero remaining).Holds (q.data base n) := by
      change 0 < q.remaining
      omega
    have hc : Fits w q.remaining := by fits
    have hs : Fits w (q.cursor + 4) := by fits
    have hrow (f : Fin 4) : q.mem (q.cursor + f.val) = (pairs 0).row f := by
      simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] using hin 0 f
    have hbody := body_exec q (pairs 0) hgo hc hs hfit hrow
    let next (x : Data 10) := (fun bits =>
      ((finish (asState x) base (pairs ∘ Fin.succ) bits).data base n, 20 * k + 2)) <$>
        PackedWords.orderedBits k
    have h := ExecRand.loop_iter (ml := next) hgo hbody fun z hz => by
      supp_cases hz with ⟨b, rfl⟩
      simp only [next, asState_data]
      let q' := step q base (pairs 0) (finTwoEquiv b)
      have hnext : q'.cursor = q.cursor + 4 := rfl
      refine ih q' (pairs ∘ Fin.succ) (by change q.remaining - 1 = k; omega)
        (by rw [hnext]; omega) fun i f => ?_
      rw [hnext]
      have hj : q.cursor + 4 + 4 * i.val + f.val < base := by
        have h := i.isLt
        have hf := f.isLt
        omega
      rw [step_mem _ _ _ _ (by wram_omega) (by wram_omega)]
      have hi := hin i.succ f
      rw [Fin.val_succ] at hi
      simpa only [Function.comp_apply,
        show q.cursor + 4 * (i.val + 1) = q.cursor + 4 + 4 * i.val by omega] using hi
    unfold code
    convert h using 1
    simp only [PackedWords.orderedBits_succ, next, ← bind_pure_comp, bind_assoc, pure_bind,
      asState_data, finish_cons]
    refine congrArg (ProbComp.unifFin 1 >>= ·) (funext fun b =>
      congrArg (PackedWords.orderedBits k >>= ·) (funext fun bits => ?_))
    congr 2
    omega

private def locations {p n k : ℕ} (base : ℕ) (pairs : Fin k → Pair p n)
    (u : Fin k × Fin 2) : ℕ := address base ((pairs u.1).slot u.2)

private theorem step_read {p n : ℕ} (q : State) (base : ℕ) (a : Pair p n) (b : Bool)
    (f : Fin 2) : (step q base a b).mem (address base (a.slot f)) = b.toNat := by
  fin_cases f
  · change Function.update (Function.update q.mem (address base a.1) b.toNat)
      (address base a.2) b.toNat (address base a.1) = b.toNat
    by_cases h : address base a.1 = address base a.2
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_self]
  · change Function.update (Function.update q.mem (address base a.1) b.toNat)
      (address base a.2) b.toNat (address base a.2) = b.toNat
    rw [Function.update_self]

private theorem finish_spec {p n k : ℕ} (q : State) (base : ℕ)
    (pairs : Fin k → Pair p n) (bits : BitString k)
    (hd : ∀ u v, locations base pairs u = locations base pairs v → u.1 = v.1) :
    (∀ u, (finish q base pairs bits).mem (locations base pairs u) = (bits u.1).toNat) ∧
      ∀ j, (∀ u, j ≠ locations base pairs u) → (finish q base pairs bits).mem j = q.mem j := by
  induction k generalizing q with
  | zero => exact ⟨fun u => Fin.elim0 u.1, fun _ _ => rfl⟩
  | succ k ih =>
    let q' := step q base (pairs 0) (bits 0)
    have hdisj : ∀ u v, locations base (pairs ∘ Fin.succ) u = locations base (pairs ∘ Fin.succ) v →
        u.1 = v.1 := by
      intro u v h
      exact Fin.succ_injective _ (hd (u.1.succ, u.2) (v.1.succ, v.2) h)
    obtain ⟨hread, hframe⟩ := ih q' (pairs ∘ Fin.succ) (bits ∘ Fin.succ) hdisj
    constructor
    · rintro ⟨i, f⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · have hne (u : Fin k × Fin 2) : locations base pairs (0, f) ≠
            locations base (pairs ∘ Fin.succ) u := by
          intro he
          exact Fin.succ_ne_zero _ (hd (0, f) (u.1.succ, u.2) he).symm
        exact (hframe _ hne).trans (step_read q base (pairs 0) (bits 0) f)
      · exact hread (j, f)
    · intro j hj
      exact (hframe j (fun u => hj (u.1.succ, u.2))).trans
        (step_mem q base (pairs 0) (bits 0) (hj (0, 0)) (hj (0, 1)))

private def pairsOf {p n k : ℕ} (e : Fin k × Fin 2 → Slot p n) (i : Fin k) : Pair p n :=
  (e (i, 0), e (i, 1))

private theorem locations_pairsOf {p n k : ℕ} (e : Fin k × Fin 2 → Slot p n) (base : ℕ) :
    locations base (pairsOf e) = address base ∘ e := by
  funext ⟨i, f⟩
  fin_cases f <;> rfl

private theorem finish_mem {p n k : ℕ} {e : Fin k × Fin 2 → Slot p n}
    (he : Function.FactorsThrough Prod.fst e) (q : State) (base : ℕ) (bits : BitString k) :
    (finish q base (pairsOf e) bits).mem =
      Function.extend (address base ∘ e) (fun u => (bits u.1).toNat) q.mem := by
  have hd : ∀ u v, locations base (pairsOf e) u = locations base (pairsOf e) v → u.1 = v.1 := by
    rw [locations_pairsOf]
    exact fun _ _ h => he (address_injective base h)
  obtain ⟨hread, hframe⟩ := finish_spec q base (pairsOf e) bits hd
  rw [locations_pairsOf] at hread hframe
  funext j
  by_cases h : j ∈ Set.range (address base ∘ e)
  · obtain ⟨u, rfl⟩ := h
    rw [hread, (slotValues he base bits).extend_apply]
  · rw [Function.extend_apply' _ _ _ h]
    exact hframe j (fun u hu => h ⟨u, hu.symm⟩)

/-- The running time of the linker: twenty steps per link and two to exit the loop. -/
@[expose] def ticks (links : ℕ) : ℕ := 20 * links + 2

/-- The linker works for repeated slots when a shared slot identifies its record. -/
theorem exec_slots {p n links : ℕ} (e : Fin links × Fin 2 → Slot p n)
    (he : Function.FactorsThrough Prod.fst e) (w src base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 4 * links ≤ base) (hfit : Fits w (base + p * n))
    (hproc : ∀ u, mem (src + 4 * u.1.val + 2 * u.2.val) = (e u).1.val)
    (hslot : ∀ u, mem (src + 4 * u.1.val + 2 * u.2.val + 1) = (e u).2.val) :
    ExecRandLaw w code (initial src links base n mem) (fun _ => True) (ticks links) links (·.mem)
      ((PMF.uniformOfFintype (BitString links)).map fun bits =>
        Function.extend (address base ∘ e) (fun u => (bits u.1).toNat) mem) ∧
    AtDepth links (codeComp w code (initial src links base n mem)) := by
  let q : State := ⟨src, links, 0, 0, 0, 0, mem⟩
  let obs (bits : BitString links) := ((finish q base (pairsOf e) bits).data base n, ticks links)
  let m := obs <$> PackedWords.orderedBits links
  have hin (i : Fin links) (f : Fin 4) :
      mem (src + 4 * i.val + f.val) = (pairsOf e i).row f := by
    fin_cases f
    · change mem (src + 4 * i.val) = (e (i, 0)).1.val
      simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] using hproc (i, 0)
    · change mem (src + 4 * i.val + 1) = (e (i, 0)).2.val
      simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] using hslot (i, 0)
    · exact hproc (i, 1)
    · exact hslot (i, 1)
  have hr : ExecRand w code (initial src links base n mem) m :=
    loop_exec q (pairsOf e) rfl hsep hfit hin
  have hd : AtDepth links m := (PackedWords.orderedBits_depth links).map obs
  refine ⟨⟨m, hr, hd.isQueryBounded, ?_, ?_⟩, hr.codeComp_eq.symm ▸ hd⟩
  · intro z hz
    supp_cases hz [m] with ⟨bits, -, rfl⟩
    exact ⟨trivial, le_rfl⟩
  · simp only [m, Functor.map_map, ProbComp.eval_map, PackedWords.orderedBits_eval, obs, State.data,
      finish_mem he, q]

/-- The linker halts within `ticks links` steps and makes exactly one fair binary choice per
link. Its final memory is `install` of a uniformly random link assignment. The postcondition is
trivial: the law determines the final memory on every path, so `ExecRandLaw.withSupport` and
`install_unlinked` give that every cell outside the link endpoints is unchanged. -/
theorem exec {p n links : ℕ} (D : Diagram p n links) (w src base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 4 * links ≤ base) (hfit : Fits w (base + p * n))
    (htape : EndpointTape D src mem) :
    ExecRandLaw w code (initial src links base n mem) (fun _ => True) (ticks links) links (·.mem)
      ((PMF.uniformOfFintype (BitString links)).map (install D base mem)) ∧
    AtDepth links (codeComp w code (initial src links base n mem)) :=
  exec_slots D.endpoint (D.endpoint.injective.factorsThrough Prod.fst) w src base mem
    hsep hfit htape.processor htape.slot

/-- If the endpoint tape lies below the rectangle, the initial registers of the linker fit in a
word when the rectangle base, the processor width and the constant one do. -/
theorem initial_fits {n links w : ℕ} (src base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 4 * links ≤ base) (hb : Fits w base) (hn : Fits w n) (h₁ : Fits w 1)
    (i : Fin 10) : Fits w ((initial src links base n mem).regs i) := by
  have hs : Fits w src := by fits
  have hk : Fits w links := by fits
  have hz := fits_zero w
  fin_cases i <;> first | exact hs | exact hk | exact hb | exact hz | exact h₁ | exact hn

end Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

end
